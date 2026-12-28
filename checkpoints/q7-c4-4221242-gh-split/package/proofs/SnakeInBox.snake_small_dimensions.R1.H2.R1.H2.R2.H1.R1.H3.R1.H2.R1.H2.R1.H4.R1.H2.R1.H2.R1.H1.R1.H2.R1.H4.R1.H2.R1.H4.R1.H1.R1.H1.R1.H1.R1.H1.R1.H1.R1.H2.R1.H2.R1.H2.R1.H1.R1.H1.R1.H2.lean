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
private def s2742652 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11437512780695877238806) (lf 974965) (lf 819267)) (node (lf 29139004497941) (lf 34638307647519) (lf 3162371) (lf 29139004497941)) (node (lf 53328528777241) (lf 1925327) (lf 3482023) (lf 53328528777241)) (node (lf 1925295) (lf 15101321375) (lf 105563719991326) (lf 1925295))) (node (node (lf 2617434119) (lf 106115288703129) (lf 8389566565) (lf 136354475212896)) (node (lf 12282175639) (lf 35738356260897) (lf 3408169) (lf 12282175639)) (node (lf 123705863938201) (lf 1712209) (lf 3506557) (lf 123705863938201)) (node (lf 11879702671) (lf 13134604257418382426148) (lf 1335363) (lf 11879702671))) (node (node (lf 84122371432581) (lf 35738222026781) (lf 8389615675) (lf 84122371432581)) (node (lf 101165808427144) (lf 141300197695665) (lf 3473719) (lf 101165808427144)) (node (lf 1351717) (lf 1622166) (lf 10200834072) (lf 1351717)) (node (lf 532529) (lf 1071984270166769830) (lf 100067638165556) (lf 532529))) (node (node (lf 113810124972175) (lf 103916399665309) (lf 16040845503) (lf 113810124972175)) (node (lf 105014166282391) (lf 15503794375) (lf 3473761) (lf 105014166282391)) (node (lf 819750800901554310) (lf 1794205) (lf 10940022812) (lf 819750800901554310)) (node (lf 1482805) (lf 1941613) (lf 126456051843126) (lf 1482805)))) (node (node (node (lf 1204359) (lf 101717107859607) (lf 974947) (lf 16912449603)) (node (lf 1237015) (lf 12953575599) (lf 3293443) (lf 1237015)) (node (lf 53328528744465) (lf 7449731143) (lf 3375481) (lf 53328528744465)) (node (lf 4094042157) (lf 14966972575) (lf 10604019742) (lf 4094042157))) (node (node (lf 13355786375) (lf 864792845495992472) (lf 8121147447) (lf 1925220)) (node (lf 12282224791) (lf 11806208975238779502624) (lf 3162411) (lf 12282224791)) (node (lf 123708011454617) (lf 6510223433) (lf 85771570872336) (lf 123708011454617)) (node (lf 16040452263) (lf 13208400242012121219142) (lf 15033720928) (lf 16040452263))) (node (node (lf 684626317392527492) (lf 35738221977645) (lf 2072701) (lf 684626317392527492)) (node (lf 120407194837147) (lf 9445602264933595545760) (lf 3408193) (lf 120407194837147)) (node (lf 6778429477) (lf 6510157849) (lf 105563317338136) (lf 6778429477)) (node (lf 106114751766673) (lf 136355080093896) (lf 123157382692916) (lf 106114751766673))) (node (node (lf 7674566190327676371080) (lf 139101174472885) (lf 140753462083774) (lf 7674566190327676371080)) (node (lf 8191210140627843104918) (lf 15503777927) (lf 3375461) (lf 8191210140627843104918)) (node (lf 1333091880531165192) (lf 16980385949) (lf 10469531676) (lf 1333091880531165192)) (node (lf 11363716796102272647188) (lf 68726792429645) (lf 138550679928886) (lf 11363716796102272647188)))) (node (node (node (lf 1089541) (lf 855785096552431766) (lf 811059) (lf 13422649416)) (node (lf 87421443301523) (lf 12819325087) (lf 3440913) (lf 87421443301523)) (node (lf 88521357631633) (lf 16040730831) (lf 3473785) (lf 88521357631633)) (node (lf 12684992677) (lf 1585320401457250336) (lf 136350046027806) (lf 12684992677))) (node (node (lf 13356032135) (lf 4228358203) (lf 141303956185273) (lf 15772467302)) (node (lf 2214797321) (lf 106115691421873) (lf 3326251) (lf 2214797321)) (node (lf 303139) (lf 114912858284177) (lf 105562780467216) (lf 303139)) (node (lf 4362477615) (lf 128108608643271) (lf 15436374118) (lf 4362477615))) (node (node (lf 95117487743109) (lf 68723839311917) (lf 1711436586065690684) (lf 95117487743109)) (node (lf 1286173) (lf 581699) (lf 3522881) (lf 1286173)) (node (lf 1368103) (lf 1794139) (lf 10201366552) (lf 1368103)) (node (lf 3691421747) (lf 893035) (lf 15772057652) (lf 3691421747))) (node (node (lf 7674638256168252833928) (lf 7084401006900703232156) (lf 17249050817) (lf 7674638256168252833928)) (node (lf 18144022470681) (lf 15638012103) (lf 3539301) (lf 18144022470681)) (node (lf 162730942431240) (lf 53332690034719) (lf 126454307012636) (lf 162730942431240)) (node (lf 103366442524850) (lf 7449927727) (lf 12885721152) (lf 103366442524850)))) (node (node (node (lf 1122437) (lf 136901614297269) (lf 16779067570) (lf 15033204832)) (node (lf 100615985504407) (lf 12819226783) (lf 3293467) (lf 100615985504407)) (node (lf 123705863954585) (lf 13893165199) (lf 3391869) (lf 123705863954585)) (node (lf 4228259887) (lf 1859683) (lf 12214255651) (lf 4228259887))) (node (node (lf 4899151881) (lf 12550824091) (lf 16712007864) (lf 16644923512)) (node (lf 87971199107208) (lf 106115691323553) (lf 3506485) (lf 87971199107208)) (node (lf 1351843) (lf 114912791167120) (lf 136349106503696) (lf 1351843)) (node (lf 4362477613) (lf 131407143297191) (lf 16643981347) (lf 4362477613))) (node (node (lf 1171471) (lf 68723570745373) (lf 1153060609606910140) (lf 1171471)) (node (lf 846764701413228684) (lf 1630279) (lf 3342667) (lf 846764701413228684)) (node (lf 6912663591) (lf 1794203) (lf 136349643374616) (lf 6912663591)) (node (lf 12550840499) (lf 1941739) (lf 12214362166) (lf 12550840499))) (node (node (lf 12013756563) (lf 35738356211759) (lf 141304224751841) (lf 12013756563)) (node (lf 35736342749201) (lf 15638077641) (lf 3457383) (lf 35736342749201)) (node (lf 1532077) (lf 15101321423) (lf 10603487262) (lf 1532077)) (node (lf 1499191) (lf 7449976881) (lf 136352327729216) (lf 1499191))))) (node (node (node (node (lf 1106053) (lf 11437512784544503480342) (lf 1007733) (lf 15435874371)) (node (lf 29138736029701) (lf 12953575611) (lf 3187075) (lf 29138736029701)) (node (lf 35736342732817) (lf 1925339) (lf 3506545) (lf 35736342732817)) (node (lf 1532067) (lf 1827035) (lf 10603749406) (lf 1532067))) (node (node (lf 4764917767) (lf 136902151184565) (lf 8389566517) (lf 138553498501216)) (node (lf 10671546515) (lf 11806208975238779502624) (lf 3424553) (lf 10671546515)) (node (lf 123708011454621) (lf 6510223439) (lf 3539325) (lf 123708011454621)) (node (lf 16040468655) (lf 1603345245797105700) (lf 13422362659) (lf 16040468655))) (node (node (lf 110510650499205) (lf 68723839311931) (lf 2072827) (lf 110510650499205)) (node (lf 10404369013426366930962) (lf 141300197695649) (lf 3522871) (lf 10404369013426366930962)) (node (lf 3557138469) (lf 14899789974) (lf 10939990040) (lf 3557138469)) (node (lf 401425) (lf 1071983720075411622) (lf 105565196386356) (lf 401425))) (node (node (lf 927837191354310790) (lf 139100906021045) (lf 140754267521246) (lf 927837191354310790)) (node (lf 105014032031895) (lf 13490512007) (lf 3490145) (lf 105014032031895)) (node (lf 1035927981531652258) (lf 16980336797) (lf 98966515908636) (lf 1035927981531652258)) (node (lf 11363464594523139899412) (lf 8389501029) (lf 12214689846) (lf 11363464594523139899412)))) (node (node (node (lf 1335431) (lf 855785096552530086) (lf 974899) (lf 123158724870216)) (node (lf 30238650343447) (lf 12953575583) (lf 3350935) (lf 30238650343447)) (node (lf 53330676293657) (lf 7449862223) (lf 3408249) (lf 53330676293657)) (node (lf 11879686309) (lf 1826975) (lf 126454441230366) (lf 11879686309))) (node (node (lf 11208351879) (lf 1116998273120780468) (lf 7986798647) (lf 16643981412)) (node (lf 12282159239) (lf 1441187619047604256) (lf 3195179) (lf 12282159239)) (node (lf 123708011454609) (lf 5436416017) (lf 86871082516496) (lf 123708011454609)) (node (lf 16040583343) (lf 13208400242012121219110) (lf 819235) (lf 16040583343))) (node (node (lf 900799099506311300) (lf 35738221977629) (lf 1711436586065756268) (lf 900799099506311300)) (node (lf 120407194820755) (lf 9445602264933595480224) (lf 3440961) (lf 120407194820755)) (node (lf 6778298373) (lf 8120967193) (lf 10201096216) (lf 6778298373)) (node (lf 105564995961004) (lf 136355080093896) (lf 12080414772) (lf 105564995961004))) (node (node (lf 7674638247921714299016) (lf 106115557073053) (lf 137454927200446) (lf 7674638247921714299016)) (node (lf 8191210140627843104910) (lf 1035941177416278150) (lf 3391845) (lf 8191210140627843104910)) (node (lf 162730942447652) (lf 2072733) (lf 109961632350236) (lf 162730942447652)) (node (lf 11363716799950764670996) (lf 15906717868) (lf 12885450816) (lf 11363716799950764670996)))) (node (node (node (lf 1409359877) (lf 855784546461073558) (lf 2056419) (lf 15772221512)) (node (lf 100615582834835) (lf 105015642808479) (lf 3178773) (lf 100615582834835)) (node (lf 106113677910173) (lf 14027448463) (lf 3539321) (lf 106113677910173)) (node (lf 15906218149) (lf 15101321377) (lf 138549069316126) (lf 15906218149))) (node (node (lf 1122313) (lf 8254890043) (lf 17181909224) (lf 136354877866086)) (node (lf 10330320810210796666888) (lf 106115691421857) (lf 3375413) (lf 10330320810210796666888)) (node (lf 319523) (lf 123709085573265) (lf 109960827043856) (lf 319523)) (node (lf 401455) (lf 131407277777095) (lf 1925155) (lf 401455))) (node (node (lf 95118293082253) (lf 68723839311901) (lf 14020088513050675347516) (lf 95118293082253)) (node (lf 12684861595) (lf 811075) (lf 3547567) (lf 12684861595)) (node (lf 3691372583) (lf 6376087579) (lf 126454038577176) (lf 3691372583)) (node (lf 3959873587) (lf 909419) (lf 136351522422836) (lf 3959873587))) (node (node (lf 1543675923) (lf 9298023808194401632412) (lf 17249018081) (lf 1543675923)) (node (lf 35736342749213) (lf 13490512009) (lf 3359079) (lf 35736342749213)) (node (lf 10994736881380318609442) (lf 53332689936415) (lf 15771861020) (lf 10994736881380318609442)) (node (lf 101167217918116) (lf 16040911055) (lf 126456722931776) (lf 101167217918116)))) (node (node (node (lf 1155205) (lf 106115288719513) (lf 8389599349) (lf 126458870415456)) (node (lf 10671562903) (lf 7084410014100092207262) (lf 3522847) (lf 10671562903)) (node (lf 123708011454623) (lf 16040845519) (lf 3416479) (lf 123708011454623)) (node (lf 4228243495) (lf 6913040483) (lf 12215148598) (lf 4228243495))) (node (node (lf 84122371432583) (lf 9224227824150620029082) (lf 140754200363192) (lf 16912449643)) (node (lf 101165808427158) (lf 141300197744817) (lf 3522869) (lf 101165808427158)) (node (lf 1368227) (lf 14966907031) (lf 138548129792016) (lf 1368227)) (node (lf 401453) (lf 1071984270166999238) (lf 16644333688) (lf 401453))) (node (node (lf 17043571204103) (lf 95507501207548606221221916) (lf 17249034463) (lf 17043571204103)) (node (lf 1302559) (lf 12027628456416746422278) (lf 3178841) (lf 1302559)) (node (lf 56628540137479) (lf 1843419) (lf 138548666662936) (lf 56628540137479)) (node (lf 12148170899) (lf 1958123) (lf 109963377180726) (lf 12148170899))) (node (node (lf 97866870866067) (lf 35738356211743) (lf 141304224751809) (lf 97866870866067)) (node (lf 53328528793617) (lf 1044949476249747592) (lf 3408241) (lf 53328528793617)) (node (lf 1925293) (lf 1843423) (lf 10940039198) (lf 1925293)) (node (lf 11437260579116744491030) (lf 202317522370608) (lf 138551351017536) (lf 11437260579116744491030))))) (node (node (node (node (lf 1204357) (lf 101717107957927) (lf 958515) (lf 1925187)) (node (lf 29139004465157) (lf 106115691372703) (lf 3227907) (lf 29139004465157)) (node (lf 53330676293661) (lf 15705260238) (lf 3539313) (lf 53330676293661)) (node (lf 1925307) (lf 14967070879) (lf 109961766567966) (lf 1925307))) (node (node (lf 10134560903) (lf 136901614280857) (lf 7852564533) (lf 15435874404)) (node (lf 12282159251) (lf 1441187619047702576) (lf 3457321) (lf 12282159251)) (node (lf 106113677861009) (lf 5436448841) (lf 3383707) (lf 106113677861009)) (node (lf 12819226791) (lf 1603345246266892324) (lf 13423108168) (lf 12819226791))) (node (node (lf 110511187370117) (lf 68723570860085) (lf 2056411) (lf 110511187370117)) (node (lf 87421711769747) (lf 141300197630113) (lf 3178813) (lf 87421711769747)) (node (lf 6778363941) (lf 14899789974) (lf 98966247473176) (lf 6778363941)) (node (lf 4362477585) (lf 136904835915977) (lf 12080144436) (lf 4362477585))) (node (node (lf 82209907429036952849072136) (lf 106115557138605) (lf 140754267521214) (lf 82209907429036952849072136)) (node (lf 105014031999119) (lf 15503843527) (lf 3514795) (lf 105014031999119)) (node (lf 1035923583015338118) (lf 2072801) (lf 100066027552796) (lf 1035923583015338118)) (node (lf 11363716799950764785700) (lf 8389501005) (lf 15772074038) (lf 11363716799950764785700)))) (node (node (node (lf 1335443) (lf 855785096552530070) (lf 1007715) (lf 13422592072)) (node (lf 30238650327059) (lf 105015911309471) (lf 3416479) (lf 30238650327059)) (node (lf 53330676293649) (lf 14027448519) (lf 3424633) (lf 53330676293649)) (node (lf 12685025453) (lf 14966972575) (lf 10604077086) (lf 12685025453))) (node (node (lf 11208417415) (lf 1116994424628740248) (lf 2039929) (lf 16912449636)) (node (lf 6715326495144419672198) (lf 1441187618913386528) (lf 3244331) (lf 6715326495144419672198)) (node (lf 8265006124671624773776) (lf 6510223377) (lf 9663963152) (lf 8265006124671624773776)) (node (lf 16040452239) (lf 13208400238163494748198) (lf 1335396) (lf 16040452239))) (node (node (lf 900803497552822404) (lf 68723839311925) (lf 14020088513050675347516) (lf 900803497552822404)) (node (lf 981886983952629915) (lf 9445602264933327044768) (lf 3473729) (lf 981886983952629915)) (node (lf 99517413499013) (lf 8120770585) (lf 109961363914776) (lf 99517413499013)) (node (lf 97318457409680) (lf 16644907208) (lf 126455917625396) (lf 97318457409680))) (node (node (lf 7674638256168252850316) (lf 103915996946589) (lf 17249050873) (lf 7674638256168252850316)) (node (lf 8191210140627843072142) (lf 1646665) (lf 3424613) (lf 8191210140627843072142)) (node (lf 162730271342600) (lf 138553499271324) (lf 123155772080156) (lf 162730271342600)) (node (lf 103916265447603) (lf 1957999) (lf 109964048269376) (lf 103916265447603)))) (node (node (node (lf 2483200005) (lf 106115288719541) (lf 2056371) (lf 136352864600136)) (node (lf 10268893331) (lf 12819292335) (lf 3424537) (lf 10268893331)) (node (lf 88521357598865) (lf 14966972615) (lf 3187075) (lf 88521357598865)) (node (lf 15906218125) (lf 17248821457) (lf 12080021539) (lf 15906218125))) (node (node (lf 1677860873) (lf 12685107355) (lf 140754200363192) (lf 138553901154406)) (node (lf 88520954929289) (lf 106115691389105) (lf 3391797) (lf 88520954929289)) (node (lf 417827) (lf 123709085524113) (lf 123154966773776) (lf 417827)) (node (lf 35737416622097) (lf 128108608413863) (lf 1335403) (lf 35737416622097))) (node (node (lf 95118293049477) (lf 68723570810925) (lf 1711436585663037500) (lf 95118293049477)) (node (lf 12684894365) (lf 1646725) (lf 3162439) (lf 12684894365)) (node (lf 6912598055) (lf 1827035) (lf 10201423896) (lf 6912598055)) (node (lf 3691405331) (lf 876643) (lf 138550545711156) (lf 3691405331))) (node (node (lf 10403111059) (lf 1564735) (lf 17249018049) (lf 10403111059)) (node (lf 35736342749209) (lf 128107132035271) (lf 3408231) (lf 35736342749209)) (node (lf 1433773) (lf 15101321435) (lf 136349911810076) (lf 1433773)) (node (lf 103366241173668) (lf 16040911023) (lf 12885778496) (lf 103366241173668)))) (node (node (node (lf 1351813) (lf 136902151184567) (lf 8121131109) (lf 15033262176)) (node (lf 100615582834823) (lf 1581121) (lf 3211559) (lf 100615582834823)) (node (lf 88521223381137) (lf 16040714383) (lf 3441021) (lf 88521223381137)) (node (lf 7449468967) (lf 128658297348258) (lf 12885426211) (lf 7449468967))) (node (node (lf 110510650499207) (lf 1548349) (lf 2056315) (lf 16913358972)) (node (lf 101165338640520) (lf 141300197728441) (lf 3359031) (lf 101165338640520)) (node (lf 1466531) (lf 1818822) (lf 85772107743256) (lf 1466531)) (node (lf 4362477613) (lf 1071984270166999206) (lf 16912449571) (lf 4362477613))) (node (node (lf 87420906365063) (lf 106115557187765) (lf 17248936159) (lf 87420906365063)) (node (lf 86440483642843358226989070) (lf 13893181639) (lf 3318163) (lf 86440483642843358226989070)) (node (lf 88859811120685952352403462) (lf 15101288605) (lf 86871887822876) (lf 88859811120685952352403462)) (node (lf 12282388627) (lf 1925347) (lf 123157516910646) (lf 12282388627))) (node (node (lf 29138736029715) (lf 35738356146207) (lf 141303956119745) (lf 29138736029715)) (node (lf 53330676293663) (lf 12175328519692063703106) (lf 3441009) (lf 53330676293663)) (node (lf 1433763) (lf 15101321375) (lf 98966650126366) (lf 1433763)) (node (lf 11437512784544503578662) (lf 202317522141232) (lf 13422362691) (lf 11437512784544503578662))))) (node (node (node (node (lf 1335429) (lf 105015777091735) (lf 1007735) (lf 16643981379)) (node (lf 10182728842672787832836) (lf 12953575607) (lf 3252619) (lf 10182728842672787832836)) (node (lf 35736342700049) (lf 6376005711) (lf 3252619) (lf 35736342700049)) (node (lf 1053944579064430754) (lf 1827023) (lf 123155906297886) (lf 1053944579064430754))) (node (node (lf 11208302727) (lf 136902151184537) (lf 8121147495) (lf 876644)) (node (lf 10671546503) (lf 1441187619047702560) (lf 3522857) (lf 10671546503)) (node (lf 123705863905425) (lf 6510223437) (lf 83572547584016) (lf 123705863905425)) (node (lf 11745419407) (lf 1892455) (lf 15033172003) (lf 11745419407))) (node (node (lf 110511187435657) (lf 68723570860061) (lf 2056379) (lf 110511187435657)) (node (lf 102815008792731) (lf 9445602264933595545776) (lf 3375425) (lf 102815008792731)) (node (lf 3557072901) (lf 8120967241) (lf 100065759117336) (lf 3557072901)) (node (lf 106114751783057) (lf 15638249672) (lf 109963242962996) (lf 106114751783057))) (node (node (lf 6493974569610265067656) (lf 106115557138589) (lf 140754267390142) (lf 6493974569610265067656)) (node (lf 122608365592719) (lf 13893165191) (lf 3539297) (lf 122608365592719)) (node (lf 3288653861) (lf 1843357) (lf 105563585773596) (lf 3288653861)) (node (lf 11363716799950764785684) (lf 8389500973) (lf 136351656640566) (lf 11363716799950764785684)))) (node (node (node (lf 89070240841860) (lf 828762948696850582) (lf 1007667) (lf 126457259802696)) (node (lf 30238650327047) (lf 12819325111) (lf 3547567) (lf 30238650327047)) (node (lf 88521357631641) (lf 14966989007) (lf 3449251) (lf 88521357631641)) (node (lf 15906250925) (lf 1843297) (lf 15771877406) (lf 15906250925))) (node (node (lf 13355901063) (lf 1116998273120780440) (lf 206716307161204) (lf 15435915366)) (node (lf 1253401) (lf 106115691421881) (lf 3309867) (lf 1253401)) (node (lf 1335331) (lf 123709085573321) (lf 98965710602256) (lf 1335331)) (node (lf 1450033) (lf 13208400242012120989734) (lf 15435874339) (lf 1450033))) (node (node (lf 86321394720901) (lf 35738221912093) (lf 1711436586065756220) (lf 86321394720901)) (node (lf 981886983952621714) (lf 9445602263833815416992) (lf 3506497) (lf 981886983952621714)) (node (lf 94569074278532) (lf 189122443018264) (lf 123155503644696) (lf 94569074278532)) (node (lf 1466419) (lf 1925227) (lf 12080472116) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 139100905971885) (lf 17249050849) (lf 7674638256168252850312)) (node (lf 1318945) (lf 14027399367) (lf 3457381) (lf 1318945)) (node (lf 162730942447624) (lf 1826911) (lf 10469802012) (lf 162730942447624)) (node (lf 846777897163571364) (lf 7449927759) (lf 123158187999296) (lf 846777897163571364)))) (node (node (node (lf 11074084997) (lf 101717107974297) (lf 1859763) (lf 138551887888456)) (node (lf 87421443301511) (lf 12819292319) (lf 3490073) (lf 87421443301511)) (node (lf 106113677910169) (lf 16040714439) (lf 3219847) (lf 106113677910169)) (node (lf 3288719399) (lf 1153045214564843680) (lf 12080930868) (lf 3288719399))) (node (node (lf 4899086345) (lf 12819325107) (lf 17181909176) (lf 16643981419)) (node (lf 101715631349911) (lf 106115691389089) (lf 3473717) (lf 101715631349911)) (node (lf 811043) (lf 123159329751240) (lf 15771762704) (lf 811043)) (node (lf 4362477615) (lf 127008828350631) (lf 1925283) (lf 4362477615))) (node (node (lf 94567664820356) (lf 68723570810909) (lf 17249050813) (lf 94567664820356)) (node (lf 12684861581) (lf 1638532) (lf 3293515) (lf 12684861581)) (node (lf 3691307015) (lf 2056411) (lf 15771828248) (lf 3691307015)) (node (lf 12282405043) (lf 1007723) (lf 105565330604086) (lf 12282405043))) (node (node (lf 12013723795) (lf 35738356244535) (lf 17248821441) (lf 12013723795)) (node (lf 53328528793625) (lf 128106595147913) (lf 3424615) (lf 53328528793625)) (node (lf 1417379) (lf 15101321435) (lf 138548935098396) (lf 1417379)) (node (lf 103366442524836) (lf 1076488969238724782) (lf 15772155968) (lf 103366442524836)))) (node (node (node (lf 2617319431) (lf 136901614297241) (lf 8121131061) (lf 15772418144)) (node (lf 10268893319) (lf 35738356260913) (lf 3375401) (lf 10268893319)) (node (lf 106113677893785) (lf 8781650092566125265038) (lf 3473789) (lf 106113677893785)) (node (lf 11879702695) (lf 1603345246266892386) (lf 12886237248) (lf 11879702695))) (node (node (lf 110511187370119) (lf 35738222026805) (lf 8389615707) (lf 138555109113976)) (node (lf 828750302635278472) (lf 141300197728417) (lf 3408183) (lf 828750302635278472)) (node (lf 1859747) (lf 1818774) (lf 86871619387416) (lf 1859747)) (node (lf 4362477585) (lf 1044962122311188646) (lf 16912769148) (lf 4362477585))) (node (node (lf 96217938927759) (lf 106115557187741) (lf 17248805055) (lf 96217938927759)) (node (lf 86441664369572614550765582) (lf 127007486189767) (lf 3408225) (lf 86441664369572614550765582)) (node (lf 127005875364007) (lf 2072795) (lf 10469269532) (lf 127005875364007)) (node (lf 6863008549520194945170) (lf 2056427) (lf 12214632502) (lf 6863008549520194945170))) (node (node (lf 29139004465171) (lf 34638576148511) (lf 1157563659344150720) (lf 29139004465171)) (node (lf 35736342732825) (lf 1794255) (lf 3457393) (lf 35736342732825)) (node (lf 1532079) (lf 15101321423) (lf 100066161770526) (lf 1532079)) (node (lf 11437512784544503578646) (lf 202317387923504) (lf 15033172035) (lf 11437512784544503578646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1906079827b054d 0x61a321c1d70419 0x13aa144c2830512 0x191627d84eb8a36) (w 0x802323c3870679 0x12f2324c3ad0822 0x146c28c44bd8a4a 0x19360a981fc8c97)) (q (w 0xcfa327c1d103fd 0x2040f346518136 0x11ec23c85ee8ca7 0x188c23e85fa88f3) (w 0x146c264447988f2 0x11d423685fa8cab 0x19661e284388caf 0xf1432dc46d0865))) (q (q (w 0x182c31186210cbb 0xe2c19f465f8c36 0x18fc23885f88cc3 0xa5c10646638cae) (w 0x138e27284e28ccb 0xa8c333c6550969 0x19a617083408547 0xd0a335c44308b1)) (q (w 0x131a336c38b05c6 0x10140f1466f897a 0xe2c1a141e383d6 0x19c632283fe83d7) (w 0xbf425784dd09ad 0x76c0f844d782e6 0x19d6171800e8ce7 0x122e0b9848b0961)))) (q (q (q (w 0x1942258c4110745 0xd8418246518716 0x146e28d84b48cef 0xd0233cc5bb001d) (w 0xa3c0c3467b85c6 0x19f633382ac851f 0x19fe2e481290b85 0x43e090810f0b0d)) (q (w 0x132c090c50f0a19 0xd0a340c42f0a1b 0x1494279437d86fa 0x5ca342c4e90d07) (w 0xe041cb44af895e 0xc12344c1190d0f 0x47c060468b86aa 0x1a3e2bd800e8d1b))) (q (q (w 0x1a4604d809f012a 0x4ec09e820f0b35 0x5840d2846a8d27 0x184c09d830506ae) (w 0x11d42f646958412 0x10e434a833e8d2f 0x1a66287851c8d2b 0x78a34dc6130d15)) (q (w 0x19f60a481c10cfa 0x1a6c34a469d8496 0x1a561dc83b50062 0x1a5234dc3570831) (w 0x1a561a482e505c2 0xab234fc0470171 0x13ec1ff46a18382 0x1a9626486a08d47))))) (q (q (q (q (w 0xd5c1b646a7891a 0x77c20c86a98cee 0x1aa423546ab812a 0x1aa40c0868a8d53) (w 0xcfa354c181071e 0x1a9c28c468b8d16 0x5840d286a88d4f 0x1aa6018813b03f2)) (q (w 0x1ab62a282190a8d 0x1ab410f82250b81 0x1a2c0bf86aa8d5b 0x4ec10f85e502c2) (w 0x116e22d84188d17 0x151c1048205067e 0x1ab40f0838f0d16 0x81623680310d52))) (q (q (w 0x123425081c102d5 0x10e2345c1e5096a 0xedc34a82e5040a 0x1462102c3b50772) (w 0x195615383b78caa 0x8161da82050865 0x1132345c1490d15 0x143c265469587c6)) (q (w 0x3f429f44a38946 0x1aae22184628d53 0x425685070909 0x98c13781868a0f) (w 0x9be0e881e484c7 0x7f2357c1d703e5 0x5241d146b183a2 0x1ad60ed807a8d67)))) (q (q (q (w 0x113a35bc14902d5 0x199c15346558caa 0x61a35dc1e70d73 0xedc22646bd888e) (w 0x93421182ad0d7f 0x1b0e0e083e30d83 0x121624384850001 0x1832243c0c701d1)) (q (w 0x75c0f746c587c6 0x129e24784a68d8f 0x12ea261c48f0985 0x141c0b9448f891e) (w 0x1abe10c86ae8a0f 0xe7a256c4ad02e5 0x9840c346c9881a 0xedc22a426184da))) (q (q (w 0x13fe28084fe8d97 0x11b431646cd89c2 0x1ade0e086b68d9f 0x7c2368c4eb0941) (w 0x1e40ef46d38322 0x1b560e781f480f3 0x190a363c2190d8d 0x4042b346d78432)) (q (w 0x120400046d98216 0x132415644818906 0x1b6e250816a8907 0x1af2252c5010949) (w 0x143c24a46bd87be 0x1b762218464892b 0x7ee101840b03f5 0xc12101c1d10401)))))) (q (q (q (q (q (w 0x704360440b86be 0x1b7e0a4816c8d83 0x79c370c40f089d 0x123425a85190dc7) (w 0x12d621085ca891b 0x108c29084b90dc5 0x146602080688973 0x127a290c21f0871)) (q (w 0x9ec35845258a4a 0x1ae635c81e48dc7 0x159a28cc04f0a31 0x89421c46e584ae) (w 0x58609d81608dcf 0x1ba6155866f03f5 0xab2375c4a702d5 0xe82376c25301fe))) (q (q (w 0x1bc60f486ef8822 0x134c28784bb09da 0x61a25dc5230a3a 0x1a6427646f387ea) (w 0x1bd61bc833c8d33 0xcf237bc1d703e1 0x2941a0437586ea 0xb3c0c581f68df3)) (q (w 0xe401a85328317 0x97c1358186859f 0xbc018820e84bf 0xfec28784fc84d7) (w 0x6940b244f789ee 0x13de27b83aa8a67 0x14ca013c027017d 0xd04107820d04d6)))) (q (q (q (w 0x19141fd45338142 0x13b628784ec8df7 0x53a27cc50109f1 0x6460f981f10322) (w 0x14cc287c0a10d25 0x13ce29284f28a67 0x4ec0cf809d02c9 0x83a0cfc20b041a)) (q (w 0x13ba1dac341076a 0x57c10544ef8a02 0x31e063823a8a03 0x7da11dc2870415) (w 0x116431e4525802e 0x1bf602f80ec8d27 0xa3a37fc05d00dd 0x5fc139428f852a))) (q (q (w 0x1c060d4820a82ff 0x1c0e221829508ca 0x75c32181a5041d 0x1c161cd83aa834b) (w 0xcfa369c6d303e5 0x134c268470786f6 0x1c2619583fe89a3 0xeb2321c28f0c85)) (q (w 0x70c293470b8736 0xc7e030831e8e1b 0x98e0eb870304c5 0x143a381c6850745) (w 0x68c35e450f83f2 0xf8c36582a88e1f 0x126e269849a8553 0x134e2f482530ac9))))) (q (q (q (q (w 0x1c4630b82530ad5 0x2660eb80990cc9 0x77a0b1c13b02c5 0xf6c1fb41df827a) (w 0x59609d816487ef 0x53a1f5c3d907d5 0x8e403c414f8272 0x26610b809880f3)) (q (w 0xb6a0aec13302b9 0x29c336423985a2 0x1996110868c85b7 0x1462336c2190ded) (w 0x10943594519823a 0x12ee21284ba8def 0x14ca154c4210551 0x1224000453383f2))) (q (q (w 0x122625481728003 0xbf20b9c4ab02e5 0x139424b42fd89b2 0x12a628a84d4892f) (w 0x5ca244c5150911 0x137424c41738a2e 0x626e80008933 0x3a255c5b70609)) (q (w 0x4fc1ce44d58b6e 0x1e609e8078873b 0x3a26cc12f001d 0x4fc00744dd8b6a) (w 0x14562d6800e89cb 0x3a28bc5a5001d 0x16fc00745b78b3e 0x166e2cd800e8e27)))) (q (q (q (w 0x3a38ac5b1001d 0x16a400747178a86 0x1c6e2cb800e8e33 0x1a2a38ec561001d) (w 0x524378468b884a 0x1c7e34082ac8de3 0x792390c1490749 0x53a258c1490962)) (q (w 0x5e0f986d3002e 0x109428d84eb0961 0x1c8e31c83048963 0x103426484eb0741) (w 0x5241f186c3055a 0x24c00746c3884a 0x1bbc0f24725813a 0x148c28e848f09da))) (q (q (w 0x108c0a483e3089a 0x1a5621086948ddf 0x111c369827303e1 0xa3c1064727882a) (w 0x10bc28682a68e53 0x7141f187088e57 0x1a0634086408e13 0x1cb612682530ac5)) (q (w 0x1cbe20d841d0c59 0x1cc62c2827b0bb5 0x119c234818d0e1d 0xe2c14582cd0592) (w 0x12dc27783a08593 0x109437781e5081a 0x1b0a166c3e30292 0x42c361c1c1049a))))))) (q (q (q (q (q (q (w 0x1bbc20782cc8e1f 0x1b2e36582ac8ddf 0x1cce0e083e30842 0x192c1d0840d0895) (w 0xfaa39ac42109d6 0x42c39947378326 0x1cee22184668e73 0x61a39ec1d903e1)) (q (w 0xbf20e3c1c9038e 0x1c1217ec323064e 0x764063432782b2 0x4cc098816a818f) (w 0x76c051807a8e0b 0x1cf40e3407b818a 0xb841e1473d8582 0x2a4142820c8e7f))) (q (q (w 0x179c2c881d7042a 0x1d062528510850b 0x1cea3a1c38b0e75 0x1d16238838b0516) (w 0xcf23a3c01d05ad 0x5641d647498716 0x1d3616e86468e97 0x18543a6835f0e45)) (q (w 0x1c23a7c34b0692 0x1cea3a8c04f0086 0xf437f475388e2 0x4dc1d085aa8dff) (w 0x76c20c47558262 0x1d661f1839e8eaf 0x1d6e16986010c12 0xf441eb844d0c75)))) (q (q (q (w 0x1224262825a8ebb 0x115422583d70466 0x12261c4834284b7 0x91c262c441089d) (w 0x1d4437f8678848f 0xcc41b087228dff 0x185403dc07b0dfe 0x3dc2ba85910692)) (q (w 0x14e40d780ef0202 0x1c8a37fc34b0386 0x15d43a8c3610e9a 0x1d5c33c475f8c2a) (w 0xcf417082e3073a 0x122c17e839106de 0x112c123843d087e 0x181c31c86370b72))) (q (q (w 0x91e315842107c6 0x198416d80a30cf1 0xe7a330c2d50b22 0xb8431987578736) (w 0x1d8e1b7833c8ec3 0x1c8e19e83830e45 0x147427687610e9a 0x1bfc210824709db)) (q (w 0xf8c0d981bb0ebe 0xd2430a82d50c56 0x91e1a5874f0c7e 0x13ac32586c90895) (w 0xf8c12384df0a3b 0xd2c31f862b0842 0x54c12d42478e9e 0x129c39a816f028a))))) (q (q (q (q (w 0x185428284fb0072 0x1cf41f6807b07f6 0xa2c1c5846708d6 0x16ec0f0844b087a) (w 0x10841f186390b72 0x15d42fc82670c56 0x1984194861480f7 0x1ec28f84ff07fe)) (q (w 0x17e42c88539050a 0x40408580f70212 0x91c31f83e301de 0x1ee1a5874f0c56) (w 0x101c1f8815509ed 0x1d8c1c840f7881a 0x140c27584e30ec2 0x1c8a084c3ff09f6))) (q (q (w 0x122c07b863305c2 0x181c31b85b905fa 0x15d412c81090e9a 0x112c21f82330ea2) (w 0x13b421083e308aa 0xf8c03d83490c2a 0xd2c31f862b0842 0x19aa03dc2470e9e)) (q (w 0x75c11740f788e2 0xcf2084c1f703ea 0xf541d0415585c2 0x4cc098816c8467) (w 0x96612184c4848f 0x1442011c0230759 0x84011425b89de 0x8e1c585928043)))) (q (q (q (w 0x5b2142c27503f9 0x109c38544ed8072 0x8ce1e882328a07 0x3a29cc6c90899) (w 0x1d040b84661803a 0x198609c86608d93 0xaaa37fc5f70609 0x22c100427d84fa)) (q (w 0x1c8e3a686fe8e17 0x1c8a288c4f90a21 0x6e4257472386c2 0x128c0b741b18362) (w 0x76c0c841b98556 0x2ac1a0419185aa 0xc9a39ec2e30947 0x13cc0b747418856))) (q (q (w 0x1d4634c839e8e9f 0xe6c19383090759 0xb5a184c1590856 0xbc056475f800a) (w 0x1d7c3b0c33f067a 0x1d963a381f48ec7 0xa9a32ac2530ca9 0x1b441d146bf8d7e)) (q (w 0x4c409b82470ecf 0x9ec1c585888ed3 0x160e1c585828ed7 0x10ac0ac874f0759) (w 0x11b4335474f8736 0x2ac33086ae8edb 0x10e43af83c7076a 0x1cea3b7c21903ae)))))) (q (q (q (q (q (w 0xf8c1ff477188da 0xc1418b846a8ee7 0x1c443b28361082a 0x1dc430b8739047a) (w 0x1d9619e86130c1a 0x1a23bac30d066d 0x1dd43b280e501c2 0xcf4053800f0036)) (q (w 0xe3c057833f0ec6 0x1dbc3af85ed0b4a 0xc12053c2cf0066 0x3963098383070e) (w 0x1ce2053c349014e 0xd84167c6170e22 0x183c17283050816 0x183419e82d90e9e))) (q (q (w 0x3942ed81c10c26 0xd242f6876f014e 0xf7c23140a780f6 0x4f409c81ee81cb) (w 0x3961ed80e48e23 0x10da3b1c41503e5 0x11d403d87658446 0x10da053c07b014e)) (q (w 0xb74182476f88ea 0x163c3a686768eef 0x10ac3a547798aba 0x1df612987388ef7) (w 0x1de43be846d0b25 0x19da3bfc5810b12 0x13223c0c5650bca 0x7041f182ab0a3a)))) (q (q (q (w 0x159a3c1c27b0842 0x18f433b47238e46 0x19dc2b747858aee 0x1e143c187878c52) (w 0x11b43a687810e46 0x29c3bf82190f13 0x12f40ff478b80f6 0x1df42f4478d898e)) (q (w 0xf023c7c5d70bbe 0x1e46170815508ba 0x1e4431a877d0c49 0x12f40fd815102b2) (w 0x9ec0e082ab098e 0xc123bec08b08da 0xbc00781db0d36 0x55419f833d073a))) (q (q (w 0x1bfa3c9c2d506de 0x17d42f582fd06a2 0x103c203870a86a3 0x192c39a844b02ce) (w 0xe4427384df0986 0x6ec245879306a2 0x17dc2cf85f50b3a 0x9fc2f883e30842)) (q (w 0x167c3c941678502 0x1e442f941bb8bee 0xe42273c15102b2 0x1b6a2cfc3ff0d9a) (w 0xd4424581450e6a 0xa040b381bb0b3e 0xf8c2fa859d04fe 0x147425f41678be2))))) (q (q (q (q (w 0xf8c273816703f6 0x1df42f885fb0842 0x11b43a6878f0116 0x1e2c3bf82190862) (w 0x7d20b3c07b014e 0x1ccc09e8139047a 0x16dc3898515001e 0x28e19f82d50146)) (q (w 0x1b2a0ddc43f0895 0x1b2a13fc25107ce 0xa0621083e304a6 0xe2c16d846d0145) (w 0x59c03d80a706a3 0x11b43c7878882cf 0x112e2bf80a700f6 0x1d3a273c7890ef1))) (q (q (w 0xf741ce457f8386 0xcf4272845a873b 0x75c39e82f10df2 0x59c21c844b05aa) (w 0x1ec1a880a700f6 0x564374444b814e 0x18d4272c27b08b7 0x12f40fd46cd8b26)) (q (w 0x18943b584c702b2 0x1b341298281055a 0x22437f846d0382 0xf1419e83410706) (w 0x139c178874d0872 0x112c0fc83510872 0x59e053807b02ce 0x17943c0840b0f1d)))) (q (q (q (w 0x1e0c3bc43518e9a 0x1b32140c1c10502 0xc12205c5930116 0xd7c0f6876d07b2) (w 0xe7421b84430832 0x13920f6c433078a 0xa042c486250116 0xa061e281c10816)) (q (w 0x28e1c582db0145 0xb6e19e83830dfd 0x28c14082f10e9a 0x8643a6835103da) (w 0xfda051c433086e 0x2240fd41ed8356 0x1ec0b380a28503 0x2ac1a140a3814e))) (q (q (w 0x88c3b7416785c6 0x28e03d80a305c7 0xb8c08581010e45 0x1ee03d80a70146) (w 0x11b410c82630cd9 0x29e14d846a8147 0x9f2080c2f10679 0xfa41cf41b5836a)) (q (w 0xd2430a427d8842 0xe0c19e43518696 0x102e126844c87d3 0xecc225c31705d5) (w 0x19b603a80ce89cf 0x1be2366c473086d 0x9940c546db85c2 0x53a0c5c4770512)))))))) (q (q (q (q (q (q (q (w 0x28405d4723803a 0x1dae27384628e9f 0x11523bcc02905d5 0x109412683e30ea2) (w 0x1df63ba806a8ea3 0xcfa3bfc45f0421 0xee40b247818142 0x1b720d4c0310352)) (q (w 0x10406043b988e2 0x1e2623d84368f07 0x1e2e18b83b307ed 0xbaa3c7c32d07fd) (w 0x27c05e4791862a 0x1a6634c84548f27 0x1e5605d80250181 0x7406082bf03ed))) (q (q (w 0xb540a742bf8032 0x7cc369814e8f2f 0xeec10283bc8f33 0x1c060d58700877b) (w 0x1d661cd84210eb1 0x11a423387010d79 0xe6c1d04701851e 0x4cc09a81fc8f37)) (q (w 0x1e7e12686ee8f3b 0x7dc0f881db0cc1 0x10bc12d839e8f43 0x1e8e1f182d3083a) (w 0xeea3d2c4290c02 0xc121ddc3f305be 0xd1c2fe86050e9a 0x1ea60e282aa8f4f)))) (q (q (q (w 0x18223d5c37f08d1 0x45c05d47ad86ca 0x1ace16986b28f5f 0x1d2a3d8c50b085d) (w 0x1762168c2d305a2 0x180a3a5c6090f4a 0x1bac27847a5878a 0xcce19983968dd7)) (q (w 0x7a43d9c48f09e1 0xcfc18a83408f6b 0x1ee608a869e8f6f 0x10ca3ddc227086d) (w 0x89c3b747bd878a 0x1f060f082288f7f 0xb423e1c2e50c8d 0x1e3415347c58856))) (q (q (w 0x17140ac86e28f1b 0x10ac11382250bd6 0x93437786008f8f 0x1804210875a8f93) (w 0x1f3623e87ba8f97 0xb423e7c4730865 0x1ed2168c75b0d0a 0xcfa3dac6b30292)) (q (w 0xaaa017c33d005e 0x10ca3e8c27b01fa 0xb41a047d388ea 0x70419486a28fab) (w 0xf141cf85fd09d6 0x1a8e21083e305a6 0x7b623181ed08cd 0x1824300842105a1))))) (q (q (q (q (w 0x2e416180bc85a3 0x10bc28883a88587 0x1f5e0f0822a8a23 0x1ad23ecc1d103cd) (w 0x181418247db812a 0x1f76284842e8c0b 0x18043d684290f45 0xc4423447a38bb2)) (q (w 0xb9437a47df861e 0x1f8621086008deb 0x1b323f1c2250d99 0x11243ad47e58446) (w 0xab426484eb0fc2 0x3fc3d681c104a6 0x8942a582230bd6 0x1d6c1b385688eb7))) (q (q (w 0x152c11385ea8eb7 0xd9c2b480810496 0x13c43da848f03ca 0x74437b84250292) (w 0xb4c300875b0b8a 0x10dc3d186070bb2 0x181c23987a30c0e 0xb443d2475b8f46)) (q (w 0x1e8e3e5860885a3 0x8942e286f70c01 0xb4c1a4854b086e 0xb4e277875b0bfe) (w 0x17f41e287c50c05 0xb4e2ec84f905a6 0x152a359c4250d65 0x17fc11287a580f6)))) (q (q (q (w 0x17143d6c4370eb6 0x1f1427a84eb0d66 0x17641e286030c02 0xcfc3e3858289eb) (w 0x2241a4854b086e 0x130421581590402 0x17fc27a85fd05a6 0x1eb42e281d10eb6)) (q (w 0xdac2b445838bb2 0x17ac351824b0c12 0x7941a4854b0f76 0x180c3008149084a) (w 0x1eb42e281d10b06 0x17f416984b70bb2 0x10cc3ad85ff09ea 0x79227ac47505a7))) (q (q (w 0x10ac3014569849a 0xb4a168c2d1078a 0x1f242f5458388da 0x13d62c1860909ea) (w 0x1e94373846d05a1 0xb4c3ad85ff0bb2 0x1a62168c4f50b8a 0x18243d183e30842)) (q (w 0xc3d0823d08ae 0xd242a5822505ae 0x17fc30082d10bfa 0x13d42e282d30eb6) (w 0x17fc1af87a685a3 0x1d2c16886070eb6 0xcf2168c2d10c0e 0x9d415242d385d6)))))) (q (q (q (q (q (w 0x13d6236843688af 0x1c1a2c1c2870421 0x1c9432145d98142 0x17ae0f986d3003a) (w 0x18122fec0190179 0xcfc1a0831506aa 0x2f218ac2d10142 0xa5c1094017802e)) (q (w 0x31e14880c68bff 0x14aa18fc331063d 0x1aa2198c10d01fa 0x10040ff46018216) (w 0x46c1644401880a 0x155c18242c988ee 0x180e1978304880b 0x18160d6831d07ed))) (q (q (w 0x108c09881350ad1 0x4740e2852c8ad3 0x28a303c24b0abe 0x1b32051c12f0b66) (w 0x1ce42d546998432 0x7c411e86990b4e 0x86405185bd03ae 0x167410c876e8147)) (q (w 0x86421b40a38146 0x1aa61f183a08d47 0x75c2d9812f0bd5 0x28e05185410432) (w 0xf8c38286d10ea9 0x4be2d581c10842 0x13b6098813309d9 0x17ae12980f30e55)))) (q (q (q (w 0x1c12359c1d70f31 0xbc437c46d18382 0x1c9439e84d88e4b 0x85c2a0834d0b46) (w 0xb5405185b90d66 0x1acc05183cc8d67 0x6940508540879b 0x29416a84d88d67)) (q (w 0x16e41a685a30156 0x1acc0d287258146 0x1ce620e85aa8d67 0xf04170834d0b45) (w 0x1acc10b8541079a 0x1d2e05185b902be 0x1d2c0d587250425 0x85c2a081d702be))) (q (q (w 0xdec2d3415f8d66 0xb641a587250686 0x1c1424f8683075a 0x167409b81330382) (w 0x109c10b8541042a 0x57c2d780a30b72 0x284334415f8d66 0xb8428185ae8357)) (q (w 0x1c0c1d6c13305b2 0x107409b813105f6 0x85c05080bc85f7 0x169c1a58541093f) (w 0x28c2dc82fb066a 0x13cc12342fb879a 0x10c26c86f9075a 0x16e417d8033007a))))) (q (q (q (q (w 0x1cf4024403d8146 0x1b6c0b2404385aa 0x11401f820f09b2 0x75c02182170142) (w 0xd43b4404382be 0x14b4021849f0a82 0x16e42d5841d007a 0xe4c05d403d8146)) (q (w 0x150410b80a1067e 0x168c1a3834d0b4e 0xf605185b9007a 0x13ac2d5841d0745) (w 0x89403d85408087 0x28e11284368093 0xd942d38049086d 0x169c1a585408093))) (q (q (w 0x57e02485b906ca 0x130417dc4a50da1 0x9ec3a18578866b 0x167419a879d04ea) (w 0x16e4214815f0442 0x57e01e85990092 0x16642148739085d 0x1242dc8335807a)) (q (w 0x167413482c68727 0x57c38286d1035e 0x130c3ce8275094e 0x16e421483930a26) (w 0x12601e85990092 0x16e419a80430a15 0x12409b813108da 0x12609785bc8087)))) (q (q (q (w 0x88c097c59d0086 0x1d52097c12f0ede 0xf8c0afc42f04b6 0xf42cc84290b56) (w 0x16e402185bd0836 0xf8c3aa403d825e 0x4c41d140438b56 0xf42ca8423026e)) (q (w 0x302097c5ab09d6 0x15a42ca425b8066 0x108c02142c7807a 0x19da021c03d0b2a) (w 0x108c21743358b66 0x10ba1c9c03d0b2a 0x8743b743cd883e 0x13ce34585aa893f))) (q (q (w 0x169c1a4874d0b45 0x2042af833506ce 0x16aa19ac03d0b2a 0x4d419a81e9084a) (w 0xcd601e85950262 0x1e6c21583f9064d 0x16642d585af084a 0x1e24219821d078a)) (q (w 0xf42ca813108f6 0x16f2193c1c10b3a 0x13b42d183270086 0x129425986830e0a) (w 0xc9e19a84b709de 0x13ca19ac2270f11 0x157c19a859d0496 0x165409a813306d6))))))) (q (q (q (q (q (q (w 0x1241938541007a 0x1243df859c8093 0xc12024c3270a82 0x25433443278b66) (w 0x1664214820089db 0x4d409980890142 0x16e2279c0490b72 0x169a281c049068e)) (q (w 0x140e281852d86ca 0x168a2b4c36b0abd 0xd942d3834705aa 0xb2a2bcc0490b72) (w 0x6bc14f859d023e 0x57a14fc275047a 0x165402485b9083e 0xd2c296415f807a))) (q (q (w 0x168a296c0490b72 0x13cc281c5030cd2 0x4d40f484b3097a 0x1242dc841f0262) (w 0x14b42a0803d0b2a 0x2542bc84d88a5b 0x15a226cc503013e 0x14b426c85410102)) (q (w 0xc9a26cc03d0b2a 0xfb42318383070e 0x4cc28486830756 0x1242dc8427026e) (w 0x165420f842f0886 0x1242dc8427007a 0x4de2de84d90b5e 0x15042d184f30cd1)))) (q (q (q (w 0x1242dc834b068e 0x5a414f879c864f 0x2ec019821b0b32 0x4c409984f30172) (w 0x4dc12b855f0246 0x10ba091c03d0b2a 0x142c19385af084e 0x165420f812f097e)) (q (w 0x1242dc8137007a 0x16e41c98136825f 0x17642cc41698092 0xa7e02485b90852) (w 0xb1c0f281230b39 0x144c26184a7091e 0x4c409a829f02d2 0x165402485b9083e))) (q (q (w 0x4bc2d38137007a 0x5a61bd833c8247 0x10c2748683075a 0x1242dc81370b56) (w 0xd342d1812f0b4e 0x1242dc81230a82 0x48e17d84b68087 0x11dc2ce82c70b79)) (q (w 0x1672097c04308de 0x10c23b812f0246 0x15040d585a28247 0x48c2d3834b068e) (w 0x109c2d784290b32 0x1672091c0490b72 0x13cc16180b90c0e 0x794099816b0986))))) (q (q (q (q (w 0x123c25382470066 0x10c091842f0a26 0x4d402485b9083e 0x10e098803d0b2a) (w 0x16ac0af83e30b79 0x1504040855f06d6 0x144c24781e90086 0x107c0988135085e)) (q (w 0xf42ca80490b72 0xc542a5403d8246 0x12621287208087 0x642091c4430e4d) (w 0x3e40da412f801a 0x4ce08286548263 0x1bc209ac4290d01 0x108429c4137884a))) (q (q (w 0x6460de827e82bf 0x1bda0dac221057d 0x8428341bd8736 0x7940cc823100e6) (w 0x1ac4100816b03d2 0x74426184a7091e 0x8601e81590856 0x840b5818903c9)) (q (w 0x5640e884a7091e 0xe6c21287668043 0x4c0f441898292 0xb440e8848f0042) (w 0xfe41d0401383f2 0x5ac010c01309e2 0x564212818902da 0x1d041e981490736)))) (q (q (q (w 0xf4c21280208313 0x5640b6816b0e82 0x18a418240218736 0x66604a80ba82d7) (w 0x1bca118c1290181 0x1aaa123c3c307b6 0x13ac09b427f88da 0x940148342826f)) (q (w 0xa7e1708374804b 0x121215fc03d0901 0xf400042c3807a 0xb1e01e84ae8003) (w 0x12b217dc03d0915 0xf40b94315807a 0xc9e01e84d682e7 0xb1a01ec03d0361))) (q (q (w 0x8241e041b18002 0xf1432c866905c2 0xe4e13f85e886eb 0xc121d5c32907f9) (w 0x9dc01e43ad8c3e 0x101201ec2a7055a 0xee439d83550636 0xe1c202427788e2)) (q (w 0xee623886ab06aa 0x1d821fcc4710ec9 0xee423081ef03b6 0xa2c13480f70326) (w 0x150c13b8289050e 0x1c3427b41938aae 0x154c036839b02b2 0x10141f98311063a)))))) (q (q (q (q (q (w 0x10a40c982b706be 0xee41f683f90ab2 0x151c0c781950aa2 0xf8413b82870512) (w 0x150c2ab826901ee 0x63e052833e81ef 0x6920c9c14903d1 0x1440334195842e)) (q (w 0x19020d2c041038e 0x71e13d81ff0cde 0x7be15d82b5086d 0x19a413bc3470c25) (w 0x144c26181ff0112 0x107c0e88429085e 0x18e413a82870bca 0xc0c18083ad03de))) (q (q (w 0xf641ef8458863b 0x77c03b87068773 0xf7c20c8287030a 0xc7618e81e107ba) (w 0x1e821fcc1490c51 0x1c8c0fb44598f2a 0x174415a82b102f6 0xad422c431d863a)) (q (w 0x5ba158c2b10572 0x1ac426084a504b6 0x109c14385e502b2 0xae415a8275035e) (w 0xac42e8831d0c62 0x6bc21b8638835f 0x1ac20d7c2bb056a 0xdec072425b82b2)))) (q (q (q (w 0xaec1a5861f01cb 0xc0418181af080a 0x6bc0f78638835f 0xac61f38326835f) (w 0x119215ac47508c9 0xae61ef83db035e 0x184c023c0470181 0xeb41a583470aae)) (q (w 0xb041628477039a 0x5ec15a86390572 0xc040c083db07be 0x5ba0d7c1af0606) (w 0x11ec1dc416f82b2 0xad637583a0839b 0x75c1ee83df0831 0xaee03d85d08573))) (q (q (w 0xb0631e836b0ae5 0x9a0b0c02d02c1 0x86c3a74027805a 0x6040bd81ca805b) (w 0x25405e41af835e 0x75c10b8798858b 0xee60fb85d0863b 0xb06125824d0581)) (q (w 0x11aa1f3c38b08d5 0x11661ed83df06f6 0x9d413d83e70b1d 0x13521f3c3db07be) (w 0xa9223dc2c50f26 0xfe40f244818cce 0x75c2e8841f07f3 0x9d41508213039e))))) (q (q (q (q (w 0x121620e842e8543 0xbe618082f9066d 0x131c0b780b10555 0x7ec26084bd094a) (w 0x93434940b182b2 0x5be1ec83df047a 0x122e20f82b90ba1 0xa6a23dc2d508f5)) (q (w 0x6041bd84590f02 0x128a22cc651030a 0x58e0b281630062 0xbaa256c0310fa9) (w 0x1a140c440318062 0xf8c0c4c1490f36 0x174431484af8846 0xf7c1c08462897f))) (q (q (w 0xfc26a44d787b6 0x89425f85e489b3 0xef43188439043e 0x196c31e83dd07b6) (w 0xef4239861e877b 0x1ec30f43bd8866 0x10cc1de855708e6 0x12fc38785d0897f)) (q (w 0x11cc30f865b0c7a 0x155c3e985f70866 0x14da1dec629077a 0x11e077810d008e) (w 0xaee314870f0575 0x12fe0a0823d03ed 0x17dc15d84f50c79 0x12fc15a44e98ede)))) (q (q (q (w 0x7041f381590552 0x17441f184210736 0x75c00b42a98d86 0x174415485e50142) (w 0xf14318863d0d86 0x155c02383bd0c52 0x13d43b785f709d2 0x39c06b806c802f)) (q (w 0x11b436e827f0cd6 0x11e0d783d907b6 0x8f412681410771 0x13ec32584550e6a) (w 0x18f421083e307fe 0x14dc2c78573008e 0x3bc08680fd020a 0xcdc3b785f70382))) (q (q (w 0x184c1948301071e 0xdbc0534047802e 0x10642e8859f03ae 0x18f432883e30d86) (w 0xf6c1ef804709ea 0x7041ee81850302 0x184c194876f0bee 0x18a42748557002e)) (q (w 0x11e23984d6802f 0x5e00b86cd0c3d 0x464036c09b0175 0x1bc178804c814f) (w 0x18c1a0805705f2 0x2403b836d01b2 0x106403c81df000a 0xc040c2818102f6))))))))) (q (q (q (q (q (q (q (q (w 0xadc0d783dd0606 0x89c10e828b0446 0x10c423282af039a 0xf6c1ef83bd002e) (w 0x13ac1f18048809b 0x10c4072804c80af 0x9c2026c3bd002e 0x6140bd836b00f6)) (q (w 0x10c41ec866b009a 0x9c203cc3bd002e 0x11c1b4829b0432 0x5ec33580790c3e) (w 0x11941ec81850302 0xf7c1de80170862 0x18f203cc04d07b6 0x1342fb80790576))) (q (q (w 0x1744361862881af 0x163c14d80f50432 0x18f406b861f008e 0x11940c2818100f2) (w 0xf7c1de80170862 0x11e02685f707b6 0x1e60a4842503c9 0xa94264851b0c52)) (q (w 0x17440e0816f03a2 0x155c10f82250bca 0x9d402685f7008e 0x10c41ed83df08ca) (w 0x1aa200bc3bd002e 0x11e211839b0292 0xb0a026c2b90bc9 0x174206bc31502ae)))) (q (q (q (w 0x7043cf80b1009a 0x22413a85f70c62 0x18a4235847702aa 0x184c072837b067e) (w 0x155c1ed83df069a 0x5c31c83650c7a 0x5c31c834b0c3e 0x94c320404d8aae)) (q (w 0x39e0e084568163 0x11620b7c4bd0fb9 0x187c02680e508ee 0x144c24783f881cb) (w 0x70415082ac835f 0x134050818102c6 0x10bc289848f09a2 0x18e42458631084e))) (q (q (w 0xd1c3098669002e 0x28407280170c72 0x14da0e6c5f7009a 0xa9c0df80ef0d3e) (w 0x10bc28984d1054a 0x184c3348631084e 0x28424580e5068e 0x5c31c85f7009a)) (q (w 0x1a4434f41cd839a 0x6fc07780fd0a6e 0x144c26882a5054e 0xb54314841d085e) (w 0x39402683470c26 0x7342f283e70852 0x7362fb80170c72 0x12b430982e102c9))))) (q (q (q (q (w 0x86c10883470682 0x5c31c81810142 0x9c60e680e5009a 0x11ac318833b0785) (w 0x2240b0820102b2 0xf740c083db07be 0x5c31c85e50852 0x11ec09784d882c3)) (q (w 0xa861a3861305aa 0x6be0e881af085d 0x47c26a80cd0fb5 0x2ec01f8045022e) (w 0x8841818185017a 0xa8431c4117809a 0x73411080e5002e 0x10a40d74185809a))) (q (q (w 0x6be00b8639083e 0x6bc2f2828704e1 0x6160c285d1039a 0x5440ac873f0c61) (w 0x1b520d7c3dd07b6 0x184c0d781fd0f2e 0x10a4072817b068e 0x17941f380170c72)) (q (w 0x8f428984c30572 0x12120bdc5d1030a 0xae42f286290852 0x174400b863902f6) (w 0x5ee0c285f70582 0x5c31c811704ed 0x7da08bc17b01ca 0x27c04a84d5003a)))) (q (q (q (w 0x8f40268221022e 0x160a08bc17b030a 0x73602681858436 0x5241cd801302d9) (w 0x129c34186290027 0x17942898509035e 0x58c21381cd085e 0xd1c30986690c62)) (q (w 0x5ec07283cf0302 0x18e408b85d1083e 0x9d40b040e5802e 0x1794214808903fe) (w 0x5c31c804d0142 0x179421481d102de 0x107c02680e50142 0x5c31c81170ba2))) (q (q (w 0x13608687a8802f 0x396185830707f9 0x59208bc46f0e75 0x586076802b034e) (w 0x58e2b285ff0ab9 0x78a0b6c4410899 0x156a0b7c1490496 0x5ee2a7853d06d2)) (q (w 0x83a0c0c03f0e25 0x90c0b641af842e 0x151407b855a82db 0x156c10b85e881ef) (w 0x6be0eb81ae839b 0x1572015c02b02c9 0x11bc2f742438232 0x5641d7427188e2)))))) (q (q (q (q (q (w 0xa8610d823a84ef 0x61a144c0170511 0x5c1304187802e 0x97e00b825e84c3) (w 0x98a147c017051d 0x5c3214263802e 0xabe00b87288553 0x62a15cc0170609)) (q (w 0x5c3bb418b802e 0xb0600b87008577 0x692161c0170c05 0x8842a34017802e) (w 0x24438941a5842a 0x159404c855c8123 0xc060e083fe85f3 0x2c09d82a10b35))) (q (q (w 0xa86006813d000e 0x1152181c299030d 0x41c2944305849a 0x4f409c81f2860f) (w 0xc561cd83a28617 0x15b21b4c3ed08d1 0xe92087c10f0486 0xa340c3424387c6)) (q (w 0xe341d6428d8526 0xfc41fe4293870a 0xa3424381868747 0x15602a80d8874b) (w 0x31e0c386bd018d 0x1db21d7c4d10a09 0xf9415843b987d6 0xd761ae82b88563)))) (q (q (q (w 0xaaa1dec3af0555 0x25c04841b7836e 0x25e135800e8123 0x1cea135c3c50869) (w 0xf3e22184650636 0xf66111821d0b81 0xc0a1edc0ff0ad9 0x1bec3cd42918522)) (q (w 0x1a40d081ca8607 0x1914180406980e2 0x50e0a181e48343 0x1f621eec0ff0cf9) (w 0x106c21743df883e 0x96e215825a87cb 0x90a13bc42b04ed 0x98406342438842))) (q (q (w 0xf9e211840a818f 0x5a182c4230609 0xf441584017800e 0x860a480208563) (w 0x62200bc125002d 0x12940104189884a 0x105410943eb8d06 0xa3437e83a487f3)) (q (w 0xe341f9831e851b 0x32606480e8863f 0x3a6082810b0a79 0x57209bc51b026d) (w 0x66c0b9849d003e 0x10da0aec23f0492 0x1840764173843a 0x90412782c680c3))))) (q (q (q (q (w 0x64e2128192847f 0xae2120c3110785 0x124c043424986be 0x302043c043057e) (w 0x120403c422b8456 0xafe0e88078849f 0xc4611382250b85 0x130425284f90041)) (q (w 0x4f409f84188043 0x175c1258564874b 0xffe1e3865a87fb 0x102e0ba81790535) (w 0xeb221ac35f0809 0x2041ef445786be 0xf3e1e783ac87bf 0x11660ac80210401))) (q (q (w 0x8cc25381590025 0x8fc01e40138292 0xf413c81b6807b 0x6de0c681ca807b) (w 0x1c7a0e5c7110b2d 0x6843cd423f8382 0xab433380788343 0x120a232c1050496)) (q (w 0x6a41a2446f8962 0x6a6233846907f2 0x15521fcc6c10c75 0x1b4c15480a100f6) (w 0x1b3430e81d70b6a 0x1f0c15c447b8432 0x1e7c3b785f48903 0x87c27a863b0c4e)))) (q (q (q (w 0x18441bd81548907 0x12161a5834d0c3a 0x1c1c30883470c39 0x12142aa80a10356) (w 0x120c23d85ce8357 0x17d43a885ce88f7 0xd9424f86a30c76 0x18dc1ea84730c4e)) (q (w 0x11743de44838356 0x18441bac15506ea 0x1554241861d0692 0x18bc0d5863708f6) (w 0x52418141ab8bc6 0x173c31381c1084a 0x18dc24f85f500f6 0xc0e1e983d10696))) (q (q (w 0x8cc277851f07cd 0x10841eb83d10292 0x59422f81668467 0x173c0d781950dae) (w 0x10dc24f85f50466 0x18ec05083a70c4e 0x842119c21f09ea 0x1edc22f83410062)) (q (w 0x87c1198781086e 0x2f2119c0a1074e 0x107c28843e7808a 0xf541e982170b9e) (w 0xf3222ec4270bc6 0x75c34185cf0a12 0xf541e985330752 0xd0416c8427074e))))))) (q (q (q (q (q (q (w 0xd0416c845d0142 0x155405082330c6e 0x6ae0d585e30606 0x1372119c5d90bc5) (w 0xd34308816705aa 0xc0e1bd818f02cf 0x16343b880f507f1 0xf4438380a9040e)) (q (w 0x8642e7837b07ae 0xc0c31b821d0bea 0x1b340b386368607 0x63c11985550606) (w 0x178c0d5861d06f6 0x1b1c39b876c82cf 0x11f40b9418f84c6 0x6ae1b9839082e7))) (q (q (w 0xe42119c2250969 0xbec15882fd01ca 0x3962e780af0086 0x10fc07282790c99) (w 0x115412c840f080e 0x192c27f84e3089e 0x132426684cf097a 0x7040c882ad098e)) (q (w 0x1ab412981050466 0x89405782270b86 0x39423985c881cb 0x39611285630baa) (w 0x186206bc15301ad 0x1f3c31182338f3e 0x1192131c43101ca 0x28410942798382)))) (q (q (q (w 0xdce1f183fa8607 0xea608380f50a55 0x5c21e6c2dd0679 0x52401c86df032e) (w 0xf4e275875687a3 0xae21e6c3790799 0xde419943d5861a 0xde600180ac8667)) (q (w 0xf5e228840308a9 0x45a1efc25707bd 0x4ac037411786f6 0x4ae18885d280df) (w 0x9ca0a1c2550285 0x145212ac0d3046a 0x132c090842f083a 0x10a413d80fd054e))) (q (q (w 0xfe4328868e87f3 0xfe62cd85b7047a 0x12f40908401085d 0x1b321fdc4c70996) (w 0x4fc1df4403843e 0xae21dfc2e10276 0xf0a207c3870706 0x16b21e1c13f0276)) (q (w 0x13d42df843f8f3e 0x1c2db830b0e36 0xe92228c00d0016 0x10fc2df84558886) (w 0x1144112871b0b6e 0x10fe00680070016 0x16ea152c24d0549 0xb5a21fc543087e))))) (q (q (q (q (w 0x7d42cb4451800e 0x4e409e823d049a 0x119622283a488bb 0x10bc203845d0899) (w 0x13ec27e864b0242 0x14541f181c106e6 0x106c0058007001a 0x2c003800d0b6e)) (q (w 0x15ec34881ea86e7 0xc0c2cd827b03d7 0x1c09d813d04ea 0x7aa226c00b001a) (w 0x45c2d441eb800e 0x134415580fd0536 0x7e4214842f0a26 0x1c2db818302fa))) (q (q (w 0xa6e06d800b001a 0xc0c05084610685 0x4f40f5829b0b36 0x342db844d0276) (w 0x70420e800b000e 0xdcc2df82e10a2a 0x1c00685b707da 0x7ae22885b10016)) (q (w 0x11440f582e10785 0x1a5428a41eb8b62 0xa6e0058007001a 0x2843c087910681) (w 0x142c27581bc8607 0x7ac20f8427085e 0xd9c13941bd8b5a 0x85c1fc85a906ca)))) (q (q (q (w 0x6f42cb81f303ea 0x60c09c813d02ee 0x10fc0058007001a 0x4c28a41bd8a86) (w 0x107c0058007001a 0x142c284868309d6 0x107c215842f0a26 0x7ae18682ea8027)) (q (w 0xe5c1ad832f0955 0xdfc1bb84aa865f 0x16ea197c477065e 0x150c00983738f7e) (w 0x6f42a182a1037a 0x165c13481ca8027 0xa8611081f28397 0x4e409e80130b2e))) (q (q (w 0xe5a009c1bd0a86 0xeaa1e1c47706f6 0x86c28743ab877a 0xfe612b86ee877b) (w 0xd1c2a183730379 0x11d421d43738692 0x4c11385b1078a 0x12aa21dc543037a)) (q (w 0xdcc2d2874d08ca 0x166c10a823a86e7 0x78411181ca842b 0x12cc1f584b68397) (w 0x2041b585608477 0xefa0f4c1d103d2 0x8ec0f443bf878a 0x1c542d684250292)))))) (q (q (q (q (q (w 0x340e5871b077e 0x12bc2df800b000e 0x11f421941cb8e2a 0x72a0f4c3730b52) (w 0x1c6c2cd81e9078a 0x1c21d8223043a 0x16a4366800d0016 0x1f40d841cb86e6)) (q (w 0x50c0ab82450106 0xf4436f826f0326 0x16d42d084a7091e 0x74401c84250292) (w 0x1f4278804880fb 0x16a41b285bf07c6 0x1c5c10e859b06e6 0x1dbc111871b044e))) (q (q (w 0x1c28a81cb0a2e 0x1a1a03ec00b001a 0xcf405681eb0236 0x3fc3654083867e) (w 0x7041b3871d04a6 0x16dc0de83730b52 0x2c003800d00fa 0x16b42df842107c6)) (q (w 0x1f61b985a906ca 0x4f400684290429 0x72e09d800b000e 0x142c325843d0535) (w 0x16fc20d81cb085e 0x34003807d0cf2 0x9cc11e83a50016 0x5de0bb818308aa)))) (q (q (q (w 0x60e09c813d0541 0x4e409e817703e9 0x4f61a685168273 0x4e41b983670b51) (w 0x5de1ad84aa8273 0x4fc09d830d0481 0xf8c32583048277 0x109c21785150a16)) (q (w 0xd342d281550e2a 0x1c6c20f85b7037a 0xdcc2d4837b0272 0x1f433c84550b7e) (w 0x4e6005800d000e 0x2b409fc28708d1 0x5541e6811b07ee 0x5f4005800d065e))) (q (q (w 0x46e23b837b067e 0xbac0418317027d 0x4f2041c47706f6 0x1f433c80af0236) (w 0x4e4005800d000e 0x5da003c3730b52 0x4a41e185b10276 0x4e400385430026)) (q (w 0xa32003c3730b52 0x26c1be400b8152 0x1f6003800e801b 0xf5a08dc79f02d5) (w 0x4ee26481398c96 0x3fc09ec6a707ad 0x1d1c0fb413f84a6 0x192c370807882ef))))) (q (q (q (q (w 0x564101417d8a36 0x108c12686b88397 0x7ae0e082a483d3 0x7de18b831b0685) (w 0xae2101c3610571 0x1d406c421586b6 0x20412b81e280eb 0x33e1ac80ce83c7)) (q (w 0x10ba11fc253047d 0x40c15642418d92 0x8ec03c426f84a6 0x3e43d4423b83a2) (w 0x139c1038468851b 0x1ef4017870702d2 0xa6e366837b08e6 0xae2150c72d0279))) (q (q (w 0x5a41038469062e 0xdec23984450e0e 0x7dc1fb42a58d9a 0x119c2318295040e) (w 0x11cc366829b054a 0xdb20fbc7cf06f6 0xc3c15c42a585fe 0x4ac3b7430586aa)) (q (w 0x4e427d412b8b86 0xc841b383010e5a 0x17542e583e30d12 0xc3e366831106ca) (w 0xa3638483af0519 0x15f209dc13b04dd 0xc3c2b182a101e6 0xd942ea83e306ce)))) (q (q (q (w 0xa8636685cb0622 0xc3e04f80950e35 0x392150c4730541 0x10cc240835f06c2) (w 0x8dc23540e58872 0xae41ab841903be 0xec417283b30676 0xd5432382b8846f)) (q (w 0x28411b831b867a 0x396072830f000a 0xf1a095c42d0255 0xae43a6864705ca) (w 0x1754236843306be 0xf1c14d8228846f 0xa6e21982ed0542 0x10dc15b83d5072d))) (q (q (w 0x11a42318445067a 0x5a2190c47d06f6 0xcbe1bd802f09ce 0x1f3a19dc2b7072d) (w 0x15fa1a1c321065e 0x68c037852f006a 0xfdc16c82f705ea 0x18142e683cd02d2)) (q (w 0x172c1a187cf0f7a 0x1704150854508fa 0x4aa01ac32103ee 0x1f7c1cb406f853a) (w 0x1be03785d28257 0x174c23a840f08d1 0x10cc3c5833c82d3 0xd243de85c683ef)))))))) (q (q (q (q (q (q (q (w 0x68c0fb838707ee 0xd42e4847502d2 0x7bc03785450ba6 0x13c41cf41698ba6) (w 0x106422282b88347 0x68c2618201039e 0x564215842107c6 0x17342e5839d0736)) (q (w 0x171c11b87bd0e9a 0xd42e484750692 0x1bc2a2808b0ba6 0x1bc1ec876e80df) (w 0x34c075406f8ba6 0x11a4165825f035a 0x15f4145838b0226 0x174c23a859700de))) (q (q (w 0xbc43b5406f82d2 0x103c1f48445005e 0x10cc11b844906da 0x174c01a806f08ea) (w 0x1be0a08240806b 0xbaa045c40f067d 0x1722069c3e9005e 0x852089c34706ca)) (q (w 0x1d3415c41698dea 0x106c39681348347 0x73e1868646835b 0x17240f7c35b0572) (w 0x90615e80d883ef 0xcf212fc3e30601 0x7dc1c783050eea 0x7dc177833c83ef)))) (q (q (q (w 0xd7c0d141f7860a 0x2e088800a857b 0xd02088c1f7072d 0x29410742cb85d2) (w 0x64187420f83ba 0xd0417982d685d3 0x13ea174c2e90032 0x108438483e307a6)) (q (w 0xc6428c852f05df 0x112404f82eb054a 0x8dc0fb80e50b9a 0x172c15080350b86) (w 0xc3c2e982d50b8e 0x6b42b140e58636 0x1724093822a835b 0x49e14e842d068e))) (q (q (w 0x37c06e83530185 0xb1c24c800100b6 0x3e4098872b04a2 0x6b406881270a5e) (w 0x126c0ff81d303aa 0xfec21785130986 0x442e785c504f6 0x4620d85c10852)) (q (w 0x44202dc3470cfd 0x1722061c37b08ee 0x170c02d80c3068e 0x26c2be80e50022) (w 0xba4044830f0142 0x4408985d48023 0xb542e3401181ca 0x46045830f0022))))) (q (q (q (q (w 0x172202dc44503d9 0x442a2834b042a 0x1ccc2ea408b8e9a 0x175439685cb057a) (w 0x442a2810b057a 0x3461b082ba8187 0x170c10a85c90186 0x1d3419e808b006a)) (q (w 0x1b34239829a8117 0xd242e980350b92 0x151404585c7069a 0x192c0af40118022) (w 0xbdc3bc403589d6 0x6ea045c7b70682 0xc742f440c38842 0x111c12340dd84f6))) (q (q (w 0x39607a855c81bf 0x4460eb86d3055d 0x44e29a80f90b0d 0x9ba035c06b0259) (w 0x1e7c3154127837e 0x57e1b284568263 0x5a0d6c3810525 0x4a41e1401782f2)) (q (w 0x63e236818e8377 0x37a0a1c4230285 0x10a41fd40df8826 0x4461858110837f) (w 0x4ea0bec42102f9 0x1c147413b84a6 0x5fe0ba817e83a7 0x75621182570ca5)))) (q (q (q (w 0x7b604a809f0e31 0xba0fbc7e30b8d 0x40c3d4422b86f6 0xa7411486cc848f) (w 0x9460f080af03f2 0x10dc05b81ef072d 0x7be1bd8473067e 0x73c1cb426f8ab6)) (q (w 0x11a40e7833a8527 0xd6c15d84e70572 0xcf40178433086e 0xdec23982510bf6) (w 0x384205827284a3 0x1054223839703ea 0x118c2348747039e 0xd9c1ad84e70572))) (q (q (w 0xcf419f802f0202 0x8dc3f2837b08e6 0x9bc12881f90f9e 0xaec19e41018bd2) (w 0x119c2348445065e 0x11cc3e786cd040e 0xdec19f810106f6 0x8de0e886ba8203)) (q (w 0x15da128c01d0d5d 0x1a0c324426f86ce 0xa6e28985090986 0x132150c1190181) (w 0x185a026c42f0a1a 0x602157c34705aa 0x5fc0c34181808a 0x1ad433986d3046a)))))) (q (q (q (q (q (w 0x64048418783b6 0x10401d8712858f 0x27c04a87128077 0xbce32c82d685d3) (w 0x10a4090872f085d 0x7d4397806e85eb 0xcac30b818103b6 0xe04076805900ca)) (q (w 0x1a84123823d04ea 0x124426584290206 0x8842fd81c105ea 0x18fc08c80b90066) (w 0x9bc05781cd044a 0x1ee43af803a8067 0x46405c80330a76 0x22438340338136))) (q (q (w 0x19615581bf00b3 0xcc2c9827b0c7e 0x70411280af039a 0x9ba037c2210bf6) (w 0x8842fd806f01e6 0xce31180330b26 0x18fc13d81c100c9 0x17a2032c5fb0202)) (q (w 0x15dc07980650f02 0x17ec1ad82b906fe 0x2ea032c62306ce 0x188c08c82a1058e) (w 0x62c095406f8066 0xdfc032812908ee 0x188c1ad82b90b7e 0xce03785930066)))) (q (q (q (w 0x2ec060801905d1 0x32c062836c80cb 0xd1c30b406f8d6a 0x89431f80330177) (w 0x602065c065018b 0xcc1c780b900de 0xabc048406f8196 0x89431f803300de)) (q (w 0x1a7c29d406f80ca 0xb5439782e9009a 0x32c037859304f6 0x8942fd863f0852) (w 0x2bc03281cd0442 0x52c00040658066 0xc5401e808d011e 0x130c275857703f6))) (q (q (w 0x144c285811d09a2 0x564026842f0a76 0x18d406e85e90856 0x1cbc334862d063a) (w 0x3bc01986090c76 0x2f409781808003 0x17ec16a8000807b 0xf4112863f0442)) (q (w 0x164c062800180ca 0x19cc06a8186807b 0x4b406a8176809b 0x16fc14e804d0076) (w 0x40328033071e 0xee01e80bd0b26 0xdb402583550049 0xe3c092811f0032))))) (q (q (q (q (w 0x9605e80650066 0xf4012803b0bf5 0xcf2000c5930002 0x18c1aa818d0efa) (w 0x5fc152836d04e6 0x7cc06a81d9025a 0xb5400e801b0f42 0xcc1c7809f05d2)) (q (w 0x19400080b5016e 0xd541598466804b 0x6d41b687a106ae 0x94332809f05d2) (w 0x2d405b8033071e 0x632880650002 0x10e2008c40f0021 0x30c17e4025878e))) (q (q (w 0x19c413e403387c6 0x1daa01dc3e3064a 0xbfc02d403d8862 0x13613480108097) (w 0x44202dc44508cd 0x23c0434065842e 0x1be3c68015011a 0x175c048c5d90bdd)) (q (w 0x10bc2a48429068e 0xb2c03e40b5869a 0x15241a38090816f 0xd6c37f4091869a) (w 0x27c16540b98dea 0x32e0918010818b 0x22416c81590535 0x2d41bd8707067a)))) (q (q (q (w 0x17cc1b285fb0836 0x2442eb84290172 0x12a048c3470bde 0x10ac22c40b58706) (w 0xe0c19f40b983a2 0x2ac052807c81bb 0x446000855a8207 0x188a064c3850191)) (q (w 0xddc02d41238202 0xd241b385dc8257 0x13c424781e30aca 0xf8c00881490742) (w 0x4fc2b2412d8842 0x17742ef83e306ce 0x4b411185d70692 0xedc376412d8bbe))) (q (q (w 0xd9c26985650d2a 0x175c0e083490bba 0x52e22485df0446 0x95c04084bb08a5) (w 0x6060a4842107c6 0x440c083670ac9 0xd242ee41818bbe 0x10340a58181030f)) (q (w 0x1ec114412d825a 0x176c3de80af08ea 0x1f3c2ee414b825a 0x4b42ed83c50296) (w 0x4b432e85e8825b 0x176c1b281868297 0x4b609685e90296 0x17a40a5c35f0901))))))) (q (q (q (q (q (q (w 0x1ab411385d70f3e 0x4b62ef812d0a8e 0x80a0c0c47d04d5 0x97c2eb41878f86) (w 0x62e27a876f0bd2 0x3bc1c884e109fe 0x25400780190182 0xca42ef8007013e)) (q (w 0x4b432c85db0bba 0x19642fe82d6831b 0xf8c1298138837f 0xe4c2b285d709f6) (w 0xecc0c3876f0316 0x6fc0c6836f067a 0x176c2ee83290bbe 0x4e609684390cb2))) (q (q (w 0x176c09c83490a8d 0x1b342ee812d0cb2 0x4e634c812d825a 0x95c0c5c3670acd) (w 0x63621b847d0dde 0x73610f821d0a91 0x4e4008879f031a 0x100c096418d825a)) (q (w 0x1f3a0c6c18d0aa2 0x8740c041d9878a 0x1bbc0ec860c8303 0x159a0f1c01104ae) (w 0x15bc2b5879f0302 0x159a0c0c01103c6 0x2ca0f1c56f0f3e 0x1bb4265849500b2)))) (q (q (q (w 0x20401c81c101fe 0x16437785f080b3 0x6040b981e304ae 0x441b3818d025a) (w 0xd9408040598272 0xa54280405980b2 0x2de08180b68203 0x4e609680a1037d)) (q (w 0x40c05b81dd0769 0x5ce1a485ec816f 0xaac35b815d02e1 0x52426484a10d42) (w 0xdac29e415d8382 0x60203fc07f0303 0x92c0c0418d810a 0x6062a8879f0ab6))) (q (q (w 0x59c1d3815d0962 0x7342a882190022 0x21a0dfc12d043e 0x1e7c2ad818d00fe) (w 0x41410c80110aa2 0x4b410f81cd037e 0x1adc00f817080ff 0x5240c084b10942)) (q (w 0x4403f81c10aa2 0x4b40e6821f0432 0x3a434e853c803f 0x1e7c2ad801f06d6) (w 0x4410f8551039a 0x1db200fc12d0432 0x4dc03fc23d07c2 0x1832043c15d0cfa))))) (q (q (q (q (w 0x15aa043c0870692 0x21c04081378692 0x11b43de817302ce 0x8741d3836b0db2) (w 0x7c09682190022 0x18343cf8616810f 0xdd40b9834902bb 0x864008801f010e)) (q (w 0x1dfa00fc12d043a 0x10dc19f8341040a 0x1522043c01f025a 0x1abc008879f0ede) (w 0x156a0b3c551003a 0x284081816709ea 0x21e00f812d010e 0x572081c07b0021))) (q (q (w 0x441a485ed09ea 0x7c32c808700f6 0x2da00fc01f0ede 0x362043c43904a2) (w 0x127c2f740b7819e 0x4b404380110f3e 0x57602c801f0c32 0x59e125808107b9)) (q (w 0x10dc1b584790ada 0x4e42a7815d0c46 0x186409680870022 0x42043c059003e) (w 0x15b209cc1c108de 0x153c07f815d86d6 0x5c610f821d0bde 0x5c409c824b02b9)))) (q (q (q (w 0x442f7879f0c46 0x18640438219043a 0x7e0968059003e 0x16605984970971) (w 0x9e2043c1db03e9 0x1ecc12140b383a2 0x1472096c1490326 0x4209cc3e30842)) (q (w 0x27c03e415d836a 0x12dc277804882e3 0x744166404980f2 0x6061b3853c82e7) (w 0x4400f817304ae 0x154423e84370446 0x1efc2a741738f9a 0xd942a7417382e6))) (q (q (w 0x5ce0b98123066a 0x4f429380ef0665 0x14f420282530276 0xf8c0e0835b06ce) (w 0xd942ad84730aa2 0x4ee0b9854f0a92 0x1bfa0c6c3f30f55 0x64e239818d0256)) (q (w 0x49e09383af0e11 0xdec3b8811b0245 0x6340c980a30022 0x46e13a84730256) (w 0x443cf87430245 0x161c13a80a30c32 0x46c00f85ef04f6 0x18620c9c1730276)))))) (q (q (q (q (w 0x8cc2f741b58dde 0x14d20dfc46d0246 0x161c0878115024e 0x1864305806d021f) (w 0x6fc00882250cb2 0x161c0c9846d0246 0x7c08d85ef04f6 0xbca08ac13b02e6)) (q (w 0x161c14685350f06 0x186432c860b00da 0xd2036c4f50246 0x14d408e856d04a6) (w 0x43c155828d0992 0x1964305806d01de 0x13d430c812307c6 0xa8c03c406d8382))) (q (q (w 0x93a03cc0f30496 0xf3a087c1c103a2 0x8f41dc83630816 0x36c03c856d021e) (w 0x7c0e881c103f2 0x18643cf812308da 0xfcc1d640798bde 0x15b40d6836304fe)) (q (w 0x1e42c3824f0496 0x70430c879f0246 0x1b4112801103a2 0x45409d801f0bde) (w 0x5c419f406d82e6 0x7fc03980d680f3 0xb4420384410d62 0x1ce22781d103f2)))) (q (w 0x50c0f281e7028e 0x189c25e851b0c96 0x7ac37784c70992 0x440e8824d0846) (w 0xd9409184730146 0x4ec0368115003e 0x1af 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138550613057660),(3,163),(5,67102135271651103913255057),(6,123708346982553),(8,1474612),(9,10939588632),(11,7121222419309793493125),(15,16711999542),(16,1400676115739500597),(17,138553431392286),(18,136904634335416),(19,828754151395762311),(21,126455515504783),(22,106115154313369),(23,1818759),(24,1035941177416278183),(25,1010273924621897149609019056194),(26,1878069771338817596),(29,4612140935870990065712),(30,619045283872143795546133831814),(33,548888),(35,1603350193733673013),(36,486444289120182322),(37,140752925212891),(38,139101174472756),(42,6936754982421794078853),(43,229256563826741),(44,309503145664138288909061881864),(45,140752388317374),(48,67103020796430335752716433),(50,100617461899414),(52,62871226944392128122421384),(53,37222603098597377750967094208105644168),(54,1121523315841433624),(55,1315832450431440257448942230054333931317297173),(57,4237563558627340816701844056769228272232996868),(58,6936696433976968110220),(60,122056059535492),(61,12147499033),(62,9798992004),(63,139104931913789),(65,569520427528222201267415564422),(67,103366241058963),(69,128108540903561),(72,105561237037120),(75,60150848751903525773131908),(76,100617461948569),(81,140754199945369),(83,123707407458457),(88,11806479192865353490461),(89,3726679187791003688989),(90,17181753563),(91,56826376431345803499552908),(92,463926290647785494),(93,1135017065582633057),(97,1711436585126109275),(98,15503401095),(99,6678505075586893078685),(100,8080529676185585819798),(101,1130509071935569972),(103,102265185853586),(104,13490512029),(105,1035949974784426184),(107,1121523307251245080),(110,1794198),(111,9261305965379312730274),(114,5829873724570430832665),(115,175934678769724),(116,702645111263600673),(123,869278299288141848),(128,1040432681274720431),(129,6509985817),(132,9150449855054633795736),(136,138550612819992),(137,8264852992934283845665),(139,16980385982),(144,3449209),(145,138555176222816),(149,140752589643966),(150,563005482315694100),(151,110513268105363),(152,1116961435118215221),(153,37783433390982034291671069),(154,36574285980734597969993757),(155,900805693890854937),(156,27985420389),(157,1121523311009595416),(158,563009331411779616),(159,563009331411525657),(165,2072807),(167,11544076420),(170,15503966409),(174,1157531217375043636),(175,16980230240),(176,69521425837985653746557078),(177,53803323994527478711566364),(178,126455515504774),(179,454899300049330201),(180,1892577),(181,14631420004),(182,14020088509751603241019),(183,11363649248705133125652),(185,1121523313761058840),(187,109963780751541),(189,684615319523917848),(190,1878069770868719669),(191,1135012671898640540),(192,123705258901528),(193,106115020120217),(194,869295344537772182),(195,1892509),(196,486445391383289909),(197,123707943551004),(198,1153048513301045438),(199,9335173998771600531618),(200,563013729458167840),(202,824258249356419222),(204,101165808427155),(207,69520245219352135872159897),(208,35062833729470459655233572),(209,1786057),(210,869296445055221784),(212,1153043563149713558),(213,12986944721041146249247),(215,824258248752439446),(216,262463237744553761983627837444),(218,1008875042450669621),(219,105565801291950),(220,2398355979149968146440),(221,123709018349721),(222,12886237208),(227,292173496529775496914805170198),(229,11437512807084491972630),(230,1121498024322269208),(231,1712335),(233,12819292332),(234,11363757328498918924313),(236,136904701649097),(239,837769598330101906),(244,37781330218939061262123040),(245,1441220604597878837),(246,1008890439305035872),(247,16711950489),(251,9187491968584946090036),(257,1687709),(263,101167352037523),(266,1843406),(277,1843335),(280,1013416031379726472),(283,287221736446443472858439221268),(284,1468216364308684806),(285,463926290983346229),(287,37783396506511531487526941),(288,77680605186706278892912780),(292,2072782),(295,30527775301255134706024496),(298,1135012671898615963),(300,1711436585662685243),(301,1396172513494884405),(304,851279847053607069),(305,636377351706632983346751995969),(312,141304223498304),(315,1612349146650951735),(316,3726679187790869446685),(319,139104932970718),(320,1396198901773951014),(322,11437841578103627202598),(324,106115691282594),(327,105015642783906),(328,105014904504479),(329,1153045214564835488),(333,113945612394189443387670550),(335,127008694296777),(338,138553499181212),(340,6789226077374270161046),(344,37782953658532082238308398),(346,35062833720461608985346084),(348,1786062),(349,14631379143),(350,2072777),(351,1387164214594297909),(352,77379443638467942919012514),(353,123709689569481),(354,101165338615944),(356,1013416031379800223),(359,623982231846651457898784759833),(360,1491011),(361,1035949973911961734),(365,113262986788928),(369,16711688373),(375,4612149944719243747345),(377,136904701313156),(380,6678424000340991131676),(381,1842030525603495980),(384,202317387923521),(385,1035937877740167302),(387,5756032705080064180249),(388,1612345298226110519),(392,1121498022309003316),(399,8523328117690885988497),(403,262470492037476332793191841836),(408,711647912471830561),(424,136352864411673),(430,15101182109),(436,140752388079727),(444,6715326495144419672197),(462,1884387),(465,1657381293090275375),(468,711647910324084761),(469,33249039036551113044525088),(470,123159933730912),(477,1044962122311262409),(478,106115154337945),(490,14631444679),(491,208915598770236),(493,8264843959344669401113),(495,93091900341310668878880793),(498,206716575621238),(499,905324690440110213),(500,1794246),(508,68726255165469),(510,7084369465202650300469),(511,139104932905160),(512,1396180210076278806),(513,136904298651801),(514,119860593098776),(519,223),(538,139102046584856),(549,1076486768202145926),(557,31132238211059700178616342),(580,113812742332566),(582,15385147571202888736788),(583,3547445),(591,16711688375),(593,13289054343),(594,3481897),(596,3187015),(598,1368199),(599,563006585048588341),(606,3383607),(609,3547447),(610,1711436585662644283),(616,3547457),(625,3514721),(626,31132238179530653422575638),(629,3416421),(630,127007083143315),(631,3481957),(634,16980582584),(635,35667370448773167937093670),(639,3481969),(652,7674552683927042113669),(653,3416373),(656,136904768413849),(658,846777897163235461),(717,819735405523927094),(757,309521584181342465947833983005),(767,824256599485046934),(768,711652310518341665),(800,11806208974138932191261),(803,1695942),(805,3416445),(807,11437512784544503603222),(808,1302681),(811,141303955292224),(812,136904701452472),(813,16980582632),(814,139104932913353),(815,8264699857353216622664),(816,11074158726),(817,141295566651456),(818,869294244422164616),(820,15503794326),(822,981886983952621719),(823,2629943),(826,905332937381265540),(829,13490110599),(833,3383655),(835,1153045213624926367),(837,3726535069854014521382),(838,869295893689606280),(839,711649014467035166),(843,1157562006854238272),(845,15168397490),(848,175926223011872),(850,228702781145120),(853,140754468847838),(855,136901480063140),(859,1333121019401379878),(861,287221736446443471758726266900),(863,309521886338974364513270726688),(866,109959552278600),(870,16711950520),(871,141303955292260),(873,101167217918125),(881,93696104744499372399837215),(882,7084252354570109820981),(883,136904768397465),(884,19647332212727234408218646),(887,68726255222837),(890,15503990991),(895,119860593426496),(899,1843350),(901,93696104699460626340372505),(907,684627416702812184),(917,36574359997397223053164576),(920,7379517371482253041727),(922,1878069771338817572),(930,16980123807),(932,1622175),(934,1695945),(935,101167351988377),(936,563005485335715893),(937,139103120662718),(940,195721459196005),(942,1711506404651393084),(943,1638547),(945,138001058799780),(947,1337632867782246436),(951,16711688376),(953,1657393389127729200),(957,1612345298024710199),(960,14899667097),(961,828750302635237509),(962,138552290541596),(963,13825245212),(967,1657384043010195473),(970,101165808427143),(975,68726255263797),(976,103366442524806),(983,869295893823824022),(984,228706539716724),(987,1695894),(990,140754200355017),(991,16711688345),(992,864792845495762997),(993,1892559),(1000,11806353092075787255839),(1003,1116998273120780341),(1005,99516138332307)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7440c582570091 0x35c1f1806d003e 0x5cc06b85f102e6 0x12418886cc8093) (w 0x12606b813b00da 0x35c02483650bf5 0x1bfa024c17300da 0x1b62fd835f0f86)) (q (w 0x159a06bc7a10021 0x17c43778257030e 0xcdc03580c081b7 0x6dc001801b00c6) (w 0x1f0c101801902fe 0xe3c0bb82f30ca2 0x36c008806b8092 0x43e176806d0892))) (q (q (w 0x1e603c8095067d 0x1b408780db0621 0xb8432382da80db 0x1222036c06d0bda) (w 0x1efc03640db8136 0x1b4171854880db 0x95c0c3853c821f 0x1b408780110dde)) (q (w 0xb941c4833c821f 0x156c3e18434822b 0x1b42a8810f00da 0x7d40a082b480db) (w 0xf0420b839902a2 0x43e16f83bb07e6 0xd208dc2df063d 0x1e5403e403587c6)))) (q (q (q (w 0x49e11281990f06 0x1d2209dc79f0b11 0x4e427d414385c2 0x146c35241398602) (w 0x4ee09d806c828f 0x1ae112865900d5 0xa74328813b0022 0x4e209dc44900da)) (q (w 0x154409cc32907c6 0x50c2a6804900da 0x1ca09dc13b0a7e 0x1aec0f480150322) (w 0x1d7426384bd03a2 0x93415384c90c96 0x3f413d84490846 0x1b409d801f0022))) (q (q (w 0xa7403540158092 0x54035c44900da 0xf8c019830080e7 0x9640c882fb0aa2) (w 0x12f432584ff0802 0x131c26484cd02a6 0x15540e082ab0dd2 0x9ec0fc82d100e6)) (q (w 0x12403680fd003e 0x4e42a640338276 0x54024806d00d6 0x5601980890cd2) (w 0x5600a80730aa1 0xfa41c1802f0079 0xcc3e1816a8067 0x13d432d84430f7a))))) (q (q (q (q (w 0xf600a862d0d9e 0x74413c81870aed 0x5401e80010022 0x1ae024801f00da) (w 0x1ce08e81270021 0x1012035c14b00d5 0x196c22187c30066 0x54035855b09ea)) (q (w 0x1ada035c65d0067 0xe641e081510ece 0xae41dd82df07e6 0x524059857706c2) (w 0x156c0008011084a 0x1b4024801f00d6 0xcc1e2803d002a 0x17c14c80ea802b))) (q (q (w 0xf603d80148067 0x15b4024c3e3027d 0x48c2f7861900d7 0xd84035812280db) (w 0x197a035c01506be 0xe9c21682a50892 0x186403582b905da 0xf1421c82230bde)) (q (w 0x43c11e813c80f7 0x88c2f781c107c6 0x48c21083c50872 0x46c29a40eb8c32) (w 0x3ac07a81070b0e 0xae400a807b06d6 0x88c2f7861900d6 0x4401e83c50872)))) (q (q (q (w 0xb3c306403d83b2 0x1b2035c60b0bda 0x52c00a806b0692 0x4401e82e302d2) (w 0x6741d5403d830e 0x7e4114406b832e 0x7c01e81e1015e 0xf1423a8439002a)) (q (w 0x204096406d8f7a 0x5400f803d03a2 0x5a430c814b0246 0x148c36283d680f7) (w 0x75412b848f0692 0x5400f803d03a2 0x8c19f403d80da 0xf41a486168047))) (q (q (w 0x1ec00a814b00da 0x1edc08a80ac807b 0x7e400280030406 0x7e00a80af003e) (w 0x1b416b407b826e 0xf4036801500f6 0x15b400f82d6802b 0xf400a816900da)) (q (w 0x7e07f8306802b 0x4201ec2670021 0x28c008406d8446 0x191c18b86aa80f7) (w 0x26c3d740a3870e 0x3ae0f88010815b 0x36a030c38d00c1 0x108c24640db85ba)))))) (q (q (q (q (q (w 0xbfc1c180d2821f 0x4560ed801081a7 0x6ea08dc2210021 0x9b40084127839e) (w 0x4de0a68010825b 0x4209cc1e103bd 0x864008413b844a 0x50e12e8010827f)) (q (w 0x420a6c2650021 0x85c008415183ea 0x5ae0eb801082a7 0x420b8c1e10459) (w 0x98400841738cca 0x5fe357801082ef 0x420c5c6e70021 0x26400841938a4a))) (q (q (w 0x65e36980108133 0x420ccc2a90021 0x4bc00841098212 0x6763ed8010825f) (w 0x420cac1950021 0x69400841ad835e 0x31e0638010834b 0x420d7c2f90021)) (q (w 0x60c008418f831e 0x600080108307 0x420dbc7630021 0x19400841118222) (w 0x46043801080cb 0x116a043c2530279 0xd9431f413d8382 0x73e1f18086837f)))) (q (q (q (w 0x43e350810f0991 0x12a066c3590199 0xdec1cb82c3053e 0x75611c877a8097) (w 0x1dea0d1c35b0345 0x130c34181fd0822 0xa4a0ebc5130a12 0x10ac0eb41d986f6)) (q (w 0xda413b41d782b2 0x14240eb868304ea 0x55c047820083af 0x55e214842e811f) (w 0x76e320866f0dc5 0x77e2b282570bd1 0x63a0d9c1b30745 0x4dc0a8418f827e))) (q (q (w 0x141bc4137825a 0x7861e38432800b 0x4841d08409085d 0x48626484cb09d6) (w 0xaac30083670a9d 0x4240a081c10242 0x10b42a4854302ee 0x101c35f41098aa2)) (q (w 0x106c12980f30e56 0x106c3cf81088243 0xf8c090853d052a 0x152414b853f0aa2) (w 0x17aa084c275050e 0x81c19f41218836 0x19ea0a0c6cd06f6 0xb540d1800f03da))))) (q (q (q (q (w 0x4be0c1811b025e 0xacc1b6835508cd 0x8c40b981b7009a 0x740ae80d70182) (w 0x46c16b80030032 0x3340ce412f825e 0x35c007803d0286 0xf608d80ad0306)) (q (w 0x27c05e80290681 0x6401e40298236 0x4e00985b0815b 0x176a056c0290159) (w 0xd5402d4143868e 0x5cc06082b306da 0xa406b803d02ba 0x2b4224838f0236))) (q (q (w 0xa406b403d825e 0xf4000804d0236 0xa6225846a8003 0x5c038831300c5) (w 0x10409281750392 0xf6325844e802f 0x1772026c23b0c31 0x61433a85e70286)) (q (w 0x27c3df84ad0682 0x4a40578013001e 0x4c007809f017e 0x3a009c2c5015e) (w 0x4a007c59b077a 0x3e162800f018a 0x4e05081530331 0x18e1cd830903a9)))) (q (q (q (w 0x19a038c35f0575 0x69c347804f0082 0x67c105809d0126 0x4b40bb81d30332) (w 0x3ac0a9809902d6 0x264295815302d6 0x1060de81f9035e 0x3b40ba805d02c9)) (q (w 0x2e14b838b0016 0x32402ec0610809 0x149c07480a9052e 0x3f408680410c02) (w 0x10614e80ef020a 0xa5c05481610425 0x153c077816b0702 0x3cc0c040678082))) (q (q (w 0x1042a780670a7e 0x14c03a80b68083 0x592029c179025a 0x54c0ca81ad004e) (w 0x9e07780410142 0xa5c076805f0055 0x7c2ae81630702 0x3d4077816b03f2)) (q (w 0x7e1b3802701fe 0x14d42c3800b0bfd 0x5ac00f856d0b52 0x3d4085810701de) (w 0x161a005c02701fe 0x3d400583670152 0x157200fc0270216 0x3fc005801f0152))))))) (q (q (q (q (q (q (w 0x14fa005c02701ea 0x14f200fc0ff01e6 0x1a2013c01f01ca 0xb040bb8193072a) (w 0xae027816b0202 0x33c1f9844708d5 0x10602780d906ba 0x111406f82e50571)) (q (w 0x1040bb83f508d6 0x14c015c02b0412 0x1c5c0bd85270212 0x3d407c81bd0ab2) (w 0x2c00a80ef053a 0x2ac052837b071e 0x2a40508027003e 0x14c147802a803f))) (q (q (w 0x14fc2bd868f0752 0x2940558027003e 0xa7405480a106f6 0x153a005c00b01de) (w 0x7e300858701ea 0x2e00580a10152 0x9e08280fd0ab9 0xae07483db0a9d)) (q (w 0xd9c020c00b0e0e 0x43402e8526809f 0x7c07780c90a9e 0x14d403083ac80a7) (w 0x32402981070216 0x104027801f052e 0x2c032800b01de 0x7e19881128017)))) (q (q (q (w 0x193a020c00101ed 0xc00b404f8852 0x5e215829a8007 0x1aa029c28900b5) (w 0x20c19e405b8336 0x4da02ec1a306f6 0x4b402a405f882a 0x156070829101c6)) (q (w 0x542a987bf0be5 0x96c33787d080c3 0x6aa032c27b0382 0x47c01640678646) (w 0x1a61ad8404805b 0x17b2035c0570aa1 0x1d3410140758122 0x24e1f483ac8123))) (q (q (w 0x2663a683610759 0x142a04ec34d0c16 0x15e20e842f00ae 0x1074126817d0f61) (w 0x83414a81648157 0x13b40ee80ad841e 0x2f4022803f00fa 0x9ec027403f8142)) (q (w 0x56400b842e808b 0x28430d85dd084e 0x37416c82e10112 0x56400b40b787d2) (w 0x2242ee83e5002f 0x191c3db878105b2 0x34c21383ad070e 0x15a05ec54f0c36))))) (q (q (q (q (w 0x2f205fc5dd0852 0x2641b58623030e 0x71422d409d813a 0x146413d8535003e) (w 0xc6404481ed0bba 0x191c3db8781061a 0x17bc00a861b070e 0x30632885870f7e)) (q (w 0x10da062c27b046d 0xd04018821108be 0x540508781043e 0x129435b86188063) (w 0x186c0ac825b0982 0xdc0dc40c9802a 0x3240398535003e 0xc42ee827b02b2))) (q (q (w 0x17bc30d80c10382 0x161c00a860b0f7e 0x540f0401f8ca2 0x27400f86208063) (w 0x1b8c33781ea803f 0x87c2ee403784f6 0x7e048801e80e7 0x188a060c0b90c31)) (q (w 0x32630c84f50f3e 0xf8c2c387450245 0x56401081890e16 0x17740e886190856) (w 0x5430d821d00da 0x34c3db83ac819f 0x1d442f740d7802a 0xe6c16b8005093e)))) (q (q (q (w 0x36630c80150c36 0x36405480c10bb9 0x35c04480150c36 0x14d406a80328183) (w 0xbbc0a880c704aa 0x74235841500be 0x16a416b800500aa 0x112406b860b0c36)) (q (w 0xeb43238317070e 0xa7400a80d30182 0x1631081f90c32 0xce052866102fd) (w 0x17bc02ac06d0edd 0xb9c01985dd000a 0x34c06083ad0c8e 0x1631080d7002a))) (q (q (w 0x264002836b0245 0x7e04e8621003e 0x6242f7849f0bb9 0xf8c00a861b0f3e) (w 0x541e340338c32 0x10e413185ee80bf 0x1b63df865b0866 0x1864055815f0c45)) (q (w 0x1edc25681850bde 0x1342ee80a10606 0x7c0368621084e 0x57a026c2ed074e) (w 0x92c31182710146 0x6d4311409984ae 0x2762b680990296 0x15b404c804d0c36)))))) (q (q (q (q (q (w 0x2dc1d6404d803e 0x109403686210e9a 0x7c026860b0c32 0x12cc3418062809b) (w 0x74415f8021011e 0x22c1f3800e80c7 0x18c2ee80a10436 0xbb41a784db0952)) (q (w 0x2bc05583c90bde 0x186430d8427085a 0x7c2b68099009a 0x27431186510b0e) (w 0x1f0c0af400f803e 0x57c3a683ca80c7 0x10b4026800f00c6 0x177410f80c8801f))) (q (q (w 0x13631087bf0bde 0x7440ac868b0c31 0x186c2f7824b009a 0x3c31080150f7e) (w 0xfa2007c01f0ada 0x11b41b680d305e2 0x13600a806d00f6 0x94c05081350bb9)) (q (w 0xeb431180dd0836 0x19442c387c300c6 0x106c05b80d280c7 0x1772036c62306da) (w 0x1e0404481c109ca 0x1b40af83870f6e 0x161c07980630c36 0x42f7856d0ca2)))) (q (q (q (w 0x7c007804d0c42 0x1044142846a801f 0x1a0c13b877b07da 0x1360ac842b097a) (w 0x1a6a031c74d0125 0x4541b682e1073a 0xb54031867502be 0x1dba031c74d0b52)) (q (w 0x2640da406d819e 0x18c04980710c46 0xeb203dc56d0e9a 0x28c152408b8c8e) (w 0x5423a80d3075a 0x1ec305834d0c42 0x3c2a7801f0bde 0xc5c13f82a480f7))) (q (q (w 0x5406983ad070e 0x188400a80d30116 0x153c00f860b069a 0x51c0b7408b801e) (w 0x18c040824b0c32 0x15b403d80ff0116 0x3e007854f003e 0x7e04b84a300f9)) (q (w 0x2b200ec01d02fd 0x1482031c1dd014a 0xa03dc015078e 0x8ac169400380a2) (w 0xa2c001405186f6 0xae419c812b00a6 0x1c09381bb00f2 0xc5c028400386f6))))) (q (q (q (q (w 0x14e1bd833d08d2 0x18d42a983df0ae1 0xa5c05481a880f3 0x112c19e408b8716) (w 0xb22047c469005e 0x37415c4093800e 0x162204bc0db0136 0x178204cc56f0162)) (q (w 0xcfa04dc4270852 0xa04ec1cb0112 0xe23b81290096 0x15c40ac8281067d) (w 0x12e214827b0242 0x8fa054c1d90571 0x152429e84270016 0x2e2a985470ab6))) (q (q (w 0x5ac160814d01d5 0x11dc1bd8547034a 0x175c0008546815b 0x17843c085528163) (w 0x30612284c4816f 0xa619e802f0051 0x31e0448275009d 0x110c207833f0052)) (q (w 0x23c063833e8193 0x17a40228592818f 0xd601a85de808b 0x33e2f484710145) (w 0x4e206ac34b0bb9 0xc5c20c834500ee 0x1d4c355839d0506 0x156a03bc44308e2)))) (q (q (q (w 0xf428540d78696 0x109c235842f087a 0x156c2a98109049a 0x153201ec781083e) (w 0x3a06cc3470696 0x1142fd40db8696 0x35606a8546808b 0x188a06ec69b06d9)) (q (w 0x39c2eb40d781ae 0xdac064802907fa 0x22432880450886 0x144c26184d1067e) (w 0x32604d841f085e 0x1dc06781cb0c69 0x130c19f80890192 0x26c20f842f0a26))) (q (q (w 0x1de017833d05d6 0x10b40a1847f018d 0x107c21785130986 0x31e03b84490136) (w 0x6c346811f0481 0x111c00c836d0cda 0x1f4328802908d2 0xc5c069833f012a)) (q (w 0x6619e802f05d6 0x6413a804f0285 0x130c19f8089018e 0x26c20f842f0a26) (w 0x1dc05e80770892 0x25403e82d5015e 0x3a00cc33f005e 0x1e200dc01901b2)))))))) (q (q (q (q (q (q (q (w 0x144c261848f013a 0xcf4068842f01aa 0x26c00c801b057a 0xd1c3064019883e) (w 0x2ec0a1842900ae 0x6e00c81550296 0x6c30c80bf0c45 0x36200cc0190296)) (q (w 0xa600c801b8f02 0x643c082bd01ad 0x15c014800e80af 0x10bc035850a80af) (w 0x36c20f8553084e 0x643c0802902aa 0x116a00cc00f00ae 0x9c19f860f0112))) (q (q (w 0x19440a5836b0e62 0x1532014c1c10bb6 0x185c2f680290206 0xa600d8019068e) (w 0x6401481030081 0x1c408181108053 0xa600c8029067a 0x144c2c284d10fa1)) (q (w 0x10a40e083e50ca2 0xd1c2ed85ed0a9a 0x10600c81030052 0x64020800101b1) (w 0x4541ce80dc8083 0xb5419e867501a2 0x10202bc00702aa 0xa422480570036)))) (q (q (q (w 0x17a200cc00f0032 0xc022401b86ca 0x9d408b855b0ca2 0x1c1c044801b009e) (w 0xa628984c30032 0x106095818d0571 0x55a022c47700a6 0x107c00c801b0052)) (q (w 0xc3cf80748037 0x640d185470bbe 0x9ec2c440298036 0x68c32880750156) (w 0x1542029c4290032 0x10a402985490156 0x130c0278275008a 0xa4214842f0a26))) (q (q (w 0x1c1c04481a30036 0x6e1a6841f0032 0x159405882530069 0x1d642c5402986ce) (w 0x194403a804b0132 0xae437a83670346 0x144c26184d106b6 0x106c217850b09d6)) (q (w 0x32c02640358032 0x10b401a822f0aa6 0x142c014850906ce 0x106c37a809b085e) (w 0xb641a683650222 0x6c19e835b0572 0x75c2a940358032 0xa401a84770002))))) (q (q (q (q (w 0x44420d842f0a16 0xae437a834d0136 0xb6400d836506b6 0x183a00dc019067a) (w 0x10bc10a86f5002e 0x176c21486170836 0x1c1c04481a30036 0x641b2833d05b2)) (q (w 0x6e1a6855a802f 0x7e405b86f500d1 0xf42a440298f02 0xe9c0288083062e) (w 0xd9419e81a30052 0x641158707014a 0x2a014c0170f02 0xa41b38169015a))) (q (q (w 0x5c3c081f906ca 0xd34003841b0032 0x5c3c083650036 0x10402e400b8032) (w 0x1c1c0528477050e 0x124306401b8456 0x6c2f683670ad6 0x1e0400586170a9a)) (q (w 0x640d18365002e 0x5e1a3800e8017 0x1b92005c40f0015 0x1bc0f44019849a) (w 0x744062827b0856 0x6e07e8423049a 0x2600a800900c5 0xa62158159006d)))) (q (q (q (w 0x5c201ac1310c7d 0xde23b80930116 0x18ac1fc82bd0c7d 0x15642ba8351007b) (w 0xd442ac40418c42 0x10602080910c42 0x3c4040825700b1 0xd9c2c880890aea)) (q (w 0xd9431f80370e0e 0x1042ac86150072 0x1c0c740378bf2 0x11600386748073) (w 0x7a009c0070025 0x68c01b4007800e 0xd94020401f8082 0x18fc098801e806f))) (q (q (w 0x28c124401f806e 0x1062248663006f 0x18fc2ba83f90c55 0x11040d840418082) (w 0x56c02d808d010a 0x76c0e380c50266 0x108c125810504f6 0x18aa025c42b03a2)) (q (w 0xdbc3c085e70166 0xab426784e30722 0x7c30a83290382 0x1042ba824b020a) (w 0xf42ba40418c42 0xc2fc403d8082 0x93c3154003803e 0x744053859104f6)))))) (q (q (q (q (q (w 0xa7400f85e70fae 0xf400181c10496 0x1c1c01e40038aea 0xe00f80030142) (w 0xdac31f84af0c55 0xc01685e70c66 0xd200fc5f9003e 0x7e00f800306d6)) (q (w 0x6cc1c883710561 0x70c196878f00ce 0x61c00f402d81f6 0x541ff40038006) (w 0x12bc0e68546803f 0xf1c2a884390f3e 0x542a9801f0ab6 0xa01ac0030692))) (q (q (w 0x1e7c34b403d803e 0x541e3860d0866 0xc01a803d0c2e 0xadc0544035801e) (w 0x23c21b81410f82 0x54069837b08e6 0x12a01ac003006a 0x108c07e801b0322)) (q (w 0x10c31686270b12 0x341ea86868037 0x12bc2f8400d8232 0x542f9801f0bf6) (w 0x1ec2eb403d8f7e 0x189201ec7bf007a 0x10600a86350f3e 0x12e2c380290c45)))) (q (q (q (w 0x1942c9879f0035 0x1040258651015e 0x6e01e801f0ca2 0x1ec2f4879f0bbd) (w 0x7bc01e801b003e 0x161200dc003006a 0x5430780650ca2 0x1ec2ed87bf0bda)) (q (w 0xd940148616807b 0x182c239800d0b0a 0x34c03d85db007a 0x1efc00d860f0bda) (w 0x360018015006a 0x8438580890045 0x7440ac842b0172 0x542f486350c5a))) (q (q (w 0x11d405a82b88037 0x863a680150be2 0x77a011c2030ae1 0xfe401184af0406) (w 0x1d3400d80210dde 0x6200dc2bd002a 0x17ec377874d0406 0xaf400d849f0be2)) (q (w 0x8615e855a8037 0x127c2a38551095e 0x8e00a85530a92 0xd60d1806d0bdd) (w 0x1e1a00dc01b0045 0x9343cf810f0102 0x18b40b387848047 0x42c3a682bd0046))))) (q (q (q (q (w 0x68c01940238036 0x8e01182bd0246 0x8c2a8879f0041 0x6e001800d0036) (w 0x1efc32b80370bf5 0xb408e85308043 0x13ec06083d70032 0x2bc021873509be)) (q (w 0x147c1f184250292 0x16042f7804709de 0x87c328874f0d9a 0x17c401084af0bae) (w 0x663df80af00c2 0x18943cf82bd0c69 0x1fc2c94021802a 0x16243cf81890d16))) (q (q (w 0x7440ac80650ca2 0xaf42f440238042 0x8e01185df0f3e 0x64011821f007d) (w 0xa41b281228047 0xa601085890c32 0x624345807f0245 0xb60ac81d10f3e)) (q (w 0x8401680970051 0x177c20186188043 0x13d41b280728053 0x84014879f0246) (w 0x3400d80190046 0x11cc01840038006 0xe0058002801b 0x12003c009000d)))) (q (q (q (w 0x5ac003400586ce 0xd02003c003027e 0x2603e8045013e 0x62a00cc00302d5) (w 0xc0cb401b8006 0x8e00181028043 0xe2014c0030339 0xc0fb402d8006)) (q (w 0xce00181108063 0x54a008c0030021 0xc09f40378006 0xf6001813a8073) (w 0x4a000c0030001 0xc02a40138006 0xe001801c807f 0x762a680310c29))) (q (q (w 0x5e411a814f0021 0x1562008c029019a 0x22000c5f90002 0x24416a86510022) (w 0xe00180068013 0xcc2a881cf0a79 0x24415e80090056 0xf402f8438800f)) (q (w 0x2c003854d0c2a 0x461b28032800f 0x1c00581a30039 0x68c003c00f0046) (w 0x340058614803b 0x18aa003c007003a 0x22409e401d8016 0x1f0c3db827b0c66))))))) (q (q (q (q (w 0x194401382490b22 0xcc005855906d6 0x9c00585e6804f 0xbb4019801f001e) (w 0x8c310401f800e 0x196c311402781b6 0x9c00a83c70046 0x7e00382ed003e)) (q (w 0x156401b80210025 0xb4009c019002e 0x6600f80070066 0x9c00a80390049) (w 0x1c176801f0032 0x1f4432885908033 0x134400b85590bce 0x70400e87730a0a))) (q (q (w 0x1c00c800f0652 0xc9a007c0070026 0xfbc1f8816d0186 0xec27b81450c96) (w 0x56421581a109f6 0xf8c21087730736 0x15442aa85470aa6 0xc19480430382)) (q (w 0x541e3801b0a9e 0x6400382ed001e 0x15b2007c0270007 0x8c30c8049000a) (w 0x3c21680af05da 0xe00380190006 0x15d42c880f3010d 0x2c2ac83670ca2)))) (q (q (q (w 0xc008801d07c6 0x3e00581be800b 0xd341b380490ae9 0x1c002800f003a) (w 0xbb400640058006 0xe0028003000e 0x6001800b0001 0xbc02e4005804e)) (q (w 0x68c1bd81690ebe 0x2bc002800b0bf2 0xf1a000c0030002 0xfc2a4801b0012) (w 0x1600080150006 0x8c2f780350019 0xfc00280010006 0x2))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u110 := (R (R (R u106 (R (R Z2166 u74 74) u105 105) 106) u108 108) u122 122)
  have u98 := (R (R (R u106 (R (R Z2167 u74 74) u105 105) 106) u108 108) u122 122)
  have u46 := (R u110 Z2329 110)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u110 (R u101 (R u98 Z1936 98) 101) 110)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1365 u28 28),(R u57 Z2914 57),(R Z4087 u114 114)⟩,⟨Z471,Z1570,Z3317,Z471⟩,⟨Z790,(R u101 Z1896 101),Z3830,Z790⟩,⟨(R u85 Z1068 85),(R u127 Z2418 127),Z3966,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1432,(R u57 Z2951 57),Z4138⟩,⟨(R u107 Z548 107),Z1609,Z3509,(R u107 Z548 107)⟩,⟨Z816,Z2011,Z3878,Z816⟩,⟨(R u85 Z1158 85),(R Z2563 u52 52),Z3991,(R u85 Z1158 85)⟩⟩,⟨⟨Z178,Z1503,(R u57 Z3112 57),Z178⟩,⟨(R (R Z617 u74 74) u108 108),Z1650,Z3577,(R (R Z617 u74 74) u108 108)⟩,⟨Z883,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3920,Z883⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z2645 u123 123),Z4034,(R u56 (R u20 Z1200 20) 56)⟩⟩,⟨⟨Z335,Z1532,(R u127 Z3257 127),Z335⟩,⟨Z756,(R u107 Z1799 107),Z3761,Z756⟩,⟨(R Z983 u84 84),(R u110 (R u106 Z2362 106) 110),Z3942,(R Z983 u84 84)⟩,⟨Z1288,Z2753,Z4058,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1375,(R u57 Z2920 57),Z4099⟩,⟨Z512,(R u127 Z1588 127),Z3325,Z512⟩,⟨Z795,(R u37 Z1970 37),Z3858,Z795⟩,⟨(R u21 Z1078 21),(R u107 Z2426 107),(R Z3973 u114 114),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1441 u84 84),(R u57 Z3003 57),(R Z4143 u114 114)⟩,⟨(R u107 Z557 107),(R Z1630 u64 64),Z3517,(R u107 Z557 107)⟩,⟨Z822,(R u56 Z2028 56),Z3896,Z822⟩,⟨(R u85 Z1168 85),(R Z2615 u52 52),Z4000,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z188 u84 84),Z1511,Z3158,(R Z188 u84 84)⟩,⟨Z648,Z1655,Z3615,Z648⟩,⟨(R u20 Z898 20),(R u44 Z2241 44),Z3925,(R u20 Z898 20)⟩,⟨Z1222,(R (R Z2697 u84 84) u114 114),Z4041,Z1222⟩⟩,⟨⟨Z401,Z1539,(R u127 (R Z3262 u123 123) 127),Z401⟩,⟨Z773,(R u107 Z1811 107),Z3775,Z773⟩,⟨(R (R u20 Z1010 20) u28 28),(R u110 Z2371 110),Z3947,(R (R u20 Z1010 20) u28 28)⟩,⟨(R Z1312 u28 28),Z2770,Z4063,(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨Z35,(R Z1392 u123 123),(R u57 Z2927 57),Z4108⟩,⟨Z539,(R u127 Z1595 127),Z3394,Z539⟩,⟨Z805,(R u101 Z1987 101),Z3862,Z805⟩,⟨(R u85 Z1107 85),(R (R Z2459 u46 46) u64 64),Z3978,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),Z3096,Z4149⟩,⟨(R u44 Z583 44),Z1634,Z3525,(R u44 Z583 44)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2044,Z3903,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u20 Z1187 20),Z2623,Z4004,(R u20 Z1187 20)⟩⟩,⟨⟨Z285,Z1515,(R (R Z3182 u46 46) u64 64),Z285⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),Z3619,Z671⟩,⟨Z936,Z2276,(R Z3932 u114 114),Z936⟩,⟨(R u57 Z1239 57),(R u37 (R u21 Z2710 21) 37),Z4045,(R u57 Z1239 57)⟩⟩,⟨⟨Z405,Z1547,(R u127 Z3294 127),Z405⟩,⟨Z778,(R u98 Z1847 98),Z3783,Z778⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2386,Z3954,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R (R Z1337 u74 74) u122 122),(R u56 Z2813 56),(R Z4071 u114 114),(R (R Z1337 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z1424,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),(R Z4133 u114 114)⟩,⟨Z544,(R u127 Z1599 127),Z3447,Z544⟩,⟨Z810,(R u101 Z1997 101),Z3874,Z810⟩,⟨(R u21 Z1131 21),Z2488,Z3985,(R u21 Z1131 21)⟩⟩,⟨⟨(R u20 Z161 20),(R u85 Z1490 85),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4157⟩,⟨(R (R Z613 u74 74) u108 108),Z1640,Z3569,(R (R Z613 u74 74) u108 108)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2060 u102 102) u120 120),Z3915,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u20 Z1193 20),Z2639,Z4011,(R u20 Z1193 20)⟩⟩,⟨⟨Z300,Z1520,(R Z3206 u122 122),Z300⟩,⟨(R Z718 u74 74),Z1765,Z3670,(R Z718 u74 74)⟩,⟨(R u20 Z945 20),(R u110 (R u101 Z2311 101) 110),Z3937,(R u20 Z945 20)⟩,⟨(R u121 Z1268 121),(R u101 (R u85 Z2736 85) 101),Z4051,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z449 65),Z1558,Z3302,(R u65 Z449 65)⟩,⟨Z785,(R u98 Z1856 98),Z3789,Z785⟩,⟨(R u85 Z1062 85),(R u107 Z2413 107),Z3961,(R u85 Z1062 85)⟩,⟨Z1341,(R u56 Z2863 56),Z4076,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1366 u28 28),(R u57 Z2915 57),Z4089⟩,⟨Z473,(R u127 Z1583 127),Z3318,Z473⟩,⟨Z791,(R u101 Z1901 101),Z3831,Z791⟩,⟨(R u85 Z1069 85),(R u127 (R u107 Z2420 107) 127),Z3967,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1433,(R u57 Z2953 57),Z4139⟩,⟨(R u107 Z551 107),(R Z1627 u28 28),Z3510,(R u107 Z551 107)⟩,⟨Z819,(R u56 Z2019 56),Z3879,Z819⟩,⟨(R u85 Z1159 85),(R (R Z2565 u34 34) u52 52),Z3993,(R u85 Z1159 85)⟩⟩,⟨⟨Z180,Z1504,(R u127 (R u121 Z3132 121) 127),Z180⟩,⟨(R Z643 u5 5),Z1651,Z3579,(R Z643 u5 5)⟩,⟨(R u20 Z894 20),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3921,(R u20 Z894 20)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z2646 u123 123),Z4035,(R u56 (R u20 Z1201 20) 56)⟩⟩,⟨⟨(R Z352 u69 69),Z1533,(R u127 (R Z3258 u123 123) 127),(R Z352 u69 69)⟩,⟨Z762,(R u107 Z1800 107),Z3762,Z762⟩,⟨(R Z984 u84 84),(R u110 Z2365 110),Z3944,(R Z984 u84 84)⟩,⟨(R Z1309 u28 28),(R u56 Z2764 56),Z4059,(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1389 u123 123),(R u57 Z2922 57),Z4105⟩,⟨Z518,(R u127 Z1589 127),Z3328,Z518⟩,⟨Z796,(R u37 Z1972 37),Z3859,Z796⟩,⟨(R u85 Z1103 85),(R u127 (R u107 Z2427 107) 127),Z3974,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1442 u84 84),(R u57 Z3014 57),(R Z4145 u114 114)⟩,⟨(R u107 Z558 107),(R (R Z1631 u28 28) u64 64),Z3519,(R u107 Z558 107)⟩,⟨Z823,(R u56 Z2030 56),Z3897,Z823⟩,⟨(R u85 Z1170 85),(R Z2616 u52 52),(R Z4001 u114 114),(R u85 Z1170 85)⟩⟩,⟨⟨(R Z190 u84 84),Z1512,(R (R Z3179 u46 46) u64 64),(R Z190 u84 84)⟩,⟨Z657,Z1656,Z3616,Z657⟩,⟨(R u20 Z899 20),(R u44 Z2242 44),Z3926,(R u20 Z899 20)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z2698 u84 84) u120 120),(R Z4042 u114 114),(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨Z402,Z1540,(R u127 (R Z3263 u123 123) 127),Z402⟩,⟨Z774,(R Z1814 u97 97),Z3776,Z774⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u110 (R u106 Z2374 106) 110),Z3949,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R Z1314 u28 28),(R (R (R Z2802 u102 102) u114 114) u120 120),Z4065,(R Z1314 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1393 u123 123),(R u121 Z2939 121),Z4109⟩,⟨Z541,Z1596,Z3412,Z541⟩,⟨Z806,(R u101 Z1988 101),Z3864,Z806⟩,⟨(R u85 Z1109 85),(R u110 Z2465 110),Z3979,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,(R u21 Z1456 21),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4151⟩,⟨(R Z586 u28 28),Z1635,Z3563,(R Z586 u28 28)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2046,Z3906,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z2626,Z4006,(R u56 (R u20 Z1189 20) 56)⟩⟩,⟨⟨Z287,Z1516,(R Z3183 u46 46),Z287⟩,⟨(R u110 Z707 110),(R u37 (R u1 Z1678 1) 37),Z3620,(R u110 Z707 110)⟩,⟨(R u20 Z941 20),(R u37 Z2291 37),Z3933,(R u20 Z941 20)⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2716 21) 37),Z4047,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1550,(R u127 Z3296 127),(R u1 Z408 1)⟩,⟨Z780,(R u98 Z1848 98),Z3784,Z780⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2391,Z3956,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1338 u74 74) u122 122),(R u127 Z2849 127),Z4072,(R (R Z1338 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z1426,(R u57 Z2947 57),Z4134⟩,⟨(R u107 Z545 107),Z1600,Z3467,(R u107 Z545 107)⟩,⟨Z813,(R u101 Z1998 101),Z3875,Z813⟩,⟨(R u21 Z1140 21),(R u57 Z2490 57),Z3986,(R u21 Z1140 21)⟩⟩,⟨⟨Z172,Z1496,(R (R Z3104 u108 108) u122 122),Z4158⟩,⟨(R (R Z614 u74 74) u108 108),Z1641,Z3570,(R (R Z614 u74 74) u108 108)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u107 Z2214 107),Z3916,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z2641 u123 123),Z4012,(R u56 (R u20 Z1195 20) 56)⟩⟩,⟨⟨Z305,Z1521,(R u127 Z3240 127),Z305⟩,⟨Z724,(R Z1787 u43 43),Z3725,Z724⟩,⟨Z956,(R u110 (R u106 Z2356 106) 110),Z3938,Z956⟩,⟨(R u121 Z1271 121),(R u101 (R u85 Z2742 85) 101),Z4053,(R u121 Z1271 121)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z1559,Z3303,(R (R Z455 u74 74) u105 105)⟩,⟨Z786,(R Z1869 u108 108),Z3827,Z786⟩,⟨(R u85 Z1064 85),(R u127 (R u107 Z2414 107) 127),Z3962,(R u85 Z1064 85)⟩,⟨(R Z1362 u28 28),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4077,(R Z1362 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1369,(R u57 Z2918 57),Z4092⟩,⟨Z476,Z1585,Z3321,Z476⟩,⟨Z793,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3832,Z793⟩,⟨(R u85 Z1073 85),(R u127 Z2424 127),Z3969,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1436,(R u57 Z2955 57),(R Z4141 u114 114)⟩,⟨(R u107 Z554 107),(R (R Z1628 u28 28) u64 64),Z3512,(R u107 Z554 107)⟩,⟨Z820,(R u56 Z2023 56),Z3881,Z820⟩,⟨(R u85 Z1166 85),(R (R Z2567 u34 34) u52 52),Z3994,(R u85 Z1166 85)⟩⟩,⟨⟨Z182,Z1507,(R u127 (R u121 Z3143 121) 127),Z182⟩,⟨Z645,Z1652,Z3598,Z645⟩,⟨(R u20 Z896 20),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3923,(R u20 Z896 20)⟩,⟨(R u56 Z1202 56),Z2681,Z4036,(R u56 Z1202 56)⟩⟩,⟨⟨Z378,Z1537,(R u127 (R Z3259 u123 123) 127),Z378⟩,⟨Z767,(R u107 Z1808 107),Z3763,Z767⟩,⟨(R Z985 u84 84),(R u110 (R u106 Z2367 106) 110),Z3945,(R Z985 u84 84)⟩,⟨(R Z1310 u28 28),(R u56 Z2767 56),Z4060,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1390 u123 123),(R u57 Z2923 57),(R Z4106 u114 114)⟩,⟨Z524,Z1591,Z3331,Z524⟩,⟨Z797,(R u101 Z1985 101),Z3860,Z797⟩,⟨(R u85 Z1104 85),(R u127 Z2428 127),Z3975,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1444 u84 84),Z3052,(R Z4146 u114 114)⟩,⟨Z559,(R (R Z1632 u28 28) u64 64),Z3521,Z559⟩,⟨Z827,(R u56 Z2031 56),Z3898,Z827⟩,⟨(R u85 Z1171 85),(R Z2618 u52 52),(R Z4002 u114 114),(R u85 Z1171 85)⟩⟩,⟨⟨(R Z191 u84 84),Z1513,(R Z3180 u64 64),(R Z191 u84 84)⟩,⟨(R Z668 u69 69),Z1657,Z3617,(R Z668 u69 69)⟩,⟨Z926,(R u44 Z2243 44),Z3928,Z926⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z2699 u84 84) u114 114) u120 120),Z4043,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨Z403,Z1543,(R u127 Z3291 127),Z403⟩,⟨Z775,Z1818,Z3778,Z775⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u110 (R Z2379 u102 102) 110),Z3952,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨Z1315,Z2806,Z4067,Z1315⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1421,(R u121 Z2941 121),Z4111⟩,⟨(R u107 Z542 107),(R u127 Z1597 127),Z3434,(R u107 Z542 107)⟩,⟨Z808,(R u101 Z1995 101),Z3866,Z808⟩,⟨(R u85 Z1112 85),(R u110 Z2475 110),Z3983,(R u85 Z1112 85)⟩⟩,⟨⟨(R u20 Z158 20),(R u85 Z1481 85),(R (R Z3100 u122 122) u123 123),Z4152⟩,⟨Z596,Z1637,Z3564,Z596⟩,⟨(R u21 (R u1 Z847 1) 21),Z2055,Z3909,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1190,Z2630,Z4007,Z1190⟩⟩,⟨⟨Z290,Z1518,(R (R Z3184 u46 46) u64 64),Z290⟩,⟨(R u110 Z713 110),(R u106 (R u98 Z1753 98) 106),Z3642,(R u110 Z713 110)⟩,⟨(R u20 Z943 20),(R u110 (R u101 Z2304 101) 110),Z3934,(R u20 Z943 20)⟩,⟨(R u57 Z1251 57),(R u37 (R u21 Z2719 21) 37),Z4048,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z443 65),Z1553,(R u127 Z3297 127),(R u65 Z443 65)⟩,⟨Z783,Z1850,Z3786,Z783⟩,⟨(R u85 Z1060 85),(R u107 Z2409 107),Z3958,(R u85 Z1060 85)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u127 Z2850 127),Z4073,(R (R Z1339 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z1427,(R u57 Z2948 57),Z4135⟩,⟨Z546,Z1606,Z3500,Z546⟩,⟨Z814,(R u101 Z2000 101),Z3876,Z814⟩,⟨(R u21 Z1142 21),(R (R Z2537 u97 97) u114 114),Z3987,(R u21 Z1142 21)⟩⟩,⟨⟨Z174,Z1500,Z3105,Z4159⟩,⟨(R (R Z615 u74 74) u108 108),Z1645,Z3572,(R (R Z615 u74 74) u108 108)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3918,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u56 Z1197 56),(R Z2642 u123 123),Z4013,(R u56 Z1197 56)⟩⟩,⟨⟨Z331,Z1527,(R u127 Z3245 127),Z331⟩,⟨Z745,(R u107 Z1796 107),Z3756,Z745⟩,⟨Z962,(R u110 Z2359 110),Z3940,Z962⟩,⟨(R u121 Z1277 121),(R u101 (R u85 Z2745 85) 101),Z4056,(R u121 Z1277 121)⟩⟩,⟨⟨Z462,Z1561,Z3309,Z462⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),Z3828,Z787⟩,⟨(R u85 Z1065 85),(R u107 Z2415 107),Z3964,(R u85 Z1065 85)⟩,⟨(R Z1363 u28 28),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4079,(R Z1363 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1373,(R u57 Z2919 57),Z4097⟩,⟨(R Z481 u42 42),(R u127 Z1586 127),Z3322,(R Z481 u42 42)⟩,⟨Z794,(R u37 Z1960 37),Z3854,Z794⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u127 (R u107 Z2425 107) 127),Z3972,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1439,(R u57 Z3001 57),(R Z4142 u114 114)⟩,⟨(R u107 Z556 107),(R (R Z1629 u28 28) u64 64),Z3515,(R u107 Z556 107)⟩,⟨Z821,(R u56 Z2025 56),Z3895,Z821⟩,⟨(R u85 Z1167 85),Z2594,Z3999,(R u85 Z1167 85)⟩⟩,⟨⟨Z185,Z1510,(R u127 (R u121 Z3144 121) 127),Z185⟩,⟨Z647,Z1654,Z3614,Z647⟩,⟨(R u20 Z897 20),(R u44 Z2240 44),Z3924,(R u20 Z897 20)⟩,⟨Z1216,(R (R (R Z2696 u84 84) u114 114) u120 120),Z4038,Z1216⟩⟩,⟨⟨Z400,Z1538,(R u127 (R Z3260 u123 123) 127),Z400⟩,⟨Z770,(R u107 Z1809 107),Z3764,Z770⟩,⟨(R u20 Z990 20),(R u110 (R u106 Z2368 106) 110),Z3946,(R u20 Z990 20)⟩,⟨(R Z1311 u28 28),(R u56 Z2768 56),Z4062,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z1391 u123 123),(R u57 Z2925 57),Z4107⟩,⟨Z529,(R u127 Z1592 127),Z3339,Z529⟩,⟨Z804,(R u101 Z1986 101),Z3861,Z804⟩,⟨(R u85 Z1106 85),Z2435,Z3976,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1445 u84 84),(R (R (R Z3074 u28 28) u52 52) u64 64),Z4148⟩,⟨Z565,Z1633,Z3524,Z565⟩,⟨Z830,Z2042,Z3901,Z830⟩,⟨Z1182,(R Z2619 u52 52),Z4003,Z1182⟩⟩,⟨⟨Z284,Z1514,(R (R Z3181 u46 46) u64 64),Z284⟩,⟨(R Z670 u69 69),Z1658,Z3618,(R Z670 u69 69)⟩,⟨(R (R Z932 u84 84) u114 114),(R u44 (R (R Z2245 u42 42) u43 43) 44),Z3931,(R (R Z932 u84 84) u114 114)⟩,⟨Z1235,Z2700,Z4044,Z1235⟩⟩,⟨⟨Z404,Z1544,(R u127 Z3293 127),Z404⟩,⟨Z777,(R u98 Z1845 98),Z3780,Z777⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2382,(R Z3953 u114 114),(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R Z1336 u122 122),(R u56 Z2812 56),Z4070,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1423,(R u121 Z2943 121),Z4112⟩,⟨Z543,(R u127 Z1598 127),Z3437,Z543⟩,⟨Z809,(R u101 Z1996 101),Z3868,Z809⟩,⟨(R u21 Z1130 21),(R Z2486 u108 108),Z3984,(R u21 Z1130 21)⟩⟩,⟨⟨(R u20 Z160 20),(R u85 Z1484 85),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4156⟩,⟨Z597,Z1638,Z3568,Z597⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2058 u102 102) u120 120),Z3913,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u56 Z1191 56),Z2636,Z4008,(R u56 Z1191 56)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z1519,(R u110 Z3200 110),(R (R Z296 u69 69) u102 102)⟩,⟨(R u110 Z717 110),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),Z3668,(R u110 Z717 110)⟩,⟨(R u20 Z944 20),(R u110 (R u101 Z2310 101) 110),Z3935,(R u20 Z944 20)⟩,⟨(R u121 Z1265 121),(R u37 (R u21 Z2720 21) 37),Z4050,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z446 65),Z1554,(R u127 Z3300 127),(R u65 Z446 65)⟩,⟨Z784,Z1854,Z3787,Z784⟩,⟨(R u85 Z1061 85),(R u127 Z2411 127),Z3959,(R u85 Z1061 85)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z2855 u120 120),Z4074,(R (R Z1340 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1430,(R u57 Z2950 57),Z4136⟩,⟨(R u107 Z547 107),Z1608,Z3508,(R u107 Z547 107)⟩,⟨Z815,Z2009,Z3877,Z815⟩,⟨(R u85 Z1156 85),(R (R Z2562 u34 34) u52 52),Z3988,(R u85 Z1156 85)⟩⟩,⟨⟨Z176,Z1501,(R u57 Z3111 57),Z4165⟩,⟨(R Z616 u108 108),Z1648,Z3574,(R Z616 u108 108)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3919,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u20 Z1199 20),(R Z2644 u123 123),Z4014,(R u20 Z1199 20)⟩⟩,⟨⟨Z334,Z1529,(R u127 Z3247 127),Z334⟩,⟨Z749,Z1797,Z3759,Z749⟩,⟨Z980,(R u110 (R u106 Z2361 106) 110),Z3941,Z980⟩,⟨Z1282,(R u101 (R u85 Z2746 85) 101),(R Z4057 u114 114),Z1282⟩⟩,⟨⟨Z465,Z1565,(R Z3316 u120 120),Z465⟩,⟨Z789,(R u101 Z1895 101),Z3829,Z789⟩,⟨(R u85 Z1066 85),(R u127 Z2416 127),Z3965,(R u85 Z1066 85)⟩,⟨(R Z1364 u28 28),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4085,(R Z1364 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
