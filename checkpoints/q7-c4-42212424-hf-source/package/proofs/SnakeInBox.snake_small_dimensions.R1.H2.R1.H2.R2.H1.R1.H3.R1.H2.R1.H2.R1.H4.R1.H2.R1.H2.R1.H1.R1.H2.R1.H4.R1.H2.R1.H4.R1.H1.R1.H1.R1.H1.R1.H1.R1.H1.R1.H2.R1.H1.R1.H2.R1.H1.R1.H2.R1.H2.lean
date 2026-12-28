import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 127008023044231) (lf 3416479) (lf 9518817198302440767492)) (node (lf 12147990677) (lf 1761367) (lf 12080414772) (lf 12147990677)) (node (lf 1351843) (lf 15638249672) (lf 1351843) (lf 1351843)) (node (lf 16711622839) (lf 16040845503) (lf 16711622839) (lf 16711622839))) (node (node (lf 13221666949) (lf 1794253) (lf 98966247473176) (lf 13221666949)) (node (lf 118209782145171) (lf 15101305051) (lf 15033983072) (lf 118209782145171)) (node (lf 1532077) (lf 202317522370608) (lf 1532077) (lf 1532077)) (node (lf 12684992669) (lf 17249018081) (lf 12684992669) (lf 12684992669))) (node (node (lf 110510650499205) (lf 14027448463) (lf 109961632350236) (lf 110510650499205)) (node (lf 828750302635278472) (lf 123710025195679) (lf 15772418144) (lf 828750302635278472)) (node (lf 16040583343) (lf 2040055) (lf 16040583343) (lf 16040583343)) (node (lf 12819292335) (lf 3506487) (lf 12819292335) (lf 12819292335))) (node (node (lf 7674638256168252833928) (lf 114912724066449) (lf 138549069316126) (lf 7674638256168252833928)) (node (lf 53328528793617) (lf 1585320401457348640) (lf 53328528793617) (lf 53328528793617)) (node (lf 846776247694688404) (lf 140754200477880) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1153024871049330848) (lf 3359079) (lf 1153024871049330848) (lf 1153024871049330848)))) (node (node (node (lf 1204359) (lf 8486466157489704943750) (lf 86871082516496) (lf 1204359)) (node (lf 30238247673875) (lf 1108007568553951430) (lf 138550545711156) (lf 30238247673875)) (node (lf 1351717) (lf 1958123) (lf 1351717) (lf 1351717)) (node (lf 136901614280857) (lf 1153058959534047422) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 11208417415) (lf 1053962173398220994) (lf 117657945423896) (lf 11208417415)) (node (lf 7895918115861830975622) (lf 15101305037) (lf 117661166649416) (lf 7895918115861830975622)) (node (lf 11879686309) (lf 2023603) (lf 11879686309) (lf 11879686309)) (node (lf 139100905971869) (lf 3547567) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 86321394720901) (lf 14966972559) (lf 126454307012636) (lf 86321394720901)) (node (lf 981886983818403986) (lf 15101321423) (lf 1925220) (lf 981886983818403986)) (node (lf 11879702673) (lf 2023655) (lf 11879702673) (lf 11879702673)) (node (lf 12819341489) (lf 3490121) (lf 12819341489) (lf 12819341489))) (node (node (lf 7748434236364146507923) (lf 1794259) (lf 13423108168) (lf 7748434236364146507923)) (node (lf 10805829789) (lf 1153045214564942032) (lf 10805829789) (lf 10805829789)) (node (lf 170427993604118) (lf 16980598971) (lf 170427993604118) (lf 170427993604118)) (node (lf 1859779) (lf 3539303) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597587) (lf 1477224663142137864) (lf 117657408552976) (lf 1597587)) (node (lf 47832447049751) (lf 1108007568553853078) (lf 123157516910646) (lf 47832447049751)) (node (lf 3691307015) (lf 8389501029) (lf 3691307015) (lf 3691307015)) (node (lf 16845873339) (lf 17249050849) (lf 16845873339) (lf 16845873339))) (node (node (lf 1677795333) (lf 14832738501) (lf 15771828248) (lf 1677795333)) (node (lf 1261021641035644936) (lf 14832738461) (lf 138551887888456) (lf 1261021641035644936)) (node (lf 11611185293) (lf 1728691) (lf 11611185293) (lf 11611185293)) (node (lf 1564859) (lf 3424537) (lf 1564859) (lf 1564859))) (node (node (lf 918828891648401540) (lf 6510223437) (lf 100066161770526) (lf 918828891648401540)) (node (lf 122606352326807) (lf 14967070879) (lf 136354877866086) (lf 122606352326807)) (node (lf 12148170899) (lf 16577781943) (lf 12148170899) (lf 12148170899)) (node (lf 17248542881) (lf 3490135) (lf 17248542881) (lf 17248542881))) (node (node (lf 10537312403) (lf 14698569875) (lf 1925283) (lf 10537312403)) (node (lf 15100813471) (lf 1053968771877191842) (lf 15100813471) (lf 15100813471)) (node (lf 9076653869361651925142) (lf 1711436585126035516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13758931077) (lf 3539313) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 13221568645) (lf 1044949476249731208) (lf 138548129792016) (lf 13221568645)) (node (lf 87421443301511) (lf 14832853147) (lf 138550679928886) (lf 87421443301511)) (node (lf 162730942447652) (lf 16040911023) (lf 162730942447652) (lf 162730942447652)) (node (lf 16980091067) (lf 2105569) (lf 16980091067) (lf 16980091067))) (node (node (lf 84122371432583) (lf 15906480269) (lf 10940022812) (lf 84122371432583)) (node (lf 101715631349911) (lf 53332690034719) (lf 136353804124246) (lf 101715631349911)) (node (lf 12819243183) (lf 991285) (lf 12819243183) (lf 12819243183)) (node (lf 1564847) (lf 3424553) (lf 1564847) (lf 1564847))) (node (node (lf 927837191354310790) (lf 6510223377) (lf 123155906297886) (lf 927837191354310790)) (node (lf 18144022470681) (lf 8265145767599913156766) (lf 138555109113976) (lf 18144022470681)) (node (lf 103916265447573) (lf 136905775456441) (lf 103916265447573) (lf 103916265447573)) (node (lf 855787295642878112) (lf 3473761) (lf 855787295642878112) (lf 855787295642878112))) (node (node (lf 99516071190661) (lf 14765670548) (lf 13087703092) (lf 99516071190661)) (node (lf 15100813465) (lf 196819494158374) (lf 15100813465) (lf 15100813465)) (node (lf 12416639157) (lf 1153060609606779068) (lf 12416639157) (lf 12416639157)) (node (lf 118211393167559) (lf 3473785) (lf 118211393167559) (lf 118211393167559))))) (node (node (node (node (lf 1106053) (lf 7896134315035445444742) (lf 3383707) (lf 1106053)) (node (lf 12147925125) (lf 188022797295638) (lf 126455917625396) (lf 12147925125)) (node (lf 1368227) (lf 893035) (lf 1368227) (lf 1368227)) (node (lf 136901614297241) (lf 1153058960071049438) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13221798021) (lf 1695939) (lf 100065759117336) (lf 13221798021)) (node (lf 118209782210711) (lf 139103322218715) (lf 1597540) (lf 118209782210711)) (node (lf 1532079) (lf 202317387923504) (lf 1532079) (lf 1532079)) (node (lf 16980091053) (lf 3326211) (lf 16980091053) (lf 16980091053))) (node (node (lf 110511187370117) (lf 14966972615) (lf 117658213859356) (lf 110511187370117)) (node (lf 828750302635262088) (lf 123710025162959) (lf 136354475212896) (lf 828750302635262088)) (node (lf 16040452239) (lf 16712130791) (lf 16040452239) (lf 16040452239)) (node (lf 12819292319) (lf 3522871) (lf 12819292319) (lf 12819292319))) (node (node (lf 10134659219) (lf 123709085524113) (lf 12080930868) (lf 10134659219)) (node (lf 53328528777241) (lf 12986944728738600452128) (lf 53328528777241) (lf 53328528777241)) (node (lf 846777897163456660) (lf 140754200363192) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1614019) (lf 3424615) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1335431) (lf 1646665) (lf 98965710602256) (lf 1335431)) (node (lf 30238650343447) (lf 999917328870719638) (lf 13087719478) (lf 30238650343447)) (node (lf 6778298373) (lf 1925347) (lf 6778298373) (lf 6778298373)) (node (lf 16711622809) (lf 1153056760510791870) (lf 16711622809) (lf 16711622809))) (node (node (lf 13355901063) (lf 14027432133) (lf 123155503644696) (lf 13355901063)) (node (lf 7896026205551422750854) (lf 16980386013) (lf 123158724870216) (lf 7896026205551422750854)) (node (lf 12685025453) (lf 2056403) (lf 12685025453) (lf 12685025453)) (node (lf 9298010295745849426076) (lf 3383707) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 95117487743109) (lf 16040714383) (lf 136349911810076) (lf 95117487743109)) (node (lf 8117414157133615939732) (lf 123710025097375) (lf 16643981412) (lf 8117414157133615939732)) (node (lf 11879686289) (lf 2023639) (lf 11879686289) (lf 11879686289)) (node (lf 12819341473) (lf 3342667) (lf 12819341473) (lf 12819341473))) (node (node (lf 1220629) (lf 1728659) (lf 14362632278) (lf 1220629)) (node (lf 88521357598865) (lf 1153045214564941984) (lf 88521357598865) (lf 88521357598865)) (node (lf 1396149973036613654) (lf 2056411) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1613893) (lf 3441009) (lf 1613893) (lf 1613893)))) (node (node (node (lf 873787397950718084) (lf 110514274869385) (lf 123154966773776) (lf 873787397950718084)) (node (lf 87421443301523) (lf 9076798001593970114710) (lf 12214632502) (lf 87421443301523)) (node (lf 6912663591) (lf 130307833036972) (lf 6912663591) (lf 6912663591)) (node (lf 1548349) (lf 2105597) (lf 1548349) (lf 1548349))) (node (node (lf 1677860873) (lf 15906480325) (lf 136349643374616) (lf 1677860873)) (node (lf 1261025489527685128) (lf 16980353181) (lf 123159664394326) (lf 1261025489527685128)) (node (lf 15906218149) (lf 1126035161941164210) (lf 15906218149) (lf 15906218149)) (node (lf 12819292319) (lf 3473689) (lf 12819292319) (lf 12819292319))) (node (node (lf 87420906365063) (lf 6510223433) (lf 13087522846) (lf 87420906365063)) (node (lf 7010483411371519295630) (lf 14967038159) (lf 138553901154406) (lf 7010483411371519295630)) (node (lf 12550856883) (lf 16577650871) (lf 12550856883) (lf 12550856883)) (node (lf 12685090977) (lf 3375457) (lf 12685090977) (lf 12685090977))) (node (node (lf 12147925139) (lf 14832787605) (lf 16644333688) (lf 12147925139)) (node (lf 10805813401) (lf 1892455) (lf 10805813401) (lf 10805813401)) (node (lf 9076626847213796245654) (lf 141304224768221) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 918844288368394372) (lf 3375481) (lf 918844288368394372) (lf 918844288368394372)))) (node (node (node (lf 11074117765) (lf 12175328519692063703106) (lf 85772107743256) (lf 11074117765)) (node (lf 118208171548823) (lf 9224371956933029675162) (lf 13423370312) (lf 118208171548823)) (node (lf 162730942447624) (lf 16040714415) (lf 162730942447624) (lf 162730942447624)) (node (lf 12685058221) (lf 141304224751841) (lf 12685058221) (lf 12685058221))) (node (node (lf 110510650499207) (lf 14027448519) (lf 98966515908636) (lf 110510650499207)) (node (lf 101715631349909) (lf 53332690001951) (lf 138552827412566) (lf 101715631349909)) (node (lf 16040468655) (lf 1024101) (lf 16040468655) (lf 16040468655)) (node (lf 1564831) (lf 3522857) (lf 1564831) (lf 1564831))) (node (node (lf 6493974569610265067656) (lf 123709085573321) (lf 10604019742) (lf 6493974569610265067656)) (node (lf 53328528793629) (lf 1843297) (lf 53328528793629) (lf 53328528793629)) (node (lf 846777897163571364) (lf 141303956185273) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1153025970829459616) (lf 3490145) (lf 1153025970829459616) (lf 1153025970829459616))) (node (node (lf 10268876933) (lf 14094467220) (lf 109963242962996) (lf 10268876933)) (node (lf 15100813457) (lf 9076870067985174806694) (lf 15100813457) (lf 15100813457)) (node (lf 101717107974297) (lf 1139548160517701820) (lf 101717107974297) (lf 101717107974297)) (node (lf 127008023060679) (lf 3506553) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 1335429) (lf 8486430125394151096454) (lf 83572547584016) (lf 1335429)) (node (lf 6641530511650192507012) (lf 188022327394326) (lf 15772057652) (lf 6641530511650192507012)) (node (lf 1466531) (lf 909419) (lf 1466531) (lf 1466531)) (node (lf 12416622745) (lf 1153058960071049406) (lf 12416622745) (lf 12416622745))) (node (node (lf 10134560903) (lf 1794255) (lf 13087473688) (lf 10134560903)) (node (lf 118209782145159) (lf 16980353243) (lf 16644595832) (lf 118209782145159)) (node (lf 1532067) (lf 2056439) (lf 1532067) (lf 1532067)) (node (lf 16980091037) (lf 3350935) (lf 16980091037) (lf 16980091037))) (node (node (lf 900799099506311300) (lf 16040714439) (lf 123155772080156) (lf 900799099506311300)) (node (lf 87421711769747) (lf 15101321431) (lf 138553498501216) (lf 87421711769747)) (node (lf 1450033) (lf 16712130775) (lf 1450033) (lf 1450033)) (node (lf 12819226783) (lf 3424585) (lf 12819226783) (lf 12819226783))) (node (node (lf 10403094675) (lf 941365585509941392) (lf 12215148598) (lf 10403094675)) (node (lf 53328528777233) (lf 1585320401457250336) (lf 53328528777233) (lf 53328528777233)) (node (lf 1499191) (lf 2072827) (lf 1499191) (lf 1499191)) (node (lf 1630403) (lf 3457383) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597575) (lf 1477220814650114056) (lf 100065222246416) (lf 1597575)) (node (lf 47830836387863) (lf 1108007568553951382) (lf 109963377180726) (lf 47830836387863)) (node (lf 94569074278532) (lf 2056427) (lf 94569074278532) (lf 94569074278532)) (node (lf 1116994424628740248) (lf 1126035162746568894) (lf 1116994424628740248) (lf 1116994424628740248))) (node (node (lf 1122313) (lf 14832771277) (lf 10201366552) (lf 1122313)) (node (lf 1253401) (lf 139103322218701) (lf 13422592072) (lf 1253401)) (node (lf 15906250925) (lf 2056371) (lf 15906250925) (lf 15906250925)) (node (lf 1564735) (lf 3375385) (lf 1564735) (lf 1564735))) (node (node (lf 95118293082253) (lf 1712209) (lf 10940039198) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 15101321375) (lf 16912449636) (lf 8117414157133615890572)) (node (lf 12282405043) (lf 2023607) (lf 12282405043) (lf 12282405043)) (node (lf 12819308721) (lf 3359063) (lf 12819308721) (lf 12819308721))) (node (node (lf 29139004497941) (lf 14698602707) (lf 15033720928) (lf 29139004497941)) (node (lf 10805829785) (lf 1153045214564843680) (lf 10805829785) (lf 10805829785)) (node (lf 7010591510958326464662) (lf 2056379) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13758963909) (lf 3457393) (lf 13758963909) (lf 13758963909)))) (node (node (node (lf 10000343173) (lf 1044949476249747652) (lf 9664495632) (lf 10000343173)) (node (lf 100615582834835) (lf 14967087323) (lf 126456051843126) (lf 100615582834835)) (node (lf 127005875364007) (lf 1957999) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685107381) (lf 17249018081) (lf 12685107381) (lf 12685107381))) (node (node (lf 4899086345) (lf 13758931085) (lf 138548666662936) (lf 4899086345)) (node (lf 1261025489527668744) (lf 9298167940976811278492) (lf 14362116182) (lf 1261025489527668744)) (node (lf 15906349229) (lf 1024121) (lf 15906349229) (lf 15906349229)) (node (lf 1564855) (lf 3490073) (lf 1564855) (lf 1564855))) (node (node (lf 96217938911367) (lf 53331750363153) (lf 109961766567966) (lf 96217938911367)) (node (lf 8191210140627843072142) (lf 14967038111) (lf 16644923512) (lf 8191210140627843072142)) (node (lf 12282388627) (lf 2039929) (lf 12282388627) (lf 12282388627)) (node (lf 17248526513) (lf 3408225) (lf 17248526513) (lf 17248526513))) (node (node (lf 99516339658901) (lf 14832672917) (lf 16912769148) (lf 99516339658901)) (node (lf 15100813469) (lf 196819964190790) (lf 15100813469) (lf 15100813469)) (node (lf 9076653869361651826838) (lf 1153060609606910172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630279) (lf 3408249) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13221601413) (lf 1695949) (lf 86871619387416) (lf 13221601413)) (node (lf 118207768879239) (lf 1810525) (lf 14362001475) (lf 118207768879239)) (node (lf 162730942431240) (lf 1076488969238724782) (lf 162730942431240) (lf 162730942431240)) (node (lf 12685058205) (lf 17249050873) (lf 12685058205) (lf 12685058205))) (node (node (lf 110511187370119) (lf 14966989007) (lf 100066027552796) (lf 110511187370119)) (node (lf 828750302635278484) (lf 123710025195735) (lf 15033204832) (lf 828750302635278484)) (node (lf 11745419407) (lf 1024053) (lf 11745419407) (lf 11745419407)) (node (lf 12819325111) (lf 3359031) (lf 12819325111) (lf 12819325111))) (node (node (lf 7674638247921714299016) (lf 114912858284177) (lf 126454441230366) (lf 7674638247921714299016)) (node (lf 18144022437905) (lf 1585320401457348688) (lf 18144022437905) (lf 18144022437905)) (node (lf 846777897163571348) (lf 140754200477928) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1153025970829394080) (lf 3514795) (lf 1153025970829394080) (lf 1153025970829394080))) (node (node (lf 12147957909) (lf 120960373522580) (lf 117659824472116) (lf 12147957909)) (node (lf 303139) (lf 136904835915977) (lf 303139) (lf 303139)) (node (lf 136901614297269) (lf 1153060608667254972) (lf 136901614297269) (lf 136901614297269)) (node (lf 118210990497927) (lf 3539321) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 1597573) (lf 8486466154191170060422) (lf 85771570872336) (lf 1597573)) (node (lf 1237015) (lf 1540282755446259734) (lf 136351522422836) (lf 1237015)) (node (lf 1859747) (lf 1941739) (lf 1859747) (lf 1859747)) (node (lf 16711622837) (lf 1153058960070918334) (lf 16711622837) (lf 16711622837))) (node (node (lf 13355786375) (lf 1794243) (lf 109961363914776) (lf 13355786375)) (node (lf 6715326495144419672198) (lf 14832853149) (lf 16913031292) (lf 6715326495144419672198)) (node (lf 1053944579064430754) (lf 2023635) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 139100905971885) (lf 3482023) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 900803497552822404) (lf 16040845519) (lf 10469802012) (lf 900803497552822404)) (node (lf 981886983952629915) (lf 123710025162911) (lf 15435874404) (lf 981886983952629915)) (node (lf 401425) (lf 16712130743) (lf 401425) (lf 401425)) (node (lf 12819341497) (lf 3457353) (lf 12819341497) (lf 12819341497))) (node (node (lf 14161191059) (lf 1761491) (lf 1597603) (lf 14161191059)) (node (lf 53328528744465) (lf 1585320401323032608) (lf 53328528744465) (lf 53328528744465)) (node (lf 170428463505430) (lf 16980599003) (lf 170428463505430) (lf 170428463505430)) (node (lf 1728707) (lf 3506535) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1335443) (lf 1477224663142154248) (lf 109960827043856) (lf 1335443)) (node (lf 47832447000599) (lf 1108003719927611542) (lf 117659958689846) (lf 47832447000599)) (node (lf 1368103) (lf 1941613) (lf 1368103) (lf 1368103)) (node (lf 12819341499) (lf 17249050873) (lf 12819341499) (lf 12819341499))) (node (node (lf 1677795335) (lf 15906513101) (lf 126454038577176) (lf 1677795335)) (node (lf 1261025489527685140) (lf 16980353229) (lf 136352864600136) (lf 1261025489527685140)) (node (lf 12684992677) (lf 1859763) (lf 12684992677) (lf 12684992677)) (node (lf 12819325087) (lf 3408153) (lf 12819325087) (lf 12819325087))) (node (node (lf 112710479126669) (lf 6510223439) (lf 98966650126366) (lf 112710479126669)) (node (lf 1302559) (lf 14967070935) (lf 15772467302) (lf 1302559)) (node (lf 12550840499) (lf 16577781975) (lf 12550840499) (lf 12550840499)) (node (lf 12819308705) (lf 3473751) (lf 12819308705) (lf 12819308705))) (node (node (lf 99516071190675) (lf 14430134419) (lf 1335396) (lf 99516071190675)) (node (lf 10805829777) (lf 1153045214430625952) (lf 10805829777) (lf 10805829777)) (node (lf 9076653869361651925158) (lf 2072701) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13490495621) (lf 3482023) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 11074084997) (lf 936859236700815496) (lf 136349106503696) (lf 11074084997)) (node (lf 118207768879251) (lf 16846135515) (lf 136351656640566) (lf 118207768879251)) (node (lf 3288653833) (lf 16040911055) (lf 3288653833) (lf 3288653833)) (node (lf 12685107357) (lf 2105593) (lf 12685107357) (lf 12685107357))) (node (node (lf 4899151881) (lf 15906611405) (lf 86871887822876) (lf 4899151881)) (node (lf 88520954929289) (lf 1826911) (lf 15772336214) (lf 88520954929289)) (node (lf 15906218125) (lf 991333) (lf 15906218125) (lf 15906218125)) (node (lf 12819226783) (lf 3522841) (lf 12819226783) (lf 12819226783))) (node (node (lf 113811198828687) (lf 5436416017) (lf 117658348077086) (lf 113811198828687)) (node (lf 1318945) (lf 14966972575) (lf 16913358972) (lf 1318945)) (node (lf 1482805) (lf 3080313) (lf 1482805) (lf 1482805)) (node (lf 17248526497) (lf 3440993) (lf 17248526497) (lf 17248526497))) (node (node (lf 10537345173) (lf 14765670596) (lf 100067638165556) (lf 10537345173)) (node (lf 10805780625) (lf 196819964190758) (lf 10805780625) (lf 10805780625)) (node (lf 9076653868811560468630) (lf 1153060609606910140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 56630687899719) (lf 3449251) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 11074183301) (lf 1679555) (lf 10939990040) (lf 11074183301)) (node (lf 118209782161559) (lf 68725987057693) (lf 14362894422) (lf 118209782161559)) (node (lf 1433773) (lf 7449747505) (lf 1433773) (lf 1433773)) (node (lf 16980091061) (lf 17249050849) (lf 16980091061) (lf 16980091061))) (node (node (lf 84122371432581) (lf 16040730831) (lf 13087506460) (lf 84122371432581)) (node (lf 828746454143238280) (lf 15101321435) (lf 126458870415456) (lf 828746454143238280)) (node (lf 16040452263) (lf 827445) (lf 16040452263) (lf 16040452263)) (node (lf 105015642808479) (lf 3473719) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 7674638256168252850316) (lf 123709085556937) (lf 136350046027806) (lf 7674638256168252850316)) (node (lf 53328528793625) (lf 12986944728738600452128) (lf 53328528793625) (lf 53328528793625)) (node (lf 828761849185206420) (lf 1153058410315186360) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1153025970560958624) (lf 3539297) (lf 1153025970560958624) (lf 1153025970560958624))) (node (node (lf 10537312389) (lf 14765555860) (lf 123157382692916) (lf 10537312389)) (node (lf 319523) (lf 16644907238) (lf 319523) (lf 319523)) (node (lf 12416639129) (lf 16577847487) (lf 12416639129) (lf 12416639129)) (node (lf 127008023109831) (lf 3391869) (lf 127008023109831) (lf 127008023109831))))))
set_option maxRecDepth 65536 in
private def p2743024 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b60b6832902e9 0x5d61d883f707ad 0x49a26dc14d02e1 0xbba0d8c1b10372) (w 0x8d402844dd8732 0x8d60c2815c80a3 0xb4c14444df833a 0x100c1e644e18696)) (q (w 0xe9c1f282f889c7 0x100c1de42f9879e 0x2bc0b383ad074f 0xffe20083fe89cb) (w 0x1006193832b0705 0x139e1ba832b04f1 0xdd2274c09102cd 0xd2c14644eb86ca))) (q (q (w 0xa2c193829089db 0x20c0f7827a8517 0x5540a980c88523 0xe741d084c48193) (w 0x6bc0db812682a7 0xd941c98378835f 0x13be03e8278836f 0x6da278c36506f1)) (q (w 0x100c1e944f3833e 0x13de1cc82ea89eb 0xe441b281a706f1 0x13ee1c7835c89f3) (w 0x13f61cb839309b1 0x13fe1f283ef079d 0x5c20b6c1c302d9 0x13d41e645018386)))) (q (q (q (w 0xf6e1ee83da879b 0xdda281c1ed04ed 0xe44278450586ca 0x141e194815c89e3) (w 0xdea284c1ed04fd 0xd82285c29d061e 0xd141b0450d8682 0x14461a383608a1f)) (q (w 0x144e039815102b9 0xde228ac1fd0025 0x6ec0ef4517833e 0x6a41bc451981da) (w 0x146e1b481268353 0x49a28ec2b304f1 0x1294009451f8252 0xd940d444a588e6))) (q (q (w 0x6f409341a98566 0x14560f28514837b 0xdf2290c0f90965 0x100c1f04523861e) (w 0x100e15584f087c3 0x149607980750185 0x114e22684530025 0xcca293c39706b9)) (q (w 0xac42844529852e 0x14b607282e28a57 0x14be210817d0845 0x14bc0c1818908ed) (w 0xdce1b983328307 0xf161eb83f70789 0xe0a297c2e5041e 0xfdc1dc453186ca))))) (q (q (q (q (w 0x14ce14e827c8773 0xe8a27ac4f50779 0xf741e843a3874a 0xb9a1e8c3c1074b) (w 0xdb4093453584a6 0xf461e8816886db 0xf221d7c3ff075d 0xd0c1ae43c987ba)) (q (w 0xede1d483b68a6f 0x7840ef81a1035d 0xcc05940e981d2 0x14e60a6815a8343) (w 0xf0a1ddc3a90775 0x65409343a98752 0xfb61f783ec8787 0x4bc0ae43d987b2))) (q (q (w 0xf1e1f783c68a77 0x5f426d453d8766 0x23c1e882848a7f 0xdb6186836c87a3) (w 0xe121d8c3f70761 0xef40b4454186ca 0x31406543ab8756 0x32e29e80b2818b)) (q (w 0xf0a1dec2670519 0x99c13d43c38336 0x3c00580a88a7b 0x76c0a483c28153) (w 0x52c0d8454383be 0x56a2a2c1db03c2 0x4b41bb832d0252 0xb0e16182888a8f)))) (q (q (q (w 0x152613682bd0511 0x152e0f0812902c5 0x103e01b8033081d 0x15360cf84d70785) (w 0x4840a7810d02b5 0xc841fb83ea8a9f 0x57a1f1c2f707c6 0xfde03c80c3002e)) (q (w 0x1546156825f05dd 0x4321f2c3ef07c9 0x4be0af815d025e 0x9fa1f7c2c705d9) (w 0x52c0d74553853a 0x5ba2aac1db03c2 0x58a0b7c34d036a 0x147a2abc015002e))) (q (q (w 0x58c0a7851f8272 0x9ea2acc1e102ba 0x1576133855b80fa 0x22afc22f05dd) (w 0xd410840018746 0x7060e081bc806b 0x13b21d1c53b02bd 0x51c20244ed858a)) (q (w 0x6d41a684da8a77 0x95e12b840489b7 0xdb2202c2ab04f1 0x664093436d8276) (w 0x48c0d545618346 0x4ec2a04123823e 0x6413d41ab8ac2 0xcb418383768ac7)))))) (q (q (q (q (q (w 0x67c0ed815d0ab2 0xe24192838a8ab3 0x5340a880aa8713 0x6c098810c8717) (w 0x7600e80508037 0x82200dc1010035 0xc2418e405183ca 0x8160f282048263)) (q (w 0x80a104c1e905e1 0x78c0f9420383ca 0x81e0f2820683e7 0x432178c3070625) (w 0xd1c29f410d8202 0xc761a2835c8627 0x147a26dc17909b5 0x1d426f451f8202))) (q (q (w 0x137e0c2852480eb 0x153a0d3c1a70a8d 0x3bc2aa4125824a 0x6ae0ea81aa8a4b) (w 0xed20eac3cb0435 0x88c009421b87ba 0x79e0f380128447 0x4a0f1c1e30025)) (q (w 0x7a400941e583ca 0x87e10f801283d3 0x4a113c2270025 0x126c00943b58946) (w 0xf7625380128797 0x4a24dc49f0025 0x1094009448b8916 0x127e2508012884b)))) (q (q (q (w 0x4a23cc4790025 0x441144013887e 0x10fe23382288023 0x8a2003c0070451) (w 0x11c421f400d801a 0x82608382088453 0xed20f4c10703d1 0x11a41e543b588de)) (q (w 0xf7623a83dc8797 0x122a21fc46b0935 0x107c212446788ca 0x11c6236849e884b) (w 0x4a23cc46308f1 0x7240d540138872 0xe8c00b810c8357 0x4425241c982be))) (q (q (w 0x122e26a8007001a 0xbc424dc13506f1 0x9fc119832b093f 0xaac250c4e704f2) (w 0x127e24f83748947 0x129e19a83370999 0x139e19b83390901 0x14fe13b8233093d)) (q (w 0x151e15584eb06ca 0x77a095c12b06d9 0x6ae2b081ab0372 0x76c0a4814b0379) (w 0x6ac0ed41bd83c2 0xdb600f815a8357 0x4e40938125029e 0x15640f081db034e))))) (q (q (q (q (w 0x69e09982f0824b 0xde40ad854f846e 0x1556192832906ee 0xdf41bc812d0a35) (w 0x15661b283868a37 0x432092c19f0249 0x56c0ae801f0266 0x15961be8379065a)) (q (w 0x159e0a58149024d 0x7522b4c02d00c1 0xdea0eac24f04a2 0x13c0b082f1065a) (w 0x136066801b009a 0xbda08bc11702d5 0x142c191424f8226 0xadc1c1425185ce))) (q (q (w 0xa7419082e1062a 0xd942828379061e 0x15a4059450b8696 0xc822b4c08b049a) (w 0x462181c303060a 0x207ec0ff01fa 0x59a017c031005e 0x44400080318112)) (q (w 0xbc08e811b0216 0x28c28040018062 0xbe1a9814d02f2 0x148a018c34b0ab1) (w 0x2261738323053a 0x28e0da81bb08a1 0xddc07fc23705e1 0x4460dd845e8217)))) (q (q (q (w 0xc412382cf0915 0x58208dc34b0a82 0x2d408e806b0212 0x72182c3b90762) (w 0x33413e804d026e 0x76159808106f6 0x204066801b02c1 0x204026401b8566)) (q (w 0x10dc204804d8566 0x104402684428763 0xb540dd8030809b 0x37c1d880318726) (w 0x13406b80e301ce 0xec606b80e301ce 0x6e00d832d0039 0x142a00ec1290219))) (q (q (w 0xfec1ed83b10726 0x4a61ab83f907da 0x422b82b903a9 0xadc1c481ad0376) (w 0xa7419082e1062a 0x14140448379061e 0xea41d8839306ca 0xeec07e83fb07b6)) (q (w 0xfe41f6830307fa 0x625a849d06ae 0xbfc12682750431 0xc941a8825106f6) (w 0xdc04384a902e6 0x4cc057810f005a 0x4340358119023a 0x14e40ae8109003e))))))) (q (q (q (q (q (q (w 0xff41dd83b70762 0xfe41f683fb07b6 0x4247814d06ae 0x424781790252) (w 0x6c22540018252 0xde200fc0d701c6 0x141408d8089846e 0x7e427040fd86ca)) (q (w 0x8dc152848a8213 0x43e1b2850506f2 0x145208cc2af0a05 0x9e414480650106) (w 0x122c15282cf0536 0x99c23981090232 0x3f208dc34b06ca 0x2cc27e808b0222))) (q (q (w 0x942088c36f076e 0x94c08883df07e2 0xd9408d84af006e 0x942088c267003e) (w 0x94c18283d707d6 0xd9408d84af006e 0x7c0888497029a 0x67c00084b904ce)) (q (w 0x7e1c981dc8003 0x7a088c3930ab1 0x38c21b81bb01ae 0x28c00f411d81be) (w 0x92c02c401f819e 0xbc20641298076 0x6c08e402f81de 0x35c071804d04ce)))) (q (q (q (w 0x6e0008147028a 0x14c2026c0370165 0x18402f848d0252 0x10341268253056e) (w 0x6e417382e1026e 0xa7415782f1036a 0xe4c0db850503ba 0x51c0a2801f0696)) (q (w 0x7e1ab83fb07b6 0xb9c0f5806b0a65 0xdc1298211016a 0x4a614e81b6823b) (w 0x6ec2ac417385ce 0x54419941d58726 0x133c05383650412 0xa2414681fb03fa))) (q (q (w 0x45c059421184ce 0xe4c2ac808b035a 0x93c0ea821108aa 0xb8208bc165015a) (w 0x45c094c2b70252 0x45e0b9831f0696 0xfcc1f083a9003e 0xf241ed8267023a)) (q (w 0xd5c1fe83b707f6 0x115c2b4848e803f 0x6ec0da82e7026e 0x77414e82af05e2) (w 0x10441c981b70a0a 0x40a38145003e 0xfec1ed83fd076e 0x4c200fc01b06ae))))) (q (q (q (q (w 0x123410882f30212 0xe1c29881b50372 0x99c1b2834b0726 0x51c056802f0252) (w 0xf241ed8267023a 0xd5c1fe83b707f6 0xea4133811d022e 0xfcc1f083fd076e)) (q (w 0xd5c1fd83db0792 0x45e19b84b4805f 0x400d801f005e 0x155c023401b833e) (w 0x17c02e81cf004a 0x8fc122824b0526 0xbc416981370a62 0x141407e810f055e))) (q (q (w 0x13f41a5811b036e 0x12e420b819f04ce 0x40a281470036 0x129c000c0ad06de) (w 0x7e19d84ca8037 0x6000801b09b2 0x141200dc06b04f5 0x5e40ae402f8726)) (q (w 0x70c2ac4047829a 0x46e1db83fc81fb 0xde208ec19f0a09 0x4a60cf8161065a) (w 0x78a08dc11b06ad 0xf241fd41458046 0x67c23a854c82e7 0x516080814483ab)))) (q (q (q (w 0x84613d82310569 0x94620382b30831 0x10fa149c01103c9 0x12dc0088007001a) (w 0x544039812e8573 0x8c40f9412f8522 0x29a181c27904f6 0xc1614682890056)) (q (w 0x141218fc3a907d1 0x4040ad4321871e 0xcb40af43b1820a 0xeee0ce84388773) (w 0xb921e4c18706c1 0xfa605a83d782ea 0xd821ebc3d70165 0x4a1f5c345072e))) (q (q (w 0xec21f6c0810106 0xa4a1f8c439033a 0x792149c1f903fa 0xf6417143f980e6) (w 0x99c14842e38646 0xf6603983ec8647 0x9ea104c30b0411 0xdb40ae430b80e6)) (q (w 0x5060a0813086db 0x79a044c0890641 0x13c06643ed84de 0x10461a084fa809f) (w 0x61c28683970001 0x15541b040018002 0x8cc0f94457833e 0x12a61678288893b)))))) (q (q (q (q (q (w 0xbb225bc3db07f5 0x13ee16584cf84b6 0x1432280c39b06c1 0x90c028450b872a) (w 0x10c03c80c28a47 0x6c40cd854a8a67 0xd342a045398732 0x6d41a681aa8a97)) (q (w 0x1536011810c8357 0xa0a2b4c3970a19 0xa321e6c2e1079a 0x12dc172456b813e) (w 0x6ae1c981aa896f 0x30a2b6c3930a81 0xe741b0456f807e 0x30604c80c08ae3))) (q (q (w 0x30a01cc03901d6 0x58a2b9c0bd004a 0x6401180c303ae 0x15de0f7810c8aeb) (w 0x57c086c3a30219 0xd7e1a1835e8747 0x3a22bcc267051d 0x6da074c1970ace)) (q (w 0xbd20cbc1a50566 0x1492143c28709fe 0xd042ac40e981d2 0x13fe1cb838685eb) (w 0xa122bdc2ab06f9 0x8413c4285811e 0x5440a2457d84ee 0x2ba0a2c16302ba)))) (q (q (q (w 0xedc026457f80da 0x16061648388809b 0xdf22c1c0ed0179 0x5cc1ab4585834a) (w 0xdee159837a82e7 0xbd22c3c0f90179 0xbf429b42f5871e 0x9e4118827a8a6f)) (q (w 0x84610882788b13 0x13822c5c18b0ad1 0x62c286458d83fe 0xac14643a18742) (w 0x5041c3402b8512 0x163e1a081418706 0x4621e8c11307a1 0x1dc28e411984ce))) (q (q (w 0x164613384ec8a3b 0x1a22c9c26709dd 0x25c037815104de 0x1be1cf851680d3) (w 0x9be11e823f0711 0xdd228bc2670211 0x8ac11782770656 0x62c1b1422b845a)) (q (w 0x165e15d82e08b2b 0x8322ccc2050511 0xaac13b417382e6 0xaac1c884ea841b) (w 0x167603e815e8b37 0x2fa1dec3530779 0x8041f6459f8392 0x8061a7828b051a))))) (q (q (q (q (w 0x864122802700a1 0x442124219842a 0xfb62188007001a 0x168612d825f0019) (w 0x59a2a5c1c10a95 0x16961d385a3811e 0xdd409a818f024d 0x3642bf412786f2)) (q (w 0xd2c13684a8831f 0x12a6154850284db 0xbda0bec17d0a21 0x57a1dfc3bf07ca) (w 0x62428643e58662 0x140e1a483868313 0x165a097c26b025d 0xd04293450d81be))) (q (q (w 0x8e409b82f08a23 0x165e0c085708473 0xbba2d3c18b06c1 0xd9c24f45a9847a) (w 0x16b60c085688b57 0x10122d7c18b0ae1 0xd042b845b184ce 0x13fe1a084fe8ae3)) (q (w 0x222097c00f025d 0xe442a3408986ca 0x15d601085748a8f 0x15d2044c38f0111) (w 0x153413e4575830a 0x9f61be832b0266 0xdf22a6c2390199 0x98c17742338466)))) (q (q (q (w 0x3f61a680fc84c7 0x140a1bec08f0161 0xfe2281c3650726 0x16ce13c83f98106) (w 0x167203cc0790add 0x30a086c07d021a 0x2441e6456f81f2 0xcdc24984b508b6)) (q (w 0x102407284368b6b 0x36c070840681cb 0x16a417540e181ca 0x16a61c7853081cb) (w 0xa2e01280270515 0x15261a781fb0a91 0x10622dbc39101f9 0x16a212ac4b104aa))) (q (q (w 0x3423845a98682 0x13062608011000e 0xfb22dcc2ab0855 0xfb22ddc295048e) (w 0x15b42ac8317052a 0x13cc11b83930692 0x15622dec19f005e 0x8dc1c9856d0b76)) (q (w 0x16ee0cf802f09e6 0x44c1f983e105ed 0xd34211831506ae 0x10bc2dd83410866) (w 0x36c1e642f78b7a 0x107404881970836 0xfb416482d70856 0xbdc1c482b7052a)))))))) (q (q (q (q (q (q (q (w 0xd341a584230852 0x8dc14e83930b76 0xbde0cf802f09e6 0x16d406d81970835) (w 0x13cc140829d0576 0xbdc0dd841d036a 0xfce27983e18b72 0x14c414a82d307d9)) (q (w 0xd041e445b98696 0x16e421483f30866 0xbc27982370726 0xf8421943f3833e) (w 0xdfc27983930792 0xc121f0c2f707e6 0x10a40ad833102a2 0xfcc1bf838107c2))) (q (q (w 0x6ec0cf802f0266 0x107c17b81b1036a 0x14ec1f143058862 0x92c217805f0226) (w 0xa941f68317047e 0xfcc18a8305039e 0x6c4211812d026e 0x8dc18782f7036a)) (q (w 0x10c40cf84f3005e 0x13a420e42f7883e 0x6b40da81bb0846 0x8ce1188232860b) (w 0xef212bc257084d 0x12c02d409f813e 0x772187c03f0ace 0x14ca09ac135025a)))) (q (q (q (w 0x5410b437f830a 0xdda00ac1ef04fe 0xe120f7c307061a 0x1672183c3970682) (w 0xe740f74381830a 0x436148810c83df 0x13221dec21b031d 0x15b21f0c4d5066e)) (q (w 0x1940f243e38692 0x99c10640218042 0xaac133857c80cb 0xb8e14f82e287e7) (w 0x154a218c0770179 0xcf426b44c983d6 0x61c0e3848503de 0x15a41ad8359070a))) (q (q (w 0xf84184830d0a22 0xc26079843083df 0x1592166c2cd0b6d 0x140a186c19f073e) (w 0xf41ee43598376 0x108417b843486b7 0x10c60da817087c3 0x10f2242c34d02ed)) (q (w 0x6d424244d5834a 0x135e0c28162890b 0x7560c281d502c5 0x140e1a681b50221) (w 0x14461a681b5070d 0x76a29dc17f02dd 0x7bc0c280f90a72 0x6c60f781b08aa7))))) (q (q (q (q (w 0xf0a0d7c1ef035d 0x7bc28f43c383de 0x7060f781c08a3f 0x1582292c1ef0a49) (w 0x7bc2a1456183de 0x1e0f780068a87 0x6f2092c1ef0249 0x7bc2a241bd83de)) (q (w 0x146e0f7851a8a8b 0x322b3c1ef0acd 0x7bc008400d83de 0x14e60f785388023) (w 0xa4a0d5c1ef0355 0x7bc074429383de 0x49e0f7812681d3 0x16822a5c1ef0a95))) (q (q (w 0x7bc187456d83de 0x113c1ac848283df 0xd6604983dc861f 0x119a2d0c00708f1) (w 0xec4092453b8a76 0x441ee4125833e 0x16e60cd81b08b6f 0x1686008800d0b41)) (q (w 0x1400581030a75 0x16da29dc00f020a 0x6aa2dbc007001a 0x9141c1453b8a76) (w 0xb62028c0510486 0x90e2ac8541048e 0x1c008800d0025 0xb0416585a08027)))) (q (q (q (w 0x150612682e48597 0x2ba142c2f90509 0x35c1e642f9811e 0x16ee05f80c3010e) (w 0xf3615d80df0799 0x83a2dec1a50875 0xab42d045bf878e 0x2641ac45c18546)) (q (w 0x39c12c82e68133 0x6fe0df817686b3 0x13f22e1c2bf0915 0xab424545c586de) (w 0x80c17d42ad8546 0x130c2a884ae8407 0x117c15b80fc85f7 0x13d416e40fd8576))) (q (q (w 0x4e609c851a85bb 0x109c21782fd06bd 0xe14123855886bf 0x39c0d044f586ca) (w 0xda4085851a8343 0x7742b381490296 0x116c07484468217 0x159a1b4c46f082a)) (q (w 0x3bc0de81df0332 0x6ec08541998366 0x61c0c084768217 0xc6618c83e2882b) (w 0x35406982c10191 0x68c0d883188193 0xefc0b440d38ac2 0x1c00683ca81ab)))))) (q (q (q (q (q (w 0x157c24f41a38022 0x154416542c186ea 0xb2e27d85c105d6 0xc661ba822f093d) (w 0xbaa0dfc115037d 0xd440df43bf8b86 0x1540a18202837f 0x59429d405580ae)) (q (w 0x50e00281ee80af 0x1520f7c3990aa5 0xc9c29f4055827a 0xd8419282ab06ea) (w 0x5fc02b413d8736 0x50e07b814280af 0xdf20bfc08d0799 0x6042804203806e))) (q (q (w 0xcb40bb43cd868e 0xeac1d64177864a 0xefe07283be8757 0xefc15682c9099d) (w 0x130c1c884af05f6 0x3e40c28124855b 0xefe1cd835c85f7 0xf8e1a182fd0a4d)) (q (w 0x13d2267c33f0925 0xadc28144fb836a 0xedc1ef82e50a03 0x12b401b8253016a) (w 0xda229dc4cf067e 0x133c1ce8181067e 0x14ec06f80e701c6 0xadc15d830e86d3)))) (q (q (q (w 0x113c0cc840a8a77 0x14ec1f480df01ce 0x6041ce803704a6 0xda4231847708f6) (w 0xd820ccc2f307c6 0xdbc0a984cf0302 0x11dc1e6847e86d3 0xd0c0cc836907c7)) (q (w 0x28e05182f48333 0x6da1b4c2b30b09 0x165c211455181a6 0x132a0ccc3430332) (w 0x94c1f44423867e 0x108c24343e9806e 0x146a0ccc1990aa7 0x2d20a4c1dd0292))) (q (q (w 0x13aa08dc0370236 0xb8224dc3650936 0xd5c1fd83db0a02 0x1406231855089d7) (w 0x138c141455f8672 0x165e0578585875a 0x664275829d0abd 0x157e19c847689d7)) (q (w 0x4a275c19909d6 0xabc15982a509f6 0xcfc23745c186a2 0x17042a884630b87) (w 0x135429245c181c6 0x11940c68451081a 0x37c07380e30b82 0xe4c0cc835509d6))))) (q (q (q (q (w 0xa9415783ec881b 0x135619c842088a3 0x332206c199081a 0x5da024c04900fe) (w 0x7741bc851b022a 0x103419c847e80ff 0x40c0bb40cd8332 0x15203fc37900fe)) (q (w 0x6fc19780c90596 0x6cc03f81a50ac2 0xa04043808d089e 0x118c1cf82ab06a2) (w 0x11ec131840a80ab 0x15405880370066 0xedc1cf82ab0672 0x102202ac35707fa))) (q (q (w 0x2d4057808d0066 0x15406b80f101f6 0xd5c1fe83b7019a 0x4e40f040558332) (w 0x1542af407f83b6 0x1560cc84d50332 0x32615282af0915 0x4a066c5bf0765)) (q (w 0x151207dc2a5055e 0xcc205839301a6 0x2bc06b833908c6 0xd5c1fe83b706fa) (w 0x23c0b28355031a 0x1c4062403380aa 0x316155855080e3 0x13d4064411588e6)))) (q (q (q (w 0x6b427e83490aa2 0xdbc1d683a70b46 0x65c22540c988e6 0x130c06480af01c6) (w 0x154019808f022a 0xaac23785508193 0xadc1414115867e 0x138c2d181ad05ea)) (q (w 0x23c10183ad074e 0x12aa09cc0c900aa 0x4dc02d41778a6e 0x7341e581af00a6) (w 0xda403881490092 0x11540d282b301d2 0x14dc234840f0882 0x38c06f802d073a))) (q (q (w 0x12605880af01ae 0x13d415282af0345 0xd0c29b84690aa2 0xe9c2d181ad073a) (w 0x4e40bb8049075a 0x3241ce8055011e 0x118c0624049822a 0x10ec07183e880a7)) (q (w 0x14c23f853b032e 0x121c1ce853708f6 0xce17980330092 0x10ca024c33f0859) (w 0x13d4228405589aa 0x49a02dc3050aa2 0x10740e2831708a2 0xadc15d82f50b52))))))) (q (q (q (q (q (q (w 0x1c61c78365083e 0xce01980490841 0x12da03fc0f500fd 0x1fa062c35704a6) (w 0x128a03fc1a5073e 0xce422540c98736 0x3a6019819700da 0x136172804d07bd)) (q (w 0xaec01b825307ad 0x10dc220808d01be 0xc5c16b85a8822b 0x10e407d85508273) (w 0x3ee09c819700da 0xb6208ac1150889 0x45209cc21d0442 0xe3c29b80fb032e))) (q (q (w 0xcc036806b0192 0x3ee28080e981d2 0xabc2d082d7061d 0x33c17980fb054a) (w 0xabc2d0411581d2 0x14e07480528293 0x11fc07d829d02fd 0x3a408a844f00a6)) (q (w 0x3ee152814880a7 0xd2420f839300b5 0x156029805480b7 0x154402d829d05b9) (w 0x10ac038841f04a6 0x109c019806b0192 0x14c02a838f0a6e 0x14e1d282828067)))) (q (q (q (w 0x13ea02ac1f30419 0xca4086405b869a 0xa9424f4071864e 0x2ba086c1390486) (w 0x23c08981158756 0x119405484848273 0x165a054c1050206 0x52604780e300da)) (q (w 0x10cc0468585031d 0x168c1de83c082ef 0x1b409c418d8122 0x1b40718138831f) (w 0x66604781a08273 0xb6c140810d05e9 0x107a086c34106ca 0x113421c80a9031a))) (q (q (w 0x63c20e40a98502 0x10420c7c43708ba 0x14c1e041a18602 0x3840c7809109d2) (w 0x4b42b881cf00be 0x6e42b08321026e 0x16bc0d680a90362 0x101a0c7c1970682)) (q (w 0xb7c12c8257031a 0x94c1af40e181c2 0x73c01682df0166 0x38402f805d01ae) (w 0x13a41e0821b07b6 0x116a02fc091035a 0xbcc29b805f067e 0x4dc096829d031e))))) (q (q (q (q (w 0x8f40d885610642 0xa9414082d90492 0x16bc0d680a9024e 0x6e41b281970682) (w 0xfb202fc2db021a 0x63a009c013031a 0x133c18b824b047e 0x4c2294091836a)) (q (w 0x4e0088007001a 0x4c02f80910b51 0x49c15281b5099e 0x2a42b0808906ca) (w 0x16bc08681ad0372 0x117202fc1970682 0x10dc20e83170272 0x17c15b82bb0b52))) (q (q (w 0x2240da84cf0026 0x15841b28127054a 0xd042d781ad0152 0x4e08681b9032e) (w 0x52402fc33f088d 0x2460cb8049099e 0x16bc04881810ae1 0x6ec17a82b70682)) (q (w 0x93c02983e68123 0x5b2029c477011e 0xbd40c081ab01a2 0x4fc24180530376) (w 0x1684044856101a6 0xc54048846307c2 0xc1c27a82b705a2 0xdbc0dd85af05ea)))) (q (q (q (w 0x9da029c34106ca 0x2461ba857d093a 0x2d2054c33f098d 0xc9c04840b5819a) (w 0x32c10740cd864a 0x34615283ec8197 0xc540b5831f049d 0x44c17a85a9035a)) (q (w 0x4360c3845681c3 0x58c19681a706ed 0x4de1958276824f 0x130209cc07d0469) (w 0x160209fc2a5055e 0x15f402a416b8372 0x7dc14340558556 0x63603e81d482db))) (q (q (w 0x139a0c7c0f909b9 0xa120d3c2ab09e6 0x5aa0d5c11303ee 0xc640c7416b8636) (w 0x12ba0c7c3650556 0x6ac257416d82da 0x6ce0bc830c835f 0xaac05d83650581)) (q (w 0x1520dcc4a3027a 0x74c17741bf8656 0x8320e2c3790632 0x15ec1bc849d0656) (w 0x11ea041c1590106 0xaac04141cd867e 0x6fa0eac4a30107 0x6fe15583190456)))))) (q (q (q (q (q (w 0xb8428680db0835 0x1074071843683bb 0x38c21c41dd83ba 0x67c27341f3883e) (w 0x83e07182f88407 0x38c073810b04a1 0x6140f981dd07c2 0xdbc17080d7024a)) (q (w 0x42e0ab82b3053a 0x46c10c808f0919 0xbfc0358275015e 0x444194834902c2) (w 0x140c1aa82810712 0xabc28282f10266 0x6ec19b845a815f 0xa74173824d015e))) (q (q (w 0xfec1ed83fd076e 0x10da057c2b70576 0x35c07181350376 0x47c0c683e1015e) (w 0xacc28282f10266 0x42c15d8157055e 0xdbc1ab83fb07b6 0x2be10181b709ce)) (q (w 0xde2085c19f0b79 0xec42314111826e 0x2bc19b84bc8237 0x6140938138815f) (w 0xcac28e412580fa 0x1dc079854d06f6 0x2ba03bc1a50566 0x23c2bf40af8726)))) (q (q (q (w 0x2be0d380ae824f 0x1ba09ac39f031d 0xe7c0cf812904fa 0xe5c2ca406f8556) (w 0x12b2094c0af0aa6 0xc040944137839a 0x2a40d580488253 0x11ea024c129026e)) (q (w 0x12424184210356 0xc041b140498252 0x4a605784228153 0x171409480530025) (w 0x6040544013815e 0x171400984c30922 0x2a2009c049015e 0x1240098487082a))) (q (q (w 0xd72009c0af0b8a 0x10cc1cd8049819a 0xaac0578301026a 0xadc0bb40538026) (w 0x65c288845f0896 0x2b40578365059a 0x12405781ab092e 0x14c18083910556)) (q (w 0xc041df40498026 0x1344029c39b019a 0x4c15580af0092 0x12402984ae8093) (w 0x12600982ab015e 0xaac0248053090d 0x1592009c0af0026 0x67c0c28125055e))))) (q (q (q (q (w 0x14bc07e84968093 0x10cc01b83d101c6 0x130c22582530092 0x4340d481f7015e) (w 0x14e05785c50026 0x1344054c10d0025 0x13441c78053015e 0x12ba029c0af00a6)) (q (w 0xe3c02980af0152 0x14e0578053095e 0xc5404682b702d9 0xd342a5845f0ab2) (w 0x11cc27c82cd0382 0xbec21981af092e 0x14c15580af09a2 0x75409e40a98026))) (q (q (w 0xe4402980130152 0x1dc019401380a6 0xf4c29a40538352 0x6b421985a501c6) (w 0x16c27a8049092e 0xcfc087829d090e 0x112c1a480d30aa2 0x11cc261801300a6)) (q (w 0x12605784cb095e 0x12602480af0b89 0x4340194053872e 0x16bc009804900a6) (w 0x12600980490686 0x32404181b90065 0x124009839b027a 0xaac0ac84f080a7)))) (q (q (q (w 0xcc024806f0066 0x4c019830d0026 0x12409a80490556 0x12613382888027) (w 0xba415183670631 0x41c199406f8546 0xafc2884077820a 0x121a041c39f06ce)) (q (w 0x59419f83e3015e 0xf3405782db0996 0xc32054c2ab0366 0x10c2066c1790556) (w 0x3f60aa83530142 0x11f4083c33f0969 0x33405480fd021b 0xfcc042840481fb))) (q (q (w 0x1fc086812584ce 0x33405480fd0556 0x8cc072822880ff 0x49415581a501ea) (w 0xe7c007846b00ca 0xe7c1b281c480cb 0x334032807f0556 0x15a032c0830152)) (q (w 0x162202bc06501f2 0x79c14440658662 0x83c1ec407f83ca 0x9cc2dd408380d6) (w 0x99c03b40a9853a 0x2bc21f834b06ca 0x33611d820480ef 0x107c19c858b08e5))))))))) (q (q (q (q (q (q (q (q (w 0x118c0cf811a81eb 0x4361c0846281fb 0x107c080810501ea 0xe6416282ec81eb) (w 0x11d4188846e8237 0x4a619c8478824b 0xed209ac33f0769 0x1400781378676)) (q (w 0x1da09cc4750016 0x1294005800f000a 0x2c007800500ef 0xa7c1dd816082ab) (w 0xd5c1fa83ff06e2 0x4320acc101020a 0x404082841f0672 0x5840c98158821b))) (q (q (w 0x5ba0acc101020a 0x564041846702f2 0xff41db8103020a 0x3c002800106ae) (w 0x43419c84630016 0x55423a846f0622 0x2c0078005094a 0xa7c0c983708107)) (q (w 0x40408283f102b6 0x55c0c380fc821b 0x3f42e1847881fb 0x3f60058005001e) (w 0x43403583af041d 0x61c000815f07e2 0x11e2086c101020a 0x4941da810d067e)))) (q (q (q (w 0x1400780fd08ea 0x5ba086c0830016 0x3c08684670302 0x40c0058005020a) (w 0x11d2041c0f50106 0x61c23c833d01fa 0x142c007800b000a 0xfba041c08308da)) (q (w 0xa2405380cd01e2 0x8b417540cd851a 0x14041807681eb 0x1609c800b001e) (w 0x2e08081050701 0x33412281b50711 0xe64162834b040a 0x85c15b854080ef))) (q (q (w 0x79414740838512 0x29a066c00503ce 0x147c0f040fd85aa 0x3f4147410383b6) (w 0x7941f5818100fe 0x14056834b03ce 0x1fc2d383ec80ff 0x87c1138223072e)) (q (w 0x4a203fc34b000a 0x129400281e30aba 0xb404140fd80fe 0x21c1db83db0166) (w 0xd5c06683fd07f6 0xd2c0f381e503c6 0x114c06f80c50346 0x3f421282b705aa))))) (q (q (q (q (w 0xb14260807f094a 0x1410f8223044e 0x140f381e50512 0xcb40b8402d8696) (w 0xd040da81810a22 0x77c09581da80ff 0xdcc0be40838712 0x163a062c347029a)) (q (w 0x8541b2838f05fa 0xb8417382b7049a 0x119c10783b707be 0x109426080e3018a) (w 0x83403583d9053a 0x122c13d82770ab6 0x7a409b83dd015e 0xae40f381e503c6))) (q (q (w 0x88c11381a3005a 0x4d423c8005043e 0x4dc00983dc818b 0x87c111802d0572) (w 0x3141058005044e 0xb607c84f68027 0x5ba037c39100dd 0x5340bc84db0052)) (q (w 0x31603e815c8053 0x44066c0070025 0xb0a07ec25f0ada 0xc2a082c34f03fe) (w 0xa9c13c410d84d6 0xa4c0fc8006824b 0x13840ff8300800f 0x22415285a10212)))) (q (q (q (w 0x118c0d881c70936 0x12241c7850f063a 0xabc048410984ce 0x13d416785a10232) (w 0xd04133810905ea 0x246244838f06ca 0x44c23f80e30229 0x7140858421011e)) (q (w 0xde41a085af082a 0x120c2b88365071e 0x11f4244841105fa 0x3ec250806b0122) (w 0x12241c7834109ea 0x1224048847d00a6 0x384047842080a7 0x113a035c4890316))) (q (q (w 0x11dc0c181c302fe 0x91c18b848300d6 0x15c4029809108fa 0xaac23f80fb053a) (w 0x5fc0c1406b8912 0x16941e9850c81c3 0x4240c584208213 0x16a416b844f01c2)) (q (w 0xaac07d847f00d6 0x6b4048847d053a 0x1ae244857100a6 0x14c035849b0361) (w 0x14e244838f08c6 0x1202035c0030109 0xd2048c0530676 0x121a070c2df078a)))))) (q (q (q (q (q (w 0x9bc17640918122 0x4261a9856a81f7 0x8ec085c40109c1 0x9642964115847e) (w 0x4ae13385468253 0x24203dc07b0ac5 0x24035409189ce 0x9dc010829a8013)) (q (w 0x1ae1b581408043 0x5ca09ac2710a51 0xe4c02d4137806e 0x4e6155813e80b7) (w 0x1ba09fc39902d5 0x4840a1406f857e 0x46e07c811a8243 0x45203fc39700fd))) (q (q (w 0xb4c085411585a6 0x1de03b82068217 0x50604b809d08e1 0xae1a582c50055) (w 0x50e15082a90345 0x3d616380f507dd 0x133419f83c900a5 0x14e1a082db02a6)) (q (w 0xd6a0a9c33f0999 0x95407040438086 0x7ac14e803d0962 0x1ec2ad84ef07ba) (w 0xaec2cf833102a2 0x3dc076841908c2 0x131405e80bf01ae 0x13f40c440e18b0e)))) (q (q (q (w 0xa742da415589b2 0x314023833109de 0xaec0aa80d70502 0x3e426280ed08c2) (w 0xa5c0388386808f 0x5562778211052a 0x57c2bb80a904fd 0x66c0e581550662)) (q (w 0xaec05b804703ae 0x131407080ed08c2 0x132416f404781f2 0x138c1e383d3006a) (w 0x12c412a8283079e 0x106423082bb008e 0x3e407b80ed098a 0xd6070808701ae))) (q (q (w 0xa04067838b0391 0xd4061857301c2 0x1ec19883f6808f 0x11c23080990153) (w 0xd601a80e10186 0x11e04e809707b9 0x33e13482a109dd 0x9fc0f881850745)) (q (w 0x19603e82a900ca 0x3e41cc853901f5 0x16dc03e84750592 0x61426280cf00ca) (w 0xe2c03a803480cb 0x2a402380990976 0x1f405e85730186 0x4bc0214075830a))))) (q (q (q (q (w 0x10e0c2807d017e 0x84402282950515 0x164c2ae82670032 0x3dc07980e10976) (w 0x2fc03a806505b6 0x66021818500fa 0xa540e58329070d 0x8440a2815f052e)) (q (w 0x27402385750046 0x12ec2c9855d04ce 0xb6c03e84df006a 0x6405b80b900ca) (w 0x5c1f2401980ea 0x1aa01ac07d00f6 0x1bc15c4043844a 0x166c17780e5045e))) (q (q (w 0xf0c04840478556 0x1ae0cf809080cb 0xd2403ac36b070d 0x37c15d804c8133) (w 0x5340bd859c809b 0xf601e80c08153 0xf4049c0930025 0x2de1678042807b)) (q (w 0x14f205cc2a90a11 0x153c0b140c1828a 0x33e0cf802f09e6 0x4a070c1790121) (w 0x10d2052c0a50142 0x2bc25940e58032 0x55605784b481f7 0x262029c0530989)))) (q (q (q (w 0x7fc0854099857e 0x4048410b862e 0x136046804c8003 0x1ce0a8807302c1) (w 0x2f2046c5750121 0x27400940938126 0x56e18b858082b3 0x57615581bf05dd)) (q (w 0x2420acc1590401 0x25c10040c18182 0x16e42a1409782b2 0xcf421a41598a8a) (w 0x61c048803302c3 0x15a20b1c58b0ad2 0xcf4048416b830e 0x1634068416d82d6))) (q (q (w 0x99c06985510112 0x10d40b18429083e 0x492044c16d0b16 0x1e404940d184d2) (w 0x33201cc0eb0072 0x242006c011001a 0xabc006401182d6 0x42c2a88079854a)) (q (w 0x42066c0050127 0x33425a40d3867e 0x440ab80e9073a 0x2260698089015a) (w 0x42066c0f101e9 0x226044816d02a6 0x12f2069c17506b1 0x41c00840e9867e))))))) (q (q (q (q (q (q (w 0x3c61a5804281d7 0xd9c152802104f1 0x3d60ce80908043 0x52085c1870121) (w 0x8842d5405180a2 0xd0415f8042824b 0x62404840438112 0x496152812482c7)) (q (w 0xb4c27082450a61 0x26c2c1416b8696 0x5b61b680908137 0x242040c0810121) (w 0x544048416f8626 0x5c60c2809082a3 0x45608d83990229 0x18e033806309d9))) (q (q (w 0x2420afc15f0121 0x66c0484173832a 0x1f603e809082eb 0x242042c1570109) (w 0x53c048414d829a 0x5de26f8090829f 0x2420bcc4db0121 0x1574048417b8aae)) (q (w 0x48e0ab812282fb 0x2420bfc5550121 0xa44048412f825e 0x61627980908307) (w 0x2420c3c5330121 0x1a40484145828a 0x626191809080d3 0x2420c5c5930121)))) (q (q (q (w 0xfe4048418d8b66 0x6561bf8090831f 0x2420cdc2f70121 0x141c048419d83de) (w 0x1c60388090833f 0xca005c00b0121 0x135c048403382ae 0x31606280908347)) (q (w 0x242086c10d0121 0xa404841a58a26 0x260ab80088053 0x24200cc0190121) (w 0xd404841578772 0x2a60548090806b 0x242072c0e50121 0x474048407380e6))) (q (q (w 0x33e0678090823b 0x2420acc1590121 0x41c08540398072 0xd8419f810a8123) (w 0x10cc1a08395085a 0x3f612d80fc820f 0x3c2063c299018d 0xb1417680fd0a92)) (q (w 0x65607c81948217 0x152415e839901e1 0x99c2548517001a 0xf403e80bc81e3) (w 0xf60b880ed030e 0x61e1c181d10719 0x5620afc32902bd 0x8b4016415982e2))))) (q (q (q (q (w 0x12e2016c2c50236 0x45e08b80eb81d6 0xe120d4c22d0569 0xac402741b38382) (w 0x100c0e984dc809f 0x142c03780fd0556 0x9ac02881e6836f 0x2e42548009064e)) (q (w 0x1bc09f848b0456 0x65c0c285510ac2 0xe7c23982ab0806 0x69c05681b706ca) (w 0x1484023405181e2 0xe7c16d80af0852 0xab2037c107008f 0x11c03780f90742))) (q (q (w 0x14410582db01e2 0x154195849e808f 0xe7c155821d008e 0xaac119811080a3) (w 0x24409e4055873e 0x74c0ae406f8972 0x1342048c39f027a 0x12bc01980ad8356)) (q (w 0x1bc02380550122 0x1540488433034e 0x10ca02ac1a7008e 0xcc02384af015a) (w 0x3402181a700de 0x4ac028839f00aa 0xcc07c815c8067 0x100a019c047073e)))) (q (q (q (w 0xde2019c03300d6 0x77a021c37701fe 0x15e2023c56701de 0x3c40f1814103fa) (w 0x5c4038812f0306 0x146133817d0016 0x72c15a8295070d 0x5dc0ab815f00d6)) (q (w 0x2340a280c30ade 0xc0c001807b0046 0x8c4133807d02e2 0x45c028818b02fa) (w 0x5cc063806880a3 0x2c0a281e301ea 0x5c404d817d0316 0x1ac15a405580fa))) (q (q (w 0xa2c2bc8295033e 0x2fc18480f9004e 0x1f40b8809d0ae6 0x9e0c5817d0462) (w 0xba034c34b00e9 0xbe0358185046e 0x9c0b8803500a9 0x55c1c3406f822e)) (q (w 0x8c04681cb02be 0x5c401380c100aa 0x30c108829502fa 0x5c40c5826702ee) (w 0x1bc03e836f05b6 0x302011c051022e 0x1ac0b8807d004e 0x8e08b80230032)))))) (q (q (q (q (q (w 0x5c40dd801d03b1 0x30a00ec1a301da 0x3b40b8801d02f6 0x9e0b88568803b) (w 0x51c00c831105c5 0x105c06784cb04b2 0x35c07980f70896 0x117c15d814f0206)) (q (w 0x9c2618023003a 0x68c080819d02e2 0x7400f84fc803b 0x760b880c5004e) (w 0x33c013c3350031 0x4a00ec171003a 0x5e2b980c3002e 0x15cc0ca812f0025))) (q (q (w 0x562028c17101f2 0x8c14080ab001e 0x3e40b880bd0ae6 0x112007c1710072) (w 0x5c42b780350ae6 0xe64028800f01f2 0x14608980d4801f 0x9e00e806b004d)) (q (w 0xffc1b883110995 0x1be094805587aa 0x117c20b829f0576 0x58c01384c30896) (w 0x5c428c81df01ee 0x6407a81930046 0x5d40d8800f00d6 0x1ba038c01d0016)))) (q (q (q (w 0x130c2258417053e 0x3d40c98163004e 0x159c007806b0032 0x4ec1c482b702e6) (w 0x2c0d8806500e2 0x130a032c01d02ea 0x3c0328397066a 0x3e00e806b0032)) (q (w 0xa7c06d805505c1 0x9c22f844b0576 0x3d40c98023072e 0x74032806b0032) (w 0xd4022400f801e 0xf401c85730186 0x3c00e81d702e2 0x25400b400f80ca))) (q (q (w 0x5c40b1816f03ae 0x5d400581c10152 0x62005c00f003a 0x74005806b003e) (w 0x13fa005c07d004e 0x162007c3970106 0x52c09080610482 0x5e01f80f7023e)) (q (w 0x2a00cc53f06e9 0x2c19c858b0846 0x4640108006803b 0x123a003c1fd04ce) (w 0xb4c0064021815e 0x2c0cd4023859e 0xd600583e0804f 0x2da01cc3930239))))) (q (q (q (q (w 0x1404b403d8696 0x1161a681b2807f 0x1a2001c003002d 0x1dc02440178362) (w 0x3c4133834b058a 0xa8415483ec80ab 0x19613684c080b3 0x1a60c4810d08e1)) (q (w 0x20429580d10981 0x9dc0d4821680df 0x9b4260811903da 0x4d2038c51704ce) (w 0x54410881fb0412 0x63428a818f0272 0x11b40c1807103fa 0x1c628b82670696))) (q (q (w 0x145c0f6821300c9 0x7f4012857880cb 0xd2c038806500d2 0xe0258002804b) (w 0x124418a808b00a1 0x1304169805b0a62 0x11641a58027005e 0x1662013c0fb0062)) (q (w 0xbe1a582c50056 0x26400b81bb0005 0xb401f800d04ca 0xb1400281150236) (w 0xe24122802e8007 0x5e16282670092 0x99c2c8857d0149 0x3e40858002805b)))) (q (q (q (w 0xf401340038732 0x10ba013c4bf0726 0x10b2017c4950212 0x1c024400b8016) (w 0x141a581190046 0x141c98092800f 0xa0400080348047 0x9a018c3350672)) (q (w 0x8e01883390046 0xc401183350989 0x162403180a68047 0x56c0068003019a) (w 0x6b41cc80170132 0xff41d484cf02ce 0xac078834b06ae 0x8c2c8808704ce))) (q (q (w 0x4dc19a80e48007 0x16c40fa853d03d6 0x1240158003031e 0x1401182670696) (w 0xc19b84ac8007 0xb2001c02301e2 0x594017810500b2 0x1da00bc267013e)) (q (w 0x124078801705e6 0xac2c880a10696 0xc04f802304ce 0xedc00d80b0802f) (w 0xdc0f5835707fa 0x21c1338017026e 0xd2c02481f50b22 0x50c2be40178046)))))))) (q (q (q (q (q (w 0xe640da805502b6 0x1644050801301e2 0x27c00b82670056 0x62001c0230006) (w 0x99c1b282af0726 0xb4c167800d02a6 0x13a00bc33d0006 0xd200dc08101ea)) (q (w 0x1242011c017066a 0x2cc043808b02f2 0xedc01b82d508b2 0xc4011835707fa) (w 0x9e19c8003058a 0x374222801b0825 0xce401380d701b2 0xb1401884590046))) (q (q (w 0xb4c167800d05aa 0x1bc012401b8006 0x6c01884ab002e 0xe00182c505a6) (w 0x5e0198057092d 0x6f200dc33d09b1 0x140224023800a 0x3e002800e804b)) (q (w 0x1e2002c005008d 0xd94133801902d6 0x6600d836f09fa 0x149a00dc0890341) (w 0x6404483450602 0x1c19e81528033 0x13d408740078032 0x5e00b84d88033)))) (q (q (q (w 0x3aa00dc01b0845 0xcec2634027800e 0x2d2015c08909a6 0x94c0fb806d006e) (w 0x582015c02b02c2 0x9c211802b01c6 0xae211858b0036 0xb604481ab0891)) (q (w 0x32c15b808700fd 0x7dc12980370a5e 0xb421e80890892 0xbe21180070886) (w 0x52c0c881310049 0x77c002812305ae 0x10dc2038023001e 0x39c1cb81b50302))) (q (q (w 0x10f401780d701be 0x110c2118089005a 0x162c20d4005800e 0x6c211802b000a) (w 0x6c19e84b0800b 0xcf40294005800a 0x1600284230036 0xbd40b4811309a5)) (q (w 0x13941d681ad074e 0x108c044808f024e 0x28c24c400f80da 0x108c15b82bb001e) (w 0x3c0a484ce801f 0xcfc2c5842c801f 0x3e00784230037 0x108c00780e30035))))) (q (q (q (q (w 0x16b4211400f804e 0x3a402f833d001e 0x2140338546801f 0x2ec0048523002a) (w 0x49407e82ef05d2 0x224155813d0192 0xb6c029839b000e 0xcf4002800f0846)) (q (w 0x32002c153032e 0xcf4002400784ba 0xc25940058672 0x2601084988007) (w 0x3625e80570999 0x662003c261000d 0x104009400f81a6 0x1407040158076))) (q (q (w 0x86002814c8037 0x5fa011c00500d5 0x140c24025800a 0x60028000804f) (w 0x692015c00502d9 0x14014402d800a 0xbe00280728053 0x42018c0050071)) (q (w 0x140054011800a 0x2e0d784b8800b 0x4a001c0030985 0x125a009c02d0056) (w 0x129c26c40098012 0x132c0aa84cc8057 0x7600e8432805b 0x133400680330925)))) (q (q (q (w 0x4001400d85b6 0x1419b801c8003 0xa0419b802c8007 0x92002c0030002) (w 0x92c0c38389039e 0x5402e80610492 0xbc0078417000e 0x8e4099812d053a)) (q (w 0x9c1b2810f0086 0x136409280230062 0x1426184af09fa 0xc00082810012) (w 0x8c0148012800b 0x14010801b0056 0x141b784a6800b 0x129a002c005003e))) (q (q (w 0x1e0018001015e 0x13f426c80230031 0x117c0dd80098676 0x94c268804d0692) (w 0x130c26584970016 0xc0008281000e 0x22000c0050416 0x1c265834d036a)) (w 0xcdc00640018002 0x5a001c3350002 0x440018001003e 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2743024 : (runProg 5 (evenMask 217) (s2743024,get4 s2743024 0) p2743024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h42 h44 h52 h56 h58 h59 h63 h64 h96 h106 h108 h114 h122 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1811,Z3875,(R (R u1 Z18 1) u5 5)⟩,⟨(R u106 Z504 106),Z2170,(R Z4042 u114 114),(R u106 Z504 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2696 u84 84) u114 114) u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u96 Z1427 96),(R u127 Z3257 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1891 101),Z3923,(R u65 Z70 65)⟩,⟨Z554,(R u106 Z2356 106),Z4086,Z554⟩,⟨(R u85 Z1062 85),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u96 Z1540 96),(R u96 Z3309 96),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z180,(R u101 Z1988 101),Z3949,Z180⟩,⟨(R Z616 u108 108),Z2412,Z4136,(R Z616 u108 108)⟩,⟨(R u85 Z1170 85),(R u127 (R u121 Z3026 121) 127),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u127 Z1597 127),Z3578,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨Z405,Z2050,Z3979,Z405⟩,⟨Z786,(R (R Z2458 u44 44) u64 64),Z786,Z786⟩,⟨(R Z1339 u122 122),(R (R Z3101 u108 108) u122 122),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u96 Z1658 96),Z3784,(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1817,Z3897,(R u65 Z25 65)⟩,⟨Z515,(R Z2217 u108 108),Z4048,Z515⟩,⟨Z883,(R u101 (R u85 Z2742 85) 101),Z883,Z883⟩,⟨Z1436,(R u127 Z3261 127),Z1436,Z1436⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R Z1904 u69 69) 101),Z3930,(R u65 Z128 65)⟩,⟨Z560,(R u106 Z2366 106),Z4104,Z560⟩,⟨(R u85 Z1103 85),(R u121 Z2938 121),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1545,Z3339,Z1545,Z1545⟩⟩,⟨⟨Z284,(R u101 Z1999 101),Z3954,Z284⟩,⟨(R Z669 u69 69),(R u127 Z2416 127),(R Z4143 u114 114),(R Z669 u69 69)⟩,⟨(R u96 Z1216 96),(R u127 (R u121 Z3036 121) 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1634 96),Z3658,(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩,⟨⟨Z455,(R u121 (R u106 Z2096 106) 121),Z3994,Z455⟩,⟨(R u96 Z806 96),(R Z2482 u108 108),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u121 Z3138 121),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3792,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1844 u44 44) u52 52),Z3908,(R u65 Z32 65)⟩,⟨Z531,(R Z2221 u108 108),Z4056,Z531⟩,⟨(R u20 Z944 20),(R u56 Z2764 56),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u85 Z1482 85),(R u127 Z3293 127),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u20 Z155 20),(R u101 Z1936 101),Z3935,(R u20 Z155 20)⟩,⟨(R (R Z589 u28 28) u44 44),(R u106 Z2373 106),Z4112,(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1108 85),(R u121 Z2944 121),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z3434,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩⟩,⟨⟨(R Z296 u69 69),(R u56 Z2025 56),Z3965,(R Z296 u69 69)⟩,⟨Z757,(R u127 Z2424 127),Z4151,Z757⟩,⟨(R u121 Z1271 121),(R u121 Z3040 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u96 Z1642 96),Z3722,(R u96 Z1642 96),(R u96 Z1642 96)⟩⟩,⟨⟨(R u106 Z492 106),(R u121 Z2109 121),Z4008,(R u106 Z492 106)⟩,⟨(R u96 Z813 96),(R Z2537 u114 114),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1390,(R (R Z3182 u61 61) u64 64),Z1390,Z1390⟩,⟨(R u106 Z1756 106),Z3832,(R u106 Z1756 106),(R u106 Z1756 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1870 u108 108),Z3916,(R u65 Z65 65)⟩,⟨Z543,(R u101 Z2311 101),Z4063,Z543⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u127 Z2850 127),(R (R (R u20 Z1011 20) u28 28) u52 52),(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R u96 Z1530 96),(R u127 (R u96 Z3300 96) 127),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨Z172,(R u101 Z1941 101),Z3942,Z172⟩,⟨Z597,Z2386,Z4130,Z597⟩,⟨(R u85 Z1157 85),(R u58 (R u57 Z2950 57) 58),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z3510,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩⟩,⟨⟨(R Z352 u69 69),(R u56 Z2031 56),Z3972,(R Z352 u69 69)⟩,⟨Z778,Z2430,Z4165,Z778⟩,⟨Z1326,Z3087,Z1326,Z1326⟩,⟨(R u96 Z1653 96),Z3761,(R u96 Z1653 96),(R u96 Z1653 96)⟩⟩,⟨⟨Z499,(R (R (R u106 Z2166 106) u108 108) u122 122),Z4037,Z499⟩,⟨(R u96 Z822 96),(R (R (R Z2618 u49 49) u52 52) u59 59),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u96 Z1421 96),(R Z3207 u122 122),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z1796,Z3862,Z1796,Z1796⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1813,Z3881,(R u65 Z19 65)⟩,⟨(R u106 Z505 106),(R (R (R Z2193 u41 41) u44 44) u59 59),Z4043,(R u106 Z505 106)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u21 Z2710 21) 37),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1430,(R u127 Z3258 127),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1894 101),Z3924,(R u65 Z71 65)⟩,⟨Z557,Z2358,(R Z4088 u114 114),Z557⟩,⟨(R u85 Z1066 85),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u96 Z1541 96),Z3327,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z182,(R u101 Z1995 101),Z3951,Z182⟩,⟨(R Z617 u108 108),Z2413,Z4138,(R Z617 u108 108)⟩,⟨(R u85 Z1171 85),(R u121 Z3027 121),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u127 Z1598 127),Z3579,(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩,⟨⟨(R u65 Z434 65),Z2055,Z3984,(R u65 Z434 65)⟩,⟨Z790,(R Z2459 u64 64),Z790,Z790⟩,⟨(R Z1340 u122 122),(R (R Z3104 u108 108) u122 122),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3787,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1818,Z3901,(R u65 Z26 65)⟩,⟨Z518,(R Z2218 u108 108),Z4052,Z518⟩,⟨(R u20 Z899 20),(R u101 (R u85 Z2745 85) 101),(R u20 Z899 20),(R u20 Z899 20)⟩,⟨(R u96 Z1439 96),(R u127 Z3262 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1932 101),Z3931,(R u65 Z129 65)⟩,⟨Z564,(R u106 Z2367 106),Z4105,Z564⟩,⟨(R u85 Z1104 85),(R u121 Z2940 121),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1551,Z3341,Z1551,Z1551⟩⟩,⟨⟨Z285,(R u101 Z2000 101),Z3958,Z285⟩,⟨Z720,Z2417,(R Z4145 u114 114),Z720⟩,⟨(R u96 Z1222 96),(R u127 (R u121 Z3037 121) 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1635 96),Z3670,(R u96 Z1635 96),(R u96 Z1635 96)⟩⟩,⟨⟨Z459,(R u121 (R u106 Z2100 106) 121),Z3998,Z459⟩,⟨Z808,(R Z2484 u108 108),Z808,Z808⟩,⟨(R (R Z1366 u28 28) u59 59),(R u127 (R u121 Z3143 121) 127),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨Z1712,Z3828,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1848,Z3909,(R (R u65 Z34 65) u69 69)⟩,⟨Z539,Z2222,(R Z4057 u114 114),Z539⟩,⟨(R u20 Z945 20),(R (R Z2802 u114 114) u120 120),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1500,(R u127 (R u96 Z3294 96) 127),Z1500,Z1500⟩⟩,⟨⟨(R u20 Z158 20),(R u101 Z1937 101),Z3937,(R u20 Z158 20)⟩,⟨(R (R Z590 u28 28) u44 44),(R u106 Z2374 106),Z4124,(R (R Z590 u28 28) u44 44)⟩,⟨(R u85 Z1109 85),(R (R u121 Z2945 121) u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u96 Z1585 96),Z3436,(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩,⟨⟨Z331,(R u56 Z2028 56),Z3968,Z331⟩,⟨Z771,(R u127 Z2425 127),Z4152,Z771⟩,⟨(R u121 Z1274 121),(R u121 Z3041 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u96 Z1644 96),Z3758,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u106 Z495 106),(R u106 Z2150 106),Z4012,(R u106 Z495 106)⟩,⟨(R u96 Z815 96),Z2594,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨Z1391,Z3187,Z1391,Z1391⟩,⟨(R Z1761 u114 114),Z3858,(R Z1761 u114 114),(R Z1761 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u37 (R Z1888 u5 5) 37),Z3918,(R u65 Z67 65)⟩,⟨Z545,Z2325,Z4080,Z545⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u127 Z2852 127),(R (R (R u20 Z1014 20) u28 28) u52 52),(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R u96 Z1537 96),Z3302,(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨Z174,(R u101 Z1985 101),Z3944,Z174⟩,⟨Z603,Z2389,Z4131,Z603⟩,⟨(R u85 Z1159 85),(R u58 (R u57 Z2951 57) 58),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z3515,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩⟩,⟨⟨Z400,Z2042,(R Z3973 u114 114),Z400⟩,⟨Z781,Z2435,Z781,Z781⟩,⟨(R Z1336 u122 122),Z3096,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u96 Z1655 96),Z3762,(R u96 Z1655 96),(R u96 Z1655 96)⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R u106 Z2167 106) u108 108) u122 122),Z4038,(R u106 Z500 106)⟩,⟨(R u96 Z823 96),Z2646,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1423,(R Z3209 u122 122),Z1423,Z1423⟩,⟨Z1799,Z3863,Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1814,Z3895,(R u65 Z22 65)⟩,⟨Z506,(R (R (R Z2194 u41 41) u44 44) u59 59),Z4045,Z506⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u21 Z2716 21) 37),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u96 Z1432 96),(R u127 Z3259 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1895 101),Z3927,(R u65 Z116 65)⟩,⟨Z558,(R u106 Z2361 106),Z4098,Z558⟩,⟨(R u85 Z1069 85),(R u121 Z2935 121),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u96 Z1542 96),Z3328,(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨(R Z190 u84 84),(R u101 Z1996 101),Z3952,(R Z190 u84 84)⟩,⟨Z645,(R u127 Z2414 127),Z4139,Z645⟩,⟨Z1182,(R u121 Z3028 121),Z1182,Z1182⟩,⟨(R u127 Z1599 127),Z3654,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z2060 u120 120),Z3986,(R u65 Z437 65)⟩,⟨Z792,(R (R Z2460 u44 44) u64 64),Z792,Z792⟩,⟨Z1341,(R u127 (R u121 Z3132 121) 127),Z1341,Z1341⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3789,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1842 u44 44) u52 52),Z3902,(R u65 Z27 65)⟩,⟨Z519,(R Z2219 u108 108),Z4053,Z519⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 (R u85 Z2746 85) 101),(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,⟨(R Z1444 u84 84),(R u127 Z3263 127),(R Z1444 u84 84),(R Z1444 u84 84)⟩⟩,⟨⟨Z141,(R u101 Z1933 101),(R Z3932 u114 114),Z141⟩,⟨Z565,Z2369,(R Z4106 u114 114),Z565⟩,⟨(R u85 Z1106 85),(R u121 Z2941 121),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1553,Z3432,Z1553,Z1553⟩⟩,⟨⟨Z287,Z2011,Z3962,Z287⟩,⟨Z723,(R u127 Z2418 127),(R Z4146 u114 114),Z723⟩,⟨(R u121 Z1265 121),(R u127 (R u121 Z3038 121) 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u96 Z1637 96),Z3716,(R u96 Z1637 96),(R u96 Z1637 96)⟩⟩,⟨⟨Z471,(R u121 Z2102 121),Z4000,Z471⟩,⟨(R u96 Z809 96),(R Z2486 u108 108),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1388,(R u127 (R u121 Z3144 121) 127),Z1388,Z1388⟩,⟨(R u106 Z1749 106),Z3829,(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1865 u108 108),(R Z3910 u114 114),(R u65 Z63 65)⟩,⟨Z541,(R u101 Z2304 101),Z4058,Z541⟩,⟨Z980,Z2806,Z980,Z980⟩,⟨(R u96 Z1527 96),(R u127 Z3296 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u20 Z160 20),(R u101 Z1938 101),Z3938,(R u20 Z160 20)⟩,⟨(R (R Z591 u28 28) u44 44),Z2379,(R Z4125 u114 114),(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1111 85),(R u58 (R u57 Z2947 57) 58),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z3437,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩⟩,⟨⟨Z343,Z2029,Z3969,Z343⟩,⟨Z775,(R u127 Z2427 127),Z4157,Z775⟩,⟨(R u121 Z1277 121),Z3052,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u96 Z1647 96),Z3759,(R u96 Z1647 96),(R u96 Z1647 96)⟩⟩,⟨⟨Z497,(R u106 Z2161 106),Z4014,Z497⟩,⟨(R u96 Z819 96),(R (R (R Z2615 u49 49) u52 52) u59 59),(R u96 Z819 96),(R u96 Z819 96)⟩,⟨Z1392,(R Z3205 u122 122),Z1392,Z1392⟩,⟨Z1765,Z3859,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1889 101),Z3919,(R u65 Z68 65)⟩,⟨Z547,Z2329,Z4083,Z547⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R Z2855 u120 120),(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R u96 Z1538 96),(R u96 Z3303 96),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z176,(R u101 Z1986 101),Z3945,Z176⟩,⟨(R Z614 u108 108),Z2409,(R Z4133 u114 114),(R Z614 u108 108)⟩,⟨(R u85 Z1167 85),(R u58 (R u57 Z2953 57) 58),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u127 Z1592 127),Z3572,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z402,Z2044,Z3974,Z402⟩,⟨Z782,(R (R Z2456 u44 44) u64 64),Z782,Z782⟩,⟨(R Z1337 u122 122),(R (R Z3099 u108 108) u122 122),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u96 Z1656 96),Z3763,(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨(R u106 Z501 106),(R (R u106 Z2168 106) u122 122),Z4040,(R u106 Z501 106)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2681,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1424,(R Z3210 u122 122),Z1424,Z1424⟩,⟨Z1800,Z3864,Z1800,Z1800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1815,Z3896,(R u65 Z23 65)⟩,⟨Z512,(R (R Z2195 u44 44) u59 59),Z4047,Z512⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u85 Z2736 85) 101),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u96 Z1433 96),(R u127 Z3260 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1898 101),Z3928,(R u65 Z118 65)⟩,⟨Z559,(R u106 Z2362 106),Z4100,Z559⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2937 121),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1544,Z3335,Z1544,Z1544⟩⟩,⟨⟨(R Z191 u84 84),(R u101 Z1998 101),(R Z3953 u114 114),(R Z191 u84 84)⟩,⟨(R Z668 u69 69),Z2415,(R Z4141 u114 114),(R Z668 u69 69)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R u121 Z3029 121),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u96 Z1633 96),Z3656,(R u96 Z1633 96),(R u96 Z1633 96)⟩⟩,⟨⟨(R u65 Z441 65),(R u121 (R u106 Z2093 106) 121),Z3992,(R u65 Z441 65)⟩,⟨Z795,(R (R Z2461 u44 44) u64 64),Z795,Z795⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u121 Z3137 121),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3791,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1843 u44 44) u52 52),Z3906,(R u65 Z31 65)⟩,⟨Z522,(R Z2220 u108 108),Z4055,Z522⟩,⟨Z936,Z2753,Z936,Z936⟩,⟨(R u85 Z1475 85),(R u127 Z3291 127),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u20 Z149 20),(R u101 Z1934 101),Z3933,(R u20 Z149 20)⟩,⟨(R (R Z588 u28 28) u44 44),(R u106 Z2372 106),Z4111,(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 Z1107 85),(R u121 Z2943 121),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u96 Z1582 96),Z3433,(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨Z288,(R u56 Z2019 56),Z3964,Z288⟩,⟨Z724,(R u127 Z2420 127),Z4149,Z724⟩,⟨(R u121 Z1268 121),(R u121 Z3039 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u96 Z1638 96),Z3721,(R u96 Z1638 96),(R u96 Z1638 96)⟩⟩,⟨⟨Z488,(R u121 Z2106 121),(R Z4002 u114 114),Z488⟩,⟨(R u96 Z811 96),(R Z2487 u108 108),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1389,Z3158,Z1389,Z1389⟩,⟨(R u106 Z1753 106),Z3830,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1866 u108 108),Z3915,(R u65 Z64 65)⟩,⟨Z542,(R u101 Z2310 101),Z4062,Z542⟩,⟨(R u20 Z995 20),(R u127 Z2849 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u96 Z1529 96),(R u127 (R u96 Z3297 96) 127),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u20 Z161 20),(R u101 Z1939 101),Z3940,(R u20 Z161 20)⟩,⟨Z596,Z2382,Z4128,Z596⟩,⟨(R u85 Z1112 85),(R u58 (R u57 Z2948 57) 58),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u96 Z1587 96),Z3439,(R u96 Z1587 96),(R u96 Z1587 96)⟩⟩,⟨⟨Z346,(R u56 Z2030 56),Z3971,Z346⟩,⟨Z777,(R u127 Z2428 127),Z4159,Z777⟩,⟨Z1288,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z1288,Z1288⟩,⟨(R u96 Z1648 96),Z3760,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R u106 Z498 106),(R (R (R u106 Z2164 106) u108 108) u122 122),Z4034,(R u106 Z498 106)⟩,⟨(R u96 Z820 96),(R (R (R Z2616 u49 49) u52 52) u59 59),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1393,(R Z3206 u122 122),Z1393,Z1393⟩,⟨Z1773,Z3861,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1890 101),Z3921,(R u65 Z69 65)⟩,⟨Z548,Z2345,Z4084,Z548⟩,⟨(R u85 Z1060 85),(R u56 Z2869 56),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u96 Z1539 96),(R u96 Z3306 96),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z178,(R u101 Z1987 101),Z3948,Z178⟩,⟨(R Z615 u108 108),(R u127 Z2411 127),Z4134,(R Z615 u108 108)⟩,⟨(R u85 Z1168 85),(R u58 (R u57 Z2955 57) 58),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1596,Z3577,Z1596,Z1596⟩⟩,⟨⟨Z403,Z2048,Z3978,Z403⟩,⟨Z784,(R Z2457 u44 44),Z784,Z784⟩,⟨(R Z1338 u122 122),(R Z3100 u122 122),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u96 Z1657 96),Z3764,(R u96 Z1657 96),(R u96 Z1657 96)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R u106 Z2169 106) u108 108) u122 122),Z4041,(R u106 Z503 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2695 u84 84) u114 114) u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u96 Z1426 96),(R u127 Z3255 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z1808,Z3874,Z1808,Z1808⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2743024 ok2743024)
