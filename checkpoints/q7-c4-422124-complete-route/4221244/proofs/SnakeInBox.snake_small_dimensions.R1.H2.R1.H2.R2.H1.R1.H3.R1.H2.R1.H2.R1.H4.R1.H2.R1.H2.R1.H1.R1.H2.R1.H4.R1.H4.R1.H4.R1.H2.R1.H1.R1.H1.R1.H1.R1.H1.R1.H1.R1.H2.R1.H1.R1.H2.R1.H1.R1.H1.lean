import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2074425 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433773) (lf 15906480269) (lf 7986798679)) (node (lf 7379382255801213173892) (lf 132504104607889) (lf 9076798002144061571270) (lf 3326251)) (node (lf 12282175639) (lf 8254890043) (lf 6913040483) (lf 98967321215016)) (node (lf 106113677861009) (lf 11953940561512800755716) (lf 1639371844329504812) (lf 106113677861009))) (node (node (lf 11074084997) (lf 12684992677) (lf 53331750412361) (lf 1153058960071049438)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 8255152219) (lf 3293511)) (node (lf 17593863929864) (lf 4362575917) (lf 1892455) (lf 131953475846196)) (node (lf 95119098552453) (lf 127007486189767) (lf 16175194287) (lf 95119098552453))) (node (node (lf 11208351879) (lf 16040468655) (lf 132506252353743) (lf 3260675)) (node (lf 172051) (lf 279253416822489110) (lf 1576312652513886286) (lf 3244397)) (node (lf 12550627475) (lf 12953575599) (lf 7047274597) (lf 117661166649416)) (node (lf 56628540137479) (lf 468418346611163204) (lf 8892402629997261095088) (lf 56628540137479))) (node (node (lf 79790579942186610048679940) (lf 35737416572945) (lf 14698569875) (lf 3244315)) (node (lf 98966248267908) (lf 9076653868811560468630) (lf 53332690051105) (lf 105562780467216)) (node (lf 2214797329) (lf 106115691421857) (lf 128108608659657) (lf 131956831289446)) (node (lf 468400752277372964) (lf 1794255) (lf 2007219) (lf 468400752277372964)))) (node (node (node (lf 1106053) (lf 1417261) (lf 6375989319) (lf 2023639)) (node (lf 112161729937549) (lf 3959857203) (lf 9076798002144061472918) (lf 3211583)) (node (lf 118209782161559) (lf 8254873627) (lf 59930162520133) (lf 117659019165736)) (node (lf 1351717) (lf 125907840311429) (lf 132507057627309) (lf 1351717))) (node (node (lf 13221798021) (lf 15906218125) (lf 53331750395977) (lf 1153056760510791870)) (node (lf 3422740499) (lf 103916265447589) (lf 4501428942933745877018) (lf 3244363)) (node (lf 88520954912905) (lf 105565801365676) (lf 4353900032388126785574) (lf 123157516910646)) (node (lf 125905424130181) (lf 127008023109831) (lf 1080995317645164718) (lf 125905424130181))) (node (node (lf 13356032135) (lf 16040583343) (lf 132505178579089) (lf 3350935)) (node (lf 204821) (lf 531458844581478422) (lf 123710025162959) (lf 3285391)) (node (lf 6241624091) (lf 12819292335) (lf 7047274569) (lf 131954818023496)) (node (lf 127005338443943) (lf 8560262142083443769540) (lf 974931) (lf 127005338443943))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 6174687252) (lf 3227941)) (node (lf 30238247673863) (lf 106115288719529) (lf 53332622934048) (lf 1179664)) (node (lf 6509830161) (lf 9445602264933595545776) (lf 128108608430249) (lf 6509830161)) (node (lf 97318121824421) (lf 6241787981) (lf 2023603) (lf 97318121824421)))) (node (node (node (lf 1089541) (lf 7315267629) (lf 14027448519) (lf 16577650871)) (node (lf 13892722831) (lf 11289668611578937106450) (lf 119311441666201) (lf 3350935)) (node (lf 14429905047) (lf 16845873339) (lf 468429893160960036) (lf 131952670539816)) (node (lf 55528894308389) (lf 47834058006599) (lf 1957999) (lf 55528894308389))) (node (node (lf 2617319431) (lf 7449485359) (lf 53331750363153) (lf 17248821441)) (node (lf 14161191059) (lf 9002857885867424759956) (lf 761947) (lf 3342673)) (node (lf 119309428072601) (lf 35738356211759) (lf 128108608413863) (lf 1490998)) (node (lf 1026915284316102788) (lf 1035941177416278150) (lf 508967238281003056) (lf 1026915284316102788))) (node (node (lf 40134925950983) (lf 26941189333009) (lf 132506252353681) (lf 3326217)) (node (lf 172037) (lf 135802102669479) (lf 1843423) (lf 3162491)) (node (lf 6241296397) (lf 35738356260913) (lf 7047258185) (lf 1753174)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 811091) (lf 127005875364007))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 52232641372183) (lf 3211559)) (node (lf 47832446984199) (lf 106115288703129) (lf 141302345441441) (lf 105563317338136)) (node (lf 53330676293657) (lf 9445602263833815416992) (lf 132506789159081) (lf 53330676293657)) (node (lf 8560081976655523119240) (lf 7315628109) (lf 1859795) (lf 8560081976655523119240)))) (node (node (node (lf 2483200005) (lf 7315365933) (lf 13893165199) (lf 2056411)) (node (lf 2951695242168969052168) (lf 12550856883) (lf 119311374549144) (lf 3342661)) (node (lf 13745439023113) (lf 4362575931) (lf 8707908163813707907236) (lf 109963242962996)) (node (lf 10773132750418941878276) (lf 56630687948871) (lf 16175194343) (lf 10773132750418941878276))) (node (node (lf 4765048839) (lf 7449468943) (lf 101553310987325458780586000) (lf 3187075)) (node (lf 7748434236364146507923) (lf 1499191) (lf 14832845004) (lf 3228003)) (node (lf 7969822186296669536392) (lf 12953575611) (lf 9076843046387410583718) (lf 125357211287616)) (node (lf 30239321546759) (lf 40136939708425) (lf 141303419363561) (lf 30239321546759))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 679955) (lf 3244303)) (node (lf 99516071190661) (lf 9076653869361651925158) (lf 14967038159) (lf 3309947)) (node (lf 14966595735) (lf 35738289143856) (lf 7584161833) (lf 1835104)) (node (lf 1035927981531652230) (lf 745551) (lf 2023669) (lf 1035927981531652230))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 531472590289027094) (lf 3195179)) (node (lf 10268893331) (lf 833265998702641304) (lf 9445746397716005126304) (lf 125354526933016)) (node (lf 12953329817) (lf 6778593349) (lf 1080992018976014504) (lf 12953329817)) (node (lf 385069) (lf 14027432077) (lf 16443547829) (lf 385069))))) (node (node (node (node (lf 155653) (lf 1532077) (lf 5436465223) (lf 7986798647)) (node (lf 7379454313395251101828) (lf 8855301943827497320616) (lf 8191327264458147414166) (lf 3227955)) (node (lf 14429659287) (lf 4228341811) (lf 194620404039779) (lf 100066832859176)) (node (lf 123705863905425) (lf 125907840344261) (lf 1639370194458083372) (lf 123705863905425))) (node (node (lf 13221568645) (lf 15906218149) (lf 62127843434569) (lf 1153058960071049406)) (node (lf 1204243) (lf 32988906012692) (lf 6376087635) (lf 3342663)) (node (lf 88520954929301) (lf 4094074925) (lf 57731273252903) (lf 1474612)) (node (lf 125905692598437) (lf 127008023060679) (lf 16040911055) (lf 125905692598437))) (node (node (lf 13355835527) (lf 12819226791) (lf 123709085556937) (lf 3293443)) (node (lf 3556941843) (lf 531458844581576742) (lf 1576312102422495310) (lf 3309933)) (node (lf 2214813717) (lf 1581247) (lf 57731273498697) (lf 123158724870216)) (node (lf 10847144907794660253702) (lf 468414498119122952) (lf 9445818464107209818288) (lf 10847144907794660253702))) (node (node (lf 79791760533807327459983364) (lf 62126769446953) (lf 119861130453138) (lf 3244321)) (node (lf 1237015) (lf 106115288719541) (lf 53332689952801) (lf 109960827043856)) (node (lf 4362346521) (lf 141300197744829) (lf 128108608659625) (lf 1884262)) (node (lf 468396903785332744) (lf 14631420108) (lf 2056439) (lf 468396903785332744)))) (node (node (node (lf 1204357) (lf 3288703013) (lf 7449731143) (lf 2023607)) (node (lf 1216014783430647814) (lf 3557187603) (lf 9076798001593970114710) (lf 3244351)) (node (lf 12282159251) (lf 4501284810151336230938) (lf 55531981545509) (lf 123156577386536)) (node (lf 29140078370853) (lf 112163609419908) (lf 130307497500845) (lf 29140078370853))) (node (node (lf 7231862348606289805445) (lf 1433647) (lf 62128917192781) (lf 1126035162746568894)) (node (lf 5570224147) (lf 101716973625493) (lf 14698569883) (lf 3293515)) (node (lf 101715631349909) (lf 103916332548268) (lf 4353927054535982366758) (lf 125356540198966)) (node (lf 125906229502117) (lf 118211393151111) (lf 1974385) (lf 125906229502117))) (node (node (lf 1122313) (lf 16040452239) (lf 132506252353737) (lf 3178761)) (node (lf 29138736029701) (lf 105015777091751) (lf 15101321431) (lf 3309935)) (node (lf 4093911061) (lf 1564855) (lf 7047274537) (lf 1638472)) (node (lf 100616656707719) (lf 7969930299079227113608) (lf 974899) (lf 100616656707719))) (node (node (lf 110511187370119) (lf 132503030849705) (lf 5503483924) (lf 3309861)) (node (lf 47830433718279) (lf 106115288719513) (lf 53332622835744) (lf 92369177608216)) (node (lf 6510092321) (lf 9445602264933595545760) (lf 132506789388489) (lf 6510092321)) (node (lf 101716705222821) (lf 7315529805) (lf 2056419) (lf 101716705222821)))) (node (node (node (lf 1409359877) (lf 4094009381) (lf 14966989007) (lf 2056315)) (node (lf 927837190414786694) (lf 12282405043) (lf 123709622395033) (lf 3178821)) (node (lf 118209782145159) (lf 9224227824150620029082) (lf 486445941139210276) (lf 1376296)) (node (lf 55528088969221) (lf 56630151028807) (lf 62129856897071) (lf 55528088969221))) (node (node (lf 4764803079) (lf 4228243495) (lf 62127843385361) (lf 141303419248833)) (node (lf 12013723795) (lf 9002839869819446395028) (lf 6510321741) (lf 3211615)) (node (lf 6789122479188201341064) (lf 1432179870104240174) (lf 131407143297191) (lf 109964048269376)) (node (lf 1368103) (lf 1646665) (lf 508967238012370992) (lf 1368103))) (node (node (lf 22541129293829) (lf 62125695688745) (lf 1728595) (lf 3178765)) (node (lf 434197) (lf 100617327796375) (lf 14967070935) (lf 3187075)) (node (lf 6241624085) (lf 35738356162593) (lf 7047258153) (lf 125359358771296)) (node (lf 127005875298439) (lf 8560262142083443753096) (lf 811059) (lf 127005875298439))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 531476438915366982) (lf 3227943)) (node (lf 10256632912558071889926) (lf 101716973658265) (lf 9445746397716005191888) (lf 109961363914776)) (node (lf 53330676293649) (lf 1613893) (lf 1080992019110461608) (lf 53330676293649)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 1859763) (lf 8560118005452542083208)))) (node (node (node (lf 4630683653) (lf 11879686309) (lf 16040845519) (lf 2056379)) (node (lf 6493974569610265067656) (lf 12282388627) (lf 123159866572952) (lf 3162439)) (node (lf 17593863946260) (lf 4094124085) (lf 9003056068993060733092) (lf 123157382692916)) (node (lf 10773348923201055662084) (lf 56630687883271) (lf 132507192058063) (lf 10773348923201055662084))) (node (node (lf 10134560903) (lf 11879702695) (lf 101553901283135817486237712) (lf 3195139)) (node (lf 1220629) (lf 34638307680279) (lf 1826911) (lf 3309923)) (node (lf 7969822190145161576584) (lf 106115691372719) (lf 9076870068535266164902) (lf 126456722931776)) (node (lf 56628540153895) (lf 57729259986953) (lf 132507057660081) (lf 56628540153895))) (node (node (lf 40133852274697) (lf 26941055115281) (lf 5839151123) (lf 3227927)) (node (lf 83572884127876) (lf 9076653869361651925142) (lf 1827031) (lf 3342715)) (node (lf 999903581619568790) (lf 35738289143840) (lf 62129453998121) (lf 126459138850916)) (node (lf 1384489) (lf 181425459019852) (lf 2056437) (lf 1384489))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 531476438915268630) (lf 3244331)) (node (lf 100615582834835) (lf 864792845495894168) (lf 9445746397715736690848) (lf 126454038577176)) (node (lf 15100813465) (lf 4899512325) (lf 1941613) (lf 15100813465)) (node (lf 483373) (lf 14832738501) (lf 974951) (lf 483373))))) (node (node (node (node (lf 155655) (lf 1532079) (lf 6376005711) (lf 7986667575)) (node (lf 9887797121270329483268) (lf 1466419) (lf 9076798002144061571222) (lf 3309875)) (node (lf 100615582834823) (lf 4228341787) (lf 15504023779) (lf 105564391079976)) (node (lf 123708011454617) (lf 112713432342661) (lf 132507057823949) (lf 123708011454617))) (node (node (lf 11074183301) (lf 12684992653) (lf 62128917192783) (lf 1153058960070918334)) (node (lf 1543675923) (lf 29140413874196) (lf 8255168603) (lf 3162443)) (node (lf 88520954929289) (lf 106115557187765) (lf 4353927054535982596166) (lf 105565330604086)) (node (lf 99517145063557) (lf 118210990497927) (lf 16040911023) (lf 99517145063557))) (node (node (lf 11208417415) (lf 11745419407) (lf 132505178579145) (lf 3318163)) (node (lf 1677893637) (lf 531458844581576726) (lf 123710025195735) (lf 3342701)) (node (lf 1812111373) (lf 12819325111) (lf 57731273498665) (lf 125357748158536)) (node (lf 10847144912193109417990) (lf 468418346611163144) (lf 9445818464106941382832) (lf 10847144912193109417990))) (node (node (lf 79791760605864921497911300) (lf 62125695639569) (lf 6241689621) (lf 3178789)) (node (lf 30238247673875) (lf 101717107974313) (lf 53332622934096) (lf 123154966773776)) (node (lf 6509830169) (lf 141300197728417) (lf 132506789404873) (lf 1966192)) (node (lf 468400752277372936) (lf 1679437) (lf 2023651) (lf 468400752277372936)))) (node (node (node (lf 1204359) (lf 4094042157) (lf 5302181903) (lf 16577781975)) (node (lf 9731956871) (lf 3959873587) (lf 123709622509769) (lf 3277119)) (node (lf 118209782145171) (lf 12819341499) (lf 486445941139456068) (lf 125355600674856)) (node (lf 55528357437477) (lf 125358017388676) (lf 131957301805228) (lf 55528357437477))) (node (node (lf 1105927) (lf 3288719399) (lf 53331750395921) (lf 17248952545)) (node (lf 3025491222364862709779) (lf 6936804533563976614036) (lf 1810525) (lf 3342667)) (node (lf 119307817394325) (lf 1564735) (lf 135805726957799) (lf 126456051843126)) (node (lf 125905692565637) (lf 127008023044231) (lf 62129856946225) (lf 125905692565637))) (node (node (lf 22541666164743) (lf 1450033) (lf 123709085524113) (lf 3211529)) (node (lf 1677893637) (lf 105015777091735) (lf 15101321431) (lf 3342703)) (node (lf 6241394709) (lf 1564847) (lf 7584161893) (lf 123159664394326)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 1007715) (lf 127005875314855))) (node (node (lf 110512261111943) (lf 106114751783057) (lf 6174572564) (lf 3326245)) (node (lf 47832447000599) (lf 101717107875993) (lf 53332488618016) (lf 98966247473176)) (node (lf 35736342700049) (lf 9445602264933595480224) (lf 132506789388457) (lf 35736342700049)) (node (lf 6789194545579406164104) (lf 6241755205) (lf 2056403) (lf 6789194545579406164104)))) (node (node (node (lf 2483101701) (lf 3020201997) (lf 16040730831) (lf 8255135803)) (node (lf 2951695233922430500872) (lf 12550840499) (lf 123159866687688) (lf 3227973)) (node (lf 1253401) (lf 1548349) (lf 9003074085041039229124) (lf 100067638165556)) (node (lf 55528894341157) (lf 56630687899719) (lf 1648379043718479918) (lf 55528894341157))) (node (node (lf 2617434119) (lf 7449468967) (lf 62128917192721) (lf 141303352131776)) (node (lf 14161207443) (lf 9002857884217955877012) (lf 794717) (lf 3318163)) (node (lf 7969714099905612644488) (lf 1432179320012849198) (lf 9076870068535266394310) (lf 117660629778496)) (node (lf 30239724216359) (lf 44535120453701) (lf 508966138500743216) (lf 30239724216359))) (node (node (lf 22541666164741) (lf 35737416622097) (lf 712787) (lf 3244301)) (node (lf 3556941829) (lf 105015642742935) (lf 1827035) (lf 3219847)) (node (lf 270233571573268492) (lf 35738221944865) (lf 57731139051561) (lf 126458870415456)) (node (lf 819750800968704134) (lf 647245) (lf 679987) (lf 819750800968704134))) (node (node (lf 110511187370117) (lf 132503030833321) (lf 423386199232135190) (lf 3309863)) (node (lf 10256777027746147745798) (lf 106115288604825) (lf 8302034753247350751392) (lf 117657945423896)) (node (lf 10625756967207516176400) (lf 5167980613) (lf 1049465172316979368) (lf 10625756967207516176400)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 1728691) (lf 8560118009301034123400)))) (node (node (node (lf 4630814725) (lf 12685025453) (lf 16040714383) (lf 16846119099)) (node (lf 7674566190327676371080) (lf 1482805) (lf 1794139) (lf 3211591)) (node (lf 13745371906056) (lf 35738221977645) (lf 9003074083391570215076) (lf 125356405981236)) (node (lf 10773348927599370608644) (lf 12027736546106405347334) (lf 132507192058031) (lf 10773348927599370608644))) (node (node (lf 11208302727) (lf 12819243183) (lf 123709085573321) (lf 3227907)) (node (lf 1677893651) (lf 30239992635415) (lf 53332690034775) (lf 3342691)) (node (lf 7969822190145161560200) (lf 12953575607) (lf 9076870067985174806694) (lf 131954281152576)) (node (lf 56627600613383) (lf 44535120437257) (lf 9445818464107210014928) (lf 56627600613383))) (node (node (lf 40134926016521) (lf 62125695672361) (lf 14698602707) (lf 3277079)) (node (lf 98966248267922) (lf 9076626847213796245654) (lf 1843297) (lf 83572547584016)) (node (lf 999903581619536014) (lf 35738289045536) (lf 7047028777) (lf 131956697071716)) (node (lf 26940786663461) (lf 1695949) (lf 2007267) (lf 26940786663461))) (node (node (lf 110512261177481) (lf 106114751733905) (lf 118211661586583) (lf 3260715)) (node (lf 118207768879251) (lf 864792845361676440) (lf 9445746396616225063072) (lf 131951596797976)) (node (lf 15100813457) (lf 6778626117) (lf 62129722662989) (lf 15100813457)) (node (lf 483375) (lf 15906480325) (lf 974935) (lf 483375))))) (node (node (node (node (lf 141838207991812) (lf 12483674284) (lf 7449747535) (lf 2023655)) (node (lf 95117487743109) (lf 3691421747) (lf 9076770979996205891734) (lf 3162431)) (node (lf 118207768879239) (lf 8254906427) (lf 1876069) (lf 109962437656616)) (node (lf 123708011454609) (lf 125907571875973) (lf 132507057823917) (lf 123708011454609))) (node (node (lf 13221666949) (lf 15906349229) (lf 53331750412305) (lf 1153058959534047422)) (node (lf 3422724115) (lf 32988905898004) (lf 8255135771) (lf 3195211)) (node (lf 119307817394327) (lf 106115557138605) (lf 4353927054535982596134) (lf 109963377180726)) (node (lf 125906229469349) (lf 127007083520135) (lf 131407143362735) (lf 125906229469349))) (node (node (lf 13355901063) (lf 16040452263) (lf 132506252353741) (lf 3326211)) (node (lf 3556974613) (lf 531454995955236886) (lf 15101321435) (lf 3244399)) (node (lf 4093861909) (lf 1564859) (lf 7584161895) (lf 126457259802696)) (node (lf 100617059377319) (lf 468418346611146760) (lf 9445818463007429755056) (lf 100617059377319))) (node (node (lf 84122371432583) (lf 62126769446929) (lf 6174687300) (lf 3195173)) (node (lf 47830433718291) (lf 101717107974297) (lf 436900847076114464) (lf 131951059927056)) (node (lf 4362346513) (lf 7121298999747529801888) (lf 132506789404841) (lf 4362346513)) (node (lf 468400752277356552) (lf 5436448837) (lf 2023635) (lf 468400752277356552)))) (node (node (node (lf 9798992004) (lf 3288702989) (lf 7449862223) (lf 16577781943)) (node (lf 11745239183) (lf 3691405331) (lf 123709622509721) (lf 3326271)) (node (lf 14429642887) (lf 12685107355) (lf 486445941139456036) (lf 126455112319016)) (node (lf 29139809902597) (lf 1630279) (lf 130307430383788) (lf 29139809902597))) (node (node (lf 1543577607) (lf 4228259887) (lf 62128917192777) (lf 17248952513)) (node (lf 10134659219) (lf 9002857885867424759972) (lf 6510321755) (lf 3244369)) (node (lf 119309428007061) (lf 35738356244535) (lf 131407277777063) (lf 131953610063926)) (node (lf 125906229436549) (lf 963883583378350214) (lf 508967238281003088) (lf 125906229436549))) (node (node (lf 40133852209159) (lf 35737416622121) (lf 132505178546321) (lf 3227913)) (node (lf 3556974613) (lf 101717107859607) (lf 15101321423) (lf 3252619)) (node (lf 6241624097) (lf 1581121) (lf 62129454227529) (lf 126458199326806)) (node (lf 127004935774343) (lf 8560262138234951729288) (lf 1007667) (lf 127004935774343))) (node (node (lf 84122371432581) (lf 132504104607919) (lf 1761367) (lf 3162407)) (node (lf 47832446984211) (lf 106115288703145) (lf 141302345441489) (lf 100065759117336)) (node (lf 53328528744465) (lf 9445602264933327044768) (lf 128108474212521) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 5167947789) (lf 2056371) (lf 8560118009301034123428)))) (node (node (node (lf 4630585349) (lf 7315234853) (lf 16040714439) (lf 207815952777274)) (node (lf 2951695242168969052172) (lf 12148170899) (lf 123159866687640) (lf 3293509)) (node (lf 18143619768341) (lf 35738222026805) (lf 9003074085041039229092) (lf 105565196386356)) (node (lf 55528894275589) (lf 47833655336967) (lf 1648378493358686254) (lf 55528894275589))) (node (node (lf 4764917767) (lf 7449600047) (lf 101553901350691461298487368) (lf 3162371)) (node (lf 14161240211) (lf 9002857885867424645268) (lf 761933) (lf 3162467)) (node (lf 7969822190145161576596) (lf 106115691405495) (lf 9076870068535266394278) (lf 123158187999296)) (node (lf 56628003282983) (lf 57729259987013) (lf 132507192107185) (lf 56628003282983))) (node (node (lf 40133852209157) (lf 62126769446959) (lf 745555) (lf 3211535)) (node (lf 99516071190675) (lf 7010591510958326464662) (lf 14967038159) (lf 3277179)) (node (lf 414364153214615564) (lf 292768064666468384) (lf 7584161865) (lf 131956428636256)) (node (lf 1035923583082487942) (lf 745549) (lf 549504032302579762) (lf 1035923583082487942))) (node (node (lf 110512261111941) (lf 106114751766673) (lf 531476438915366934) (lf 3326247)) (node (lf 10256777044238822162438) (lf 864792845495992488) (lf 9445746397716005191840) (lf 123155503644696)) (node (lf 10805780625) (lf 55530505183301) (lf 1080992019110232232) (lf 10805780625)) (node (lf 8560118009301034107016) (lf 15906513101) (lf 9224480056518695862450) (lf 8560118009301034107016)))) (node (node (node (lf 10000343173) (lf 15906250925) (lf 1712209) (lf 16846282943)) (node (lf 7674638256168252850312) (lf 33538661720085) (lf 6376104027) (lf 3227975)) (node (lf 17593863946248) (lf 4362575925) (lf 9003074085041038983332) (lf 126455917625396)) (node (lf 99517413531813) (lf 118211393167559) (lf 16175194319) (lf 99517413531813))) (node (node (lf 13355786375) (lf 11879702671) (lf 132505178595529) (lf 3252619)) (node (lf 1677893651) (lf 34638307581975) (lf 53332690001999) (lf 3178861)) (node (lf 1270064576834265106) (lf 12953575607) (lf 1908841) (lf 1572928)) (node (lf 56628540203047) (lf 57729259970569) (lf 9445818464107210014896) (lf 56628540203047))) (node (node (lf 40134926082057) (lf 62126769446957) (lf 14430134419) (lf 3293463)) (node (lf 98966046916740) (lf 9076653869361651826838) (lf 53332690051153) (lf 92368640737296)) (node (lf 1318945) (lf 35738154827808) (lf 132506789404901) (lf 1867876)) (node (lf 22542605918217) (lf 1794253) (lf 2007251) (lf 22542605918217))) (node (node (lf 110512261243017) (lf 132504104607913) (lf 122609976533143) (lf 3309867)) (node (lf 10268893319) (lf 4228358203) (lf 1859683) (lf 1245208)) (node (lf 15101075617) (lf 6778560517) (lf 62129722662957) (lf 15101075617)) (node (lf 163831125229612) (lf 15906611405) (lf 974903) (lf 163831125229612))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9e39685470e5d 0xb5e16b85e905bd 0xab615685e1056d 0x11da15bc29305b5) (w 0xd0410342df88aa 0x15a41e643398672 0x11ec2e484748ed3 0x11ee06782a288eb)) (q (w 0x135c240476b850e 0x174c163476d8c12 0x33c08d476f8a52 0x14642ee851e8ee3) (w 0x147e12580928a33 0x1dce2f485f30a6d 0x18823bac0ed0235 0x11da3bbc5e70bda))) (q (q (w 0xb123bcc5cb0baa 0x1154234477b850e 0x1dfe30484848efb 0x3fc00747818206) (w 0x179c244478381f2 0x13241cf84838906 0x90c16581d88f0b 0x1e260bf873e8f0f)) (q (w 0x5ec09d478b8eb2 0xbcc17887048f1b 0x1e460bc813a8f1f 0x1a9a3c9c5010a49) (w 0x18c427b47958daa 0x16ca3ccc4d10f2f 0xd2c16b479b8a8e 0x1e7e2e885108f3b)))) (q (q (q (w 0x1e86305834b05b5 0x1e8e38282ed0e49 0x1e8c17582f50e05 0x129c184813e8f47) (w 0x129e30882da8613 0x1cda3d2c3a3090d 0x12223d3c7330926 0x122630484db074a)) (q (w 0x132c3d4c3a50905 0x1eb60cf82068f57 0x81a3d7c5e90561 0x112c27e47b184e2) (w 0x1ece14382a489fb 0x1c02322c6450cbd 0x197e3c7871705ea 0xf6c33f86b50d55))) (q (q (w 0xd0c1b747b583fe 0x192434047b782f2 0x182c16d468183fe 0x1eee1a1815c8f73) (w 0x1e023dec5d30a21 0x1b3c32d478189b6 0x1c0417687148cb7 0xbcc17387028f7f)) (q (w 0xfcc1e847bf8f7e 0x86c10347c1879e 0x1f1622a846a8f87 0xb5a3e3c29b001d) (w 0xd1410347c9838e 0x1ea626287a8868b 0xb723e5c4cd0905 0x175423547cd8c16))))) (q (q (q (q (w 0x19fe33f81fe8f9f 0x1f460bd84d109f5 0x1f4e2b481cf03e9 0x183c1d387c705b9) (w 0x9d40fb47c7839a 0x5fc26887ba8fab 0x7dc11185be8f77 0x9fc0fa47d78ae2)) (q (w 0x1ec09a47d98ae2 0x1f762f6862a8fb7 0xa8a30ec61d0bed 0x17436e47df8baa) (w 0x1f8e367863c8fc3 0x16323f2c0070cf6 0x1f9e28a851b0446 0x163410f822303ed))) (q (q (w 0x1c3f186a88fd3 0xa1c15047e387b6 0x1fb636786a88fd7 0xb0a3f7c17309d9) (w 0x192432347f1850e 0x2e614b80b88c8f 0x1432324c6190bed 0x17da3f9c4670ba2)) (q (w 0xdcc28a47f58532 0x6440f047f788ce 0x1fee14c82068ff3 0x1ff625a80d308d1) (w 0x1ffe0c885550a21 0x200639c83790e65 0x200e22a860508e5 0xf8a402c42f09d9)))) (q (q (q (w 0x17142df84110b12 0x171410f85bc900f 0x202e30d82069013 0x119a406c43509d5) (w 0x18f4003480f86f2 0x8ec1b4463d8c7e 0x1754234463f8486 0xfdc2c74811854a)) (q (w 0x47a409c5bf0b8a 0x117430e481580b2 0x1c641bc871c8c3b 0x205e071811a8e3b) (w 0x81a40cc293055d 0x156c1e2481b8392 0x33c3d9481d885e 0x1f963f281fe903f))) (q (q (w 0xb0a33dc67b03fd 0x1aa41ed48218ba6 0x208e19282068d53 0x20961bc854f0781) (w 0xa92110c2210561 0x16c36f4827819e 0x12cc233482980be 0x18e431b80069057)) (q (w 0x18e625a84688c6f 0x11e2416c4b509d1 0x18aa417c60501da 0x119a418c61909aa) (w 0x3a408f483386e6 0xb242e582c0906b 0xb2602b81208583 0x172e11383110651)))))) (q (q (q (q (q (w 0x48241bc34b0c55 0x12ec3bf48398196 0x20f61a3862a9077 0xa8a41fc4550ff9) (w 0x2ec234484181a6 0xf6c3ca86b29087 0x186c41e44c38986 0x20f612280928f2b)) (q (w 0xd7a422c07f0279 0xc9c411484784c2 0xa942e9850e9047 0x17141fb85be9093) (w 0x17c2ad81e49097 0x213e02f81e4909b 0xdbc1b5826d1045 0xdc413b833884db))) (q (q (w 0x1314240485186d6 0x117c243485388ba 0xab242ac611021a 0x189242bc3710436) (w 0x2166308833f0996 0x1b8e02f80590dc5 0x11aa42dc4d10c49 0x12416e48019002)) (q (w 0x12e4279485d808e 0x21862e8852890bf 0x75a431c5050a6d 0xf409d48658486) (w 0xb6c42e886490cf 0x2196084848705ba 0x14f2434c26f06dd 0x4da435c591071e)))) (q (q (q (w 0xf1a436c13b003e 0x218423c486f8866 0x182c19f82d890c3 0x7c01082ac90e3) (w 0x21d6265848090e7 0x216243bc5330c55 0x182c15b48598c62 0x15742a5874690f3)) (q (w 0xb5402281d490f7 0xe5423c487d8486 0x8f611e87c290ff 0x15da3e1c5fd05bd) (w 0x181c29c48818a7a 0x17742f982b29107 0x15ac22585c4910b 0x191e3238006910f))) (q (q (w 0x16d2444c05d078d 0x154c3ae488b8866 0x74c16e488d8ab2 0xd161a48344911f) (w 0x22462fc81af0565 0xb72449c24705b1 0x225614982b70486 0xada44bc5010a4d)) (q (w 0x88415948998c1e 0x226e265877e8443 0x1b9e13182610dcd 0xada188c3110bed) (w 0x1404294489d868a 0x2272450c395113f 0x1804450489d8c16 0x21e619f88789143))))) (q (q (q (q (w 0x1d92451c80b0c45 0x36a452c6e904ca 0x202a453c00d0012 0x81419548a98482) (w 0x141429a432b8402 0x22b619e82d69157 0x18a431285a11015 0xf6c3f68694915f)) (q (w 0x4043d046958702 0x9e41b847ed8526 0x17ac28e48b1864e 0x81c1a386249167) (w 0x178c31448b59016 0xde43af46278c4e 0x107428f46298e96 0x20f6020883c8a3f))) (q (q (w 0x21e23c2c48d0f09 0xb9c3f6487985c6 0x1eae24687aa8fdb 0x1f4a087c10f0911) (w 0x150c450448980da 0x1f5e13a87d68fa7 0x21fa450c6010a55 0x190c003487f8c02)) (q (w 0x18ee31d80068c87 0x7fa003c641000d 0x19f40ff46418cf2 0x19e6341829083ff) (w 0xf6a148c6850521 0x1a9c1ed467d8d4a 0x1a1635583da8d07 0x140a1edc6ad07b5)))) (q (q (q (w 0x1af428146a58d72 0x1aae35d85028d4f 0x185a281c6b70a05 0x1b6c30b46ad8dae) (w 0x1ae636c86168d6f 0x1a1a30bc6d10c2d 0x1b4c33746878da6 0x1a6e369869a8cdf)) (q (w 0x140a33ec6d30cf9 0x1b4c30b45038da6 0x199e36a86668c2f 0x190231dc6d50c75) (w 0x1b5434146418daa 0x193e367864e8d07 0x19ca334c6cf0cd1 0x1b3c34f46738d9e))) (q (q (w 0x19e636786788d3f 0x1a352c6cf0d49 0x1b240ff40078d92 0x1a5e35a869683ff) (w 0x190a350c6b50d41 0x1ad434246438d6a 0x1a3e348868e8d0b 0x19da336c6910cd9)) (q (w 0x1a4432846778d22 0x1a4630888648ca3 0xa8235ac1911091 0x1d1235dc1910f7a) (w 0x1f9235ec55d0aa6 0xf4a364c28b0512 0x1b3e2b5844b070e 0x734368c60f0a71))))))) (q (q (q (q (q (q (w 0xa542c383288da7 0x221415682b30a2e 0x1b562b681a70bf2 0x1b5e2c284470b79) (w 0x1b6626384cf07c5 0x1b6e11083290561 0xa8a3dec5ef0c36 0xa5c1594849850e)) (q (w 0xd143dc4865834e 0x22e618f835e916f 0x22ee38c83950e3d 0x16fe2b385990b7d) (w 0x11d422d83970c79 0x99c1ae447588ee 0x15342ab8744917b 0x1d7c2a68764917f))) (q (q (w 0x1ef62ed87bc9183 0x230e2a0854d0ec1 0x2316267844109e5 0x231e3af85510e95) (w 0x202a445c5571115 0x188c29b85870392 0x141430385990b7e 0x87445448c98ada)) (q (w 0xdbc1b586250c4e 0x22a630484db0686 0xaba465c1910541 0x115c3f14025804a) (w 0x10bc1e348cd88b2 0x23460648120919f 0x2332215c42b09d9 0x1f3c15148d3809a)))) (q (q (q (w 0x2356072863c8f9f 0x225a46bc0c50241 0x197407b48d98376 0xa343f240f7800e) (w 0x23761a1836c91b7 0x11a246fc26306bd 0x15446948e18192 0x12d4064812108d2)) (q (w 0x1a14361858291a7 0x239614782c491c7 0xcf416d48e781ca 0xa4c171811111d3) (w 0x12bc23348eb8c22 0x23be0e281e091db 0x10aa478c2e31031 0xc841af442b8966))) (q (q (w 0x23d60dd852891e7 0x13b247bc0bd0c85 0x10ac25a88d3084a 0x17c1bc83c691a7) (w 0x23ee0dc82c691f3 0x13b247ec2e305b5 0x3a446a48ff896a 0x240602f811e91ab)) (q (w 0x1a32469c16511a5 0x7fe17f833303fe 0x1602346c6090c55 0x84435fc67d0d7e) (w 0x237631788dc9207 0xac2482c2110b01 0x22ba483c29305c6 0xb8c19f8369064e))))) (q (q (q (q (w 0x43400749098c5e 0xdc294490b8226 0x8c41168896921b 0x243e2cc87628463) (w 0x143a46bc05511ad 0xdf446649118a02 0xab2489c46908da 0x103c29249159046)) (q (w 0x243601a890c922f 0xcca48cc32d0585 0x16642e2491b860e 0x247e280850c923b) (w 0x144a490c1b303c5 0x18f2289c3ed07e2 0xb8205ec6a9017a 0x1a0436249238222))) (q (q (w 0x18bc39f4681920a 0xfc428649058eca 0x249e2cc8626924b 0x16642b283a30a69) (w 0x17ec280890c9253 0x227e2fd889e9257 0xf12496c31906b5 0xa4c47e492f80be)) (q (w 0xa6014800e91fb 0x20d2498c05f0241 0x640f14933809a 0x18ac2cc8634926b) (w 0x1540f349378c4a 0x17ec44b49398326 0x24f6024848a9277 0x1fca49fc4bb0905)))) (q (q (q (w 0x10ea1f5c3e707d6 0x13402c863d0d5e 0x324234812108b2 0x13b4274840507d6) (w 0x24fa21dc8d311ae 0xf0c27480e3071e 0x17c1bc849b023e 0x137408a843b0766)) (q (w 0x10ee3af8165096a 0x1d7a357c57b0b8d 0x10ee21d88d38aa6 0x24fe12782590cfd) (w 0x236221dc43b0ea1 0x9e445748d98bfe 0x18bc305833f1212 0x250622b84669213))) (q (q (w 0x250e3178339115d 0x9e413783391145 0x101427448a38c5e 0x251e1a688ae928b) (w 0x1e82476c45711d9 0x17bc15949498222 0x38c1c7848a9297 0x23d630188f4929b)) (q (w 0x120a4a7c38507a5 0xe341e749518746 0x91c0ea438d8f82 0xf224a9c5390a6a) (w 0xac24aac3d10046 0x9242d44025804a 0x256622f800e92af 0x10841e0840909d5)))))) (q (q (q (q (q (w 0x257620284c292b7 0x1b0e1c086970d85 0x7c24a2c94509d9 0x6fc161495f83b2) (w 0xb1a4b0c6030662 0x190c46a81c18382 0x14924b1c67f0cf6 0x1202203c4070806)) (q (w 0x85c0cc496589a6 0x24a6304892892cf 0x25a61bf80cd08d9 0xec24b1c60312c5) (w 0x2d4231496b882e 0x1c32e80f292db 0x25c60b5882c92df 0x4f24b9c06b001d))) (q (q (w 0x215a4bac07501b2 0x215e3188339064e 0x228a447c60f111d 0xf0a4bbc6070b32) (w 0x25ee1ca897986f2 0x4e24bec5850b8d 0x121201ec2dd007a 0x1534388497f8212)) (q (w 0x10d4276454d8e1a 0x260e25d882c9303 0x22c44c2c33906d5 0x1c1c2a4870e930f) (w 0x262e442851a9313 0x263631b86930701 0x1df228fc51f0c55 0x17bc28f498f8176)))) (q (q (q (w 0x161c0d585168a3f 0x224e12488929323 0x75a4c9c60105bd 0x85c35f4995808a) (w 0x39c07586468d7f 0x1aa41ed8475132f 0x1894449880a88eb 0x171a4ccc3450c4e)) (q (w 0xde4236499b8896 0x239c0df88da933b 0x13ea46dc2c1058a 0x267e24688e78896) (w 0x128e24f84a308d1 0x46a468c16511a1 0x12d423649a182e2 0x123427949a38192))) (q (q (w 0x114427c49a58896 0xe861d08534934f 0xab24d4c6070b46 0x18824d5c2f3034e) (w 0x189a4d6c6070b32 0xa8a4d7c59f099e 0xa1c4d8c0d3063e 0x21962fc88649367)) (q (w 0x1eda1e1c55d0785 0x1fc09c49b584fe 0x1e9630687a4936f 0x26e60d382ef0559) (w 0x4ca4ddc1770fb5 0x12124dec17700f2 0x120a4dfc481008e 0x16c08f43ab8756))))) (q (q (q (q (w 0x18844ab86249383 0x20360b7880c92af 0x26fa4e1c2870bad 0xd6a4e2c5e30bda) (w 0xe0c1e549c782c6 0x16409049c98886 0x1e143d483e29397 0x1ea626584f28f0b)) (q (w 0x1b3a1d5c1070755 0x27243c246cf80ea 0x1e160358107074a 0x16324e4c0bb0269) (w 0x141428d42298452 0x26fe22e89be939b 0x1e924e7c2630b65 0x10fc2e247a588be))) (q (q (w 0x15d60ed8574887f 0x12124e8c16b06b5 0x112c1e949d388ba 0x275e0e681f293ab) (w 0x4144ecc06b0275 0xf6082803c93b7 0xb824eec57b0b69 0x182c41b49df8c22)) (q (w 0x27860e682dc906f 0xa8a4f1c45f1135 0x17e415949e5850a 0x35c15949e78526) (w 0x4ea4f4c5f9034e 0xc1c1ac49eb80fe 0x27be183835a93db 0x27c6305834b05c1)))) (q (q (q (w 0x27ce17281a713cd 0x25623bcc779058d 0x18342418485075a 0xcbc05287e493eb) (w 0x27de1618961058e 0x27e60d38295055d 0x7d23d8c2690f61 0xb624fdc1c904d6)) (q (w 0x115423c49fd8c1e 0x2806303853493ff 0xfc61f8849f07b5 0x14ea3fac60f0fe9) (w 0x280e2cc853b8c0e 0x2372502c5050da5 0x5fc45448dd82fe 0x191a503c6311153))) (q (q (w 0xf8a504c0c301aa 0x1d8221ec43d0886 0xb5a505c5490aae 0x1b241514a0d8202) (w 0x182422e89648d93 0x4dc03d849492cb 0x744b74a0f8266 0xa8c15382870516)) (q (w 0x123c2414a1188ca 0x162c28e4a138212 0xf8c0d68389142b 0x285e2ed86191016) (w 0x66a502c5631409 0x190c33480f111f6 0x16a247dc67f0cf6 0x11e250cc24b083a)))))))) (q (q (q (q (q (q (q (w 0x286e07882c70072 0x7b250ec4030739 0x12c090421d843a 0x58c08d4a1f82c6) (w 0x18ac25d84769443 0x113c1e94a238bfa 0x218e0e88862944b 0x17da513c5051251)) (q (w 0x17d41594a299016 0x1dce12087729457 0x122a516c3fd0715 0x28c63158a2f8bda) (w 0x26f2519c5ed0909 0x16644094a3585e6 0x254e30389529027 0x27e2409c62f1025))) (q (q (w 0x27e617785f9064a 0x139251bc1610241 0xce44344a39876a 0x21a64c388b11046) (w 0x22c608280690265 0x10fa4c3c5910b5d 0x6840fb443f8b3e 0x28f614c82d89477)) (q (w 0x13f2419c4ad1065 0x124c42244fd8926 0x4cc03f8494908b 0x183c4314495826e) (w 0x28fe0b8835e90c7 0x1fc23d2c0fd0f49 0x34c3d94a418bfe 0x8a620082289487)))) (q (q (q (w 0x2312200c4910f49 0x150444f47a58c5a 0x23162a0893a913f 0x1b3a495c5411255) (w 0x159c4fd46cf8926 0x27a617989e89277 0x2442458c2ed1161 0x12443c249118a82)) (q (w 0x15562aa88f88f0b 0x285a434c62f10d1 0x17f44ff48f98bd6 0x27fe3028a1a93f7) (w 0x1de24ccc60b1331 0x181c49b47798c0a 0x37400580e0926f 0x38614b89e881bb))) (q (q (w 0xfaa46cc54511b1 0x9c1c643eb87d2 0x154c3ad438d879e 0x6443d949e98a96) (w 0x12bc25983da942f 0x31606288f69437 0x1bca47bc87b1311 0x1f92371c6e30fc2)) (q (w 0x8bc17f80a5121a 0xb1c0f082a50542 0x6ec30182870fe2 0x78410682a085ff) (w 0xbfe0dd828705fe 0xa1c17f80130549 0x14040dd854503c6 0x19ec2bf859485ff))))) (q (q (q (q (w 0x65c15245458d8e 0x1f8631689a68d8f 0x13dc27c844b0931 0x1f96410852689ef) (w 0x1cc2410c0ed0239 0x1c8c37f89898fda 0x29162e982a4934f 0x291e03481cb03e5)) (q (w 0x11cc07383990fc5 0x1acc26049939326 0x1432525c6831493 0xdde2e883770afa) (w 0x15f6304845d0915 0xa3e077828f058d 0x12522cbc2350b2d 0x10141e24a4d85e6))) (q (q (w 0x672401c3911006 0x35c09b4a4f8416 0x3b43bc4a5181fa 0x1d742a887488ef3) (w 0x169431548bf917e 0x1824265848a94a7 0xcf417482d694ab 0x29661a1885a94af)) (q (w 0x238a52dc0cf0d69 0x16be2d785b30422 0xb14161803501e9 0xec01f848281eb) (w 0x18341d1885294bb 0x297e351839c90a7 0x11ea530c5510781 0xfa4274447b8512)))) (q (q (q (w 0x72c0fa43e989d6 0xbb43984a6380d2 0x10c43744a658dfe 0x18dc3254a678e96) (w 0x19aa535c06514d3 0x29be0cd8a6d8c86 0x24fa538c42f0b65 0x29ce1ad835f065e)) (q (w 0x149a53ac42f0d29 0xa9253bc2c70ba6 0x297409a4a798322 0xbac16d4a7b820e) (w 0x179e2fa85e70212 0x206253ec2f112e9 0x12443ed481985ca 0x12fc25e86a88fb7))) (q (q (w 0x22dc0e387fa94ff 0xb9c44847fb85ae 0xd143154a8181b2 0xffc1fb84f49507) (w 0x2a161ba87e287ff 0x14da4f0c60f13c1 0x1a7c1ce4a878abe 0x6ec0f24a898d52)) (q (w 0xa1c0dd82c29517 0x2bc09e4a8d8bf6 0x33c08e4a8f8276 0x1de60dd87789523) (w 0x265616c899505b5 0x297a549c6070c45 0x62428b4a5f8c8e 0x2a5614285e1104e)))))) (q (q (q (q (q (w 0x2a5e16385d5105d 0x219a54cc0ef08ed 0x18b42de4867808a 0x2a6e0b5835c8b7b) (w 0x1aa254ec4050fc5 0x2a7e31e84b1096e 0x119a506c2ed1419 0x3543634aa1895a)) (q (w 0x2a960b5835e9547 0x2a9e44f84710581 0x2aa610982190a1d 0x18a555c6470d45) (w 0x3c44304a6994d2 0x5c41ae48618736 0x6ec5538778955b 0x11a407189c88ef3))) (q (q (w 0x79a4e4c4550f86 0x21b44fa4aaf80be 0xec24fac17b0206 0x62428e40438086) (w 0x2ace46a867a9563 0x143628889670a19 0x1f3a4b3c28d0585 0x6623e7c0cf06f2)) (q (w 0x190c49f4ab58cd6 0x63412c81e6956f 0x39c05f811c9573 0x64c1bf85109577) (w 0x6f41cd889e8327 0x2af602f83c6837b 0x2afe33d81b90c79 0x2b063e181170ef9)))) (q (q (q (w 0x1f0a15bc2e5056d 0x5840324ac381da 0x13b20b0c6a90c9e 0xc454b464f8966) (w 0x572018c0ed0066 0x24ac4fd4a97907a 0xbc431887b6958b 0x2b2602e83c4958f)) (q (w 0x189a565c16b09d9 0x1c32e4acd8c6a 0x12444db40f581ea 0xde452287fe8cbb) (w 0x8642da47ff8322 0x27ae24889ea936f 0x1e7e40783790f3d 0x29164d885d50ff9))) (q (q (w 0x1442567c37b01e9 0x203c4ce85d1053e 0x267620585b2853f 0x18ec34e8a1d073a) (w 0xb7c23980e701d6 0x3ac08e4ad188aa 0xe40f24ad3809a 0x1a0a56ac39d0066)) (q (w 0x11cc56a869d0962 0x2b5423c4ad788aa 0x1a0c1ed869d132e 0x2b5c201899c95b3) (w 0x16ca56bc45508e6 0x2b6456dc40f080a 0x98c56b8ad98946 0x1154234846b07da))))) (q (q (q (q (w 0xdfc37f871315bb 0x2ec23585210bfa 0x58c46b4adf88aa 0x1c3437c8add15c3) (w 0x2ec29085fd15be 0x22f60b688bc95bf 0x2b7e3b283b315bd 0x191c23c86a315a9)) (q (w 0x14f208cc04d0232 0x11e415a838f0bba 0xd741ac8117062a 0x6cc0c482e1065a) (w 0x183c2fe81e503ce 0x2b4456d81190526 0x11542fe8939017e 0x2b4208bc2630a42))) (q (q (w 0x11a423583ed15b2 0xdfc37f8ad988aa 0x98c2fe845508d6 0x2b5450e899c95c7) (w 0x11cc01b86470d46 0x267622a85fd0f86 0x52e1ae814b06b1 0x148457181170dfd)) (q (w 0x99c56d8ad0822f 0x18ec1ed864d00ca 0x5c25884b70c8e 0x11a423580e701d6) (w 0x58c064811b0242 0x2b4622a85fd0dd6 0x58c06488d715b9 0xecc56881170df2)))) (q (q (q (w 0x45e3b285210bfa 0x1be256ec2fb15be 0x79400b8ae315b2 0x115423585fd04c6) (w 0xa4c16e81b315a2 0x2b7e05d85210c1e 0x1cac131893915b1 0x2ec56f87030dde)) (q (w 0x1cc256fc5210bfa 0x1d941d98adf022e 0x2b8c3af411795ba 0x98c0a54add8a42) (w 0xcb45688add15bf 0x14841d9829305c2 0x24e40648ad895bb 0x1c0c377872b04c6))) (q (q (w 0x14842fe83b315ba 0x3ac18c8ab68e07 0x46c1ae835b01ce 0xcb4064816311ae) (w 0x1bf4397829305c2 0x14bc29687030e22 0x14b62b28561022e 0x1a740f281b90c75)) (q (w 0xb7c2048ad50232 0x3b441780cd017e 0x5c56c411988aa 0x115423585fd1042) (w 0x1f0c077899c8a5f 0x3bc07886468e07 0x1aa434f8ad513f6 0x1c0c2518adb07b6))))))) (q (q (q (q (q (q (w 0x98c29786f906fe 0x1154234846b07da 0x128c32883da8a5f 0x10240b6803100ca) (w 0x1dd4410837f05be 0x1bac38680ed105e 0x11a423583ed0a5e 0x1bfa297c4550bfa)) (q (w 0x2b442fe82630232 0x158429083b30a5e 0xc454441198a5a 0x11ac41084a307da) (w 0xb7c20480c908d2 0xecc37e80ed105e 0x14b408c84550bfa 0x11e208cc5210aca))) (q (q (w 0x14b64cb86470736 0xf6c1c0849f1281 0x9140eb452f8d32 0x119a020c15d0082) (w 0x175a122c37d124a 0xe6448b47038942 0x265c1ed872b9326 0x6f40b184b10236)) (q (w 0x11a41f685fd0a02 0x1d8c22a846b06fe 0x24e61cd8ac4922f 0x115431e872b0d51) (w 0x2ade26887e08e57 0x112c24b4ac582fa 0x1ba2568c3cf079a 0x11bc31684f702fa)))) (q (q (q (w 0x125c51286e482fb 0x58c090805902fa 0x2b441c784730976 0x12b408a85fd08de) (w 0x1154235837308d2 0x58c090417d8aca 0x5f650f817c8dcb 0x5f42fe8ad90ec9)) (q (w 0x1154235837f06f2 0x287c568417d8a42 0x289608a846f071e 0xc641ad830502a9) (w 0x18dc32980850cfe 0x39c07581630c86 0xdcc2fe8a2508f2 0x11ac1bf846907da))) (q (q (w 0x93c12c826108aa 0x14cc4f843058aca 0xd3c08c8117079a 0x1cbc2268a1f0526) (w 0x98c18286e70eae 0x141c08a891702fa 0x45e22a846b06e6 0x141c22a862908d5)) (q (w 0x115431c4117822e 0x45c0718a208233 0x194403241178232 0x18b427b417d87b6) (w 0x45e08b8712860b 0x2f227bc05f12f5 0x203c1cb83eb093e 0x102406684550aaa))))) (q (q (q (q (w 0x45e06481168aab 0x194e0dd828f0fc5 0xde41bf80311512 0x11ac41084a307da) (w 0x1154417840908d2 0x1b9e2fe80ed05be 0x151433d818d1221 0x236431e832f0662)) (q (w 0x297a2a2c1bd0ef2 0x2fc06684090aaa 0xb041a981e48aab 0x155449981b9009a) (w 0x1b9c06680bf0a8a 0xb7c22a882f0812 0x5f22a2c5fd01da 0xde41bf816d0062))) (q (q (w 0x1dd441084a307da 0x20bc204846908d6 0x17f407682df08aa 0x155619888da82fb) (w 0x45c2a280c902f9 0x5f62b983cc822f 0x151622a84b108d1 0x1512397c92113e1)) (q (w 0x64c122872b0192 0x39c22a85fd0a02 0xa422a2c7c301d6 0xcf447e43038606) (w 0x1d8c398873f0c1e 0x1f0c07181170ef3 0x8b40e245458a8a 0x15ca46dc1e303ce)))) (q (q (q (w 0x113427c83cd0c5a 0x12b440086e10e6e 0x1154235837308d2 0x18cc0be457382be) (w 0x1ba43ac844d09f2 0x57c27085730e96 0x46c0258059071e 0x1cac0738abb08f2)) (q (w 0x11ac25184ad06e6 0x45c28385fd08d2 0x6f429085450976 0x1404122819309ee) (w 0x47202cc0c908aa 0x5f64cb8647009a 0x1a7423c80050739 0xf6c341899702fa))) (q (q (w 0x11e407187788327 0x64c22a85fd0812 0x128c1f6837906fe 0x11542fe846908d6) (w 0x91601c81e28327 0x151402c80c90325 0x3243734059822e 0x58202cc71300b2)) (q (w 0xfb41bc837f0062 0x11ac3ba88210946 0x1154417840908d2 0x45e2fe80ed05be) (w 0x175c0ce81fb0521 0x19c433584a111b6 0x1a9c02f839108ea 0x265c4c6863b0c86)))))) (q (q (q (q (q (w 0x11cc07580e701da 0x6cc29c416187da 0x7439981e30ac2 0x14140b0837b002e) (w 0x11cc1c7873b0c1e 0x3b4392873908aa 0x5c00e872e8327 0xa4c0c98395131a)) (q (w 0x3b4071829d0e4a 0x11cc3e180eb01ce 0x11a423583ed0bfa 0xa4c4f8419388aa) (w 0xe54570898c8523 0x11345708160889b 0x39c22a8473053a 0x1cc2226c3ed01d6))) (q (q (w 0x11340c942918522 0x11542fe846908d6 0x7e40e241938f86 0x236c527819d03ca) (w 0x84c19a8356838b 0x293c0ce81fb03f2 0x1640648192866b 0x5841ca898c8327)) (q (w 0xfb423980eb01ce 0x1cc417188ac82c3 0x740f181b3089b 0x11a42358161002e) (w 0x1f0c07680e3053a 0x64c06484550bfa 0x10141ed416180b2 0x39c4cb898d125e)))) (q (q (q (w 0x58c39f419388e2 0x2b4c1f6819311ae 0x11a402c846b0946 0x6cc226816108aa) (w 0x64c00b801d03c6 0x128c02c80e301da 0x11ac1f68ad302c2 0x1a52226c45508d2)) (q (w 0x474204805f00aa 0x128c1f6844d08f2 0x11542fe846908d6 0x292202cc16100b2) (w 0xf9c27641618c76 0x138650d8467089b 0x71227bc6b90bad 0x18ec32186710cd6))) (q (q (w 0x15ce4c3862a8a8b 0x6ec5458a4f03c5 0x1a763218a5f0cd6 0x1b860f18a4f03c9) (w 0x162199c2370665 0xee44c640598192 0xee434a46e7802e 0x11e408e8409002e)) (q (w 0x16602c87128e57 0xfb416f84a30e55 0x1cbe22a846908d6 0xf6a0b0c40902c1) (w 0xc7c15344e189c2 0x264c56b47398322 0x160433f84b104a6 0x209c15382190512))))) (q (q (q (q (w 0xde43918a5b0322 0x39c32189970d8a 0xfb43e180eb0bfa 0x1de622a846908d6) (w 0x26341c884b108e9 0x17f423980e70ef2 0x11ac1f687c301d6 0x11d6064845508d2)) (q (w 0x1de6391814f054d 0x1de2400c60b05c1 0x235c234846b003a 0x16422a8475019a) (w 0x2b4c0c9872a88eb 0x11a423583ed0946 0x94c56d419388aa 0x19fc36283db0b02))) (q (q (w 0xa24554817d0c86 0x142441382a70516 0x2b4c3918a5b0322 0x11a423583ed0946) (w 0x1642fe819308aa 0x1c8a0bec0c908ea 0x149446d405980b2 0x1ed4320840f0ce2)) (q (w 0x8340f181e7045a 0x209c15385d30512 0x7423881e700b2 0x128c410811d07da) (w 0x33402a846908d6 0x17f423a817d0002 0x5c4276405988aa 0xc740ca82a682fb)))) (q (q (q (w 0x11d602c87128327 0x5ec4ba89db001d 0x28c077872505ce 0x149623a86fe8a13) (w 0x165448881dd112d 0x269a395c2631206 0xfb41ed864701de 0x11ac1bf803708d2)) (q (w 0xb9c44e477988aa 0x159422583c8912f 0x13f2481c49311fb 0x273c3b2491782f6) (w 0x5ec26884f50896 0x12b439f86290926 0x1de420584030a0e 0x11a423584b10a4a))) (q (q (w 0x17f423984750f86 0x245a3bcc75908aa 0x35c4b949178c5a 0x124c53e81370276) (w 0x1d6417881850c52 0x1c8c28387c301c6 0x1e62490c4750dfe 0x24843bc47998926)) (q (w 0x7123bcc45508d6 0x19f435486650ce6 0x191c07781c48cfb 0x25d61ed866d0cee) (w 0x14224bdc4c707c5 0x14264c687330f4e 0x261e2eb82bd0dc1 0xee41ca84b112e9))))))))) (q (q (q (q (q (q (q (q (w 0xfb438b85090722 0x19dc0e24509806e 0x140e28186a70cca 0x1a52284c5090e6d) (w 0x19de1f683990962 0x185c19a81fd11dd 0x18c2eb826102ce 0xe740e286ab07b2)) (q (w 0x1a5c05484550cee 0x1a1c01b898d01de 0x19b4349869b0cde 0xfb41c086990ca2) (w 0x175c250867c80c7 0x2a62a280a90a06 0x1a9c33584a1130d 0x191c32183db038b))) (q (q (w 0xee41ca80a901de 0x115428480630722 0x1f32031c03707da 0x196c07940a985ce) (w 0x191407941fd8d52 0x7f41cc88db0cea 0x1d92079c0370962 0x7f6131874b122e)) (q (w 0x1d543ab85611405 0x6ec0fe87530e86 0x6cc39f826301e6 0x5c00e81e703c6) (w 0x1f0c031800306f6 0x11cc1c783ed095a 0x782031c4550bfa 0x740f140f3833a)))) (q (q (q (w 0x1b9c1ca81bb131a 0xdec1c887e283fb 0xf6624989ba866b 0x1154234806308d5) (w 0x18e23a87790dfe 0xcd432386430389 0x7f4373845506f6 0x7161f6803701de)) (q (w 0x1d620fec2eb1159 0x9343918503958e 0x1b9c4c6801d03ce 0xfb44d380ef038a) (w 0x11542fe8473006e 0x11d437f80630f86 0x1de422a846908d6 0xe640db87b480c7))) (q (q (w 0x19ec0c681e0836f 0x2a24365872a838b 0x27b2284c24f0d0a 0x143a2a2c6b90602) (w 0xc2c16185cd03ba 0x24fc1a98355051a 0xd5618085d68617 0xaf4285867f06b2)) (q (w 0x7940f381b5057e 0xc2e55c85810616 0x18a2e6c2eb11d1 0x18e22a8469096a) (w 0x81a322c1d30a71 0x2a7a328c3370676 0x4c49a465b81a2 0x1bfc17387308cdf))))) (q (q (q (q (w 0x1cc414980a88cef 0x294068896e8cfb 0x11542fe8473006e 0x5ec55b46878f86) (w 0x1aa63ac86e90eca 0x19ec0c683990d4d 0x1ae40f085d70cb6 0xcbc19882bb057e)) (q (w 0x54c0a6845506ae 0x190c31e86470962 0x1c5e01b80a501a2 0x98413186a90dfd) (w 0x11d439f86870e2e 0x11cc3e184ad00c6 0x1d2a354c4550bfa 0x1e9c4e4472b8926))) (q (q (w 0x11cc233804b0772 0x19ea3a1c4550bfa 0xc74153425184a2 0x83415347538316) (w 0x15ac1e447798316 0x16021e4c4930896 0x64435a82a70432 0xee41ca88da8f6b)) (q (w 0x1f8e04b8a688f9b 0x19cc46d48ad83ce 0x236e0f1867b036e 0x157c2cc85051401) (w 0x23be30585cc91d3 0x6444c684b10669 0x267248bc3ed031e 0x94c25881e1036e)))) (q (q (q (w 0x1ad455485810cf6 0x1b1433887cd131a 0xfb4323863d0c76 0x11cc01b846908d6) (w 0xa9c3e184550bfa 0x6de15282890ba6 0x1de411684b111b5 0x6dc00b81e303ce)) (q (w 0xfb448b82a50512 0x11cc01b846908d6 0x6de3e184550bfa 0xe441ca86850d55) (w 0x8b434284f6845b 0x1aac2eb44f78722 0x1a4c34b83990c2e 0xc6c27b83810d2a))) (q (q (w 0xa9415181910962 0xfb40db80030516 0x17f4239846908d6 0x942001c06308aa) (w 0x1d0c37841b784b6 0x1cec3d388fc84a3 0x1cdc378873d0e66 0x1c74481871e84b7)) (q (w 0x16061b9871b0e42 0x23ca30bc7e303c9 0x2944b746f184b2 0xc23a86868e3b) (w 0x1c8630a85d68007 0xfb419a86ab0e05 0x1ecc234846b0322 0xe542fe8455050e)))))) (q (q (q (q (q (w 0x11ac1f6898c8e07 0x6ec4fb473388d2 0x128418086b68e6f 0x3540c787b28603) (w 0x285c38187328943 0x34c250864308aa 0x119a39ec0f101de 0x1d0e0f383b90cb6)) (q (w 0x55a3bcc65b101d 0x1a7409f8a6902ce 0x119c4c683d507ae 0x198422a85fd0e2e) (w 0x1e9e07880ef0c7a 0xbc438d84931175 0x94437f81331392 0x26341f3861702be))) (q (q (w 0x14840dd804b08ce 0x297c34e808b0cb6 0x11542fe847301c6 0x3bc31e86590176) (w 0xd5a38dc7c301e2 0x173c15d84a9028e 0x1c820a3c73702ce 0x59e2c9867b051a)) (q (w 0x1d2c37f83d90dd1 0x1f0c3ac835781c6 0x53404b43d98176 0xbc4391459382a2) (w 0x11d412886ff0266 0x1cf403180bb01c6 0xc3e185fd08e6 0x1cfa128c04b08aa)))) (q (q (q (w 0x17f4239873d1242 0x1c8600187c308aa 0x1b3452f859511b1 0xc1c2eb45958c8e) (w 0x77428583078586 0xbc409946cd851a 0x165239bc1790b02 0x55a3e6ca5f0462)) (q (w 0xd642eb81750612 0x1b8404a82bf057a 0x196c23383b9076a 0x84c10a81f90116) (w 0x198432c8743033a 0x190c335863d0cc6 0x24fc30a8334812b 0xdd437082bd0bae))) (q (q (w 0xd3c35484670772 0xe5435580950cd6 0x1cf403183910c86 0x1f0c07780f108e6) (w 0x17f422a84750006 0x83c0ba81568cb3 0x185433d81b7041a 0x6d415e85d70612)) (q (w 0xee41ba83350dc2 0x25432c865b08ce 0x18c1c883950d56 0x11542fe84730e7a) (w 0x19ac31e86630cc2 0x3c423a80ef0c86 0x1e9a04ac0030f86 0x78433d83ef0426))))) (q (q (q (q (w 0xafc198832f131a 0x17f438b814b08ce 0x3c4077863d08aa 0x6ec0fc80f282af) (w 0xf541f78a5f0e36 0x11542fe8473131a 0x3c407786430cd6 0x7ec35b40f38f86)) (q (w 0x1aac15e819d0bae 0x10341cc8617115a 0x12c40a6865b0806 0x55c079846702a2) (w 0x191c22a85fd08e6 0x3c407786430cd6 0xf544c640f38f86 0x29a4354869d08ce))) (q (q (w 0x3c4077834f04c2 0x1cf4031809501e6 0x1f0c22a85fd08e6 0x1c8a0a8c4750006) (w 0x1d6439f86ff158e 0x254079824d02a2 0x11cc39e806308ea 0xc3e184550bfa)) (q (w 0x11541c88778812b 0x173c0a284a881e7 0x8dc11c82c30c2e 0x191c3588595086e) (w 0x59c52f88d90376 0x6340a3825102be 0x2a2c32981e114d2 0x297c0dd88d90a02)))) (q (q (q (w 0x3bc07880f30c7a 0x1cf4031846508ea 0x1f0c22a85fd08e6 0x51604a837d0006) (w 0xafc198832f0389 0x9bc3b241478296 0x62415687b71046 0x160402582f103ce)) (q (w 0x241412d86ff0e6e 0x102c1cc85b3028e 0x38c1b981450806 0x141c31e80bb071e) (w 0x1cf4031809501e6 0x3c422a85fd08e6 0x11d400187c301de 0x10342c983d8828b))) (q (q (w 0x514233865b0806 0x1cf4031809501e6 0x3c422a85fd08e6 0x11d400187c301de) (w 0x19ec3668910828b 0x2364118825d0b5a 0x52e31e8a5f0f9a 0xc641ad81430615)) (q (w 0x98c49f8a69065e 0x191c362864304c2 0x254079837d0e42 0x17f4239873d00c6) (w 0x1f0c07780f108aa 0x50e0a284750006 0x2b1c0bc87990e31 0x29cc39f87590dfe))))))) (q (q (q (q (q (q (w 0x119c2568153029a 0x190c0a2824d0286 0x1cf4031809501e6 0x3c422a85fd08e6) (w 0x11d400187c301de 0x11cc39e806301a2 0x11542fe80030f86 0x13dc1aa82a28007)) (q (w 0x115411683350516 0x3ce41f8002812b 0x1c720a1c4b50005 0x29a20a2c0370036) (w 0xf9c34e84e702d2 0x51451c898d07aa 0x119c239801b006e 0x11542fe87c3014a))) (q (q (w 0x3cc031800308ea 0xbc448a41458286 0x29a40a58a8a82a3 0x13940b48403143a) (w 0x191c351868709d2 0x50c407846706fe 0x2940a2800308ea 0x11cc01b80f300c6)) (q (w 0xe3e184550bfa 0x1ba43a5841f1591 0x18b43f084fd09f2 0x1bfc3b2817b00c7) (w 0x12b425d84710eb2 0x1d2c1cb809481e7 0x1d7c3b283c9012b 0x11e41c787590dfe)))) (q (q (q (w 0xfb425185fd01e6 0x1154235837308d2 0xcd2079c4550ffa 0x239a0a1c375072e) (w 0x34c07941458926 0x912079c4750006 0xbc0f1414b8066 0x55e069873882a7)) (q (w 0x52c23c803502a5 0x3ce0ab80f28297 0x6140a2809500c5 0x241439f86ff0eb2) (w 0x12b41f687650ffa 0x1154234846b0946 0x1b0204ac0d30976 0xdfc14587b50c7a))) (q (q (w 0x11a423582a50a26 0x6440a580d30322 0x17f400180f3012a 0x130204ac45508ea) (w 0x1a0c2da86b309be 0x128c3a983ed11c6 0x98c56d846908d6 0x254001845501a6)) (q (w 0x29642f785cc812b 0x1cc43ac860b0202 0x1d62079c73f0dfe 0x1ff4079873f0c62) (w 0x25604a847508aa 0xdfc1f8828b0c8d 0x11a423586b5054a 0x25bc23c40f38322))))) (q (q (q (q (w 0x3cc1bf828b0812 0x64422a846b054a 0x2540c8814b01a6 0xc23a84550bfa) (w 0x2b607780ac812b 0x175c207852b0d55 0x1ab438183db036a 0x190c399864711f6)) (q (w 0xc6c0a480ad000e 0x128c4ff85fd0942 0x11ac1f682870546 0x1ecc0c5845508d2) (w 0x3ce2cc8a92800f 0x25400180d3000d 0x1c0c88a42800f 0x16645434007812a))) (q (q (w 0x189204ac6070a0a 0x14aa0a2c60b067e 0x11d44d341538376 0x1a5c3354157800e) (w 0xd41e286e10702 0x10242028479005e 0xd423c41678002 0x19ac1cb80510dc2)) (q (w 0x40b386850d2a 0x146082800e8003 0x2244110889d01f6 0x1cc433b85f90526) (w 0x5d639186ff0ebe 0x2b2a0dbc0c10cb5 0x12d423341c587ce 0x7ee2af851483f3)))) (q (q (q (w 0x78a107c0ef11c9 0xa3c323801d002e 0xdac11f8822845b 0x140c17883430f76) (w 0x1d944e7873f0c62 0x103c23c806301c6 0x17f45258409080a 0x18e3ac817b0976)) (q (w 0x12b41f687230dfe 0x1154234846b0946 0x61442b836a8463 0x2543b2423985e2) (w 0x94601986e0848b 0x94423c425b8372 0x199c31d80f10372 0x1a6c0dd839c84a3))) (q (q (w 0x19b4349825b045a 0x96e1eb852f0702 0x16d40f3857b1561 0x2464313425d84c6) (w 0x54c29485910ba6 0x12dc525426f8376 0x6cc04a428b893e 0x97433287650dc2)) (q (w 0xe5c1da83b90c6e 0x94435984c104b6 0x1c8c2fc84550bfa 0x9763af850506e6) (w 0x16444e783b50e95 0x14e429e87650ac2 0x97414781b3012a 0x1d7c2fe86070a0a)))))) (q (q (q (q (q (w 0x96c0b0425d871e 0x6ec1cd887f051e 0x17f4238825d0ec6 0x157c28d425b88aa) (w 0x2b7c0f087650312 0xa3415e82bb127e 0x1d8c35385050bae 0x976391875f0bf2)) (q (w 0x15dc13189dd0a29 0x18b427f83bd0eca 0x6ec13785290dc2 0xe041d9825d0a42) (w 0x199426083d7094a 0x18dc32186b30d32 0x29407882510c8e 0x11542fe825b08f2))) (q (q (w 0x1d7c2fc87590976 0x8c400d83730e46 0x11d4001800702ae 0x974309862084b7) (w 0x190c303862d0b32 0x2943b187650c8e 0x59c23c8153139e 0xf542048405081e)) (q (w 0x17f41b9801b04b6 0x1d6411884bb08aa 0x11d4001800702ae 0x18c1ea828a82cf) (w 0x96e256849f00c7 0x1c8c37f816708ce 0x11d4001800708aa 0x7ee28281fa82cf)))) (q (q (q (w 0x175a12ec28d060d 0x5a4276426f9236 0x5ac22683da8517 0x1f9a15dc01b0c8e) (w 0xdd43a5856110d2 0x14142fc837307ca 0x29c137820e857b 0x6c1168647036a)) (q (w 0x29fc35280010d1e 0x8b625e84bf07b6 0x1d8c17881790579 0x1c8c37f875f0e7e) (w 0x8b40ed8059000e 0x1c00185fd08aa 0x7e40ed815703b6 0xe7423c41f988aa))) (q (q (w 0x9be2048a4a845b 0x208a15ec1db02ad 0xd0c313836b0b4a 0x1d643c582f10c62) (w 0x1c8c37f873f0ec6 0x12ec02c8007057f 0x7e60fc81db0006 0x8e41b782411045)) (q (w 0x8e631882f1030a 0xd9c0c4824d03c1 0x99404b4241855a 0x22c534876502d2) (w 0xf9c1ba83ef10d2 0x119c1ed822b0dc2 0x191c41186570cca 0x90412886370cb6))))) (q (q (q (q (w 0xd0c14788610cde 0x1cfc0dd82f102f2 0x12f40ab87230dfe 0xc2fe8455097e) (w 0x2ec0ed8059000e 0x5fc37b408b83f2 0x8e4313409782f2 0x1d2a11cc8570457)) (q (w 0x4cc24980e310fe 0x1994370804b027a 0xa3c33788610c6e 0x1d643c581bb05e2) (w 0x55c39186ff0e7e 0x115405d81f90116 0x76c02c80070bfa 0x115431c82308117))) (q (q (w 0x76c02c80070006 0xcc433f408b8116 0x30400082ba82af 0x13b4234846707ce) (w 0x17f422a816b096a 0xc25e84bf000e 0x604581db02ce 0x165c3b185af0489)) (q (w 0x1b2c3af81b30376 0x194c116408b8d0a 0x19fa0b3c00501de 0xb040c68ad5045e) (w 0x52c0de8479051a 0x18f407889ff0372 0x29fc342869f02ce 0x59e2fe84bf097a)))) (q (q (q (w 0x6ec12e8333154d 0xafc2fe850111b2 0x1a2c0fcc4bb08aa 0x190434481f8845b) (w 0x6342048ad5045e 0x6f423c828d0582 0x3c44ff81b90296 0x17f4116869f0c7a)) (q (w 0xdf41bf81670182 0x1154234880f08ce 0xc00382bd0002 0x12d40c6c1db00b2) (w 0x7e60db846a837b 0xc24f845500c5 0x12b40de80590dfe 0x1c39181db031a))) (q (q (w 0x15142eb406383b6 0x29c2848a890a02 0x17f438e82bb08f2 0xc644f740a78d0a) (w 0xc0c496418d8d72 0x5ac0c685d70cf2 0x29c002814b0a16 0xdfc1be8a7f0d0a)) (q (w 0x1154234880f08ce 0x402c80070bfa 0x76c00184bd097e 0x59a053c4b500c6) (w 0x203c233837f06fa 0x76c000800308aa 0x292c053c4b5014e 0x422a846706fa)))))))) (q (q (q (q (q (q (q (w 0x52e0ed80030812 0x2b540dc80a31555 0x229454581e5001e 0x12c035807500f6) (w 0x10f43e883cb0c5a 0xe3c204814b093a 0xdfc1b982bd0006 0x203c3a5849308ce)) (q (w 0x16437f800108aa 0x1ee053875903b6 0xd5c31e8261028d 0x1ec23c80ef01e2) (w 0x203c23380bb06fe 0x42fe845508d2 0x76c02c82bd00c6 0x1bfc12d80a70eb2))) (q (q (w 0x1c00184550e46 0x605381db00b2 0x208a001c45511c1 0xdbc003c36b04d2) (w 0x1bfa02cc3430c62 0x2624031c45511c2 0x28e000871280f7 0x1d8a053c62f1369)) (q (w 0x6cc0e4863d10c2 0x54413481ed0182 0x3e407f800f034a 0x1d2c0bc807f149a) (w 0x119c1bf837d14fe 0x115423780bb101e 0x28c03d84dd0bfa 0x1df403180010f1e)))) (q (q (q (w 0x215c318822a80f7 0x18c400340f98e16 0x3e43ac8ac70686 0x1ec4218115012e) (w 0x12ec00084550f1e 0x34c380400780c6 0x27fa07cc00100f7 0x4043988147850e)) (q (w 0x28240bc807f0266 0xdf41ed87230e96 0x115407c880f08ce 0x12f425f800700c6) (w 0xbd438940f98176 0x18c00080f90297 0x21143a540f98efa 0x115403d880f0eb2))) (q (q (w 0x3e404b80070002 0x1e05d8063022a 0x11a203dc0010295 0x18c22a807b000e) (w 0x102420283c0800f 0x1e003873e80f7 0x8e204bc1471411 0xce207cc631030a)) (q (w 0xdbc1b88151864e 0x9c4411898482cf 0x27520b3c16704d2 0x29d20c6c07f0ae2) (w 0x262a0dcc4ed0856 0x69c2b681bd8bf2 0x8b606486fe8457 0x8c606480d30dd9))))) (q (q (q (q (w 0x145a11cc5870671 0x9062b681a30b0e 0x3fc122c073001d 0xd941238a4d03da) (w 0xce4312862b0c62 0xc9c41185e90bde 0x17e44dc87b10566 0x1d7407089f9034e)) (q (w 0x94617a84bb08de 0x17a42f7857b0ae5 0x2214159851d06c6 0x1d7c0d385f91372) (w 0x6e40af84e302ce 0x12f423383730036 0x2ec25d8455097e 0x2ec07c875905ea))) (q (q (w 0x94207cc4bb05ea 0x2ec17a80f9014e 0x3e60698722814f 0x1c03180a3014e) (w 0x68c2c38518800f 0x1c3be40a78ada 0xd2c3fd40078e7e 0x1e842f7862484a3)) (q (w 0x96e30581010696 0x22ba12ec0d30cbd 0xafe30582bd868a 0x1e844de851f02b9) (w 0x182c45881010696 0xdac19b87b08607 0x1ff432f430786e2 0xc2e2ec87ae8613)))) (q (q (q (w 0xcce38a80cf0ddd 0x18f204bc455012d 0x2fc46a811f0062 0x17f419980970dda) (w 0xf9c2718a7f07b6 0xcce00d84bd097e 0xccc0bec17d0dfd 0xcce22a84670efa)) (q (w 0xaea19bc0cf0dfd 0xe3c23c80a501e2 0x18a403f8571079a 0x1154389822b0e62) (w 0x8ae1b980bb0bfa 0x1df439880970e45 0xaee5228722812f 0xf6a1aac2f30e25))) (q (q (w 0xbb425e84bf012e 0x25e00083550e26 0x47c323803308f1 0x11540b880bf132e) (w 0x12fc1ed86ff0bfa 0x1154233801b097a 0xd5c1f3817c86af 0x1df422a846702fb)) (q (w 0x3043234357800e 0xe3c3b487631272 0x1e451a80e308f2 0x6e421786e90e96) (w 0x107c1158765086a 0xdcc05d800109da 0x11542fe84670036 0x12fc1ed816b0efa)))))) (q (q (q (q (q (w 0xd5c0518007097a 0x69c2b781bc80f3 0xdf41ba875f0e96 0xdcc3be80bb00f2) (w 0x1fb4051845508ce 0x1e600382bb06ae 0x119c000835502f9 0x5f6003877d08aa)) (q (w 0x1c0be80970665 0x1c22a8467038a 0xb94292409780f2 0xbb403c417d85ce) (w 0x404b871306ae 0xd7c554867e80f3 0x1d9445e82670662 0xf342eb8571051a))) (q (q (w 0x192c21e850100ca 0x190c373874b14be 0x12c01883b90c6e 0xe3c0768373023e) (w 0x19ea018c5fd105e 0x15fc2da40978aaa 0x10e4146809704be 0x24e435885d70c7a)) (q (w 0x1d8c3b2852d0a02 0x1f41e687690ae2 0x141c4078629087a 0x20bc1c780ed06e6) (w 0x2fc018816d0dd2 0x119c3be801b0eb2 0x25e22a80010bfa 0x211402588030e95)))) (q (q (q (w 0x11e4071817b0266 0x1c4c2fe84550812 0x89c19441b98002 0x2214159851d052a) (w 0x18a40d389ab0bf2 0x1c4c3ac817b108a 0x1c1a7800100c6 0x119c1b980bb00f2)) (q (w 0xf32031c77d08aa 0x1f62b7843d00fa 0x1d8c0dec5631399 0x17e403e874b072a) (w 0x5b43af86e9034e 0x12742528031012e 0x6c1b980071496 0x2fc03c875908ce))) (q (q (w 0x20bc204838f0efa 0x438982f30dfe 0xc622a873100c6 0x14143b1839b02c1) (w 0x69c2fc856f0a36 0xdf41ba875f0e96 0x2fc417803107ae 0x1c4c39882f30dfe)) (q (w 0x119c1b9801b00c6 0x1e400084550efa 0x18e07c84688063 0x1e82018c4550062) (w 0x7342d4407d81c6 0xb64316889307ba 0xd144cc8a830112 0x69401582ad044a))))) (q (q (q (q (w 0x60c07d87bd001e 0x182c422803d0272 0x263c03f84930526 0x1c4c1a783730c52) (w 0x1bfc233817d0002 0x12ec22a85070006 0xc403c8759000e 0x1d7c42189f28007)) (q (w 0x1c4c01884550006 0xe22a80630002 0x1442003c4930319 0xd3452940318a02) (w 0xd1c103403d8c0e 0x1e63138063869a 0x2b6c401826700c1 0x164431340618002))) (q (q (w 0x25e25a80028113 0x1bfc1378455105d 0xc24f84b70e62 0xbcc42240f9812e) (w 0x58638987590e96 0x13e40fb85bb0a31 0x1cfa0c1c62d0ada 0x432f871300b2)) (q (w 0x1c4c17981b8831b 0x60c3b241b98002 0x69c31d864d00c2 0x124c3a5862906f6) (w 0x45400780690f1a 0x1c4c17980ef01e2 0x17f4204847901c6 0x36406b80010976)))) (q (q (q (w 0x6e405d846b06e6 0x1d640bd818d08aa 0x12b439884b71496 0x3e404b8003093e) (w 0x17e40d381bc80c3 0x734450875481f3 0x102420782d90366 0x12dc3058a4b0696)) (q (w 0x5f41498003093e 0x25c000870b00c2 0x63607189fa8307 0x67c0dcc21d0559) (w 0x2a416c8125068a 0x2a20dec60b0526 0x1cc0dc41c58396 0x4140e241b9833e))) (q (q (w 0x1f603e811a843b 0x1f2112c29302be 0x89402c873f02c6 0x5f414986ff0192) (w 0x164446240598146 0x182c07182d51446 0x124c09c407d8366 0x1f4c3a5422580fe)) (q (w 0x7343b1807d044a 0x1ef422a81bd0366 0xae40ba818502fa 0x714007407d822a) (w 0x1f406b80d90246 0x60c02c80a30526 0x6e4007407d80c2 0x2a416c80fb068a))))))) (q (q (q (q (q (w 0x1d8a054c60b0526 0x6e60d981cd0fa6 0x5d445881610152 0x5f408a82b90002) (w 0x36410e800e8153 0x16403e80a901ae 0x18414981830146 0x286202cc723012e)) (q (w 0x9d41034061839a 0x3b4397407d84d6 0x1d62054c5fd022e 0x1843134097812e) (w 0xd2c3188a570f76 0x1e2418287310e7e 0x45e12a88b880c3 0x55410a86c9010a))) (q (q (w 0x18f432a8661027e 0x58c23d82a7003a 0x3ac0738061063e 0x292c204847901c6) (w 0x115423786ff08d6 0x127c25684bb0bfa 0x34c292809709ba 0x21600184b700b2)) (q (w 0xdbc19582711015 0x18c419f8307028a 0x1e8405d89e4827f 0x25a0aac1010606) (w 0x1cfa0c1c08502f6 0x1e8c3898731027e 0x25c14e84bb0002 0x25e0c18059010a)))) (q (q (q (w 0x28c39882ed02a9 0x2140c18097063e 0x66a042c0590976 0x1adc33285d70a16) (w 0xc8c05686470c6e 0x11ac00e831b0292 0xa1c06987b30546 0x115402c8085028e)) (q (w 0xc24f80010bfa 0x17e40d388188007 0xdc560896e80b3 0x119c23984e90036) (w 0x11543e1877d014a 0x21600184b50bfa 0x27c204bc0d50e39 0x2b0c37f40a5850a))) (q (q (w 0x2160018085015b 0x2ec274815f0929 0x4fe26e846f0efa 0x137450781690dbd) (w 0x11bc274830902f2 0x115423480bb0e0a 0x43e180e3096a 0x4fa0a4c003010a)) (q (w 0x175a09fc7c301c6 0x556323850b0602 0x43be825d027d 0x12d40a48003010a) (w 0xa8c3638154810b 0x21209fc46b054a 0x1e82042c00312e2 0x1f0c07187310526))))) (q (q (q (q (w 0x1cc20a4c7230006 0x2b40a4872302fa 0x158c28d40ad8006 0x55631687648293) (w 0xe5444281490ec5 0x18a43a585f9034e 0xbcc112814986e6 0x119c23980bb0e26)) (q (w 0x1d643e180e308d2 0x2b400085fd08aa 0x5f63918003010a 0x3a028c0510e61) (w 0x6e43a541838396 0x45439881750cfa 0x1f0c07180a3044a 0x1efc00180850eb2))) (q (q (w 0x19f20bac001015a 0x11ca0c1c7310306 0x3640c141b9871e 0x1f0c071817501ae) (w 0x28e00180ad0146 0x5842358391036d 0xbcc22a82250292 0x5ec00080e30e26)) (q (w 0xcd4395878c8293 0x3c1f684b100d2 0x2ec06b80d908d6 0x1c4c17984550292) (w 0x3c4239800101c6 0x1d6405187c301de 0x21405685fd08aa 0x7e2051c17d0006)))) (q (q (q (w 0x12c422a83910286 0x28e0518722815b 0xa9409f801d0e65 0x1d620a1c46b08d2) (w 0x6541504085810a 0x13440304149863a 0x11a425680e308de 0x34c00187c308aa)) (q (w 0x18605180850a4a 0x8c40a180ad08d1 0x51c3e180ef08e6 0x17f422a8061050e) (w 0x186051829d0006 0x11cc01b80cf012d 0xc3e184550bfa 0x45c03240978146))) (q (q (w 0x190c0c9864d0cfe 0x48400e86e70c76 0x2b40b18289054e 0x1bfc07389b1063e) (w 0x25c234846b07da 0x17f423980370002 0x28c03087c308aa 0x26cc03040658006)) (w 0x30c0650146 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034601),(1,6980100183),(3,8892344063958235553945),(18,9002857885867424759941),(20,108312969494662),(24,468430992873914404),(30,137454457438383),(32,69521425837986203972141206),(33,1035941177416278159),(40,689133765914558518),(44,1031427681043259561),(48,10201399383),(49,1564844),(60,140753462083756),(61,468426593351049284),(62,132503634845865),(66,15033237591),(68,140752388079727),(69,2109618213991413571848999985815591),(74,132506655170726),(81,6980034612),(82,100616455241779),(83,1085493417432424617),(84,391843406835556372),(92,7748447747163028619411),(94,27203708975691972105781252),(98,222652782518278),(110,12080840853),(112,1031423831812808851),(121,1153058959735447742),(122,2393537277658033766501095275806724),(123,3173083187703512612868),(124,1040457421158785193),(135,118761685852295),(140,6510272532),(159,2393574425229383567627791336882182),(162,1153058958460068023),(163,391858251249393671),(164,454899300049502253),(165,106115288473640),(168,106115691421877),(169,35667370430758767548620841),(170,17248821360),(171,14905261980171605827628),(179,9445602261634590777504),(198,10134151238),(220,896281203341713490),(224,4353895502396998729735),(253,9003096605238333579460),(254,869295344537772182),(255,288265014862004268),(263,531472588946726931),(272,9002839869819446468756),(276,16108069005),(278,1245205),(280,12080840725),(284,1085497817693692095),(286,105015844151461),(288,9003096601389706879145),(290,761192459464155270),(296,828762948294221974),(301,1153043562747060377),(310,77378373754333815486283921),(325,53332488618001),(327,531472588476825619),(328,99516943614006),(335,31435797966654550328188981),(342,846777897163456660),(347,9076653868811761819798),(350,9445840983753674383532),(351,1153054010657661100),(352,34088551759894),(356,328780366661976069),(363,855785096552431766),(367,64877494984726),(383,3800484172986658922532),(389,1112492474403037332),(392,74357940935336641697374386),(405,12685050031),(411,10200981525),(412,12953575596),(418,12819292332),(443,4169432590550513066057),(454,70126110225834137407889544),(464,74357719601440902302261449),(469,8191327264457945718919),(481,328801260268757000),(493,224306412503116),(500,53332622811168),(501,57181383303245),(511,8744770122914773704864),(512,1040449724912705683),(515,4353900032388126875727),(533,62128917159968),(541,1026874047126118425),(542,123709689569481),(543,9445818460806728720560),(573,32989308690457),(577,999917878962077846),(580,8523301086745796616327),(586,554661821920362761248994148500),(592,30240126869509),(593,6376087572),(595,7932955736791659724950),(609,427891448395448396),(624,15052980062794375872544),(646,722988418740655753939327975428),(652,1062977070777794724),(662,1012670619247540833861540921348),(669,1071984270166769830),(678,1080989266169634856),(698,1049465172316979241),(702,999919528229519510),(734,8892402629997261234384),(735,9445818463007362384041),(741,138004615659709),(755,7933050317332106633369),(782,74357940935341591244529842),(787,140753462083774),(788,15302459461),(795,213856219611140),(796,6510231572),(797,216055242866692),(798,218254266122244),(799,9445602263833815408807),(801,222652312633348),(802,74357498236005667501957255),(803,224851335888900),(804,9076897086833690296498),(807,53331683287072),(808,106115691372716),(814,64987179224159199817810068),(820,3252517),(825,3252519),(827,101716972716056),(829,217707194990636),(831,222105241501740),(832,33853944681723146380099628),(834,222657145061452),(838,1126030763626258622),(840,4665489063924366747346849066451097),(842,30226466255621554296102916),(848,3318087),(853,222108194734179),(855,9445818460806795624557),(859,224308627193914),(861,3837377668281373466665),(862,125357748199465),(863,4132561614353581309989),(865,13466573575556983988228),(867,454892702778163205),(868,18135842856281024290144260),(871,8892362091551219982469),(872,8560329705973257527462),(873,8560329705973257527465),(874,72846230105359462423666836),(875,77380144857964065217847501),(876,15101321420),(877,73751559383987382033727636),(881,900803498021822473),(882,35735805788168),(888,35737148137504),(921,30226171080663987229081604),(947,1080990366620786742),(949,32989040255001),(950,972895731106570438),(951,35667149065308140458000406),(952,29139205824534),(953,8560329680133324923046),(954,391843406298685460),(955,140753462083795),(957,531458844581601302),(959,999917878962176150),(960,118761685926041),(961,10268893316),(962,8449622213886123122823),(963,1035932930072174726),(965,10805313600),(966,8302007711854148894856),(968,7969862735735947444360),(969,4353927054535982620742),(970,135255903944891),(971,8302034753247350628512),(973,508967237945262128),(974,101167352037526),(975,468429892758347812),(976,101167352135830),(977,833250047998476328),(978,1085491220020134095),(980,9445746396616225120464),(981,1013428127148458119),(982,837769048171552933),(984,106115355779241),(985,30240126828564),(987,1153027619828400281),(988,855785096552530070),(992,8560262140434176327816),(993,6308945942),(994,5839028244),(995,571989054014914226403918659716),(996,7010591510958125162646),(997,1013428677844189334),(999,454903698565799961),(1002,72846340749789059542712456),(1003,633898146676301985933656662152),(1004,72845197092194933510815880),(1005,64987179116064012466552977),(1006,1108016365116743870),(1007,45633759518740),(1010,35667370430758767011749926),(1011,73753330478608783041462468),(1012,72544293978515964895240328),(1013,32989040255012),(1014,12282405017),(1015,436899746759057425),(1016,531458844581601318),(1017,486445941139406916),(1018,75566866777478066511241399),(1019,73753182904656193364131922),(1020,3837377660034230853670),(1022,6510231605),(1023,454903698095939604),(1024,855784546461073558),(1026,508960090381426720),(1027,633898146676441616215547707565),(1028,9445818464106941382829),(1029,16845750444),(1030,508960090515251217),(1031,55531511889993),(1032,50581091942420),(1033,72846340961488480209600684),(1034,184665178586136593),(1035,83015275585556),(1037,1040433780048076967),(1038,4169401049959085973512),(1039,30240126828569),(1040,391843405828882440),(1041,106115557138606),(1042,508962288599375942),(1043,29140413874201),(1044,756683907134595081),(1045,53331817504836),(1046,6510329888),(1048,135255903920318),(1049,14832672850),(1050,247715573369208839),(1051,137454927200439),(1052,238708374114467845),(1053,972895731106103391),(1054,113260906021007),(1056,4026966066),(1058,68009493773195773224362132),(1059,292766963879641105),(1060,32989040254996),(1061,9445818464106941358256),(1062,4169292949822187552793),(1063,3837251556495415623705),(1064,9445602263833815285905),(1065,8523409192380991725769),(1066,972895730301067411),(1068,1126023616330735799),(1069,1153058960070942910),(1070,9076694401758298259591),(1071,77379554490088415020318924),(1073,8781695141208258961583),(1074,8449437547607555735699),(1075,7969822193993922060423),(1076,1085473625417883808),(1077,9076838540034976899143),(1078,7969822190145161576581),(1079,4169432575156343152648),(1080,869295895434641574),(1081,846777897163235461),(1082,9076811512942943682758),(1083,75566940564452161588019367),(1084,106115154485398),(1085,126457259827241),(1086,105014636109975),(1088,4990067045656851374555240179499174),(1089,1044962122311188646),(1091,77380144857962415681773744),(1092,3837283095438514528273),(1093,508966136420106257),(1094,131956697014313),(1095,8523224525002509566087),(1096,8449437547608159715461),(1097,9076874545743393079471),(1098,9076626847213997645974),(1099,824258249155092630),(1100,8523251547150365401238),(1101,1013428677844287638),(1103,56631627399206),(1105,1108018015457779889),(1107,10201768071),(1108,1153045214094958776),(1109,9076870068535266418886),(1111,9445840983753674440876),(1113,9261364533069014925476),(1114,1153056759436656812),(1115,828762948696899734),(1119,131956697792617),(1120,16107995241),(1121,131956831232101),(1122,60480052568102),(1123,15302459497),(1124,77380144826437215941165225),(1125,454896551270432809),(1126,373841655125557252),(1127,4169432588350818648072),(1128,6509764616),(1129,15301681193),(1131,22542136057861),(1134,1085491218207965360),(1135,508942496047636512),(1136,6174687257),(1137,4021840617514677665836),(1140,132506655170758),(1141,118210453495989),(1142,6510305348),(1143,869295345343078550),(1144,9002880406064719110308),(1146,3837386691973973729321),(1147,126457260343401),(1148,1130529414377226373),(1151,6510215200),(1152,328785314934104086),(1154,17247895616),(1155,9002880406064719110292),(1156,1085489568940482741),(1157,118209782145156),(1158,4353900032388126400519),(1159,16175194214),(1161,3726656676937343221764),(1164,860252403705200678),(1166,9445818460808339390640),(1167,486445941273698372),(1169,9076766462650871070886),(1170,3837377684776262672452),(1171,1153054011261960382),(1172,1085494518957662409),(1173,56631627014151),(1175,3837283095438648746009),(1176,328785314934104084),(1177,247720521641435143),(1179,9224412491528900444350),(1181,8892371076208741654664),(1182,74357129229057801099329671),(1183,1819489987478298665),(1184,6174761028),(1185,1108018014384038060),(1186,53332488609824),(1187,9445840983753674317996),(1188,118209849516210),(1189,9261364504478491115668),(1190,9076798001593969074199),(1191,70125667467949770584162437),(1192,8523395679932774949014),(1193,70126220951332925597876358),(1194,8560262142083443769477),(1195,77380476935390587122335950),(1196,118211661054084),(1197,3837359659931050475552),(1198,427891448395472972),(1199,4706088535477877643381044008779910),(1200,463906499438460975),(1201,2089231806845254059076751080964100),(1202,120411020517574),(1203,531458844850053158),(1204,55531511422981),(1205,1076486768202145926),(1206,119861130453143),(1208,6510329921),(1209,905307647540011140),(1211,132506654875825),(1212,468429891483254792),(1213,123710025089228),(1214,77380144830940816776732848),(1215,74357129233564152391721113),(1216,508960090381090833),(1217,14966071328),(1220,12147957814),(1222,30225949719762040749342724),(1224,73753367372096930460377261),(1226,609136019573626447386241253544),(1227,1842020078028251140),(1229,77380144848956865694474416),(1231,77380144799411771564171424),(1232,436884899660742676),(1233,6510116889),(1234,77380144799411771899830473),(1235,3624304664),(1236,1044962122311262409),(1238,1153058959735447774),(1239,1153054010859184318),(1240,4362510386),(1241,4362526773),(1243,4169432579004164341805),(1246,6789163011584847675537),(1247,9076798003793396162695),(1248,328780366661992465),(1249,4501537032622733451317),(1250,1130525566757953671),(1251,35738289143833),(1253,184665178586120209),(1255,4169459613797343305769),(1256,53330676531260),(1257,9076798003793396162710),(1259,70126220762173494038659208),(1260,65289410679057909309161607),(1263,7932955736241568268438),(1264,8523224525002509721750),(1265,1013428677843796115),(1267,8449437548707872800916),(1268,126459138875433),(1269,64987179224159200287596694),(1272,100617260679318),(1274,69823768117495883099472025),(1276,1031430430090764457),(1277,5839044630),(1278,8523251547150365376678),(1280,1071984270166999238),(1282,1040457421293019305),(1283,123709488111800),(1284,224853684822022),(1285,131956831232073),(1286,855784545857093785),(1288,28110071226967416541208582),(1289,8302034750497363517593),(1290,73752924623204367514050724),(1291,454893802491289620),(1292,131957436235919),(1293,224306882388046),(1296,35735805804564),(1299,1085494519158989001),(1300,74357940935336640959070380),(1301,9002961468658854166676),(1302,130305551278212),(1303,9261373532570748764310),(1304,74357719556396108056346774),(1305,9261373532570816012438),(1307,13745237663752),(1309,70124486732196270763475077),(1310,9076653871010986516646),(1311,436884902009765913),(1312,34088551882790),(1313,3691421732),(1314,6510092341),(1315,70124486763719268796407943),(1320,65289927187903518518485139),(1322,1013428127752831126),(1326,999917878961578119),(1327,30830486416546749686530052),(1328,454907547729051716),(1329,70124486763723117422649479),(1330,101716167409688),(1331,109960827248721),(1333,21762140573662811898560516),(1334,161079661477892),(1335,30224768984008543076139012),(1336,4169459613798484222000),(1337,14905261978522136944672),(1339,35667370430758766541848598),(1340,454892702778335252),(1341,67103352950413652806238343),(1342,65289410719601851297374341),(1343,1783478785128718412),(1344,8449433044008532385925),(1345,9224480053219892322476),(1346,27203708962205362278154244),(1349,3837386668332997222408),(1350,463904850171043881),(1351,7969822190145161552008),(1352,29138736037896),(1354,71335183677961894034317337),(1355,67102983902946036691419280),(1356,4353854987594686193683),(1357,53330676531248),(1358,28715308994614063085436932),(1360,14831730756),(1361,55528894382085),(1362,53330676514864),(1366,436884902143983641),(1367,3837251556495415607321),(1369,17531453733450004876681220),(1370,14905203422929881440260),(1374,3837283095438514528281),(1375,143617668984422448746939432964),(1378,132506252443793),(1382,8855509135252101005502),(1383,19607857405813525162685476700172730374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2074425,get4 s2074425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2074425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a032c29b13c1 0x9c41b7409781a6 0x1cfa056c631067e 0x2b439f4117830a) (w 0x1cc43e180e304a2 0x43d18713022e 0x84c09f8a6e815b 0xa8c234846b003a)) (q (w 0x51c3e180ef0f66 0x115404b80ad050e 0x28c00180010bfa 0x2842000c061010a) (w 0x11a401b8115063e 0x17f4239845508d6 0x25c03080030f86 0x6051800108aa))) (q (q (w 0xe198825706b9 0x15a44f085f30da5 0x21611981c280c3 0x27f204bc28f041e) (w 0x1ec40fb40a3839a 0x2b60d389f90ade 0x7ca08bc37b1509 0x18209fc1cf0ac6)) (q (w 0x84c0cd40618f8e 0xae114802a8287 0x110c0b0c3850795 0x5f62ce853682eb) (w 0x60e2b483a70719 0x64e03480ff0f19 0x6de0398069001d 0x28b20dec03914bd)))) (q (q (q (w 0x70e28d8517004e 0xac415682950f59 0x6fe0df8526838b 0x11aa0fcc865001d) (w 0x251c45a4215802e 0x16141c18518843b 0x8ae027811c844b 0x14ea0dcc1b9079d)) (q (w 0x286431542338b22 0xe1c28c425582ba 0xac12bc56f0352 0x146a015c1a9070e) (w 0x6f212ec5d90bca 0x11e416f82c70812 0x217400741bd88aa 0x7cc11d81d884d7))) (q (q (w 0x142c235426f83ee 0xa560b78980851b 0xb72150c4450b8d 0x19cc53f42a381f6) (w 0x8ce1c782328567 0xa94399801d08d5 0xb562b489d68577 0xa9a0abc32f02ad)) (q (w 0x10c44444301802a 0x5be0b789ca8607 0x1dd2182c24705ad 0x6bc28d430782be) (w 0x22342a64309870e 0xca63d881f48647 0x1d82199c5a50a6d 0x210219ac70f0ab2))))) (q (q (q (q (w 0x50c3b54347850e 0x151c3ad4143903e 0x206c199434d8eba 0x60a199c607040e) (w 0x166c1d0418380da 0x8ce0d9823286ab 0x28404e823f0505 0x8fe2d28862813b)) (q (w 0xc4c05b84ab08c5 0x214a05bc2990fea 0x134c2be4283891a 0xd5e1498a808627) (w 0x291a112c56b0449 0x153c1bb436385da 0xa3e302828e86d7 0x83a1b8c2ed14c5))) (q (q (w 0x17e4184420f8c0a 0xd562b283548613 0x2a2a108c2110d01 0x182c54143778a96) (w 0x54e301815286ff 0x59a056c2ef0159 0x1dc015416785de 0xe0626689f48057)) (q (w 0xbfa002c005012d 0x180429640978322 0xe06247838085ff 0x6f2002c6050009) (w 0xde423541bd8c0a 0x5b402d8120870b 0x178c2f782e0871b 0x63e0c782a48723)))) (q (q (q (w 0x1bea152c2430129 0x1af438343958192 0x151c2a58710872f 0xe5c2a8870c8733) (w 0x17cc16d43978d7a 0x201c199439b8bca 0xbb412843a180fa 0xee603f87d4876b)) (q (w 0xf262a885410e8d 0xf243a285490eb5 0xd36461834c8793 0x27f42f982990665) (w 0xb82199c1cd068a 0x151c3a343cd868a 0x74410343d58e92 0x574209809e87af))) (q (q (w 0x84428740918122 0xc64190867e87b3 0xa9c105835e87db 0xcc52f420b863a) (w 0xfbe0b689c08067 0x11dc23c84bf0065 0xfc622d8a988067 0x19617680fb00c9)) (q (w 0x102e1f9841507c5 0x232a209c1cd1419 0x6ec1634431850e 0x1fc3ec4437850e) (w 0x67c157443985ea 0x131c4d6444d85de 0xf5650583d488b7 0x193a232c3ed14e5)))))) (q (q (q (q (q (w 0x93c1ae44718852 0xdb2232c4650662 0x27f223ac34302f2 0x97c0ab447783a6) (w 0x4ca12fc35f06b6 0x14142bb449f80ce 0x15ec0c4851d0a32 0x22242da81e706e6)) (q (w 0x12961d9826500ba 0x5360a7814d1091 0x104a12fc3ed04bd 0xc7c1ad43ed8696) (w 0x12a635086748827 0x12ae1fb83f30a29 0x12c637d85470df9 0x12de38f85490e31))) (q (q (w 0x190a180c3010241 0x19fc164c0c50592 0xcce17683328983 0x14cc266c4170b51) (w 0x17b41c8848b048e 0x137e30586250c4e 0x138e265848d0901 0x13de30888590bda)) (q (w 0x120227ec59b1155 0x114c24544ff8bbe 0x142624d84828a07 0x2afa285c7df08d1) (w 0x156c53841b5836a 0x144608482e08a1f 0x14dc29a804903a9 0x47c4a683c48a27)))) (q (q (q (w 0x149617487c88a3f 0xb82293c0e30239 0x131c0a2452b8092 0x14b61bc891e828b) (w 0x14be1c785911101 0xf5e28283d70a79 0x151641486e30e0d 0x183424085f10a79)) (q (w 0x13fe2ec84fe8a9b 0x21d2271c60909c5 0x28022a7c48d0c1a 0x244a2aac5a30752) (w 0x25a408d8121005e 0x129e19e84a68ae7 0x12647480490129 0x15de2f485f50901))) (q (q (w 0x9122bec4330949 0xbb40e681f306c6 0x123c27d41f380ca 0x101c1c983c0848b) (w 0x30c06a80f48727 0x107451840f5850e 0x101e0ae86090832 0x101a20ec45908d1)) (q (w 0xec4245440789b2 0x189c2f6859f09b3 0x9122bfc6090c4a 0x153a122c6310996) (w 0x4444f8454f8746 0x164e26d848a8b03 0x1e5a2cac05f1521 0xe845004597830a))))) (q (q (q (q (w 0x159c2f586190c36 0xe8631689ad0b32 0xaa42cec5cb0a39 0x35c06c800e8b5b) (w 0x1bc033800e8b5f 0x16d60b9884680cf 0x1600282b307e1 0x71615887730389)) (q (w 0x120a159c3a909f9 0x19721f8c4170836 0xfcc2e1441b85e6 0x13f6027883487e7) (w 0x73419482990145 0x157455740a385d2 0x131626289d28b77 0x172e177827f03dd))) (q (q (w 0x95c1e984430fd1 0x18b448e4257870e 0xa862c482a0870f 0xf4e08380fd001d) (w 0x273a221c05f11a1 0x111c1f145cd885e 0x1fda2ebc4410b9f 0x178e24585df0be2)) (q (w 0xc4a25cc3f50971 0x11144be4601871e 0xace30682b2888b 0xec20fdc58503f5) (w 0x122a302c965137e 0x25fa309c1110c22 0x185e24886158c22 0x1db2320c62f1359)))) (q (q (q (w 0x104620a84110eee 0x122a0e0c90d0381 0x25ca169c5f505a6 0x64235464b80ea) (w 0x20aa00cc19d06f6 0x157c159437b86ea 0x193631785c68567 0xb72327c6091285)) (q (w 0x194e308829b021a 0x249a32ac61912ad 0x6ac4f346578c5e 0x1966173889701ae) (w 0x125617a81790929 0x1714310861b00f9 0x186e08187908b8b 0x20e406580150f65))) (q (q (w 0x15162a2811c8cb7 0x197630783a70c89 0xb8232fc345016d 0x183c0e888630492) (w 0xb84186865e8493 0x17e414985050c1e 0x2d422f85ed0406 0xc3416582b08cbf)) (q (w 0xd541f142cb8526 0x145c1fe838b0b1a 0x2dc44c82a90a36 0x2c2fc85050c1e) (w 0x2d422f85ed0406 0xb2c32f400b88c2 0x28a42fc80b10016 0x17e430785050526))))))) (q (q (q (q (q (q (w 0xf8a005c203040a 0x17dc4d480b58c32 0x89c15a80b10386 0x6ac28d851707fa) (w 0x141430781d1040e 0x2de00585f90526 0x2c4170861f0bed 0x14dc2fc8293015e)) (q (w 0x2c63078505016e 0x6ac28b82270569 0x8fc10340b78bf2 0x141400580b1016e) (w 0x118c188400b8526 0x161c1f082b5040e 0xc2428b83af0386 0x2c62fc8009035e))) (q (q (w 0x70c1c480b70b19 0xc24058851b0a2e 0x218c0e9800f035e 0x141430785370a6a) (w 0x2c600585f90526 0x6bc014865d0715 0xf7c2c687e70a2e 0x183c40585f708c6)) (q (w 0x2c2fc82930a0a 0x3a101c0b10b32 0x146c01381c30cba 0xa4c28281ab016e) (w 0x80c102c00b0bf2 0x3c18483ae8407 0x169c12486d1008e 0xa4c282820303a2)))) (q (q (q (w 0x2642058c0b10016 0x17c1e142038bf2 0x183c1d68644844f 0xf8c2cd858c847f) (w 0x3c01483890a2e 0x3a014c5f90a0a 0x1874014851b035e 0x14d40e88205040e)) (q (w 0x17e4149860f0a72 0x1414058823f0016 0x7440be858c8053 0xe241f1861d040e) (w 0x3c0d7851b0a2e 0x17e4149860f040a 0xea4282823f0016 0x2d2005c0b10052))) (q (q (w 0x3c22f85f70752 0x183c2828293075a 0x162c1a240298bf2 0xa61ef80288163) (w 0xd2440581ab0a39 0xdcc01483e30162 0x277c2fb86fd044e 0x194c086845f05ce)) (q (w 0xa4c282860f001e 0xeb4298838f0bf2 0x1d242b187110752 0xa600585610abe) (w 0x162c2fb845d07c5 0x248c1a4834511f2 0x183c11383730a3a 0xe3c2fc82930a0a))))) (q (q (q (q (w 0x1d240d783a90a62 0x1c441ab86fd0ac2 0xa400585630abe 0x1bac2be86dc8053) (w 0x5f608d86fe816b 0x1bca102c0bb02be 0x81404e8545016a 0xfdc15a80bb003e)) (q (w 0x14742d682290b16 0x3c2fb81af0712 0xb8c071810d08fa 0x141430782d905c2) (w 0x158429f85f90526 0x2c298855f0ac6 0x2c4014c029075a 0x6bc1c4851c813b))) (q (q (w 0xb344f840b18bf2 0x2c400786530526 0x2c2988505013a 0x1922014c029075a) (w 0x183c01483e308ba 0xea42fc82930a0a 0xb9c329800e8053 0x14c41d6802906ae)) (q (w 0xcf44fe40298016 0x9aa04ec29305c6 0xa4c1ab82e70546 0xa4c1108344816b) (w 0x94013859c840b 0x2bc04e800f035e 0xf844b685f7040a 0x27f442e82dd075e)))) (q (q (q (w 0x15842fc82930a0a 0xa4307800b0a62 0x27602f86e4804f 0x1c2437a87350e82) (w 0x32437a42058002 0x14fc102c001040a 0x14c405a85630ac2 0xb8c014860f0016)) (q (w 0x224c1eb4027804e 0x88419288230053 0xa4c30782e3120e 0x285205ac0270bf2) (w 0x23c2114c5f90356 0x17e432888230356 0x416082888e847f 0xb8c23b8893047d))) (q (q (w 0x183c0e9853d0526 0x8fa0e9c0270a0a 0xb8c3078899112a 0x208c1938028847f) (w 0x2bc0078025064a 0xb8c05a81d3047e 0x9c2fc82930c1e 0x2c2af8764804b)) (q (w 0x215452a849a8053 0x42c000875108be 0x2d407d8658816b 0x9c00585610a7e) (w 0xb9c082800e804f 0x81205ac29306ae 0x14fc01285610222 0x9c05a800b0ac6)))))) (q (q (q (q (q (w 0x6cc42686fe820b 0xc541ac832d13be 0x98c2fc8293056a 0x7840d983cc8217) (w 0xa4c30781890356 0x8120d5c00b0a7e 0x2d408281ab0216 0x942b0853f004e)) (q (w 0xa4131800b0ac6 0x9e00585610e96 0x2c082c5630e25 0x6cc1484027804e) (w 0x1bfc13182b9109a 0x35c05a410b8e96 0x15840858712816b 0x2d400585630052))) (q (q (w 0x4443844029804e 0x4443a0410b8002 0x1bfc071811d00be 0xa408580bb0002) (w 0x158429f8027016a 0x1cfa005c00b0ac6 0x1d62005c00b004a 0x1d94389874b0b9a)) (q (w 0xde43f940258e7e 0xa614c823c804f 0x2d61ce84a90109 0x1b52085c0c7146d) (w 0x14142fc81a70386 0x127a08ec56705e6 0x21416341ab81fe 0x11641c24085858a)))) (q (q (q (w 0x19943358637018a 0xcd2027c04f00ae 0xcec29241d38732 0x8f6193844c840b) (w 0x51211fc1850489 0x44425341458c32 0x9263088510848b 0x1042135c56b0889)) (q (w 0x15444bc42a389ae 0xe601c80b48553 0x29da05ac54b02a5 0x180c0e042cb8c06) (w 0x95e03b82568383 0x1292166c1db0af9 0x15243b142e78ab6 0x15043af430d8e96))) (q (q (w 0x221c37943118ec6 0x1bec25885490c66 0xc9c411881b048e 0xe1a19ac9f90f62) (w 0x1524396433b8896 0x95c46043578e4e 0xbd4547813d01be 0x124c000853f00fe)) (q (w 0x15643b240df830a 0x406f813d8e26 0x14fc006895281bf 0x63409b42578a0a) (w 0xe3c1d3800f01ae 0x63600081d30926 0xc8c0e9800b04ad 0x219c44142578002))))) (q (q (q (q (w 0x14140c68257001e 0x429f832303a6 0x60c007418d8926 0x21140568a8f069a) (w 0xbc453e818d00fe 0x4249818501be 0x14e206dc0db01bf 0x36c0e2830b0bba)) (q (w 0x73c2448329064a 0x1b4056834d074e 0xbbc000853f001e 0x40fc88c080db) (w 0x36e036800d05de 0x1d8a0c1c8c10001 0x20843b3418d8a8e 0x7bc10283350392))) (q (q (w 0xabc3d882070096 0x69c4fc80ad047a 0x2ec05781830bf2 0x14fc036829701b6) (w 0x1b617780df0002 0x1b403b80ad0305 0x1b406f80dc80db 0x1bfc0548730815f)) (q (w 0x8c40ed80df0153 0x1d92036c06d01be 0x37600080db831a 0x197400780b310e1) (w 0xba42828061039a 0x4036853f01ba 0x1942030c0011182 0xd3416a80a30342)))) (q (q (q (w 0xba403080770056 0x2bc000853f00da 0x2030c001027a 0x4fc007406d827a) (w 0xbcc0d380e10612 0x1fc000853f0e46 0x28e06e850500da 0xa9c398818903e5)) (q (w 0x1cfc18f80d31092 0x184000853f0146 0x446080dd00da 0x2dc14281bc80c3) (w 0x3b405d80cd017e 0xe0c39880a90b1a 0x69c07c800b0a2e 0x76c1d9853f0bf2))) (q (q (w 0x14143b285470dfe 0x28e00088c101b6 0x3ac07380a50575 0x7341c7847901c6) (w 0x1c8c11880a9140a 0x230406d85070146 0xecc22a80010dfe 0x1b403081db0bfa)) (q (w 0x27e440d85ca80c3 0x1b62828203034e 0x8941d089a912f5 0x429f80610a0a) (w 0xe1c0f480948147 0x184225853f0146 0xe0c0fd40a38002 0x14fc4d483e2814b)))))))) (q (q (q (q (q (q (q (w 0x144a057c5050002 0x16642e085370476 0x2bc2c280a50bb2 0x18422580010a7e) (w 0x16f2051c0a30a0a 0xd541f185850b32 0x429f80a30c1e 0x28e28280610896)) (q (w 0x2be316861908b5 0x1d8a051c0610146 0x20cc27940b38a96 0x112c22a8493000e) (w 0x12b418384f881bb 0x37437f822d08d2 0x11543b1854b0e26 0x18b4051844b0002))) (q (q (w 0x37e39884c700c2 0xd740af8aa109f1 0x1cec2a5870481db 0x86c28c837301da) (w 0x161c4cd824d04ea 0x131c312832d068a 0x18b430581450c32 0x429f845501be)) (q (w 0x37e05180610896 0xf8c1c180a70579 0x3b630585c50b3e 0x7ac0f483451479) (w 0x89413580a700fa 0x3b426783e30706 0x14fc225862d0c16 0x152c38980df00c2)))) (q (q (q (w 0x37e00080a30ec6 0x1c06e83830db1 0x8b405440078c5a 0x152c38980df000e) (w 0x28c03080010ec6 0x1c1888000800f 0x1d7c2a98712800f 0x202c11d85368147)) (q (w 0x26b2054c6070bd6 0x18b41c380a909a2 0x112c000853f0b32 0x202206ec00700c2) (w 0x1c06e85990c5a 0x429f80610896 0x2bc2eb8808800f 0x186316853f0b32))) (q (q (w 0x7643c382d10c49 0x186426381f103ee 0xe2c00483e30046 0x68c2e38441088e) (w 0xf2413a8587014e 0x14fc100806111ee 0x134415f40618c5a 0x400380610c5a)) (q (w 0xe5c152880a814f 0x16641d089ad0c4e 0x18b403c40dd8c5a 0x4003806109a2) (w 0x1c030806280f3 0x290c25b40638002 0x23dc06fc189034e 0x37405383570792))))) (q (q (q (q (w 0x400384d100c2 0x16dc004895e81db 0x97428b838b0046 0x22bc2ec85e501da) (w 0x29c316853f00c6 0x134406e83c911ee 0x1684003800100c2 0x5ec24c400980f2)) (q (w 0x111c23784f909e6 0x1c26880090c5a 0xfec06f851880c7 0xd5c004858500c6) (w 0x134406e88f70792 0x429f8061014e 0x155c3a54009800e 0x1c00480618eca))) (q (q (w 0x157438940078002 0x1b408e40098e96 0x3408684d880c7 0x904103400d8c22) (w 0xb6c14c839b0f92 0x186405283e280db 0x43a840798bb6 0x29e0678384814b)) (q (w 0x1dba06ec5a51015 0x37e2fd854b0376 0x3b60d780a30149 0x40c07cc49112a1) (w 0x1d8c000875109b6 0x1743a581e10376 0x40c076411d83ce 0x3b606c81770266)))) (q (q (q (w 0x3b437482610239 0x6bc05181890e26 0x40c05240ed8e46 0x16d437481770266) (w 0x1c4c07682ad062a 0x16d2076c0d9053a 0x1bc43986e9062a 0x28ea037c71301da)) (q (w 0x29fc0dc40ed80ee 0x5c259863d0e96 0x39c075804b077e 0xdcc08d812108d2) (w 0x125c29f84550f8a 0x17f4000846f022a 0x2f2073c0070eb2 0x13a401b8403095e))) (q (q (w 0x11cc1f484eb05be 0x334003875908aa 0x27ec1dd8032806f 0x11544cb82ff023e) (w 0x12f427085fd0002 0x33405f8037097e 0x1c3ac845501ce 0x178403640338bfa)) (q (w 0x1d640b28032806f 0x4643ac4033800e 0x942036c0bb000e 0x1441b183710436) (w 0x1cfa028c2b9001e 0x1c8c14382f51362 0xcc53286ff05e6 0x270c4b086aa817b)))))) (q (q (q (q (q (w 0x1adc33d846706fa 0x18f43218a1b07b6 0x3545048317063a 0xa1c3d987eb0186) (w 0xe41bd8004817f 0xa3c10789fb0a46 0x42fe845501de 0x1c8c0a380be800b)) (q (w 0x1f40fb8189033e 0x12ec25e8795040e 0x1d6429f85fd08aa 0x24ec2cc8607000e) (w 0x231c03f80bd0622 0x446080330dfe 0x1c4b887588073 0xf9c34a407d8e7e))) (q (q (w 0x1fbc0688117017f 0x1ba425a863908ce 0x115407180f1137a 0x2f403680330dfe) (w 0x141c0ed8005097a 0x1c3ac84bf0072 0x2fa002c73f00fa 0x119c3f780d1076e)) (q (w 0x26f437484b50c72 0xcc37f800108aa 0x141c25e80bd00da 0x27ec03e84bf0072) (w 0x1cfc0038759000a 0x23a4015806081ab 0x3fc03981a904de 0x27ec1c780d50f06)))) (q (q (q (w 0x1f425f8039000a 0x1bfc000853f0572 0x1cfc05e806d0066 0xc42002c0070eb2) (w 0xd2c3d080db006e 0xde305810107da 0x7cc18683b901b5 0x19418840398a7e)) (q (w 0xe40d081a300a2 0xdc39840398a7e 0xcc37f8001000a 0x6a40fb4005817a) (w 0x6dc028827f006f 0xccc07d80db0622 0xe629f8039076a 0x1140ec832b0c7d))) (q (q (w 0x1fc21c80ad0c5e 0xe418680db0622 0x16fc11c88c88073 0x1e0a028c27f0c5e) (w 0x1b402880610056 0x1bfc05e80050072 0x204a015c0010066 0x18bc2cc807f0fae)) (q (w 0xac46088c704fe 0x1bfc000853f0072 0x125400280bd0066 0x1c237806d000a) (w 0x144a002c0330dfe 0x12ec03c803d106e 0x23a44d4838f08e6 0x1d8c30385990a0a))))) (q (q (q (q (w 0x4f405180090a96 0x429f80050e26 0x18e2002c4550bfa 0x1354312402b8176) (w 0xfe41f140338c32 0x26c0ae809f09aa 0x18bc48e40398122 0x14494875080a3)) (q (w 0x1414004813d00cb 0x28c389854b0ec6 0x1b600287508013 0x2552032c50500c9) (w 0x43c4ac4079887a 0x1d44248806f0f02 0x4e203ec74b000a 0x1e0408184530056))) (q (q (w 0x124403e807f0123 0x1f600287510e96 0x1fc00280910ea1 0x1d2c248807d0012) (w 0xc3203ec0050ea2 0x14fc03088c700c6 0x3c229893c80c3 0x1ba44de80d90056)) (q (w 0x7b42b6876504ce 0x1d44081824d03ee 0x3840db81a7000a 0x11c44ae84ec80c7) (w 0x115c25a816b12e2 0xd7a048c0050056 0xab4099831502be 0x3840d381b700c6)))) (q (q (q (w 0x18e00287510206 0x13ac476895b0985 0x18c0b9862908e2 0x2444de86e914ce) (w 0x1d4403084db0206 0x1192030c3b3000a 0x18a4476895b0d0a 0x11c400487130766)) (q (w 0x2e40a086da80c7 0x6aa04dc29708be 0x1034045409f82ee 0x79404c83c5095e) (w 0x299c130805d09da 0x26c007809f0dd2 0x11c403185070bf2 0x2403787130766))) (q (q (w 0x1cfc304807d00c2 0x1d4408187ed0e62 0x24439f816b000a 0x1cfc3f6873100fa) (w 0x14081875080c3 0x20b43d5875880c7 0x120c25d89eb02be 0x124406b800f074a)) (q (w 0x143a883d305e6 0x40c20d406f81b2 0x1be03780050ea2 0x1d4203ec5db1295) (w 0x28aa045c0050f02 0xbcc04580918bbe 0x1ba408189bc8117 0x12d421784ed02d2))))))) (q (q (q (q (q (q (w 0x1841a78167120a 0x1bc3a580050ea2 0x299c47f409985e6 0x1bc0af89bd0137) (w 0x49c04fc2f30132 0x22c24787590132 0x26a045c0050ea2 0xbcc030815f0302)) (q (w 0xf4c04f409980de 0x22c0d280050ea2 0x1d64247889a8137 0xf4c007845f0136) (w 0x143a8808b034a 0x123c04f87588117 0x22c08380690272 0x22e002875105e6))) (q (q (w 0x26e3a588050ec9 0x4b404c81930eb1 0x36406b800f05e6 0xd0c01c40998116) (w 0x5a4374827d011a 0x3c03088690136 0x4ec2478759096a 0xbcc06c83d30132)) (q (w 0x1d4404580d7036e 0x276201cc06f000a 0x1d62037c1070922 0x1d4409d848f096a) (w 0x84007408b800a 0x1ba4533828a8133 0x19c22f85928137 0x18a42fc82e70dd2)))) (q (q (q (w 0x12c40e88cf071e 0x1d4430480390e26 0x1d9421783b3000a 0x11640168ace813f) (w 0xac2d7846d0baa 0x27c099808b0176 0x1408a806110d2 0xe400489890bfe)) (q (w 0x114c41d8970805b 0x143a8812f0056 0x78a04fc2f10e7e 0x30406883bd036a) (w 0x115c25188ed0032 0x19ec34280270cd2 0x1084217824f0422 0xd7437884650632))) (q (q (w 0x5ac4e884ed08e2 0xbc439f8971096a 0x2624389829d005a 0x1d4408180390012) (w 0x18041e04019800a 0xf94214837507c6 0x92013c0050ea2 0x754099809505e2)) (q (w 0x1ba4046808f0b5e 0x2d4025805d0ec6 0x103c2028629078a 0xecc389807b0812) (w 0xe400489890572 0x143a8810302ba 0x12ec3ac8019065a 0xbc40b5873e804b))))) (q (q (q (q (w 0x1d44081804b0266 0xbc439f402d800a 0x81c187816b0562 0x17c431582290496) (w 0xe3c24585ed0bea 0x1824276802d078a 0x56c0ae80390012 0xcb400287510206)) (q (w 0x1f7203dc5f90032 0x15fc2f1848b0b72 0x75404a85850762 0x10bc046808f0eca) (w 0xdcc314807b14ce 0x12bc47683e30056 0x94261849d08ae 0x40c203815d004e))) (q (q (w 0x143a886090976 0x244c482b90766 0x1d6400c832d0072 0xddc1a98904804b) (w 0x1d7c04a87630afe 0x1c4c274880f005a 0x7542d7842f0eca 0xecc533808f011a)) (q (w 0x64196810302ba 0xe4002875109b6 0x1d7a013c9890572 0xe3c1d882a9012a) (w 0x9c01684530916 0x16bc0ea84b509d2 0x10bc046808f0eca 0xae41d9860914ce)))) (q (q (q (w 0x57420380391312 0x136c00c832d0206 0x139200cc0050ea2 0x1d640128019096a) (w 0x1bc528800e8033 0x1d4424882f114fa 0xddc3b14025800a 0x12c32582610802)) (q (w 0x27c3ed81350dd2 0x9439f806100c6 0x262400c874b0922 0x1c4c00287510eb2) (w 0x3f44f140198072 0x16bc09a4025891e 0x94325848f0f56 0x18c00287510032))) (q (q (w 0x165c25c823e804f 0xdda016c4cb091e 0x554025867704c6 0x18843b18135026e) (w 0xeac1f883a90b5e 0x132c01c8713022a 0xb439f85ed0f96 0x123c03184c51136)) (q (w 0x143a880190c12 0xaa4058875e805b 0x29ec02580670106 0x1d2c0128039026a) (w 0xe3c44d85f1004e 0xb41f183ff0f96 0x132c3048063098a 0x640028751091e)))))) (q (q (q (q (q (w 0x22c155851c80c3 0x11a401f875f06e6 0x2ec2d7838508d6 0x1f2c013874b00c2) (w 0x226c2f884530bbe 0x131401683e307fe 0x123c265860900c6 0x6600c80050ea2)) (q (w 0x297422f80990121 0x3044c64027890a 0x23b43b78053005e 0x6ec1bb838f0946) (w 0x120c4d384c30bf6 0x20b403284bb0ec6 0x10d421684270eca 0x26c27683b30922))) (q (q (w 0x1d6437484b504c2 0x141c0bd810302ee 0x143a88115053a 0x2400c815f0e26) (w 0x227a016c0390e7e 0xe8c4d387630376 0x12ec2488483071e 0x5dc25a882d0136)) (q (w 0x143a881150206 0x64389829d02be 0xb6016875f0072 0x64016817b0eb1) (w 0x4e44c18026805b 0x1d4430482f102be 0xb40c28759000a 0x299c27340278032)))) (q (q (q (w 0x1dfc24384bb074a 0x57c2d7802b08a6 0x1d4430484b50302 0xb40c28759000a) (w 0x299a013c0270032 0x139c1f1841f02c2 0x12ec23f84d309ae 0x1d8c1d1809a8057)) (q (w 0xfe27f838f01be 0x18a41c785771121 0x299c02e8303078a 0x1c4c00287510e96) (w 0x1ba417880390012 0xb40c287590302 0xd9431240538032 0x15dc2f682b106c2))) (q (q (w 0x1d8a030c6090902 0x1841c783a301be 0x1cc4015803f00a6 0x4241e98123024a) (w 0x143a8802701c6 0xbc401c815f0e26 0x6143ac84b50302 0x13b2013c019005a)) (q (w 0x1d44013849114ce 0x12d40c0815f000a 0x6401681850eb2 0x6ec04a87628033) (w 0x32404e40278366 0xb644989948057 0x253a01cc5db0c41 0x1574497403f80ee))))) (q (q (q (q (w 0x13c2e8850c80a7 0x15e090838500ae 0x1fd2030c6310289 0x137a031c2071016) (w 0x21dc24540658222 0x1ee2f3861680cf 0x14a201bc077006d 0x114c2e882c7129a)) (q (w 0x16142e040778baa 0xe141c785028107 0x58c02b408b904a 0x266074822a80af) (w 0x1952027c04f0331 0x1064021409b87c2 0x27607289628087 0x27e193827706d9))) (q (q (w 0x28e30386190c49 0x26a004c1db0011 0x90c0ec40ad89a6 0xf9c0748a9c8163) (w 0x48422c8457002e 0x268c416811b09da 0x59425a80c90c72 0x2e64a28572802f)) (q (w 0xa6c200845f0d21 0x1bc4f5886d001e 0x163a037c1090922 0x266c01b803f01da) (w 0x18cc174827f0ae2 0x132c15f40378896 0x15941d18954807f 0x189c2f7802c817b)))) (q (q (q (w 0x184419f84cb10b2 0x123405e80370c66 0x2054374402d8896 0x226c07186ff0e26) (w 0x267c2f6815f030e 0xb417584cb10b2 0x1b4319848d006e 0x44c3d5402d8eca)) (q (w 0x3c08689e2806f 0x1d3a01bc48d006e 0x242439140bd800e 0xb401b806c8183) (w 0x6437f402d8e96 0x24240ac8878806f 0x1c8c3b282e310d2 0x35618b847a81a3))) (q (q (w 0x212051c4c70145 0x102c1e8408581c6 0x3d206bc3cf0a76 0xa1c16282c3006a) (w 0x21440a8826c81b3 0x38625688e081b7 0x35e01d804501ad 0x2e60b284b50171)) (q (w 0x18841ee841510bd 0x26a073c09b12ae 0xa34413409b8c12 0x3ae06785d30ba2) (w 0x872076c5650675 0x134c30240ef89b6 0x176c45940f187c2 0x58c063820a81fb))))))))) (q (q (q (q (q (q (q (q (w 0x8fc31882a281ff 0x41e0cf87228203 0x1c8a086c2af0e45 0xc9c391410f8562) (w 0x46615a8722822f 0x1c8a08ec2ad0e45 0xbbc39141238bf2 0x49e1728722824b)) (q (w 0x1c8a096c2930e45 0xa7417e412f834e 0x4d614e82f88267 0x1c8a09bc29d05ed) (w 0x884391413d8fda 0x5064758722827f 0x1c8a0a2c2b70e45 0x16439141478522))) (q (q (w 0x2de05b872280b3 0x1c8a005c00b0e45 0x1f439140198032 0x246048872280fb) (w 0x1c8a01bc0370e45 0x36c391409f813e 0x3c624780f081b7 0x5462ac826503cd)) (q (w 0x14620acc315068d 0xf142ee81b30a5e 0xdcc0c4857b0b66 0x222c21982cd03ca) (w 0x99402e886f02a2 0x76c2ab83b30b56 0x42e02d810a82a3 0x16a2065c0cb031d)))) (q (q (q (w 0xa0c04d415b9126 0x132c27d899f087a 0x153443e862a8137 0x120c4d485a30ad2) (w 0x183424085f10bda 0x174c47a41618746 0x134c31041678586 0x10ea0b4c6090c32)) (q (w 0x180c0b341738016 0x2240a941678376 0x165a044c167065a 0x5de265823f07ea) (w 0x14520c0c1030915 0x60e1c185850ad6 0x17fc11a82370fe1 0x156412985b3030b))) (q (q (w 0x29e46680a6831b 0x17ac30c818307c5 0x11e023852a831f 0xf8a0c9c62d135d) (w 0x123c30a41998dae 0x36606780d8833f 0xd63f880350ef5 0x68e069831f0a15)) (q (w 0x24ac06680c51569 0x15a066c3ef071a 0x249405340578192 0xde40758197053e) (w 0x3ae07282c8814f 0x1f3c40f8393014d 0xa1c28081c106f2 0x16602c8712814f))))) (q (q (q (q (w 0x2aca0cbc5430a59 0xa1416182c70662 0x2de2ff8209016e 0x69607280e90c6d) (w 0x4320d3c1f70e25 0x4bc389410d8312 0x6a6248861a825f 0xb2a0d5c5590001)) (q (w 0x151c00041af8376 0x1a60348712836f 0x135c2aa85eb0c81 0x3940748a6a8373) (w 0x4020dec11b0242 0x8bc3644101891e 0xd7c017835b01fe 0x31c18f81210236))) (q (q (w 0x716510873e81ff 0x1bdc08880070de9 0x10417041c982d6 0x13441a581c9028a) (w 0x1bdc305815f025a 0x1060b1813d02d6 0x14f209ec163006d 0x166c1d4848b059e)) (q (w 0x1ea20a2c6110992 0x15c4389416b8c5a 0x73e2f482d28393 0x582056c6090159) (w 0x123404d416189ae 0x5de24781768137 0xfa006c45f0019 0x1824078403f8c5a)))) (q (q (q (w 0x3be30480ee81e3 0x19a01ac5ff0069 0x33c07a40678c0e 0x1de2e4807681eb) (w 0x1c4a0e9c2710e25 0x9d438941d984e6 0x6860d0871283cf 0x1c4a083c1070e25)) (q (w 0x9fc38941e984d2 0x7be2b6871283d7 0x1c4a0f9c56f0e25 0x15a438941f78ace) (w 0x7ee174871283f3 0x1c4a092c1250e25 0x1cc389407f80fe 0x1c6038871280e7))) (q (q (w 0x1c4a101c2ed0e25 0x71c3894127824e 0x7360e68712838f 0x1c4a0e5c1cb0e25) (w 0x7d438941ed83da 0x7c60f8871283eb 0x75a0eac1db03a9 0x76c0d841d783b6)) (q (w 0x8160ed82fa8363 0x4ca107c1db0af1 0x76c09a413383b6 0x4de0ed8136826b) (w 0x14e205cc0c90171 0x4ac0d341db839a 0x90c0ea41298252 0x76e30781da8257)))))) (q (q (q (q (q (w 0x49e09681271291 0x1072108c8c50ebd 0x69431b811b029e 0x914036414f8132) (w 0x74c0f482070532 0x1cfc0fd833d06ce 0x51a10dc15f062a 0x1cc408881150266)) (q (w 0xd2c2038a96822b 0x28210ec11113e2 0x1c604381d900e2 0x31c18f830101fd) (w 0x2860e5800e810f 0x18e2043c163010d 0xbc02a80f70156 0x31c0b281210236))) (q (q (w 0x17bc033405588de 0x2ae2f381fd11de 0x2ac02ac0550dfd 0x195c26f86310eb2) (w 0x136c1a582b90282 0x5740388092818f 0x4cc27783ad001e 0x121430984f1082e)) (q (w 0x216c3158063033e 0x17d414d803d126e 0x51c1c885e10be6 0x183c15c879d1002) (w 0x2c314403d8696 0x1d2c16d82270266 0x19c1c783a30bde 0x7341a5860f0c26)))) (q (q (q (w 0x1d2a031c6ff007a 0x98c241848d109a 0x216c31581550a66 0x1bfc03185ed126e) (w 0x7340d9834b0c1e 0x284a031c73f007a 0x183c49b862b0a66 0x162422485c080cf)) (q (w 0x2b341f1821d04f6 0x14cc29883a90262 0x67c242861305b6 0x17b42f786191016) (w 0xf40e8806300ce 0x7da01ec60f0696 0x17ac29a853d03aa 0x190a031c9ad0b32))) (q (q (w 0xda2038c0c5083a 0x10c0c04093824a 0x3de12a815d0bda 0x3fe0e681fb10e1) (w 0x1892046c08d03ad 0x75a06ec62701ba 0xa6c32987b90692 0x1fc035800f0802)) (q (w 0x1ae084813900ea 0x1a3203ac5ed04a9 0x23d42c885d31232 0x4c60dd860302a6) (w 0xb5c16e802903e9 0xb5c0e382068053 0x4ce45b83450532 0x1eca09cc29b11dd))))) (q (q (q (q (w 0x4e200dc01d0036 0x55c4b340fb81f6 0x204209cc259127e 0x51e0c880d3096a) (w 0x1afa0a9c3b10a11 0x14040cb80310726 0x19ec0c281be82ab 0x142c20e831b0c7a)) (q (w 0xa1c3d98aa3032a 0x55e06985010bf6 0x14720c0c1070671 0xda0c2c58507e6) (w 0x1d7c0a381958876 0x1743744147800a 0x170c0c4844903c6 0x9ac2c281850e96))) (q (q (w 0x176c2f584d707c6 0x228c0b486230c4e 0x134c327405d8c12 0x10fc2e383e30b0e) (w 0x1ba4140844f04d6 0x33c0a3856b02de 0x1d2a068c06d01a2 0x472068c0d10886)) (q (w 0x24e09280930302 0x173a08ec1bb0fc9 0x123c078816b0f4a 0x161c0f385c6828f) (w 0x5b428f416b83de 0xf8c374845d00b6 0x110420f844708a2 0x2af402783c680b7)))) (q (q (q (w 0x250410b815507d6 0x18a43cf87f312d2 0x3a027c74b0ebe 0xe20aac6cf0f0a) (w 0xacc0cc40398bb2 0x34c3ff416d8abe 0x5be064893081a7 0xe1c054c8090151)) (q (w 0x7c04041818b32 0x2b40bb83e28103 0x36e0c380da815b 0x5dc1f183430145) (w 0x61c04f40a38202 0x6b41c480fc813f 0x40405640fd8b16 0x40407883e2815b))) (q (q (w 0x1ddc52a40f182ee 0xb041c7859101c6 0x132c0dd8089023a 0x212c22083e28203) (w 0x2bc0fb81eb00a2 0x11452a40518b32 0x1ddc30380630a7a 0x132c4d685eb0b32)) (q (w 0x111c2c485c2808b 0x1141d483e300c7 0x44c0238a54808b 0x19342ba80fd001e) (w 0x17b42f7803f0b12 0x182c2658859001a 0xcfc0c983e3088e 0x23c046400d80c2))))))) (q (q (q (q (q (q (w 0x61c19e836e80c3 0x7ac0fd810b0dd2 0xe8c2f7815a811b 0x13dc0fd88590c4e) (w 0x23e30484cb067e 0x1a60348073001d 0x1ce10f8223034d 0xa601481a10141)) (q (w 0x182c26d834b04a9 0x105c02381528143 0x121441b84830bea 0x42e30584db0696) (w 0x192089c4db04b5 0x18d4032c4db0696 0x5de10689b682b7 0x19920c2ca450e7d))) (q (q (w 0x1e4a0a1c143029e 0x25ac240414f8812 0x189431385ed138a 0x291400c41878c12) (w 0x136c519810a8313 0x2720ccc6090222 0x1dc432d89610416 0x1bfc3b1833701aa)) (q (w 0x5c437f409d850e 0x664036409d813a 0x62424d809d0e62 0x49e0938730813b) (w 0x49c0ccc0170dfd 0x1cfc0c4809d00da 0xcb4209409d8eb2 0x17d409d87b902be)))) (q (q (q (w 0x1cc40cf82030212 0x94034848f0996 0x26cc04e806d00d3 0x21c37f413b8e7e) (w 0x1cfc09dc13b010f 0x97c27e80ea8313 0xcc40b180c91442 0x1d9437f8127138e)) (q (w 0x1d7c314805681d7 0x130202cc73100b2 0xc6400184fd01ca 0x58c0648a210642) (w 0x3ac18a86ff00b2 0x1b43b283d50032 0x10c52a40598312 0x132c12a815d0bda))) (q (q (w 0x16439f40438c12 0x33437440598e96 0x18a42568031158a 0x16c0b5804f0ebe) (w 0xdc30484cb0b56 0x1d2c31680ef0412 0xc3409385ff0ec6 0x1b409d8059013a)) (q (w 0x40c07b40318e7e 0x182426d834302f2 0x17bc085404f8062 0x1cc40fd82450222) (w 0x166027849b0062 0x16e37f80170eb1 0x1eda027c04f00b2 0x13c31781eb0296))))) (q (q (q (q (w 0x136c0c340598062 0x336317809d8686 0x18bc02c849b0139 0x1cc2027c031009e) (w 0x1daa02cc63100ca 0x534236409d8286 0x27432d801b01d7 0x1bfc2ff8337014e)) (q (w 0x29c09288a8814f 0x16431880ad0ec6 0x1d2c018804f07aa 0x1bfc0468730814f) (w 0x13c07880a70c62 0x3c437f408d8062 0x1dac18a88dc815b 0x7ac04680ad01ef))) (q (q (w 0x236018804f014e 0x229c058808103d9 0x41c06d83690126 0x6409280c1022e) (w 0x20601881eb0c62 0xb437980f70e4d 0x193c04080f1011a 0x132c05385ab03d6)) (q (w 0x1a32018c031009e 0x29c4405804f8b22 0xd9c12681d303d2 0x5400987b28103) (w 0x1b2009c01b119e 0x56c39240158062 0x2360c287588063 0x286c207814f0335)))) (q (q (q (w 0x191c14a880d0cca 0xbc07281bd034a 0x17fc090811b0cb6 0x1dac40f8213019e) (w 0x2344d98068805f 0x1d62034c73f010e 0x1a4036408d948a 0xda049c12700d3)) (q (w 0x24c03480a7802e 0x5c37d40938eb2 0x24e049806c815b 0x852058c069006d) (w 0x39444d864308a6 0x48412f80e301d2 0x58c0648003038a 0x540588127091a))) (q (q (w 0xe39f80690126 0x11a407184531135 0x1212060c0c9038a 0x38422980c9102e) (w 0x18b44d2809b02be 0x123400180b10eca 0x24c00a86090996 0x5c398400380da)) (q (w 0x1fc0d440b18eb2 0x1d4400a80030296 0x33e3b18765036e 0x17440cd81c114d9) (w 0x11b4234841d0036 0x21243d98213096a 0x1d942a38731050e 0x6e06783370a0e)))))) (q (q (q (q (q (w 0x6c37d80170e59 0x55a00bc759019e 0x1be425a85010382 0x594017401b850e) (w 0x541d987650036 0x33c05680cf069a 0x5e00b87310eb2 0x6e3aa81b70e99)) (q (w 0x17b444d80e302f9 0x26c0af833701ce 0x1b430484cb091a 0x5406780170c62) (w 0x74c09440178006 0x1bc03581330052 0x1fc07d84910212 0x2a52014c1fb0c16))) (q (q (w 0x4cc16d839b00e6 0x46c09080e30096 0x12d4285821b0c16 0xd3c19b86ff0eb2) (w 0x7cc01481fb067e 0xa600a8003002e 0x57c25d882d0eb1 0xcfc00a806f00f6)) (q (w 0x1d7a017c00303f6 0xbc3ac86ff0172 0x23a014c0170052 0xa431884f7073e) (w 0x1b400b8003002a 0xa60588036802f 0xc00b8141002e 0xc00b8125140e)))) (q (q (q (w 0xa841f1401780da 0x10fc1a180ef0066 0x540e486090c5e 0x1b4001801703d6) (w 0x56088803c8007 0x25940b087c107c5 0xe8c0fc807f0922 0x117c06b800e802f)) (q (w 0xe8c2a787cb00f2 0x173a017c48d0506 0x26b42f581810aaa 0xce057862d0996) (w 0xf601980070ea1 0x7ec0e6811105ad 0x1a40018731067e 0x114c26d848080d7))) (q (q (w 0xcdc530846b071e 0x1be217875f0c52 0x136c0ac83430101 0x1ac0a5855702f2) (w 0x272039c76500d2 0x1bfc19b806f0a0e 0xc30385570026 0x1d94039849b00d6)) (q (w 0x76a009c7590e96 0xe8c39880ff0be6 0xc034801303f2 0x1be05886fe80d7) (w 0x4c00b819900d5 0x4e03687590006 0x18bc0b481b907c5 0x7dc425806d0b32))))) (q (q (q (q (w 0x4c0f5862f0b32 0x28a009c0690006 0x17bc42c40178c62 0x4c036873101fe) (w 0x22a035c00300d2 0x18ec2118671010a 0x1b1c22c836b119a 0xa1c314875f08d6)) (q (w 0x3ac32d40738e96 0x1cc283809d003a 0x1ecc3b2874b0132 0x7e4017401d8bfe) (w 0x1bfc19b801c80e7 0x18c402884cb00d6 0x5c03985210c0e 0xc034801300da))) (q (q (w 0x2c409680fe8027 0x4c04980370006 0xb0c19780b6803b 0x17fc10f81f10366) (w 0x1cfc01b87310b1a 0x186422e85f7050a 0xe2c1f180110046 0x146c0e1855507fa)) (q (w 0x41409781230a2e 0x4c30385050016 0x46001801d00e6 0x18a401b80570ebd) (w 0x4445f873f0e96 0xc009801d00e6 0x7dc01e401180da 0xe00e80030022)))) (q (q (q (w 0xc0928a0700d9 0xdfa001c013003a 0x461008349060a 0x1ee434684cd039d) (w 0x6a008c01105ae 0x2914394875700ca 0x4e4d9834f0c6a 0x38c1c78a2f0c49)) (q (w 0x2a3421b8089065a 0xc439a401b8c12 0x4e00181ab0026 0xbac47785ef0021) (w 0x461a187310212 0x44408585ed0efd 0x136c00887310936 0x1d43c040118026))) (q (q (w 0xd0c30481790206 0x20f200ec4db0922 0x101c0ae839100c2 0x152011c1110142) (w 0x4c0088003003a 0x1dc3fe401180da 0x15640dd860909b6 0x17b41c781308027)) (q (w 0x7630484850906 0x1d8c00880130005 0x54a008c76500da 0x17d4023862b07e2) (w 0x18243bf84830bda 0x4600887588027 0x5ec011c34b0045 0x4400184cb0e62)))))))) (q (q (q (q (q (q (w 0x200412381d68063 0x1cfa01ec0470c56 0x42018c031010e 0x10a018c03100b2) (w 0x38c00e848d09e2 0x2a3421b801b065a 0x17ec00884cb0062 0x1b43b180030a96)) (q (w 0x42419f80aa8023 0x4439884db02b6 0x21aa023c9b30063 0x1d7c287881d0a0a) (w 0x1ecc50b81dd03be 0x290401a80f50366 0x5dc0ff40358bfe 0x10bc0c68035068e))) (q (q (w 0x181c08180f90e96 0xc2ac846f0022 0x136c3ac80470062 0x1cfc08880c68063) (w 0xc0088a450e62 0xc6018805b0eb2 0x213c2ca80e50369 0xc60188764806b)) (q (w 0xba023c0670491 0x4dc1c040518ac2 0x17d41a5804680ab 0x154265819f0bda) (w 0xc0188011002e 0x1cc402c8014802f 0x5601884cb0022 0x35401a80510e95)))) (q (q (q (w 0x62c3af873f04c6 0x207c0658a17140e 0xc400886ff066e 0x5c15c8135050e) (w 0x1d940018559002a 0x5600c801180da 0xb040d7832d009d 0x1b0c47640178376)) (q (w 0x109410c88e30b06 0xc63cd8a710b62 0x164401ac4db0c4d 0x141c215832d0062) (w 0x5c451f8aad11ae 0x1bfc3b186350876 0x11bc1a782630eb2 0xc600a80030ab2))) (q (q (w 0x1bfc39f81410161 0xc600880150062 0x1d6437f81730161 0x11bc00880150062) (w 0x17b427140318006 0x132c06f8017071e 0x5e265801d01c6 0x1cc200ec33901b9)) (q (w 0xc426580030046 0x213c0d985808047 0x11e09682630e96 0x1cc402381410e7d) (w 0x5400185590dfe 0x4f446f40478022 0x7c0108119062a 0xfec1e5803b001e))))) (q (q (q (q (w 0x10f41f1873f09ea 0x15dc3e584ff08be 0x153c14181610c62 0x11c246809b0746) (w 0x132c00880030046 0x17c1bb40238062 0x98c023c7630e96 0x10a027c0370e7e)) (q (w 0x38c0d740518a4e 0xcb431385910086 0x10e2ff84cb0202 0xe5402f834300a1) (w 0x18c437f80430e8e 0x8c00a8011009e 0x10e00180310ab2 0x13e24680170ec5))) (q (q (w 0xc42ac80230086 0xd0c04f40438006 0x16cc107823280a3 0x10cc0a8884d00a6) (w 0x1cfa029c55904ca 0x5437f802b8056 0x1ba202ac74b0006 0x1824029863100a2)) (q (w 0x154318801d0e96 0x5426586090dfe 0x4401880430006 0x7c0108090803b) (w 0xfec1e5803b001e 0x10f41f1820509ea 0x584318848308be 0x26c1d1854f0506)))) (q (q (q (w 0xae4021801d091a 0x132c00880030046 0x1d2a007c0150062 0x3c37f815f02de) (w 0xf200ec003002a 0x182444d87cb0bda 0x4401b401f8996 0x2884071801e8043)) (q (w 0xcb439880c9025a 0x57c39f826306ba 0x3c00e8021091a 0x7e00180110062) (w 0x43c0ba890b0409 0x46c08f80bb0096 0x13fc1f1831501c6 0x58446f84830aee))) (q (q (w 0x7c39f83a30506 0x57c00a84cb0022 0x8400e848d001e 0x7200fc0030062) (w 0xc2ac8031009e 0x5d40d84023803e 0x2ec0258091027e 0xf8c071811b023e)) (q (w 0x120c2bb84ff0ac2 0xbc2a7828302c2 0xae410280230746 0xc0088021003e) (w 0x3c0af80150996 0x5fc018801d091a 0x3e3b28031001e 0x4649980c51261)))))) (q (q (q (q (q (w 0x562a5848d002d 0xd72007c00f00d9 0x15743a54017827a 0x234c001401d8006) (w 0x865138762803f 0x2a943ac402380da 0x12d4038402f863e 0x134109819d0cd6)) (q (w 0x16040d981e503c2 0x235c0368731025a 0x10ec0b88a3f0a0e 0x72018c003000a) (w 0x10ec018854b0046 0xc01780370eb2 0x7a011c005001e 0xc2a5801d0042))) (q (q (w 0xbac0894021801e 0xc406886fe8063 0xc639f87590e62 0x140118751120a) (w 0x8e00785ab0006 0x6d201dc4ab0105 0x285c3fc81490186 0x29a01ec2870942)) (q (w 0x1ba017c023005e 0x3bc39f827908ea 0x241415c8347062a 0x3c2d580050ea2) (w 0xbe011802f000b 0xa2021c0270ebd 0x1d6401182b9005e 0x213c0d988008047)))) (q (q (q (w 0x60c07e874b1216 0xa62f785eb0bb6 0x8440d9811505b1 0xf8c3b186ff0052) (w 0x18642c88599033e 0xafc31385ed0bde 0x182426586250e62 0x3c0c980030c5a)) (q (w 0x1b41a78023065a 0x3b42b280a88053 0x112c316859901e6 0x9e41d9800c805f) (w 0xc398873f005a 0x189c2cc800f0b56 0x182426588af001b 0x3c3a8832d0c5a))) (q (q (w 0xa60118029000e 0x5400d8047006d 0xc26585ff0ec6 0x189c2cc800f0c5a) (w 0x1c01487510996 0xcb400780230c5a 0x21ec2ed818e8053 0x132c019862513d2)) (q (w 0x64c31680030c12 0x1d02016c53f001e 0x157401680bd005e 0xb600780030a96) (w 0x18b430484cb115d 0x1c0168028805f 0x1d62011c32d0046 0xa014c0231536))))) (q (q (q (q (w 0x3c2d589050062 0x10a018c029005b 0xa1c52080d914f2 0xc000800f006e) (w 0x8c3ac8aad0bfe 0xe3c0718a308087 0x4740b382c10b22 0xc2023c6090376)) (q (w 0x243c31340438086 0x241426d8047808e 0x17fc001800f0b56 0x8c01880430097) (w 0x10e1a587308063 0x136398833f0e7d 0xa4027c3430e7d 0x12409540298062))) (q (q (w 0xd0c39d4031812a 0xf618b803c8093 0xa600080290ea1 0x146000802d0ea1) (w 0x43a8804f0095 0x17b40cf80868097 0x3c31686250e62 0xa402184cb0c12)) (q (w 0x5e0368023002e 0x642dd82050219 0x1d7c2f7803d006e 0x2bc0b689ad0072) (w 0xd3c3b1874b0b32 0x26c08084cb0572 0xc54316835d02be 0xc00b85ff06b2)))) (q (q (q (w 0x294014800f0046 0x18b4006802e802f 0x1d4402684cb001e 0xa400b8001001b) (w 0x1d442658046805f 0x18b400185ff0002 0x5c39f4039801e 0x25dc1a08044807b)) (q (w 0x1664057803d0672 0x17fc08080390092 0x5c3a8802f0572 0xc00080290c5a) (w 0x7a00bc023001e 0x76007801d144e 0x5c00fc02100d9 0x860128154802f))) (q (w 0x126c26d80e30025 0x4e00183b31202 0x32420284a3017d 0x12d427684e91346) (w 0xdc02088d70026 0x23428387310032 0xb402180030eb2 0x27))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(1,40),(2,123149597728821),(3,1843287),(4,860201),(5,127008962437172),(6,123700830011446),(7,240),(8,14942191492716856344601),(9,1035953823410741302),(10,8302003217597014138921),(11,48),(12,1253428),(13,5192846568896387041691254921797673),(14,15503908969),(15,105),(16,8892362091552159899801),(19,1085493407968993319),(21,105558015549465),(22,123159731241014),(24,8892371100948827127849),(25,1085495069049102551),(26,140753462026430),(27,426008),(29,604187585733592495667094855856),(31,1085491219684319404),(34,348489191548199489154535333897286492471469),(37,57178900119607),(40,123152282157110),(46,42540184515160465621477196472540012582),(49,77380144857960215316136109),(54,214),(62,1130504672546816052),(67,10201079861),(75,463926290647785513),(87,132506655138011),(89,15435898921),(90,495452588557656105),(96,8302007728899195895833),(98,222652782518278),(102,8892366590203984937153),(105,55530236583977),(108,4353818945051959926805),(118,1085494518890438832),(128,5192853996536622753972904786321449),(139,106115557072948),(156,122105861505443157737021478),(158,4362502177),(162,4888632711090813229307391123071159),(163,72846267147486191037251737),(202,1026874047126208553),(203,59380540940361),(207,8302034750498168823961),(209,6174548021),(215,4058752127205888040982),(309,9445818459157327061168),(345,1085494519158989007),(393,120410953269398),(418,12819292332),(492,2271887397666151295992565701394468),(536,454896551404675113),(698,1049465172316979241),(787,140753462083774),(801,222652312633348),(807,1085489570416959660),(855,9445818460806795624557),(861,3837377668281373466665),(955,140753462083795),(965,10805313600),(1048,135255903920318),(1125,454896551270432809),(1131,22542136057861),(1154,17247895616),(1176,328785314934104084),(1177,247720521641435143),(1179,9224412491528900444350),(1232,436884899660742676),(1234,77380144799411771899830473),(1238,1153058959735447774),(1241,4362526773),(1291,454893802491289620),(1314,6510092341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2074425 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x174c144837d07b1 0x8e0c888cb0d76 0x1d64012ca450329 0xb400980010006) (w 0x4e00f80010ea2 0x190c06280e51341 0x7c0138138803f 0xdc0b8893311ae)) (q (w 0x17fc00b800f1366 0x25c3af401f8006 0x7c0ca80030ec6 0x4c3ac80010006) (w 0x6424d80cc803f 0xc4c1f1826b000a 0x2d40d7838f01c6 0x1cfc02e85910b3e))) (q (q (w 0x5c1268763004e 0x241400087510006 0x12c196800f0b56 0x4a00cc01f0026) (w 0xc00c8195000a 0x2cc3ac8001003e 0x291400540058006 0xa005c0050e62)) (q (w 0x1d640058001004a 0x176c01d400b80a2 0x136c418893707c6 0x157c28280310566) (w 0x181c00b824d0006 0xae400780050b32 0x362009c34f0016 0x17fc2188a1706a2)))) (q (q (q (w 0x5c009875f032a 0x1b4001800b0002 0x1d4419680348027 0x16ac00989050096) (w 0x400780050b32 0x1b2000c7590016 0x60008005003a 0x68a002c147010d)) (q (w 0x40078005095a 0x140108086800b 0x163af8001001e 0x171c2b5802b0e95) (w 0x1ba401b858708a2 0x4316824d0ebe 0xc130834f001e 0x1cc401f8005002e))) (q (q (w 0x1d7a002c001001e 0x3c00280330abe 0x8a002c06d0002 0x2e12785ab063e) (w 0xecc0cb85750d5d 0x12b406040138a0e 0x4c3a5848d134a 0x1d8c374803708a2)) (q (w 0x3c316824d0016 0x5c0018261069e 0x4e00084cb000a 0x88c0a280bb00f9) (w 0x4f42e183e31262 0x34c22880630dfe 0x1cc43748345033e 0x189c3bb874b0bd6))))) (q (q (q (q (w 0x166405780ed135a 0x18b412684cb0026 0xc130800f0002 0x160368005002e) (w 0x3600080070019 0xc00680090009 0xd4c0088036800b 0x40400d81390e96)) (q (w 0x1d8c3af8027002a 0x132c007862d002e 0xc00080050bfe 0x1d2c1a980108013) (w 0x6ec00a81010272 0x240058763006e 0x17fc00780170c5a 0x260018001000a))) (q (q (w 0x1d7c069802b006d 0xcc076855f0e96 0xc1a7824d0012 0x260078001002e) (w 0x14fc2a580330ec5 0xc000800f0012 0x1e2c1b6400980da 0x40400d832d022e)) (q (w 0x18b426e8017049a 0x1d44265873f0c9e 0x17fc003800f0012 0x2e0018001000a) (w 0x18b42cc80af0089 0x152c005400d8402 0x1cfc327800d0ec6 0xae400487510996)))) (w 0x9340078003000a 0x8007002e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h62 h64 h79 h81 h106 h126 h127 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u42 := (R (R (R Z4122 u62 62) u106 106) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2074425 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1060 85),(R u101 Z1941 101),(R u57 Z3013 57)⟩,⟨Z189,Z1228,Z2217,Z3525⟩,⟨(R u79 Z544 79),(R u21 Z1456 21),(R u57 Z2490 57),Z4017⟩,⟨Z820,(R Z1735 u33 33),(R (R Z2777 u53 53) u62 62),Z820⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1107 85),Z2016,(R u127 Z3258 127)⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3649⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u14 Z1514 14),Z2594,Z4046⟩,⟨Z921,Z1797,(R u127 Z2841 127),Z921⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1159 85),Z2045,Z3323⟩,⟨(R u42 (R u14 Z466 14) 42),(R (R Z1362 u28 28) u155 155),(R (R Z2406 u15 15) u63 63),Z3813⟩,⟨(R u79 Z656 79),(R u127 Z1588 127),(R u60 Z2649 60),Z4104⟩,⟨Z956,(R (R Z1839 u44 44) u164 164),Z2908,Z956⟩⟩,⟨⟨Z162,Z1199,(R u121 Z2109 121),Z3445⟩,⟨(R (R Z511 u78 78) u106 106),Z1393,Z2439,Z3903⟩,⟨(R u14 Z788 14),Z1635,Z2676,Z4150⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1895 101),(R u121 Z2934 121),(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1076,(R u37 Z1969 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R (R Z297 u69 69) u78 78),(R u57 Z1242 57),Z2221,Z3608⟩,⟨Z548,(R u21 Z1467 21),Z2547,Z4024⟩,⟨Z883,Z1757,Z2795,Z883⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1112 85),Z2022,(R u127 Z3262 127)⟩,⟨(R u1 Z420 1),Z1325,(R Z2299 u173 173),Z3665⟩,⟨Z602,(R (R Z1550 u78 78) u126 126),(R Z2618 u179 179),Z4056⟩,⟨Z925,Z1808,(R Z2855 u117 117),Z925⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),Z2053,Z3328⟩,⟨(R u42 (R u14 Z472 14) 42),(R (R Z1366 u28 28) u155 155),Z2413,Z3823⟩,⟨(R u14 Z681 14),(R u127 Z1597 127),(R u60 Z2655 60),Z4110⟩,⟨Z969,Z1865,(R u57 Z2921 57),Z969⟩⟩,⟨⟨Z175,Z1213,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3491⟩,⟨Z520,Z1425,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3916 u62 62) u126 126)⟩,⟨(R u14 Z792 14),Z1654,Z2683,(R u14 Z792 14)⟩,⟨Z1016,(R u37 Z1907 37),(R u121 Z2938 121),Z1016⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1080 21),(R u101 Z1985 101),(R u121 Z3041 121)⟩,⟨(R u79 Z335 79),(R Z1256 u17 17),Z2258,Z3613⟩,⟨(R u79 Z557 79),(R u85 Z1482 85),(R (R Z2565 u58 58) u178 178),Z4030⟩,⟨Z898,Z1770,Z2806,Z898⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1133 21),Z2029,(R u127 Z3300 127)⟩,⟨(R u65 Z441 65),Z1337,(R u42 (R u14 Z2336 14) 42),Z3696⟩,⟨Z610,Z1558,Z2630,(R (R Z4063 u62 62) u126 126)⟩,⟨(R Z932 u81 81),(R Z1814 u97 97),(R (R Z2881 u64 64) u184 184),(R Z932 u81 81)⟩⟩,⟨⟨Z151,Z1188,Z2057,Z3359⟩,⟨(R u42 (R u14 Z477 14) 42),Z1376,(R u127 (R u79 Z2418 79) 127),Z3865⟩,⟨(R u14 Z689 14),Z1608,(R u60 Z2661 60),(R (R Z4131 u62 62) u126 126)⟩,⟨Z980,Z1869,(R u57 Z2926 57),Z980⟩⟩,⟨⟨Z179,Z1219,Z2188,Z3500⟩,⟨Z532,Z1432,Z2480,Z3925⟩,⟨Z796,Z1658,Z2692,Z796⟩,⟨Z1038,(R u37 Z1913 37),(R u121 Z2942 121),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1085 21),(R u101 Z1997 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z378 u136 136),(R u121 Z1274 121),(R (R Z2273 u106 106) u124 124),Z3641⟩,⟨Z567,(R u14 Z1503 14),Z2590,Z4038⟩,⟨(R Z904 u17 17),Z1782,(R u127 Z2837 127),(R Z904 u17 17)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1145 21),Z2033,Z3318⟩,⟨Z455,Z1341,(R (R (R Z2380 u78 78) u106 106) u126 126),Z3769⟩,⟨Z615,(R u127 Z1583 127),Z2644,Z4071⟩,⟨Z944,Z1822,Z2890,Z944⟩⟩,⟨⟨Z158,Z1193,(R u57 (R u42 Z2074 42) 57),Z3385⟩,⟨Z499,Z1389,(R u79 Z2426 79),Z3871⟩,⟨(R u79 Z757 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2665 60),(R (R Z4139 u62 62) u126 126)⟩,⟨(R Z988 u81 81),(R u37 Z1879 37),(R u121 Z2930 121),(R Z988 u81 81)⟩⟩,⟨⟨Z184,Z1223,(R (R Z2194 u44 44) u171 171),Z3519⟩,⟨(R u79 Z539 79),(R Z1444 u124 124),Z2485,Z3932⟩,⟨(R u79 Z809 79),(R u42 Z1726 42),(R Z2699 u124 124),(R u79 Z809 79)⟩,⟨(R u21 Z1044 21),(R u101 Z1935 101),(R u121 Z2981 121),(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1062 85),(R u37 Z1959 37),(R u57 Z3014 57)⟩,⟨Z190,Z1230,Z2218,Z3557⟩,⟨(R u79 Z545 79),(R u21 Z1458 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4018⟩,⟨Z821,Z1750,(R (R Z2778 u53 53) u62 62),Z821⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),Z2017,(R u127 Z3259 127)⟩,⟨Z406,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3651⟩,⟨Z592,(R u14 Z1517 14),Z2604,(R (R Z4048 u62 62) u126 126)⟩,⟨Z922,Z1799,(R u127 Z2849 127),Z922⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1166 85),Z2048,Z3325⟩,⟨(R u42 Z469 42),(R (R Z1363 u28 28) u155 155),(R (R Z2408 u15 15) u63 63),Z3816⟩,⟨(R u14 Z672 14),(R u127 (R u79 Z1589 79) 127),Z2650,Z4105⟩,⟨(R Z959 u17 17),(R (R Z1842 u44 44) u164 164),Z2909,(R Z959 u17 17)⟩⟩,⟨⟨Z163,Z1200,(R (R Z2112 u97 97) u106 106),Z3471⟩,⟨Z512,Z1421,Z2444,Z3906⟩,⟨(R u14 Z789 14),Z1636,Z2677,(R (R Z4152 u62 62) u126 126)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2935 121),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1077 21),(R u37 Z1970 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1245 57),Z2222,Z3609⟩,⟨(R u79 Z550 79),(R Z1470 u157 157),Z2551,Z4025⟩,⟨Z894,(R (R Z1760 u97 97) u106 106),Z2798,Z894⟩⟩,⟨⟨Z87,Z1129,Z2025,(R u127 Z3263 127)⟩,⟨(R u1 Z421 1),Z1328,(R u101 Z2320 101),Z3668⟩,⟨Z603,(R (R Z1551 u78 78) u126 126),(R Z2619 u179 179),Z4057⟩,⟨Z927,Z1809,Z2859,Z927⟩⟩,⟨⟨Z141,(R u85 Z1171 85),Z2054,Z3351⟩,⟨Z473,Z1372,(R u127 Z2414 127),Z3824⟩,⟨(R u14 Z683 14),(R u127 (R u79 Z1598 79) 127),(R u60 Z2656 60),(R (R Z4112 u62 62) u126 126)⟩,⟨Z970,Z1866,(R u57 Z2922 57),Z970⟩⟩,⟨⟨Z176,Z1215,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3495⟩,⟨Z521,Z1426,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3922⟩,⟨(R u14 Z793 14),Z1655,Z2685,(R u14 Z793 14)⟩,⟨Z1026,(R u37 Z1908 37),(R u121 Z2939 121),Z1026⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1081 21),(R u101 Z1986 101),Z3105⟩,⟨(R Z349 u69 69),(R u121 Z1265 121),Z2267,Z3632⟩,⟨Z558,Z1496,(R (R Z2567 u58 58) u178 178),(R (R Z4032 u62 62) u126 126)⟩,⟨Z899,Z1771,Z2813,Z899⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1140 21),Z2030,Z3310⟩,⟨(R u65 Z446 65),Z1338,(R u42 Z2340 42),Z3752⟩,⟨Z612,(R (R Z1577 u15 15) u63 63),Z2639,Z4067⟩,⟨Z936,Z1818,(R (R Z2884 u64 64) u184 184),Z936⟩⟩,⟨⟨Z153,Z1189,Z2064,Z3372⟩,⟨(R u42 (R u14 Z478 14) 42),Z1381,(R u127 Z2420 127),Z3866⟩,⟨(R u14 Z690 14),Z1614,(R u60 Z2662 60),Z4133⟩,⟨Z982,Z1870,(R u57 Z2927 57),Z982⟩⟩,⟨⟨Z181,Z1220,(R (R Z2191 u44 44) u171 171),Z3501⟩,⟨(R Z533 u15 15),Z1434,Z2482,Z3928⟩,⟨Z797,Z1712,(R Z2695 u124 124),Z797⟩,⟨Z1039,(R u101 Z1932 101),(R u121 Z2943 121),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1103 85),(R u101 Z1998 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z400,(R u121 Z1277 121),(R (R Z2275 u106 106) u124 124),Z3642⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u14 Z1506 14),Z2591,Z4041⟩,⟨(R Z906 u17 17),Z1785,Z2838,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),Z2034,Z3319⟩,⟨Z459,Z1353,Z2382,Z3773⟩,⟨Z616,Z1584,Z2645,Z4072⟩,⟨Z945,Z1828,Z2901,Z945⟩⟩,⟨⟨Z159,Z1194,(R u57 Z2080 57),Z3425⟩,⟨(R (R Z507 u78 78) u106 106),Z1390,(R u127 (R u79 Z2427 79) 127),Z3872⟩,⟨(R u79 Z773 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2666,Z4141⟩,⟨Z989,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2931 121),Z989⟩⟩,⟨⟨Z185,Z1224,(R (R Z2195 u44 44) u171 171),Z3521⟩,⟨Z541,(R Z1445 u124 124),Z2486,Z3933⟩,⟨(R u79 Z810 79),(R u42 Z1727 42),Z2753,(R u79 Z810 79)⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R u60 (R u57 Z3001 57) 60),(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1066 85),(R u37 Z1960 37),(R u57 Z3015 57)⟩,⟨(R Z270 u5 5),Z1235,Z2219,Z3560⟩,⟨Z546,(R u21 Z1461 21),(R u121 Z2516 121),Z4019⟩,⟨Z822,Z1751,Z2791,Z822⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1110 85),Z2019,(R u127 Z3260 127)⟩,⟨(R u1 Z408 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3661⟩,⟨Z596,Z1527,(R Z2615 u179 179),Z4050⟩,⟨Z923,Z1800,(R u127 Z2850 127),Z923⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1167 85),Z2049,Z3326⟩,⟨(R u14 Z470 14),(R (R Z1364 u28 28) u155 155),Z2409,Z3817⟩,⟨(R u14 Z676 14),(R u127 Z1592 127),Z2651,Z4106⟩,⟨(R Z962 u17 17),(R (R Z1843 u44 44) u164 164),Z2910,(R Z962 u17 17)⟩⟩,⟨⟨Z164,Z1201,(R u42 Z2135 42),Z3488⟩,⟨Z515,Z1422,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u14 Z790 14),Z1648,Z2679,(R (R Z4163 u62 62) u126 126)⟩,⟨(R (R Z1014 u28 28) u148 148),Z1905,(R u121 Z2936 121),(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1078 21),(R u37 Z1971 37),(R u121 Z3039 121)⟩,⟨(R u79 Z331 79),(R u57 Z1248 57),Z2254,Z3610⟩,⟨Z554,(R u85 Z1475 85),(R (R Z2562 u58 58) u178 178),Z4026⟩,⟨Z896,(R (R Z1763 u97 97) u106 106),(R (R Z2803 u117 117) u126 126),Z896⟩⟩,⟨⟨Z88,(R u21 Z1130 21),Z2026,(R u127 Z3298 127)⟩,⟨(R Z429 u137 137),Z1335,Z2329,Z3670⟩,⟨Z604,Z1553,Z2625,Z4058⟩,⟨Z928,Z1811,Z2863,Z928⟩⟩,⟨⟨Z149,Z1182,Z2055,Z3352⟩,⟨(R u42 Z474 42),Z1373,(R u79 Z2415 79),Z3825⟩,⟨(R u14 Z684 14),(R u127 (R u79 Z1599 79) 127),(R u60 Z2658 60),Z4124⟩,⟨Z971,Z1867,(R u57 Z2923 57),Z971⟩⟩,⟨⟨Z177,Z1216,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3496⟩,⟨Z522,Z1428,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3923⟩,⟨Z794,Z1656,Z2686,Z794⟩,⟨Z1036,(R u37 Z1910 37),(R u121 Z2940 121),Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1082 21),(R u101 Z1987 101),(R u57 Z3124 57)⟩,⟨(R Z376 u136 136),(R u121 Z1268 121),(R (R Z2270 u106 106) u124 124),Z3635⟩,⟨Z565,Z1500,Z2588,Z4034⟩,⟨Z901,Z1773,(R (R Z2830 u53 53) u63 63),Z901⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),Z2031,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u65 Z447 65),Z1339,(R u42 (R u14 Z2342 14) 42),Z3756⟩,⟨Z613,(R (R Z1579 u15 15) u63 63),Z2641,Z4069⟩,⟨Z941,Z1819,(R (R Z2885 u64 64) u184 184),Z941⟩⟩,⟨⟨Z155,Z1190,(R u57 (R u42 Z2067 42) 57),Z3375⟩,⟨(R u42 Z479 42),Z1384,(R u127 (R u79 Z2424 79) 127),Z3868⟩,⟨(R (R u14 Z692 14) u142 142),Z1620,Z2663,Z4134⟩,⟨(R Z983 u81 81),(R u37 Z1873 37),(R u57 Z2928 57),(R Z983 u81 81)⟩⟩,⟨⟨Z182,Z1221,(R (R Z2192 u44 44) u171 171),Z3505⟩,⟨(R Z534 u15 15),Z1437,Z2483,Z3930⟩,⟨(R Z802 u15 15),(R u42 Z1723 42),(R Z2697 u124 124),(R Z802 u15 15)⟩,⟨Z1040,(R u101 Z1933 101),(R u121 Z2944 121),Z1040⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1104 85),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨Z401,Z1288,Z2276,Z3644⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1511,Z2592,Z4042⟩,⟨(R Z908 u17 17),(R Z1788 u33 33),Z2839,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),Z2042,Z3321⟩,⟨(R u14 Z460 14),Z1355,Z2383,Z3774⟩,⟨Z617,(R u79 Z1585 79),Z2646,Z4075⟩,⟨Z946,Z1831,Z2906,Z946⟩⟩,⟨⟨Z160,Z1195,(R u121 Z2102 121),Z3427⟩,⟨(R (R Z508 u78 78) u106 106),Z1391,Z2435,Z3895⟩,⟨(R u79 Z775 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2667 60),Z4144⟩,⟨Z990,(R u101 Z1889 101),(R u121 Z2932 121),Z990⟩⟩,⟨⟨Z186,Z1225,Z2211,Z3522⟩,⟨Z542,(R Z1446 u124 124),Z2487,Z3936⟩,⟨(R u79 Z812 79),(R u42 Z1729 42),Z2765,(R u79 Z812 79)⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),(R u60 (R u57 Z3002 57) 60),(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1961 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z285,(R u57 Z1239 57),Z2220,Z3606⟩,⟨Z547,(R u21 Z1462 21),Z2541,Z4022⟩,⟨Z823,Z1754,Z2792,Z823⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1111 85),Z2020,(R u127 Z3261 127)⟩,⟨(R u1 Z414 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2296 37),Z3663⟩,⟨Z598,Z1537,(R Z2616 u179 179),Z4053⟩,⟨Z924,Z1801,Z2851,Z924⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1168 85),Z2051,Z3327⟩,⟨(R u14 Z471 14),(R (R Z1365 u28 28) u155 155),(R u127 Z2411 127),Z3821⟩,⟨(R u14 Z677 14),(R u127 (R u79 Z1595 79) 127),(R u60 Z2652 60),Z4107⟩,⟨Z967,(R (R Z1844 u44 44) u164 164),Z2911,Z967⟩⟩,⟨⟨Z172,Z1202,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3489⟩,⟨Z516,Z1423,(R (R Z2457 u44 44) u176 176),Z3914⟩,⟨(R u14 Z791 14),Z1653,Z2680,(R u14 Z791 14)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1906 37),(R u121 Z2937 121),(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1079 21),(R u37 Z1972 37),(R u121 Z3040 121)⟩,⟨(R u79 Z334 79),(R u57 Z1251 57),Z2256,Z3612⟩,⟨(R u79 Z556 79),(R u85 Z1481 85),(R (R Z2563 u58 58) u178 178),Z4027⟩,⟨Z897,Z1765,(R (R Z2804 u117 117) u126 126),Z897⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1131 21),Z2028,(R u127 Z3299 127)⟩,⟨(R u65 Z434 65),Z1336,(R u42 Z2330 42),Z3691⟩,⟨Z607,Z1554,Z2627,Z4061⟩,⟨Z929,(R Z1813 u97 97),(R (R Z2880 u64 64) u184 184),Z929⟩⟩,⟨⟨Z150,Z1187,Z2056,Z3353⟩,⟨(R u42 Z475 42),Z1375,(R u127 Z2416 127),Z3854⟩,⟨(R u14 Z687 14),Z1606,Z2659,Z4126⟩,⟨Z972,Z1868,(R u57 Z2925 57),Z972⟩⟩,⟨⟨Z178,Z1217,Z2170,Z3498⟩,⟨Z528,Z1431,Z2478,Z3924⟩,⟨Z795,Z1657,Z2689,Z795⟩,⟨Z1037,(R u37 Z1912 37),(R u121 Z2941 121),Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1083 21),(R u101 Z1996 101),(R (R (R Z3129 u53 53) u62 62) u63 63)⟩,⟨(R Z377 u136 136),(R u121 Z1271 121),(R (R Z2272 u106 106) u124 124),Z3639⟩,⟨Z566,Z1501,Z2589,Z4035⟩,⟨Z903,Z1774,(R (R Z2832 u53 53) u63 63),Z903⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),Z2032,Z3317⟩,⟨(R u65 Z450 65),Z1340,(R u42 (R u14 Z2347 14) 42),Z3765⟩,⟨Z614,Z1580,Z2642,Z4070⟩,⟨Z943,Z1821,Z2889,Z943⟩⟩,⟨⟨Z156,Z1191,(R u57 (R u42 Z2070 42) 57),Z3384⟩,⟨Z488,Z1388,(R u127 Z2425 127),Z3870⟩,⟨(R (R u14 Z695 14) u142 142),(R (R Z1627 u28 28) u160 160),(R u60 Z2664 60),Z4137⟩,⟨(R Z985 u81 81),(R u37 Z1875 37),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z985 u81 81)⟩⟩,⟨⟨Z183,Z1222,(R (R Z2193 u44 44) u171 171),Z3506⟩,⟨(R Z538 u15 15),(R Z1442 u124 124),Z2484,Z3931⟩,⟨(R u79 Z808 79),Z1724,(R Z2698 u124 124),(R u79 Z808 79)⟩,⟨Z1041,(R u101 Z1934 101),(R u121 Z2945 121),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1106 85),Z2011,(R u127 Z3252 127)⟩,⟨Z404,Z1305,(R u37 Z2278 37),Z3645⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u14 Z1512 14),Z2593,Z4043⟩,⟨Z920,Z1796,(R u127 Z2840 127),Z920⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1158 85),Z2043,Z3322⟩,⟨(R u42 Z463 42),Z1358,Z2387,Z3810⟩,⟨(R (R Z644 u5 5) u15 15),(R u127 Z1586 127),Z2647,(R (R Z4077 u62 62) u126 126)⟩,⟨Z954,Z1834,Z2907,Z954⟩⟩,⟨⟨Z161,Z1197,(R u121 Z2106 121),Z3428⟩,⟨(R (R Z510 u78 78) u106 106),Z1392,Z2437,Z3900⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2674,(R (R Z4146 u62 62) u126 126)⟩,⟨Z992,(R u101 Z1891 101),(R u121 Z2933 121),Z992⟩⟩,⟨⟨Z187,Z1226,Z2214,Z3524⟩,⟨(R u79 Z543 79),(R u21 Z1449 21),Z2488,(R (R Z3938 u62 62) u126 126)⟩,⟨(R u79 Z813 79),(R u42 Z1732 42),Z2766,(R u79 Z813 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1939 101),(R u60 (R u57 Z3003 57) 60),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
