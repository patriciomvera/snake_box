import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2058099 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716705222793) (lf 15906480325) (lf 3187075)) (node (lf 110512261111943) (lf 62125695639569) (lf 9076798002144061571222) (lf 3244363)) (node (lf 10256632912558071889926) (lf 8254890043) (lf 9003056068993060733092) (lf 15771828248)) (node (lf 303139) (lf 1630279) (lf 130307497500845) (lf 876608))) (node (node (lf 1409359877) (lf 1925293) (lf 8781650092566125265038) (lf 3211535)) (node (lf 13892706439) (lf 12550856883) (lf 14832853147) (lf 3195235)) (node (lf 14429905047) (lf 4094074925) (lf 131407143297191) (lf 917539)) (node (lf 95119098552453) (lf 127008023109831) (lf 508967238012370992) (lf 1925315))) (node (node (lf 1543577607) (lf 15906250925) (lf 114912724066449) (lf 3227943)) (node (lf 12013723795) (lf 9002857884217955877012) (lf 1576312652513886286) (lf 3219847)) (node (lf 7969822190145161576584) (lf 35738356162593) (lf 62129454227529) (lf 12080119860)) (node (lf 56628540137479) (lf 7969930299079227113608) (lf 2023603) (lf 1925204))) (node (node (lf 40133852209159) (lf 16040468655) (lf 46734747664404) (lf 3211583)) (node (lf 46732801155093) (lf 7010591510958326464662) (lf 1859683) (lf 9664552976)) (node (lf 999887088542466190) (lf 1613893) (lf 128108407095464) (lf 12214501430)) (node (lf 22542605918217) (lf 1794255) (lf 2023639) (lf 15301738596)))) (node (node (node (lf 286727) (lf 8560118005452542083208) (lf 1695823) (lf 3260675)) (node (lf 92919001325701) (lf 97318390276241) (lf 119311441666201) (lf 3211601)) (node (lf 100615582834835) (lf 4501284810151336230938) (lf 61029808365639) (lf 12214255651)) (node (lf 1351717) (lf 56630687899719) (lf 62129856897071) (lf 688195))) (node (node (lf 2483200005) (lf 128655344124076) (lf 62128917192783) (lf 3277079)) (node (lf 2951695233922430500872) (lf 1482805) (lf 53332555817045) (lf 3309933)) (node (lf 13745439023113) (lf 1564735) (lf 9076870068535266164902) (lf 11274838056)) (node (lf 125905424130181) (lf 1646665) (lf 1007715) (lf 117661166649416))) (node (node (lf 4764917767) (lf 12684992653) (lf 6107603027) (lf 3162411)) (node (lf 1220629) (lf 34638307680279) (lf 14967038159) (lf 83572547584016)) (node (lf 119859250946194) (lf 35738289143840) (lf 57731139051561) (lf 12080283700)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 1108019663920054450) (lf 126458199326806))) (node (node (lf 40133852209157) (lf 16040452239) (lf 531476438915366982) (lf 3178821)) (node (lf 46732801122309) (lf 9076653869361651826838) (lf 1053968771944571074) (lf 92369177608216)) (node (lf 1318945) (lf 46734143692805) (lf 876643) (lf 126456051843126)) (node (lf 468400752277372936) (lf 1053962173398220994) (lf 16577650871) (lf 917611)))) (node (node (node (lf 1204357) (lf 483373) (lf 6375989319) (lf 3350935)) (node (lf 110512261177481) (lf 3959857203) (lf 1794139) (lf 3342675)) (node (lf 14429659287) (lf 855787295844221082) (lf 4353927054535982596134) (lf 13422362659)) (node (lf 55528894308389) (lf 98530627489893313900199942) (lf 16040911023) (lf 786499))) (node (node (lf 11074084997) (lf 3288702989) (lf 62127843418129) (lf 3244321)) (node (lf 7674638256168252833928) (lf 32988905898004) (lf 6510321749) (lf 3260783)) (node (lf 17593863929864) (lf 1432179320012849198) (lf 57731273498697) (lf 117659019165736)) (node (lf 1026915284316102788) (lf 44535120437257) (lf 679987) (lf 13422649416))) (node (node (lf 13355786375) (lf 4228259887) (lf 102157552558725185994768402) (lf 3309867)) (node (lf 3556941843) (lf 531458844581576742) (lf 53332690051153) (lf 100065222246416)) (node (lf 6241394709) (lf 565315) (lf 7047028777) (lf 126455917625396)) (node (lf 127005875314855) (lf 745551) (lf 2023543) (lf 15301640288))) (node (node (lf 79790579942186610048679940) (lf 62125695688745) (lf 531476438915268630) (lf 3162439)) (node (lf 1237015) (lf 101717107875993) (lf 59930162274341) (lf 13087473688)) (node (lf 4362346513) (lf 97926681079912863791333380) (lf 1925347) (lf 548928)) (node (lf 101716705222823) (lf 7315529805) (lf 1941693) (lf 101716705222823)))) (node (node (node (lf 1597587) (lf 876603) (lf 14966989007) (lf 3293449)) (node (lf 1216014783430647814) (lf 92484965266054652776169490) (lf 8255168603) (lf 3277151)) (node (lf 12282159251) (lf 4094124085) (lf 131407277777095) (lf 15301640227)) (node (lf 88253503491431971867082756) (lf 127007486189767) (lf 62129856716849) (lf 15436636262))) (node (node (lf 11074183301) (lf 7315234853) (lf 62128917192721) (lf 3309861)) (node (lf 3422740499) (lf 6936804533563976614036) (lf 1826911) (lf 3252619)) (node (lf 6789122479188201341064) (lf 1564855) (lf 62129454243881) (lf 11275165736)) (node (lf 30239321546759) (lf 468418346611146760) (lf 2007251) (lf 786516))) (node (node (lf 13356032135) (lf 4228243471) (lf 981902380672499858) (lf 3227955)) (node (lf 3556974613) (lf 105015777091751) (lf 436900847076114464) (lf 9664364560)) (node (lf 270233571573268492) (lf 1614019) (lf 128108474212521) (lf 12214337590)) (node (lf 819750800968704134) (lf 1695949) (lf 7986798679) (lf 917600))) (node (node (lf 84122371432583) (lf 62125695672361) (lf 118211661586583) (lf 3293511)) (node (lf 47830433718279) (lf 101716906541208) (lf 486445941139210276) (lf 10201333784)) (node (lf 53330676293657) (lf 125907571875973) (lf 13429734148749316948012) (lf 14362001472)) (node (lf 101716705222821) (lf 7315628109) (lf 1827007) (lf 101716705222821))))) (node (node (node (node (lf 155653) (lf 128105521225897) (lf 15906611405) (lf 3195139)) (node (lf 84122371432581) (lf 62126769446929) (lf 9076770979996205891734) (lf 3293515)) (node (lf 10256777027746147745798) (lf 4228341811) (lf 9003074083391570215076) (lf 10201464856)) (node (lf 319523) (lf 47834058006599) (lf 15906480301) (lf 1925184))) (node (node (lf 2483101701) (lf 1532079) (lf 1712209) (lf 3244303)) (node (lf 927837190414786694) (lf 12282388627) (lf 14698569883) (lf 3309923)) (node (lf 118209782145159) (lf 12685107381) (lf 9076870068535266394310) (lf 98967321215016)) (node (lf 125905692598437) (lf 127008023044231) (lf 508966138500743216) (lf 917571))) (node (node (lf 2617319431) (lf 12684992677) (lf 114912791199944) (lf 3260711)) (node (lf 14161207443) (lf 9002857885867424645268) (lf 1576312102422495310) (lf 3277179)) (node (lf 7969822190145161560200) (lf 35738221944865) (lf 62129454227497) (lf 12080144436)) (node (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 1859795) (lf 917588))) (node (node (lf 40134925950983) (lf 12819226791) (lf 50583239688212) (lf 3277119)) (node (lf 3556941829) (lf 9076653869361651925158) (lf 6913040483) (lf 15771762704)) (node (lf 999903581619568790) (lf 46734412161093) (lf 1925227) (lf 117659958689846)) (node (lf 26940786647049) (lf 1925327) (lf 2023607) (lf 15435915366)))) (node (node (node (lf 286739) (lf 8560118009301034123400) (lf 5436465223) (lf 3293443)) (node (lf 110511187370117) (lf 97318457409704) (lf 14564376776) (lf 3244369)) (node (lf 118207768879251) (lf 12819341499) (lf 56631493189671) (lf 524323)) (node (lf 29140078370853) (lf 47833655336967) (lf 13503521126143666798638) (lf 1597524))) (node (node (lf 4630683653) (lf 1417261) (lf 53331750395977) (lf 3293463)) (node (lf 6493974569610265067656) (lf 32988906012708) (lf 6510321755) (lf 3342701)) (node (lf 17593863946260) (lf 35738356244535) (lf 9076870067985174806694) (lf 13087604776)) (node (lf 125906229502117) (lf 44535120453701) (lf 1007667) (lf 13422559304))) (node (node (lf 4765048839) (lf 15906349229) (lf 5704933395) (lf 3195179)) (node (lf 1677893651) (lf 30239992635415) (lf 14967038159) (lf 9663963152)) (node (lf 2214813717) (lf 35738289045536) (lf 7584161865) (lf 117659824472116)) (node (lf 96218610196615) (lf 647245) (lf 2007269) (lf 14362173526))) (node (node (lf 22541666230281) (lf 1450033) (lf 423386199232135190) (lf 3227973)) (node (lf 99516071190675) (lf 9076653868811560468630) (lf 1876069) (lf 98966247473176)) (node (lf 2214797329) (lf 55531042086981) (lf 1007723) (lf 12214689846)) (node (lf 468400752277356552) (lf 1679437) (lf 8255135803) (lf 1925232)))) (node (node (node (lf 1597573) (lf 876589) (lf 7449731143) (lf 3178761)) (node (lf 110512261243017) (lf 3557187603) (lf 6376104027) (lf 3162463)) (node (lf 100615582834823) (lf 1548349) (lf 4353900032388126785574) (lf 688163)) (node (lf 55528088969221) (lf 98531217785703672605851654) (lf 1076488969238724782) (lf 1597536))) (node (node (lf 13221568645) (lf 7315267629) (lf 62128917192777) (lf 3178789)) (node (lf 1204243) (lf 101716973740181) (lf 6510321741) (lf 3285391)) (node (lf 88520954929301) (lf 12819325111) (lf 57731273498665) (lf 11275075624)) (node (lf 1368103) (lf 468418346611163204) (lf 549504032302579762) (lf 15772221512))) (node (node (lf 11208351879) (lf 7449485359) (lf 14698602707) (lf 3326251)) (node (lf 5704425491) (lf 531458844581576726) (lf 53332690051105) (lf 9664200720)) (node (lf 6241624097) (lf 581699) (lf 128108608659657) (lf 12080472116)) (node (lf 127004935774343) (lf 876623) (lf 974951) (lf 15435874400))) (node (node (lf 79791760533807327459983364) (lf 62126769446959) (lf 119311441748167) (lf 3211591)) (node (lf 30238247673875) (lf 101716973658265) (lf 486445941139456068) (lf 109961363914776)) (node (lf 6509830161) (lf 97926681115943859833552900) (lf 1941613) (lf 1597504)) (node (lf 97318121824393) (lf 6241755205) (lf 134156258083004) (lf 97318121824393)))) (node (node (node (lf 106662426886276) (lf 10994736881380318609442) (lf 14966972615) (lf 3326217)) (node (lf 9731956871) (lf 12282405043) (lf 6376087579) (lf 3293535)) (node (lf 118209782145171) (lf 35738221977645) (lf 131407277777063) (lf 15435874339)) (node (lf 88255274378863047984037892) (lf 127008023060679) (lf 62129722499121) (lf 876611))) (node (node (lf 13221666949) (lf 7315365933) (lf 101553310987325458780586000) (lf 3326245)) (node (lf 10134659219) (lf 9002857885867424759972) (lf 53332690034775) (lf 3162491)) (node (lf 7969714099905612644488) (lf 1564847) (lf 7047274569) (lf 15771959336)) (node (lf 56628540153895) (lf 119310502125765) (lf 2007219) (lf 15301640276))) (node (node (lf 7305658333200028598407) (lf 7449600047) (lf 51132995510293) (lf 3277107)) (node (lf 5704458261) (lf 105015642841239) (lf 53332622934048) (lf 117657408552976)) (node (lf 414348759649124364) (lf 1630403) (lf 128108541542600) (lf 12214362166)) (node (lf 1035923583082487942) (lf 1679555) (lf 7986798647) (lf 126459138850916))) (node (node (lf 92918464454791) (lf 62126769446957) (lf 122609976533143) (lf 3342663)) (node (lf 47832447000599) (lf 1531963) (lf 9003074085041039229124) (lf 125354526933016)) (node (lf 53330676293649) (lf 125907840311429) (lf 13429720636300764741676) (lf 786496)) (node (lf 97318121808009) (lf 14027432133) (lf 16040845503) (lf 97318121808009))))) (node (node (node (node (lf 548869) (lf 6789194545579406164104) (lf 14832738445) (lf 3227907)) (node (lf 92918464454789) (lf 91882494649641645491191824) (lf 9076798002144061472918) (lf 3342667)) (node (lf 10256777044238822162438) (lf 8254906427) (lf 9003074085041038983332) (lf 11274616867)) (node (lf 417827) (lf 56630151028807) (lf 1957999) (lf 917568))) (node (node (lf 4630585349) (lf 1925295) (lf 53331750412361) (lf 3293455)) (node (lf 1771031555610981269512) (lf 12550824083) (lf 999920078253867162) (lf 3342691)) (node (lf 1253401) (lf 12685058221) (lf 9076870068535266394278) (lf 100066832859176)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 974931) (lf 1597552))) (node (node (lf 4764803079) (lf 11611185293) (lf 1728595) (lf 3309863)) (node (lf 12013756563) (lf 1499191) (lf 14967070935) (lf 3309947)) (node (lf 1270064576834265106) (lf 292768064666468384) (lf 7047258185) (lf 13087703092)) (node (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 1859763) (lf 14362083414))) (node (node (lf 13745036271621) (lf 16040452263) (lf 1761367) (lf 3326271)) (node (lf 5704425477) (lf 9076653869361651925142) (lf 106993846205060452603936802) (lf 9664593936)) (node (lf 999903581619536014) (lf 55530505183301) (lf 893035) (lf 12214599734)) (node (lf 468400752277372964) (lf 1794243) (lf 16577781975) (lf 15772467302)))) (node (node (node (lf 9518817198302440767492) (lf 8560118009301034107016) (lf 6376005711) (lf 3318163)) (node (lf 92919001391241) (lf 1466419) (lf 14564376728) (lf 3293521)) (node (lf 10268893319) (lf 12819325083) (lf 61029808136231) (lf 548899)) (node (lf 55528357437477) (lf 56630687948871) (lf 13503516619794991923246) (lf 14362001475))) (node (node (lf 4630814725) (lf 3288703013) (lf 62127843418185) (lf 3326231)) (node (lf 7674638247921714299016) (lf 32988906012692) (lf 6241869909) (lf 3211631)) (node (lf 13745371906056) (lf 35738356211759) (lf 1908841) (lf 109962437656616)) (node (lf 125906229436549) (lf 40136939708425) (lf 811091) (lf 125357748158536))) (node (node (lf 10134560903) (lf 1433647) (lf 6107619411) (lf 3244331)) (node (lf 29138736029715) (lf 34638307581975) (lf 1827031) (lf 92368640737296)) (node (lf 4093861909) (lf 35738154827808) (lf 7584161833) (lf 12080382004)) (node (lf 127005338443943) (lf 745549) (lf 2007221) (lf 15772336214))) (node (node (lf 40134926016521) (lf 35737416622121) (lf 531476438915366934) (lf 3293509)) (node (lf 99516071190661) (lf 101717107974313) (lf 59930162520133) (lf 100065759117336)) (node (lf 4362346521) (lf 55531042021381) (lf 1941739) (lf 15772074038)) (node (lf 97318121824421) (lf 5436448837) (lf 1702428286225432634) (lf 97318121824421)))) (node (node (node (lf 1204359) (lf 483375) (lf 7449862223) (lf 3211529)) (node (lf 9887797121270329483268) (lf 3959873587) (lf 8255152219) (lf 3211615)) (node (lf 118207768879239) (lf 35738222026805) (lf 4353927054535982366758) (lf 14362001443)) (node (lf 55528894341157) (lf 98531217821735768159698950) (lf 62129856946257) (lf 15301640259))) (node (node (lf 10000375941) (lf 4094009381) (lf 53331750363153) (lf 3195173)) (node (lf 1543675923) (lf 99517816152213) (lf 6241820749) (lf 3309935)) (node (lf 119309428007063) (lf 1564859) (lf 7584161895) (lf 125355600674856)) (node (lf 30239724216359) (lf 468414498119122952) (lf 2023669) (lf 13422690376))) (node (node (lf 11208417415) (lf 4228243495) (lf 14430134419) (lf 3178801)) (node (lf 46732801122323) (lf 531454995955236886) (lf 53332689952801) (lf 13087408144)) (node (lf 4093812749) (lf 680003) (lf 128108608659625) (lf 15772057652)) (node (lf 127005875364007) (lf 876635) (lf 974935) (lf 876640))) (node (node (lf 79791760605864921497911300) (lf 35737416605737) (lf 122609976631495) (lf 3227975)) (node (lf 47830433718291) (lf 101717040857240) (lf 486445941139456036) (lf 10201235480)) (node (lf 6510092321) (lf 125907840344261) (lf 62129722662989) (lf 13422362688)) (node (lf 128104984289447) (lf 7315497029) (lf 1958111) (lf 128104984289447)))) (node (node (node (lf 1089541) (lf 1433773) (lf 16040714439) (lf 3195149)) (node (lf 13892722831) (lf 12550840499) (lf 8255135771) (lf 3318163)) (node (lf 12282159239) (lf 4362575925) (lf 128108608413863) (lf 876579)) (node (lf 88255274414894044026257412) (lf 118210990497927) (lf 508967238281003088) (lf 1925187))) (node (node (lf 13221798021) (lf 11879686309) (lf 101553901283135817486237712) (lf 3162407)) (node (lf 10403094675) (lf 9002857885867424759956) (lf 53332690001999) (lf 3187075)) (node (lf 7969822190145161576596) (lf 35738356260913) (lf 7047274537) (lf 11275206696)) (node (lf 56627600613383) (lf 128107668906183) (lf 2023651) (lf 15435874388))) (node (node (lf 1122313) (lf 11879702695) (lf 50583239802948) (lf 3309875)) (node (lf 29138736029701) (lf 100617327796375) (lf 53332622835744) (lf 9664462864)) (node (lf 414364153214615564) (lf 1728707) (lf 128108541542568) (lf 13087719478)) (node (lf 1384489) (lf 1925325) (lf 7986667575) (lf 15301697636))) (node (node (lf 92919001325703) (lf 35737416572945) (lf 9076798002144061571270) (lf 3162443)) (node (lf 47832446984211) (lf 4228358203) (lf 9003074085041039229092) (lf 126454038577176)) (node (lf 10625756967207516176400) (lf 918844288368394372) (lf 15906676941) (lf 15301640256)) (node (lf 128104984289445) (lf 14027432077) (lf 135255903944894) (lf 128104984289445))))) (node (node (node (node (lf 155655) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 3252619)) (node (lf 110510650499205) (lf 97318524493969) (lf 9076798001593970114710) (lf 3178833)) (node (lf 10268893331) (lf 8254873627) (lf 1892455) (lf 12080021539)) (node (lf 811043) (lf 43435608825863) (lf 62129856897103) (lf 13423370312))) (node (node (lf 4630618117) (lf 1925307) (lf 62127843434569) (lf 3211543)) (node (lf 2951623176328392572936) (lf 837769598330101906) (lf 1810525) (lf 3178861)) (node (lf 18143619768341) (lf 103916332548268) (lf 9076843046387410583718) (lf 11274813480)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 974899) (lf 13422461000))) (node (node (lf 2617434119) (lf 15906218149) (lf 5839167571) (lf 3326247)) (node (lf 14161240211) (lf 34638307680295) (lf 1827035) (lf 3342715)) (node (lf 12550627475) (lf 35738289143856) (lf 7047258153) (lf 109963242962996)) (node (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 1728691) (lf 125358687682646))) (node (node (lf 22541666164741) (lf 16040583343) (lf 52232641372183) (lf 3350935)) (node (lf 5704687637) (lf 9076626847213796245654) (lf 15504023779) (lf 10200834072)) (node (lf 999903581216882830) (lf 55531042054213) (lf 909419) (lf 125356540198966)) (node (lf 468396903785332744) (lf 1925339) (lf 16577781943) (lf 15435956326)))) (node (node (node (lf 1106053) (lf 385069) (lf 7449747535) (lf 3326211)) (node (lf 110511187435657) (lf 3691421747) (lf 14564262040) (lf 3342673)) (node (lf 12282175639) (lf 12550824091) (lf 4353927054535982596166) (lf 1597475)) (node (lf 29139809902597) (lf 56630687883271) (lf 16040911055) (lf 14362894422))) (node (node (lf 10000343173) (lf 4094042157) (lf 62128917192781) (lf 3244315)) (node (lf 7674638256168252850312) (lf 29140413874196) (lf 53332555767885) (lf 3244399)) (node (lf 17593863946248) (lf 1432179870104240174) (lf 7047274597) (lf 11274977320)) (node (lf 810742502202318980) (lf 44535120453641) (lf 811059) (lf 126457259802696))) (node (node (lf 11208302727) (lf 3288719399) (lf 5839151123) (lf 3260715)) (node (lf 46730922074131) (lf 279253416822489110) (lf 1827023) (lf 98965710602256)) (node (lf 4093911061) (lf 1597507) (lf 62129453998121) (lf 125356405981236)) (node (lf 100616656707719) (lf 876621) (lf 16443547829) (lf 14362214486))) (node (node (lf 40134926082057) (lf 26941189333009) (lf 531472590289027094) (lf 3342661)) (node (lf 83572884127876) (lf 101717107974297) (lf 55531981545509) (lf 10201071640)) (node (lf 6509830169) (lf 97926090784102505085681668) (lf 1958123) (lf 12214730806)) (node (lf 128104447402149) (lf 6241787981) (lf 1941725) (lf 128104447402149)))) (node (node (node (lf 1597575) (lf 876591) (lf 4058707078566841466894) (lf 3227913)) (node (lf 1215997189231337478) (lf 3691405331) (lf 6376087635) (lf 3244383)) (node (lf 118209782161559) (lf 4362575931) (lf 128108608643271) (lf 786467)) (node (lf 55528894275589) (lf 118211393167559) (lf 62129856946225) (lf 15435874371))) (node (node (lf 11074117765) (lf 3020201997) (lf 62127843385361) (lf 3227941)) (node (lf 3422724115) (lf 134702322458773) (lf 14832845004) (lf 3342703)) (node (lf 119307817394313) (lf 12819292335) (lf 62129454243913) (lf 126455112319016)) (node (lf 56628003282983) (lf 468418346611163144) (lf 2007267) (lf 14362001492))) (node (node (lf 13355901063) (lf 7449468967) (lf 14698569875) (lf 3309873)) (node (lf 1677893637) (lf 531458844581478422) (lf 53332622934096) (lf 109960827043856)) (node (lf 6241624085) (lf 811075) (lf 128108608430249) (lf 12080513076)) (node (lf 127005875298439) (lf 12175328519692063703106) (lf 974903) (lf 1925216))) (node (node (lf 79791760605869319544422404) (lf 26941055115281) (lf 122609976631447) (lf 3260743)) (node (lf 30238247673863) (lf 101717040758936) (lf 468429893160960036) (lf 117657945423896)) (node (lf 35736342700049) (lf 112713432342661) (lf 62129722662957) (lf 688192)) (node (lf 128105521160359) (lf 5167947789) (lf 1958079) (lf 128105521160359)))) (node (node (node (lf 872488965) (lf 1532077) (lf 16040714383) (lf 3293453)) (node (lf 11745222791) (lf 12148170899) (lf 4501428942933745877018) (lf 3162467)) (node (lf 14429642887) (lf 4362575917) (lf 131407143526599) (lf 1925155)) (node (lf 99517413531813) (lf 127007083520135) (lf 508967238281003056) (lf 1597547))) (node (node (lf 1105927) (lf 12685025453) (lf 114912858284177) (lf 3211559)) (node (lf 14161191059) (lf 9002839869819446395028) (lf 1576312652513886294) (lf 3195259)) (node (lf 7969822186296669536392) (lf 35738356260897) (lf 7584161893) (lf 100067638165556)) (node (lf 56628540203047) (lf 128107668906181) (lf 2023635) (lf 876628))) (node (node (lf 22541666164743) (lf 12819243183) (lf 50583239802900) (lf 3162431)) (node (lf 46730922074117) (lf 105015642742935) (lf 53332488618016) (lf 126453501706256)) (node (lf 414364153214566412) (lf 1859779) (lf 128108541313192) (lf 109963377180726)) (node (lf 26940786663461) (lf 1695939) (lf 2023655) (lf 15772450916))) (node (node (lf 110511187370119) (lf 62126769446953) (lf 8191327264458147414166) (lf 3195211)) (node (lf 47832446984199) (lf 4094124083) (lf 8707908163813707907236) (lf 10201423896)) (node (lf 10805780625) (lf 1026932878448541828) (lf 15906676909) (lf 15435874368)) (node (lf 128104447385737) (lf 14832738501) (lf 3162371) (lf 128104447385737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a22f6c56b0bd9 0x1dba3f6c38d097a 0xba23f7c7690a6a 0xb0a170c2e10b82) (w 0xb9215cc2b90b76 0x111c23642c38536 0x1fc62ab83c285d3 0x11ae23885a508d5)) (q (w 0xa3c238c0e10559 0x1784264847c8fe7 0x1fde070812a8feb 0x13fe27f85b70a09) (w 0x1492051c2690145 0x4aa282c5c10b8a 0x16c423647f981f6 0xa3c16947fb8b4e))) (q (q (w 0x1ffe223845e8ffb 0x444400c5e10901 0x41c086801a9007 0x11fc2df8484900b) (w 0x121606c82ac88ff 0x1c9a321c6b30c85 0x138c287480785e6 0x202e360867e9013)) (q (w 0x404c83d70c42 0x14d42d04005800a 0x1eac24487c48c43 0x203e19c82e0901b) (w 0xb92408c5ad09ed 0x13ea409c5e30672 0xbc43ac48158ab2 0x74429348178e4e)))) (q (q (q (w 0x149a40cc39b0bca 0xc1c0a2481b8736 0x204c3ac4307893a 0x20761cd8482893b) (w 0x8a240fc8070ddd 0x20860cf81a70fbe 0x16a411c39d08fd 0x189c080482583a6)) (q (w 0x209e14782ae8c4f 0x20a625385730be5 0x1d02306c60d0c55 0x1a74341462b900e) (w 0x201e10d83d70ca2 0x194a415c39d0035 0xb92329c21b0c22 0xca41a5482d8bc6))) (q (q (w 0x200e2668802905f 0x20c639182f10e7d 0x20c417982ef0e49 0xf141fd83c69063) (w 0x18b6308862c87f7 0x1daa419c23d0451 0x118241ac73905e2 0x14fc37d4837888e)) (q (w 0xccc11448398e06 0x20ae1ad882a9077 0x20f62df85c705cd 0x118241fc5e305cd) (w 0x194410d48418b62 0x4443c788048ca3 0x210e047813a900b 0xab2422c2830699))))) (q (q (q (q (w 0x6240f248478b62 0x212e35c86049093 0x8a2426c00d0c9a 0x1a02427c323064a) (w 0x212e1eb800d1096 0x1a02428c28f0555 0xa7411448538d72 0x215e2be84fa90ab)) (q (w 0x172242cc57d09f9 0xa3c168485b854a 0x183e308860e90bb 0x184622e85ad09e5) (w 0x13ea42fc2a10b91 0x218e22e886186c2 0x150e2a1819103c9 0x117a432c2a10451))) (q (q (w 0x1dd2433c4b101ce 0x11a2434c77d06ce 0x137a435c4470bba 0xd9c22e486d8866) (w 0x21c621184de90df 0x181630386050019 0x181e15785b108bd 0x1d3a439c4530b91)) (q (w 0x4aa43ac74706ce 0xd9c3af487781e2 0xa6c15d48798ece 0x21f60e6822890f7) (w 0x21fe219854f076d 0x1eb2440c0e1104d 0x86a441c36d06d2 0xd84280484d909a)))) (q (q (q (w 0x193410d48858312 0x221e2d782d08c9b 0x17f2340c68107ad 0x15041d948898972) (w 0x2236219888b86ce 0xaf2447c45510b5 0x38415742438486 0xa9e06282a69123)) (q (w 0x224e21984390dad 0x118244ac57f09f9 0x12bc22e489786c2 0x18042ff800c9133) (w 0x1806258845e8bff 0x11ba44dc4b109b5 0x172244ec5dd01f6 0x12e426d489f88ae))) (q (q (w 0x228e1b0845c9143 0xb3a452c0f7025d 0x4c2167c2d70b4e 0xa3c16a42d780d2) (w 0x229e05e81488b4f 0x4c2454c3390bf9 0xcd42fe48ab81ba 0x22be2238866915b)) (q (w 0x1722458c0e70559 0x202c34a48b3861e 0x1162405c4c307ae 0x15cc27e48b58186) (w 0x22e622a85c8916f 0x22ee15785af09e9 0x22f6037854f03d1 0x172245fc06f03d1)))))) (q (q (q (q (q (w 0xf9c2b887a1116a 0x23062d6850e916b 0x120a461c5910451 0x23162f4811b08aa) (w 0x231e1b3881108c1 0x1272464c0c90579 0x164173449d81e2 0x62415c48cb80ae)) (q (w 0x233e2d68512919b 0xafa468c4e70a49 0x234e07681430062 0x23562c283810a55) (w 0x144a467c8cf08dd 0xc415c48d78702 0x14842fe48d9805e 0x233606488cc91b7))) (q (q (w 0x23762a8853d0f5d 0x98c16f805503b1 0x237e1c4846e85bf 0xba212fc25f1065) (w 0x171415d48338baa 0x177c29348e18b6e 0x16dc2e282be91c7 0x183e307800c91cb)) (q (w 0xee2473c5df0a49 0x151c3f048e980da 0x75c17345478a9a 0x20ee19b883a91d7) (w 0x23b62e781ad057d 0xb9a477c26505c5 0x98e14d82c304c6 0xafa478c4e30a21)))) (q (q (q (w 0x16142fe42438486 0x20ec16148f38652 0x23de271851291eb 0x8f414548f98712) (w 0x23d62f188f4847b 0x108247cc5d911f1 0x3c077409d813a 0x214c3354421802a)) (q (w 0x1ed2335c37107ae 0x204a429c5510a9a 0x6c247dc29b021e 0x28a0d8c037048a) (w 0x15bc2c940a3883e 0xe9e1ad83a68b27 0xe92274c35f09d1 0xd7422c43a586b6))) (q (q (w 0xdfe1ac837e88b3 0xa9a1bec35906f9 0xbbc47d42a7861e 0x15ee2b2857a861f) (w 0x70a2bcc5650af1 0x60c0e341c38306 0x7160c181c4838f 0x114214cc1850531)) (q (w 0xd441b9445186aa 0xdc61a8837086e7 0xe521c8c3530721 0xd4c1c9439586a6) (w 0x6660c081988727 0xdba2c5c5670b15 0x159c2c6436f86a2 0x13962b484e48b1b))))) (q (q (q (q (w 0x6720cdc1810335 0x172c42c419d8302 0x22562e5889490b3 0x1fb247cc53111f1) (w 0x3ec24e47ed8bb2 0x23ee2ec8514893b 0x3246fc5d911bd 0x180c006460b8c16)) (q (w 0x36304800c8c07 0x86a304c6490435 0x193c10d46498c96 0x192e32c82988437) (w 0xa62327c65b0531 0x19f41eb42998cba 0x196e33f83d68cb3 0xf5a32ec68307ad))) (q (q (w 0x1a4422843d78d0a 0x19f635284e488a3 0x139233fc6a109c9 0x1a7c27246838d46) (w 0x1a1636185ec89cb 0x17b2348c6c70bd9 0x1b142f6469f8d7e 0x17b635d85ec8d43)) (q (w 0x18f232fc6bd0cbd 0x1af4338463d8d7a 0x1a4e35e86928ce3 0x1962304c6bd0c11) (w 0x1af427246598d7a 0x17b635e85ec89cb 0x18d230ec6c10c39 0x1b0430146358d82)))) (q (q (q (w 0x192636086488c07 0x19fa32dc6c10cb5 0x1b0434f467f8d82 0x185e35c86168d3f) (w 0x190231bc6b90c6d 0x1ae433a46418d72 0x192e35c864a8ceb 0x19da351c6b30d61)) (q (w 0x1acc00646778d66 0x86e359821a801b 0x187a30cc69d0c31 0x1a74312461f8d3a) (w 0x19b634e866c8c4b 0x1a3233cc69d0cf1 0x1a7434d468d8d3a 0x182e34e860a8d37))) (q (q (w 0x199232ec69d0cb9 0x199c31d46658cce 0x191e33386468c77 0x6a30dc6670c35) (w 0xf7c00d46678f42 0xd761ae801a87bf 0x6a1acc3590035 0x1e7c00d469d8e1e)) (q (w 0xd3e1a7801a8d4b 0x6a1adc35b0035 0xf6c00d435f86be 0xf961f2801a87b7) (w 0x6a358c72b0035 0x1e2c00d46b38f0e 0x1aee3b9801a8d73 0x6a35ec7a50035))))))) (q (q (q (q (q (q (w 0x1d7400d46bf8f1e 0x1b0e3cc801a8d83 0x6a362c6f10035 0x1d1400d46c78f26) (w 0x6e36a801a8de3 0xfa200cc01907d1 0x5c1f440138026 0xfa60c3867c802f)) (q (w 0x139233ec1870d05 0x61c33f44e5830e 0x1a0e0c888ba8cff 0x1b5614982911099) (w 0x744387c5e70a4d 0x1d1614782ac8e57 0x1d760d3829f057d 0xd323b9c83b1059))) (q (q (w 0xfd44034787863a 0x13d427b85650466 0x113c1c586048f17 0xd2a235c46d08d6) (w 0x69415f478f8506 0x1d3a3c9c5cd0536 0x1dba3ccc7570a7e 0x1eb23cfc7670a7e)) (q (w 0x1f0a3d0c53f0a96 0x1f9a3d2c7bb0a7e 0x149245dc52f0a7e 0x5e443648fd83a2) (w 0xe601c82ba90db 0x23fe22584491095 0x4c2480c4330771 0x3cc426490381b6)))) (q (q (q (w 0x10bc26f4905865a 0xae40c484f6920f 0x118c22e80c90b5a 0x242e02f88fe9213) (w 0x2132486c8410559 0x1d82487c1b7037a 0x17c07882c3120a 0x1c4c098812b00ce)) (q (w 0x241619487bf0f12 0xb8c0c481b303c9 0x1812488c29b10f6 0x32c06b81eb00be) (w 0x193406482b90312 0x16142cf8577120a 0x1d8419684cd0bfa 0xbf42f083131222))) (q (q (w 0x9fc1a5834d0652 0x1e2438985cd02f2 0x17405849058f7e 0x7740c481b103d6) (w 0x244607986048363 0x1dda489c39b090d 0x24163d287bb120a 0x2456214842f07ad)) (q (w 0x23c248bc0d70261 0x18a408249198376 0x1ae40598105801a 0x2bc175803500a6) (w 0x19c02f80f10162 0x324098812b00ba 0x10e436c81b10582 0x5e43c487130846))))) (q (q (q (q (w 0x17a4162832904fe 0x168a01ac29b0f6e 0xcc2029c4df1052 0x2c617e86490cc2) (w 0x17cc0b184a1114d 0x90416084cd0242 0x934145823d043e 0x2ce14d83290b9a)) (q (w 0x17f417584770b91 0x98412e81b189c2 0x15dc0c6828b09ea 0xd405980b10456) (w 0xb142f4829b00a6 0xd2c17b834d0652 0x4943bb817904fe 0x1c4c3dd85cd03ba))) (q (q (w 0x1edc48287a50f7e 0xf0c01d80ee806b 0xbac243851b08aa 0x484160839b0bfa) (w 0x62402e87bd099a 0x96c0f281e911e2 0xca414d85e904aa 0x16140d981b08167)) (q (w 0x6342cf81e509ea 0xdfa077c5e90aee 0x146c1e1803b07fe 0x17cc2fe82eb0736) (w 0x133409087bd0582 0x174c0c4805d0ae6 0x2cc0f281e90b3e 0x3bc058825504b6)))) (q (q (q (w 0xca421184330f4e 0x9fc1a58053069a 0x1ddc16285e90536 0x49401a816905ee) (w 0x1c4c3dd85cd03ba 0x1edc48287a50f7e 0x4bc16681e8806b 0x2ce13f834c8163)) (q (w 0xd4189877702de 0x15942b3859e806b 0x60c0c081e481df 0x8f606d845e8363) (w 0xd541a880db08c1 0x117c033890a88ef 0x146e25880db0262 0x198632e86a90af5))) (q (q (w 0x37c06780f70c1d 0x4aa453c131025e 0x183a482c0f3019e 0x2414453806700be) (w 0x241614b82d2914f 0x12a422e491b81e6 0x247e0e381e4923b 0xb2c490c4ef0b65)) (q (w 0x248e09781eb03d2 0xa342cf84ed0b65 0xdc42fe82bd0b0a 0x117425c84990192) (w 0x245425484db08be 0x10cc45388ff0cde 0x13da492c42f0852 0xd5c3ca8461119a)))))) (q (q (q (q (q (w 0x2492466c35506a2 0xa3416983290b82 0x248c15e805f0252 0x126406480df06e2) (w 0x112426d845f08ba 0x229c33789150952 0xb142eb82f7119a 0x10cc2a681dd024a)) (q (w 0x13342fe42f7885e 0xb02491c585119b 0xa6c06489258312 0x1e543ad846109ee) (w 0x1d6e1aa835106ae 0x1e56214842f0a35 0x5bc2e680530eb6 0x24a625484da924f))) (q (q (w 0x5bc02982f7124d 0xd407781b10b9a 0x12bc48342f78a9a 0x249e18f834c920f) (w 0x1fd2495c1bb0a25 0x32c30547f5872e 0x146c21484de925b 0x1aea497c9070962)) (q (w 0x24c600980170032 0x3bc3b8892f0069 0xc4c2a6834d0362 0xee217bc2f702de) (w 0x117a499c06f06ce 0x167249ac5f3094e 0x12c426f49378ae6 0x1c2c3c0892e9273)))) (q (q (q (w 0x153413f85cd0eb6 0x15942b3859c8eb7 0x61c27a8718925f 0x10542ce493b8302) (w 0x12a42f983d70ae6 0x137c26e84a7095e 0x1c2c3c088a70f2a 0x153413f85cd08ee)) (q (w 0x5bc01a82f70eb6 0xfdc214890a88ef 0x4c422f8463003e 0x12c406d815f09be) (w 0xc4c3b8870b0f02 0x9fc01a816f08ee 0x3dc488403585ee 0x11de08f882285ef))) (q (q (w 0xbf4197821b0cc5 0x1e562e988088eb7 0x11fa411c2950b65 0x17842fe490b8996) (w 0xd541a8845c9223 0x60c02385fe927b 0x33c278812f03ce 0x117c22e806b01be)) (q (w 0x19643468449087a 0x10342bc86a70d52 0x24f426f84db07e2 0x8cc0b7868d8aca) (w 0x32409846a98752 0xa6c0c481e30582 0x85c2b4876b0f16 0x1a3c32d88a70432))))) (q (q (q (q (w 0xa6c492468f8d12 0x229c023875903ce 0x32406783d70c1e 0x9f4098812f0f02) (w 0x1a3e347843d00d6 0x84c04a80db02bd 0x10f4344861d0cb6 0x1876035890282bf)) (q (w 0x24f4347831302bd 0xf5428d415f8c3a 0x137c26d840d02be 0xea449e85cd02de) (w 0x18441b6836b1276 0x15e20afc0350d52 0xfc428dc6590d4e 0x21ba30ec5650466))) (q (q (w 0x8cc30e868d0892 0x137c26d840d127a 0x18441b387b48c3b 0xd40af816f0c3a) (w 0x146e2b2851a82bf 0x182432a461d8466 0xd43e14655850a 0x13d20afc15f0d13)) (q (w 0x994427468d8ad2 0x93c167468f8ade 0x138c2d946a984a2 0x24960248512914f) (w 0x24fe129824f11e1 0x250603380df0261 0x23fa4a1c4e309e9 0x24f422f846306d6)))) (q (q (q (w 0x251e20a850e928b 0x11c49249498822 0x252e19482d0924b 0x13ca197c305065d) (w 0x213c160494d89c6 0x6cc0f3494f8b9a 0xfcc1fc84f892a3 0x1a04065860492a7)) (q (w 0x255e09082ea92ab 0x1f0a4acc39b0a45 0x138c492495b8962 0xd44ad495d8ba6) (w 0x23da0afc15f12b7 0xc4c1a448f78ba6 0xd224b0c32912bf 0x19c48b4963862e))) (q (q (w 0x259603783b6922f 0xd62346c5650d19 0x1bc0984967807a 0x25ae02f88a492d3) (w 0x1f824b6c02903cd 0xb520afc03502be 0x12e423f496f83c2 0x24c63c1893092e3)) (q (w 0x25ce1f683f10c21 0x1ac302868b0879 0x117c098844b00be 0x136c206897301b6) (w 0x6c44a0893d09be 0xe044b8406b806a 0x4bc1da84db01e2 0xea40378367091e)))))))) (q (q (q (q (q (q (q (w 0x256c0af812500d6 0x15942b484f280d7 0x5bc035868882bf 0x10f600c835a80d7) (w 0x151c03580350fc1 0x9b413a865080d7 0x1ac01a87ce8d13 0x1ae2eb8918806b)) (q (w 0x6400980170d7d 0x198c198468b8f9a 0xb7e16f85fc8cc7 0x121a48cc44908b9) (w 0x124c26148d791ae 0x2476224891c92b7 0x121a4b8c1211025 0x149a4bac0f10702))) (q (q (w 0x10f24bbc4870b86 0x24aa21ec397073a 0xe6c23f492b8bb6 0xfec1bf83c492f3) (w 0x148c13281d886ff 0x15c427441d98a4e 0xe601c82bc89d3 0x11fa4bdc1bb03c9)) (q (w 0xd724bec39d0246 0x104426e497f88aa 0xd2a4c0c4250766 0x61416a49838d52) (w 0xebc09749858306 0x262649f834a930f 0x1e224c5c385128d 0x18dc0cc498d927a)))) (q (q (q (w 0x252426e498f8052 0x264602583909293 0x176c19681bf05a1 0x26560e082d49327) (w 0x1944326860b05ee 0x103c205850e932f 0x162a4a4c949081f 0x72417149998d5a)) (q (w 0x2676262847c9337 0x265a4cfc2390331 0x10741d349978bb6 0x11ec1d249a18a32) (w 0x40223dc0570836 0x226a4d1c00d0c52 0x3b40a149a582ea 0x179c47549a78116))) (q (q (w 0x26a61b383b491d7 0x1cf24d5c1170901 0x13724d6c7350a7e 0x10e426f49af8866) (w 0x26ce08681409363 0x143a4dac07902fe 0x14021c2c587070a 0x19a41b849b791ca)) (q (w 0x28c2fe49b98bfe 0x26ee2a5873c8147 0xba2133c26711dd 0x9ac2cf48ef8bb2) (w 0x38422f49bd8b0a 0x3d407c860e937f 0x11ae34083d708d6 0x59a438c8710785))))) (q (q (q (q (w 0xa0c2d041678292 0x270e1b384629383 0x125e249849708bd 0x27160c1818505a1) (w 0x271e14785d705a5 0x4aa481c16f1205 0x5e409549c982de 0x36c25884629397)) (q (w 0xd441aa8460939b 0x12c44c649cf81ce 0xe6429149d18f12 0xae24e9c5df0b1e) (w 0x208a4eac2f3034e 0x27443c848238602 0x275e2f2895893a3 0x39c4ecc31d0559))) (q (q (w 0x1d724eec28f13b7 0x15441da475d8b9e 0x20762f2881c876b 0x1216147831d0909) (w 0x592421c17f1085 0x23409c49df8676 0xdf428049e182fe 0x32415649e390b2)) (q (w 0x139c0e988e293cb 0x69c15f48e3873e 0x27a6273850093cf 0x16824f5c08b0781) (w 0x115440e49ed84fe 0x27be0ba8348903b 0x14024f8c0f105a9 0x131424049f391c2)))) (q (q (q (w 0x5ec3c749f588a6 0x27e603f814093ef 0x22a24fdc5e905d5 0x74417349fd8bc6) (w 0x28062e682be93ff 0x17ca501c28d0559 0xafa502c45d094e 0xafa503c29b0b9e)) (q (w 0x28262e781a701d6 0xd1a500c29b1401 0x9140d74a0b860a 0x28361828348848b) (w 0x283e2f1833905d5 0x281a508c2ed0579 0x283a509c2ed034e 0x1fec16a4a158b8e))) (q (q (w 0x4c00c86b88ff7 0x1ae250bc7c1002e 0x25fa50cc0eb01da 0x179423f84810746) (w 0xe8c04d882492ff 0xcac05a884c904b 0x2136168899305aa 0x286e0d3829d0575)) (q (w 0x11ba50ec5e705c5 0x177c2914a1f888e 0xfe424983d69443 0x217e2f3885e9447) (w 0x6ba294c5df0a51 0x139c39541af807a 0x27621f809c944b 0x183a1c2c5370709)))))) (q (q (q (q (q (w 0x1b12513c0d501d2 0x1c0400980170032 0x52618681489453 0xc3629d854b0fcd) (w 0xab2515c10f05c1 0x114c4ce46d58daa 0x5240b0499d8bc2 0xa4c01689a28293)) (q (w 0x116c15682b1051e 0x684144820682c3 0x15545124085810a 0x289624c86909347) (w 0x9a6134841f0b25 0x3fc16a804b08dd 0x28be2058392945b 0x28c6064817f0271))) (q (q (w 0xb8a519c65d0d41 0xafc12181ef1076 0xbb42f1829b0e3e 0x28d613f81b083df) (w 0x60451bc36709ed 0x12c44364a39830e 0x20b251dc5590e22 0x3c42cb8a3d905e)) (q (w 0x1c6c09585d30a22 0x1c440f785570192 0x28ec38c893b1472 0xa6c0c3818302f2) (w 0x1c2c17685cd0a5a 0xb9a388c7130e42 0x3b434e81cf0226 0xa6c2f181ef01d6)))) (q (q (q (w 0x1c4437382ed0b9a 0x6c413f870a83df 0x7bc382852d0e42 0x6c413f872083df) (w 0x7be0f787168363 0x1c4617680ed0f25 0x1c4408981090d39 0x28061768a009277)) (q (w 0x1c7c500819f11e9 0x1a72500c2ed1276 0x73c50080eb01da 0xa6c2f1893b05ce) (w 0x13a42e4493b85da 0x4c215bc2b7034e 0x1c2c106816d00ba 0x8a42e682bb047e))) (q (q (w 0x1c7c05f82b70666 0x32449d86e703de 0xb9c0e882c304c6 0xe215bc2ed0536) (w 0xccc114823f0b9a 0x1a740d2802f041a 0x98c16181cf056e 0x7bc14d871f05ce)) (q (w 0xbc10441ef85da 0x5b4095402f834a 0x7bc078870b056f 0x178c064893b0dce) (w 0x4743c9869c83df 0xbb414d88130232 0x12e4236411d83de 0x23420f7c5d50bfa))))) (q (q (q (q (w 0x153439042c383aa 0x1c2c08e87050362 0x6c625c88a8823b 0x28d2199c4471409) (w 0x171c15f44e98a9a 0x22a60d588948f27 0x40c26f862d1229 0x117c22487ff02ea)) (q (w 0x2406487130962 0x1c5c38e870d0016 0x47438489850e42 0x17ca004c1250e16) (w 0xd3425385730626 0x10e40bd84df0b46 0x244f0400b8506 0x13a4382898501e2))) (q (q (w 0x474384800b0d96 0x173438b870b0e42 0xaf40cf88548013 0xc42386c71f0572) (w 0xad434e8229017a 0x2f638f81a5033e 0x1a7428c8521005d 0xaec2e3829f090e)) (q (w 0x2092017c70d017a 0x213c01740bd80f6 0x144438d8591017a 0x178426685fd0b0a) (w 0x2437380fb0e2a 0x3c40c3871f0306 0x13a43828329130a 0x1c2400586cb138a)))) (q (q (q (w 0x1c5c3858721023a 0x147c24340098b9a 0x1804389402f8b92 0x324159802f088a) (w 0x1a72159c7170b9a 0xb0401781a508aa 0x14642908084805f 0xa74243869d0452)) (q (w 0xacc01785c7053e 0x1c6c2c880bd109e 0x13342fe85850a22 0x1b9c07d87150bc2) (w 0x2c365800905e6 0x271427483290e0a 0x1c2c390898501e2 0x1c240c3871f0306))) (q (q (w 0x2638b85cd023a 0x1412017c4e712b1 0xaec1148591039a 0x2160d3871f1436) (w 0x21417989cd0dcd 0x22542f8871306c2 0x139c0d384fd0a02 0x14fc382871b0e32)) (q (w 0x14b4390854d0a6a 0x175c38b85cd0012 0xdf2004c11d0e12 0xbcc4f040858802) (w 0x47621a84de817b 0x135a0c1c16b0261 0x10741d241878756 0x1f409c42b38a4a))))))) (q (q (q (q (q (q (w 0xacc39544e98226 0x74c1cf85268a0b 0x61407382ae8a33 0x1c4c00487070302) (w 0x60625388a28013 0x4f409c80930915 0xb0e2f382c2830b 0xd3228fc42309b9)) (q (w 0x139c40c452182f2 0x1b2e085881c8d3b 0xdf2373c5d710b9 0x39c413403d807a) (w 0x19f61ab867c8e0b 0x13921f4c35707d1 0xd5c33f44e586ae 0x19fe24486ca86af))) (q (q (w 0x2572365c52f11ed 0x159451147078a5e 0x1c2e2e78a1a8e13 0x13a2386c2f31411) (w 0x155434e44e985e2 0x1c4e29789428d3b 0x19822a4c5491265 0x175450f46618aca)) (q (w 0x1c5e2ee8a2c8e2b 0x1c3238cc5dd0ff5 0x14cc035470d853e 0x14ce1f7897280d7) (w 0xdfe1e2803b06fd 0xf5a38dc191104d 0x24b238ec4a9095e 0x1d6238fc00901ae)))) (q (q (q (w 0x15dc2c547218242 0x2435785670c9a 0x1fee0cb82ae8d5f 0x144240cc0091371) (w 0xe24287481d910e 0x215607d812c904b 0x117a443c5e30b91 0xe3442548a38b5a)) (q (w 0x24477846901ea 0x196c34a84c09097 0x23be2ba84f291a3 0x121a47bc5ad06ca) (w 0xb52496c5e108a6 0x612499c0fd052e 0x8b40ce493b85e6 0x42c075813c9287))) (q (q (w 0x256607d8718827b 0x1e843f085450f69 0x25762c885288f43 0x25ce2ea85d70ec5) (w 0x230a4c2c5910bf9 0x230e2ef852b0ade 0x26e621c84350f69 0x19824e2c0e10d05)) (q (w 0x28062ce85a10466 0x40a502c29b1421 0x282616982d1008e 0x136026805108fd) (w 0x13d41fa8577100d 0xe4a028c00909ee 0xa442384a118cf6 0x13741f784da88e3))))) (q (q (q (q (w 0x243e004890e9437 0x17fa3c5c0090f15 0x2400645ff8012 0x180e0048602801b) (w 0x183a47fc00911fd 0x24302460f8012 0x182e004860a8c0b 0x194a328c0090ca1)) (q (w 0x2432646538012 0x182600486088c9b 0x86a324c0090c91 0x244a2421b8012) (w 0x4160048104928b 0x1a22403c009100d 0x2432a46898012 0x255600489548cab))) (q (q (w 0xbda3adc0090eb5 0x244cb42f78012 0x11ae004846a932f 0x582426c0091099) (w 0x2436a41618012 0x260048a268dab 0x287e30586450389 0x1942017c553005d)) (q (w 0x17fc3094a238c16 0x644516c075144f 0x18e251ac2af0ff6 0x78c011819b0c16) (w 0x28d60708891146a 0x28ca51cc4330b41 0x25162d98945092a 0x6400980170d8d)))) (q (q (q (w 0x183c1eb4a338fae 0xd3419586889477 0x10cc3354a3f8692 0xb542d785109483) (w 0x17a408d84809487 0x155c2924a4588aa 0x14a2523c5c50b82 0xbbc131452990fa)) (q (w 0x189e301862684c7 0x292610e8223064d 0x3e4011822d0da9 0x292e09581310562) (w 0x21ea331c21b0cc5 0xe8c2934a4d85da 0x1a02527c5e503a6 0x2192528c4bd0976))) (q (q (w 0x219617087730392 0x294e07682ef11d9 0x28ea52ac83b0bf9 0x179c4ff4a5786c6) (w 0x177407d82d293ff 0xf427e4a59851e 0x15c42b683dd09f6 0x296e27f87de807b)) (q (w 0xe4a47ec5e711f9 0xb9a52ec6810cea 0x6ec0f44a5f822e 0x50405d814294c3) (w 0x298e070812c8287 0x118a532c2e30ed9 0x6ec4ac4a6786c2 0x29a641987c092b3)))))) (q (q (q (q (q (w 0x2842535c3890765 0x1c543e04a118c1e 0xb542d8889c94db 0x1db407d8a6c94df) (w 0x149429181d10702 0x15bc2b889d70f9a 0x13f40d784fa94db 0x6be2b8856d0442)) (q (w 0x199a538c4470f81 0x17ca539c0eb01da 0xa2a53ac5cd096e 0x29de11282210aae) (w 0x296a53cc1170281 0x296e2b6836106ce 0x11a20d8c56f0361 0xa2a538c5d514e2))) (q (q (w 0xd2a53dc2250442 0x29fe1948a7d82ea 0x1a02540c40d1475 0x2a0e30284ad096a) (w 0x9ac2ef882f0bf9 0x1e0c0ba87830ade 0x2a1e1c0888a950b 0x13f2542ca850fad)) (q (w 0x89c11287df1042 0x23f2410c5710ada 0x17f247ec5710ade 0x15bc1948a898bbe) (w 0x2a3618e890c9517 0x2a141c084b914e1 0x2a12538c3a30f9a 0xf8c53883a5099a)))) (q (q (q (w 0x89c11088c287c7 0x7d451042278ae2 0x29ec2b8856f044e 0x12e443587c0844f) (w 0x2a141cd87cd0702 0xf8c53b88fd0eda 0x28aa113ca7b044e 0x111c49a43e385e2)) (q (w 0xbcc15e80c90f82 0xb02435c3130ada 0x4ac06482bd03f2 0xcfc435870101f6) (w 0x1f5a47ec7830626 0x28ae3c1893582f2 0x1fac0c484bb00a1 0x1ecc04982090fae))) (q (q (w 0x20cc38a88df071a 0xcac271879d0ac6 0x1f0422382f3065a 0x1f942978a2b0e02) (w 0x208447e834d044e 0x1e0c2f1876d04d6 0x16d42f087cd0b82 0x117c25887d680a3)) (q (w 0x1ecc04981390192 0x14407882cd11f2 0x1c0417987c1088e 0x23f41a681691456) (w 0x17843e685c104d6 0x20843c185e30eda 0x14611387e50b6a 0x21ac47cc16d0e01))))) (q (q (q (q (w 0x9ac028834b068e 0x16d42f087cd0b82 0x126434240518f06 0x1814227846d0b66) (w 0x174c3ce82d50382 0x158c10d864d09c6 0x3fc166884c88db 0xcac0ca819708da)) (q (w 0x158c1a382ab055a 0x264c2e9826b0f3a 0x1e0c11387e5051e 0xac06a860488db) (w 0x129c38b87ff08ba 0x19343e085f3088e 0x11b4189831b062a 0x264c3ce856d0ac6))) (q (q (w 0x1e0c11387e5051e 0xc4c19987c09457 0x13ec0c483610556 0xa3c51587df09fa) (w 0x1f343b680510eaa 0x15b42da85e10bc6 0x6042f940518ae2 0x1f042e5844709f6)) (q (w 0x6062b8856d0626 0xaac146828f14c9 0x13f2199c18903f2 0xd1c19483330b96) (w 0x15c42b681810667 0x6063c1805104d6 0x9ac2b8856d0665 0x42c33343338f06)))) (q (q (q (w 0x1c04244813f022a 0x129c23180c901c2 0x7e40fd81a906c2 0x13f427d85f3007a) (w 0xccc18987c10b96 0x15c42b681810f9a 0xc743c1403d80a2 0x108c2d187ea8303)) (q (w 0x15bc46641f984d6 0x6041a383338652 0x16d63c1805104d6 0x233630280e90ff5) (w 0x3f414789930c9a 0xf8c0f7876d0e0e 0x1e0c3ce85630ade 0x28ae22382270fca))) (q (q (w 0x1c5c32680fd1199 0x1db4147899305a6 0x1f042238a2b0672 0x5e418d83150e02) (w 0x1e742b1834b068e 0x89c3f285d304d6 0x1c02466c7d70f06 0x11b40bc876d07c6)) (q (w 0x23341948181069a 0x1f7c2da87cd0fae 0x1443c1826b007a 0x41c0d28666807b) (w 0x11b60ba834c87c7 0x16d63eb878304d6 0x20863ef85cf1041 0x23363658467059d))))))))) (q (q (q (q (q (q (q (q (w 0xb9a515c5cd0ea9 0x22d6176829b116a 0x23f438089350695 0x21ae3c1826b10d6) (w 0xcfc326898f0255 0x1c0407d82d30656 0x62411a820905e6 0x23f63aa81dd0ac6)) (q (w 0x17f425c84dd0fad 0x24d62b78329067e 0xbcc09c82b50411 0x5a407880fb0e02) (w 0x1e0c135834b05a6 0x22d43b6886b051a 0x28ac11387e50ba6 0xf43aa87cd0b6a))) (q (q (w 0x113423442b580a2 0xf0c32e84b90702 0x1944211840f0bfa 0xad4194832b126a) (w 0x13d41b083f50476 0x158c2b788fd09ee 0xa344c984e30f3a 0x28ac45a876d10d6)) (q (w 0x174c410852f0b6a 0xf43aa82270fca 0x263e3e6878300a2 0x80446c80810ccd) (w 0x1db4435829f131e 0x16d45158313116a 0xf43aa80510f9a 0x1f442a8700931f)))) (q (q (q (w 0x236415c86670192 0x7ee02e820103f6 0x1654324840f1331 0x13d419589350476) (w 0x20940fd88fd056a 0xa7c4c9898f0f66 0x22d43b6886b051a 0x1f342da83131456)) (q (w 0x138c02887830ac6 0xf43aa88210a5e 0xf611387e50ba6 0x7ee11a823b09e9) (w 0x1e0c100c1750fad 0x9ac199834b056b 0xf601e80510f06 0xd2c028c5e10665))) (q (q (w 0x194a199c78304d6 0xf1a2dac3150636 0x183c33d43c7811e 0xf1e24483c68ccf) (w 0x21ae19480f105d5 0x233a45aca2700e5 0xa2a467c38f01fe 0xf61128221007a)) (q (w 0x11b246cc1790695 0x9ac1a548fd8626 0x5d43c149358f06 0x170444484da931f) (w 0xc4c2f982bb094e 0x1e1c3aa834d0b9a 0x80c4c789350652 0x15bc110828b03fa))))) (q (q (q (q (w 0x1e0c135856d044a 0x18dc326403d807a 0x6ec466895883fb 0xf601e87d68407) (w 0x23e2444c11108fd 0x1bc0f548cd8912 0x13c0f981da91f3 0x7d40f684fc809f)) (q (w 0x7ce01e85710ada 0xe9a49ac6530d6d 0x172c0f9495980b2 0x7d4145498f8e76) (w 0x266601e82250442 0x173c39d884909f9 0x9ac2b8856d1042 0x2126275803d0366))) (q (q (w 0x21242e581f3035d 0x14f44c741af9332 0x6be11387e5035e 0x6bc3ef852f03f1) (w 0x201a0f9c2270fca 0x158c28d81f98b12 0x604236451b8f3a 0x6063c187d704d6)) (q (w 0x7ec17e84a90a35 0xad41a6834b09be 0x296c3d983c30846 0x1c4c27b83f506c2) (w 0x1f04112804f04d6 0x174c478841309c6 0x1f5c29786cb0702 0x1f940d787df0f06)))) (q (q (q (w 0x7b40fa81b3044e 0x7cc1e142b5807a 0x894027836109e2 0x6bc3ef86cb0702) (w 0x7d40d982270fca 0x233419941f3807a 0xdfc0f988370f9a 0xe043e08225009e)) (q (w 0x6bc3ef87830d96 0x7d40d982270fca 0x1d5415c80c9056a 0xf40f881ed0302) (w 0x129c2e685f2809f 0x32402787b31386 0x1f7c3e0856d0572 0x7c40c08755035e))) (q (q (w 0x9ac47e803d03da 0x88414587830fae 0x954403403d844a 0x6060c48502809f) (w 0x19320d7c2f70c99 0xbdc41382ad046a 0x1e742b180690252 0x3cc09541ed851e)) (q (w 0x13dc4cf84f283e3 0x7d6383860a83e7 0x7aa110c2930209 0x1b2a112c18d04ea) (w 0x792113c1bd071e 0x6e430242b589e2 0x9fc1a343338c9a 0x150c254804e86ff)))))) (q (q (q (q (q (w 0x1f7c3aa87c10636 0xbf42f985cb0b9a 0x286c25384290626 0x5e426d84dd069a) (w 0x1c043ce856d0ac6 0x1e0c3f587d70e76 0x20cc09387fe809f 0x3d407c860e89e7)) (q (w 0x150e46c87828a37 0x13e3eb8701009e 0x168c12d82390ca1 0x16bc14a89150a22) (w 0x24cc16a860b0c1e 0x6ec033805f03ca 0x1f9425d80fb14c2 0x178c2ef87cd0eda))) (q (q (w 0xca42fe85d10bc2 0x1c043ce85630ade 0x1fac3eb873b0a9a 0x1c042a1804f0972) (w 0x9fc3c1404f8fae 0x13e3f5873b009e 0x20ca2a1c3f10af5 0x3ec53445d181f6)) (q (w 0x23362ab8a6c9093 0x168447ec2330b39 0x26661b08836931f 0x18141c080df0782) (w 0x1a0423480f501f2 0x12a422382e9091a 0x1c043eb879d0ac6 0x136c50d87c10f9a)))) (q (q (q (w 0x1b8c04884290846 0x10cc3d9804f0872 0x1fac380817909ba 0x1f9426685d30fae) (w 0x137421987b3119a 0x178c2fe878302f2 0x1f5c3f5804f0ade 0x1c02027c3290e02)) (q (w 0x1443e648499092 0x13e027876d1092 0x1ece3ef888d0f65 0x201c2f983151455) (w 0x129c25484290626 0x286c1a4827b04e6 0x5e446c84db09ba 0x1fac3ce856d0ac6))) (q (q (w 0x1f0402787010fae 0x5ac03a404f8f06 0x28d20b5c6810c2e 0x178c0d841ed83da) (w 0x12bc26f41b1809e 0x37c02286048c2f 0x1fe444e812f019e 0x158c2238a5101f6)) (q (w 0x13e380804f0f3a 0x15b41f383dd14e9 0x5e402883490626 0x11c0f647df8e02) (w 0x21743fb83150262 0x1e3c3aa80e1051e 0x246c13d82730fbe 0x1f3402883490696))))) (q (q (q (q (w 0x6c43b685d7009e 0x1c043ce8179120e 0x13e3eb87830fd6 0x3ec022804314dd) (w 0x7b625984de8363 0x13c3e04701885e 0x1f7e3838714809f 0x13a424c1b30a29)) (q (w 0x5d43c3488d861e 0x1cec13f88cd8fae 0xc3c3aa878311b3 0x27624cfc7eb009e) (w 0x2c37189e10192 0x43c409828d0b76 0x1d54027899f05e2 0x1f5c3f58783111a))) (q (q (w 0x1f9411a897a911b 0x12e425d8a8b100e 0x14c253842909b6 0xd3438083130be6) (w 0x158c195832d0402 0x22343b6879d0ada 0x9fc3aa85cd0fae 0x25ee3eb827f14fa)) (q (w 0x1faa4cfc17509bd 0x12ac403497b92f6 0x158c26e84db0852 0x270e3eb87010f3a) (w 0x270c25e84bb100d 0xd24128827b0656 0x1c043ce8563069a 0x270e3eb888d0eda)))) (q (q (q (w 0x29cc05e83e30571 0x137c21180af0136 0x270c18985f3094e 0xbcc0bf808d0402) (w 0x25ec005873b0dc6 0x13c01e856d0b9a 0x1e0c3f587d70eaa 0x1fac3c188d9007b)) (q (w 0x1c6407f8604809f 0xb3453442019266 0x23321f1c88d0eda 0xf8c100864d04f6) (w 0x1e742b1832b065a 0xab415580290baa 0xf4446876d051e 0x8063f587d713de))) (q (q (w 0x1c7430580e908bd 0x264c3f686530ca2 0xa3c3eb879d0ac6 0xc7410043e3888e) (w 0x66a100c783007a 0x18dc342844f114e 0x1944326821b0c16 0x86e2ea879d0ac6)) (q (w 0x8e41a684d50b45 0x70446744d584f6 0x2a2c3f2821b0d0b 0x7742ea832b065a) (w 0xa425d84b9009e 0xaac3f584d5055a 0xf41008783051e 0x27bc3eb888d0eda))))))) (q (q (q (q (q (q (w 0x201a10dc7d70f06 0x158c196833f120e 0x1eca26ac7d70f3a 0x177c29285550aae) (w 0x3f423383e30fca 0x135442e82d30366 0xa3c2ea85710ade 0xc6c3eb84bb097a)) (q (w 0x1c5c3f587c1062a 0x1e0c10d87c1088e 0xf4446876d051e 0x144201ec201009e) (w 0x18a2027c25504b6 0x2422100ca09001a 0xd9c408421b86ce 0x29d43aa43e390de))) (q (q (w 0xf761f383dd0ada 0x27ba1f3c3ad08b9 0x1f3402887d70626 0xf63c183dd007a) (w 0x1464ed85b110cd 0x1f043eb8783007a 0xf7625384de807b 0xf439d854d0fd5)) (q (w 0x208429f87ea89ab 0xf429680510eaa 0x181201ec4d50fae 0xf43c144d581d2) (w 0x104c2d0403d8f82 0x19cc51783930ac7 0x11a407a80f90c06 0x19422b6c44705d2)))) (q (q (q (w 0x3e4096456f831a 0x12c0f4457180be 0x11bc371c393008a 0x196c1eb86730a36) (w 0x105420685a08e33 0x1c6624b87190e77 0x1e3a3aac16d1281 0xd4c2b6476d82ee)) (q (w 0x1c642b6c44708d2 0x117c23083f306a2 0x7aa38cc0ef088e 0x28bc2b14783805a) (w 0x124307867b0dc6 0x111c2ea883308d2 0xd2c0a783468ac7 0xa0c39d856c8f3b))) (q (q (w 0x180c1eb861500ea 0x9425684b50c1e 0x117c23080f501f2 0x5b406d812b0262) (w 0x175439487390dd2 0x9fc3ce456d888e 0x183c1c7846e8f67 0x124c48c47c18a36)) (q (w 0x1f3633783d706e2 0x15ac10c864f0b65 0x1f5e24a85b28c9f 0x1f96425838d128d) (w 0x146c006864f07ae 0x5b4256812b01ea 0xaa42ea84e3044e 0xdb422f83f306a2))))) (q (q (q (q (w 0x1f7a3f5c44708c2 0x1f9434047df871e 0x111c00686050c9e 0x1fae3f587d28fcb) (w 0x1f62408c16d0261 0xdb41b385d50e32 0x1c66283844708c2 0x1c64410c27f0fb1)) (q (w 0x111c30047198fd6 0x1f9238cc7190fd7 0x12b409580f501f2 0xfcc1a885d502da) (w 0x1f96223845f08c2 0x1d61eb861b00e9 0x11841b684e30fc9 0x49439e856d088e))) (q (q (w 0x111c23083670552 0x6cc507456d8e32 0x1f962b4864e8e33 0x14cc0af849312a9) (w 0x15241b3886f0716 0x14ce20880df088e 0x28ea2a4c0db0ad9 0x6ec03589330ace)) (q (w 0x784346865a8adb 0x28441c989330ce6 0xd9c1b681b10ada 0x118442a849707e6) (w 0x227420889d108be 0x175407d82e9088e 0x19340c6871283c3 0xcac19685670d5e)))) (q (q (q (w 0x89c101806b0c0a 0x10442998a108407 0x7a2299c0cf01be 0x6e402f82cf0682) (w 0x33c101853312d6 0x10444e881e101be 0x3ec1748447113a 0x6c403a41e18baa)) (q (w 0xfcc1b3836d02ee 0x11843fc8855092e 0x227420889d108be 0x175407d82e9088e) (w 0x15240f0873901b6 0x7864a88a0e80eb 0x1dea101c3030531 0x117c03a83038962))) (q (q (w 0x93c0e34075888e 0x1d2299c1e703d6 0x146c38e407581b6 0x117c26984bd0256) (w 0x17c0964549888e 0x79a346c51b0c1e 0x6c40b546af8096 0x125c1f9836706da)) (q (w 0x117c23087f910aa 0xba4223889d0822 0xa620b5c5d501f6 0x16cc425c19d0422) (w 0x18fc31c84950a66 0xfa4037838308d6 0x146c40c86030c16 0xd4c07c80f501f6)))))) (q (q (q (q (q (w 0x149a446c3f308d2 0x1dd40f385530366 0x22341b48025005a 0xe043bf85e709ce) (w 0x1e043be844708d2 0x782453c0fb0eb2 0xe2440c8025005a 0xaa43ac829b114e)) (q (w 0x3e407a80fb01e2 0x175423483531066 0x111c22f846107e6 0xe243aa881883c3) (w 0x1f9444648a786a6 0x3e407a80fb001a 0x229c3aa846906a6 0x3d422384690552))) (q (q (w 0x11840f083f301f2 0x20cc22385d508be 0x71e10781c683c3 0x14cc4a1819d03d2) (w 0x8d419883448eab 0x250c0ce8211041e 0x1d406d81e08663 0x259420683d683c3)) (q (w 0x146c00688190fca 0x119c07a80fb06a2 0x134c0b6877a8fcb 0x15c41f987e51282) (w 0xaa403a8461092e 0x784223845f0baa 0x229e2ce87e8911b 0x19c26987d50cd5)))) (q (q (q (w 0x4b4095841100de 0xd441f9888d08de 0x175422f8461092e 0x7860f08075088e) (w 0x16ca446c3ed09bd 0x18e43aa48cd8d42 0x2366301860b0c7e 0x6ec530894303cd)) (q (w 0x24263058a110c72 0x24660f3894303d1 0x20620f0c0db03c1 0x20444a1c025075a) (w 0x20cc23480f501f2 0xfcc39480750baa 0x784223845f08c2 0x941d6866a80eb))) (q (q (w 0x251e237812d0822 0x134c4a8c0250261 0x111c230845f0a92 0x1ca403a87330a93) (w 0x251a03ac1e10e72 0x11841f982e9092e 0x1c9a174c44708be 0x168a03ac1e100ea)) (q (w 0x36c03a41e18506 0x255618e82b080eb 0x1dec3a6896b8322 0x5b43c0846a92f7) (w 0x11a41c18353095a 0x250c40c8131088e 0x20cc07c80f512f6 0xfcc2ea846906a6))))) (q (q (q (q (w 0x11ae223845f08c2 0x1d324bdc80f0eb1 0x6cc4bd83430562 0xb44a081e703d6) (w 0x111c230846b004a 0x11ae41980fb01e2 0x11ac4bdc0e10e99 0x11ae092807505f2)) (q (w 0x251a4e1c5e305d5 0xd442b887530fca 0x15a414985b28fcb 0x4b417489430ad6) (w 0x1f541eb494788de 0x146c40c8965081a 0xd442b880f508ce 0x125c2b887e5128e))) (q (q (w 0x117c23083f306a2 0x9c439d47e5888e 0x194435583d70af2 0xa440fd868d0c16) (w 0x13b444882b10526 0x1d344e281910aca 0xfcc1a884970ae2 0x1f94223845f08c2)) (q (w 0x11ae23580750baa 0x11aa276c60b0531 0xbe4407446b81b6 0x3c442a873f024a) (w 0xb40f381b3025a 0x1d422380df08c2 0x1272346c46b00ce 0xa341a1812505f2)))) (q (q (q (w 0x7ac34688910562 0x2504230812d005a 0x111c23580df00ce 0x102c26e446b80ea) (w 0x1d4c093851b07ae 0x11a41a987eb01be 0x127641984470baa 0x24a424e836b1131)) (q (w 0x111c41987eb024e 0x13641f68818893b 0xe241c6871d08ba 0x18fc31c849d0eaa) (w 0x4a428d86030c16 0x1d4c3f580df024e 0x20cc07c80f501f6 0x111c2ea846906a6))) (q (q (w 0x137a093c44710ce 0x36c2a4412982f2 0x1d409387430ea6 0x111c235886708d6) (w 0xc6c0ca82b0824f 0x22bc093873288d7 0x1d609380750e46 0x162c38981df11e1)) (q (w 0x1d9224ec27f0c3a 0x12741a34549861e 0x251410a8317060a 0xe4c271877b0b66) (w 0x183c33a86ad0172 0x17541eb86810cb6 0x12422f83f313a2 0x111c230836706da)))))))) (q (q (q (q (q (q (q (w 0xf417788f48c3b 0x1f964f687d88d1b 0x187420584130ef6 0x12b42ea84691066) (w 0x1d7a30ec44708be 0x15b450848f1861e 0x16cc05c800d0c9e 0x15ac1e983d50ad2)) (q (w 0x27441b683670c3a 0x12422f846107e6 0x20cc22385d508d2 0x18cc3208754801b) (w 0x246230ec6590d02 0x1d52327c5b30596 0x13941f486330c8e 0xe34256866a89cb))) (q (q (w 0x85448f492987e6 0x9f40b885ed0662 0x19f41e880730b66 0x111c49483930eaa) (w 0x206407e866d0172 0x18f432f89d10092 0x186c31d86690ce2 0xcc61f983710cde)) (q (w 0x13942d984950c39 0x193a1e8c8d90172 0xf5c1f48639092a 0xf4407e860f0c16) (w 0xcc41c183ad0712 0xfcc4e884470ef6 0xbbc41f43318092 0x7ac410877a87a3)))) (q (q (q (w 0x20cc1988025005a 0xcc622385d508d2 0x6ec40c802d03cd 0x28ea272c9430712) (w 0x118230dc3690706 0x34223845f0662 0x9fc077400d80ea 0x363ea800c8663)) (q (w 0x18761c681b7100d 0x193e326818d03c9 0x197452e86b50939 0xc3c3b7449d84da) (w 0x1a841808a0a8cbf 0x16a40ef84f48d6b 0xd0c14a830905a2 0x16ca184c6890682))) (q (q (w 0x13bc32883470602 0x7ac0da82cd0596 0x8942bc830903d2 0x18b40018100844b) (w 0xfcc4e8871d0cd6 0x12c400643098952 0x149a006c44708be 0x39454145a983ae)) (q (w 0x2086010896c8c5b 0x20fe010802903d5 0x189a1e8c29b07a1 0x12405a89d101ca) (w 0x20cc22385d508d2 0x15ac2b485b2923f 0x6341c683e89253 0x7942d9862d0c9a))))) (q (q (q (q (w 0xb2416686a11252 0x111c1a2832b065a 0x183c256815702a2 0x2d4072860b0c0a) (w 0x1f5451f49458092 0x394305815702a2 0x111c2348049016a 0x247c2ea89d11066)) (q (w 0x251e00680750ef6 0x25b620584130b39 0xac2137c26f0c99 0xac24e2c18b0636) (w 0x2362504c18b045e 0x14ca46cc02b06ce 0x140a505c3ad0712 0x26c02d4a1b8afe))) (q (q (w 0x18743208532944f 0x189a320c1e70c9a 0x12b430d4a2b93a2 0x27440c781911032) (w 0x18742b14a3587e6 0x193413884ad03ca 0x206434181fb0af2 0x180c355863f1416)) (q (w 0x11841f9860f0c0a 0x1754234804908be 0x16bc1588833088e 0x19022b1c2af0522) (w 0x7ac504824f095a 0xa442b1802503ce 0xfcc4e88a35055e 0x11a4024845f08c2)))) (q (q (q (w 0x158e41984470baa 0xe0c1c4865d0cf9 0x15e432e88cc8af3 0x19f42d9461d8706) (w 0x19a4336838d0bda 0xc6430e83710cd6 0xabc1568191095a 0x27442b180030526)) (q (w 0x11a422f846107e6 0x343ea84470baa 0x17b601e883a8ac7 0x190613c82710c99) (w 0x9ba41dc3f90af5 0x22d40f3426f84ee 0x1814326826f049e 0xeb446c424f93a2))) (q (q (w 0x9d449342778712 0x233605a8a2a84eb 0x158e2b18075123d 0xfcc30d867d0fad) (w 0x209c22f84610322 0x1754223828f1252 0x6d432647d78712 0xfcc40c48d983ca)) (q (w 0x2132504c45f08c2 0xc04348484d8376 0x93c46c4301892a 0x3a40c78826849f) (w 0x1c6c3eb8a08892b 0x125624a860b088e 0x125212cc2590131 0x3fc07e89d101ce)))))) (q (q (q (q (q (w 0x1174494862c892b 0x7ac0f283ad0596 0x21bc0af862c8d23 0x5c40ae471b86ce) (w 0xf344848145116a 0x251422e88190796 0x181431784470baa 0x5164e880ff01fa)) (q (w 0xb2424f814d0689 0x53642681710b56 0x1adc508858b00d5 0xc142d943458c1e) (w 0x77c27782d1093f 0x24fc1a241df852a 0xc1c0ae43459422 0xb2c1a385b302fa))) (q (q (w 0xeac48c80a9059a 0x264316845d075a 0x8d411b820f0426 0x18bc3118691033a) (w 0x182c31c86050c62 0x17ac30d409993a2 0xb2c49485b30d12 0x11741d683631232)) (q (w 0x19f404c8639128e 0xe0c4e8860b0712 0x3fc2348495001a 0x1d42b1883301fa) (w 0x572054c5d5088e 0x9bc117823102fa 0x16cc18385eb0c9a 0x186c48c81b50596)))) (q (q (q (w 0x18b422e83ad06c6 0x19f404c80a90faa 0x125400683830712 0x18bc22385d508d2) (w 0x182c31c86050c62 0x3fc03a89d101fa 0x51204cc5631066 0x24a432683f7046a)) (q (w 0xcb4195881903ca 0x1e7422e82cd0592 0x181422385d5128a 0x1dec4e880ff01fa) (w 0x20cc22385d508d2 0x11741e588188153 0x9f445a89471212 0x2a407f80fd13a2))) (q (q (w 0x11a424a800d0132 0x158c41984470baa 0x1c6a04cc77b00ea 0x1dea054c4470706) (w 0x159c45a818d029a 0x1ac530856d03ca 0x3fc0548a110376 0x116c03a89d101fa)) (q (w 0x17542348495001a 0xdac2b18833088e 0xcac32741458132 0x1dec3ce82cd065a) (w 0x264302814507a6 0x17542348495001a 0x20cc07e80ff088e 0x1e120a2c9d10ac6))))) (q (q (q (q (w 0x18b420584130b42 0x51422e815f128a 0x11a424a800d0132 0x3f407f84470baa) (w 0x5164e885631066 0x165c32681df0e25 0x1ac49f82790ace 0x1ae3028a11068a)) (q (w 0xc5c1a4814b0449 0x9fc34488b50656 0x183c355860b04fa 0x1ac1e9877b13a2) (w 0x3404c80a906d6 0x111c2ea8469092a 0x158c41980fd01fe 0x2a60a2807513a2))) (q (q (w 0x55c0a88a3f0ef5 0x182c054845d02be 0x11a424a800d0132 0x3f407f84470baa) (w 0x3944e885631066 0x20cc2348495001a 0x26622385d50ac6 0x12c404c40a9915e)) (q (w 0x12401588cc828b 0x13640b988b48297 0x20641e583ed1212 0x1240a5818713a2) (w 0x2d422e84690056 0x1d422385d51066 0x514054800d0132 0xf44a787408297)))) (q (q (q (w 0x22d40358a60829b 0x135c0b9840b145e 0x183c33d891f09b6 0x514437845d06da) (w 0x52c04c807513a2 0x124054800d016a 0x20cc22385d508d2 0x111c43387d8801b)) (q (w 0xd8c1c5861a80d7 0x2a602286ae8133 0x11bc023804103cd 0x134426040a98152) (w 0x198432d85a30d2a 0x118424b89c507e6 0x9fc39d833108be 0xfb41fa85a2828b))) (q (q (w 0xdc122414b8cd6 0x39c0a240378a06 0x1ac00689d1088e 0x111c433877a80d7) (w 0x18c1db406b80d6 0x62c19082b0828b 0x1c24149860e82fb 0x118434182af06da)) (q (w 0x11ba0c3c19108be 0xdb414984110c4e 0x111c23082af030e 0x2a4073819113a2) (w 0x111c2ea806b0322 0x11ba0c3c00d00ea 0x644382418b81fa 0x2342035c18700d6))))))) (q (q (q (q (q (q (w 0x6ec28a418793a2 0x237c1d6875483bf 0x183c05c820f88de 0x2804142421386e2) (w 0x11bc1a480a70a1a 0xc2426884d3000a 0x84410a82ff030e 0x80c0f381eb0a66)) (q (w 0xda401280270532 0x19a41098003005a 0xf5c31c86450cae 0x27442ea865d0cb2) (w 0x117c23083f3092e 0x190c2994005888e 0x189c314802d004a 0x11bc28780b90202))) (q (q (w 0x17540028411082a 0x111c23085af13a2 0x9e31c884a800b 0xdc4208840d0289) (w 0x2a4013866d0cba 0xfcc00280070002 0x175422f8461092e 0x1b1a002c9d1088e)) (q (w 0x12f43bd40278226 0x3403a8004814f 0x12c43ea400580d6 0x16002844708be) (w 0x1f9205cc3f311a1 0x2e4080c40d082a 0x1754002892913a2 0x117c230800d092e)))) (q (q (q (w 0x19b431c4005888e 0x11c1db891906e2 0x1044206846f0082 0x11c23740b98002) (w 0x18e41c580631232 0x405c865d0cd6 0x1fac002877a8173 0x18e4322820e800b)) (q (w 0x9dc2374145816a 0xac4e884470c4e 0x1d342a486f8830f 0x19740a28186841f) (w 0x111c01583630172 0x27440a5814593a2 0x514335414b907e 0x2a20a2c02b13a2))) (q (q (w 0x2dc2768a070312 0x1bfc49487dd05de 0x61e06489d10432 0x8460358075041d) (w 0x9fc268814b08b9 0x1d042c2875713da 0x1cfc2f183390bfa 0x12f425c84470ea6)) (q (w 0x197c38142138976 0x85413f814a842b 0x12ec25e8447030e 0xfb44cf414b8056) (w 0x116c0a5876b028a 0x11720a2c4bb097a 0x111c0a2814b8962 0x1bba0a2c5d50426))))) (q (q (q (q (w 0x5140c3c759061e 0x1410885d50426 0x16035800d00ea 0x51608087d511a1) (w 0x79a109c0fd1209 0x24cc307802d004a 0x125c0a2877a83cf 0x111c22f846107e6)) (q (w 0x264508414593a2 0x11448c42158056 0x11ba112c1b90433 0x180c07f81b90432) (w 0x1ac3a642198c6a 0x8de13f85a28463 0x79c33881bb0725 0xdc431d8669044a))) (q (q (w 0x9161e683d50f9a 0x168c0f585730301 0x1f4c27387d904fe 0xeac46f83ad0fa2) (w 0x111c2ea8467048a 0xac1b085cd13a2 0x16cc16487b28303 0x792122c3e90fb2)) (q (w 0x9fc42685a30472 0x24643ec85af0762 0x91401581bb0a26 0x17fc319806b0c1e) (w 0x175423780ff016a 0x206401589d1088e 0x60423780b501fe 0x17541ea83cd0932)))) (q (q (q (w 0x1ac00689d1088e 0xd8c1c941818056 0x11bc49481bb11a2 0x1c07e80b71266) (w 0x1a5434c82190cee 0x111c2ea81810982 0xac035800d13a2 0x3400281450202)) (q (w 0x12d446841818462 0x10443ec84930662 0x1a5407282188463 0x11bc05a84930982) (w 0x17544e8845d0462 0x6040808145088e 0x516006806b000a 0x97a0c0c03d0451))) (q (q (w 0xf44274229807a 0x91601e88f48463 0x4a12fc03d0ee5 0xf400b4013807a) (w 0x6601e8018802f 0x295213bc03d0879 0xf42944279807a 0xa6601e887c850b)) (q (w 0x195201ec03d10c9 0x18dc354826f045a 0x2a411286e3052a 0x19cc10a80990e2e) (w 0x9be01584470432 0x1b8c14a86370c81 0x2643398717044a 0xac2238219042a)))))) (q (w 0x7740a2877a8133 0x168c129858c828b 0xfb41fa87850b3a 0x12ec25e860f07ae) (w 0x864356800d028a 0x274403580050056 0x8562ea844703ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,50778721796989554121949225),(4,15089819494550180372486),(5,9002520071909268791313),(6,6198574434810541547561),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,657604719426961424),(19,6752197464743610450016),(23,9076870067985376272585),(26,8412530502476195242009),(27,604186074244249544311061151885),(28,9002857885867424759941),(30,7010591510957923836054),(38,999917878961578119),(39,4353900032388126728239),(40,53332018733109),(41,604171562854220050073272057888),(53,6198574430962116370473),(58,756661917842055193),(66,130305551278212),(76,397705704167836127129531744765131766535505952526042251368130542739474),(78,8781650092015966797969),(81,9076797987845645131910),(83,52232641437760),(84,35667148993257142550298631),(88,257510570782376071020819980296),(89,508942496047636512),(92,88307766529106026994795783247203660556241236153147399),(94,6678482547142590365841),(119,62129588469808),(128,3837355165127918755881),(130,25994340335139282386731012),(142,436899746289025041),(147,6198574430962116272153),(148,436899746759057433),(158,65289927187903518518485139),(161,7969822190145161552008),(162,3837373180076721086505),(164,67103426629303556386209934),(165,53332018872388),(166,6567824606745648955444),(175,58830852235332),(176,1886474563802689492889026456379398),(179,67103426624814250410000526),(181,2150185508172285532132468093820948),(190,29140078370836),(192,12483674284),(193,13745237663752),(194,64684320512398094186496148),(195,99510097723416),(197,4353823459647710224403),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(215,2150098843603716468584700197396484),(216,4353823444801282973703),(225,10846928735012546469894),(226,10847144907794660253702),(227,10847144912193042309126),(236,609136625549358428175966994566),(239,35667370430758767548620841),(240,4169450606598088564753),(243,67959174866354879753200827082698178566),(246,53331683287072),(247,9076870045435857354774),(248,247715573369307155),(249,722988418740655753939327975428),(250,122407539720160235898421252),(252,18777597050402363529304283675741339692),(253,468429893160902701),(254,1319612968828518444),(256,19607857388480248734228877926404767748),(257,14905252968024146075666),(263,52780182437912),(264,50778721778975155612467241),(265,531472588946726931),(266,1182081069936447539547495434114903310973681670),(268,4382257062070446531857147118358209369043255300),(269,465521072037195040879723323465),(272,212945636025596127444004290564),(275,463926292795170823),(276,105015844151461),(280,12685058222),(283,4169450606598088564777),(286,50583239802905),(289,9002839869819446468756),(290,828762948898226326),(295,36173347605004798216156109762231513391728762601476),(300,1216014784571498502),(303,828762948696899734),(305,9076622342514455814294),(307,9076874545743393079471),(308,16040902799),(311,26689550406038160667567306504102490554409210334824739943965290024801839259666),(314,35737148137504),(315,8043748802220925706372),(316,1108016365116514476),(322,71939646596761015184359593),(332,1040433780048076967),(339,100067639189659),(345,4990047236500344315685013342699654),(346,32947065962167475334619174),(347,35735805804564),(348,846777897163456660),(353,8781695141208258961583),(359,34088551759894),(363,328780366661976069),(367,9076870063033479913623),(368,855785096552431766),(372,2393586806745581217320862983831572),(379,14647012062339038109700),(384,224308627218493),(385,6241820736),(390,15435898953),(391,12282405017),(407,1432212305764409390),(408,508965588744806441),(409,17613609726801645310645872814238875652),(423,80273342496835),(427,216060880781411),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(439,11953868503918762827780),(440,11953940561512800755716),(441,11953940565911115702276),(446,112163609419908),(447,508942496182009897),(450,4353940564784773193801),(456,12027664488512367419398),(457,12027736546106405347334),(458,12027736550504854511622),(466,963883583378350214),(467,1035941177416278150),(474,328801260268757000),(483,70125630574459423940616337),(488,824258248752439446),(491,15053020595190753755202),(493,112709740839044),(494,121502545084448),(495,113809252466820),(497,3837377681477190885412),(498,120406322233476),(499,3394583760615760257033),(509,8560262140434176327816),(519,4353900032388126875727),(528,10201768071),(552,15052948535398095282194),(556,119861130453138),(565,454899300049461268),(566,53330676514864),(568,382838957635182617),(571,999917878962102407),(573,122608969900183),(575,999917878962077846),(578,35737819324441),(587,52232909922324),(590,88307766529107387293252553482537910136349476883079174),(591,4353872999243141570610),(618,119989023840511190087385094),(626,1159778963275878535142117317764359790344159238),(628,6752269527285920596103),(633,3468402264857574121497),(639,1062977070777794724),(642,40878466961410820634091620507504132230),(652,74357498236005667703169159),(653,15089828501747556081668),(655,114905475432480),(656,436884902009765913),(673,1639370194458124332),(675,15301681193),(694,1315884179831807271071589527514254725945016324),(695,122105418945716624359235621),(696,391835709247488007),(700,2150183035919168982243682177048642),(701,1639370194458083372),(710,1648378493358686254),(713,131407076245678),(723,531454996156563478),(724,74357498236005667501957255),(730,15089914069593136472110),(744,423386199433338905),(758,12819292332),(767,1751936540138848260),(768,53332018872340),(769,1769950938648330244),(770,1787965337157812228),(771,414377898519330836),(772,1751958533056086060),(773,1823994134176776196),(774,3318039),(775,1842008532686258180),(776,3984965149814021595204),(779,436895898468458528),(780,3318025),(781,144294679154210597108698960016868626284550),(782,1315888263054056822861245529747716648965980210),(783,3318029),(784,508967237945262128),(786,3318031),(787,19949268380100378662846468),(789,833250047998459944),(794,3219749),(797,3350821),(798,3186983),(803,3350823),(804,1769972931565568044),(805,14646976032994075500562),(806,1783483730447679532),(808,1819512527466643500),(809,1842030525603495980),(812,14352044320389790793794),(813,14499618272979467206722),(814,14942340130748496445506),(815,99516070887478),(816,32946918338680239438708780),(817,3910993502292410744876),(818,3350847),(819,1472713363241877508),(821,2150183033198643116711202311913476),(822,3318085),(826,3252551),(828,3318087),(830,222108194734179),(831,1040449724912705683),(832,14610298737421724516418),(834,4353900032387388465159),(836,14905446628855839596585),(837,981902380337037398),(838,824258249155092630),(839,131404324577447),(841,3187039),(845,3318111),(846,8523427204579471057065),(847,216062289985594),(848,222109603938362),(849,3285359),(850,80273342496875),(852,30239858483222),(856,756685010740740136),(857,900800198816596040),(858,1819521875463118896),(860,80273342496852),(861,80273342496832),(862,80273342496880),(863,963850593599782998),(864,819735405523927094),(865,1035908187637710950),(866,684627416702812184),(867,80273342496864),(869,56631627399206),(874,2150098844208105591415719610859524),(881,807168341448865030987638505513),(883,34088551882790),(888,810728206269186100),(896,62128917159968),(899,56631627014151),(900,15053034108739421585474),(901,8449455565305607004329),(902,1031423831812808851),(903,8560329705973257527462),(904,824258248953766021),(905,59380540940324),(906,47834460635158),(907,391858251249369095),(908,100617260548135),(910,123314344747336099095494722),(911,1823994134646661126),(912,118207633948726),(917,8560329705973257527465),(925,508963938873499696),(930,32989040254996),(941,3910998008641286946860),(942,8449437547607555735699),(950,508942496181723153),(961,3837233542096905895941),(963,35737685065760),(965,17282012711237326575327518455906025508),(967,508942496181780497),(969,9002961468658854166676),(970,495453140528439366),(972,125356406022196),(974,35738289045525),(975,125356540239926),(976,15302459497),(978,15301681236),(992,8295797712875854511016283685928964),(1007,463926292795531271),(1013,53332153114644),(1014,463924093772251215),(1015,126456051867702),(1016,69823140833611887920095368),(1017,382838957366747161),(1018,972895731106570441),(1019,382835107532316694),(1020,391843406298685460),(1021,454892702778163205),(1022,531458844581601302),(1023,50583374045204),(1024,999917878962176150),(1025,118761685926041),(1026,84122774044758),(1027,262470492037476332793191841836),(1028,4353927054535982620742),(1029,32040039506532928642973762),(1030,977365238222078024),(1031,101167352037526),(1032,35735805788168),(1033,101167352135830),(1034,73753182891143743537709225),(1035,833250047998476328),(1036,247610980104290664207699984388),(1037,74357498236005668642955430),(1038,35667370430758767011749926),(1039,833265441161150488),(1040,468396903785209861),(1041,4353872999243007352887),(1042,35667370430758769427931209),(1043,30240126828564),(1044,134153035948125),(1045,968384434159108228),(1046,855785096552530070),(1047,105007722922016),(1048,833250047327371304),(1049,51682885672982),(1050,833250050884157480),(1051,47834460618772),(1052,125354526973976),(1053,1639370194458222636),(1054,950360688727212182),(1056,46733808001044),(1057,7969898747490334834833),(1058,508942496047562769),(1059,45633759518740),(1060,6161744005855139651654),(1064,32989040255012),(1065,13422633001),(1066,391843405828882440),(1067,9003056068993060806852),(1068,1044961022799618212),(1069,9076897086833086128275),(1070,531458844581601318),(1071,9003051563743092105399),(1072,9003074085041039228997),(1073,604186074354943536038968729682),(1075,53332018872373),(1076,1026930671908069440),(1077,9076622340864583655447),(1078,4169401060404647960601),(1079,454914145604223049),(1080,574464934056645516158470684704),(1081,9076897086833690337458),(1082,8412616116498780954676),(1083,83015275585556),(1084,8412616117598292582454),(1085,9002857885867559002276),(1087,4169401049959085973512),(1088,382836208453320729),(1089,1026930671908069381),(1090,9003056068993059692581),(1091,1099002567986700466),(1092,999917878962077849),(1093,4169419070955336572998),(1094,436899746557763616),(1095,9076897086833421672595),(1096,382835108740366361),(1097,900799097895395409),(1098,1044961022799356068),(1099,108307600261140),(1100,436895898602676292),(1101,53332622876704),(1102,391858252256043033),(1103,9076897086833690034323),(1104,122602056810528),(1105,54432000286740),(1106,247715573369208839),(1107,495455339820154960),(1108,1044961022799421613),(1109,238708374114467845),(1110,135255903944891),(1111,53332153114677),(1112,46733271146546),(1113,9076897086833086128283),(1114,178283313818643190094904737796),(1115,9003056068993060470893),(1116,9076897086833421598867),(1117,15435898981),(1118,4169292949822187552793),(1119,3837251556495415623705),(1120,4353927054535982473286),(1121,8523413684433733386406),(1122,972895730301067411),(1123,3837377677628094578708),(1124,9002857885867424759829),(1125,9076694401758298259591),(1126,1992356458997481521156),(1127,35667149065317486306836487),(1128,32040076422541273222185026),(1129,604180027954741832651149353093),(1130,9076838540034976899143),(1131,40878264097695864795424173682114445350),(1133,9076838537838168883367),(1134,126457259827241),(1136,1022420481855627428),(1137,8560329707622726180999),(1138,1022418282630906004),(1139,1071984270166999206),(1140,3837283095438514528273),(1141,8523224525002509566087),(1142,8449437547608159715461),(1143,4169432590551519699012),(1144,900819441544658998),(1145,135254829293631),(1147,4169432590550513066057),(1148,3837251556495415607321),(1149,4058752127208035762214),(1150,4169459613797343174701),(1151,262468981064678267941168398340),(1152,4169432588350818648072),(1153,53332018405384),(1155,508960089911697440),(1157,972895730905170070),(1158,382843355748802580),(1159,2150190453584585897409895756611588),(1160,130856783634622),(1161,74357461301979076928020630),(1162,123314603042287727034376258),(1163,22542136057861),(1164,722988418703555085364703068164),(1165,531458844581371923),(1166,53332421550148),(1168,36876591384756232254799909),(1169,135254360178799),(1170,4353900032388126400519),(1171,35737349496864),(1172,64878367359026),(1173,3837386691973973729321),(1174,999919528229519510),(1175,62129588469840),(1176,119860593524800),(1177,531472588476825619),(1178,1652879341253935148),(1179,1067415241476603984),(1180,53332018855968),(1181,64684209831933651929186452),(1182,6174711875),(1184,382828510462550021),(1185,247610980067397176060280905734),(1188,35667149065323536439697440),(1189,860252403705200678),(1190,486445941273698372),(1192,310765968152494085),(1193,468429892825489444),(1194,35737684967444),(1195,9076766462650871070886),(1196,1035941177416278183),(1197,1576312102623821902),(1198,1044962120431952038),(1199,103908211408928),(1200,105016044560416),(1201,35738289135648),(1202,3837283095438648746009),(1203,108312969494662),(1204,328785314934104084),(1205,454899300049428500),(1206,508966138500735047),(1207,35665341045682192544612361),(1208,118209849516210),(1209,14362787959),(1210,9076798001593969074199),(1211,609136625549340423124380074134),(1212,8523395679932774949014),(1213,810700715189280789),(1214,8191327264457543311495),(1215,8523395679932774531204),(1216,3837359659931050475552),(1217,2398355982998862823446),(1218,1108012516825874607),(1219,2988701341748555882518),(1220,292185285143143903719556767776),(1221,35667149065323536305479753),(1222,753731),(1223,508967238012370989),(1224,12027664488512367419431),(1225,463906499438460975),(1226,4353895502396998729735),(1227,144296838723706290810476723457673614475268),(1228,108307734503444),(1229,74355948497810652570968233),(1230,120411020517574),(1231,53332488618049),(1232,1076488417469587590),(1233,1040457421293019305),(1234,53332622876737),(1235,65289410679069454651039877),(1236,3837377677628094857224),(1237,74357129233564152391721113),(1238,125355600715816),(1239,508960090515644448),(1240,508960090381090833),(1241,7969822190145161461895),(1242,972878684850626695),(1243,604184865318294815096062640276),(1244,109957673000977),(1245,92366023761960),(1246,1076457625304793192),(1247,414377900465627161),(1248,4169459613797343305745),(1249,855784546461073558),(1251,34088551882774),(1252,53327991848980),(1253,436884899660742676),(1254,53332018757657),(1255,5704802357),(1256,67),(1257,1044962122311262409),(1258,8449455562006065258644),(1259,8781695141208057897161),(1260,35737685082132),(1261,46733606690866),(1262,46733606707253),(1263,999895335282327694),(1264,6789163011584847675537),(1265,73753035317191153793925252),(1266,81917643235378),(1267,73752924434039987816964244),(1268,9003056070092773687460),(1269,65289669010057028514816133),(1270,4169459613797343305769),(1271,53330676531260),(1272,680108418610380838),(1273,604184865318294817295287361700),(1274,1108005919353659542),(1275,508960088569397265),(1276,65289410679057909309161607),(1277,7932955736241568268438),(1278,15973728439),(1279,8523224525002509721750),(1280,2292184663457042605729569818902594),(1281,98410317651988),(1282,9002857885317668872340),(1283,8449437548707872800916),(1284,2028451434957481487536541967368196),(1286,553978492321488928),(1287,100617260679318),(1288,252563344724350999821138575364),(1289,1031424932129874068),(1290,116010759012502),(1291,119860593524820),(1292,815235655193903188),(1293,9003042556542897725604),(1294,8523251547150365376678),(1295,252559716987521837668862312452),(1296,1071984270166999238),(1297,262463237744553761983627837444),(1298,224308627234874),(1299,7305658333200229924999),(1300,981897982155882520),(1302,178283314408939000453610389508),(1304,6789090952341206663189),(1305,119860593524832),(1307,3837377684775725768740),(1308,4169459613798484222000),(1310,55617340012327121138876448),(1311,122105418783588137889505312),(1312,153825244147689483557369369362417890902020),(1313,35667370430758766541848598),(1314,999917878961954963),(1315,8781690621112601616550),(1316,12685050031),(1317,17614035677211874039842316169750192148),(1318,9002857885317668872356),(1319,8560329705974398263431),(1320,119687567288493311217205314),(1321,8449433044008532385925),(1323,17614096571487847391846150224063021060),(1324,391847256133115929),(1326,2150187984958800258232302042628102),(1327,74356870835014338048475289),(1328,3837386668332997222408),(1329,382835107062530056),(1331,108308070047764),(1333,3837386685927331012676),(1340,65289927187904618030112904),(1342,53330676531248),(1343,105009870544944),(1344,2150170653798360943369593620054020),(1347,7342313103625336520777),(1348,130857387671742),(1350,382843356084346900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2058099,get4 s2058099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2058099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc237809904dd 0x1ac2ea8447042a 0x12ec25e800513a2 0x1e040ee800d028a) (w 0x199419785b28133 0x856339867b06ae 0xd8c2bc849f0c39 0x24a40da82150726)) (q (w 0x2dc499821308de 0x111c04c800701fa 0x12f400289d10baa 0x77400681450976) (w 0x8560b984de8133 0xf5c1f68363116a 0x340a284bb097a 0x18cc48c81e708b6))) (q (q (w 0x175449988cf0bfe 0x6ec035812713a2 0x8960ee80050056 0x9be2b384e503bd) (w 0x24cc4678225079e 0x27442ea80990376 0x111c0a581dd000a 0x5142238601028a)) (q (w 0x5d444683d68133 0x89601589d10c1e 0xd8c26f83410dc5 0x2e423782cf07da) (w 0x19cc11280ff0372 0x1ac2ea84470432 0x12ec25e800513a2 0x51404c81dd001a)))) (q (q (q (w 0x16ca10cc02b08b6 0x1872164c3570d3e 0xb24339839306c6 0x2dc109846f0656) (w 0x111c10c800701fa 0x12f400289d10baa 0x77400681450976 0xcc43f442198132)) (q (w 0xd2c16385b28593 0xb1e41186890d42 0xb2422382190295 0x79a0a5c1450132) (w 0x2e433e8a3f058e 0x134c257871d0cba 0xb240a5845f08c2 0x274403585d5088e))) (q (q (w 0x3425d84bd000a 0x2e60a2809903ba 0x24641f683b11031 0x5d4319845d09be) (w 0x274441085ff0962 0x79c13783d68297 0x52c22f8461095e 0x2e40dd8933119e)) (q (w 0x51425e84bb0132 0x342ea8447000a 0x160ee89d100d6 0x11ba04cc109004d) (w 0x4c37840b98726 0x52e0db81e4828b 0x93a0dbc32d0ca1 0x1d020f3c9d10c0a))))) (q (q (q (q (w 0x49c0358187830e 0x15b405c421983ba 0x194205cc00701fa 0xb3c0c686e304a2) (w 0x2a4113846f052a 0x181407f87170372 0x294432e86750172 0x2e62ea84bd0976)) (q (w 0xdac4e8836d0ef6 0x14223886f08ba 0xc0c0ee800d0432 0x138c35a85b28433) (w 0x11bc05b849d14ba 0x19742ea88cd044a 0xc5c50640b793a2 0x80c4b1424f8d42))) (q (q (w 0x5d412785b30c96 0x2dc00380a909de 0xdb41b58a510cba 0x111c22f886f08ba) (w 0x49c4e8806b0baa 0x3425d84bd000a 0x1e258821903ba 0x11741b6836b0171)) (q (w 0x2744006844710de 0x12c400381dd000a 0x9e41338230800f 0x178c12182bd00d7) (w 0x1d9414d82ef016f 0x1c10840b98b9a 0x404468420383ba 0x794305856e8203)))) (q (q (q (w 0x79a108c1bb044e 0x167c27885770152 0x1f4c2ef85fd0b0a 0xca4196832b0422) (w 0x27442ea827f0f3a 0x12e409380d30fb2 0x117c1018007001a 0x86422e836d10de)) (q (w 0x16002844703ba 0x274424984b50201 0x77410c800d000a 0xb243c04005800e) (w 0x1d43744005800a 0x111c11e4007800a 0x1d619c8a1c801b 0x1d02054c28f0e2d))) (q (q (w 0x10341d9410181ce 0x2a400441278822 0x79e06d87028153 0xd4426f89071481) (w 0x8462e789b68407 0x86606d80e70dd5 0x51600c80170289 0x43c01ec3390079)) (q (w 0x93e073862a844f 0xce44f080a302c9 0x28e2f184e9021e 0x99e00980190d61) (w 0x9be3ff80db0ddd 0x5fc36989b10f09 0x1a3c10242c782d2 0x170419d81ef04c2)))))) (q (q (q (q (q (w 0x69415c82bf0462 0x41c08686bb0112 0x1734163893b01e2 0x111c064810108ca) (w 0x111c22f80050e4e 0x404433862a8203 0x4061378005088e 0x434050814902c9)) (q (w 0x406080877a8143 0x1aa2054c4470151 0x84c1a5860501fe 0x892083c5d5065a) (w 0x52623780b501fe 0x7be0d385590421 0x84617782ed000d 0x27a2109c0db0dd9))) (q (q (w 0xc6c328426f8aaa 0x25ec37c42c7862a 0x1c0c00586c88593 0x137c21183c10122) (w 0xd842e6838102ea 0x12f425d848d0292 0x19320a4c5d508ca 0x62412684f50aee)) (q (w 0xa5415e82bf0462 0x1f7c2d98605051a 0x17342ea844709c6 0x1c0a486f8859b) (w 0x21bc379845d08be 0x3437684470202 0x5260ba8202801b 0x117422f802b001a)))) (q (q (q (w 0x40425d84bd088e 0x111c11e87030df2 0x2814121806a801b 0x17342f187ff0192) (w 0x34108829b000e 0x8b43c540078972 0xa5440381fb069a 0x41c11287170b5e)) (q (w 0x14392817501a6 0x12ec25e87ff0056 0x40422e836b14a2 0x1da2006c9d1088e) (w 0x1ae1c0838f0fe2 0x2f436884390edd 0x108c035846f01e2 0x5d406984df044a))) (q (q (w 0xd8406488f10126 0x111c43787ff08ba 0x1e2c1a6406b8baa 0xaf415f83130312) (w 0x1c5c14685af052a 0x5d40698107044a 0x1ffc01580c90b9a 0xdac52884bb097a)) (q (w 0x2744223810108ba 0x1c00682f300d6 0x3608084bb097a 0x3fc335838b08dd) (w 0x34c26f822507da 0x5243b7406b82ea 0x1174015800d00d6 0x111c25e84bb0ffe))))) (q (q (q (q (w 0x364e881010baa 0x34035c0050e65 0x1cec14186dc820f 0x3c40a4c7d9017a) (w 0x1754223841108de 0x8c414c895c847b 0xa3415e82430646 0x28443e987170aae)) (q (w 0xbfe3d583810b9a 0x34c17f82cd0fb1 0x32417989d1088e 0xd340aa80a4859b) (w 0x1f643c7828304b2 0x24ec05e81690dba 0x188c30980770192 0x2d407f86050bfe))) (q (q (w 0x1194166846f01e2 0x274400285d5088e 0x8f44688499024a 0x40425c80c90172) (w 0xdb4083800d13a2 0x117c003836706d6 0x138c27b4077888e 0x111c03b845c814b)) (q (w 0x2e6134816480ef 0x275447285f10a05 0x1f4417985cd034e 0x11741b080c900d6) (w 0x111c006807708be 0x32405b4007800e 0xa6c2e684b90ffe 0x1d5a003c0070422)))) (q (q (q (w 0x117a006c70301c2 0x1ae22380070432 0x1de2ef833b1309 0x2de19d83350301) (w 0x1fc2083c0510e7d 0x108c23787510702 0x137c04980ff0fbe 0x34c3918875044a)) (q (w 0xdac1eb80a902ea 0xd844e880050baa 0x111c003845f08ba 0x40425d84bd00d6) (w 0x1ac028874e80d7 0x1ae0808007020e 0xac0ba82030ead 0x12ec03584eb00a2))) (q (q (w 0x1c22f845d097a 0x1d32035c4470202 0x111c003845f01ce 0x8643ff406b80d6) (w 0x1d5c07387fe8153 0x5a44d886ce8203 0x1c8c41880a302fe 0x2a408080e7058a)) (q (w 0x12e400287ff0192 0x39c003806b0e9a 0x1ae25880078ffe 0x104437c84471139) (w 0x124c3b284b511a2 0x28e03589d1000e 0x8c2054c93b0e65 0x1b1c0bf809b13be))))))) (q (q (q (q (q (q (w 0x3ac07686dd0be6 0x16740a482830ae6 0x1f6438a80f10e76 0x14399877b0b9a) (w 0x105420684110972 0x124c25384b511a2 0x28c4e8806b000e 0x173c0d3826e8147)) (q (w 0x74447d87d28203 0x104420a82e30366 0x1e442f188d10672 0xa6c0038493096a) (w 0x1439980a30422 0x26412240a380d6 0x266a04cc19f034a 0x12c43a641078bda))) (q (q (w 0xba2051c0a3000e 0x5262ea816b01f6 0xc743c382731495 0x234405387d902da) (w 0xb2423083f30f22 0x124c223806b0df2 0x1e05182a9000e 0x9a42c983e102cd)) (q (w 0x87410f81d10546 0x89c40788130bfa 0xbc42f1810f0672 0x1c25c80a78eca) (w 0x1e03580050e66 0xa3c0aac9db0ef5 0x28c035800702cf 0x1ae319819a800f)))) (q (q (q (w 0x28e2e781a71499 0xac02484f30c4d 0x117449e846909b6 0x111c41987ff016a) (w 0x2d600384b10baa 0x283a0b5c0e91199 0x17443774203851a 0x2d600380b5134a)) (q (w 0x32426d81690309 0x1c9a0c2c4650ffe 0x3c40c24225800a 0xc042d941859066) (w 0x612113c60f09de 0x2d400287ff049e 0x2d62588225000e 0xabc15687fb044d))) (q (q (w 0x27c02d418588c2 0x269405a405b8396 0x62427a409f800e 0x72e04f877a816b) (w 0x3c43b2829b1025 0x1d3404f80071066 0x8443b24225813e 0x89604f82250e9a)) (q (w 0x1c11285d10df1 0xc9415d4225813e 0xbcc14d82450132 0x133c51942278b9a) (w 0x249c326423d898e 0xa0c3c7832d0656 0x18140b486dd0fb2 0x32401580a9017a))))) (q (q (q (q (w 0x3f407f845f08ba 0x20cc07882270eca 0x1422384650e66 0x27c0e5822513a2) (w 0x93e04f874d000e 0x1c4415f80bb004d 0xbcc14d8099044e 0xdb430240278b9a)) (q (w 0x2754230864d0fa2 0xd341898157063e 0x1e3c141832d0656 0x2f43ec81690dba) (w 0x274422384650152 0x1439980270eca 0x69c2ac89f28133 0x1a04302836d0fa2))) (q (q (w 0x17cc3ec857312da 0x1f402d87ab0462 0x118436383610c36 0x26406480eb01da) (w 0x11a41c084b5095a 0x20cc07880fd01fe 0xbcc2e680270eca 0x142ea84470e66)) (q (w 0x72c11284a713a2 0x1d341278007013e 0xb45044027813e 0xabc0c2838900b7) (w 0x204c0e8828d0fa6 0x11843c885d5101e 0xa340c24099888e 0x7dc2ac89c30fa2)))) (q (q (q (w 0x5dc36e40a98f22 0xf1402e80910262 0x2a623083610152 0xd9c3e989a30fa1) (w 0x26405487ab0712 0x11a41c083390ef6 0x3c407c80f508c2 0x26fc2e888330eca)) (q (w 0x119424686f90592 0xaa400385d5088e 0x27c0028733004e 0x2a6092816a8133) (w 0x16ec51985830be5 0x204c26384cf0626 0x4943c880a702c2 0x1d9417880f1007a))) (q (q (w 0x61402d403d894e 0x16e230845f055e 0x2a422f803d08c1 0x111c2ea84690092) (w 0x26441980050e66 0x1e0038027013e 0xf618d81950555 0x1a04cc4371381)) (q (w 0x9c04f877b13ba 0x9e00b8266800f 0xd2a04fc29b13fd 0x712053c32d04e6) (w 0xda452b40a984aa 0x33c06f860e82c3 0x6160d389e882d7 0xeca0cac2350335)))))) (q (q (q (q (q (w 0x14443f141cb87de 0x15a42b381b303a2 0x89619c82e283ef 0x1439c85d503ee) (w 0x1dac108829b0bc6 0x1f72108c0070ea6 0x20943f183670202 0x1ce42b485670baa)) (q (w 0x89e1b08005000e 0x11843ee80c913cd 0x2d440c424f82be 0x966064802b057e) (w 0x10ec26086930d0d 0x3bc2ce828309a2 0xf3c1e985650fd2 0x1ffc133c56707aa))) (q (q (w 0x1734127822704b2 0x1ce43cd83cf0aca 0xa5c1468753000a 0x1c2b4856b0b66) (w 0x96622385d50422 0x57c12785cf0fb9 0x117c11888c8849f 0x1f8c2e6826700ee)) (q (w 0x96407f846f071e 0x93c11384b90422 0x15a42b585b3051a 0x175422380050e72) (w 0x1c3c080070ea6 0x1184113826684b3 0xbcc37f80db0ffe 0x1d4c12c84470f02)))) (q (q (q (w 0x96600380050e72 0xdb43ee85cd0309 0x1f8c3d88a110aae 0x93c2888361044e) (w 0x16cc14682cb08d2 0x111c41980fd01fe 0x159c1e9856b0baa 0x1bfc179879b0ad2)) (q (w 0x1d4c10882590ba2 0x3f600280070e72 0x1ce40fb85e30449 0xa34147876b000a) (w 0x3f42b4856b0b66 0x3fe00384470baa 0x283a0c2c7d5000d 0x896095821181e2))) (q (q (w 0x7dc146818509a6 0x38439c876b137e 0x1407f88350dfe 0x15ac2ea85b3051e) (w 0x1c07e8569088e 0x3fc108883281ff 0xa34147876b03ee 0x15ac2ea84470b66)) (q (w 0x1400387390ad2 0xacc293400581fa 0x3f606d86f8800f 0x137a07fc1a31129) (w 0x3ec0bc889d130e 0x4760bd811c830b 0x1c2c47088950301 0x824106825d0462))))) (q (q (q (q (w 0x69c049855903ef 0x89e04284fc8423 0x2120fbc1a703ed 0x21628084fd0076) (w 0xae414e819f0301 0x6fc288424f857a 0x9a42fe41bf8b12 0x232c1ad425982ca)) (q (w 0xa5e0d982d484cf 0xb9a159c1771089 0x70451142c98212 0xb362ac88e28597) (w 0xbfe14482870301 0x6da180c6350c29 0x8c15841b78656 0xc1e2ca88088607))) (q (q (w 0xb820b0c35102c1 0x15cc430426584ca 0xcbe02a85268613 0x1cb219ac5471359) (w 0x14fc3e8434590a6 0x164429243478fb2 0x1d5c2a6872286af 0xde40d4826e8707)) (q (w 0xe3e14788b08717 0x6400980170d65 0x20dc4a888188727 0x22040ca87f2875b) (w 0x1f8429a87da832b 0x60414c8356878b 0xdd442b43578bbe 0x172422b89310797)))) (q (q (q (w 0x3fc4e98357054a 0x177c273838b0d76 0x14fc3c243cd859a 0xf343bf43cf800a) (w 0x152c29a87270eea 0x1df42e587850a9a 0xf36002852d079e 0xc9a1e7c05f025d)) (q (w 0x164416143278616 0x7e62c381f88587 0xce408780b913f9 0x31c25184588173) (w 0xa8442f8311018f 0x18e03181e887d3 0xba0f4c4c51259 0xa6c529402f8bca))) (q (q (w 0x27e176809e87df 0xcc21fbc54111ed 0xd5447f43318a9a 0x10f61a888188877) (w 0x9e222bc53d14c1 0x17944bb42798bc6 0x12364e888b488b3 0x250a24ac3531421)) (q (w 0x176c0ef435386a6 0x846179821083bf 0x19aa0dfc5db037d 0x1774342449d86a2) (w 0x5600a80a0893f 0x6c2050c56703f1 0x17643e041b18bba 0xd4e022835283f3)))))))) (q (q (q (q (q (q (q (w 0x118200ac3e10029 0x163c04e44a386ce 0x14e40f244c1899e 0x133e49a858c898f) (w 0x9e2269c177025d 0x154c175852b08f6 0x60416181d50b22 0x17b42f184e707d2)) (q (w 0x20e041813a88f7 0x1ba226cc0db0de5 0x39c3a344e581b6 0xde4040835889d3) (w 0x2060f7875d03ee 0x93a0f7c0db0df9 0x8c423d424f8462 0x22a414d85cd0586))) (q (q (w 0x15343ec447b89ce 0x3d41d644ed8e66 0x214c4dd8344875b 0x20dc44282b0868b) (w 0x1429680e7063a 0x1ce42a687e889df 0xfb425d849c89e7 0x137c44d802b081a)) (q (w 0x12c40ba845d08be 0xcd427583cd088e 0xd1627983450752 0x13d6392854d0edd) (w 0x172c25385ef10c5 0x14a61f6843c89ef 0x14ce2de85c505c9 0x1427683450009)))) (q (q (q (w 0x12f40d88494868b 0x174407d889d025e 0x111c06780df02f2 0x93e2e6824e89db) (w 0x13b41f6852f0879 0x61409784df008a 0x33c0bc80fb113a 0x117c22e802b000a)) (q (w 0x80c02d4185888e 0x4ac07880f901ea 0x1e6422389cf0baa 0x1e7c07881d1013e) (w 0x1e841d487f90256 0xf3406d8179000a 0x16e0028839068a 0xd1a04fc8bb0789))) (q (q (w 0x16e002809f00b6 0x143cc88af068d 0x143f583468407 0x3c40b4893a878b) (w 0xc4c2328715069a 0xa145238381057a 0x734105826b04c2 0xbcc127821d0446)) (q (w 0xf1406482030b9a 0x1e8404f805b0126 0xd14002852d079a 0x5e407c83ac80b7) (w 0xd443f186fd05d2 0x111c2ea845f07e6 0x14d43a84203906e 0x14d43ec424f8eae))))) (q (q (q (q (w 0x227c00c42858fa6 0xb3437882a5854a 0xd5c1c583cb13a6 0x1d5c2a587470bbe) (w 0xd1427380ff0b96 0x13bc002852d00b6 0xf3402d85cb09ce 0x93c457828485d3)) (q (w 0x402142c00505d2 0xd1402d82851332 0x69c2f884fe85d3 0x14b422388970146) (w 0x14142805b068a 0x524108870286a3 0xd140ee87e90f6a 0x80a0a4c28500b6))) (q (q (w 0x14d43e987af0422 0xd444e887ef0292 0x141e682e9061a 0xd1402d828509d6) (w 0x80e25887d88293 0x284c3af82110425 0x16c1a282850192 0xba627680fc8423)) (q (w 0x141c17484b10df1 0x1174101854b0422 0x16c0808361088e 0x5240028345050a) (w 0x12c43d54211879a 0x152c10882f30102 0x324223845d0406 0xd84002852d0292)))) (q (q (q (w 0x16c14283450202 0x37c0fc871c8407 0x1c0c3f68185019e 0x111c3f487d90fce) (w 0x1f4c27686fc830b 0x1418681850a6a 0x20404489e2830b 0x61417981f711ca)) (q (w 0x284c4e882030fde 0x14b41e681490192 0xa140d385cb000a 0x1eba02dc34500b6) (w 0x1b52040c7b50a6a 0x52623582b1032e 0x1f0a0c2c06f0f4d 0x78c158419780b6))) (q (q (w 0x3bc48a41f9869a 0x1134157860f03c6 0x125423485b106aa 0x2452101c4dd0852) (w 0x16c3bb42118c1e 0x842174c179050b 0x19c07a87c30976 0x4c409584db09be)) (q (w 0x16c3c487bf0ae2 0x12f4384859e8423 0x15341a5820304b6 0x7e4163819704e6) (w 0x1ddc108860f0c16 0x15c43c487bf0e92 0x4ac07a813100ce 0x16c28385d512d2)))))) (q (q (q (q (q (w 0x80e02d872e83f3 0x1bd20fcc2e903f2 0x1ee20fcc1f900b6 0x7e60fc821180b6) (w 0xba60e885e70a09 0x5b415b886b0691 0x1b621a2c31d1406 0x81c3d282890016)) (q (w 0xabc1ab818901fe 0x283c14685c50542 0x3c402e81d10f86 0x1ee40bc812b0262) (w 0x7e402d874900b6 0x5e41124351850a 0xd442dd87b90eee 0x8960fc81d100b6))) (q (q (w 0x18141d9836514a1 0x3d407c846700d2 0x10cc4d7812b0262 0x1eec3e187a702f2) (w 0x16c3c487bf0f72 0x526163814886a3 0xd9618b831f0ca1 0x7e42aa855706a1)) (q (w 0x1d8414282250a5a 0x7e602d86f500b6 0x18fc22789290c91 0x8d417e81c5143e) (w 0x1d1412a80230362 0x209c52c82d510aa 0x3ec4e885dd051e 0x1774147882712de)))) (q (q (q (w 0x16c3a441b181f6 0x7e428388550362 0xac4116834c8363 0x6c437a41c58636) (w 0x9f40f541b180b6 0x8960bc834883f3 0x6c207cc0f9079d 0x6c602d874901b2)) (q (w 0x1bd213ec01d06b9 0x1b320d8c05b0362 0x182a142c27f0506 0x38c30542b181a2) (w 0x38c3fd435181a2 0xeb6087880e81c7 0x2021e2c3210eb5 0x14dc39b4081861a))) (q (q (w 0xc3646e873d0e5a 0x7b21e6c365147d 0x9b41a541ed8856 0x7e21e6c3cd065a) (w 0x10c24641f980da 0xd2413d81b6879f 0x7c0ac4447869a 0x4e20acc0d70262)) (q (w 0xcc43f4446b80f2 0x123632f87568663 0x140c27f84e70abd 0x7ac1b085730312) (w 0xa0403688e90b46 0x10fc013406d8752 0x12ac26d42818882 0x12ac48a443f8976))))) (q (q (q (q (w 0xd9224ac4dd09b6 0x13b632e8447014e 0x229a277c26b0699 0x111a27fc5650ace) (w 0x113c0c5436586ca 0x9403886150c06 0xe2424f83b3076e 0xb1c223418b93a2)) (q (w 0x1c0427643898cba 0x7de2ac81f6889f 0xbb419281070461 0x97a083c5e30536) (w 0x21ec064819f10ee 0xbb414d8107140a 0x1dbc2a5875e820f 0x1bf429a87028a0b))) (q (q (w 0xd1606c83448a73 0x151e3c285350efd 0xd92181c3030261 0x15260b682b70e3e) (w 0x158e2e085c503b1 0x148c29280590749 0x16fc2ab8518874b 0xb5c30545198b86)) (q (w 0x10042f942d78e3e 0x15be13082068adb 0x1f722b8c41d0b25 0x152c29f87b10d3a) (w 0x1e02279c7e909e6 0x155c29345798662 0x10cc27f45838736 0x10cc3ea45898fd2)))) (q (q (q (w 0x1a743f487b1125e 0x1f7427985790e72 0x13ce3b587cb0fc6 0x1b841cd80910fe1) (w 0x108c21984390f62 0xd843ea87e909fe 0x1f2c2bc873902be 0x1fa22c5c7e309e6)) (q (w 0x13ce2c584f30a7e 0x16222c5c44b08c1 0x70a2c8c4f30a76 0xe4433d86470af2) (w 0x14d428785110096 0x85c1e985910fd2 0x13cc2e985690ace 0xd9c0af404b8faa))) (q (q (w 0x85e247847e8387 0x11b21c8c84708bd 0x6d4199446d84fe 0xcce0bd84dc836b) (w 0x3740da82f705a9 0x2a32279c28f019a 0xa3c110457981ce 0x4c4156804100d2)) (q (w 0x16417542218256 0x1d2402d874a80b3 0x16561b3894c8b23 0x16ae345805b142d) (w 0x179423e85c30a55 0x14de29b8a6a8b7b 0x16fe2c783a11441 0x8609780210255))))))) (q (q (q (q (q (q (w 0x81a077c0ef0fd1 0x17460d485010066 0x1776367808f0e8d 0x117c02080250875) (w 0x17ae095813108c6 0x4bc02180450a25 0x10c51146138e0e 0xb3c010812f052a)) (q (w 0x175c48d898305a6 0x1d8c02d8760852b 0x1ddc0028778859f 0x1b621b806c8c37) (w 0x15ee32986ab0af5 0x51230ec17f0db1 0x72a311c4c9098a 0x15f428141cb87e6))) (q (q (w 0x354074820087e7 0x107c2fe4201851e 0x135220fc1650bc2 0x112c22f44d581aa) (w 0x107e265841e8c4f 0x17aa265c4b908f9 0x26442874629881a 0x484507462b8a22)) (q (w 0x18be26684868c5b 0x20142f0835d06b6 0xf9451981791452 0x18c623283db07be) (w 0x132a31ac8050c5d 0x132e1d489af091e 0x26bc25c8805090d 0x1784232835d06b6)))) (q (q (q (w 0x17841ae835b0996 0xf6c1ef8a330c62 0x12e428f44cb87ca 0x41a28fc47d0782) (w 0xa5437886c10b9a 0x41e1a786a50fee 0x1b1408380f10c5d 0xe4c048851f0912)) (q (w 0xd741ad83590996 0x9ec4fb801b0bc2 0x18c41a5827f0d62 0xf941ed83df1466) (w 0x14d4361401b8d72 0x9ec11d88c30b3e 0x182c32884470456 0x4bc0d98043019e))) (q (q (w 0xd7c16a80211396 0x175c1ad834f0d4a 0xa3414e85850d72 0x1b142e685c90bfa) (w 0x133424380f10222 0xd6c1af832d0656 0x28cc2f0863106ba 0xca41f283db07be)) (q (w 0x1734443401b8036 0xd7400d86c10536 0x1fdc35c401b86be 0x3c400d86f10c62) (w 0x17841ae835b0c5e 0xd741ad86348037 0x1b12083c5e108ca 0x182a00dc1070036))))) (q (q (q (q (w 0x18aa083c0cf01be 0x1a621a7c6810cea 0x6c498435f8d46 0x6e1ed83e507be) (w 0xf7c1ed83e50b56 0x148c0e885608727 0x71c0ce43df8a56 0x17fc30586330c8a)) (q (w 0x11c01480fb01ea 0x22fc0f58131025e 0x67613f854f00de 0x71e2db83ff0ad9) (w 0xaac15680e90335 0x1afa1f2c3150522 0x1afa265c0eb01da 0x262228fc07d0112))) (q (q (w 0xd92027c4e3009e 0x131a16bc0f305ae 0xcbc0ec44c784fe 0x8ec119834c83b3) (w 0xcbe03088a48467 0x23e22a7c4e70e1d 0xfb41b945618aa2 0x15b60b8834c86e7)) (q (w 0x5ec0bc85dd0dd5 0x9dc1cb80128b57 0x1bc4447829884ef 0x293c2f280ff0b06) (w 0x93c2e584e70716 0x93e29687990706 0xd3a1c1c06f1205 0xd721a7c9071292)))) (q (q (q (w 0x31c4594583809a 0x16de3118800818f 0x18c609085e9090d 0x18d603480610c09) (w 0x137c31bc1750e81 0x18fe3a684a70846 0x1224320c5e91355 0x112c0da82d48c87)) (q (w 0x10cc4cf46458b62 0x8640b685ea8c8f 0x2652324c7530dd6 0x93c2c8464b924a) (w 0x16b427084f6849f 0x193e0ba874c89ef 0x127232ac02b0939 0x117a24ec45b12a2))) (q (q (w 0x16b4268845d0caa 0x1956483834f1402 0xe4a32bc1111085 0x30416e85630716) (w 0x114c0f485c900aa 0x149c2c783cb028a 0xe6c01784e70aa6 0x16442f087570b96)) (q (w 0x172416e82a68183 0x13dc22981e9094a 0x188c2f085cb028a 0xb7424345638b22) (w 0x12c4324465f8b8e 0x158c335c4090ccb 0x6cc28885150702 0x1d243758179120e)))))) (q (q (q (q (q (w 0x1d0412784890e9a 0x3043a885d30eae 0x14462c885cb0796 0x142c0b580f705a9) (w 0x12741a784610b5e 0x174c48384a90e3a 0xd4c452843c893b 0x17ac22e802b019e)) (q (w 0x5121a9c907093a 0x5e448381e90cd6 0x1d5c3a687490dd6 0x12243a085cb0796) (w 0x33c51641e98b22 0x4ac09781bb0382 0x7a40788a430042 0x1d241d487430e7e))) (q (q (w 0x1d3400586eb02f2 0x93c2c884890b96 0x1d442e987570e82 0x4842c840cf8182) (w 0xbe407f85ec83d3 0x121c2e3883d13f6 0x178424480cf03d2 0x16442e583cb0c46)) (q (w 0x174439140cf8a22 0x314135827f06b6 0x13dc2b984a50b3e 0x9dc28784fb0b92) (w 0xe041ce83bb08e6 0xf2c3118511019e 0x1d0412787490b96 0x174c2c885e10eae)))) (q (q (q (w 0x18c2062c0c10ea2 0x11241a9873f099a 0x143c1a789490702 0x1d4c3a185c309c2) (w 0x1d2427583a908ca 0x12243a686eb02f2 0x1d5c3a0824f0b22 0x33e06087510ba6)) (q (w 0x140c2bd81890295 0xd2c17e85730466 0x1c8c13f80b30b3e 0x33c0628559077e) (w 0x13ac3a980c10ea2 0x5e412789070b96 0x1d5c3a084890dd6 0x3162c8874d0e92))) (q (q (w 0x1992067c4a91015 0x161401787510b0e 0x1bac0bc8907018a 0x1644244874d0e92) (w 0x33a062c7570e82 0x1d2426e84df120e 0x17f4194834b0b32 0x1d4c3a1857d0c46)) (q (w 0x1d342c385e108ca 0x16442c2802f0ea2 0x17ca017c7570e82 0x12e425385fd12c2) (w 0x2282067c4dd09be 0xca42f985fd094e 0x16641a6834b0626 0x17842e5802f019e))))) (q (q (q (q (w 0x1d042c885850e9a 0x1d043a681750eae 0x137c2148654805f 0x1d0c24881751136) (w 0xea42c884650ea6 0x1d043a4802f09d6 0x3043a885d30eae 0x1922067c4a7049e)) (q (w 0x12e421484810222 0xfac0ba889b09be 0x178425380cf028a 0x1fd43ab87410e92) (w 0x17f20a5c0c50b22 0x226c12484b9064e 0x11042f9840702ea 0x17842e5857d06ea))) (q (q (w 0x7a63a087490b22 0xb4c2e482db0e7d 0xe0428785af09c2 0x17f423e80f10652) (w 0x52c0f486230b6e 0x16442f0802f018a 0x1d042e5800b0d9e 0x3043a885d30eae)) (q (w 0x9dc04e4249849e 0x2c3678623028a 0x93c3ab87410b96 0x2762c8824908a6) (w 0xac06d80d3079d 0x117413f81eb03ca 0x129c39181890c02 0xdd40f488150a06)))) (q (q (q (w 0x11142e1809d0afa 0x1b3c3a483a90492 0x1d5c3a085cb0016 0x1774056409d849e) (w 0x10142c9821904c2 0x1b3c3a483a907b2 0x2b631f80c104d2 0x9dc1e080870b05)) (q (w 0x11741b080ad0c46 0x52c222845508be 0x1644253863f019e 0x2c3678749018a) (w 0x93c3ab87410b96 0x2c439f40ad813a 0x1bac13f8a450696 0x1342ee87230726))) (q (q (w 0x1742d58091010e 0x1b3c06283a90b22 0x1d5c3a085cb0016 0x8cc330404d849e) (w 0x167c217842902d2 0x98413f89ed015e 0x15642c984910e46 0xf041e4839704ee)) (q (w 0xbc06284eb0e86 0x1d042e5800b0d9e 0x274134824f0eae 0x1644311804d0182) (w 0x134211899e809b 0x1d043a4845d06c2 0x11f41c0850e809b 0x132067c4450b5a))))))))) (q (q (q (q (q (q (q (q (w 0x31431180cf0962 0x1d242c885e1005e 0x93c06087510ba6 0x164c52485f2805f) (w 0x2b401783d90afa 0x1d3406085cb013a 0x13603f83c0805f 0x1d243a682191395)) (q (w 0x164408886eb01e2 0x15dc491859e813b 0x1cec33240ad8bc2 0x1d4c3a18653092a) (w 0x10a433240c1920e 0x241c060825b0b42 0x2b417e81250e92 0xd341a583290e9a))) (q (q (w 0x1644127802f0e9e 0x165c05a8206815b 0x138c28988090366 0xe041cd87510ba6) (w 0x188c2db8487077a 0x1784017874f049e 0x244135809d0b22 0xa0c367827f0e46)) (q (w 0x138c4a48664816b 0x4943a4874f0ba6 0x275a060c24f005e 0x1fc424381c70bea) (w 0x3162f0839b0aae 0x1d44067c0c10e99 0x2d41f58441018a 0x1c8c048809d0b22)))) (q (q (q (w 0x2b414186cf04fe 0xfac06740b58626 0x1fc41bb835c818b 0x3143a8839b0a32) (w 0x9fc39180910882 0x115405682830d9e 0x275a062c591016a 0x3043a885570b1e)) (q (w 0x3140a2874d120e 0x164405a85c308a6 0x2b413f87230e92 0x111410c8600815b) (w 0x1e543a840b58e9a 0xe041cd85850183 0x2d426684870bfa 0x49405683490652))) (q (q (w 0x1784017874f049e 0x2b604e87490b22 0x11fc1c0839b0181 0x1d3c12785850bea) (w 0x2742c88489005e 0x137c2cc834a816b 0x1d442e988090962 0x11fc19483810736)) (q (w 0xbc3a7824f0bfa 0x1d242c884890bc2 0x2b437580b5013a 0x193c3a68591099a) (w 0x2262017c7570e82 0x1141ca409d86c6 0x293a056c3b30772 0xb9a05ac4e70aaa))))) (q (q (q (q (w 0x3062f482a30236 0x262062c22f0695 0x6ac50340cf8a82 0x516177868d01d6) (w 0x52e273855501fd 0x71e08981090d71 0x22ac06e8023104d 0xde01b840681bb)) (q (w 0x171c1c0884912ad 0x7a6090848108fe 0x16a2103c02506dd 0xfa210cc5e7073e) (w 0x179c175830b0bda 0x87c2e7829b09ce 0xaf2061c0c308aa 0x87e14d830b05b2))) (q (q (w 0x173c273832307d1 0x87c061422f88aa 0x17242e780bf045e 0x173c2f384e70536) (w 0xa6c05f85c88187 0x2fe2f384e70b9e 0x6ac27e824b0581 0xb0c0c0421f8b9e)) (q (w 0x139c06180bf043e 0x8641ac40bf8536 0x87c280803b010a 0x173c14d84e70356) (w 0xe4c35e40c3817e 0x8be03783b48433 0x8ce2f383a30b51 0xec4b383230581)))) (q (q (q (w 0x1af2124c5cf06b2 0x92428081ad0036 0x149c0ea80c30302 0x2fc2e7829b0bce) (w 0x30e273847b0466 0xdec0eac8730025 0x179c1ad81ad0a02 0x8cc05f85cf0536)) (q (w 0x11ec06183a109ce 0x30e22a8886817f 0x139c2f388b906b5 0x9261d185cf0536) (w 0x255c2f6858103a9 0x179c11783610a06 0xe042e7829b09ce 0x1ed40d683a10a3a))) (q (q (w 0x1cf41f787030aa6 0xfca0eac0bf0aaa 0x922125c01306f6 0x6b412541d583aa) (w 0x30c00d42498b9e 0x139c2f388730492 0xe841d185cf0536 0xdec281401b83aa)) (q (w 0x11ba0eac5cf035a 0x19bc32c851b089a 0xdcc21684270cd2 0x8bc2b08965005a) (w 0x1bd43bb85d504fe 0x1edc3c487bf0702 0xbbc0e382e6845f 0x1cbc3d3822f07de)))))) (q (q (q (q (q (w 0x14b414d85e709d6 0x2fc28e85550aa6 0xb24133422f8036 0x92e14d83ef05de) (w 0x1de43d4806f1021 0x93e00287310dee 0x1412780db0ded 0x92c2aa85530a5a)) (q (w 0x6c2f380bf0a3a 0x143e7422f845e 0x14b400d822f0f86 0xc94160401b817e) (w 0x23aa117c5cf0356 0xfbc17782190226 0x90c12f424b8536 0x1c6445e42438536))) (q (q (w 0x1bc09087a8849f 0x92a037c0f1025a 0x16c0c24145828a 0x1be078806f025a) (w 0x4b637a805b0ded 0x1f0c3db816d0339 0x1bc06d87890f4e 0x1be09682a909d6)) (q (w 0x1cbc0c2c05b0e61 0x1be30d806f033b 0x14b4283824b0242 0x92e05f85550aa6) (w 0x92c08d810900dd 0x15542a9852d0a0e 0x9fc127406f817e 0x92e3d387c30237)))) (q (q (q (w 0x16c3e7811b0f51 0x186c14d812d0496 0x1bc0a2411b833a 0x51445c811a828b) (w 0x14b42a9855500de 0x139c14d85cf017e 0x6ac50d424b8bce 0x17ec17541ab8b9e)) (q (w 0x92410c81d70a56 0x51408d88730992 0x154c2aa801b00de 0xa6c2e780bf0a5a) (w 0x85c12585e709ce 0x6c03781450236 0x2fc29685530aaa 0x1be1b386108037))) (q (q (w 0x181205fc2a10451 0x11aa08dc91701f2 0x2a416a410d821a 0x112c25140a985a6) (w 0x18cc31c85ff020e 0x120a083c06100d2 0x172c1e54145874e 0x8a62a289a883af)) (q (w 0xf12125c5650af5 0xcb44c1424f863a 0x99e2f383de84c3 0x802134c5db0c95) (w 0x14bc309420193a2 0xb661aa86448593 0x113a0c5c5d90315 0x77403642db82ea))))) (q (q (q (q (w 0xbae009821880db 0x173c08081a7044d 0x3dc0b5422789ce 0x185a097c131025e) (w 0x5ac0f8430b8856 0x4bc03480610c1e 0x1ddc02d877880c3 0x154c1bc8500825f)) (q (w 0x139c2a9881a82d7 0x16c3de41f18bca 0xd3e125859c864f 0x2892193c3270f91) (w 0x12244bc4353860a 0xd66266811106ab 0x12521adc4890cad 0x1814307836f94a2))) (q (q (w 0xdd60b4834c86e7 0x1e4a086c17f0219 0x112c0b043938b72 0xe7e231845f0892) (w 0xe8608a848913f1 0x10ea1dac3630495 0xd9c23184a307f2 0xef606d85ea8777)) (q (w 0x121a1dfc01b0f91 0x99e2f382670bf6 0x1a408385ad03e5 0x602034c1310946) (w 0xbc3a3410790be 0xf1646d8486805f 0x144a1e5c63514a1 0x11142d682d512ea)))) (q (q (q (w 0xcb430443df8b62 0xfbe015837087d3 0x5821f9c0250f05 0x10cc0174161924a) (w 0x1d34258875709be 0x18dc3a6402f8e92 0x5b4034402f805e 0x1f144d2877880d3)) (q (w 0x110c20c8014880b 0x1e405780ab07fa 0x174c1df40158136 0x3cc4cb407992e6) (w 0xc1432983528157 0xecc46a85a0815f 0xd4e03f89b2860b 0x1f3a1dfc0dd05ed))) (q (q (w 0x13410c4197832e 0x136244867f0736 0x1ff416a82550595 0x27d2165c28f0bae) (w 0xe8410c43fd8bc2 0x2a0209ec9a7027a 0x112401283ed01ee 0x4ac26f81310896)) (q (w 0x36c30089cd1136 0x137a1d0c16f0962 0x18e40f94407881a 0x17542e987c88833) (w 0x10ee10887c4885b 0x1c4c05283f5040d 0x10f618a8470840f 0x4a220c47913f5))))))) (q (q (q (q (q (q (w 0xd4017401386f6 0x86e2a0821a806b 0xb4c16880470401 0x15bc2924047851e) (w 0x862100c2990302 0xcb42674115822a 0x45608a897e86f7 0x42e08a810b12fd)) (q (w 0x130208ac1111215 0x5c17543998732 0x26e437240178032 0xbae0dd84c68033) (w 0xba1f4c32b07d1 0x22342f540398072 0x1ce427289cd0962 0xe5c08a44438dd2))) (q (q (w 0x113640f802e822b 0xba041c17f0105 0x3640e2429f853e 0x67c017444f82da) (w 0xaee15d802e833f 0xba15fc2bf005d 0xb0401742bd857a 0xae615c802e8583)) (q (w 0xba075c0eb005d 0x173401740ed81da 0x11be2e7802e88d7 0xba179c2f3005d) (w 0xbb401741a5834a 0xbbe177802e85db 0xba14dc29b005d 0xc8c017429d853a)))) (q (q (q (w 0x69e0d3802e8647 0xbe20d6c1ad005d 0xaa417a42f98552 0xc96192802e85eb) (w 0xa9a238c87b005d 0xc3c01742a78552 0x8c6118802e861f 0xba122c245005d)) (q (w 0x23b4017447991a6 0x1276470802e88f7 0xba260c68f005d 0x286401744c793aa) (w 0x142e503802e89ef 0xba287c70d005d 0x98c01740bd817a 0xf461e8802e84c7))) (q (q (w 0x32080c101005d 0x28c017400d8552 0x1446454802e8147 0xba274c2a909d1) (w 0xaa40d841f783ee 0x90e121802e8363 0xba0eac1d5005d 0x87c01742498492)) (q (w 0x89e113802e843f 0xba01bc2a9006d 0x6ac017422f845e 0x6e00d802e8357) (w 0xba154c393005d 0x4f4017407980f2 0xe4e265802e827b 0x1fea017c21b005d))))) (q (q (q (q (w 0x224210dc36d1082 0x9401184610b62 0x5ae273816a86db 0x1722265c5b50e11) (w 0x27ac0264513853a 0x1334444404d8736 0x155c16f85bc8a2b 0x170c23f89d30b1e)) (q (w 0xb7e1cd85e508fa 0x14660da80630c15 0x147616885af1255 0x147200dc01b0069) (w 0x1f3a28ec1bb0bb6 0x1aa292c55100da 0x10e43e7406b87d2 0x95c12d885c8a57))) (q (q (w 0x153413885a10bae 0x96e14f82bc84af 0x7de287851f03ed 0x1012297c00b0f89) (w 0x5fc04d81650972 0x1f3c2a6852f0db6 0x3b440287b708de 0xd4a297c3290726)) (q (w 0xd2c0b48175101a 0xd4e1d483930a5e 0x5a4258852b09bd 0x1b6c09f8139101a) (w 0x201435f810d00fe 0xae415e81ad053e 0xc4c3db846f06a6 0x9fc3e743538752)))) (q (q (q (w 0x7e436d435386a6 0x6b414f86bf021a 0x11bc15c82bd0312 0xd4c3d485510626) (w 0x14ae24589b483f3 0x11bc29585250db5 0x7e41c983530f52 0x1aac41d839e83f3)) (q (w 0xa0c32985a30b0e 0x1b6c4c984370132 0x1f3c18b831f0a56 0x14b42aa803f0f92) (w 0xe4c3b187a9051a 0x127415d80850192 0x69c26380a303ee 0x1f2c18981f90e62))) (q (q (w 0xfe3db846f09d6 0x1f12051c2830f9d 0x7e61a681f782ea 0x156400ac17f0029) (w 0x9ac051820d0db6 0x69c01f839303f2 0x2f20fcc50f0a3e 0x81436d81b313e2)) (q (w 0x147c03c826b0146 0xa3428587630a1e 0x69c23781f9057e 0xbfc14b82048147) (w 0x2f42b686da817b 0x147c01f807901e2 0xa3428587630a1e 0x11bc0fc82bf053a)))))) (q (q (q (q (q (w 0x4e203cc0a3034e 0x7e4051807906ea 0x1e6287851f007e 0x1cc401f80b30f9d) (w 0xfe3bc81f700f2 0xdca02bc05700b1 0x46c1b740598196 0x1c0448b80f50a36)) (q (w 0x1e402c82b680f3 0x16648b80f90e02 0x161c1c688c108d1 0x124400b4079897a) (w 0x2f6146882c8147 0x167a07cc4350665 0xc6c13d82ab0472 0x1c9c4d2872e8237))) (q (q (w 0x16fc01341f78e66 0x1722013c4e703ae 0x121c0ec82dd0b96 0x179427384b908a6) (w 0x7661cd81f10aa6 0x7dc0ec8553004d 0x766213859c804f 0x1cf421989390e5d)) (q (w 0x1c9c0ba80270e5a 0x32415e40278e66 0x11e070804683f3 0x8e61b1842b0765) (w 0xe42062c0c50691 0x17a40f4429781ce 0x103447e873a83d3 0x1884479834a8557)))) (q (q (q (w 0x1b34142873302f6 0xa0639e84230502 0x9dc2be80370491 0xa041bc85c3072e) (w 0x178439384530b72 0x7dc25c80270e6e 0x1ba426986cc806f 0x3c402e808b010e)) (q (w 0xa0401b847f0782 0x17840fb84b906f2 0x9c39b84530e4e 0xdc23b835c806f) (w 0xde0fb84b908aa 0x1ba439984e51395 0x200439780f10e4e 0x200c0fb84b9006e))) (q (q (w 0x12c42034037806e 0x1c9c0bc872f0886 0xdc24487330dd2 0x12bc405403783ee) (w 0x191c39e40878952 0x1c9c01b872d04ef 0x7dc3948739010e 0xc22043c72f08ca)) (q (w 0xe14093859d09c2 0x1cf4186855f0ba6 0x105401387370b96 0x1cb4043842503ee) (w 0x1cbc0c28733006e 0xde0d6835c804f 0x1ccc01384a704ed 0x199a043c7270e5a))))) (q (q (q (q (w 0x2b4225804501d2 0x27411c84631202 0x17aa04ec43306c6 0x2552056c46307da) (w 0x75428180e70312 0x12dc358840307fe 0xff44be8a450b86 0x1cbc24481170c82)) (q (w 0x9c2e5819d010e 0x1cf448385ea830b 0x10340c286e909ca 0x129c39c889b0972) (w 0x6160ba80270e5e 0x125c36680c906b5 0x1ba439e82db0872 0x61420687250742))) (q (q (w 0x5d40ce889b09be 0x9c25387290e72 0x1ccc393872f010e 0x21e06482c0804f) (w 0x1c20c2c0270669 0x1a0430a812701f2 0x67606a84d50c06 0x104c4c083430b41)) (q (w 0x10cc1d983bb121a 0x3840ce41ad8a82 0x15d42a0891d035a 0x150421983b3008a) (w 0x3a6074821a833b 0x401183950451 0x196c31d867303e6 0x16b451b844907ae)))) (q (q (q (w 0xee420582288003 0x1a606d8068835b 0xd841c083070c21 0x15742e983c9078e) (w 0x9c39a872f0e6e 0x23c0c284230e7a 0xd6410187310912 0x10a439686cd0886)) (q (w 0x5d426f84330872 0x80c398872f0962 0x9e39387330e7a 0x1f72031c55100c5) (w 0x1942047c7b10386 0x1a20c2c9d10a32 0x124114406986ce 0x146430581e305b2))) (q (q (w 0x55c1e683e310de 0x274418f814f062e 0x39406985d70aa2 0xcb419581848093) (w 0x11f409a8486829f 0x6162988594826b 0xa641c5888f0d89 0x7c4273814b0b96)) (q (w 0xd5a0e1c0b50bca 0x1bdc2f2845510b6 0x155427381b10b96 0x70c11341d58296) (w 0x442aa81d5025a 0x161411e85fc8023 0x168c2cf83290866 0x8340d9826b10ba)))))))) (q (q (q (q (q (q (w 0xb142eb82f50412 0xa8422041d58a96 0x7442f6885f03c7 0x8040ea86ed0e56) (w 0x9bc27e80330ae6 0x1b1437981a910b2 0x1bdc2f280b50386 0x139c38185cb0362)) (q (w 0x2d6008814b0aaa 0x69c01d82310581 0x11bc14e82230202 0x52c2aa8357016a) (w 0xb34113403b89ce 0x442aa803b0d8a 0xcb40d74011816a 0x87c14682d105aa))) (q (q (w 0x22b201dc5d70456 0x1edc14c851308ea 0xb5419580fb0076 0x177c0d9852305a2) (w 0x742aa84e711ce 0x175c3df846f13a2 0x144c07f82988077 0xec06d8461088a)) (q (w 0x155427388e70bbe 0x1214080836108de 0x734118403b8022 0xec14682c111ce) (w 0x139c242846f010a 0xee00881a90aaa 0x2d607980f70bfd 0x169c53180430151)))) (q (q (q (w 0x654319863d016a 0xec3bb40438bae 0x1ee201dc5cb0716 0xec2c2859d0866) (w 0x10c3d387c30a96 0x774283828f13a2 0x15cc1c5801d09d6 0x139c2aa81a909fa)) (q (w 0x118a00ec1250b96 0x137c21987a709d2 0xa74100403b82d2 0x155427380ff0b82) (w 0x6a42e5826f0066 0xb0419183568153 0x155404280ff0152 0x6a42e584e70716))) (q (q (w 0x2d625887608153 0x139c2aa85f109f9 0x1f0a080c1a90b96 0x12ac25987bf09da) (w 0x16fc09789dd02ea 0x12920cac9d10812 0x17dc2fa83110b8e 0x1292063c0c7074a)) (q (w 0x21cc22984c5054e 0xb140ca8013018e 0x3fc10080a90716 0x9bc01984e70aaa) (w 0x40425385cb0352 0x17b40f182e8818f 0x139c39581d110be 0x31c05a81018aaa))))) (q (q (q (q (w 0x155407f800f0402 0x9bc01984e70716 0x31e2ef81a90b96 0x3c409d803b032d) (w 0x4400381b305aa 0x31c4b9848b003a 0x8040808361010a 0xe2c2ef826f0066)) (q (w 0x155427380ff0352 0x1e147800f0b96 0x131415385ef0949 0x16fc009887308a6) (w 0x1c008c5cb09ce 0xcc100810109fa 0x6a41c585df04de 0x172c2aa84e701fe))) (q (q (w 0x441674007801e 0xcc1008101000e 0x3fc1c5826f09fa 0x3c2aa84e70b96) (w 0x28e2003c5df0352 0x10e410a40118b0a 0x1e00380a88027 0x1b6a00ec28f0085)) (q (w 0x12da019c6d900b6 0x78201dc3d907c2 0xd9c2bc4043886e 0x31e10680268153) (w 0x9a07fc53b0a39 0x6563e88101834e 0x65e075829f057d 0x137c00cc8930031)))) (q (q (q (w 0x6be25887a6834f 0x120a0e1c0eb04b5 0xaa40a241d59056 0x3c09f80310116) (w 0x202c26d400f81da 0x153400240318616 0x1f603e8026828b 0x28b20f0c209004d)) (q (w 0x4ac09880f301ee 0x113c12886d483c7 0x4ac1a680410692 0x7ce06c831d0262) (w 0x119c1db81cb0795 0x5e44d7886d0a96 0x1dac4e880f50866 0x5b437c40f581f6))) (q (q (w 0x7de18780fb82ea 0x80636481790db9 0x5de0bb817b0df1 0x274c1ab82a50d81) (w 0x139c0a582cd03ae 0x1e7c27a85df0b96 0x1414003852d0fde 0x1e3f7879f09ea)) (q (w 0xd3a0a5c86d0eb1 0x260420a827306ce 0x88440583150e76 0x10cc0bc84dd038a) (w 0x80e2a580e1000a 0xf920a5c0b50295 0x201c31d80090292 0x1144b6871d0cba)))))) (q (q (q (q (q (w 0x12a425789010766 0x168c13d859d04a6 0x4a437640098866 0x1784088862e8253) (w 0x82602d87888293 0x80208ac4890229 0x170432f420182ee 0x2be2b580ae841b)) (q (w 0x4f210ac4c905bd 0x159c267413d8912 0x136244804c8437 0xdea037c54500dd) (w 0x176403c421f8ace 0x8862ef83c480f3 0xdb20d6c5450359 0x138c16440df81be))) (q (q (w 0x89e2d283de8447 0x9a114c289004d 0x67c01341a18342 0x8e62aa8026833f) (w 0x9a11ec559004d 0xa1c01342518aae 0x236046802684a7 0x9a048c091004d)) (q (w 0x22401340938126 0x1ee03d80268113 0x9a0d2c1a5004d 0xbb4013425b85e2) (w 0x7260e4802684df 0x9a0e6c1cd004d 0x74401341d383a6 0x68e0d1802683a3)))) (q (q (q (w 0x9a0d4c1a9004d 0x73c01341ff83fe 0x9de1798026839f 0x9a102c205004d) (w 0x7740ed40278416 0x82e0ee828a83b7 0xbe2140c1dd0abd 0x62404341dd83ba)) (q (w 0x11bc0808500810f 0x179c0e88526850b 0xa2618982bc850f 0xa2e14d826f12e1) (w 0x96c04480c10431 0x80610081308533 0xa7e2f4825b14bd 0x7ca0c1c0db0305))) (q (q (w 0x36606c831d0606 0x66a0f9c1cf0431 0x182408186330006 0xb1c18a831b0c1a) (w 0xb4c0e082ad055e 0xa3c2ed82d1008e 0x40e2c381d88007 0x50c0a081130431)) (q (w 0x11940d883268287 0x50c03e82188337 0x73c09182e08287 0x33414982ae8247) (w 0x20b419b81da819b 0x86433f82a30182 0x4fc045809300fe 0x494107407f822e))))) (q (q (q (q (w 0x30614689da8117 0x4fe18e80b30fb1 0x5a405cc4cd0171 0x22e3b2808b027e) (w 0x16142d7894b1221 0x6ec2ed81df1256 0xca406082e4827f 0x752060c5e10692)) (q (w 0xaec07681330b8e 0x25620d8c1c30572 0x69415c41c18836 0x115441541d581da) (w 0x77e0e8829883b3 0xb8417380bf004d 0xb840e48180817f 0x83e12f85ed0542))) (q (q (w 0xb6016802b104d 0x2240ff81970431 0x2fc0f041ff80fa 0x128c0438a368527) (w 0xa864348462810f 0x64407384b10c0d 0x85e1d382168323 0x86446281c11489)) (q (w 0x1f404481370532 0x7060dd881c826f 0x189c24b898b02c1 0x12c426b88a308c6) (w 0x1ddc3ba87850866 0x1d820b0c5d30ef6 0xa663b2875900a2 0x1d7c3b780b50c8d)))) (q (q (q (w 0x235a152c7650eb2 0x14cc14f85f90366 0x17842e285c309c2 0xa9e08b825b0ba6) (w 0x172c2bf81a309f9 0x30e15180c28553 0x22603e80890431 0x9061208247018d)) (q (w 0x83205cc0b90531 0x25c44fe81231342 0x45c2668339101e 0x6840f9412384b6) (w 0x641ee40bf817e 0x31c11f82290be6 0x9042f080c3017e 0x16ec4b84019841e))) (q (q (w 0x45c04082a70032 0x2a43e8401984b6 0x643dc87ab0ef6 0x20415381230552) (w 0x5a412d8117041e 0x10cc49c4019826e 0x1f9c3d787bd0153 0x2e40b480190fa6)) (q (w 0xa8c04440198532 0x96c08788130282 0x2e619480bc8113 0x16ec028800b0f85) (w 0x43c0bf88130066 0x122c167825b0112 0x20400c843b0c36 0x33)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,79328117759340907537941711575931007920335086705606696),(1,1182079708474388898155156444470049482010329112),(2,6980034645),(3,100062605353014),(4,10323059698187228019510293568550364461403788976168),(5,9002520071909268791313),(6,684608721716158485),(7,40878426359450087310965444868456882228),(8,8818052631172173340720),(9,62128917282833),(10,900816692766187655),(11,14631420108),(12,8486403077948131680296),(13,69822218027972258880102425),(14,2069053393272436344053318327410692),(16,17593863946245),(19,8560118009300832550952),(22,37936842579973),(23,465521069528424331108070006836),(24,17614238565689860760680695702181396512),(26,8412152194057900466201),(27,8449559135999858098228),(28,9002857885867223064628),(29,1810639),(30,454899300049502253),(31,8449572657244570042420),(33,4169450606597618802705),(35,35666484901452295575085077),(36,2150185507567379895967084391505941),(37,7181353014),(38,8523364150336397279385),(39,35667149065325183559393312),(40,53332018733109),(41,604171562854220050073272057888),(43,9076694405056833142919),(44,2292174757820628414921213244342297),(45,712789),(48,123615801330887424110493721),(49,328789163828887559),(52,2109620688360076559624988338225177),(53,2150183025642303247206571399487492),(54,73752924114242076028510225),(55,486444291267928137),(58,1040432681274720422),(59,15503966383),(60,4169432591650964299855),(61,79723788034088),(62,84121834545192),(63,65289927264466362994729108),(64,15436677225),(65,7969682573058819367045),(66,73753035317191153793925269),(67,40545267405183510421194878031982305332),(69,69521167416896396561137705),(70,84122371432488),(71,1026930673384751189),(72,110510650499112),(73,110511187370024),(76,4169459613796873543697),(78,1260133678131243885693762707725487688963866677),(79,15436906601),(80,279808000370424893023302664236),(81,13826097243),(82,468430992873914404),(83,508942495712141344),(84,508960089911664672),(85,144296838723706290810476723457673614516228),(86,262471096758663081733174534164),(87,553994985197125676),(88,257510570782376071020819980296),(89,508942496047636512),(90,100062068449334),(91,1564844),(92,828762946816958515),(96,4361173682033456814522925993861152),(98,35738289020960),(99,8560118009300698333224),(102,29139474259987),(103,4169459612147606102033),(108,3911007016939516330009),(110,247727118711201797),(111,382835107062423557),(113,55528894382085),(116,55531041890309),(117,84122639949876),(118,84122639835188),(119,7181500464),(122,450644330033342736941237608471),(124,436900845800923153),(125,10201079841),(126,83569326858261),(127,3800358080444033851433),(128,125905154768936),(129,4169450606599632183369),(130,25994340335139282386731012),(131,73752998410183410258919596),(133,8523395679932774555780),(134,828746454008995975),(138,118211393167513),(141,34156213156219589218418733),(142,436899746289295377),(147,468426593351049284),(148,55011733039563781911879734),(150,14362542104),(151,1753152),(154,74357129229057803179991193),(158,7933005276386017091636),(159,67103315556994605096820777),(161,534845714311215542738971820072),(162,62128246136873),(164,118211594469529),(165,6715123802919382990873),(166,6567824606745648955444),(167,144297005019199964729108640402231269670916),(170,52782262820914),(172,270233571573309445),(175,58830852235332),(176,60450202158906075550769172),(179,52782262837301),(181,9003051565391755378821),(187,83567246057489),(190,29140078370836),(192,12483674284),(193,46730922041352),(194,486445391383535689),(195,35187996393496),(197,2109625640724954896890133483814928),(200,454916894383054889),(202,743148920540397608),(203,9002839860471919697972),(204,10773132750418941878276),(205,83569729527861),(206,84566596391398021728695372393403682661696432104349700),(207,95118829191208),(209,125905692565544),(210,90718635196456),(211,900799096821612576),(212,125905155432488),(213,1031448572636536884),(214,3726625152293264719880),(215,109957673099336),(216,334878394885607737343196945078344387600436),(218,2150098843603716459575852614696964),(219,14905446628856175190060),(223,4169432591651031146543),(224,35667370430758767011749929),(225,9002857885865545457716),(226,292763115857379348),(227,824242854582845524),(228,100617059360808),(229,468425493705203782),(230,127005338427432),(231,100616522227752),(232,127005875298344),(233,127004801294376),(234,6936804518167793008680),(235,1044961022799618249),(236,968389931851899012),(237,1035923583015108649),(238,101715026550825),(239,69823399006939383589814312),(240,8560118003803140194344),(241,1460496916172311844076470006841348),(243,83570400600085),(244,4503229787094415509652984354898023),(246,53331481927712),(247,1035911484024725525),(248,1040457422434017446),(249,824250550828695592),(250,122407539720160235898421252),(251,100609676443681),(252,9002857885867222401045),(253,468429893160902701),(254,1319612968828518444),(255,73753072007977181578166312),(256,5608458752489850830856),(257,153825244086824922074522598284208021872665),(258,6789194543930004275240),(259,802216581328720587424027410441),(260,712771),(261,97318457409577),(262,8191322751510859112615),(263,828762948294066216),(264,786519),(265,819738700769837077),(266,1040450275608486089),(267,569519521387291341552503406726),(268,9798992004),(269,4095636594410358423596),(271,274853519207739438184538759212),(272,69823657405502943237824662),(273,4353895527684558233607),(274,436884902144081945),(275,609133602643964089856338354214),(276,97318390079528),(279,1031422182813761588),(280,12685000756),(281,8560329705974398378119),(283,4169450606598088564777),(284,128108608659496),(286,128108474212392),(289,9002839870917078843444),(290,828762948294066228),(292,8449626719135353315380),(293,4021840609816753848364),(295,477416199211622446),(296,128108608430120),(297,97318524297256),(299,4169324478868675223593),(300,9076834034237937287318),(301,101717107744808),(303,828762948696899734),(304,292764215503224854),(305,9076622339214444511284),(306,8818399452329718177942),(307,38386083327292963679283599159388987542),(308,3837386691972967055367),(311,101717106917416),(314,35737148137504),(315,101715093651496),(316,130856783372460),(318,116008275722245),(320,128108541313065),(322,8560320698773867495464),(323,8560329705973257527336),(324,9002839868168164843572),(325,118209781334056),(329,609136623815170812868958421032),(330,2150098845719594947859730302967830),(331,50583239622709),(333,12282388532),(334,12550823988),(335,7932924208294592192552),(336,8412616068120269291540),(338,13423263798),(340,1044961022799355944),(341,4169459613798350053421),(344,14942159966418610733060),(345,508942496047505425),(346,32947065962167475334619174),(347,35735805804564),(348,846777896022474804),(349,9002857885867223318580),(350,9002857885867223187508),(351,9002839868169239298100),(352,9002857882567748780084),(353,1044962122512392367),(357,17614360195764928077464281604348329988),(359,14362787894),(363,153825243599987664419592826916152837070854),(368,855785096552431766),(373,4169428067157797052452),(375,101717107744820),(378,101717040627765),(379,14647012062339038109700),(384,2400521),(386,40878446666603678975598469288791932976),(389,436895898267099168),(391,12282175540),(402,12684992564),(403,15436791910),(407,328793011515498503),(408,7181180969),(418,9076622334260735811609),(419,15301681248),(424,1823994136525709318),(426,8523395679382079217814),(430,116008275722372),(431,3006815),(434,122105677222655503324528672),(440,11953940561512800755716),(446,112163609419908),(447,508942496182009897),(449,436895897998401561),(450,4353940564784773193801),(452,153825243944818341567565991140744711487520),(455,46733271162933),(456,414377898989232148),(460,127007486189713),(464,3911146639523953696793),(470,101167352037529),(474,269901154845978558897842405420),(478,32039928803546090067722265),(479,119988322814696793961603095),(486,14905446628855638204448),(487,21762103707197362225094660),(488,824250001542791220),(491,15053020595190753755202),(493,112709740839044),(497,3837377681477190885412),(499,3394583760615760257033),(500,14352044306644888641580),(503,11953940561512800755733),(505,468412297619251205),(507,508962288800735305),(509,8560262140434176327816),(514,117654053109845),(515,436901396831920160),(519,4353900032388126875727),(524,1000286987540580935516731801604),(527,968387732090126486),(528,10201768071),(534,15436791927),(541,1753184),(542,382841706414252057),(543,53332421566496),(544,64987548226606215304986790),(547,122105677222655503660146720),(550,833201118925619224),(552,15052948535398095282194),(555,463901001410486280),(556,70126220933327874010955926),(565,2007092),(566,508960088569380905),(567,16443547700),(568,9002857885867558862900),(571,999917878962102407),(572,604180027954728311956192665652),(573,8449437545956878884916),(575,999917878962077846),(578,35737819324441),(582,84120156160052),(586,123314603042287727302688800),(587,52232909922324),(590,1022420481855488052),(591,468430991934283783),(593,454910297112125460),(608,131404324462644),(613,18112881613224183712896950776420016174),(620,900803494062653461),(630,2292174755704676234238833056997408),(631,97311141625888),(633,540388006933486951092680707865685717622805),(635,689132665597231156),(639,7181500496),(642,109963377451062),(648,1044961022799355956),(649,9076897086833086128180),(650,118761685827737),(656,436884902009765913),(660,30226134187202777844858884),(667,4169428079254102941764),(668,126454038601752),(673,1639370194458124332),(675,15435898944),(676,2292174748450641606618551584735238),(679,8560329707622524969126),(696,131407076188334),(708,58830852202569),(709,46733807747091),(710,1648378493358686254),(713,131407076245678),(735,1044962122311327951),(758,12819292332),(768,53332018872340),(770,1787965337157812228),(773,1823994134176776196),(780,3318025),(781,14362148928),(782,88520954380304),(783,3318029),(784,508967237945262128),(786,3318031),(787,50583239294995),(788,2150170654402971449652994518491156),(789,6612357717889013334045957464637512),(790,118209782366374),(801,8191322758109136871577),(806,1783483730447679532),(809,1842030525603495980),(814,14942340130748496445506),(816,32946918338680239438708780),(817,3910993502292410744876),(822,3318085),(826,3252551),(828,3318087),(832,14610298737421724516418),(845,3318111),(869,56631627399206),(883,34088551882790),(896,62128917159968),(911,1823994134646661126),(912,118207633948726),(925,508963938873499696),(930,32989040254996),(950,508942496181723153),(963,35737685065760),(967,508942496181780497),(974,35738289045525),(975,125356540239926),(976,15302459497),(978,15301681236),(1015,126456051867702),(1017,382838957366747161),(1019,382835107532316694),(1025,118761685926041),(1027,262470492037476332793191841836),(1028,4353927054535982620742),(1029,32040039506532928642973762),(1030,977365238222078024),(1031,101167352037526),(1033,101167352135830),(1035,833250047998476328),(1043,30240126828564),(1044,134153035948125),(1046,855785096552530070),(1047,105007722922016),(1054,950360688727212182),(1064,32989040255012),(1065,13422633001),(1068,1044961022799618212),(1069,9076897086833086128275),(1070,531458844581601318),(1075,53332018872373),(1076,1026930671908069440),(1078,4169401060404647960601),(1079,454914145604223049),(1080,574464934056645516158470684704),(1084,8412616117598292582454),(1087,4169401049959085973512),(1089,1026930671908069381),(1093,4169419070955336572998),(1101,53332622876704),(1115,9003056068993060470893),(1123,3837377677628094578708),(1143,4169432590551519699012),(1152,4169432588350818648072),(1155,508960089911697440),(1159,2150190453584585897409895756611588),(1160,130856783634622),(1161,74357461301979076928020630),(1162,123314603042287727034376258),(1163,22542136057861),(1164,722988418703555085364703068164),(1166,53332421550148),(1168,36876591384756232254799909),(1179,1067415241476603984),(1184,382828510462550021),(1188,35667149065323536439697440),(1193,468429892825489444),(1197,1576312102623821902),(1199,103908211408928),(1204,328785314934104084),(1205,454899300049428500),(1206,508966138500735047),(1208,118209849516210),(1216,3837359659931050475552),(1222,753731),(1223,508967238012370989),(1225,463906499438460975),(1227,144296838723706290810476723457673614475268),(1230,120411020517574),(1231,53332488618049),(1234,53332622876737),(1239,508960090515644448),(1244,109957673000977),(1246,1076457625304793192),(1251,34088551882774),(1252,53327991848980),(1254,53332018757657),(1255,5704802357),(1256,67),(1257,1044962122311262409),(1259,8781695141208057897161),(1260,35737685082132),(1262,46733606707253),(1266,81917643235378),(1270,4169459613797343305769),(1271,53330676531260),(1275,508960088569397265),(1278,15973728439),(1290,116010759012502),(1297,262463237744553761983627837444),(1299,7305658333200229924999),(1304,6789090952341206663189),(1307,3837377684775725768740),(1308,4169459613798484222000),(1310,55617340012327121138876448),(1331,108308070047764),(1340,65289927187904618030112904),(1342,53330676531248),(1343,105009870544944),(1347,7342313103625336520777),(1348,130857387671742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2058099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8c4019c19f08e1 0x178408b8263048a 0x90a044c27708d6 0x50a05ec10901d6) (w 0x2fe14d827708f2 0x90c1e880ed03e5 0xafa061c277017a 0x44c0998219034a)) (q (w 0x122c05e80bf0186 0x9dc152829b0112 0x1bb200cc01908d6 0x1d943af876f0296) (w 0x133419c8258817b 0x125c10140bf8bc6 0x107402b82168187 0x12044fe847f0b8e))) (q (q (w 0x123c2f184cd0672 0x15e00c80bd0242 0x26bc48380e10185 0x1f3c3c687a90f6e) (w 0x82406c40c382f2 0x1ec2061c1790186 0x4b406181098b12 0x15c21d861b0187)) (q (w 0xca02bc0190102 0xce235826f064a 0xe415e80bb0431 0xb8c0e48231039e) (w 0x11ac019820f0bda 0x178c02b826f0536 0x1d8a00cc019017a 0x30a01cc761000a)))) (q (q (q (w 0x15e040861b0102 0x116c12583150e89 0x161c08182ab09c6 0x124c1c489491302) (w 0x175c21989af09be 0xa3c4c9830b13a2 0xc286888a8177 0xd0c19f8a390dce)) (q (w 0xe14789930866 0xca4141861d04b1 0xc743e18349069a 0x5d408884cd0bc2) (w 0x2a43c240bd80a2 0x11c0b040c38eea 0x5a412c8329138e 0x1dfc26681110186))) (q (q (w 0x11942eb80bd0eee 0x20400c81090bc2 0x2f40b387b8817b 0x14430d40bd8032) (w 0x132c1a641138102 0xa0c07c8043023a 0x264c219818b02f6 0x1ef43e187b700f2)) (q (w 0x274408481130f4e 0x20430d828f024a 0x2f600c80bd0876 0x81401381010ab5) (w 0x17cc195895e804f 0xd9c2ce85730496 0x202c4c084150556 0x29c26f8493094e))))) (q (q (q (q (w 0x144e8830b135e 0x4760ba81138866 0x5fc091c4b1034d 0x133408885e104b2) (w 0x86400a8122825b 0xc9413581d50386 0x4b419480b70696 0x48e0ba846b04ee)) (q (w 0x240432e80230831 0x28dc2ba8385123a 0x1f1c271818506ce 0x48c3e487cf007e) (w 0x42413b89d10bae 0x862091c081000a 0x3b40758229002a 0x5fc12c8139016e))) (q (q (w 0x1b5c04684cd0222 0x1ed413b846b0016 0x20400287a90bc2 0x8a400a41238246) (w 0x4e412c84f7016e 0x2c36c808d02fe 0x1f0c040827708d6 0x48c2f084cd0222)) (q (w 0x282096c019017a 0xd3425d823b0656 0x10c04c89f707ea 0x14dc0bd828301f2) (w 0x10cc09687b70316 0x48c3d387bd0f86 0x49400c89d10102 0x299c0d54043817a)))) (q (q (q (w 0xae424e877d0192 0x2dc192819f005e 0x30c258816904b2 0x1dd42f0878504ee) (w 0x1ddc30d8111099a 0x10e05e80810086 0x16c404381950575 0x6cc168828d0b5e)) (q (w 0xd2c189826b004e 0x2043d585d70692 0x9c04686dc804f 0x9e3ec82770f1e) (w 0x5fc2c280990db9 0x17843ec82591222 0x8443e284cd0222 0x1b7411482048133))) (q (q (w 0x1f416881710366 0x70c15d8219051a 0x9c192819f03aa 0x11ac04c8329016e) (w 0x2043d585d704ee 0x2f402187b90ef6 0x124c10140278032 0x2ec4d784df0dfa)) (q (w 0x10e18589d10866 0x193403ec0f30c09 0x3743fb8993038a 0x1f9c006843d065e) (w 0xa3c4e880430e06 0xd0400885fc801b 0xc3a280470652 0x5e426687030dfa)))))) (q (q (q (q (q (w 0x20408485d7001a 0x2aa001c5e108ca 0x10f406e87f70636 0x1bcc4c987f302f2) (w 0xc14789d10f5e 0x1bd2001c0810212 0x1bba001c003090a 0x463bb800d8742)) (q (w 0x274402b81090006 0xe00c8081004e 0xa3c00181550f71 0x3ec05440038032) (w 0xe843814043804e 0x4244e88043008f 0x10e0408019004e 0x10c02bc3a10de5))) (q (q (w 0x64013810913a2 0x104440440438102 0x263c1fc824b100e 0xcb42fe85850b3a) (w 0x12e44e883290656 0x72c40540998926 0x11fc2b983810206 0xa5418980f10be6)) (q (w 0x178404c8225018a 0x10cc4e885d708ca 0x26bc24984b9094e 0x9842a4409982f2) (w 0x2643db80f5093e 0x5e416289d108d6 0x1bd43de87c310da 0x20408480430f4e)))) (q (q (q (w 0xc013848f0032 0xc3c080108007 0xe013801913a2 0x274407e82d7056d) (w 0xcbc05386f90faa 0x1eac3bd86f90fb2 0xc3dc877b01f6 0x1d62001c019004e)) (q (w 0x7d416540118742 0x6619581b700d6 0xb02013c25b14f1 0x9dc01f40438b8e) (w 0x1ae2428760807f 0x2063ac80510ec9 0x226c22284b90c85 0x2660b4877b10ce))) (q (q (w 0x45c04c831d0181 0x24c013816904b6 0x9e04080030912 0xb40df82691445) (w 0x118c2d683210632 0x12c4433838f0c4e 0x1e043bf878501ce 0x27444ee802d851e)) (q (w 0x2660138167004e 0x9c04c89dd0a8d 0x4142258866804f 0x1fdc09880df0082) (w 0x38409080bf02d2 0x119402887590dde 0x36204cc027139e 0x1d9409080bf02d2))))) (q (q (q (q (w 0x12c04c877b0df2 0x26601389cf08ca 0x2774050c7810019 0xefc09540a993a2) (w 0x2a40b340ab93a2 0x27ba013c0270132 0x32418e89d90172 0x122412d811700fe)) (q (w 0x5e43c480d880ff 0x1dda04cc6f50f7e 0x8b400c40a9863a 0x5d43c389ef01a2) (w 0x2a43a288510052 0x1e243df807f0ec2 0x5e406c40198eee 0x1e243df80190dea))) (q (q (w 0x1ef400187b90eee 0x1443e24019804e 0xa6028843a804f 0x1fe00c812f0032) (w 0x68c0d481c7041d 0xc741a6826b018e 0x8f4049825b02ea 0xd444ec40a98006)) (q (w 0x264c24f817506ca 0x1f0c0548761051e 0x1eec3de87890f7e 0x4e414889e48153) (w 0x1b64087817f0cc6 0xd34027827b0506 0x96c0ba831d13de 0x24c3dc87bf0ec2)))) (q (q (q (w 0x276407182b08173 0x264c24f817506ca 0x1e243df80b9051e 0x1ef405487c30f72) (w 0x1ddc3db80030f72 0x26403f8019085a 0x6603f87770f72 0x1ef400c85350f85)) (q (w 0x974118401980fe 0x40406381b103c2 0x1224049846b047a 0x5fc368407f84ee) (w 0x4f43b280b50026 0x4a2044c2770112 0x2d410989a50c52 0x1bb40bc80050096))) (q (q (w 0x1d94025c179120e 0xc044828b0dda 0xa2c3b740898032 0x22604480190133) (w 0x64044828b0eb1 0x200c00781d88113 0x178408a81110a2a 0x2a613b800f8912)) (q (w 0x244205ac0190006 0x18ac2c28599105e 0x12c41b284df0cf2 0x175c4a480a7000a) (w 0x4c401181e28173 0xd8414240bb93a2 0x103440584e1123a 0x12c44d280b909be))))))) (q (q (q (q (q (q (w 0x141d486fb047a 0xe84266890713a2 0x2e205ec9d101f6 0x2f427184cd01f6) (w 0x6405a80030752 0x130c4d240b98112 0x15a431586750d2e 0x141e983d50ace)) (q (w 0xc1d480b90bae 0x8ec12540b98112 0x1614310859f0862 0x29c194832b1222) (w 0x5dc159876d0506 0x161c2078416817b 0x121c32e84bf0702 0x11142d68449096a))) (q (q (w 0x9404b846108c6 0x189434d80f101ee 0xd94098812b03c6 0x2f407d80fd014e) (w 0x27442f080050752 0x175c3ea86f9099a 0x1934032807c812f 0x7ec18b81830a92)) (q (w 0x27440bb82b30446 0x1962eb84e3037e 0x78c05d80250149 0x27441d480fd0262) (w 0x25c03280fb0df2 0xc05c87d50df2 0x1bf2012c0b50112 0x943e987e30742)))) (q (q (q (w 0x9604489d1016a 0x19613b807f0279 0x27443f480a9008d 0x5a418984ee80fb) (w 0x9dc09e81b1018e 0x1f6203fc0930912 0x64001802500fa 0x113400740258112)) (q (w 0x105449b85f2801f 0x1f625384a91016 0x1bba04bc36b11dd 0x1e043bd83a1001e) (w 0xc04489d1004a 0x8c40fc400f8032 0xb8c07881c90256 0x11ac01985ed04be))) (q (q (w 0x1bdc137829b0bc6 0x186c00c81f7061e 0xd32012c00f000a 0x16cc2cc828d0512) (w 0x125c24c862b0192 0x13b426f86790892 0x252420284b106ca 0x6fc13b878d0f96)) (q (w 0x1f1c27180970072 0x1f1430d846b007e 0x186c3e28175000a 0xe82019c3a9000a) (w 0x1bdc002878d0f96 0xc01280390066 0x143e287c90032 0x3c3e7800f085a))))) (q (q (q (q (w 0x1fc0014005800a 0x4042a385e10a5a 0x64002809f08de 0xe8414587ee801f) (w 0x1f8c3cb800f0a72 0x1400c85350fa6 0x140078538804b 0x137c20680ac801f)) (q (w 0x5e40f384b1134a 0x4942a387d90fd2 0x3e0028025001e 0x16c19385350f9d) (w 0x22da002c00f000a 0x161c4a4859d09c2 0x9ec04a400f8852 0x1c04290815902ba))) (q (q (w 0x10c243402582ea 0xce1ce811f0842 0x4c40f1801f02b5 0xb041468996803f) (w 0x7c06480cb01ae 0x94189831f062e 0x5d405383650c3e 0x13b425584db0936)) (q (w 0x1bd4380800b001e 0xea411e810100ca 0x14d42e987890f7e 0x3e23581750f86) (w 0x1c7c09880bb040d 0x2d437a800b0446 0x1eec02783650cda 0x11ac1458761001e)))) (q (q (q (w 0x1efc00c80030752 0x14d42f085d30f12 0x1ee40ba87bd0f86 0x10fa001c0050eee) (w 0xc3c3b0400f82ea 0x1e4380800f09da 0x1ddc00c87b902ea 0xc3db87890f7e)) (q (w 0x143de87c30a6a 0x181411187ba803f 0x86406480cb08f6 0x15408c89c90042) (w 0xce440982e301e2 0x1d842f1829b04de 0x1e4007868109da 0x174c3c487bf0e02))) (q (q (w 0x1f0c29a877702da 0x6400f86f50f72 0x1400187b70f7a 0x161d086f68007) (w 0x24040ce800900dd 0x1d943b3887901d2 0x1d7c3b587590ede 0x1f426f400993a2)) (q (w 0xa8200cc90709ba 0x7e07380510962 0x170c0a4402182ce 0x2411c80208087) (w 0x1982004c52d0472 0xd84093891d013a 0x15cc25884fb09ae 0x2a242c2898f0b3a)))))) (q (q (q (q (q (w 0x141c2e582a9016e 0x1dd421984e709d6 0x11944e884cd13ba 0x2600180090102) (w 0x20400489dd0f09 0x1dd42a587848013 0x7c040800913ba 0xe2004c08102ce)) (q (w 0x7e00489dd0a0a 0x1dd43c2854b0c35 0x26004801f0043 0x45c12d81df0525) (w 0x8e4273823303a2 0x45c12d880e803f 0x74402886f90073 0x2a1c133404f8006))) (q (q (w 0xb8441e85c50efa 0x10cc08b829f003e 0x1e143bd86ef102e 0xb142ef804f0eea) (w 0x7e001800903a2 0xc2ef81d10689 0x41c2e38440809f 0x139c2e582a90bda)) (q (w 0x74411c854f0586 0x1c8450a848080ab 0x494247804f099a 0x74416285df003e) (w 0xeb2004c0030012 0xa4010401f84b6 0x277437640098012 0x8640d4816a8043)))) (q (q (q (w 0x5c0c0845310b6 0x9440eb85cb0552 0x7c40e681d309ce 0x9442ef84e713a6) (w 0x8541fd8016809f 0x9440498489133a 0x8601080658736 0x275c06384f11379)) (q (w 0x112c2e1818908c2 0x3c40828487019a 0x4c4095805d0082 0x1d9c0bc80e9099a) (w 0x1194128876f0eca 0x1be07089d10736 0x1e602e80910401 0xcfc05580ef0c99))) (q (q (w 0x6cc13586e7065a 0x62403c81e1018e 0x1bc3f98827046a 0x1be0708251087a) (w 0x217429f87e9036d 0x37c0d9860b003a 0x4c40f080f301ee 0x1e411a81890256)) (q (w 0x175c3f9882702f2 0x384037879f068e 0x274402782f50042 0x19412885df0a0e) (w 0xa1c2e2862c803b 0x94400e802183a2 0x1dc4008401d8736 0x19437780118f02))))) (q (q (q (q (w 0xe6c00e877b0042 0x26001800904a2 0x26004812f0052 0xae200ec28b0549) (w 0x40427e80850be2 0x72014c46b09ce 0x1c025401d8012 0xa2c3ac87650dda)) (q (w 0x7403280090132 0x74403a40078006 0xa200ec29b04de 0x12c44cf40298472) (w 0x12e3d687e10866 0x13b424b81111461 0x1be26f8907081a 0xf8c36b8175134a))) (q (q (w 0x23c4e881890962 0x11ac005804b03fe 0x1c13b80290f42 0x1d600180650012) (w 0x1e621983670609 0x8c40c0829d0575 0x1e436b822904a6 0x1e6235820504d6)) (q (w 0x73410c823103a9 0x1d40cb807903a6 0x7fc3d085df0016 0x9dc014804b08d6) (w 0x1d600180650012 0x7b422e89810001 0x1ed41b384b102ea 0x170c28b814880f3)))) (q (q (q (w 0x141c025807900ea 0x1e8404789d108ca 0x2413b80650052 0xfdc40540758006) (w 0x12c426b886f024e 0x1df44348433123a 0x119403a87850eea 0xa43d0808f13a2)) (q (w 0xc004827700ca 0x182c1c3888a80eb 0xd3422384ed0b36 0x55c0a88953095a) (w 0xf8c27c80e501a6 0x1f61b389d1118e 0x13b400081510945 0x12d4256836713a2))) (q (q (w 0x664180807080ff 0xe1c2098577019e 0x109c011888b12da 0x2038c367035a) (w 0x1c403f886f07ee 0x1eac3e8836700fa 0x1d403fc77b0fb2 0x4944e884650a0e)) (q (w 0x19401487a1011e 0xc004800704ee 0x7540e1821880eb 0x148c29381d30982) (w 0xe04021846b04ee 0x242ef84331116 0x23403740438006 0x6bc36b8175134a)))))))) (q (q (q (q (q (q (q (w 0x12c03c800b0086 0x11ac4e884650a0e 0x19401487a1011e 0x10e001800904ee) (w 0x135c1fb81270001 0x21a421984b110de 0x10c3c287750efa 0x23c4e884650a0e)) (q (w 0x9dc03280290f42 0x1d403f80030012 0x19401487a1011e 0xc283812504ee) (w 0x1c4e884650012 0x10e0bc81128053 0x23c3d687e10df6 0xfdc03880008097))) (q (q (w 0xd9c436886f07c6 0x1be235811c8003 0x23c02bc9d100ae 0xf5a038c52d0472) (w 0x24744c080610616 0x1ed4381836702f2 0x2744025807100c3 0x11ac11c852d011e)) (q (w 0x14b404789d1001a 0x1a43e8400d8472 0x1a63bd87ab0df2 0x8e429689d1001a) (w 0x144c03b8180801b 0x216400b84c508a6 0x139c08082a90b7e 0x182038c46b0bbe)))) (q (q (q (w 0x2744025808f00ae 0x274405087a108d6 0x274403887a100d2 0x240038029001a) (w 0xe8437d400d8006 0x21c2025c9d10fba 0xe8436484b10122 0x13b202bc9d106c2)) (q (w 0x274425889a5080e 0x15c48e8061920e 0x2c1cd825102ea 0xa4006800308d6) (w 0xf0a02bc009000e 0x1b8421183610122 0x12c02b84ff02be 0x11ac1cd82510016))) (q (q (w 0xc006804f0012 0x12a02bc0070052 0x3402780570a7e 0x12e00380290006) (w 0x274402587e9008d 0x27440508029000e 0x9f2025c029000e 0x121c30581d308aa)) (q (w 0x3c407b80f308b2 0x3f405383650256 0x1f6437c84cd01f6 0x177c02587d50ef6) (w 0x944014800713a2 0x1e001800d0736 0x1f2c3c684b10001 0x63e7854b0ef2))))) (q (q (q (q (w 0x1f1c01f80430ded 0x1f3c3d4854b0002 0x16c3bc846b0f96 0x7540e183da8003) (w 0xe640868231002e 0x124424b80c900ee 0x4c25c80610db6 0x9dc20284b102ea)) (q (w 0xb3c23587cb0f9e 0x40028779003a 0x1e343e5801d059e 0x24001850700b6) (w 0x6003843b000e 0x74c03d811f144d 0x6a41be40058746 0x92c27e84fb07d6))) (q (q (w 0x28e42ce82730ae6 0x2a2417d85850236 0x133403b80b70302 0x1e9c14784330a96) (w 0x172c02782a90ec2 0x13ac273823900aa 0x1ddc3e187b90006 0x74401c40078002)) (q (w 0xd1437a40098006 0xc2ef81d10012 0x248409340098002 0x124c405865308a2) (w 0x2144057832b01a2 0x26bc05384df03da 0x5d418e89ef13b2 0xa3c01e85d70866)))) (q (q (q (w 0x1efc3d380090ec2 0x11943e187b90f12 0x1ddc00387a50f76 0x94401040078002) (w 0x1ac00180070736 0xc00380650dea 0x7a003c0010eee 0x1372004c00303a2)) (q (w 0x1c042768429097a 0x1d84006c175001e 0x141c0cd8009001f 0x1f0c3c487bf0006) (w 0x1ddc3dc80070f6e 0x2614580078002 0x5fc00284f70271 0x2c36c808d0222))) (q (q (w 0x152c003827708d6 0x1f0c00180650f4e 0x1600087b90002 0x10542c6835f12b5) (w 0x17cc13985730b3a 0x12e403b823100a6 0x152c43689af094e 0x1f0c00185070866)) (q (w 0x1437a817908ca 0x1c23580010f72 0x202c1ff80a28027 0x136c21184290786) (w 0x9200fc4a709be 0x167426889150936 0x2a243298585092a 0x89413d83290656)))))) (q (q (q (q (q (w 0x860bc80a70a42 0xf0c2488401002d 0x256a012c423122a 0x9426f859d082a) (w 0xc7c18b8653092a 0x7c2f985730042 0x1c041b2861f0d36 0x1dc1cc80910462)) (q (w 0x29c00584cd0db2 0x9441cd804f0f4a 0xc23580130f4e 0x1f0c00387890f7e) (w 0x5e4004876108ca 0x43dc80050dea 0x32002c0010eee 0x1ee43e187890f7e))) (q (q (w 0x1c00e87610f6e 0x1ddc00080050006 0x99413c40018002 0x832001c21d066e) (w 0xb8441689110ae2 0x1e0de8062800b 0x1334001c0030009 0xa002c3390242)) (q (w 0x774002400383ba 0x402887650116 0x164ee805b004e 0x7a406184890005) (w 0x27f419c81690b0a 0x13343908759017e 0x42a680050ba6 0xb2001c0050efe)))) (q (q (q (w 0x1de4001854d139e 0x1e14000800500b6 0xe0409f4003800a 0x354313400988fe) (w 0xc002877a801b 0xe4425686608007 0x109c073896b02fa 0x16144f6859f07e2)) (q (w 0x273c1bf83291512 0x1534001831d04fe 0x1443d540058002 0x12c414b4005800a) (w 0xc641da84628027 0x4c07384b10322 0x16842ce898f04e2 0x1dd421989fd0b0a))) (q (q (w 0x42a680050ef6 0x150c2cf40058102 0x4e2c286a713da 0x20408b83550009) (w 0x2774002c4cd0006 0x95c12786e6803b 0x15342c48433036a 0xd543ba401f8632)) (q (w 0x340c7801f0222 0x12c40be838f104e 0x44e7800301ce 0x743bd801d000a) (w 0x171c1104005899a 0x3619c8971101e 0x13343ac81dd0e42 0x14000800300a2))))) (q (q (q (q (w 0x1334090800c803b 0x1d94000800303ba 0x2774001c005003a 0xc00289cf0142) (w 0x1e12001c00302ce 0xe00187d900a2 0x16273855303ad 0xc3e280510ef1)) (q (w 0x1f3a006c001028a 0xc006801d80b6 0x5fc53f82588007 0x2c36884cd0222) (w 0xc23585e10eca 0x36000854d04fe 0xbbc0fb81171479 0xca412c401f8536))) (q (q (w 0x86059837f02d2 0x964089817f0dad 0xf9a012c329067e 0x115c0dd813f044e) (w 0x9453e40278bc2 0x178426681110042 0xcc413f801f001a 0x11ac000854d0016)) (q (w 0x3b404140258006 0x2422a835d0dbe 0x1334088880308ee 0x11ac00580250912) (w 0x153413f801f001a 0x8da012c0010006 0x20341d780271052 0x4fc01080090626)))) (q (q (q (w 0x1f4c22b84cd0222 0x1784232800d004a 0x153413f801f08d6 0x14a006c0030002) (w 0x8c43af843302ea 0x1334088807706aa 0x9fc00f846b0eca 0x8600180010a9a)) (q (w 0x842a6833100dd 0x960018001001a 0x247424b866d07dd 0x269403083cd0e02) (w 0x9e00084eb02ea 0xa60da82b50b3d 0xc5c44180d30436 0x64206891d092e))) (q (q (w 0x18413a80a70166 0x9c3d68175134a 0x1dc1aa8231004a 0x274423284cd0222) (w 0x153413f833108d6 0x3401085070002 0x4c48840258006 0xd2c13a832907d2)) (q (w 0x51c10c401384fe 0x8ac25081810492 0xfc42b9824b0be6 0x161404d89ed0b3e) (w 0xcb4488816502c6 0x9fc23583290656 0x9e2758231099a 0x16c41b481b505a1))))))) (q (q (q (q (q (q (w 0x54c22f84630c4e 0xdfc3ce8317063e 0x9a016c5d704fe 0x4c0168329083e) (w 0x139c03686dd02fe 0xcc423589d109d6 0x1eac03b80210a9a 0x94266811106aa)) (q (w 0x4e0008003001a 0xd2c024858b029d 0x6341b3827f0166 0x9e2a6807d0326) (w 0xb40a780d30b15 0x1f40c68193004e 0x1eac00987d106ce 0x94266811106aa))) (q (q (w 0x9fc198800d0042 0x36000854d13a2 0x144428480870ef9 0xcec05b81c10462) (w 0x171c2e182590652 0x524140877502d2 0x241c084890186 0x6ec088813f044e)) (q (w 0x1dfc2e98187099a 0x153423581250bc2 0xc006877b0002 0x11141d181488027) (w 0x3b407586010432 0x144c0c040218192 0xd8409d81ab08e6 0xe0443f83b300ba)))) (q (q (q (w 0x96219846b0bc2 0x8bc1058015006d 0x5242e38455029a 0x4443bd84e7004a) (w 0x111409a40158eea 0x222c437802f0702 0x1b4c01080150efa 0x640b484b102e6)) (q (w 0xd5411887750866 0x2744232811100ee 0x1e043bd80010a9a 0x342f0846b0026) (w 0x7ba006c4cd0006 0x125c33184f105d6 0x934403824b123a 0x15cc2f9803b0b26))) (q (q (w 0xca448885850b3e 0xd2c2068313062e 0x263426f80b304ea 0x12c40ba89a50e02) (w 0x1534198827f001a 0x4e001846b0002 0x117c48782270209 0x15cc2f984a70c4e)) (q (w 0x17c48885850b3e 0x4c418983170652 0x245c05982750696 0x1be40b680db056e) (w 0x119400987910fa6 0xcc413f800d0bc2 0xc23580010a9a 0x18a426f4013899a))))) (q (q (q (q (w 0x5bc38080db1136 0x4c37787810962 0x4e009877b001a 0x34c0f283cf03d5) (w 0x1401a86fb09e2 0x125c00b802b09b2 0x26344058491123a 0x15cc2f984a709b6)) (q (w 0x10a42c2858f0b3e 0xca40298a890866 0x2cc483834b0626 0x9fc009800d08ca) (w 0x42a6800b0662 0x3407d800308d6 0x1bbc00d8010800b 0x11940018001000a))) (q (q (w 0x162668013001a 0x3c43d584451225 0x3f4095896908be 0x167c2b985f3094e) (w 0xc4c2f08a890b0a 0x9fc1a583290166 0x133407d854d0df2 0x11ac009800d0002)) (q (w 0x143bd80050006 0x14001848c800b 0x1f641c187b4801b 0x10429484de8023) (w 0x4c425889cd0896 0xea40f386011392 0xd44a084eb0022 0x1f64232800d0e06)))) (q (q (q (w 0x1e143b781f70002 0x572006c003000a 0x1c04a80ff067a 0x12243da89b90756) (w 0x197424d81110012 0x34c07283ed0c16 0x187c113860108ba 0xf3426f84b9081a)) (q (w 0x12c40ba89a504ea 0x17843f3853d0376 0x1e143ec87e90f46 0x246413681fc800f) (w 0x5740dc8063062e 0xec406980950c16 0x125c24d886f06d2 0xc2c0188449123a))) (q (q (w 0x9d43d187b51372 0x12c426f89a5081a 0x1fa40ba83cd0c3e 0x26741bb80168013) (w 0xe6c10a804d0216 0x214c00440118912 0x137c25c84230022 0x1c2588175134a)) (q (w 0x343ec84650006 0x11c00080050f0a 0x1f643f487a3001a 0x12c41de4005800a) (w 0xc3c37b84050e76 0x1f2c13f81f7120e 0x15340a287630f8a 0x5143bc40078002)))))) (q (q (q (q (w 0x40028003000e 0xdc402286ca800f 0x247430c866d00e6 0x1c0403083cd0226) (w 0x115c01181bb02ea 0x2c3e582eb04fe 0x11ac0a287c50a9a 0x1f2c3c680030742)) (q (w 0x1c0a280050f8a 0x143e487790002 0xdc2001c001028a 0x87c1f980d30052) (w 0x125c33683170866 0x2cc26f834b123a 0x1c040308275079a 0x101439d84b102ea))) (q (q (w 0x5143e287cb0f1a 0x1c002827f0a9a 0x1de400185070002 0x740028001028a) (w 0x11b43dc4003800a 0xc7400080030f86 0x7940c48032800b 0x18b4126825503b6)) (q (w 0x1e9c13a84cd0cc6 0xbf400d80530866 0x2cc1a586f50626 0xa6c0fb801f08d6) (w 0x11942a687bf000a 0x9fc3dc87610bc2 0x1ddc00180010f86 0x9fc3c340078006)))) (q (q (q (w 0x5d400180010f86 0x10cc1aa87a68013 0xc4c194805304b2 0x13342f080b30696) (w 0x2c36c817f0222 0x43e1827f0a9a 0x2423581750006 0x4aa004c0030f72)) (q (w 0x13ac17b803509e6 0x8ec217824b0c9a 0x19c2c2859f13da 0xcac19680b10bfa) (w 0x14841a584cd0652 0x1efc00486f502f2 0x1784232854d0f12 0x9fc3dc80070bae))) (q (q (w 0x1ddc00080030f86 0x143bb40078006 0x1efc007830f0006 0x1ddc3dc87b70f12) (w 0x1600187c3000e 0x1e243df817900b1 0x1437a87b90f6e 0xc00087c3000e)) (w 0x30eee 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h64 h79 h81 h106 h126 h127 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2058099 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1032,(R u101 Z1937 101),Z3318⟩,⟨Z177,Z1201,Z2219,Z3665⟩,⟨(R Z533 u15 15),(R u21 Z1456 21),Z2591,Z3935⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2798,(R Z4073 u96 96)⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1064 85),Z2009,Z3384⟩,⟨(R u79 Z344 79),(R u121 Z1274 121),(R u101 Z2311 101),Z3767⟩,⟨(R u79 Z557 79),(R u14 Z1517 14),Z2639,(R Z4009 u120 120)⟩,⟨Z921,Z1808,(R (R Z2884 u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1106 85),Z2050,Z3501⟩,⟨(R u65 Z446 65),Z1339,(R (R Z2406 u15 15) u63 63),Z3868⟩,⟨Z616,Z1614,Z2659,(R Z4035 u96 96)⟩,⟨Z956,Z1866,(R u121 Z2938 121),(R Z4119 u106 106)⟩⟩,⟨⟨Z150,(R u85 Z1159 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3608⟩,⟨Z475,Z1388,Z2488,Z3912⟩,⟨(R u79 Z772 79),Z1712,(R (R Z2699 u120 120) u124 124),(R Z4054 u106 106)⟩,⟨Z992,(R u101 Z1895 101),(R u127 (R u121 Z3037 121) 127),(R Z4144 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1039,Z1958,Z3323⟩,⟨Z181,Z1220,Z2258,Z3690⟩,⟨Z541,(R Z1470 u157 157),Z2606,Z3985⟩,⟨Z883,Z1773,Z2813,(R Z4081 u106 106)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2019,Z3427⟩,⟨(R Z376 u136 136),Z1288,Z2330,Z3816⟩,⟨Z567,Z1553,Z2645,Z4020⟩,⟨Z925,Z1818,(R u57 Z2923 57),Z4104⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1110 85),(R u57 Z2070 57),Z3517⟩,⟨Z459,Z1353,(R u127 Z2425 127),Z3895⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2663,(R Z4039 u106 106)⟩,⟨Z967,Z1870,(R (R u121 Z2945 121) u125 125),Z4126⟩⟩,⟨⟨Z156,(R u85 Z1171 85),(R (R Z2191 u44 44) u171 171),Z3632⟩,⟨Z479,Z1392,(R Z2537 u81 81),Z3922⟩,⟨Z777,Z1727,(R u37 (R u21 Z2719 21) 37),Z4058⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u121 Z3041 121),(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1046 21),(R u37 Z1969 37),Z3328⟩,⟨Z186,(R u57 Z1242 57),Z2276,Z3706⟩,⟨(R u79 Z545 79),(R Z1496 u125 125),(R Z2616 u179 179),Z3993⟩,⟨Z898,Z1787,(R u127 Z2850 127),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1079 21),Z2027,Z3471⟩,⟨Z405,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u14 Z2342 14),Z3822⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u63 63),Z2650,Z4024⟩,⟨(R Z932 u81 81),Z1831,(R u57 Z2928 57),Z4108⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1131 21),Z2086,Z3524⟩,⟨(R u14 Z465 14),(R (R Z1363 u28 28) u155 155),Z2437,Z3902⟩,⟨(R u14 Z684 14),(R u37 (R u1 Z1666 1) 37),(R u60 Z2667 60),Z4043⟩,⟨Z971,(R u37 Z1879 37),Z2999,(R Z4133 u112 112)⟩⟩,⟨⟨Z162,Z1189,(R (R Z2195 u44 44) u171 171),Z3642⟩,⟨Z512,Z1428,Z2560,Z3927⟩,⟨(R u14 Z791 14),Z1735,(R u101 (R u85 Z2745 85) 101),(R Z4065 u96 96)⟩,⟨Z1020,(R u37 Z1908 37),(R u128 (R u126 Z3199 126) 128),Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1057 21),(R u101 Z1986 101),Z3357⟩,⟨(R (R Z326 u5 5) u15 15),Z1256,(R u37 Z2290 37),Z3754⟩,⟨(R u79 Z550 79),(R u14 Z1506 14),Z2626,Z4001⟩,⟨Z904,Z1797,Z2869,Z4090⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1083 21),Z2031,Z3495⟩,⟨(R u1 Z420 1),Z1335,Z2382,Z3854⟩,⟨Z612,(R u127 (R u79 Z1598 79) 127),Z2654,Z4028⟩,⟨Z944,(R (R Z1844 u44 44) u164 164),(R u121 Z2933 121),(R (R Z4115 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1143 21),(R Z2112 u106 106),Z3557⟩,⟨(R u14 Z471 14),Z1372,(R (R Z2457 u44 44) u176 176),(R Z3907 u106 106)⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 (R u65 Z1692 65) 101),Z2689,(R Z4050 u96 96)⟩,⟨(R Z983 u81 81),(R u101 Z1889 101),(R u57 Z3013 57),(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨Z172,Z1195,Z2211,Z3649⟩,⟨Z521,(R (R Z1446 u96 96) u124 124),(R (R Z2567 u58 58) u178 178),(R Z3931 u112 112)⟩,⟨Z796,Z1754,(R Z2777 u62 62),(R Z4069 u96 96)⟩,⟨Z1026,(R u37 Z1913 37),(R u128 (R u127 Z3247 127) 128),Z1026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1033,(R u101 Z1939 101),Z3319⟩,⟨Z178,Z1202,Z2220,Z3668⟩,⟨(R Z534 u15 15),(R u21 Z1458 21),Z2592,(R Z3936 u120 120)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,(R u126 Z2799 126),(R Z4074 u96 96)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1066 85),Z2011,Z3385⟩,⟨(R Z349 u69 69),(R u121 Z1277 121),(R u101 Z2320 101),Z3773⟩,⟨Z558,(R u126 Z1533 126),Z2641,Z4017⟩,⟨Z922,Z1811,(R (R Z2885 u64 64) u184 184),(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1107 85),(R (R Z2058 u112 112) u120 120),Z3503⟩,⟨(R u65 Z447 65),Z1340,(R (R Z2408 u15 15) u63 63),Z3870⟩,⟨Z617,Z1620,Z2660,Z4036⟩,⟨Z957,Z1867,(R u121 Z2942 121),(R (R Z4120 u106 106) u120 120)⟩⟩,⟨⟨Z151,(R u85 Z1166 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3610⟩,⟨(R u14 Z476 14),Z1389,(R u57 Z2490 57),Z3913⟩,⟨(R u79 Z773 79),Z1723,Z2700,Z4055⟩,⟨Z1001,(R u101 Z1896 101),(R u127 (R u121 Z3038 121) 127),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1040,(R u37 Z1959 37),Z3325⟩,⟨Z182,(R (R Z1230 u96 96) u120 120),(R (R (R Z2270 u106 106) u112 112) u124 124),Z3691⟩,⟨Z542,(R u85 Z1475 85),Z2610,(R Z3987 u96 96)⟩,⟨Z894,Z1774,(R Z2830 u63 63),(R Z4082 u106 106)⟩⟩,⟨⟨(R u1 Z44 1),Z1076,Z2022,Z3428⟩,⟨Z400,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2333 14),Z3817⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1554,Z2646,Z4021⟩,⟨Z927,Z1819,(R u57 Z2925 57),(R Z4105 u112 112)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1111 85),(R u57 Z2074 57),Z3519⟩,⟨(R u14 Z460 14),Z1355,(R u79 Z2426 79),Z3898⟩,⟨(R u14 Z672 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2664 60),Z4040⟩,⟨Z968,(R u37 Z1873 37),(R u126 (R u121 Z2977 121) 126),Z4127⟩⟩,⟨⟨Z158,Z1182,(R (R Z2192 u44 44) u171 171),Z3635⟩,⟨Z488,Z1393,Z2541,Z3923⟩,⟨(R u14 Z788 14),Z1729,(R u37 (R u21 Z2720 21) 37),Z4059⟩,⟨(R (R Z1015 u28 28) u148 148),Z1905,(R u57 Z3124 57),(R Z4155 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1048 21),(R u37 Z1970 37),Z3351⟩,⟨Z187,(R u57 Z1245 57),(R u37 Z2278 37),Z3750⟩,⟨Z546,Z1500,(R Z2618 u179 179),(R Z3995 u106 106)⟩,⟨Z899,Z1788,(R Z2855 u120 120),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1080 21),Z2028,Z3488⟩,⟨Z406,Z1317,(R u14 Z2344 14),Z3823⟩,⟨Z592,(R u127 Z1592 127),Z2651,(R Z4025 u112 112)⟩,⟨Z936,(R (R Z1839 u44 44) u164 164),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4109⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1133 21),(R u121 Z2102 121),Z3525⟩,⟨(R u14 Z466 14),(R (R Z1364 u28 28) u155 155),Z2439,(R Z3903 u96 96)⟩,⟨(R u14 Z687 14),(R u37 (R u1 Z1672 1) 37),Z2676,Z4044⟩,⟨Z972,(R u37 Z1880 37),(R u60 (R u57 Z3001 57) 60),(R Z4134 u112 112)⟩⟩,⟨⟨Z163,Z1191,Z2198,Z3644⟩,⟨Z515,Z1434,(R (R Z2562 u58 58) u178 178),Z3928⟩,⟨(R u14 Z792 14),Z1737,Z2753,(R Z4066 u96 96)⟩,⟨Z1021,(R u37 Z1910 37),(R u126 (R Z3209 u125 125) 126),Z1021⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z3359⟩,⟨(R u79 Z331 79),(R u121 Z1265 121),(R u37 Z2291 37),Z3755⟩,⟨Z554,Z1511,Z2627,Z4003⟩,⟨Z906,Z1799,Z2875,Z4091⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1085 21),Z2033,Z3496⟩,⟨(R u65 Z434 65),Z1336,Z2383,Z3865⟩,⟨Z613,(R u127 (R u79 Z1599 79) 127),(R u60 Z2655 60),Z4029⟩,⟨Z945,Z1846,(R u121 Z2934 121),(R Z4116 u106 106)⟩⟩,⟨⟨Z139,(R u21 Z1144 21),Z2135,Z3559⟩,⟨(R u14 Z472 14),Z1379,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3908⟩,⟨(R (R u14 Z693 14) u142 142),(R u101 (R u65 Z1698 65) 101),(R (R Z2694 u120 120) u124 124),Z4051⟩,⟨(R Z985 u81 81),(R u101 Z1890 101),(R u57 Z3014 57),Z4141⟩⟩,⟨⟨Z173,Z1197,Z2214,Z3651⟩,⟨Z522,Z1447,Z2588,Z3932⟩,⟨Z797,Z1757,(R Z2778 u62 62),(R (R Z4070 u96 96) u112 112)⟩,⟨Z1027,(R u101 Z1932 101),(R u127 Z3257 127),Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1036,(R u101 Z1940 101),Z3321⟩,⟨Z179,Z1206,Z2221,Z3670⟩,⟨(R Z538 u15 15),(R u21 Z1462 21),Z2593,Z3981⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,Z2806,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1068 85),Z2016,Z3388⟩,⟨(R Z374 u136 136),(R u121 Z1280 121),(R Z2325 u125 125),Z3774⟩,⟨Z565,(R u126 Z1544 126),Z2642,Z4018⟩,⟨Z923,Z1813,(R u57 Z2921 57),(R Z4096 u120 120)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),Z2064,Z3505⟩,⟨(R u65 Z449 65),Z1341,(R u127 Z2420 127),Z3871⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1627 u28 28) u160 160),(R u60 Z2661 60),Z4037⟩,⟨Z959,Z1868,(R u121 Z2943 121),(R Z4124 u112 112)⟩⟩,⟨⟨Z152,(R u85 Z1168 85),Z2170,Z3612⟩,⟨(R u14 Z477 14),Z1390,Z2511,(R Z3914 u120 120)⟩,⟨(R u79 Z775 79),Z1724,(R u37 (R u21 Z2710 21) 37),(R Z4056 u112 112)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1898 101),(R u121 Z3039 121),Z4149⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1041,(R u37 Z1960 37),Z3326⟩,⟨Z184,Z1235,(R (R (R Z2272 u106 106) u112 112) u124 124),Z3694⟩,⟨(R u79 Z543 79),(R u85 Z1487 85),Z2613,Z3989⟩,⟨Z896,Z1782,(R Z2832 u63 63),Z4083⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1077 21),Z2023,Z3430⟩,⟨Z402,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u14 Z2336 14),Z3820⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1558,Z2647,Z4022⟩,⟨Z929,Z1822,(R u57 Z2926 57),Z4106⟩⟩,⟨⟨(R u65 Z116 65),Z1129,(R u57 Z2076 57),Z3521⟩,⟨Z462,Z1358,(R u127 (R u79 Z2427 79) 127),Z3900⟩,⟨(R u14 Z677 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2665 60),(R Z4041 u112 112)⟩,⟨Z969,(R u37 Z1875 37),(R u126 (R u121 Z2979 121) 126),Z4128⟩⟩,⟨⟨Z160,Z1187,(R (R Z2193 u44 44) u171 171),Z3639⟩,⟨Z499,Z1422,Z2547,Z3924⟩,⟨(R u14 Z789 14),Z1732,(R u101 (R u85 Z2736 85) 101),Z4060⟩,⟨Z1016,(R u37 Z1906 37),(R (R Z3129 u62 62) u63 63),Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1050 21),(R u37 Z1972 37),Z3352⟩,⟨(R Z270 u5 5),(R u57 Z1248 57),(R u37 Z2284 37),Z3752⟩,⟨Z547,Z1501,(R Z2619 u179 179),Z3997⟩,⟨Z901,Z1791,Z2862,Z4087⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1081 21),Z2029,Z3489⟩,⟨(R u1 Z408 1),Z1322,(R u14 Z2347 14),Z3824⟩,⟨Z601,(R u127 (R u79 Z1595 79) 127),(R u60 Z2652 60),Z4026⟩,⟨Z941,(R (R Z1842 u44 44) u164 164),(R u121 Z2930 121),(R Z4110 u120 120)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1140 21),(R u121 Z2106 121),Z3545⟩,⟨Z469,(R (R Z1365 u28 28) u155 155),Z2444,Z3905⟩,⟨(R u14 Z688 14),(R u37 (R u1 Z1677 1) 37),Z2677,Z4045⟩,⟨Z980,(R u37 Z1885 37),(R u60 (R u57 Z3002 57) 60),(R Z4135 u112 112)⟩⟩,⟨⟨Z164,Z1193,Z2207,Z3645⟩,⟨Z516,(R (R Z1443 u96 96) u124 124),(R (R Z2563 u58 58) u178 178),(R Z3929 u106 106)⟩,⟨(R u14 Z793 14),Z1750,Z2765,(R Z4067 u96 96)⟩,⟨Z1022,(R u37 Z1911 37),(R u128 (R u127 Z3245 127) 128),Z1022⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1060 85),(R u101 Z1996 101),Z3373⟩,⟨(R u79 Z335 79),(R u121 Z1268 121),(R u37 Z2296 37),Z3756⟩,⟨(R u79 Z555 79),(R u14 Z1512 14),Z2630,Z4005⟩,⟨Z908,Z1800,(R (R Z2880 u64 64) u184 184),Z4092⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),Z2034,Z3498⟩,⟨(R u65 Z437 65),Z1337,Z2387,Z3866⟩,⟨Z614,Z1608,(R u60 Z2656 60),(R Z4030 u120 120)⟩,⟨Z946,Z1852,(R u121 Z2936 121),(R Z4117 u106 106)⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3560⟩,⟨Z473,Z1381,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3909 u112 112)⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 (R u65 Z1703 65) 101),(R (R Z2695 u120 120) u124 124),Z4052⟩,⟨Z989,(R u101 Z1892 101),(R u57 Z3015 57),Z4142⟩⟩,⟨⟨Z175,Z1199,Z2217,Z3661⟩,⟨Z528,(R u21 Z1449 21),Z2589,Z3933⟩,⟨(R Z802 u15 15),(R Z1760 u106 106),(R u126 Z2796 126),(R Z4071 u96 96)⟩,⟨Z1028,(R u101 Z1935 101),(R u127 (R Z3263 u125 125) 127),Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1038,Z1957,Z3322⟩,⟨Z180,Z1214,Z2222,Z3689⟩,⟨(R u79 Z539 79),(R u21 Z1467 21),Z2594,Z3983⟩,⟨(R u21 (R u1 Z849 1) 21),Z1772,Z2812,Z4080⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1073 85),Z2017,Z3424⟩,⟨(R Z375 u136 136),(R Z1282 u81 81),Z2329,Z3810⟩,⟨Z566,(R (R Z1547 u78 78) u96 96),Z2644,(R Z4019 u96 96)⟩,⟨Z924,Z1814,(R u57 Z2922 57),(R Z4103 u106 106)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1109 85),(R u57 Z2067 57),Z3506⟩,⟨(R u65 Z450 65),Z1352,(R u127 (R u79 Z2424 79) 127),Z3872⟩,⟨(R u79 Z656 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2662 60),Z4038⟩,⟨Z962,Z1869,(R u121 Z2944 121),Z4125⟩⟩,⟨⟨Z155,(R u85 Z1170 85),Z2188,Z3613⟩,⟨(R u14 Z478 14),Z1391,(R u121 Z2516 121),Z3920⟩,⟨(R u79 Z776 79),Z1726,(R u37 (R u21 Z2716 21) 37),Z4057⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1901 101),(R u121 Z3040 121),(R Z4150 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1044 21),(R u37 Z1961 37),Z3327⟩,⟨Z185,(R u57 Z1239 57),(R (R (R Z2275 u106 106) u112 112) u124 124),Z3696⟩,⟨(R u79 Z544 79),(R u85 Z1490 85),(R Z2615 u179 179),Z3990⟩,⟨Z897,Z1785,(R u127 Z2849 127),Z4084⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1078 21),Z2025,Z3445⟩,⟨Z404,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2340,Z3821⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1577 u15 15) u63 63),(R u60 Z2649 60),(R Z4023 u106 106)⟩,⟨(R Z930 u81 81),Z1825,(R u57 Z2927 57),Z4107⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1130 21),(R u57 Z2080 57),Z3522⟩,⟨Z463,(R (R Z1362 u28 28) u155 155),(R u127 (R u79 Z2428 79) 127),Z3901⟩,⟨(R u14 Z683 14),Z1659,Z2666,Z4042⟩,⟨Z970,(R u37 Z1876 37),(R u121 Z2981 121),(R Z4129 u120 120)⟩⟩,⟨⟨Z161,Z1188,(R (R Z2194 u44 44) u171 171),Z3641⟩,⟨(R (R Z507 u78 78) u106 106),Z1423,Z2551,(R Z3925 u96 96)⟩,⟨(R u14 Z790 14),Z1734,(R u101 (R u85 Z2742 85) 101),(R Z4061 u120 120)⟩,⟨Z1019,(R u37 Z1907 37),(R u128 (R u126 Z3198 126) 128),Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1052 21),(R Z1983 u167 167),Z3353⟩,⟨(R (R Z321 u5 5) u15 15),(R u57 Z1251 57),(R u37 Z2287 37),Z3753⟩,⟨Z548,(R u14 Z1503 14),Z2623,(R Z3999 u112 112)⟩,⟨Z903,Z1796,Z2863,Z4089⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1082 21),Z2030,Z3491⟩,⟨(R u1 Z414 1),Z1334,(R (R (R Z2377 u78 78) u106 106) u112 112),Z3825⟩,⟨Z609,(R u127 Z1597 127),Z2653,Z4027⟩,⟨Z943,(R (R Z1843 u44 44) u164 164),(R u121 Z2932 121),(R Z4114 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1142 21),(R u121 Z2109 121),Z3550⟩,⟨(R u14 Z470 14),(R (R Z1366 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3906⟩,⟨(R u14 Z690 14),(R u37 (R u1 Z1678 1) 37),Z2683,(R Z4046 u120 120)⟩,⟨Z982,(R u37 (R Z1888 u5 5) 37),(R u60 (R u57 Z3003 57) 60),(R Z4136 u112 112)⟩⟩,⟨⟨Z165,Z1194,Z2209,Z3647⟩,⟨Z520,(R (R Z1445 u96 96) u124 124),(R (R Z2565 u58 58) u178 178),Z3930⟩,⟨Z794,Z1751,Z2766,(R (R Z4068 u96 96) u106 106)⟩,⟨Z1024,(R u37 Z1912 37),(R u128 (R u127 Z3246 127) 128),Z1024⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1062 85),(R u101 Z2000 101),Z3378⟩,⟨(R u79 Z343 79),(R u121 Z1271 121),(R Z2299 u173 173),Z3765⟩,⟨(R u79 Z556 79),(R u14 Z1514 14),Z2632,Z4006⟩,⟨Z920,Z1801,(R (R Z2881 u64 64) u184 184),Z4093⟩⟩,⟨⟨Z88,(R u85 Z1104 85),Z2044,Z3500⟩,⟨(R u65 Z441 65),Z1338,(R (R Z2405 u15 15) u63 63),Z3867⟩,⟨Z615,Z1609,(R u60 Z2658 60),Z4034⟩,⟨Z954,Z1858,(R u121 Z2937 121),(R Z4118 u106 106)⟩⟩,⟨⟨Z149,(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3606⟩,⟨Z474,Z1384,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩,⟨(R (R u14 Z697 14) u142 142),(R u101 (R u65 Z1704 65) 101),(R (R Z2698 u120 120) u124 124),Z4053⟩,⟨Z990,(R u101 Z1894 101),(R u127 (R u121 Z3036 121) 127),Z4143⟩⟩,⟨⟨Z176,Z1200,Z2218,Z3663⟩,⟨Z532,(R u21 Z1452 21),Z2590,Z3934⟩,⟨(R u79 Z808 79),(R Z1763 u106 106),(R u126 Z2797 126),(R Z4072 u96 96)⟩,⟨Z1031,(R u101 Z1936 101),Z3317,Z1031⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
