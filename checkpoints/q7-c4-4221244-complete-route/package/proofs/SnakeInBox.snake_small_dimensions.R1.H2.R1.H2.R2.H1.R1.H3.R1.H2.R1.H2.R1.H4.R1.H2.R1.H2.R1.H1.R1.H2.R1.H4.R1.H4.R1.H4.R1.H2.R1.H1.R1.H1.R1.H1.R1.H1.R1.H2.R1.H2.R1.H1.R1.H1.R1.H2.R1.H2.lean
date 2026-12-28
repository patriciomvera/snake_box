import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2080943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (lf 10847144907794593103878) (lf 97926681115943859833552900) (lf 7047274597)) (node (node (lf 2751668233) (lf 15436636262) (lf 2751668233) (lf 2751668233)) (lf 1433647) (lf 7449747535) (lf 131407143362735)) (node (lf 46732801122323) (lf 12550840499) (lf 122610110881943) (lf 16040845503)) (node (lf 1286173) (lf 35738221977629) (lf 53332622934096) (lf 3211591))) (node (node (node (lf 4630585349) (lf 14362001443) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 118211393151111) (lf 860201)) (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 6510223439) (lf 8892402629997261095088)) (node (lf 99516339626131) (lf 6936804533563976614036) (lf 8255168603) (lf 3260675)) (node (lf 51678791516174) (lf 864795044787617948) (lf 141302345441441) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 15771959336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034107016) (lf 1695949) (lf 1958123)) (node (node (lf 44533509398543) (lf 16107044971) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446953) (lf 123709085556881) (lf 2007251)) (node (lf 118207768879251) (lf 104465551376534) (lf 6510321749) (lf 3178789)) (node (lf 319523) (lf 35738289143856) (lf 486445941139456036) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 7315628109) (lf 1080994218401956012)) (node (lf 3422724115) (lf 132503030833297) (lf 51132995624981) (lf 8255135803)) (node (lf 119307817394327) (lf 8254890043) (lf 53332690001999) (lf 3178801)) (node (lf 125905692598437) (lf 565315) (lf 4058752127208773959718) (lf 98966247473176)))) (node (node (node (node (lf 548883) (lf 123155772080156) (lf 548883) (lf 548883)) (lf 11342766215) (lf 1630279) (lf 860263)) (node (node (lf 92919001325703) (lf 1925315) (lf 92919001325703) (lf 92919001325703)) (lf 7449485359) (lf 7449862223) (lf 62129856946257)) (node (lf 29138736029701) (lf 1482805) (lf 999917878962176198) (lf 140753462083774)) (node (lf 414364153013288980) (lf 4094074925) (lf 141302345490653) (lf 3195211))) (node (node (node (lf 4630683653) (lf 1925155) (lf 4630683653) (lf 4630683653)) (lf 128104447402149) (lf 5436399685) (lf 132506789388457)) (node (node (lf 112710479126669) (lf 125359358771296) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 53331750412305) (lf 1007735)) (node (lf 99516339626117) (lf 9002857884217955877012) (lf 14832853203) (lf 3293449)) (node (lf 106113677893785) (lf 4362592303) (lf 9445746397716005126304) (lf 3342701))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 876603) (lf 1695939) (lf 7584194661)) (node (lf 360314359609671688) (lf 91882494582086001678942224) (lf 1008921229322190992) (lf 2056371)) (node (lf 14429642899) (lf 12953526441) (lf 6241820749) (lf 3309861)) (node (lf 29140078370853) (lf 4362567728) (lf 134706081112293) (lf 9664225296))) (node (node (node (lf 1122313) (lf 12885778496) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 15906513101) (lf 62129856897071)) (node (lf 10134659219) (lf 132504104607889) (lf 50583239802900) (lf 8255283293)) (node (lf 119309428007049) (lf 12685107379) (lf 6376054863) (lf 3326257)) (node (lf 99517413499013) (lf 1614019) (lf 131407277777095) (lf 10201235480)))) (node (node (node (node (lf 1597573) (lf 15771861020) (lf 1597573) (lf 1597573)) (lf 15503581351) (lf 6912925767) (lf 7584161893)) (node (node (lf 92919001391241) (lf 15033172052) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 14027448463) (lf 62129722499121)) (node (lf 46731190509573) (lf 32988906012708) (lf 999917328870719638) (lf 17248821441)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 141302345490641) (lf 3178833))) (node (node (node (lf 10000343173) (lf 11274838056) (lf 10000343173) (lf 10000343173)) (lf 128105521160357) (lf 57179973926980) (lf 131957033582760)) (node (node (lf 112711552966797) (lf 131956428636256) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446959) (lf 7584096337) (lf 1007699)) (node (lf 1677910035) (lf 12416508055) (lf 14698569883) (lf 3293455)) (node (lf 123708011454621) (lf 12953575599) (lf 6913040483) (lf 3285391))) (node (node (node (lf 4765048839) (lf 125356405981236) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 1925339) (lf 7584194605)) (node (lf 6493974569610265067656) (lf 106114751783057) (lf 6107603027) (lf 1126034062429536434)) (node (lf 13745439023113) (lf 106115288703129) (lf 123709890863261) (lf 3309863)) (node (lf 55528088969221) (lf 141300197695649) (lf 9003056068993060733092) (lf 123154966773776))) (node (node (node (lf 1677795335) (lf 1597524) (lf 1677795335) (lf 1677795335)) (lf 15906250925) (lf 13758931085) (lf 13503516619794991923246)) (node (lf 14161240211) (lf 8855301943827497287824) (lf 1761367) (lf 8188166236)) (node (lf 7969822186296669536392) (lf 16845889723) (lf 123710025162959) (lf 3178813)) (node (lf 810742502202318980) (lf 1613893) (lf 1071984270166999238) (lf 126454038577176)))) (node (node (node (node (lf 106662426886276) (lf 12885426211) (lf 106662426886276) (lf 106662426886276)) (lf 26940786663433) (lf 56630151012359) (lf 7047258153)) (node (node (lf 756688309946753158) (lf 1925204) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040468655) (lf 16040845519) (lf 508966138500743216)) (node (lf 83418980732527781374738436) (lf 32988905898004) (lf 15034163352) (lf 3187075)) (node (lf 4228079639) (lf 106115557138589) (lf 141302345474257) (lf 3318163))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 57179973910536) (lf 909419)) (node (node (lf 5301739535) (lf 131956697071716) (lf 5301739535) (lf 5301739535)) (lf 35737416605713) (lf 101553901350691461298487312) (lf 679987)) (node (lf 47830433718279) (lf 104465954128038) (lf 6241869909) (lf 3277077)) (node (lf 123708011454609) (lf 1564847) (lf 59930162520101) (lf 3187075))) (node (node (node (lf 11208302727) (lf 131953475846196) (lf 11208302727) (lf 11208302727)) (lf 128655344124076) (lf 6241787981) (lf 132507057823949)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 14698602707) (lf 7986798679)) (node (lf 1677885448) (lf 1531963) (lf 123160135041180) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 9445602264933595480224) (lf 56631493189671) (lf 131951059927056))) (node (node (node (lf 2751537157) (lf 15033983072) (lf 2751537157) (lf 2751537157)) (lf 12684992653) (lf 8707854109071898083468) (lf 16175194319)) (node (lf 29138736029715) (lf 3557187603) (lf 531472590289027094) (lf 7248511036)) (node (lf 10404369013426366930962) (lf 4362575931) (lf 14967038159) (lf 3350935)) (node (lf 25841275035655) (lf 5704818693) (lf 1071983720075411622) (lf 10469269532))))) (node (node (node (node (node (lf 548869) (lf 13087506460) (lf 548869) (lf 548869)) (lf 11745435815) (lf 125907840311429) (lf 57731273498665)) (node (node (lf 79790579942186610048679940) (lf 876611) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 5436465167) (lf 16040714415)) (node (lf 15944596496389) (lf 12148170899) (lf 119311441649815) (lf 140754267521246)) (node (lf 33537050976269) (lf 4362575925) (lf 6510329948) (lf 3227975))) (node (node (node (lf 1409392645) (lf 15033172003) (lf 1409392645) (lf 1409392645)) (lf 468400752277372936) (lf 127008023044231) (lf 132506789404901)) (node (node (lf 95117487743109) (lf 14362173526) (lf 95117487743109) (lf 95117487743109)) (lf 16040452239) (lf 7583965263) (lf 9445818464107209818288)) (node (lf 86321931657349) (lf 9002857885867424759972) (lf 8255135771) (lf 3293443)) (node (lf 51681207468054) (lf 851282596235411612) (lf 9445746397716005191888) (lf 3178861))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 385069) (lf 1679555) (lf 1925347)) (node (node (lf 44533509398541) (lf 16108052592) (lf 44533509398541) (lf 44533509398541)) (lf 62125695639569) (lf 132505178579089) (lf 2007219)) (node (lf 10268893319) (lf 12953526453) (lf 53332555767837) (lf 3195173)) (node (lf 417827) (lf 4362584124) (lf 468429893160960036) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 7315496973) (lf 1067481769849749676)) (node (lf 5570207763) (lf 106114751733905) (lf 46734814781461) (lf 2056411)) (node (lf 119307817394325) (lf 4228341811) (lf 6510338135) (lf 3211569)) (node (lf 99517145063557) (lf 581699) (lf 4353900032388126785574) (lf 105563317338136)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503532199) (lf 5839118407) (lf 7047274537)) (node (node (lf 84122371432581) (lf 16107044931) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 14027448519) (lf 62129856946225)) (node (lf 46730922074117) (lf 33538661834773) (lf 999917878962176150) (lf 137454927200446)) (node (lf 414364153013239820) (lf 4094074909) (lf 123710025179345) (lf 3244363))) (node (node (node (lf 4630814725) (lf 16107044899) (lf 4630814725) (lf 4630814725)) (lf 101716705222823) (lf 4765294601) (lf 131957033582820)) (node (node (lf 112711552868493) (lf 126458870415456) (lf 112711552868493) (lf 112711552868493)) (lf 26941189333009) (lf 6510223437) (lf 974931)) (node (lf 810731505810817156) (lf 9002857885867424645268) (lf 16846135515) (lf 3178765)) (node (lf 123705863938201) (lf 1432179870104240174) (lf 9445746397715736690848) (lf 3162479))) (node (node (node (lf 4764852231) (lf 12080283700) (lf 4764852231) (lf 4764852231)) (lf 10994736881380318609442) (lf 1794255) (lf 62129722662989)) (node (lf 360314359609655304) (lf 91882494649641645491191824) (lf 1080978823360118928) (lf 1859795)) (node (lf 14429642887) (lf 12953526425) (lf 51132995575837) (lf 3326245)) (node (lf 55528357437477) (lf 106115691421873) (lf 9003074085041039229124) (lf 13087408144))) (node (node (node (lf 22541129293831) (lf 15772155968) (lf 22541129293831) (lf 22541129293831)) (lf 11879686309) (lf 14027432077) (lf 62129856700463)) (node (lf 14161191059) (lf 7084346957107568115856) (lf 46734747664404) (lf 8255283261)) (node (lf 6789122479188201341064) (lf 12685107355) (lf 12913153249393756520526) (lf 3227955)) (node (lf 125906229502117) (lf 1630403) (lf 131407277777063) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 15503515783) (lf 5839052807) (lf 62129454227497)) (node (node (lf 684626317392527492) (lf 15301640276) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879702695) (lf 14966972615) (lf 508967238281003088)) (node (lf 46732801187861) (lf 32988906012692) (lf 123709622509721) (lf 141303419248833)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 141302345490593) (lf 3211601))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 101716705222793) (lf 43985163288584) (lf 131957033566376)) (node (node (lf 918828891648401540) (lf 126459138850916) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695688721) (lf 6510223377) (lf 1007667)) (node (lf 47830433718291) (lf 12819259543) (lf 1810525) (lf 3326223)) (node (lf 106113677861009) (lf 1581247) (lf 106993846205060452603936802) (lf 3309935))) (node (node (node (lf 2582715319200744800263) (lf 126455917625396) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1532079) (lf 1053962173398220994) (lf 7315693645)) (node (lf 7674566190327676371080) (lf 132504104607919) (lf 5704933395) (lf 16443547829)) (node (lf 1677901844) (lf 101716973658265) (lf 123160135155916) (lf 3326247)) (node (lf 55528894341157) (lf 7121298999747529801888) (lf 9003074083391570215076) (lf 126453501706256))) (node (node (node (lf 2751537159) (lf 14362001475) (lf 2751537159) (lf 2751537159)) (lf 12684992677) (lf 15906611405) (lf 16175194343)) (node (lf 7748434236364146507923) (lf 8855301943827363070096) (lf 531476438915366982) (lf 8188166204)) (node (lf 7969822190145161576584) (lf 9224227824150620029082) (lf 15101321431) (lf 3309885)) (node (lf 1026915284316102788) (lf 5704884293) (lf 1071984270166999206) (lf 10201423896)))) (node (node (node (node (lf 1089541) (lf 548899) (lf 1089541) (lf 1089541)) (lf 57727112241161) (lf 56630687883271) (lf 925801)) (node (node (lf 756688309946753156) (lf 16107044948) (lf 756688309946753156) (lf 756688309946753156)) (lf 12819226791) (lf 14966972559) (lf 141303419314353)) (node (lf 83418980840616371454885892) (lf 103916265447589) (lf 1794139) (lf 3195139)) (node (lf 4228046863) (lf 106115557073053) (lf 123709890896033) (lf 3342687))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 647245) (lf 876643)) (node (node (lf 9961593105863934074886) (lf 15435915366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446957) (lf 132506252353743) (lf 549504032302579762)) (node (lf 5838659603) (lf 104465954128022) (lf 51133398294557) (lf 3293461)) (node (lf 864779649611399312) (lf 1581121) (lf 55531981545509) (lf 3219847))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 7315529805) (lf 132507057823917)) (node (lf 1204243) (lf 132503030833321) (lf 14430134419) (lf 2056315)) (node (lf 88520954929301) (lf 4228358203) (lf 1826911) (lf 3260715)) (node (lf 88255274414894044026257412) (lf 9445602264933327044768) (lf 61029808136231) (lf 85772107743256))) (node (node (node (lf 22541666230281) (lf 15301640259) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 1695823) (lf 16175194287)) (node (lf 46730922074131) (lf 3959840787) (lf 531476438915268630) (lf 17248936127)) (node (lf 119857237680274) (lf 4094124085) (lf 1008928926708973774) (lf 3178821)) (node (lf 56628003282983) (lf 6778560517) (lf 1908841) (lf 92369446043676))))) (node (node (node (node (node (lf 155655) (lf 10469670940) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 112163408068740) (lf 7584161895)) (node (node (lf 84122371432583) (lf 1925187) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 6375989319) (lf 8855513644349823500462)) (node (lf 29139004497941) (lf 1532083) (lf 118211661586583) (lf 140754267521214)) (node (lf 51131384569877) (lf 4362575917) (lf 6510329936) (lf 3342663))) (node (node (node (lf 2483134469) (lf 15301640227) (lf 2483134469) (lf 2483134469)) (lf 468400752277356552) (lf 963883583311200390) (lf 128108608659625)) (node (node (lf 112709673787525) (lf 15772336214) (lf 112709673787525) (lf 112709673787525)) (lf 8781505959783715618958) (lf 5436465169) (lf 9445818464106941382832)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 4501428942933745877018) (lf 3326211)) (node (lf 51681207468046) (lf 1564735) (lf 8302034753247350751392) (lf 3244397))) (node (node (node (lf 1543577607) (lf 105565196386356) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 1794253) (lf 2056427)) (node (lf 44533509398537) (lf 62126769446929) (lf 132506252353681) (lf 2056419)) (node (lf 118207768879239) (lf 12416622761) (lf 6510321741) (lf 3227941)) (node (lf 811043) (lf 35738289143856) (lf 486445941139210276) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 14027432133) (lf 1957999)) (node (lf 3422740499) (lf 132504104607913) (lf 51132995510293) (lf 2056379)) (node (lf 119309428007061) (lf 4228341787) (lf 6510338127) (lf 3244337)) (node (lf 125906229469349) (lf 680003) (lf 4353927054535982366758) (lf 10201096216)))) (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 6912860231) (lf 7047274537)) (node (node (lf 92918464454789) (lf 16107724912) (lf 92918464454789) (lf 92918464454789)) (lf 3154436111) (lf 14966989007) (lf 62129856716849)) (node (lf 46732801155093) (lf 29140480991253) (lf 972895731106496662) (lf 17248952545)) (node (lf 6936696433977169445004) (lf 4094009373) (lf 141302345490649) (lf 3293515))) (node (node (node (lf 2508919334607006007301) (lf 98967321215016) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 128104984289447) (lf 5436399625) (lf 1080992019110461608)) (node (node (lf 112710479093893) (lf 15033262176) (lf 112710479093893) (lf 112710479093893)) (lf 62125695688745) (lf 7583965261) (lf 974899)) (node (lf 810733704834072708) (lf 12819308711) (lf 14832853147) (lf 3162383)) (node (lf 106113677893777) (lf 12953575611) (lf 9445746396616225063072) (lf 3211631))) (node (node (node (lf 2617434119) (lf 117659824472116) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 1925327) (lf 62129722662957)) (node (lf 88520417992841) (lf 106114751783081) (lf 1728595) (lf 1859763)) (node (lf 963853893275631750) (lf 12416524441) (lf 6241820701) (lf 3211559)) (node (lf 29139809902597) (lf 141300197728441) (lf 9003074085041039229092) (lf 9664364560))) (node (node (node (lf 1140924423) (lf 131954281152576) (lf 1140924423) (lf 1140924423)) (lf 12685025453) (lf 14832738501) (lf 61029808201775)) (node (lf 10403111059) (lf 8855301943827497320616) (lf 414377900465750036) (lf 8255152189)) (node (lf 7969714099905612644488) (lf 16845873339) (lf 123710025195735) (lf 3277107)) (node (lf 125905692565637) (lf 1728707) (lf 128108608413863) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 11274616867) (lf 1597575) (lf 1597575)) (lf 1035923583082487942) (lf 6912794631) (lf 860261)) (node (node (lf 756683911430455428) (lf 15435874388) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819243183) (lf 16040714439) (lf 508967238281003056)) (node (lf 46732801122309) (lf 29140413874196) (lf 15034163414) (lf 141303352131776)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 123709890961617) (lf 3293521))) (node (node (node (lf 13221568645) (lf 11274977320) (lf 13221568645) (lf 13221568645)) (lf 128105521225897) (lf 57179302821896) (lf 1925227)) (node (node (lf 918828892453707908) (lf 15301697636) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 7583965201) (lf 811091)) (node (lf 1677910023) (lf 12013854871) (lf 53332555817045) (lf 3178773)) (node (lf 123705863905425) (lf 12953575599) (lf 15504023779) (lf 3342703))) (node (node (node (lf 9597689991) (lf 12080472116) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 1679437) (lf 7315693613)) (node (lf 7674638256168252850316) (lf 132503030849681) (lf 6107619411) (lf 974951)) (node (lf 13745371906056) (lf 106115288604825) (lf 123160135155868) (lf 3162411)) (node (lf 55528894275589) (lf 9445602264933595545776) (lf 9003074085041038983332) (lf 9664552976))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 11611185293) (lf 14832738445) (lf 132507192058063)) (node (lf 1220629) (lf 1466419) (lf 423386199232135190) (lf 8188035132)) (node (lf 7969822190145161560200) (lf 1548349) (lf 15101321423) (lf 3326269)) (node (lf 1026919682362613892) (lf 6778626117) (lf 1044962122311188646) (lf 15771828248)))) (node (node (node (node (lf 1409359877) (lf 1597475) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 98531217821735768159698950) (lf 7584161833)) (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 16040714383) (lf 9445818464107210014928)) (node (lf 86321931657363) (lf 103916265447573) (lf 6376104027) (lf 3227907)) (node (lf 6375858199) (lf 103915996946589) (lf 141302345441489) (lf 3228003))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 8560118005452542083208) (lf 745551) (lf 1007723)) (node (node (lf 113811198713999) (lf 15772467302) (lf 113811198713999) (lf 113811198713999)) (lf 62125695672337) (lf 123709085573265) (lf 2056437)) (node (lf 5838659591) (lf 101167016493206) (lf 6241869853) (lf 3326229)) (node (lf 1008894837687255184) (lf 35738356260913) (lf 59930162274341) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 13087801408) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 6241755205) (lf 132507057627309)) (node (lf 1543675923) (lf 106114751766673) (lf 981902380672499858) (lf 1007707)) (node (lf 119307280507029) (lf 4094124083) (lf 53332690034775) (lf 3309867)) (node (lf 99517413531813) (lf 9445602263833815416992) (lf 4353927054535982596166) (lf 10200834072))) (node (node (node (lf 1677860873) (lf 15302418532) (lf 1677860873) (lf 1677860873)) (lf 15906218125) (lf 5436465223) (lf 16040911055)) (node (lf 29139004465171) (lf 11289668610479358230546) (lf 119311441748119) (lf 17248805055)) (node (lf 119859250954395) (lf 4094124061) (lf 1843297) (lf 3227973)) (node (lf 56627600613383) (lf 55531042086981) (lf 62129454243941) (lf 98966515908636))))) (node (node (node (node (node (lf 548871) (lf 117658213859356) (lf 548871) (lf 548871)) (lf 127005338443943) (lf 125357547602052) (lf 7584161895)) (node (node (lf 92918464454791) (lf 1597547) (lf 92918464454791) (lf 92918464454791)) (lf 3288719375) (lf 7449731143) (lf 1974385)) (node (lf 46731190542357) (lf 1466515) (lf 122609976533143) (lf 140754267390142)) (node (lf 270231922305826828) (lf 4362575901) (lf 6510313552) (lf 3162443))) (node (node (node (lf 2483200005) (lf 15435874339) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 1035941177349128326) (lf 132506789404841)) (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 62128917192783) (lf 9445818463007429755056)) (node (lf 99516071190661) (lf 9002839869819446395028) (lf 14967087323) (lf 3350935)) (node (lf 88521223381137) (lf 4362592315) (lf 9445746397716005191840) (lf 3309933))) (node (node (node (lf 2617319431) (lf 12080144436) (lf 2617319431) (lf 2617319431)) (lf 876591) (lf 1925325) (lf 1941613)) (node (lf 360297316978098184) (lf 91880723694654925561987088) (lf 1080987069898670284) (lf 2056403)) (node (lf 14429659287) (lf 12416622745) (lf 6510321693) (lf 3260709)) (node (lf 1351717) (lf 4362584112) (lf 130307497681061) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 14832771277) (lf 62129856897103)) (node (lf 5570224147) (lf 132503030800529) (lf 50583239802948) (lf 16846119099)) (node (lf 119309428072601) (lf 12819341499) (lf 6376087639) (lf 3309873)) (node (lf 125905424130181) (lf 811075) (lf 4353927053985891008550) (lf 13087473688)))) (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 11745419399) (lf 5302181895) (lf 7584161893)) (node (node (lf 92919001325701) (lf 14362001492) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 16040730831) (lf 62129722695729)) (node (lf 29139004465157) (lf 33538661720085) (lf 999917878962077846) (lf 17248952513)) (node (lf 8117288054694580748428) (lf 95507501207548606221221916) (lf 123710025179297) (lf 3342667))) (node (node (node (lf 9463472261) (lf 105564391079976) (lf 9463472261) (lf 9463472261)) (lf 128104984289445) (lf 5436383241) (lf 128108541542568)) (node (node (lf 112711552835717) (lf 15772418144) (lf 112711552835717) (lf 112711552835717)) (lf 35737416622097) (lf 62128917192781) (lf 1007715)) (node (lf 1237015) (lf 12819308695) (lf 14967070875) (lf 3211535)) (node (lf 123705863938193) (lf 12953575611) (lf 1859683) (lf 3244399))) (node (node (node (lf 4764917767) (lf 123157382692916) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 1794243) (lf 7584194637)) (node (lf 97317584773257) (lf 132503030849705) (lf 5839167571) (lf 1728691)) (node (lf 1253401) (lf 106115288703145) (lf 123709890977949) (lf 3227943)) (node (lf 55528894308389) (lf 141300197695665) (lf 8707908163813707907236) (lf 117657408552976))) (node (node (node (lf 22541666164743) (lf 688195) (lf 22541666164743) (lf 22541666164743)) (lf 11879686285) (lf 15906480325) (lf 13503521126143666798638)) (node (lf 14161207443) (lf 8855234388183685070992) (lf 50583239688212) (lf 7315628093)) (node (lf 7969822190145161576596) (lf 12819325083) (lf 15101321435) (lf 3309875)) (node (lf 125906229436549) (lf 1859779) (lf 131407143297191) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 12080021539) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 56630687948871) (lf 7047258153)) (node (node (lf 756688309476966532) (lf 876628) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702671) (lf 13893165199) (lf 508967238012370992)) (node (lf 83417800140907063963435012) (lf 270245118056103956) (lf 14564376728) (lf 3162371)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 141302345474265) (lf 3211615))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 57179973926920) (lf 893035)) (node (node (lf 1140973575) (lf 15772450916) (lf 1140973575) (lf 1140973575)) (lf 62125695672361) (lf 62128917192721) (lf 811059)) (node (lf 5838675991) (lf 12819161239) (lf 6510321755) (lf 3227925)) (node (lf 123708011454617) (lf 1564859) (lf 1876069) (lf 3252619))) (node (node (node (lf 10134560903) (lf 15772057652) (lf 10134560903) (lf 10134560903)) (lf 1925307) (lf 5436448837) (lf 110016382146554406048989228)) (node (lf 7674638256168252850312) (lf 106114751766697) (lf 5839151123) (lf 974935)) (node (lf 1677901832) (lf 864792845361676440) (lf 121510666272924) (lf 3195179)) (node (lf 88253503491431971867082756) (lf 9445602264933595545760) (lf 1892455) (lf 15771762704))) (node (node (node (lf 1677795333) (lf 15033172035) (lf 1677795333) (lf 1677795333)) (lf 15906218149) (lf 15906480269) (lf 132507192058031)) (node (lf 15944596496403) (lf 3959857203) (lf 531476438915366934) (lf 67077457805372)) (node (lf 1269787) (lf 35738222026805) (lf 14967070935) (lf 3277119)) (node (lf 1368103) (lf 6778691653) (lf 1071984270166769830) (lf 131951596797976)))) (node (node (node (node (lf 2483101701) (lf 688163) (lf 2483101701) (lf 2483101701)) (lf 468400752277372964) (lf 127008023109831) (lf 7584161833)) (node (node (lf 9887797121271134789636) (lf 125358687682646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452263) (lf 1712209) (lf 9445818464107210014896)) (node (lf 99516071190675) (lf 101716973625493) (lf 6376087635) (lf 3252619)) (node (lf 34086605471758) (lf 864795044787683500) (lf 123709622460577) (lf 3309923))) (node (node (node (lf 13221798021) (lf 11275165736) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 113261375774854) (lf 131956831289446) (lf 113261375774854) (lf 113261375774854)) (lf 35737416572945) (lf 132506252353741) (lf 2007267)) (node (lf 10268893331) (lf 104465954029718) (lf 53332555767885) (lf 3326235)) (node (lf 303139) (lf 35738289143856) (lf 486445941139456068) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 12885590080) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 7315497029) (lf 130307497500845)) (node (lf 1812111379) (lf 132504104607917) (lf 51132995625029) (lf 1007675)) (node (lf 88520954929289) (lf 4094124059) (lf 6510338139) (lf 3326251)) (node (lf 95119098552453) (lf 1597507) (lf 4353927054535982596134) (lf 92369177608216))) (node (node (node (lf 2751602697) (lf 15435874371) (lf 2751602697) (lf 2751602697)) (lf 8707709976289488437388) (lf 6376005711) (lf 16040911023)) (node (lf 46731190509587) (lf 1482931) (lf 122610110881991) (lf 16846282943)) (node (lf 119859250946194) (lf 35738221977645) (lf 53332690051153) (lf 3342661)) (node (lf 10846892702916925472774) (lf 55531042021381) (lf 7047274597) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcaa462c41109e5 0xe74190c3210d86 0xcea195c12903d2 0x78c19048c785fe) (w 0x133c27b48c98252 0x9cc13a818c9197 0x1bc435884e6919b 0xebc1da8258919f)) (q (w 0x13ec35584f4875f 0xc4a27dc56309eb 0xd4419248d1821a 0x15e428448d38732) (w 0x235e20884f491ab 0x65246cc10d02a5 0x175246dc47108da 0x17ca2e7c5cf0d7e))) (q (q (w 0x1b1c38145d58d9a 0x65c1b5817e91bb 0x1ae427b48df831e 0x133c27448e18d5a) (w 0x2396082831291c7 0x20ba27dc13709f5 0x1772473c35306a2 0x1c442d348e98b62)) (q (w 0x23b635a85c291d7 0x23be1a5834d105d 0x23bc3ef83490fc5 0x23ce10585f491e3) (w 0x7740f288b704b1 0x23de2ff88a891eb 0xf7247cc2d704b1 0xd5441648fb85ca)))) (q (q (q (w 0x1e3247ec8e7108a 0x92c21f875d0f32 0x2406104833c91ff 0xc82481c2e507a9) (w 0xe9419d490583ba 0x92c393875e920f 0x2426104833e8ebf 0xf5a485c3070675)) (q (w 0x1adc2e1490d8766 0x24461d283c6921f 0x244e40281251095 0x24561a3834d1059) (w 0x96248bc34d0ff5 0xd3441f491984d6 0x247626784ea9237 0x247e3fb860f0fdd))) (q (q (w 0x962490c20b0bed 0x6dc4224923876e 0x6dc42f4925909e 0x6dc43049279122) (w 0xb941204929913a 0x6ac0d488629257 0x24be0d5816c925b 0x13aa498c6cf0679)) (q (w 0x1d7412549338d72 0x24d617283da8ebb 0x1be20c5c5470315 0xf2249bc5470c92) (w 0x48c0ba4939858a 0x24f615f87cc9277 0xc4a373c6e70da1 0x1fc3de493f8d72))))) (q (q (q (q (w 0x250e3db871c9283 0x19824a2c00b0eb2 0x251e2e585d104ee 0x198413882770481) (w 0x2c4a1878a9293 0x1abc2e04943887e 0x25361ba83249297 0x1b42392c7270e49)) (q (w 0x1ad42df47278dc6 0x1b424a8c4e7129f 0x73c10f4953860a 0x255e182825892ab) (w 0x13a24acc6b509d5 0xc524adc5430226 0x18642e1495d838e 0xeb41eb495f839e))) (q (q (w 0x258e1fb886492c3 0x114a4b2c4b10b0d 0x1a9434f848b0cba 0x9c434e496787d6) (w 0xb041e349698d4a 0x1a744b4866292d7 0x25be372825892db 0x1bca4b8c3830791)) (q (w 0x3d40ca49738ca2 0x25de097815692eb 0x1ff24bcc3f709cd 0x127c2c3497b820e) (w 0x25fe32386f092fb 0x1c7638f871d0015 0x1c7e14d829307a9 0x260618a86b909d1)))) (q (q (q (w 0x55a4c1c6190869 0x1364373498580f6 0x260e04089828dcf 0x1bd24c3c3f710a1) (w 0x191c35049898706 0x4bc0a9498b893e 0x263e22f86f0931b 0x264610889570675)) (q (w 0xc8a4c9c0f509dd 0x12cc3e2499585fe 0x26661038258932f 0x266e258861f086d) (w 0x2514125499d8102 0x267e0f58994928b 0x4344d0c6b30625 0x20b44d1c9890706))) (q (q (w 0xe0c4d049a5905e 0x12c421849899312 0x1d663ac824a9343 0x1bc24d3c3a50e15) (w 0x16fa4d4c4e90d62 0x1e2c21f49ab8d5e 0x26b61c882588f17 0x26be1ce839504b1)) (q (w 0x1bd24d8c86b0ffe 0x26d627389b38d62 0x26de1fb86110861 0xc524dcc65f0b99) (w 0xcc04b49bb9266 0x26fe1398324937b 0x25ea4e0c10d0629 0x29c13f497b821a)))))) (q (q (q (q (q (w 0x271605081969387 0x271e040807d0f85 0x139a4e4c3f109d5 0x1c5c00549cb8a7e) (w 0x150c2c147178e32 0x273609784f48e33 0x27024b7c64512dd 0x160a4e7c1bf0386)) (q (w 0xfc427349d18ab6 0x275607a815293a7 0x275e13d836d0741 0x8824ecc10902b1) (w 0x3524edc1cf0c32 0x1acc37a49dd814e 0x20ba4f0c31313bf 0x22c06949e38416))) (q (q (w 0xe2c089831293cb 0x27a607a84e893cf 0x1bc24f5c96309cd 0xe2437949ed8c92) (w 0x2844f249ef8ca2 0xe7e1b5839e93e3 0x27ce37283b70e15 0xf224fac12f09f1)) (q (w 0xe2c3ff49f7857e 0x26b61cb89ac93f3 0x13724fdc2730741 0x122c2d249fd81de) (w 0x28061c383c893ff 0x280e1c5854d0de9 0x281618a86b70b81 0x281e35284690d3d)))) (q (q (q (w 0x88a504c29d017d 0x88a505c0810c3e 0x27f43684a0d8102 0x191422886431112) (w 0x13e435a85dc93fb 0xf5c16889ac941f 0xb741d74a1187b6 0x13a2509c3d707ba)) (q (w 0x16d42fa4a158a9a 0x28660538196942f 0xbba50dc67f04b1 0xf6c1eb829904da) (w 0x26541b383a0943b 0x142250fc03b0252 0xe4c12c4a218ae2 0x288e1ed83d704da))) (q (q (w 0x289626c856d0a11 0x289e0a484db0a19 0x28a61ee826b0641 0x28ae35185eb0d4d) (w 0x28b61d985730e0d 0x28be1c9839b04b1 0x13aa518c4b50f89 0x19c19e4a3392c6)) (q (w 0x71c1904a3580ca 0x28e635a85e2946f 0x85251dc5b50be5 0x1640b94a3d8536) (w 0xcec51a8a3c947f 0x28f60a3850d067a 0x49c0ba8033064d 0xf741d88a2e9483))))) (q (q (q (q (w 0x28bc4b04a4387b6 0x290c16f82d304b2 0x12ec2b885aa948b 0xa4c0a18214948f) (w 0x1bca524c3390676 0x17ac19c4a4b8c92 0x1712526c3b30e0a 0x4bc19e4a4f885e)) (q (w 0xc40b74a5183ee 0xd9c4fd4a5382e6 0xc824fdc327064a 0x12d421c4a55824a) (w 0xf6a52cc07f14af 0x4bc19d4a5b8526 0xec416f825894bb 0x297e1eb83dd075a))) (q (q (w 0xce2530c2110671 0xcc1904a638766 0x17bc3854a658062 0x29a607a8a3694cf) (w 0xf5a516c7111459 0x1c441ed4a6b8e22 0x29be2a688e294db 0x2462538c41109f1)) (q (w 0x1c441ee4919852a 0x29d602d85f494e7 0x17e253bc6d71195 0x17e43184a798b6a) (w 0x29f601a85d094f7 0x29fe35f86cd0645 0x2a0635f86cd064d 0xf6c541c2990e09)))) (q (q (q (w 0x1c940054a85875e 0x2a1e2b9850e8e4b 0x10e2544c2710ba5 0xb4c4d64a8b80fe) (w 0x2a3e25a8698951b 0x296e1d88a5b0671 0x2a4630e86171171 0x26b2549c2130679)) (q (w 0x2a561ee83db0762 0xc9a491c3b91245 0xce254bc6d303de 0xa6c19e4a99853e) (w 0x177a14dc2ff118e 0x26fc1934a9b8b62 0x2a762b9850a937f 0x1c2a51bc375146d))) (q (q (w 0xafc3ec4a9f8cca 0xdb43684aa18582 0x2a96149833e9547 0x362553c923118d) (w 0x16c42f14aa9898a 0x2ab636c84111557 0x2abe3de82c30fed 0x1c12558c3b3118d)) (q (w 0xb0c44d4ab392de 0x17c0684ab58f9a 0x12d43de4ab780b2 0x2aee14c896e9573) (w 0xe8a55ec1131429 0x1c121d1c24d04a6 0x16d42f84abf8d92 0xec455283da9583))))))) (q (q (q (q (q (q (w 0x2b0e13885cc954b 0x1f1c562c2c310d9 0x1c1c33d896e958f 0xe1c4064ac98e12) (w 0x2a545468a5e9597 0x2a3636285d294bf 0x7ca54aca151025 0x28220f9c03704ea)) (q (w 0x19043424a0980be 0x109e1f584268d0b 0x1372212c3eb0849 0xfa420244dd87da) (w 0x101e1f48406880b 0x198a330c63f0cc1 0xd0c55846638c7e 0x234e09288d29563))) (q (q (w 0x7fa32bc6370cad 0x70410041ff8382 0xbf60e182fc8403 0x1072200c3e10801) (w 0x6fc0eb441d87c6 0x19be31c866e83af 0x16ca338c6390ce1 0x6fc0ec45b38c76)) (q (w 0x76e0df81da83b3 0x2ab24f8c1a713e1 0x1b644624aad8c02 0x259e1288966918b) (w 0x160a4a4c63f1291 0x1b645384acd8a8e 0x1c8e391800a94e3 0x2a38dc71b0015)))) (q (q (q (w 0x1d54125400b8e42 0x1d563ab824a8e43 0xbf2125c75b0495 0x1db417e47578ed6) (w 0xbf63b782fc8eb7 0x10fa3b5c787087d 0x1e3421f476d8f12 0x10fe3c7843e8edf)) (q (w 0x16ca3c3c79d0b65 0x1e7c2d947898f42 0x1cb63dc872c8b67 0x1c823c6c7b90f55) (w 0x1ee43b547218f72 0x1d0e3dd87428ed7 0x1d5238dc7bb0e35 0x1eec3b647558f76))) (q (q (w 0x1cde3db87368edb 0x1d3a3a2c7b70e89 0x1edc3be474f8f6e 0x1e0e3db87828efb) (w 0x1e1a3abc7b70ead 0x1ec43a347878f6e 0x2e3d8800a8e8f 0x1ca2125c7b10495)) (q (w 0x1e6439847298f32 0x1cee3cc873a8e63 0x1c8a3c7c7990f29 0x1e643b747238f32) (w 0x1cce3bc87328edf 0x1cfa3a5c7790e95 0x1de43a9473f8ef2 0x1cf63bc873c8ea7))))) (q (q (q (q (w 0x1da23bac7790ee9 0x222400c47698ef2 0x112622480188ef3 0x621f6c3ed0031) (w 0x207400c43e987d2 0x1e6644380188f2b 0x621efc3df0031 0xfbc00c43eb87d6)) (q (w 0x110e221801887df 0x62227c44f0031 0x21f400c479d9066 0x1e8643880188f3f) (w 0x623d5c85d0031 0x21d400c47b1911a 0x1ee644080188f6f 0x623ddc7e70031))) (q (q (w 0x212400c47e790f2 0x1f2e3e58018903b 0x114a00cc8030031 0x442294017802e) (w 0x5600a84528023 0x16ca229c1c50f11 0x7143c345b3838a 0x1e264c8833e8f0f)) (q (w 0x2812401c61f14b1 0x4fc3d54833839e 0x191c2e948498286 0x243c188485d8df2) (w 0xbdc4a24871839e 0xc4c0e6887585f2 0x4fc1f448798632 0x12fc34e487d8286)))) (q (q (q (w 0x248c19d48818cb2 0x22261c083c8910f 0xcea446c11309d5 0x192454749918286) (w 0x10444294a05858a 0x189c339869e94b3 0x135c209871c959f 0x1dba568c4f709ea)) (q (w 0xf1a569c5690ace 0x183c4284ad5858a 0xe1c3fe4ad790b2 0x8241f64ad98706) (w 0x12ec2d14adb9262 0x18544284add8aea 0xce41db891895bf 0x189c2ea823f047a))) (q (q (w 0x1752570c20b0ce6 0x1e72571c6730c4e 0x2072572c143027e 0x2a3a573c143027e) (w 0x82c2f94a8f8c36 0x16d4575c67315d3 0x73c1884aed8c52 0x2bc61da83da95df)) (q (w 0x2ade0a58ab70679 0x65a579c03b0645 0x1bc20f9c32103e6 0x250a57ac5c10d5e) (w 0x13ba57bc4d309a2 0x41c0ac4af9820e 0x2bf6257858695f7 0x1ad419081c70b85)))))) (q (q (q (q (q (w 0x2bfe27784e701ea 0x1442580c06f15ed 0x24cc1894b038ab6 0x7ec0fe8944960b) (w 0x71c0fb821e928b 0xb741688258960f 0x129c257843e9613 0x2c2e09087a0895f)) (q (w 0x160a081c10302b1 0x156c3814b0d8abe 0xb041e44b0f8cca 0x18dc31c86949623) (w 0x7040df821e9627 0x2c5e02183ee962b 0x56427480751601 0x1c92580c543020e))) (q (q (w 0x55c08580fb026a 0x3d42754b1982b2 0x2c7629a84e69637 0x54a58fc201043d) (w 0x1c94590c0fb0262 0x2c6658c807500de 0x12ba29ac5351619 0x265258cc5351632)) (q (w 0x14fc57e4b238686 0x2bf600587388a7f 0x1eaa592c4a70b0d 0x2c9e0088015002e) (w 0x10e411285bd0d31 0x10e2594c0810962 0x1a4a595c08107ee 0xd0c19d4b2d8c8e)))) (q (q (q (w 0x42c1ff802c965f 0x55a016c1d100ea 0x2ac2598c06f026a 0x14d42574b33825e) (w 0x2cde0408156966b 0x21ec59cc6490b7d 0x161a59dc3e107ce 0x18f43794b3d8a82)) (q (w 0x1d7c2574b3f8c6e 0x1bc42c386dd06c2 0xecc1e94b418df2 0x19242a08af49687) (w 0x161c34886f0968b 0x1c743ac85410dbe 0x54c03a806f01f6 0x2ccc15b82ad02ae))) (q (q (w 0x2d144124b479676 0x18745a38b49837e 0x18f42a086f0968f 0x2bd25a3cb470c6e) (w 0x55c402821d0a8e 0x2ac45a1812f035a 0x224c55a86490686 0xa9c30e8687168e)) (q (w 0x161c34886f8968f 0x20125a5c3750a82 0xe645a58893126e 0x161a49bcb4706ea) (w 0x15942c24b35966a 0x2d025a5c4af168f 0x21a442f85410c92 0xadc49b88651032))))) (q (q (q (q (w 0x187459d82c1055a 0x2d061d9870a926f 0x2c5458c4b4d8ab6 0x2c4c59d85410b0e) (w 0x224a58cc61d126e 0x187449b8b191652 0x2c6631e86f0926f 0xdf4594c6df0de9)) (q (w 0xf941f084e686fb 0x14d409a8942969f 0x2d4e07a815896a3 0x8825aac2ff0651) (w 0x2d5e0378157009a 0x1d825accb3302ad 0x17125adc2cb0e42 0x1dac3c84b5d8052))) (q (q (w 0xbfc1a183248f23 0x2d860ce83c296bf 0x217a5b1c02902b1 0xf844c14b65857e) (w 0x18ec2e04b6787c6 0x1d5e3ab875896d3 0xe5c564436386c6 0x1c3c1a183b307aa)) (q (w 0x2c6631b8b1896d7 0x8825b6c5b10d75 0x1be25b7c1c1037e 0x2dc632a825f84be) (w 0x2dce32983fd12a1 0x9141fb838f1369 0x1dac3b087710596 0x2dc458c8b010a6a)))) (q (q (q (w 0x2dcc5a7858708fe 0x2c060408b6e8ee3 0xde459447718ee2 0x2c6429a88fe96eb) (w 0x2dd45a7858708fe 0x2dc43b882a91602 0x3ec5a8477196e6 0x5640ab8b6f005a)) (q (w 0x2dcc3b8807b0186 0x161c23f8b19169e 0x2d9c2af876c805b 0x1d8c36f86f10ca6) (w 0x2dc458c82cb16b6 0x1c72061c58708fe 0x884098813503a2 0x1dc63c5808102ae))) (q (q (w 0x21fc32386730d45 0x216c2f085bf0e1e 0xf8c1f083e71116 0x2c642af87708bc3) (w 0x161c24f85e108fe 0x115c4d586f08bc3 0xa0c2f047718ca6 0x1dc415380c30512)) (q (w 0x23fa061cb010b0e 0x11fc58c8b670abe 0x17865ba85870ee2 0x2dc406182a91602) (w 0x2bf657e811a8187 0x55c0978ab116c9 0xc2401680c300f6 0x178a016c583126e)))))))) (q (q (q (q (q (q (q (w 0xa0c54d40c3809e 0x42c0ac4b518512 0x16c42e04b6580ea 0x121424485dc96cf) (w 0x2d8e03a8b6296e3 0x30a5bbc3b307a9 0x19cc35240c3809a 0x2dee2d885be96f3)) (q (w 0x2bf25aec1d116b9 0x19cc3844b7d826a 0x2e062d880c296ff 0xd7c0d24b838daa) (w 0x1c743ac83a70786 0x1b545554b859662 0x2e1e1ba83c29557 0x2da25c4c081086d))) (q (q (w 0x16e435d4b698c6e 0x26ac3794b8b8dd2 0x2cbe17f8b2e971b 0x55c0ac80dd16f9) (w 0x207c184821d03a2 0x2df62a0854710de 0x16125c7c0dd15f9 0x10fc2b28b850906)) (q (w 0xfc1f44b858e4a 0x2e4e37785c49723 0x14dc2a281311709 0x2da42a0881f10de) (w 0xe9c3aa4b8596ae 0x1bbc10083c30e9a 0x8842e185c50b62 0x2e565b4807516c6)))) (q (q (q (w 0x2e125cbc08102b1 0x2d5c2a0881f172a 0xde41d383c2970b 0x161424181a0972b) (w 0x6865ca88ff0aca 0x54c03a8afd01be 0x15141848b8502ae 0x151c40f886f0a6e)) (q (w 0xad45ab8b690a82 0x120e0168b7d0552 0x207c1848b8f172d 0xb2c3a78764970b) (w 0xa0c2d882630402 0x2d8c11085c30b8a 0x31a3b2cb8500ea 0x1d343b684a90172))) (q (q (w 0x2d8c2e185b10402 0x56406e8afd0046 0x1d9403d82ab0442 0x2e65b4881f0612) (w 0x31e1428287033d 0x2e65ab80b9166d 0x2e23b2c3991009 0x151c4378b7d0906)) (q (w 0xb42a085450a6e 0x1504449402d926e 0x9c11040b9805a 0x3ec07384e88907) (w 0x1d140ed8b5681cf 0x2dd43ae87590e46 0x22d418480e716af 0x39e5b2887b104a))))) (q (q (q (q (w 0x39c0a980fb16ad 0x21ec41288b50612 0x224c5b282b50552 0x5c00a879e81cf) (w 0x2dac4324b578022 0x195c3784b638ab6 0x97e131825e96fb 0x22e41538b630b05)) (q (w 0x24dc01680b901ce 0x2e62508584805b 0xd6c58a88ff033a 0x1c52073c3c9078e) (w 0x24de383870b0ce6 0x39e1e383a901cd 0x2bf406f83a90341 0x55c0a9807500de))) (q (q (w 0xf1c58a830901ce 0x151c44b83c9070a 0x39e43785450a6e 0xf1a0d0c6d51535) (w 0x15040734b638752 0x1d9419040e7805a 0x54c10f80f5038e 0x2cbc19c812f03ee)) (q (w 0x217c1d9834305fe 0x39e073802d0a8e 0xf623b2c6730bed 0x15040734b858e1e) (w 0xea41c285e081cf 0x160c1e383c9162a 0x1786073802d10be 0x2542593c86b164d)))) (q (q (q (w 0x2bda5ccc45708b6 0x2d3c2738637009a 0x12844a881570446 0x56408584391732) (w 0x2041fb8225037e 0x18dc31d85be9733 0x17840408b589737 0x39c0168b988bc3)) (q (w 0x7dc1a0402d8bc2 0x115c22d88ce81cf 0x2cc459089428bc3 0x11fc2f08b650a6a) (w 0x22d42a085870b06 0x250e449887b104a 0x2d663b787a70cad 0x1442016c02d1285))) (q (q (w 0x1a9a4a1c70b066e 0x15042c14b998c8e 0xb25cfc55b173b 0x1b7437a402d8c42) (w 0xaa415a875c9743 0x19dc10885f29747 0x2dac16f8ac8974b 0x1eda5d3c70f0766)) (q (w 0x229400b8011002a 0x2eae362870a9753 0x2b225d6c4d109cd 0x2aca5d7c70f075e) (w 0x1c3c16f82d3075e 0x2ec61fd84349567 0x3525d9c4090a1d 0x2d9438e4bb58142)))))) (q (q (q (q (q (w 0x88a598cb311642 0x134458e4bb783f2 0x2ee62048982963b 0x1c2a5ddc6490d31) (w 0xb4c12c4bbd892a 0x19143814bbf85be 0x12cc3e64bc18c82 0x2f1636483269787)) (q (w 0x4bc5e3c4090a21 0x144436585f49793 0x2bfc1ba89b49797 0x15043248950979b) (w 0x5c00a87b0979f 0xe141e44bd19186 0x2b1615f8ac497a7 0x1a12579caf30649))) (q (q (w 0x52c2874bd58542 0x2f6626d83ec97af 0x65a4b6c67912d9 0x19ec3824bdb8152) (w 0x2f7e083880697bb 0x16125f0c7850839 0x2f8e2508431090a 0x2d8a5f2c5411069)) (q (w 0x41c50a4be7855e 0x2fae5a883c697d3 0x2fb61fa86530b7d 0x16125f7cb4f10dd) (w 0xff44674b7196e2 0x11f42ee46538ca6 0x2dc65b88bf18902 0x21e043808d0f55)))) (q (q (q (w 0xce25f9c7ad0cdd 0x2fde1018bf58772 0x2fe61f183e10861 0xbe06b802f01a9) (w 0x2fee31386730d41 0xce25fec2b90791 0xe1c4024bff8406 0x15042a388049803)) (q (w 0x30162bb85089807 0x2baa603c26703ad 0x42c2774aeb8c4e 0x19942ef4c0987fe) (w 0x1bd436d86af0e16 0xe0c3794c0b8daa 0x303e24a8426981b 0x19424985070849))) (q (q (w 0x304e076817e9823 0x155260ac0ef09b9 0x16122aac559088a 0x17405f45598966) (w 0xe5c514405d8936 0x2f3224dc711075e 0x19245c64a2987ee 0xecc5528a22979b)) (q (w 0x19cc5594a238e22 0x305e1fb84349567 0x14342b8805b084d 0x16453a4c198a16) (w 0x306e1c18bcc94eb 0x13da60ec1470a15 0x85260fc6d70ac6 0x3086033829f0bde))))) (q (q (q (q (w 0x1432611c4b10b09 0x28ba612c1471262 0x160a542c39b150a 0x12dc2c34c278ac6) (w 0xbfc4df8aa69853 0x30b6045879c9857 0x199c617c40d0bb9 0x30ce2b18a769863)) (q (w 0x5d261ac6091079 0x29da61bc16f00ae 0xecc19d4c39825e 0x30f651c88c49877) (w 0x30fe32d81eb0b99 0x1e72620c61b1085 0x1612621c11d0246 0x18545144c458ac6))) (q (q (w 0x128439e843e988f 0x48c045816a9893 0x2a661508a989897 0x1a12626c1210f39) (w 0xfdc57c4c4f8932 0x19fc55f8a6295f3 0x18c10a4c518422 0x315608684e898a7)) (q (w 0x2b4409981390e49 0x2ce262bc78b087e 0x1d143c54c598b62 0x25ba62ec1d718b7) (w 0x248c38487071532 0x31860e38af498bf 0x2462631c07d14ad 0xa4c10a4c65875a)))) (q (q (q (w 0x3196632899498cf 0x2be24cfc39d133d 0x4a454b4af98a9a 0x31ae162869698d3) (w 0x13ba4a7c94f09d5 0x17f42e04c6d87ee 0x4a46264c6f8b62 0x14dc2ae8582989b)) (q (w 0x31ce2a2896498e3 0x31d61c2825f0791 0x147e28e851f09d1 0x31de43d860f1675) (w 0x200438981b114bd 0x22142a0854d10ee 0xf841f284e70686 0x31ee08684ea98f3))) (q (q (w 0x211a63ec3e107ca 0x23ea63ccc7d18f2 0x31e444548fb869e 0x31fe083815298f3) (w 0x2d3a640c08f1275 0x4140a94c838a82 0x321e2a68b4e990b 0x13aa644c67b0e11)) (q (w 0x21ba645c3e107ca 0x31ee1f083e518f6 0xf841f1861b1341 0x31ee63d87e49343) (w 0x16a2646c5ff0b7d 0x22344004c8f898a 0x324e33987029923 0x237a4ffc57113fd))))))) (q (q (q (q (q (q (w 0xf8c27c40ad815a 0x15d43844c9587ca 0xf7a64cc679192f 0xc4a64dc0170022) (w 0x10d264ec1130702 0xf841f18c9f8c42 0xf9c1f0895e9943 0x222c38985a89947)) (q (w 0x10d4219861b093e 0x4bc2ad816b00d2 0x145427c84f3036e 0xf841f283e310e6) (w 0x20042a18bee8867 0x21bc0db81a910ee 0x329e27c8872994b 0x32a60f2834f0641))) (q (q (w 0x21fa655c0811941 0x13ac4374cad9556 0x1d140ec4caf81ea 0x32ce0db83d69963) (w 0xf1a65ac2db140d 0x19942ee4cb7857e 0x1424032850a9973 0x32f6210850e9977)) (q (w 0x55a65fc1ab0b4d 0x2f543834cc180fa 0x2c6c0b64bd58e06 0x5c2661c3e107ca) (w 0x237a662c16d07a2 0x1b1c65d4cc78152 0x332e65088309993 0x562666c3991951)))) (q (q (q (w 0x33460838ccf80f6 0x47c18184db01e5 0x15cc2d14cd38282 0x221400a8c9a99ab) (w 0x335e14a86a29937 0x198265ec1451979 0x16d42e84cd984fa 0xf841f1843499b7)) (q (w 0x1234247870899bb 0x25ce1c2897299bf 0x32ea670c27b0cc1 0xb0434b4ce389b2) (w 0xf1c160883099cb 0x33a61c1831099cf 0x33ae26180a901b1 0x32ba676c5e310fd))) (q (q (w 0x173a677c3e107ca 0x85c3174cf1838e 0x33d633c86a499e7 0x33de044808f07bd) (w 0x323267cc4270a11 0x142a646c3e707c2 0x142a67dc4d90aee 0x51c67d4cfd89b2)) (q (w 0x122c246850e99ff 0x33fe0a38cff1936 0x22343e489f11001 0x20c44238ca100fe) (w 0x21bc1ef81e703de 0x136c21084970ba2 0x142c28786c10d96 0x15e40a383e107ca))))) (q (q (q (q (w 0x34060d387c893e3 0x10c438c84b31002 0x2462681c3e107c6 0x8fc19e833f060a) (w 0x20c4105834d047a 0x2214304862110fe 0x341e6818cc29a0b 0x33fc4f88cfb1935)) (q (w 0x1b2c2e549f1828e 0x222c28586590d82 0x21bc68389a10ab6 0x27c60a38d0513e2) (w 0x223407a891502e1 0x1f2440084eb00fe 0x337466181b50356 0xf841f289f110ee))) (q (q (w 0x27c60a38d0510de 0xf7a661cb1b02e1 0xc1c02c85d10066 0xcec19f86c30d9a) (w 0x341e1a68cca99ff 0x33dc684c3070679 0x188443f88310416 0x341c66e8d0b8c12)) (q (w 0x3062683c069028e 0xc1c26d833d0416 0x27c2686c14719ee 0x1a465049f19a0e) (w 0x343e1a688311a0f 0x6ac688c56310ed 0x4bc0b688011a27 0x13e427980f50226)))) (q (q (q (w 0xf841f283e309d6 0x211c687886f0dae 0x343e4f88873068e 0xf941f1856309e5) (w 0x21dc4f888730dae 0xf941f189f49a2b 0x32bc0b84d178dae 0x343c1f083e51a2e)) (q (w 0xf0a4f8c9f110e6 0x34661d28d178706 0x33fe4f88d0f19fe 0xf2441882bf0f91) (w 0x5bc1ba81e5036a 0x1b4c6778325064e 0x343c67f884705fe 0x32bc0b74cff9a2a))) (q (q (w 0xf9467f885b036e 0x32be68a8d0f07c2 0x32bc09f8cf71995 0x8f24f8c9f100d2) (w 0x1a46614caf8416 0x21bc1f083e519ba 0x51c661c9f10bf6 0x1b5c4fa8cc29997)) (q (w 0xf941f18ccb10e6 0x21cc36b84f89987 0xf8c665c12f028e 0x15cc43b4cff87ca) (w 0x34562858d0f9906 0xf8c0fb85ed19d9 0xf0a676c5fb07ce 0x143c6768341074a)))))) (q (q (q (q (q (w 0x24bc43b4ced9a1e 0x2684400806901ea 0x222c5018cdd1916 0x1aa436a887f0c46) (w 0xe0c68a86cf19da 0x216c1a388470bf6 0x330c4f8886f0696 0x27c60da8d10925f)) (q (w 0x3d46898d0702d9 0x223440084eb09e6 0x24bc43986d710de 0x20c41f083e507c6) (w 0x330c1a38847069a 0x322e36b8c94925f 0x33fc4974c9590e6 0x21cc1f284f8925f))) (q (q (w 0x330e09783e3028e 0x21dc676cc8310dd 0x21cc687c5131a0f 0x25c2688c92f0dae) (w 0x216c4238d138582 0x16a40b58711068e 0x3d42ad849f13e2 0x13cc5fc87c90a66)) (q (w 0x1a403f8bef09d6 0x144c439886f1942 0x222c41889a110ee 0xf8c2fd86230c4a) (w 0x172a650c3e107ca 0x1c2435e89230cb6 0x221438686730e06 0x339c42d4d158b6a)))) (q (q (q (w 0x27c40b5834b069a 0x2fe403484b50f92 0x3454445861b19ba 0x13e4279855b033a) (w 0xf941f1891d01ea 0x33fc6888ca107c2 0x21dc437851310e6 0x5aa4f8cced125e)) (q (w 0x342c6824ca181ea 0x13ac0da8ca099cf 0x1ca43a84ca18f92 0x3140ff80838106) (w 0x86600380030432 0x13e4279819d078d 0xf941f1851310e6 0x216c1a58432833b))) (q (q (w 0x320c43b8513033a 0x14cc07a828f0432 0x13ac2f185dd17f2 0xf941f18cdd17de) (w 0x18240a783e707c2 0x866147866e833b 0x24bc0cec19d10dd 0x10ce4f8887f1a22)) (q (w 0x1ca60fb820b1959 0xcfa497cca31061 0x185443d49f18766 0x3145fc4cad8866) (w 0x1f24400888919ba 0x6dc0da81ab10b6 0x5aa444cced10ee 0x222467f80691636))))) (q (q (q (q (w 0xf94437861519ba 0x2226219887b07c2 0x21ec444834d125d 0x82c19e48898866) (w 0x26bc67f829a925f 0xc844378c871002 0x221467785c3038e 0x10cc43d83e707c2)) (q (w 0x32b44448847068e 0xd401e81708867 0x6d468680949113 0x51c444817102de) (w 0x136c54e40958866 0x16402d8c249637 0x1ca61f18728984b 0x962643c5fb19cd))) (q (q (w 0xcf419f83050542 0x32b6442820b03c2 0x3d42bf8d0302d5 0x1a427584e717f2) (w 0x21bc1f083e519ba 0x1fc6504ce7990e 0xf946438cdd00d2 0xf0a643c86f07c2)) (q (w 0x21f46434ca1830a 0x8f2676cd070866 0xcf4656830719ee 0x33b4418820b0be6) (w 0x32b62da843310fa 0x2684676cc8710ed 0x321e643883099ef 0x32b401a803f195e)))) (q (q (q (w 0x320c43b4cad8866 0x332c4378cad1a07 0x329a656c3e507c6 0xc9a653c12f028e) (w 0x5ba665c2ff0da6 0xefa0cec6d5033a 0x20043e48185057e 0x34020c2c1ab036a)) (q (w 0x150c1e38801057e 0xe9442d818510ee 0x7dc0ce833f194a 0x13ac27385e301ea) (w 0xf941f1860b1986 0x1b5443783e707c2 0xf8c6538ce6830b 0x329643f86d507ca))) (q (q (w 0x1b4c0f2811f064d 0x32966568ca4994f 0x33bc0ce81ab1921 0xf7c1838ca7108e) (w 0x10cc1f083e510fa 0x21fc0c2883110de 0x6766528877195a 0x8f430481f70bc5)) (q (w 0xf9c1f18035007e 0x61441886d50866 0x248a648ccad10fe 0x22419f823d03c2) (w 0x324443e819d0412 0x32b443f81851062 0x20a0cec433110a 0x2fe433481ff096a))))))))) (q (q (q (q (q (q (q (q (w 0x1b5466e85dd0bc6 0x18a4312888b10fe 0x1c00183e3042e 0x6742fd814f07ce) (w 0x26846618cec8007 0x61443f86231116 0x20e0ce80031062 0x1b5c439814719ed)) (q (w 0x21fc311888b0106 0x6740018831030a 0x101c68788888007 0x21cc0a380030866) (w 0x4bc64a40838dae 0xf40068889012a 0x2562198003080e 0x18540b087290679))) (q (q (w 0xc17f809510f6 0xf8c4fa816a830b 0xf401a808307ca 0x20e2198003080e) (w 0x20c0b08185190d 0x20e04a851310e6 0x4bc40081ab02d5 0x20c4238c8b111a)) (q (w 0xf9404a851310e6 0xf401a886f07c2 0x340c2198003080e 0x119464d400390de) (w 0x2a744ff85a509b2 0x10cc2898a870ae6 0xd1c4b888468107 0x256001834b10b6)))) (q (q (q (w 0x216c1a688310582 0x16a20b0c0030696 0x1b5c27984c50ab6 0x20c15f88730f92) (w 0x58444580950e1a 0x14cc40081ab19fe 0x21dc27584e70226 0x216c1f083e507c6)) (q (w 0x211c1a688310696 0xe4378003068e 0xa041c3750791 0x7c2001c86f1906) (w 0x1e3c3a8409584ea 0xc63d41618972 0x8ec313888a830b 0x67610582a70d22))) (q (q (w 0xd8c1e1835d0ead 0x2600488831036 0x332a1aec3450649 0x20c21b1c34503ca) (w 0x211c219c3631956 0x1f9427580f518fa 0xf9443783e10006 0xa3c0048b8a8e53)) (q (w 0x32342e185dd04ce 0x1ca443d85ff1556 0x2fbc63e83e707c6 0xc3f283e507c2) (w 0x6741e4400990de 0x32ac66e883100d2 0x16fc0e386ef17f2 0xf845f783e70b86))))) (q (q (q (q (w 0x2443f80030fca 0x10cc43d40098c2a 0x211c27580f50012 0xf841f2886f18fa) (w 0x1f92004c0030fca 0x31e20cec0031956 0x21bc00187e518ee 0x26004885b0e52)) (q (w 0x211c4188ca310f5 0x17c45588aeb0c46 0x1c1427f85010d8a 0x21cc38786730e12) (w 0xecc36a887f0dae 0x268443b44338012 0x82c19c86c9145a 0x222c0ce88310692))) (q (q (w 0x1b5c43983b30866 0x10ce00486d510fe 0x1f411b82d90f91 0x77430d8cdd00d2) (w 0xbfc1a283391246 0x22141058185108e 0x1f9400486d510fe 0x67441841858006)) (q (w 0x140c19e4185830a 0x82c31383450bee 0x21cc17f819d1062 0x61444586730dae) (w 0x1ca600486d510fe 0x13fc3abcd190e15 0x2bac31386c50bee 0x21cc0ce88310416)))) (q (q (q (w 0x19cc219885b0dae 0x1b5443f81851116 0x2639488470012 0x1c3422084bb12d9) (w 0x4400b87a0830b 0x1e82219c899002a 0x2f62394c11f024e 0x1e3e287850b0846)) (q (w 0x1f262a880a9031d 0x206e0f283010645 0x13e243ec2cd11f1 0x147421f4889899e) (w 0xfc0f8488d88c2 0x178c14781fe91f3 0x16d4479496d8bba 0x181e3038c309343))) (q (q (w 0x27d608081150e49 0x1eea4ffc5411369 0x1fd40088015002e 0x182430d88be97b3) (w 0x230c0088bd097f3 0x21d643a831297a3 0x13da602c4d91809 0x30c626786d7026e)) (q (w 0x8ea63bc51502dd 0x31e604681df05b2 0x31ee0a385130a1d 0x100c643c65f0ba5) (w 0x25bc5e881ed1917 0x2682646c6bd0dc6 0x99c37c49a18c4a 0xa8c24e86849923)))))) (q (q (q (q (q (w 0xe246488310992b 0x326e3648a5a9923 0x1c441eb8a2f150a 0x33a2542c34b0766) (w 0x27a651c1bf0386 0x1194350409f88c6 0xc940748794994b 0x1e540938a969957)) (q (w 0x32b617f8143027e 0x2ffa661c26d046d 0x10442f14cdd8762 0x339e0e281c10db2) (w 0x2402676c1470a19 0xe1c1e149018296 0x33de58087dc99df 0x17ec1a28347102a))) (q (q (w 0x34062b98c7a99ff 0x49c681c2090f29 0x32b41b18ca7067a 0xfdc2e14d0585fe) (w 0x6fc68288251a0f 0x207c67f85fb038a 0x7140df8d069a17 0xf0c09789069a1b)) (q (w 0xc8c07a837502a6 0x209436981e506c6 0xbfc68587dd1a1a 0x342e40f8cff0bf6) (w 0x10ac2a683871369 0x267c36a85e30ff2 0x32b43118aa7104e 0xb04412882b0da6)))) (q (q (q (w 0x1f7458a82211a1a 0x70468588151602 0x17ec0e281bf1052 0xc8a685ccff103e) (w 0x20a41018229135a 0x33fc685881914c6 0x2c0440a422985fe 0x1b4c65687dd0452)) (q (w 0x20645588cff0bf6 0x2bcc65542299a16 0x6dc2c188229957 0x297c2ad8c7f0fba) (w 0x15343168b6b0e1e 0x26b43fc82110526 0x298c40f88290732 0x2ac409782ff19fe))) (q (q (w 0x18b61148d0b1032 0x30cc41187111965 0x4bc1d981471042 0x293410a4b6b9562) (w 0x20aa619ca630e3e 0x1c4438788231692 0x32ac35e8c331693 0x18c40f85fb0c5a)) (q (w 0x2ac417f8cff14c6 0x18b61148d0b1032 0x8b44d68b4907a9 0x298c114862d0406) (w 0x33fc68588190766 0x17ec17f8829103e 0x18b6488833a8453 0x2d260a1813f0f29))))) (q (q (q (q (w 0x153453b855b1815 0x80c2ff89af0ff2 0x8f41ba8827066e 0x23c40f8321195e) (w 0x2d24410812703c6 0x20a40e0812f028e 0xd1468288250452 0x1fe42a68a289693)) (q (w 0x20a4190881f135e 0x82c41385ff0536 0x209417f8b49067a 0x2a9a619c3451a0a) (w 0x2d244148c3303ba 0x49c3ca4c33868a 0x8246198cab823e 0xd1417f8b49067a))) (q (q (w 0x30ce55888189693 0x32ce3fc83a519de 0x33fe1a288c70242 0x33fc3ca81291965) (w 0xbfc19e88c70412 0x2d243ee898d068a 0x41c5374cb381ea 0x54c083881e99ff)) (q (w 0x4dc41489af0ff2 0x532682cb490fba 0xce41b9820901da 0x2a9c49182591a17) (w 0xc9419086bd03ba 0xd1417f88291a0a 0x2fdc5a484f11966 0x8e25fbc34505fe)))) (q (q (q (w 0x52414a879503c6 0x8a4101829b0672 0x341617f83451202 0x26bc0a981070ff1) (w 0x1e540f1881f0642 0x1f74414812f0292 0xbfc1a289011692 0x32cc5fb88211a0a)) (q (w 0x33bc4d787f89693 0x20a40f18d0d8642 0x231c1d28d051966 0x2fdc41083451692) (w 0x9640ee8d0c9a1f 0x1e5426d80f306de 0x2d2446383a51a1e 0x2fdc41089011a0a))) (q (q (w 0x32cc1a282ff1052 0xce40768d0286df 0x9641d68373118e 0xc8435e81e303ba) (w 0xbfc41489ad064a 0xdbc40c8cb3068a 0xd141b7881919ba 0x339c413436f85fe)) (q (w 0x185c1dc83390422 0x51c4108cad104a 0xdbc40a829b0fba 0x156c27b43ad85fe) (w 0x2fde36b870b1693 0x28ea659c6211601 0x32cc1d64a3b8422 0x2fd21d6c36f102a))))))) (q (q (q (q (q (q (w 0x182c5804bf58422 0xd1c3ee836f102a 0x19dc51d4cb3875a 0x187430b882b104a) (w 0x8a465988271602 0xd1c3ee836f102a 0x188440a43ad875a 0x35a659c36f1603)) (q (w 0x13ba681c4c5036a 0x340c41185430856 0xb0415f882b0f82 0x1b542f18ab11032) (w 0x17c40f87f9104e 0x3d465581250426 0x1a458a82a7038a 0x32cc0df81c10442))) (q (q (w 0xbfc19e836f102a 0x33bc3fc405f868e 0x32ae0d981a71032 0x32ac3e082bf1865) (w 0x231c1d2805f02d6 0x7041108069162a 0xdbc40a8cb3037e 0x3114411405f868e)) (q (w 0x1a7c350870d093e 0x20ac67388270ce6 0x207a619c2a70582 0x30cc40c89ad16d6) (w 0x209441085c10c8e 0xd1c02f8cad028e 0x8a40e281bf1052 0x20546598b15075a)))) (q (q (q (w 0x25bc368405f86de 0x205402f8cf68453 0x5ca02fccb306de 0x5c3ca436f984a) (w 0x10121d6c011002a 0x1024581479588de 0x70c26786ba904b 0x151c2c341c5838a)) (q (w 0x15044714b038966 0x309632b86f296d7 0x206a619c4b30b0d 0x206e1a786d30722) (w 0x24d2655c4290b01 0x125421249358766 0x2240b54cad8be6 0x19943494cb38286))) (q (q (w 0x33de65688f299cf 0x328e02f8ca3102d 0x82c681c3050671 0x181440a882710fa) (w 0x1f02413c8290c3a 0x1a6440a84b705c6 0x208c4158827162a 0xf4c542870f054e)) (q (w 0x71437583b307ae 0xdd41a587f90352 0xc5418888190226 0x6fc41481c31946) (w 0x71640f805f102e 0x70c1c58113062d 0x12de02f8817037e 0x1f72413c4091341))))) (q (q (q (q (w 0x207c0e28b15939e 0x205a0e2c05f102e 0x21f24e7c05f139e 0x70c18a496192c2) (w 0x341602f8817037e 0x12342d64d0d81ea 0x71636b81c49a1f 0xeb2688c54113c1)) (q (w 0x51c41043ad9052 0x14cc2c34d15838a 0xfe01f84049a37 0x3416682810d103d) (w 0x1f7468ec05f102e 0x6d426285aa9a3f 0x341668287dc9a43 0xf6c19d8305177d))) (q (q (w 0x20a41a583b3028e 0x7144108ca31032 0x1fe425b881e9a47 0x328c40c8d230352) (w 0x12de02f88171a0a 0x2a945218a2f12c1 0xdd41ee48299052 0x187410f8311054e)) (q (w 0x205c0df81c30382 0x12de25b882b00be 0x6a425b88291029 0x279c3fc834b1a2a) (w 0x20640e1805f102e 0x17c40b8b151946 0x328c40c44b7903e 0x161c258882b0e1e)))) (q (q (q (w 0x207c25b88230a82 0x208468e87dd0a26 0x34340b84823838a 0xd3456d8829811e) (w 0x208426d8823028e 0x273c3ee482b838a 0x110a40fc81f1056 0xeb418382091052)) (q (w 0x15dc2bc833b067e 0x51c1a6850b0dfa 0x208440f8d1d0fba 0x71641184b7038a) (w 0x69c3e043ad9602 0x20641c082bf0ff2 0x208c68a8cc502da 0x1a418881c1043e))) (q (q (w 0x12dc18a80f516de 0x205c0e181c5102a 0xeb468f81bf00be 0xe00187e480bf) (w 0x1e1a0dfc3e70b65 0xf9c22941c187ce 0x71623b8cd88387 0x2b721d6cc7d0005)) (q (w 0x17fc55544538e1a 0x6862ff81a0896f 0x267a2d9c5ff1705 0x6bc3e447878da6) (w 0x1f2631b888c8f83 0x32ca3eec353194d 0x184450247e5869a 0x194e2a486528ff3)))))) (q (q (q (q (q (w 0x297a0c2c44d0309 0x186459548158686 0x20663878a5e902f 0x323240fc6d9141d) (w 0x6a454248218d8a 0x20a63078b389047 0x2f4a415c6d71111 0x6c451148898576)) (q (w 0x264006809a911b 0xbc412682f28133 0xbc618187dc8137 0x3142179c54916e5) (w 0x11643b847dd8772 0x17862a485e08ee3 0x258623684710325 0x267e2d881cf0b85))) (q (q (w 0x25024e7c6211869 0x17fc4cf49418102 0x28160ea8314933f 0x283e0fe806f0441) (w 0x13e2511c70d191d 0x104452fc4d70266 0x145c2d34a858db2 0x2aae20885dc954b)) (q (w 0x22dc5ab4adb8b62 0x15cc2898d2095bb 0x2c5635a84e89603 0xc52595c04703fd) (w 0x4cc27b4b398d6e 0x224104823c96af 0x4c006812c96df 0xfd432585be96e7)))) (q (q (q (w 0x1364288464b8d6a 0x15244c784e69707 0x1c5c39a8116931f 0xd4c63b4c3580be) (w 0x31f612e81da98a3 0x22e2646c5631845 0x2a3a647c61b0c2a 0x4fc3f34ca38c92)) (q (w 0x32ce4a58a4a994f 0x286a662cacd100d 0x169a50dc5f90c82 0xfe457b4cd99a1e) (w 0x1bbc32784e909de 0x15cc2884d0580be 0x12fc2a885a89a1b 0xa0c14786969a1f))) (q (q (w 0xd241058a629a2b 0xd7617f835c9a3b 0x143a68fc3850de9 0x143a690c06300ce) (w 0x13da691c05700b6 0x10c2692c1370ace 0xbdc4684d278c2a 0x130425e801091a3)) (q (w 0x34ae09b81569a53 0x34b62c284590b05 0x251243cc05f10f1 0x17c38b494580be) (w 0x2e02f800a8e2f 0x2bda38dc05f0e35 0x17c3924af780be 0x1c7602f871c8e4b))))) (q (q (q (q (w 0x1d72391c05f0e45 0x17c3af475d80be 0x1d6602f87588ebf 0x1d52390c05f0e41) (w 0x17c125475580be 0x2b4602f8ad08497 0x2e8a47fc05f11fd 0x17c5ad4ba380be)) (q (w 0x2cc602f8b3096b7 0x2e3a57ec05f15f9 0x17c62b4b8f80be 0x21d602f887498af) (w 0x23fa02fc05f13e9 0xfd42df49f58942 0x1c8c3ae43f591fe 0x37406f81a29a5f))) (q (q (w 0x34c620a85e28347 0xcf2699c2b911fd 0x18942f94d358baa 0x65269bc5b50416) (w 0xec01b819582fe 0x9ac3504d39801e 0x1c8c3a44d3b84ee 0x1d3c0ff4d3d83b2)) (q (w 0x12c434b4d3f8eb2 0x4400a87e69a83 0x10fa6a1c8af002e 0x6b41ec4d458e4a) (w 0x136c0a4850a9a8f 0x19242e987ee9a93 0x352e36686c30c8e 0xce11f80330471)))) (q (q (q (w 0x201255ccab90fed 0x65a6a6c10d020a 0xa6a6a7c27d04f6 0x348c0b64d51868e) (w 0xd2c19d4d53828a 0x143a6aac6cf028e 0x34f26abc78f084e 0x34f61888313004e)) (q (w 0x22c58480a301a1 0x9ec13883d89ab3 0x35760f685ce9ab7 0x1044209805f0385) (w 0x357e09b81528387 0x1d646b0c1350e39 0x35961a289949ac7 0x359e10684230be9))) (q (q (w 0x1e2a6b4c0dd1869 0x255a6b5c5610aba 0x255e19f88870406 0x35b62a6811313c1) (w 0x35be0938347152d 0x221c2f6865f1ab9 0x1c2a6b8c403067a 0xfcc6a24d739246)) (q (w 0x35de10585f89aeb 0x111c2e5803f0b99 0x13a201fc6430c7e 0x173c45b4d798a82) (w 0x35f632485c49af7 0x17c26bfc6230be5 0x19046c0c5f300ce 0x15cc5e04d838c86)))))))) (q (q (q (q (q (q (q (w 0x1b4407587789b0b 0x190c3228af3064a 0x362653788109b0f 0x22626c5c1470679) (w 0x362607a81251b12 0x36360b980e902e9 0x363e09f81430ef1 0x5526c8c5430b0d)) (q (w 0x19143824d93821a 0xecc3878d958c82 0x156c25885809b2f 0x1c446a185410e16) (w 0x113422386410c8a 0xecc44c88c308a2 0xecc6ca4d999b2e 0x23fa6cccd991b2b))) (q (q (w 0x314c19d4d9b8ca2 0x314c19c4d9d8672 0x1012629c2ff165e 0x150444c4d9f807a) (w 0x88a6d1c5871b43 0x10244e64da580f6 0x2ba24e6c5f90682 0x172a574c6410c86)) (q (w 0x226247cc5cd11f2 0x48c0b54da7899e 0x1de46c7890a9b53 0x47c09387789217) (w 0x36b61fb88b69b57 0x5ca51fc063147d 0x1c3434e4daf828e 0x1a7631f8641098a)))) (q (q (q (w 0x95412882eb05da 0xfdc6bd4db19b32 0x71c6bdc63f07e2 0x36d6488870a9b67) (w 0x1904322842509fe 0x366443582a7089a 0x36e66d384f29b6f 0x17c26dbcd831b6d)) (q (w 0x36e26ddc6430c82 0x36f620486d70ac6 0x5b4091811d07d5 0x28044084dbf834e) (w 0x2043fa81471b7e 0x2294310822300d2 0x17cc6c181f71b7a 0x36c44578dbb1b6e))) (q (q (w 0x21ac15386430c82 0x366412882eb1082 0x24443824d8384aa 0xa9c6d8c6410c8a) (w 0x9441768d830d36 0x360e6cc886b04aa 0x36d26dbc0811a55 0x19041538db58c8a)) (q (w 0x26da6ddcd9910d6 0x23d42e64dbd8812 0x18fc12b8255116e 0x19144d34dbf8c86) (w 0x24c428549a78c82 0x36d63208db49b83 0x2ba411a8911067d 0x21ac1538c110416))))) (q (q (q (q (w 0x36ee6dd8d831b32 0x35de32186411aed 0x190c12b82511435 0x370c11685f09b87) (w 0x36ec6c186430c82 0x36ee15389709b07 0x1c2a6e1cd9910d6 0x371632086450ae6)) (q (w 0x21ac6e3c2a7078d 0x15ec3854dc99b32 0x78c3bc4dcb874a 0x10fc09d87249b9b) (w 0x374617f83389b9f 0x36fe45b86d31b7d 0x1b0c1a289110671 0x215c6cc886b054e))) (q (q (w 0xbfc4fe833c9ba7 0x9c0eb49fd868a 0x215c6e989fc9bab 0x9a42e049fd9b86) (w 0x373411e4dd384ca 0x5241a282ff1202 0x215c1a282ff067a 0x1fd26e6c9fd1b86)) (q (w 0xcf4097814702ae 0x3734034823305fe 0x8ce6e1885713fa 0x27f61bb837f0ebd) (w 0x25126e6c6c30671 0x23fa6ebc2f705f2 0xa9c4884dd9870a 0x37766cc886b1bb7)))) (q (q (q (w 0x114422681470af5 0x30f62088c3c9bbf 0x156c6f0cb9d1131 0x19043228ddd0e16) (w 0xbac176869d115e 0x9541288d990466 0x19146ee87048467 0x377c38542eb8c82)) (q (w 0x15f43208645067e 0xbb411a8dc9074a 0xbac34d825104aa 0x226234ecd990466) (w 0x4bc42b8153021a 0xe9419c833f05fe 0x95417682351b92 0x8cc175869b04a2))) (q (q (w 0x8d634e87f51b32 0x1bc2175c7450eb1 0xd8a34ec6dd0a72 0x18fc36985d3007a) (w 0x1b4c2e984050c86 0x3726321863f088e 0x18ac6e4897110ad 0x94434d82ed045e)) (q (w 0x366443582a704aa 0x1c12117c2331b06 0x36dc4524233874a 0xd1c1904dc99b0a) (w 0xe1c42b8811024a 0xa9c1e083750706 0x8ca6eecd9910d6 0x36e2119c6410c8a)))))) (q (q (q (q (q (w 0x190432287030ab6 0x361445284110db2 0x22bc1178d83117a 0x51c19f422f846a) (w 0x36e60408224846b 0x377e337875f0f69 0x22926f1c067084d 0x379e2898de58822)) (q (w 0x1c346eec2331bb9 0x182c10f82ed038e 0xa9c12a8251042e 0x22f411781f71b32) (w 0xe946e24de99b06 0x36fc6e188569bd7 0x8bc6f48841045a 0x104468088a49b7f))) (q (q (w 0x7dc6df84b70812 0x36fe6c188bd045e 0x37126f4c147150d 0x36fc15385171222) (w 0x37b64578d9910d6 0x22946e28337150d 0x113425b8de30822 0x360c45e822f03ee)) (q (w 0x2c126f6cded115e 0x4341c183191b66 0x226401f86d310ae 0x21ac4578dbf0fea) (w 0x36ce6f688b71b32 0x37226f6c3831609 0x8b442082ed0e1a 0x22bc6df87f51b66)))) (q (q (q (w 0x8bc6cc825504a2 0x71c6ee87f49b67 0x88c10f869b0102 0x944116884105da) (w 0x8bc0fb82a704aa 0x360c45e86091b32 0x35ec0e38310845b 0xe0c37a89ff0d66)) (q (w 0xfc36988570a82 0x21ac6d98899045a 0x19a447f422d9b32 0x3d42a08c6c8d37) (w 0x8b445b88990642 0x8ac6e188571b66 0xa9c041822f044e 0x377a041cd9910d6))) (q (q (w 0xf241e3829106b6 0xbb410f86870396 0x95412880831082 0x2a6c24382a70c6a) (w 0x21ac2ff84b70daa 0x22f411688b71b32 0x20e11781f71b06 0x31ba113c5411345)) (q (w 0x31ba116c649039e 0x1d42117c1c70c92 0x35ee4b68c6f8e46 0x109a6c1c10d1609) (w 0x379421b4db380c2 0x1f5c264807d1b0a 0x131424f844d088e 0x36fe2a08c468993))))) (q (q (q (q (w 0x16fa629c34318a5 0xc42603c5c3180e 0x365c4354dc385ee 0xa45c74d979186) (w 0x127c6d14b8f882a 0x18fc32086a11b93 0x22626eec8c30106 0x377e3fa8d97044e)) (q (w 0x302463a8c5d0b85 0x18d42a083f7163a 0x2dc444c8bed110a 0x85c31488b70b62) (w 0x317636a86091186 0x10e42a08547171d 0x182444285871712 0x1ea45be4b8f8102))) (q (q (w 0xaa447f875f0dba 0x156c38583a5078e 0x36842c18c7516ea 0x221431a86410c8a) (w 0x5645c784ab0942 0x18bc04085b702ae 0x37746ef8c5d1082 0x2df66cb87f50bae)) (q (w 0x20c31f8dc917f5 0x127c2048b88971f 0x18fc32086a10be2 0x2fee31080830c86) (w 0xc4415a82f71ac5 0x276c0e783c90506 0x221431a838313b2 0x2040ac815701ba)))) (q (q (q (w 0x3174016885698bb 0x21045fd8623116e 0x230c5be88bd171e 0x2c125bec7f51b2e) (w 0x75a5c7c10d07ee 0x14e45d64bfb8e92 0x1e8a6b1c3f718bb 0x1c8c5d14da18e42)) (q (w 0x37765d18a0c9b93 0x22ba3c8c7910971 0x2df64618b7d0e1a 0x170a6d1cda3115d) (w 0x36c26efc1d107fe 0x1a8c26287d7057e 0x36c6041863f0c82 0x14dc2a284850f15))) (q (q (w 0x36c445785870b0a 0x13c06e80290e3a 0x20421c815702b2 0x17ec44286351712) (w 0x1904351849f0d3e 0x13226d8c0830c7e 0x210431388bd0bf6 0x20c34f86a31b62)) (q (w 0x368c461863f0c82 0x19045be86a3093e 0x365c46180830c7e 0x20421c44c98fea) (w 0x365e16083c096fb 0x4dc4654da3874a 0xe941e3886a9b63 0x36146e287111bcb))))))) (q (q (q (q (q (q (w 0x37be3fa8db1114a 0x22945168de51b89 0x37963228def0dae 0x21ac6cac7111b29) (w 0x37946f8c2c11bdf 0x36d26f2c4c91082 0x37c46f28def0ab6 0x22bc44c84c91082)) (q (w 0x269e2ad89a69b6b 0x379636e851d0de1 0x1c926dacde11b69 0x36d2099c1330272) (w 0x2d044354df1934e 0x36d42ad8df1078e 0x36d26f8c6410c8a 0x37c4160886b169a))) (q (q (w 0x132432086451082 0x36d61a288c6969b 0x12426b801d15f9 0x13dc0a98383070e) (w 0x34ac09b83c909ea 0x1fd436b8db1110a 0x135c00e871c9b63 0x13d427b81530092)) (q (w 0x34ac5ca81370eb2 0x1fd436b88850c6a 0x36c426482b10576 0x21ac6ca88ae9b63) (w 0x37ac4574db19b62 0x109a6f5cdb1114a 0x1b040a48d0d125e 0x23244808d870ef2)))) (q (q (q (w 0x215c408834505fe 0xf0c1ba8383070e 0x11343228a2d10d6 0x36c445288af169a) (w 0xfdc4144db19bd6 0x1b4c2e948298b62 0xf0247ac8b711ea 0x37c61c28deb8576)) (q (w 0x1144226857b1781 0x36c66f08db09be7 0xddc6fac2b111fd 0x35dc45e4df786fe) (w 0x19241f888f49aef 0x95428e8de5175a 0x2d34321863f04ae 0x37d247ac4c91b62))) (q (q (w 0x15a45ca83c71be2 0x1904322870b074a 0x36c42ad88850c6a 0xd8c45b82f311ea) (w 0x132442b8b4d01ea 0xe640d88a729bf3 0x20c1a28df910d6 0x41c4088857169a)) (q (w 0x22944578d5f0fea 0x1d5a3fac8990fea 0x36c42ad86410c8a 0x1d5e4578def0fea) (w 0x11fc24486490d25 0x1e6c369856b116e 0xdd4158875f1b0e 0xf1c6f88b9511ea))))) (q (q (q (q (w 0xbfc48088990786 0x36c45a68635068a 0x37141d284f10992 0x1d5c6c2871110d6) (w 0x345c435479b915e 0x36146e28711074a 0x22bc3ab879b10ae 0x1c2c1d987148eaf)) (q (w 0x1a1c32086450e06 0x1d5c2be8db10ab6 0x19145a047578992 0x186c3ab479b8c82) (w 0xd8c45b44c98992 0x7dc10484b71b56 0x133c4c747578992 0x23d66c484c88feb))) (q (q (w 0x1de24c7c65511fd 0x13240b98a531a46 0x20446b6889894e7 0x28fc3bc84c9023a) (w 0x132419f8a5302de 0x10246f38d76947f 0x13145154b418992 0xafc46187d70e1a)) (q (w 0x16411182150582 0x20c31f825500d2 0x2f02515c84103ee 0x22f22c7c5a10b1e) (w 0x28ac5a0892f0eae 0x13241a3833d02d6 0xcdc50d475785fe 0x29c45fb8425117a)))) (q (q (q (w 0x163c3ab812f0286 0x1904322825111ea 0x13c4321844d04ae 0x163e2648899099e) (w 0x20a445b86d3007d 0x230c44c88bd0c62 0x163e2c7886a807f 0x13240b88a2b0679)) (q (w 0x17e4386803e8eaf 0x156c20483370e06 0x191453b882b17ee 0x4bc6d386430c82) (w 0x21ac47a83470eae 0xe8201fc4c905fe 0xfc44c43a18356 0x7dc55688bc807f))) (q (q (w 0xc823abc33d125e 0x23c0f181750742 0xd8c45b87571b1e 0x9441a382ff007e) (w 0x163c47a84c904ae 0xfe4578d95115e 0x16344618da30e15 0x95e32086450e1a)) (q (w 0x162c16086a31185 0x95c1198bc10782 0x95e041863f0c82 0x2d044158b6109e5) (w 0x133c36b82571082 0x215c43583831132 0x22bc6ca88af007e 0x1c3426286a284af)))))) (q (q (q (q (q (w 0xb0415f88c30fae 0xe86041863f0c82 0x1f5a2c5c3830792 0xb146c7805d005e) (w 0x164c2c888c3147e 0xe94119870b0e1a 0x21041a683c30792 0x190432283830b16)) (q (w 0x21ac264808304aa 0x22bc01f825710ae 0x27ea01fc8af1b2a 0x29cc6d586c10356) (w 0x51c6a48a350a16 0x144c6f4834705fe 0x1c446e285730992 0xe841e0405d9b0a))) (q (q (w 0x2b543eb42338706 0x35241a68a73036a 0x8cc4208573028e 0x1324289805d10ae) (w 0x1c44435870d1186 0x22946c28dc5074a 0x188401fc8af007e 0x8ce304803e80bb)) (q (w 0x22f402e8ae91081 0xfe01f85fb0466 0x372a02ec6af0bbd 0x114422686410c8a) (w 0x8ce01f857d09e2 0xaa45ca853711fd 0xf1c2c18d2d056a 0x369c2798c4508fa)))) (q (q (q (w 0x158c36b88850c6a 0x8cc4358841007e 0x2bac46288bc8467 0x158c3218da70e2a) (w 0xfc2be84f11be6 0x15ec3cd42338466 0x15f4228844d0466 0x23fa119c03f09e2)) (q (w 0xa442ef42558a7e 0x7f469842578516 0x11366f0803e8743 0x10e2228c5070bf1) (w 0x1de425982f11b5a 0x23c04880890fae 0xbc601f84c900d2 0x73c1fb8b3912bd))) (q (q (w 0x8dc17a895c8b17 0x20c1a682091202 0x4743bc84c90112 0x163e26480f50246) (w 0x18d65f384a911fd 0x2d7a321c28311fd 0x58c55b46458da6 0x4946d580b51a42)) (q (w 0x20c2238251024e 0x11342ad8233114a 0x58e264834705fe 0x22dc2a083f715fd) (w 0x1f5c0b183250da6 0xf0c1e38375057e 0xd1c463833d074a 0xfc42084c905fe))))) (q (q (q (q (w 0x1d5e1fb88ec82c7 0x58e435816310ad 0x58c68b89a70899 0x1ae44ad416390d6) (w 0x156c3cd4779993a 0x58e44c844d02c6 0x1f5c226c4b31679 0xbc40b5879b834e)) (q (w 0x58c2648353024a 0x12cc68d42f1807e 0x24405987d7032e 0x111c128816b011e) (w 0x1322128c03f0992 0x242a223c03f0f36 0xdd41e183a50fca 0x111c0b58251011e))) (q (q (w 0x2294264834d0b1e 0xbc442b81630466 0x28a445b425190d6 0x12c446186a10c52) (w 0x19041a98587093e 0x58c26480830c7e 0xfc12888110a86 0x20c3bc88568107)) (q (w 0xfc43582511022 0x13240a388991b32 0x210201fc233114a 0x22f2041c03f0c42) (w 0xfc2fd8ae90c12 0x45438e403f8106 0x122423f86968107 0x8ce0278d6882c7)))) (q (q (q (w 0x133c36b8a7709e6 0x12469542518006 0x111e015822485e3 0x4cc392841b09f1) (w 0x9243ad86ba8993 0x34aa2c7c63b0c7a 0x14e45d0463f80de 0x1d6e6b1843e8c83)) (q (w 0x1ffa3bcc6550de5 0xa0c100479b9562 0x2c9a3ebc221044a 0x298a408c54f0aa2) (w 0xfdc275484180c6 0x882435c4cf10af 0x158c41c488580a2 0x1e8c36f8c249133))) (q (q (w 0x229629c876b11fe 0x802457c6df0de5 0x31f40ed82230486 0x1a4c46042438fae) (w 0xf0c1af819e916f 0xaa45d180bb074e 0x1d343a48242917b 0x29aa461c71b0e46)) (q (w 0xe641a181b10766 0x88a476c80b1152 0x2d7a47ac22118fa 0x10ac0aa490b8732) (w 0x4dc26784eb09f2 0x10ac695495b8dae 0x133c36b813709f2 0x10fc178872492bb)))))))))) (q (w 0x13e4242883f1062 0x139c2a4851d0dae 0x256c07d810b12ba 0x133c36b81371196) (w 0x2f19b6e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(4,1777731),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(22,1026920227352682521),(23,7674638256168252850309),(25,8560118009301034123397),(31,235),(46,4538430527368699109414),(47,15089819494550180372486),(65,119989023840511190087385094),(67,7084310912915574169664),(74,810740302977540228),(76,92369178460297),(77,1080969475564830864),(79,9887945740058838016004),(86,544759511306622050728527675525),(92,6510329935),(97,4353900032388126400519),(99,26941189210134),(115,104465551245351),(129,15944596389893),(153,15089828501747556081668),(176,89162411699641512257749008),(177,508963938873499696),(194,1085495068847775951),(197,436882151150092300),(202,544759510679549845812714553484),(206,548905),(208,60480052568102),(209,51681207427091),(223,222108194734179),(224,218259904036963),(225,247617931981227830882779701269),(226,16108069005),(235,10773132750418941878276),(236,10773348923201055662084),(237,10773348927599370608644),(249,4624934140076169162931527503552660),(255,1324083581899038726),(256,1324114368627269638),(268,1648379043718479911),(275,436895897461628953),(276,9003029036946714640556),(278,508963389520125993),(279,90717293437029),(281,175807434773135138068101242884),(282,968378385838686361),(289,48855051566222284086320996748709904388),(293,1806001728584532012),(296,232759024658408804971605827588),(298,18777495616067495370434125211292254252),(299,4353900032388126728239),(303,6174416941),(333,101167217893526),(373,1319612968828518444),(376,92364815900697),(377,57181383336013),(382,1819486138784964626),(400,846777897163456660),(405,828761848849604741),(430,1098981675319500948),(433,125906229469332),(439,65289927187891973176606855),(446,6174498845),(463,864795044384964763),(464,4353900032388126547975),(465,103915929854108),(470,5704802357),(471,128655814025388),(495,80273342496835),(500,108311694327940),(501,109411205955716),(502,116008275722372),(503,124804368744580),(506,147019596890410258641206522568857549652012),(512,11953940565911115702276),(514,13691822212),(515,15302434948),(526,12027736550504854511622),(530,117661570228358),(531,126457663250566),(537,119860593524820),(543,15053020595190753755202),(545,112709740839044),(547,3837233542096905895941),(548,113809252466820),(550,6510256145),(551,120406322233476),(552,71939609680768615469858967),(553,1085491220020134095),(577,3837107435808439205893),(589,579423947584214792691799818388),(599,123314603042287727034376258),(603,56631627399206),(612,8295797712875854511016283685928964),(622,119861130453138),(634,51682885550102),(637,53332152991769),(655,52232909922324),(666,6510305365),(671,62128917225549),(682,15034196124),(684,6510329873),(709,454910295165706260),(711,14757926742553046450194),(729,56631627014151),(743,1062977070777794724),(746,1071984270166614182),(752,5704917069),(771,531486885349703759),(790,828760198037905456),(794,17614238560735380151424584671998345233),(799,47831507476487),(800,6107603004),(801,2150158270771006118241827769647143),(802,1031430430157873300),(805,508963939276185677),(809,6778691661),(811,13429734148748914294828),(816,131957301805228),(817,130307430383788),(823,1648379043718479918),(824,1648378493358686254),(834,1080995317645164718),(845,18777597050402363529304283675741339692),(846,7248502869),(883,9003029041897000100018),(907,1751936540138848260),(908,53332622876701),(909,1769950938648330244),(910,1787965337157812228),(911,9445602263833815408807),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(915,1099002568590901426),(916,815235655193903188),(918,3186959),(920,3318031),(921,3350799),(923,3252501),(925,3318037),(926,3350805),(927,3350811),(929,3219749),(930,3252517),(931,3285285),(933,3350821),(935,3252519),(937,3350823),(938,1769972931565568044),(939,468429892288667684),(940,1783483730447679532),(941,123314344765346099088687170),(942,1819512527466643500),(943,1842030525603495980),(946,1085495069048881318),(948,3350833),(949,14352044320389790793794),(950,14499618272979467206722),(951,14942340130748496445506),(952,57181383303245),(954,3350845),(956,67076987781165),(958,3252549),(961,3252551),(963,1031425481885720733),(964,8634116662475946819734),(965,14610298737421724516418),(966,3187055),(967,8523395679932774531204),(968,2271892347914856037619194541916176),(970,15906414724),(972,80273342496875),(973,815237304527880220),(974,756685010740740136),(975,1026900988382969956),(976,80273342496852),(981,864771401797632064),(984,1080944183911415920),(987,963850593599782998),(988,1035908187637710950),(989,684627416702812184),(992,8301958157414907936913),(996,15053034108739421585474),(997,657604719426961424),(1003,88859885123832280323784710),(1006,1153048511153373359),(1010,761196308224704647),(1011,1008886589873487968),(1018,67076048461901),(1020,62129185497105),(1025,62126970707985),(1032,8302030241949530955840),(1034,9445818461905300660384),(1035,454910296977645593),(1036,8892384591956030169248),(1037,1031430430090764457),(1038,810728206269186100),(1039,4058752127208035762198),(1040,75868950649410937341124720),(1041,1053966020816117913),(1042,968389378672681031),(1043,127008962322503),(1044,62129320009813),(1045,47834460635158),(1049,3984965149811403989012),(1056,869295895098876039),(1060,864775251229179968),(1067,55531042127892),(1070,73752924623199417563578428),(1077,55531176370196),(1080,3837377668281373466665),(1082,2150098844208105591415719610859524),(1084,2150098844208105591415721020260358),(1086,1053948428160475305),(1088,77380144857964065217847501),(1090,3837242545447534395399),(1091,1053943479821238422),(1092,7583834157),(1094,8634089642527449915542),(1100,1008898681883779112),(1106,152464114679995824671933623895065482346540),(1111,7248248891),(1115,8854932610720404930640),(1118,67131490300198102312937254354973491206),(1121,17282032998591435869878471911140278276),(1122,56631157776466),(1123,104465954152598),(1124,6936804533563372576901),(1126,6383316631413488566420),(1127,59379802611780),(1128,382838957635182617),(1129,9002880402216092672153),(1130,972895731106570438),(1131,56631157776406),(1132,46732801155094),(1133,7564052382712138514580),(1134,140753462083795),(1135,66498963579883003948712076),(1136,51682885394454),(1137,50583374045204),(1138,270245118056046617),(1139,833265447134036008),(1140,4353927054535982620742),(1141,8302034753247350628512),(1142,8412584591852152029212),(1143,101715093749800),(1144,101709120864280),(1145,1044962122311188649),(1146,722988418703555085364703068164),(1147,1026943867390058592),(1148,604186074354943536044875022504),(1149,77380144655277889508679840),(1150,833250047998459944),(1151,262470492037476332793191841836),(1152,968375086901174407),(1153,77380144655278989490192553),(1154,6936804533563641110676),(1155,101167016362047),(1156,855785095612776583),(1157,1098984424098472084),(1158,1153027620096901280),(1159,468429891147554852),(1160,12818325552),(1161,689132662241525788),(1162,101715093651496),(1163,833251703238492188),(1164,1053947328648847525),(1165,101715094102056),(1166,47834460618772),(1167,1080989265095893016),(1168,1071984270166769833),(1169,15705039020),(1170,6641553030194527731764),(1171,725163659089313856),(1172,7895931627206777421888),(1173,72846340790327503502999688),(1174,725165861937872960),(1175,1040432680939102358),(1176,116010826121366),(1177,46733808001044),(1178,9445818439364708212896),(1179,9224412491528900444350),(1180,62126769537041),(1181,65288783381671362859958405),(1182,648564530192195625),(1183,45633759518740),(1184,83572547723273),(1185,75566645376010738036424871),(1186,2150190453584585897409895756611588),(1187,604187283354563639420124758212),(1188,72544293978515964895240328),(1189,554002134774620196),(1190,9002839869819446263869),(1191,3984965149813551693844),(1192,3984965149814021595204),(1193,1126034062429536443),(1194,3837377660034230853670),(1195,8633932011591884415126),(1196,54431530385428),(1200,7564052382712339865754),(1201,1026926273861558336),(1202,7584096348),(1203,633898146676441616215547707565),(1204,9445818464106941382829),(1205,62126769553449),(1206,727944410248868925175312482310),(1207,16845750444),(1208,4362510384),(1209,67077793128493),(1210,8117414155484147056661),(1211,10133643272),(1212,55531511914578),(1213,810733700538114069),(1214,14026547292),(1215,15905800284),(1216,414377898519330836),(1217,454902049835130905),(1218,22541666271249),(1219,1026919676791791668),(1220,50581897388052),(1221,8892402627794478932049),(1222,10133643284),(1223,2211045120615058287353740191547438),(1224,855785096216780935),(1225,81919790981188),(1226,1098981675520925860),(1227,810727104274112564),(1228,8634116660276118233255),(1229,508960088904769544),(1230,508960088904769561),(1231,463926291520200745),(1232,127008962560169),(1233,414377899324776473),(1234,58035080926024056462180377),(1236,59379802611732),(1237,554002134774620228),(1238,1053948428361834670),(1239,1053946228801650845),(1240,7084401004151520624668),(1241,6174695484),(1242,50583239688252),(1243,508962288934977606),(1244,73753035317191154129543332),(1245,382843355278901268),(1246,756695457309204614),(1247,9002839869819446468756),(1248,382835108740366361),(1249,71333560125763489279221905),(1250,66497856775238581375606917),(1251,92368640614409),(1252,108307600261140),(1253,436895898602676292),(1254,589329282504707858800415850583),(1255,15436415081),(1256,14966071388),(1257,108308070047826),(1258,9999425558),(1259,1130533811484336284),(1260,29138735923205),(1261,454892702174330888),(1262,62870636653085369849487502),(1263,6174507059),(1264,50581561843732),(1265,1040437078246555688),(1266,62870046267194771252543621),(1267,46732801359901),(1268,81919790981202),(1269,8412580039323250475072),(1270,67077793423452),(1271,67077793030189),(1272,106115221471382),(1273,15973728443),(1274,2150175605558518084890695901233196),(1275,35738154770449),(1276,864776894657568821),(1277,604172774658092074357392375956),(1278,15089914069593136472110),(1279,53332018757692),(1280,4362469405),(1281,67075913981981),(1282,454892702778163205),(1283,9445818464106941358256),(1284,13825794191),(1285,508933148923707417),(1286,468400752277372953),(1287,3837386660635610390535),(1288,633896029395861154103377002641),(1289,77379886400860857776210065),(1290,46734747344916),(1291,1044962122512515238),(1292,66497856833787026402869393),(1293,8523413684433733386406),(1294,5192891141994123632034088530215056),(1295,604172774658092074356989665413),(1296,8302007728900404797638),(1297,8892344075504718184593),(1298,1013430327178879174),(1299,118761685827731),(1302,137454054727873),(1303,1053948428361777309),(1304,810727105347854388),(1305,8412580035474758303764),(1306,109413756452999),(1307,828761847171096613),(1308,4353900032387120152614),(1309,1071984270167023791),(1310,569517707998579925212902785177),(1312,604180027954741832651149353093),(1313,77379886400858658216083613),(1314,77380144839928223211192477),(1315,77380144799408473029337248),(1316,69520245219349387025907865),(1317,67077793423420),(1318,77380476876838841680855218),(1319,3984965149813282996233),(1320,101167015452695),(1321,7969822190145161576581),(1322,6936804533563037032601),(1323,508963937061052424),(1324,1035926876180766772),(1325,9445602261634389500064),(1326,104465954127895),(1327,531472589483352083),(1328,1040435979876712623),(1329,106115221569702),(1330,846777897163235461),(1331,9224412490427845296295),(1332,846777897162416149),(1334,8301904132363334844576),(1335,47834460299284),(1336,56630687973398),(1338,1044962122310688903),(1339,51682885672982),(1340,1071983720276738214),(1341,72544330876519807509135526),(1342,73753035317191151377784965),(1343,1022420481855627428),(1344,1022418282630906004),(1345,1153058956312453295),(1346,56630687506451),(1347,1013428677844189334),(1348,73752924623199418436657316),(1349,468418346275381265),(1350,9261364533069014925476),(1351,62129655119889),(1352,131956697014313),(1353,1040432680938946695),(1354,8855139778500810653716),(1355,8449437547608159715461),(1356,131403989008559),(1357,4353927054535982620710),(1358,1013428677844287638),(1359,137453853196399),(1360,1080943079768596521),(1361,9003029036947452944562),(1362,77379554490089514397335704),(1363,1053943480022565014),(1364,72846082459336082153635976),(1365,4353927054535982596183),(1366,56631627538470),(1367,8855121781692070961176),(1368,12953493654),(1369,1085496168560468145),(1370,1080943081043664937),(1372,1080947483116970008),(1373,138004749754540),(1374,46734747541533),(1375,140753461821619),(1376,1071984270167023814),(1377,73753035317191152250495140),(1378,1080969466973855761),(1379,8855301925678172479529),(1380,1153054010657718444),(1381,1035913683047817277),(1382,6510329885),(1383,9445818463007362384041),(1384,119990241451739539201769476),(1385,14942340133497879494722),(1386,62126769553425),(1387,1080989266974941236),(1388,98966516015165),(1389,4353927054535982620759),(1390,1026940575633997924),(1391,125356406022196),(1392,8892384612846750998664),(1393,1085494515803168934),(1394,756688860172288040),(1395,810732055700734004),(1397,132506655146153),(1398,132506655170729),(1399,454896551270432809),(1400,9445602261634255282336),(1401,9002857885867424759941),(1402,486445941139406884),(1403,262468981064678267941168398340),(1404,55531041693721),(1405,46731190542344),(1406,207993875794555023565875363844),(1407,465521072037195040879723323460),(1408,9445818456958974501009),(1409,6509797393),(1410,382843355748802580),(1411,752191854459879465),(1412,1053948428160475281),(1413,6678428501746964791380),(1414,6510313563),(1415,140754266480735),(1416,62126769537065),(1417,62129588469808),(1418,54432000286740),(1419,124804368728071),(1420,876636),(1421,1013428677843796115),(1422,53332421550148),(1423,727940178934465571109608914950),(1424,5704458259),(1425,1098984424568430756),(1426,62128917282895),(1427,981897982156210240),(1428,6174507067),(1429,1324083581899038729),(1430,1067415241476603984),(1431,106115624247446),(1432,1787975785739788313),(1433,12953493527),(1434,123314603042287727168626754),(1435,2751668246),(1437,125351909720131),(1438,6510256208),(1439,876604),(1441,869298094524989600),(1442,4169432590551452655652),(1443,6510215247),(1444,1004367593928802326),(1445,123314603042287727034359874),(1447,6174711875),(1448,4353900032388327940143),(1449,9999425544),(1450,1098981675319459988),(1451,4353854987594685947923),(1452,2271899778577775274351287710793772),(1453,277330607695589446404865884176),(1454,3984965149810598518789),(1455,1098984424568430740),(1456,52231164887063),(1457,4362469423),(1458,46731995848709),(1459,486445941273698340),(1460,58830852235300),(1461,53332153114644),(1462,4501537035372787810354),(1463,8560118005452407775367),(1464,4353900032388127006799),(1465,98966516703367),(1466,6174548027),(1467,1153027620096901296),(1468,9445818460808339390640),(1469,486445941273698372),(1470,468418346275381273),(1471,1153054011261960382),(1472,4353900032388327727111),(1473,999919528229519510),(1474,8892199942722308931744),(1475,12684107838),(1476,468418346409599001),(1477,35667333523754324494532645),(1478,486445941139210300),(1479,454910295635566617),(1480,108312969494662),(1481,3837377682025805750308),(1482,532539),(1483,2751668244),(1484,9445818460806795624557),(1485,58830852235332),(1486,6510329941),(1487,14966071381),(1488,6174761020),(1489,14905446628855839596585),(1490,1085495069049110703),(1491,132506050896053),(1492,981902380337037398),(1493,130857119236286),(1494,50583642480708),(1495,1085496167956488364),(1496,468429891281420293),(1497,999917878961684551),(1498,62870636594536924620898437),(1499,3837138965954975301639),(1500,896271855747670041),(1501,508963939276161072),(1502,1126021966526472382),(1503,1085496166010273969),(1505,79171347447889),(1506,9261364504478491115668),(1507,999917328870326343),(1508,999917328869679127),(1509,70126220933327874010955926),(1510,508963939276062780),(1511,4169432590551452655684),(1512,1080983771162443888),(1513,4362469421),(1514,9445858997602965242062),(1515,999917878962077831),(1516,981897982155882520),(1517,66498484090639526938181777),(1518,1153058959735111855),(1519,7895909072374262341653),(1520,15053002578593220976646),(1521,57181114851396),(1522,92365487054888),(1523,4362461201),(1524,46734747344921),(1525,35667149065325183559516207),(1526,57181383442509),(1527,753731),(1528,4353900032388126875727),(1529,1765472634030112814),(1530,127005942497455),(1532,16108011625),(1533,14905203422929881440260),(1534,35738154803217),(1535,855785096216961193),(1536,85767544643645),(1537,10469777501),(1538,120411020517574),(1539,722988418740655753939327975428),(1540,454914145603756037),(1541,67102393219790921095675942),(1542,67077457584181),(1543,131407076188294),(1544,14966907031),(1545,119859250946199),(1546,119861130453143),(1547,468429892288561160),(1548,69521536635570077949935753),(1549,4169432590549506334773),(1550,999917878962176153),(1551,53332153090070),(1552,131404995559591),(1553,7584096350),(1555,6510313559),(1556,62128917282833),(1557,9003065051450283573396),(1558,50780529785106249844572200),(1559,4353927054535982596175),(1560,51682885672985),(1561,6510313489),(1562,163423802254450952530827460612),(1563,7969822190145161560199),(1564,83019436843093),(1565,106115221569686),(1566,4353900032387858489382),(1567,73753367372096930460377261),(1568,131952670482472),(1569,6198813158030546354216),(1570,6510272592),(1571,828761844017234005),(1572,83722024154955344087973954),(1573,55616491367525793297211525),(1574,6678478045741919027240),(1575,1080995317645303982),(1576,554661821809682296806736838804),(1577,8486371573100229017768),(1578,414377900465627161),(1579,19608263106005427629073704767505768452),(1580,508963939410550852),(1581,10810269458237556883522),(1582,6107603012),(1583,9445786930110235295916),(1584,743153319124181084),(1585,508963937061117969),(1586,604185468453016533304650145969),(1587,1035925232349929606),(1588,8449437547608159789189),(1589,4169459613797343305745),(1590,55531511914516),(1591,1328598175166021636),(1592,6510305367),(1593,7584096333),(1594,6174548013),(1595,67707741933633084106915988),(1596,8560068465856640852101),(1597,1013431976379072665),(1599,46731190542358),(1600,65288783422205409042309253),(1601,6510256195),(1602,29139004497942),(1603,73752924623204367514050724),(1604,1153054010657718447),(1605,73752924623204365970473093),(1606,7584096343),(1607,16107995241),(1608,50581092057133),(1609,1153058959735447774),(1610,131957436235919),(1611,1153052361591742654),(1612,1153054010859184318),(1613,9445863475360981967008),(1615,38487470710792),(1616,418870503634346005),(1617,62129185357841),(1618,72846562344937562689806512),(1619,8264830478786988376160),(1620,8449478083853298245780),(1621,436900847076040773),(1622,70126220951341722831732870),(1623,8560329682881567031432),(1624,14647165178680061501444),(1625,4169450606599497809956),(1626,77380144857964063606808745),(1627,35738288988177),(1628,8818075149170713051206),(1629,999917878962176135),(1630,8191327264457945718919),(1631,77379554490089514531528857),(1632,1677901841),(1633,57128534157826009028919432),(1634,963856088674582614),(1635,544759511306622050728527675537),(1636,1130525566757953671),(1637,1031425481885646996),(1638,8449478080004202143892),(1639,22541666254865),(1640,382828510261223441),(1641,968373436022988947),(1642,9445746396616225120464),(1643,77380144857966262831538351),(1644,9445746396616225054880),(1645,9003056070092773687460),(1646,869295895099072681),(1647,140751515803838),(1648,131957301805245),(1649,999919528296767623),(1650,4169459613797343305769),(1651,1076422440597127248),(1652,35737685082148),(1653,72845344589573134576918664),(1654,972895731106496665),(1655,4362584093),(1656,1062977070777794597),(1657,128108541542441),(1658,9445818460806795878576),(1659,70126220951341720818466950),(1660,69521425955105635693084806),(1661,120411020517526),(1662,999919528296767638),(1663,47834460299289),(1664,123709488152729),(1665,104466155503782),(1666,2292182188180873488403230070308870),(1667,468429893161099300),(1668,101166211055763),(1669,41542715774407843827592131145100361879),(1670,1013428127752831126),(1671,77380144799411770892746909),(1672,436895897126084628),(1673,62126769479721),(1674,508963937866604583),(1675,4362584117),(1676,12818325557),(1678,127006546477225),(1679,67076383842349),(1682,531474789647925273),(1683,55530706485316),(1684,8634089656273022886021),(1685,5838675976),(1686,6510329933),(1687,262463237744553761983627837444),(1688,4353900032388126523399),(1689,17614096554156082120668583234478915601),(1690,8781695141205238923414),(1691,130857387729065),(1692,66498963705999737574629509),(1693,8892402627796626940069),(1694,2028404386586195586886435954900998),(1695,32038674249289998237229062),(1696,508967238012510256),(1697,1008926177124515936),(1698,262470492037476332790507159556),(1699,77378373754336014173970577),(1700,122060287959187),(1701,59243969834169126936748056),(1702,85765463941141),(1703,8744747577974843482260),(1704,99517547618454),(1705,67103352950413652806238343),(1706,968389931314954393),(1707,67103352950438941372235908),(1708,4746561748331088942179590742327429),(1709,9445800424966601416864),(1710,8707908163811694452869),(1711,5838675988),(1712,14647012045846229434372),(1713,6778740821),(1714,1098981675319500964),(1715,8560329705974398263431),(1716,163423802254450953630540414980),(1717,119687567288493311217205314),(1718,46733271146525),(1719,1031423832416788613),(1720,4746655844771207959215894227501189),(1721,1126030764431622316),(1722,2150158272886700103058918511525892),(1724,53332018872340),(1725,19608222563471558257265569583452962820),(1726,508963939276062756),(1727,8892402627248280846502),(1728,1071984270166999175),(1729,382843355748802585),(1733,968375086901149849),(1734,7969822190145161552008),(1736,53332018855965),(1737,382835107062530056),(1739,508942496182009897),(1741,2292182188181057955849465059819566),(1742,8486358059002610696360),(1743,13691822229),(1744,1643872141999194156),(1746,3837138962656239230993),(1748,55616491367525793297137797),(1751,7969961814928219381896),(1753,126457663250575),(1754,104465752727702),(1755,5838807065),(1756,468400752277356569),(1757,11878801461),(1758,896278455032389712),(1759,828761844017274965),(1760,8191327264456402321558),(1761,32989308690468),(1763,11878801470),(1764,2150098845719447346883892655210500),(1766,134702926594214),(1767,2150158273491163044391430826016772),(1768,104465954152614),(1769,468429893160902701),(1770,10773132750418941878293),(1771,2150190453584401461496005454520324),(1772,2150158270771006118245676865765422),(1773,12819243073),(1774,1000287592114022582987576885273),(1775,3837377684775725506565),(1777,126457663250599),(1778,7248535643),(1781,508942496182009901),(1782,382843356084346900),(1786,18777495598732707710884520403124232236),(1787,18777495598732707710884520403325591601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080943,get4 s2080943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf2465c6ef0631 0x17743eb42fd8e46 0x23fc3aa84890e9a 0x256e11082250506) (w 0x25761bf81d30631 0x1de24afc10d1abd 0xd1c5534779870a 0x2e8c1df49a7807e)) (q (w 0x28a61ce81f2877f 0x1e2c3a0874f0485 0x102c21584110ed6 0x14e41fc804f0006) (w 0x117436b84f314ee 0x28ae26784e909d6 0x30aa51fc3470679 0x1e6c3698125068e))) (q (q (w 0x29ae01f884510ca 0x14e447f83791149 0x2ade1bc88ae94e7 0x2ba61fc840b1a89) (w 0x28ae178886b1455 0x191259cc34b13e1 0x23b409286458732 0x2232476c3bb0f36)) (q (w 0x23b442787fd0696 0xb04589488d807e 0xdd41a3832491db 0x1bcc5a6c1251683) (w 0x1b4c31b8a6f101e 0x1b5c31d86bb05ea 0x215445a863d099e 0xbc44358a2b0fe6)))) (q (q (q (w 0x105c0fd88fe90d7 0x2f061a58c3a9457 0x17d2599cb3314ed 0x50c00c4bf78426) (w 0xfc1d7833a984b 0x14ec2a58d449857 0x74241453b8222 0x7401382248907)) (q (w 0x30ee17f8a3e8a97 0x1c044918d4f0d45 0x6bc511870d0682 0x1ef43fb82ff098a) (w 0x30ec01f87ed0fb6 0xa9c15f82c103ee 0x74013854b0442 0x4bc29980f504a2))) (q (q (w 0x102c29d4c7d94ee 0x31f4088800b0b1e 0x13cc02780dd0006 0x31f653b84cf0dae) (w 0x327631e863b0d75 0x346e0e4837f0631 0x230e01483f71185 0x348621584110fad)) (q (w 0x1d64515874f0fad 0x19cc5604d238442 0xea41e04d778c46 0x1c6c3a68d209b0b) (w 0x2ba26c3c04f0006 0x13ac22e80030a72 0x1b5c279804f09d2 0x6fa6c4ca77099e))))) (q (q (q (q (w 0x1aec20584110ede 0x36226c7c45d0dda 0x2cfa6c4ca770276 0x2f046cac8690706) (w 0x36243f98c9d05ea 0x1b5c4358a77025e 0x248a435c2f1099e 0xab43ac4923807e)) (q (w 0x14e43c542b7856e 0x248c1a04d898a92 0x203c41188689b33 0x368e01f87f3115a) (w 0x1fbc405882310c9 0x370a6d3c03f1152 0x2db41004dab86f6 0x1d621b0c24506c2))) (q (q (w 0x230a5b6c3a70752 0x802461c4110856 0x2e8c10f83c10752 0xf0a6d6c2f70616) (w 0x22bc5d14db196da 0x2cfc5b686570782 0x7246d68310915f 0x121c20b8ce5115e)) (q (w 0x152459f843f08fa 0x1c8c38e83830c82 0x1c6c3a6805f0f52 0xc06e804f022a) (w 0x22bc1c18870915f 0x1b841df48af89ca 0x327435d8ae916da 0x34840e4830d061e)))) (q (q (q (w 0x1c7426781c307e6 0x45438d874d0e46 0xefe027800301ba 0x139c1df81cf1b0d) (w 0x45436b84cf115e 0xa340d243bf81ba 0xa140d248af8516 0x102c6c441a5850e)) (q (w 0x1c7426784f3050f 0x44c6d18003022a 0x13cc1df804f01ba 0x361e53b84cf0dae) (w 0x1d640d288af0445 0xc3435d85230dc2 0xfcc6908ae90392 0x1c74267842b0386))) (q (q (w 0x13c08a871b0e9a 0x361c273800301ba 0x1b5c27983bf1b46 0x6960898a77099e) (w 0x133c2058d8912f1 0xefc6d181a50006 0xc08981150e3a 0x13c43580dd05e2)) (q (w 0x29dc26786d709e6 0xb0422c8160834b 0x152c21c87d7057e 0x14ec128801d004e) (w 0x230c2738c7d10aa 0xc267840b0822 0x13c43580dd05e2 0x29dc26786d709e6)))))) (q (q (q (q (q (w 0x14ec2734161834a 0x163c267840b1186 0x37400182510016 0x133c36b84f3009e) (w 0x1d4c100400b94ee 0x70e2058411087e 0x139c14185490a72 0x9c2a58da30442)) (q (w 0x2c088801d0052 0x13c43582f10006 0x29dc26786d709e6 0x139a005c161034a) (w 0x1b5c27985411956 0x1ff2005c00b099e 0xa411941618f36 0x1b5c53b84e709e6))) (q (q (w 0xc820d2c003099e 0x104c574423386a2 0x4f402f425187e6 0xfcc128843f09f2) (w 0x159c1dfc101099e 0x12444245238ad2 0x17c29dc13d09f2 0x133c2b48567087e)) (q (w 0x21b441188128b1f 0x1b8601f87f71162 0x174c04ac0370129 0x1e6e09e84f88e9b) (w 0x1c92435c9450bbd 0xffc3e4888585f2 0x13a42758833062a 0xc2678569039e)))) (q (q (q (w 0x10fc0b186569067 0x1c5c39282a90f46 0xc640e68d1b10f2 0x2eda43cc31305f2) (w 0x1dbc47f80731746 0x1e8c1548720915f 0x11402686570446 0x11fc24484f919ca)) (q (w 0x1bcc43c88af090a 0xc4c59f86b305ee 0x21e636b83831a36 0x368c457c569087d) (w 0x230e00182f90e4a 0x363c27c85691b9d 0x1b5c4618c9d0626 0x152443c8541157a))) (q (q (w 0xc275851f09d2 0xaac25c48c3899e 0x7e421b8223055a 0x23fc20980730f26) (w 0x368c2b48ae98eda 0x14ec0e4800305ee 0x11421b4bb78dae 0x2ba463ec4f908fe)) (q (w 0x3274189837b1b1e 0x230c29d81c9176e 0x21e42a08abd0dae 0x13ac28f84e90a92) (w 0x256a461c4cf0006 0xe241418da31a46 0x88411286b705ee 0x73401083150632))))) (q (q (q (q (w 0x152443c88c30002 0x13a4275851f0a82 0x133c55e80030dae 0x18dc22f858e90f3) (w 0xc2c35984e50dee 0x163a461c003061a 0x2cfc4adc5490006 0xc3418588c309ce)) (q (w 0x230e43c84cf0dae 0x133c64e80030a45 0x16d43398d7e95d3 0x32ae1d98706976f) (w 0x21e436b88c315d1 0x31f62428c7c95d3 0x2ba61788ae90015 0x22be001805f115d))) (q (q (w 0x152415482c11149 0x7043d248a58792 0x67a690c6bb0cae 0x1b7c47f8179050a) (w 0x12c11181c10d76 0x13e402480510836 0xc21f873f027a 0x32740018d89193a)) (q (w 0x152428e86d7099e 0x256c0e488af0ad2 0x2ba4273851d0a92 0x21e408088c3193a) (w 0x2af400582f10dae 0x163c419404b899e 0x73c1798b690a76 0xc26786d70096)))) (q (q (q (w 0x3622025c00b05e2 0x10ac12141798ad2 0x3942c7c4f914e2 0xd2c53140e58e4a) (w 0x20ce55287ec8e7f 0x1e6a43cc1430fcd 0x13427c479b8826 0x104c026c07311ea)) (q (w 0x463e876f0e92 0x159c2b48d451187 0x1d243a8858e92b7 0x256c56988c301ba) (w 0x14ea2c7c5670052 0x38417e8ccb038e 0x1fcc64e88b5068e 0x2a9607a80030492))) (q (q (w 0x172a574cbb71181 0x2edc42c4c7d8c46 0x22ea691c85110a6 0xf5a574c8b515d2) (w 0xfc1a881b70936 0x361e16086989aff 0xeba63ec5b518f9 0xfc12c43af807e)) (q (w 0x1e2601f878884b3 0x251a4d7c03f135d 0xfc4d64947807e 0x28be01f8a2e935b) (w 0x2052521c03f1485 0xfc48c4815807e 0x2a9e01f8aa69233 0x221a508c03f1421))))))) (q (q (q (q (q (q (w 0xfc5704887807e 0x4601f801095c3 0x2c22509c03f1425 0xfc00a4b09807e) (w 0x5e01f8016802b 0x126a5d7c03f175d 0xfc5df449b807e 0x206601f8818977f)) (q (w 0x2912559c03f1565 0xfc62f4a45807e 0x319601f8c6498bf 0x21f2411c03f1045) (w 0xfc694487d807e 0x35ce01f8d729a53 0x26626acc03f1ab1 0xfc4ab4999807e))) (q (q (w 0xfe01f8d7092af 0x2a6b8c26703b5 0x21e26d6c2170ac6 0x2a9442a4879827e) (w 0x370e1f9858e954b 0x1b5c2678029154a 0x36dc025800b0006 0x12140264dc5842e)) (q (w 0x1cd439c876b0e8e 0x140008117154a 0x31a4424404d8006 0x1ffc17f834714d6) (w 0x2e9c37047398fc6 0x19c415686988e8f 0x1d1c39c48498d26 0x288c3e247479b4e)))) (q (q (q (w 0x1d1c42787e1124a 0x1fc21688490dc2 0x38427c86bb0dd2 0x14cc61a8d690486) (w 0xc6d1876f0f66 0x7401387d68487 0x1d143a781c10486 0x1342b48da31b12)) (q (w 0x139c2a6851d0a92 0x12c36b84cf1b8a 0x2c2ad8db70006 0x26b20e0cdad042e) (w 0x6dc6bf83db0532 0x2532121c71106a2 0x1bdc1a882f50da6 0x215464e88b510d2))) (q (q (w 0x1b8631b863d0fe6 0x1b4c2a688d3101d 0x37408b46f785ea 0xc21f873d14e2) (w 0x1ce4432473d8052 0xecc52d8d9c8e73 0x1b5c6e1474785fe 0x2c6db80030096)) (q (w 0x15343d9c4e7042e 0x6dc4044849899e 0x242c404494d8352 0x90e121870894b7) (w 0x1c444a68a6b8936 0x368c48587da9b47 0x1ce4369834314b6 0x1b24524490b9b4e))))) (q (q (q (q (w 0xd2c1d98cab07b6 0x1f8442289250e22 0x20526d1c90b109e 0x21246d148158e26) (w 0x2c2ad804b1b6e 0x7042eb80f5042e 0x1bdc37041c19b5a 0x215464e88b510d2)) (q (w 0x1b5c26781c10fe6 0x3d410b804b1b6e 0x133c50a87388383 0x12c42281c11b6e) (w 0x234c40446e1842e 0x213c36982ff14de 0x12c6db87ed1152 0x7045b586e1042e))) (q (q (w 0x49c08f8c248def 0x317a39cc88d024a 0x1f6c38882ff0f0e 0x369c1a1890b0e72) (w 0x1f8441187fc8e73 0x36dc37b8a6f0e72 0x85c005855b0096 0x7060e08b6b0dc2)) (q (w 0x163a370c0111039 0x2a9427386f908be 0x133c088854d070e 0xc025800b0dae) (w 0x163e0e082171b6e 0x1bde001813d1ad1 0x6239cc4cf0f65 0x1b4c6b789fb1322)))) (q (q (q (w 0x1ece40582ff068e 0x212645282b50791 0x1aec10f85d9037d 0xe143768ba303b6) (w 0x1dbc3a2884906f2 0x38427c84851b12 0x1b5c2678c351ad2 0x7046db80030096)) (q (w 0x152410b800b0a3a 0xb042b48a72837f 0x152c2ecc2a9056a 0x14742a4804d037e) (w 0x2c36b84cf0e72 0x85c6db80030096 0x2d02026c58f0382 0x22d459f86d305ea))) (q (q (w 0x1343f98855193a 0x12c6db86d7099e 0x13e2026c0f5042e 0x1d4409d80e51b1e) (w 0x2b4c4ad843f0e92 0x1b5c00188c30ad2 0x3942b4884881cb 0x13ac6db80030096)) (q (w 0x13a42a4800b0a3e 0x85c0e084cf009a 0x842ec822481cb 0x13a42a484eb0056) (w 0xc00581c1009a 0x39426782171b6e 0xbd43698b4c81cb 0x327445a8b3f101e)))))) (q (q (q (q (q (w 0x133c07287f310aa 0x29bc0258db70dae 0x1be2026c217009a 0x192457a80e5946e) (w 0x28ac5a8821e837f 0x163e26789788383 0xa2c0cf45d9809a 0x31e063821f051a)) (q (w 0x1fc06382cb163d 0x1aec5c585b10fae 0x45c00280e101be 0x1bdc39b874f0ed2) (w 0x1474001878b087e 0x15a432486550dd2 0x1f5c5698750818f 0x740138ddf0b62))) (q (q (w 0x133c5c680c70002 0x152400580030dae 0x36dc025804d0a9a 0x31e2ec84e5042e) (w 0x67a146c0bb033d 0x2a2c03f82230182 0x9141ad8361051a 0x1ccc3a98775071e)) (q (w 0x37c27c84850eb6 0x1b5c267800501ba 0x1adc2a4800b0006 0x1bbc2e281cb0b7e) (w 0x12c2ec854d09ca 0x30602682171b6e 0x45c39a85690ed5 0x31c3778b5d0182)))) (q (q (q (w 0x1524005851d0006 0x36dc025804d0a9a 0x1f5a060c5d9042e 0x740138ddf0b62) (w 0x1d72063c1170002 0x195435d82fb0382 0x7062d885c10dd2 0x13426780c110ad)) (q (w 0xb2e1fb804c8183 0xe6419081c716d1 0x153458c42fb824a 0x21a41a582fb101e) (w 0x36dc06087f310aa 0x30602682170096 0x26bc17dca991ae5 0xc9c19086bd073a))) (q (q (w 0x202417f8347024a 0x20ca1b0c7ed109e 0x16fa37bc7f70e1a 0x7062d881c11716) (w 0x87c1e0828b0385 0x1f5c377807f117a 0x1e2c3a7876f0b8a 0x1474242843f0e66)) (q (w 0x23fc5d18b628387 0x72c5c58b8d06f2 0x12143b781c10386 0x1406e80e109f2) (w 0x31a0e0c51d0dae 0x7040bc87370e9e 0x12c26782cb09d6 0x1341798db70006))))) (q (q (q (q (w 0x85c00580c10bb2 0x2c2a689788017 0x203a005c04d099e 0x71c2a6837514aa) (w 0x2da458c8b3f068e 0x36dc00587f310aa 0x2e02682170096 0x1ee2025c54d0df1)) (q (w 0x1360088017002a 0x30600582f10fbd 0x31e388870f1161 0x7741cb86bd1645) (w 0xd3c17f8c5f1956 0xe640d888fa82f3 0x5e638881788383 0x1f8a0e1c6270ec9))) (q (q (w 0x28ba165c84518aa 0x1c441ed83d7059a 0x17661a482f18766 0x25ec42787338362) (w 0x1c441214739821a 0x10c2121c8390936 0x90a24dc48508fe 0x133c41c81b713d2)) (q (w 0x6dc53542438016 0xe5c1d747538e22 0x1da61ed83dd0eb7 0xb5c4d683af07ad) (w 0x204a3b4c769059a 0x1fdc65481070732 0x1be23bac0f51172 0x1b4c1ba83271a96)))) (q (q (q (w 0x20ce3f78ca903ca 0x21264548ccd1011 0x2122446c7110ed1 0x212607a87ed020e) (w 0x13e2419c34f1065 0x20cc09b80fb04a2 0x133c2738b4f07e2 0x20ce07a80c10dae)) (q (w 0x22966548397175d 0x229440548bd8fde 0x1dd40e088bd020e 0x156c2b387111066) (w 0x163c060884901ea 0x80c4d641c18ac6 0x133c0e084e88eeb 0x1f8429184e68383))) (q (q (w 0x70426786d70006 0x1b8600a86e09067 0xb5c1d74849802e 0x20ca452c3d707ba) (w 0x70406085630e72 0x78432d85cc8383 0x70427447398c52 0x158c12141c1899e)) (q (w 0x90e005855b11ce 0x1fec2b188231071 0x13a4121882d0226 0x90e0e0800b099e) (w 0x139c419c3f110b9 0x1b4c6548a8106ea 0x133c2b188a903ca 0x156c1aa80f50ea6)))))))) (q (q (q (q (q (q (q (w 0x22f6089894c8ea7 0x1b6c65548c3924a 0x1c4445283750dea 0x234e1aa855b109e) (w 0x1b5c26783bf09cd 0x53c00185670ad2 0x1d4c2b188c311a6 0x7060e082430b1e)) (q (w 0x784121c65b0b9d 0xdd442e43bf8c52 0x70447147539502 0x1b4c3a983208383) (w 0x20bc07a83628ea7 0x219426782cb0016 0x133c274858f0382 0x239c0f287528597))) (q (q (w 0x21764918ac88ea7 0x1d4c422885b0a45 0x1b5c26784e707e2 0x2c417886501ea) (w 0x13a4165858f0382 0x5c3ce41c1899e 0x21f41ed42cb8022 0xc146854753875e)) (q (w 0x1d72461c95704b2 0x25b2469cb7518ea 0x28402048e78186 0xf2414283c291f7) (w 0xe0c37c48d391a6 0x1c9402484f89217 0x133c07d813302ae 0x1acc188495b8dae)))) (q (q (q (w 0xd1c1a280c09323 0x27ee3128cda93d3 0x28ae1bb837f0eb9 0x28de1b189790fdd) (w 0x15a44adc95b087d 0x133c2738029169e 0x1a4c45c4a5591c6 0x317c6b9870d0cca)) (q (w 0x1b6c1ba832103ba 0x117c3fa88a90df2 0x28dc52a83fd08ae 0x158c2ad80c106c6) (w 0x133c27388e301ea 0x1fea3fac9e905fe 0x2b944434a37870e 0x20ec6658a9703d6))) (q (q (w 0x3d400584cf12f2 0x29564f482ff11c6 0x1e7c19c832b1245 0x6ac45987e50416) (w 0x36c07f87b30e7a 0x15a43c5879b0e3a 0x29541b1858f1152 0x2d3c07a85630776)) (q (w 0x133c36b84e70052 0xbfc18481c111c6 0xfcc3fa814f13d2 0x163e2b384cf09ce) (w 0x1ece3f6810d109d 0x2d3c47185230fc1 0x163c26786d709ce 0x13e40a884368feb))))) (q (q (q (q (w 0x1fd44ad848508fe 0x1b5c2738029169e 0x139c1f988e3099e 0x1bd23fac567099e) (w 0x29ae2de8a559322 0x261a539c90b0706 0x20b2539ca730b6e 0x139c2c78b4f0a46)) (q (w 0x2c47186d7099e 0x13e44138852954b 0x1c7407f80dd0e7a 0x1b5c267878b0f36) (w 0x159c1f988510052 0x29cc0a78b4f0ad2 0x238c26784e70b1e 0x148c3fa8aa50382))) (q (q (w 0x133c47184e7169e 0x16c42e141c18dae 0x1fdc08688588a47 0x1f6c08987e08b1f) (w 0x4343f7473d92f6 0x357c085895a8feb 0x256e0e0851d104f 0x27ea539c3790785)) (q (w 0x209a552c6d303ca 0x70428e85490ad2 0x2c7e2b187ed10ee 0x7740f18879154d) (w 0x21e42a6836090f3 0x2c41c8b1f029e 0x27a42b181c10ab6 0x21e63c38a2886c3)))) (q (q (q (w 0x26bc41482111079 0x31a4421883b03e6 0x317c57283390e1a 0x6ac43c8aa71246) (w 0x2c06087fb024a 0x230a514c9e905fe 0x1af40ee892305f6 0xbee17f835d0642)) (q (w 0x26c41aec92317fd 0x21b2461c2ff073a 0x219415382db1946 0x248c0ee8787046e) (w 0x82419e833900ae 0x232417d81210f56 0xbfc27887c71186 0xe741ae89ae95cb))) (q (q (w 0x2b9217dc2ff05f6 0x14cc2a68a2913d2 0x6c40d7855b0382 0x371c11b435d86c2) (w 0xce41d2892303ba 0xbfc0a6820900ae 0x357c3dd8209067a 0x484094835d15cb)) (q (w 0x153451482fb01ea 0xd842ad81c10a66 0xbee27882ff13d2 0xd7640088270fb5) (w 0x3b419c82090f55 0xc8413a8aa71246 0x232417f81970322 0x248c3c38962904f)))))) (q (q (q (q (q (w 0x13ac3d582090672 0x232441380f50242 0xbfc4f484cf1186 0x28a40bc835d05f6) (w 0x14742a685490ad2 0x156c0e0853306c2 0x248c4d7890482f3 0x3b40c849058772)) (q (w 0x824101814d135e 0xbfc4828db50672 0x4840948ae48323 0xbec0bc819101ea) (w 0x1474278856906ba 0x28a42a489e905fe 0x70429983610a9a 0x230c41341798ab6))) (q (q (w 0x232420887b88323 0x80c10584f9135e 0x36d419c812f027e 0x1f9409282ff120a) (w 0x1b5c26781250356 0x330c19042fb93d2 0x57c49181dd06bb 0x57e17f8a3f0672)) (q (w 0x7dc1058aad1019 0xd8c405815f104f 0x230e1048a3e82bf 0x47c093815b0032) (w 0xd720afc2ff02be 0x248c00c81dd011e 0xbfc51f8339027e 0xd8c3f2880b104e)))) (q (q (q (w 0x640a188c286bb 0x57c1ae811f024e 0x1534514817905f6 0xbfc0e085330ab6) (w 0x1d4a0afc36113d2 0x5e645283930736 0x211c3f0856912b5 0xd760af81c10a92)) (q (w 0x2e342e2838503ad 0x29644d088510c92 0x2b9c27c801b0812 0x10e21b0c82d025e) (w 0x5ac03480911462 0xd86416834d06c2 0x10e452c806915c1 0x1c342d4849f0862))) (q (q (w 0x20b41a6836110b2 0x10244d08a5886c3 0x1e6c392813b09f2 0x133c1b0898707f2) (w 0x2c41685330ab6 0xd7441188450356 0x1b5c427854d0ffa 0x158c2a4851d087e)) (q (w 0x211c0e08d890e8a 0x2a2411b436182be 0x1b0c366898703c2 0x22419f833d1246) (w 0x2b9c40e83f10412 0x3d408e812309d6 0x15a41b04393869a 0x15343fe835d0726))))) (q (q (q (q (w 0x2c41681c1099e 0xe9c47f415f82be 0xf241e182af0572 0x24b42b487d10706) (w 0x242215cc877034e 0x329c0b7435d8286 0x20e427885151902 0x48c3f343619012)) (q (w 0xd741b08753823a 0x2c7c15c83550766 0x20e428e815f0a92 0x15042a688090016) (w 0x1e6c02f42b98382 0x21dc1b0c6d7099e 0x1e6c38e48278a82 0xc4c18c82f90056))) (q (q (w 0x10fc41388c989d6 0x152428e84cf1b12 0xae4431838310ee 0x1b5c0af81c10a82) (w 0xb3c16d82588573 0xae62b482b8904f 0x1f8a484c1371909 0x57a4adc7db0e66)) (q (w 0xea46994a2992be 0x2e541e183c90f7a 0x1fc2518c003035e 0x13e4204841b1342) (w 0x22bc60d813d0fde 0x147436b84cf09ca 0x1bdc46485490182 0x15246c483831462)))) (q (q (q (w 0x156c36b84cf09e2 0x15f40e0851d0a66 0x256c3ed80030ad2 0x57c15c80c11452) (w 0x20ba37bc1c10a9a 0x1ffa464c7fb1046 0xd82514c1b70356 0x219a1b0c14f0006)) (q (w 0x10244b184111342 0x4f41fc871c9463 0x247451884f90276 0x1b5c26785d906c2) (w 0x2c464814f0006 0xb5c4b743619452 0x229465583db0746 0xd843ff87110766))) (q (q (w 0x14742a4878b087e 0xc0af83090382 0x156c2b488ef029e 0x1bdc514800b1192) (w 0xfe444242b98572 0x1e6c45784eb0626 0x15a421f86d7099e 0x14742a483830006)) (q (w 0x57c37b82b9029e 0x57e0e0854d0382 0x70636981e51ac9 0x20ba15cc15f1739) (w 0xd86005882d1666 0x255a37bc4950e05 0x24146da48859246 0x5400c48a5824a))))))) (q (q (q (q (q (q (w 0x1fb2457c011002e 0x1f8a48ec13712b6 0x255e0978ab1026e 0x255c4adc1370fc1) (w 0x27aa4abc15f14ee 0x133c47180f506c6 0xd8453b812f1562 0xb5c61c888493d7)) (q (w 0x213c38883b307b6 0x23f41b08925108a 0x4940c84a3f8016 0x1ffa0c8c181125a) (w 0x4bc55881910a9a 0x28fc4f5853314ee 0x255c00588fd06c2 0x1fb20c8c15f0572))) (q (q (w 0x4dc0d24361826e 0xf1247ec8e314ee 0xe1c3f787f116a2 0x23f41d28759020e) (w 0xd8c463892f04b6 0x6445ba82ff110a 0x13c38e80f50182 0x139c01480dd09e6)) (q (w 0x1b5c5a788e3099e 0x238e0af8a77025e 0x1eea1b0c36114ed 0x23f63ed81210252) (w 0x82409b87db120a 0x153417f88c7067a 0x238c53b812f0182 0x30c43f048e382be)))) (q (q (q (w 0x1492471c15f11c6 0x27a44ad45258dba 0x238e0af88e314ee 0x234a496c49f0871) (w 0x53c00181110e46 0x133c274838701ba 0x13c0a784e9034a 0x29dc26786d709e6)) (q (w 0x20241a988a48223 0x104440641a59072 0xbee17f82fb125e 0x2a9c1a9c1ab10f1) (w 0xd4a17dc2fb0ff6 0xd4e3fd8aa7024a 0x230a17dc00b05f5 0x47c093801905fe))) (q (q (w 0x24541a982fb024a 0x1534299812f0016 0x13cc097800b034a 0x153453b84cf0dae) (w 0xc1c40e41a58222 0x5ac52c808f125e 0x133c48a83930fca 0x213c3fe81ab105a)) (q (w 0x13cc088854d034a 0x1b5c2678a77025e 0x102427941118016 0x64408888e2834b) (w 0xd82088c15f0572 0x31da0c8c2b902be 0xd544a688090ea6 0xd4e2678abc85f7))))) (q (q (q (q (w 0x13c41d9835d05f6 0x2c41c886306aa 0x1c746d842fb9872 0xd761c180dd022a) (w 0xc4c27582f904a1 0xd721b0c641099e 0x21dc1a6888504b6 0x21dc1c18361025e)) (q (w 0x13cc027800b1072 0xbec53b84cf0dae 0xae4088819102be 0xbee25a8c6a8323) (w 0x29dc15c8abd1239 0x44406084cf02be 0x133c12884e68183 0xa1c1c18641075a))) (q (q (w 0xd8406e81150e3a 0x13cc02783ad0706 0x133c0af8a770dae 0x2032060c1110182) (w 0x369c4d088671046 0x104c38e8d8912f2 0x133c20484110816 0x2324279814f0006)) (q (w 0x57c00586d7099e 0x44c08a81010572 0x3760c880c10222 0x13ca143c307125d) (w 0x1b5c26784eb1462 0xae651488c90bb2 0x1c441d982d707b5 0xd7415c87fe86bb)))) (q (q (q (w 0x28a44648c39110a 0x133c55e800b11de 0x3040c8811102be 0x362427340dd81ba) (w 0x133c20582510323 0xd8408081150e3a 0x53c00183830c82 0x133c36b84f3009e)) (q (w 0x30406e815f14ee 0x5416540c18222 0x446334869681bb 0xce20afc2ff125d) (w 0xfe46ba42518416 0x3ec08587248573 0x834312823c8597 0xd863898a4486bb))) (q (q (w 0x10c21c9c74f0f15 0x177c45d441388b2 0x18ec31c81f70416 0x1f961fb85be8bb3) (w 0x2aac45d89a1116a 0x18ec31c86370dae 0x102400580c1107e 0x176419e812f09f2)) (q (w 0x2c41f86d7099e 0x30442a89e905fe 0x7945b488b490f3 0x298c43448a5838e) (w 0x18f431b86f30706 0xbd4005883f0bb2 0x21e431d863d0d76 0x176606084cf0dae)))))) (q (q (q (q (q (w 0x176448d895f0fe5 0x2e43c800b0182 0x248a060ccad0be9 0xce411b85d984da) (w 0x202408387ec90f3 0x23266378b2a9187 0x2a7a469ccdd1359 0xbfc46948e38ab6)) (q (w 0x19de33b85f291a7 0xd7248dc1ad07a5 0x26ac4f6435d94ea 0x24be3ca85cc923b) (w 0x255e09289af0641 0x17442e6803d0f29 0x256e3278d9a8f2b 0x257e2a78551002d))) (q (q (w 0x26ae34c84810d29 0x251a4f4c39d0651 0x6c40bc49eb880a 0x153c4af86e09463) (w 0x55c03e87c48dc3 0x784561823a947f 0x2a260158b0494ef 0x32ba54fca3507d5)) (q (w 0xa9c34b4ac38c4a 0x14e447f4ae5893e 0x16ec2754b1f8a92 0x27c61a489f08b77) (w 0x2db2595cda10cad 0x1c745b64b339962 0x28c61a48a309683 0xbc25a6c13f0679)))) (q (q (q (w 0x28bc1ee42f18362 0x105c6a24b4f8352 0xdfc0ec441b8836 0x65a5aec313062a) (w 0x12cc21b4b6386ea 0x309635b85dc97ff 0x1f5c112874f056d 0xae61f082b8856f)) (q (w 0xf8619c871f1b39 0x2aaa38fc29f067d 0x9cc0f84aab8db2 0x20e430b88a89863) (w 0x22c430788a89873 0x31ae33f85f298ab 0x320642c861d1059 0x327641e861d117d))) (q (q (w 0x31ae12c899918d5 0x17325b3c60316cd 0x10d2656c8f904d6 0x9f40c64caf9282) (w 0x34c14b82ec9963 0x12a42c24cc381b2 0x336e17b88fe999b 0x174a685cd29005d)) (q (w 0x1cc4cd4d3384e6 0x28ae1588a2a9337 0x1a6a6a2c67f1475 0x724188469b8cce) (w 0x271609189c49a97 0x1372297c52f02fd 0x254c1b980f10a62 0x1cc11140f1860a))))) (q (q (q (q (w 0x2e0e2bb8b828a63 0x57a6b4c2ff1add 0xd345b7415f868a 0x2c063868b0096df) (w 0x23b2325c6110c95 0xf9457b48ed8c3a 0xf2e1e58c6495ef 0x30d2632c4d51a49)) (q (w 0x1b6456d4c358006 0x234e1a788d295b7 0x1da2446c34f1119 0x6c41b04769869e) (w 0x24d6387893486c3 0x30f20bcc34902f1 0x1c446bf4c3d8db2 0x1d1e1a187469a4b))) (q (q (w 0x256a482c3451209 0xf8c20d495b8c6e 0x1a6e31c869a8837 0xf2a264c6d90991) (w 0x180456d43cb8686 0x24d61a4893495b7 0x35b26acc1b31ab1 0x183c0df4d6d8716)) (q (w 0x341631b8d04837f 0xd026b7c07d02b1 0x73418a4d758d92 0x363e045816c9aff) (w 0x366e3ef81070ff5 0x367615d82b10ebd 0x368641c860b1155 0x368e302860b1085)))) (q (q (q (w 0x369e31086151075 0x1012620c6211881 0x1b3419d4dad88ca 0x209c4b38c6a9b63) (w 0x20ae204882a904f 0x36d642885ff10a5 0x22aa6e1c34d1109 0x182445948f791ee)) (q (w 0xc146354dc58c2a 0x248c19c8dc78d9a 0x18144294dcb8416 0x18644284dcf90b2) (w 0x75443a4ddf905a 0x8024aec95d0632 0x2c2406a4201808e 0x379e10882589bc3))) (q (q (w 0x28ae1e18a2b078d 0x33da3ebc1cd0fad 0xfac4794cf78416 0xfec48748f387de) (w 0x1e2a0eac1d5140a 0x13dc56884d50c96 0x248c1828340921f 0x37be17b83129bd3)) (q (w 0x37c618c825d0791 0x115c21a4df386fe 0x37ee15d8b6c9bf3 0x15ea6fec4c10865) (w 0x34a6ffc441088a 0x13da700c039006a 0x1cd408c4e0389aa 0x2b4208cc0030e2e))))))))) (q (q (q (q (q (q (q (q (w 0x1f0a702c71d027a 0xa1a703c2c1058a 0x1e22143c34d027e 0x124c2124789875e) (w 0xb941aa83d49c13 0x383636783389c17 0x383e172834f07a9 0x324a708c10502b1)) (q (w 0x29445564e138ade 0x325a528c41109ea 0x1ad45554e15876a 0x1a0c70a4e17918a) (w 0x38662ad84f49c2b 0x1c1a5bbc34916ed 0x24244024b499692 0x387615483c69c37))) (q (q (w 0x96270fc5b116e1 0x80410f42d585aa 0xf8c1f284f28403 0x6cc1a583da87cb) (w 0x388e10983389c43 0x76a125c24b0eed 0xbd452e4777803e 0x2b4409d8e0494bb)) (q (w 0x40e03a81028277 0x23a2568c07513b1 0x230220bc667082e 0x16d43184e0591da) (w 0x191c0e385d30b9e 0x2a2c34c822507e2 0x752545c2c300fe 0x102c48741d5821e)))) (q (q (q (w 0x18e456d88ba8817 0x18dc31c88b6921f 0x1db41478bf2916f 0x243e4878adb155a) (w 0x10dc21880210801 0x27604e819697e7 0x172a1c0c3810785 0x11942e54e25965a)) (q (w 0x38a62638e2788d2 0x214a715c61b1025 0x18243f84e2d8c12 0x31be63788e69c5f) (w 0x2d5a5d8c0771761 0x2a146bd4b5789ae 0x102c27a4d7b8822 0x82c1a28dd08817))) (q (q (w 0x38c604487e69ba3 0x17bc342c4950d09 0x1b1c6ba8511053e 0x2f3a719c7070e12) (w 0x154a5e7c61107ee 0x119c2ca8e358a5a 0x38de06c8197031a 0x2e942f8896704b1)) (q (w 0x1c1436286e30dca 0xecc38786731566 0x2e9630d88c092cf 0x225a71cc5fb12ce) (w 0x22b471dcb190a82 0xf641ba8b3e9c7b 0x22b43ea87110372 0xa9c1d984b1096a))))) (q (q (q (q (w 0x38e44608b13116e 0x188441f47d59176 0x225a5d2cba515da 0x1e1a5cdcb9b07ee) (w 0x2e6c45a8ae9065a 0x30341c38855101e 0x1c343848b3f1246 0x18f431b86870ce6)) (q (w 0x8e2407c5731176 0x2152452c8a5068a 0x18dc31288a5181a 0x16a2452c20b0c7a) (w 0x203c7024b9b835e 0x1f744d683d49c73 0x1f541a1870f1566 0x8da71fc8bb0766))) (q (q (w 0xa9c10581e3068a 0x23047028b13107e 0x22ec0ab880f00d2 0xd1443c8320901f) (w 0x21e617f820b03c6 0x20fc702ce391c79 0x22ec558815f10d2 0x38144344e399146)) (q (w 0x73c5b44e059146 0x1f544b38623116a 0x22da5b4c8bb1c0a 0x2a5a45bc8c10962) (w 0x52c3f9879913aa 0xbfc09781470292 0x20fc4768ae89c0b 0xd0c1a2833110d2)))) (q (q (q (w 0x22d45d28e391c0a 0x2292198c8a31176 0x1f544348b13054e 0x20fc1058aeb15d2) (w 0x2e94198885516d2 0xcc645d88b50b6a 0x22ec3ea862712cd 0x229660688688fab)) (q (w 0x18dc5b4883f0faa 0x185419847d58c7a 0xb443c883e916b 0x55c07a88ad00d2) (w 0x1fcc3cc8153101e 0x4bc0a381490296 0x215471f8e3910d2 0xcc42db88b50faa))) (q (q (w 0x179a198c8bb1146 0x18e46e081f70daa 0x15cc68084090c76 0x230416d89228fab) (w 0x181419c883f0066 0x17740fb821b0bf6 0x18ec31c81570bce 0x1c1c19980338daa)) (q (w 0x177210dc12f0e1a 0x18e410d88c10c0a 0x142420486d50c76 0x15cc6a48cbb0f32) (w 0x1b24019421b953a 0x1424204812f0436 0x15cc6a48cbb0f32 0x7dc2f3421b953a)))))) (q (q (q (q (q (w 0x18e420485051b82 0xcce2b986d50c76 0x55c086804905f9 0xcc35d8b2102a6) (w 0x4bc0a587990036 0x133444b8333150e 0x18f46a4821b0d9e 0x1b54441863b0492)) (q (w 0x13f449840338ae6 0x42c04088c88437 0x1444097815302ae 0x10540fb8b210436) (w 0x91c2ee85df0812 0x1b54441863b0c72 0x15cc01988970c12 0xce45183311c7a))) (q (q (w 0x225a10dc5410de9 0x343409780811b26 0x1b5430585dd0812 0x28b442a883f0d8e) (w 0x18ec31c83430692 0xd145b2883e848f 0x220c124885505fa 0x133435d8b21181a)) (q (w 0x177420484151a1a 0x18f431b86d50c12 0x91c434863b0c72 0x20fa123c8ad112e) (w 0x21540ab83450102 0x4bc44b8153021a 0x1fcc0198e3b048e 0x2152019c3311146)))) (q (q (q (w 0x18dc1a3834b114a 0x144c3ea42478c7a 0xcc1238e3d028e 0x2b02019c8a30662) (w 0x1b0428442478cea 0xbf626685108493 0x3032198c93f09d1 0x14f408c43338c8e)) (q (w 0xc38e878b1b12 0x14f630f8d4089fb 0x195a2f3c1470681 0x1ad4279463b88be) (w 0x1a523eacbf108fe 0x109a407c6490c26 0x386c44748839976 0x2f2421b48a58fd2))) (q (q (w 0x4d439248b582ae 0x276445dc43f0262 0x23b603f87cc9193 0x24fe4c3894f10a1) (w 0x32aa4ecc0670681 0xfdc5bd4ac18ade 0x173413a88f895d3 0x10243328a7a91f3)) (q (w 0x16d46f385f894f7 0x2da64e381589627 0x2e962458015084d 0x2f261f583ed0a11) (w 0x17c26f3c6e30aa5 0xfa2702c67d083e 0x34f270dc14b0292 0x1c2269ec6510c92))))) (q (q (q (q (w 0x38263868d771c12 0x38e60ab801d02a5 0x38ee63a8b750eb1 0x38f66bb8067176d) (w 0x352a71fc34b06c1 0x8457b4d4b8712 0x56427784e9008a 0x1242f14e4182a6)) (q (w 0x390e2d98157008e 0x39164da8b751bb1 0x136c183814901e5 0x391e367850881e7) (w 0x2182724c5410f41 0x2a2a725c85f0016 0x244c1924a8b896a 0x244e1848375070e))) (q (q (w 0x9644b783691499 0x1f741ed83d704da 0xc145df43698766 0x29360d387cc8fbb) (w 0x1bd4726c6dd12b5 0x3932727c54706fa 0xe0c1894e4d8dbe 0x394e0ef82369ca3)) (q (w 0x2c3e40f8b0f09e9 0x39560d88a2f07ad 0x23fa72bc0e90299 0xd44a44e5997da) (w 0x1a5c25a87d09293 0x396e15382d91a82 0x71c35983330b9d 0x39761c183190626)))) (q (q (q (w 0x8f45b7808f11e5 0x23ce143834d0416 0x23fa718c08f1c61 0x377c5be4e5f850a) (w 0x377e4258987105a 0x39862bc85771091 0x72c5b38263043d 0x2d9e1c183c08397)) (q (w 0x104a731c5130b55 0x2c3d0441388ba 0x399626085a488bb 0x10c2407c2c1101d) (w 0x20a5f8cbf1081a 0x134c27440838202 0x39a621385109ccf 0x1c1c38486c70cf2))) (q (q (w 0x39b624584269cd7 0x1602737c9b309d1 0x15cc7314e718aca 0x186c22e4e638e22) (w 0x162e086858a88bb 0x39ce1f9864f119d 0xc4a73ac61b0015 0x26a2376c6b30dda)) (q (w 0x119406c4e778a82 0x39ba73cc40508e2 0x15341ba8e7b820e 0x15344d98a149cfb) (w 0x19241fb8b8c9cff 0x3a0e1d987089d03 0x1e7c3dc864915d1 0x3d41d283631ba2))))))) (q (q (q (q (q (q (w 0x2043ce810d103a 0x3434097815302ae 0x144c3dd83ed0c36 0xfac2b987a11792) (w 0xac41bc875886c7 0xd8c1e383c30576 0x42c0ab80710e3a 0x144c3dd815301f6)) (q (w 0x34345e4812f0f42 0xfac1ef87990ae6 0x2e743d0436387da 0x2e5415882549793) (w 0x157c2b287a1078e 0xf7c3cc8bc91112 0x110c22483631a86 0x1d7c59a4255889e))) (q (q (w 0x392444483a70752 0x350c12a83df0f32 0xd8c22784430892 0x152473942558f42) (w 0x3ec085872286c7 0x207432288ae9113 0x2046c94645820e 0xf5c48c83dc915f)) (q (w 0x37462a08580966b 0x350a742c55b0b09 0x156c2b98bc99792 0x3a1e221844f0892) (w 0x1e8407a88d90c89 0x112412a8b2702a6 0x14440978443089e 0x19161f683eb1d0e)))) (q (q (q (w 0x1124322814717b1 0x3a1c2888443089e 0x1e72322c3ed07d6 0x4345be881d0ed2) (w 0x1ad42d48857093e 0x1c444a885bf0a66 0x1f2c0dc864907ee 0x2c9c3d083f718c6)) (q (w 0x110c227844904aa 0x2f663dd860f1d0e 0xc84016834f0f39 0xc3c07a8375103a) (w 0x2d144d486f9038e 0x350c32487a10a82 0x95459387bb17b2 0x183c221844f0892))) (q (q (w 0x14440a386450f3e 0x19161f683eb1d0e 0x27bc1c481d31321 0x17141878b8c83a7) (w 0x18ca5ecc3f710ae 0x318e2fc85f10416 0x379626a8de509e5 0x110c322845d1751)) (q (w 0x32ea22ec44f0892 0x6dc4754e878ada 0x1b9441385f091d7 0x19cc31386c50dc6) (w 0x174a413c70d1926 0x3a2618d89d793ae 0x2ac2745c6b112f1 0x210617f83431082))))) (q (q (q (q (w 0x3a3608f81270f6d 0x3a3e09f81430f6d 0x1c6a748c54d188d 0x95c5f54e9381f2) (w 0x277c18b4beb8b62 0x3a564ef8aee862f 0x35ea3abc75709cd 0x35ee03b80710db2)) (q (w 0x12ac74bc5450b0d 0x91e20f82469d33 0x2d9a74dc2d1145d 0x1acc5254e9d8582) (w 0x30ac18282589d3f 0x3a8604088b49857 0xf22510c41f1441 0x632751c26904c6))) (q (q (w 0x5fa076c0e901da 0x1f24379452d8a5a 0x13e4264848514aa 0x1ae417c88e10212) (w 0x1b5c18883190d66 0xe3432886f88f93 0x23863108db8871b 0xe7e0c7839f032d)) (q (w 0x12b43c584fd1741 0x1002752c71d0946 0xd2c1b74ea788ae 0x15b62b68cfc86df) (w 0x3aa61a782e50471 0x195a755c70d16f1 0x358c36e86f11a3e 0x12ac25884a10f16)))) (q (q (q (w 0xf1a756c7a50a82 0x3ab42c34eaf96da 0x161a756cb310a82 0x1a9a758c5410bc2) (w 0x2122759c6590c52 0x1236293848d08ce 0x149e26084bd1091 0x2b622285510159)) (q (w 0x1c12151c2a3017d 0x50440e4a1d943a 0x339c2fc4eb5828a 0x3ade0408afa99cf) (w 0x339275cc2cb1add 0x12fc4244ebb8962 0x52440e4ebd8976 0x1b842d34ebf8296))) (q (q (w 0x10d2370ca471a1e 0x1cf46674ec1882a 0x6e40d887e10f8a 0x11bc4a44ec3836e) (w 0x25260f385cd0ba2 0x16aa762ca2f07b1 0x1f741ea4ec799be 0x6a45788b4e9d93)) (q (w 0x3a2e74586f095e3 0x290e5218e9b1425 0x182c42985fb12cd 0x24947314e9b8016) (w 0x213a765c3bb109e 0x28b42ad8ecd973a 0x51c19d86c90e0e 0x3a6c426834b0766)))))) (q (q (q (q (q (w 0x156c2b98ecc9d9f 0x3a6e74d884d1d9b 0x157c768cb310f15 0x211c5ce8b3d08fe) (w 0x2cf676787e110aa 0x1a9c2368d330c5d 0x12fc2d483d91a67 0x197459e884f1d86)) (q (w 0x1b8c33c884908aa 0x32ac38486bd0d8a 0x85c1d98e9b10ba 0xb7c74d8bae967b) (w 0x3a6c7414b3d967a 0x1ff259ecb3d0ce6 0x196463e4e9b9402 0x3014671842698fb))) (q (q (w 0xa8e24e82a29d87 0x127603b80710e39 0x212a767c61b10b1 0x3b564268ed38016) (w 0x14cc4be4ed78a26 0x109276cc84f12fb 0x216276dcd771c7a 0x188430d882d104e)) (q (w 0x209e76c8e2d091a 0x33fe3fe8cff0fc1 0x131c2a9c44b0aa5 0x288276ec467098f) (w 0x12342478ed511ba 0x3b742ca8599104e 0x21344c68cfc9dbf 0x153c425873d0016)))) (q (q (q (w 0x3b742ca8edf1092 0x209c233848d0fc2 0x2c60e884c99fb 0x123442485291096) (w 0x165467e882708ce 0x16f453c88508a53 0x89452b869903ee 0x20b4161807f0446)) (q (w 0xaf472c4a7990b2 0x1abc36e86df0566 0xaf632489ed0d32 0x21442da86250be1) (w 0x127c42a8847057a 0x1f14245848f08f6 0x12f43e28a79097a 0x127c294848f0916))) (q (q (w 0x131c42c88270a66 0x14ac64942bd88ce 0xaf424685991d7a 0x14a63878c92857b) (w 0x354a15ec2bd1db1 0x39b4602452b96e6 0x1b8475e852b13db 0x16642cd848d0b2a)) (q (w 0x29e615e897d109e 0x134c20a840d0571 0x1f427484ef086e 0x212c53c87e10e7a) (w 0x3af437087c50a36 0x16642ca859b098a 0x127c42a897d109e 0x214c413848d0a66))))) (q (q (q (q (w 0x1cf458a46e1857a 0x102473685dd0a56 0xe3434d8c050daa 0x212c3fe8e7306fa) (w 0x14cc423851b0a9e 0x1b8442c8827091a 0x14ae2cd82bd10a6 0x123c2cdc8dd11a9)) (q (w 0x16642958849174a 0x131c15e8467091a 0x131a15ec6e108ce 0x119c37082bd0b2a) (w 0x166a15ec8271daa 0x1cf2246c48f0916 0xe1c0c08e6f1a02 0x123e005884d0a9a))) (q (q (w 0x3a6a263c73d1cdd 0x212401f89150582 0x30742b68d570d9e 0x107c2b98ed7028e) (w 0x26cc27389870846 0x15342478181098e 0xfe005884d070e 0x1b74263c69b0bb9)) (q (w 0xe345ba86f50d5e 0x102401f88530daa 0x139c1f98847091e 0xfe2a683871366) (w 0x153401f8965109d 0x14ae58385cc807f 0x1ff22ccc06912ed 0xcd4288459b8e32)))) (q (q (q (w 0x2cc441643358d9e 0x209e0a38bc08dc3 0x1b863f088470dc1 0x272a4bec2e91a8d) (w 0x188c12349cb87e6 0x10e4024841c848f 0x12842c04a798862 0x2d613c80b4960f)) (q (w 0x359a13cc547184d 0x169a5b9c5b50c4a 0x139a602c5ab057a 0x1a9a67ec10b15ee) (w 0x52419e4d478e1e 0x1c446024d53860e 0x157c47f4d678ae6 0x3a6e3718bd49cb3))) (q (q (w 0x37625bfc70f16fd 0x2e541e383c90752 0x3b660d785a49bb3 0x1e2a76ec4a1168d) (w 0x13fc3854edf893a 0x3c09180ac89ff 0x7ac6654ee18356 0x3b8e1a389a7023e)) (q (w 0x34ba772c55708a5 0x1b542d88b511c86 0xe4238840496a3 0x2144324893e9a5f) (w 0xfdc324894e927f 0x3a4e0848e92929f 0x3b9e38586c90671 0x1e823eac47d0fa9)))))))) (q (q (q (q (q (q (q (w 0x352a774c143027e 0xd026a5c9730d66 0x82c2ea85f71822 0x16d43194eeb8c4e) (w 0x88c0fb85f70bf2 0x2df421a868d0812 0x187e040861f042e 0x1a362b98d2b111d)) (q (w 0x156c3468c231121 0x11e2346c89b0102 0x2a2c3fb474d8e9a 0x243a5bec7df0c42) (w 0x1ad4473490f8bae 0x2ef2473c4f509e6 0x2d02249c4250926 0xad45dec131026a))) (q (q (w 0x3bb61e183c902ae 0x1c82098c1311ac1 0x3c26b0c3a9074e 0xa841a04eef9246) (w 0x3bce1088a3b1de3 0x16d41a083671ddd 0x1b1c12786d305fe 0xc92777c0ef09b6)) (q (w 0xd9e17f8367065a 0x231c18d892f0ba1 0x3c36985b501e2 0x3be07784db0d8e) (w 0x3ac07783671ddd 0x16d417f82290da6 0x3be12782530da6 0xca2078cc0110bd)))) (q (q (q (w 0x7ac2e6827b0f2a 0x16d410882590453 0xd9e07786d305fe 0x30061a086ff0da1) (w 0x1b4c17f80e901d6 0x3ae2da83670be6 0x7ac2e6827b0651 0x351412c43678da6)) (q (w 0x16d407780eb06ce 0x250457d40eb85fe 0x20dc3f5888f100e 0x96426e8aa281df) (w 0x1e5432d844b0652 0x340f785cd084a 0xd9c3304aa38da6 0x17442e687950806))) (q (q (w 0x84c1f581ef1546 0x16d42f985f11476 0xd9e07586d305fe 0x251c2e681ef0809) (w 0x1b4426e84450cc2 0x1b4c17f85b512de 0x28ee1b3867301d6 0x1b4c17f85b50451)) (q (w 0x109251dca3b0453 0x1a0477985f500ca 0xbfc2da8a3b0422 0x1b4c61f436786ce) (w 0x28ee22e87b08d03 0x2fda551c081193d 0x19d43304bf78846 0x2e4420185cd0022))))) (q (q (q (q (w 0x19d636985b507d2 0x7bc32286730f61 0x96437386750ba2 0x17d42f882110452) (w 0x2fdc07586d305fe 0x198233ac5b506ce 0x1b9c12c82110cee 0x17442e684030022)) (q (w 0xbfc11483eb03de 0x16d45fb80eb0da6 0x3ae1b38675083e 0x1b4420f86e317a1) (w 0x188c21183eb09b6 0x1b4c2da82ff01d6 0xd9e32f89228453 0x174a114c4450451))) (q (q (w 0xd9c1dc896f03d6 0x2a8c1f88229002e 0xd1c1a086d10fee 0xfac6a9814909b6) (w 0x102436982ff0b6a 0x210c20f84230bda 0x8a607586230c4a 0x4233ac9770681)) (q (w 0x208432f86d109b2 0x174c33a83b91246 0xbfc2da8aa307e2 0x107c2f684090da6) (w 0x35a43fb808103de 0x3ac31286231086 0x250421b42298452 0x271c21b46e7896a)))) (q (q (q (w 0x1b9e25a86e70fbe 0xbfc6a98c69153d 0x208609480408f63 0x19140a483670681) (w 0x71c2e981c51042 0xb0455183f1044a 0x1f0c3e387bd1282 0xbfc2da80990dce)) (q (w 0x102431285fb0da6 0x17b43d883430846 0x27a204cc0eb0c46 0x4841a0892303d6) (w 0x1b9e36982ff0292 0x237c06680cf0549 0xe744d784731246 0x4a441083290ba6))) (q (q (w 0x1b9c1f581ef0806 0xbfc2da80990152 0x3ac2f685e90da6 0x1bca04cc4450846) (w 0xe1c47e40cd8c8e 0x3d406681530fc6 0x1b6c2e98e890652 0xfac36881ef0806)) (q (w 0xd0c09781490a0a 0xbfc2da83390682 0x108c07585ed0da6 0x1ef2066c2290132) (w 0xd9c06640cf96fa 0x7bc20185d286cf 0x2a8c41745058da6 0x9fc15383c70fc6)))))) (q (q (q (q (q (w 0xe940be80f3063a 0xfc46978d531246 0xdc449181eb0ba6 0x141432284db0da2) (w 0x1b4c17f85b506ce 0x3ac2f684090c4a 0x8a404c84450846 0x2bc13f4099819a)) (q (w 0x2a7c4d681eb0cbe 0xec41d783cb1aa6 0x26436982ff0686 0x26607585ed019a) (w 0x1c9a066cce10ba5 0x562079c01109b2 0x1c9c00b431d885e 0xfaa1b3c2ff09b6))) (q (q (w 0x16d404c836701e6 0x107c21186d305fe 0xd1c6a986448133 0x108c11480991ad2) (w 0xcf204cc0eb0bda 0xbfc1a18a35029a 0x4cc26a84f881e7 0x128c3bd877f0ed6)) (q (w 0x2e240158ea7095a 0x1b5c1608aa311c2 0xebc07489be8267 0xd0c0798339067a) (w 0xbfc3f4813310be 0x223c43788970812 0xd1c774833c8267 0x16dc41a81331ad2)))) (q (q (q (w 0x18942fd86d305fe 0x4ce04c80eb0bda 0x35a41a38b4d153d 0x26fc491422985fe) (w 0xf44eb436785fe 0xfac0f7812915e6 0x1b441b380e901e6 0xcf4212844b182a)) (q (w 0xbfc2da8339146a 0x3ac2f682290da6 0x2e5c3f540f38132 0x1faa1b3c00b106e) (w 0xdc6005836717be 0x3320a6c0650299 0x1faa066c6d30636 0xc6e00588371b72))) (q (q (w 0x2c41b88610582 0xca21e5c6250bf6 0x10141e581c7019a 0x11040a6800f01d2) (w 0xbfc2da8065084a 0x188c2f682290da6 0x3cc1a1809901d6 0x3d41b340cd8266)) (q (w 0x17b411480990266 0x53607585fb0c4a 0x534194839d1245 0x18942fd86d306e2) (w 0xd0409980990452 0xbfc07585ed019a 0x3340e383ca819b 0x8a409980f30686))))) (q (q (q (q (w 0x33604c80eb0bda 0x226c079c00b114d 0x188c2fd8099019a 0x844778409981d6) (w 0x26417f82591626 0x4ce54c8b12819b 0x2d7c4df8391135a 0x26436982ff0686)) (q (w 0x8a63728a1a829b 0xd9e36981eb190d 0xebc4d681eb1645 0x50c54943718da6) (w 0x388c54c83708797 0x84c2fc82ff0686 0xdc2212c0990b6a 0xa6e1a188c70536))) (q (q (w 0xe444d683970265 0xa6c0748a3b15e6 0xbfc1a1814d084a 0x26407586230da6) (w 0x4ce5cb87f681d3 0x9ec2e9414d828e 0x287c0f7803d15e6 0x53454988c71476)) (q (w 0x1b4c17f85b501ea 0x3ac31186251086 0x52c549403d81d2 0xbfc01e8a971476) (w 0xca201ec0eb0c46 0xe9449181eb170e 0x21b436982ff0682 0x536075862301d2)))) (q (q (q (w 0x204c390854d16e9 0xca447a89af0e82 0x71c12e82a90036 0x84c1108a0d1476) (w 0xbfc18481f70422 0x53214dc0811182 0x16dc14d8675065e 0x21b42fd86d305fe)) (q (w 0x1fdc040889b01d2 0x188c3128843068e 0x1fdc0408b5301d6 0x2c453803d068e) (w 0x226c31288430bf6 0x146201ec0eb0c46 0x289c2888ee30ae6 0xf40a6c14909b6))) (q (q (w 0x17ec44d800b114e 0xf604c80eb0c46 0x289c14dcd0d0a31 0xa844d7442589b6) (w 0x201c19485f90682 0x282c50081c703ee 0xbfc21287eb0636 0x1faa150c2c10016)) (q (w 0x4bc0a4831b966e 0x3b8a150c00b0542 0x1b4c2da82a1027e 0x26407586250bf6) (w 0xf2c51d42a1807a 0x188c17f8d69068e 0x52c18d442581d6 0xdd4588431b825e))))))) (q (q (q (w 0xc6c51d81ef0652 0x17ec369800b05fe 0x1094075803d0c46 0x20cc4da431b8542) (w 0x282c4d787db0a9a 0xe941a081f70422 0x16d419483750782 0x141616086d305fe)) (q (w 0x7ac10f81f71b31 0x3ac2fd82ff038e 0xe541ce80cc8c8b 0xc6c32285048ceb) (w 0xf416082a1084a 0xc6e33a83288543 0x221a0a6c0990299 0x1c52282c2ff137e))) (w 0x17ac4f987050ae6 0x33449186e50682 0x3a4075862305fe 0xc8b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,548888),(4,1777731),(5,6980034645),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(22,1026920227352682521),(23,7674638256168252850309),(25,876630),(30,127008962420848),(31,54405831315240066073657373),(37,59379332644893),(38,1035947774888738918),(46,4538430527368699109414),(47,15089819494550180372486),(65,14647097636781151133702),(67,7084310912915574169664),(74,98967322140813),(76,127008962568373),(77,1080969475564830864),(78,8117414157133615890445),(79,9887945740058838016004),(86,68009641239055373968752773),(90,918838238302544004),(92,6510329935),(96,8560329705974331129990),(97,4353900032388126400519),(99,141300197097568),(102,8523427188635210186902),(103,73753330465064444088156184),(110,981897982156013608),(114,6789217052028778020901),(115,104465551245351),(116,127008962519221),(117,127558852845749),(118,6936696433976968110220),(119,7895963154057195028566),(120,105563585937469),(121,1080981565830135893),(129,22541934731269),(136,4169432591649823129647),(140,25388475337673277540712452),(152,1787965337627713540),(153,1080947480969158676),(157,14647246270964299218948),(166,1040457422433853587),(175,127005741097110),(176,702644009537273884),(177,508963938873499696),(188,1153027618821636253),(194,1085495068847775951),(197,436882151150092300),(200,119687567234442968259133506),(202,544759510679549845812714553484),(206,548905),(208,60480052568102),(209,51681207427091),(210,896281203341713490),(223,6789217052029113639004),(224,125906699329705),(225,1085494517078237350),(226,16108069005),(229,3837386693621563334694),(233,62129185398829),(234,468429890140741637),(235,10773132750418941878276),(236,10773348923201055662084),(237,10773348927599370608644),(249,4624934140076169162931527503552660),(255,1324083581899038726),(256,727940178934465571109608914953),(268,1648379043718479911),(269,67076719550524),(275,436895897461628953),(276,9261305980774220398758),(278,508963389520125993),(279,90717293437029),(281,7121289988698641997972),(282,968378385838686361),(289,8892375604548789969060),(291,1085494519158989007),(292,1103503968993730758),(293,1436706559140151340),(296,1040435979876712617),(298,7932757550916841644097),(299,4353900032388126728239),(300,12483674284),(303,6174416941),(316,6510272541),(323,127004935659667),(326,668511197555191278732404981766),(333,8006855317371839774870),(336,69823915506763495933222953),(337,16040190086),(347,2292174759936801965527034092388358),(348,32039855016569794759639046),(350,121510062096436),(357,15089819494548301324294),(362,1085469776657350801),(373,1319612968828518444),(376,1013416031379857565),(377,57181383336013),(381,508967238012248081),(382,999917328065019987),(395,414364154623983636),(397,4949479940806839125153239981539476),(398,44534851641364),(400,846777897163456660),(405,828761848849604741),(408,414377898989232148),(409,130300315705397),(410,999917328065257639),(425,47834460495901),(430,574474002144125892829205790855),(432,1085491218207932573),(433,7583998029),(435,8449626711987857039533),(436,9445782431459014279328),(439,65289927228424369822941319),(440,1031430430359199918),(446,6174498845),(448,35738289086493),(454,62128581353501),(457,10884056434532395089986),(463,544751652366511396798814388364),(464,4353900032388126547975),(465,103915929854108),(470,5704802357),(471,12953575596),(479,1085493417432424617),(485,1040432680938971271),(495,80273342496835),(496,633894820470041541673427026088),(498,64877494984771),(500,108311694327940),(501,109411205955716),(502,116008275722372),(503,124804368744580),(506,147019596890410258641206522568857549652012),(512,11953940565911115702276),(514,13691822212),(515,15302434948),(517,2393604139720036491444663470964740),(521,57180846399558),(523,35667481111223211886567503),(525,262474421489161483201370275844),(526,12027736550504854511622),(530,1040457420151922834),(531,126457663250566),(537,119860593524820),(543,15053020595190753755202),(545,112709740839044),(547,3837233542096905895941),(548,113809252466820),(550,6510256145),(551,120406322233476),(552,71939609680768615469858967),(553,1085491220020134095),(558,80273342496881),(577,468396903785209861),(582,9445732883618252595407),(583,557132866147788335479045652509),(585,1126017567943016582),(589,57180980633668),(590,1787965337627672585),(599,123314603042287727034376258),(603,56631627399206),(611,160632054641749060741287430213405925392428),(612,1012666085185398941849200246788),(622,119861130453138),(634,51682885550102),(637,53332152991769),(638,2150165698411241641351949769031684),(639,9224444012877531635902),(642,1098979476296089748),(655,52232909922324),(657,468430992873914404),(658,423388948615282714),(659,8302016732799110881332),(660,1126032413497737409),(661,4949492321115697447272464794386473),(662,121508518387858),(663,122608030015634),(664,468400752277372935),(666,6510305365),(669,35667148993257142550298631),(670,508967237542346793),(671,62128917225549),(677,468400752277233669),(681,123160135065804),(682,15034196124),(684,6510329873),(694,1013430327178879126),(709,454910295165706265),(711,8855247886883912065045),(716,10134560793),(717,6641530481409931255860),(729,56631627014151),(733,3726688205987186515988),(743,1062977070777794724),(746,1071984270166614182),(748,12819341489),(752,5704917069),(755,968378385436033177),(771,531486885349703759),(783,594283158466154332226639437849),(790,828760198037905456),(794,17614238560735380151424584671998345233),(797,13429734148748914237484),(799,47831507476487),(800,6107603004),(801,2150158270771006118241827769647143),(802,8523427204578128789654),(805,62129185644621),(809,6778691661),(811,13429734148748914294828),(816,131957301805228),(817,130307430383788),(823,1648379043718479918),(824,1648378493358686254),(826,8523427190284477505686),(827,8892375605650314879142),(832,8892375604550803300525),(834,1080995317645107374),(838,1080986511752896537),(845,279808000370424893023302664236),(846,7248502869),(880,14647525534827488649268),(886,67626206666772),(891,1153058958460182727),(907,1751936540138848260),(908,53332622876701),(909,1769950938648330244),(910,1787965337157812228),(911,1076464776895651990),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(916,815235655193903188),(918,3186959),(920,3318031),(921,123708011520157),(923,3252501),(924,9003096601389706879145),(925,3318037),(926,810733705034899477),(927,106114818818201),(929,3219749),(930,3252517),(931,9445768899768605802656),(933,3350821),(934,40546241087151246336802813209816236200),(935,3252519),(937,8264848494286016135264),(938,1769972931565568044),(939,3837377681477190844452),(940,1783483730447679532),(941,106115691421877),(942,1819512527466643500),(943,1842030525603495980),(946,1085495069048881318),(948,1153027619627016352),(949,14352044320389790793794),(950,14499618272979467206722),(951,14942340130748496445506),(952,57181383303245),(954,869298644079419559),(955,10773348927599370608649),(956,67076987822125),(958,3252549),(961,3252551),(963,1031425481885720733),(964,1040437629144105110),(965,14610298737421724516418),(966,3187055),(967,8523395679932774531204),(968,2271892347914856037619194541916176),(970,9003056068993060470933),(972,80273342496875),(973,64877025181703),(974,756685010740740136),(975,1026900988382969956),(976,80273342496852),(981,864771401797632064),(985,8264952076524132671509),(987,963850593599782998),(988,1035908187637710950),(989,684627416702812184),(992,8301958157414907936913),(996,255041944664605417660546752534),(997,657604719426961424),(1002,4353900032387388678223),(1003,727940178934488086356751859717),(1006,132504104624305),(1010,486445941139456085),(1011,1008886589873487968),(1018,8412399899736201928725),(1020,62129185497105),(1025,62126970707985),(1031,508967237810921513),(1032,8302030241949530955840),(1034,1085491218207908000),(1035,454910296977645593),(1036,1085473625417883808),(1037,1031430430090764457),(1038,810728206269186100),(1039,4058752127208035762198),(1041,123708011421849),(1042,968389378672681031),(1043,118210453455001),(1044,62129320009813),(1045,109407246131222),(1056,12953493639),(1060,981897982156111924),(1067,55531042127892),(1070,140753663410348),(1077,1315893708569132548068715563213403113769811972),(1080,3837377668281373466665),(1082,2150098844208105591415719610859524),(1084,8523211006505032679557),(1086,106115355779241),(1088,77380144857964065217847501),(1089,69521425955105635693084871),(1090,101166613864598),(1091,101167016542358),(1092,14942245541958624911366),(1094,1013416031178530976),(1100,1008898681883779112),(1106,963856092365488181),(1111,382835108136296470),(1114,67103316034376716024750088),(1115,131948576833633),(1117,262470492037476332790977060868),(1118,58336611337101117405700117),(1121,8264843990133075779605),(1122,56631157776466),(1123,104465954152598),(1124,2150158270771006118239077379792904),(1125,490943490231140372),(1126,6383316631413488566420),(1127,59379802611780),(1128,382838957635182617),(1129,106115557138601),(1130,972895731106570438),(1131,56631157776406),(1132,46732801155094),(1133,7564052382712138514580),(1134,140753462083795),(1135,66498963579883003948712076),(1136,26391030824985),(1137,137451705065567),(1138,270245118056046617),(1139,727944410248868922977430323240),(1140,4353927054535982620742),(1141,8302034753247350628505),(1142,79170474680329),(1143,101715093749800),(1144,101709120864280),(1145,1044962118485704857),(1147,1035953273654026336),(1148,604186074354943536044874989709),(1149,59243416400319521383055493),(1150,6678405983748827086872),(1151,262470492037476332793191841836),(1152,968375086901174407),(1153,77380144655278989490192553),(1154,860287045972762772),(1155,101167016362047),(1156,47832312815641),(1157,59379802447925),(1158,1153027620096901280),(1159,277329702366427932968436203586),(1160,12818325552),(1161,604170356437490926627615940669),(1162,101715093651496),(1163,833251703238492188),(1164,105015844151461),(1165,58337681405931764137042065),(1166,4169450606599498072132),(1167,1080989265095893016),(1168,1071984270166769833),(1169,1564844),(1170,6641553030194527731764),(1171,725163659089313856),(1172,7895931627206777421888),(1173,72846340790327503502999688),(1174,114905944981512),(1175,73753035317191153592598660),(1176,116010826121366),(1177,46733808001044),(1178,132504104542368),(1179,9224412491528900444350),(1180,62126769537041),(1181,65288783381671362859958405),(1182,648564530192195625),(1183,68915413054864336599023636),(1184,83572547723273),(1185,75566645376010738036424871),(1186,2150190453584585897409895756611588),(1187,73753330478608783041462468),(1188,604187283280763150674318139525),(1189,554002134774620196),(1190,869283249036984348),(1191,508963939276202004),(1192,3984965149814021595204),(1193,1126034062429536443),(1194,3837377660034230853670),(1195,6789217066326187810969),(1196,54431530385428),(1197,34156176199688194714189870),(1198,2150185501824687082370019671310342),(1199,1013431426018943123),(1200,7564052382712339865754),(1201,1026926273861558336),(1202,7584096348),(1203,132506722296001),(1204,9445818464106941382829),(1205,62126769553449),(1206,727944410248868925175312482310),(1207,16845750444),(1208,4362510384),(1209,67077793128493),(1210,8117414155484147056661),(1212,55531511914578),(1213,810733700538114069),(1214,77380144655278989489971345),(1215,15905800284),(1216,414377898519330836),(1217,454902049835130905),(1218,22541666271249),(1219,1026919676791791668),(1220,50581897388052),(1221,8892402627794478932049),(1222,10133643284),(1223,2211045120615058287353740191547438),(1224,67623992074276),(1225,81919790981188),(1226,1098981675520925860),(1227,810727104274112564),(1228,1040433780048076967),(1229,508960088904769543),(1230,508960088904769561),(1231,463926291520200745),(1232,127008962560169),(1233,414377899324776473),(1234,58035080926024056462180377),(1235,99517346291862),(1236,59379802611732),(1237,508966138500735024),(1238,106115557138606),(1239,103915996954781),(1240,7084401004151520624668),(1241,6174695484),(1242,50583239688252),(1243,508962288934977606),(1244,73753035317191154129543332),(1245,382843355278901268),(1246,756695457309204614),(1247,9002839869819446468756),(1248,382835108740366361),(1249,71333560125763489279221905),(1250,66497856775238581711151237),(1251,92368640614409),(1252,108307600261140),(1253,53332018872397),(1254,589329282504707858800415850583),(1255,15436415081),(1256,14966071388),(1257,108308070047826),(1258,9999425558),(1260,896320791397974151),(1261,454892702174330888),(1262,62870636653085369849487502),(1263,6174507059),(1264,50581561843732),(1265,1040437078246555688),(1266,62870046267194771252543621),(1267,46732801359901),(1269,73753330478608783041462404),(1270,8486488680986473799814),(1271,67077793030189),(1272,106114214838422),(1274,2150175605558518084890695901233196),(1275,35738154770449),(1276,864776894657568821),(1277,9003051565391419875492),(1278,15089914069593136472110),(1279,53332018757692),(1280,4362469405),(1281,67075913981981),(1282,454892702778163205),(1283,9445818464106941358256),(1284,13825794191),(1285,508933148923707417),(1286,468400752277372953),(1287,3837386660635610390535),(1288,77378373754333815486283921),(1289,9445602263833815285905),(1290,46734747344916),(1291,1044962122512515238),(1292,66497856833787026402869393),(1293,8523413684433733386406),(1294,5192915901097140794543243806376080),(1296,8523409190731657134287),(1297,8892344075504718184593),(1298,1013430327178879174),(1300,1013398437112578076),(1301,14905478176593689428021),(1302,137454054727873),(1303,106115557081245),(1304,1153045212618367133),(1305,8412580035474758303764),(1306,109413756452999),(1307,756690503667785768),(1308,4353900032387120152614),(1309,131951194325124),(1310,569517707998579925212902785177),(1311,810727101253754902),(1312,604180027954741832651149353093),(1313,9445602261633181393041),(1314,9445818439364708139165),(1315,77380144799408473029337248),(1316,69520245219349387025907865),(1317,67077793423420),(1318,725165861937774608),(1319,3984965149813282996233),(1320,6789203516490414538839),(1321,7969822190145161576581),(1322,50581561843748),(1323,508963937061052424),(1324,1035926876180766772),(1325,73752740007131645353918492),(1326,104465953087511),(1327,531472589483352083),(1328,1040435979876712623),(1329,106115221569702),(1330,846777897163235461),(1331,9224412490427845296295),(1332,846777897162416149),(1333,4021845122213212553269),(1334,8301904132363334844576),(1335,47834460299284),(1336,56630687973398),(1337,4362584123),(1338,1044962122310688903),(1339,604184865318429917036764512392),(1340,98531291680774055686422596),(1341,72544146377521985036869703),(1342,73753035317191151377784965),(1343,1022420481855627428),(1344,1022418282630906004),(1345,1153058956312453295),(1346,56630687506451),(1347,1013428677844189334),(1348,3136216737647807332357),(1349,604187283169807904527014502417),(1350,9261364533069014925476),(1351,62129655119889),(1352,131956697014313),(1353,1040432680938946695),(1354,8855139778500810653716),(1355,8449437547608159715461),(1357,4353927054535982620710),(1358,1013428677844287638),(1359,896317492863058052),(1360,1080943079768596521),(1361,38487470710809),(1362,1040457421158785193),(1363,101167217868950),(1364,72846082459336082153635976),(1365,495453140528414807),(1366,56631627538470),(1367,8855121781692070961176),(1368,12953493654),(1369,132506654875825),(1370,1080943081043664937),(1371,7248289851),(1372,1080947483116970008),(1373,138004749754540),(1374,46734747541533),(1375,140753461821619),(1376,1153058958661607617),(1377,8523427187534893187208),(1378,1080969466973855761),(1379,8855301925678172479529),(1380,1153054010657718444),(1381,1035913683047817277),(1382,6510329885),(1383,9445818463007362384041),(1384,29139809804293),(1385,14942340133497879494722),(1386,62126769553425),(1387,1080989266974941236),(1388,98966516015165),(1389,60480052568151),(1390,1026940575633997924),(1391,125356406022196),(1392,1085494516138713224),(1393,1085494515803168934),(1394,941349636483694696),(1395,810732055700734004),(1396,486445941273698389),(1397,132506655146153),(1398,132506655170729),(1399,454896551270432809),(1400,9445602261634255134873),(1401,9002857885867424759941),(1402,486445941139406884),(1403,32039670540121858879045636),(1404,55531041693721),(1405,46731190542344),(1406,207993875794555023565875363844),(1407,465521072037195040879723323460),(1408,1085491219684073617),(1409,6509797393),(1410,382843355748802580),(1411,53332622934095),(1412,106115355779217),(1413,6678428501746964791380),(1414,6510313563),(1415,77380476295804113891409942),(1416,62126769537065),(1418,54432000286740),(1419,124804368728071),(1420,876636),(1421,1013428677843796115),(1422,53332421550148),(1423,262471398990104467996261335084),(1424,5704458259),(1425,1098984424568430756),(1426,62128917282895),(1427,981897982156210240),(1428,6174507067),(1429,277331515939669825596911108140),(1430,1067415241476603984),(1431,106115624247446),(1432,1787975785739788313),(1433,262473513872351464558688509956),(1434,77378373745327715944538272),(1435,2751668246),(1436,106114013405334),(1437,125351909720131),(1438,77380144655273485018759209),(1439,876604),(1440,262463238002884740209226858500),(1441,869298094524989600),(1442,4169432590551452655652),(1443,6510215247),(1444,77380476683121928182579222),(1445,123314603042287727034359874),(1447,77378373727307819205763225),(1448,144297005627761385428292350179454237163524),(1450,1098981675319459988),(1451,531476438914899987),(1452,2271899778577775274351287710793772),(1453,277330607695589446404865884176),(1454,722987208486467894123423760388),(1456,52231164887063),(1457,8117288054694178029629),(1458,46731995848709),(1459,35738289086512),(1460,92368640614420),(1461,53332153114644),(1462,1783483730917580844),(1463,1044928033289609351),(1464,4353900032388127006799),(1465,1040457422433755271),(1466,6174548027),(1467,1153027620096835753),(1468,9445818460808339390640),(1469,486445941273698372),(1471,1085494518689046718),(1472,4353900032388327727111),(1473,120410953269398),(1474,8892199942722308931744),(1476,468418346409599001),(1477,35667333523754324494532645),(1478,486445941139210300),(1479,454910295635566617),(1480,108312969494662),(1481,3837377682025805750308),(1482,532539),(1483,2751668244),(1484,9445818460806795624557),(1485,77379554490089513994657937),(1486,6510329941),(1487,14966071381),(1488,6174761020),(1489,14905446628855839596585),(1490,1035947775090065607),(1491,132506050896053),(1492,981902380337037398),(1493,130857119236286),(1494,50583642480708),(1495,132506050896044),(1496,468429891281559557),(1497,999917878961684551),(1498,62870636594536924620898437),(1499,132506655170726),(1500,896271855747670041),(1501,508963939276161072),(1502,262463238002884740209696759812),(1503,132504104681649),(1504,106114818711702),(1505,79171347447889),(1506,9261364504478491115668),(1507,999917328870326343),(1508,554663031657996733410490482782),(1509,70126220933327874010955926),(1510,508963939276062780),(1511,62129185759317),(1513,4362469421),(1514,9445858997602965242062),(1515,999917878962077831),(1516,3984965149813551808565),(1517,66498484090639526938181777),(1518,1153058959735111855),(1520,15053002578593220976646),(1521,57181114851396),(1522,92365487054888),(1523,4362461201),(1524,46734747344921),(1525,4353900032388328071215),(1526,57181383442509),(1527,753731),(1528,4353900032388126859332),(1529,97926828761958442332684358),(1530,127005942497455),(1531,1044962122311327879),(1532,16108011625),(1533,14905203422929881440260),(1534,35738154803217),(1535,468427692258238472),(1536,73753293558088589276135574),(1537,10469777501),(1538,77379554490087313092378676),(1539,722988418740655753939327975428),(1540,454914145603756037),(1541,67102393219790921095675942),(1542,67077457584181),(1543,131407076188294),(1544,14966907031),(1545,119859250946199),(1547,468429892288561160),(1548,69521536635570077949935753),(1549,4169432590549506334773),(1550,999917878962176153),(1551,53332153090070),(1552,131404995559591),(1553,7584096350),(1554,4353927054535982366771),(1555,6510313559),(1556,62128917282833),(1557,869295894830612630),(1558,50780529785106249844572200),(1559,4353927054535982596175),(1560,851279296895164548),(1561,6510313489),(1562,15717068780756244143063044),(1563,7969822190145161560199),(1564,1026943871617933408),(1565,99516943638678),(1566,468430992404308006),(1568,16107503721),(1569,6198813158030546354216),(1570,6510272592),(1571,828761844017234005),(1572,83722024154955344087973954),(1573,55616491367525793297211525),(1574,6678478045741919027240),(1575,1080995317645303982),(1576,554661821809682296806736838804),(1577,8486371573100229017768),(1578,1080989269927731296),(1579,19608263106005427629073704767505768452),(1580,508963939410550852),(1581,10810269458237556883522),(1582,6107603012),(1583,1153043562747019436),(1584,743153319124181084),(1585,8855509139100794634438),(1586,64877293658137),(1587,1035925232349929606),(1588,8449437547608159789189),(1589,8560329705972452130985),(1590,55531511914516),(1591,160630559239959005243519546030396255813636),(1592,6510305367),(1593,7584096333),(1594,6174548013),(1595,67707741933633084106915988),(1596,8560068465856640852101),(1597,1013431976379072665),(1598,9003096602489420095684),(1599,46731190542358),(1600,1080962877890568244),(1601,6510256195),(1602,29139004497942),(1604,1153054010657718447),(1605,73752924623204365970473093),(1606,7584096343),(1607,16107995241),(1608,50581092057133),(1609,1153058959735447774),(1610,131957436235919),(1611,1153052361591742654),(1612,1153054010859184318),(1613,9445863475360981967008),(1614,1080990365681262694),(1616,418870503634346005),(1617,62129185357841),(1618,72846562344937562689806512),(1619,8264830478786988376160),(1620,8449478083853298245780),(1621,140754267390145),(1622,604186074354943536044875063464),(1623,5608458773933347864617),(1624,71635791567149200395419796),(1625,4169450606599497809956),(1626,77380144857964063606808745),(1627,35738288988177),(1628,8818075149170713051206),(1629,999917878962176135),(1630,8191327264457945718919),(1631,77379554490089514531528857),(1632,1677901841),(1633,4868293345967529398097962876371080),(1634,963856088674582614),(1635,544759511306622050728527675537),(1636,1130525566757953671),(1637,1031425481885646996),(1638,53332622827537),(1639,22541666254865),(1640,382828510261223441),(1641,968373436022988947),(1642,9445746396616225120464),(1643,77380144857966262831538351),(1644,9445746396616225054880),(1645,2150158270771006118239079124811820),(1646,869295895099072681),(1647,140751515803838),(1648,131957301805245),(1649,999919528296767623),(1650,4169459613797343305769),(1651,571996609764312226408547811408),(1652,35737685082148),(1653,72845344589573134576918664),(1654,972895731106496665),(1655,4362584093),(1656,1062977070777794597),(1657,128108541542441),(1658,9445818460806795878576),(1659,8560329705974331154566),(1660,69521425955105635693084806),(1661,120411020517526),(1662,2150163224646857276106315481128966),(1663,6641530511646031257652),(1664,123709488152729),(1665,104466155503782),(1666,279807395243378250361749012486),(1667,468429893161099300),(1668,101166211055763),(1669,68010120926460533521105029),(1670,1013428127752831126),(1671,77380144799411770892746909),(1672,436895897126084628),(1673,62126769479721),(1674,508963937866604583),(1675,4362584117),(1676,12818325557),(1677,292763115857453076),(1678,127006546477225),(1679,67076383842349),(1680,20273120537384713750988959751904575532),(1681,6641575525653079162932),(1682,8301904131263621701780),(1683,55530706485316),(1684,1013429776952729733),(1685,5838675976),(1686,6510329933),(1687,1613965),(1688,4353900032388126523399),(1689,23386747216280086030456383016501067263988024582312),(1690,8781695141205238923414),(1691,130857387729065),(1692,66498963705999737574629509),(1693,8892402627796626940069),(1694,2292182176090692842454464659079174),(1695,32038674249289998237229062),(1696,508967238012510256),(1697,1008926177124515936),(1698,127558852845743),(1699,8892393620597372362928),(1700,122060287959187),(1701,508942495577907241),(1702,85765463941141),(1703,8744747577974843482260),(1704,99517547618454),(1705,118209849376915),(1706,968389931314954393),(1707,67103352950438941372235908),(1708,58337533764408135539343493),(1709,9445800424966601416864),(1710,8707908163811694452869),(1711,5838675988),(1712,1751958533525987372),(1713,6778740821),(1714,1098981675319500964),(1715,68010047315142768441163828),(1716,125906229338245),(1717,119687567288493311217205314),(1718,5704687645),(1719,1677885457),(1720,10773389486384832880644),(1721,137454927200428),(1722,138001461330070),(1723,132506655170758),(1724,53332018872340),(1725,257522661627167861781488148489),(1726,508963939276062756),(1727,238718270792957957),(1728,1071984270166999175),(1729,382843355748802585),(1730,35738154827823),(1731,4169450606598088564777),(1732,14610298739071461736514),(1733,968375086901149849),(1734,7969822190145161552008),(1735,65287897906426778783719557),(1736,53332018855965),(1737,382835107062530056),(1738,12885778485),(1739,508942496182009897),(1740,97868078956694),(1741,6198808653876867432469),(1742,15089945617330784911409),(1743,13691822229),(1744,1035951070872674400),(1745,131952670482535),(1746,3837138962656239230993),(1747,15302197353),(1748,55616491367525793297137797),(1749,3959857188),(1750,14027366532),(1751,7969961814928219381896),(1752,124807321944214),(1753,126457663250575),(1754,1035953270701236276),(1755,5838807065),(1756,468400752277356569),(1757,11878801461),(1758,896278455032389712),(1759,828761844017274965),(1760,8191327264456402321558),(1761,94569342640278),(1762,15436906601),(1763,1044962119156859049),(1764,2150098845719447346883892655210500),(1765,1044962119492403369),(1766,134702926594214),(1767,1080990366486569012),(1768,53332622876752),(1769,468429893160902701),(1770,10773132750418941878293),(1771,2150190453584401461496005454520324),(1772,32039854985043497655476272),(1773,12819243073),(1774,1000287592114022582987576885273),(1775,8412526037908828094489),(1776,62871263900930670324727948),(1777,126457663250599),(1778,531484135765237830),(1779,138003743482060),(1780,102815881281686),(1781,508942496182009901),(1782,382843356084346900),(1783,32989308690452),(1784,292766964685053972),(1785,35737685041172),(1786,18777495598732707710884520403124232236),(1787,18777495598732707710884520403325591601),(1788,468418896635412488),(1789,14610330271414336610353),(1790,8302016732800855711828),(1791,123160269340877),(1792,7674732831760427630725),(1793,531476439183843350),(1794,1044962122311327951),(1795,756683909819277361),(1796,596759038545247573015174561926),(1797,77380144655278989490069657),(1798,116011228922022),(1799,77380144655278989490167977),(1800,29139004497928),(1801,9445858998152788189403),(1802,1153045213558087855),(1803,495453140528382039),(1804,122601385541654),(1805,118210721669252),(1806,35738289037353),(1807,4353900032388328333391),(1808,9445602264932789985425),(1810,4949482416688577983917176231100496),(1811,9003056068993060839629),(1812,604187283280763150677002821838),(1813,131951865176092),(1814,126455917649972),(1815,126454038601752),(1816,8264902537481343279200),(1817,9445813951710079991958),(1818,123160135041179),(1819,4401748402645823513273701432918152),(1820,1677901829),(1821,1783483732729536558),(1822,132506655170695),(1823,1085491218207711385),(1824,32039928803546090067664916),(1825,35667149065325185773805575),(1826,17614137148688570892724093505833017390),(1827,999917878962077875),(1828,657599221734318173),(1829,117660629925952),(1830,4538408008819061309486),(1831,279807395686100108130711355421),(1832,35737685082132),(1833,55617081735402543207481477),(1834,77379554359468630516023453),(1835,963853893275656326),(1836,2150175607069564678944540112306220),(1837,67706376825036978816663656),(1838,8560320682272401825812),(1839,2150158270771006118244577152737324),(1840,1004420928095289396),(1841,8302003221451345494169),(1842,68010268698602297154076817),(1843,50583239294995),(1844,69521425950599287017750662),(1845,633898146381248673390049542278),(1846,126457864577158),(1847,50583239622676),(1848,53332488618063),(1849,62128581681229),(1850,7584014421),(1851,59380138156052),(1852,7268809886546642665604),(1853,414377898989035545),(1854,103909553315865),(1855,46733270949908),(1856,508963939276202044),(1857,140753462083777),(1858,14966071376),(1859,8302021240249378291847),(1861,59380406648917),(1862,7896021699202881994838),(1863,963854443031330902),(1864,828761844017176605),(1865,14499438108649850052614),(1866,454914143926263849),(1867,6510215245),(1868,794701),(1869,9445813956108596502734),(1870,508942496181952553),(1871,62129185456179),(1872,67103316034376716024881177),(1873,7315398701),(1874,18777495576446159635803845832420147204),(1876,72846340790325854235574436),(1877,8892375605650248040624),(1878,32040113270980229355347993),(1879,1783483730917457964),(1880,6510256205),(1881,77380144817418472820965545),(1882,7932910683750807928884),(1883,46731995881497),(1884,15089819494548301291526),(1885,4169459613798484156457),(1886,8892344073304956895284),(1887,968372886065676340),(1888,468430990658830343),(1889,8486502193434690511054),(1890,77378373754329416970010781),(1891,77379554490087314904563872),(1892,77380144655278989490192563),(1893,64987437519114675711377460),(1894,1004420926483898420),(1895,131953475788852),(1896,262470492295739762522475274265),(1897,98963026534452),(1898,117659824619572),(1899,8302012213254752632884),(1900,68010268698602297355378833),(1901,1085494519158980814),(1902,794703),(1903,262470492037476332790977019913),(1904,1013422626637553797),(1905,1031423830739042451),(1906,72846082648518056990048412),(1907,1071978769857052838),(1908,84122774044756),(1909,8892402627247877898409),(1910,262463238002871227761547083780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fec373cd9b1cfd 0x3ac31283750cea 0xca40f586448e4f 0x109436982ff0e4e) (w 0x2c3128837029a 0xf0a393c0eb0bf6 0xdd424e83c91bf6 0x7bc19481571642)) (q (w 0x1c9c097814b1476 0x20dc0a684250fbe 0x2c01982a11062 0x188c2fd86d305fe) (w 0xa860758625007a 0x1094393cb370fd1 0x4bc0758625106a 0x1dec09f87268ef7))) (q (q (w 0x3ac3128835025e 0x20140e3831a8e4f 0xd1c3f48a011b72 0x20d416087270a0a) (w 0x17ec36982ff0542 0xa860758625007a 0x39ba18dcb970fd1 0x1dee2a68727870e)) (q (w 0x1a541e084a31a09 0xd0433283a519ca 0x23f402182130bf2 0xbfc0ce8b970ef6) (w 0x3d418d82c101ea 0x1dfe08f84248637 0x1b441b384cd1391 0x191433e86ff01ba)))) (q (q (q (w 0x84c2fc83411706 0x20dc3bd87fb189a 0x16d418d88350016 0x2642fd86d305fe) (w 0x3d40758625007a 0x1f7a04cc2a10efe 0x23f218dc12f02a6 0x26343f5814b0ef6)) (q (w 0x552322c0f50016 0xc6c32287e90102 0x3d43bf8099025e 0x3ac31285fb0542) (w 0x51c59b87e28133 0x2184312882f025e 0x3ac2fd885f0016 0xd6415b42a181d2))) (q (q (w 0x7ac51d80cd0086 0x17ec2eb81c703de 0x39ea066c0eb0c46 0x19d43ff82b78a9a) (w 0xc6e074885f06ea 0xbfc0a680cd0651 0x2c43088690da6 0xc6c04085fb10be)) (q (w 0xa840758625105e 0xf604c80e9007a 0x33609081291475 0xf40a6c0f5172d) (w 0x3a40758625105e 0x3b8c212403d8132 0x264150803d0fc6 0x2a84563403d81d2))))) (q (q (q (q (w 0x145a04cc9410446 0x27e2074c1430296 0x2c42075c3110706 0x211442c882d15b2) (w 0xbd41d982a181d6 0x84c0b38a93067e 0xd661a58b428637 0x1b3c1a5829b0a2d)) (q (w 0xa6e1d98341067e 0x14641ab89311a19 0x3a7443044258a2e 0x2134322c8a7106e) (w 0x24c41d287010a22 0x19d6109829b067e 0x201c3e78551198d 0x229c4308d6d05f6))) (q (q (w 0x1b460058d011dae 0xc3469e8ea519c9 0x295437c80270202 0x202237fc3831cde) (w 0x14cc2a087d1198e 0x35b402182fb0dfe 0x7243d4863a8dff 0x39bc52a86f900be)) (q (w 0x210c458854113fe 0x2402183830dfe 0x3aec427405f829e 0x17e02f8859105a) (w 0x39e43608c310ba5 0x1f1c28880a91c6e 0x16041538ac50ab6 0x1504258853d0ffe)))) (q (q (q (w 0x20bc43688631ada 0x1b4428a805f108a 0x19d40b3816902ca 0x17ec2db800b0066) (w 0xa6c21285f90cca 0x84c4d085b50bea 0x212a02fc03d1476 0x20d444d885f1a26)) (q (w 0xf4074829b00be 0x28ec10989a1002a 0xd040a584dc80bf 0x248c114830512a6) (w 0x17c2e4865f04b2 0x16d42fa85f90cfe 0x17e51d80150426 0x784074cde904b1))) (q (q (w 0x8a631289fb1a8a 0x201a14dc4230a2d 0x1096447884d13ce 0x20d43f489411a55) (w 0x17266b787c48a7b 0x226c4098353114d 0x28ec14d805e86a7 0x16a40d5831a8537)) (q (w 0x17346d6846d038e 0x1c0437d865f0b96 0x28d419f86c31246 0x108c28a8065007a) (w 0xc6e2da82130be6 0x30c40cb80eb1dad 0x173447c846d038e 0xc1412c865f0b96)))))) (q (q (q (q (q (w 0xf42da82f50d86 0x226c689885e81d7 0x1916322800b106a 0xd041d286759dae) (w 0xd2c0b3816501d6 0x84c01e8d450636 0x108c28a8065002a 0x28ec02f829b1882)) (q (w 0x1c2c2c6870481d7 0x310433a431b9aea 0xe941d9803d0a2a 0x145407585e90636) (w 0xa6c03284230426 0x2dba075ca3b00be 0xc6e3128dc303c2 0x17c032829b01d6))) (q (q (w 0x3104322405f9476 0xa6e0db835881d7 0x4b2150c1ab0541 0x11b4150816d0326) (w 0xd0417a86c30b96 0x16d476a80eb074a 0x19402d84230426 0x30c40e38a3b1882)) (q (w 0xa6c0bf803d012a 0x28ec032831b1862 0xe9432240eb807a 0x3b5436487070537) (w 0xa6c1a042a19882 0x1946ff82a10537 0x1c546208ed51476 0xc6c01e84230426)))) (q (q (q (w 0x197c13580eb00ca 0x28ec00a805f049e 0x28ec10980651672 0x1734361829a81d7) (w 0xf432f8ed501d6 0xc6c6208423002a 0x28ec10980651672 0x84c6a280e90b6a)) (q (w 0x4b2074ca3b00ca 0x16440b680d30152 0xa9404d857b0b26 0x1c2c382830504b2) (w 0xf44918d750682 0x16c211805f002a 0x19459c831b00c2 0x3a42f48a3b0426))) (q (q (w 0x25841ba83128137 0x3d43a68ed5025a 0x16442c4817f02da 0xbd436187150b26) (w 0x35d41a0870b0e0a 0x108c02f803d0b6a 0x2ce418d8c4100b6 0x3a42f4821300ca)) (q (w 0x5404d865f049e 0x191476a409b9476 0x3104211803d01d3 0x84c0328b390636) (w 0x3a2075c3a51476 0x3ac04d40e99882 0xcfc1d280e88137 0x1942118213007a))))) (q (q (q (q (w 0x26c51d803d06ae 0x6e42bd8caa81d3 0x11ac06b40eb87a2 0x3ae58480eb01a2) (w 0x11dc238846b0e99 0xf3c152412d88ea 0x109214dc67f0e0a 0x65476a88a50016)) (q (w 0x1c142f485cd1862 0xc1417a812b0b6a 0xf46ba84231882 0x84c1d983410d86) (w 0x14f20caca3b00ca 0xf340cb80ef0016 0x4ac211819507a2 0xf4361812d1882))) (q (q (w 0xa6c12c865f0b6a 0xc140308d75067e 0x19410983b30682 0x1a3441a40ef9476) (w 0x3b5418a80cf021a 0x17a40e3870b1882 0x16d423685cb0ba6 0xa6c12c865f01de)) (q (w 0xbd4361830501d6 0xecc6ba8341067e 0x54109803d01d2 0x184032805b0846) (w 0x31aa030c09b1476 0x11bc18285cd03c2 0x18942da82291802 0x33fc42540cf9a6e)))) (q (q (q (w 0x3ae30d8e5a81d3 0x3a621280e906a6 0x3ac44d873d1529 0x236c2d180e90d72) (w 0x173c136846508da 0x5fc32f81e10476 0x248c1db87010df6 0x4ac06786c30682)) (q (w 0x189469b866509ba 0x16c032809b00c2 0x54109803d0846 0x254202fc05f1476) (w 0x14e4292406187ee 0xc1448c409b89a2 0xa1422d88fe819f 0x2dd41e483c30df2))) (q (q (w 0xc0c22e40e998ea 0xc8436981ef064a 0x10242148ce681d7 0x170435a85af09f2) (w 0x86447440ef8b8a 0x2e6a095c6d5096e 0x6bc511412d898a 0x25ba10cc573032b)) (q (w 0x8a67558c93052a 0x160c2c2853713e9 0x134c42b42959a5a 0x1d043a487171112) (w 0x337214dc07100ee 0x176c42942a18692 0xa9634386650c3e 0x21541a9cb311d5d))))))) (q (q (q (q (q (q (w 0x7e44444359908e 0x14e45ba84e90eb2 0x1d243a2876b09a2 0x21541338d710e82) (w 0x1e3433841f9908e 0x3bb21e6c1db0e82 0x1a5414783cd04ca 0x2834423885503f2)) (q (w 0xfcc60b82c11b72 0x10dc251843507f2 0x3b9a0fcc0810c36 0x1a5433285731222) (w 0x175c31885cf0c8e 0x21441f8884f03f2 0x1a1c60b8435133a 0x7dc04082171daa))) (q (q (w 0x186c6dc81c7141a 0x10a415241f98582 0xd62152c6950d32 0x36e40fc82a504ce) (w 0xeec1608357141a 0x7e63f082170c36 0x3432152ccfd09dd 0x213c0aa8359825e)) (q (w 0x186c76a84eb099a 0x10a421684090fc2 0x42c38e43cd8962 0xa941e68d8901f6) (w 0x211c42a84ad0852 0xf3620684150fc2 0xf1a1e7c24503fd 0xf3c3ac838f0516)))) (q (q (q (w 0x1a4434488e10bca 0x1a74328861b10aa 0xac408843cf8daa 0xd7c14641119c76) (w 0x4441c7824506b6 0xf3c21b807d02a2 0x1b743288d710dea 0x186c42a843d0d3a)) (q (w 0x1d2438e81071052 0x1cbc44487730ea2 0x42c07d88470e36 0x345408882c6851b) (w 0x1a5c2f2807d04be 0x128c33384371712 0x186c42a828d087e 0x1c7416586d51ce6))) (q (q (w 0x22243b3810b01f6 0x32e4385428d908e 0x20721afc6db0d5e 0x22c1c7cc1909b6) (w 0x144c0a3816d010a 0x368c64e416d836a 0xf463888e14879f 0x3562212c1471d1d)) (q (w 0x69c4e2446f849e 0x12b60db8e6288e3 0x3a1a26ec6e31581 0x15e424644f989b2) (w 0xdc61d88370891b 0x305a20bc6d9082d 0x12f46fe45258c2a 0x3e00780ac8a7b))))) (q (q (q (q (w 0x72a056c14306dd 0x183c74041cb8c06 0x15ee36c87d486df 0x4ea2c4c3f70ead) (w 0x38f4704413b87ca 0x164e0408d7a8b23 0x3bb2301cb191c75 0xf94205461f8102)) (q (w 0x102e2ff8e4287cb 0x2a2a074cb1901d1 0x17fc5a84645842e 0x34c14b80be8ce3) (w 0x191c678429781b2 0xfc4272890b14aa 0x9cc0cb46758706 0xe7a04ac095073e))) (q (q (w 0x3aa2344c1c51a9e 0x1a040f2881b1332 0xfac6bb468d8b6a 0x5c00a80110da3) (w 0x1c343718e128dff 0x1cbe4918d028e37 0x17ca3a4c38517f9 0x1d36362896f0526)) (q (w 0x12fc37f861515b9 0x19cc38d89690976 0x1c1a37fc70d0bf6 0x15bc11d8241065a) (w 0x101400880350dc6 0x78435384bb097e 0x371416d865b077e 0x1c342fd86ff139e)))) (q (q (q (w 0xe0c0e08e2c865b 0xb9443383c906ea 0x13425f8eb3054e 0x369a026c9cf1b8a) (w 0x16463398eeb0b22 0x15bc2c886090099 0x13c442e89230aea 0x136005832d0e1a)) (q (w 0x17a2c8c6091019 0x268467b8013001a 0x17e22284410b6a 0x16a42d181ab0a2d) (w 0x3b3c4e98aa48dff 0x2fe46478c411ada 0x13c402f47578a9a 0x2fe46478c410bf6))) (q (q (w 0x268202fc00b009a 0x323c5fc86d7034a 0x2c02684cf1882 0x1bfc0d784ca834b) (w 0x1b0c1a086fb0b4e 0x101428b854f128e 0x1254006831b002a 0x82c69b8cf700ca)) (q (w 0x28ea18dc5b51342 0xc6c71544958022 0x17c0d2855b0eae 0x1346208c8f17f2) (w 0x2c2fd84cf09e2 0x2a940f2892e809b 0x20b202fc5b50da6 0x33b20d2c621007a)))))) (q (q (q (q (q (w 0x22aa18dc3eb07da 0x1bd237fc8a9133e 0x2b723abc6dd0a3a 0x11e23b9c4bf0976) (w 0x1023bdc0b10cba 0x11941cf819704e6 0x9742e0427388ce 0x4c0a48e68873f)) (q (w 0xd0c1d783388eff 0x217c02688608f1b 0x1f561c588e48f63 0x1692410c5731975) (w 0x33e2419c4bd0ae2 0x236e36384411992 0xd02472c10d1add 0x94c17648f58296))) (q (q (w 0xa442f242ed849e 0x12342d548f98516 0x169c23385aa9223 0x2bdc24e8ec0925f) (w 0x13442698bf10f16 0x220c12446ab8d56 0x254608688569107 0x8e24b0c67f12dd)) (q (w 0xd3c0f2881b10fa 0x287464d82ee9037 0xecc1ed83d704da 0x25de3878b7890fb) (w 0xbfc093811f153d 0x267635e8bc49333 0x13a426884d30571 0xbfc19e49c589de)))) (q (q (q (w 0x274e2b2878a9393 0x275e28981411635 0x1e424f3c5ff16f5 0xb2a4f4c5390a92) (w 0x1e446678157009e 0x358c40b847d087e 0xfdc30c8aa305e6 0xb2c5f046198102)) (q (w 0x27ce61084fe8f23 0x3a5a4fac2b517a5 0x11dc33144af895e 0x8c4317427d84fa) (w 0x2d641ea827f0b6e 0x1a9c37a86f106ea 0x19e4424865d0156 0x1c1c38486db0dc6))) (q (q (w 0x21542af83b316fe 0x96c174870f108e 0x3932055c859175e 0x8c637a86f9164a) (w 0xba62c088e30d2d 0x1db424e8df9086d 0x11de33787ad0f5e 0x1c2475e89690451)) (q (w 0x8a638686730e36 0x18ea317c5fb1c5a 0x1be438b825b0f46 0x3fc014885d0086) (w 0x26cc2138979136a 0x110456c848f1cde 0x1ff43868687108e 0x32f442440298a66))))) (q (q (q (q (w 0x109c51240ff89f2 0x112c772448f9092 0x30140d580ff091e 0xb14500448f8e1a) (w 0x3b5c75a878e89f3 0x1f1442784710ae6 0xdd440185330a82 0xdbc1fb806103f2)) (q (w 0xfc3fe8ed50c92 0x198e429884b0c26 0x1e423d7cb3116d9 0x260c2518157009e) (w 0x261c6ef893f0102 0x2c10b85b7108e 0x1e463f0884b0c26 0x3b2a471c6131da5))) (q (q (w 0x212c33188450a82 0x1843c888e3109a 0x127c42586490c26 0x238e5e7884a80c3) (w 0x192430980610d31 0x6cc76b8d6680c3 0x1e4403082c30f8a 0x184c33188451daa)) (q (w 0x184471884e80c3 0x19a40fd85de80c3 0x184414884a83f7 0xb5617082d480c3) (w 0x220a309c6bd0e05 0x2c7c37846638d82 0x220e07a8b628f23 0x154a471c56511fd)))) (q (q (q (w 0x127c4b445538882 0x20964128582927f 0x1ea421f86570d39 0x27e63108b889307) (w 0x31ea156c2ad163d 0x20724fdc41f0ae2 0x7844794a1d8426 0x1c0428848f38c4a)) (q (w 0x2347294a1f98c6 0x3b5450f8423103a 0xf1c15382c50f8a 0xc1c3668931110a) (w 0x211442c833f074a 0xcf45718ad713e2 0xd7440e49f18416 0x27c4312894903c2))) (q (q (w 0x1b0c366830715c6 0xd76105833d110a 0x9c404980351ab9 0x23cc11c8ac305b2) (w 0x18940328dcb03c2 0x212a049c20b1342 0x28fc3f04885930e 0xd74097808f011a)) (q (w 0xb6465187c491e7 0x2b8411b8859054e 0xd7404988510416 0x2b9c0ab87e09293) (w 0x4bc4a4806911e6 0x16643f048f386ba 0x1924077459995ce 0x952077c84d0dae)))))))) (q (q (q (q (q (q (q (w 0x4bc0778d530296 0x20740a580ee84ab 0x9544228d1d060e 0x77c2cc8ae110b2) (w 0x4bc10588f3038e 0xd740498adf10a2 0x19fc608870a8127 0x1b3418282591436)) (q (w 0x24c49182510d92 0xf1a049c35d0416 0x1f416280c90336 0x35f2064c4b51982) (w 0x99452740ef83ae 0xaec32683c90d32 0x67c24d80ba8337 0xf1c06f81a30562))) (q (q (w 0x9463968d610e2e 0x2154128874101dd 0x66c0388153108e 0x1072077c85102ae) (w 0x10d421c878508fa 0x301a0a8c1510596 0x215c03b829b0d6a 0x4d40a8419b82b2)) (q (w 0x42c2eb84f101de 0x212c42389870336 0x211442c88510192 0x24c48a87e10692) (w 0x262c21840c9842e 0x248c16d88850b7e 0x1c2a077c5af10a2 0x1b1420480ef1dd6)))) (q (q (q (w 0x2bac33981c30c4e 0xd02064c20b0192 0x3be75f881d060e 0x2c841e3849d16d9) (w 0x1a54097865102ae 0x8ec6e382a70682 0x3bc0f38c79011a 0x2dcc312884710aa)) (q (w 0x1f8417d87c51096 0xd244228217122a 0x348c69b86650126 0x175c10580c90b6e) (w 0x257c441815881df 0x146403483c3035e 0x29c40e8d570476 0x1c040f08c7905b2))) (q (q (w 0x3bc1d28923065e 0x2dcc312803f0ffa 0xbec3e2884b0cfa 0x211410b89150fc2) (w 0x34dc33280930692 0x82c06485b71a46 0x2edc56f40938bae 0x24c76a40c99d9e)) (q (w 0x3b52049c20b0192 0x326049882d0c2e 0x1372077c62312cd 0x25bc4a941c38e22) (w 0x69476a425184b2 0x32604980c910a2 0x1a7434984a30ed5 0x3d43e0897a834b))))) (q (q (q (q (w 0x19140aa88490f8a 0x1b940978c130cfa 0x137471987090d7a 0x18842b98711145a) (w 0x7e442287e10102 0x212c42c806110a2 0x956049882d0192 0x213c1aec54112c9)) (q (w 0x95642c884b04aa 0x39822ccca670a21 0x1b0c0f685991916 0x355459c87890d92) (w 0x21442da834b1782 0x24c416885900c2 0x1860648255028e 0x12c474287151c65))) (q (q (w 0x9540a388590afa 0x179a030c0610192 0x1b1c367870b0bde 0x3b5c2b98d01153a) (w 0x9540a38061109e 0x24c41680c90c42 0x11b469d804080c3 0x2124057819704e6)) (q (w 0x59c0b4816512de 0x8442f68519083e 0x35d428585110676 0xdd437186c90d8e) (w 0x213c2a086f515b2 0x32442587090e1a 0x2114339870b0db6 0x1f82020c06116fe)))) (q (q (q (w 0x213c02081471d5a 0x2dfc38488450e1a 0x212c416884710aa 0x18433980930192) (w 0x1863878b3c8083 0x3244258ecd0081 0x161c14b89968083 0x2b640588197057a)) (q (w 0x25bc37a884906ea 0x107c0b3816902ca 0xcec10882130a82 0x35d442785190a22) (w 0x1b1c36486db0dc6 0x1e3c384870b0e1a 0x19cc03088451d9a 0x10475f8093105a))) (q (q (w 0x15f438a40af8192 0x213c76b81f882cb 0x3afc3c78e3302ca 0x20b464080c90082) (w 0x2bc42c88450126 0x28720b2c0c91d9a 0x3afc5e08b39060e 0x14620b3c0c90082)) (q (w 0x3b343c78e330e22 0x3afc057816502ce 0x10642580c90082 0x2e5475888e31739) (w 0xf1c15480af8a6a 0x20b412d884710aa 0x248c1d988451096 0x3260498041074a)))))) (q (q (q (q (q (w 0x188c3f0861910a1 0x215434382291602 0x21342b9882d108e 0x213c049884b009a) (w 0x1f1416088590192 0x21144168cb7078e 0x24c02083a50766 0x2a6c2058d3e8083)) (q (w 0x1ce44288db50b62 0x20b433286bd0d8a 0x1ebc1d487090e0e 0x96c4238855074a) (w 0x10442986d510ba 0xffc37789e68127 0x9fa064c6711812 0x196c1df81e11a5e))) (q (q (w 0x2cc4154875882cb 0x3244288165105a 0xf1c1e182a706ea 0x1f845ca8b210126) (w 0x104429884710aa 0x24e386885d04b6 0x6ac24780290b45 0x18bc2b68c051d7a)) (q (w 0x1c3404981470a26 0xb2a014c5730082 0x12740ac8157026a 0x24e590843f0f16) (w 0xa0c144805d0de1 0xea45f583c70cae 0x1b545ca8c7511fe 0x1504064c76f0f4e)))) (q (q (q (w 0x59629a8eb11dba 0x2154014884f1c5a 0x1a1c0208853108e 0x59e2a08c268053) (w 0xa4426804d109e 0x31d415880ae8053 0x2e7429f85651bb2 0x211c42a85410a6a)) (q (w 0x1f12057c02910b2 0x294c0b689150c8a 0x1046e788590246 0x5b60d58513028e) (w 0x19142d285270f89 0x2a7c07f89150aa2 0x1b04367816d103a 0x34040d58c1d0ada))) (q (q (w 0x21640a3851313ae 0xa9207fc0411b9e 0x10a4088416d9b12 0x21546c4816d051a) (w 0x10da088c363108e 0x4c408884a3081a 0x5640ab810b026a 0x34540ff416d908e)) (q (w 0x199c251840d0bca 0x362408884e883ff 0x1c8c3a881ff15ee 0x5b403b8071093a) (w 0x3fc3f081f91642 0x213c1b1882910a2 0x211c42a8ecd015e 0x1ff476a88530daa))))) (q (q (q (q (w 0xa46e78859007e 0x3b7404940298082 0x1aea01fc5351d62 0x48c6c7409381c2) (w 0x3a60748586815f 0x3fe21b849d1ad5 0x44614182890bc9 0x5b636a88f9078e)) (q (w 0x212a0fcce390835 0x116c37840298052 0x212a0ffc5450b02 0x9562b18229973a) (w 0x13ec09b8b5703f1 0x24d441642738ac6 0x30a40308858851b 0x184146885880c3))) (q (q (w 0x211442585411852 0xa0c6a040618052 0xdd460582310cd2 0x24d45a188591b9e) (w 0x214c423834905c6 0x150403087c50082 0x21141d9855b1096 0x3ac43c540618052)) (q (w 0x8c642388550dc2 0x144460e86c913e5 0x51c6aa8bc11672 0x184118828d8766) (w 0x212c2ad85650abe 0xa44228255109a 0x6b42cd40618452 0xa4422884b00c2)))) (q (q (q (w 0x12c425580aa8453 0x156c2b28587093e 0x1f140d687fd0a86 0xa4422884b00c2) (w 0x212c22687c50452 0x3b4c0208e2c80c3 0x1ff457c88508157 0x2cf44168a310e72)) (q (w 0x212c01488450e26 0x3af442e8ecb0fc2 0x13742b986bd0d8a 0x1c4c055884d145a) (w 0xa44228061109e 0x8a609b84f48157 0x156c2b9884d14b2 0x5cc529838e8463))) (q (q (w 0x3b5c4928147015a 0x213c01488450696 0x2ac6e78ed500c2 0x1cf42e440ad8082) (w 0x18442781b10372 0x1f844258029108a 0x13442634255815a 0x285458a838d06fa)) (q (w 0x211c3fe873d0a9a 0x1c2215ec3630daa 0x19941d987110462 0x1844278029108a) (w 0xb2e05687e10082 0x1c441788a4310f9 0x174c0f3863085e3 0xbc415e438d8b96))))))) (q (q (q (q (q (q (w 0xa44228061109e 0x212c0558dcf10b2 0x954056804110a6 0xa9c12a8a6c857b) (w 0x213c15e83cd0d2e 0x2b4014884500c2 0x216416588531096 0xecc02080ab1b9e)) (q (w 0x2ed215ec029108a 0x1f1439e8d291612 0x4bc75f864502aa 0x38cc35e86e5192a) (w 0x13741188a2d0e12 0x20b404083b30e22 0x1f8412a82bd0692 0x3b544148851015a))) (q (q (w 0x18442788531096 0x373c42c8029108a 0x111a014c0410156 0x196435040418042) (w 0x215c20482fc80c3 0x189c4bb40ab936e 0x2adc58f40ad85ca 0x9562258e9a8463)) (q (w 0x231a15ec4971b65 0x2062165cd69084a 0x292217ec02906a2 0xe3e1a583db0fba) (w 0x2ea21dfc9ad0051 0x1a021e6c56f0aea 0x1c1a205c5b50c46 0xd1c28244478dc6)))) (q (q (q (w 0xdd404e444d8d82 0x56407a89390196 0x96204ec2c500fa 0xac45ac436d86da) (w 0x8c04f445b91fe 0x2192011c2690306 0x95204fc029007a 0x43468841838aee)) (q (w 0x123e0868b6a84d3 0x321224bc63b09dd 0x25bc1b944c7825e 0x209a1b9c259075e) (w 0x206a27dc02905fe 0x210401445278eea 0xe2c2a389de8a87 0x4bc46c459b8faa))) (q (q (w 0x174e6b688128b93 0x2e7475885651c81 0x2a2f2c10d0a82 0x35ac66645ed879e) (w 0xd0c014462f887e 0x52c0a48a3a8c9b 0x1b862b9885c8ce3 0x22821f0cec907c1)) (q (w 0x1f3a380c6d70daa 0x223c41b880719a2 0x1cb608689808e2f 0x1ce632383f119e1) (w 0x1cf6403804d1009 0x10ce5d4804d0865 0x1d46450804d1129 0xf823bacba70051))))) (q (q (q (q (w 0xda44b343e19c16 0x149e29381c086d3 0x1e1644888f70015 0xf547078ab318cd) (w 0x1f1600588908f4f 0x300c2c147dd913a 0x173413d8cb08fc3 0xddc468427b919a)) (q (w 0x1fdc113889a86ef 0x20663598c0c8ffb 0x3a2a40dc56f088d 0x13042d6481d8c92) (w 0x1094549845c905b 0x210617f8127023e 0xc4a422c3850ebd 0x6c417848479032))) (q (q (w 0x212e26080dc9093 0x162e432858b10bd 0xa21d8c3b114c1 0x6cc4f2402d805a) (w 0x213e3248cb2909b 0x1f8a296c52d0319 0x153c008458b8b16 0x89c01648518aa2)) (q (w 0x20140948b0a90a7 0x17862f088fe90ab 0x380a42cce350319 0x192448e455d8aba) (w 0x253c2708bd89107 0x220e30886491106 0x330a442c1451475 0x19f464b48e380d2)))) (q (q (q (w 0xfd66e983f491e7 0x212a442c8850f1d 0x169c2d68cd90ade 0x20442d345ad836a) (w 0x1e3a425c7ff1452 0x28423c7c8850282 0x2d123adca130eb6 0x3962a0864901ca)) (q (w 0x27fa442c94b1819 0x150457f891d86ea 0x25261fb8834924b 0x252e428895f07d5) (w 0x20ba4a9c01107d9 0xe1c403497b946e 0x5424a498790c2 0x15444af854f092b))) (q (q (w 0x125600b849492bf 0x3b62416c1af1059 0xdd4534498b8982 0xfdc740894f1afa) (w 0x544a949978c22 0x26862f7851092a7 0x1af412486f70cc5 0xc4c27286f88def)) (q (w 0x116434d49ad971a 0x39724dbc6950d32 0x6ac2ab49df87e2 0x112c22085a30b56) (w 0x192474f89ac93cb 0x20b62a8882c935b 0x31621ccc3990051 0xa6401749f18bfa)))))) (q (q (q (q (q (w 0x129c2b0858093e7 0x1a8c36d897e9427 0xe6c4be497f8e06 0x156c387885d0f86) (w 0x161c2c188430966 0x28565f283b312ca 0x1c662ad87191069 0x20d43ef8d9b02a5)) (q (w 0x166c0148b2f025e 0xecc38c828d0fbe 0xa2146ca150ff6 0x2f94613471995e6) (w 0x20d2146c28d106e 0x13044e38159021a 0x1c4426e8cdf01ba 0xa41dd88f10766))) (q (q (w 0x20e40d882f10686 0x13441a44c1851a 0x15cc50ec837142b 0x20ea513c28d1072) (w 0x19241ec8631195a 0x23cc4d48a2f0c8e 0x14cc4af810d07a2 0x16a435e86c5106a)) (q (w 0xa42608a270e0e 0xbc41d988f10686 0x6c434387110776 0xf62178c28d1072) (w 0x20ec1ba83671576 0x11b457c80291cde 0x20d42ab8a031b36 0x14cc36286db0dc6)))) (q (q (q (w 0x16a438487df0e0e 0x20e43888573095a 0x287417887fb051a 0xd0e1d9828d1072) (w 0x119c24684dd01b9 0x20dc1a187110b2a 0xd0e1468839009a 0x1c441d9898d1c65)) (q (w 0x20e42b9868707a3 0x1f7c6cd84c1851a 0x15cc1a185a70a26 0x20e4388804d106e) (w 0xd0e41a82f1051a 0x1346cd84c1106d 0xd0c0db87df05e2 0xbc641a828d1072))) (q (q (w 0xa41a1c10d02b1 0x20dc2b9807d174e 0xbc44218835009a 0x372260c28d1072) (w 0x356c35e86c51a66 0x28b464c8b7f07b2 0xb7c38884dd0766 0x15cc51184c5175e)) (q (w 0x6e441a804d106e 0xbc4421828d1072 0x27b2260c4c10f86 0x12fc06e871b19c6) (w 0x144c0db84ad148e 0x20dc2b984c10fbe 0x20e43888835009a 0xa361788843051a))))) (q (q (q (q (w 0x1adc35a85bb1381 0x16c73642f1821a 0xaf405389dd01a2 0x20d4005883681a3) (w 0x137615380d08983 0x155e2e28c1b03ad 0x30b22cac04d106d 0x5bc0ba8c370282)) (q (w 0x5be146882e8283 0x16ee33d8cd70e09 0x2e24afc25b1591 0x49401440b98ac2) (w 0x112c2bb8ec2824b 0xc0e18180288897 0xa146f98cdb0625 0x160a2b0c3c30792))) (q (q (w 0x2adc47f49a98a6e 0x280e35e8a8c93db 0x26421a8c3510051 0x3a8c1e48c0d04ba) (w 0x1c44246425d86fe 0xc7c11f4991895a 0xe74014431f8476 0x7a60f48028873b)) (q (w 0xa20eec1dd0051 0xc9c01443238646 0xcae1958028864f 0xa2463c8c70051) (w 0xe440144325864a 0xe5e1cb80288723 0xa2194c3290051 0x4a401443218642)))) (q (q (q (w 0x48609080288253 0xa208fc11f0051 0x1b4c0144127824e 0xd3e1a780288da7) (w 0xa20f1c1e30051 0xd1c0144345868a 0xbfe17f8028868f 0xa2180c3010051)) (q (w 0x7940144395872a 0x7ae0f5802883cb 0xd5a0f7c1ef0051 0xc240f843578612) (w 0x7d618481f483e3 0x26924cac9950051 0x26c401449a58612 0x26be4d780289363))) (q (q (w 0xa250ecab10051 0x26fc0144a2794ca 0x28c65538028937f 0xa251bca410051) (w 0x28440144a3f952e 0x290653f80289423 0xe8a521ca810051 0x2cbc01443a38612)) (q (w 0x29265918028948f 0xa2527cb550051 0x313401441f383e6 0x1e1e3c3802894a7) (w 0xa252ccca90051 0x31a40144a6199a6 0x1ca6394802894cb 0xa2533cccb0051))))))))) (q (q (q (q (q (q (q (q (w 0x311c0144a6998a2 0x29fe629802894db 0xa2540cd650051 0x35a40144a8b9aa2) (w 0x2a4e6df8028951b 0xa24d3c9a70051 0x30ec0144a959a4a 0x6fe0df8028952f)) (q (w 0xa23d9c3090f65 0x234c01447478e8e 0x23f647e802891a7 0x163a0afc15f0051) (w 0x704014458f8612 0x223644680288383 0xa23b4c7690051 0x24140144815902a))) (q (q (w 0x296e52d8028920b 0xa24abc9570051 0x21e401449139226 0x8ce119802890f3) (w 0x2521b8c3710051 0x1a3401440958612 0x141628280288d1b 0xa21b3c3670051)) (q (w 0x1a04014405f80be 0x33606680288d03 0xa2075c0eb0051 0xc24344403d807a) (w 0x1a263c680288613 0xa23c6c9c90051 0x2664014499d933a 0x272674880289333)))) (q (q (q (w 0xa2165c2cb0051 0x149c01448419082 0x2a6674680288a4f 0xa2226c44d0051) (w 0x1e9c014485590aa 0x102e20580288f4f 0xa23adc75b0051 0x249401440e581ca)) (q (w 0x265e4cb8028924b 0x2812014c31f0051 0x270218fc3ff1266 0x7c1ffc4eb0d72) (w 0x144c22540218042 0x187416182249267 0x28161ba8e6e9383 0x223c0db8e7d0fd5))) (q (q (w 0x227a54dc1b10e7a 0x6e438b81c114da 0x6dc3f5864d0a9a 0x6c439e888f1ada) (w 0x223644687179536 0x2a2608a8a890631 0x2a6e39e88230fd5 0x1cf43998b97106d)) (q (w 0x2a864478d6d021a 0xecc3268a1110f9 0x35b45508a9a90fb 0x1c5c447871110fa) (w 0x29ec2e7487d8d0e 0x1a5c21b86bf03ee 0x88c1f881c70c8e 0x270454784b50c8a))))) (q (q (q (q (w 0x1a1c161807f14ae 0x23ea322c2170c36 0x85c43e48fb8246 0x21f4446883690fb) (w 0x35b4399873c911b 0x223c43e8837111a 0xd0e04083428e67 0x38fc0bc87eb106e)) (q (w 0x1c4c40a8d6d0e7a 0x223c38b8733114e 0x5fc297825482f3 0x1a9c23285ce84ab) (w 0x4246bf44658cb2 0xecc3888ec68e2f 0x5e444e47338aea 0x21f638a8708902b))) (q (q (w 0x1b1436589430bed 0x107c2bc8e050cfa 0x1fdc48f8bcc8cfb 0x14cc630488d8fde) (w 0xc820f9c1f30642 0xdd4427491f838e 0x23fa0f9c64903e6 0x361c14884810ee2)) (q (w 0xca2148c649101e 0x35a240c301072a 0x26bc0d78293053a 0x1dc652185d08527) (w 0x211202ec6a900b9 0xbac6b8484586f2 0x652175c6490ca2 0x1bd24a1c56f0a9e)))) (q (q (q (w 0xd1c46349c1870e 0x290e18d87ba9423 0x1c0a131c263073d 0x6ea1cfc6e30aee) (w 0x168c2d582d510a2 0x2c9c32e84bf0d46 0x1b142fc8503083e 0x324c3848337049e)) (q (w 0x19cc386871b0dc2 0x5240a587ab0ae6 0x107e01e802c8377 0x21e22d5c12f166d) (w 0x21c0a980f5021a 0x4bc42f8cc10f8e 0x19c42d5882f0292 0x13c0a8894e810f))) (q (q (w 0x21944b18aa3166e 0x217c2eb84f110b6 0x217a0a8c86d0c36 0x5460a8803d0686) (w 0xfac0f08a7d14ed 0x16d436183071b8e 0x21e62518ede8687 0x10d4218853909a6)) (q (w 0x173a52bc4ef09d6 0x295c1f8831d165a 0xd0c6cc81e106c6 0x21a442d8d370cca) (w 0x10240af810d0c36 0x13443258878863b 0x28cc055852509a6 0x1024211831d10ca)))))) (q (q (q (q (q (w 0x15cc434885b1796 0x2ae42f815f021a 0x2ac312894f10c9 0x20bc4f1815f021a) (w 0x217c30d808702a2 0x51c226408790da 0x15cc48840ab983a 0x1db43cb856a82a3)) (q (w 0xd1c17f8a3c863b 0x14b629681968687 0x14422b5c24f0736 0x23aa2c6c50d0b1a) (w 0x192e2b984ad08ce 0x1e5e1fb8b930b11 0x476091811d0885 0x21e6172870f16ed))) (q (q (w 0x195a059c0370165 0xe0c37a8c0d08c2 0x24462a0881491d7 0xf524a7c4251439) (w 0x201a169c70f05a6 0x21840d489291606 0x12ac2af876e9253 0x341a519c5870b06)) (q (w 0x2a342124a3d838e 0xe0c33a89fe94af 0x223a53bc5411312 0xbfc19249119222) (w 0x7ac5184a7b8da6 0x29ec0938425132a 0x231a518c3750da6 0xf0a53dc3c3074a)))) (q (q (q (w 0x295c53d4907920e 0x295c19d4a319462 0x28c443082ff06e2 0x156c0d48cc486e3) (w 0x20543878b7f06d2 0x1f3a1b4c34b0766 0x205643081b31252 0xe3a1f0c34b07c1)) (q (w 0xecc1b48815126a 0xda645388610e1e 0x1f3a1c7caf712a1 0x43444748158ab2) (w 0x201a494c7eb199e 0x1c3c4be89358b36 0x24d6517893492a3 0x24d449489510f9d))) (q (q (w 0xecc3398a7f0fd6 0x23244c24929906e 0x1f3c254853700f6 0x25f40ff85850b06) (w 0x29fc49a859b100e 0xecc38788731146 0x25f440a44a9906e 0x107c49a859b100e)) (q (w 0x1c142ad86db0952 0xecc38789290e12 0x12a644e87eb106e 0x156c44e8b9d111d) (w 0x1c3c0bc84a91912 0x21841b483b3114e 0x19ec55f82a08953 0x12a443c88d3126a))))) (q (q (q (q (w 0x1c3c0bc83b3113a 0xda43f588a710c2 0x1adc0fd88748543 0xc6418981c9039a) (w 0x1c3c1d7890283f7 0x12a603289d886d3 0x1c1240ac70f17b9 0x338452748799246)) (q (w 0x19c452345c78b8e 0x9ce63282729193 0x960c380250631 0x32620c3cc5b03b1) (w 0x210c1d289038e1a 0x20bc4bd84f90786 0x7a419449298ff6 0x7ac19441e9873a))) (q (q (w 0x25460288d3e926b 0x27024eccb9d1069 0x12d445a49c18a9a 0x1fec0d787c3138e) (w 0x18c471385a91382 0x1b6c46d85130fbe 0xf3c5ea86c50d8e 0x11042b988351086)) (q (w 0x42c098875891b7 0x2e543a48be71982 0x20fc0ca87c316d2 0x1b9a4e0c8351062) (w 0x2704373c7fb12f6 0x12fc2d185130fbe 0x15cc417883511b6 0x114c06e48db8bae)))) (q (q (q (w 0x20d2229c5131266 0x1f7c4e086e78dce 0x15cc41785d708a6 0x167c04e87c288a7) (w 0x123624f848d097a 0x2b543a48bbd1981 0x6bc5b487c30216 0x20c441f848d0b52)) (q (w 0x32fa246c8350ae6 0x15cc24687df0a26 0x144c2d687c2891b 0x37424686e71252) (w 0x236c22988430306 0x372229c82f0bae 0x144c0da844b1066 0x144c0da8e65091b))) (q (q (w 0x1fec27c87c30dce 0x142227cc573105e 0x389c36588211cda 0x144c0d585a50c62) (w 0x8c065459f8ae6 0x2da44e384b5151e 0x358439580238f86 0x381c56a87491272)) (q (w 0x20bc41f898b0f86 0x12d404e40cb8fbe 0x23fc216816c813b 0x5dc07a809b02b2) (w 0xe141bc8193032e 0x8c437c409b86ea 0xf2415882bb0d22 0x2e8204dc4a30136))))))) (q (q (q (q (q (q (w 0x26a0bbc8ff163e 0x2a422a8831107e 0x13e4417809d0f86 0x1c3442183cf106a) (w 0x175c14689d91072 0x56412788e28137 0x65c07a812102fe 0x20bc1ba83830326)) (q (w 0x1c2c36388b48327 0x35406c8c9500d2 0xf241e182a7074a 0x1f0c054809b0326) (w 0x32c2d0859d013a 0x20bc222859f0fbe 0x210c1e784f90ae6 0x276441c84530e1a))) (q (q (w 0x2eaa04dc5d7051a 0x9c41e085cd074a 0x330c64a82a704d6 0x27641780d301b2) (w 0x17442e783090b8d 0x25c4de80350062 0x27ac365858c8063 0xc4006805700b6)) (q (w 0xbb448c84fe8063 0xaf42ee80d70cca 0x163201ac5d70812 0x1b2c2d780350ce2) (w 0x7144a385cf0d8a 0x27401acd2f0142 0x15cc2d286310062 0x24e43e181af029e)))) (q (q (q (w 0xf3c36a84f9105e 0x175c229870d1086 0x12f422580dc80af 0x1f0c02b809d8b3a) (w 0x1c34421882f1272 0xd202bc4530bae 0x2740d786d5079e 0xd638685d70c62)) (q (w 0x9ac1388d9f0b9d 0xd406c8cc3032e 0x2742d286310062 0x210c27c8573035e) (w 0x53c2eb84530e1a 0x1c82018c05706ea 0x8c17d872b0cd2 0x8e3e18e07107e))) (q (q (w 0x15c1c283790062 0x1c3442183cf105e 0xe32018c5d708a6 0x1e7436588df0072) (w 0x2e9465e88d51886 0x1a6432389330996 0x12342d28e07093e 0x1f7c28989d70356)) (q (w 0xf3c27c809b0062 0x175c229870d1086 0x20e42b9828d105e 0x2e942d2403593b2) (w 0x144c0d589330492 0x110433140398ae6 0x23943ef85130072 0x175c41a8d6d0ff6))))) (q (q (q (q (w 0x277c6c140398ae6 0x123202bc383021a 0x15c3ef85131316 0x35b43fd81950c62) (w 0xd436980390f86 0x20bc2eb88350ae6 0x16544ec8839051a 0xd641a89d91072)) (q (w 0x7643a08d610785 0x434376831912e6 0xf41c18a89134a 0x16dc41f828d105e) (w 0xe641a88430fbe 0x65a04dc035107a 0x37204ec0a10252 0x19cc38d870d1102))) (q (q (w 0x13441b82470c46 0x276441c80cb906a 0xd441e809b01a7 0xd4069883c8137) (w 0x35e2588dd081a7 0x1fec06e85731315 0xf40a38d6d0ada 0x6d42898833106a)) (q (w 0x210c06b88390327 0x3104260809b106a 0x26e01a883d01a6 0x26c70389710079) (w 0xd441e80d31086 0x29dc01e403582de 0x26e146882f106a 0x1224069c4a30d25)))) (q (q (q (w 0x310434e8363063a 0xd4418883f1086 0x191c04d883509e2 0x8c604d88390196) (w 0x144c3ef810d07fd 0x71c5c8803d1a92 0x8c42e585cd07e2 0x20e441a80350ab6)) (q (w 0x8c62da8d810136 0x1cb215ec5131839 0xe2176c10d1196 0xd42ad82bd0196) (w 0x32e360809b1072 0x2542e642318462 0x6ac3c781230612 0xa3433980390a26))) (q (q (w 0x20e42da80350ab6 0x1fec06582310136 0x25601e88351ada 0x1e3c5128d290b49) (w 0x156c01c8513036a 0x26e04a8623006a 0x15f456a83a510f9 0x108c62181408197)) (q (w 0xe404d8513036a 0x5aa01cc0950c46 0xf1a042c085028a 0x15941e18eb11bee) (w 0x20d4418883f0abe 0xf44178843006a 0x51c28c409b9072 0x17ac19c833f1c8e)))))) (q (q (q (q (q (w 0x26c1d2887d0bd2 0x188c01a855b0072 0x20d201cc28d012a 0x64c1ab409b9ada) (w 0xa3404d87fb0072 0xd7441c4039807a 0x25431188430072 0x3b844a94039906a)) (q (w 0xaf44fd878f19f6 0x32c41c851313ae 0xbec3ef8665028e 0x1fec01c87c311ca) (w 0xa34417803d0136 0x188c42180350ab6 0xe641a80950bf6 0x20c441f855f0191))) (q (q (w 0x20d4146882f0a82 0x15043048eb112ca 0x20d401c883d006a 0x18c204ac0350aca) (w 0x1b4c2e584530e1a 0x1bd437883830c8e 0x25441c828d105e 0x389204dc039107a)) (q (w 0x114c38688430c62 0x11fc04a8839051a 0x122436a85dd0b5e 0xd424d83f1090a) (w 0x32e01c883d0c12 0x13940658e510da5 0x1abc2d783f10136 0x18242ee849b0d6e)))) (q (q (q (w 0x20bc01c883d0daa 0x12142448835051a 0xfcc18e40cb806a 0xe0c3ef8d830eae) (w 0x114c37b86d30a26 0xd42ad8831107e 0x20e4146882f09e2 0xe441e80cb012a)) (q (w 0x6bc5ed4141906a 0x182427c80230062 0x3d42908d1f16ea 0x19d4369875706ea) (w 0x14745d686310a3e 0x1c344218363063a 0x20fc27880cb0282 0xa3441780351062))) (q (q (w 0xe441e80951072 0x275c58b4023906a 0x38401187df186a 0x173c2d781ef0d76) (w 0xfc41fc86470136 0x147c5d6869d0cea 0xc74268851d0a42 0x18c427c83630302)) (q (w 0x32c0a0870d1086 0x20bc04a88390daa 0x13c401c883d051a 0xd441a8831107e) (w 0xd402688988047 0x8e41a8023106e 0x14cc41a87270ff5 0x2aa018c16f0046))))) (q (q (q (q (w 0x3d46cd85130ae6 0x20dc3fd8d6d0062 0x173a018c835009a 0x2eb41c183f103de) (w 0x191c328895b02ee 0x381c17d8a8f0cd2 0x2dd4418883f0f86 0x20d41b180230a66)) (q (w 0xe60f78328806b 0x18c401a8147015d 0x275c3ce847b107a 0x31044218571197a) (w 0x153c06e81510e1a 0x6ac28980230aa2 0x27ec0188a15106e 0x153c06e8a15106e))) (q (q (w 0xd601180310aa2 0x1bd436d86830e05 0x38ca04ac375135e 0x7ac37089230ce2) (w 0x10c4e2409b83de 0x20d441f80f514a6 0x25404d8a4e815f 0x13441b85710da6)) (q (w 0x1f7c1dd89a5015e 0x15442a780dd08f6 0x8c2cb8533106a 0x35ca04ac031006a) (w 0xe7437a86db0d06 0x7bc5278375135e 0x26943698d490f3a 0x20d401185330fbe)))) (q (q (q (w 0x10845eb40cb8776 0x15c405780950196 0x37423d804d106e 0xc44d285510a9e) (w 0xd43ef80230a66 0x316a018c8350776 0xac0ec84d107e6 0x43439684e909de)) (q (w 0xc6018816e806b 0x195c2c082b102c5 0x1c843b587a90942 0x17ec0ec87410e96) (w 0x29dc52a89cb1216 0x86c35886dd0dbe 0x262408a83830b6e 0x2543598c90812b))) (q (q (w 0x20bc04ac3830436 0x20d4418883f051a 0xc441c80230a66 0x2162065c03d015f) (w 0x3762aa8d2f08da 0x3862af85650191 0x20d4418883f1d62 0x172a0a0c9d90a66)) (q (w 0x1b146f3847308da 0x1a1c38a863117aa 0x273c4ec855b0282 0x154c1dd80cb107a) (w 0x20e405786d30046 0x2712011c16f0062 0x264c19440318106 0x242c53589fe815f)))))))) (q (q (q (q (q (q (w 0xca2065c5410706 0x9c42b414181ea 0x171435a82f103ae 0x102429241638b7e) (w 0x58c2d7829b0be2 0x45418f41638b7e 0x8c324883a8327 0x20d44a488828463)) (q (w 0x2aa184c0231076 0x19940d2431d8a26 0x25cc2ab81630e82 0x15cc18e87df06c6) (w 0x1a1c3198831107e 0x2ba441e828d105e 0x215c01380f50d5e 0x8c42e285bf0d6a))) (q (q (w 0x20ec30888351292 0x20e20b1c3090046 0x20ec41a8163179e 0x126c58341638046) (w 0x9c0eb87410ed6 0x194c2778589070a 0x2c742a080cb13fe 0x20fc146882f1b4e)) (q (w 0x8c41d89491062 0x8c6d341a5906a 0x20ec32988348463 0x22245fd43098046) (w 0x148c2d9819b0216 0x55400f86aa8337 0x1d140c8431d89d6 0xc7408581d70d56)))) (q (q (q (w 0xc24418883f0336 0x148c13385b117e2 0x25244f388350462 0x646011883b0daa) (w 0x4340c986ab09d5 0x20d4418883f0322 0x20ec2d883091292 0x26ca0c8c2310046)) (q (w 0x2e2c273419389c2 0x37b4187830d0326 0x13ac26683428327 0x10fc3a58c07004e) (w 0x1f7c289819318ba 0x279c2918bf10322 0x20fc2eb85b10daa 0x20ec4a488351062))) (q (q (w 0x8c40d288390046 0x107429241918612 0x1e046038001003e 0x134421f876d0e96) (w 0x14920c9c6b51a0e 0x5d20cdc43908fa 0x144c092831d922a 0x75c14d87df0356)) (q (w 0x64c0cd8069003e 0x1ad468385bf04ce 0x13c441a8831107e 0x20e4011883b1292) (w 0x8c40c88309034a 0x6ac289831c8327 0x20c4603829b0fbe 0x69441c80271292))))) (q (q (q (q (w 0x8c41d885701ea 0xc7603488350462 0xa6c19089150fbd 0x1de45c681d706ea) (w 0x20c418e86af0b72 0x3d40e380271292 0x8c41d819310ae 0x1de214dc8350462)) (q (w 0x1d2c60381d70d5e 0x317414d819b087e 0x2524418883f004e 0x20ec0c988570612) (w 0x75e41a82310046 0x140278cc1022d 0x27a439b8783083a 0x3141e4429b9b12))) (q (q (w 0xa6c000841c818b 0x29e425c80c50a4a 0x36243b687830f26 0xcdc68640c598ba) (w 0x19cc46e87090bf2 0xa6e20485730e1a 0x349c25282190f85 0x16bc3cb80c50536)) (q (w 0x139c29981d70b86 0x20c441f819310ae 0x25242788181106a 0x58c42180231076) (w 0x20f418481a51072 0x169a062c2310322 0x6ac28985730e1a 0x360c4da87df0a66)))) (q (q (q (w 0x20ec4a488350706 0x20e40b188430046 0x13ba062c0c5034a 0x3140b741638dde) (w 0x5be41a8595018b 0x20dc0b781671071 0x26d2062c835018a 0x1fec146897b0a9a)) (q (w 0x8c41d8949018a 0x18842984023906a 0x5be1aa8022818b 0x11e02380510a49) (w 0x1e42028c0d70fd1 0xe0c4d64191956e 0x57c0a580cc8327 0x25ac011415f920a))) (q (q (w 0x1f6c343819302be 0xecc3f187ef19de 0x1fa400587eb074a 0x57c68b803c82bf) (w 0x57e1d987e3074a 0x177c2ee82b112a1 0xff434d880f0d2a 0x27c455b87e90d3a)) (q (w 0xc3f785b10c92 0x6963f186d50fe6 0x1a4c15884a311fd 0x1fcc001869b0d2a) (w 0x7060e0802283af 0x242c6c3821986ea 0x75c2a484570df2 0xc42118cab70d3a)))))) (q (q (q (q (w 0x181c1fc86b703b2 0x1d1413f8375073a 0x1ef43ac81e1014e 0xb14158845b0046) (w 0x1fcc34b8ce5054e 0x96c34d86470b6e 0xf1c3f1428d8006 0x37ba14dc3a50766)) (q (w 0xc261bc8b7509ca 0xdd4146843d02ed 0x29c13f839d0612 0x1a4401187bd03c2) (w 0xa9c16082c50562 0x8c4323864f0536 0x1f8c36a87f30006 0x96c0af87f1034a))) (q (q (w 0xc420bbc3b31246 0x20c0ec8419184a 0x13b2118c745022a 0xde4377869b09a2) (w 0x3d40118d9719ca 0x1e1c4d78329068a 0x345c17f86d303d6 0x193c3f4825b0006)) (q (w 0x26bc37780ae851b 0xf0417f86d303d6 0x1f8c146869116ce 0x96c0af87f1034a) (w 0xe941d983b91246 0x13b2146c7e902ee 0xbfc36981eb0282 0x1be448586b106ea)))) (q (q (q (w 0x1a740eb85490de2 0x1fa40bb828d156e 0x57c3f881a50fc6 0x5061d9892304b6) (w 0xe940a08cef0fb5 0x50630d83b30fc6 0x57e57686210045 0x57e0af86150fdd)) (q (w 0x38ba0bbc3751481 0x57e0a087f702be 0x15d40d2c53312fd 0x23f405f82a3032e) (w 0x1c344ee80d900aa 0x1f6c05384c5035e 0xa6e76e8a32851b 0xa5614a8edd1cb1))) (q (q (w 0x1fa4480800b0fd5 0x1f6c1a2890511fa 0x150414d431185fe 0x1fcc00187e90537) (w 0xa341e387ed1746 0x8c65b87bd05aa 0xf0c188837506f2 0x1f8c1d287f319de)) (w 0x248c1db83b90766 0x345c0a087f702be 0x57e1d987e3074a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,548888),(4,1777731),(5,6980034645),(7,8301958159064376705157),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(16,3136185197056112009221),(17,1376296),(18,2213847995570060427269),(20,70124191552762044386181172),(22,1026874044844417049),(23,7674638256168252850309),(24,982956431121395484359301439494),(25,876630),(26,17614299412917160263183961939352289305),(28,73752924452052735045443636),(30,15504023604),(31,477434892520013849),(32,468412297619251205),(35,55531041775623),(37,59379332644893),(38,15100207189),(40,684609272277614616),(43,8560320621249506484249),(46,554003234286264358),(47,8560329707620578394164),(48,72846562326921515114274992),(65,14647097636781151133702),(66,64986551926765506207555719),(67,72544072586067930838990873),(73,4501537032622733172755),(74,4644934271844406737108775775674408),(76,72542633411228370127364134),(77,77379702077554002534637620),(78,66497856775238581174181940),(79,1040437073750261812),(85,8191327264454321799220),(86,1085494517749522601),(87,604171565252566992884712636468),(89,918828893057712269),(90,918838238302544004),(92,6510272591),(96,8560329705974331129990),(97,4353900032388126400519),(98,26391030841351),(99,141300197097568),(100,18611342133929470703538687547902804033),(101,454916894383153205),(102,1080950232232017972),(103,105015374389413),(104,69520577224711166858862737),(105,508967238281003087),(107,62128917299285),(110,8265136748854041116820),(112,18611342133929470888028653979716567105),(114,455606668881778272993794498612),(115,104465551245351),(116,29319845731931171890667580),(117,69217939977452939333476404),(118,6936696433976968110220),(119,132506655170753),(120,105563585937469),(121,1080981565830135893),(127,144297005506052078873583234400004669120530),(129,22541934731269),(136,4353900032386247565359),(140,25388475337673277540712452),(142,923324245542609030),(143,84122639949876),(144,86321663205428),(146,86321931657268),(147,84122639835188),(148,86321663090740),(149,110620845033842073299173446),(150,77380144799411771899355281),(152,1787965337627713540),(153,1080947480969158676),(157,1787993929561071620),(160,105013561925656),(166,9999556633),(168,9445746394417134690464),(175,12819038232),(176,702644009537273884),(177,490939093191467028),(178,277330609171531660675758178369),(179,6510272597),(182,468430990793515055),(183,106115288473640),(187,1022418281489211444),(188,123709421002838),(193,1153053461439013079),(194,1085495068847775951),(195,17614299407963284412071133995791065092),(197,436882151150092300),(200,2474721398733659951458205802283052),(201,4169432590550647185461),(202,8892344075504718160017),(205,3837377677628497494024),(206,548905),(208,60480052568102),(209,51681207427091),(210,77380144857958567122698416),(221,596756922703639249988718092352),(223,6789068413999151546420),(224,125906698272808),(225,15101288641),(226,16108069005),(229,463926289976598566),(233,62129185398829),(234,468429890140741637),(235,206910456624128807578148903796002357870616),(236,10773348923201055662084),(237,10773348927599370608644),(238,95119098552372),(241,92919806599220),(242,125905424130100),(244,73751042816591677388529716),(245,125905692565556),(247,125905155432500),(248,774711505958502453),(249,310368094283639933425525547535217403002916),(250,1026913085091250229),(252,2150190460839210870385625769623570),(253,160632054682316357338941100557657071321094),(255,67076719624269),(256,727940178934465571109608914953),(268,125898175447080),(269,67076719550524),(275,436895897461628953),(276,51682885550105),(278,508963389520125993),(279,90717293437029),(280,297081448611686526674437826362991532498374065926766613),(281,7121289979352054923316),(282,968378385838686361),(289,8892375604548789969060),(291,1085494519158989007),(292,1103503968993730758),(293,1436706559140151340),(296,1099002567986626732),(298,9445813956106180059282),(299,4353900032388126728239),(300,12483674284),(302,4362510381),(303,6174416941),(305,468429893160804397),(308,436895897126084633),(313,35667222852299280850976793),(316,6510272541),(317,4949482416688577880360226479358100),(318,15906668685),(323,127004935659667),(328,153825244228829025491736873224252082716713),(329,557135888794662531743066685492),(330,32040113230447832239292460),(331,62871743399174749788635270),(333,1824016129711579202),(336,117655261069376),(337,16040190086),(338,262471096758649569837196713990),(342,18777495606162463640568100099518201897),(347,46733270949913),(348,32039855016569794759639046),(350,1013431976379170969),(357,8449464570853513150516),(361,8892199942722308997295),(372,619027447788554420687454470192),(373,279807396018051421767414882308),(374,490939092184629273),(376,454917993894682649),(377,57181383336013),(381,508967238012248081),(382,1085473623807041588),(383,1466420),(384,12550823988),(385,12013690932),(388,382843905840209973),(395,414364154623983636),(397,7969961797884849471620),(400,846777896022474804),(401,9002857885867223318580),(402,9002857885867223187508),(403,9002839868169239298100),(404,9002857882567748780084),(405,828757449729155124),(406,132506252058729),(408,414377898989232148),(409,130300315705397),(410,999917328065257639),(418,12416524340),(419,12416393268),(423,106115288604724),(424,106115288473652),(425,262468980437430407245248929817),(427,864792844556238901),(428,1013428127752830999),(430,7584096341),(431,67102393305367561158582342),(432,1085491218207932573),(433,7583998029),(435,8449626711987856973876),(436,8892199941622528835753),(438,138001394286764),(439,62129185660988),(440,8449572657244570042420),(441,7121289987050045800602),(443,382841706414252057),(446,6174498845),(448,35738289086493),(455,2150185507567564412943017328033796),(456,106115557187636),(457,10884056434532395089986),(458,103916399468596),(459,106115557072948),(460,106115556941876),(462,103915459944500),(463,140753462059223),(464,4353900032388126547975),(465,103915594154037),(470,5704802357),(471,12953575596),(472,1040437629144154287),(479,106115557081140),(485,1040432680938971271),(486,1013432526067826774),(488,72543851211628247509049364),(495,80273342496835),(496,77380144821913825104593049),(498,292188005336918517022053285892),(500,108311694327940),(501,109411205955716),(502,116008275722372),(503,124804368744580),(506,147019596890410258641206522568857751076910),(512,11953940565911115702276),(514,13691822212),(515,15302434948),(517,1085494519158644788),(521,57180846399558),(523,4169432591651232735311),(525,262474421489161483201370275844),(527,1040384843726528537),(530,84122774044758),(531,126457663250566),(537,1013429777288773836),(543,15053020595190753755202),(545,112709740839044),(547,140752388317374),(548,113809252466820),(549,126458535805143),(550,950343644082241588),(551,120406322233476),(552,71939609680768615469858967),(558,80273342496881),(562,77380144830940816575168676),(567,7121222419309793493125),(568,8117414155484079988869),(571,152464945569214884058285737180897210474514),(576,9002853371271070253108),(577,468396903785209861),(583,436896998315434009),(585,1126017567943016582),(586,131956026753228),(587,901254202544546668358113001492),(590,1787965337627672585),(596,109414159106183),(598,1013428127618572441),(599,123314603042287727034343490),(603,56631627399206),(611,83016684904473),(612,1012666085185398941849200246788),(622,69520577211193220949745713),(634,51682885550102),(637,118210453250100),(638,2150165698411241641351949769031684),(642,1098979474215698484),(657,468430992873914404),(658,55531042029576),(659,1044961020584730676),(660,1126032413497737409),(661,4949492321115697447272464794386473),(662,56826376431345253139759244),(663,122608030015634),(666,6510305365),(669,35667148993257142550298631),(670,1013429776952729684),(671,62128917225549),(673,12953116724),(677,468400752277233669),(684,6510329873),(686,531478088451285014),(688,2150158270771006118245676798615572),(693,58337054090517623159799948),(701,468430991934496847),(708,468429892758446116),(709,8412580072307189784617),(711,8855121764102300934165),(712,126454307037212),(713,31435871780660139377500169),(716,619039843300095640392799936662),(717,53329870954521),(725,10133774361),(733,9445858998153123594415),(740,83018832584729),(743,1062977070777794724),(745,1080949679992774709),(746,1071984270166614182),(748,12819341489),(752,2150158272886810824055760099852332),(754,477434892519907353),(755,968378385436033177),(758,1080990365681115221),(769,217709476847662),(771,531486885349703759),(777,140753931976926),(780,277330609060819664437764235289),(783,32038969482772366670110724),(790,828760198037905456),(791,8276203598841108847657971733774353),(794,17614238560735380151424584671998345233),(797,13429734148748914237484),(799,47831507476487),(800,6107603004),(801,2150158270771006118241827769647143),(802,125901665017873),(805,8302007728900069138585),(806,12953526324),(809,6778691661),(811,13429734148748914294828),(816,131957301805228),(823,1648379043718479918),(824,131955824976004),(826,70126146529278156947759125),(827,8892375605650314879142),(830,127558852731087),(832,8892375604550803234868),(834,1080995317645107374),(836,869292596161462324),(838,72846340961489029965357108),(845,279808000370424893023302664236),(846,7248502869),(872,8892371100945806835844),(873,16443547700),(880,1153054010859249836),(886,67626206666772),(891,9445836474106733330647),(895,69521647351997886754103337),(896,15436791927),(907,238718270792998917),(908,9002857885867223064628),(909,132506655138011),(910,1787965337157812228),(911,1076464776895651990),(912,1751958533056086060),(913,1823994134176776196),(914,1842008532686258180),(916,689132665597231156),(918,414377898519330841),(919,102816686637222),(920,3318031),(921,1013428677307277472),(924,1044961014946766885),(925,3318037),(926,123709420699676),(927,106114818818201),(929,3219749),(930,3252517),(931,9445768899767733321780),(932,4362444817),(933,3350821),(934,9261337509272361509036),(935,3252519),(936,126458938441830),(937,8264848494286016135264),(938,1769972931565568044),(939,6376087612),(940,1783483730447679532),(941,9445602261633181294644),(942,1819512527466643500),(943,1842030525603495980),(946,1085495069048881318),(948,1153027618821636148),(949,14352044320389790793794),(950,14499618272979467206722),(951,14942340130748496445506),(952,604184865318294815094921658420),(953,8892357587952733921380),(954,132506050895924),(955,10773348927599370608649),(957,72845898136035275568423069),(958,3252549),(959,8486502191235264528531),(961,3252551),(962,1035953273653952599),(964,1040437629144105110),(965,14610298737421724516418),(966,101166211055668),(967,72544072572557683256926340),(970,9003056068993060470933),(972,80273342496875),(973,64877025181703),(975,1026900988382969956),(976,80273342496852),(979,5192893603971444587754761239969844),(981,864771401797632064),(983,262468980437430415491586138137),(984,123709420994624),(985,8264825944947502260245),(987,963850593599782998),(988,1035908187637710950),(989,684627416702812184),(992,8301958157414907936913),(994,123152282419287),(996,255041944664605417660546752534),(997,657604719426961424),(1002,29140413816857),(1003,727940178934488086356751859717),(1006,123159664459872),(1008,10469777502),(1010,486445941139456085),(1011,1008886589873487968),(1018,8412399899736201928725),(1020,62129185497105),(1022,8855121764103106338869),(1025,62126970707985),(1032,8302030241949530955840),(1034,1126032410947338415),(1035,454910296977645593),(1036,59377990410291),(1037,140752589643966),(1038,62129185718357),(1039,4058752127208035762198),(1040,1013428677844287623),(1041,123708011421849),(1042,7933045790086737395783),(1043,118210453455001),(1044,62129320009813),(1045,109407246131222),(1046,9445746394416463192209),(1056,69822255173696624142237748),(1058,1842030526073380910),(1059,486424497910882324),(1060,1080987618580562077),(1061,5192853998655858959553049280380956),(1062,62871263752303636082950277),(1063,508963939275997220),(1064,1013431426018943109),(1065,8412152193509017067545),(1066,671110017394835484),(1070,140753663410348),(1077,1315893708569132548068715563213403113769811972),(1080,3837377668281373466665),(1082,2150098844208105591415719610859524),(1084,140754267521196),(1088,77380144857964065217847501),(1089,508962288934879285),(1090,3984965149812209393700),(1091,101167016542358),(1092,14942245541958624911366),(1094,8855464059663072854040),(1106,963856092365488181),(1111,382835108136296470),(1115,131948576833633),(1117,262470492037476332790977060868),(1118,58336611337101117405700117),(1121,8264843990133075779605),(1122,56631157776466),(1123,104465953898548),(1124,8855405535416093278260),(1126,6383316631413488566420),(1127,59379802611780),(1128,382838957635182617),(1129,106115557040180),(1131,56631157776406),(1132,46732801155094),(1134,140753462083795),(1135,66498963579883003948712076),(1136,26391030824985),(1139,727944410248868922977430323240),(1140,4353927054535982620742),(1141,110016751094943378238251052),(1142,79170474680329),(1143,101715093749800),(1144,101709120864280),(1145,1153048513301045438),(1146,968378385436033159),(1147,1035953273654026336),(1148,4353900032386247680047),(1149,59243416400322270162124933),(1150,5608481308422950846488),(1151,262470492037476332793191841836),(1153,132506252337342),(1155,828760198037905468),(1156,47832312815641),(1157,59379802447925),(1158,1153027620096901280),(1159,277329702366427932968436203586),(1160,117660696944726),(1161,604170356326697834260248109108),(1162,101715093651496),(1163,833251703238492188),(1164,105015844151461),(1165,58337681405931764137042065),(1166,103910359081028),(1167,846777894947946533),(1168,1071984270166769833),(1169,1564844),(1170,55614425079957168006398004),(1171,725163659089313856),(1173,72846340790327503502999688),(1174,114905944981512),(1175,9445746397715736666272),(1176,116010826121366),(1177,1035951624051941529),(1178,73752924452052736723288116),(1179,9224412491528900444350),(1181,65288783381671362859958405),(1182,648564530192195625),(1183,9445818464106941096017),(1184,83572547723273),(1185,1085491219952541841),(1186,2150190453584585897409895756611588),(1187,73753330478608783041462468),(1189,8302030241950000717958),(1190,869283249036984348),(1191,869278849581105204),(1192,32039153918680209994088487),(1194,3837377660034230853670),(1195,6789185535630768283700),(1196,54431530385428),(1197,34156176199688194714189870),(1198,2150185501824687082370019671310342),(1199,1153054010657718317),(1200,138004750196908),(1201,1026926273861558336),(1202,7584096348),(1203,132506722296001),(1204,9445818464106941382829),(1206,727944410248868925175312482310),(1207,16845750444),(1208,4362510384),(1209,67077793128493),(1210,8117414155484147056661),(1211,8892375605649107067056),(1212,55531511914578),(1214,77380144655278989489971345),(1216,414377898519330836),(1217,8275500448898905409603325349347372),(1218,22541666271249),(1219,963875883843239997),(1220,50581897388052),(1221,68010268698602297154052241),(1222,10133643284),(1223,2211045120615058287353740191547438),(1224,8302007728900203356313),(1226,1098981675520786484),(1227,828724460621832244),(1228,896317491185360948),(1229,508960088904769543),(1230,1130504672546816052),(1231,463926291520200745),(1232,72241841117653475872006294),(1233,414377899324776473),(1235,94568268873780),(1236,6510329947),(1237,508966138500735024),(1238,4169432590550647144501),(1239,103915527053364),(1240,7084401000295847854108),(1241,6174695484),(1242,50583239688252),(1243,18777536198221792527885992874081648684),(1244,73753035317191154129543332),(1245,382843355278901268),(1247,9002839868169843277876),(1249,71333560125763489279221905),(1250,3911124121526621863942),(1252,828717862478053405),(1254,589329282504707858800415850583),(1256,14966071388),(1257,119687567288493311418531906),(1258,9999425558),(1259,123709487784083),(1261,454892702174330888),(1264,50581561843732),(1265,1040437078246555688),(1266,77379554490087314971811993),(1268,2271892347914966736099684710367248),(1269,73753330478608783041462404),(1270,2190762707686417882119096800493612),(1271,67077793030189),(1273,72240992355726661814173829),(1274,4362444841),(1275,35738154770449),(1276,43985163067417),(1277,1040455223410811033),(1278,15089914069593136472110),(1279,53332018757692),(1280,4362469405),(1281,1130533264211607716),(1282,103910023536660),(1283,9445818464106941358256),(1284,13825794191),(1285,508933148923707417),(1286,468400752277372953),(1287,3837386660635610390535),(1288,104463873523764),(1289,508960090381541455),(1291,1044962122512515238),(1292,66497856833787026402869393),(1293,8523413684433733386406),(1294,12953239604),(1295,4868350302091661362178905274310806),(1296,8523409190731657134287),(1297,8892344075504718184593),(1299,846777894210412596),(1300,1013398437112578076),(1301,14905478176593689428021),(1302,137454054727873),(1303,106115557081245),(1306,109413756452999),(1307,604180027954728311956192665652),(1308,4353900032387120152614),(1309,131951194325124),(1310,743151119899574357),(1311,8449437545956878884916),(1313,7969961794035753451544),(1314,9445818439364708139165),(1316,1098984424568291380),(1317,67077793423420),(1318,725165861937774608),(1320,6789203516490414538839),(1322,50581561843748),(1324,8449478083852492767284),(1325,73752740007113499922038812),(1326,104465953087511),(1327,531472589483352083),(1328,968358592548855860),(1329,106115221569702),(1330,8449437545957482864692),(1331,1031425480744665140),(1332,554661821366919902792569225268),(1334,828717862948085812),(1335,47834460299284),(1336,56630687973398),(1337,4362584123),(1338,1044962122310688903),(1339,8560320627847918526517),(1340,98531291680774055686422596),(1344,1098981674514153524),(1345,1153058956312453295),(1346,56630687506451),(1347,1013428677844189334),(1348,46733271146501),(1349,96217536315444),(1350,125904350126132),(1351,62129655119889),(1352,131956697014313),(1353,828717863283630132),(1354,8301904131261742612532),(1355,91269733990452),(1356,7895895596213285339188),(1358,1013428677844287638),(1359,896317492863058052),(1361,38487470710809),(1364,72846082459336082153635976),(1365,495453140528414807),(1366,56631627538470),(1367,8855121781692070961176),(1369,132506654875825),(1370,1080943081043664937),(1371,7248289851),(1372,1080947483116970008),(1374,46734747541533),(1375,140753461821619),(1380,1153054010657718444),(1381,1035913683047817277),(1382,6510329885),(1383,9445818463007362384041),(1384,29139809804293),(1385,14942340133497879494722),(1389,60480052568151),(1390,1026940575633997924),(1392,1085494516138713224),(1394,941349636483694696),(1396,486445941273698389),(1397,132506655146153),(1399,454896551270432809),(1400,9445602261634255134873),(1402,486445941139406884),(1405,46731190542344),(1406,207993875794555023565875363844),(1408,1085491219684073617),(1410,382843355748802580),(1412,106115355779217),(1414,6510313563),(1415,77380476295804113891409942),(1416,62126769537065),(1418,54432000286740),(1423,262471398990104467996261335084),(1424,5704458259),(1428,6174507067),(1429,277331515939669825596911108140),(1432,1787975785739788313),(1433,262473513872351464558688509956),(1434,77378373745327715944538272),(1435,2751668246),(1436,106114013405334),(1437,125351909720131),(1439,876604),(1440,262463238002884740209226858500),(1441,869298094524989600),(1443,6510215247),(1444,77380476683121928182579222),(1445,123314603042287727034359874),(1447,77378373727307819205763225),(1451,531476438914899987),(1452,2271899778577775274351287710793772),(1453,277330607695589446404865884176),(1454,722987208486467894123423760388),(1456,52231164887063),(1458,46731995848709),(1459,35738289086512),(1461,53332153114644),(1462,1783483730917580844),(1464,4353900032388127006799),(1466,6174548027),(1471,1085494518689046718),(1472,4353900032388327727111),(1473,120410953269398),(1474,8892199942722308931744),(1476,468418346409599001),(1477,35667333523754324494532645),(1479,454910295635566617),(1482,532539),(1483,2751668244),(1484,9445818460806795624557),(1486,6510329941),(1487,14966071381),(1489,14905446628855839596585),(1493,130857119236286),(1495,132506050896044),(1496,468429891281559557),(1497,999917878961684551),(1499,132506655170726),(1500,896271855747670041),(1501,508963939276161072),(1502,262463238002884740209696759812),(1503,132504104681649),(1504,106114818711702),(1505,79171347447889),(1507,999917328870326343),(1508,554663031657996733410490482782),(1511,62129185759317),(1513,4362469421),(1514,9445858997602965242062),(1517,66498484090639526938181777),(1521,57181114851396),(1524,46734747344921),(1525,4353900032388328071215),(1526,57181383442509),(1527,753731),(1528,4353900032388126859332),(1529,97926828761958442332684358),(1530,127005942497455),(1531,1044962122311327879),(1532,16108011625),(1535,468427692258238472),(1537,10469777501),(1539,722988418740655753939327975428),(1541,67102393219790921095675942),(1542,67077457584181),(1543,131407076188294),(1545,119859250946199),(1549,4169432590549506334773),(1551,53332153090070),(1553,7584096350),(1555,6510313559),(1556,62128917282833),(1557,869295894830612630),(1559,4353927054535982596175),(1561,6510313489),(1562,15717068780756244143063044),(1564,1026943871617933408),(1566,468430992404308006),(1570,6510272592),(1572,83722024154955344087973954),(1573,55616491367525793297211525),(1575,1080995317645303982),(1578,1080989269927731296),(1579,19608263106005427629073704767505768452),(1582,6107603012),(1583,1153043562747019436),(1586,64877293658137),(1590,55531511914516),(1591,160630559239959005243519546030396255813636),(1592,6510305367),(1593,7584096333),(1595,67707741933633084106915988),(1597,1013431976379072665),(1598,9003096602489420095684),(1599,46731190542358),(1601,6510256195),(1606,7584096343),(1607,16107995241),(1609,1153058959735447774),(1610,131957436235919),(1616,418870503634346005),(1618,72846562344937562689806512),(1619,8264830478786988376160),(1623,5608458773933347864617),(1626,77380144857964063606808745),(1627,35738288988177),(1632,1677901841),(1636,1130525566757953671),(1639,22541666254865),(1642,9445746396616225120464),(1647,140751515803838),(1650,4169459613797343305769),(1652,35737685082148),(1653,72845344589573134576918664),(1655,4362584093),(1657,128108541542441),(1658,9445818460806795878576),(1660,69521425955105635693084806),(1661,120411020517526),(1664,123709488152729),(1668,101166211055763),(1669,68010120926460533521105029),(1670,1013428127752831126),(1671,77380144799411770892746909),(1673,62126769479721),(1674,508963937866604583),(1675,4362584117),(1676,12818325557),(1677,292763115857453076),(1680,20273120537384713750988959751904575532),(1684,1013429776952729733),(1685,5838675976),(1686,6510329933),(1687,1613965),(1688,4353900032388126523399),(1690,8781695141205238923414),(1692,66498963705999737574629509),(1694,2292182176090692842454464659079174),(1697,1008926177124515936),(1698,127558852845743),(1699,8892393620597372362928),(1700,122060287959187),(1701,508942495577907241),(1702,85765463941141),(1705,118209849376915),(1706,968389931314954393),(1711,5838675988),(1712,1751958533525987372),(1713,6778740821),(1718,5704687645),(1719,1677885457),(1721,137454927200428),(1723,132506655170758),(1724,53332018872340),(1729,382843355748802585),(1730,35738154827823),(1732,14610298739071461736514),(1733,968375086901149849),(1734,7969822190145161552008),(1736,53332018855965),(1737,382835107062530056),(1738,12885778485),(1740,97868078956694),(1742,15089945617330784911409),(1744,1035951070872674400),(1746,3837138962656239230993),(1748,55616491367525793297137797),(1749,3959857188),(1751,7969961814928219381896),(1752,124807321944214),(1755,5838807065),(1756,468400752277356569),(1757,11878801461),(1758,896278455032389712),(1760,8191327264456402321558),(1762,15436906601),(1764,2150098845719447346883892655210500),(1766,134702926594214),(1770,10773132750418941878293),(1771,2150190453584401461496005454520324),(1772,32039854985043497655476272),(1773,12819243073),(1774,1000287592114022582987576885273),(1776,62871263900930670324727948),(1777,126457663250599),(1778,531484135765237830),(1781,508942496182009901),(1783,32989308690452),(1784,292766964685053972),(1785,35737685041172),(1786,18777495598732707710884520403124232236),(1791,123160269340877),(1792,7674732831760427630725),(1794,1044962122311327951),(1798,116011228922022),(1800,29139004497928),(1803,495453140528382039),(1804,122601385541654),(1805,118210721669252),(1806,35738289037353),(1807,4353900032388328333391),(1808,9445602264932789985425),(1812,604187283280763150677002821838),(1815,126454038601752),(1816,8264902537481343279200),(1817,9445813951710079991958),(1820,1677901829),(1823,1085491218207711385),(1824,32039928803546090067664916),(1826,17614137148688570892724093505833017390),(1827,999917878962077875),(1828,657599221734318173),(1829,117660629925952),(1831,279807395686100108130711355421),(1834,77379554359468630516023453),(1835,963853893275656326),(1839,2150158270771006118244577152737324),(1843,50583239294995),(1845,633898146381248673390049542278),(1848,53332488618063),(1850,7584014421),(1851,59380138156052),(1855,46733270949908),(1857,140753462083777),(1865,14499438108649850052614),(1866,454914143926263849),(1868,794701),(1870,508942496181952553),(1872,67103316034376716024881177),(1877,8892375605650248040624),(1880,6510256205),(1883,46731995881497),(1884,15089819494548301291526),(1890,77378373754329416970010781),(1896,262470492295739762522475274265),(1901,1085494519158980814),(1902,794703),(1904,1013422626637553797),(1907,1071978769857052838),(1908,84122774044756),(1909,8892402627247877898409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7340fd89451a61 0x1ab435b82f705f2 0x7ee30683130632 0x30d2146c60115d1) (w 0x10e4218801d0092 0xb744b782e8803b 0xf4c3f682a705a2 0x6b43fb83b31092)) (q (w 0x1f6c6b687e88093 0xb561aa892a85a3 0x65a174c7fd10d9 0x144c42540dd81ba) (w 0x49c48881be8623 0xdc444f82a1129e 0xeec18ec86106a2 0x9061208022863f))) (q (q (w 0x1ee4011868d0f3d 0x17ec30486210c2a 0x5ec1b943379476 0xd0e0f2802282f7) (w 0xd5608f8303064d 0x271218fc4fb063d 0x2f0c2c343738942 0x51c545438d8366)) (q (w 0x2a7c2268510879f 0x3400982ff068e 0x185c0054013828a 0xc920a2c79f0f42) (w 0x6fa1f9c6bd0d92 0x2244449889b1806 0xff66018c2687f3 0xfe61fc800b18aa)))) (q (q (q (w 0x170409786b5183d 0x183c32481f314d2 0xc7c27881c706a2 0x323c00541f38352) (w 0x7cc3e243ff9126 0x226a0f9c31f0c1e 0xffc0f988b11526 0x8cc54a81a905fa)) (q (w 0xc7c1a883250da6 0xda60ee836883e7 0x30e21fec3fd063d 0x22c4448800b06d2) (w 0xda618f835107fa 0x7cc1b4868707f1 0x1b4c1198a95063e 0xf520f9c351064a))) (q (q (w 0xff61d782591506 0x6a41fe81eb06d1 0xfcc34382fd0e1e 0xc041198a9506a2) (w 0x9e4409436983e6 0x7ac1fc42799162 0xffe30e87c487fb 0x2a541b48a5907f1)) (q (w 0x22421fcc351063e 0x2a5430e800b0fc2 0x10661fc8023063e 0xebc385855b04f2) (w 0xd441f9831f07fa 0x10761b48233152a 0x6344668b090165 0x1bf46ff852f07a6))))) (q (q (q (q (w 0x9d42b540b3966a 0x6a4059870b075e 0xd441f9831f09e2 0xc0c1808233152a) (w 0x2242059c41d03e6 0x9e420c83038ac6 0xf4c0d483f90bda 0xd4412c867f0532)) (q (w 0x7cc180831f152a 0xff213cc0b306d2 0x9e413583d30352 0x8cc54a8351063e) (w 0x2d3c1fe426b86d2 0xebc1da89190df6 0xc041b480b304d6 0xd4418f8a9503e6))) (q (q (w 0x187400540b38466 0x1be45098e4e83e7 0x192445442338a8e 0x9ae1618645151e) (w 0x17ec6d0852711ed 0x22441df83b10016 0xbfc0598351063e 0xa6646980b284f3)) (q (w 0x8cc44d838d05f9 0xc40283bf0502 0x300c18f8375029e 0x2a119c0b30732) (w 0x8c11982c38c42 0x8ce18f82790532 0x9e638887690e8d 0x8cc0db83bf0762)))) (q (q (q (w 0x2ce1a880b305fe 0x1ca2119c6050015 0x2a14cc0b30a86 0xa6618f82990c12) (w 0xa40f2820d1165 0xa6405982e505aa 0x17c64740298112 0xcdc011802917f2)) (q (w 0x47c09386150c42 0x8a014c5fb0166 0xbfc1e5405f8112 0xc7c014800a8113) (w 0x1ca404488948053 0xa6405983510052 0x36424880be8053 0x6cc12682dd08de))) (q (q (w 0x196c35140b38116 0x6ce11e8022817f 0x3b6c559848b0d49 0x188c3878d770ce6) (w 0x188c5038d4283cb 0x1b14294420d848e 0x350c11ec5791c0a 0x2b3c056862708d2)) (q (w 0x19cc387839f1566 0xa661d98b7e815b 0xec41df42d58af2 0x6f216ec64d07aa) (w 0xbf61ed833b028e 0xbf41a58e110fd9 0x6f217ec39b1012 0x9fc1a581f51a72)))))) (q (q (q (q (q (w 0x1fc17e83d907aa 0x119c23584c30fa2 0x1fe011865d0d46 0x94410884510681) (w 0x1b2437282dd00fe 0x1c1435e86c50d8e 0xb546a18ab3041a 0x19cc387839f015a)) (q (w 0x79403fc3b30532 0x25dc66f8d42815b 0x1c143718ab3140e 0x6f638786730766) (w 0x22740568c390f89 0x2b60de862700fe 0x350c37e8cb51245 0x19f433985771dd6))) (q (q (w 0x77454041bd8c4e 0xe941e183750706 0x6f40f2cd731756 0x2bac35f86c50ce6) (w 0x7920dec0ad10c6 0x2b443186c50ce6 0x2b820f2caeb0d7e 0x7d6143834d1c62)) (q (w 0x156c0fa82290fd9 0x10240de889d03ca 0x6f633986271242 0x2e2437e893f1245) (w 0x8a444e85070682 0x16d461c86cd0046 0x17dc204855b037a 0x376c50341e58ce6)))) (q (q (q (w 0x1ebc44841f58e0a 0x87c1e383c904ca 0x2242106c877115a 0xad4143c7591662) (w 0x22b45ca820d0552 0x2b4431802310ee 0x7dc2da81bd1872 0xa1a0f2c7ed03ca)) (q (w 0xf0c1bc83c70552 0x35cc5d5825b074a 0x21dc45686c503ca 0x218c0de80230ce6) (w 0x22120dec7ed015a 0xd2c11a41e5839e 0x8d630d88b0841b 0x269a143c7b31121))) (q (q (w 0x144c4c84299828e 0x806100822485ab 0xb7607a8e7f11f9 0xe7405380ed0a59) (w 0xa8c4f940ed849e 0x1b8c225870b0b3a 0x237c4d7839504aa 0x15cc04e8195031e)) (q (w 0x109204ec0a10252 0x1f3212ac13f028a 0x3ba217ec7cf009a 0x39a18fc425009a) (w 0x2d2c47f40e7825e 0x10fa19bc37f13fa 0xa9462e89e91d72 0xda63868cd486a3))))) (q (q (q (q (w 0x315a1cac7571351 0x4dc2b18c651c72 0xf362b983cc8797 0xa2044c3470111) (w 0x17f420b43d9917a 0xff60d38c4a87f3 0x23ea20bc5511315 0x144c325408b8116)) (q (w 0xb4e1da82d28833 0x1a221dac3b51029 0x136c3bf441d85fe 0x108e1a389988843) (w 0x2102165c3470595 0x1c34370442d868e 0x10f631b8b2a8873 0x2ca228c6d30ee1))) (q (q (w 0xe0c489400d801a 0x114e31b8b588167 0xbaa22bc383108d 0x43c01242eb8c6e) (w 0x43e1d78446804b 0x4aa1afc6a906bd 0x18540cd412b8bfe 0x116e36c88e68337)) (q (w 0x9ca010c10b0041 0xdb41f942738db2 0xdb636486bd137e 0x8a16bc2d70045) (w 0xb6c01142d985b2 0x77e0ef802285b7 0x8a0eec1dd0045 0xb8c01142cd859a)))) (q (q (q (w 0xb96172802285c7 0x8a1f9c6290045 0x189c01144678c4a 0xd261a4802288d3) (w 0x8a1a7c34f0045 0xb3c01142e785ce 0x8ae1158022859f 0x8a048c0910045)) (q (w 0x234011408f811e 0x78e0f18022811b 0x8a1a6c34d0045 0x80c0114345868a) (w 0x81610280228407 0x8a103c2070045 0x784011420b8416 0x79e0f3802283c3))) (q (q (w 0x8a104c2090045 0x8dc01142398472 0x8fe11f8022846f 0x852011c23b0045) (w 0x85c0f84215842e 0x8ee10b82ee83e3 0x25a177c2170c61 0x85c1ab4097842e)) (q (w 0xd5e31c8476842f 0xc6c3dd85ab0a19 0x1eea235c3ed07d6 0x10960978425166e) (w 0xfac5ce8d0d0fcd 0x14442ad846f87da 0x13c41f683eb084a 0x109651d83f30f42))))))) (q (q (q (q (q (q (w 0x174223bc5371619 0x1ee223ec6d30686 0x122e30484859aee 0x14d46bb80c90f71) (w 0x1e842c384ab0942 0x11741ef87991c92 0x1f9a064c3eb1476 0x28ec34080c90872)) (q (w 0x1072064c42507de 0x28ec340822103ee 0xfbc36985d1038e 0x1eec040842507d2) (w 0x32606487ab0052 0x2f220f8c27703e1 0x28ec5d784390ab6 0x9de224844f0886))) (q (q (w 0x152429c840d0c85 0x36ac6dc82210e5a 0x127c0e387a11712 0xb7c32d8d470b9e) (w 0x28ec1ef879904b6 0x32413b83e90102 0x1b0c4134277884a 0x172a13bc2770f76)) (q (w 0x1eea0f8c5d103e2 0x29dc02b87e70a26 0x1e8413b87ab08d6 0xfa421280c903e2) (w 0xfac51d848507de 0xfac2428a3a8193 0x140423787a084ef 0x17943d0445d8ab6)))) (q (q (q (w 0xfa4212847d0f32 0x1442235c7bb07de 0xfac18d814708ba 0x324235431b87da) (w 0x11761f58a3b0916 0xfa421c81e10485 0x322121c4251476 0x11743f382430c42)) (q (w 0x90e10585f48193 0xda2064c31b0191 0x28ec48a8a6d0a66 0x109640c8ce88637) (w 0x1cfa1f0c3b307c1 0x117638783b3157e 0x2bc2235cabf0671 0xfcc23e446f82de))) (q (q (w 0x245453687a088fb 0xfa41f7847d0f3e 0x1a4496448d9476 0xfdc30a81750636) (w 0x10cc09281ab0a26 0x15042a687e70032 0x245423e879f091a 0x1e841f783e91476)) (q (w 0x66224844f0886 0x5d60a785131485 0x642db81450f6e 0x45c624801c8637) (w 0x27fc0e880e3070e 0x16246b18c6d12f2 0x76329854107ee 0xf7c30b831b0fce))))) (q (q (q (q (w 0x640a787a10f32 0x1212071c0290f56 0x3243db800b0c16 0xfac00c80e30f3e) (w 0x31b200cc7a11476 0x15042c489ff061e 0x45e30a80e387ee 0x2a0e8c0c90f3e)) (q (w 0x7443db831b8c2a 0x1e7a242c7a10032 0x1edc00584850916 0xfac00c87a103a2) (w 0x5d421940199476 0x113c22480190fce 0x18543cf40198886 0x19cc1f585f082eb))) (q (q (w 0x2e3a0e8c3ef1476 0x4341fb828d02c6 0x16f40b18d828887 0x1f940b1c10d05da) (w 0x643dd817505e2 0x1702176c0c90f3e 0xc5418c86b70dde 0x28ec23481d085e3)) (q (w 0x112617687a083a3 0xf2e36b8edd0795 0x180c16485450c5d 0x3a4c38e87250ec6) (w 0xe544ae810901f2 0x113e68b82850706 0x1eec026848f0fcd 0x1e8422487b70032)))) (q (q (q (w 0x15cc1f68510890b 0x1eec0ab812f07d6 0x22240a9448b8032 0x96c09787a10eba) (w 0xfb41f584391a1a 0x1ee436a8beb172a 0x1c43cc83df03a2 0x121423e81750f3e)) (q (w 0x20451d83e907de 0x1eac00c87bb0916 0x11d41cc80b487bf 0x6e42d483dd01b2) (w 0x12141ef8713069e 0x1f2c17384c500d2 0x1eec245808100fa 0x2d62b98a3b0032))) (q (q (w 0x161c23f875701d1 0xf7e1fb892487bb 0x28ec23e879f02ea 0x1f9c24283ef07d2) (w 0x28120bac7a1016a 0x32401643eb81ea 0x1f9c24281750193 0x5d600c87bb016a)) (q (w 0x12140ba80c90689 0x643dd80b50fce 0x3261ee85828033 0x11f430586d10f71) (w 0x12141f783e91476 0x5d600c87b70016 0x5142ff81d10f71 0x1edc00581750f3e)))))) (q (q (q (q (q (w 0x5d63d081458032 0x4ac26a84c90f69 0x15ec5428411121e 0x164c5f684371762) (w 0xfa60d78aa88257 0x4240aa801f0629 0x23c6a98018862b 0xd346c54019869a)) (q (w 0xb6404680d887db 0x8240ba43ef8146 0x2f04364859888eb 0x31ea245cd551672) (w 0x123649b870b0bde 0x1b2435e812903d1 0x123e1a783d483d3 0x267c26f84e31301))) (q (q (w 0xb3c12c4491839e 0x1504485449b85b6 0x12d6105823e8957 0x12e6105834914c5) (w 0xb9438983f30d4d 0x1d7225ec4bf0cb2 0x199c06944c195a6 0x36402a80d481a7)) (q (w 0x1c244b0870680ab 0x5cc0a1817481b3 0x28e453841739b1a 0x5cc02f81748987) (w 0x403c87d68993 0x762000c74f0276 0xbdc6d58313004e 0x1e63a1875506f6)))) (q (q (q (w 0xcfa17bc1df046d 0x37aa26dc2090296 0xd2c522437f86fe 0xcec1dc821489bf) (w 0x82c1f644e39aa6 0x50c1048b3889d7 0x13e61d988c889db 0x13ee09381e30641)) (q (w 0x138a00cc20b0031 0x8fa271c3070292 0x33e19f833d019e 0xc1419f820304b1) (w 0x299a27fc8871246 0x4fc68445018686 0x143602f808f02ea 0x2c288c6151151))) (q (q (w 0xbfc19288910da6 0x29bc4044325868e 0x147e07a81251122 0x22ac23480910969) (w 0xabc0d088b10fa2 0xa9c14482830562 0xdd428088a9078a 0xea41a3851f064a)) (q (w 0x8fa192c3a91c3a 0x13fa1e2c20b08d2 0x7840f38209194e 0x22a41f98241047e) (w 0x2441e288ab0342 0xac415788b10fa2 0xd3415382890506 0x2552157c3831b0a))))) (q (q (q (q (w 0x17ec3e244b58c2e 0xabc1548d848a43 0xc9643183250706 0x2d3c293cabd1011) (w 0x22c4063816f05ca 0x2c26782330c16 0xa414088ab1122 0x28c006452d864a)) (q (w 0x28e1ff88b0801b 0x151e1928531815a 0x154e455860b0f89 0xc1c5e045478a8e) (w 0xb5c04782f68aab 0x1b3c183825102ea 0x13b410586c30d9a 0x14b417bc16f0972))) (q (q (w 0xc9614083250a8e 0x286a296c37b1bdd 0x94c36486cd0926 0x12e4276820b049a) (w 0x14c417bc3b305ee 0x14c62a9849389e2 0x151e773855b11ad 0x224457884cf0a4d)) (q (w 0x181445880c705ca 0x5bc24988ab0052 0x1552249c7c50a62 0x82c2f94527827e) (w 0x19cc1058d348a63 0x104c5ba455388d2 0x1eb412d876d0eaa 0x12242a3866f1246)))) (q (q (q (w 0x29c446b866509aa 0x22aa209c411103e 0x151e10584898c12 0x17ec2a3850d047d) (w 0x1e1211fc34d0f8a 0x4fc0ba8971151a 0x8ac27f820b0412 0x1cbc153849310c6)) (q (w 0x143611f82db0936 0x24542498dbb10c5 0x231211fc23f0a1a 0x3482286ca7116c2) (w 0x35ca2a3c1c9061a 0x10f4108825b12de 0x22ac37485471b56 0x2adc0e484c08a8f))) (q (q (w 0x13cc2ad8547084a 0x35dc4da84090a92 0x22ac33a8673176e 0x17ec30b860b1152) (w 0xe0c448800b099e 0x1a1c19288ad10ee 0x124c43186d7047e 0x22a401e88aa8983)) (q (w 0x8fc267c6170c16 0x130626084f38f8a 0x14b40e784610879 0xc6468d845713c2) (w 0x8fc26084f30706 0x124c43183250d0e 0x1f12051c0a3064b 0x22c421289710d1e)))))))) (q (q (q (q (q (q (q (w 0x10962498863064a 0x902260c6af0de5 0x244153834d0a42 0xc9445882c50fa2) (w 0x10940e3849310c6 0x4bc5a442c58146 0x25cc27f86db0d62 0x6c59944f384b6)) (q (w 0x22b40a1813f0fce 0x1c1c62787048a43 0xcfc12686c90416 0x13cc29084ff0676) (w 0xb145b383a5069a 0x218c36b80a3084a 0x124c19287151162 0xd0c48a8a668147))) (q (q (w 0x28e45480a30a3e 0xd1c17f80b31621 0x22c41ff80a28167 0x183c3e240a3864a) (w 0x28e19288b10146 0x8e2067c0cf0365 0x21d20d9c3390bb2 0x22aa002c00501f2)) (q (w 0x1fe458886300fe 0x2242162c5c91121 0xbd4014831307b2 0xc145df83db1782) (w 0xd2c0a383b31782 0x121c58f432586ea 0x7242f185df0502 0x20241a481f7145e)))) (q (q (q (w 0x1adc2a6833b0682 0xc4c198831905ea 0x22b443b810d11a2 0x22ac44883b306ea) (w 0x22ac36a82c5015a 0xa0619287ed015a 0x10740978b370405 0xa041cb8a1d077e)) (q (w 0xce2140c3250fda 0x193417f85430f4e 0x18c10a42c58766 0x2efc16f872f1856) (w 0xecc1ea82d305ca 0x1ec143815880c7 0x1fb416280630692 0x2e5a03dc0ad07c2))) (q (q (w 0x1ec3e84105820a 0xd24082880912fa 0xf843f682c500c6 0x1ee05682810766) (w 0xe5c1df82030839 0x18e1a48062820b 0xa061d9834909b5 0x16412c81dd0481)) (q (w 0x19cc10a4059840a 0x2f0436483b50e0a 0x8161d9820d028e 0x11aa143c1dd0471) (w 0x19da169c67b0406 0x11e2103c469040e 0xfc41fb8add0ee6 0x2ae21180aa864b))))) (q (q (q (q (w 0x13a44e286b50185 0x30e304808102aa 0xfcc32d82db0d4d 0x1b040a58d0c82ab) (w 0xcac4ca8175153e 0x93417f87ff1362 0xed40908320876b 0x27921dac7ff1362)) (q (w 0x208467c43d58976 0x30c01a43d98ae6 0x110c3ff881108f6 0x434198838b0712) (w 0x1b54434885b0a66 0xed612683b48663 0xa940238415096d 0x21942d882f317e2))) (q (q (w 0x182436a886912c6 0x1824208812a808f 0x188c440412b8b62 0x3aac4b4874c854b) (w 0x106424a43ff8ce6 0x6e43ad441d8306 0x9640f089b88847 0x1af437284950cfe)) (q (w 0x16d438384470e12 0x132c006810e884b 0x12b420c878f092a 0x43e2b982d50a26) (w 0x197c0f684031405 0x100e16a841c83db 0x111e479881b0929 0x4400b80150909)))) (q (q (q (w 0x2034221880a88d7 0x6c46874487900a 0xb54499846a8927 0x11aa265c419095b) (w 0x15cc48187070dc6 0x1a9405f8cf288d7 0x3b12279c4bb0cf2 0x16411c451f8362)) (q (w 0x54008817480b3 0x281c25d8011802e 0x1c6c23482e512ee 0x197435140158ce6) (w 0x4bc5874017897e 0x151e2548d0c8a43 0x33cc0f684850296 0x1b2421c865d1a8e))) (q (q (w 0x15cc51684210d8e 0xecc4818011097e 0x196467945558386 0x2efc33d8a070d46) (w 0xb141c88105077e 0x135438b8c568723 0xeba2abc8c50d72 0x4142478a4903ba)) (q (w 0x1ccc24a448f85ca 0x23c24245638386 0x7744ca405f80be 0x4fc08f8504890b) (w 0x245451b84c8823f 0x49c23a44c985fe 0x245408f8505152e 0x11d63918a2a824f)))))) (q (q (q (q (q (w 0xfc3f8456b977a 0x1f8a2b6c87f112a 0x15c642d885f007e 0x1636439803f111d) (w 0xd14104814b0f19 0x150476e80e88413 0xc2c9c3830c82 0x3a646fa4595829e)) (q (w 0x3b741e48395172a 0xc2ca889b0706 0x51c27f825b029e 0xd744364597869a) (w 0xcc2cb859990be 0x1adc5ae459789e2 0x1d6430382310e8a 0x2e54118c69b11fe))) (q (q (w 0x96c1b186410b3f 0x20a415784ff1512 0x1b541a681470706 0x224445588631162) (w 0x2fe427880330b2e 0x227a157c14f0006 0x2c2a080cb012a 0x226c646888e812b)) (q (w 0x53c00180950b2f 0x2fe47258d9517f2 0x28e051889c8b43 0x902157c2af0b42) (w 0x5d404784fb04da 0x255c315817d14c2 0x49c12781dd0da6 0x51c14c83cf0412)))) (q (q (q (w 0x1c540c1817d922a 0x2594453424f855e 0x165c157c00b0a82 0x2fe412780a30b2f) (w 0x16861d68592849f 0x9745ca83a90529 0x21bc2d3ce991a2e 0x11d22b8c5710b42)) (q (w 0x127409a802116da 0x2c840a981591be6 0x218c45887ed0f66 0xcc2b888771122) (w 0x223a23ac24f09e2 0x3fa04ac873012a 0x308c54284b118e6 0x21bc3f488950822))) (q (q (w 0x22dc17480950016 0x11d43ee8bf91c96 0x121204ac24f17f2 0xf7462f86f706ea) (w 0x320c2a085830ab6 0x10fa07fc34505fe 0x157c6ec82e99b3a 0x308c74c8edd172a)) (q (w 0x166407f886f1136 0x33415b880881ff 0x22a40e0850106ea 0x22ac45887ed1052) (w 0x82401980ff1122 0x2541a2851909e2 0x130a04ac715049e 0x2fe42cb40ff83ee))))) (q (q (q (q (w 0x2565fc80950fba 0x1b1c6648c0f0a11 0x202a127c7070e12 0xf3c0e081dd12ae) (w 0x24541ef89150532 0x2440d3817287bf 0xf7c3e78515130e 0xdd41c384fb1866)) (q (w 0x24542a0858307ba 0x2c0a780030b2a 0x7643a287a482e7 0x5740ad84c887bf) (w 0x1b4c2808127023e 0x17ec53b411f869a 0x5cc6e2811f02b7 0xc841f8891c82bb))) (q (q (w 0x5ce1f9834308a2 0x15b2228c58d0fd5 0x2c019868701c2 0x320c2a085831d62) (w 0xdd407a80dc81c3 0xfc469789ff09de 0x38404a40dd8a82 0x56c6e240e182ba)) (q (w 0xa141b2843c82b7 0xf240c4826108c6 0x39dc2c8818b0786 0xdd410180f5135e) (w 0xbfc0e081b30a02 0xd0c30a85fb068a 0x3840ad85411b8a 0xa52070c0950d0e)))) (q (q (q (w 0x3a641e18285172a 0xe0c437889712e2 0xd340a384ff04b6 0x12dc601882482b7) (w 0x7740fb86c112ae 0xf3c3c68893024e 0x245408f81470532 0x9040478174824f)) (q (w 0x255c24082cf00b2 0x1b4c1aa83f3024a 0x32202cc343122a 0x23e4378c0301e2) (w 0x38444a815b024d 0x243c22989ec8193 0x3a6405c816d18e2 0x225c304841104ba))) (q (q (w 0xc0c528412790de 0x245408f82ff1126 0x1a1c064888f024e 0x3260708895012a) (w 0x156c0978bb317fd 0x1f62ac8cc100fa 0x1d8c3b68e1f00f1 0x9741ca82850592)) (q (w 0x1b541c18d1712e2 0xe1413183c880f3 0x224c2d88beb052a 0xd1442a8501172a) (w 0x1b5443788970412 0x1f403c86091d32 0x1a1c74c808f0302 0x14644378897012a))))))) (q (q (q (q (q (q (w 0x225430480c90fd2 0x15fc5f9407981c2 0x21143be8e1701d2 0x243c21f878b06ae) (w 0x2e40b68e9918e2 0x1e44478411150a 0x225430480c90fd2 0x1a1c070889710de)) (q (w 0x78427f4079812a 0x53c47881470482 0x12cc3e382e70122 0x21941f985410b0e) (w 0x39c205cc60901c6 0x2e404a40c98942 0x217c43386091c96 0x5dc73f40b980f2))) (q (q (w 0x5cc3ff80f50f2a 0xfcc1a186d300b2 0x2e448a8a9310ca 0x16603c885f012a) (w 0x1cb473b873909dd 0x5ca05cc541021a 0x15041a281c107d6 0x1f8c02383f30172)) (q (w 0x217c433854100b2 0x14a02cc09500f2 0x2e0420a806d016e 0x2db41f980831152) (w 0x77c1fe82410fa2 0x7dc176831300be 0xcfc26d82f5060e 0x22b443b83a50676)))) (q (q (q (w 0x51c27f82db04b6 0x227436a83c3069a 0x20241c186090016 0x2022029c8631ada) (w 0x22a40ee89c912ae 0x245408f8299079e 0x1824005889d00a6 0xfcc02b40539156)) (q (w 0x1b643184431152 0x39fc10189af1011 0x70407a83750366 0xd141f985010686) (w 0x2fc44c7407985fe 0x358c2d8828d17d6 0x1e445483f70ca6 0x1b544568877172a))) (q (q (w 0x1fb403688910c12 0x2244455886300a6 0xf22029c09500b2 0xac42cf405985d2) (w 0x1b6001897104ba 0x158203cc34d1b5d 0x5c46f180f508f6 0x34040a382bd1262)) (q (w 0xc409891706c6 0x15cc1c18641029e 0x2564eb805f0a26 0x35b404a81ab00f1) (w 0x2564eb805f0a26 0x26b43208a8900d9 0x229c3a883630706 0x2fe46ca80950e02))))) (q (q (q (q (w 0x1b60a78053009a 0x1e42668abd1451 0x275c02f8513057a 0x14c03687b10ae6) (w 0x1adc12b823080db 0x14b422b83130ca2 0x13f204ac3830c82 0xd7c37c80d3082a)) (q (w 0x8c205bc9ef0ca2 0x34f205cc383074e 0x23e40eb86b7082a 0x2dc05c824504ae) (w 0x19041d680950202 0x50468b83630706 0x1b541c18a890fee 0x1ea430388ea816f))) (q (q (w 0x7643a0874b0ed6 0xc642a482670d6e 0x268c22b86ed0626 0x2a241d680b7021a) (w 0x2de36a83830c82 0x16dc1fb84431119 0x1a5a05bc383016e 0x1c8425182b10cd6)) (q (w 0x99c0ec87410ed6 0x4341bb84570632 0x22fc3f8836f06c6 0x2e61c18641075a) (w 0x8c205bc573016d 0x2545b3837f0562 0x20a41b1810d06ee 0x1b5405b88a70fd6)))) (q (q (q (w 0xe0c54486410172 0xeb4029804d1b2a 0x61a04acbf900da 0x1acc35b89ef0c0e) (w 0x2a2432083130632 0xeaa05bc363075a 0x1bbc58a40b98496 0x34e36a860701a6)) (q (w 0x44421489590bbd 0x1a6c4db86930506 0xd429c86ef163e 0x14b405b838901a6) (w 0x1b54086882906c6 0x21a4433886d0fc6 0x2fe403683ad012a 0x1e602f807880db))) (q (q (w 0xdc204ac93302f9 0x1b404a40e1922a 0xdd416e412780a6 0x8241a281c10a02) (w 0x56e34e81d68283 0x1fc441481410fdd 0x1dc5de415d8fee 0xf240ac81530576)) (q (w 0x82406640778786 0x1d6424e815682e3 0xea415d8173977a 0xf0c1e48b950216) (w 0x42e59f8b2100ee 0x5c41a285011676 0x2fc458f417197f2 0xfdc2d88a6d04c6)))))) (q (q (q (q (q (w 0xa1428083a71172 0xd141e480cd0786 0x222c45f86d50412 0x5745fc8b3f02e2) (w 0x2004085881282e3 0x5c60ae82b702e2 0x5640ab81351111 0x25b20bbcb21093a)) (q (w 0x5dc1f1800707ce 0x22ca003c74f0daa 0x5de1a281c1132e 0xea45b680070eb9) (w 0x1d74003875882fb 0x5dc0be83c70562 0xde41c2837517f2 0x28f2003c04d0066))) (q (q (w 0x33445c83210b62 0x204c10483450382 0xdd45fc8007117e 0x49c0ae8171070e) (w 0x42a003c06d00a6 0x227c07087eb10e6 0x86402688a71052 0x229c3a88829113e)) (q (w 0x1b4029804d000e 0x42e04a87e2800f 0x8241a280cd0a01 0x20a415b88650ffe) (w 0x42e433886d0216 0x2192093c0d31389 0x42c1ba88290382 0x1c3d8886710da)))) (q (q (q (w 0x241a003c06d00a6 0xd340a382bd0d9e 0x4240b9406d8ae6 0xe9c1d4825d01f2) (w 0x21bc44b810980ee 0x1b43f483c31136 0x217c04a806d8706 0x224a04ac053000e)) (q (w 0x1d142808dd5109e 0xaec03b8b6d01ea 0x225c1a283c30792 0x2fe404a87e910de) (w 0x1c42f806d1136 0x8bc190407780a6 0xd140e088551126 0x1dc1ba83870412))) (q (q (w 0x226c42f805300da 0x256a036c007112a 0x1ad426a8c0d0c0e 0x23e428683a70d62) (w 0x2aaa03bc6d50822 0x1ad45b38c0d0d16 0x21bc28680770d62 0x2fe444d8895111e)) (q (w 0x4bc07f40778706 0xf0c1d288c70672 0x1b5442f834505fe 0x217c03b88950822) (w 0x2fe4003806d111e 0x19a46f283f4812b 0x2b6c1fc85b10c92 0x70444940ff8822))))) (q (q (q (q (w 0x2541bc837501fe 0x1b54036888f00ee 0x225c43788951136 0x1e5fc800710be) (w 0xf540d5892f0021 0x15cc38685131266 0x1b3c51a842680db 0xd3415e8c7b07aa)) (q (w 0xc345c540778a26 0x1fbc2918b0509c2 0x55419286f5181a 0x19742a880b10db6) (w 0x11ac3838445097e 0x1c340af87db1206 0x10e46b685730706 0xf7c47540958daa))) (q (q (w 0x2e3c4d183190dda 0x3fe1c18a89021a 0x1dc07f80950fe1 0x1c34343843904b6) (w 0x2560298573000e 0x254085c32d0871 0x10ca04ac00700a6 0x1c3448187070dc6)) (q (w 0x1c346878d1902bb 0x101c3bd41718356 0x3b8418f84ff02aa 0x5c41e684bf0aa2) (w 0x55639e870d069a 0x1fac0868df101fd 0xe0c04a8d6d02aa 0x14c02680070d0e)))) (q (q (q (w 0x3fe1d3817c812b 0xf0c1c38a6d1015 0xda4299846d08fa 0xf6400886cb097e) (w 0x1b412783d5074a 0x1c342898933122a 0x14c2b98095000e 0xe944af80fe80db)) (q (w 0x15cc38681558786 0x9fa0b8c04d0066 0x1b8c008865d0162 0x240c564870703ba) (w 0x33d20b9c5730e1a 0xd0c23280110976 0x26720bbc70d07e6 0x1fbc38389c911fa))) (q (q (w 0xd14104814102be 0xe941ce81728283 0x54c213835882e7 0x1b0430980f50cf2) (w 0x5c41ba89950642 0x8242b9870d0282 0x50621c81dd068a 0xadc1e181731019)) (q (w 0x48405a417185b6 0xdd456583210656 0x7740a087f102e2 0x14c10483450872) (w 0x42c0368095000e 0x24b2036c00700a6 0x267460385bb003e 0x71c092874512ae))))))))) (q (q (q (q (q (q (q (q (w 0x2fc4323873d1b12 0xa344e48a6d0a46 0x38444f83f70b62 0x21cc451870d122a) (w 0xbf200fc04d0c12 0xf3407f882d0e92 0x228c38681550786 0x29b205ac04d0c12)) (q (w 0x70444f828d0dde 0x1cf2070c34506ea 0x1fac07082b7016a 0x7c28b804d003e) (w 0x25403687010ea2 0x1da00fc00700a6 0x23a2036c5730e1a 0x199447581a112a2))) (q (q (w 0x1c1c38487a30db6 0xf0c14283a51ac2 0xe0c36a8b9512e2 0x4bc66082c880ef) (w 0x35841d48e6b0ec2 0x1a1c1e183c9074a 0xe1c42a8320812b 0xd140ee809506ea)) (q (w 0x1b43f480770412 0x1c34343843904b6 0x22543048897000e 0x1de0298573003e) (w 0x2fb42b38569121d 0x47c44985b114a2 0x2561a6886f05fe 0xa3c209813d18dd)))) (q (q (q (w 0x2aac2f1802703ee 0x1ad426b8ce90626 0x2541c1850d0d72 0x21bc44b8687069a) (w 0x223c20886d50c12 0x5b42b48356804f 0x4dc1148c65103e 0x2a1420886d50c12)) (q (w 0x1dc44780270fd2 0x1a1c00f886f112a 0x1b4003401f800e 0x9e00f80530f62) (w 0x15341ba81c1008d 0x11e0ee83b5056e 0x1ffc0968d6f0f8d 0x1b66b6810d0662))) (q (q (w 0x10e40368345008d 0x1f8c43385730e1a 0x7c42f87b1004e 0x36a2003c053000e) (w 0x149c0a3844900be 0x6a40b780290502 0x1efc2a08c28803f 0x13fc00688091026)) (q (w 0x149c0a3801f0892 0xa46b6816f0502 0x22dc01f400d800e 0x2341018236804f) (w 0x1242248a2f03ce 0x156c3de8d4905c6 0x1fbc02884b11852 0x179407187f70fb6))))) (q (q (q (q (w 0x35b414083490a82 0x2d0c0d687d0808f 0x2c7c4db82a70566 0x34c01a85390dde) (w 0x14b405b83750712 0x1fb43d988091052 0xcc28c80471162 0x1b541d6834909e2)) (q (w 0xb5c0bd40359ada 0x18ac1908241019a 0x5240f18a270406 0x287427c8a630382) (w 0xa041a482ff020a 0x22ac1ae88be808f 0x2fe40038047006a 0x3600685190896))) (q (q (w 0x51c5ce855b1cd5 0x3438783b30502 0x182403d4035800e 0x1c3c01a80499156) (w 0x28ba01ac007001a 0x1f6c1d9806305a6 0x14638783bb11e2 0x2e742ad83b3049d)) (q (w 0x3401a85190e1e 0x343878049000e 0x21243ed400d800e 0xf4201ac3bb11e2) (w 0x35b401a810d0ae6 0x11a01ac7110806 0x3401a87110306 0x35b40284035800e)))) (q (q (q (w 0x147c25e84868093 0x1246b683b308d6 0x2ebc12682e50e22 0x3426580350ae6) (w 0x1dd40034049800e 0x342b980350092 0xe2c4e88c0a801b 0x8344028c0303ee)) (q (w 0x182444883b3003e 0x7e0068007112a 0x28409889d511bd 0x6c3e6878b035a) (w 0x300c224807d1d32 0x156c2af85331a92 0xa0461189651dba 0x22444378897000e))) (q (q (w 0x112c44d88950c12 0x3400f87e90a32 0x166c1c687e8803f 0xf6c51788051806) (w 0xecc1a4806305a6 0x1c00f870f05ca 0xc8a00fc00d1122 0x3440ee82491c8e)) (q (w 0xf4c3ad83af0dfa 0xb8c1a78399035a 0xd46018964806b 0x1fa444d807d0f9a) (w 0x7c01485191122 0x3444a8609000e 0x1c3c0828062806b 0x7e003801f006a)))))) (q (q (q (q (q (w 0x38cc01ac4c71009 0x1c441d983491092 0xd473540498ae6 0xecc1a4828106c2) (w 0x132c3f485730e22 0x7c26587e90092 0x11a006c00d000e 0x15cc00681c30eea)) (q (w 0x24ea006c007003e 0x3644403401f8352 0x13b402f8145003e 0x1c22883490a4e) (w 0x2c45384b11146 0x2c44e800d17f2 0x7e006851517f2 0x149c0e3805f0481))) (q (q (w 0x1644089838b062e 0x8fc0b7846f0a82 0x2c2fd870f05ca 0x4345b58488806b) (w 0xa8400580351c5e 0x1c1dd801f0d0e 0x13541c9401f801a 0x3b74462845b1a5a)) (q (w 0x224443788970606 0x225444786090822 0x148200fc00d003e 0xb3401acc2b12de) (w 0x5bc1d983db05ae 0x1044023c711036e 0x2292024c1790c12 0x13402483491092)))) (q (q (q (w 0x12f4219404982f2 0xecc0e188931206 0x1a1c02387e90256 0x21bc20886090092) (w 0x7c0bc8751009a 0x1faa00fc00d000e 0x22744518873007e 0xa40068bf90016)) (q (w 0x123a023c007003e 0xa840058dc50da6 0xeec02386870e1e 0x11e003801f001a) (w 0x7040fb8aad1125 0xd3c17f810514c6 0x11c44a888f0093 0x11e003801f001a))) (q (q (w 0x5e43a8804d0091 0x1c006801f008e 0x362538b46800f 0xea41d3833700b1) (w 0x14fc006876f1456 0x115a00fc535075a 0x7a023c52d087a 0x217a024c8a71146)) (q (w 0x15ec72f4051811e 0x25c44d48b950786 0xc0c6228d2d04ba 0xe0c448886f112e) (w 0x9ca029c88f112a 0x1fa46228c2708b2 0x3d472088fc80b3 0xdd41c381dd0642))))) (q (q (q (q (w 0x156c1ee847f18be 0x150429f85830b0e 0x18e1a282ff1906 0x202403bc387056d) (w 0x22c4445816480fb 0x3402047c00b0066 0x26da04ac5730156 0x1a62055c5390dde)) (q (w 0x2d634e89ab0bc2 0x17341f886cd015d 0x12a057c6d30b9e 0x3a2025c73d130e) (w 0x8cc44e40b78a8a 0xb8c48d40d19156 0x3a6026817881c3 0x3fe1898a5d02a5))) (q (q (w 0x6c41ed82cd1ca9 0xc0c6968272820b 0x42e3f48891112e 0x1fb2089c0e310c9) (w 0x186c72540a38146 0x64067411f90da 0x2fdc1058147069a 0x1fda00cc4670b6a)) (q (w 0xcc00c8121803e 0x32c45c412b89e2 0x4ac2788033003e 0x64c454412b800e) (w 0x22c411a8019027b 0x4ae003812b0fda 0x1b344328dbd143d 0xfb400c833f1262)))) (q (q (q (w 0x1f8c47784b1028e 0x82c095886d10c6 0xcc00f412b800e 0x55623380568283) (w 0x13c40a04165800e 0xfdc5f1838e8283 0x1140a088b91d62 0xcc0ac81530042)) (q (w 0x594647810d09e2 0x8409e88b08043 0x218a010c165191e 0x4ac010885b007e) (w 0x482010c4f10066 0x194067834d0fe6 0x119c50b80c114ea 0x12201fc20b0b6a))) (q (q (w 0x28c01f8c8f0016 0x227473a88b0807f 0x8408f803f044e 0x64c4054021800e) (w 0x9dc2ce83ee807f 0x1b3c18382510a16 0x82c2eb83410d86 0x119c5fb8d450ae6)) (q (w 0x2b9401140458b6a 0x140c0f3808d0b4a 0x1ef40d780450ce2 0x1f6c212894b05f6) (w 0x1fdc6b6815f0c36 0x19f450b80190ae6 0x119c2f9866517ee 0x15aa00cc5b50416))))))) (q (q (q (q (q (q (w 0x5640a98df300e2 0x62011c10d1642 0x66010800702aa 0x6ac4eb851300f1) (w 0xe0c4d6803f0fde 0xd346e0403f9ada 0x1fda022c513028e 0x82c2b98045007e)) (q (w 0x2a24011403f991e 0xeb402680330706 0x840038019007e 0x22e41c18b8e8047) (w 0x8400c803f0046 0x21c3f14019800e 0x15cc02280190047 0x66003820b0042))) (q (q (w 0x33c1a680570fd5 0x285c0608a7500ca 0x1c10585b508ce 0x64c44f403f809a) (w 0x1ec4453861b007e 0x66010804d0032 0xfb2010c20b176d 0xd0201fc20b0baa)) (q (w 0x17cc2ea8bab0a0e 0x82c01f815f0eca 0x1c00c84690ce6 0x860108006807f) (w 0x53c11381bd0a61 0x642348673007e 0x278c5db403f800e 0x15e00380190093)))) (q (q (q (w 0x218c02b811710c9 0x11a453b403f807e 0x17c24d83c480af 0x34d419c813f076e) (w 0x11a410585d5069a 0xc6c3fa405f8ce6 0x262402b805f0fd6 0x15e00382270a82)) (q (w 0x227400580210a21 0x8601f801900ae 0x392c30a804910c9 0x1c00c803f0042) (w 0x381425f80108043 0x15cc64986c507fe 0x5a01fc71b0e1a 0x1c0c43c83cd05b6))) (q (q (w 0x19cc10585f30d8a 0x84026870d08d2 0x1fba00cc0070032 0x119c46c87f7179e) (w 0xb5c0ef82388043 0x842ea867f04a2 0x383436681d1025e 0x354c106833f1b9a)) (q (w 0xd2410584b90502 0x8600c80070766 0xcfc3f687b31319 0xecc1a4820b041a) (w 0x8600c80070042 0x90a024c3f71105 0x227a02bc4b90d9a 0x17ec233800b103a))))) (q (q (q (q (w 0x15c03280c080e3 0xd2410583b3067e 0x3ca02bc4b90d9a 0x1c02b85fb00e2) (w 0x90a038c5410032 0x1b342fd812f1056 0x82c25c800b067e 0x1c444e83b30692)) (q (w 0x860108019000e 0x1c3c1cf823d0021 0x156c29440718ce6 0x150437885810db6) (w 0x25dc34f849f0c8e 0x1c3c3398469015a 0x64003802105ca 0x12e43648a2c8043))) (q (q (w 0x6401080e900f3 0x1243f74019800e 0xbfc27540218fee 0x18c5e788648093) (w 0x1f443140638412 0x21b403b881280fb 0x57c195807d00c6 0x82419c81d11246)) (q (w 0xd14105803d1aa6 0x64003804905fe 0x18e38a84f10066 0x174432383f1119d) (w 0x16d41a186d30b9a 0x964180832680fb 0xd0c36982070f2a 0x23623485b50816)))) (q (q (q (w 0x1afc0f181b31329 0x354c10485f303a2 0x11a417f83450416 0x6400380630ce6) (w 0x1f6233807c80c7 0x1c01e8c8f055d 0x3152051c0630032 0x28c44e800b007a)) (q (w 0x28e0318019000e 0x24546138a93113d 0x1c00c854100fa 0x1afc72b89be80fb) (w 0x1d942f9892300ca 0xd1410585530672 0x19cc00c807d05fe 0x28c031800708d2))) (q (q (w 0x2c01e851080fb 0x1c031807d113a 0xbfc25c40638032 0x11a4503807080fb) (w 0x1c6172870f0ce6 0x1c00c807d00c5 0x1c00c803c80c7 0x202c4cb88128147)) (q (w 0x57c195808700ee 0x12419c81d11246 0xd141058d530412 0x18c00c80a305fe) (w 0x265c44f4049800e 0x640038345007a 0x1244538063009a 0x232024c063009a)))))) (q (q (q (q (q (w 0x1c6c5db81770456 0x1c340fa87b080ef 0x61400884bf07fe 0x1c6c386803f00ee) (w 0x1c024867308d2 0x6403e80630032 0x15141744019800e 0xf241d3851d0aca)) (q (w 0x12c41e18c230b0e 0x6444d886f112e 0x6442f88910706 0x82c10682f68093) (w 0xa2416340638766 0x19245dd81d30d26 0x1e0c3b38a790802 0x12c43c5876f0efa))) (q (q (w 0x124031800680ef 0x330429b8076811b 0x175c00689651d32 0x13c41dd886f112e) (w 0x226c338801b0c36 0x19fc6b94077825e 0xf941cd8a2f0ab6 0x119c3e6889301c2)) (q (w 0x1b2444b80571982 0xecc19f812f0972 0xc5444783490416 0x201403b888f0dae) (w 0xcfc17a812f0b36 0xecc1a4820b0972 0x643f4889b000e 0x644488049011a)))) (q (q (q (w 0x21bc44b85a68093 0x1c442f80579122 0x1c600c80070092 0x113c5d581391c31) (w 0xe0c1e1825d074a 0x1fa4449840912e2 0x217c5db87650be6 0x225c4b3820b00be)) (q (w 0x19cc343889110de 0x223c003804908d2 0x112024c01900e2 0xc7c0b540458ae6) (w 0x71c07a80910116 0x213c1f884570f9a 0xd3460d86490ff2 0x17e0d583830c36))) (q (q (w 0x30402d8065019d 0x82c2da8467142e 0x7543cd8b4080b7 0x1ac439e80fd1942) (w 0x292c02f84571216 0x16c449864903a6 0x11444786d70706 0xd34031885f0c36)) (q (w 0x226c024886f112e 0x116003820b0032 0x16e1c181090785 0x21bc44b8079010e) (w 0x1fa4003889b0092 0x16a02fc019008a 0x1fa444d886f112e 0x1cf202dc019008a))))) (q (q (q (q (w 0x298c08282f50faa 0x217c38883b30692 0x1143f4805f00b6 0x12400c80070416) (w 0x1b140fa8432808b 0x82c5db85f3030a 0x11a401f871b0ce6 0x114386801510be)) (q (w 0x5600c80070092 0x1a404881570fd1 0x1fe43e682d9046e 0x217c491812f03ba) (w 0x1f419c833d1126 0xbfc1a2820b007a 0x6444d8015000e 0x248c24d82868033))) (q (q (w 0xd141058339076e 0x5400c846905fe 0x1c7c6b94007800e 0xcd200ac24d0772) (w 0xcfc19d870b0d0a 0x1160fe80c48033 0x164a00ac0150031 0x18f400f80199116)) (q (w 0x7e2a083830dea 0x1c00f8d131161 0x12620a899a803f 0x3242af80310f15) (w 0xeb406b83630092 0x7c43380318a82 0x12600381f30066 0x1c0f980330061)))) (q (q (q (w 0x542ad80d68063 0x51c1a58bc10d92 0x17943f8405b8766 0x12401888a100b6) (w 0xc600381f30066 0x63a024c1011ccd 0x7c40e284730076 0x542e889470a5e)) (q (w 0x1b0c18280dd0b96 0x2f040d48db10d92 0xecc0a3834b0a4e 0x16e2f287f68077) (w 0xbbc43688c10076 0x2c1508d6d1026 0x22fc30580e31172 0xc6018801f000e))) (q (q (w 0x9ac3e880a91bc1 0x253445482ef1c52 0x28246b6822d1012 0x542bc85770022) (w 0x36c436486c3060a 0x51c1a5820d1782 0x1c45588b101a2 0x7c01888630766)) (q (w 0x34c15680aa803f 0x182c37689ef03f6 0x49c4f0403b8a5a 0x182c45781350076) (w 0x1fb445688770077 0x22ac458801f0f66 0x27aa00fc031000e 0xa7c10a4031882e)))))))) (q (q (q (q (q (q (w 0x17e254870b0682 0x191409180310f8d 0x1ffc43282ef04f6 0x248c74e817f1452) (w 0x136402f83a5076e 0x1b1c36086cf0d96 0x15cc68082bd028e 0x35b400f851313ae)) (q (w 0x1072018c007045a 0x7c01882d50e22 0x4341d6803a8063 0xcc0038d130fc6) (w 0xee018801f009a 0x364c3f786450f79 0x2c2468540639282 0x325403180658372))) (q (q (w 0x38cc384812f0ce2 0x15cc51683b30dca 0x8b400f87110306 0xc600380310076) (w 0x32dc1e084dd0fb1 0xe9449181ab0706 0x28b402f881310da 0x51c36386cf1ada)) (q (w 0xee2b98d01057a 0x375c023866d0bbd 0x15240b184530d6e 0x115c54486410626) (w 0x182c68d83831346 0x1fdc46086d5075a 0x4bc71940638b1e 0x21b406383b3115e)))) (q (q (q (w 0x1fdc2b9857d00c6 0x7c00380310076 0x219c1d28e9c8063 0x1b1c3678a2d00be) (w 0x15cc68082bd028e 0x344c45f403b917e 0x1f4a031c031000e 0x19c464a898500ca)) (q (w 0x38cc38486e5025e 0x1c4451681c30766 0x1fc42b9806310ce 0xc4003801f0076) (w 0x199c2518ce48063 0xea41d380b512b6 0xb0430588a310e6 0x13445380e910c2))) (q (q (w 0x3a7400387510c82 0x3a443083831a96 0xc400f804d114e 0x69c5ed401f800e) (w 0xee1d9848a8063 0x3a7438a83a51c65 0x51c01d40638776 0xec1ae88628077)) (q (w 0x21d2031c14700c6 0x103c21b40718106 0x63203bc4a300e6 0xe6c05887530a5e) (w 0x2f043c48213060a 0x25341a585271672 0x344c5ce88631012 0x156c2bc85770022))))) (q (q (q (q (w 0x7c0a38d6d00c6 0x1b7c10d4063800e 0x2e5c3f6407986f6 0xd7400380630f66) (w 0x18c00c88b080c7 0x2c408e818c8033 0xe6c10980110a5e 0x2ce42bc8577060a)) (q (w 0x149c5e081a90f12 0x64436803b0696 0x35b4409801f028e 0x2304458805b00c6) (w 0x1c44087401980c6 0x18e24685e680b7 0xe9415e86c70d9e 0x1f600385731d3a))) (q (q (w 0x446b68ee10ffd 0x1f44fd814719f6 0x144c3c7805b0a26 0x16e00c8573003e) (w 0x8203ecd13000d 0x1940f689411b26 0x52c33f82a312de 0x1c24223812f0ce2)) (q (w 0x70c1d986e51c66 0x7c0118711145a 0x16c00380190ae6 0x3b842e9402180fa) (w 0x27ec0a38cfb0022 0x842b985130f1e 0x4ca00cc01f0032 0x1c01080190b1e)))) (q (q (q (w 0x7cc1ae889c8033 0x1c200fc019000e 0x2db405a895b00ee 0x2d9c32083a9074e) (w 0x21cc30e8a891a96 0x21841c182c11146 0x1c0f9801f01d2 0xb0c453401f8032)) (q (w 0x660038019003e 0xbfc1a381470c59 0x1412010c2c1003f 0x13c41a38147085a) (w 0xd4c13288e080b7 0x21dc03ec7ed00ef 0x3b42043cb110582 0x22e29f800d0a6a))) (q (q (w 0x218a043c8ad010d 0x2c42010c0290042 0x296a03bc2c100ee 0xa7c07a870b0d7a) (w 0x4bc10a8c7f02a6 0x150c50e83b314c6 0x1fb404388630c9a 0x1c00c82ff0042)) (q (w 0x2684309408d86ba 0x51c2268715067a 0xa41a3842d00b6 0x2d0a02dc2ff09e2) (w 0x1e2c0d689ab054e 0x261459888c30fa2 0xec409783bf02a6 0x21c431864d143a)))))) (q (q (w 0xbcc17f88ad10ee 0x1c30e87ed0d3a 0x6401e88a90c92 0x6402d809186ba) (w 0x3340c6405b811a 0x14bc0d680a10732 0x31fc12987d11012 0x138c0978215130a)) (q (w 0x150c50e84f914c6 0x21c43182ff0c9a 0x8404880210fda 0x1c1ae801900b6) (w 0x43 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,982960058341652756007022403625),(1,548888),(2,2150098844208105591415719946510340),(3,40),(4,1777731),(5,6980034645),(6,7584096335),(7,8301958159064376705157),(8,14631420108),(9,8191322726769498316852),(10,619042563678369206433966653590),(11,77380144857960215316136109),(12,16106823733),(14,17614380564842122612715770193606156312),(15,968358036886683696),(16,1080987070300561493),(17,72544072586067930839711808),(18,270245116646735877),(19,8854905583073850048537),(20,12953264180),(22,1026874044844417049),(23,7674638256168252850309),(24,66498484090637877402304657),(25,876630),(26,5192774759006999729203517776912454),(28,73752924452052735045443636),(29,1040453574143254681),(30,15504023604),(31,1085495069049102551),(32,468412297619251205),(34,56628070391815),(35,277328794749613409626547912724),(36,50583239565331),(37,68009973424563336375877717),(38,15100207189),(40,105563586043988),(41,69521499733013699924336693),(42,7674638256168252833927),(43,123150939988021),(44,5608287636599564066900),(46,554003234286264358),(47,619039541068568668145546608681),(48,72846562326921515114274992),(49,619039843300095630497195376793),(50,68010121003036020837564549),(54,42540184482971908130917374639959613465),(56,65965089436714193438302656806399295492),(59,34156065496699157183012889),(60,53332018683957),(61,77380144794904322168914016),(62,37221467070709705179626172893104570409),(63,8265109680521260826688),(65,14647097636781151133702),(66,64986551926765506207555719),(68,127003861770292),(69,34156065550752798139031577),(71,72543813822683112144543809),(73,4501537032622733172755),(74,1013428677843820596),(75,684622468900487209),(76,72542633411228370127364134),(77,77379702077554002534637620),(78,2564891988519381578509274006661427023951470644),(79,1040437073750261812),(85,18777455066104475232828505643152703532),(86,1085494518823264352),(87,584377824689692690899568074804),(89,73750120209131876523606057),(90,18777536203173854621226421661844488236),(91,29319771890911131768201276),(92,3910998008641085620268),(95,77380144857962414540718253),(97,2393586807652460049479170103910420),(98,26391030841351),(99,141300197097568),(100,6510313551),(101,454916894383153205),(102,1080950232232017972),(108,1153048513099579564),(113,468429893093990453),(114,455606668881778272993794498612),(115,104465550336023),(116,123709421002837),(117,69217939977452939333476404),(118,52291945363584463420923956),(119,132506655170753),(120,105563585937469),(127,7010591443329971593236),(129,22541934731269),(133,1008889886327627860),(136,4353900032386247565359),(137,68915855736185860691329077),(140,25388475337673277540712452),(146,86321931657268),(148,86321663090740),(150,77380144799411771899355281),(152,1787965337627713540),(157,1787993929561071620),(162,80273342496853),(166,9999556633),(168,9445746394417134690464),(173,206910456624128807577964436355265262354456),(174,8892344075504315891902),(175,12819038232),(176,702644009537273884),(179,6510272597),(186,9798992004),(200,2474721398733659951458205802283052),(202,8892344075504718160017),(205,454910296910757896),(206,548905),(208,60480052568102),(209,51681207427091),(210,77380144857958567122698416),(221,596756922703639249988718092352),(223,6789068413999151546420),(225,15101288641),(229,463926289976598566),(237,10773348927599370608644),(242,3984965149812209393705),(244,1130498624762978356),(245,125905692565556),(247,125905155432500),(249,62128246136873),(252,2150190460839210870385625769623570),(255,67076719624269),(256,88859885123836129285840932),(258,77380144754359828210565161),(262,968380035508781209),(266,1035923583015108649),(267,864792843481686057),(276,51682885550105),(285,8855234388183684874281),(291,1085494519158989007),(298,8412404431376664789033),(300,12483674284),(302,4362510381),(303,6174416941),(308,436895897126084633),(316,1035951622306660404),(318,15906668685),(326,59380540940373),(328,153825244228829025491736873224252082716713),(329,557135888794662531743066685492),(330,32040113230447832239292460),(331,62871743399174749788635270),(332,118209043963956),(333,1824016129711579202),(336,117655261069376),(337,16040190086),(338,77380144857963515462033613),(347,46733270949913),(348,32039855016569794759639046),(350,1013431976379170969),(354,1153054008711544884),(357,1031428778540843060),(360,85772107948056),(373,34156176055558711644823556),(375,131957033582633),(376,3837377682024798912532),(382,123709420601360),(383,1466420),(385,123151678365780),(388,382843905840209973),(392,5192853998655822066064901861277724),(398,963854438668697652),(399,123705327018116),(400,846777896022474804),(404,9002857882567748780084),(409,130300315705397),(410,999917328065257639),(419,12416393268),(424,152464114598846378007772556501348830617606),(433,7583998029),(435,8449626711987856973876),(438,1130504673217904692),(440,8449572657244570042420),(441,32040113302515873180975110),(446,6174498845),(448,35738289086493),(456,77380144821922072448475188),(459,106115557072948),(460,106115556941876),(462,103915459944500),(464,4353900032388126547975),(465,103915594154037),(470,5704802357),(471,12953575596),(474,4564074533073747081440563447627804),(485,3911146640624136503321),(487,118209245290548),(490,77380144799411771631329433),(496,9445818459706277462169),(500,72846082459334432886194312),(514,13691822212),(515,15302434948),(524,1013428127417245849),(525,262474421489161483201370275844),(527,1040384843726528537),(528,1035949974515990675),(529,9445746381770670088244),(534,8523084894718000807988),(537,1013429777288773836),(540,132506252402860),(542,33853944789819433645621292),(549,126458535805143),(553,277331515718263861816842534956),(558,1085498365033365657),(568,8117414155484079988869),(571,794715),(576,9002853371271070253108),(577,468396903785209861),(584,3800484189481346703401),(585,77380144799411770893017245),(586,131956026753228),(587,901254202544546668358113001492),(597,486442091774746677),(598,69521536631060429867786293),(599,123314603042287727034343490),(602,454892702644117542),(608,7248568380),(613,8486515702033005355061),(615,1008864047334326313),(623,9445818439363097501849),(633,633898146381262179789945806889),(634,51682885550102),(636,1080982121021997108),(646,463918595878428732),(658,55531042029576),(661,4949492321115697447272464794386473),(666,6510305365),(669,35667148993257142550298631),(670,1013429776952729684),(671,62128917225549),(673,12953116724),(675,68010010399134973483466887),(677,468400752277233669),(682,596756620472184346882790039593),(683,160630891546948053090551106313133589078041),(686,531478088451285014),(689,8855450584057690726560),(701,468430991934496847),(708,468429892758446116),(709,8412580072307189784617),(715,131955757482081),(723,477434891244937269),(725,10133774361),(743,1062977070777794724),(754,477434892519907353),(780,277330609060819664437764235289),(783,32038969482772366670110724),(794,17614238560735380151424584671998345233),(797,13429734148748914237484),(799,47831507476487),(800,6107603004),(802,125901665017873),(806,12953526324),(809,6778691661),(811,13429734148748914294828),(816,131957301805228),(824,131955824976004),(826,70126146529278156947759125),(846,7248502869),(873,16443547700),(895,69521647351997886754103337),(896,15436791927),(908,9002857885867223064628),(909,132506655138011),(910,1787965337157812228),(912,1751958533056086060),(914,1842008532686258180),(918,414377898519330841),(920,3318031),(925,3318037),(930,3252517),(935,3252519),(936,126458938441830),(940,1783483730447679532),(942,1819512527466643500),(943,1842030525603495980),(954,132506050895924),(955,10773348927599370608649),(957,72845898136035275568423069),(965,14610298737421724516418),(992,8301958157414907936913),(996,255041944664605417660546752534),(1025,62126970707985),(1032,8302030241949530955840),(1035,454910296977645593),(1041,123708011421849),(1044,62129320009813),(1046,9445746394416463192209),(1060,1080987618580562077),(1061,5192853998655858959553049280380956),(1062,62871263752303636082950277),(1064,1013431426018943109),(1065,8412152193509017067545),(1066,671110017394835484),(1070,140753663410348),(1077,1315893708569132548068715563213403113769811972),(1080,3837377668281373466665),(1084,140754267521196),(1092,14942245541958624911366),(1117,262470492037476332790977060868),(1123,104465953898548),(1131,56631157776406),(1134,140753462083795),(1135,66498963579883003948712076),(1136,26391030824985),(1142,79170474680329),(1146,968378385436033159),(1151,262470492037476332793191841836),(1153,132506252337342),(1156,47832312815641),(1158,1153027620096901280),(1167,846777894947946533),(1169,1564844),(1170,55614425079957168006398004),(1171,725163659089313856),(1175,9445746397715736666272),(1178,73752924452052736723288116),(1179,9224412491528900444350),(1182,648564530192195625),(1184,83572547723273),(1185,1085491219952541841),(1186,2150190453584585897409895756611588),(1194,3837377660034230853670),(1195,6789185535630768283700),(1197,34156176199688194714189870),(1201,1026926273861558336),(1203,132506722296001),(1204,9445818464106941382829),(1207,16845750444),(1208,4362510384),(1210,8117414155484147056661),(1216,414377898519330836),(1217,8275500448898905409603325349347372),(1218,22541666271249),(1239,103915527053364),(1241,6174695484),(1242,50583239688252),(1245,382843355278901268),(1249,71333560125763489279221905),(1250,3911124121526621863942),(1254,589329282504707858800415850583),(1256,14966071388),(1257,119687567288493311418531906),(1258,9999425558),(1261,454892702174330888),(1264,50581561843732),(1274,4362444841),(1275,35738154770449),(1276,43985163067417),(1279,53332018757692),(1280,4362469405),(1281,1130533264211607716),(1284,13825794191),(1285,508933148923707417),(1286,468400752277372953),(1287,3837386660635610390535),(1288,104463873523764),(1292,66497856833787026402869393),(1294,12953239604),(1296,8523409190731657134287),(1297,8892344075504718184593),(1302,137454054727873),(1303,106115557081245),(1311,8449437545956878884916),(1318,725165861937774608),(1322,50581561843748),(1327,531472589483352083),(1329,106115221569702),(1330,8449437545957482864692),(1337,4362584123),(1347,1013428677844189334),(1348,46733271146501),(1349,96217536315444),(1352,131956697014313),(1355,91269733990452),(1356,7895895596213285339188),(1358,1013428677844287638),(1361,38487470710809),(1367,8855121781692070961176),(1369,132506654875825),(1370,1080943081043664937),(1371,7248289851),(1372,1080947483116970008),(1380,1153054010657718444),(1381,1035913683047817277),(1382,6510329885),(1384,29139809804293),(1399,454896551270432809),(1402,486445941139406884),(1405,46731190542344),(1406,207993875794555023565875363844),(1408,1085491219684073617),(1416,62126769537065),(1418,54432000286740),(1424,5704458259),(1428,6174507067),(1432,1787975785739788313),(1435,2751668246),(1436,106114013405334),(1451,531476438914899987),(1453,277330607695589446404865884176),(1458,46731995848709),(1462,1783483730917580844),(1464,4353900032388127006799),(1466,6174548027),(1471,1085494518689046718),(1473,120410953269398),(1474,8892199942722308931744),(1482,532539),(1483,2751668244),(1484,9445818460806795624557),(1486,6510329941),(1487,14966071381),(1489,14905446628855839596585),(1493,130857119236286),(1499,132506655170726),(1500,896271855747670041),(1502,262463238002884740209696759812),(1504,106114818711702),(1507,999917328870326343),(1513,4362469421),(1514,9445858997602965242062),(1524,46734747344921),(1527,753731),(1530,127005942497455),(1541,67102393219790921095675942),(1542,67077457584181),(1545,119859250946199),(1553,7584096350),(1555,6510313559),(1557,869295894830612630),(1559,4353927054535982596175),(1566,468430992404308006),(1583,1153043562747019436),(1586,64877293658137),(1593,7584096333),(1595,67707741933633084106915988),(1598,9003096602489420095684),(1599,46731190542358),(1601,6510256195),(1609,1153058959735447774),(1618,72846562344937562689806512),(1623,5608458773933347864617),(1627,35738288988177),(1639,22541666254865),(1653,72845344589573134576918664),(1655,4362584093),(1657,128108541542441),(1670,1013428127752831126),(1671,77380144799411770892746909),(1673,62126769479721),(1674,508963937866604583),(1675,4362584117),(1684,1013429776952729733),(1685,5838675976),(1686,6510329933),(1698,127558852845743),(1702,85765463941141),(1711,5838675988),(1712,1751958533525987372),(1713,6778740821),(1718,5704687645),(1721,137454927200428),(1723,132506655170758),(1724,53332018872340),(1740,97868078956694),(1746,3837138962656239230993),(1749,3959857188),(1755,5838807065),(1764,2150098845719447346883892655210500),(1774,1000287592114022582987576885273),(1792,7674732831760427630725),(1805,118210721669252),(1808,9445602264932789985425),(1817,9445813951710079991958),(1820,1677901829),(1823,1085491218207711385),(1826,17614137148688570892724093505833017390),(1843,50583239294995),(1851,59380138156052),(1857,140753462083777),(1866,454914143926263849),(1868,794701),(1870,508942496181952553),(1872,67103316034376716024881177),(1877,8892375605650248040624),(1880,6510256205),(1883,46731995881497),(1902,794703),(1904,1013422626637553797),(1908,84122774044756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080943 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4202dc097052d 0x21e36386e31442 0x84046c5130129 0x71c05740918032) (w 0x56c0fb8647043e 0xd041ba83850156 0xd8c3f783c9172a 0x1fc441482ff02be)) (q (w 0x2db2050c2c10c3a 0xe2051c3c7070a 0x1fbc09483750da6 0x20a417f86710792) (w 0xb0403b87f10142 0x28617784f10066 0x2ae369839d1269 0x83c14e802f012d))) (q (q (w 0x120419482590526 0x282c11082a7038e 0x366471981f70b3a 0x1f1c0a680ab1246) (w 0x20443286d30c8a 0x1f8c433882905fe 0x24050861d0ae6 0x6401080070122)) (q (w 0x25e00c802104f2 0xdd41f885331369 0xcbc19485cf013a 0x7bc07686d30cc2) (w 0x2194094800f14ca 0x524338814b0f8e 0x219c4c2882905fe 0x2405082ef0fc6)))) (q (q (q (w 0x6401080070122 0x6413c8097025e 0x2ac49140978042 0x2a8c02f814d12c6) (w 0x15cc00c80070fc6 0x27620480910042 0x274388815117a9 0x2a7428786c70d9e)) (q (w 0x67405080970ae6 0x6401080070122 0x96405e8e00813b 0x198400884810b9e) (w 0x7bc69480ed0da6 0x1f1c4328129001e 0x219c4c288290ce2 0x3e09782ef0fc6))) (q (q (w 0x1c4449781510021 0x112c050809d001e 0x15cc0038019033a 0x3e04b80210122) (w 0x19241c283a90169 0x1fbc58883c7172a 0x25e1608077007a 0x36204ec64d1091)) (q (w 0x27401140af875e 0x1c30e819d012e 0x3c27880330122 0x1ffa007c0190042) (w 0xb04500409d9d6e 0x27205ac7e30fb6 0x13c401980b500ee 0x2d60038091033a))))) (q (q (q (q (w 0x3c010801904f2 0xe5c326890c801f 0x25c0118711015e 0x15cc003861d033a) (w 0x3c27880330122 0x3aa007c0190042 0x25c05040af819a 0x1f8c58883870fb6)) (q (w 0x25e30e819d0fe6 0x366441480ab10c9 0x674050886705fe 0x55c0ac80f5025e) (w 0x6bc04c894103ee 0x3c05a861d012e 0x1c00c80210122 0xcc03b80228133))) (q (q (w 0x25c04c819d09e2 0x1c01080910032 0x345401582ea8047 0x88c11288030d32) (w 0x1ef455c854d06fa 0xae4a087db155e 0x564097810702c1 0x6e44a0802b02ae)) (q (w 0x6401183bb0362 0x24400380210c3a 0x1b1c02f400f801e 0x862b98a9d150e) (w 0x317c35e83970e31 0x23c436402389f2 0x3c00388bf0c16 0x2304445801c8057)))) (q (q (q (w 0x107c01e8a911172 0x21b445880190056 0x9a015c007001e 0xac01487f70c42) (w 0x222c00c80071162 0x22246ee4027801e 0x2e5409a8385128a 0x55c5b2860b0c3e)) (q (w 0xae5cb80fb0102 0xaa02fc0a30791 0x1fdc45f88c11116 0x13c1a8408f811a) (w 0x205c0ab85250336 0x22e2027c08107ee 0x222c047803d0c32 0x1fdc003857d1182))) (q (q (w 0x3c00c8027011a 0x28b43268022811f 0xbfc047886d018e 0x15cc2be800f0032) (w 0x72c47f400f804e 0x7dc00685350752 0xd1c1658339113e 0x14fc17f88a310e6)) (q (w 0x8e1d28b1106b6 0xf1c011808b0fd5 0x227443988a10582 0x8e00381f31146) (w 0x201a013c399015d 0x4bc016802718fe 0x287432685430fd6 0x7cc44e8861063a)))))) (q (q (q (q (q (w 0xd1c21680e4804f 0x107c01e87eb113e 0x187400c80270046 0x1c0f9800f113a) (w 0x2a6448f821e8047 0x231c19c814303ee 0x1faa013c2ff068e 0xdd41d2802700ee)) (q (w 0x21cc30e8b11078e 0x3a443082c11146 0x8c00c800703e6 0x1ddc10f4023801e) (w 0xf445f40778446 0x229c005860b1522 0x1c00c800f0046 0x66037871c801f))) (q (q (w 0xe2011ce990529 0xbfc0a5867110aa 0x7dc03b40398da6 0x1d042db80390682) (w 0x1fa41d28d61005a 0xe1417f801f078e 0x2c440c083750706 0xeec30e889700a2)) (q (w 0x1c007889b0582 0x5201cc00f1122 0x1b241a583b30076 0x308a00ac1471782) (w 0x3c44d80150ab6 0x1c94257878a8077 0x54c03780f90e3a 0x11dc0068ad102ae)))) (q (q (q (w 0x2b4400684771176 0x1fa4437889718e6 0x3c44d88910076 0x275451f400d800e) (w 0x193427c802d025e 0x1fa400682ff143a 0x3c44880070076 0x36007803910be)) (q (w 0x3a741d280630041 0xaf442f86c70d9e 0x144c04a8147002a 0x226a00ac5731136) (w 0x8600780071a26 0x16ac1a081f71419 0x8417f83c7074a 0x187400a87e90582))) (q (q (w 0x3c003889b001a 0x261403287cc8043 0x4bc0a586710546 0xecc71987090dca) (w 0x217c3888a2d0386 0x3c00a87e90042 0x360068573000e 0x106a00ac5971121)) (q (w 0x6c35884d703fe 0x3ba42ae84f709ea 0x5200dc897025e 0x34003889b0c3a) (w 0x2944264015801e 0x3ba424c82a3092a 0x21e4383853d0286 0x9b44b7823b1856))))) (q (q (q (q (w 0xecc1eb83db0746 0x1c440e1834b1046 0x1c4b8885f124e 0x3c3f480150afa) (w 0x1c4441685628043 0x20143e685170362 0x223c09b8909130a 0x53c003800f001a)) (q (w 0x25c401cc85f002a 0x3882010c021001e 0x2ad4153803b8766 0x84160885f0e22) (w 0x5400780071136 0x84160803880c7 0x18c3f480071136 0xdc46f4021801e))) (q (q (w 0x3ba409f851b0a66 0xcec14881bf0642 0xe9444981ab024a 0xdd4078838506f2) (w 0x2cc58883c70da6 0x21bc44b82ff068e 0x217c16080150c3a 0x3c44d80210052)) (q (w 0x256c34a4037800e 0x3c01b87e88073 0x15a42ed8038806f 0x2d5c52f821f0402) (w 0x1d143a7871d03b6 0x17c1d48e390522 0x18fc30e813718ca 0xde41c282c1078e)))) (q (q (q (w 0x21bc44b86d71622 0x1c44d800d111e 0x36010800f006e 0x7dc3e68ab51b49) (w 0x1c443268a630846 0x187417f800d10be 0x1c00a800f1136 0x26ea006c0370042)) (q (w 0x3e0e681150082 0xe143ae8c830535 0xea461380330792 0xf2200ac541074e) (w 0x22b443b801f00fa 0x54267800b113a 0x137a00ac00712e2 0x1fc4406870f0352))) (q (q (w 0x324229402190ce 0x1be452a845f0392 0xde2a089ff0c82 0x134406480c50571) (w 0x87c1878d7909de 0xe241bd80b90516 0x1242f28003006e 0xe2405c40038a82)) (q (w 0x255474a8dab0516 0xe2a08003039e 0xa01cc5e50041 0x3434380070c42) (w 0x274a001c4f10066 0x2cc45ce8eb108ee 0x27443ba405f9906 0x51c5084063801a))))))) (q (q (q (q (q (q (w 0x17c03187e300cb 0x13c40198541000e 0x541d2800300c7 0xc0b382a08007) (w 0xe00a800d0d0e 0x182c005807b1139 0x218c056870f1156 0x3400380150006)) (q (w 0x5622f843c8007 0x15044ff863b0df1 0x150424b8e7680df 0x1042a584ee80ef) (w 0x1bcc2a4843c8083 0x1c3c03d407d8dea 0x4b41f88cae8117 0x1fc43ed8367081a))) (q (q (w 0x2459881910fde 0xe1c29985a30a26 0x10f403e86f1181a 0x1a1c1d383a916da) (w 0xcc00384bf08aa 0x1b6c3628ac9009a 0x1b8c00887090ce6 0x240c38685730e0e)) (q (w 0x23e0068003074a 0x24598828d0fe1 0x14cc37785a30a26 0x134c0498e668123) (w 0x1b542d881a1128a 0x25615e87f08127 0x2cc404a80410125 0xcc5b6809117de)))) (q (q (q (w 0x12fc1e48379009a 0x19943398011011e 0x1c2436386db0dc6 0x1c38685730e0e) (w 0xe9400680031206 0x9c59887ea811f 0x2db41e483750706 0xc0268873074a)) (q (w 0x134019808f000e 0x124c3ed40278006 0x144c0048b310fc6 0x153432b85a30f4a) (w 0x1a1c37a86f30a66 0xb42004c4bf08aa 0x1c343f187750926 0xaf4040808f801a))) (q (q (w 0xd6c05c828b0446 0x1b6c36380330012 0x240c38386e30022 0xa841d2870d0ae6) (w 0x9c026800d0d0e 0x101a004c0070006 0x162c3ff847903d2 0x33cc35382df04de)) (q (w 0x14cc2a685a30a26 0x219a048c65d097e 0xa2c25a81a1058a 0x1bd41ba835b0172) (w 0x1c00485b70122 0x4436d86650066 0x19cc48187070dc6 0x1c342b98ac90e12))))) (q (q (q (q (w 0x3434382a1074a 0x260018027009a 0x2b22013c621000d 0xa82048c70d0ae6) (w 0x96c048868717a6 0xc02680270012 0xf1c001c00d074a 0x1ad421585e28013)) (q (w 0x302c18784e909de 0x1e44a2821f0446 0x1b542a08049001e 0xcc00380630127) (w 0x14aa04ac85b0016 0x1bc43118bb70c8e 0x150400680070226 0x2eac35e86db00c6))) (q (q (w 0x2544338673126e 0x256004800d10c6 0x35b41d680930071 0x2dfc0058033000e) (w 0x1c3c03d8063001a 0xe6004800d012a 0xdc187842f09dd 0x251425a821f0446)) (q (w 0x1504024800f00f2 0x245ce8862801f 0x8203cc0390ab6 0x3434385e5001e) (w 0x3e00383ad1ada 0x1e43878b9f00f5 0x218a01cc00d0072 0x3c2c340798116)))) (q (q (q (w 0xc3c4e2400f8a82 0xdc0fb821f018a 0x44c07180c9176e 0xcc0068687001e) (w 0x1c64185410016 0x1ee03982b8801f 0xdca007c3b3001d 0x10c009858701ea)) (q (w 0x2a5c0058033042a 0x258c4924013828e 0xd1c009803d10ca 0x1c1dc805f02be) (w 0x4e2a0800b0066 0x3400780438eea 0xf1c03c854113a2 0x3e01c8003001a))) (q (q (w 0x1a1c00783c70541 0xe0058003001a 0x7242a0838914a9 0x1e4150400f800e) (w 0xe6005800d0d0e 0xa8401c800f00c5 0x24005800d0d0e 0x2744009405f8006)) (q (w 0x3c2a0805f075e 0xa84001825b0072 0x2c00686870012 0x1c1c37180108007) (w 0x3e2b9870d1206 0xe62b984190621 0x1c24339806d10cd 0x155202fc5730e1a)))))) (q (q (q (q (q (w 0x23c02f808b85be 0x240c0038d6d0072 0x1c24339800f0122 0x17e00685730e1a) (w 0x1dec0a28e1b0a8d 0x240c40881e90842 0x12fc38486730122 0x1c1c36486c7001e)) (q (w 0x21aa049c70d0ae6 0x41c0208e670d6a 0x1ffc2a68be906fa 0x216c43386d50126) (w 0x1994048825b0066 0x3c02f808d011e 0x15cc38687090ce6 0x3400586870542))) (q (q (w 0x1dd40018009000e 0x24150857300be 0x34001800b0d0e 0xe4256884a801f) (w 0x15cc386851307aa 0x219c03687e28083 0x1041d985730e1a 0xe40434041801a)) (q (w 0x15cc649851307aa 0xecc2c540398e1a 0x10401f86230072 0xe6003800d1ada) (w 0x2c8455184a50571 0x2e0c3e384091d42 0x44096851b09b2 0x1c2b9870d1022)))) (q (q (q (w 0x2c00686870542 0x7a42028a028083 0x25a4381827119e6 0x10425d867909e6) (w 0xa842b9870d000e 0x1b6005800d0d0e 0x10840bf8975172d 0x110422280b10aa2)) (q (w 0x71c1da832f00da 0x6044d788e1008a 0x1f8c43380330ae6 0x10e40038039011a) (w 0x3434382a10006 0x241db83b90016 0x2343f1809d001e 0xa8400780070072))) (q (q (w 0x24005800d0d0e 0x11600783b30006 0x258c4328bb91a19 0x19cc46e81bb0fc6) (w 0x188c1d985730e1a 0xe40468045007e 0x1a1c00482a1000e 0x3c001800b001a)) (q (w 0x2343ba87e28007 0x259c04f40098ae6 0xe0138002801f 0x12ac4ff8b750029) (w 0x10d200ac3830a82 0x1184229821d081a 0x2adc5ba83091b56 0xe0c32083ad056a))))) (q (q (q (q (w 0x1c435783a0808b 0xaa4022875900fa 0xe0c54483ad056a 0x11e2a48046808b) (w 0x22ac036c6d50089 0xaa42db8687002a 0x2c019800d056a 0x260a00ac0070006)) (q (w 0x1d7c75885870942 0x1c6641854116ea 0x21e5ca8b310eb1 0x2c165808f8fda) (w 0xaa415a807110ee 0x1c00686870b6e 0xdd44e140918006 0xf0c32d81eb1012))) (q (q (w 0x2441d2892319de 0xad400a80710fa2 0x1a1c00382bf0552 0xcc00182a7001a) (w 0x2ca200ac5b70016 0x1ac110409186f6 0xc3c0418021128a 0x1dc037810d022a)) (q (w 0x1d643908b5b0f46 0xeb46b6800d0d0e 0x244001825f0092 0x82035c541000e) (w 0x150413486f500ba 0xc3c215822080bb 0x44435a8d7909ce 0xa0c2a086d50bbe)))) (q (q (q (w 0x6b45c2406f8512 0x1bc3e9880d10ce 0xa24155805d06ea 0xa9c006806b0506) (w 0x35b400580330006 0x1bc01b405d800e 0x1741d9806b10ce 0x343438007075a)) (q (w 0xde00580330006 0x17600a85b700c6 0xdc02e89d10085 0x542db800d0a82) (w 0x56006801500f2 0x320c03880cb0039 0xaa4005803310a6 0x139418c4043856a))) (q (q (w 0x1bfc0e78e9500bb 0x23a035c8a90706 0x21dc15a82a900ca 0x852037c003000e) (w 0xd1c0d38a97010a 0x21c3f68147024a 0xe941dc8cef1012 0x21dc3e8806b00de)) (q (w 0xafc15482b50086 0xc0068687000e 0x5600a800b0066 0x1b542d884910d75) (w 0x1cb4375830b0042 0x73c57a8a551302 0x340038d6d006e 0xecc00940218a82)))))))) (q (q (q (q (q (q (q (w 0x84009c06313a2 0x3400a80790a82 0x32c429801c802b 0xaa415a80710b6e) (w 0x54150889d10e6 0x1a1c003800b0066 0x560138003001a 0xad403885b70085)) (q (w 0x7600580330552 0x1af43718c7d0021 0x4424f80608043 0x9e2ad85770b02) (w 0x84008865b1949 0x351449b86e312de 0x188c123802712ce 0xa9c00a86730a82))) (q (q (w 0x1ea010c00d0006 0x160421b84310abe 0x196c35080c9093e 0xa9c02480211246) (w 0xa8401985410ce6 0x1a1c0038003003a 0x35dc20486230016 0x188c007800d002a)) (q (w 0xc00e80150b6e 0x3e0068687000e 0x21941d989d116fd 0x7400a80e30a82) (w 0x3434380070006 0x741508013001e 0xc0068687000e 0x3722007c5410016)))) (q (q (q (w 0x10d410e80731b56 0x2782009c1010cea 0xe0c5448013008e 0x188c6bb803d0812) (w 0xaa445688770b6e 0x175c343807f056a 0x3a5402e88708027 0x286200ec383039e)) (q (w 0xa6409281a7135e 0x20240478021879e 0x22b443b85330a9a 0xafc3e882b50552) (w 0xc00988a9003a 0x34343807f000e 0x3c44e80150bae 0x8740cd40278016))) (q (q (w 0xfdc2c48d631c8a 0x9c01bc6530552 0x21dc00180131152 0x34343807f115a) (w 0x3c44e80150bae 0x1c31080070016 0x3e07a80aa8017 0x16dc1468cf31731)) (q (w 0x154428805a8027 0x13140d7812d014e 0x1b43e9880d1602 0x1c34153868709e6) (w 0x15cc00182bf001a 0x10e46b680070016 0x2c0268033001a 0x29c5cb87bc802b))))) (q (q (q (q (w 0xe74055827f01ea 0xe1c36d807c804f 0x1f6c383854d06fa 0x9c015804382be) (w 0xcc15a82a90d0e 0x26c17f808d009a 0x10e432d819d0ae6 0xa9c38682bf002a)) (q (w 0x1c005800d0006 0x10c15b880c8057 0x196c013802b1596 0xaa438686870136) (w 0x23421c8573056a 0x2c00382bf05fe 0x540068003054e 0xae04387ee804f))) (q (q (w 0x54046802710f6 0x1c00182b50552 0x56005804d0066 0x15343de81950fb5) (w 0x67401b804f0a66 0xafc2be800d0d0e 0x1c00586530006 0x15cc003801d011a)) (q (w 0x54005804d0066 0x237415e802a802b 0x9e2b9870d0ce6 0x74046808702bd) (w 0xad4154819d004e 0xc0268033000e 0x1c342b986730e12 0x34005803f0c46)))) (q (q (q (w 0x560038621002a 0x227c022834706e1 0x228c15386870026 0x1314386804d0e02) (w 0xc00382bf05fa 0x2c00a8751001a 0x7404387ea803b 0x228c00182b50552)) (q (w 0x2c00a804d10e6 0x1a40cd401d800e 0xfa432983f711fe 0x227c025869d156e) (w 0x1a8c311864704fa 0xa9c00e86731d56 0xad415483bb0e1a 0x131402688731146))) (q (q (w 0x1c15f801505fa 0x76006800b0006 0x17ec3058eab0ea1 0x5417e84c5003a) (w 0xa9c0068007057e 0x17a00ac00b0006 0x12fc009401d8072 0x4d4055804110ca)) (q (w 0x333c4c280f5025e 0x13cc4338afb0ffe 0xa9c21c82ff0eea 0xcc2b9870d0006) (w 0x1c00e80090102 0x5402686870542 0x1f1a013c00d0016 0x2044096402b8eea)))))) (q (q (q (q (q (w 0x30c58a8c2e806f 0xdc3ff854d020e 0x4c43280bf0cca 0x1dd427988670daa) (w 0x9c01584c50872 0x15cc3868003054e 0x1c00e80090066 0x5402686870542)) (q (w 0x3a0a001c00d0016 0x2638685730ce6 0x6ec0af8bc71545 0x23743848007057a) (w 0x258c2b9870d0ce6 0xa8401f86230012 0x34005804d0d0e 0x1884001400b802a))) (q (q (w 0x192001c0070016 0xc43788970b4e 0xaa45ca80228017 0x248c1e3801384b6) (w 0x21bc44b800b074a 0x2e00380031122 0x2ef45b6801902ad 0x97407f80f9002b)) (q (w 0xe0c56882171a2e 0x1c1dd886f112e 0x2ef200cc0030fd2 0x1d45de401d8a96) (w 0x23d2011c15902a6 0x36c10f817503ee 0xca408d81db03de 0x1b4c1e483750a96)))) (q (q (q (w 0x9e07a85b705fe 0x23fc21e84c116e1 0xac21d80b68057 0x1d040118027077a) (w 0x16dc36a8d610e6a 0xea423b83a7005a 0x60443788970d0e 0xc4fa83bb00a2)) (q (w 0x4c2013c007001a 0xae0ac815300ea 0x37c0cf85650175 0xce08d81310346) (w 0xcc24180e71c71 0x3d419481c7141e 0xbfc01686d30056 0xdd43ac87310e76))) (q (q (w 0xf0c53982a91746 0x6401383c7196e 0x1440c0886f112e 0xc3f489f50776) (w 0x3c0154019800e 0xaa401682ff0eb2 0x248c1e38d1714e6 0x1fa44fa8019074a)) (q (w 0x21bc44b80510016 0xc44a88910776 0xc029800b800e 0x231c181801a801f) (w 0x3c02c8891068e 0x225436a8897074a 0xc0058891111e 0xc0c00d8c768033))))) (q (q (q (q (w 0x22441a38125034e 0x42c001888f0daa 0x6465b87cd001e 0x225444883bb00a2) (w 0xc003800b111e 0x15141d382948017 0xaa449b86db0dea 0x9741e183c9074a)) (q (w 0xe0c1dd886f112e 0xc00388910016 0xa64009801e801f 0x223c007841f0fd2) (w 0x2244005886f112e 0x65a009c003000e 0xe9413a8cb7149a 0x26bc1b689371ae6))) (q (q (w 0xd1c0928bf512ae 0x34b429983cb0fd2 0x21bc44b8303184e 0x3444886730776) (w 0x3c17f8003000e 0x224400580510026 0x15a007c3bb0006 0x8449e40138006)) (q (w 0x223c20f87e9003e 0x31da00cc0070006 0x1f340d3847104aa 0x4945fa89af0c6a) (w 0xf2c3f483470112 0x1c4378897172a 0x6427882ff007a 0x14dc4fa80031122)))) (q (q (q (w 0x160c2c28d2d0a66 0x144007855b0026 0x2c44880070776 0x1400a400b8006) (w 0x25c41e18ad10552 0x27dc3e68b010fd2 0xc4378897001a 0x96c1c180070016)) (q (w 0x16006800b0872 0x288c29989b30a19 0x1f34006800b036a 0x3e001800713ee) (w 0x34ac3e4821d12e1 0xcfa009c383026e 0xc7c06a81691412 0x3b840548ceb105a))) (q (q (w 0x9200cc1b5098a 0x1b5446b813b0332 0xe945b68019100a 0x9744b883c3054e) (w 0xe0c4fb87cd112e 0x10cc43780130fd2 0x3c2ad85750ade 0x1c3443780130fd2)) (q (w 0xe0c003800d0016 0x22540028003111e 0x744c240058006 0x4e15f8cb7199e) (w 0x250c68784f30021 0x66170870d035e 0x40c00a80f70045 0x1f3400c880519de))))))) (q (q (q (q (q (w 0x225c04687e90026 0xc00289f510de 0x2c386885d000e 0x343c0ae4019801a) (w 0x3c41d287e90356 0x225c4fb8cb70026 0x1c341dd800310de 0x76003800d0016)) (q (w 0x153c2798d0f0865 0x6d40078a2301e2 0x2c38683bb000e 0xb84001888f112a) (w 0x36dc3f4400f801a 0x27d400e87cd001e 0x64001888f000e 0x34005870d10ba))) (q (q (w 0xd1c77488c6801f 0x3c41d287e91dc2 0x225c4fb8cb70026 0x26ba009c3bb10de) (w 0xc41b58c131516 0x662a881250f82 0xce47748a09005d 0xf241d282a7118e)) (q (w 0x6440280f119de 0xbfc1dd8347036a 0x2d5c0fc82288033 0x643f4813718ca) (w 0x115425f80130f9a 0x15cc2b7888f0866 0x27d4007855b0aea 0x3444a86d5000a)))) (q (q (q (w 0x1c0058003112e 0x1b6c19986a2800b 0x19cc42e8c9305c2 0x14ec1c08118801f) (w 0xfec35c82f916da 0xbc432a8db70002 0x7944388aef1d2a 0xa9436b8893039e)) (q (w 0x15d42b98011111e 0x1f34262800f0ab6 0x1c3444b838313ee 0x1c6c33985d7000e) (w 0xc006800b000a 0x13140d281948003 0xf1c3e680f1054e 0x1c241d28cb70786))) (q (q (w 0x19cc003870d0776 0xc006800b000a 0x546778afc801f 0x357c31f8b571c72) (w 0x1f3400c87e9026e 0x12fc36b89f50026 0x15d42b98011111e 0x1c6c000800f0ab6)) (q (w 0x21bc44b800d000a 0x1884003800b0006 0x2b344024001800e 0x19c19a8a2f0ab6) (w 0xf841068bc1041e 0x343878147040a 0x442f83b3000e 0x3a6445d40058006))))) (q (q (q (q (w 0x2b4423b8b371dba 0x224443788970017 0x2872007c0070006 0x143f4800f0b56) (w 0xc000885f1122 0x7dc61e4005800e 0x182c36a801b1672 0xc000885f000e)) (q (w 0x223c44a88910606 0x223c0858003000a 0x160018895000a 0x1c22e82130409) (w 0xc000885f0e1e 0x3e00680050ce6 0x3c3f4800b083d 0x2244003886f112e))) (q (q (w 0x276a005c0050006 0x3e014803b11da 0x7dc00783cb0fd1 0x1b2436d81ff139a) (w 0x1c14449855b0d8a 0x223c1d980ef16fe 0x143398ab30016 0x1c3c43788971122)) (q (w 0xc000885f001a 0x104401a4005800e 0xe8c1ed888f05be 0x38fc1a583e10996) (w 0x22542be870f124e 0x10e2005c85f0766 0x1c3c25f83910116 0x70c1d989030022)))) (q (q (q (w 0x124c6a68b96801f 0x27e42bd85570ab6 0x1fa4007888f0822 0x115425f83910016) (w 0xecc0e189030022 0x225c44a86d50c16 0x217c006870f10de 0xc0008005000e)) (q (w 0x2734108896e800f 0x156c36286c9002e 0x240c5bf87050022 0x1c6c004888f0766) (w 0x1400386731566 0x442f800d0e1e 0x6 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h15 h16 h28 h36 h44 h60 h62 h64 h81 h91 h106 h126 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2080943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3947,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z962 u27 27),Z1737,(R u36 Z2650 36)⟩,⟨⟨(R u36 Z161 36),Z4090,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1129,(R u37 Z1961 37),Z2851⟩,⟨Z469,(R u121 Z1268 121),Z2203,(R u127 Z3257 127)⟩,⟨Z671,Z1512,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3997,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1013 u28 28) u148 148),Z1809,(R u60 (R u36 Z2667 36) 60)⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,(R u85 Z1170 85),(R u36 Z2016 36),Z2908⟩,⟨Z491,Z1335,(R u37 Z2290 37),Z3323⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R Z1550 u126 126),Z2480,Z3774⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,Z1041,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z363,Z4154,Z363,Z363⟩,Z1200,Z2052,(R u121 Z2933 121)⟩,⟨Z542,(R (R u91 Z1393 91) u123 123),(R u62 Z2341 62),Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1079 21),(R u37 Z1913 37),(R Z2803 u126 126)⟩,⟨(R u1 Z414 1),Z1224,Z2124,(R u57 Z3124 57)⟩,⟨Z598,(R u21 Z1456 21),Z2387,Z3545⟩,⟨Z922,(R u37 (R u1 Z1666 1) 37),(R Z2617 u179 179),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3952,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z970 91),Z1765,(R u60 (R u36 Z2655 36) 60)⟩,⟨⟨Z175,Z4094,Z175,Z175⟩,(R u21 Z1133 21),(R u37 Z1972 37),Z2862⟩,⟨Z473,Z1288,(R Z2217 u123 123),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R (R Z694 u16 16) u142 142),(R u62 Z1518 62),Z2464,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1019,(R u36 Z1819 36),Z2686⟩,⟨⟨Z288,Z4133,Z288,Z288⟩,Z1187,Z2020,(R u57 Z2919 57)⟩,⟨Z502,Z1339,(R u101 Z2307 101),Z3357⟩,⟨Z815,(R u15 Z1561 15),Z2485,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1057 21),(R u101 Z1894 101),(R u62 Z2764 62)⟩,⟨(R (R Z378 u16 16) u136 136),Z1205,(R Z2059 u100 100),(R u121 Z2941 121)⟩,⟨(R u91 Z554 91),(R u91 Z1425 91),(R u62 Z2346 62),Z3495⟩,⟨Z894,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2578,Z3904⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,(R u21 Z1085 21),(R u101 Z1934 101),Z2813⟩,⟨(R u65 Z434 65),Z1228,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 Z3166 62)⟩,⟨Z611,(R u85 Z1478 85),(R u15 Z2400 15),Z3551⟩,⟨Z926,(R u101 (R u65 Z1692 65) 101),Z2626,(R Z3929 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z980 91),(R u36 Z1773 36),(R u36 Z2659 36)⟩,⟨⟨Z184,(R Z4115 u106 106),Z184,Z184⟩,(R u21 Z1144 21),(R u101 Z1988 101),Z2875⟩,⟨Z477,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2222 u123 123),(R u127 Z3300 127)⟩,⟨Z720,Z1527,Z2469,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1030,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z293,Z4137,Z293,Z293⟩,Z1191,(R u36 Z2028 36),(R u57 Z2924 57)⟩,⟨(R u15 Z513 15),(R u91 Z1375 91),(R u101 Z2320 101),Z3388⟩,⟨Z819,(R u91 Z1584 91),(R u57 Z2490 57),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R u62 Z2768 62)⟩,⟨Z400,Z1216,(R u57 Z2070 57),(R (R u121 Z2945 121) u123 123)⟩,⟨Z567,Z1432,Z2370,Z3505⟩,⟨Z899,Z1651,Z2591,Z3909⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4082 u106 106),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1106 85),(R u101 Z1938 101),(R Z2832 u63 63)⟩,⟨(R u65 Z450 65),Z1233,Z2170,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z615,(R u85 Z1488 85),Z2413,Z3598⟩,⟨(R Z930 u81 81),Z1712,(R Z2641 u123 123),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3987,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z995,Z1784,(R u36 Z2663 36)⟩,⟨⟨(R Z192 u100 100),(R Z4119 u106 106),(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R (R Z2885 u64 64) u184 184)⟩,⟨Z481,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3318⟩,⟨(R u15 Z736 15),Z1538,Z2475,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u15 Z309 15),Z4144,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1196,Z2035,(R u57 Z2928 57)⟩,⟨Z521,(R (R u91 Z1389 91) u123 123),(R u62 Z2335 62),Z3417⟩,⟨Z823,(R u127 (R u91 Z1597 91) 127),Z2548,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1907 37),Z2791⟩,⟨Z405,Z1220,(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1447,(R (R Z2381 u106 106) u126 126),Z3521⟩,⟨Z906,Z1656,Z2610,Z3914⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4086,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1110 85),Z1957,(R u127 Z2840 127)⟩,⟨Z462,(R u57 Z1245 57),(R (R Z2194 u44 44) u171 171),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z643 u5 5),(R u62 Z1504 62),(R u127 Z2425 127),Z3613⟩,⟨Z942,(R u36 Z1727 36),(R Z2646 u123 123),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3948,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z967 91),Z1757,Z2651⟩,⟨⟨Z162,Z4091,Z162,Z162⟩,(R u21 Z1130 21),(R u37 Z1962 37),(R u127 Z2852 127)⟩,⟨Z470,(R u121 Z1271 121),Z2205,(R u127 (R Z3258 u123 123) 127)⟩,⟨Z688,(R u62 Z1513 62),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3999,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1014 u28 28) u148 148),Z1811,Z2674⟩,⟨⟨Z285,Z4127,Z285,Z285⟩,(R u85 Z1171 85),(R u36 Z2017 36),Z2909⟩,⟨Z496,Z1336,(R u37 Z2296 37),Z3325⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R Z1551 u126 126),Z2482,Z3810⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z369,Z4155,Z369,Z369⟩,Z1201,Z2053,(R u121 Z2934 121)⟩,⟨(R u91 Z546 91),(R u91 Z1421 91),Z2342,Z3489⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),(R u37 Z1915 37),(R Z2804 u126 126)⟩,⟨(R u1 Z415 1),Z1225,Z2126,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z604,(R u21 Z1458 21),(R u15 Z2389 15),Z3546⟩,⟨Z923,(R u37 (R u1 Z1672 1) 37),(R Z2618 u179 179),Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z971 91),(R u36 Z1770 36),(R u60 Z2656 60)⟩,⟨⟨Z178,Z4095,Z178,Z178⟩,(R u21 Z1140 21),(R u101 Z1985 101),Z2863⟩,⟨Z474,Z1294,(R Z2219 u123 123),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R (R Z697 u16 16) u142 142),(R u62 Z1519 62),Z2466,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4009,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1020,(R u36 Z1822 36),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z289,Z4134,Z289,Z289⟩,Z1188,(R u36 Z2022 36),(R u57 Z2921 57)⟩,⟨(R Z509 u106 106),Z1340,(R u101 Z2310 101),Z3372⟩,⟨Z816,(R (R Z1575 u27 27) u63 63),Z2486,Z3818⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4039 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z2765⟩,⟨(R (R Z379 u16 16) u136 136),Z1206,(R Z2060 u100 100),(R u121 Z2942 121)⟩,⟨(R u91 Z558 91),(R u91 Z1426 91),Z2347,Z3496⟩,⟨Z896,Z1634,Z2588,Z3905⟩⟩,⟨⟨⟨Z147,Z4074,Z147,Z147⟩,(R u85 Z1103 85),(R u101 Z1935 101),Z2816⟩,⟨(R u65 Z441 65),Z1229,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 Z3167 62)⟩,⟨Z612,(R u85 Z1481 85),(R Z2403 u63 63),Z3557⟩,⟨Z927,(R u101 (R u65 Z1698 65) 101),Z2627,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z982 91),(R u36 Z1774 36),Z2660⟩,⟨⟨(R Z189 u100 100),(R Z4116 u106 106),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R (R Z2880 u64 64) u184 184)⟩,⟨Z478,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2256,Z3310⟩,⟨Z721,Z1529,Z2471,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1032,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z2699 u100 100) u124 124)⟩,⟨⟨(R Z296 u69 69),Z4141,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1192,(R u36 Z2029 36),(R u57 Z2925 57)⟩,⟨Z516,(R u91 Z1379 91),Z2329,Z3390⟩,⟨Z820,(R u127 (R u91 Z1586 91) 127),Z2511,Z3824⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4043,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R u62 Z2770 62)⟩,⟨Z401,Z1217,(R u57 Z2074 57),(R u121 Z2981 121)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1434,(R (R Z2376 u106 106) u126 126),Z3506⟩,⟨Z901,Z1653,Z2592,Z3911⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4083,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R u127 Z2837 127)⟩,⟨Z455,Z1234,(R (R Z2191 u44 44) u171 171),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z616,Z1496,(R u127 Z2414 127),Z3603⟩,⟨(R Z932 u81 81),(R u36 Z1723 36),(R Z2642 u123 123),Z3934⟩⟩⟩,⟨⟨⟨⟨Z35,Z3989,Z35,Z35⟩,Z999,Z1785,(R u60 (R u36 Z2664 36) 60)⟩,⟨⟨(R Z193 u100 100),(R Z4120 u106 106),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1166 85),(R u101 Z1999 101),Z2903⟩,⟨Z484,Z1325,Z2276,Z3319⟩,⟨(R u15 Z741 15),Z1540,Z2476,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z323 u5 5),Z4148,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1197,Z2045,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u15 Z525 15),(R (R u91 Z1390 91) u123 123),Z2336,Z3418⟩,⟨(R Z824 u79 79),Z1606,Z2551,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4065,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u37 Z1908 37),Z2792⟩,⟨Z406,Z1221,(R u121 Z2106 121),Z3105⟩,⟨Z592,(R u21 Z1449 21),Z2382,Z3522⟩,⟨Z908,Z1657,Z2613,Z3918⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,(R u85 Z1111 85),Z1958,(R u127 Z2841 127)⟩,⟨Z463,(R u57 Z1254 57),(R (R Z2195 u44 44) u171 171),(R u127 Z3246 127)⟩,⟨(R (R Z666 u69 69) u79 79),(R u62 Z1507 62),(R Z2430 u79 79),Z3632⟩,⟨Z943,(R u36 Z1728 36),Z2647,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3950 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R (R Z1760 u100 100) u106 106),(R u60 Z2652 60)⟩,⟨⟨Z172,Z4092,Z172,Z172⟩,(R u21 Z1131 21),(R u37 Z1969 37),Z2855⟩,⟨Z471,(R u121 (R u91 Z1274 91) 121),Z2211,(R u127 (R Z3259 u123 123) 127)⟩,⟨Z690,(R u62 Z1515 62),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4001,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1015 u28 28) u148 148),(R Z1813 u100 100),Z2677⟩,⟨⟨Z286,Z4128,Z286,Z286⟩,Z1180,(R u36 Z2018 36),Z2910⟩,⟨Z497,Z1337,(R Z2299 u173 173),Z3327⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1553,Z2483,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4035,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z372,Z1202,Z2057,(R u121 Z2939 121)⟩,⟨Z547,(R u91 Z1422 91),(R u62 Z2343 62),Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1630 u16 16) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),(R u101 Z1932 101),Z2806⟩,⟨(R u1 Z420 1),Z1226,Z2135,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z607,(R u21 Z1461 21),(R u15 Z2391 15),Z3547⟩,⟨Z924,(R u37 (R u1 Z1677 1) 37),(R Z2619 u179 179),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u36 Z1771 36),(R u36 Z2657 36)⟩,⟨⟨Z179,Z4096,Z179,Z179⟩,(R u21 Z1141 21),(R u101 Z1986 101),Z2869⟩,⟨Z475,Z1296,(R Z2220 u123 123),(R u127 Z3298 127)⟩,⟨Z718,(R u62 Z1520 62),Z2467,Z3668⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4017,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1022,(R u36 Z1825 36),(R Z2695 u124 124)⟩,⟨⟨Z291,Z4135,Z291,Z291⟩,Z1189,(R u36 Z2023 36),(R u57 Z2922 57)⟩,⟨(R Z510 u106 106),(R u91 Z1372 91),(R u101 Z2311 101),Z3382⟩,⟨Z817,(R u91 Z1580 91),Z2487,Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z2766⟩,⟨Z384,Z1213,Z2064,(R u121 Z2943 121)⟩,⟨(R Z560 u79 79),(R u91 Z1428 91),(R u62 Z2348 62),Z3500⟩,⟨Z897,Z1645,Z2589,(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4075,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1104 85),(R u101 Z1936 101),Z2825⟩,⟨(R u65 Z443 65),Z1230,(R (R Z2142 u58 58) u170 170),(R u62 Z3168 62)⟩,⟨Z613,(R u85 Z1482 85),Z2409,Z3559⟩,⟨Z928,(R u101 (R u65 Z1703 65) 101),Z2630,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z985 u81 81),(R u36 Z1775 36),(R u60 (R u36 Z2661 36) 60)⟩,⟨⟨(R Z190 u100 100),(R Z4117 u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z479,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2270 u100 100) u106 106) u124 124),(R (R Z3316 u124 124) u126 126)⟩,⟨Z722,Z1532,Z2472,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4023 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1033,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2700⟩,⟨⟨(R Z298 u69 69),Z4142,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u36 Z2030 36),(R u57 Z2926 57)⟩,⟨(R u15 Z517 15),(R u91 Z1381 91),Z2330,Z3412⟩,⟨Z821,(R u127 Z1588 127),(R u121 Z2516 121),Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),Z1905,(R u62 Z2771 62)⟩,⟨Z403,Z1218,(R u57 Z2076 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1437,(R (R Z2378 u106 106) u126 126),Z3517⟩,⟨Z903,Z1654,Z2593,Z3912⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,(R u85 Z1108 85),(R u101 Z1940 101),Z2838⟩,⟨Z459,Z1235,(R (R Z2192 u44 44) u171 171),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z617,Z1500,(R u127 Z2416 127),Z3604⟩,⟨(R Z933 u81 81),(R u36 Z1724 36),(R Z2644 u123 123),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1001,Z1791,(R u60 Z2665 60)⟩,⟨⟨Z247,Z4124,Z247,Z247⟩,(R u85 Z1167 85),(R u101 Z2000 101),Z2906⟩,⟨Z486,Z1326,(R u37 Z2278 37),Z3321⟩,⟨(R u15 Z743 15),Z1543,Z2478,Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1039,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z336,Z4149,Z336,Z336⟩,Z1198,Z2046,(R u121 Z2931 121)⟩,⟨(R u15 Z530 15),(R (R u91 Z1391 91) u123 123),(R u62 Z2339 62),Z3420⟩,⟨(R Z825 u79 79),Z1608,Z2560,Z3895⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4066,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u37 Z1910 37),Z2795⟩,⟨(R u1 Z408 1),Z1222,(R Z2112 u106 106),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z595,(R u21 Z1452 21),Z2383,Z3524⟩,⟨Z920,Z1658,(R Z2615 u179 179),Z3920⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4088,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R u127 Z2849 127)⟩,⟨Z465,(R Z1256 u27 27),Z2200,(R u127 Z3247 127)⟩,⟨(R (R Z668 u69 69) u79 79),(R u62 Z1510 62),Z2435,Z3635⟩,⟨Z946,Z1729,Z2648,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3951,(R u1 Z11 1),(R u1 Z11 1)⟩,Z969,(R (R Z1762 u100 100) u106 106),(R u36 Z2653 36)⟩,⟨⟨Z173,Z4093,Z173,Z173⟩,(R u21 Z1132 21),(R u37 Z1970 37),Z2859⟩,⟨Z472,(R u121 (R u91 Z1277 91) 121),Z2214,(R u127 (R Z3260 u123 123) 127)⟩,⟨(R (R Z692 u16 16) u142 142),(R u62 Z1516 62),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4003,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R Z1814 u100 100),Z2680⟩,⟨⟨Z287,Z4129,Z287,Z287⟩,Z1182,Z2019,Z2911⟩,⟨Z499,Z1338,(R u101 Z2304 101),Z3328⟩,⟨Z814,(R u15 Z1556 15),Z2484,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1052 21),(R u101 Z1892 101),Z2753⟩,⟨(R (R Z375 u16 16) u136 136),Z1203,(R Z2058 u100 100),(R u121 Z2940 121)⟩,⟨(R u91 Z548 91),(R u91 Z1423 91),(R u62 Z2345 62),Z3493⟩,⟨Z883,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2574,Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R u101 Z1933 101),Z2812⟩,⟨(R u1 Z421 1),Z1227,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z610,(R u85 Z1475 85),(R u15 Z2395 15),Z3550⟩,⟨Z925,(R u37 (R u1 Z1678 1) 37),(R Z2620 u179 179),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z979 91),(R u36 Z1772 36),(R u60 Z2658 60)⟩,⟨⟨Z181,(R Z4114 u106 106),Z181,Z181⟩,(R u21 Z1142 21),(R u101 Z1987 101),Z2872⟩,⟨Z476,Z1305,(R Z2221 u123 123),(R u127 Z3299 127)⟩,⟨Z719,Z1521,Z2468,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4019,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1028,(R u36 Z1831 36),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z292,Z4136,Z292,Z292⟩,Z1190,Z2025,(R u57 Z2923 57)⟩,⟨Z512,(R u91 Z1373 91),(R u101 Z2317 101),Z3384⟩,⟨Z818,(R u127 Z1583 127),Z2488,Z3821⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R u62 Z2767 62)⟩,⟨Z396,Z1215,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨Z565,Z1431,Z2359,Z3501⟩,⟨Z898,Z1650,Z2590,Z3908⟩⟩,⟨⟨⟨Z149,(R Z4081 u106 106),Z149,Z149⟩,(R u85 Z1105 85),(R u101 Z1937 101),(R Z2830 u63 63)⟩,⟨(R u65 Z447 65),Z1231,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u62 Z3178 62)⟩,⟨Z614,(R u85 Z1487 85),(R u127 Z2411 127),Z3560⟩,⟨Z929,(R u101 (R u65 Z1704 65) 101),Z2639,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,Z1782,(R u60 Z2662 60)⟩,⟨⟨(R Z191 u100 100),(R Z4118 u106 106),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1158 85),(R u101 Z1997 101),(R (R Z2884 u64 64) u184 184)⟩,⟨Z480,(R (R Z1313 u58 58) u154 154),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3317⟩,⟨Z723,Z1537,Z2473,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u15 Z305 15),Z4143,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1195,Z2031,(R u57 Z2927 57)⟩,⟨(R u15 Z519 15),(R u91 Z1384 91),(R u62 Z2332 62),Z3415⟩,⟨Z822,(R u127 (R u91 Z1592 91) 127),Z2541,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4045,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1073 85),(R u37 Z1906 37),Z2776⟩,⟨Z404,Z1219,(R u57 Z2080 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R Z1446 u124 124),(R (R Z2380 u106 106) u126 126),Z3519⟩,⟨Z904,Z1655,Z2594,Z3913⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4085,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1109 85),(R u101 Z1941 101),Z2839⟩,⟨Z460,(R u57 Z1242 57),(R (R Z2193 u44 44) u171 171),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z618,Z1501,(R u127 Z2420 127),Z3610⟩,⟨Z936,(R u36 Z1726 36),(R Z2645 u123 123),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3995 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1011 u28 28) u148 148),Z1808,(R u36 Z2666 36)⟩,⟨⟨(R Z272 u5 5),Z4125,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1168 85),Z2011,Z2907⟩,⟨Z488,Z1328,(R u37 Z2287 37),Z3322⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R Z1548 u126 126),Z2479,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1040,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4150,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1199,Z2051,(R u121 Z2932 121)⟩,⟨(R u91 Z541 91),(R (R u91 Z1392 91) u123 123),Z2340,Z3449⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1627 u16 16) u28 28) u160 160),(R (R Z2562 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4068 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u37 Z1911 37),Z2798⟩,⟨(R u1 Z411 1),Z1223,Z2122,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z596,(R u21 Z1455 21),(R u15 Z2386 15),Z3525⟩,⟨Z921,Z1659,(R Z2616 u179 179),Z3922⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4089,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1128,(R u37 Z1960 37),(R u127 Z2850 127)⟩,⟨Z466,(R u121 (R u91 Z1265 91) 121),Z2201,(R u127 Z3252 127)⟩,⟨(R (R Z670 u69 69) u79 79),Z1511,Z2437,Z3641⟩,⟨(R Z957 u27 27),Z1732,(R u60 Z2649 60),Z3946⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
