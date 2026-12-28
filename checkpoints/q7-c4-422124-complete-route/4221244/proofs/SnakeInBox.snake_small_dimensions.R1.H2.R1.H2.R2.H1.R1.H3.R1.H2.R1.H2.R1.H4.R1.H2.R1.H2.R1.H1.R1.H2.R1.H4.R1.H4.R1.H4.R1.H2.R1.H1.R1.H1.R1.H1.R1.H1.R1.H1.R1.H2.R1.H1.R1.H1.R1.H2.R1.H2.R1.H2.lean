import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2080943 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315234853) (lf 122609976533143) (lf 3227973)) (node (lf 92919001391241) (lf 12349489318) (lf 53332622934096) (lf 10201423896)) (node (lf 1761431) (lf 1614019) (lf 2056427) (lf 117661166649416)) (node (lf 319523) (lf 1679437) (lf 9445872510601273245884) (lf 319523))) (node (node (lf 4630814725) (lf 4228243495) (lf 14967087323) (lf 3293521)) (node (lf 114910844559501) (lf 12685107379) (lf 59930162274341) (lf 12885426211)) (node (lf 6789122479188201341064) (lf 1026930679425286276) (lf 1648378493627121710) (lf 14362173526)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 3187075) (lf 125905424130181))) (node (node (lf 9597689991) (lf 11879702697) (lf 139103053766813) (lf 3244399)) (node (lf 46732801122323) (lf 139101174472891) (lf 131407277777095) (lf 123156577386536)) (node (lf 14966595735) (lf 118211393151111) (lf 1153052362330144944) (lf 14966595735)) (node (lf 15503532199) (lf 1712209) (lf 3227927) (lf 15503532199))) (node (node (lf 40133852209157) (lf 1532083) (lf 123710025162959) (lf 123154966773776)) (node (lf 47830433718291) (lf 1432179870104240174) (lf 7047258153) (lf 109964048269376)) (node (lf 10805780625) (lf 8560262138234951729288) (lf 16980599003) (lf 10805780625)) (node (lf 876589) (lf 123709085524113) (lf 3260715) (lf 876589)))) (node (node (node (lf 1106053) (lf 11879686285) (lf 999917878962077846) (lf 3293511)) (node (lf 95118293082253) (lf 11946737814) (lf 123710025179345) (lf 11275567144)) (node (lf 18143619751945) (lf 55530505183301) (lf 13429720636300764741676) (lf 13422649416)) (node (lf 55528894308389) (lf 6241755205) (lf 17181819102) (lf 55528894308389))) (node (node (lf 13221601413) (lf 16040468655) (lf 1810525) (lf 3277149)) (node (lf 7674638256168252850312) (lf 1548349) (lf 486445941139210276) (lf 14362001443)) (node (lf 7969822190145161560200) (lf 56630151028807) (lf 1958095) (lf 126458870415456)) (node (lf 125906229436549) (lf 7449747535) (lf 3260675) (lf 125906229436549))) (node (node (lf 11208351879) (lf 97318390276241) (lf 139103053652125) (lf 3187075)) (node (lf 46732801122309) (lf 106115557138605) (lf 1071984270166999238) (lf 138549740404776)) (node (lf 122056529363094) (lf 1646665) (lf 1153051262549885104) (lf 122056529363094)) (node (lf 1384489) (lf 53331750363153) (lf 3195173) (lf 1384489))) (node (node (lf 40134926082057) (lf 33538661720085) (lf 1843423) (lf 10470227992)) (node (lf 10268893331) (lf 1581121) (lf 128108608659625) (lf 125357211287616)) (node (lf 15100813457) (lf 745549) (lf 16846119099) (lf 15100813457)) (node (lf 876603) (lf 712789) (lf 3211569) (lf 876603)))) (node (node (node (lf 1597587) (lf 15906218149) (lf 119311441666201) (lf 3244363)) (node (lf 112711552835717) (lf 12953526441) (lf 123709890896033) (lf 1278036)) (node (lf 17593863929864) (lf 55531042021381) (lf 15906676909) (lf 15301640276)) (node (lf 88253503491431971867082756) (lf 14832771277) (lf 17249050817) (lf 88253503491431971867082756))) (node (node (lf 7231862348606289805445) (lf 1071953480082833550) (lf 53332555767885) (lf 3318163)) (node (lf 172051) (lf 35738221977645) (lf 9003056068993060733092) (lf 1925155)) (node (lf 120407060603027) (lf 56630687948871) (lf 16040714415) (lf 126459138850916)) (node (lf 56628003282983) (lf 14027448519) (lf 3350935) (lf 56628003282983))) (node (node (lf 13356032135) (lf 11879686289) (lf 1135030266232406172) (lf 9663963152)) (node (lf 99516071190675) (lf 139101174472877) (lf 1071983720075411622) (lf 12080283700)) (node (lf 35736342700049) (lf 468414498119122952) (lf 2056419) (lf 35736342700049)) (node (lf 468396903785332744) (lf 15101206735) (lf 3211559) (lf 468396903785332744))) (node (node (lf 92919001325703) (lf 32988905898004) (lf 14967038159) (lf 105563317338136)) (node (lf 10268893319) (lf 35738289045536) (lf 15638241449) (lf 138551351017536)) (node (lf 123705863938201) (lf 876635) (lf 8389492796) (lf 123705863938201)) (node (lf 1925293) (lf 712723) (lf 3244349) (lf 1925293)))) (node (node (node (lf 2483101701) (lf 1433647) (lf 119311374549144) (lf 3178833)) (node (lf 13892722831) (lf 106115288604825) (lf 9445746397715736690848) (lf 15436316774)) (node (lf 101715631349909) (lf 112713432342661) (lf 139104127590605) (lf 16912449620)) (node (lf 95119098552453) (lf 13758931085) (lf 17249050849) (lf 95119098552453))) (node (node (lf 4764803079) (lf 35737416605737) (lf 12839492374438441861196) (lf 3309933)) (node (lf 801725406134829203) (lf 11658630518499585720364) (lf 60480119693382) (lf 13087604776)) (node (lf 6936696433977169445004) (lf 127007486189767) (lf 17248936113) (lf 15435915366)) (node (lf 11745435815) (lf 13893165199) (lf 3277077) (lf 11745435815))) (node (node (lf 22541666164743) (lf 12953460881) (lf 1576312102422495310) (lf 13087408144)) (node (lf 99516071190661) (lf 139100905906333) (lf 7047274569) (lf 126455917625396)) (node (lf 10805813401) (lf 119311039013001) (lf 16980549861) (lf 10805813401)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 3326247) (lf 8560118009301034123428))) (node (node (lf 110510650499205) (lf 9002839869819446395028) (lf 1843297) (lf 117657945423896)) (node (lf 14429642899) (lf 1153027620096901296) (lf 893035) (lf 15033983072)) (node (lf 106113677861009) (lf 1794253) (lf 9445872513900345131228) (lf 106113677861009)) (node (lf 3288703013) (lf 51132995510293) (lf 3277119) (lf 3288703013))))) (node (node (node (node (lf 286725) (lf 7315365933) (lf 122060287959238) (lf 3342661)) (node (lf 110511187435657) (lf 12349489302) (lf 53332622934048) (lf 15771828248)) (node (lf 14429642887) (lf 1630403) (lf 1941613) (lf 123158724870216)) (node (lf 1351717) (lf 5436448837) (lf 140754267521246) (lf 1351717))) (node (node (lf 11074084997) (lf 7449468967) (lf 16846135515) (lf 3195219)) (node (lf 6493974569610265067656) (lf 12685107355) (lf 59380608049220) (lf 1597475)) (node (lf 7969714099905612644488) (lf 1026932878448541828) (lf 1958119) (lf 15772336214)) (node (lf 99517413499013) (lf 1695823) (lf 3195139) (lf 99517413499013))) (node (node (lf 10134560903) (lf 106114751783057) (lf 139103322218701) (lf 3285391)) (node (lf 29138736029701) (lf 103916399665309) (lf 131407277777063) (lf 125355600674856)) (node (lf 14966546575) (lf 7896134315035445444742) (lf 1071986469257216176) (lf 14966546575)) (node (lf 15503581351) (lf 53331750412361) (lf 3277079) (lf 15503581351))) (node (node (lf 22541666230281) (lf 1466515) (lf 15101321431) (lf 125353990062096)) (node (lf 47830433718279) (lf 174826644299834) (lf 57731139051561) (lf 12885590080)) (node (lf 12953329817) (lf 8560262142083443769480) (lf 16980598971) (lf 12953329817)) (node (lf 385059) (lf 14027399313) (lf 3309867) (lf 385059)))) (node (node (node (lf 1597573) (lf 15906250925) (lf 122060220711062) (lf 3342663)) (node (lf 112710479126669) (lf 12953526453) (lf 123709890961617) (lf 12080873524)) (node (lf 17593863946260) (lf 55531042054213) (lf 13429788191944845393964) (lf 138551887888456)) (node (lf 55528088969221) (lf 7315497029) (lf 16779165918) (lf 55528088969221))) (node (node (lf 11074183301) (lf 11745419407) (lf 53332555817045) (lf 3293533)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 9003074085041039229124) (lf 15033172003)) (node (lf 10537361555) (lf 56630687899719) (lf 1958063) (lf 15033262176)) (node (lf 810742502202318980) (lf 6375989319) (lf 3293443) (lf 810742502202318980))) (node (node (lf 13355835527) (lf 11879686313) (lf 1135030266232520908) (lf 3219847)) (node (lf 10182836929063844724740) (lf 106115557138589) (lf 1071984270166999206) (lf 105565196386356)) (node (lf 122056529363086) (lf 44535120453701) (lf 2056437) (lf 122056529363086)) (node (lf 26940786663433) (lf 12396576851988690042896) (lf 3227941) (lf 26940786663433))) (node (node (lf 79791760533807327459983364) (lf 4026966052) (lf 14967070935) (lf 10200834072)) (node (lf 10268893319) (lf 35738221944865) (lf 15638257865) (lf 126456722931776)) (node (lf 15101075617) (lf 876621) (lf 2072701) (lf 15101075617)) (node (lf 10994736881380318609442) (lf 745557) (lf 3309873) (lf 10994736881380318609442)))) (node (node (node (lf 106662426886276) (lf 15906349229) (lf 123709622395033) (lf 3260747)) (node (lf 112711552966797) (lf 12953526425) (lf 9445746397716005191888) (lf 14362574934)) (node (lf 88520954929301) (lf 11953868503918762827780) (lf 16980484301) (lf 15435874388)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 2105569) (lf 88255274378863047984037892))) (node (node (lf 1105927) (lf 1450033) (lf 68725987057749) (lf 3178861)) (node (lf 188435) (lf 68723839311925) (lf 9003074083391570215076) (lf 16912449571)) (node (lf 121506572230805) (lf 56630687883271) (lf 17248936173) (lf 15301697636)) (node (lf 56627600613383) (lf 14966989007) (lf 3178761) (lf 56627600613383))) (node (node (lf 7305658333200028598407) (lf 106114751733905) (lf 1826911) (lf 92368640737296)) (node (lf 99516339626131) (lf 103915996946589) (lf 1908841) (lf 117659824472116)) (node (lf 53328528744465) (lf 468418346611163144) (lf 2056371) (lf 53328528744465)) (node (lf 468400752277372936) (lf 14027448465) (lf 3227943) (lf 468400752277372936))) (node (node (lf 110511187370119) (lf 6936804533563976614036) (lf 14967038159) (lf 13087473688)) (node (lf 118207768879239) (lf 35738154827808) (lf 128108474212521) (lf 13423370312)) (node (lf 106113677893777) (lf 1486246157188972620) (lf 8389361724) (lf 106113677893777)) (node (lf 1532079) (lf 1522266157846528018) (lf 3277117) (lf 1532079)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 123159866572952) (lf 3211601)) (node (lf 11745222791) (lf 864792845361676440) (lf 9445746396616225063072) (lf 16912711804)) (node (lf 119309428007061) (lf 125907571875973) (lf 130307497500845) (lf 123159664394326)) (node (lf 125905692598437) (lf 15906611405) (lf 17249050817) (lf 125905692598437))) (node (node (lf 2617434119) (lf 35737416572945) (lf 12839492372788973043788) (lf 3342701)) (node (lf 1220629) (lf 11658900734477227950124) (lf 60480119693350) (lf 109962437656616)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 17248886961) (lf 138553901154406)) (node (lf 96218610196615) (lf 16040845519) (lf 3293461) (lf 96218610196615))) (node (node (lf 40133852209159) (lf 1482931) (lf 123710025195735) (lf 109960827043856)) (node (lf 99516339626117) (lf 9298023808194401697964) (lf 7047274537) (lf 12080472116)) (node (lf 10805813393) (lf 8560262142083443769540) (lf 16980549813) (lf 10805813393)) (node (lf 8560118009301034107016) (lf 123709085556881) (lf 3162411) (lf 8560118009301034107016))) (node (node (lf 92919001325701) (lf 9002857884217955877012) (lf 53332690051153) (lf 123155503644696)) (node (lf 14429642899) (lf 1153027620096901280) (lf 909419) (lf 15302418532)) (node (lf 123705863905425) (lf 1794255) (lf 9445872513900345131196) (lf 123705863905425)) (node (lf 4094042157) (lf 50583239688212) (lf 3350935) (lf 4094042157))))) (node (node (node (node (lf 286727) (lf 11879686309) (lf 122060287959190) (lf 3211591)) (node (lf 110512261243017) (lf 101167016493206) (lf 53332622835744) (lf 138548666662936)) (node (lf 1253401) (lf 1613893) (lf 68726792429645) (lf 125357748158536)) (node (lf 55528357437477) (lf 6241787981) (lf 17181917422) (lf 55528357437477))) (node (node (lf 13221568645) (lf 7449600047) (lf 14832853147) (lf 3342675)) (node (lf 7674566190327676371080) (lf 16845873339) (lf 59380608049188) (lf 13422362659)) (node (lf 7969822186296669536392) (lf 1630279) (lf 16040911055) (lf 138552827412566)) (node (lf 125906229502117) (lf 5436465223) (lf 3227907) (lf 125906229502117))) (node (node (lf 11208302727) (lf 12953460911) (lf 123709890863261) (lf 3342703)) (node (lf 46730922074117) (lf 139100906021045) (lf 128108608413863) (lf 126455112319016)) (node (lf 87971266216078) (lf 8486430125394151096454) (lf 1153052362329948336) (lf 87971266216078)) (node (lf 15503515783) (lf 53331750412305) (lf 3293463) (lf 15503515783))) (node (node (lf 40133852274697) (lf 12550824083) (lf 15101321431) (lf 126453501706256)) (node (lf 1252047976952643590) (lf 174826644299822) (lf 7047028777) (lf 117660629778496)) (node (lf 15100813465) (lf 8560262142083443753096) (lf 2056411) (lf 15100813465)) (node (lf 483375) (lf 15101206673) (lf 3326251) (lf 483375)))) (node (node (node (lf 1204359) (lf 12684992677) (lf 123709622509769) (lf 3162443)) (node (lf 95118293049477) (lf 12416622761) (lf 141302345474265) (lf 12886179904)) (node (lf 13745371906056) (lf 46734143692805) (lf 16980484325) (lf 14362001492)) (node (lf 55528894341157) (lf 7315628109) (lf 2105597) (lf 55528894341157))) (node (node (lf 13221666949) (lf 16040452263) (lf 68725987057755) (lf 3162463)) (node (lf 1204243) (lf 68723839311931) (lf 9003074085041039229092) (lf 15301640227)) (node (lf 12550643867) (lf 47833655336967) (lf 16040911055) (lf 15772418144)) (node (lf 1026915284316102788) (lf 7449731143) (lf 3318163) (lf 1026915284316102788))) (node (node (lf 11208417415) (lf 106114751766673) (lf 1008927827197264028) (lf 83572547584016)) (node (lf 10182981059645083369476) (lf 139101174472885) (lf 1044962122311188646) (lf 13087703092)) (node (lf 122056529330318) (lf 40136939708425) (lf 2007267) (lf 122056529330318)) (node (lf 26940786647049) (lf 12396644407632502292496) (lf 3309861) (lf 26940786647049))) (node (node (lf 84122371432583) (lf 4026966036) (lf 14967070935) (lf 92369177608216)) (node (lf 1253527) (lf 35738289143856) (lf 15638257833) (lf 12885778496)) (node (lf 88521223381137) (lf 745551) (lf 68726792364093) (lf 88521223381137)) (node (lf 1433773) (lf 696339) (lf 3178813) (lf 1433773)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 123159866687688) (lf 3293515)) (node (lf 9731956871) (lf 12416524441) (lf 9445746397716005191840) (lf 15033663584)) (node (lf 119307280507029) (lf 11953940561512800755716) (lf 16980484269) (lf 876628)) (node (lf 88255274414894044026257412) (lf 14832738501) (lf 2105537) (lf 88255274414894044026257412))) (node (node (lf 1543577607) (lf 35737416622121) (lf 68725987057741) (lf 3195245)) (node (lf 10134659219) (lf 68723839311917) (lf 9003074085041038983332) (lf 98967321215016)) (node (lf 121506572230797) (lf 12027664488512367419398) (lf 16040960209) (lf 15772450916)) (node (lf 10846892702916925472774) (lf 16040730831) (lf 3178773) (lf 10846892702916925472774))) (node (node (lf 1122313) (lf 12953460905) (lf 53332690034775) (lf 98965710602256)) (node (lf 86321931657349) (lf 139100905971885) (lf 7047274597) (lf 123157382692916)) (node (lf 53330676293657) (lf 468418346611146760) (lf 1859763) (lf 53330676293657)) (node (lf 468400752277356552) (lf 123709085556937) (lf 3260711) (lf 468400752277356552))) (node (node (lf 84122371432581) (lf 9002857885867424759972) (lf 1827031) (lf 109961363914776)) (node (lf 14429659287) (lf 106115557171377) (lf 15638012073) (lf 1597524)) (node (lf 123705863938193) (lf 1695949) (lf 68726725247036) (lf 123705863938193)) (node (lf 128655344124076) (lf 6241820693) (lf 3162431) (lf 128655344124076)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 1794139) (lf 3244369)) (node (lf 13892968591) (lf 1531963) (lf 15504023779) (lf 11274616867)) (node (lf 119309428072601) (lf 125907840311429) (lf 9298226494919463764140) (lf 125358687682646)) (node (lf 99517145063557) (lf 14832738445) (lf 17248821441) (lf 99517145063557))) (node (node (lf 4764917767) (lf 11215841098488869093392) (lf 139103322218715) (lf 3162479)) (node (lf 29138736029715) (lf 106115557187765) (lf 57181517430822) (lf 11274977320)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 17248690353) (lf 16912449643)) (node (lf 127005338443943) (lf 16040714383) (lf 3326229) (lf 127005338443943))) (node (node (lf 40134925950983) (lf 12550840499) (lf 15101321435) (lf 9664364560)) (node (lf 810733704834072708) (lf 9298023808194401632412) (lf 57731273269289) (lf 138550545711156)) (node (lf 12953329821) (lf 7969930299079227113608) (lf 16443547829) (lf 12953329821)) (node (lf 385069) (lf 14027432081) (lf 3195179) (lf 385069))) (node (node (lf 110511187370117) (lf 9002857885867424645268) (lf 53332689952801) (lf 125354526933016)) (node (lf 1237127) (lf 1153027620096835744) (lf 1941739) (lf 16913031292)) (node (lf 123708011454617) (lf 1925327) (lf 9445872513900345000124) (lf 123708011454617)) (node (lf 7315267629) (lf 1761367) (lf 3178821) (lf 7315267629))))) (node (node (node (node (lf 1161947396767268868) (lf 12685025453) (lf 118761685827734) (lf 3227975)) (node (lf 86321394720901) (lf 12349390998) (lf 53332488618016) (lf 1277987)) (node (lf 18143619768329) (lf 46734412161093) (lf 68726792429613) (lf 126457259802696)) (node (lf 29139809902597) (lf 7315529805) (lf 17181917406) (lf 29139809902597))) (node (node (lf 11074117765) (lf 11879702695) (lf 1126021967399051418) (lf 3244381)) (node (lf 7674638256168252850316) (lf 1126003273486450842) (lf 57181383196708) (lf 688163)) (node (lf 7969822190145161576584) (lf 47834058006599) (lf 16040911023) (lf 125359358771296)) (node (lf 125905692565637) (lf 6376005711) (lf 3252619) (lf 125905692565637))) (node (node (lf 13355786375) (lf 11879702673) (lf 139103322218653) (lf 3252619)) (node (lf 46732801155093) (lf 139100906021021) (lf 131407143297191) (lf 11275165736)) (node (lf 999887088542466190) (lf 8486466157489704943750) (lf 1153052362061512880) (lf 999887088542466190)) (node (lf 1035923583082487942) (lf 53331750395977) (lf 3178789) (lf 1035923583082487942))) (node (node (lf 40134926016521) (lf 1482805) (lf 15101321423) (lf 138548129792016)) (node (lf 10268893331) (lf 174826577149998) (lf 15638257893) (lf 123158187999296)) (node (lf 12953329809) (lf 647245) (lf 2056379) (lf 12953329809)) (node (lf 876591) (lf 8265082710607389065360) (lf 3178801) (lf 876591)))) (node (node (node (lf 1597575) (lf 11611185293) (lf 123709622509721) (lf 3195211)) (node (lf 112710479093893) (lf 12416622745) (lf 141302345474257) (lf 13423050824)) (node (lf 17593863946248) (lf 55531042086981) (lf 15906676941) (lf 15033172052)) (node (lf 55528894275589) (lf 14027432133) (lf 17249050849) (lf 55528894275589))) (node (node (lf 13221798021) (lf 16040452239) (lf 68725718605909) (lf 3211615)) (node (lf 1543675923) (lf 68723570860085) (lf 8707908163813707907236) (lf 15435874339)) (node (lf 14698127515) (lf 56629748359175) (lf 16040911023) (lf 138553498501216)) (node (lf 1368103) (lf 7449862223) (lf 3326211) (lf 1368103))) (node (node (lf 13355901063) (lf 12953460909) (lf 1135030266232520860) (lf 10470162448)) (node (lf 86321931657363) (lf 106115557073053) (lf 1071984270166769830) (lf 109963242962996)) (node (lf 1318945) (lf 468418346611163204) (lf 2007219) (lf 1318945)) (node (lf 468400752277372964) (lf 123709085573321) (lf 3326245) (lf 468400752277372964))) (node (node (lf 110510650499207) (lf 3557064724) (lf 1827035) (lf 98966247473176)) (node (lf 14429659287) (lf 35738289143840) (lf 15638241481) (lf 15772155968)) (node (lf 106113677893785) (lf 876623) (lf 8389492828) (lf 106113677893785)) (node (lf 1532077) (lf 745559) (lf 3195197) (lf 1532077)))) (node (node (node (lf 1409359877) (lf 8707709976289488437388) (lf 123159866687640) (lf 3342667)) (node (lf 11745239183) (lf 106115288703145) (lf 9445746397716005126304) (lf 15302099044)) (node (lf 88520954912905) (lf 125907840344261) (lf 15906480301) (lf 1925204)) (node (lf 99517413531813) (lf 15906480325) (lf 17248821441) (lf 99517413531813))) (node (node (lf 2617319431) (lf 26941189333009) (lf 68725718556749) (lf 3244397)) (node (lf 10403111059) (lf 68723570810925) (lf 1892455) (lf 105564391079976)) (node (lf 121508719730829) (lf 118211393167559) (lf 16040960177) (lf 138553766936676)) (node (lf 10847144907794593103878) (lf 16040714439) (lf 3195157) (lf 10847144907794593103878))) (node (node (lf 22541129293831) (lf 11879653521) (lf 53332690001999) (lf 105562780467216)) (node (lf 99516339658901) (lf 139100905971869) (lf 57731273498697) (lf 125356405981236)) (node (lf 53330676293649) (lf 119311039013063) (lf 137455329886386) (lf 53330676293649)) (node (lf 128104984289447) (lf 14027432137) (lf 3309863) (lf 128104984289447))) (node (node (lf 92918464454789) (lf 9002857885867424759956) (lf 1827023) (lf 10201235480)) (node (lf 1237139) (lf 869298094524989600) (lf 1049465172316979368) (lf 14362894422)) (node (lf 123708011454621) (lf 1679555) (lf 141304224768189) (lf 123708011454621)) (node (lf 1417261) (lf 5704818709) (lf 3211583) (lf 1417261)))) (node (node (node (lf 4630683653) (lf 7449485359) (lf 6376104027) (lf 3260753)) (node (lf 927837190414786694) (lf 4228358203) (lf 1876069) (lf 12080021539)) (node (lf 119309428007049) (lf 918844288368394372) (lf 1957999) (lf 126458199326806)) (node (lf 125906229469349) (lf 15906480269) (lf 3162371) (lf 125906229469349))) (node (node (lf 4765048839) (lf 11215908654132681342992) (lf 123709890977949) (lf 3211631)) (node (lf 46730922074131) (lf 106115557187741) (lf 495453140528185382) (lf 117659019165736)) (node (lf 10805797015) (lf 127008023109831) (lf 1153052362330144976) (lf 10805797015)) (node (lf 11342766215) (lf 8781650092566125265038) (lf 3162391) (lf 11342766215))) (node (node (lf 22541666164741) (lf 12148170899) (lf 15101321435) (lf 117657408552976)) (node (lf 1237015) (lf 9298010295745849426076) (lf 7047258185) (lf 13087801408)) (node (lf 15100813469) (lf 8560226109437932765320) (lf 2072827) (lf 15100813469)) (node (lf 483373) (lf 15101206729) (lf 3244331) (lf 483373))) (node (node (lf 110512261111941) (lf 12013854871) (lf 53332555735073) (lf 126454038577176)) (node (lf 14429642887) (lf 1153027619828400288) (lf 1958123) (lf 13422461000)) (node (lf 303139) (lf 1053962173398220994) (lf 9445872513899808129212) (lf 303139)) (node (lf 4094009381) (lf 51682885550102) (lf 3195205) (lf 4094009381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ce139854f04f9 0x126a13ec25b0505 0x152c2bf473f8b2e 0x31c136457f8b02) (w 0x1d0623884028b03 0x12d23a1c0c70215 0x132a257c4af0a9a 0x3bc20244b58aaa)) (q (w 0x4ac06981388a9b 0x39c07580128e8b 0x118419b840881d7 0x175632185d48e8f) (w 0x1d262af85910af9 0x15f23a5c64b0c1d 0x156c3a4474d8abe 0x165c24a474f859a))) (q (q (w 0x14e19e80528ea3 0x1d4e14982950d6d 0x1d4c33682910ce1 0x1d5619d84068ea7) (w 0x15ea3abc4650809 0xcf420447598abe 0x1d362c7874c8eb7 0x126a3aec4d50e4d)) (q (w 0x14342bf475f87be 0x16b62d685c48ec3 0xdcc2f186310c29 0x14ac0fa45c583d6) (w 0xcf4009476389fe 0x1d9e0b182fe8ecb 0x17960f585b10bc9 0x15f23b4c2630505)))) (q (q (q (w 0x7d23b5c2d70ab6 0x11d42a6476d8ac6 0x170632385c08edf 0x1dc614782950d69) (w 0x11243b9c5130afd 0x1dde2af876a8eeb 0x1d923bcc2d704ed 0x5f437147658606)) (q (w 0x1194204477b8e1e 0x178e2f181ea8efb 0x15e23b5c4470ed5 0x4c4213477f8a9e) (w 0x1e0612581da8263 0x1e0e07786f701d5 0x1de2075c6f501d5 0x4a23bcc25b0ab6))) (q (q (w 0x157c2c1478581aa 0x1e26033864c8f0f 0x177c3c5c6470b49 0xb540fa478d800e) (w 0x1e2c30842c5858a 0x15c23c5c373000e 0x1104213478f8a06 0xb640fa4791825e)) (q (w 0x16c42d742c7858e 0x16be130855685b3 0x7d22d8c189039d 0x36c3bc479384c2) (w 0x62427184a68ef3 0x1ba418586e08f2b 0xec428b837e8f2f 0x1e6618185470a82))))) (q (q (q (q (w 0x1e6e2a3820b0a7d 0x7d23cec53f0a3a 0xacc179479f8ace 0x1e8e0ae82fe8f43) (w 0x15ba3d2c3c1090d 0x169400347a78a06 0x89c17c45a58b4e 0x151c1c9851c8b4f)) (q (w 0x138c1a847a98a82 0x1eb609681488f57 0x1eaa3d7c063021d 0xacc2b947ab80d2) (w 0x1ece1c5856e8f63 0x1ed60e187930505 0x9d23dbc0bb07f5 0xf2432a47b984b6))) (q (q (w 0x6f60de81f48f77 0x1ad23c6c78d03d5 0x7aa3dec6b70f62 0x1a41a845df8bbe) (w 0x184630883728f7f 0x7d23e0c2bd03e9 0x9da3e1c2d30586 0x31c13747c5841a)) (q (w 0x1f26063868a8f8f 0x1f2e03480650ca5 0x1a3e6c1550d19 0x5222cfc5a10b3e) (w 0x37c1ff45a18256 0x1e7e280879e8f9f 0x120a3e8c17f0f8d 0x157c2c247d388a6)))) (q (q (q (w 0x1f5e06181108fab 0x1f660c484e303a1 0x120c06f84530809 0x1f7604480a68fb7) (w 0x1f623efc251014d 0x4ac05c47e180d2 0xdcc3a5862e8fc7 0xa8c16d462f88b2)) (q (w 0x27e115809e8547 0x1f0216dc23b05e5 0x53c24b474b8592 0xe4c2a047c18852) (w 0x1a40e943938a8e 0x1f9e04b80a88fcb 0x7d23f4c0890279 0xbfc17d8207057e))) (q (q (w 0x1fb607d84068fd7 0x196a3f7c4630b0d 0x7d23f8c06900c6 0x161a15fc2bf059e) (w 0x192c2ff47f388d2 0xa0a3fac61b0bff 0x127426547f781be 0x4a401182788ff3)) (q (w 0x9143f5402381b2 0x118424c47fb85fe 0x10fc24a47fd87a2 0x3c40e347ff88b6) (w 0x20061408283044e 0xa023c2c07d0f09 0xa12261c5850986 0x8c2401c1af01be)))))) (q (q (q (q (q (w 0xc9425e4805812e 0xa9e09682a6900f 0x162a404c4630805 0x165c3f7480b898e) (w 0x139426d87068fdf 0x203e286857a901b 0x1a408c09b0299 0x139c26642d985b2)) (q (w 0x9143a544cd893a 0x205604b814c9027 0x9e240bc0950151 0xa0240cc55d0352) (w 0x157c2c2881b845a 0x1f163e28278903b 0xa1a40fc2a50aad 0xf940554821844e))) (q (q (w 0x209619584bc9047 0x209e12d881d0589 0x7d2414c79f0b09 0xb7a160c2d10582) (w 0x1612168c1ed03e6 0x127426442df8aa6 0x208641082fe9057 0x16242c3852b0f3d)) (q (w 0x96c0768282905b 0xbfc40982fa905f 0x12ce2a884b29027 0x1cda418c79f0b0d) (w 0x6b2419c70b0616 0x27a41ac027041e 0xc0c1a3409f8092 0xd161818344868f)))) (q (q (q (w 0xc8a1a1c3030685 0xc0418f43238602 0xc061808320863f 0x1472190c40d0e8d) (w 0xa2c13e44fd89fa 0x1d1e147882e8a3b 0x1422285c4f90a15 0x6040da450989f2)) (q (w 0x6de0c081b6836b 0x14820c8c17f0321 0x5fc0c9452189f6 0x6560bf81948327) (w 0x1e62417c4d71049 0x16ac00341f183e2 0x168e2d180068b57 0x7aa003c5a9000d))) (q (q (w 0x17740f545a98bb6 0x7ae2f081ea8bb7 0xdca2eec60d06e5 0x184c1b945e18c1e) (w 0x183e30a83728c1b 0xfca1b9c61706e5 0x188c1f946138c4a 0x17d632485f487e7)) (q (w 0x18b22dfc6490b7d 0x192431e46158c92 0x16a632485a88c2f 0x16da2eec6490bb9) (w 0x192c2e445b78c96 0x17be32585ee8b93 0x168a311c64b0c69 0x192c2ed45a38c96))))) (q (q (q (q (w 0x178632585e08bb7 0x172a1f9c64b07e5 0x191c2e945cb8c8e 0x180632386008ba7) (w 0x187a303c6470c0d 0x190c003461f8c86 0x7ae32181ea800f 0x16ea306c6430c19)) (q (w 0x18c430445bb8c62 0x188631886208c13 0x16aa312c6310c55 0x18c430745ab8c62) (w 0x173e2fd85ce8c1f 0x16f22ecc5fb0bb1 0x1a8c00945bd8bf6 0xc0e18180128bf7))) (q (q (w 0x4a1bbc3770025 0x1bec009462b8d72 0x18c637980128c5b 0x4a31ac6f50025) (w 0x1bf4009463d8dbe 0x191e37b80128c87 0x4a324c6730025 0x1b34009464b8df2)) (q (w 0x4e32c80128ce7 0xdfa008c01106fd 0x3c1bf400b8016 0xdfe3da8286801f) (w 0x9aa32cc18904dd 0xacc34d46a38312 0x139427087048d73 0x143c1ec853e8d9b)))) (q (q (q (w 0x1f1416e82768dbf 0x171216ec5530ace 0x129c27c81fd0716 0xcb42d246f3894a) (w 0xb72196c3ff07e2 0xacc34542dd8a96 0x119c1e884928deb 0x1b3c26f86d68def)) (q (w 0x3c407486728df3 0x148c0e084ca8df7 0x9d237ec4f1093a 0x20d409e402b8056) (w 0x1e2a3dac2730f33 0x129a41bc3ed07d6 0xfec05d82730306 0x15f4105876c9073))) (q (q (w 0x6cc3c6420b8afe 0x157c2c341b18362 0x60c0d781ce8edb 0x16a42f682ba8f1b) (w 0x93412181f49077 0x20f60698634849b 0x1e00385c301c9 0x170e2ed85f705cd)) (q (w 0x158c41fc25d054d 0x160a126c2fd049a 0x73a420c51f08a6 0x1e42421c18102fe) (w 0x2e23c8c56108da 0x4ac12f80b981f2 0x21c31680f981a6 0x2fc01d8006908b))))))) (q (q (q (q (q (q (w 0x44408781d3018a 0x40414148479086 0x212e12d828b1093 0x200e0e788030215) (w 0xb92426c4750ed9 0x162a171c2e303ca 0x60c13d42e588ea 0x214612d884f8176)) (q (w 0x21322b1c5630af9 0x62c18948538b22 0x200a42ac4a3094a 0x1ee413b81830176) (w 0x1a32401c25b0516 0x20ea42bc65702b6 0xe6c2be48598406 0x3c008863c90b7))) (q (q (w 0xc2c1aa485d8016 0x50c053485f80d2 0x21c03c80aa8287 0x218e2c882fc90c3) (w 0x1f32432c5910ed9 0x205a433c14f10c6 0x254029481780de 0x212c3e6486980de)) (q (w 0x5fc25286ac90d7 0x21be034810e90db 0x121a3adc0ff0eb5 0xb2c34d48718866) (w 0x68c1cd821690e7 0x7d400580db027a 0x4bc096862d108a 0x52404a8099012e)))) (q (q (q (w 0x211607c8735029a 0xc9419d84b90e75 0x21de2c8875890eb 0x21e616b855b0a06) (w 0x218407c88170c79 0x21e443dc65707c6 0x54c0aa814f0466 0x1f34166886690f3)) (q (w 0x21e6119887910cf 0x142c31983eb0bb9 0x121c2418387074e 0x205c321487d89f2) (w 0x199c07c83e310c2 0x54c43c887f8d36 0x8cc0fe887d029e 0x53c16b886290f3))) (q (q (w 0x54c0aa814f10f6 0x96c13d486790ce 0x43c01d81d090f7 0x16343b6488180b2) (w 0x120c442c4531107 0x219e1198867110f 0x21fe0a7815310fd 0x22262ca815d05f9)) (q (w 0x404205488b8596 0x185c2908875111b 0x8ec11a83cb0c32 0xe9c34d888b0de2) (w 0x21fc243848308a6 0x21e4251830f10ce 0x101a433c2330692 0x1e5c3d583250202))))) (q (q (q (q (w 0x41420d88530dc2 0x1bc243ac15508f2 0x21d60aa88751096 0x21e62ee86330a15) (w 0x20ca43ec1fd10f9 0x21d443e84a3110e 0x17c0e8486790ce 0x21e627c887890eb)) (q (w 0x218a43ec1550dc5 0x1b8c0a78233059a 0x60c0e8486382aa 0x223e2ca82fc9117) (w 0x224611f85a90bcd 0x1bc4449c2cb111d 0x53c0aa88630d36 0x1862431c8670466))) (q (q (w 0x22561e586198bba 0x332285c1fd0a15 0x201244bc59f0b6a 0x7d429388058386) (w 0x226632e87170e26 0x44244dc58d0f0d 0x8ec371489d803e 0x218e4318886913f)) (q (w 0x8b627f822d0589 0xa2c17c82c91059 0x3ec32142c98b2a 0x218c38c48878206) (w 0x25431e486390ce 0x3e40a683e310c2 0x224c37086570202 0x54c0aa814f10d6)))) (q (q (q (w 0x114c119885f10cf 0x224c371447d88fa 0x21ae0aa814f10d6 0x21aa450c4f90add) (w 0x74223ec23308fa 0x15d2451c18102fe 0x141e28381fb83f6 0x2284452c3eb0c5d)) (q (w 0x128a453c487074e 0x229c454c505061e 0x22ae1568572914f 0x2bc066800101c9) (w 0xf2c0348111021e 0x18842b785050003 0x179c2f585b70b7e 0xe9c283823f0bd2))) (q (q (w 0xa2c371423f890e 0x74405d818304e6 0x17bc15c45b78222 0x16dc03483cb0c36) (w 0xe9c13385730552 0x14142b742b9890e 0x79410d82b88b6f 0x16dc2838267047e)) (q (w 0x188400041e588fa 0x22842f185bb0b5a 0x22ac24385b7074e 0x8fe3fa83ca8003) (w 0x228c25380690626 0x8d4000800302fe 0xe9c283826703ca 0x623e84870b6e)))))) (q (q (q (q (q (w 0xaa40f2c8890d21 0x229c000889f0ae6 0x6431823308fa 0x101215cc47510cd) (w 0x141e23a847d8202 0x41415c83490836 0x4241823308f2 0xae601e84bc8003)) (q (w 0x12ea2ddc05901c9 0x4422dfc21f0436 0x20da2f3c05f018a 0x12e2187c3fb061e) (w 0x22722f5c3ab075e 0x2bc16c47f580be 0x7340c58111021e 0x219e166887290c7))) (q (q (w 0x1bc215cc03b0571 0xe0c1894873909a 0x227e2918546913b 0x21d2451c06903a1) (w 0x18cc31d859f10c6 0x156c16687b890c7 0x147437142cd8516 0xdb41b483ca90eb)) (q (w 0x22b629587d486d3 0x12940ef838d10f1 0xe3425446f38de6 0x2fc21d48af8712) (w 0x22ce08082889163 0xfe425148b584b6 0x15f242ac855116f 0x1bb245cc27b0aa6)))) (q (q (q (w 0x116245dc73d0e9e 0x10c406685b50c2a 0x22f6057841f06ce 0x1bc245fc41f0c5d) (w 0x9ca460c58d0b2a 0x21ca461c28b10ce 0x128a462c8c11096 0x156c45c48c7871a)) (q (w 0x232629185889173 0x10ea465c73b08ea 0xfe418986010c4e 0x22fc442873c8877) (w 0x13ac1f185428c03 0x199c39d870b0a46 0x8cc281858d0c4f 0x13ac19d84c8917f))) (q (q (w 0x220c38c48cd8a46 0x20b245bc8bf116e 0x22dc46588b905aa 0xeac00383530572) (w 0x10a4229847b0c02 0x62c0c1823b0002 0x43c08880af0176 0x11ee4628155039a)) (q (w 0x17fc311850b10a9 0xb922ffc3cb0c36 0x15dc12d8289045a 0xfe438c855b10f6) (w 0x37c003803d0f56 0x62c0c180af0176 0x5540e6810f0222 0xa2411687d48aef))))) (q (q (q (q (w 0x232c12d88b9045b 0x180606f80070572 0x8ec21485ff0aee 0x2bc05d818b0306) (w 0x5540e6810f0222 0xae423a88b68aef 0xf0c30080af000e 0x10a423d84850aee)) (q (w 0x62c0c1823b0002 0x43c08880af0176 0x11ee4628155039a 0x11ec1c288bd0909) (w 0x7340c5810f0222 0x23140aa800104ce 0x15de20f86f288f7 0x22bc2bb85ff0909))) (q (q (w 0x17fe08780690216 0x18e443186251161 0xdb421d84a90a16 0x1a402f81cb0bfe) (w 0x22bc440810f0216 0x10ee28584a486db 0x22bc1e5861b0c46 0xb6431d843a8a17)) (q (w 0x121221dc111015e 0x1292285c5770a16 0x8cc2c686270a06 0x15dc3b688ca8aef) (w 0x17fe22983ab097a 0x156c2af822d0af9 0x12f412d85771196 0x142c2ff8485074a)))) (q (q (q (w 0x10a421d80690396 0xdb406f88af1102 0x8b60aa823b046a 0x8b41b6c7f5094d) (w 0x23140aa800108f6 0x10ee2c6884c845b 0x16342af85030af1 0x8b4359886d0ab6)) (q (w 0xd4a116c0010852 0x13e4252447b80d2 0x10cc119886a8a17 0x17fe1e183528aef) (w 0x15dc08780df10e9 0x12122bbc1cd0866 0x2262300c4590796 0x131c389462585a6))) (q (q (w 0x21ec2a5858b0816 0x96c14486910c4a 0xdbc2d4829d08ea 0x1a9c21684350c02) (w 0xa7630a81830866 0xd4c1e187150bb9 0xf415c861f053a 0x33444b85b50b72)) (q (w 0x44406f80bb015e 0x55411d8235021e 0x7e40e6818b0aee 0x10b421a823304ce) (w 0x225a066c4330d4e 0x56c32e41f9815e 0x15de0e28712853b 0x10cc35380b3000d)))))))) (q (q (q (q (q (q (q (w 0x4422dcc1551102 0xdb42dc460180d2 0x2c444b436d82aa 0xdb4087810b00be) (w 0x220421986a704ce 0x411680cd02aa 0xdb61658690819b 0x10cc11986e303ca)) (q (w 0x6000822d019a 0x33600084330e21 0x6b62bf85150359 0x218405480950c59) (w 0x2fc088805502b6 0x213c08840ad815a 0x2b2116c0591102 0x444034870507c6))) (q (q (w 0x179c3568007017e 0x20d40ad80aa815b 0x2ec382827b07c6 0x43c085805500d2) (w 0x8ec331822d015a 0xb5c2ad82330392 0x2b612d87370d2e 0xb342cd87790359)) (q (w 0x72405686e90516 0x1cdc34b82d70852 0x166c12640ad8e22 0x1a5c374866305ae) (w 0x2b40a7815502a6 0x439a80cd0e6e 0x172c0ca8880815b 0x3362f185df0b56)))) (q (q (q (w 0x1c11682d70d2d 0x33445587370ab6 0x1ab439982670166 0x2ce12d81550bce) (w 0xcec1af802f0645 0x9ec25e873109d6 0x1cdc1c0855b05ae 0x182c45583cb066a)) (q (w 0xb6406686970c3a 0x2ec05f87050b4a 0x15403480590396 0x96c059810f0216) (w 0x8ec356873304ce 0xe9c1e08239046a 0x121c38881550bce 0x18b2059c1550906))) (q (q (w 0x3360058011001e 0x6b622982c90dd1 0x120a0e5c1fd03f5 0x1a5a0d6c233035a) (w 0x1ba40d6814f1126 0x8cc00080ad0166 0xa7c42185c28003 0x106a056c2f305e2)) (q (w 0x2ce202840b0676 0x71a0d6c5230b15 0x96c14485770166 0x18bc1d584bd0167) (w 0x11d405941fb88a6 0x22541d284bd0167 0x18c0fdc1fb090a 0x86411081d300d2))))) (q (q (q (q (w 0x11e408280df015a 0x7ea056c2f10392 0x170c10c82210202 0x2b4087806900c6) (w 0x210c0e48479020a 0xbcc15a82f1053e 0x2b621a842d0e2a 0x176c0c282030949)) (q (w 0xa7c17388430bee 0x62c02f81d483f7 0x2b421d8718845b 0x17b42fa82e6815b) (w 0x99c0fd81e10576 0x15f20fdc433053e 0x156c126c55f0b1a 0x1641f6859e859b))) (q (q (w 0x77415d88470bda 0xa7c421826703f6 0x10cc11682f305e2 0x7e2056c001015a) (w 0x74c08781110076 0xdb413941dd9086 0x42c0e780bb0306 0x147414080df035e)) (q (w 0x7e6371828b04b6 0x7e20fdc55b0e31 0x133a0fcc0ad0002 0x25431a436d8a46) (w 0x23043bb457781f2 0x21440ea457d8de2 0x15f434645b98222 0xbda2bec4330852)))) (q (q (q (w 0x1a6c333817304b2 0x170c2ad88028b87 0x170e43380630516 0x2ec461818303a9) (w 0x15f42e186258222 0x7e421980ad0002 0x21842bb80a8815b 0x197437f83e304b2)) (q (w 0x15403481f98d22 0x1bc03c86348afb 0x1a4407c865d0dfe 0x9640f241f983f2) (w 0x79634882cb0cba 0x170e056815310fa 0xd7a313c79910f5 0x22c10583230a76))) (q (q (w 0x14c05280a9044e 0x3fc037833d07c6 0x189c06d863d012a 0x1b8407c855b05ae) (w 0x1f3437786570de2 0x14e0a98155029e 0x196c2cd825905f9 0x96443f40a98e16)) (q (w 0x1d24105c1530cce 0x53c0a988670152 0x219c054820b0ab6 0x10cc42f80530153) (w 0x53c0a9847f0b86 0x2b60e48429015a 0x8b40ee80630539 0x532105c69104ce)))))) (q (q (q (q (q (w 0x36c08580df0aee 0x114c313865d0176 0x774031820b0d22 0xbcc11684830552) (w 0x40e482670dc6 0x8b40ee420b815a 0xc8e2298408853b 0x1c4a23fc6ef10b9)) (q (w 0x89411084bb035a 0xe9c1e5861b0bb6 0x121c24185b708a6 0xa74034806305e2) (w 0x1b8c17982b5055a 0x152c0fd86a70e2a 0x2b400082670416 0x19740b9857c8417))) (q (q (w 0x99c11681dd00c6 0x82e10580010d22 0xf2c05f85a50c39 0xa7602c8063061e) (w 0x16e42bbc2a90ae5 0x179c45488a1053a 0xe1c251457d874e 0x17bc15d459b8706)) (q (w 0x784376861b05e6 0x18c14e83cb03d2 0x1a3416b86f083c3 0x7842dc82a905e6) (w 0x15f42cd85e704ce 0x210c2438483074e 0x37c192832283c3 0x106c08783510906)))) (q (q (q (w 0x7841a480690616 0x2b40008479020a 0xec41b41e98416 0xa7408781d30647) (w 0x15f61d385e71142 0xa7c11081851075 0xbcc17881d503a6 0x15f439e86f1053a)) (q (w 0x121c241859b074e 0x43a2e1c8430bce 0xd24034841b0fb6 0x4140f4855b0b86) (w 0x2b4000826708f2 0x22ec14e41e98416 0x15f41d385e705d2 0x189424384830b36))) (q (q (w 0x121c241859b0afa 0x82c05680011086 0x13e419141e983d2 0xf0c251810f03a6) (w 0x44406283550b36 0x1a418581d502fe 0x410581e9053b 0x7e60fc86e283d3)) (q (w 0x74c105c1af1169 0x54c0fc80690647 0x40f4814f02aa 0x18f406f886883f3) (w 0x3e405d80db021a 0x128410581ce8bdf 0x42608483fb0ade 0x21c31e810110d1))))) (q (q (q (q (w 0x17bc2bb80f9027a 0x14c08481d3035e 0x1f340a781c90dc2 0x14e0a981550cae) (w 0x166c1e1803f0f15 0x217c1a883eb07da 0x82e185806903a6 0x14c03481d50316)) (q (w 0x14e0aa86a10dda 0x17be1658259111d 0x2a4084c1090645 0x14e0298153029e) (w 0xc2c25184f90415 0x1a40ea817f0316 0x40f481f900a6 0x4040594053815a))) (q (q (w 0x86411282210976 0xbc445582b50bb6 0x72423c810505e6 0x437188a11086) (w 0xe9c2db83cb0c36 0x18c05684870906 0x177c2e080e48153 0x210c17888ab0442)) (q (w 0x2bc0e9803b1142 0x1b8c01dc10f0222 0x2a2059c1d5030a 0x2b400080b300d2) (w 0x22741c1823e8153 0x12a411088588167 0xa7c42181cf0a16 0x187c1b4845881cb)))) (q (q (q (w 0xaec2f685f30c2a 0xa7c1d380e5030a 0xaa42dc80630166 0x8b413382f305e2) (w 0x7ec2438483074e 0x2a405680010dc6 0x2a403481dc8153 0x212c000822d04ce)) (q (w 0x2ce29487868153 0xa740f0855b0b85 0x2a4056800104ce 0x15f417488c481cb) (w 0x210c24384830b36 0x2a40568001053a 0xe5401840a981ca 0x18f423f80550306))) (q (q (w 0x4cc09a81d3039e 0x6bc0248099084a 0x40445a814d0292 0x1f340a7847501f2) (w 0x40a981550cae 0x792029c0a900a6 0x2a4056810902a6 0x554462800100a6)) (q (w 0xf4c05340538152 0x3fc31640a98132 0x56c07c884510c2 0x20b429c858a815b) (w 0x2b412882470f3e 0x114c01d80630cc6 0x121c24186970782 0xbcc1548433056a))))))) (q (q (q (q (q (q (w 0x1cdc01dc71102aa 0x55417982a9059a 0x3960d78288815b 0x43c0e9854f01be) (w 0x4418141098b72 0xec44187368267 0x2b4214848308a6 0xaa408480690e0a)) (q (w 0x1ba4000815505e6 0xe1c2b7400180a6 0x20b412782fc8077 0xb2c056c59502ba) (w 0x10cc24184530d2e 0x1d3c39b81098e22 0x7763b68736830b 0x10a424184530212))) (q (q (w 0x1422084c595030a 0x18b20c2c60f0c72 0x7861f18861102e 0x54c34b85ef0cc5) (w 0x14c0008109029e 0x14e28185488003 0x1f52084c4330905 0x114c08487370b1a)) (q (w 0x148c26485510b16 0x1cc419d84d30e22 0x427086cd09b6 0x3e412c81e083cb) (w 0x54c34b86e90cc6 0x13840f2814f02aa 0xb12000c0010d9a 0xb342c687870a56)))) (q (q (q (w 0x8d411c85e283c3 0x149c0e184ca83cb 0x1a4c16b82cc83d3 0x1c920fcc4330e4a) (w 0x120c22988a703c2 0x1c74270872303f2 0x1c920f0c0010e1a 0x114c38688a71106)) (q (w 0x13840f084290906 0x20b20f0c0010e3a 0x7e62ca82c9049e 0x44005800f0c8d) (w 0x96444441fb8e46 0x1a4c372865f0596 0x40f0815502a6 0x7862fc82e68003))) (q (q (w 0x162a105c33b0815 0x148c264823f8aa2 0x1654416429d8676 0x93c12288288593) (w 0x13ac14e42cd8b2a 0x13ac2918392853b 0xc8e192840885cf 0x71a1b4c3a70905)) (q (w 0x201c20544598206 0x142e16b88b88953 0x7d229cc4290905 0x9e22bec24f048a) (w 0xc94205459b8aa6 0x15dc41c45b981be 0xcdc19e81328b83 0x170e18c83648267))))) (q (q (q (q (w 0xd6a2edc2b505e5 0x9da012c363004a 0x96c424402b8056 0x17be294879c8bdb) (w 0x29a2f9c52b0b09 0xbc2307c247012e 0x141425146158b7e 0x17ac242461b8612)) (q (w 0x187e01f83348bd7 0x12e21b4c369090d 0x17ac1d4c3a9074a 0x189631f85208bd7) (w 0xa02313c5230a85 0x7041b646398372 0x196e23584028c7b 0xfea377c2010321))) (q (q (w 0x15c2188c311018a 0xedc1a246f38566 0x113a260c4c10e93 0x12121bcc45106f2) (w 0x15e2227c1530792 0xc2c2e044518a1a 0x1d3e41087ea8b83 0xd423bbc5230599)) (q (w 0x143c25747798616 0x1e6628785488f17 0xb0417c853710ed 0x1f5229bc7d50a56) (w 0x3d4203479d8b22 0x1eae03a862a880f 0x1b123e6c14f0fa5 0xd7a3e9c6bb09b2)))) (q (q (q (w 0x17f418a435f8782 0x22405543158b3e 0xc2c21488388bfb 0x69425647b58f6a) (w 0x127425647db8a22 0x170626f85c08fd7 0x16f61e185bd06e5 0x1fd606a80750241)) (q (w 0xa02401c0d30c55 0x70c29782df85be 0x205e02681c6900f 0x21e2414c1af050d) (w 0x38c16c48358402 0x18441b9832d01c2 0x20ee11381c6865b 0xfea422c3df0a91))) (q (q (w 0x36c40148478616 0x10b422a84829007 0xad40e582f29097 0x213e1ef8498909b) (w 0x14ac2c44851881a 0xf7c206849290ab 0x21762c6857890b3 0x1322431c3e5092d)) (q (w 0x160a433c52d0672 0x119c2c448698a46 0x13941a8486b8a52 0x14a423b858890eb) (w 0xb5c223874c90ef 0x21f611d82f08e9b 0x101243fc1690931 0x1022440c403009e)))))) (q (q (q (q (q (w 0x12b207fc0ff0682 0x57c24a43418a1a 0x2266032810e9127 0x1d6a228c55908a1) (w 0x18c088489d88ca 0x22be2318492914f 0x1622407c559101d 0x21fa458c3b3076a)) (q (w 0xacc135487f88d2 0xf7404580aa916b 0x157c16b880e916f 0x22e62c688ac85af) (w 0x13da45dc183095d 0xf7c1b244f78392 0x3c40398126917b 0x157c286885c917f))) (q (q (w 0x88c290485d8ab2 0x23162c7876c9187 0x70414248cb88c6 0x23461c78542919f) (w 0x234e12d855d04f1 0x6aa059c4670165 0xacc17741ab841e 0xdd41e885ee841f)) (q (w 0x4431a45ef8b26 0x235638b800f0016 0x7d43cf87c3107d 0x18d246bc251048e) (w 0xd1a46cc0cf01aa 0xd6c1b283b7008e 0x12f411181b486b7 0x10cc2b943b78972)))) (q (q (q (w 0x3c008864891b7 0xa1a341c6830016 0x103c20448dd81da 0x165c3fd48df81ea) (w 0x5fc45a48e18526 0x9dc05a85fa91c7 0x17ec06c881891cb 0x239e12d80f101d2)) (q (w 0x228a474c1811049 0x2451c17f0302 0x164c355841707fa 0x147c192835d0a8a) (w 0x140c25d84bd060a 0x1ab443686af094e 0x194427784eb07c6 0x744119823b00aa))) (q (q (w 0x228c35288eb9086 0xa3c34e86a10cd6 0x5fc0c0828d0516 0x41447548ed89a6) (w 0x23ae269817f0302 0x1ac29086170b65 0x12ec25e823b075a 0x13ac357884303a2)) (q (w 0x5fc00280030302 0x23ac1a484d303c6 0x1ae23188de8007 0xe00184f50d39) (w 0x5fc2d9c30b094d 0x23a442486a88c2f 0x185c35684e90d5e 0x1a9447684d304b6))))) (q (q (q (q (w 0x9f2274c6a70006 0x19ac30b86ad11ce 0x1a94274869d1146 0x23b435384d30006) (w 0xae01588e48007 0xc35082cb0d0d 0x169c26181c689d3 0xac2a585950502)) (q (w 0x23b4140804d09d2 0xc350851d04b6 0x13a62ca82f88057 0xac0dc81d70e96) (w 0x23b400186a10502 0x14da001c25b0d62 0x1f0c343402b8b22 0x147435041d784e6))) (q (q (w 0x164606986868a6f 0x237e2fd80db0d0d 0x96c14281bf0b22 0x13446f4591851a) (w 0x96c2c880b50502 0x6740eb4591851a 0x3dc07e81b90bf6 0x96c35882830502)) (q (w 0x1aa20ebc591051a 0x1a922c8c27d0202 0x70c3fc48df9146 0x23961f486a68ff3) (w 0x149c3fc45918b22 0x1ab419d84cc91cf 0x133627284e10d4a 0xc267833b11bd)))) (q (q (q (w 0x13342c8828f0cd6 0x75c34e86a90386 0x181c32044cd8a5e 0x12ec1d68521066a) (w 0x140c088a3097a 0x136c147866b03c6 0x1abc002c1d70d3a 0x78e2c888e5099a)) (q (w 0x151c1b18593082d 0xc9428f865107c6 0x12ec119823b00aa 0x60442181d1097a) (w 0x23321d6c3fd02fe 0x138435684cd893a 0x139435284db0d5e 0x133c47286a8899f))) (q (q (w 0x1a1a267c1d70d3a 0x5b4343452f81ae 0x194411d85368b23 0x210c29781210b22) (w 0x5fc0c081d100aa 0xa3c0eb869d099e 0x8cc274452f81da 0x75c34e84cf1086)) (q (w 0x78c358874b0516 0x1abc1f1862689d3 0xc27486a1075a 0x228c35288430466) (w 0x14bc33580630ca2 0x133c0bf818103a2 0x155a29bc1d70d3a 0x144424e85918f3e))))))))) (q (q (q (q (q (q (q (q (w 0xeb4357886d0aba 0x14dc28184e90d42 0x1a940f1800304b6 0x133c297866b1146) (w 0xa021d6c1d70d3a 0x1abc002827d08b2 0x1a940f1825b099a 0x1a74297866b1146)) (q (w 0x21b41d686a903ae 0x1aba002c4cf0a06 0x150c28f84cd0976 0xc119818107c6) (w 0x10341b241e3899e 0x129c355830507c2 0x140f186ad0002 0x1a9432883ad0d52))) (q (q (w 0x14bc33588a300c6 0x60442181d100aa 0x75c34e800302fe 0x442fd4003899e) (w 0x1f52002c00b001e 0xe5c18f41d78a46 0x11b4239800483c7 0xf2424340058d62)) (q (w 0xc471869e875b 0x11660cc81da87c3 0x19aa267c2610501 0x104c3af44e98fa2) (w 0x14de26f86168a5f 0xc34f817f04dd 0xb0629582c08bf7 0xbca30bc3b30935)))) (q (q (q (w 0x1dbc354462782aa 0x3bc354465191ca 0xbc18f469d91ca 0x12b42558449005f) (w 0x203c2a885590afe 0x1434343826b0552 0x1a9c35285370d5a 0x1aa40bf86510822)) (q (w 0x1946001869f11ca 0x17ee2fd80c70d4d 0x194433580030d3e 0x144c1ec85488ca3) (w 0x1d5620887548d57 0x2394354869d0809 0x139c25486ae8ebf 0x60407a85370d5a))) (q (q (w 0x1044352865109a6 0x1d7c47286a90d4e 0x6042fd866a8303 0x120c0c0030d3e) (w 0x239435486870eea 0x1acc13582a90302 0xf84001869f02fe 0x5bc358874e800b)) (q (w 0x1a8434382930d3a 0xc34f84e9000a 0xf8435040038d4e 0x5fe2c68002800b) (w 0xc35985950009 0x103444e400382fe 0x5fe2c681d6800b 0x12f20c0c5930ded))))) (q (q (q (q (w 0x135425d41d789aa 0xae626a82b887c3 0xb7216bc58d05ad 0x135425242dd8abe) (w 0x13a621b85b68953 0x204a1bec37d0bdd 0x138c42f45378516 0x17be2ca88128b6f)) (q (w 0xea2fdc16f11c1 0x13843984651886e 0x624253466b89b6 0x1a7640687d28d0f) (w 0x1a7e3f887890ce9 0x9ba343c4d50d0d 0x1640e8418f831e 0xc18a46a18366))) (q (q (w 0x1a962c78786862b 0xba353c59310c5 0xf7c20c46a9872a 0x12e2356c495092e) (w 0x1cd406646af8656 0x145416a857e819b 0x1b743a3868485ab 0x3400480dc8d63)) (q (w 0x167c2da80ca81bb 0x185c24a45b58006 0x1ace231840a8c2f 0x1bde1ec8445092d) (w 0x102239ac45d03f5 0x120a021c043008e 0x6c21c2c485070a 0xc2cf41b18006)))) (q (q (q (w 0x168e00185a28b3f 0xb623a7c003106d 0xc2d242d98006 0x16ae00185aa8b4b) (w 0x17922f1c0030bc5 0xc2ef45e58006 0x16a600185a88bbf 0xc3a0f5c00303d5)) (q (w 0xc003430f8006 0x171600185c4800f 0x22420f2c00303c9 0xc44b475f8006) (w 0xe001832c8edf 0xcb638e81890d7d 0x81610882050a85 0x8462ef85d30369))) (q (q (w 0x44005800f0c95 0xf5c29f472d8e5a 0xb641b947878a26 0x112422086828f13) (w 0x1f460b982fc8d07 0x15223e9c0fb0809 0xb043ce47f18a1a 0x1dfe2a9877e8583)) (q (w 0x9f23cec0c70d21 0x10c0914813851e 0xa4c141404381e6 0x7860f581e081e7) (w 0x18423dcc28d0f71 0x1e4a22ac45708aa 0x1e4e14382830372 0x36606c828f1031)))))) (q (q (q (q (q (w 0x132a40cc3070f11 0x6240ea483789ce 0x49c05a81289087 0x217e0a984868253) (w 0xd7a431c0c70219 0x205c141435f864a 0xb418f48178502 0x13fc28082e490db)) (q (w 0xa2419287ce85cb 0x35409044ff89a2 0x1f3e07a81268a03 0x48c06a80cf0605) (w 0xa5446e489182da 0x22761f58878912f 0x228e15582b10bc9 0x171246ec08306c5))) (q (q (w 0x104446e48df856a 0x23860aa82f091bb 0xbc2471c42f0add 0x1a40ea48e5829e) (w 0x23ae028834491d3 0x1c8a3d8c4330f61 0xb9638b83e905ca 0x175e1db85ab0bad)) (q (w 0x1dba025c04b0689 0x10cc2e0401f803e 0x1c5e0d783e08b83 0x128a309c2d90c25) (w 0x642377c4a70dde 0x16a431947238b9a 0x23be2d581e491db 0x121a1e6c6190799)))) (q (q (q (w 0xc261e38309118e 0xb6230cc2230bc9 0x15c2070c0e101c6 0xa3413e48c7855e) (w 0x83e0aa820e91e3 0x10e630686290871 0x532306c431090d 0x89425d4629813e)) (q (w 0x11d40d648f38442 0x1e56185879491eb 0x21f23f1c2630fc5 0x9a4253487d82ae) (w 0x3242d248f7908e 0x23ee23488c491f3 0x840ea48fd8d0a 0x23fe12d82888043))) (q (q (w 0x534024822b038d 0x240e0af89018512 0x142e2cc84470a15 0x1a9a481c4691205) (w 0x16220b4c16908d2 0x148c23489058b26 0x24262178572920f 0x242e21f844508fd)) (q (w 0xc52486c04d0501 0xa2218ac01b069a 0xb3c416434d8aa6 0x63413840ad815a) (w 0x15442c2418d8562 0x243e0ca81ce84e3 0xa1a488c2ad0ae1 0x740ea49138526))))) (q (q (q (q (w 0xf341aa4915802e 0x139c291882a922f 0x246e157826a9233 0x162a024c049038d) (w 0x213a1dec14d077a 0x9c0d5484f8826 0x6ae2918584804f 0x20da1c5c38b0a11)) (q (w 0x19ea41bc49d0a46 0x1d1c338491d8e8e 0x127427384aa923f 0x7d617281f49243) (w 0x1ea21bfc2e506fd 0xb9416347a985ca 0x1f0e17287c2858f 0xafa3a5c2e50e95))) (q (q (w 0xb9429b42bf85ca 0xb1617282c48a6f 0x2a413c2e5104d 0xb94007400b85ca) (w 0x461728010801f 0x15f2015c2e50055 0xb942f7457d85ca 0x1fee17287fa8bdf)) (q (w 0x17ea099c2e50265 0xb9446b45fb85ca 0x6f617281bc91af 0x1e4a160c2e50581) (w 0x228439e42e585ca 0x248e2ce85368f27 0x19ca48ec91d0da9 0x4432149258016)))) (q (q (q (w 0x59c0ae864e8c87 0xe9c1a7416790ae 0x3c49248578756 0x2b2493c011124b) (w 0x154c2c340ad8b2a 0x18aa494c0ed0506 0xc2495c00b0022 0x3c321492d810e)) (q (w 0xac42f146438016 0x31c36a492f8556 0x54432749318cf6 0x24d63e486689267) (w 0x1a5249bc15f092d 0x7d249cc15902ca 0x220c36e48119022 0x92c0fa493b8866))) (q (q (w 0x220c34d493d8482 0x15740cf87b8927f 0x2506220847e8f73 0x15ec2a482290589) (w 0x156c28983d70f0e 0x15ee29585448453 0x19223c3c25b0fed 0x1fde33480d301b6)) (q (w 0x233a495c00f1255 0x39c2d048cf84b6 0xc36186881881cf 0x168605f80c505b1) (w 0x206605d89390241 0x1fea49cc3d1092d 0x1eb40fa49438b3a 0x70425d8738928b))))))) (q (q (q (q (q (q (w 0xd724a3c4fb035e 0x132a1aec3d50632 0x1e7c41f43d58a4e 0x55c1d6483f83ea) (w 0x25262cc8450875b 0x252e06b87c304e5 0x12c4256802d03c5 0x10fc2228010805b)) (q (w 0x143c18b84ae83c7 0x10fc0f18924929b 0xd941d8834683c7 0xc6c257436186c2) (w 0x14221b2c4f30342 0x11a449444f391da 0x24961ec849a91db 0x224a4a7c3d70a91))) (q (q (w 0xcc43c4489388d2 0xac40c943318666 0x1342158c26d04de 0xf241a944d18686) (w 0x250622489408f13 0x157c2c283bb0ed9 0x1db60a987ae8777 0x205a3d7c153114d)) (q (w 0x14022d3c2810b4e 0x6a4258450180fa 0x15641a049518636 0x1b5c27086b48683) (w 0xdfe074837e92a7 0x20860b180ed1041 0x44005800f0c61 0x7d40de83d48c63)))) (q (q (q (w 0xf560cd8780837b 0xb1a3c0c2470fcd 0x17cc16347e7915a 0x15642af8759115b) (w 0x139c3f549558a1a 0xf161e284848fd7 0x15e24abc0ed024d 0x43a28cc5190892)) (q (w 0x70c144457980b2 0x26c11784d092b3 0x11ac205409b813a 0x36612d80d8813b) (w 0x2532117c28d119d 0x163c05944d189de 0x1aae2cc86aa8167 0x1462467c55d12a1))) (q (q (w 0x1f0c41f45198ab2 0x250e0bb8942907f 0x25523f3c58d0fcd 0x8ac04d494d8b1a) (w 0x8ae26b86ae8137 0xdfa18ac0390629 0x194088437f8526 0x20544a2495182a2)) (q (w 0x216e42d8758902b 0x9ba4a2c12f0291 0x5543344955830e 0x1134210858892b7) (w 0xb5c22884ef0452 0x157c40782c50a56 0x1b3435d42298b1a 0x1b0c26a86c4889b))))) (q (q (q (q (w 0x137c361495d8cd6 0x14fa226c6cd089a 0x203c1ef82c50a56 0x14342af858d0452) (w 0x14fe2aa82828453 0x6f649e81f10379 0x1b3636b84d50db1 0x1ca236bc29505c9)) (q (w 0xf5436b475d8eba 0x15221eac2950df6 0x1b5e17982330f4a 0x1bee33e84d50cfd) (w 0x7d249ec4d50d2d 0x158e2ad82c50ac6 0x257e26f84d50e0d 0x257c38284d90e61))) (q (q (w 0x6de01b81b68e0b 0x8c24afc17305fd 0xaac0f2409b8136 0x258e04c814c92c3) (w 0x15e24b2c38306a1 0x54444c457981c6 0x25a63f3877492cf 0x225a052c0950149)) (q (w 0x8ec48a48978382 0x1fae2ac87ea92d7 0x25b612a829905f1 0xa5e12a829705f1) (w 0x19024b7c45d10d1 0x114c1ff45d38ba6 0xb5616a856292e3 0x2082123c24703e9)))) (q (q (q (w 0xa4c17f45638526 0x7ac2fc417982f2 0x38602f80e083d7 0x1ce23ebc05f0fad) (w 0x1892410c4fb0456 0x8ac41785e10446 0x2f416c422b9042 0x219437646258186)) (q (w 0x10a415486d69043 0x157c286885d101e 0x1ba2432c58d0daf 0x1b3a4b9c6eb09aa) (w 0x1efa4bac6d909b2 0x3f414447bf8656 0x38c19983fe92ef 0xcac1f885d68667))) (q (q (w 0x25de0e289768baf 0x100a3aac0f50ea9 0x7d24bcc463081a 0x159c0f484c903e2) (w 0x1ddc2c285510aca 0x1c520f8c5950a46 0x1cf43c9c7930866 0x2416291890492f7)) (q (w 0x25ea4bec4630e72 0x1ce44be872b02fe 0x136c25c497d8e42 0x2606080875692ff) (w 0x13ec25c83251119 0x2604206870909b2 0x404390498188c6 0xae01586ec9307)))))) (q (q (q (q (q (w 0x12ea4c2c4d310c9 0xac0aa89851052 0xae27d897b0ab2 0x6243638947050d) (w 0x20a626a84f90952 0x1b6c12d87170509 0x260c01587331052 0x25f44c0872b09f6)) (q (w 0x128c399402b8e42 0x1214214834b08a2 0x163444184530906 0x13ec27c84d90972) (w 0xa164be897b0abe 0x1ebc05785a107e5 0x12121a5c3710eda 0x6d41a583cb110a))) (q (q (w 0x182c30385d90c3a 0x12ec01f83350c0a 0xdac0f3836f0972 0x1a044be897b09f6) (w 0x219437641e7850a 0x135436387330522 0x25ec0f384d309b6 0x79e340802b12fa)) (q (w 0x79c0aa84751041 0x79e390868112f6 0x37c03488630e29 0xc944bc86b30e12) (w 0x1b6c36384db0972 0xa1627d828b0522 0x136425c83250d65 0x1cac27d840d0e12)))) (q (q (q (w 0xa344bf86c6866b 0x1bcc36d434b89f6 0xc94465873d0696 0x1bb427c83350efa) (w 0x79c080872b050a 0x25f439086810056 0x3d420787568057 0x79c3c9872a83cf)) (q (w 0x1c84015843b0e7a 0xa16292882a8057 0x1a4a19ac3e90d21 0x57c19a813f080a) (w 0x1584213843d092a 0x16e41a9413f887a 0x19c32e434b821e 0xdae028828880cf))) (q (q (w 0xdbe36883e90da5 0x100a1b8c45d0b0d 0xc2c25143f3866e 0x158632c871c8a4b) (w 0xfce230840d07e5 0x16e60fd83e911a9 0x4fa2ecc3031011 0xcfc264413f88b6)) (q (w 0x22ac2ef452d8a5a 0xd41874605909a 0xc3e188810b0222 0x14648c8051106d) (w 0xfec01a801b0e9d 0x12f2303c10b0222 0xae408780370072 0x15cc45588de8c17))))) (q (q (q (q (w 0x2e613180b88c3b 0x1a0637183e90dc9 0x130a384c2bf0d21 0x81c0fa879f0542) (w 0x81e40382ff05f6 0xffa150c2610af9 0x43a17dc4b91082 0xacc13644c38f0e)) (q (w 0x1df61f4870e8e2f 0x1e1e238846b124d 0x1faa3c9c2b305d9 0x103c24c47af8a1a) (w 0x1a9623186a48fd7 0x201e1d48329069d 0x20262af858d101d 0x203e0a683b90815))) (q (q (w 0x203a410c0c111f1 0xd14205480f88e6 0x20ae2c485291053 0x1faa420c3b10689) (w 0x12e23f5c59708c6 0xc4a30fc4bb0c3e 0x10cc2b743138c06 0x21960a888a68c07)) (q (w 0x1aca442c1011029 0x102a453c3030202 0x3142d548df88ea 0x25c15f48f9817e) (w 0xc0c23a888c928f 0x25f6044813892f7 0x1d424bfc45b1101 0x6f4264475182fa)))) (q (q (q (w 0x13b42a885650ace 0x6f62c988690a46 0x96c145890d0a39 0x168e05e85a2921b) (w 0xb6a30ac8f30c29 0x16c2eb42db82ae 0x10d424345d780c2 0xcfc1424981878e)) (q (w 0xa0c13081f4850b 0x80c0fe82f29307 0x2d405b813883fb 0x80e27288e8816f) (w 0x121c24183a70795 0x39e0ac80e68797 0xa8e09d82a30279 0x227a22dc45b0809))) (q (q (w 0x114c084489f8b26 0x194424348e982aa 0xcc41549858866 0x253e28b894e930f) (w 0x4ce09983370015 0x10841d98391124d 0x26262d08950866f 0x262e1e883d9124d)) (q (w 0x263608180fb0ce5 0x1ff437b81e30929 0x263e197835083c7 0x2b24c8c2bf05f9) (w 0xa8417c499388ea 0xb3c29387a8932b 0x264c34542cf857e 0x1e62293c3e90da6)))))))) (q (q (q (q (q (q (q (w 0x143c490479987ae 0x1e1e3c384048f53 0x265e32d88810689 0x2666030805b0b49) (w 0x226a4cdc3df12e9 0x1a2a1dac3b5066e 0xed41c889270882 0x1b5421487a4876b)) (q (w 0xbdc4a3814a8f4b 0x55436582530522 0x53c33781530caa 0xe4422584250f4a) (w 0x1b541da833706f2 0x13941f186ce928f 0x54c32a89470d6a 0x1e9633786d50f4a))) (q (q (w 0x1be427286fd0d69 0x153237cc6cf12ea 0x14d41b246fd8822 0x136c35a83d50b16) (w 0xd6426989190db2 0x18f44a9435986ae 0x134c1ab83590d9a 0x1b3444b895286af)) (q (w 0xd9619b81ac86b3 0xf54004831b06c1 0x1b6426d86b5010a 0x1bf41ab835906ca) (w 0x1e9426983370df2 0xed41c8844b0846 0x246402883428637 0x249c21f868a8687)))) (q (q (q (w 0xd5e18d8391079e 0x1b3c27281bd0d69 0xc6c4cd833706ae 0xc6e1bd844a837b) (w 0x123c4c5842310d1 0x16544344357866e 0x112c21181ac86b3 0xcdc1da839106ae)) (q (w 0x3bc208878686af 0x217c36a43618722 0x19bc1f183df0caa 0xd8621483c106c2) (w 0x21040278095028d 0x109420d865b028f 0x54c32a83d3124e 0xd841c88337020a))) (q (q (w 0xd5c243814f08f2 0x2721b2c4290782 0x249c21280ef028e 0xd841c8833707a6) (w 0xf041ab8487029e 0x51e1b2866f0852 0x11e40a3831b07cd 0x51e1b083b50722)) (q (w 0x196a021c0dd0085 0x262c1b080431082 0x124419b848b03c6 0xd5c0a386d5091e) (w 0xcbc194830c8087 0x1941fd835307da 0x1b44021866f126a 0x262c0f18655083a))))) (q (q (q (q (w 0x123c245849107ca 0xf0436d81470daa 0x1b640de83370852 0xdbc1b086cf06ae) (w 0x3761d887408087 0x102a0a3c78d0959 0x23c1d041bd84fe 0x10ec1b741e38632)) (q (w 0xcde12c87d084ff 0xd5e29484711135 0x292142c4e70509 0x56c442406d80da) (w 0xd861e18480814b 0x10e24c80430929 0x15221b2c0c50e9d 0x59402143b18b2a))) (q (q (w 0x5960a988988087 0x162a1dac5951191 0xe6418f43cf8ec6 0x30c2d140298052) (w 0xa2404f8144863f 0x8aa04fc261025a 0x96c2c8422b896e 0x7bc0f9855d093a)) (q (w 0x219c2b2801083e7 0x84c13d802d0aae 0x69425884ad072e 0x96c24e81c303ea) (w 0xa221cbc1f30aba 0xe5e1cb825b016a 0x694256821304f5 0x239c0fa43998aba)))) (q (q (q (w 0x12740f983970732 0x207c0fa41f384b6 0x12b4016851104f6 0xc0c2ae81a9119e) (w 0x132c26487f9038a 0x148c0f9825b093a 0x7ce2ae87da805b 0xa021cbc06910e9)) (q (w 0x139c01643998516 0xf4e1f48678805b 0xfa435f43d58cee 0xbda20ec6bd07cf) (w 0x9c1d044238526 0x8741c385c4804f 0x22ac17982ef0aea 0x1aa43d74387909a))) (q (q (w 0x12e2225c50d1242 0x1a9a245c1d71186 0xfb42cf448f82ea 0x124602d80610b8e) (w 0x52a1b2c36507f5 0x165443b412d825a 0x5f60be87ea893b 0x1e621b8c56506e1)) (q (w 0x137c3bc44c989de 0x137626e87be8a6b 0x8a22abc15b1029 0x1a42eb422989de) (w 0x164645086048aeb 0xe1a2cfc4d50c15 0x136439d43879142 0xf7c44f45a38e16)))))) (q (q (q (q (q (w 0x1a1406386dc8baf 0x182e06387168c0b 0x18f615983f90ae5 0x9e287802709a1) (w 0x196e2c9856512dd 0x1a2e21f845f126d 0x15443cf82270995 0x164c234882c844f)) (q (w 0x1a3c26c86988d4f 0xc0e18184068d53 0x1c4220fc41f0ae5 0x1b3638e86b587d2) (w 0xc2306c3c70c19 0xe3c151813d041a 0x3ec414420d8722 0xfa4389400d801a))) (q (q (w 0x31c4a8438f8e3e 0x88411284be8db3 0x1be623a86fc844b 0x1d8e23781591289) (w 0x125624a83910931 0x18443a78999131d 0x18461f583ed100e 0x210a1cec39d0155)) (q (w 0x10fc213477989c6 0x1fc22c4427825e 0x95414c82fe88b3 0x6860d081da8f0f) (w 0x1e662b2846f0b0d 0x1c621a3c4eb068d 0x166a3d2c72507d2 0xfb4186459b8a96)))) (q (q (q (w 0x128a186c3fb07d6 0xe343a747af89aa 0xf323a7c30b07f6 0x1062217c42f086e) (w 0x1ed23dfc349020a 0x5dc14582cb093e 0x127c0e480010e36 0x31c36980bb09c6)) (q (w 0x1682165c6e50d26 0x544432810f007a 0x16dc1d28373079a 0x138c1cb88a907d6) (w 0x439080690616 0xf3624f87950da6 0x1c942ad874d0d25 0x1b4c000871b079a))) (q (q (w 0xb2c1e6c49f0f2a 0x16dc1e0873e8597 0xfec214869302ee 0x127c000871b0616) (w 0x1b943df87950da6 0x442165c2cb079a 0x176a070c10b01c2 0xe7c27e43cd8472)) (q (w 0x18643224215842a 0x26644b28352873f 0x148431f86410bc2 0x16860aa887089c7) (w 0x205a193c3270bfd 0x94412345db9036 0x170e03f85c2848f 0xcf619e80831121))))) (q (q (q (q (w 0xdd418d45ff8812 0xdcc28488e28637 0x139423d46198c76 0x18fe04487de88f7) (w 0x44403084910ddd 0x190627381f08923 0x16ba369c59706e1 0x19ba2d7c1f50f3e)) (q (w 0x1b54365875511d2 0xa74275846303e2 0x9fe13f86dd0da2 0x202c205473f8d9e) (w 0xe5410280308e9b 0x249c048813d041a 0x47408f811b0f3e 0x70c262841b067e))) (q (q (w 0xd34202840b0506 0xaa42b285530692 0x10cc39f85730dea 0x1b442c485930daa) (w 0x1b2c291858b06de 0x4040bf86dd076a 0x2461b7847506de 0x15cc05c812b0de9)) (q (w 0x714219811b0ce6 0xd3436a841b0506 0x16242c585930aa6 0x1b743658475080a) (w 0x148c0bf827f0a4e 0x1b441b78091131a 0x2e61e184848123 0x46e07a84110bfd)))) (q (q (q (w 0x53c0b087bb090d 0x203c1a2888c823f 0x5341d68655012a 0x11d4076893b023e) (w 0x10a08fc0910692 0x10e23a8593081e 0x1b5408f86f90d9d 0x2292021c36f0086)) (q (w 0x16844c2811f874e 0x1b6c0aa81c58212 0x1b741f480430cde 0x10e1b784751106) (w 0x1d5c205840d11d5 0x164c3f98877069a 0x24423a80430daa 0x121a021c36f0202))) (q (q (w 0x87c25f4091870e 0x81611282f10436 0x1202021c0430da1 0x1b4201dc4350076) (w 0x10e02186cb0a4e 0x8203fc07f0341 0x143c2a1401b8036 0x6862ca87868043)) (q (w 0x9f2025c3b90095 0x7ea06cc0d90f06 0x252421e844310d6 0x119c49c420d8abe) (w 0xbfc15088008437 0x1d2c021421f8526 0x9fe0bf871e844b 0xa8621e844303f5))))))) (q (q (q (q (q (q (w 0x1a4a1a2c3890f65 0x119c0fd436f857e 0xea444a438988ba 0x119e15281f48773) (w 0x11b6239846d0199 0x14c411880a1077d 0x22c23686cc8143 0xefe1f4871c8463)) (q (w 0x4c41328137054d 0x3340fa862d0ad2 0x22404c8097012a 0x26611880870116) (w 0x18b4027804d0141 0x4bc09581f5019a 0x2640a5812d029a 0x21c045808902b6))) (q (q (w 0x11a439340998462 0x10c39b87110f62 0x51404b87c3058e 0x4ac0ad80f70292) (w 0x10841c880cc8143 0x29c05a83b30276 0x25c121814b028a 0x56c05086e9057e)) (q (w 0xefa050c12b0132 0x2dc0a4871108ea 0x2640ad812b0142 0x28616e80428133) (w 0xb3a05ac38b07f5 0x117c21340b785ea 0x4b61578572819b 0x10a097c369061d)))) (q (q (q (w 0x11541e24131921a 0xa2c021413786e6 0x170c22c84fc828b 0x95427a884500fe) (w 0xf7c2ce88fb0522 0x8c6231882c80ff 0x92121c9950b4d 0x176a012c4eb0676)) (q (w 0x118c3f785890aa6 0x1034012807f0b3a 0x1114005402587be 0x5dc3ff87fd0936) (w 0x1f24348407f8b3a 0x1d5c06f86690216 0x1fc2318851029e 0x1034012828b0526))) (q (q (w 0x253a012c3df0b3a 0xcd4349407f849e 0x4f427580b684cb 0x196425480bb0e26) (w 0x2de35e87110312 0xfa406385610d7d 0x2de0bb859d016e 0x23c0f180270a06)) (q (w 0xf7c1488265088a 0x99c47d80250632 0x9c4a18264804f 0xd1c1ae4027804a) (w 0x24209807d117a 0x248a004c31906ea 0xf54013804302d6 0x2a004c0250012))))) (q (q (q (q (w 0x242ce837110d6 0x140c18288ba8013 0x9e2778844804b 0x16741b8886b0b71) (w 0x78e29b8042811f 0x3ec3f6845b0265 0xc8400742cf881a 0xb76206810312fe)) (q (w 0xb7420682cf0bb1 0x1d5a047c009011e 0x1034002837701f6 0x3ee0fc8042800b) (w 0xb3e07e80f706ed 0xa4427a807f05c9 0x85405b407f8b3a 0xafc29585450a06))) (q (q (w 0x5dc222894305fa 0xf7c28e804304ca 0x2de2ce84c911f6 0xddc127837f038d) (w 0x22fc2b182ff050e 0x1fc2ce84130526 0x27c13242dd82d6 0xf5405b82590afa)) (q (w 0xdd403f816b05ba 0x240478005059e 0xdc44358630800b 0x167423186f70b3a) (w 0x1bfc1f4870102ee 0x16002868f000a 0x20ea004c20703e1 0x1fe17c82970eee)))) (q (q (q (w 0x17bc0fc81410a39 0x1c6a047c0430516 0xaac2c0409f8efa 0x7e62378944816f) (w 0x15fa103c31d0015 0x1e543704259888e 0x10a145c6e90dc6 0x10fc00540018002)) (q (w 0x1ec40004297888a 0x1a4406d883c859f 0x1b60b0806c85bb 0x10cc41c82a911b5) (w 0x1aec18586bc85cb 0x52e04b814a861f 0x52c41f87c312f9 0x20fa069c0d30256))) (q (q (w 0x4e60a581390112 0xc660ad80ed0fe9 0x1a22190c7a70a89 0xef219ac3e71326) (w 0x11dc4b1434788ee 0xcd619a86bc86bb 0x21021b4c3e90d79 0x2243ee80a3008e)) (q (w 0x107c1c340478096 0xdd627585d68147 0x1ff449584431249 0xdfe19a86b686ef) (w 0x2e21c3c4751059 0x35c02140b988ae 0xdec235899681af 0x97e12f804286f7)))))) (q (q (q (q (q (w 0x17121c5c42d0905 0x152c25943b39222 0x7f60fe86f2877b 0x5f21dfc6f711a9) (w 0xb4c02140dd81ba 0x68e0d1804285a7 0x10a0cbc1970085 0x9e4021427584ea)) (q (w 0x9f613e804284f3 0x10a13bc2770085 0x9ec02142bd857a 0x9ce139804284f7) (w 0x10a1e2c7450085 0x34402140db81b6 0x109e2ad804281a3 0x10a22ac55d0085))) (q (q (w 0xa34021419d833a 0xa3e1478042851b 0x10a12dc25b0085 0xb0c021425d84ba) (w 0x67e0cf80428587 0x10a0d2c1a50085 0x99c14d41a98352 0x115e13387bc8537)) (q (w 0x10a22cc7c30085 0x1d1c021445b8a3a 0x11b63e2804288bf 0x10a162c2c50085) (w 0x8c0214473904e 0xb4613382d08047 0x10a07cc0f90085 0x1dac02144a990f6)))) (q (q (q (w 0x12fe2f680428967 0x10a27ec8030085 0x234c02142d785ae 0x149e46b80428a3b) (w 0x10a298c8130085 0x23c402145378b82 0x142e28580428ab7 0x10a2aec8ff0085)) (q (w 0x99c4984561923e 0x15a63fb80428ac7 0x10a117c22f0085 0x1ee402145a7907e) (w 0x170e4a580428b83 0x10a114c2290085 0x130c02142d585aa 0xa8e13382a28987))) (q (q (w 0x1812016c02d0085 0x7cc021426784ce 0xe661cc804283e7 0x10a2cdc59b0085) (w 0xb7402140d981b2 0x1fe03f804285bb 0x10a172c2e50085 0x4e402140d381a6)) (q (w 0x4e600c87c68087 0x125a2ebc40f06f5 0x9b22ecc493023a 0xf6439a45db8192) (w 0x414356849b0c2e 0x11140fd449b8b3a 0x106424d837110d6 0xd2413285fb0cf2))))) (q (q (q (q (w 0x5ae0b580050b3a 0xbd615f82f50af5 0x169a1b8c0c312a9 0x9ea24dc4590fd2) (w 0x116212ec25d0586 0x123a021c0430296 0x19220a5c45d087e 0x57c37b42c38606)) (q (w 0x1a2c23483be8607 0x11ac2c143bf8b26 0xb4000445d8aca 0x14c607a85308af7) (w 0x118c0be83910ea1 0x143c27784aa82fb 0xe342844583862e 0xacc2b986f30bdb))) (q (q (w 0x165412282f88bdf 0x1a4c12c87248bff 0xa8a12cc2a90566 0x22c12884af072a) (w 0x17b2151c8b70a1e 0x77c48d88c70312 0xa4c004821e83bf 0x262ca81630342)) (q (w 0x58e149896d0485 0x1a4a004c0090dc9 0xdbc17e415d82ba 0x7ea0aec59502ba) (w 0x6861ee88b108de 0x159c1b782a70d25 0x5760ae857d04c2 0x197c0a981090e19)))) (q (q (q (w 0x1e3c17a41538cf2 0xcdc0d0895f0552 0x1c6c0a986930b2a 0x57442a8453048a) (w 0x1f54392859502d6 0x242ca815d0a56 0x13c1b540098dca 0x14440d284ae809f)) (q (w 0x5762ca85f282a7 0x68607085790c49 0x169a10fc59310d5 0x90e22c827b034a) (w 0x91616981a304f5 0x2aa17ac1a504f5 0x18aa17ec06d0f56 0xbf404380891022))) (q (q (w 0x3bc07387ad048e 0x19b4329841d08ea 0xf040a7815502ae 0x1b2421984810906) (w 0xcd435b868910ba 0x57c34440e78d7a 0xcde23183d9092e 0x103c2eb81811255)) (q (w 0x5441e0834a8303 0x57c32987cb092e 0x6043368689091e 0x12dc42c86bb0d3a) (w 0x164c19b84630d6e 0x39c0c0c6c1066a 0x332073c6bd07ce 0x36c09e40cd8aca)))))))))) (q (q (q (q (q (w 0x1b7c4954087810e 0x139c291865b0b26 0x1af41f486bf050a 0xd2e3d8802c866f) (w 0xcdc35b86c90d82 0x39c362833510ba 0xd2c36440e78d7a 0x217419a86b70d7a)) (q (w 0xdac19b86c086d7 0xdae207854c866f 0xdbe18383c7069d 0x19b4329811b0d11) (w 0x11f208dc15502ae 0x1b2223ec0e708a6 0x15362d0849790ba 0x159e35e86c71149))) (q (q (w 0x194424b45ed87fa 0x125e07386bd0bda 0x121c21584310c5d 0xff407386c7092e) (w 0x1adc20686c102aa 0x1af4208866d066a 0xe9c2a6442b88fa 0x19b419a86b70d7a)) (q (w 0x11f4208840d0d82 0x1b22215c42b01ce 0x16d2218c6bd0f62 0xfb42d0832f002e) (w 0xf1c1b7835507f6 0x10c42b38433060e 0xff407386c909b2 0xcd435b83370d8a)))) (q (q (q (w 0x217435e842b0d76 0xeac26c84b8860f 0x1b140738307075e 0x60421586bb066e) (w 0x1af41f383370d8a 0x6060d2823081cf 0x2ec27e80330619 0x12a2019c6bd0d8e)) (q (w 0x1afc22a85770302 0xba422b803307d2 0x111421f892b0746 0x10a435e84470d92) (w 0x1aec34480e7091a 0x6a42bb84a8860f 0x115c22a87d30c56 0x3fc17480e70852))) (q (q (w 0x1afc2308033060e 0x10fc49583a307d2 0x111c3648457088a 0x1aec07384290d12) (w 0x3fe1bf86bd05d2 0x1af419a87b10d6d 0xbf20d4c0ff0d82 0x3e423a8043026a)) (q (w 0x35c24083c10a4e 0x10a41d6865302da 0x3e429382fc860f 0x109409a892b0722) (w 0x35c021841d02da 0x10a41d6865302da 0xde420e830708a6 0x6a433680e70636))))) (q (q (q (w 0x3fc360856b0d76 0x96c121404386fe 0x22ac30c85e50432 0xf0c1e3884d0066) (w 0x115c0aa8455090e 0xde402183350d6e 0x10a424f86c70ad6 0x1aec07f86c101ce)) (q (w 0xd5c49540438d7a 0x1a2407fc4410892 0xfa435f86c901ce 0x181a021c6bd0086) (w 0x28a09ac3fb0706 0x1b22051c3a70566 0x121c24180a301fe 0x10c08d80e70852))) (q (q (w 0x10a051c68908ea 0x1edc13d40ff8452 0x54c0d283050353 0x179410c84590b4e) (w 0x213445584ef0c32 0x96c07f86c9130a 0x121c1d380a308aa 0x1b1c23a811b0906)) (w 0x10c0738429093e 0xdfc20e86890d7a 0x147 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412152194057900466201),(1,2150168177918503742550628840448004),(2,15101075528),(3,387322213545590788),(4,14362001472),(5,119860593524869),(6,8486502191234996043923),(7,119860593524871),(8,119860593524883),(9,657604719426961424),(13,468412297619251205),(15,3099363781346204991494),(16,8781695140107338227888),(17,604180027954728311956192665652),(18,1044961014946766885),(19,9445795941160532385968),(20,13423386765),(21,876630),(22,15504023604),(23,112163609419941),(25,415995309035851754578230280232),(29,68725987065933),(33,125907504529448),(35,569512871704852527901645709457),(36,1035923583082487951),(37,126457260597391),(39,13356122247),(40,15504023687),(41,1153049061915754605),(51,648564530729000969),(53,123709488152729),(54,936832844864520327),(63,77378373745326615291805748),(67,66497856775238581174181940),(71,1581108),(72,309514329667076999896604573728),(76,1026907036569444452),(77,589329282504815957286772400294),(78,120410953269398),(79,15034138720),(80,9261130317296189997108),(81,125905356464168),(82,999917326320246929),(84,932341890627543180),(86,14899749021),(89,16980385999),(90,110016271425549869557055508),(91,382841706414252057),(92,436896997912944672),(102,15101288605),(104,84122639949876),(105,8191075030988949168180),(107,86321931657268),(108,1031425480005959732),(109,86321663090740),(110,8302007728900203356313),(112,15089828488004130512916),(114,11946606631),(115,125908846706728),(117,84122774044756),(121,106114818711702),(124,118208037281844),(125,14899748916),(132,563003286044188704),(143,3911137632875730051148),(148,7969822190145161552008),(150,68725651234869),(151,262473817284528615862038634516),(152,12953116724),(153,981902929958609095),(154,262471096758663081733174534164),(155,8276203598841108847657971733495825),(156,382835107062423557),(159,9445872500154771898583),(161,67405289081771745413832844),(162,12953526324),(163,4949492321115697447272464794386473),(165,123709756252305),(169,1044961020786090036),(174,16778797231),(177,1153047961397592217),(178,436889297707253777),(179,10805051408),(180,15101296785),(181,123709421002838),(188,1153027619291340945),(190,8302007728900069138585),(191,2072807),(192,9445764413763446153268),(194,32947139744651717431099436),(198,454899300049461268),(199,55528894136325),(200,10773132750418941878276),(201,10773348923201055662084),(202,10773348927599370608644),(203,95119098552372),(206,92919806599220),(207,125905424130100),(208,15089828494601804316697),(209,95118829854772),(210,125905692565556),(212,604171565252566992884712636468),(213,17181917415),(214,16779108574),(216,262474420308376188456381071364),(218,1324083581899038726),(219,1324114368627269641),(222,999917328065257639),(226,309517049934620562999124164633),(229,68725651152941),(235,56631627399206),(238,1153046863831597156),(239,13429792686745225437225),(240,477416199010238508),(241,140750441676852),(242,14905446628855839596585),(243,15101255833),(244,127558852821167),(245,1436706559140151340),(248,15571148993),(249,1044961022799355956),(250,12483674284),(252,120407261946006),(253,981902380337037398),(254,562985691106353184),(257,328789163828871193),(258,3837386676580475330592),(259,1031444175261311109),(261,1040453574143320214),(262,9445872502354197790806),(263,4612122903329531928601),(264,32038674249289998237229062),(266,138554371768461),(269,1153045214430617760),(271,1843407),(274,106115557081140),(275,9261337509272361509036),(276,139103590490164),(277,31133566502751391032377417),(278,3837377657284981891077),(279,127004935634996),(280,140752589611180),(287,15973769438),(290,73751042816591677388529716),(291,12483698833),(294,139104597278908),(300,633896635039470614642577350709),(301,1466420),(302,9002853371271070253108),(303,12013690932),(306,1753244),(307,9297843628468399939605),(312,17181819107),(313,846777896022474804),(314,9002857885867223318580),(315,9002857885867223187508),(316,9002839868169239298100),(317,9002857882567748780084),(318,12349259828),(319,139102583046230),(322,127008962699471),(325,8412616123094441304105),(326,12416524340),(327,12416393268),(331,1013431426018943109),(333,864792844556238901),(334,127008492937417),(336,9335065932723589333078),(337,2810209715104670895458106916153251977264955445),(339,1126003273486450845),(344,88255274473445787185610756),(348,56631627014151),(350,106115557187636),(351,106115557081245),(352,16980123837),(353,7969961794035753451544),(354,139100905914420),(355,139100905914525),(356,14899749036),(357,64681257979041852273532953),(358,15973490865),(359,564538440425052069116923682841),(360,1135011021691519029),(361,103915459944500),(362,1153060607593136180),(363,139103590129716),(364,224851335888900),(365,436884902009708561),(366,81922609545268),(367,140753461772454),(369,21341143103),(370,455599717226260582550557196340),(371,1153048511958818992),(378,73752924452052736723288116),(381,77380476295804113891409942),(384,125357748953220),(385,1153045214564819101),(388,3837377684225433083936),(390,32039928803546089866297350),(391,900812291229392936),(392,454914145603756037),(393,15052921508301967499268),(394,3689691127350883926025),(396,828748653367795845),(399,1769943792292634630),(400,9445804936811626078300),(401,999917878961684551),(403,3837359664329499680776),(406,8412679160296561352741),(408,262474421489161483201370275844),(409,463922444504342535),(410,12953387048),(414,534855084150575985353580265617),(416,1139538264443338916),(417,1040457422366949576),(418,8389238853),(419,137452846317718),(421,8523427155094467682369),(422,16845684886),(427,16980304079),(428,137454457438401),(429,591805464962424588981524570308),(430,113810192122001),(431,8560194581487600410695),(432,436900847076106313),(434,262471096758649569837196713990),(436,11275001896),(437,123709958054041),(438,127558852591782),(439,3837359663229853835334),(440,29139809804293),(441,1837526928123871308),(442,127008694149296),(443,5192923324204827137584352015417384),(445,1035948325315731656),(446,1135034664748851407),(447,11274813480),(450,53332622811168),(451,17181630636),(452,1013432526067826774),(453,563003286044237856),(455,15436791910),(457,1153052362061488304),(459,328801260268757017),(460,106114818818100),(462,66800826302577616448790664),(463,13540410107939457957927),(468,57181517520975),(472,1062977069368484016),(473,2535568627544799430176282209796140),(474,15503966401),(475,10847153946332009660422),(476,262474724200245246323109462032),(477,17181941967),(478,1130533264211607716),(479,8301971695152227655764),(482,6936696433976699617332),(485,101553347930352102320373776),(486,562985690569449504),(487,137453853163692),(489,117657945415704),(490,14362542104),(496,60480052568102),(499,117659019157544),(505,123709488226505),(515,118761685827737),(527,68725852823612),(529,869298093987987609),(531,16980549684),(535,309517049897758600050170773520),(540,37480611550193828399530060),(541,2072791),(549,9335151506615074267336),(550,125357748715625),(551,436900845800595473),(552,1153060609606852828),(554,16443547700),(556,103915527053364),(557,12953239604),(558,140753462059223),(559,1253428),(563,138001394286764),(566,9002839868169843277876),(569,1153060605512843316),(573,360328107062009881),(575,981897982156210240),(581,13503485092948265779270),(583,1013431976714281105),(584,17282012679045747250176327368816402452),(586,9445746397715736666272),(589,66497340266404517508161588),(590,1695937),(599,1062977070777794724),(601,9445872513899069415476),(602,1071984270166614182),(607,14429913140),(608,1076488417469587590),(609,828690920886181896),(612,1153047412447191216),(614,127008962699465),(615,12550865062),(616,125907840344228),(622,3800421132488487018521),(625,18445188634452426693926564462957109266),(628,68726255427661),(633,32947139744644019507281964),(635,1049465172316979241),(639,71939609680743873169309783),(640,60755311558116503454924933),(643,1769687),(644,1639370194458083372),(645,9335065901383682261044),(652,9445872513899338244253),(654,1031425480744665140),(656,201218077605934),(658,486445941139349577),(659,97317316337716),(662,1044962122311327951),(663,9445746396615218036889),(664,14429659188),(666,454910296508121096),(667,55615199843208263807606836),(668,121502545199136),(671,15235219606),(683,999893685813559441),(685,11342626868),(686,11141300276),(688,105557411659800),(689,8264825944947502260245),(692,684629065969598488),(698,3837386685926860857353),(700,391835709717291015),(701,8522832658500157775897),(702,12953534641),(703,1153060608667254972),(704,46733271146521),(705,1099004218328064201),(712,14610384306913283522592),(717,1130504672546816052),(719,463926289104052231),(720,4612122914325856264217),(721,1135033563357347945),(722,218254266122244),(723,95669055627316),(724,1751958533056086060),(725,222652312633348),(726,3318039),(727,134155586617516),(728,3837377660034230853670),(729,468429892288585764),(730,1918569481602930360324),(731,3726625152843020312601),(732,119861130412236),(733,84023517487858735846146057),(734,83722024154955344087973961),(735,57181517258799),(736,125906699231284),(737,6789185535630768283700),(738,32039854985043497118449708),(740,3219749),(741,3252517),(743,3350821),(745,3006759),(746,3285287),(747,8486515704233505390745),(748,77379554490089513994887321),(749,46733271146501),(750,1751958535203831884),(751,1783483730447679532),(752,1769972933713313868),(753,1819512527466643500),(754,1842030525603495980),(755,382828510462550021),(757,468430992605569056),(759,13429792690593918787628),(761,17181917359),(762,3187007),(765,123708011421849),(766,62870636653085369849487496),(767,106115490054319),(768,328785314934104084),(769,68726725288021),(772,3318087),(773,562996687028002841),(774,436895898267099168),(775,936844940499099788),(776,2150192940648224567918527944794116),(777,3320801289016369528836),(778,468430990457823264),(780,1010196854899893411803036221484),(781,563007134804582473),(782,309517049750171132812985901102),(783,98531513050719485707272264),(784,3318097),(785,3219821),(787,436884902009765913),(788,8191282202070238806160),(789,756685010740740136),(791,3911137635074820390988),(794,80273342496852),(796,101167016566953),(798,4612068862333228064789),(799,7674624745370176069774),(800,15504023745),(801,1135026966690889852),(803,963850593599782998),(804,684627416702812184),(805,1008886589873487968),(813,15503991003),(821,126459138875433),(832,14362869824),(833,9335047910074916995096),(835,463926291520200745),(837,1153045214363517085),(847,900803498021822473),(848,3837386660635610390535),(849,55529364168745),(850,139104194666711),(851,1843372),(852,126457260245097),(853,1139538264174731440),(854,77379554490089514397335704),(855,495453140528324681),(856,138546787024920),(857,123709488152726),(858,15301640279),(860,1134992872366907445),(870,15302574180),(873,15101288641),(875,77380587552798578355740704),(876,3136275291041106698257),(879,9445804950009323200717),(887,88255422209536210590040068),(891,9445746397714998100125),(892,14430052505),(893,1035953268822188056),(894,122060220735641),(898,126459139653737),(900,106115557081172),(907,68723839246356),(913,14905203422929881440260),(918,1008926177124515936),(928,118761685901510),(929,382835107532316694),(932,1076486768202145926),(934,9224412490428918849686),(935,2211045120614873819911350741155844),(937,101709120864280),(938,127008023060633),(940,1153060609204256956),(941,999917878962102407),(942,1035953273654026336),(943,32038895664264827462058000),(944,1153060608197492924),(945,120407060586646),(946,968384434159108228),(947,1153027619828400281),(948,12349259923),(950,436871705521209361),(951,3099287203109908037636),(952,101715093651496),(953,1153060607593390268),(954,1153060606586618013),(955,15503728817),(956,3726571094802407170056),(957,725163659089313856),(959,1153060608667254963),(960,936844940499099784),(962,65289410679057909577621637),(964,3837359656632313847816),(965,1044961021390258340),(966,752191854459879465),(968,139102919516317),(969,562985691710398512),(970,454910296507981865),(971,8412616123095850721344),(972,2097371),(973,1153052362061512877),(974,85765463941141),(975,16845750444),(976,562985691106377760),(977,1153027619828400285),(978,16913186940),(980,1099005318041018564),(982,999901932352151702),(983,59380540940356),(984,563003285440045109),(992,9445746397715198877729),(995,46732801245209),(998,122606351818844),(999,7969961814928219381896),(1001,122060287959187),(1003,238713322386694149),(1004,3726571094801937383432),(1008,3726571094801937383449),(1009,86321730322579),(1010,3837251556495415623705),(1011,16980091037),(1015,137454054727873),(1016,9445872504003733618864),(1017,17181917409),(1018,55616491367525793297211525),(1021,1153027619828269213),(1026,1071983716719779985),(1027,468430991397560388),(1028,16980418748),(1030,126457259827241),(1031,118211392831638),(1036,6789090952340602355733),(1038,1153060605177249967),(1040,1787975784867209222),(1041,8301827554674377588872),(1042,468430991934431270),(1045,77379738957527501774176390),(1046,17181687980),(1047,463926292795432998),(1048,140752387948716),(1049,9298185943824139460677),(1050,4575283472122610548773),(1051,15504023718),(1059,454914145604149268),(1060,14429913266),(1061,563003285842878496),(1062,563000535318634528),(1063,9445746397714729664665),(1065,16980304065),(1066,17181687983),(1067,468426593351049284),(1068,9445746397716005183689),(1069,9445872513900344877244),(1070,16980418780),(1072,62871559003799854209179781),(1073,382835107062530056),(1074,292756517445337105),(1076,140754267463902),(1078,112163609419925),(1079,328785314934104086),(1080,563003285440167968),(1081,1153039714992750656),(1083,2097359),(1084,4575283472122610548780),(1086,436884902143926289),(1087,1153045214162190481),(1088,122060287959175),(1089,2072798),(1091,1135025313731870844),(1092,106115489988765),(1093,743151115872550920),(1094,14899929286),(1095,106115489988768),(1097,1153045214430691485),(1098,32039854998555396720361488),(1102,4575283469373831479340),(1103,1044962122244161712),(1104,8389484636),(1105,15089914069593136472110),(1107,1013428123457339524),(1108,563007134804648013),(1109,68725651284027),(1110,1153060609606525085),(1111,9445746396616225120464),(1113,14429864102),(1114,68723839246372),(1115,7563957791726800871560),(1116,2072751),(1120,17247993920),(1122,16980386014),(1124,17181761758),(1125,16980386007),(1126,127008761372873),(1128,8781713156154913759408),(1132,707149264137011284),(1133,68725986992188),(1134,70125630574459423940616337),(1135,14430027926),(1136,436884902143983641),(1137,68726725238869),(1138,88515048620080),(1139,127558852845743),(1142,140752589357209),(1143,262462935513112367475948830724),(1145,57181517373487),(1146,16779108567),(1147,257522056942888122233301475381),(1148,1824004580007124998),(1149,2072801),(1150,123705259687960),(1152,8486502170891480465558),(1153,8486515681690362552470),(1154,15503991006),(1155,1892577),(1156,68725584339004),(1157,8302030241949530955840),(1159,5922721126019523290836145675747332),(1160,68726725025851),(1161,106114013405334),(1162,468400752277233669),(1163,17614380552460606341468265207019208712),(1164,15504023750),(1165,68723436593188),(1166,123151745187864),(1172,140752388030617),(1173,981897982156013608),(1174,59243416400319521383055493),(1175,14905446628856040955950),(1177,702640711069343769),(1182,125354795409511),(1183,14899445884),(1184,9335047910077265846336),(1185,123708011643037),(1190,16980418717),(1191,9445777913566272553133),(1192,328798508603834385),(1195,972878685320454280),(1196,127005539819670),(1197,702645111263600673),(1198,126459139391593),(1200,122105418783588687511167017),(1203,328798508603850769),(1204,140754468577437),(1205,3837215523848763613189),(1208,122601385541654),(1209,1035953271506542656),(1211,15503605895),(1212,123709488177350),(1213,118207298977924),(1216,563003284903239712),(1217,101166748106902),(1218,563003285440143392),(1219,77379738957527501774176263),(1220,123615801330886872341291014),(1224,9445602257236074430621),(1225,14429986973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080943,get4 s2080943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac1f982970d11 0x39c231875b0fa6 0x10c1b486bf081a 0x1dd2021c0a30d82) (w 0x148430f40a3915a 0x10ec2c886c881cf 0x4bc2cf80bf0b4a 0x1b144ae86150622)) (q (w 0x1b0c3638475053a 0xcd435b81550086 0x1dd449540ff8d7a 0x22e41ab858d058e) (w 0x10cc364811b8f22 0x1be433686bd01fe 0x24ac099874081ff 0x164c2498445087e))) (q (q (w 0x1b0420683df08c6 0x3240c740ff81fe 0x177442b8360825f 0xad400e81910b8e) (w 0x236c27483fb0b66 0x46c36484330f62 0xcd435b844d07d6 0x10c361830f0d8e)) (q (w 0x7635e80ff0d76 0x5c4207813f06ed 0x1b242c085990cda 0x1af4282838d11ee) (w 0x1b0c07f830f0d76 0x128c00e86c10086 0x10c36180ff061e 0x16cc0c1850a8237)))) (q (q (q (w 0x14141c686c90066 0xc3c35d86bd0f5e 0x1b0402186c301fe 0x1132019c367003a) (w 0x13a4364413f8086 0x1b0c35e85230d4a 0x4fc019418f8086 0x46c0c786c501fe)) (q (w 0x3fc09f801d0d82 0x31447c87228067 0x259c4a882b90237 0x41c1f58916831f) (w 0x129c15c811b0922 0x643084107900e 0x314308410d821a 0x1b1c0c78107021a))) (q (q (w 0x80435d8033003a 0x1ebc35e813f094e 0x10c36180ff061e 0x3140978610818b) (w 0xc3c35d86bd0d8e 0x4fc02186c30066 0xacc44e40c581fe 0x15cc43c410784da)) (q (w 0x41c13483eb07ea 0xc9403541078402 0x173c37780190a6a 0x19b408383eb06e6) (w 0x1ebc2538807018a 0xc3c35d86bd0d8e 0x7436080430d86 0xce01980ff027e))))) (q (q (q (q (w 0x10e1aa83a50a69 0x1b04035c4631209 0x7601986c5003a 0xdfa019c56d07f5) (w 0x1a2435e83e7003a 0x3162218772803b 0x14d207fc2990039 0xc4a01fc037007e)) (q (w 0x170400e410d85b2 0x22ac1fc826c8237 0x10a4190413f855a 0x64626b8524831f) (w 0xd3c00b80390b69 0x81c3c5401786aa 0x166410640398016 0xcb414a86388403))) (q (q (w 0x15fc3bf826b058e 0x20b2103c44704b2 0x81c3ba85150712 0x8042cc86930fce) (w 0xa3c40e82d4840f 0x2cc150820704b6 0x76c00e42078b32 0x67e0cf801c83b7)) (q (w 0x346068825f04f1 0x836306862f0905 0x1e0429385fd0b4d 0x152c2a982768487) (w 0x1c6038801c84bf 0xd6213bc5110a89 0x9e6238852d0aa2 0x27c14cc4750769)))) (q (q (q (w 0x37620780dc853b 0xa860aa87f30e35 0x7ee210839b03f5 0xf52163c45f0cfd) (w 0x2540e342d5897e 0x11d4052814d03da 0x96c14483d505fb 0xc3e08083d4860f)) (q (w 0x256c16a828d060e 0x53c0ab845f0c9a 0xc3c2ad890085ab 0x19ec0a7825b08d2) (w 0x12216ac45f05aa 0x11a40a6855b012e 0x53c12d89330512 0x96c481404985aa))) (q (q (w 0xa3414140498092 0x27a024c25b0092 0x1984144855b05fa 0x53c12d80490d2a) (w 0x12616a815502a2 0xefa04bc101013d 0x191c10f83e507d2 0x1e6400540138026)) (q (w 0x11a42c9821f0606 0xb2e165870085fb 0x3f407b82fd0025 0x55402480970202) (w 0x4e0a782d502a2 0x124009810104c9 0x27a024c9070027 0xf54024810102aa)))))) (q (q (q (q (q (w 0x1a5204bc45f0202 0xbf6009890712b6 0x9ec33c854b11e9 0x192433b81a307d2) (w 0x55c3268089078a 0x169c0a7867b0ad2 0x11d4165430788b2 0x152c03c83e9035a)) (q (w 0xe5413d892d0e1e 0x192c06d80870346 0xd74044872d078a 0x5440aa86610e4e) (w 0x7e42d38459060e 0xbf4024897712b2 0x74016814f04b6 0x117c0098097045e))) (q (q (w 0x197c1f4865c8093 0x21e419871880f3 0x220c3ac83bb03f5 0x25e213824d0b1a) (w 0x216a062c5990189 0x26241b941518abe 0x68e1b283eb085e 0xe2a0fdc593115d)) (q (w 0x1d3c0c8422f883e 0x9ee27a801c849b 0xe22165c0ef11bd 0x5b43fa42fd88c6) (w 0x86e2c9821a860f 0x5f2187c0f70fc5 0x1564225417d881e 0xc4e12d83988623)))) (q (q (q (w 0x8c2147c28f01b1 0x13e427942318b26 0x61627c81848637 0x122a196c4110679) (w 0x56c24d433589aa 0x10e26f8042866f 0x152c236846704bd 0x92400e433d8aa6)) (q (w 0x92e125801c8493 0x720ccc1990039 0x94c00e4197832e 0x95612a801c84a7) (w 0x721a7c4f10039 0xa4400e435589da 0x95e12b801c8523 0x72120c2410039))) (q (q (w 0x21400e40818102 0x1ee03d801c810b 0x7203bc0770039 0xa5400e419d833a) (w 0xa36146801c852b 0x720dcc1b90039 0x70400e41bb8376 0x66e0cd801c8383)) (q (w 0x720dfc1bf0039 0x7240e3401d83b2 0x7260e4829a838f 0x12c20ecc4fb09c5) (w 0x76a14dc455033e 0x191a08bc1170232 0x18d408cc97b07d2 0x32c2de801686b3))))) (q (q (q (q (w 0xfac423818b0162 0x13a4219830b0b66 0x236c1348846802f 0x1602058c4330b66) (w 0xc2c0c880338066 0x128401940cb818e 0xafa019c0c70f8e 0x40414382f70372)) (q (w 0x77c2c8418b8522 0x2f42d585a503ca 0x15e43eb863b04da 0x4da0d0c2b30342) (w 0x17a42c8823d086a 0x2f418f85a505b2 0xacc117826d0186 0x4de107821d02aa))) (q (q (w 0x77e12d828d1091 0x121c1d3841f0121 0x8aa17bc4830123 0xd4c1d4831f87de) (w 0x78a1a9c5750c36 0x5142ca84c3029e 0x164c1f2887e86c3 0xd9e20c870f0cba)) (q (w 0x26634b80990cc5 0x1cda1b4c1751045 0xa44140437787c2 0xae401b886286f3) (w 0x844155826c806f 0x75c25c8223006e 0xe044364037831a 0xfac0ba8439027a)))) (q (q (q (w 0xa42c082a90d72 0x1b64333872f0e7a 0x4f6214870b0e32 0x1b6433381750d35) (w 0x22c28783a0831b 0x1b64333872f07b6 0xcbc18684290de2 0xca439e810504ce)) (q (w 0x221c35942118d36 0x1224205407780ee 0xaae443840a8447 0x1e940b982530315) (w 0x94e2e482b08317 0xdc12985d1076d 0x16c333818b0de2 0x1cf4088806100ca))) (q (q (w 0x2aa01bc10504ce 0x11c20480770446 0x119405282490112 0x53c0aa872f0202) (w 0x12dc3d2869b006e 0xde36c86670692 0x40408281c90ab9 0xa24407862880b7)) (q (w 0x6fc1ac40618202 0x62e1a681ac80ef 0xe5c0e4802d010d 0xcec2a9870b0506) (w 0x704446874d064a 0x150a043c6850316 0x184128851707ba 0x131419f811d0c86))))))) (q (q (q (q (q (q (w 0x10144468283098e 0x6b42a985650f3e 0x1860c581c3010e 0x154c2a580db0489) (w 0x36e1f685aa810f 0x62434383f704dd 0x92c12081f4823b 0x88e2c689688317)) (q (w 0x1522122c1c106f1 0x143c12a859d069e 0x104053424987b2 0x3c41ac40418156) (w 0xd62053c129024e 0xa1a094c0a700e2 0x432128c1bf0206 0x4362708203045a))) (q (q (w 0xd62101c2930ff5 0x49403e80730ed2 0x1640e9407381ea 0x1f63b2840680b3) (w 0x98414381b903e9 0x67c28e41258506 0xac627085b084a7 0x9b219dc26301e5)) (q (w 0x3a419d433f855e 0x1c9c01687288677 0x1ca21bcc4e109b6 0x1a521bfc6e70532) (w 0x1fc14043839326 0x1fe0a2825b0262 0x133c4c1804d038d 0x17fc12a857d049e)))) (q (q (q (w 0x6e4189404d85f2 0x10ec04f4131844a 0x17cc16241458e5e 0x546213855f02a2) (w 0xd5c42e89410d19 0x132162c8090582 0x201c41a404d8522 0x1ac217cc191094e)) (q (w 0x65c0ed43138002 0x1160dd804503ea 0x6ee3d289930d35 0xb7e29581b905bd) (w 0x2c0078011114d 0xba1c4c443087a 0x62c25583410d56 0x1d8422882a50aa2))) (q (q (w 0xbe1a785590a1a 0xd3c288824b0a91 0xd3c0cf84ae8317 0xfc19781d6854b) (w 0x1ba4454880706ca 0x1b8426c86ed0f2e 0x10fc0998978807f 0x118c099c859088a)) (q (w 0x136419583528683 0x12e41cf833486a7 0x139c36f41d783ae 0x89e3cd822686cb) (w 0x42a1c5c523113e 0xe4638c868504ce 0x146c0d3831d0779 0x440078358834f))))) (q (q (q (q (w 0x32c34b400b8016 0x1bda007c6910d32 0x175c005401182ee 0x2a065c17d01ba) (w 0x37610f85870aca 0x9dc27b417d88c6 0x9de1e885290a8e 0x720bbc1771321)) (q (w 0x145c2a2401d808a 0x37c17d404587b2 0x40c02786b2863b 0xec427b81a706b2) (w 0x342a982310a2e 0x2c1ec84630fde 0x13da006c6d3043e 0x14ac1c985450a1e))) (q (q (w 0xaf409882250afa 0x250c34d404f80fe 0xdc400141038522 0x1ec1ac400387de) (w 0x6f2038c07100f7 0x21242c582510982 0x1da098c475050e 0x9f203bc2870332)) (q (w 0x8c094422581d2 0x9f2011c25b0ee2 0x11d420241298ee2 0xdc63d8870c857b) (w 0x100a1cac1970b85 0xe5e2c488810e92 0xa0c22985390efd 0x49428a858d1106)))) (q (q (q (w 0x41a1ccc29501ea 0x1c740c885b30bd6 0x99430687e71012 0xfa41cc871f0e02) (w 0xfac17c8736820f 0xc40ed8305069e 0xd6406a808d0332 0xa0c128826300e2)) (q (w 0xa5407a81250496 0xc6306873b0d36 0x236159843305ed 0x23438580310f49) (w 0x11cc04b4031820e 0xc6018845e811b 0x197c14a808112ad 0x55c0a7843b082a))) (q (q (w 0x11c18382aa820f 0x92c34d866708ea 0x11e14a80f5024a 0x64e0c985cb0c6d) (w 0x1e92023c7b1008d 0x41c22f80470f62 0xfa4018814f02ae 0x20243f386a88063)) (q (w 0x44c01140478e0a 0x94c0948225022a 0x168a011c29508aa 0x1c1401180470f62) (w 0xd3c36b40318062 0x21dc00540478b1a 0x203c0fc800a820f 0x456111868e8227)))))) (q (q (q (q (q (w 0x41e1118799020d 0x4a62c6843b04ca 0x2362c6828d0119 0x106c28383710f49) (w 0x7e6094803107d2 0x15441c385330b15 0x11d414d82a502a6 0xfac1064153869e)) (q (w 0x4242d08433074e 0x1c043d2872102aa 0x4a40fc81df0cf2 0x76a018c03107d2) (w 0x25ec03881990262 0xa0c128855304c6 0x92c14a80f5024a 0x4a614a80f5024a))) (q (q (w 0x90400e807b03b5 0xd3c06b85c304ba 0x67c3b8845501a2 0xae42e981b4803b) (w 0x81435a882f066a 0x136419580470172 0x49c040865c80f7 0x37c03d814f02ae)) (q (w 0x1c34195829505f6 0x1ee26c858d0abe 0x2e435a8309063d 0xeca023c4d9008e) (w 0x814425822b030a 0xcac0fe89810172 0xc6405340d189b2 0x19743488081052a)))) (q (q (q (w 0x1c54068814f02ae 0x1c3403d871908be 0x1bfc3898129082a 0x88c348407b8062) (w 0x49e1bd83570016 0x114c06f83230f11 0x196227816500ca 0x8f42f485eb0bc1)) (q (w 0x1e840fe822f043a 0x4a60aa82b3041e 0xe41ee804106b1 0x54c01480a90016) (w 0xa612b834f033e 0x2604032812903bd 0x106c38a81270e32 0x136403d867702aa))) (q (q (w 0xe601886ff0e26 0x81442581d90d5d 0xfc402380b90e32 0x55401c870d0656) (w 0x1c4c26c807b0cee 0x106a018c0310dfe 0xc941bd809d01ea 0xbe41c0836f08fe)) (q (w 0xb143cb86e907d6 0x1364340856b06ae 0xc437086e30dd6 0x76c0cd81248073) (w 0x204082875301ea 0x121c1e4865704ae 0x2c4374834f0866 0x12c205404789b2))))) (q (q (q (q (w 0x53c23a80ef029a 0x1b843758681008e 0xc437180390de2 0x1ba400e868c808f) (w 0x1b8c02387710a6e 0xc401c86f10dc2 0x180c01283fa803b 0x9621980c70f8e)) (q (w 0x195c07c81670051 0xd3c01280650d1a 0x106c338837b007e 0xe43788433003a) (w 0x1bac37084d90d02 0x206200ec0310dc6 0xa0c131826d00e2 0xfa438d829501ea))) (q (q (w 0x117c37381450566 0x1b9c30581448053 0xfa40ef871a8063 0xa433d80310e1e) (w 0xbf200ec01d0e1e 0x157c2c788c50a32 0xc647d87a48053 0x44a01cc2950f9d)) (q (w 0xc3409e82110202 0x99c0c6832f0652 0x11e40148685006e 0x932014c3e90056) (w 0x1cdc1978329025e 0xde342803704ce 0x36201fc1eb05c1 0x160447e40478ee2)))) (q (q (q (w 0x2cc1c4406583ce 0x196032801c80e3 0x1c142d18071005d 0xf52017c01d0b26) (w 0x1943d282070b02 0x15fa032c01d07d2 0x164c1ab85150712 0x1ae4014803680f7)) (q (w 0x8c40f3807b0e76 0xaa400e83e90056 0x2a014c02f00ca 0xa4385402f888a) (w 0x20b2014c01d1196 0x964062851505fa 0x19415480290f4a 0xa600e83e90b26))) (q (q (w 0xacc2b983f504d9 0x1960c985ee806f 0x23b2014c0370051 0x2a01bc593052a) (w 0x164c10f807b8f32 0x27601481de8103 0x86a054c5290641 0x2c1e88529031e)) (q (w 0x164c0af8303019a 0x2e634780b388c6 0x35c2e1859b0be5 0xc2c25382650306) (w 0x164c3b880470e3a 0x16e2062c3e909b2 0x224c24c843f07a2 0x11a42c9815f0606)))))))) (q (q (q (q (q (q (q (w 0x31420c8265019b 0xa404e838f0e02 0xd32014c01d07d2 0x4043f9882b037e) (w 0x27600e84630b26 0x3163b883950b4d 0x25442a8879d03e5 0x1fcc42a80cd1062)) (q (w 0x1c441a7836708d2 0x106447d871906a6 0x27438680370cee 0x11e401486ff0e26) (w 0x1a02014c01d0b26 0x92c05940378876 0xdc378868d070e 0x742c980290d02))) (q (q (w 0x95407f8766803b 0x76a014c01d0b2a 0xe5a01bc12500ee 0xb7c15f409d88ea) (w 0xba43a98669009a 0x106c04e40cd8b2a 0xa600e85950052 0x5f40bb8249001d)) (q (w 0x9542cb80cd0206 0x232c23182c903da 0x3e00e80290196 0x1204ec0fb0039) (w 0xa4231809d001e 0x264c348400f803a 0x2761f480088053 0x3e007801d05d2)))) (q (q (q (w 0x165414887a30d21 0x3e00e800f04aa 0x764c1879f0639 0xd5c3c880a30015) (w 0x1f2051c55f0b1a 0xa5403980cf01aa 0x98c424407d8822 0x9ec125811700ee)) (q (w 0x3d401c8073024a 0x3c2088085052a 0x1ce125894e8073 0x15fc23585151059) (w 0x16341ab86830016 0x1ec434282230fce 0xd41f6800680ef 0x1d0c0888139006b))) (q (q (w 0xff403b8155018e 0x1dc3d8893e80ef 0x2304439407788ea 0x9401986e881ab) (w 0x19c406a84330ade 0x512012c27b00ee 0x9437385630e2e 0x79c012c039001e)) (q (w 0xb0c14b86688067 0x10343ad87d307e6 0x1de1a0869a8073 0x216403880390c16) (w 0x1da01cc4630b26 0x118c2c9885900e2 0x94019803880ef 0xfcc4854033801e))))) (q (q (q (q (w 0xcc2c988590d1a 0x960128463001e 0x782019c07d0d21 0x167c3094039867e) (w 0x30c0f0891b00ca 0x8bc10e8039017a 0xacc10787a103fa 0x1a441fe80a30e32)) (q (w 0xcc33b871502aa 0x19448d40338dc6 0x87438b80c303c2 0x5540fe862705de) (w 0xcc38740398566 0xce0128713001e 0x164c348844502f9 0xcc20683df03f6))) (q (q (w 0x462012c00f004a 0xa1c28080cf037e 0x21414a80ed0242 0xce1f4869302b2) (w 0x228c304864501cd 0x19630a85eb125e 0x9b2019c033001d 0x19e40aa80c700ca)) (q (w 0x1c6c38f87210066 0xce007834907d2 0x1a4c3d8894d0f49 0x19ea03ec3e90e3a) (w 0x135403e40bd8c16 0x94019809f071e 0xa543c280a68067 0x104c1328171010a)))) (q (q (q (w 0x19e4305803080fb 0xcc00783e900fa 0xce0128681004a 0x5843b1835d0015) (w 0xa1c0df88d880fb 0xa5407681590242 0xcc0078691010a 0x1a442c68106814f)) (q (w 0xe42cf81368187 0x1c640aa87a103fa 0x1c3c05386770186 0x1b8c38687130e2a) (w 0x20b2012c0250066 0x9ec2c9808100e6 0x96012800f08d2 0x37c13e403383be))) (q (q (w 0x31201cc28d0216 0x1ce1f486931172 0x197c34983e30485 0x75a053c14f02ae) (w 0x121c426830506be 0x1e9421982e51156 0x1c7405385eb00e6 0x940428771008e)) (q (w 0x1a0438d87210e3e 0x3c1f4803304f6 0xfa404687a4808f 0x11c33c8155038a) (w 0xcc34087210e36 0x6a2023c3e9004a 0x12bc25683050aaa 0x164c099407388aa)))))) (q (q (q (q (q (w 0x6e422c408d88c6 0xa3412d811b0502 0x30e2af84b2814f 0x169c00585290f35) (w 0x11a442a83030d16 0x9942c983df04f6 0x9400780470066 0x8cc02a81da808f)) (q (w 0xaa405d82f30222 0xa340cf811b04a6 0xb5c26a871c818b 0x9f2067c3e9071e) (w 0x9040ed40d5851a 0x3a408c819d0b86 0xa3404280d501e2 0x65c15383ce81ab))) (q (q (w 0x4d405d825f04e6 0x114c04883a70552 0x1bec450810910e2 0x29c3ae843301aa) (w 0x1e9412d828d0092 0x134c012800f019e 0xf4a048c033008e 0x8e0248023018a)) (q (w 0x244011893d0d31 0xcc02384d3004a 0x25cc053868c8047 0x8e02380250046) (w 0xbf442a85a704c9 0x164c0cf818b09a2 0xe3c26a871d07be 0x11c019802307d2)))) (q (q (q (w 0x117a011c025001e 0xdf42dc4047804a 0x164c34580c30606 0x9ec062409188d2) (w 0x14f42c240a78092 0xc9428f81db06c6 0x12ec19e8055033a 0x6e40878359097a)) (q (w 0x37c07e80f7035e 0x96c20b82830502 0x135401c80bb051a 0x29c13d80490e22) (w 0x2843f940c38cee 0x30c1ef85930122 0x12405380390176 0x9ec0238677051a))) (q (q (w 0x8c37187130066 0x2a011c00f004a 0xfa40b5402588d6 0xcec07a80368067) (w 0x9ec0668291010a 0x3c174809d04aa 0x13415485810046 0x1c22007c0230b2a)) (q (w 0x3c148804d05be 0x2a007c0230b2a 0x3c047403788de 0x2c4378400f8046) (w 0x2172011c6e10dd2 0x100414440398622 0xdb426584b5047e 0x3c1aa85230382))))) (q (q (q (q (w 0x1360bf87a4808f 0xa541404085801e 0x148c1aa81c1096a 0x2163d880848123) (w 0x11c04283e90e35 0x2a042c0470d02 0x15441c5852d07b2 0x196c2c9846310d2)) (q (w 0x70413884ca8143 0x29e2c983550a46 0x2a042c00f010a 0x148c2ca845d04f2) (w 0x30c30187a48187 0x15041c9817f0a06 0x16542918355053a 0x30e042800f04aa))) (q (q (w 0xcc12285530fdd 0xce00780850186 0x96c14681c10501 0xce0198085801e) (w 0x16340a8845d0015 0x38c4b840c386ae 0x1e840fe8137047e 0x5fc19281550e32)) (q (w 0x1b8c1b684cb0cee 0x1c540f881c10122 0x3c1aa85230e1e 0xce01980470e1a) (w 0xca023c1831169 0x3e042800f014e 0xce178896105dd 0xa1a042c2af11b5)))) (q (q (q (w 0x212408085530e9a 0x115416982f48123 0x10c01e81a2814f 0xc2c2db810f0a6a) (w 0x106c15e403d80d2 0xfc401d8330818b 0x3ac1f783ff002a 0xbc200ac71501be)) (q (w 0x324137403b8092 0x9fc3d240cd830e 0x20340bf870a819f 0x1cea06ac00f09ca) (w 0x35e0678229099a 0x12e16586fd0095 0x3d40ac814d00c2 0x10ec23a869b0d0a))) (q (q (w 0x5641a3807a80c3 0x157c2c6822301da 0x1843d286790d26 0x1ee21d873a80c3) (w 0x179c3a180350221 0x51403080c702aa 0xd600782e907d2 0x36617483e900c1)) (q (w 0x6542e585f10575 0x22cc0d781cf03fe 0xa7c40487a504b6 0x189c24f85e70552) (w 0x3c1f4800102aa 0x1c6c21d872e81c7 0x136c06b80d481cf 0x364073800101c6))))))) (q (q (q (q (q (q (w 0xd61f4800f006a 0x230443988530375 0xd406bc00901ab 0x1334393403587d2) (w 0x1ec401a40d98e06 0x1e7c0d3897a81c7 0x6b402884e711ce 0x12e23a804a81cf)) (q (w 0xd3439381af0b61 0x9b2074c1ad01ce 0x4ac074804b0ac6 0x53c0a681490226) (w 0x3c34a82b305e6 0x38c0808475006a 0x1ca4105870281d3 0x40407484db09ca))) (q (q (w 0x27c071800f08ea 0x173c48740e381c6 0xe9c0f086190442 0x42424f82b5130a) (w 0x189c0aa85e710e2 0x10cc455802b059e 0x261408f848281d3 0xac2198049090e)) (q (w 0x3ae01a80e307fa 0x19e2077c5830015 0x3c1f480e908be 0xb422f867c81d3) (w 0xfa438f40f1858e 0x15ea07bc00f09b6 0x138407880f707d2 0xd407580e909b6)))) (q (q (q (w 0x102074c0e3001e 0xf8c123815b0112 0x18c1058661038e 0x11d43f281d30e06) (w 0x8642d381ef035e 0x24740f081011166 0x1a541bc83e90e36 0x12417982b5055a)) (q (w 0x38c074872b04b6 0xfa020c035001e 0x2142b982b711e6 0x5bc10140e38866) (w 0x1bac33f86990b2a 0x1ba426686e081d3 0x1f340f140eb83e2 0x1baa078c59501f6))) (q (q (w 0x1394270808f01d6 0x39a047c4d309b6 0x56408981490256 0x1ba408084750d1a) (w 0x6da073c2990ce2 0x6242d881d50442 0x39e07380e881ef 0x180c06382b70169)) (q (w 0x38c07b80e70b02 0x188c1fe802b0866 0xb8c2fc85d50bee 0x38e01a800f0082) (w 0x3ac37589930d31 0x134c26d84e509c2 0x10400780e301cf 0x7fc02f819481c7))))) (q (q (q (q (w 0x6bc0e781d30ae6 0x404000855d093e 0xff400780f10ac2 0x1724071808f00bf) (w 0x10400782e30bee 0x10404e80350866 0xfa41c1871a806b 0x10401a808f8dce)) (q (w 0xd5c0a88024806b 0x180a012c58d1106 0xfea020c433016a 0xc6a00dc01b122a) (w 0x2d62b98571086e 0x1c2c44380e50fc9 0x15442a58583034e 0x16c14040e38aa6))) (q (q (w 0x1a140718377035e 0x148c1b5800b0e76 0x16242a985650a3e 0x232c2318587105a) (w 0xd410f800f0b26 0x16e01a803105d2 0x38e17987c10ae5 0x21642ec81690d3d)) (q (w 0x18ec284856f0852 0x6413a81950b9e 0x8840e781d30306 0xaa415982ad03c2) (w 0xfa4015800f01c6 0xe042a9854b00b6 0x161c2b2800b07b2 0xd410f859308c6)))) (q (q (q (w 0xf8418186988033 0x38c15681e10442 0x641ec83e90056 0x159428f85230016) (w 0x164c23185870b12 0x6602d8035043e 0x11a404083030d25 0x6401a859307d2)) (q (w 0xdd427582268033 0xf7c2c985230356 0x93c1a4800c80b7 0x3c37880e3800a) (w 0x19c4008866881cb 0x18cc2fa82e281d7 0x3de1c085710a12 0x1b82075c59301d5))) (q (q (w 0x1a400286e90b06 0x8840e9836b01d6 0xac07b829f007e 0x159400585510a96) (w 0x148c072821f0b0e 0x164c231882d0b12 0x641f480091196 0xc02075c00f006a)) (q (w 0xa2c34683a1010e 0x13dc2a4824f0412 0x145c1ec842910b2 0xf8403f86ea81ef) (w 0xa7c01f82210562 0x127c07b85730552 0x147c015800f01d6 0x87c2c385650016)))))) (q (q (q (q (q (w 0x20b42c4852301ca 0x24465859308c6 0x6601a801907d2 0x152c2a8856501dd) (w 0x2842c3866b101a 0x87c2c9800f08c6 0x16c380403f89a6 0x136c272803f071e)) (q (w 0x7dc353403f801e 0xd41f4803f0032 0xba447080608033 0xacc0244035828a) (w 0xd617882ed006a 0x12f202dc3e90032 0x9a41fd8345062a 0xac40e781d30ae6))) (q (q (w 0xfb406680850362 0x16406d407f8866 0x17c2ae85cd035e 0x1fc00d85610202) (w 0x10cc1f4802b001e 0x20dc28181468037 0x3c011856f09ce 0x1582011c4330ad6)) (q (w 0x152c46680230af6 0x1bac29181ad047e 0xfa400786e70036 0x1a6200dc05b01aa) (w 0x15cc03f82a91112 0xed41f4802b001e 0x10cc12780f10866 0x35400d83830592)))) (q (q (q (w 0x22da00dc47500b6 0xe0c373402380ea 0x17e061831280b3 0x6400d80350011) (w 0xfa406b401b87d2 0x10cc15b8572806b 0x7fc2b9407f806a 0x4042ae81af039e)) (q (w 0xd403f8433001e 0x16c1f48009011e 0x239437b401b8036 0x164c441817d0d36) (w 0x1fe00d801908c6 0x81c33c82a105e1 0x6403f87a50abe 0x1fe00d859307d2))) (q (q (w 0x216231859301b9 0x6403f87930075 0x214181868c8033 0x3c07184630b26) (w 0x164c2c485230462 0xee1f4800908c6 0x1c2a00cc01b0032 0x3a00dc4cd0072)) (q (w 0x16c01cc09d01ce 0xfa401f405b8032 0x18200cc01900b6 0xba401581e1016e) (w 0x180201fc239046a 0xba41f48061018e 0x554030405b801e 0xcb446e407f85d2))))) (q (q (q (q (w 0x16ec088408581ea 0x21434282670722 0x1c2c1f684ef07c6 0x1fc019805b0b5a) (w 0xfc21d869b0cce 0x8ec1f4802b028a 0x532019c00f0032 0x11d407a816d0096)) (q (w 0x7341948350807f 0x4fc48d838d030a 0x242411c89111156 0x8e411a80b50566) (w 0x21405e404b8566 0x12c38184ef07c6 0x1ec439486610d2a 0x64019823b093e))) (q (q (w 0x37c15e4033801e 0x3c1a4886f0836 0x218404a8118810b 0x3e40ad80a50c7e) (w 0x11d434d808f87c6 0x1ac400980850e16 0x8cc012866708be 0x3c01980190476)) (q (w 0xf2c1e18618804b 0x236c1758985090e 0x22ac2f185e50c42 0x23c062409d8866) (w 0x1a5405ac10108ea 0xfa4119828f016f 0x8d411c809d0cc2 0x64007823b093e)))) (q (q (q (w 0xfa40158033004a 0x6c402b81d0804b 0x324134882101d2 0x18cc02088db018e) (w 0xfb42ef85a90ebe 0x3c09680190396 0x5cc44740338866 0x16fc33286990dd6)) (q (w 0xcc11b88db0552 0xfa401580190466 0x18c4454033801e 0x2d4281865700e6) (w 0x8cc007868d0ade 0xaa422f86710032 0x3140d784ef0ae6 0x96c07881010512))) (q (q (w 0x10cc24f803308be 0x9402c802501aa 0x1cdc0518696804b 0x184350807a8083) (w 0x4bc17483ed0b56 0x8d4351892f0312 0xfa40158019001e 0x10ec35840418082)) (q (w 0x3c0a280410002 0xf2a020c02507d2 0x79431080578092 0x22ac3d884e9002e) (w 0xac21982cf013a 0x8e411a823b07d2 0x1ce15986a280c3 0x14c405b407b8e4e))))))))) (q (q (q (q (q (q (q (w 0x3c11d86610466 0x104030807b0032 0x1060128019001e 0x6243e3811d01d1) (w 0x1582019c00f0066 0x186000843301e2 0x1641f4800f0066 0x96012804101aa)) (q (w 0x1a8c3ca82eb00c9 0x1f9c40486cd012e 0x2400c87a50d26 0xf2a019c00f07d2) (w 0xb3c16a8621002e 0x127c3d884e903ca 0xcc219809d1156 0x1c6c11d82350472))) (q (q (w 0xac01280090e3e 0x9600c800f07d2 0x1cea019c58d0fe1 0x19941f18033013a) (w 0x1ce411d82350472 0x19ac40680390e52 0x9426984db09c2 0x9600c8233001e)) (q (w 0x72c11d82350139 0x1fc02d40338866 0xfa4012801b005a 0x198a00dc025009a) (w 0x151408a83dd0f2a 0x1174005851305ce 0x8cc007858d06ae 0x8fa020c5230032)))) (q (q (q (w 0x16c38588cd08ea 0x1cdc35182eb0a46 0x6c012823b0082 0x3c02f8019001e) (w 0x6c1f480250a46 0xfa401284b7019e 0x15a00dc035028a 0x7941678621002e)) (q (w 0x22ac24f87b109d2 0x8ec11a8239013a 0x5e1f4802b0866 0x152c2b287a90015) (w 0x2c1e080208083 0x86229846b0902 0x104005851111a1 0x239c0d685650f3e))) (q (q (w 0x10cc27382850042 0x6411980250a46 0x6400d80170012 0x1a5a010c3e9001e) (w 0x19c2020c6e91326 0x108a026c6e10eaa 0x13ac347867502de 0x140c02685950a82)) (q (w 0x62415484a50f8e 0x8cc02080b10d46 0x5c00480250a46 0xfa400780190036) (w 0x5c01080610042 0x6c1f48019001e 0x17448d88ee8013 0x30431e8351039a))))) (q (q (q (q (w 0xc9415985db04da 0x127c48c802d01b2 0x5e25b837f0e56 0xf43818475011d) (w 0x8cc34a85310cf6 0x13a411d86610e56 0x5c39380730092 0xdfc007801b0032)) (q (w 0x2438d8025096e 0x734021400987d2 0xc2c2d983eb0c3a 0x9200bc4e9046a) (w 0xca010c01b0696 0x2427080210e66 0xe400d800f0032 0x36404f401b8012))) (q (q (w 0x2427284e10036 0x1a6a004c00f004a 0x118c42e8667091e 0x1a6c21f802e8037) (w 0x8cc13b801b00e2 0x64007823b0b26 0x2403b80090462 0x24231859303ba)) (q (w 0x1a9427387368037 0x2400d85230142 0x1c7410087a48037 0x6e00483e90036) (w 0xd240c884f700a5 0x23434d4021893e 0x199c1f280210e16 0x164c11988830e76)))) (q (q (q (w 0x6c00c800f0476 0x118c464800908c6 0x2401880090b26 0x8cc05c401b806a) (w 0x96004801b0032 0x9402580b30d31 0x3c00480190466 0x1444013402f8036)) (q (w 0xbc04686970063 0x164c00c82330462 0x2a4005402f8012 0x180432640338852) (w 0x29c10b80bb0112 0x4044c3403585a6 0x1a405f810f000e 0xd433485e70c02))) (q (q (w 0x96c009853107d2 0x144401384630302 0x164c11d802f0462 0x3c00480190466) (w 0x164c2888027004a 0x6411980090462 0x9c0598696804f 0x2400c801b0466)) (q (w 0x19342478668804f 0x11e400b803d0852 0x6c27480190476 0x193a00bc00f0012) (w 0x2341ef840d10fe 0x14c40098017004a 0x8ec00d859300e6 0xac2318019001e)))))) (q (q (q (q (q (w 0x5e013800907d2 0x5e00b89070011 0x1c1c39880310461 0x136c27284e10142) (w 0x8cc007801709a6 0x5e00485930032 0x8438e804b051d 0xe7417e40218466)) (q (w 0x1c04297884f0106 0xfa4119817b0042 0x1e41f2801b0b26 0xe3c00c800f0476) (w 0xca010c009002e 0x164c11986ad0dee 0x52c0ba83e50036 0x3c11d801700f2))) (q (q (w 0x99423480090032 0x8600480170042 0xc2c2e280550085 0x238c488836909d2) (w 0x140c10a871d04ca 0x227c2a2870109ce 0x8cc010852306ea 0x8d400d856b0b26)) (q (w 0xf941f487210472 0x3c11d801700f2 0xe3a00dc0090032 0x6c26984db113e) (w 0x8ec00b807907ca 0x2400c8233001e 0x1972004c0090076 0x14c415982db007e)))) (q (q (q (w 0x2400786910e32 0x5e44180090e1e 0x1c3c33b81550109 0x21843b240198012) (w 0xa1c0ad8263037a 0x19741f181011092 0x7243d082db0466 0x220c38c82e90566)) (q (w 0x2433b8155001e 0x2bc0d980068037 0x18c3b681d3122a 0x1342003c23b10ca) (w 0x2940ad8113034a 0x1a44003865d0202 0x3c1fe80010012 0x2433b86910036))) (q (q (w 0x1c3c00b80190dfe 0x623a80090e26 0x4ac055807506b1 0x24c1ee8247012a) (w 0x1eb40a685570292 0x1e0ad80ed00fa 0x55431382350341 0x197400380178cee)) (q (w 0x1c3438a82b305b6 0x1c3c44186910e32 0x66004800f0002 0x13741f8801f0c01) (w 0x218403783588037 0xf8c069801f8486 0xbcc32e823302b6 0x23cc0f082ad05b6))))) (q (q (q (q (w 0x19dc2bc801b0dfe 0x6400983cd08be 0x1c6438687130e2a 0x438788830d22) (w 0x7a010c009001e 0x6c06986ff07c6 0x117c33b857902b6 0x6400982f10466)) (q (w 0x1a44010887d0cba 0x438687130e1e 0x1f200cc009001e 0x88c01b401f81da) (w 0x1c642c683bb0d22 0x8bc1dc40218012 0x9615980d1090a 0x9841ac82470045))) (q (q (w 0x1b40e3828904c6 0x940aa8677002a 0xe041ee808b0c1e 0x11dc32e800b02b6) (w 0x1c5415982db08de 0x8434884530e26 0x3c387870d0032 0x2252011c0010012)) (q (w 0x38400d82d912d6 0xea41b9857907e2 0x9622f86768037 0x12141c2842d0036) (w 0x8401180130906 0x1c3c38a801908a6 0x4004870d0e26 0x1c0e44001801e)))) (q (q (q (w 0x197417486910122 0x5fc38c82b305b6 0x24007870f0002 0x1e00386768027) (w 0x15ec012401982aa 0x438680130037 0x4e004800f0e1e 0x1e8411a81a1000d)) (q (w 0x197400986910e2a 0x5fc38c82b305b6 0x24007870f0002 0xacc16d865d0032) (w 0x40bf86910e32 0x1e004800f0e1e 0x70c275853b0135 0xd6404385af03d2))) (q (q (w 0x8fc2a582dd061e 0x96c2c589770b12 0x148c00983fd000e 0x1e00480010d22) (w 0x22c05d81430275 0x5b40f0801f067e 0x8cc11a81a10cee 0xbbc17984290782)) (q (w 0x1c540fe8483090a 0xacc16d865d08a6 0x1de2009c009001e 0xd0c091871100aa) (w 0x134200cc349082a 0x1a8c38888370f1a 0x26200cc0190dfe 0x20c1ac83430d46))))))) (q (q (q (q (q (w 0x6411988b700ea 0xf74045806d11b2 0x19dc0768477003e 0x1c34009814f02aa) (w 0xacc16d865d08ea 0x40bf86910e32 0x24003800f0e1e 0x3c004801a8027)) (q (w 0x2194116876e8033 0x149c402401b8476 0xfc400d865d066e 0x25dc33b82dd0af2) (w 0x120c214801908be 0xb412d80490e22 0x1a4400384530026 0x4291870f001e))) (q (q (w 0xc0c34840018012 0x2400085930102 0xa8a000c00108d2 0x5b4076807d008e) (w 0x14426988d90106 0xb6c32e82e90d22 0xb40bf87190566 0x136c38984e10e22)) (q (w 0x3c00084e50dfe 0x1c6415980170012 0x1c3438a802d02fe 0x1bfc2708711099a) (w 0x426d871309ca 0x2a003c009001e 0x148c2c9865b06ca 0x4c003870e8027)))) (q (q (q (w 0x1bfc38889190672 0x136c27284e10e26 0x6004800f0002 0x2400080290dc5) (w 0x84c27784ac800f 0x5740fa86ff0306 0x153c130882504d6 0x14fc38881af0aa6)) (q (w 0x54351891301e6 0x117c149800f09b6 0x1b8c16087190552 0x24a2009c0090002) (w 0xa4c0b1801308a6 0x1c3c00086e30b2a 0x24003870d0e26 0x1a419380028027))) (q (q (w 0x13bc1ad82cc802b 0xf5c2ca84c9062e 0xaa41198888802f 0x1a1c0c486a3021a) (w 0x5437f80170e22 0x2b422983f10666 0x1c4c26d87150d22 0x1c3400780010dc6)) (q (w 0x116a00ac3810012 0x5407d81e30282 0x105c24e87990016 0x165400380130cee) (w 0x2400086e30e1e 0x41da86e2800f 0x4e00384750012 0x117c0bc80670fb1))))) (q (q (q (w 0x1a43f08360802b 0x13fc0d780150cee 0x114c2a885530dfe 0xed42c2871109d6) (w 0x4c386864103e2 0x165400385230eee 0x3c00480010dc6 0x93c195801c800f)) (q (w 0x32c16882ff0e1a 0x1dec2fd829302c6 0x1c4c47d84790b2a 0x32009c3490dc6) (w 0x1802006c231049e 0x1254008814f0f3a 0x11ec1d4800308a6 0x3438684190656))) (q (q (w 0xf6402780130cee 0xd2410f800b0702 0x1c4c26d80050da6 0x3c37185950e2a) (w 0xe0048001000e 0x11427f81c30f3d 0x2c22985510aa6 0x1c3410f83b50b0a)) (q (w 0x148c3bb865b00d6 0x1b8c2ca80070006 0x90002 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h60 h64 h79 h81 h91 h106 h120 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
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
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2080943 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1083 21),Z2214,Z3635⟩,⟨Z184,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3934⟩,⟨(R u91 (R u79 Z557 79) 91),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z4104⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,Z3210,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1140 21),(R u101 Z2304 101),Z3694⟩,⟨Z395,(R u85 Z1478 85),Z2560,Z3987⟩,⟨Z612,(R Z1762 u106 106),(R (R Z2830 u56 56) u63 63),Z4127⟩,⟨Z925,Z1957,Z3318,Z925⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1215 120),Z2365,Z3821⟩,⟨Z469,Z1530,Z2626,Z4025⟩,⟨(R u79 Z757 79),Z1809,(R u120 Z2907 120),(R u79 Z757 79)⟩,⟨(R u91 Z971 91),Z2011,Z3425,(R u91 Z971 91)⟩⟩,⟨⟨Z156,(R u121 (R u91 Z1274 91) 121),Z2413,Z3909⟩,⟨Z516,(R (R Z1575 u27 27) u63 63),(R u60 Z2662 60),Z4067⟩,⟨(R u79 Z808 79),Z1868,(R u121 Z3137 121),(R u79 Z808 79)⟩,⟨(R u21 Z1048 21),Z2055,Z3522,(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1105 85),(R Z2221 u123 123),Z3649⟩,⟨Z287,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2466,(R Z3943 u14 14)⟩,⟨Z576,Z1724,(R Z2776 u56 56),Z4108⟩,⟨Z898,(R u37 Z1910 37),(R u127 (R (R Z3262 u95 95) u123 123) 127),Z898⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1159 85),Z2329,Z3746⟩,⟨Z404,Z1500,(R (R Z2567 u58 58) u178 178),Z3997⟩,⟨Z617,Z1771,(R u127 (R u120 Z2840 120) 127),Z4134⟩,⟨Z929,(R u37 Z1961 37),Z3323,Z929⟩⟩,⟨⟨(R u65 Z126 65),Z1220,Z2375,Z3866⟩,⟨Z479,Z1537,(R Z2641 u123 123),Z4032⟩,⟨(R (R u79 Z773 79) u95 95),Z1818,(R u120 Z2911 120),(R (R u79 Z773 79) u95 95)⟩,⟨Z989,Z2029,Z3489,Z989⟩⟩,⟨⟨Z161,Z1305,(R u127 (R u79 Z2418 79) 127),(R Z3918 u14 14)⟩,⟨(R u91 Z541 91),Z1606,Z2677,Z4071⟩,⟨(R u79 Z812 79),(R u37 Z1875 37),(R u121 Z3150 121),(R u79 Z812 79)⟩,⟨(R u21 Z1057 21),(R u57 (R u41 Z2067 41) 57),Z3546,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1109 85),Z2258,Z3665⟩,⟨Z292,(R u91 Z1425 91),Z2476,(R (R Z3950 u14 14) u106 106)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1732,(R u120 Z2792 120),(R Z4116 u106 106)⟩,⟨Z904,(R u101 Z1933 101),(R u127 Z3294 127),Z904⟩⟩,⟨⟨Z87,(R Z1180 u95 95),Z2340,Z3756⟩,⟨(R u41 (R u1 Z415 1) 41),Z1511,Z2591,Z4006⟩,⟨Z651,Z1782,(R u127 Z2852 127),Z4141⟩,⟨Z943,(R u101 Z1985 101),Z3328,Z943⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1224 120),(R Z2381 u106 106),Z3898⟩,⟨Z488,Z1541,(R Z2646 u123 123),(R Z4039 u106 106)⟩,⟨Z794,(R (R Z1842 u44 44) u164 164),(R u121 Z2939 121),Z794⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 Z2045 120),Z3500,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z175,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u127 Z2425 127),Z3925⟩,⟨(R u91 Z546 91),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2686 120),Z4077⟩,⟨Z816,(R u37 Z1885 37),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z816⟩,⟨(R u85 Z1064 85),(R u57 (R u41 Z2080 41) 57),Z3601,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1129,(R (R Z2273 u106 106) u124 124),Z3689⟩,⟨(R u79 Z335 79),Z1437,Z2486,(R Z3954 u14 14)⟩,⟨Z603,Z1751,Z2796,(R Z4122 u106 106)⟩,⟨Z921,(R u101 Z1938 101),(R u120 Z3304 120),Z921⟩⟩,⟨⟨(R u1 Z92 1),Z1193,(R Z2353 u14 14),Z3816⟩,⟨(R Z455 u105 105),(R Z1521 u14 14),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4021⟩,⟨Z718,Z1797,(R u120 Z2894 120),Z4148⟩,⟨(R u91 Z967 91),(R u101 Z1997 101),Z3417,(R u91 Z967 91)⟩⟩,⟨⟨Z149,(R u120 Z1228 120),(R (R Z2408 u15 15) u63 63),Z3905⟩,⟨Z499,Z1546,(R u60 Z2655 60),Z4043⟩,⟨(R u79 Z804 79),Z1862,(R u121 Z2977 121),(R u79 Z804 79)⟩,⟨Z1037,(R u120 Z2051 120),Z3506,Z1037⟩⟩,⟨⟨Z180,Z1338,Z2435,Z3930⟩,⟨(R u79 Z551 79),(R Z1654 u95 95),(R u37 (R u21 Z2710 21) 37),Z4086⟩,⟨Z820,(R u101 Z1891 101),Z3205,Z820⟩,⟨(R u21 Z1077 21),Z2135,Z3610,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1085 21),(R (R Z2217 u105 105) u123 123),Z3641⟩,⟨Z185,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3935⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1698 65) 101),Z2753,Z4105⟩,⟨Z883,(R u37 Z1906 37),(R u127 (R Z3258 u123 123) 127),Z883⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),(R u101 Z2310 101),Z3699⟩,⟨Z400,(R u85 Z1481 85),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3990⟩,⟨Z613,(R Z1763 u106 106),(R u127 (R u120 Z2837 120) 127),Z4128⟩,⟨Z926,Z1958,Z3319,Z926⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2369,Z3823⟩,⟨Z473,Z1532,Z2627,Z4026⟩,⟨(R u79 Z765 79),Z1813,(R u120 Z2908 120),(R u79 Z765 79)⟩,⟨(R u91 Z980 91),Z2016,Z3427,(R u91 Z980 91)⟩⟩,⟨⟨Z158,(R u121 (R u91 Z1277 91) 121),(R u127 Z2414 127),Z3910⟩,⟨Z521,(R (R (R Z1576 u15 15) u27 27) u63 63),Z2663,(R Z4068 u106 106)⟩,⟨(R u79 Z809 79),Z1869,(R u121 Z3138 121),(R u79 Z809 79)⟩,⟨(R u21 Z1049 21),(R u120 Z2056 120),Z3524,(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1106 85),(R (R Z2222 u105 105) u123 123),Z3651⟩,⟨Z288,(R u91 Z1421 91),Z2472,(R Z3944 u14 14)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1726,(R Z2777 u56 56),Z4112⟩,⟨Z899,(R u37 Z1911 37),(R u127 (R (R Z3263 u95 95) u123 123) 127),Z899⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),Z2330,Z3747⟩,⟨Z405,Z1501,Z2588,Z3999⟩,⟨(R u79 Z645 79),Z1773,(R u127 (R u120 Z2841 120) 127),Z4135⟩,⟨(R Z930 u81 81),(R u37 Z1969 37),Z3325,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1221 120),(R Z2376 u106 106),Z3868⟩,⟨(R Z480 u14 14),Z1538,(R Z2642 u123 123),Z4035⟩,⟨(R (R u79 Z774 79) u95 95),Z1819,(R u121 Z2931 121),(R (R u79 Z774 79) u95 95)⟩,⟨Z995,(R Z2034 u56 56),Z3491,Z995⟩⟩,⟨⟨Z163,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u127 Z2420 127),Z3920⟩,⟨(R u79 Z543 79),Z1620,(R u120 Z2679 120),Z4072⟩,⟨(R u79 Z813 79),(R u37 Z1876 37),Z3158,(R u79 Z813 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 (R u41 Z2070 41) 57),Z3550,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1111 85),Z2267,Z3666⟩,⟨Z293,(R u91 Z1426 91),Z2482,(R Z3951 u14 14)⟩,⟨Z592,(R Z1734 u33 33),(R u120 Z2793 120),(R Z4117 u106 106)⟩,⟨Z906,(R u101 Z1934 101),(R u127 (R u120 Z3298 120) 127),Z906⟩⟩,⟨⟨Z88,Z1182,Z2341,Z3810⟩,⟨(R u41 (R u1 Z421 1) 41),Z1513,Z2592,Z4013⟩,⟨Z704,Z1785,(R u120 Z2887 120),Z4142⟩,⟨Z946,(R u101 Z1986 101),Z3351,Z946⟩⟩,⟨⟨Z139,Z1225,Z2382,Z3900⟩,⟨Z491,Z1543,Z2647,Z4040⟩,⟨Z795,(R (R Z1843 u44 44) u164 164),(R u121 Z2941 121),Z795⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2047 120),Z3501,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z176,Z1335,(R u79 Z2426 79),Z3927⟩,⟨Z547,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2689,Z4080⟩,⟨Z817,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z817⟩,⟨(R u85 Z1066 85),(R u41 (R Z2086 u33 33) 41),Z3602,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1130 21),(R (R Z2275 u106 106) u124 124),Z3690⟩,⟨(R u79 Z343 79),(R Z1446 u124 124),Z2487,(R Z3959 u14 14)⟩,⟨Z607,Z1754,Z2798,Z4124⟩,⟨Z922,(R u101 Z1939 101),(R u120 Z3305 120),Z922⟩⟩,⟨⟨(R u1 Z102 1),Z1199,(R Z2354 u14 14),Z3817⟩,⟨Z459,(R Z1525 u14 14),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4022⟩,⟨Z719,Z1799,(R u120 Z2903 120),Z4152⟩,⟨Z968,(R u101 Z1998 101),Z3418,Z968⟩⟩,⟨⟨Z150,(R u121 (R u91 Z1265 91) 121),Z2409,Z3906⟩,⟨Z502,Z1548,(R u60 Z2656 60),Z4044⟩,⟨(R u79 Z805 79),Z1865,(R u121 Z2979 121),(R u79 Z805 79)⟩,⟨Z1041,Z2052,Z3517,Z1041⟩⟩,⟨⟨Z181,Z1339,Z2437,Z3931⟩,⟨(R u91 Z554 91),(R Z1655 u95 95),(R u37 (R u21 Z2716 21) 37),Z4088⟩,⟨Z821,(R u101 Z1895 101),Z3206,Z821⟩,⟨(R u21 Z1078 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3613,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1103 85),(R (R Z2219 u105 105) u123 123),Z3644⟩,⟨Z187,(R (R u91 Z1391 91) u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3938⟩,⟨Z565,Z1712,Z2770,Z4106⟩,⟨Z896,(R u37 Z1907 37),(R u127 (R (R Z3259 u95 95) u123 123) 127),Z896⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1144 21),(R u101 Z2311 101),Z3706⟩,⟨Z401,(R u85 Z1482 85),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3993⟩,⟨Z615,Z1765,(R u120 Z2838 120),Z4131⟩,⟨Z927,(R u37 Z1959 37),Z3321,Z927⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1217 120),Z2370,Z3825⟩,⟨Z474,Z1533,Z2630,Z4027⟩,⟨(R (R u79 Z771 79) u95 95),Z1814,(R u120 Z2909 120),(R (R u79 Z771 79) u95 95)⟩,⟨(R u91 Z982 91),Z2020,Z3428,(R u91 Z982 91)⟩⟩,⟨⟨Z159,(R u121 Z1280 121),(R u79 Z2415 79),Z3911⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R Z1578 u15 15) u27 27) u63 63),(R u60 Z2667 60),Z4069⟩,⟨(R u79 Z810 79),Z1870,(R u127 (R u121 Z3143 121) 127),(R u79 Z810 79)⟩,⟨(R u21 Z1050 21),(R u120 Z2057 120),Z3525,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1107 85),Z2254,Z3661⟩,⟨Z290,(R u91 Z1422 91),Z2473,(R Z3946 u14 14)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1727,(R u120 Z2790 120),(R Z4114 u106 106)⟩,⟨Z901,(R u37 Z1913 37),(R u127 (R u120 Z3292 120) 127),Z901⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),Z2332,Z3750⟩,⟨Z406,Z1504,Z2589,Z4001⟩,⟨(R u79 Z647 79),Z1774,(R u127 Z2849 127),Z4136⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),Z3326,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R Z2377 u106 106),Z3895⟩,⟨(R Z484 u14 14),Z1539,(R Z2644 u123 123),Z4037⟩,⟨(R (R u79 Z775 79) u95 95),Z1822,(R u121 Z2932 121),(R (R u79 Z775 79) u95 95)⟩,⟨Z1001,(R Z2035 u56 56),Z3495,Z1001⟩⟩,⟨⟨Z172,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3922⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2680 120),Z4073⟩,⟨Z814,(R u37 Z1879 37),Z3178,Z814⟩,⟨(R u85 Z1060 85),(R u57 (R u41 Z2074 41) 57),Z3598,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),(R (R Z2270 u106 106) u124 124),Z3668⟩,⟨(R u79 Z331 79),(R u91 Z1428 91),Z2484,(R Z3952 u14 14)⟩,⟨Z595,(R Z1735 u33 33),(R u120 Z2794 120),(R Z4118 u106 106)⟩,⟨Z908,(R u101 Z1936 101),(R u127 (R u120 Z3299 120) 127),Z908⟩⟩,⟨⟨(R u1 Z90 1),Z1187,Z2343,Z3811⟩,⟨(R u65 Z434 65),Z1515,Z2593,Z4017⟩,⟨Z706,(R Z1787 u33 33),(R u120 Z2888 120),Z4143⟩,⟨(R Z957 u27 27),(R u101 Z1987 101),Z3412,(R Z957 u27 27)⟩⟩,⟨⟨Z141,(R u120 Z1226 120),Z2383,Z3901⟩,⟨Z496,Z1544,(R u60 Z2649 60),Z4041⟩,⟨Z796,(R (R Z1844 u44 44) u164 164),(R u121 Z2943 121),Z796⟩,⟨(R (R Z1015 u28 28) u148 148),Z2048,Z3503,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z178,Z1336,(R u127 (R u79 Z2427 79) 127),Z3928⟩,⟨(R u91 Z548 91),Z1643,(R u120 Z2692 120),(R Z4082 u106 106)⟩,⟨Z818,(R u101 Z1889 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z818⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u41 Z2124 41),Z3606,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1131 21),Z2276,Z3691⟩,⟨(R u79 Z346 79),Z1447,(R u121 Z2516 121),Z3981⟩,⟨Z610,Z1757,Z2804,Z4125⟩,⟨Z923,(R u101 Z1940 101),(R u120 Z3310 120),Z923⟩⟩,⟨⟨(R u1 Z103 1),(R Z1205 u56 56),Z2358,Z3818⟩,⟨Z462,Z1527,(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z4023 u106 106)⟩,⟨Z723,Z1800,(R u120 Z2905 120),Z4158⟩,⟨Z969,(R u101 Z2000 101),Z3420,Z969⟩⟩,⟨⟨Z151,(R u121 Z1268 121),(R u127 Z2411 127),(R Z3907 u106 106)⟩,⟨(R Z510 u106 106),Z1550,Z2657,Z4048⟩,⟨(R u79 Z806 79),Z1866,(R u121 Z2981 121),(R u79 Z806 79)⟩,⟨(R u21 Z1044 21),(R u120 Z2053 120),Z3519,(R u21 Z1044 21)⟩⟩,⟨⟨Z182,Z1340,Z2444,Z3932⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1656 u95 95),(R u101 (R u85 Z2736 85) 101),Z4100⟩,⟨Z822,(R u101 Z1896 101),Z3207,Z822⟩,⟨(R u21 Z1080 21),Z2170,Z3632,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1104 85),(R (R Z2220 u105 105) u123 123),Z3645⟩,⟨Z284,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3941 u14 14)⟩,⟨Z570,Z1723,Z2771,Z4107⟩,⟨Z897,(R u37 Z1908 37),(R u127 (R (R Z3260 u95 95) u123 123) 127),Z897⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1156 85),(R Z2325 u105 105),Z3745⟩,⟨Z403,(R Z1496 u95 95),(R (R (R Z2565 u49 49) u58 58) u178 178),(R Z3995 u106 106)⟩,⟨Z616,Z1770,(R u120 Z2839 120),Z4133⟩,⟨Z928,(R u37 Z1960 37),Z3322,Z928⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1218 120),Z2371,Z3854⟩,⟨Z475,Z1536,Z2639,Z4028⟩,⟨(R u79 Z772 79),Z1817,(R u120 Z2910 120),(R u79 Z772 79)⟩,⟨(R Z985 u81 81),Z2022,Z3488,(R Z985 u81 81)⟩⟩,⟨⟨Z160,Z1288,(R u127 Z2416 127),Z3916⟩,⟨(R u79 Z539 79),(R (R (R Z1579 u15 15) u27 27) u63 63),(R u120 Z2674 120),Z4070⟩,⟨(R u79 Z811 79),(R u37 Z1873 37),(R u127 (R u121 Z3144 121) 127),(R u79 Z811 79)⟩,⟨(R u21 Z1052 21),Z2059,Z3545,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1108 85),Z2256,Z3663⟩,⟨Z291,(R u91 Z1423 91),Z2475,(R Z3949 u14 14)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1729,(R u120 Z2791 120),(R Z4115 u106 106)⟩,⟨Z903,(R u101 Z1932 101),(R u127 Z3293 127),Z903⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1171 85),Z2335,Z3752⟩,⟨(R u1 Z408 1),Z1507,Z2590,Z4003⟩,⟨(R u79 Z648 79),Z1775,(R u127 Z2850 127),Z4139⟩,⟨Z936,(R u37 Z1972 37),Z3327,Z936⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1223 120),(R Z2378 u106 106),(R Z3896 u14 14)⟩,⟨Z486,Z1540,(R Z2645 u123 123),Z4038⟩,⟨Z777,(R (R Z1839 u44 44) u164 164),(R u121 Z2934 121),Z777⟩,⟨(R (R Z1011 u28 28) u148 148),Z2042,Z3496,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z174,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u127 (R u79 Z2424 79) 127),Z3923⟩,⟨(R u79 Z545 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2685 120),Z4074⟩,⟨Z815,(R u37 Z1880 37),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z815⟩,⟨(R u85 Z1062 85),(R u57 (R u41 Z2076 41) 57),Z3599,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1128,(R (R Z2272 u106 106) u124 124),Z3670⟩,⟨(R u79 Z334 79),Z1431,Z2485,(R Z3953 u14 14)⟩,⟨Z602,Z1750,(R u120 Z2795 120),(R Z4119 u106 106)⟩,⟨Z920,(R u101 Z1937 101),(R u127 Z3300 127),Z920⟩⟩,⟨⟨(R u1 Z91 1),Z1188,Z2346,Z3813⟩,⟨(R u65 Z443 65),Z1518,Z2594,Z4019⟩,⟨Z717,Z1796,(R u120 Z2889 120),Z4146⟩,⟨(R Z962 u27 27),(R u101 Z1996 101),Z3413,(R Z962 u27 27)⟩⟩,⟨⟨Z147,(R u120 Z1227 120),Z2387,Z3903⟩,⟨Z497,Z1545,Z2650,Z4042⟩,⟨Z797,Z1849,(R (R u121 (R Z2945 u105 105) 121) u123 123),Z797⟩,⟨Z1022,(R u120 Z2049 120),Z3505,Z1022⟩⟩,⟨⟨Z179,Z1337,(R u127 (R u79 Z2428 79) 127),(R Z3929 u106 106)⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1653 u95 95),(R Z2697 u124 124),Z4084⟩,⟨Z819,(R u101 Z1890 101),Z3188,Z819⟩,⟨Z1076,(R u41 Z2126 41),Z3608,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1133 21),(R u37 Z2278 37),Z3692⟩,⟨(R Z349 u69 69),(R u21 Z1449 21),Z2541,Z3983⟩,⟨Z611,(R Z1760 u106 106),Z2806,Z4126⟩,⟨Z924,(R u101 Z1941 101),Z3317,Z924⟩⟩,⟨⟨(R u1 Z104 1),(R Z1206 u56 56),Z2359,Z3820⟩,⟨Z463,Z1529,(R (R Z2619 u59 59) u179 179),Z4024⟩,⟨(R u79 Z751 79),Z1808,(R u120 Z2906 120),(R u79 Z751 79)⟩,⟨(R u91 Z970 91),Z2009,Z3422,(R u91 Z970 91)⟩⟩,⟨⟨Z155,(R u121 Z1271 121),(R u79 Z2412 79),Z3908⟩,⟨Z512,Z1551,(R u60 Z2661 60),Z4066⟩,⟨(R u79 Z807 79),Z1867,(R u127 (R u121 Z3132 121) 127),(R u79 Z807 79)⟩,⟨(R u21 Z1046 21),(R u120 Z2054 120),Z3521,(R u21 Z1046 21)⟩⟩,⟨⟨Z183,(R u91 Z1381 91),Z2450,Z3933⟩,⟨(R u79 Z556 79),(R Z1657 u95 95),(R u101 (R u85 Z2742 85) 101),(R Z4103 u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z3208,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3633,(R u21 Z1081 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
