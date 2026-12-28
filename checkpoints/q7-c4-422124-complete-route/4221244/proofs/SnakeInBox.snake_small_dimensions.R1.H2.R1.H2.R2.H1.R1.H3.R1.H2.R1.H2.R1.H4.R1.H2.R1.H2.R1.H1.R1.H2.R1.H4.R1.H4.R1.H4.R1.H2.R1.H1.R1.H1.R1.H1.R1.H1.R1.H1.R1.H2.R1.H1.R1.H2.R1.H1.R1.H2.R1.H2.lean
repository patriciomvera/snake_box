import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2080597 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033262176) (lf 155653) (lf 155653)) (lf 792726454291169416) (lf 1794243) (lf 974899)) (node (lf 1155085) (lf 106114751733905) (lf 5839167571) (lf 3293443)) (node (lf 14429642899) (lf 833265998702641304) (lf 15034196186) (lf 98965710602256)) (node (lf 15101075617) (lf 9445602263833815416992) (lf 135805189808295) (lf 15772057652))) (node (node (lf 4630585349) (lf 3288703013) (lf 13758931085) (lf 2056371)) (node (lf 10134659219) (lf 12282388627) (lf 52232641372183) (lf 3227943)) (node (lf 88520954929289) (lf 4362575925) (lf 14967070935) (lf 105563317338136)) (node (lf 88255274414894044026257412) (lf 112713432342661) (lf 925769) (lf 109964048269376))) (node (node (lf 2617434119) (lf 4228243495) (lf 1712209) (lf 16577781943)) (node (lf 5704458261) (lf 9002857884217955877012) (lf 9076798002144061472918) (lf 3195205)) (node (lf 4093911061) (lf 106115691405495) (lf 123710025179345) (lf 688163)) (node (lf 56628540137479) (lf 127008023109831) (lf 7315693645) (lf 15033983072))) (node (node (lf 40133852274697) (lf 35737416605713) (lf 123709085556937) (lf 1153058960071049438)) (node (lf 47830433718279) (lf 9076653869361651925142) (lf 16846119067) (lf 3293535)) (node (lf 1318945) (lf 35738289143856) (lf 1053968771944571074) (lf 125355600674856)) (node (lf 1384489) (lf 972891882211819716) (lf 16040911023) (lf 131954818023496)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301697636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 5436448837) (lf 549504032302579762)) (node (lf 112161729912964) (lf 8855301943827497320616) (lf 14698602707) (lf 3178761)) (node (lf 14429905047) (lf 12819341499) (lf 53332690034775) (lf 9664364560)) (node (lf 123708011454609) (lf 680003) (lf 1108016365720617126) (lf 13087719478))) (node (node (lf 10000343173) (lf 7315234853) (lf 8707854109071898083468) (lf 9224480056518695862450)) (node (lf 14161207443) (lf 33538661720085) (lf 531472590289027094) (lf 3244331)) (node (lf 119307280507017) (lf 532541) (lf 14967038159) (lf 117657945423896)) (node (lf 99517145063557) (lf 1026930679425286276) (lf 13282160192310947151912) (lf 125357211287616))) (node (node (lf 11208302727) (lf 11879702671) (lf 53331750395977) (lf 1007675)) (node (lf 3556941829) (lf 34638307581975) (lf 119311441666201) (lf 3227975)) (node (lf 6241624085) (lf 12953575607) (lf 141302345474257) (lf 15435874339)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 132507057627309) (lf 15436636262))) (node (node (lf 92919001325703) (lf 62126769446929) (lf 123709085556881) (lf 1153056760510791870)) (node (lf 10256632912558071889926) (lf 106115288719541) (lf 6510321755) (lf 3342691)) (node (lf 4362346513) (lf 106115691421857) (lf 59930162274341) (lf 131952670539816)) (node (lf 3288670245) (lf 972891882211819656) (lf 1974385) (lf 15435874388)))) (node (node (node (node (lf 1204359) (lf 15772467302) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 7315497029) (lf 2007251)) (node (lf 927837190414786694) (lf 3959857203) (lf 51132995624981) (lf 3211543)) (node (lf 18143619751945) (lf 9224227824150620029082) (lf 123710025195735) (lf 126453501706256)) (node (lf 811043) (lf 1728707) (lf 7584145449) (lf 123157516910646))) (node (node (lf 11074183301) (lf 15906250925) (lf 14027448519) (lf 974903)) (node (lf 1677893651) (lf 270245118056103956) (lf 122610110881943) (lf 3211569)) (node (lf 6789122479188201341064) (lf 106115557138605) (lf 53332690051153) (lf 15771828248)) (node (lf 125906229502117) (lf 56630687948871) (lf 1007723) (lf 131954281152576))) (node (node (lf 11208417415) (lf 16040452263) (lf 53331750363153) (lf 8255283293)) (node (lf 99516071190675) (lf 531454995955236886) (lf 119311374549144) (lf 3195211)) (node (lf 12819112087) (lf 1564859) (lf 8302034753247350751392) (lf 100066832859176)) (node (lf 127005875364007) (lf 1646665) (lf 1067481769849749676) (lf 16107724912))) (node (node (lf 92919001325701) (lf 132503030849705) (lf 132505178546321) (lf 17248821441)) (node (lf 118207768879251) (lf 106115288719513) (lf 6510321749) (lf 3244397)) (node (lf 53328528744465) (lf 141300197728433) (lf 1099004218327990436) (lf 13087703092)) (node (lf 101716168335525) (lf 12175328519692063703106) (lf 132507192107185) (lf 123159664394326)))) (node (node (node (lf 1089541) (lf 1925295) (lf 15906513101) (lf 2023635)) (node (lf 7674638256168252850312) (lf 12282405043) (lf 46734747664404) (lf 3227941)) (node (lf 17593863946248) (lf 4362575931) (lf 15101321431) (lf 10200834072)) (node (lf 55528894308389) (lf 55531042086981) (lf 7584129097) (lf 15772074038))) (node (node (lf 1105927) (lf 15906349229) (lf 16040714439) (lf 2023655)) (node (lf 5704425491) (lf 6936804533563976614036) (lf 9076798002144061571270) (lf 3277119)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 53332622934048) (lf 12214255651)) (node (lf 30239724216359) (lf 127007486189767) (lf 2056427) (lf 1597524))) (node (node (lf 1122313) (lf 35737416622121) (lf 132505178595529) (lf 8188035132)) (node (lf 1237015) (lf 135802102669479) (lf 8255168603) (lf 3178833)) (node (lf 999903581619568790) (lf 1564847) (lf 9445746396616225063072) (lf 109962437656616)) (node (lf 1035927981531660455) (lf 44535120437257) (lf 132507192058031) (lf 125357748158536))) (node (node (lf 110511187435657) (lf 97318390276241) (lf 8855446076609906966672) (lf 3187075)) (node (lf 100615582834823) (lf 101716973658265) (lf 794717) (lf 3252619)) (node (lf 12953329817) (lf 9445602264933595545776) (lf 6912794663) (lf 123157382692916)) (node (lf 101716705222821) (lf 1925325) (lf 1085498367919390896) (lf 15772336214))))) (node (node (node (node (node (lf 155655) (lf 15772418144) (lf 155655) (lf 155655)) (lf 828755251310133384) (lf 1925339) (lf 1007699)) (node (lf 9887797121270329483268) (lf 132504104607913) (lf 6107603027) (lf 3318163)) (node (lf 118209782145171) (lf 864792845495894168) (lf 14832845004) (lf 100065222246416)) (node (lf 106113677861009) (lf 1597507) (lf 1108016365720846534) (lf 131953475846196))) (node (node (lf 2483200005) (lf 4094042157) (lf 15906611405) (lf 1859795)) (node (lf 10403094675) (lf 12550824083) (lf 531476438915366982) (lf 3309863)) (node (lf 101715631349911) (lf 4362575925) (lf 14967070935) (lf 13087473688)) (node (lf 99517413531813) (lf 125907571875973) (lf 925737) (lf 12885590080))) (node (node (lf 4764917767) (lf 4228243471) (lf 53331750412361) (lf 16577650871)) (node (lf 29138736029701) (lf 9002857885867424645268) (lf 9076798001593970114710) (lf 3227973)) (node (lf 6241394709) (lf 12953575611) (lf 123710025179297) (lf 14362001443)) (node (lf 88859811084653856798556166) (lf 118211393151111) (lf 110016382146554406048989228) (lf 15301640259))) (node (node (lf 40134926082057) (lf 62126769446957) (lf 132505178579145) (lf 1153058960071049406)) (node (lf 47832447000599) (lf 9076626847213796245654) (lf 1810525) (lf 3318163)) (node (lf 2214797329) (lf 35738289143840) (lf 1876069) (lf 126455112319016)) (node (lf 26940786663461) (lf 7969930299079227113608) (lf 131407143362735) (lf 14362001492)))) (node (node (node (node (lf 1106053) (lf 15772450916) (lf 1106053) (lf 1106053)) (lf 483373) (lf 7315529805) (lf 2023669)) (node (lf 9731956871) (lf 8855234388183685070992) (lf 14430134419) (lf 3227913)) (node (lf 118209782145159) (lf 12685107355) (lf 53332690001999) (lf 117657408552976)) (node (lf 303139) (lf 811075) (lf 9076870067985174806694) (lf 109963377180726))) (node (node (lf 11074084997) (lf 7315365933) (lf 5436465223) (lf 16443547829)) (node (lf 14161240211) (lf 32988906012708) (lf 531476438915268630) (lf 3260715)) (node (lf 119309428007063) (lf 4094074925) (lf 1827031) (lf 123155503644696)) (node (lf 125906229469349) (lf 1026932878448541828) (lf 1925227) (lf 126456722931776))) (node (node (lf 13355786375) (lf 16040468655) (lf 62128917192781) (lf 2056411)) (node (lf 5704425477) (lf 279253416822489110) (lf 123709622395033) (lf 3260743)) (node (lf 414364153214615572) (lf 12953575599) (lf 123709890896033) (lf 1925155)) (node (lf 100616656707719) (lf 8486430125394151096454) (lf 130307497500845) (lf 1925187))) (node (node (lf 110511187370119) (lf 91882494582086001678942224) (lf 132505178579089) (lf 1126035162746568894)) (node (lf 10256777027746147745798) (lf 101717107974313) (lf 6241869909) (lf 3228009)) (node (lf 6509830161) (lf 141300197744829) (lf 1099008066820260036) (lf 100067638165556)) (node (lf 2751766537) (lf 972891882211803272) (lf 7584194609) (lf 876628)))) (node (node (node (node (lf 1597575) (lf 131956831289446) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 7315628109) (lf 2007219)) (node (lf 44533509398537) (lf 3557187603) (lf 51132995510293) (lf 3293463)) (node (lf 144128933447761928) (lf 1548349) (lf 15101321435) (lf 9664552976)) (node (lf 1351717) (lf 1859779) (lf 843849) (lf 125356540198966))) (node (node (lf 13221666949) (lf 12684992677) (lf 14966989007) (lf 7986798679)) (node (lf 29138736029715) (lf 32988905898004) (lf 135804250415303) (lf 3162431)) (node (lf 7969714099905612644488) (lf 105565801365676) (lf 53332690051105) (lf 131951596797976)) (node (lf 125906229436549) (lf 56630687883271) (lf 1941739) (lf 13422362691))) (node (node (lf 13355901063) (lf 16040583343) (lf 62128917192721) (lf 7315628093)) (node (lf 99516071190661) (lf 531458844581478422) (lf 123159866572952) (lf 3244363)) (node (lf 14966595735) (lf 12819292335) (lf 9445746397716005191840) (lf 105564391079976)) (node (lf 127005338427527) (lf 40136939708425) (lf 1957999) (lf 13422461000))) (node (node (lf 110511187370117) (lf 106114751783057) (lf 132506252353681) (lf 141303419248833)) (node (lf 10268893319) (lf 101717107875993) (lf 6510321749) (lf 3309933)) (node (lf 53330676293657) (lf 141300197728417) (lf 9003074083391570215076) (lf 109963242962996)) (node (lf 101716705222823) (lf 1695949) (lf 141303419347121) (lf 125358687682646)))) (node (node (node (lf 872488965) (lf 1925307) (lf 14027432077) (lf 2023603)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 50583239688212) (lf 3309861)) (node (lf 17593863929864) (lf 4094124085) (lf 15101321423) (lf 92369177608216)) (node (lf 55528894341157) (lf 55531042021381) (lf 827465) (lf 131953610063926))) (node (node (lf 1543577607) (lf 15906218125) (lf 13893165199) (lf 2023639)) (node (lf 46732801122323) (lf 9002857885867424759972) (lf 8191327264458147414166) (lf 3309887)) (node (lf 7969822190145161560200) (lf 35738356211759) (lf 53332622835744) (lf 12885426211)) (node (lf 30239321546759) (lf 127008023060679) (lf 1941613) (lf 14362001475))) (node (node (lf 13745036271623) (lf 35737416622097) (lf 114912858284177) (lf 7248511036)) (node (lf 30238247673875) (lf 105015642742935) (lf 14967087323) (lf 3293521)) (node (lf 999903581619568782) (lf 1581121) (lf 6913040483) (lf 11274977320)) (node (lf 1035923583082487942) (lf 114912455614661) (lf 16175194319) (lf 126457259802696))) (node (node (lf 110512261177481) (lf 132503030833321) (lf 8855446076609906933904) (lf 3195139)) (node (lf 118207768879239) (lf 106115288604825) (lf 6241820749) (lf 3187075)) (node (lf 15100813465) (lf 9445602264933595545760) (lf 4353927053985891008550) (lf 125356405981236)) (node (lf 97318121808009) (lf 1695939) (lf 1153054011731607728) (lf 131955757547606))))) (node (node (node (node (node (lf 286727) (lf 131956428636256) (lf 286727) (lf 286727)) (lf 828759099802173576) (lf 1053962173398220994) (lf 1007667)) (node (lf 112711552868493) (lf 132503030800529) (lf 5704933395) (lf 3326211)) (node (lf 12282159239) (lf 4228358203) (lf 15034196172) (lf 13087408144)) (node (lf 123705863905425) (lf 565315) (lf 1108016365720846502) (lf 105565330604086))) (node (node (lf 4630683653) (lf 7315267629) (lf 14832738445) (lf 1859763)) (node (lf 14161191059) (lf 1482805) (lf 423386199232135190) (lf 3162411)) (node (lf 119307817394327) (lf 4362575917) (lf 1827035) (lf 109961363914776)) (node (lf 95119098552453) (lf 125907840311429) (lf 7583899689) (lf 117660629778496))) (node (node (lf 4765048839) (lf 11879702695) (lf 62128917192783) (lf 2056315)) (node (lf 46730922074117) (lf 1499191) (lf 123709622509769) (lf 3293509)) (node (lf 6241624097) (lf 106115691372719) (lf 123709890961617) (lf 15033172003)) (node (lf 100617059377319) (lf 127008023044231) (lf 132507057823949) (lf 15302418532))) (node (node (lf 79791760605864921497911300) (lf 35737416572945) (lf 114912724066449) (lf 1153058960070918334)) (node (lf 47832446984211) (lf 9076653869361651826838) (lf 53332555817045) (lf 3342687)) (node (lf 4362346521) (lf 35738289045536) (lf 7315693637) (lf 11275165736)) (node (lf 2751782949) (lf 936859236700815496) (lf 16040714415) (lf 15033172052)))) (node (node (node (node (lf 1204357) (lf 131956697071716) (lf 1204357) (lf 1204357)) (lf 876603) (lf 5436448781) (lf 2056437)) (node (lf 113809185431687) (lf 1466419) (lf 14698569875) (lf 3326217)) (node (lf 1253401) (lf 16845873339) (lf 1576312652513886286) (lf 123154966773776)) (node (lf 319523) (lf 1614019) (lf 843877) (lf 12214501430))) (node (node (lf 13221568645) (lf 11879686309) (lf 6376005711) (lf 974951)) (node (lf 7748434236364146507923) (lf 32988906012692) (lf 119311441748167) (lf 3309867)) (node (lf 119307280490633) (lf 499765) (lf 1827023) (lf 125354526933016)) (node (lf 125905424130181) (lf 1630279) (lf 893035) (lf 12885778496))) (node (node (lf 11208351879) (lf 12819226791) (lf 53331750395921) (lf 2056379)) (node (lf 5704687637) (lf 531458844581576742) (lf 123159866687688) (lf 3342663)) (node (lf 414364153214615564) (lf 1581247) (lf 141302345474209) (lf 16107044899)) (node (lf 127005875314855) (lf 8486466154191170060422) (lf 1080994218402152620) (lf 1597547))) (node (node (lf 110512261111943) (lf 106114751783081) (lf 132506252353737) (lf 17248952545)) (node (lf 10268893331) (lf 101717107974297) (lf 6241869909) (lf 3342697)) (node (lf 6510092321) (lf 141300197744817) (lf 1099008066820260004) (lf 105565196386356)) (node (lf 216195324652584968) (lf 647245) (lf 62129722499121) (lf 1925204)))) (node (node (node (node (lf 1597587) (lf 16107044971) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 14027432133) (lf 2056439)) (node (lf 1771031555610981269512) (lf 3959873587) (lf 50583239802948) (lf 3326231)) (node (lf 17593863946260) (lf 35738222026805) (lf 123710025162959) (lf 15771762704)) (node (lf 29140078370853) (lf 1613893) (lf 843817) (lf 126456051843126))) (node (node (lf 13221798021) (lf 15906218149) (lf 16040730831) (lf 7986798647)) (node (lf 46730922074131) (lf 103916265447589) (lf 118211661586583) (lf 3211583)) (node (lf 7969822190145161576596) (lf 103916332548268) (lf 53332689952801) (lf 11274616867)) (node (lf 810742502202318980) (lf 98531217785703672605851654) (lf 1958123) (lf 13423370312))) (node (node (lf 13356032135) (lf 16040452239) (lf 101553901283135817486237712) (lf 8188166236)) (node (lf 83572884127876) (lf 105015777091751) (lf 6376104027) (lf 3293515)) (node (lf 855771900466610318) (lf 12819292335) (lf 9445746397716005126304) (lf 11274838056)) (node (lf 127005875298439) (lf 44535120453641) (lf 16175194343) (lf 117661166649416))) (node (node (lf 110512261111941) (lf 132504104607919) (lf 8855446076609906966728) (lf 141303352131776)) (node (lf 12282175639) (lf 106115288703145) (lf 6510321741) (lf 3342701)) (node (lf 53330676293649) (lf 141300197695665) (lf 1099008066820014244) (lf 12080283700)) (node (lf 97318121824393) (lf 1679555) (lf 1153054011731837136) (lf 126458199326806)))) (node (node (node (lf 1409359877) (lf 128655344124076) (lf 14832738501) (lf 2056419)) (node (lf 1543675923) (lf 12148170899) (lf 1761367) (lf 3326245)) (node (lf 88520954929301) (lf 499771) (lf 15101321423) (lf 98966247473176)) (node (lf 55528894275589) (lf 97926681079912863791333380) (lf 827433) (lf 12885450816))) (node (node (lf 2617319431) (lf 3288719399) (lf 16040845519) (lf 2023607)) (node (lf 1677893637) (lf 9002857885867424759956) (lf 9076798002144061571222) (lf 3350935)) (node (lf 1269787) (lf 1432179870104240174) (lf 53332488618016) (lf 1597475)) (node (lf 56628540153895) (lf 118210990497927) (lf 7584194661) (lf 14362894422))) (node (node (lf 13745036271621) (lf 62126769446959) (lf 132506252353743) (lf 16846282943)) (node (lf 47830433718291) (lf 7010591510958326464662) (lf 14832853147) (lf 3342673)) (node (lf 999903581619536014) (lf 35738356260897) (lf 106993846205060452603936802) (lf 117659019165736)) (node (lf 1035927981128999046) (lf 119310502125765) (lf 16175194287) (lf 13422649416))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 8855446076609772716176) (lf 3227907)) (node (lf 118209782161559) (lf 864792845495992488) (lf 6241820749) (lf 3219847)) (node (lf 12953329809) (lf 9445602264933595480224) (lf 131407143526599) (lf 126455917625396)) (node (lf 6789194545579406164104) (lf 1794255) (lf 1153054011597390000) (lf 125359358771296))))) (node (node (node (node (node (lf 286739) (lf 126459138850916) (lf 286739) (lf 286739)) (lf 828759099802157192) (lf 1679437) (lf 679987)) (node (lf 94567664820356) (lf 7084346957107568115856) (lf 5839151123) (lf 3350935)) (node (lf 14429642887) (lf 4228341787) (lf 1826911) (lf 109960827043856)) (node (lf 123708011454617) (lf 581699) (lf 1108012517094375590) (lf 12214362166))) (node (node (lf 4630814725) (lf 4094009381) (lf 15906480269) (lf 1728691)) (node (lf 10403111059) (lf 29140480991253) (lf 531476438915366934) (lf 3195179)) (node (lf 101715094462601) (lf 4362575917) (lf 14967038159) (lf 10201235480)) (node (lf 125905692598437) (lf 918844288368394372) (lf 598057) (lf 123158187999296))) (node (node (lf 10134560903) (lf 12819243183) (lf 53331750412305) (lf 1007707)) (node (lf 46732801155093) (lf 34638307680279) (lf 123709622509721) (lf 3342661)) (node (lf 4093812749) (lf 12953575607) (lf 123709890961569) (lf 15301640227)) (node (lf 96218610196615) (lf 8486466157489772093634) (lf 132507057823917) (lf 15435874371))) (node (node (lf 84122371432583) (lf 62126769446953) (lf 132506252353741) (lf 1153058959534047422)) (node (lf 47832446984199) (lf 9076653868811560468630) (lf 6510321755) (lf 3228003)) (node (lf 6509830169) (lf 35738154827808) (lf 6778560549) (lf 15771959336)) (node (lf 3288670247) (lf 972888033719779464) (lf 8855513644349823500462) (lf 15301640276)))) (node (node (node (node (lf 1597573) (lf 15435915366) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 6241755205) (lf 2007267)) (node (lf 13892706439) (lf 3691421747) (lf 981902380672499858) (lf 3326221)) (node (lf 13745439023113) (lf 12819325083) (lf 1576312102422495310) (lf 125353990062096)) (node (lf 417827) (lf 1630403) (lf 925799) (lf 117659958689846))) (node (node (lf 10000375941) (lf 12685025453) (lf 6375989319) (lf 974935)) (node (lf 1220629) (lf 29140413874196) (lf 122610110881991) (lf 3326251)) (node (lf 119307817394313) (lf 106115557187765) (lf 1843297) (lf 126454038577176)) (node (lf 99517413499013) (lf 56630687899719) (lf 876643) (lf 15772155968))) (node (node (lf 13355835527) (lf 11745419407) (lf 62128917192777) (lf 16846119099)) (node (lf 46732801122309) (lf 531458844581576726) (lf 123159866687640) (lf 3162443)) (node (lf 414364153214566412) (lf 12819325111) (lf 9445746397716005191888) (lf 98967321215016)) (node (lf 127004935774343) (lf 8486466157489704943750) (lf 1080994218401956012) (lf 16107044931))) (node (node (lf 84122371432581) (lf 97318524493969) (lf 123709085524113) (lf 17248952513)) (node (lf 100615582834835) (lf 106115288719529) (lf 53332555767885) (lf 3178861)) (node (lf 35736342700049) (lf 106115557105825) (lf 1062975421309026468) (lf 12080144436)) (node (lf 97318121824421) (lf 745549) (lf 141303419363565) (lf 16107044948)))) (node (node (node (node (lf 106662426886276) (lf 16108052592) (lf 106662426886276) (lf 106662426886276)) (lf 1532079) (lf 14832771277) (lf 2023651)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 50583239802900) (lf 3178789)) (node (lf 13745371906056) (lf 4362575931) (lf 15101321431) (lf 131951059927056)) (node (lf 29139809902597) (lf 55531042054213) (lf 925797) (lf 12214689846))) (node (node (lf 7231862348606289805445) (lf 12684992653) (lf 14966972615) (lf 7986667575)) (node (lf 3556941843) (lf 103915996881045) (lf 122609976533143) (lf 3244351)) (node (lf 7969822186296669536392) (lf 1564735) (lf 53332622934096) (lf 12080021539)) (node (lf 1368103) (lf 118211393167559) (lf 1925347) (lf 688195))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 123709085573321) (lf 8188166204)) (node (lf 98966046916740) (lf 105015777091735) (lf 6376087635) (lf 3342667)) (node (lf 999887088542466190) (lf 1564855) (lf 9445746397715736690848) (lf 13087604776)) (node (lf 819750800968704134) (lf 5436416069) (lf 132507192058063) (lf 123158724870216))) (node (node (lf 92919001391241) (lf 106114751766697) (lf 8265082710607389065360) (lf 3162371)) (node (lf 14429659287) (lf 106115288703129) (lf 6510321741) (lf 3285391)) (node (lf 10805780625) (lf 7121298999747529801888) (lf 1892455) (lf 117659824472116)) (node (lf 101716168335497) (lf 1794253) (lf 1153054011731837104) (lf 14362173526)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 15906480325) (lf 2056403)) (node (lf 3025491222364862709779) (lf 12550856883) (lf 52232641470487) (lf 3211559)) (node (lf 119307280507029) (lf 35738221977645) (lf 1843423) (lf 100065759117336)) (node (lf 88255274378863047984037892) (lf 125907840344261) (lf 6778593321) (lf 13087801408))) (node (node (lf 4764803079) (lf 4228259887) (lf 16040714383) (lf 16577781975)) (node (lf 3556974613) (lf 9002839869819446395028) (lf 9076770979996205891734) (lf 3178821)) (node (lf 119859250946194) (lf 1432179320012849198) (lf 141302345490653) (lf 13422362659)) (node (lf 56628540203047) (lf 127007083520135) (lf 7584194605) (lf 15033172035))) (node (node (lf 22541666164741) (lf 35737416605737) (lf 123709085573265) (lf 16040845503)) (node (lf 30238247673863) (lf 9076653869361651925158) (lf 14698569883) (lf 3211615)) (node (lf 999903581216882830) (lf 35738221944865) (lf 15504023779) (lf 123156577386536)) (node (lf 1035927981531652230) (lf 119310502125705) (lf 16040911055) (lf 15772221512))) (node (node (lf 7379454313395251101828) (lf 132504104607917) (lf 1728595) (lf 3252619)) (node (lf 12282159251) (lf 864792845495992472) (lf 761941) (lf 92368640737296)) (node (lf 15100813457) (lf 9445602264933327044768) (lf 131407143297191) (lf 12080472116)) (node (lf 828759099802173604) (lf 1925327) (lf 974931) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20663ca858f0f35 0xb7616e861b05c9 0xae615c86130585 0x129a161c29905c1) (w 0x180c24a42e58902 0xd2c10e481b8caa 0x17fc25243438686 0x149c25c44a58956)) (q (w 0x183c2ba44ab8c76 0x18942c2456f8ade 0x45240ec61b0aeb 0x187c330481f81c6) (w 0x181c25348218c32 0xa3c16748238c02 0x209e2408496904b 0x3dc414c63b0979))) (q (q (w 0x3b407980169057 0x12ec30c84c0905b 0x130628a83b70977 0x77a417c0bf0559) (w 0x4e2418c24d05aa 0xbdc3a9483382f6 0x5e409c483585f2 0x20e637e86d0906f)) (q (w 0x154a41dc34d02a9 0x60428f883d8ce2 0x21061ac821c907f 0x210e3f284cb0fa5) (w 0x21163eb84c90fe1 0x211426384cb0fa9 0x18f41ab82e0908b 0x18fc0e68586908f)))) (q (q (q (w 0x1eac3c288498776 0x212e3d287530f42 0x12fa426c3bb0b0d 0x5e441d484f8776) (w 0x1c6c17a87209077 0x202c10e4851906a 0x12ea429c1a30356 0x215e28b8855877a)) (q (w 0x3a242cc58d0ff9 0x186c15e40e98d22 0x1a4634880ea90b7 0xaba42ec2770439) (w 0x1a0c349485f851e 0x1db417d874e8d07 0x1b8c36a4693906a 0x218610783f10d5a))) (q (q (w 0x218e2da85dd0439 0x5a432c28306f1 0xcdc1704867877a 0x5e41a6837e90d3) (w 0x83c34386ae90d7 0x21b631e82e08d5f 0xd92437c0550405 0x14ac4154871866e)) (q (w 0x1d3c179876a9057 0xbe4176875090e7 0x10541f4487390e6 0x1a1c34a487587ce) (w 0x21de116821c8d2b 0x1cb243cc4810931 0x162243dc7330b2e 0xb7243ec1cd0c82))))) (q (q (q (q (w 0xd3c10e487f838a 0x1de40c3876c9103 0x219e1c788669107 0x22163f281870f45) (w 0x2152443c283040d 0x147c0ae48898a22 0x223628c84ba9117 0x223e30c862705c5)) (q (w 0xb8a051c0a302a9 0x181c24c41558c7a 0x1ab6356820e9123 0x224e0bd851f0aad) (w 0x101244ac1cf0409 0x156421b84db083a 0x68c10348978aae 0xa0c1bf489984ee))) (q (q (w 0x3dc3de882c9137 0x227627c814e905b 0xaca44fc64305c5 0x16f432d48a18332) (w 0x193e32786289147 0x1aa4452c6f90cf9 0x8d42e748a78012 0x81a454c56b0ae2)) (q (w 0x22ae2e78231046a 0xfc400488a50da5 0x22b614782aa914b 0xb32457c6f90da5) (w 0x6ac2b648b1851e 0x1a1634386849167 0x872343c29f0c51 0x33424b48b5853e)))) (q (q (q (w 0x18dc25148b789e6 0x1e4c2de879a9173 0x22e624088b89177 0x101245ec44f0a79) (w 0x17ec2fb84310b92 0x8c42fa48bf871e 0x17d42e888c18bf6 0x2316326821c9187)) (q (w 0x1292463c32306cd 0xe5c24a48c981c6 0x2336220853c9197 0x19f633f867d0011) (w 0x19fe126824506f1 0x233e1578607092d 0x1962468c4890c9d 0x104432a48d38646))) (q (q (w 0x74445a82e091ab 0x2366057849a91af 0x1c0246dc2990575 0x72410e48dd88a2) (w 0x229e453820e91bf 0x31c470c6050559 0x1d3c471c8d30646 0xc8c47048e58ea6)) (q (w 0x1aa410748d391a6 0x125c30186548d53 0x1b4e36983f091c3 0x1962473c32f0439) (w 0x23ae24a88e98c06 0xaba476c2330579 0x114c38348ef818e 0x19dc0044707889e)))))) (q (q (q (q (q (w 0x13cc24b46778cf2 0x23c627985388cf3 0x12a2479c1670a71 0x231247ac63701c6) (w 0x149433548c58b72 0x14e247cc64b11ef 0x180416548fb8a0e 0xb4e19b82cb85a6)) (q (w 0xb42300c28f05a1 0x19aa47ec4a90c0e 0x181432c48ff86ae 0x20a2481c2ad1203) (w 0x3640ae49058a0e 0x24261a8866a920f 0x242e3c281cd0ea5 0x12a2486c0770131))) (q (q (w 0x334156490f8c6e 0x125a489c32d1223 0x16f432a4915815e 0x16fc1958656922f) (w 0xfc441c86de9233 0x193448448398a1e 0x246e12780909213 0x128a48ec07d0275)) (q (w 0xcc4473491f8c06 0x2486119833291cf 0x1542486c2851219 0x5941b349238a32) (w 0x13fc32c49258652 0x17da494c32d124f 0x239a495c5fb0832 0x24b61bf837b04e6)))) (q (q (q (w 0xdec1c0827d0685 0x24c627f8496925f 0xa2a499c5e10439 0xdfc1bd824b045e) (w 0x122428884b8926b 0x40c24584be926f 0x8b415c49398c86 0x145c332493b8702)) (q (w 0x199249ec6430692 0x1bf4360493f8a3e 0x14c02a82e28d83 0x250e281854e9283) (w 0x76a4a2c55f0b09 0x223c1708947849a 0x12409c49498c4e 0xb844a089469297))) (q (q (w 0x250607e84bf05c6 0x34c09d802b057d 0x253613a837e928f 0x155a4a7c5190aad) (w 0x195a4a8c45d0a2a 0xa409a49538b7a 0xc2449049558272 0xdfa490c2bf057a)) (q (w 0x3641704957848a 0x239c13e838092b3 0x256e496834b0686 0xd041a2827f0439) (w 0x161a4aec37b0702 0xb7a4afc1b7075a 0xae24b0c63d0692 0x12e24b1c0290056))))) (q (q (q (q (w 0x15fc33549658a2e 0x24f6338893c92cf 0x1f6a4b4c63d0585 0x75a4b5c5a70b2a) (w 0x25b612682db00a2 0x21da4b7c4ff104d 0x12c2c34877848e 0x25ce31782e492e3)) (q (w 0xaea4bac02d0ae1 0x161a4bbc60f0c4a 0x189415f49798c72 0x92c331497b8c1e) (w 0x25fe23685fa92fb 0x224c0c4270111 0x18e42c246858d0a 0x261631f85869307))) (q (q (w 0x9d447349878abe 0xd144ab82de9313 0x168c2ce880c92af 0xdfc1a288e69317) (w 0xd54440498d8702 0x18ac0d982be9103 0x264632082c2931f 0xafa4c9c3bf07d1)) (q (w 0x145c41448ed91da 0xc361868628932b 0x25a24cbc24505b9 0x231433149698692) (w 0x266e23683e89333 0x24c24cec24b1189 0x85c19a499f819a 0x157c2c149a18422)))) (q (q (q (w 0xd144cb837e9347 0x26961a382dc932f 0x23124d3c3bf1335 0x26a633486650bba) (w 0x1b0a4d5c3370cc9 0x22be1ce83f1115e 0x26b62d385a30fc1 0x26be14c80f5108d)) (q (w 0x175448488411351 0x26244ae48418c72 0x9fc1c04989931a 0x18742b9498d8662) (w 0x8741a886649363 0x185433449b3918a 0x13448d46678cce 0xf3e1c783ce8cd3))) (q (q (w 0xf1a2f3c5b50bcd 0xe3c1e543c7871e 0x15861c985608797 0x123a1e4c38f0791) (w 0xe341d5448f8722 0xe9e1c683a68757 0x13021d4c38d0751 0xe3c1e644c1898a)) (q (w 0x173e2d985ce879b 0x17422e6c5b30b99 0xba44b445d18b66 0x25a617689ae9237) (w 0x70a2e1c5ad0b85 0xe141ce41c3831a 0xed61c383b4873b 0x67a2aec5af0ab9))))))) (q (q (q (q (q (q (w 0x62c0d0419f8316 0x215e26288568343 0x226244ac06d1129 0xe3444b489985ea) (w 0x235e32088d6912f 0x22aa45fc215117d 0x18644a448ab8b66 0x1a0634080089293)) (q (w 0x83a004c67b0011 0x1a9c107467b8d4a 0x83e355820e8d4b 0xfc2353c6cf07e1) (w 0x1b541f846ab8da2 0xfc636b83f08d9f 0x1572368c6e70ab9 0x1bec359455d8dd2))) (q (q (w 0x19ee37d867a8d67 0x22353c6fb0d4d 0x1bf435240098dfa 0x1aae37e86aa8d4b) (w 0x1a62345c6f90d15 0x1be435046998df2 0x1b0e37c86c28d43 0x1baa364c6f90d91)) (q (w 0x1be436846d58df2 0x1b2e37b86ca8da3 0x1b12107c6f7041d 0x1b8c36d46c58dc6) (w 0x1b6e37186e08daf 0x1b3a340c6e30d01 0x1af434e46cf8dc6 0x1a3635e868c8d3b)))) (q (q (q (w 0x5a347c6bd0d1d 0xe4400b43fb87f6 0xe361c680168723 0x5a35ec73d002d) (w 0xe0c00b46e18f9a 0xe3e1c780168707 0x5a1c9c393002d 0x100400b43f587ea)) (q (w 0x1b8e3ab80168803 0x5a373c7c5002d 0x1ee400b46e98f6a 0x1bde3cf80168dd7) (w 0x5a37cc7d1002d 0x1e2400b46fb8f7a 0x1cf63e480168dfb 0x5a391c723002d))) (q (q (w 0x1dc400b47578f82 0x5e38280168ee3 0x101200ac0150809 0x4c202400f801e) (w 0x10160c8855c8027 0xb722aec1910da1 0x190c4a046d191ae 0x1e2603589a68e0b)) (q (w 0x1e7e2d3859d0fb1 0x1ed61498291114d 0x1ee623683a307d5 0x7343dec6410b0d) (w 0xa6c2e383328f83 0x25ec15c82bf0ada 0x17d23e2c1ab0c56 0xab23e4c5c508ce))))) (q (q (q (q (w 0xa7415f47cd851e 0x220443647d18356 0x1e0c2cb877a91af 0x1e4c2cb879a9283) (w 0x165c2d087d8934f 0x16342cb8812935f 0x146c22e854e936b 0x1dcc2cd877a936f)) (q (w 0x26ee0e685849373 0x26f631e855f0baa 0x26fe333822f1339 0xd341bf837b0cca) (w 0xaaa4e0c63b0a56 0x5cc45e49c38332 0xc601882ba938b 0x229624284831149))) (q (q (w 0x46a4e3c0c10935 0x112c29e49c98182 0x224644882ac9397 0x9ce13e82730439) (w 0xfc213ec0db0cf9 0xdf24e6c4450896 0x99c1b349cf869a 0x2746208849a84cf)) (q (w 0x36c4e9c297059d 0x275e1a382e093ab 0x190c14c82e90212 0x1396272849493b3) (w 0xb3a4edc2e911b5 0x13bc4e549dd8c0e 0x272e192836689df 0x1bda4efc0b10d01)))) (q (q (q (w 0x27860078013002a 0xb824f1c1bb05a1 0x13cc29e49e585d2 0x9f606f827c93cf) (w 0x195a42ac10710a9 0x4524f4c5ad0b62 0x83c35c49eb8182 0x19524f6c305067a)) (q (w 0x191c41c49ef8b62 0xa5430449f18cb2 0x27d629484ba93e7 0xc744fbc6490cb1) (w 0x27e631d866a863b 0x27ee1c483850929 0x1b624e7c66f139d 0x20543e784550d4e))) (q (q (w 0xde419889a88d4f 0x1b6633782e90692 0x27f611f823d0595 0x196a4f7c5ad13dd) (w 0xc644fb42238446 0x27fe194865893ef 0x17e02f80c50235 0x17ea4c2c3bb1309)) (q (w 0x17543334a018baa 0x281623885f89407 0x1754503c3bb0b05 0x282e23883e49413) (w 0xe324f2c29913c9 0x2bc1604a0d806a 0x28462488608941f 0x3c00a80130dcd)))))) (q (q (q (q (q (w 0x88e11282229427 0x20a426183bb09a5 0x175433a4a158c3e 0x279250bc6650cd6) (w 0x17542c44a198c86 0xca41b34a1b8c76 0x27863d789e0943b 0x1b7250fc6450cd5)) (q (w 0x103404184550d1e 0x103600a838e8107 0x1a3e204840b1035 0x102c36786f30b85) (w 0x19ac4b684c28dbb 0x288428388f09443 0x17542c1861d0c46 0x1f9c31f81e11436))) (q (q (w 0x165440383bb1316 0x28860b3859d0f3e 0x1612511c6470cb1 0x7442c24a258baa) (w 0x16743f94a278bb2 0x26a2510ca211453 0x18f41a486d904fe 0x4c37d46d98cde)) (q (w 0x28ae3fc8015001e 0x160a19fc6b9067d 0xeec2ea84c30c46 0x28be30e866a945b) (w 0x286c516858312da 0x28c61dd863f0baa 0x26a2519c4830929 0x266251ac66f0686)))) (q (q (q (w 0x19bc13f82750686 0x28de2ea892a9333 0x28e633785d51332 0x14e251dc5650ca9) (w 0x17642c44a3d885a 0x198430e8582947f 0x290e1ac89a89483 0x211a272c48309c9)) (q (w 0x10e43354a458212 0x256e0be895a948f 0x14e2524c44d0a79 0x9d410e4a4b89f2) (w 0x11443844a4d84fe 0x294631082be949f 0x161a529c3ad0985 0x1c2252ac4c30c46))) (q (q (w 0x10324adc7ed12b6 0x1be2206c3b7077a 0x295e40b80150026 0x195252cc3a107d5) (w 0xeac1f34a5b8c8e 0x9440eb4a5d90ea 0x158252fc5870b06 0xb41f045618b6e)) (q (w 0x12d44a44a6187d2 0xc601882bc896b 0xe424a4c2530bcd 0x176c4614a638916) (w 0x1d84175879294cb 0x1d6c175878c94cf 0xca44f84a6989e2 0x29ae278875a93e3))))) (q (q (q (q (w 0xe5c24a84831071 0x110c224875b14db 0x1d6453585390a7a 0xbac51087650eaa) (w 0x1124536878c94df 0x1e1c29e85390886 0x13c43c647878f2e 0x29bc3c5878714db)) (q (w 0x20e23c3ca2114ce 0x3044984a6f885a 0x1d8c47d8a3094e3 0x7cc2fc4a738b1a) (w 0x29d61dd85d51436 0xeac11c80330581 0xf942fc841f0ba2 0x4541898a0e8ba3))) (q (q (w 0x19ac06c833706c6 0x283e2ea863b145a 0x7dc31288cd0ba1 0x286c2c181f103e6) (w 0x16343ca83bb0baa 0x18ec33a8a7305d6 0x1e1c5108a670a5e 0xd923c3ca2114d2)) (q (w 0x63c1684a6793fa 0x27bc4f84a69831a 0x9ec138821c94e7 0x19542dd85f91212) (w 0x29de28387df0c8e 0x29dc41c868f0fa5 0x14f429c8441085a 0x1ecc2c687db0baa)))) (q (q (q (w 0x18ec33a859b0fba 0x1e1c16283030a5e 0x110c4f847b3821a 0x1ea429e85390892) (w 0x1ecc40487c30fb2 0x1894507444989f2 0x286c2c181f10c3a 0x1ece31d83bb0baa)) (q (w 0x170c1ce86c50de5 0x28ca507c02513e3 0x1a3c41c86471476 0x27bc40387c70fd2) (w 0x125c1158a0e9477 0x28cc32a8659141f 0x1a3c41c864709ae 0x28ec2c687c30fce))) (q (q (w 0x20e23e1c9ef07a2 0x196432d86470b82 0x27bc40387c70652 0x141c3d987c29477) (w 0x1f0e2f4853d0a72 0xe662e083991035 0x7c40fb86250ba1 0x29d450d85830be6)) (q (w 0x7c631d83bb0baa 0x11040f8858d0f55 0x11243e187a90a7a 0xb14181852f0cea) (w 0x14f20f8c10d0f0e 0x77c10041f7947a 0xcec0df82cc8ba3 0x7dc0f841bf8c6a)))))))) (q (q (q (q (q (q (q (w 0x1ecc2c687e883e3 0x13c43d187e70a56 0xb14181844903e2 0x14bc33a810d0f0e) (w 0x170453741f182ce 0x196432d853d0c8e 0x1d8419484f90a72 0xc0e51087650eaa)) (q (w 0x17e21ecc3d90235 0x9841b344498baa 0x1e1e0e282de8be7 0x196a3d9c59b0fa5) (w 0x1ecc3f347c38b76 0xe644fd8a728f67 0x28f629e8539085a 0x14f406083d911d5))) (q (q (w 0x1ecc51e87d90652 0x73450d43d989f2 0x163451d47b38776 0x1d401983e49437) (w 0x19ac49080a101aa 0x160c312861d145a 0x23ec31d85d50776 0x286a490c441021a)) (q (w 0x14f44908539085a 0x286e29084b89243 0x8411180930105 0x23ac1b3811b113a) (w 0x14e41e885e9085a 0x1f9c06084f90652 0xf6427c89210a7a 0x14bc33a81f10606)))) (q (q (q (w 0xec01088a48107 0x45408d849b1262 0x1e8c06081f70732 0x1cec3ce87ad09f2) (w 0x20e0b380830f52 0x2822049c5d50b05 0xc8c32b41f18c76 0xc0e21c83ca83ef)) (q (w 0xf6628283f70a01 0x14060b884510a75 0x155a282c16d11e1 0x179c331489d88ae) (w 0x282603586e29243 0x28ee03980d30275 0x19c41a183311275 0x28f628384a29277))) (q (q (w 0x266631c85d51331 0x17f24b8c04912e1 0x3f425e4a6f8b8a 0x1d842cb876894e7) (w 0x9442bf81da94eb 0x1ac1c8457f80aa 0x29e603786e294ef 0x5dc53dc0f30271)) (q (w 0x92c1454a7d80ce 0x26341a1837a94ff 0x1d642c987629503 0x4d4023813a9507) (w 0x2a1e4bd8570950b 0x2a2633b86bf0739 0x76a545c0af104d 0x15b2546c24f0c82))))) (q (q (q (q (w 0x572547c5c70362 0x16843b44a91895e 0x113e22785369527 0x271a54ac55f0ad9) (w 0x9cc1bb49c7872e 0x4fc0af427382fa 0x2a6623685fc952f 0x14e24e3c4ff138d)) (q (w 0xd9a54dc4e70a12 0x155a54ec3270446 0x2a862628a9f88da 0x135e26a84d7092d) (w 0x2a8e0c6818f0599 0xe24552c4ff0929 0x59c4e44aa7870a 0x2aa60b381149393))) (q (q (w 0x4524fdc4f113f5 0x13cc24d4aab817e 0x17743334aad8182 0x199c12a815c955f) (w 0xe141c484989563 0x13142a74ab3819a 0x2a9c3db4ab588da 0x2ade1dc8582954f)) (q (w 0xae255cc6390bbe 0x198255dc2f90356 0x281a55ec6390baa 0x7bc2c24abf8c7e) (w 0x176c28d86669583 0x2b1619082ac9587 0x18ac3e84ac7819a 0xeec2af8a5e9593)))) (q (q (q (w 0xa0c4354acb8c7e 0xbec0bc8134959b 0x2b4603e8136959f 0xae2427c63f109d) (w 0x199a569c1ab05ea 0x14b43334ad58a3e 0x19143044ad78bb6 0x2b6e0bf855695b3)) (q (w 0x2b7625c80530979 0x199256fc051097d 0x17ea4a4c6611292 0xd0c1bb4ae1850a) (w 0x157c0e7897895c7 0x187c56e4ae5877e 0x5941b146158c2a 0x4cc17b80d695cf))) (q (q (w 0xe7c1f14ae98272 0x145c5504aeb88c2 0x2bbe057887895db 0x34414e848b0159) (w 0x222400940ad81e2 0x145c2a748898982 0x1ee603987b895e3 0x3ec1de8aeb1111)) (q (w 0x8ec2e7488980d6 0x2bce2af857095d7 0x2bd621984350ccd 0x162257bc07307c5) (w 0x2b6a57cc63f0776 0x8e42e74adb8a3e 0x2bf62448adc95f7 0x213a57fc3230555)))))) (q (q (q (q (q (w 0x11642fd4b018916 0x2c16283853a9607 0x17ea583c16d06c5 0x13c424a4b098bb6) (w 0x122429084bc9617 0x2c3e24484bc961b 0xfaa588c2a105c5 0x7341014b1388da)) (q (w 0x2c5e0358138962b 0xcdc1b04b1981f2 0x2c7631e88fe9637 0x265258fc1cd05c5) (w 0xa341564b218916 0xa6431582be9647 0x6ac06882be964b 0x1f409c4b278c56))) (q (q (w 0x18f41ab82e69653 0xbac0d58b249657 0x2cbe1918362965b 0xf84530841f0755) (w 0xfcc22e8a648757 0x208c1684a658cda 0x3c00a86ea9663 0x1baa599c7ed0026)) (q (w 0x298a59ac0d101a6 0x18fc25d84bd078a 0xce404e88a694c7 0x229e16681bf05a2) (w 0x2cde0d5829b0575 0xb7a42ec26d10b9 0x12042544b398c82 0x2cf631c85829677)))) (q (q (q (w 0x1622343c6410d0d 0x2cfe2ea85898c72 0x1f0201ac0350369 0x6044e74b418abe) (w 0x19c40c089c0939f 0x2ec06786849687 0x2d1e27888ea968b 0x3c00980150e45)) (q (w 0xc3c09f47318e62 0x164c2d08812861f 0x18dc41182ce9693 0x3c52b482381c6) (w 0x1ed41564a57902e 0x18ec2448a1a8f6b 0x55e18781569437 0x4c409a80790999))) (q (q (w 0x172e2e58572861f 0x1a6407389e3033d 0x2d2e35686a90d02 0x179a114c2290cb5) (w 0xaaa12ac255087e 0x255a114c32b0452 0x11425449578c42 0x1af25a6c0e705a2)) (q (w 0x1f4435e4b4f853a 0x1af25a8c06900e2 0x263a5a9c2bd0142 0x3e407786bd01a6) (w 0xd143c34b558532 0x2d5e07e84be8f0f 0x34c5acc1cb0d79 0x2d545968b2705c6))))) (q (q (q (q (w 0xca44754b2d8532 0xc60188b5296ab 0x2d4e07c80ef0d79 0x2c545adc58d0e91) (w 0x1d1c5a981a900e2 0x2c56175863d165a 0x2c5417181cd16b5 0x18f459687470532)) (q (w 0x34c35e4b1585d6 0xca41b14b2d81a2 0x246c39d4b5382ca 0x2c5438c833716a6) (w 0x80a5adc2eb0586 0x22025aec1a90052 0x1af402382030346 0xbac3a582db16ba))) (q (q (w 0x59408a42db8142 0x2d7e2c7874c96bb 0x81c5ae873b0506 0x1af43a481a90052) (w 0xb6c16f8051039a 0xa645ad80d90142 0x2bc58a871905d6 0x2d6e0b8853a85b7)) (q (w 0x25ba16dc63d05b5 0x1c643a08b618182 0x4243a14b63962a 0x2d4c38c4b6596c6) (w 0x2d941618337162a 0x2d8c3a1864305d6 0xb7c0538b58962b 0x8741a083110586)))) (q (q (q (w 0x182c30681a90346 0x1d2c47382bd0572 0x1cec16d82eb0532 0x7144b040a7962a) (w 0xbac58a873b014e 0x11b42fc40a78532 0x25160e8894485b7 0x2c5631781f10e85)) (q (w 0x1d1c5acc55f03e1 0x1cfc2ca87490b3a 0x2d8e2d1874d0b4e 0x191430484810e81) (w 0x1d3458a8191031e 0x16743a3855f0b46 0x16543a485a70e7e 0x23fa5b2c0a70e6a))) (q (q (w 0x18a423f84a30a0e 0x17542c183ad16ca 0x1d242af8b150c82 0x1d342d3873f0b2a) (w 0x18ac5b187430b46 0x29c39a859d0e8e 0x231431440a78532 0x1d24565874691ff)) (q (w 0x169c2ca859d0e7e 0x189c15f4acb8e6a 0x2d8e06c8832962b 0x1a40bd8b2d0269) (w 0x1af25b1c0d916c6 0x2d960078013002a 0x15f6314857d0985 0x1c64534c0e314d1))))))) (q (q (q (q (q (q (w 0x281e2af8a0696cf 0x20725b4c1a303fd 0x107c1d34b6b8496 0x19ac30f84c296db) (w 0x148c2948b6496df 0x120430445238e96 0x14f25b2c191031e 0x209a5b8c45109f2)) (q (w 0x2bc3a0882789e2 0x2dd6278874096e7 0x141c24f8ad90cd5 0x1ce43188191031e) (w 0x2d943a0449f814e 0x2b6605387390c62 0x1d225bacb750a71 0x127c2e985d50af6))) (q (q (w 0xb440c88b750942 0x2a8c19b818f031a 0x127e05387390c62 0x19d433285071495) (w 0xcdc297835b093e 0x29c39c86311546 0x127e0b68ad90c8a 0x127c31c85950e91)) (q (w 0x292e2c687468943 0x186c30582bf0356 0xbe424f86390e92 0x29a438c84a10e6a) (w 0x2dcc05387390c62 0x2bc4b78740893f 0x1c403486bc8943 0x199256cc2f90262)))) (q (q (q (w 0x165433687490c72 0x2d9432285a30e9a 0x18c428f8aa3066e 0x127c3a280a70e72) (w 0x1cfc27f88ca96cb 0xa7459384cb0e8e 0x1cd417c8ad916c6 0xb4406c817b16ca)) (q (w 0x18c40c7818d0902 0x127c3a280a70e72 0x18c45b387410942 0x15ea24fc0a70e72) (w 0x232e2e9861f14a6 0x6440c68667127e 0x2d7a529c52b0c76 0x1ce43188a530cda))) (q (q (w 0x168439f4a53814e 0x2b625b1c4c515b3 0x2d8c25d4ad98776 0x280a56cc52b15b2) (w 0x1d2456c874d0cda 0x127c3a1852b14a6 0x15b42e388c494a7 0x187430681ab0392)) (q (w 0x130c1e285851596 0x183430e861f0106 0xd6c2ea866b0cce 0x127c3a1852b0c76) (w 0x2a8c19b8a530e8a 0x63431882d101b2 0x2b660538739031e 0x2b6433a8a150cc9))))) (q (q (q (q (w 0x1d0c295863b06b6 0x2a8c19b8a53093e 0x18c416880d90e32 0x29c39c818f031a) (w 0x199c4658664942b 0x232e31d8191031a 0x1d1c30886231165 0x16542c684c30e6a)) (q (w 0x174c2f7857b075a 0x1ce43188191031a 0xf742b8457b814e 0x164c39a873f0356) (w 0x20c25e84c30b2a 0x19ac306861d0c3e 0xd6c5af88cb0af6 0x127c3a1852b0c76))) (q (q (w 0x2a8c19b8a530e8a 0x63431882d101b2 0x20e0538739031e 0x1c640418a150e91) (w 0x127c28b87428107 0x12ec43a85228af7 0x9c40ef80fb077a 0x6ac03e8203040e)) (q (w 0x1d343a384c905f2 0x163c2c6873f0e6a 0x1d0c05385930b2a 0x148e3a48083093e) (w 0x14e429e842d0a1d 0x182432c848306ba 0x1b942788a170c8a 0x3ac29586950e82)))) (q (q (q (w 0x1d141688aa3066e 0x1c002818f031a 0x1ce41ad86310322 0x18fc041810d014e) (w 0x1624f87430a46 0xf144aa82f91595 0x5ec07b84bb14c6 0x1d0c2638523014e)) (q (w 0x142bd8083093e 0x80c0e488e6800b 0x18ac55d81ab16a2 0xbdc3a5859b0e8e) (w 0xeec39f80050e76 0xf1456583c5165a 0x2cb45a84007814e 0x6ac10381cf0107))) (q (q (w 0x1d1c14189870c56 0x1cd42d0859b0e9a 0x1439d82f70b4e 0x23c43a24191800e) (w 0x28ec3a08161030e 0x3ec07885070d7a 0x1cfc264884f0972 0xbdc31f80070322)) (q (w 0x4a003c0050e76 0x1ac25d8875087a 0x239c15e8b2d01f6 0x1d2c2c1858704a2) (w 0x1439d82f70c7e 0x122431186270c22 0x6461dd84c9000e 0x7fc15f81cf1659)))))) (q (q (q (q (q (w 0x1d3439a82830356 0x166c3a385a10b4e 0x184431381910e7e 0x1439d82f7000e) (w 0x239c59b821c800f 0x7fc2b681c90b8e 0x18ac2af82f50356 0x1d343a387350506)) (q (w 0x1d2c2d0859b0b4e 0x2d3a0c8c0050e76 0x72447382bb12c6 0x1d2c0ff8207039e) (w 0xd76002873b05ea 0x130a21ec1c9147d 0x59c478449f81b2 0x1d0428387450a47))) (q (q (w 0xc442784c3098a 0x160c30786250c46 0x225421e88e70baa 0x1c6431f874b0506) (w 0x1cec17a83bb000e 0x1e0c8873f000a 0x173a018c5970e8d 0x15c41ae839f04ee)) (q (w 0x18ac2af81ab0ada 0x1cec003874d0062 0x1e0c8873f000a 0x1c39a85a30e99) (w 0x10f60c8873f03e2 0x10f42af859d0e8d 0x29a2003c0070e6a 0x10f605387390c62)))) (q (q (q (w 0x157c3a3859d0e69 0xd0c337837e8af7 0x68c17a874b02f2 0x1439d828306ba) (w 0x10f438c857b0c1e 0x4c21aec0070e86 0x1c640bc807d165a 0x225416880d901c6)) (q (w 0x1ce4318818f031a 0xbd40038743014e 0x10f6002873b0506 0x10f42bdc1910e7d) (w 0x174e31c8a5e887b 0x4d409883df00d6 0x1c640bc82f70942 0x63416880d901c6))) (q (q (w 0x29c39c8631031e 0x1c3a180050e76 0x10f40c8873f06ba 0x1f40358a5e8323) (w 0x128409a813107be 0x1c6431c817905ee 0x63416880d901c6 0x29c39c8631031e)) (q (w 0x1c3a180050e76 0x6443a680310abe 0x5e457140078af6 0x18ac1978b368063) (w 0x1a4041418d85ea 0x1439d82f50c56 0x1af40b080a28107 0x16405780290236))))) (q (q (q (q (w 0x25ec4ba86bc8147 0x81c024862b0fa2 0x1d2c0c6885d03fe 0x6ac002873b05ea) (w 0x1af405080a28323 0x93412781910052 0x12404181df0e32 0x63442e820703fe)) (q (w 0x29c3a582f50356 0x1600380050e76 0x1d2400285950e69 0xd0c4a64005800e) (w 0xa6540898d11ce 0x1c3a480051495 0x1e1a4889a800b 0x20e2c284390791))) (q (q (w 0x81a051c5db1605 0x10642b540a7834a 0xd7614f82de8323 0x62c0c780cd055d) (w 0x163a080050e6e 0x13320c5c4cb1239 0x63e09a813100fa 0x4ca1efc6b30679)) (q (w 0x10cc2ac443980fa 0x12863208944887b 0x4ea2bdc3ad07cd 0x212234ac2fb00e2) (w 0x3c458046b38abe 0x61423985568d7b 0x1c660a085388dcb 0x157239ac0cd10bd)))) (q (q (q (w 0xe2c202455d8716 0x10162138aea8717 0x1e22213c4c90d79 0x19b44db46bd8996) (w 0x1ce626587b88e6f 0x2c9a39dc62b166d 0x18ec516473f85f2 0xe6627d83988e83)) (q (w 0x29923a1c4c91111 0xba44c4474587fe 0x1d2631c8a388e8f 0x2cea014c66f0051) (w 0x18dc5a6474b8c5e 0x1e2613189ca8e9b 0x15f23dcc6371661 0x18e450b457d8c7e))) (q (q (w 0x11f41f9847a8fa3 0x11f614e873e88f7 0x1a3a39fc3f90e91 0xcc52e468f89f6) (w 0x1674403474987ce 0x2f44ef48498b2a 0x25ac541484f800a 0x226e0028a889113)) (q (w 0x12a2379c6d70de5 0xebc459c48701ba 0x38c08b43af8c66 0x232e4058a128c67) (w 0x247628b84c70dc9 0x2516008800b01ad 0x1aac4a6c6df0a19 0x18ec24484c28d57))))))))) (q (q (q (q (q (q (q (q (w 0xfc4275849492eb 0x261e00286851136 0x2626072829705a1 0x263627d88d50929) (w 0x26de07880d10269 0x7f23dcc0e30f71 0x166c3f049cb84a2 0x16224d7c9af101a)) (q (w 0x18c43c749df8bc2 0x17843354a138c5e 0x285e0778756942b 0x28b607980ed0ead) (w 0x162c499c5b51265 0x11443f0458b8c72 0x10f42a9445188a6 0x18ec28b84c2887b))) (q (q (w 0x24fe1a6893e9473 0x3aa2f9c16f0be5 0x3ae16782cd0082 0x28fe023804b0975) (w 0x24de31f83bb126d 0x19da366c6cd0769 0x140044677800a 0x229600288a48013)) (q (w 0x19f2342c0050d09 0x14340467d800a 0x1ab600286ac8d03 0x1aa2357c0050d5d) (w 0x1433d46a9800a 0x1a9600286a48cf7 0x2182107c005041d 0x144f64861800a)))) (q (q (q (w 0x9f6002827c93db 0x1ed2453c005114d 0x145a247b5800a 0x160028b4a9497) (w 0x294e34086a30385 0x29963c9858d0f29 0xb8a534c6810d59 0x19dc3444a81903a)) (q (w 0x1a0434d467780ca 0x4c3ab4689833e 0x2a0e4018015001e 0xaba544c68507e1) (w 0x17044304aa38332 0x196432d86490c8e 0x3ec51f81329577 0x3f417882e09597))) (q (q (w 0x12ea30cc6270c32 0x1a2256cca630796 0x1a2615582ad0046 0x3a2571c2f71475) (w 0x83c19f40e98012 0xcfe17588da841f 0x18fc0e783c50b0d 0x142c28486d295d7)) (q (w 0x235c0e288b49603 0x33448148b585ba 0x263a593c4ff1607 0x19aa596c0d305da) (w 0xcc09d4b319102 0x2c7a59bc3a7005a 0x38c1674b1f8c82 0x1d9a59dc28f0c6e))))) (q (q (q (q (w 0x16745a2c8170506 0x11b42fa4b4b8b2e 0x2d125a6c5b30b6a 0x15ba5a7c5a70b42) (w 0x16142c181ef07ba 0x2d462db85b30b6a 0x15ac0f783dd0b11 0x16d45a8860b0ada)) (q (w 0x26ea5a8c5b70b66 0x16d456049bb8c82 0x1542c14ac18b6e 0x2d7e2db85b50b0a) (w 0x1b2636986c90769 0xb325b1c0fd05c5 0x2d96316828f037a 0x2d9e09c80a10275))) (q (q (w 0x2d162c785951689 0xb7a5b9c16b13cd 0x246c14c810503b6 0x2dde31c866296eb) (w 0x2dda366c6850d99 0x20441a685b50b72 0x1d2c3f64b79968a 0x16d42db898296f7)) (q (w 0x232a4c1cb451022 0xffc2018b7d9696 0x2bbc15e4b7f87f2 0x15ac3f681b5072a) (w 0x75c0058b7f0ada 0x854305861b0c82 0xdd41b885b30432 0x1f7c55f87f916f2)))) (q (q (q (w 0x20442da85b7169e 0x15b2577c983168a 0xa3430988ef0326 0x3644f282e10f02) (w 0x1fe42d987ed0e96 0x16d42c183ad157e 0x2d7c0eb8b7d0b6e 0xdd410c898315de)) (q (w 0x2d3c3ef834d16f2 0x100c3988b451022 0x23d21bac3f907fe 0x2dea477c2d10c0e) (w 0x7341d6879901c6 0x2afc3fc85850b06 0xdd431c85b50b6e 0x2d144088b4f0fbe))) (q (q (w 0xfe41ff84030e62 0x15ac3058ac086eb 0x2b062db85b30ade 0x4ec0c384f11505) (w 0xe5424c8495015e 0xbec03e8b511582 0x2d1440883750fda 0xfe61fc83ff0806)) (q (w 0x8542b680350ad5 0x256201ac5b70b66 0xeb40eb874b05e2 0x184c2c2858316be) (w 0x202c3f680350c16 0x1f7c55f87f91696 0xd3410c8283169e 0x2d144088375054a)))))) (q (q (q (q (q (w 0x1fe201ac5b50b6e 0x1fb455f83f90902 0x168c3ef880b0ece 0x2d144088b4f1696) (w 0x1fb21fcc5b50b6e 0xfe440b49598902 0x4f40ac4035806a 0xfe607284a6827b)) (q (w 0x204432080f513c9 0x1e041ba834d168a 0x241c25449e5806a 0x1fb445c84810a0e) (w 0xeb40eb82810cd2 0x8642c2858316be 0xffc2db863102f2 0x20444f287990b6a))) (q (q (w 0x19a61ba834d168a 0x44029804f152d 0xeec33487f8920f 0x2d1440889830b02) (w 0x24454881388b03 0x3dc0eb828103ea 0x260c2c083c913b2 0x5e41a683ff0432)) (q (w 0x1e02048c37505ee 0x241a01ac091006a 0x27943cc88b90a0e 0xeb41a684030436) (w 0x204401a83c50ff2 0x2cf201ac7ed168a 0x2044048c5b70b6a 0x252a01ac035168a)))) (q (q (q (w 0x3f409c41f580a2 0x100e33685f486eb 0xa242d985b508e6 0xd410c8215050e) (w 0x18bc4ac84a2842b 0xa260b68a1c850f 0x1ebc12b82151006 0x10b45444215806a)) (q (w 0x13b427e86d28b03 0x202c429856c89db 0x16dc2d9821b0432 0x16dc2da89ba8433) (w 0x13f619483608437 0x16e431c866b066e 0xd43d782570b6a 0x38c4ee88f48cd3))) (q (q (w 0xcdc31c866a90a7 0x12f2483c5b50b72 0x141c143488f911e 0xf143fc8669075a) (w 0xf242958668850f 0x1fb2143c3ff050e 0x1fe41d685071172 0x86c3cc86690776)) (q (w 0x24610a8091050e 0xa1e01a83290f5d 0x2044305858d0431 0x14cc55d43ff8122) (w 0x18241d884d90a1a 0x19f424384a9094e 0x18b43e582d10382 0x1a9436f86a90ab6))))) (q (q (q (q (w 0xb2445344d98b56 0x66c0ce84d901ce 0xd9c15582ad0672 0x95c3e585ab06c2) (w 0x204414781bf0c5a 0xc8c01a87af0122 0x1252048c0350f5e 0x64c57f42c989c6)) (q (w 0xa3c048880b0ada 0x1fe43cc83ff0f02 0x16cc305863b0c7a 0x24601a87af0b6e) (w 0x1ebc12b816d06cd 0x19ac28f8803006a 0x2c6c04885b50b72 0xd601a87af04ae))) (q (q (w 0x862048c29905bd 0xd210cc80b0c56 0x3dc0984035850e 0xffe3368b4c850f) (w 0xb9a26cc0090d21 0x852286c33701b2 0x5cc1b24035806a 0x14ce34c86a8842b)) (q (w 0x156e32384eb0ca9 0x12ea2d5c33715a9 0x15456f45b981ee 0x1a460c982aa8cd3) (w 0xf2a34cc4f111c5 0x8643b3404f809e 0x1f2e1748b748dbf 0x28ca405c2910555)))) (q (q (q (w 0x19ec37748a789d6 0x248e26289229297 0x19f24acc46f0aa1 0x19524c1c6a90376) (w 0xde24ddc64709aa 0xc6c32b49dd869a 0xbac16149e58c92 0x2a4607189728587)) (q (w 0x16d42c78abf1021 0xe5443c4a978b6e 0x2afe0b98b2e9577 0x192479c4f911e5) (w 0x1a2e369868b02c6 0x38c01f803d11dd 0x112c27b853c9583 0x70c352869e89ef))) (q (q (w 0x2b7e240898c95ab 0x1b7a577c17b0265 0x200a58dc5a70b36 0x168c36f43ff87fe) (w 0x1f7c1ff88170b2e 0xb6c3ef43ff9636 0x168c2d382db902e 0x200c01a85b30b6a)) (q (w 0x163c2c982da8dbf 0x200c01a85b30b6a 0x147c48388b085b7 0x18c41ff87811006) (w 0x1b7c3b3821b0f32 0x16dc31c8585036e 0x86e2da82db1022 0x11c429d81750e29))))))) (q (q (q (q (q (q (w 0x2b1216dc21b0882 0x5b429e43ff815e 0x16cc2da8a048b6f 0x13d452446df806a) (w 0x200e073867c8f33 0xd8445881e30555 0xb41d341e3851e 0x29262648ad0940b)) (q (w 0x2ca2568c4f10cb1 0x181c45b4b298992 0xa3c4894ac7958e 0x2d162648438965f) (w 0xd9416d8507120d 0x1b7c38a817504ca 0x205c40887df0bf2 0x1d9c2d185950b4e))) (q (q (w 0x86c01a85b30b6a 0x17e42cb881682eb 0x14f43c084410432 0x16d40b684f3158e) (w 0x5d410d80350b66 0x205c33785f682eb 0x16cc2da85a305b7 0x165c16d45f7806a)) (q (w 0xd42d985b50432 0x5d43d785f70ece 0x120445b87808433 0x8663fc82190436) (w 0x16cc2da8a9705b5 0xcb45814035806a 0xd43ef8b1b0f02 0x5d43d7821909e6)))) (q (q (q (w 0x24c201ac7ed0436 0xca44934175815e 0x39c34242198c8a 0x13412781da8437) (w 0x19b4333424f82ba 0x13ac51142db86ae 0x1a9435a833c8b67 0xe6c560868a8b6b)) (q (w 0x18cc26b840f072e 0x10bc24b8499103e 0x38c172848111ea 0x192432b439b8c5e) (w 0x195e004894c8bef 0x226a345c4090a79 0x22ba36fc02107a6 0x45c217802107a6))) (q (q (w 0x103c17284d70952 0xf4e24084970932 0xaca26bc42f0cad 0x18f417346538ca6) (w 0xc7c0cd82b28caf 0x1d9e4b487908e2b 0x1cc23c0c46d07c1 0xbb40aa47af8a26)) (q (w 0x17de18c85f682ab 0x1e6a3efc2f11349 0xbc44eb47ed92d2 0x20460ea85868ff3) (w 0xb841a083450439 0xa640aa4817806a 0x16c42d7860882ab 0x65418f82b28b5f))))) (q (q (q (q (w 0x22de2658780903f 0x241e2ea855f1679 0x1fe2074caa701d1 0x12044cf47f98c7a) (w 0x220601a8880924f 0x3a2405c31b1015 0x10e2518043013a 0x125c24c840f1135)) (q (w 0x33c0cb885e81d3 0x19c431c893e929b 0x275e3028654934b 0xbdc15c4a23859a) (w 0x2a7e2658a9e952f 0x2dda04fc0e5013d 0x157c5124ac78baa 0xd243324b038c72))) (q (q (w 0x15743784b1b8c7a 0x2a322aec6090b86 0x1d9c3954609809a 0x1d9e58188148de3) (w 0x1e0a4e9c0e513a5 0x2a363bd877d1606 0x1d9e4048767101d 0xbdc0c3893b06f5)) (q (w 0x50c1b14b4b806a 0x157c2b541498292 0xd0e01a8342969b 0x225a10ec0350439) (w 0xd43684897806a 0x22a601a88a88da3 0x230a473c03511cd 0xd442048c3806a)))) (q (q (q (w 0x1d1e01a87469083 0x257243bc03510ed 0xd44d9495d806a 0x24b601a892c9367) (w 0x3a46bc03511ad 0xd4497400f806a 0x4e01a8012925f 0x28d200ac0350029)) (q (w 0xd449d4a35806a 0x293601a8a4c9277 0x2662014c0350051 0xd42064999806a) (w 0x1d0e01a8742881b 0x2172139c03504e5 0xd4018485d806a 0x2cc601a8b308063))) (q (q (w 0x22d246fc03511bd 0x5ac29e4035806a 0x2d3e21786aa916b 0x2d2c1bf824b11cd) (w 0x2d4633882f7030e 0x1d1a4f9c64913e5 0x1bc43bc4b5f8ce6 0x2dd600787708de3)) (q (w 0xb74170860902b9 0x182614c80f5068e 0x196a5bcc33b0d59 0x5437e4b7b89fe) (w 0x4c39e4b7d801e 0x2ce25bfc00f002a 0xcbc42e4b8186ae 0xd34338837f06f6)))))) (q (q (q (q (q (w 0x19c433788049707 0x2e1e147874c970b 0x292a5c4cacd0f05 0xcc41a14b8b970e) (w 0x2e3e1bf8381171b 0x9dc473834306f5 0x2c4a5c7cb8f04da 0x3043994b9180fa)) (q (w 0x304066871c9727 0x540098b74972b 0x69c2e3856c96eb 0x69c2e3856e972f) (w 0xd61ab80349733 0x2e6e31e88811351 0x199c30b85f10ad9 0x231439d83090cca))) (q (q (w 0x81c0e3827b043a 0x34c37b80690406 0x11f40d5862b0f8a 0x3c00a86e28def) (w 0x23c0ab815c8e77 0x182c42d408f81e6 0xa6c431866a82af 0x31c38f47c58c42)) (q (w 0x12045c5485b8ed6 0x1814348856e90c7 0x196a348c6590b76 0x18141554b8b8646) (w 0x2e7e060871e973b 0xd8221cc4cb0871 0x2e8615586890442 0x228a5d1cb9d0cb1)))) (q (q (q (w 0x1f44cd48a38652 0x132c5c84ba58996 0x199c12a815c9723 0x26cc10e863906a2) (w 0x2ac61ac8ab0974f 0x2ea639980c70f05 0x364095857b0951 0x18e41ac8a148257)) (q (w 0xd641a8821c8af7 0x2e9a50ac66706b3 0x120447a4ab19562 0x18ac0d58af2974f) (w 0x2eb606c874a9757 0x2ebe27d84d50d55 0x2ec6138827b0439 0x38c1e94bb38402))) (q (q (w 0x67a1cdc62f0736 0x132c4ac43d38d2e 0x18ac0d5833e92b3 0x2ed61468b2a867f) (w 0x2ede292852d13c1 0x2a1a490c52d1241 0x2d8438e4a878356 0x2eee1ca8b909773)) (q (w 0xaaa5dec02701d1 0x1cea5dfc31f0336 0x4c5be473b8026 0x2f061a0821c96fb) (w 0xd9258fc299163d 0x70a5e1c33b04ba 0x26244e98bc58482 0x1f063e0873c978f))))) (q (q (q (q (w 0x6ac0c6885d040d 0x1a407981309793 0x2f061a28bc09797 0x2f360e3806903f9) (w 0x2f3e05a80c50d09 0x21fa3e0c3930f81 0x20c2c3435386a6 0x2f4620280368107)) (q (w 0x3043954bd38ade 0xa643c388e697ab 0x2f5e1e783e48f0f 0x2e922ecc5d90b09) (w 0x1d22437c07d10de 0x1143664749877e 0x15b40198b6c808b 0x186c15f8b6d8ae2))) (q (q (w 0x68c10e4bd98c2e 0x2f6e15e82b90536 0x2a1e5438ac90719 0x26ca5eec0ed0ee1) (w 0x9c44bf4a439486 0xe7c2b74bdf8bba 0xd445d84be18b8a 0x2b4c4bb8b6c86a3)) (q (w 0x87446f85d892ef 0x6b41d1856e95a7 0x6b41d18bd117c7 0x182c30b857097a3) (w 0xb44217804497cb 0x11624084a905ca 0x80c5f3c24503bd 0x6dc1684be9840e)))) (q (q (q (w 0x2fb612089ec97d7 0x17f24a5c94b0b85 0x171c2fe4bef88c6 0xecc1d88a8897e3) (w 0x3a401384988763 0x24cc40e40e9855e 0x872157cb39053e 0x67a137c27904de)) (q (w 0xecc48742798a66 0x243e19c8b788a67 0x22464488bbd0565 0x81a499c01f0565) (w 0x39c2994a8980f6 0x2de603e88988a67 0x2ef61d181b30ae1 0x1ff25f9c0510b0d))) (q (q (w 0x29d25fac75f0b3a 0x26b43ac4a759316 0x2fe614f8b3897ef 0x1ff25fdc85d0409) (w 0x16125fec8050b2e 0x16743964bff8bc2 0x300e2ce874e9803 0x168c3994c058ef6)) (q (w 0x168c3a74c078e36 0x3bc3684c098f06 0x168c40946d19782 0x6b45794c0b8ec6) (w 0x237c5fd4af38746 0x265a606c2fb00fa 0x24424cbc17901ea 0x4c3744911851e)))))))) (q (q (q (q (q (q (q (w 0x2772607c015001e 0x163c40349dd85de 0x6ac4bb4c11901a 0x237c5ff497785ea) (w 0x1d225ffc639043a 0x1904540474980da 0x2ade2eb8ab69503 0x1282223c4470a75)) (q (w 0x654155453b8bc2 0x2ac26f848e9827 0x2ae14f86870622 0x25d2188c4c5126d) (w 0x18fc50344df8a42 0x25d614c8b2c926f 0x2472503c2eb163d 0x19c449f491d8cda))) (q (q (w 0x262631b8988927f 0x25624e9c63713a5 0x18ac5de4959830a 0x289e3208a26963f) (w 0x226a452c3891149 0x18f4598489b870a 0x295631f8a54965b 0x1b32447c643111d)) (q (w 0xe1c36f46cd870e 0x27e14b809e8dbf 0x2f223c3c2f50f0d 0xbd45c14b3185ea) (w 0x2e3e17a8b8e9707 0x2f42003c66f000d 0x19b45ef4bbd80ea 0xe161c288ae9793)))) (q (q (q (w 0x1b22429c63710a5 0x19c45a546c9870e 0x1f1630d87c4915f 0x1822047c011011d) (w 0x182c5ec460985e2 0x2a1e3158a869697 0x25da1d8c3870761 0x18dc56049778c56)) (q (w 0x2e2617d8b889583 0x4aa001c003178d 0xbe437b4127824e 0x1631b80048257) (w 0x11237bc8a5130d 0xe1c26b4045954e 0x1b7e01f86de89af 0x1a04fc487013d))) (q (q (w 0xbc4368400785de 0x261e1968b268da3 0x1822047c3fd011d 0x18dc001460982f2) (w 0x11631b80448007 0x176c05183510ccd 0x118422b800e86a3 0x2f1e1268b02964f)) (q (w 0x1c92099c06f0265 0x30438d4bd18182 0x2f7e060872e97b3 0x1d8a60ac79f0eb1) (w 0x305e42487610b1a 0x1da2600cc010e35 0x201260cc58f0b2a 0x166c3b04c1b8b46))))) (q (q (q (q (w 0x2fda60ac79f182a 0xe9a549c9ad1526 0x20521edc3db082a 0x1e6a5fbc7650b46) (w 0x226a60ec7510b46 0x22fc5ff4c1f8812 0x16343be4bb19762 0x21643ff4c218ef6)) (q (w 0x1cb42c6872e90b3 0x166c2c687da9847 0x1f642c98806984b 0x26d460847d9984a) (w 0x189414f8bfe900f 0x30462c7877c936b 0x3cc5ee4c258f06 0x309e2898a5697bb))) (q (q (w 0x30a63f0858f0fb5 0x1c54159819d0f69 0x30ae123821c8e2b 0x5945ae850d06c5) (w 0x1ab2286c3211646 0xab218bc317064a 0x16bc35242918522 0x70c529869f090e)) (q (w 0x7c5608227060a 0xb4431987cd0482 0x18dc147885f1676 0xd9a00fc0e3154e) (w 0x89e18f82b30442 0xa3c0cc81950009 0x121c1fc4005954e 0x105421a801287f3)))) (q (q (q (w 0x16be07389e2890f 0x270a4f1c2fb1795 0x6f416849c3851e 0xbd40d182ba9583) (w 0x2cee2898abc9647 0x1f3256bc34d15ad 0x38c4774bcb817e 0x2d265a48c28985b)) (q (w 0x1292614c4570a9d 0x38c08c4c2f8a0e 0x30ce46088809863 0x30d61c383890945) (w 0x243a4cbc2f1132d 0x30de1b3836304c6 0x30e60a281430565 0x86e61a83f90435))) (q (q (w 0x1cea1fcc7ed0f05 0x14e222dc46508b6 0x50c3e6446589d2 0x2f0c18b4145828a) (w 0xd9a274c6cf186e 0x39440147ed84ae 0x30d618b8c369007 0x1be2274c4f709d1)) (q (w 0x1ea227bc06d00ea 0x10542b54c3b8b36 0x163c3994c3d8832 0x16343d44c3f8e5e) (w 0x2fc2864c418f56 0x1df42c987728a1b 0x1cbc2c987249887 0x1ec42c787aa988b)))))) (q (q (q (q (q (w 0x24ce499811a988f 0x2fe65fd834117f1 0x31263d885970f51 0x3a625c1810ea5) (w 0x30d222cc45908c6 0x30d60b28b5d109e 0x242613c51b184d 0x2460e682eb0c82)) (q (w 0x67435283150555 0x2efc0e18a530d3e 0x22c44e982cf01ce 0x1ecc3fb419d851e) (w 0x1e5c40788150fba 0x22fc10e41c38eca 0x192c3268a270b06 0x17544cc8b770c3a))) (q (q (w 0x202218ac3490cde 0x16842cb87dd0d66 0x1faa34fc81517ee 0x1a9640089ef09e2) (w 0x24dc3b285a70fb9 0x1a7e34f85d5137a 0x16223d9c1f70efd 0x202232fca550cbe)) (q (w 0x1e5c3fb880f0d3e 0x16742cd81c28d3f 0x26520e1c69f0b2e 0x189c522469f8212) (w 0x1f7234fc7970d3e 0x1a9434f84c50b26 0x1d9234fc7f70386 0x1f7617786a58b2a)))) (q (q (q (w 0x16b43d982eb0d49 0x1e5c3ee87ad0b62 0x268a0e1c1c30d3e 0x184425c469f8bae) (w 0x1ece530838c8d4b 0x7da3eec1b91305 0x8c13c49838b76 0x268e20885c2932b)) (q (w 0x16142c1805503ad 0x21fe177887e944f 0x2242529c63b127d 0x2c6a149c6070526) (w 0x1843e948918a26 0x14546144a558e12 0x131428a889c9637 0xe3420687809853))) (q (q (w 0x4c00a800f14ae 0x28a43ae4c4d898a 0x2d5e3218b569453 0x313e1c7839112c9) (w 0x2592352c60b0d49 0x2cf24b2c4c50c7e 0x2f2a2efc5df0782 0x7408a4bcb865a)) (q (w 0xecc6164c518232 0x1aa20e0c6370382 0x2c0a616ca9d13ee 0x304a629c90700aa) (w 0x844524c138656 0x46c24d84970076 0xf453448a5822a 0xb2c6288119052a))))) (q (q (q (q (w 0x18c44ea8a67059e 0xe3c1c884b893ab 0x315627886ea94d3 0x64c30289830add) (w 0x260e19182b3055a 0x13241f086690f65 0x19a61dd863f084e 0x155a3d9c32306c1)) (q (w 0x11a42a84c57898e 0x10ec21f8b6e98b3 0x125a21fc15d0c76 0x14a421f4b6f890a) (w 0x14a61e584c2887f 0x125a62dc4310795 0x145c62b4c5d91d2 0x139c52d4c578ce2))) (q (q (w 0x296e27888e089cf 0x316c62fc181129d 0x105c2a94c618972 0x108420a809a98c7) (w 0x30462e4421874e 0x25961dd896498cb 0x3182633c4ff18b9 0x318633885170c76)) (q (w 0x1c8a491c46f1245 0x145c53484c702ca 0x14ac2614c698c76 0x18ec1c8838f18d7) (w 0x2a0c0b98731105a 0xfd41fd840118d2 0xc9c4874c69893a 0x27ac3914327986e)))) (q (q (q (w 0x29a406c86eb098e 0xe441c785171472 0x1baa4f5c63b18d2 0xe3c261850711e2) (w 0x2a0c31d8c690722 0x10041fa83fb13d6 0x26ec4e64c6d8212 0x315429c853d0bda)) (q (w 0x98c1b183190d5e 0xe0c3708bc306ca 0x2a0c63686fd18d2 0x10041fa83fb13d6) (w 0xe7451989cc84c7 0x314448b853d09de 0x191435786c50dd6 0x27143328789064e))) (q (q (w 0xe0c3708c550cea 0xd6c4f58a8318d2 0x17a420083f507f6 0x36419c833b066e) (w 0x14ac26180f70e46 0x98c31d8391071e 0x98c63686fc84c7 0x2d4062868084c7)) (q (w 0x165c45488ca8633 0x18ac46543278bd2 0x1baa193c597064e 0x130c06c81150182) (w 0x18ec1c8838f0a56 0x20b4398438382ce 0x10041fd849d0706 0xe3c29584c307ea))))))) (q (q (q (q (q (q (w 0x22a21c1c63b0722 0xe0c541893f0c1a 0x27841c683930bd2 0xfd420083fb04c6) (w 0x165c37342638c76 0x66c5ce426384c6 0x1bf20cdc9190656 0xe3c2c787c1165e)) (q (w 0xe0e37585a30dc6 0x10041c68393064d 0xe0c3b883f507f6 0x14740bd808e864f) (w 0x13be2888adc8707 0x2cf228ec1871079 0x1874325864d1762 0x17b63368abd0baa))) (q (q (w 0xc24108834b0665 0xf840c888a88d8b 0x34406986fa8323 0x3bc07c86fa8dc3) (w 0x1a403886fa8f83 0x260598008907b 0x2f6a158c9010561 0x1a7a48bc2bd16d6)) (q (w 0xa7c10e469f8782 0x2fcc52f4817902e 0x8ac11283669233 0x26ee2af87bc844b) (w 0x2bfa4e2c31b0fb9 0x10b422a49e1851e 0x2dc24f5c53d0a72 0x5a41b34add82d6)))) (q (q (q (w 0x2c3a59ec329165f 0xeec3c04b6b8a22 0xfac23088aa8f03 0x267a455c3a317c6) (w 0x19b45004b718c0e 0x13c4347853c9763 0x17262e48bee97b7 0x3a5f7c0f1097d)) (q (w 0x2dd2206c40d076e 0x136e26d8433082e 0x38c3dc895f0949 0x24d649a86628f73) (w 0x257e07d80f10ee1 0x29a24e4c0631391 0x40653181070202 0x29a622e846716e9))) (q (q (w 0x2fce08581030ee1 0x1f72634c4f10ee9 0x190418a4295852a 0x31b62ca877d062b) (w 0x2dd41a5864b0cc5 0x2ae451b85d503ae 0x2a3431c899918a6 0x1dcc3be855f18da)) (q (w 0x167460285a70b2a 0x315a51bc1e10bd2 0x220e1ad87791106 0x29ba546c5950ef9) (w 0x18fc34f4a6f88c6 0x31b62e28b4c8d3f 0x31be50d8afd0795 0x31c6621846d1849))))) (q (q (q (q (w 0x1dcc639c5a10f05 0x31de237847318eb 0x29ca63cc16d0ed9 0x31ee2648a738c86) (w 0x31f64838c530791 0x1e0c63fc2691679 0xf6463b870108da 0x1d3c2f687829903)) (q (w 0x320e3b985a70b42 0xf6463884db1902 0xc245cc83349903 0x1a4c1c08b3706fe) (w 0xcd63b6874f0506 0x38c3b5834702b1 0x58c030811301b2 0x137419a871d172a))) (q (q (w 0x169c2d0878314d2 0x105c26d87731372 0x1c042a585450a92 0x1dd43bb83d918ee) (w 0x62a030cc810eda 0x1a4c4558b6701ae 0x25042d18bb900fa 0x18423687831812)) (q (w 0x15143ba87771902 0x2dd2030c3d90a96 0x320c089c4570622 0x136c1ec8c7100c2) (w 0x1f741684061882e 0x2af219ac607090a 0x251456543818cde 0x137662d8a1a89b7)))) (q (q (q (w 0x10d421888210955 0x12ae01283848863 0xf8a2a4c495092e 0x1cc53b43e380d6) (w 0x208607e87f88a97 0x154a4a2c47115c1 0x28d2030c55700c2 0x40c1714a358c76)) (q (w 0x152253bc6430542 0x25222a4c4810a12 0x19bc5014ae18c96 0x106c21285509407) (w 0x12bc259866a884b 0xbec0bc818e895f 0x260618008831f 0x30aa259c0f7106d))) (q (q (w 0x289241bc309045e 0x291a512c60f0c16 0x2042523c3c9086e 0x193a59bc641077e) (w 0x2204055464f891a 0x128412982e69773 0x2ee2129c64103a2 0x157c32082e70612)) (q (w 0x187c109862b0532 0xaf25dcc0a90916 0xb5614c830905aa 0xe9c2e78ab70029) (w 0xad42b8856d083e 0x157c32080ab1322 0x187c109800d0c56 0x3624680a90916)))))) (q (q (q (q (q (w 0x29400682d51771 0x157c14c88ff0c56 0x84c10b862b0c82 0x2a619487a2801b) (w 0x18a455c864b0029 0x8e416080a516da 0x6c42b8856d083e 0x157c32081d1043a)) (q (w 0x2ae006862b0532 0x294173865d0c51 0x161431582990142 0x296320855f0156) (w 0x6c42b682390581 0x14ec10e40ab8c56 0x157c00680a50156 0x123c186400d8532))) (q (q (w 0x171c1fe82c1043a 0x2c7c2b683c916da 0x296315800b0366 0x2db41d280ab0b9d) (w 0x2c7c05285710ada 0x12840ea838f0366 0x157c32085850b06 0x296006862b0532)) (q (w 0x6cc5068b37074d 0xfdc2e788a90ada 0x19044628629091e 0x3431582990abe) (w 0xe320eac0a50baa 0x15c40198b6d166e 0xa642af81b10156 0x754019c00d0c56)))) (q (q (q (w 0xe3c58f83c88157 0x178c12987bd00a6 0xa642af80ab03a2 0x2a3a052c0a5001a) (w 0xc9c37c40ab8c56 0x19041e2881083ab 0x3c2eb85ce842f 0xe3450683a50ada)) (q (w 0x1be2129c62b0abe 0x15c40d982630baa 0xcc10e88d104a6 0x19042c3858303a2) (w 0x85c006862b0532 0x173a129c55f014a 0x234410e81d10bb2 0x15c42b683a5001e))) (q (q (w 0x1904019838f0366 0x85c006862b0532 0x29412983c10abe 0xce0608728801b) (w 0x29631581b10b95 0x2f0447381b113b5 0x23b446b42178c56 0x2f6463342538532)) (q (w 0xad61948c5c84c7 0x13fc63242d589fe 0x1f8c48987768613 0xc9e5ca8930861b) (w 0xa7c43b43c98fde 0x12361328b3c87ef 0x123e1c7838d07cd 0x196c11f840b10c1))))) (q (q (q (q (w 0x2a744fb836706c6 0xfc01e88fc8943 0xc1c04f403d8c6e 0x5cc08886b7067a) (w 0xf545e2853d0d42 0x26244e98241075e 0x5e417b8376813f 0x18743268bfe8223)) (q (w 0x2af412388c4875f 0xf2c25f42479762 0x14ee245877087ab 0x2b5a2e5cc191815) (w 0x3f43e045d78cde 0x19761a2887e8bc7 0x278a350c3311645 0x61c62b46f982f2))) (q (q (w 0x1f0632588908f7b 0x13ba408c4c51635 0x5fc49144ef8912 0x21fe2458bee90ef) (w 0x10c23c0c4c50f01 0xd1410b44318a4e 0x16be31b85ae842f 0x44a080c63f0201)) (q (w 0x18dc10d411388c2 0x224619d8a668437 0x30b2455c0751155 0x31841e648d193de) (w 0x67631b819c879b 0x13a219ac3890669 0x27bc250438982da 0x2b94579848e8943)))) (q (q (q (w 0x19cc4bf872489d3 0x9443978c3f0b26 0x217419888e711be 0x21745b448df831a) (w 0x73404883411782 0xd062368bb08123 0x23b63c585930f29 0x35c455899f1281)) (q (w 0x1f417d8b670276 0x35e0c384cb0902 0x35e06b89271811 0x22ae2af80110ba5) (w 0x7540688bad0269 0x172c26583ad077e 0x172c00688aa91fb 0x7d44bc48ab94ea))) (q (q (w 0x157c47e88ab03aa 0x7d62658a750b96 0x2d9c403874903a9 0x7d403e818b1662) (w 0x61c06b82f715c6 0x35606a80d78996 0x245c0ab860f0b0d 0x22545fd832f01aa)) (q (w 0x2cc440383bf039e 0x35617a81d500da 0x2a1c0faca7110f5 0x4417a80d70902) (w 0x12040fa458781aa 0x724319881883eb 0x1640ff865d11be 0x1a8415d885d043a)))))))))) (q (q (q (q (q (w 0x18ac0d5818d1662 0x161c05780a103ea 0xbd406b80d5053a 0x1d459881f48143) (w 0x1d2a050c0d70142 0x125c20781170dbe 0xe1206ac8790902 0x3544b98001085e)) (q (w 0x2e544b740018e96 0x7a050c0a101ae 0xa3c168885f03ca 0x7e071862f018e) (w 0x10bc37b80390ba5 0x1d2c5488adf075a 0x31407185cb0abe 0x158c5538605016a))) (q (q (w 0x301c60e8bf714ea 0x11405083d101ae 0x307407180c5016a 0x28406b8c071832) (w 0x13ac000403987a2 0xe424c8497081e 0x158c60e80e30902 0xf445fb80d7180e)) (q (w 0x302201cc0a114ea 0x172c01c800d130e 0x1d4a01cc0a114ea 0x260a050c7b10b46) (w 0x7d606380d79576 0x64424cc3951549 0x646240874b075a 0x125432d84111135)))) (q (q (q (w 0x161e19480cb09fe 0x12040c880e501ce 0x132c050856307a2 0x18ac01c8b61180e) (w 0x30240068c1d0abe 0x120449885cb14ea 0x124c3488b8a8143 0x282072c323072a)) (q (w 0x49a050c481133e 0x12540c58439072a 0x12044b784ff015e 0x49e0bd80a10c5e) (w 0x242c3c28bb501d1 0x7c06c80e101ba 0x13ac3d687210002 0x21e424b80d7081e))) (q (q (w 0x158c55981e10902 0x49c1e88b950aee 0x7e01c82a50142 0x7c62381f5187d) (w 0x200fc039024e 0x103c2b3829301c2 0x27a415982ad10f2 0xc8c06388e30b66)) (q (w 0x2acc00f8c4910f6 0x601c812707a2 0x3640718a07134d 0x11bc389401f900e) (w 0xfc0b783e50d92 0x13ac08b811500b2 0x21e424b8395081e 0x15dc62483d10902))))) (q (q (q (q (w 0x25cc21783ad100e 0x44a0801f0e96 0xe4050812710f6 0x20242cb881481bb) (w 0x125427586aa81d3 0x1ec23783e5072a 0x14bc2cb83990e2e 0xe545d78494822f)) (q (w 0x1c3c03d846f07ca 0x4640b780e9022e 0x31405a86cd007e 0xeb421780dd070e) (w 0x15dc00f874b12e6 0x312443d88071282 0x49c1e884810a5e 0x7e00080390142))) (q (q (w 0x30fc38e84991755 0x405081270902 0x1eba000cb61003e 0x17b200fc5ed1572) (w 0xee400a80398a26 0x2e9439c86bd091e 0x2f8400f84cb00fa 0x2c0a00fc0010abe)) (q (w 0x7c01fcbb103de 0xfa00fc00108da 0x2df201fc00108da 0xe41d685071192) (w 0x26f448385ed1572 0xfc5f0801f0abe 0x9fc5f8401f8002 0x19cc0c38a9e8073)))) (q (q (q (w 0x125c4f784aa807f 0xe7c63640a1892a 0x156c5078a3281bb 0x12041f784eb0b66) (w 0x45e1c7890681d3 0x62e00a8013001e 0x6462af80011572 0x17e42c28245144d)) (q (w 0x37430585d50527 0x423681910b8a 0x100a00fc01f0abe 0x2adc0c585c50baa) (w 0x4236801f0c82 0x192c59d401f8abe 0x400f81918cda 0xe6c1d98bce803f))) (q (q (w 0xe1e3d687ab07e2 0xb441ccc6051319 0x1eac2ca8579070e 0x38c3a5842f0902) (w 0x3521c3c62f1522 0xecc4c484d7018a 0x38c3a58a910af2 0x4ac4cf876c81ab)) (q (w 0x1c843d585950ea6 0x8740c6871c8257 0xa0c2fe85c7133e 0x1cbc2ca871b1792) (w 0x144c336846d007e 0x2e42998586807f 0xf441d9c4811262 0x807)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1080987619116638293),(1,10847144930335655264275),(2,17614035657403322253988199937570127876),(3,1085473625350676640),(4,14499438108649850052614),(6,127008962437301),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(15,8523427210077028409429),(20,1085473625417883808),(24,7121289990348714901657),(25,963853888913055765),(26,828762948294221974),(28,9445818459157528322221),(30,391843405627465735),(31,40047658894273978706061418272079364120),(33,2393557092255444847371305164644356),(34,2069021206831636285093404989341700),(39,1035941177416278159),(47,382828510462550021),(48,77379554490087313092378676),(65,74357461319992925010313350),(71,999912927468396679),(72,8523265057949247512745),(73,1108018014988288198),(79,132044846252026046580221354033771591049222),(80,247615816471723975772100722760),(81,1153054009651175600),(82,8449626711987857039533),(83,6789194547778630516869),(84,12885590077),(85,1085493419445756077),(86,968373436022988947),(106,255045874780458936311745011737),(107,8449000645660162564116),(110,9003096602489420095689),(114,8448991629664814800917),(116,4132521082507294842952),(117,688330328327469298499432153106),(128,1040453574210543748),(136,7121298999747328475289),(137,69823768085966836477624372),(139,8892371100945806835844),(147,8855450575807930097749),(149,42540184495353425251160967780623712280),(153,65287897906426778783719557),(158,999903581619535899),(162,51130982113313),(164,51131653275669),(170,824258248752439446),(171,1112492474403037332),(186,9999917138),(197,8892371100950639263948),(198,1031430430090764457),(199,67707741974170428555575444),(200,132506655138011),(205,62129185398829),(206,144296673280162957671179105701973771796520),(207,10773348923201055662084),(208,10773348927599370608644),(223,463906499438460975),(224,463918594066161671),(225,7181353014),(234,131951194325124),(241,35665710034617308832768041),(248,1085494518957662409),(250,8449000645660162564121),(251,67077457584181),(263,3910993502292410744876),(266,436884902143983641),(267,1031430430359216309),(268,16845021249),(269,15089860038491833032708),(270,12483674284),(273,6174416941),(274,59927746158624),(275,292763115857379348),(276,50581092057133),(291,633898146418155676185849749676),(295,69521425837986203972141206),(297,9002839870919159234708),(298,131957436235919),(305,756688305986699304),(307,508942496047636512),(311,102266461036689),(313,7121298999747664085137),(316,262473513614020486333089488900),(318,14647012062339038109700),(323,7932928701997742456968),(324,6510092336),(328,32989308690452),(329,4990069521537040648312524694274216),(330,2150098842696874520912291057254404),(343,8523251547150365327526),(344,414364154623983636),(346,50583239663636),(348,846777897163456660),(353,9076653868811761819798),(356,121501739794500),(357,34088551759894),(361,105007051751446),(362,5704785940),(365,1085498367181308087),(366,855785096552431766),(370,531476438915391510),(385,1076486768202145926),(388,5704744985),(390,117659824472114),(391,554661821920322225003855773841),(392,1040455223679312073),(394,132506654875831),(395,1819512527936528430),(396,14942245541958624911366),(398,753723),(403,98966247743570),(410,19608263083720390231737777557818490884),(415,1031427681043259561),(416,1085494518890438832),(417,12953575596),(424,9445818455309170581673),(425,828762948495548566),(428,1564844),(430,9076653871010986516646),(442,65289927187904618030112904),(448,1126032413497737409),(449,123708950913159),(450,262473514794756239832910438404),(451,4665429605019010841173667457982489),(452,279806488991789446951831347255),(453,224307217989731),(454,108311694327940),(455,109411205955716),(456,116008275722372),(457,124804368744580),(460,46734747738163),(461,262469585601320996808448745492),(462,11953940561512800755716),(467,112163609419908),(468,125357748953220),(469,8744783630414584029382),(471,138004212842665),(472,262474421489161483201370275844),(473,31133529595751344816791607),(474,12027736546106405347334),(483,1035945575865450695),(484,1080962876816883794),(485,1035941177416278150),(486,569520428118567555073467490438),(487,1035945575865442438),(489,14315123785353289572356),(490,4990042280206309504228332823298182),(492,1835229),(493,114912321380484),(495,1751935443647545390),(497,65289669010057028514816135),(504,15053020595190753755202),(506,112709740839044),(507,860288146155643045),(508,1080948030725079092),(509,113809252466820),(511,81917978779698),(512,120406322233476),(513,60752322915322097394262071),(514,16108069005),(518,981902929958609095),(528,60453559790618005377974404),(530,8302034751047588905101),(531,1040449724912705683),(536,1153040266292764879),(542,9445746396616225054880),(543,968387732090126486),(547,436900846203306001),(548,1085497268072218800),(551,508960090515800137),(552,1080973868241920017),(556,1085487370991116421),(557,8043721778971679006760),(562,53332622925856),(573,1080987069898621072),(574,1031423831812808851),(579,1076480171736342663),(582,4362412049),(583,7969898743641104498820),(591,9076798001593970114583),(592,227808171048175156737998290976),(594,51682885550102),(599,9224444012877531635902),(601,7969961819877632319624),(602,569517405619501529370367164550),(605,999917878962077846),(608,1013428127551529110),(620,25994340200031293565616132),(621,67103352950424648392319111),(622,69521315274641193368617094),(623,120410953269398),(626,53332421550148),(627,7248552027),(628,604184563086929992776359755912),(630,14610298739071461736514),(631,9076811514592278274183),(635,8855342471824217809008),(638,4362584112),(640,436900845800595473),(642,53332622876737),(646,9076622334260735811609),(654,8302034753247350628505),(657,53332622876697),(660,4990042282019698233650276585357446),(669,7933050310181522538548),(676,17614299425299583487190228511790563400),(677,950370032562618505),(685,7248502869),(686,20273120537384713750988959751904575532),(688,15436906723),(695,129757741613220),(698,1108016365720461478),(701,137454457438383),(702,5071206587893929989214439466221718),(703,131404995559591),(704,2150170653798360943369593620054020),(708,130857387475110),(709,8523413684433733386406),(725,140753462108223),(727,391843407506776071),(730,3910998008641085620268),(731,53332488618049),(732,999917878962077849),(737,13429734148748914294828),(740,9445818445962918887597),(741,16108011688),(742,131957302001836),(743,131957301805228),(744,569507430690105025281710424198),(747,16174932161),(748,9076883578784056729766),(751,127008761372879),(753,824242854582845526),(755,1080995317645164718),(758,1085494518890610857),(761,292766964148019217),(763,7248289851),(768,531454996156563478),(772,8191223664072585445529),(778,1130525566757953671),(780,7933050317332106633369),(807,74357940935341589365407891),(809,490943490231140372),(811,855784546461073558),(814,869295345141883030),(815,8523364144838167806102),(819,140753462083774),(820,69823399128566814393819289),(827,178283314408939000453610389508),(828,53332018872340),(829,1751958533056086060),(830,1787965337157812228),(831,9445602263833815408807),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,75566866777478066511241399),(836,2028404386586195586886435954900998),(837,436899746557763616),(838,3350793),(839,5704917069),(841,833250047998459944),(842,65289115463598735545761925),(844,436895897461628953),(846,3350821),(847,1085494519158989007),(850,1103503968993730758),(851,594245072100710509292062048272),(852,1783483730447679532),(854,1819512527466643500),(855,1842030525603495980),(857,8523427204579471057065),(864,3219781),(865,3252549),(866,12819341487),(869,3285319),(871,14942340130748496445506),(872,8523265057398753271955),(873,14610298737421724516418),(874,3252585),(875,3318097),(876,1085489568940482741),(877,3318111),(878,2271899778577775274352937112453164),(880,7896021699202881994838),(881,756685010740740136),(882,77380144799411771630887057),(883,1026900988382969956),(884,900800198816596040),(885,80273342496852),(888,1008859096713429016),(889,2990417),(892,869287647083921543),(893,963850593599782998),(894,819735405523927094),(898,4665489063924366747346849066451097),(899,900799097895395409),(906,2150185501824687082370019671310342),(908,436900847075958805),(913,684627416702812184),(920,981897982155882520),(922,46732935602212),(923,1085491220020134095),(925,981897982156013608),(926,1035908187637710950),(927,132506654974145),(928,8892371097102147199126),(929,8449622213886123122823),(930,132506453811407),(931,9445818439364641202336),(932,69823878770930478168055943),(933,47834460635158),(934,391858251249369095),(939,1008886589873487968),(947,747659117976141924),(952,810728206269186100),(960,8892371098751414640836),(963,9076667382909313130665),(964,62126769414176),(972,53331481591825),(975,15302459433),(985,35738289086512),(986,2150098844208105591415719610859524),(988,74357461319926946728435737),(990,1013428127618572441),(992,1153045214363394231),(993,15905554492),(994,8892330547111032938668),(996,9445818464106740195533),(997,609136019684333933426464112808),(998,32989040254996),(1000,9224412491528900444350),(1004,15436906696),(1006,2150098843603716459575852614696964),(1007,869295344537772182),(1014,97311141625888),(1020,869295345343078550),(1025,14647106643980540108804),(1027,16108011748),(1029,3959857188),(1032,9445746396616157946057),(1035,74356059178275094559817878),(1036,131956831862838),(1037,59379802611780),(1038,130857387319462),(1039,292763115857453076),(1040,968380035039117465),(1041,423386197889835033),(1042,531458844581601302),(1043,53332153114644),(1044,999917878962176150),(1045,118761685926041),(1046,84122774044758),(1047,32988906012697),(1048,1035932930072174726),(1049,8302007711854148894856),(1050,833265447134036008),(1051,12819341489),(1052,32040039506532928642973762),(1053,869279400746729614),(1054,7895967656007152246870),(1055,123709823844545),(1056,1153054011261960364),(1057,977365238222061640),(1058,977365238222078024),(1059,101167352135830),(1060,15436906537),(1061,559606929959856526646206447656),(1062,9076838540038265970854),(1063,1823994134646661126),(1064,833265441161150488),(1065,391851654649405465),(1066,999917878962102407),(1067,1013428127148458119),(1068,126459139850336),(1069,6715425574331791884309),(1070,106115355779241),(1071,30240126828564),(1072,262470492037476332793191841836),(1073,123615875171906914477318165),(1074,77380144655278989490192553),(1075,968384434159108228),(1076,9076626847213796114495),(1077,1153027619828400281),(1078,855785096552530070),(1079,596755108429326488274870673543),(1080,105007722922016),(1081,833250047327371304),(1082,972890232944377992),(1083,1013430876867469457),(1085,131956697399320),(1086,1071983718196240553),(1087,9076770979995400216723),(1088,12819292332),(1089,64987437519114675711377460),(1090,725163659089313856),(1091,8892199939422498881672),(1092,15436677288),(1093,1013414380501647502),(1094,1013428677844189334),(1095,67103352950426848959185046),(1096,292764215503224854),(1097,1153045214162190489),(1098,8523301086745796616327),(1099,77379554463061318557016224),(1100,869294245496037512),(1101,30225949719762040749342724),(1102,77379554490087314904653984),(1103,7932928714643804045462),(1104,454896551270359060),(1105,62129185718337),(1106,262471096758649569834780794900),(1107,6107603012),(1108,9003092097790079762628),(1110,32989040255012),(1111,8301904131263621701780),(1112,531458844581601318),(1113,531472589483352083),(1114,53332488618001),(1115,8892344063958369992857),(1116,423386199433461815),(1117,1080989267109191734),(1118,508960090381426720),(1119,77380144857956366622785709),(1120,1153054011731607725),(1121,9445818464106672947404),(1122,16845750444),(1123,35737685065760),(1125,1026940575633997924),(1126,114905475416096),(1127,414377898519330836),(1128,1783476034336047136),(1129,50581897388052),(1130,67076383940677),(1131,828762948696899734),(1132,81919790981188),(1133,9002857885867559002276),(1134,6641476438213530296372),(1136,59379802611732),(1138,58035080926024056462180377),(1139,106115557138606),(1140,6174695484),(1141,50583239688252),(1142,126457260458038),(1143,35666521727382599151853590),(1144,53332622876704),(1145,6510329881),(1146,391858252256043033),(1147,1126035162746544318),(1148,135255903920318),(1149,122602056810528),(1152,6174507059),(1153,50581561843732),(1154,972895731106103391),(1155,132506655170758),(1156,135255903944891),(1158,72845455238512379174199438),(1159,14905446628856175190060),(1160,46733271162933),(1162,81919790981202),(1164,74357461319984127709347991),(1165,106115154485398),(1166,1085491219684073617),(1167,554007631661555782),(1168,633900867054719689706243080366),(1170,4362469401),(1171,5839167541),(1172,8187977781),(1173,1153054011731583152),(1174,77378373754333815486283921),(1175,9445602263833815285905),(1176,5704925204),(1177,2213847997219260760069),(1178,42540367076657262849410783290076692624),(1179,1071983720276877513),(1180,972895730301067411),(1181,68009198656824039009681556),(1182,1126023616330735799),(1183,137455464095937),(1184,131956697628724),(1185,77379554490088415020318924),(1186,9445818464104860688529),(1187,604180027954741832651149353093),(1188,77380476935390587122335950),(1189,277331515939669825596911108140),(1190,382836208453361669),(1191,9445746394417134698656),(1192,77380144799408473029337248),(1193,67077793423420),(1194,7969822190145161576581),(1195,633901169285962898889598427296),(1196,8302034753246343667857),(1197,9445602261634590081040),(1198,77380144655277889710121120),(1199,7932910683750807928884),(1200,869295895434641574),(1201,846777897163235461),(1202,1040455223410835657),(1203,75566940564452161588019367),(1204,12282405017),(1205,15436677161),(1206,105014636109975),(1207,5839167508),(1208,1108012517093875847),(1210,1031424932129742981),(1211,8449509611799938769065),(1213,1022418282630906004),(1214,9445859000898815402159),(1215,9445818464106471563440),(1216,130303671771268),(1218,1040455773166575782),(1219,696373),(1220,47832447107091),(1221,16107995177),(1223,8449437547608159715461),(1225,8523368653936024158343),(1226,262473513614020486333089488917),(1227,1153027619761283225),(1228,132506654875825),(1229,8892344072204908544136),(1230,138004749754540),(1231,5704925237),(1232,12685050031),(1233,13429734148748914237484),(1234,137454457462977),(1235,131956697645110),(1236,9445840983753674440876),(1237,1153058960070918207),(1238,16107765801),(1239,16107995336),(1240,9261364533069014925476),(1241,1153056759436656812),(1242,1040432131250421929),(1243,65289927187903518518485139),(1244,125357748813876),(1245,1040457421293019302),(1247,9445863491304303337649),(1248,1153039715060351136),(1249,454896551404675113),(1250,17613609734229285804612571495567343620),(1251,55531042054169),(1252,436895897998401561),(1253,72240106916522971331068040),(1254,123314603042287727034376258),(1255,1085491218207965360),(1256,490942942623146004),(1257,47832917008403),(1258,2150098845719594947859730302967830),(1259,7248511027),(1260,118210453495989),(1261,9002880406064719110308),(1262,9445602263833748308137),(1263,127006881996966),(1264,35737819324452),(1266,7248240693),(1267,53332018855968),(1269,831929559901807477600748306448),(1270,3910998008641286946860),(1271,876636),(1272,277331515718200808123054522372),(1273,531478637602889783),(1274,972895730905170070),(1275,6174548027),(1276,1126030763626258622),(1277,6510256195),(1278,30239858483222),(1279,8188035137),(1280,1153054011261845680),(1281,1085494518689046718),(1282,112163609419913),(1284,60754721230774898969837608),(1285,8892235975917911023752),(1286,108312969494662),(1288,36876591371251481760382997),(1289,14362787959),(1290,140753462083756),(1291,67706598095883976588689504),(1292,7932969250889076744342),(1293,120411020517574),(1294,4362469408),(1295,1108016365116571771),(1296,1026874047126118425),(1297,4353918040736906272806),(1298,134706349531302),(1299,74357719596934550942761128),(1300,125358688239702),(1301,981902380337037398),(1302,1008890439305035872),(1303,1108016365452378302),(1304,8892371097102147199144),(1305,50583642480708),(1306,1085489570416959660),(1307,9445818439364438818857),(1308,1013428127752831126),(1309,65289410679069454651039877),(1310,1004367593928802374),(1311,999917878961578119),(1312,9445840982105011241158),(1313,1153056760712118444),(1314,118209849516210),(1315,75566940487878873294815366),(1316,64987179224159199817810068),(1317,15089819494550180372486),(1318,132504104681649),(1319,648571678293106761),(1320,9261364504478491115668),(1321,137454054727873),(1322,900799095948648457),(1323,1080983771162443888),(1324,7969930301278451204229),(1325,59380138156052),(1326,8412688185645274824836),(1327,74357461319984127709347974),(1328,972891882211819653),(1329,8523395679932774531204),(1330,126459139506230),(1332,8892344073304956895284),(1333,92365487054888),(1334,100062068449334),(1335,9445818459157327061168),(1336,5704925209),(1337,8191327264458147291289),(1338,16107995304),(1339,968375087236694163),(1340,50780529785106249844572200),(1341,7969822190145161461895),(1342,972878684850626695),(1343,8855513613009849483408),(1344,8781690611767021191318),(1345,1008926177124515936),(1346,7969822190145161560199),(1348,7416419876731041906833),(1349,81919790997589),(1350,126455917215785),(1352,423386199433338905),(1353,16107765928),(1354,1099008066954502308),(1355,7121289988698641997972),(1356,9445818463006959935664),(1357,53332421566496),(1358,50581897322528),(1360,77380144799411771564171424),(1361,454892702778335252),(1362,5704925252),(1363,67),(1364,53327991848980),(1365,29139205824534),(1366,53332018757657),(1367,1153054010657718447),(1368,9445813951707194065046),(1370,77380144799411771899830473),(1371,9076883578784056991945),(1372,127008761307337),(1374,1153058959735447774),(1375,436884902144024601),(1376,4353895502396998885398),(1377,1153054010859184318),(1378,35737685082132),(1379,1153058959735447742),(1380,8449437547607555735699),(1381,67103352950413652806238343),(1382,9445818439364708212889),(1383,7969862727489610236052),(1384,67076719550524),(1385,74357830277398993468489897),(1386,262474118076930293647676858374),(1388,549710667369995835210221011076),(1389,1153045214162190481),(1390,6510157841),(1391,67076048461901),(1392,77380329334410901586665678),(1393,65289410719601851297374341),(1394,1040457421494231175),(1395,35738289143833),(1396,534848433545727921417316532356),(1397,1040455773166313607),(1398,9445818456958974894240),(1399,8302007694811517321352),(1400,9445746396616225120464),(1402,140751515803838),(1403,65289669010057028514816133),(1404,1071983719337238694),(1405,131957301805245),(1406,9076798003793396162695),(1407,35737685082148),(1408,119687567288493311217205314),(1409,132506655170726),(1410,122602056712224),(1411,53330676531260),(1412,1153054009718333616),(1413,53332018872388),(1414,1108005919353659542),(1415,9076798003793396162710),(1416,9076626847212990808211),(1417,8892344072204908527752),(1418,9002961468658854166676),(1419,65289410679057909309161607),(1420,65289410679070554162667655),(1422,137454927200439),(1423,1031448572972146821),(1424,1013428677843796115),(1426,8449437548707872800916),(1427,1013429776953188485),(1428,64987179224159200287596694),(1429,100617260679318),(1430,1126030763625996460),(1431,35738154827793),(1432,1031430429688012936),(1433,119860593524820),(1434,815235655193903188),(1436,8523251547150365376678),(1438,4362469393),(1439,132506654916774),(1440,1040457421293019305),(1441,123709488111800),(1442,64987179156600257604927636),(1443,53332018757692),(1444,16108011720),(1445,9113723006690698633380),(1446,1099008066954502340),(1447,32040076422541273087926338),(1448,72241619626106456322023572),(1449,4362584089),(1450,50583239688257),(1451,7969961829224420925593),(1452,1085494519158989001),(1453,436900846270357521),(1454,35735805804564),(1455,8892344059559316725920),(1456,5839167513),(1457,74356870835014338048475289),(1458,463904850171043881),(1459,7969822190145161552008),(1461,9076811514592278274198),(1462,9003042556543166087317),(1463,50583239294995),(1464,5704687667),(1465,53332018855953),(1466,981897982156111924),(1467,1153058959534121150),(1468,7416460411876735787161),(1469,7248453692),(1470,981897982156128310),(1471,1035947774888738918),(1472,1040432681274720422),(1473,1013416031178530976),(1474,141300197097568),(1475,391858251249393671),(1476,77378373709289570995929140),(1478,106115691421877),(1479,1153027619627016352),(1480,8892344063958235553945),(1481,1080947480969519125),(1483,9003096601389706879145),(1484,1085493417432424617),(1485,1153054010657661100),(1486,67623992074276),(1487,819738700769837077),(1488,16616688747296235092697038377055305734),(1489,50581561843748),(1491,391859901523484697),(1492,8855247886883912065045),(1493,1040457421158785193),(1496,1085494518890496176),(1497,8892168405978568753288),(1499,122609238278208),(1501,8892344063956423483461),(1502,8855468590207513821317),(1503,454899300049502253),(1504,106115691372716),(1505,508942495712141344),(1507,1085494519158792367),(1509,3691421721),(1510,55617081744409742328144007),(1511,15089819494548301324294),(1512,900803494062653461),(1513,72543998668459206308331653),(1514,1008889885857849365),(1515,569517103277397695814928760966),(1516,756688305986535445),(1517,53332018831392),(1518,810732055700734004),(1519,1035911484024725525),(1520,1085493418036633764),(1521,1062975419631083653),(1522,135805055565988),(1523,1035927981732978822),(1524,69520023849408354581545094),(1525,752166012648308758),(1526,3910998008641286930471),(1529,7932924209393097015348),(1530,125359359328352),(1532,69822587354720234819076232),(1534,131956697989216),(1536,125355601100824),(1537,98967321616436),(1538,125356406538292),(1540,131953476304948),(1542,69822882543159460287029401),(1543,981897982156275784),(1544,126455917715508),(1545,29140413947945),(1546,15302459560),(1547,15436906664),(1549,131956428505129),(1551,30226134187202777844858884),(1552,126459139489844),(1553,126459139260440),(1554,131956831846452),(1555,1080987620593991792),(1556,9445746393866841956512),(1559,122601385541654),(1560,391843406298685448),(1561,9445818464105330630839),(1562,2292174748450641606618551584735238),(1563,122105677222655503660146720),(1564,51130847756321),(1565,125357211066432),(1566,1099004218328096973),(1567,131956831617048),(1568,126459139588160),(1569,126457260441652),(1570,126457260212248),(1571,131956831944768),(1572,131956697727040),(1573,1013402285940146216),(1574,68010121102126211715899504),(1575,74357239914028590353662084),(1576,17593863946245),(1577,132506655170695),(1578,657599221734318173),(1580,68010268698602297154076817),(1582,50583239622676),(1583,9445746394417134698689),(1585,77379554490087315038904480),(1586,50583239622681),(1587,5704744980),(1588,98962556821556),(1589,1108003719927611542),(1591,609136020754375712235035672776),(1593,131953475526708),(1594,131954818580532),(1596,864790091011620897),(1597,8191322758109136871577),(1598,8892371100950370828488),(1599,7583834129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080597,get4 s2080597 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080597 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe403e886f17d1 0x158c0d584030e5e 0x144c5b0803f0256 0x1204000801f0cda) (w 0xf441d987628807 0x1b9424687108873 0x124e2ca872f0996 0x1df4376886301ad)) (q (w 0x100c1d985630b52 0xfc09584930872 0x17a41e8848116c2 0x19b4553801f0ac6) (w 0x2d52095c5130002 0x2e442a7839509c6 0xfc38f87850996 0x1e542ca875116c2))) (q (q (w 0x120433685130256 0xfe00f800108da 0xd940b082c90aa9 0x1eac2ca87528257) (w 0x8b42b783950256 0x171c54c825704f6 0x144c33283371102 0x19b431e87c10c96)) (q (w 0x42368481007e 0x22041ae403f803e 0x1c744f087208257 0x35c3c242c9974e) (w 0xeb4164885b0ed6 0xe7c14181fb07ca 0x35e5f081ab0326 0x2df2164c66d0001)))) (q (q (q (w 0x14bc0518b7f01aa 0x3a4537803f003e 0xf4400085e90ac6 0xd74051873086bb) (w 0xb2401f800114de 0x2a9c1c3878486bb 0x224427688d0870f 0x1c442d4816f0daa)) (q (w 0x23d406a842f101e 0x3a424080e31522 0x5bc438866681ab 0x2df438185db0a36) (w 0x7c297838701aa 0x158c0748aa7007e 0x3561e880010bd2 0x354398851b06a1))) (q (q (w 0x95c141828501ae 0xfc000846d06ba 0xe641d840d58592 0x15e406280b505a2) (w 0x18bc074874b0736 0x1d8c3b280e30902 0x42f48563003e 0x3543a8871b07a2)) (q (w 0x2d8439740d5954e 0x35600f80d50b2a 0xe65cd80390f55 0x6c42ed8be116fd) (w 0x7d43be8b9b1182 0x1cbc336851f0072 0xfc00f800108da 0x2f8439d401f81aa))))) (q (q (q (q (w 0x2a642ed827b045a 0x2e6c23685c71182 0x9ec54c40398b2a 0x147c01c40d78b8e) (w 0x7c06a803f0002 0x224a00fc0010cda 0x401cc46d0cda 0x28ca00fc01f0996)) (q (w 0x13ac2ad80e90aca 0x12545dd8c22807f 0x120460b84ff16c2 0x17b206ac01f0002) (w 0x35400080e98a3e 0xeb451e854e83eb 0x230c2fa83ab0846 0x300426585d50cda))) (q (q (w 0x11b4240862f03ea 0x7e06a801f0002 0x16120fac9991761 0x18e430e88c5048a) (w 0xb2428f8abc8593 0x11b42ea866d1762 0xd921a8c0d50002 0x19b4460435d82de)) (q (w 0x11b406a83510baa 0x166c46540018002 0x11742338c0f0316 0x19b42ea81911182) (w 0x20c416c866481ab 0x144c100820703be 0x2c007802d0c96 0x17f422e8467074e)))) (q (q (q (w 0x9ec2e38b99034e 0x84406a88890fb2 0x147c5cd40d58cda 0x62e00080d50cda) (w 0x199c60a8bc71189 0x19b42ea85ed157a 0x147c3368a1485b3 0xd621a8c00101aa)) (q (w 0x310a1c3c00101aa 0xe660c981ab0e6a 0x62c47687d91112 0x428f80d505b2) (w 0x17c400585d08757 0x2f942b683a7005a 0x26a430586170756 0x22240c5866d070e))) (q (q (w 0x35428f82d90fb2 0xd461a885dd0002 0x15542a7817b09a1 0xd443368467093a) (w 0x15ba1c3c0010a3e 0x17141c3841d0732 0x22243ec88ed06a2 0x3540c5851f05b2)) (q (w 0x267c63a418b8002 0x26bc5a484811756 0x6000818b1526 0x41ca84811549) (w 0x62e00781d48003 0xb663c5800d0ee5 0x169c3a8800d0e9d 0xe7c62642d985b2)))))) (q (q (q (q (q (w 0x17a43c0869f0622 0xe445ab86fc86a3 0x135432c4387871e 0x2c9c08043998c8e) (w 0xc442628c5f0a32 0x4408185288203 0x2f0416f43ab8c86 0x34c34a43b185d2)) (q (w 0x13e427f88428767 0x108e196882e8807 0x213221cc3a30ae1 0x2a5a249c63f0abe) (w 0xf6c149449981a6 0x18fc2c181b30356 0x18ac5a68a950abe 0x1464631894e8527))) (q (q (w 0x117c28a855087b7 0xa7c5cb821c88bf 0xa0454444ab8c4a 0x172c40382f50356) (w 0x135644b8b1289a3 0x834105833913a9 0x135e0b38aaa841b 0xdfa276ca470b15)) (q (w 0x81a28ac28305f6 0x268433f4519835a 0x24d44ab828a8a53 0xd241bf837b045e) (w 0x192c2928664845f 0xf601d803c8a67 0xd9a2a8c66f1401 0x1834528456782c2)))) (q (q (q (w 0x161e3088b148af3 0x162e07d84c9162d 0x2c822d4c299113d 0x22922d9c4c701e2) (w 0x174e0b385d18182 0x2fe22edc00d0fe9 0x15fc25745f1839a 0x142c5ed8548895f)) (q (w 0x1dd43bf859d0a72 0x43ba457f8eee 0x230412346338eee 0x17540c8866714d2) (w 0x5cc4f342478cda 0x1a4663487788cff 0x1a862de84e71399 0xfaa355c1670a79))) (q (q (w 0x15ba35ec3a300ea 0x5cc47844198832 0x1dc42318a588d93 0x122c2a583bd081a) (w 0x118e25e84bb161e 0x1bd41f885c30ab5 0x12ae30984aa8a97 0x2caa32fc3bb0cbd)) (q (w 0x1b360e682a101fe 0x2b941df8b3f1281 0x2f8c4a046d5839a 0x1d41008bb30462) (w 0x1b3436a8771034a 0x1dda366c1cd0426 0x141c25b83ad094a 0x3641d78b2d10fa))))) (q (q (q (q (w 0x22040e689b50cae 0x1d2c3ba43af8d9a 0xebe2ea83ae894b 0x3645a083ad0949) (w 0x22040e689b50cae 0x12961d789410d9a 0x12943bb86b31281 0x2c0c4dc43af875e)) (q (w 0xebe1d781cd18ea 0x1f245ba44a59806 0x12de2ea81910cda 0x195e10e88c50d0d) (w 0x19ac2a4864515bd 0x13c425185070a16 0xeb43bc87750902 0x30242ea8907096e))) (q (q (w 0x19043bf83d11572 0x157c3bb862f075e 0x1dec16c84a50ef6 0xb661d782c5094a) (w 0x27fa252c9670985 0x28da25bc77909e2 0x191425b46878cde 0x14ac333866b0cda)) (q (w 0x19042ea86870eda 0xb6616c83af0e9e 0x1dd416c83af1811 0xebe60882d986ae) (w 0x211a25bc8dd0a79 0x1d3c43983530956 0xebc3c185951842 0xb643be82c501ea)))) (q (q (q (w 0x147c06b8b9a86a7 0x27c427243af8cda 0x152406288390ab6 0x2f6c54e842d114a) (w 0x5cc478867f09e2 0x16343a783af0ef2 0x164c62185951842 0xb643be876f0efe)) (q (w 0x30942f483530e3a 0x128429e435385b2 0x1dd21d7c4f90652 0x1884257435386a6) (w 0x1fe43ef84c314e6 0xd2432180fd0c32 0x1dfc2e887748943 0x14e429e842d0f32))) (q (q (w 0x5e438e84f902c2 0xd4c3b6817d0e02 0x12be343874e82fb 0xd4c3b68783000e) (w 0xb643be858f02fa 0x197425582e0800f 0xb8603a851882fb 0xb840be8bf30c65)) (q (w 0xbbc62180d71782 0xd4c3b686730506 0x1df42ca874f1842 0x1c3bc863d05b2) (w 0x15fa003c2d9184a 0x1dd42d384f102da 0x2d643b9417d8e9e 0x16542d38c050efa))))))) (q (q (q (q (q (q (w 0xcec33d42d98e9e 0x1db416c817c85c3 0x3aa0bec779095e 0x3022075c607090a) (w 0x19bc28a417d82fa 0x13c4215853685b3 0x1c3b587751172 0x22ca1a9c7790a16)) (q (w 0x1a343428065013e 0x38c08c803d18a2 0x1a3c3ba40658c62 0x1dbc3bf806507e2) (w 0x2a6c1a9817d03c2 0x1c3b587790e3a 0xfc45e7877480cb 0x45401e8065089a))) (q (q (w 0x1dbc3bf8a9b0232 0x1de438e80e306a6 0x1c740b380070ed6 0x1de438e86ab0ef2) (w 0x2e22032c77918d2 0x11360be809f8cde 0x2e64296890915a5 0x31f42af85d50c72)) (q (w 0x12544dc8c43072a 0x5f41e887750902 0xeba255c691093a 0x1dd401f84af82da) (w 0x17a41a987790ede 0x27c3b644ab8956 0x17a4032817d0956 0x14142848388813f)))) (q (q (q (w 0xd4c3b7877f0eea 0x1c3b5809f0f06 0x2a2c3ba43538ef2 0x78434986910262) (w 0x1940be807d06a6 0x25040578bbc8713 0x5f43ba8481092e 0xe245ee809f0d22)) (q (w 0x1941a9876d02f2 0x27e04f8c7280cb 0x19604f80650ee5 0x3dc23f89151689) (w 0x5f429c81611056 0x1dd43bc84f10992 0x1dd204fc0650eee 0x1e0a1a9c7790a0a))) (q (q (w 0xd3416c84f1089e 0x1de41a9876d02f2 0x27c3b9877502fa 0x1de42918774813f) (w 0x1de204fc09f0e3a 0x174a1a9c71d02ce 0xd4c5ed89e7085a 0x1dfc38e877509e2)) (q (w 0x2dd21a9c09f0ef2 0x18ec58784bb0876 0x27c28380650eee 0x23429d84c28713) (w 0x27c283863b0876 0xd4c032877712be 0x8ee11d8980811b 0x2dd4264804f09bd))))) (q (q (q (q (w 0xd4c03287770712 0xd6409e814c809f 0x21451a876d0652 0x23411d8449009e) (w 0x1dd4279809f0a0e 0x24343bc80650eee 0x1dc142809b0102 0xeba027c35302fa)) (q (w 0x2061cc853d085a 0x1dbc34980858652 0x13cc04f817d03c2 0x2363bc83530eea) (w 0x26c027802f0261 0xa141a98077011a 0xbe1a9817702fa 0x13cc04f876f0109))) (q (q (w 0x118a027c7790eea 0x1943bb863b0992 0x4f61a9809f0a0e 0x1dd4279802f096d) (w 0x233409e87730ef2 0xbe3bc877509e6 0xbc4af8071014d 0x13c3b68283146a)) (q (w 0x1943bb817d011a 0xbe1a9809f0a0e 0xeec21386a509d1 0x30944a0807d0992) (w 0x1943bb817d18ea 0x13e1a9809f0a0e 0xd3421f402f805e 0x11341a9406581ee)))) (q (q (q (w 0xbc63c804f0bd2 0x131c030402f8ef2 0x1dd400087770a2e 0xbc0bd802f0cda) (w 0xbc2638632809f 0x145c411877680c3 0xbc003876b0a0e 0x13c38e802f048e)) (q (w 0x27e2d5802e811b 0xbc33685d5011a 0x26ca046c74f151a 0x18ec01785170cda) (w 0x81c02481de814f 0x4f613d81a703fe 0x13c17f80a71842 0x18cc2ee808d000e))) (q (q (w 0xd7438040a7805e 0x310c4bf894504ae 0x27c046804f0e3a 0x1db4053802f0cda) (w 0x13e017808d01d2 0x3082046c64b14a5 0x28d433980d501ae 0x1ddc28b85ed009e)) (q (w 0x1d3c01787750002 0xbc0278673146e 0x27e319802e809f 0xbc04f811318e9) (w 0x29e0278c25009e 0xba06bc3fd15c1 0x31d2074c0a715b6 0x27c01780e9098a)))))) (q (q (q (q (q (w 0x1af44a040e9809e 0x136c3b88c0918ea 0x16cc0308517009e 0x614030c09f005e) (w 0x3045ae4113805e 0x19c4089871d0eda 0x1dd401780e9014e 0xbc0bd806081d3)) (q (w 0x2d43ba4061814e 0x16c354867d022a 0x834448878900ba 0x1dbc3bf816f0232) (w 0x3a438080070ed6 0x1c72003c04f0f06 0x452003c00700c2 0x1c743ba80c102c6))) (q (q (w 0x1c04003876d1106 0xbc29780a701d2 0xc944ea4007813e 0xeec612405b86c6) (w 0x13c63a809f009e 0x131c23f8326809f 0x1dd402784bb1472 0x27c28b800701b2)) (q (w 0x10cc0474007805e 0x26404b841b08ea 0x176a017c08b00ce 0xa2027ca130c5a) (w 0x26943fa405d85ee 0x23e02e800680c3 0x18e42ea855f144d 0x29e4738006813f)))) (q (q (q (w 0x1a05ac46d03e9 0x103c46a40e9831a 0x144c28d8a2a8227 0x2ae2af80aa829b) (w 0x5be31c864b0cc9 0x2a7432286dd0ca9 0xc542ea87a9163a 0x20245538a210a12)) (q (w 0x168c0068a750b3a 0x14c429a81e10a0e 0x25a4396417d885a 0x5f6006859d02fa) (w 0xc543d4867f0fcd 0x29d40be89691802 0x5f62ce800d03c2 0x20a20c6c5d505b5))) (q (q (w 0x56628f81590a8e 0x7d6003800d0f51 0x29ea106c2970529 0x3b40ea424780d6) (w 0x295a123c247052b 0x35a16dcc27113a 0x31c41342ff8a42 0xc9e4d1849a864b)) (q (w 0x1fec1a9c0010fdd 0xe2620889f086bb 0x8a45d1865b0ad2 0x240c30180cf092a) (w 0x103e14784f115a2 0x15a44f844338fde 0x217c470849b004e 0x10ce19684328877))))) (q (q (q (q (w 0x109c1dd83e303a9 0xbfc52b43e38992 0x1ef431d8b8508c2 0x10fe1dd83b7100a) (w 0x10fc3fd81270fdd 0x286c3fd4127900a 0x1ccc26587ef003e 0x1ef423082da887f)) (q (w 0x61c00f87fb170a 0x1ccc093843f0996 0x2f2c21987ef100a 0x162c0ea41278fc2) (w 0x140a16dca3b136e 0x20fc1ed810105fe 0x1fec2978b850c76 0x4060c087e106a6))) (q (q (w 0x1f8408084c506b9 0x10ac0b586a68203 0x14dc29c88b90d1e 0x1c5a1edc4f1007e) (w 0x201406c830f02d6 0x15dc022430f815e 0x1c5c56884d10c0a 0x1f840b580b90282)) (q (w 0x209c0128127000e 0x20142788481092a 0x1c17b830f0202 0x20143fd8179104e) (w 0x1120b5c1270202 0x16742b2800313ae 0x28435188030b1a 0x5ac5ed86cf0da6)))) (q (q (q (w 0x209c01283db0a16 0x1f3c40a803f092a 0x1204080880509e2 0x1be414a40038ff6) (w 0x11654b81a9031e 0x20140018b93104d 0x91a001c7fb0202 0x1fba0b5c13515c6)) (q (w 0x5e416d40038006 0x1602187c2f70992 0x120c010840901be 0x45429e811b090a) (w 0x30433c8aad11e2 0x14f2060c16709e6 0x3043f743db885a 0x20543f0830f0e66))) (q (q (w 0x201409380070f9e 0xb6a001c0030202 0x27aa080c2f70992 0x3c4524412797b6) (w 0xa64410443381a2 0x1f4598443f800e 0xcb427c89008893 0x122c382444d8846)) (q (w 0x25540ea82a1084e 0x3f4264858b1652 0x29d40488806889f 0x261c3f7409185d2) (w 0x118e07a891b000e 0x1c23ac28d0845 0x118c399891b108e 0x2cc404844838f36)))))))) (q (q (q (q (q (q (q (w 0x5f42e5409189ee 0x2443b487ef05ca 0x2ea441340918c5e 0xfc4580844682fb) (w 0x2440be87ee85cb 0x36408480ff0ff6 0x20143cd84630906 0x65c08989f08123)) (q (w 0x1954467849b1546 0x13c430386030452 0x1c3b48ba90cf2 0x24417482f105de) (w 0x1f84001879b100a 0xba400340918fde 0xf2430384228227 0x1fec08689d9000e))) (q (q (w 0x17c20bec79b06a6 0x113c1ae435385de 0x1cca1aec18705e2 0x1e6c048835d02fa) (w 0x2e6a001c7e10006 0x14a440b40918a2e 0x2f043218a1905ba 0xd761dd8a6082fb)) (q (w 0x23821e4c5031021 0xff41e443f18b76 0x2fc00343c987e6 0x113e13f85c8888f) (w 0xf243e08091001e 0x18b43fa40918ce6 0x2d41e743c98c5e 0xac1f9846d07ca)))) (q (q (q (w 0x2282231c3a10016 0x43ad87e7065a 0x1f8a223c2a5088e 0x118c5f04483930e) (w 0x2f5a231c483088e 0xfcc005807506a6 0x24423684630742 0x1c9c00f872886a7)) (q (w 0x132c0398b12803f 0x6045af44638742 0x118c00f8353000e 0x2b0c00740918122) (w 0xd4e33983490f82 0xd4a231c0c7119d 0x2cca048c0030122 0x2b0c1a9ca2b0002))) (q (q (w 0xc33983490f82 0x24e45b5840c8957 0x12de32184c50206 0x42c27784c10025) (w 0x313a260c643098a 0x130432184c5096e 0x215a255c0910956 0x40c59044c18216)) (q (w 0x40e26284c107ea 0x13063fa80010fd1 0xfd2223c4470905 0xd207fc10501fe) (w 0xd633982ef089e 0x29bc48d8447000d 0x1b440ed41058ce6 0xdfc16e83f504fe))))) (q (q (q (q (w 0x132c1788b19132e 0x6041a380350ce6 0x6d45f08446868f 0xd1c00f810504fe) (w 0xd40c08747000e 0x12ac08180ff0ce6 0x12e200fc0030122 0x280c30f8615079a)) (q (w 0x190c1a48517127a 0xd63e980010faa 0x1f4c1968b710559 0x2d7c2a186d88123) (w 0x2f4401a8091000e 0xd600f87d30006 0x9fc11c84670bf9 0x25745b5817d181e))) (q (q (w 0xbc407e84c712a2 0x1f543218035030e 0x19cc00f87d30002 0x1bcc2e1401f8006) (w 0x76a01ac40b08aa 0x6bc24c4091884e 0x246048838681ff 0xa436c81531235)) (q (w 0x40e003800305d2 0x3a082c64f0029 0x18140fb4153874a 0x5be289816e82fb) (w 0x1cea0d7c17d0559 0x11b426a41b588d2 0xbc61cc83ae85d3 0xf9c2c4848707d1)))) (q (q (q (w 0x67611e819c868f 0x243c07380230d01 0x262415582ad177e 0xa3c55388b105a2) (w 0x3ec0ea42ab8c6e 0xb3c10682ca870f 0xe1c531420d954e 0x10f428981b4870f)) (q (w 0x6d60c285530ab2 0xcae553832b1389 0xe1e1c380f114c5 0x24b21d2c0f713e9) (w 0xcaa1d7c92f171a 0x264a195c0bb019e 0xc4c5a343cd92e2 0x1d641cb875a8817))) (q (q (w 0x111e5938a60887b 0x113e1df897107cd 0x11e0238051068d 0x1e921a3c3290ea5) (w 0x4c0c544558652 0x127c08c418b802a 0x1146228871688d3 0x412241ca550231)) (q (w 0x11840c541058546 0x127e2ff83348547 0x250a255c1b7167d 0x2c2a268c3fd07e6) (w 0xce417044d58902 0x1184288873a85c3 0x30a426285590aa6 0x35e31d80d688c3)))))) (q (q (q (q (q (w 0x136e0d883310575 0x19f434485c10da5 0x191c05b80c90e9a 0x19643e6865b0c06) (w 0x2de147832d0452 0x2dc32c842b123d 0x2a4a215c631065a 0x24c401480af02d6)) (q (w 0x1c38d883502f2 0x1d5424089870182 0xf2a0b5c35b0eca 0x12ec51f8065070e) (w 0x12cc0bc830f12aa 0xd6c41a80f70a56 0xc3c0bc805c861f 0x261c06080070e36))) (q (q (w 0x5ac3ae87650eaa 0x1d3444d405d8eb6 0x22a42dd840713ae 0x165c2af862b0ad6) (w 0x172c53a80b90196 0x5e401488270ed2 0x12540038693072a 0x133c24083d1130e)) (q (w 0x14bc1ad875d099a 0xa4549416b89e6 0x1c6c41a84c902f2 0x1d544c380c1000e) (w 0x1d6c0b5835b0eca 0x1594050405d80ba 0x2862408adf0caa 0x5ae28388f10eb5)))) (q (q (q (w 0x1d6c38d8bd90229 0x11340038a1901b2 0xd240b584a10e36 0x1c6c29584a082d7) (w 0x5ae3a8816b02ce 0x182400389870eb5 0x32402184a6861f 0xa3432c82ad0c06)) (q (w 0x3d400387f9065a 0x1c6c187850712d2 0x1d743178a6b0ea2 0x2d843ad404382d6) (w 0x1740b5875d0086 0x176000875a8087 0x26741be40c98eba 0x31743b08313014a))) (q (q (w 0x2f6420e89c7000e 0x1d6c28187591252 0x138c30e86450c96 0x199c38d8665098a) (w 0x1ef431d85570aaa 0x10c3af86710a2e 0xd34021875f0192 0x10c4046873a814b)) (q (w 0x2943388545082e 0x10c3af80010eba 0x2342308a92811b 0x1d7c33880010eba) (w 0x6043ad85e90086 0x562046c0430ebe 0x4241d58555027e 0xcc439d830108ce))))) (q (q (q (q (w 0x273c50185330c3e 0xd344e08a530bae 0x19c41ad810d1896 0x28d413f82130c76) (w 0x1d6c000875d0a2e 0x2343b480430ebe 0x64457e84dc814b 0x1ef44a884670e76)) (q (w 0x29438d84c7030e 0x43ae85170c76 0x10c3af86710eb6 0x1d72052c08d0ed2) (w 0x6043ad800115da 0x19c40468769014a 0x2292021c0430ebe 0x2f6455684f30d16))) (q (q (w 0xe92046c71b0eca 0x214400340a5876e 0x566000875c8193 0x4ec54280f114f1) (w 0x1d4a09ac183026a 0x14ac521416b8086 0x12ec02a84b48427 0xab607e8a73111e)) (q (w 0x31ba099c1770265 0x1a180c3fd0a42 0x18344d8429d853a 0xbde17b8006861f) (w 0x89e0b280bf044d 0xd9c0fb82211739 0x10c20fbc31f044a 0x1a02112c7bd0ce2)))) (q (q (q (w 0x53c06f80db0036 0x59461b81150236 0x974183820e8037 0x1e2400d892506c6) (w 0x6e19481650296 0x1a06dc1a3000d 0xafc00340df8576 0x53e15e80068297)) (q (w 0x1a0d1c32f000d 0xb04003425d8662 0xae615c80068577 0x1a068c0d1000d) (w 0x18ac00340d381a6 0xafe17a8006857b 0x1a160c2f9000d 0xbac00341a98352))) (q (q (w 0xbb6176800685d7 0x1a14cc299000d 0x6ac003429b8536 0x6c60d880068357) (w 0xbf20d9c1b3000d 0xadc00342f5854a 0xbe644c8006856f 0x239217ec8db000d)) (q (w 0x258c0034307854a 0xcbe4b48006863f 0x1a198c947000d 0x24b400343a5931e) (w 0xede4bd80068757 0x1a1fecac9000d 0x276c003441d9432 0x11864ec80068863))))))) (q (q (q (q (q (q (w 0x1a250c95b000d 0x28ec00344b59276 0xa60148006899f 0x1a056c0ad000d) (w 0x2c9400344dd966a 0x11f623e800689d3 0x1a277c9b7000d 0x25d400344f78f96)) (q (w 0xb0e16180068a13 0x1a288c8af000d 0x2d44003415582aa 0x14663e280068a2b) (w 0x1a28dc787000d 0x2e0c003433f867e 0x14a65c780068a47 0x1a296cb5f000d))) (q (q (w 0x2d2c003415782ae 0x14d658f80068a63 0x1a29dca97000d 0x4440034217842e) (w 0x94e12980068223 0x1a152c2a50619 0xec4003400d801a 0xa4e1498006861b)) (q (w 0x1a1d8c3b3000d 0x15e400343b38b52 0x15162c380068a87 0x1a24cc499000d) (w 0x4040034045808a 0x13e02780068203 0x1a16dc2db000d 0x3fc00345478dc2)))) (q (q (q (w 0x10ce219800681ff 0x1a2a4cb79000d 0x2ac00344498892 0xebe1d780068157) (w 0x1a26dc4db000d 0x131c180400792ee 0x27e04f87f48aa7 0x317221cc55f0871)) (q (w 0x60429145558626 0x15a614782a48ab3 0x2ac22bcc78f0ab2 0x15cc0d880d90a3e) (w 0x19c415e8b030abe 0x1fec05a87d48aff 0x15fc3f985bd072e 0x16ec0c087e3072a))) (q (q (w 0x121406587dc816b 0x1fdc05a84950936 0x8ac18e87e30f76 0x1e3c0de87f5036e) (w 0x9f205ac5790eba 0x125c42f80eb032e 0x284c3dd80b50656 0x1ab434186a90fc6)) (q (w 0x1e3c2bc875d0372 0x2d618e822b0fee 0x83430380cb1261 0x1e3c3fb80b5059e) (w 0x15e43ae87e31426 0x144401940b58456 0xb343038497015e 0x284c3c780b51162))))) (q (q (q (q (w 0x182019c3130fc6 0x275c32282cd037a 0x284c3c780330caa 0x1f8c27f85790eba) (w 0x1f8c18487288067 0x14440578c6680c3 0x1fd2030c7e300c2 0xdfc0de824b16ee)) (q (w 0x181432282f7059a 0x13fc18486590e52 0x60403080a70696 0x1d743f18a130f1e) (w 0x18601986710af2 0x19244f984910cb1 0x6ec34287dd0716 0x33c05d8c131386))) (q (q (w 0xa3c4588b650f9a 0x1eec3fb803300c2 0x1d743f18a130f1e 0x13fc3f140338af2) (w 0xc642df86ac80c3 0x14542ea87290ff6 0x90405787f516ee 0xb4424b81bb037a)) (q (w 0x181432286030c92 0x1fdc03086590cb6 0x1f8c509878f0f76 0xcdc33885790eba) (w 0xe2c50840618066 0x6f43248a4b0cb2 0x270c16887dd0376 0x1f3406780bb1826)))) (q (q (q (w 0x1eec3fb8061051e 0x1d743f18a130f1e 0x168c3fd40618af2 0x6f43fa8999016b) (w 0xdf42bc875d0f1e 0xcc19b80610626 0x1ca2067c6710302 0x181c14782f714e2)) (q (w 0xc4c1bd80cf05a2 0x284c3c7818100c2 0xcc19b86710fc6 0x15e42d1875c80c3) (w 0x3ae2ca87f4819f 0x33c3fd81bb9332 0x15e43ae818106fa 0x33e01983370ce2))) (q (q (w 0xbdc05ac0290169 0x33c18983090e52 0x15e43ae87e30302 0xcc03082c7054a) (w 0xeac11740338f1e 0x261c31e83490226 0xcc0c087e30ce2 0x1d72030c1e10bd2)) (q (w 0x1f8c4c380610ab2 0x1fec4c3852c80c3 0x1f8c0c0803300c2 0x17f420a856e8067) (w 0x13e405b40618b8a 0x142c2158536816f 0x13e432c85b1016e 0x18a205bc32d154e)))))) (q (q (q (q (q (w 0xa8a067c64d0536 0xc4406b411388ae 0x145c2ab8aa10226 0x6061db857081af) (w 0x6f61dd8af707c5 0x2ae2106c52b0b71 0xeec31f84b90c46 0x56c1858332845f)) (q (w 0x8dc1ac866b04aa 0x15cc30b86250576 0x10e401b8405061e 0xde1d182bd0366) (w 0x56e05f832d1205 0x2b9a11bc0030f61 0x23a120c35b0152 0x1484330427d8306))) (q (q (w 0x2882151c63b0c96 0x186c0a542a5801a 0x274421d42c78c16 0x105c28e430f91c2) (w 0x15aa18cc5170f7a 0x277218ec39f0b8a 0x156a199c2830cde 0xde21bdc3ef13e2)) (q (w 0xf4a13ac66f04ea 0x14242f1438b85c2 0xc8c0728b468757 0x2b021e9c4f111a6) (w 0xa3414c878f0c6a 0x27c3fd43e38eba 0x1d742d185951452 0x19242de8278813f)))) (q (q (q (w 0x9e632c82290cb6 0x1f543f985690891 0xb643fd85a10b2e 0x15a405a4405869a) (w 0x53a05ac4050eba 0xd6c22a4405853a 0x105e0d9882c882b 0x222a215c257040d)) (q (w 0xcdc38587f10116 0xd840b0816902da 0x151c416842b06ce 0x20f40d5841501a6) (w 0x20f4215443b88fa 0x7f2215c1ab08fa 0x1c2a137c26f17d6 0x13c06c826f165e))) (q (q (w 0x1e3c23e883d082a 0x52c14d828d09d2 0x10ac0d582bd0876 0x9bc2b3813084df) (w 0x20f420a843b0856 0x2c416426f88fa 0x1f7405c89308857 0xce4276821f066a)) (q (w 0x1d743dd87f7066e 0x6dc1f187f50536 0xb3c027828d05a2 0x641f187f50872) (w 0x150c06c87e30df6 0x52c14683b7058e 0x9bc3c7842b0a8e 0x52c14e82bd009e))))) (q (q (q (q (w 0x105c15e842b0a8e 0x22c2a340198756 0x11c403c80990262 0x169c3ea404f82ee) (w 0x1fec385804f0173 0xd9c133825704ca 0x64137875d082a 0x5742a08098809f)) (q (w 0x15c0ec824d048a 0x15ca0bbc08b078e 0x106c11d80890362 0xaf404b80990842) (w 0xd8419b888a8113 0x5dc2af808904ae 0x5b43f884cb0706 0x2c0458a7d00ce))) (q (q (w 0x58400c826f082a 0x4c403c80b88113 0x640b0826f0eba 0x6404485468033) (w 0x1c2a00cc04f058a 0x66027801902d2 0x643c7800d01d5 0x1e9200cc26f0eba)) (q (w 0x21b2027c019016a 0x1e9414c82170756 0x5e402740798032 0x643d280790f1e) (w 0x14944958a2a8033 0x19bc50189990baa 0x1d7407585d7069a 0x1e940bc834d05b2)))) (q (q (q (w 0x16343fa404f8ff6 0x1ca203cc7fb0baa 0x2263c7828f0846 0xafc074813d0439) (w 0x177403c87f30112 0x1fec3d2804f0baa 0x2bd42928a2a80f3 0x199c2fd892b0113)) (q (w 0x2262358088812f 0xa0c03c834d012d 0x1e63fd87a50cde 0x1c2a04bc66f0bf5) (w 0x141c220847116b6 0x224280870a816b 0x22628380b50faa 0x2243f884670299))) (q (q (w 0x1ca4337834d0cce 0x2d60dd875c8113 0x22605a8089012d 0x1e404485dd013d) (w 0x1e602787fb0f4a 0x18f41a4844d09ed 0x22422682a48113 0x2263f887290eba)) (q (w 0x1ca43f8850711e5 0x19bc0198089155e 0x1e9402783490ff6 0x113428d408980f2) (w 0x18f43f880890666 0x1fec3d280790066 0xbc2027c04f0e52 0x1d7c1a385390a16))))))))) (q (q (q (q (q (q (q (q (w 0x13e448140798eba 0xd0c4324089865a 0x6c42b740978cde 0x185c517409f8b8e) (w 0x2e63e1856e816b 0x1d4c0b6875500f1 0x14bc27c80798ebe 0x4f6146886c81d7)) (q (w 0xcdc0a6c66d1585 0x31fc0b483630ed2 0x2e820bbc753068e 0x14143ad41bb93a6) (w 0x85e021875303b3 0x18ec3ad82191291 0x98a10cc3f30a2e 0x153c263823b868e))) (q (q (w 0x1d4c3ad821908ce 0x1cea10cc5770a2e 0x18ec26385530e6e 0x8ee11d875a848b) (w 0x145c2bb8ab5048a 0x131c0da86fe848b 0xbfc39d823b02ee 0x18ec2bb8219048a)) (q (w 0xc0422f873a82ef 0x18ec2638959030a 0x131c0c28c590a2e 0x1d4c63f86ff0476) (w 0x61633687690a2e 0x1d7c021857702ee 0x85c3af8159042e 0x10c11d41598eb6)))) (q (q (q (w 0x85e364875a836b 0x64433687c90e75 0x43ae869f0baa 0x7643af42198eb6) (w 0x1d8c02182190ea6 0x1d7a0ecca9302b2 0x1d6c3ae800101d6 0x297c1cf84b681d7)) (q (w 0x111c1e683e10dc6 0xc4426283510226 0x8ee1dd863f0abe 0x18fc008893914bd) (w 0xac20c84788023 0xf9c22d843508b2 0xf32122c3a314c2 0x914371844f090e))) (q (q (w 0x24dc31f855f0022 0x1c6a008c23b0776 0x1d4c00884c9042e 0x10c075823b0ebe) (w 0x85e0ac876303b2 0x192c26f896d0fa1 0xeec11d82170a42 0x76402180eb0926)) (q (w 0x212a075c1590ec6 0xb1400680430d32 0x130c26489190e36 0x141c3ad84890972) (w 0x18fc2af8577093a 0x8ec3af83bb07a2 0x11fc5ec867882b3 0xc1c00689190986))))) (q (q (q (q (w 0x132438d84f10086 0x8ec3af81590022 0x157c07585070776 0x2a4a008c75b0c7e) (w 0xf4c00641598baa 0x19520ecc7530eb6 0xa4c5494217943e 0x9341e982170b76)) (q (w 0x5642c281d9144e 0x157c07585070ea6 0x1d6c27880110c7e 0x4454941598086) (w 0x460ac875f0432 0x118a0acc4c714e5 0x10320ecc0c70ca6 0xac1f383eb187a))) (q (q (w 0x122431186110ae2 0x21541c842178746 0x3ac283848b042e 0x85c41581b4842f) (w 0x23427983da836b 0x1d4c0b9808d8eb6 0x13143af871b0086 0x6d607581b50992)) (q (w 0x1d9441c83470731 0x12ba10bc0430eaa 0x3ac3aa821707de 0x3ae0218753093a) (w 0x3ac22184f10b6d 0x1d6402187530eb6 0x10c0bb40eb836a 0x443b180eb0ebe)))) (q (q (q (w 0x10c075875f030a 0x10c03c40118022 0x1d74000875f09e2 0x1d6a008c75b0022) (w 0x5ac00884e3056a 0x2a140d9807e81d7 0x14ec0c381350276 0xc4c19483470d26)) (q (w 0x2f6426380af130e 0x1d6c000875d01d6 0x15cc0d98390826b 0xe543118acb0b76) (w 0x23ac415817b0cb6 0x131c09a85170b66 0xaf407580af17b2 0x1d7400884e3130e))) (q (q (w 0x2092075c75b0002 0x42020c8b10082 0x3ae075813587b2 0x125c20480c50709) (w 0x10244524177892a 0x14bc09a41858936 0x6d646c82ba826b 0x17609a805d0ebd)) (q (w 0x1d4c3ad832918c9 0x1c6c00884e30086 0x1cc0698036842f 0xbd42d9866d0dc6) (w 0x1743ae82170e86 0x1d7c2a6853f01d6 0xbb201bc011026a 0x1d6c10b8037130e)))))) (q (q (q (q (q (w 0x13140bd80d6806f 0x1d7409a875f042e 0xdc10cc0eb00ba 0x8ec28b82ac806f) (w 0x4d43af8217098a 0x8ee075805d0eba 0x1534336891105b5 0xdc11d87510432)) (q (w 0x1314008875b068e 0x1d7c075805d0eba 0x460218217026a 0x4443f8a0914b9) (w 0x403c40378992 0x1d6c27f849d06b6 0xd7401b405d82d6 0x4460b863f0776))) (q (q (w 0x305a01bc05d0eba 0x1d7400885171462 0x13fc475407980ba 0x1d8421e8043068e) (w 0x10e03c875b0022 0x14f422184e5095d 0x1d843aa8759087a 0x5b43ad84f30022)) (q (w 0x1104264803680f3 0x1d74282853d011a 0x5b43ad84f300ba 0x5ac021875f00f2) (w 0x444518760806f 0x1d6c27f80370ed2 0xde17d801182d6 0x10e15f81a90571)))) (q (q (q (w 0x2e8a02ec33f0021 0xc8c4fb8903132a 0x236000872680f3 0x1e2075c2fb110d) (w 0xa3c11488b10676 0x4d622988b480f3 0x54c5e9416b8e12 0xe6265803882a7)) (q (w 0x643f98597009d 0x85e1ad87a505ee 0x198c2ee85971009 0x7f412886628433) (w 0x9160d48bf48477 0xda41b9863b0431 0x91415c8543014e 0x34c17b813b0ffa))) (q (q (w 0x177429081528433 0x54e33186650bca 0x54a122c2070021 0xae4053836906e6) (w 0xe940d9861b0c42 0x34c17b813b0432 0x98e2d08b848433 0xf2c1bf8121097d)) (q (w 0x198c2f285e10496 0x29c3eb834304c6 0x15142a182c704ba 0x864015831f00e6) (w 0x2012090c0d305ee 0x4be097808f0b42 0x1ff41ca81b317a5 0x34c047859b11d6))))) (q (q (q (q (w 0x54a10cc4ff0626 0x19643fe86450366 0xdcc27f863b0b36 0xc4c069812f0432) (w 0x4be12e8343014e 0x14ec02181b317e9 0x48442280d3025e 0x1992090c2170fca)) (q (w 0xb1c28b8671096a 0x131c09d802b0a86 0xbdc0698121030e 0x23c0ea4121842e) (w 0x131c17b818709de 0x441fe87fc825f 0x211409dc5a70b36 0xbdc3ab80d109de))) (q (q (w 0x5e410b8121025e 0x4400387fc8243 0x29a003c5a70b36 0x1c3eb412f93be) (w 0x4ba003c2f70b16 0xf1400380a703a6 0x1c2c987fe800f 0x1e17b858b0fae)) (q (w 0x1a097c1ab0021 0x1e090821702f2 0x131c09c8517147d 0x48407d8007030e) (w 0x1cf2003c21705ee 0x5e42778393130a 0x2812090c4c905ee 0x157c54a85710b8a)))) (q (q (q (w 0x8dc3cf896b057a 0x54e1ad85a30b4e 0x109c1dd839314bd 0xa740a541d38c7e) (w 0x305c39e82bd01a2 0x54c039806b03a6 0x54e008859505ee 0x1ac0e981dd0241)) (q (w 0x54c01580110b2a 0x1fe13e807e8243 0x25ac2af863f12e2 0x54c01581210f3e) (w 0xb142d185a7046e 0x486008821706b6 0x1bc0a9cadd0e05 0x1fc2d2879a80df))) (q (q (w 0x10fc008878b00de 0xecc0a9878a80df 0x1bc07d80670092 0x2414478406785ee) (w 0x3c424584ef02c2 0x132417b86fd0f1a 0x242037c06b00e6 0x3f41d9841d068a)) (q (w 0x1cc264806b00de 0x85c17b812100ce 0x97407f4067800e 0x219c47d84ba80df) (w 0xbdc26484b280ff 0x85a048c067042e 0xaf45a640ff8a56 0x126c1ca879f12d6))))))) (q (q (q (q (q (q (w 0x13e405788e10b76 0xdb40ae4121800e 0xbdc250808b005e 0x23c38481830a5e) (w 0x137456e87090306 0x48426e80fb0fa6 0x44003821701fe 0x293c29e402f8122)) (q (w 0xbdc14381610306 0xa1a045c7d309f2 0x1c1c22840ff85ee 0xae411a85fc8243) (w 0x28d4337825d04fe 0x14f428384410242 0x3fc0b081830a72 0x22e04584f105ee))) (q (q (w 0x22a07fc179050d 0x85c0338091005e 0x6cc24c402f800e 0xdc44e5866a80cf) (w 0xd0c2a184b1014e 0x6a403886950086 0x3c407d81d500de 0x22e294863b05ee)) (q (w 0x130c2f085e50795 0x62a048c63b0cd6 0x14ac04884e100ca 0xdac04385cd0852) (w 0x14bc23d825d014e 0x4040ea80ad0916 0x7ec1a1837680cb 0xea403282b901b6)))) (q (q (q (w 0x1c403b81d507fa 0xbdc045813100d2 0x14bc080852907b2 0x33c2be856080cb) (w 0x21e326829b0c76 0x12b4575825500ad 0x18ec33580870c46 0xa6c06f81ef0c9a)) (q (w 0xf0c1e285e680af 0x19ac02b86110986 0x9b4074864d0a56 0x15e31d837710ba) (w 0x2f32043c2f90685 0x15c05382b706e2 0x3ec0348ae9010e 0x19406980d103aa))) (q (q (w 0x14f202bc2f70a52 0x1fa032c1610242 0x1bc29d807f823a 0x5841a1836901b6) (w 0x60c03284c90866 0x1be17b84f900ae 0x10cc0b080d300fd 0x8ea03fc4c905ee)) (q (w 0x150c053837306de 0x3ec0ea81a90086 0x1f4037807f1492 0x15c0c180650866) (w 0x10e31d82f709f2 0x10c33782f71599 0x1e10b802f000e 0x12fa017c0d10809))))) (q (q (q (q (w 0x15141ea404390ce 0x2c09b802b00e6 0x8c0f6400b81a6 0x11414180308057) (w 0x1c24e82f701b6 0x18840a740458a76 0x165c3f740578c1a 0x36c04b40658fce)) (q (w 0x166c2ce82370022 0x5e4047406f86b6 0x1ba043c7ef00ff 0x1fc406406f85ee) (w 0x11453a406f80de 0x14ec288806f0bd2 0x22e17b814f057a 0xd0c10e897d06f1))) (q (q (w 0x2440d8806e8123 0x15c0ab85e90cde 0x22c14d853b05ee 0x754033898a80df) (w 0xa7409f883b01e6 0x4402b815711ee 0x114116828b0492 0x14ec139806f0a22)) (q (w 0x444045829b05ee 0x8b453f4057869a 0x1141a6811104e6 0xa6c29d851105ee) (w 0x11602b806f0116 0x1fbc02bc5a30021 0x1c0008187011e 0x14a2033c1870a46)))) (q (q (q (w 0x2bd423b406f82f2 0x29342ee892b0bf6 0xd0c0538a9304fa 0x1140d1825d00de) (w 0x3034403406f80ce 0x15c0d1825d0892 0x22e1e8835b046e 0x22c52682f710d5)) (q (w 0x1be02281a300de 0xdcc56783b10529 0x22e37c804500de 0x4a40ea81a9040d) (w 0xdc417b808b01da 0x63c37c804500de 0x19bc0338007093a 0x168c11b404580de))) (q (q (w 0xd6c3378a9307a2 0x116022801100de 0x42033c4cf048d 0x1fc11b406f8b22) (w 0x1be1e8835b00de 0x1f407582b70061 0x152414182f7008a 0x1bc1ad83d1046e)) (q (w 0x6ac07540318b1e 0x2d243ec888900d2 0x11406880d30dd2 0xc62c980310aee) (w 0x1c24081750089 0x1a60348010800f 0x1fa426e84490e91 0x132c02b8031008a)))))) (q (q (q (q (q (w 0x2254140816a80af 0xbdc27c85a30022 0x1f9401887e909ba 0x1c02b8045000e) (w 0x1162d087d28063 0x1c04380070062 0xc61018010800f 0x15e2648427091d)) (q (w 0x149c2ef861d0701 0x154457a8a8280df 0x198c32589991256 0x19bc2ea8639069a) (w 0xeb40db88ee80ff 0x21e07185830b0a 0x214c16583ad0955 0x38c04380b5066e))) (q (q (w 0x22c2043c6390baa 0x131c112408b833a 0x89c11f87b4811f 0x4541b3803b06c6) (w 0x24605f83210236 0x1cac084808d0e51 0x93c173408d82da 0x147c1ab808d0586)) (q (w 0x1cac31e81610532 0x2360b2832f02da 0x634006816510f5 0x1caa046c08d0a3e) (w 0x23404bc16d02ca 0x4384408d865e 0x29b445e40ad8e16 0x19b457840e982ce)))) (q (q (q (w 0x3b61cc846481d7 0x23ac078c3130369 0x13c40788b4681e7 0x18ec07b8c6a81e3) (w 0x406236811281f7 0x136a052c4c90149 0x149c1174109857a 0x35e26280d68223)) (q (w 0x1802089c4c70631 0xd2c13a41158c62 0x4a614c830c8243 0x84a09fc4c905b5) (w 0x18c402041538c76 0x55e26481bc8083 0x6020aec5ad1295 0xc8c0d74167857a))) (q (q (w 0x20e31c808282d7 0x120bac6390949 0x2a9c26c4005832e 0x60613b801082f3) (w 0x420c1c27b0021 0x36c008418d834a 0x63e141801081b7 0x420cbc2ef0021)) (q (w 0xa14008419d857e 0x6960f780108347 0x420d5c2710021 0x1dc00841af83e6) (w 0x1ee03d801080ef 0x4203ec07d0021 0x1b4008407180e2 0x6a60d4801080db))))) (q (q (q (q (w 0x420d8c2f30021 0x71400841b385d6 0x6f60e38010836b 0x420e2c1c90021) (w 0x73400841c7839e 0x69e0d380108393 0x420d6c1ad0021 0x7e4008407580ea)) (q (w 0x72e0e58010839b 0x420e7c2c10021 0x7f400841d383fe 0x7be102801083bb) (w 0x75a008c2010021 0x7840ed41d783c2 0x131408083e083b7 0x7ce2dd89d683c3))) (q (q (w 0x7e615e812f0ae1 0x1bac1c9838d130e 0x1ba40f8873c83f7 0xe4c0fd85a70b2a) (w 0x63c0f741fb83aa 0x7fe03e83e683fb 0xe4423442018992 0xe3c37482010e46)) (q (w 0x23c4283863b071a 0x11041f280590dd6 0x10040f08a830a7a 0xe3c37483f507f6) (w 0x1ec5054203871a 0x5c462a8202840b 0x8043918205002e 0xe3437481e11506)))) (q (q (q (w 0x10041fa838f03aa 0x2dcc00b417187f6 0x22dc10284410eae 0x164c374807d07ca) (w 0x1bac0ea838f071a 0x5f60be8afe802f 0x5a049c6390125 0xe3c049873d0b2a)) (q (w 0x75a00bc1d50726 0x166c0b84093849a 0xe5c1948b4682e3 0x8060fd86e683c3) (w 0x7c437442038b1a 0x1cf41c981d50b3e 0x1b9a100c2010406 0xe3c2c1417182e2))) (q (q (w 0x80e1c981d50baa 0x5c60fd820102e1 0x234413584f505c9 0x2433e86850d62) (w 0x3b438a80c30166 0x2afc11f81730646 0x2ce31c82028013 0x1c8c00083250ead)) (q (w 0x1bac0b886fb002e 0xa640d98a44802f 0x3b605785548187 0x14e20b8c4e71071) (w 0x45c39e41fb8102 0xe340ea81f90b2a 0x1cf208bc0170726 0x45c373858d0166)))))))) (q (q (q (q (q (q (w 0x7560cb81fc822f 0x7f60d8807d0061 0x220416b818d0061 0x2d8a100c0750cbe) (w 0x242101c6430362 0x24605f83211266 0x12f2102c1cb022d 0xde2103c4c307ba)) (q (w 0x6ac10e4213833a 0xc8c3e642178306 0x89603e83e88433 0x89e0e4819712c1) (w 0x2d9c09c80f9022d 0x4e403481168273 0x7760c681dc8273 0x76a117c0ef022d))) (q (q (w 0xa8453b886d06aa 0x1f40358117084e 0x1ae07e813700e6 0x1f42039c1c90405) (w 0x241c3fe4203866e 0x8de2d1859d100a 0x71e1df81c70b11 0x34c08e86270085)) (q (w 0xbe01782b901be 0x10e07c81cb0fbd 0xc207cc48b10cd 0x7ba11dc24517ce) (w 0x91e16e82e307ee 0xa7c16e81b50439 0x912124c8d71102 0x4bc274424f8306)))) (q (q (q (w 0x45c0778b1084c7 0x2892133c06900e2 0x21645fe859d0392 0xa640a782bd0ffa) (w 0x1dc098414f85da 0x96438680d9039e 0xd840b0816913fa 0xcec194816986c6)) (q (w 0x1f920a7c14f0f22 0x1bc2135c0af12de 0x5a2136c10d058a 0xc4c13687910676) (w 0x2e820a7c26b029e 0xd844e981bf0116 0xcec14781e30082 0x7240f7408b8c5e))) (q (q (w 0x72c50b824882d3 0x9140f781a7035a 0x5a43ff858d0ffa 0x95c12d870d00ee) (w 0x1c409841bf8362 0xa3415083ff022e 0x3d416e88470396 0x231c1b08161066e)) (q (w 0x4c619181b1037e 0x2f8455c88f91505 0x20143eb855f0baa 0x16542d185a70ffe) (w 0x64c61c8ba2837f 0xcdc46387fd037e 0x16743d3832306c2 0x1e4431e813104b2))))) (q (q (q (q (w 0x1e9c0a783230116 0x1f92098c8010f7e 0x4c40a7c007124e 0x6fe15087f88263) (w 0x45c0c0807103b9 0x189431382a10cae 0x89c02181c90c26 0xc6c1484043806e)) (q (w 0x12a421784a683bb 0x7242f0857483c7 0x10e31c8043044e 0x9220dfc0ef037d) (w 0x9140d381ad045e 0x21642c987d700fa 0x6c40e481cb0ffe 0x69c13381ee834f))) (q (q (w 0x4ea0d3c63d0362 0x1f5c08b89e104d6 0x1a403e80710326 0x53c3d381ef03a6) (w 0x1ffc58187fc835b 0x1f43eb85930b36 0x73c4f081930022 0x1e440a787a7035a)) (q (w 0x4ec3eb41ad834e 0x1a403e8071022e 0x1274266413b84d6 0x12542b2865a845f) (w 0xf4442184030902 0x1ff409b8329045e 0x9ac0d4812f145a 0x1e9c122819313c2)))) (q (q (q (w 0x98459e4137829e 0x45415580e70d12 0x4ec3868323051e 0x20043df813700ee) (w 0x53c3d381b71312 0x1e40a181f6826f 0x45415580e70d12 0x73c191828f0432)) (q (w 0x6b40db8989026e 0x20043df81a70f22 0x1e60a787a70c5e 0x1c340a78b3d0f4d) (w 0x18f409540e784ae 0x1e40d180e68257 0x654153855c80f3 0x87c4628b2c81cf))) (q (q (w 0x202c3c8815d03a2 0x1ffc32880e713c2 0x14107836081cf 0x5f42fb819503d2) (w 0x13ec251850701ce 0x2c0c48388eb075a 0x1ff43ff80e50baa 0x120405d859d0b2a)) (q (w 0x4c440083230fca 0x1e9c31780790bd2 0x93447c4005829e 0xc740eb8ab71506) (w 0x2c0c006855f18a6 0x1f5c15e86390baa 0x16542d387fd0ffe 0x14072c0790b3a)))))) (q (q (q (q (q (w 0x664209815c800b 0x207c0b5890303ba 0x1407283230566 0x1e9c09885e900f2) (w 0x39660d8005829e 0x202c4f0820f0f65 0x5f42f5817d0b7e 0x1440281311002)) (q (w 0x912073c14f0f4e 0x1dc12b87910362 0x1440282690e1a 0x6ea09bc14f0f4e) (w 0x67c34b82e10082 0x4dc14782190046 0xc8c40087bf0442 0x39c0c9814f0f4e))) (q (q (w 0x50c13c404181ca 0x200414782190046 0x39407383230262 0x1044638005100a) (w 0x1992073c14f0f4e 0x84431081c91242 0x3d4124886d05ba 0x39c3c8863d0362)) (q (w 0x39402087b3066e 0x53c00286750f4e 0xaf411c856c8083 0x4bc0e782b9076e) (w 0x92c12881d281cb 0x3941ac821d0cc6 0xb1c2a183b7019e 0x19d409781cf0a8a)))) (q (q (q (w 0xaf40a7826b000a 0x20142d187fd0082 0x144028597000a 0x1061238030800b) (w 0x33e16f883703a5 0x4ac40b805103b5 0x4840c78a4d04fe 0x4a2072c34906f2)) (q (w 0x39e12e80a7036a 0x137a072c19701c9 0x122463d80fd0796 0x36c1a140f58a42) (w 0x1b40e581d48253 0x4de2ea81c68263 0x12410e80db0489 0x36c0e94049837a))) (q (q (w 0x49609282488277 0x17f20a1c1c50bb1 0x15ba0a7c5c70306 0x48c11d415d825e) (w 0xe8428180f5161e 0xef44338b13141a 0x18ec28b822500fa 0x3d62d9846d098a)) (q (w 0x2ec4091c8c10591 0x674084416b8baa 0x17840c0821c8213 0x1994333837d0c9a) (w 0x6260c483ae8303 0x44c0c5834d02dd 0x1240e9408f811e 0x4c00781168093))))) (q (q (q (q (w 0x24ac22e800f802a 0x17540c8818f0aa2 0x10c406d8bc08027 0x560c780e70426) (w 0x5e0348071002d 0x1a611882350489 0x44e123818d0409 0x94a09ec3370279)) (q (w 0x4e2068c0ef01a2 0x4e614c81cf0662 0x94c0aa80d30409 0x1c7a0aac1cf01a2) (w 0x1e443c5879b01d2 0x5be434836281d3 0x6cc0e5810b0765 0x1600287f08217))) (q (q (w 0x5b4042c0850a71 0x2a9c0cac4f1031b 0x67e06087208333 0x229a0d1c0c10e65) (w 0x12e2062c0c5073a 0x199c30f86150606 0x7ea0d3c63b0cca 0x13c404241ad89e2)) (q (w 0x4e20dacaa7010b 0x554068811f023a 0x3460d882bd04c6 0x59c15c83950815) (w 0x17bc4fc411d825e 0x27c30e815306b2 0x27e29581f902ba 0x275c07883d70069)))) (q (q (q (w 0x96c11e82cd051a 0x152c357833b06ca 0x2f6c54e853d085a 0x27bc4fb89fb0a72) (w 0x2a40fd403589e2 0x47e0b687b709f2 0x164c3d541398332 0x47209cc1390f42)) (q (w 0x13c40d9805d01da 0x4762c6838a81db 0x5563ff85930fad 0x6c41ba41398272) (w 0x660e7801882bb 0x574313816102dd 0x131c0d880fd02b2 0x2bc07b8aee82b3))) (q (q (w 0x5c0ac878d0f9a 0x18ec28b85b3098e 0x576299800e82b3 0x2c220b3c66d029a) (w 0x4bc030800f08ba 0xca418440618cda 0x19b406a815282df 0x1fca06ac1391692)) (w 0x6600080190b36 0x6439484550611 0x44c380d50faa 0x198272))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100207189),(1,131954348261448),(2,123159664861280),(3,12953264180),(4,10231693538302037440693389816125872953600130621446),(5,40878426359450087310965444868456882228),(6,127008962437172),(7,14631420108),(8,792724804889280552),(9,9445818460258180800552),(10,633899658055117582038206939176),(11,689131016530862120),(12,1035937878343589928),(13,34156065528224354574475284),(15,1013416031312281672),(20,1085473625417711668),(21,1771072099552969424901),(23,334878394885607737343196945078344387600436),(24,828753601908244520),(25,123709421002838),(26,332142841682351193142069721663229743497248),(27,106115288473640),(28,132506252288153),(30,47832446869511),(31,504453191883726920),(32,74355727132368820700774440),(33,1040437629076840488),(34,13422698580),(35,69823509836049005923197063),(36,56221839806623085169639464),(39,117655261069376),(43,69823399088004176815374468),(45,262463238002880242657853120534),(46,1031427681042202664),(47,382828510462550021),(48,72846230253996941488062504),(50,16107995220),(51,594276508267661589860888797236),(52,1067454278367510568),(53,65289927264466362994729108),(54,110510113611816),(55,1085494518219399361),(56,84121834528808),(57,8523364136590958075944),(58,110510113595432),(59,84122371432488),(60,8892339533963617558568),(61,110510650499112),(62,110511187370024),(63,1085494518823264352),(64,29319956421396216265801760),(65,8523413693230765883526),(66,436895897528836128),(67,72846304027407455890104345),(68,6509994004),(69,262469584900340221157644345391),(70,100609676443681),(71,77380107932946871176667289),(72,3911007016939516330009),(73,860287595594170409),(75,123155503390753),(79,8892362086053325471784),(80,302085178200289716716184338501),(81,1153054009651175600),(82,118211393167513),(83,106115557081140),(84,12885590077),(85,1085494519158644788),(86,123709420601360),(89,127003392000132),(90,130857119236286),(91,436896996302168104),(92,1031432077813973052),(96,3911146639523953696793),(97,118209781334056),(98,802215371960107053033738936341),(100,833201118925619224),(103,609123627862609962203474067496),(104,1031424930249867304),(105,84122639835188),(107,1153045214095024288),(109,95118829191208),(110,9003096602489420095689),(111,9002857885867223318580),(114,633899657944387578000385171496),(115,9076667382909312073768),(116,8855446071660493602870),(117,8892344074404938571984),(118,8449432997822802067496),(120,73751042776026291164971060),(121,73751042776023542385901620),(122,40047658884369249318407331255319470120),(124,968389931851899012),(125,118211594469529),(127,7932969247588528324744),(128,123709689569481),(129,869295340913229876),(130,74357940935334443680751763),(132,8449478078355202277416),(133,968374534258720808),(136,1040450275608486089),(137,4989928379747507508227386628964392),(138,30240126844950),(139,9798992004),(142,2150190453282538959488220794232836),(143,105559626514497),(144,1085473625686343855),(145,77380513806359636959953073),(146,65591014940166058457374760),(147,831929559901807482548550631440),(148,869299742516346920),(149,842274297670369446),(151,125905154768936),(152,8892235973168259457064),(153,7969682573058819367045),(154,62128917282833),(155,1085494517279285288),(157,6789194547778428502056),(158,828762946816958515),(159,72543482182154136499462196),(161,9076883578784056729640),(162,51130982113313),(164,51131653275669),(165,9002839868169239298100),(166,132506252337342),(167,9445818459157528158248),(169,140753663353004),(170,126458871218272),(171,72544072541028086879649945),(172,557138003086307434684723142696),(173,6174449689),(174,1153056758363160766),(179,1108018014585454782),(180,8523224525002375233576),(181,9445863501752415559888),(183,5704785945),(184,267427088598958166599828865090),(186,619039843300095640392799936662),(187,17614299412918671678784970247237074969),(188,3172948079714691497988),(190,59377990410276),(192,5192905994857813342038502883459112),(193,132503030833192),(194,262471096758663081733174534164),(196,9445746381770670088244),(197,131956026753228),(198,53332488503361),(199,132504104607784),(200,132506655138011),(202,53332018741313),(203,106115288719400),(204,6510256193),(205,62129185398829),(206,106115287646248),(207,475414918177878020993856307255),(208,10773348927599370608644),(209,594257162170675995263678038071),(210,97317987590184),(211,77379738957528052537032894),(212,90718635196456),(213,132503030849576),(214,3579051192556225789984),(215,101716705206312),(216,101717107744808),(217,101717106917416),(218,53332018733088),(223,106115154256019),(224,463918594066161671),(225,7181353014),(226,127005338427432),(228,127005875298344),(230,101716705189928),(231,101715093651496),(233,828759099600830504),(236,490939092184629273),(240,454916894383218753),(241,531472590289100822),(247,828759099600601128),(248,1085494518957662409),(249,15905554483),(250,8523260553794293334068),(251,35737685041184),(252,1031448572635545640),(254,7416415367633520762920),(255,7969898772232433508392),(256,571993285329101379098058465320),(257,9224412491528900444223),(259,74357129229057803381416086),(262,118761685827737),(265,77378373754336014173110312),(266,436884902143983641),(267,132503634845736),(268,35737819324436),(269,15089860038491833032708),(270,12483674284),(273,6174416941),(274,7969930299079226761256),(275,1040437629077045288),(276,50581092057133),(283,1040454672513237033),(285,69520023849405603923410984),(288,46183850950681),(290,828759099466383400),(292,828762948294066216),(295,8892159400978202820648),(298,131957436235919),(305,8449437548705657290792),(316,18777495603679026853215480240188727300),(324,6510092336),(329,596759038729724023150615117876),(332,12282388532),(333,12550823988),(334,12013690932),(337,140753462059223),(341,262473816915472123455556984870),(343,8523251547150365327526),(344,414364154623983636),(348,846777896022474804),(349,9002857882567748780084),(350,16443547700),(361,105007051751446),(362,5704785940),(372,633898146196754203359212470408),(382,9002857885867558862900),(391,277326377230047099992343412756),(392,1040455223679312073),(394,132506654875831),(395,1819512527936528430),(398,9003096601389707141321),(403,901254202544546668358113001492),(405,262468980252917933260457435157),(407,12282175540),(416,1085494518890438832),(425,1013429777288773836),(428,1564844),(445,277328795303105814277285838852),(450,262473514794756239832910438404),(451,72544072572557683256926340),(452,33853944789817235360546820),(453,2150183025642303247206571399487492),(456,116008275722372),(461,262469585601320996808448745492),(462,11953940561512800755716),(467,112163609419908),(474,12027736546106405347334),(484,15436791927),(487,1035945575865442438),(489,1031377646686576693),(495,1751935443647545390),(504,130298302603284),(508,1080948030725079092),(519,33853502000405471316860981),(530,8302034751047588905101),(540,9003051565391755378821),(547,8302016736648811298949),(550,6509994009),(554,117660629778493),(556,1085487370991116421),(560,118210453495860),(570,12012920857),(577,7379346194011798052886),(582,4362412049),(591,2150145892881106406623418683408388),(608,126458938441830),(616,9445746397715736690895),(618,53332153114692),(619,53329870921750),(638,4362584112),(642,53332622876737),(646,9076622334260735811609),(652,8892330547110898663476),(664,9113723006690698494004),(665,140753998930110),(666,1031448572971753524),(677,8275500448898905409603325349347372),(680,1085494517749522608),(685,7248502869),(701,137454457438383),(727,391843407506776071),(730,3910998008641085620268),(740,9445818445962918887597),(743,131957301805228),(747,16174932161),(751,127008761372879),(761,292766964148019217),(820,69823399128566814393819289),(827,178283314408939000453610389508),(828,53332018872340),(829,1751958533056086060),(831,436895898468360217),(839,5704917069),(846,3350821),(848,123314603042289926527393858),(854,1819512527466643500),(855,1842030525603495980),(864,3219781),(865,3252549),(866,12819341487),(869,3285319),(875,3318097),(877,3318111),(908,436900847075958805),(927,132506654974145),(928,8892371097102147199126),(929,8449622213886123122823),(930,132506453811407),(947,747659117976141924),(988,74357461319926946728435737),(996,9445818464106740195533),(998,32989040254996),(1000,9224412491528900444350),(1004,15436906696),(1006,2150098843603716459575852614696964),(1014,97311141625888),(1025,14647106643980540108804),(1027,16108011748),(1036,131956831862838),(1037,59379802611780),(1038,130857387319462),(1043,53332153114644),(1045,118761685926041),(1049,8302007711854148894856),(1052,32040039506532928642973762),(1056,1153054011261960364),(1060,15436906537),(1063,1823994134646661126),(1068,126459139850336),(1071,30240126828564),(1072,262470492037476332793191841836),(1077,1153027619828400281),(1081,833250047327371304),(1082,972890232944377992),(1083,1013430876867469457),(1085,131956697399320),(1088,12819292332),(1090,725163659089313856),(1094,1013428677844189334),(1095,67103352950426848959185046),(1096,292764215503224854),(1101,30225949719762040749342724),(1107,6107603012),(1108,9003092097790079762628),(1110,32989040255012),(1112,531458844581601318),(1117,1080989267109191734),(1119,77380144857956366622785709),(1122,16845750444),(1123,35737685065760),(1128,1783476034336047136),(1140,6174695484),(1141,50583239688252),(1142,126457260458038),(1144,53332622876704),(1146,391858252256043033),(1148,135255903920318),(1155,132506655170758),(1156,135255903944891),(1159,14905446628856175190060),(1166,1085491219684073617),(1170,4362469401),(1173,1153054011731583152),(1183,137455464095937),(1190,382836208453361669),(1193,67077793423420),(1200,869295895434641574),(1202,1040455223410835657),(1205,15436677161),(1219,696373),(1220,47832447107091),(1221,16107995177),(1229,8892344072204908544136),(1233,13429734148748914237484),(1235,131956697645110),(1237,1153058960070918207),(1238,16107765801),(1239,16107995336),(1245,1040457421293019302),(1247,9445863491304303337649),(1252,436895897998401561),(1259,7248511027),(1266,7248240693),(1267,53332018855968),(1269,831929559901807477600748306448),(1270,3910998008641286946860),(1271,876636),(1275,6174548027),(1277,6510256195),(1281,1085494518689046718),(1286,108312969494662),(1293,120411020517574),(1294,4362469408),(1296,1026874047126118425),(1297,4353918040736906272806),(1306,1085489570416959660),(1312,9445840982105011241158),(1325,59380138156052),(1330,126459139506230),(1334,100062068449334),(1335,9445818459157327061168),(1339,968375087236694163),(1344,8781690611767021191318),(1352,423386199433338905),(1356,9445818463006959935664),(1358,50581897322528),(1363,67),(1364,53327991848980),(1366,53332018757657),(1367,1153054010657718447),(1370,77380144799411771899830473),(1372,127008761307337),(1374,1153058959735447774),(1378,35737685082132),(1379,1153058959735447742),(1384,67076719550524),(1386,262474118076930293647676858374),(1388,549710667369995835210221011076),(1391,67076048461901),(1404,1071983719337238694),(1405,131957301805245),(1407,35737685082148),(1409,132506655170726),(1410,122602056712224),(1411,53330676531260),(1414,1108005919353659542),(1436,8523251547150365376678),(1439,132506654916774),(1441,123709488111800),(1443,53332018757692),(1444,16108011720),(1446,1099008066954502340),(1447,32040076422541273087926338),(1449,4362584089),(1452,1085494519158989001),(1454,35735805804564),(1462,9003042556543166087317),(1463,50583239294995),(1467,1153058959534121150),(1469,7248453692),(1472,1040432681274720422),(1475,391858251249393671),(1481,1080947480969519125),(1485,1153054010657661100),(1487,819738700769837077),(1491,391859901523484697),(1496,1085494518890496176),(1499,122609238278208),(1505,508942495712141344),(1509,3691421721),(1514,1008889885857849365),(1517,53332018831392),(1519,1035911484024725525),(1520,1085493418036633764),(1526,3910998008641286930471),(1534,131956697989216),(1545,29140413947945),(1551,30226134187202777844858884),(1559,122601385541654),(1560,391843406298685448),(1561,9445818464105330630839),(1562,2292174748450641606618551584735238),(1565,125357211066432),(1567,131956831617048),(1568,126459139588160),(1570,126457260212248),(1571,131956831944768),(1572,131956697727040),(1577,132506655170695),(1599,7583834129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080597 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3563e985930fd1 0xdc43540198032 0x2d24337818f0273 0x44c12241bb8032) (w 0x14ac0d341138492 0x19bc0dd84d3069a 0x2d0a0d3c0191692 0x69c00c8987033a)) (q (w 0x163c3f741a781aa 0x5c12241bb8fd2 0x23b415881bf0326 0x13c406680b7065a) (w 0x1e60c78079006e 0x3114063882702a9 0x2d242f4804f00f2 0x3540d3801906b6))) (q (q (w 0x42c987d280f3 0x6403c80330982 0x30c44764079834e 0x14c400a816100b2) (w 0x4bc15e8029048a 0x19bc02787d9188a 0xd6c5a485e9031e 0x1e40ce8007034e)) (q (w 0x8a418740158032 0x134407a4019851e 0x2ad4262846d0aae 0x2c1a03cc5170cda) (w 0x2bc1908ac5027a 0x13240d880fd00d6 0x33619087a280d7 0x231c58382210239)))) (q (q (q (w 0x1f34456802302da 0x1fac035878d019a 0x5cc048406b8f46 0x1edc3f5806b0e4e) (w 0x1fa400a87e50f46 0xc8c0ac406b930e 0x3364c381ba8123 0x3ac39384e302b5)) (q (w 0x1314066846d00f2 0x1ae00a898700d6 0x1f9403cc11f0f45 0x7340d2812a819b) (w 0xd4c5378be1042e 0x22045cd814d0a26 0x356236866d029e 0x86401c80bf0e4d))) (q (q (w 0x1f9c06680d50f1a 0x1fa42c7858d0fde 0x5403589870f46 0x1ae06d824e8073) (w 0x834415800b01f1 0x132431d80a501ee 0x54052c1cf0017 0x41c10340bf8072)) (q (w 0xa740fc8535022e 0x1cba06ac6250c4e 0xc4c3f640eb8182 0x4fc017824502c2) (w 0xbe03e84c9039e 0x614453802506f5 0x2f6c54e842d1072 0x3ca07ac67f11e2))))) (q (q (q (q (w 0x27c06a839509fe 0x18ec09782bd0a56 0x1c84064800a81e7 0x3541ca80f08017) (w 0x18ec09782bd013e 0x3561948b7a813f 0x34409787430475 0xb52078c1cf00fa)) (q (w 0x11545bd40f9973e 0x45e3f985bd020f 0x311c31d802f0029 0xe440382bd025e) (w 0x2f7c279801a805f 0x203c3e3802f187e 0x17a42c78c470ffe 0xbe295809e8037))) (q (q (w 0x29439580970109 0x2c01c8015154e 0x612005c039002a 0x13cc282853d085a) (w 0x201440a81731726 0x27a042c10d188e 0x29940b988f10a0e 0x3d204fc0150f22)) (q (w 0x2164404817309e2 0x29624e83d101e6 0x2164079c80f0181 0x27c05285630b1a) (w 0x91204fc015154e 0xd9c08d825700b2 0x1741318313015e 0x27a02cc1b3025e)))) (q (q (q (w 0x6c00580850186 0x23a433c409f8072 0xbc62040a589e2 0x2c042809f0f4e) (w 0x2e01c80150036 0x201c078816f187d 0x11b40a781528037 0x544586402f8cda)) (q (w 0x60c2e4850302ce 0x19b455a80d702a6 0x145c31d80390036 0x6e0058015098a) (w 0x6c620802f188d 0x2e2005c0150016 0xca400dc8eb072a 0xe4403812f09fe))) (q (q (w 0x23c42168176810b 0x5cc33f8481007e 0x1e5c3c8878f09e2 0x2e60b98034813f) (w 0xa6c06f83130035 0x73c12284f9042e 0xaf4097807d000a 0x1cac01a871e8187)) (q (w 0x1fc45ea839a806b 0xd404f80b91002 0x4bc15e80c3012e 0x17a41e483d10ac6) (w 0x13e40c64035954e 0xd6553803510b2 0x1cac1898aa70359 0x234068805d00b2)))))) (q (q (q (q (q (w 0x25c0da8858812f 0x540428035011a 0x37a01ac00b0072 0x85c0af85190616) (w 0x9140288359009a 0x8ec5db806b0062 0x30439080c900fa 0x3b43d6879d0f0a)) (q (w 0x311c09782bd17c2 0x5401a87a71882 0x13fc00d40358072 0x16343f9812f08aa) (w 0x2c01a80010982 0x6e066800b8072 0x109412a88f90a05 0x5fc43b809b0132))) (q (q (w 0x11bc26285170c76 0x95c384833700f6 0x5944928c7f06c6 0x6c05f87270152) (w 0x2c3d180150fde 0x1362c687e6806b 0x5401a801b005e 0x6ea017c00b0fd2)) (q (w 0x19c41940358016 0x8ea028c4cb02f6 0x132018c03100aa 0x132c1128031025e) (w 0x2c3f4801b08da 0x73c00a807d006a 0x6e01c832f0072 0x19dc48783170be5)))) (q (q (q (w 0x213c448811900b6 0x5945ae80b1017a 0xf443c680e30382 0x1f8c3db87eb0f46) (w 0x13404680588063 0x6c39380310e4e 0x2c3d187e9005e 0xca005c0150072)) (q (w 0x3cc3ff401b8002 0x2a9c2c78819187e 0x1c00a83d10006 0x1184017c00b130e) (w 0x6745a1800b130e 0x172018c00b130e 0x261c017863d01ce 0x201c00580310036))) (q (q (w 0xbc2c787e8805f 0x541e8800b0006 0x1c9c07184d6805f 0xce22687268063) (w 0x9140e9806d03bd 0x3a01ac18f0242 0xd340a985330b92 0x5431d866f0146)) (q (w 0xe6005802f031e 0x1f40df80fd0225 0x7fa026c1970c7a 0x9145068233024a) (w 0xdfc098807d037e 0x65c0c7866f0692 0x1f8c09c803080ab 0x19bc0c787e50072))))) (q (q (q (q (w 0x261c3c6800b005e 0x61c174899a8063 0x1c9a01cc07d0996 0xc401c80599796) (w 0xbc33780150f1a 0x152018c9870016 0x1134393804d079e 0x4c400f80e50fca)) (q (w 0xf444c380310c7a 0x540c780a30bd2 0x7e005802f0cde 0x63c10981290069) (w 0x17a4081819d0cde 0x1494007403187a2 0x1b142ee8aaf1256 0xc433780a3014e))) (q (q (w 0x2c017801f031e 0x188c07d400b802a 0x1caa00ac5df0782 0x7242864005800a) (w 0x223a00fc00b0c72 0xbe26380fd0362 0x286c08888750315 0xc61dd807d0992)) (q (w 0x7bc1168881055d 0x72403e81b103fa 0x122c0238390806b 0xeec4b2888d088e) (w 0x116201cc4c50622 0x132433480571436 0x175457c813700fa 0x11e0f886230776)))) (q (q (q (w 0xd3c00b821702d1 0x6c45408b3901de 0x5e2ea81c9103a 0x5ac2ef8467001d) (w 0x19b428b8abd0c3a 0x1bc007404d8322 0x1562ea866f0546 0x15e3388013011d)) (q (w 0x1e2c02dc59b0f25 0x19e14c807280bb 0x2db420f8afb0571 0x4bc15e856d0ae2) (w 0x19c02e806f8abe 0x5bc3d3405d839e 0x6cc0e48b8080e7 0x174074807b8532))) (q (q (w 0x206a02ec9870016 0x15b42b885bb072a 0x2162af812f057a 0x1114225817111e1) (w 0x29b404288bb0a7a 0x1e143c8871f02e6 0x23e0e18aa70f36 0x42c59c82010165)) (q (w 0xa640d981c914ee 0x2c02e8031011e 0x52a02ec49d130e 0x50c5b6821d0536) (w 0x157c055812f057a 0x19c3c5805b011f 0x17431c81cf008e 0x16a033c00b130e))))))) (q (q (q (q (q (q (w 0x1e443c58a6d010a 0x6a406782fc80b7 0x42c2c280b30c1e 0xa640d981c914ee) (w 0x1f4419b8b52812f 0x7c430e88f10a0e 0x1e4438f805b02e6 0x175403380970f0a)) (q (w 0x261c005863900ba 0x2024060872c80b7 0x1b403a80b280bb 0x1b0c35080c480cf) (w 0x2344357818510c2 0x2f0c5ed8a9d088a 0x2a9c43d81730cfe 0x68c27889ef13ee))) (q (q (w 0x2144d783d10062 0x2a9c4c3800b13de 0x2143d4406d89e2 0x67a03ac4f10b32) (w 0x1ec403a87a10062 0x261c005806d0f5a 0x212036c05b154e 0x1d64c3800b09fe)) (q (w 0x1b440285a10fad 0x26631c8a40812f 0x25c01880730e55 0x15ea018c00b00da) (w 0x1b631c81430c3a 0x14e415c83130101 0x1c456c816d025a 0x87406d806b0092)))) (q (q (q (w 0x54484806d042e 0x2a9c0e780f70a56 0x5631c85d509e2 0x12639281e10e59) (w 0x6ac10a88c50405 0x16ec2fc82570306 0x141c21688390ab6 0x19fc29c8bdb0882)) (q (w 0x27bc2ea8aa702e6 0x54024406d89e2 0xb4a00ac4f1010a 0x14ac3a080b501b2) (w 0x12657c81f1036e 0x175424e806d002a 0x1e840428c3a802b 0x67a038c4f100db))) (q (q (w 0x543d68071008e 0xc402d8aa7130e 0x7140f740158016 0x166c3fe40478356) (w 0x12400a87d700ea 0x2c02d80310baa 0x6540428c48802b 0x261c00584f1154e)) (q (w 0x23d45a787b88063 0x2143c884eb09f6 0x12045fe855f001a 0x1efc40087f1000a) (w 0x261c00586390062 0x4140594031802a 0x10e40a18ab9043a 0x2ac09782bd01ba))))) (q (q (q (q (w 0x12609b86390abe 0x196a02dc5071211 0x135441385650e32 0x175402d87a909e2) (w 0x1ac023821d0c72 0x67c02481cf00fa 0x1e9403d878500da 0x13c40cc879d0f5a)) (q (w 0xc400a89870016 0x2a442838086808f 0x14317807b0f22 0x5401880470fe2) (w 0x89a00ac9870016 0x67403740318532 0x261c00a89af008f 0x24ac02a405b8016))) (q (q (w 0x1ae0c7866f0baa 0x424034829d00cd 0x15b42b8841f0b9e 0x6742af812f057a) (w 0x19c02e89a680cf 0x16c1e880030b2e 0x540188aa7000e 0x11a018c00b130e)) (q (w 0x2c0188bfd00ce 0x279a018c015130e 0xa42a881610882 0x674018818f00fe) (w 0x564c3800b002a 0xb4034887301f1 0x1e1420f85cf074e 0x4bc15e856d0ae2)))) (q (q (q (w 0x5401c855f001a 0x352018c00b130e 0xc403d87851176 0x5d2018c00b130e) (w 0xb34168833701b2 0xa343108627036e 0xe9c01682bb0022 0x107c2e782310472)) (q (w 0xaf42b6857116da 0x18c4005855f025e 0xb60b787328023 0xc40088039135d) (w 0x261c00585170072 0x1ec0054011802a 0x1fec03a81168063 0x4600a80010022))) (q (q (w 0x18402481af011d 0x11e0c886391606 0x17d42dd8001020d 0x1d14007866d08ce) (w 0x17540c8804d008e 0x544c3800b0022 0x6745a1801a8023 0x464c380150022)) (q (w 0x1dc07f4015819a 0x4d40448709015e 0xdc3f787e509f2 0x1f8a00dc011002a) (w 0x10c3c6801b016e 0x5400887e50016 0x6e00887e50066 0x2c00d806b0029)))))) (q (q (q (q (q (w 0x2d40708c2e802b 0xd8c0fb83370012 0xeb40b988c70646 0x2cfc2c287270fce) (w 0x72400b87a31606 0x1edc3f58639062a 0x6c2ea85e90fca 0x4400a87e30016)) (q (w 0x1f8c05b87e48013 0x44004878d002a 0x5628b802e8013 0x20c02580530081) (w 0x72431c855f1376 0x5c2cc87e6802f 0x6c401a87d3002a 0x72400887ef0012))) (q (q (w 0x7c39340158016 0x258200bc011002a 0x5c3d1819708ea 0x2c0e480150e4e) (w 0x2443d140158022 0x24008800b00ae 0x180c5c38ad4802f 0x66c4a982ab13ca)) (q (w 0xe2a00dc3230b7a 0x9e40a4814503ee 0x22c3f782190046 0x1edc3f187eb0646) (w 0x22c00d828f15fe 0x1edc3f585770646 0x60200dc7e30fde 0xd3449f886b137e)))) (q (q (q (w 0xdc33886390a3e 0x5c00d87a3110a 0x1e34004852f0016 0x1e3402c8011002a) (w 0x22fa00ac011002a 0x24244208099042e 0x6442ea86390a3e 0x2400a80178cda)) (q (w 0xd6c03c40098016 0x6e00880158fca 0x1fba00fc0090061 0x19c0324023808a) (w 0x2c00d87a30046 0x8a017c0090022 0x44005802f0072 0x8e00880228063))) (q (q (w 0xce0e7807d00a1 0xcec08c803d1869 0x1c9c071824102ca 0x1edc3f580230066) (w 0x1e3401787ef0012 0x4401887e3003e 0x19c2cb87e68047 0xc43f180e30906)) (q (w 0x1c9c0c4870902c6 0x1e8c003819d0ce2 0xbc00f878d0046 0x24008800b0fde) (w 0x1ac02680cc803f 0x8e008800b003e 0xd3c44082170275 0xa640d981c91672))))) (q (q (q (q (w 0x7c00b801a805f 0x2c1404340178016 0x4c0b084410fca 0x19bc39380290aa2) (w 0x1e8c003819d031e 0x8c3f1862f002e 0x2400f802f0f1a 0x2dba004c0110016)) (q (w 0x1924568400b8176 0x3043cd40118636 0x5e2d180088027 0x6e00b898707f1) (w 0x7e40289c90fc1 0x121401d8c1f0a79 0x2aa408d84f3155a 0x7c1e88b930cf2))) (q (q (w 0x1ccc510805f0ac6 0x24402849d0036 0x5c3d8879b011a 0x1654409401b930e) (w 0x286c1d0818a803f 0xeec0888157070e 0x141c22089ad0992 0x13cc0b685050a7a)) (q (w 0x5c3d88805003e 0x1f3c00d81a30012 0x6e00b8805102a 0x1c39984610025) (w 0x1f3c4c388050036 0x4ca009c017102a 0x34c246871701ee 0x7c28b84c7070e)))) (q (q (q (w 0x240098017130e 0x4e00b87b1005a 0x5c00985a70005 0x86c36340038012) (w 0xe141ce850b03c6 0x209c4548025080e 0x1e6c01f8495072a 0x204c15e855f001a)) (q (w 0x169c2ce898b09e2 0x424088050b2a 0x5c40a87fb0c5e 0xe00489870006) (w 0x2400185a30fdd 0x1f5c5ac87fc8007 0x1e545ac87928027 0x23450e40178f16))) (q (q (w 0x7e18e800e8037 0x157c15e88f90772 0x1e4c31c85d5120e 0x169c2ce87950f16) (w 0x8e00180090b2a 0x6e4c383370036 0x16743ff800d0ff9 0x2d643d040298b2a)) (q (w 0x40c3d583150f52 0x16542d3859d002e 0xc2f48009130e 0x40c0fa87aa802f) (w 0x169c2ce89870046 0xc2f480090b2a 0x196a00dc01b066e 0xb62788b471346)))))))) (q (q (q (q (q (q (w 0x5e406380630031 0xbe005894d0076 0x169c20782a90031 0x1f7408a802f03da) (w 0xa3c008800b1826 0x13c44f78aa7129a 0x13c41938a5a8017 0xa5c04e82d08023)) (q (w 0x1a3c28785368033 0xe22017c39d07da 0x2945a3865b004a 0x254093403189e2) (w 0x1bd400881470282 0x68434d869d0dae 0x16742d384f103d6 0x296c1c4849a8067))) (q (q (w 0x43c0bc403589e2 0xe244eb40378076 0xdc24f82d1092a 0xcc0f680350032) (w 0x27bc5f685b50486 0xc4182800b09e2 0x2e31885a70b3a 0x19ec37780cb0021)) (q (w 0x9c01081ec8023 0x126c00e802a8033 0x2c00881b90032 0x13c44f78031060a) (w 0x1afa005c59d0b4e 0x196c208839d07be 0x16742d384f1168e 0x1b6c01740118012)))) (q (q (q (w 0xcf435a86bb0d82 0x44115855b1036 0x16742d3849d09e2 0x46104820b0012) (w 0x660528025168d 0x8ac52d80251035 0x127400580110032 0x6c00480030bd2)) (q (w 0x2f6a005c4f10512 0x275c2d7889b0282 0xc45f683891312 0x13c44f780030bd2) (w 0x1354012859d0b4e 0x16ba008c009104e 0x12a456f83b50c0a 0x1b2c401839d03c6))) (q (q (w 0x1ad435c86b70d82 0x441058209067a 0x16542d3859d004a 0x13c240882709aa) (w 0xc2f482890016 0x6c3188009154e 0x1fc45d380048017 0x1ff411b8b59075a)) (q (w 0x169c2ce87ff0fae 0x6600180090b2a 0xd02005c01b0016 0x19b42ea8ac70246) (w 0x192c00f401b88da 0x21244b5860d0c3a 0x18ec28b804d0cca 0xc0a6866d0012))))) (q (q (q (q (w 0x130400d87d4803b 0x242ca85a7003a 0x2c000801b8006 0x7627e800b866e) (w 0x7e5818c530125 0x3a010c34d0f55 0x7c01140278c96 0x261c08140238f26)) (q (w 0x169c2ca87950f56 0xae00185e90012 0x241c5638437004d 0x1e4c3378a030e7e) (w 0x191405040278f0a 0x128c283850b0fa2 0x13c426a8907075a 0x9c18a87a70f52))) (q (q (w 0x7c3c940278902 0xfc0138357005f 0x18bc004859d0b4e 0xc2f48017009e) (w 0x9e00e80178056 0xce456832b10bd 0x203c31888b103ca 0x1c07540358b2a)) (q (w 0x203c3d58035006f 0x2a9c00c85950016 0xe600e80270012 0x6dc0f287670065) (w 0x165400585e91162 0x9c31880090b3a 0x171402a40338006 0x17545ac82930f42)))) (q (q (q (w 0x2884003872c8077 0xc24e803b0f52 0x1e004859d0b4e 0x6dc5a681f30599) (w 0x57201dcb03057a 0x1cfc337834d0bae 0x13c41ca803b0f52 0xcc003804f09aa)) (q (w 0x6400e80390c72 0x17a401382c50c62 0x242ce800b0006 0x16541ab8794803b) (w 0x74000801b0012 0x1f540808c32804f 0x17540268191005e 0x242ce85a7004e))) (q (q (w 0x400d80030cda 0xd940104027803a 0x13044b580d702c2 0xc33685950016) (w 0x74000801b0012 0x13400f87f28017 0x6c01382c50016 0x242ce801d0002)) (q (w 0x110c2a5400b8006 0xd7c5ed853d13d6 0x1abc36b86ef005a 0x13c44fb86ad0cf6) (w 0x99412c825f13f6 0xac3ff880f0037 0x17a400485950b3a 0x1eaa00ec00b0006)))))) (q (q (q (q (w 0xd200fcaa7006e 0x18ec00f85211356 0x28c537800f0c96 0x212400d87ab0cde) (w 0x16542f4859d101e 0x25ac001800b04ae 0xe24511401f8012 0x209c26a8011004a)) (q (w 0x6c00f8011809e 0x6440784f10446 0x16542d3859d03ce 0x17a4004801d0c62) (w 0x8a00ec00b0006 0x7400183d3001a 0x6a006c0090b3a 0xc2f4800d1012))) (q (q (w 0x5c004800b0b3a 0x22c411f89ec801b 0x1c00840178c62 0x88c00d8031002e) (w 0x34162863113de 0x7400185e909e2 0x2c0f3859d0b4e 0x7640be40078012)) (q (w 0x1e443d380050052 0x1c00c807f0026 0x742d3859d03d2 0x1600580030012) (w 0xfc2003c5c71531 0x2ad454c8bdf09c6 0x13438887db123a 0x95c28b85950b4e)))) (q (q (q (w 0x99400280030cda 0x1302006c00b0012 0x2b423985951762 0xc0048265001a) (w 0x36002800b04ae 0x17a4006804d009d 0x4600280010006 0x25ac3d580071469)) (q (w 0x145c00885951092 0x4336800d009e 0x240058257000a 0x3a000c0030bd2) (w 0x175433681910f92 0x1f9c48383b9002a 0x169c2ce87e90fa6 0x400180090b2a))) (q (w 0x242ca87e8800b 0x1cfc00740078002 0xd345bb864b0bae 0x175400287a30cde) (w 0x8003000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h14 h15 h28 h44 h52 h58 h60 h62 h64 h79 h81 h106 h126 h127 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u116 := (R u52 Z2647 52)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080597 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4135,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1038 u116 116),(R u101 Z1898 101),(R u57 Z2922 57)⟩,⟨Z247,Z1225,(R u57 Z2067 57),Z3325⟩,⟨(R u79 Z551 79),(R Z1444 u124 124),(R (R (R Z2378 u78 78) u106 106) u126 126),Z3901⟩,⟨(R u79 Z813 79),Z1658,Z2640,Z4045⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1077 21),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨(R u65 Z434 65),(R u121 Z1277 121),Z2188,Z3501⟩,⟨Z596,(R u14 Z1512 14),(R u127 Z2420 127),Z3925⟩,⟨Z908,Z1751,(R u60 (R u52 Z2664 52) 60),Z4067⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),Z2011,(R u121 Z3040 121)⟩,⟨(R u14 Z472 14),Z1339,Z2221,Z3633⟩,⟨(R u14 Z683 14),Z1580,Z2466,(R Z3995 u106 106)⟩,⟨Z956,Z1808,(R u62 Z2770 62),Z4086⟩⟩,⟨⟨Z159,Z1196,Z2048,(R u127 Z3258 127)⟩,⟨Z521,Z1390,(R u101 Z2322 101),Z3755⟩,⟨Z777,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2537 u81 81),Z4026⟩,⟨Z989,(R Z1865 u116 116),(R u127 Z2850 127),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4142,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z298 u69 69) u78 78),Z1230,(R u121 Z2102 121),Z3351⟩,⟨(R u79 Z557 79),(R u85 Z1475 85),Z2383,(R Z3907 u106 106)⟩,⟨Z823,(R u37 (R u1 Z1677 1) 37),(R Z2645 u116 116),Z4052⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1083 21),Z1957,(R u121 Z2945 121)⟩,⟨(R u65 Z447 65),Z1305,(R (R Z2194 u44 44) u171 171),Z3521⟩,⟨Z600,(R u62 (R u14 Z1516 14) 62),(R u79 Z2426 79),Z3930⟩,⟨Z923,(R Z1762 u106 106),(R u52 Z2670 52),Z4071⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1158 85),Z2022,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u14 Z476 14),Z1358,Z2258,Z3645⟩,⟨(R u14 Z690 14),(R u127 Z1586 127),Z2475,Z4003⟩,⟨Z969,Z1813,Z2795,Z4090⟩⟩,⟨⟨Z175,Z1202,Z2052,(R u127 Z3262 127)⟩,⟨(R Z533 u15 15),Z1421,(R u14 Z2333 14),Z3774⟩,⟨(R u14 Z791 14),Z1635,Z2560,Z4030⟩,⟨(R u52 Z1002 52),(R Z1869 u116 116),Z2859,(R Z4117 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1911 37),(R u121 Z2933 121)⟩,⟨(R Z349 u69 69),(R u57 Z1242 57),Z2124,Z3424⟩,⟨Z576,Z1496,Z2409,Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R u52 Z2654 52),Z4056⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1106 85),(R u101 Z1985 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u14 Z460 14),(R (R Z1313 u58 58) u154 154),Z2203,Z3546⟩,⟨Z612,Z1537,Z2437,Z3935⟩,⟨Z927,Z1782,(R u37 (R u21 Z2720 21) 37),Z4075⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),Z2029,(R u62 Z3166 62)⟩,⟨Z488,(R (R Z1365 u28 28) u155 155),(R (R Z2273 u106 106) u124 124),Z3663⟩,⟨(R u79 Z756 79),(R u127 (R u79 Z1595 79) 127),Z2483,Z4018⟩,⟨Z980,Z1818,(R Z2804 u126 126),Z4096⟩⟩,⟨⟨Z181,Z1215,Z2056,(R u127 Z3300 127)⟩,⟨Z542,Z1426,(R u62 Z2341 62),Z3813⟩,⟨Z795,Z1647,(R Z2591 u116 116),Z4037⟩,⟨Z1017,(R u37 (R Z1888 u5 5) 37),Z2889,Z4124⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1068 85),(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨Z404,(R u121 Z1265 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3491⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u62 Z1504 62),(R u79 Z2415 79),Z3920⟩,⟨Z898,Z1729,(R u52 Z2659 52),Z4060⟩⟩,⟨⟨Z88,(R u85 Z1111 85),(R u101 Z1996 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u14 Z466 14),Z1335,Z2217,Z3610⟩,⟨Z616,Z1554,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3985⟩,⟨Z941,Z1797,(R u101 (R u85 Z2746 85) 101),(R Z4082 u106 106)⟩⟩,⟨⟨Z141,Z1187,Z2043,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z512,Z1376,(R u37 Z2290 37),Z3689⟩,⟨(R u79 Z773 79),(R u127 (R u79 Z1599 79) 127),Z2487,Z4022⟩,⟨(R Z984 u81 81),Z1831,Z2839,Z4106⟩⟩,⟨⟨Z185,Z1220,Z2061,Z3318⟩,⟨Z546,Z1434,(R u62 (R u14 Z2345 14) 62),Z3854⟩,⟨(R u79 Z809 79),Z1654,(R u52 Z2604 52),Z4041⟩,⟨Z1026,(R u101 Z1892 101),(R Z2908 u116 116),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1039 u116 116),(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨(R Z270 u5 5),Z1226,(R u57 Z2070 57),Z3326⟩,⟨Z554,(R Z1445 u124 124),(R (R (R Z2380 u78 78) u106 106) u126 126),Z3902⟩,⟨Z820,Z1659,(R Z2641 u116 116),Z4046⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1078 21),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨(R u65 Z437 65),(R u121 Z1280 121),(R (R Z2191 u44 44) u171 171),Z3505⟩,⟨Z597,(R u62 Z1513 62),(R u79 Z2421 79),Z3927⟩,⟨Z920,Z1754,(R u60 (R u52 Z2665 52) 60),(R Z4068 u106 106)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1143 21),Z2016,(R u121 Z3041 121)⟩,⟨Z473,Z1340,Z2222,Z3635⟩,⟨(R u14 Z684 14),(R u127 Z1583 127),Z2468,Z3997⟩,⟨Z959,Z1809,Z2776,Z4087⟩⟩,⟨⟨Z161,Z1197,Z2049,(R u127 Z3259 127)⟩,⟨Z522,Z1391,Z2329,Z3756⟩,⟨(R u14 Z788 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541,Z4027⟩,⟨Z990,Z1866,Z2851,(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4143,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R u121 Z2930 121)⟩,⟨(R u79 Z331 79),Z1231,(R u121 Z2106 121),Z3353⟩,⟨Z558,(R u85 Z1481 85),Z2387,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),Z2646,Z4053⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1085 21),(R u37 Z1959 37),(R u121 Z2981 121)⟩,⟨(R u65 Z450 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2195 u44 44) u171 171),Z3522⟩,⟨Z601,(R u62 Z1518 62),(R u127 (R u79 Z2427 79) 127),Z3931⟩,⟨Z924,(R Z1763 u106 106),Z2700,Z4072⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),Z2025,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u14 Z477 14),(R (R Z1362 u28 28) u155 155),Z2267,Z3647⟩,⟨(R (R u14 Z694 14) u142 142),(R u127 Z1588 127),Z2476,Z4006⟩,⟨Z970,Z1814,Z2798,Z4092⟩⟩,⟨⟨Z176,Z1205,Z2053,(R u127 Z3263 127)⟩,⟨(R Z534 u15 15),Z1422,(R u62 Z2335 62),Z3795⟩,⟨(R u14 Z792 14),Z1636,(R Z2588 u116 116),Z4034⟩,⟨(R u52 Z1005 52),(R Z1870 u116 116),(R u52 Z2872 52),(R Z4118 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u37 Z1913 37),(R u121 Z2934 121)⟩,⟨Z372,(R u57 Z1245 57),Z2135,Z3428⟩,⟨(R (R Z587 u44 44) u140 140),Z1500,(R u127 Z2411 127),Z3912⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R u60 (R u52 Z2655 52) 60),Z4057⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),(R u101 Z1986 101),(R u57 Z3013 57)⟩,⟨Z462,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2204,Z3606⟩,⟨Z613,(R (R Z1550 u78 78) u126 126),Z2439,Z3936⟩,⟨Z929,Z1785,(R u101 (R u85 Z2736 85) 101),Z4079⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1170 85),Z2031,(R u62 Z3178 62)⟩,⟨Z499,(R (R Z1366 u28 28) u155 155),(R (R Z2275 u106 106) u124 124),Z3665⟩,⟨(R u79 Z757 79),(R u79 Z1596 79),Z2484,Z4019⟩,⟨Z981,Z1822,Z2806,(R Z4103 u106 106)⟩⟩,⟨⟨Z182,Z1216,Z2057,Z3310⟩,⟨(R u79 Z543 79),Z1428,(R u14 Z2342 14),Z3816⟩,⟨Z796,Z1648,Z2592,Z4038⟩,⟨Z1020,(R u101 Z1889 101),Z2900,Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1073 85),(R u101 Z1935 101),(R u121 Z2938 121)⟩,⟨Z405,(R u121 Z1268 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3495⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u62 Z1507 62),(R u127 Z2416 127),Z3922⟩,⟨Z901,Z1732,(R u60 (R u52 Z2661 52) 60),Z4061⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),(R u101 Z1997 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z469,Z1336,Z2218,Z3611⟩,⟨Z617,Z1558,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3987⟩,⟨Z944,Z1799,Z2753,Z4083⟩⟩,⟨⟨Z146,Z1190,Z2044,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z515,Z1384,(R u101 Z2304 101),Z3694⟩,⟨(R u79 Z774 79),Z1606,(R u57 Z2490 57),(R Z4023 u106 106)⟩,⟨(R Z985 u81 81),Z1845,(R u127 Z2840 127),Z4107⟩⟩,⟨⟨Z186,Z1221,Z2062,Z3319⟩,⟨Z547,Z1437,(R u62 Z2346 62),Z3866⟩,⟨(R u79 Z810 79),Z1655,(R Z2620 u179 179),Z4042⟩,⟨Z1027,(R u101 Z1894 101),(R Z2910 u116 116),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4137,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1040 u116 116),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨Z289,Z1227,(R u57 Z2074 57),Z3327⟩,⟨(R u79 Z555 79),(R u21 Z1449 21),(R (R (R Z2381 u78 78) u106 106) u126 126),Z3905⟩,⟨Z821,(R u37 (R u1 Z1666 1) 37),(R Z2642 u116 116),Z4050⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1080 21),(R u101 Z1940 101),(R u121 Z2943 121)⟩,⟨(R u65 Z441 65),Z1288,(R (R Z2192 u44 44) u171 171),Z3517⟩,⟨Z598,(R u14 Z1514 14),(R u127 (R u79 Z2424 79) 127),Z3928⟩,⟨Z921,Z1757,(R u52 Z2666 52),Z4069⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1156 85),Z2019,Z3105⟩,⟨Z474,Z1341,Z2254,Z3639⟩,⟨(R u14 Z687 14),Z1584,Z2472,Z3999⟩,⟨Z967,Z1811,Z2791,Z4088⟩⟩,⟨⟨Z164,Z1199,Z2050,(R u127 Z3260 127)⟩,⟨Z528,Z1392,Z2330,Z3757⟩,⟨(R u14 Z789 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u52 Z2553 52),Z4028⟩,⟨(R u52 Z993 52),(R Z1867 u116 116),(R u127 Z2852 127),(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4144,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),(R u37 Z1909 37),(R u121 Z2931 121)⟩,⟨Z333,Z1235,(R u121 Z2109 121),Z3359⟩,⟨Z565,(R u85 Z1482 85),(R (R Z2406 u15 15) u63 63),Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R u60 (R u52 Z2649 52) 60),(R Z4054 u106 106)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1103 85),(R u37 Z1960 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z455,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2198,Z3524⟩,⟨Z606,(R u62 (R u14 Z1519 14) 62),(R u127 (R u79 Z2428 79) 127),Z3932⟩,⟨Z925,Z1765,(R u37 (R u21 Z2710 21) 37),Z4073⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),Z2026,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u14 Z478 14),(R (R Z1363 u28 28) u155 155),(R (R Z2270 u106 106) u124 124),Z3651⟩,⟨(R (R u14 Z695 14) u142 142),(R u127 (R u79 Z1589 79) 127),Z2477,Z4009⟩,⟨Z971,Z1815,(R Z2801 u126 126),Z4093⟩⟩,⟨⟨Z177,Z1213,Z2054,(R u127 Z3298 127)⟩,⟨(R u79 Z539 79),Z1423,(R u14 Z2336 14),Z3800⟩,⟨(R u14 Z793 14),Z1641,(R Z2589 u116 116),Z4035⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1873 37),Z2875,(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u101 Z1932 101),(R u121 Z2935 121)⟩,⟨(R Z374 u136 136),(R u57 Z1248 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3430⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1501,Z2413,Z3913⟩,⟨Z894,Z1712,(R u60 (R u52 Z2656 52) 60),Z4058⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),(R u101 Z1987 101),(R u57 Z3014 57)⟩,⟨Z463,Z1325,Z2211,Z3608⟩,⟨Z614,(R (R Z1551 u78 78) u126 126),Z2444,Z3981⟩,⟨(R Z930 u81 81),Z1788,(R u101 (R u85 Z2742 85) 101),Z4080⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),Z2034,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z507 u78 78) u106 106),Z1372,(R u37 Z2278 37),Z3668⟩,⟨(R u79 Z771 79),(R u127 Z1597 127),Z2485,Z4020⟩,⟨Z982,Z1825,(R u127 Z2837 127),Z4104⟩⟩,⟨⟨Z183,Z1217,Z2058,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u79 Z544 79),Z1431,(R u62 Z2343 62),Z3817⟩,⟨Z797,Z1650,(R Z2593 u116 116),(R Z4039 u106 106)⟩,⟨Z1021,(R u101 Z1890 101),(R Z2906 u116 116),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨(R u1 Z408 1),(R u121 Z1271 121),Z2170,Z3496⟩,⟨Z592,(R u62 (R u14 Z1510 14) 62),(R u79 Z2417 79),Z3923⟩,⟨Z903,Z1735,(R u60 (R u52 Z2662 52) 60),Z4065⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1130 21),(R u101 Z1998 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u14 Z470 14),Z1337,Z2219,Z3613⟩,⟨Z618,(R (R Z1577 u15 15) u63 63),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3990⟩,⟨Z945,Z1800,(R u62 Z2764 62),Z4084⟩⟩,⟨⟨Z152,Z1191,Z2045,(R u127 Z3252 127)⟩,⟨Z516,Z1388,(R u101 Z2311 101),Z3696⟩,⟨(R u79 Z775 79),Z1609,Z2511,Z4024⟩,⟨(R Z986 u81 81),Z1846,(R u127 Z2841 127),Z4108⟩⟩,⟨⟨Z187,Z1222,Z2063,Z3321⟩,⟨Z548,(R Z1442 u124 124),(R u14 Z2347 14),Z3868⟩,⟨(R u79 Z811 79),Z1656,Z2632,Z4043⟩,⟨Z1036,(R u101 Z1895 101),(R Z2911 u116 116),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4141,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1041 u116 116),Z1905,(R u57 Z2928 57)⟩,⟨(R (R Z294 u69 69) u78 78),Z1229,(R u57 Z2080 57),Z3328⟩,⟨(R u79 Z556 79),(R u21 Z1461 21),Z2382,Z3906⟩,⟨Z822,(R u37 (R u1 Z1672 1) 37),(R Z2644 u116 116),Z4051⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1081 21),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨(R u65 Z443 65),Z1296,(R (R Z2193 u44 44) u171 171),Z3519⟩,⟨Z599,(R u62 Z1515 62),(R u127 Z2425 127),(R Z3929 u106 106)⟩,⟨Z922,(R Z1760 u106 106),(R u60 (R u52 Z2667 52) 60),Z4070⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),Z2020,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z475,Z1353,Z2256,Z3641⟩,⟨(R u14 Z688 14),(R u79 Z1585 79),Z2474,Z4001⟩,⟨Z968,Z1812,Z2792,Z4089⟩⟩,⟨⟨Z172,Z1200,Z2051,(R u127 Z3261 127)⟩,⟨Z532,Z1393,(R u62 Z2332 62),Z3769⟩,⟨(R u14 Z790 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u52 Z2557 52),Z4029⟩,⟨(R u52 Z996 52),(R Z1868 u116 116),Z2855,(R Z4116 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R u121 Z2932 121)⟩,⟨(R u79 Z344 79),(R u57 Z1239 57),(R Z2112 u106 106),Z3380⟩,⟨Z567,(R u85 Z1487 85),(R (R Z2408 u15 15) u63 63),Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R u60 (R u52 Z2652 52) 60),Z4055⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1104 85),(R u37 Z1969 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z459,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2201,Z3525⟩,⟨Z609,Z1527,Z2435,Z3933⟩,⟨Z926,Z1773,(R u37 (R u21 Z2719 21) 37),Z4074⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2028,(R u121 Z3150 121)⟩,⟨Z479,(R (R Z1364 u28 28) u155 155),(R (R Z2272 u106 106) u124 124),Z3661⟩,⟨(R (R u14 Z697 14) u142 142),(R u127 Z1592 127),Z2482,Z4017⟩,⟨Z972,Z1817,(R Z2803 u126 126),Z4095⟩⟩,⟨⟨Z178,Z1214,Z2055,(R u127 Z3299 127)⟩,⟨Z541,Z1425,Z2340,Z3810⟩,⟨Z794,Z1646,(R Z2590 u116 116),Z4036⟩,⟨Z1016,(R u37 Z1875 37),Z2887,(R Z4120 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4155,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R u121 Z2936 121)⟩,⟨Z400,(R u57 Z1251 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3488⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u14 Z1503 14),(R u127 Z2414 127),Z3914⟩,⟨Z897,Z1726,(R u60 (R u52 Z2658 52) 60),Z4059⟩⟩,⟨⟨Z87,(R u85 Z1110 85),(R u101 Z1995 101),(R u57 Z3015 57)⟩,⟨(R u14 Z465 14),Z1331,Z2214,Z3609⟩,⟨Z615,Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3983⟩,⟨Z936,Z1796,(R u101 (R u85 Z2745 85) 101),(R Z4081 u106 106)⟩⟩,⟨⟨Z139,Z1182,Z2042,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z510 u78 78) u106 106),Z1373,(R u37 Z2287 37),Z3670⟩,⟨(R u79 Z772 79),(R u127 (R u79 Z1598 79) 127),Z2486,Z4021⟩,⟨(R Z983 u81 81),(R u52 Z1830 52),Z2838,Z4105⟩⟩,⟨⟨Z184,Z1219,Z2059,Z3317⟩,⟨(R u79 Z545 79),Z1432,(R u14 Z2344 14),Z3823⟩,⟨(R u79 Z808 79),Z1653,Z2594,Z4040⟩,⟨Z1023,(R u101 Z1891 101),(R Z2907 u116 116),Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨(R Z429 u137 137),(R u121 Z1274 121),Z2183,Z3500⟩,⟨Z595,Z1511,(R u127 (R u79 Z2418 79) 127),Z3924⟩,⟨Z906,Z1750,(R u52 Z2663 52),Z4066⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1131 21),(R u101 Z2000 101),(R u121 Z3039 121)⟩,⟨(R u14 Z471 14),Z1338,Z2220,Z3632⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1579 u15 15) u63 63),Z2464,Z3993⟩,⟨Z954,Z1801,(R u62 Z2768 62),Z4085⟩⟩,⟨⟨Z155,Z1193,Z2046,(R u127 Z3257 127)⟩,⟨Z520,Z1389,(R u101 Z2320 101),Z3752⟩,⟨(R u79 Z776 79),Z1620,(R u121 Z2516 121),Z4025⟩,⟨(R Z988 u81 81),Z1853,(R u127 Z2849 127),Z4109⟩⟩,⟨⟨Z190,Z1223,Z2064,Z3322⟩,⟨(R u79 Z550 79),(R Z1443 u124 124),(R u62 (R u14 Z2348 14) 62),Z3900⟩,⟨(R u79 Z812 79),Z1657,Z2639,Z4044⟩,⟨(R Z1037 u116 116),(R u101 Z1896 101),(R u57 Z2921 57),Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
