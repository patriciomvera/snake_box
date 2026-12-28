import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2079354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962437656616) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 119310502125765) (lf 110016824868412175078228012)) (node (node (lf 92918464454791) (lf 131955757547606) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 53331750412305) (lf 1859795)) (node (lf 46732801187861) (lf 29140480991253) (lf 123159866572952) (lf 3227925)) (node (lf 102814874558611) (lf 4026925088) (lf 55531981545509) (lf 3211631))) (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 2751782919) (lf 647235) (lf 62129856700463)) (node (node (lf 112710479093893) (lf 16107044971) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 132505178595473) (lf 16980598971)) (node (lf 1677910035) (lf 3422871575) (lf 8389402709) (lf 3244331)) (node (lf 86322065875085) (lf 46734143692805) (lf 1892455) (lf 13087408144))) (node (node (node (lf 2617319431) (lf 15435874371) (lf 2617319431) (lf 2617319431)) (lf 26391030841380) (lf 5436448837) (lf 62129722499121)) (node (lf 6493974569610265067656) (lf 1450033) (lf 6107603027) (lf 1139548161054703804)) (node (lf 118207768879239) (lf 12819325083) (lf 6376087639) (lf 3342661)) (node (lf 6509830173) (lf 43435608825863) (lf 128108608659657) (lf 109961363914776))) (node (node (node (lf 7305658333200028598407) (lf 15772221512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 7449747535) (lf 811091)) (node (lf 12013756563) (lf 97318390276241) (lf 119311441748167) (lf 3162371)) (node (lf 88520954929289) (lf 95509714816837451367415836) (lf 141302345441489) (lf 3178845)) (node (lf 88521223381137) (lf 118211393151111) (lf 909419) (lf 117658213859356)))) (node (node (node (node (lf 548871) (lf 125355600674856) (lf 548871) (lf 548871)) (lf 88255274414894044026257412) (lf 128107668906183) (lf 139104396091597)) (node (node (lf 110510650499205) (lf 15033262176) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 62128917192777) (lf 16980549861)) (node (lf 83418980840616371454885892) (lf 29140413874196) (lf 1007707) (lf 3293467)) (node (lf 119857237680274) (lf 565315) (lf 55531914428452) (lf 3342703))) (node (node (node (lf 4630814725) (lf 131953475846196) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 132507192058063)) (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 132506252353741) (lf 2072701)) (node (lf 5838675991) (lf 311318) (lf 8389402653) (lf 3178801)) (node (lf 846764701413228692) (lf 55531042021381) (lf 60480052543526) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 1597547) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 7315497029) (lf 62129655382064)) (node (lf 7674638256168252850312) (lf 7583703087) (lf 14698569875) (lf 16040845503)) (node (lf 117657878806662) (lf 4094124061) (lf 15101321435) (lf 3293511)) (node (lf 270353) (lf 56630687948871) (lf 128108608430249) (lf 125354526933016))) (node (node (node (lf 40134925950983) (lf 15033172052) (lf 40134925950983) (lf 40134925950983)) (lf 385069) (lf 14027448519) (lf 2023669)) (node (lf 15944596496403) (lf 1080961229026328744) (lf 9076798002144061571270) (lf 3252619)) (node (lf 119307817394325) (lf 103915996946589) (lf 1013431976446263456) (lf 3342685)) (node (lf 88521156264080) (lf 8486466157489704943750) (lf 1958123) (lf 10469859356)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 7969930299079227113608) (lf 139104127590573)) (node (node (lf 110511187435657) (lf 15301697636) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 101553310987325458780586000) (lf 2023639)) (node (lf 86321931657349) (lf 103916265447589) (lf 1126021967331868826) (lf 3309861)) (node (lf 4093878299) (lf 1614019) (lf 130307497681061) (lf 3277179))) (node (node (node (lf 11074117765) (lf 688195) (lf 11074117765) (lf 11074117765)) (lf 95668787273862) (lf 1925325) (lf 132507191861423)) (node (lf 113261375774854) (lf 11879702671) (lf 123709085524113) (lf 8389500989)) (node (lf 188435) (lf 12416516248) (lf 12839492374438240419868) (lf 3309885)) (node (lf 2214813719) (lf 112713432342661) (lf 131407277777063) (lf 15771762704))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 101716705222821) (lf 14027432077) (lf 9445818464107210014928)) (node (lf 3422724115) (lf 7583703085) (lf 5704818709) (lf 1153058959534047422)) (node (lf 18143619751945) (lf 4094074925) (lf 14967070935) (lf 3244363)) (node (lf 2214830105) (lf 98531217785703672605851654) (lf 132506789159081) (lf 131951596797976))) (node (node (node (lf 22541666230281) (lf 1925204) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 16040714439) (lf 2007219)) (node (lf 46732801122323) (lf 3959857203) (lf 9076798002144061472918) (lf 3350935)) (node (lf 6789122479188201341064) (lf 851282596235411612) (lf 1153045214162190496) (lf 3228003)) (node (lf 417827) (lf 44535120453641) (lf 68727060930661) (lf 548899)))) (node (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (lf 810742502202318980) (lf 8560262142083443753096) (lf 9298226494919463764140)) (node (node (lf 1155085) (lf 15435915366) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 132505178595529) (lf 8255135803)) (node (lf 702645114753925252) (lf 9002857885867424759956) (lf 8389353557) (lf 3309863)) (node (lf 4093878293) (lf 1613893) (lf 8707908163813707907236) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 1794243) (lf 8855513644349823500462)) (node (lf 44532435656713) (lf 16040452263) (lf 8265082710607389065360) (lf 1153060609606975724)) (node (lf 5838659591) (lf 549472143847866394) (lf 6510338139) (lf 3195205)) (node (lf 51679194202126) (lf 1026932878448541828) (lf 9076843046387410583718) (lf 92369177608216))) (node (node (node (lf 13355835527) (lf 123158724870216) (lf 13355835527) (lf 13355835527)) (lf 128105521225897) (lf 1062963875027648652) (lf 9445818464106941382832)) (node (lf 10403094675) (lf 7583703057) (lf 51682885648454) (lf 17249050849)) (node (lf 17593863929864) (lf 8389107757) (lf 6510338081) (lf 3178833)) (node (lf 2214797329) (lf 127008023060679) (lf 1080992019110232232) (lf 10469531676))) (node (node (node (lf 79790579942186610048679940) (lf 125358687682646) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532079) (lf 53331750412361) (lf 2023603)) (node (lf 29138736029701) (lf 12550840499) (lf 119311441666201) (lf 3326217)) (node (lf 7969822190145161576584) (lf 4094042145) (lf 15504023779) (lf 3195245)) (node (lf 55528357437477) (lf 40136872591368) (lf 68727060930605) (lf 16912449571))))) (node (node (node (node (node (lf 155653) (lf 11274977320) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 119311039013063) (lf 139104396091621)) (node (node (lf 92919001325703) (lf 138552827412566) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 53331750395977) (lf 1859763)) (node (lf 46732801122309) (lf 33538661720085) (lf 1794139) (lf 3277077)) (node (lf 120407060603027) (lf 393248) (lf 59930162274341) (lf 3244399))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 6912548903) (lf 745551) (lf 13503521126143666798638)) (node (node (lf 112711552966797) (lf 16108052592) (lf 112711552966797) (lf 112711552966797)) (lf 3288719375) (lf 123709085556937) (lf 2056411)) (node (lf 47830433718291) (lf 409638) (lf 6510256157) (lf 3260715)) (node (lf 103914386186381) (lf 55530236715013) (lf 56631493189671) (lf 109960827043856))) (node (node (node (lf 4764803079) (lf 15436636262) (lf 4764803079) (lf 4764803079)) (lf 22542538801160) (lf 663629) (lf 62129789829200)) (node (lf 7674566190327676371080) (lf 3288719401) (lf 5704933395) (lf 1153060609204256956)) (node (lf 83573018345606) (lf 16845856923) (lf 6376054863) (lf 3162439)) (node (lf 2214797329) (lf 56630687899719) (lf 128108608659625) (lf 10201235480))) (node (node (node (lf 1122313) (lf 131954818023496) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 6375989319) (lf 811059)) (node (lf 14161240211) (lf 132503030833321) (lf 122610110881991) (lf 3187075)) (node (lf 101715631349911) (lf 103916399665309) (lf 123709622460577) (lf 3244381)) (node (lf 123705863938201) (lf 127008023044231) (lf 876643) (lf 123155772080156)))) (node (node (node (node (lf 548883) (lf 126455112319016) (lf 548883) (lf 548883)) (lf 99517413531813) (lf 128106595147913) (lf 139104396091565)) (node (node (lf 92919001325701) (lf 15772418144) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 53331750363153) (lf 16980549813)) (node (lf 86321931657363) (lf 32988905898004) (lf 14967070875) (lf 3178789)) (node (lf 119859250954395) (lf 581699) (lf 59380406452260) (lf 3252619))) (node (node (node (lf 9463472261) (lf 138550545711156) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 1695949) (lf 132507192058031)) (node (lf 9961593105863934074886) (lf 495422350444249102) (lf 123709085556881) (lf 8389615725)) (node (lf 1677910023) (lf 101716973658265) (lf 8389304397) (lf 3244337)) (node (lf 846764701413228684) (lf 97926090784102505085681668) (lf 56631426072614) (lf 125353990062096))) (node (node (node (lf 4765048839) (lf 1925315) (lf 4765048839) (lf 4765048839)) (lf 128104447402149) (lf 893005) (lf 132507192107217)) (node (lf 7674638256168252833928) (lf 3288703017) (lf 981902380672499858) (lf 1153058960071049438)) (node (lf 1253401) (lf 8389107771) (lf 123710025162959) (lf 3342663)) (node (lf 6509830161) (lf 56630151012359) (lf 132506789388489) (lf 126454038577176))) (node (node (node (lf 22541666164741) (lf 15301640276) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 14966989007) (lf 2056437)) (node (lf 29138736029715) (lf 1080961229026328720) (lf 8191327264458147414166) (lf 3260675)) (node (lf 119309428007061) (lf 139100905971885) (lf 1153045214564909216) (lf 3211615)) (node (lf 123156108116112) (lf 1646665) (lf 1925347) (lf 15771861020)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 8560226109437932765320) (lf 130307497500845)) (node (node (lf 110512261177481) (lf 15772450916) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 101553901283135817486237712) (lf 16577781975)) (node (lf 99516339658901) (lf 101716973625493) (lf 6510305365) (lf 3326245)) (node (lf 33537319477269) (lf 1630403) (lf 130307766132901) (lf 3309947))) (node (node (node (lf 13221601413) (lf 1597524) (lf 13221601413) (lf 13221601413)) (lf 1035923583082487942) (lf 1695939) (lf 16040911055)) (node (lf 1187857) (lf 16040468655) (lf 132505178546321) (lf 68727664902204)) (node (lf 5838659603) (lf 1531963) (lf 12839492371139302883356) (lf 3326269)) (node (lf 6375612439) (lf 125907571875973) (lf 135805324288199) (lf 131951059927056))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 128104984289445) (lf 15906480325) (lf 9445818464107210014896)) (node (lf 3422740499) (lf 3288670225) (lf 46734747664404) (lf 1153056760510791870)) (node (lf 17593863946260) (lf 4094074909) (lf 14967038159) (lf 3260747)) (node (lf 53328528777241) (lf 98531217821735768159698950) (lf 1080992019110461640) (lf 138548666662936))) (node (node (node (lf 40133852274697) (lf 16107044948) (lf 40133852274697) (lf 40133852274697)) (lf 1433773) (lf 16040845519) (lf 2056439)) (node (lf 15944596496389) (lf 3557187603) (lf 9076798001593970114710) (lf 3178761)) (node (lf 7969714099905612644488) (lf 1135011022429913260) (lf 1859683) (lf 3309923)) (node (lf 811043) (lf 44535120437257) (lf 62129722662989) (lf 688163)))) (node (node (node (node (lf 106662426886276) (lf 12080283700) (lf 106662426886276) (lf 106662426886276)) (lf 1026915284316102788) (lf 647245) (lf 1957999)) (node (node (lf 86321394720901) (lf 15772467302) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 114912858284177) (lf 13946297033705294348346)) (node (lf 810731505810817156) (lf 9002839869819446395028) (lf 6107602973) (lf 3326247)) (node (lf 88521223397525) (lf 46734412161093) (lf 9003056068993060733092) (lf 92368640737296))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 1925339) (lf 1974385)) (node (lf 44533509398537) (lf 12819226767) (lf 8855378520966094717072) (lf 9445872513900345131196)) (node (lf 712727) (lf 12819341499) (lf 53332690001999) (lf 3227973)) (node (lf 1318945) (lf 1630279) (lf 9076870068535266164902) (lf 98966247473176))) (node (node (node (lf 11208417415) (lf 125357748158536) (lf 11208417415) (lf 11208417415)) (lf 128104984289417) (lf 1695823) (lf 9445818463007429755056)) (node (lf 10403111059) (lf 91882494582086001678942224) (lf 51682885648406) (lf 17248952545)) (node (lf 88520954929301) (lf 8389107741) (lf 53332622835744) (lf 3211601)) (node (lf 53328528744465) (lf 118210990497927) (lf 1080992018976014504) (lf 13087506460))) (node (node (node (lf 79791760533807327459983364) (lf 126458199326806) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925295) (lf 62127843434569) (lf 2056419)) (node (lf 46730922074117) (lf 12148170899) (lf 123709622395033) (lf 3211535)) (node (lf 7969822190145161560200) (lf 4026925088) (lf 1053968771944571074) (lf 3244397)) (node (lf 29139809902597) (lf 43985364631560) (lf 68726792429613) (lf 98967321215016))))) (node (node (node (node (node (lf 548869) (lf 117659019165736) (lf 548869) (lf 548869)) (lf 88253503491431971867082756) (lf 128107132035271) (lf 132507057823949)) (node (node (lf 110511187370119) (lf 125359358771296) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 62127843418185) (lf 1728691)) (node (lf 83417800140907063963435012) (lf 32988906012708) (lf 778331) (lf 3293461)) (node (lf 120409073885339) (lf 4026925088) (lf 59380406698052) (lf 3285391))) (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 6912598055) (lf 876623) (lf 13503516619794991923246)) (node (node (lf 918828891648401540) (lf 16912449643) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 132505178579145) (lf 2056379)) (node (lf 1677910023) (lf 409622) (lf 8389402701) (lf 3309867)) (node (lf 103914654638229) (lf 55531042086981) (lf 61029808136231) (lf 9664364560))) (node (node (node (lf 1543626759) (lf 876611) (lf 1543626759) (lf 1543626759)) (lf 26391030841352) (lf 7315529805) (lf 62129789829168)) (node (lf 7674638247921714299016) (lf 62125695688745) (lf 14698602707) (lf 17248936159)) (node (lf 117657945956498) (lf 1548349) (lf 12913153249393756520526) (lf 3211591)) (node (lf 270361) (lf 47833655336967) (lf 132506789404873) (lf 117657945423896))) (node (node (node (lf 22541666164743) (lf 138551887888456) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123400) (lf 7449731143) (lf 679987)) (node (lf 7748434236364146507923) (lf 132503030800529) (lf 122609976631495) (lf 3195139)) (node (lf 119309428007063) (lf 139100906021045) (lf 141302345441441) (lf 3277149)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 1007723) (lf 125354795368476)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 128106595131529) (lf 132507057627309)) (node (node (lf 110511187370117) (lf 131956428636256) (lf 110511187370117) (lf 110511187370117)) (lf 7315365933) (lf 62127843385361) (lf 16443547829)) (node (lf 99516071190675) (lf 103916265447603) (lf 14698569883) (lf 3195173)) (node (lf 119859250946194) (lf 680003) (lf 130307766132963) (lf 3187075))) (node (node (node (lf 11074084997) (lf 13422362691) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 1679555) (lf 16175194319)) (node (lf 96216999387271) (lf 11879702695) (lf 132505178579089) (lf 68727732019261)) (node (lf 47830433718279) (lf 12416614568) (lf 5704884253) (lf 3326257)) (node (lf 846763051944411276) (lf 97926681079912863791333380) (lf 60480052314150) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 16107044931) (lf 9597689991) (lf 9597689991)) (lf 101716705222823) (lf 14027432133) (lf 132507192074417)) (node (lf 1204243) (lf 62125695672361) (lf 5704933445) (lf 1153058960071049406)) (node (lf 18143619768341) (lf 33539064504349) (lf 15101321431) (lf 3162443)) (node (lf 794657) (lf 56630687883271) (lf 132506789388457) (lf 10201423896))) (node (node (node (lf 40133852209157) (lf 15435874388) (lf 40133852209157) (lf 40133852209157)) (lf 483375) (lf 16040730831) (lf 2007267)) (node (lf 46730922074131) (lf 1466419) (lf 9076798002144061571222) (lf 3293443)) (node (lf 101715631349897) (lf 139100905971869) (lf 1153045214564843680) (lf 3318163)) (node (lf 303139) (lf 44535120453701) (lf 2056427) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 8560262138234951729288) (lf 8855504637150434525356)) (node (node (lf 110512261243017) (lf 131956697071716) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 101553901350691461298487312) (lf 2056315)) (node (lf 99516071190661) (lf 6936804533563976614036) (lf 8389402715) (lf 3211559)) (node (lf 2214830101) (lf 1728707) (lf 9003074085041039229124) (lf 3342715))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 126455515504774) (lf 1794255) (lf 16040911023)) (node (lf 26939175854089) (lf 12819226791) (lf 132506252353681) (lf 141304224719037)) (node (lf 5838659603) (lf 4094124083) (lf 1826911) (lf 3350935)) (node (lf 17593931055118) (lf 125907840311429) (lf 9076870068535266394310) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 13422461000) (lf 10134610055) (lf 10134610055)) (lf 128105521160357) (lf 13758931085) (lf 8892402629997261095088)) (node (lf 3025491222364862709779) (lf 7583703081) (lf 1761367) (lf 1126035162746568894)) (node (lf 13745371906056) (lf 8389107765) (lf 1843297) (lf 3293515)) (node (lf 2214830097) (lf 118211393167559) (lf 1080992019110461608) (lf 92369446043676))) (node (node (node (lf 40134926016521) (lf 16912449620) (lf 40134926016521) (lf 40134926016521)) (lf 1532077) (lf 16040714383) (lf 2023651)) (node (lf 29139004497941) (lf 483379) (lf 123709622509769) (lf 3211529)) (node (lf 7969822190145161576596) (lf 1135011022429847708) (lf 6913040483) (lf 3342691)) (node (lf 1351717) (lf 43985364631620) (lf 62129722662957) (lf 15301640227)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 630851) (lf 62129856897103)) (node (node (lf 95118293082253) (lf 131956831289446) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 132506252353743) (lf 2072827)) (node (lf 1237015) (lf 9002857884217955877012) (lf 8389353501) (lf 3162411)) (node (lf 88521223397517) (lf 55530505183301) (lf 9003074083391570215076) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 26940786663433) (lf 1053962173398220994) (lf 62129856946257)) (node (lf 2951695242168969035784) (lf 16040583343) (lf 1728595) (lf 1153060609606975676)) (node (lf 5838659591) (lf 12685107355) (lf 6510338135) (lf 3260741)) (node (lf 2214830105) (lf 47834058006599) (lf 9076870067985174806694) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 126457259802696) (lf 13355901063) (lf 13355901063)) (lf 6789194545579406164104) (lf 5436465223) (lf 1007715)) (node (lf 12013723795) (lf 97318524493969) (lf 47834259308566) (lf 141304224686305)) (node (lf 101715094462613) (lf 68723570810925) (lf 141302345490649) (lf 3244369)) (node (lf 6509830169) (lf 127007083520135) (lf 1925227) (lf 109961632350236))) (node (node (node (lf 79791760605864921497911300) (lf 14362173526) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1925307) (lf 44535523123217) (lf 2056403)) (node (lf 46732801155093) (lf 12550824083) (lf 123159866687688) (lf 3178773)) (node (lf 1269787) (lf 491568) (lf 1876069) (lf 3309933)) (node (lf 55528894308389) (lf 43985364615176) (lf 110016382146554406048989228) (lf 11274838056))))) (node (node (node (node (node (lf 155655) (lf 123156577386536) (lf 155655) (lf 155655)) (lf 88255274378863047984037892) (lf 114912455614601) (lf 132507057823917)) (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 62128917192781) (lf 9224480056518695862450)) (node (lf 83418980732527781374738436) (lf 32988906012692) (lf 745555) (lf 3326229)) (node (lf 102265051635858) (lf 1597507) (lf 59380406698020) (lf 3309935))) (node (node (node (lf 4630683653) (lf 15772057652) (lf 4630683653) (lf 4630683653)) (lf 6912532487) (lf 745539) (lf 16175194343)) (node (node (lf 918828892453707908) (lf 16913358972) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 114912724066449) (lf 16846119099)) (node (lf 204823) (lf 3355754518) (lf 6510190621) (lf 3326251)) (node (lf 720662262378037388) (lf 46734412128261) (lf 60480052543558) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 1925187) (lf 2617434119) (lf 2617434119)) (lf 26391030824968) (lf 630853) (lf 62129789599792)) (node (lf 7674638256168252850316) (lf 3288719377) (lf 14430134419) (lf 17248936127)) (node (lf 117657945956486) (lf 4094124085) (lf 123710025195735) (lf 3227975)) (node (lf 6509830169) (lf 56629748359175) (lf 132506789404841) (lf 123155503644696))) (node (node (node (lf 40133852209159) (lf 14362001492) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034107016) (lf 7449862223) (lf 67076786634802)) (node (lf 1220629) (lf 797232803100295312) (lf 122609976533143) (lf 3227907)) (node (lf 88520954912905) (lf 139100906021021) (lf 1153045214564909264) (lf 3293533)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 1941739) (lf 126454307012636)))) (node (node (node (node (lf 1106053) (lf 15771959336) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 8560262142083443769540) (lf 139104127590605)) (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 62128917192721) (lf 2023655)) (node (lf 99516339626131) (lf 101716973740197) (lf 16846119067) (lf 3227941)) (node (lf 1286173) (lf 811075) (lf 130307497681093) (lf 3219847))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (lf 127004935774343) (lf 1794253) (lf 16175194287)) (node (lf 113809185431687) (lf 12819243183) (lf 132506252353737) (lf 8389615677)) (node (lf 5838675991) (lf 12416614552) (lf 8389304349) (lf 3277117)) (node (lf 846764701413179532) (lf 125907840344261) (lf 131407277777095) (lf 9664552976))) (node (node (node (lf 10134560903) (lf 16107724912) (lf 10134560903) (lf 10134560903)) (lf 128104984289447) (lf 15906513101) (lf 141303419314353)) (node (lf 1543675923) (lf 3288702993) (lf 5704933397) (lf 1153058960070918334)) (node (lf 18143619768329) (lf 68723570860085) (lf 15101321423) (lf 3195211)) (node (lf 18143888220177) (lf 98530627489893313900199942) (lf 128108474212521) (lf 15771828248))) (node (node (node (lf 40134925950981) (lf 876628) (lf 40134925950981) (lf 40134925950981)) (lf 876591) (lf 14966972615) (lf 2007251)) (node (lf 46731190509587) (lf 434227) (lf 9076770979996205891734) (lf 3326211)) (node (lf 119309428007049) (lf 139100905906333) (lf 9445746397715736690848) (lf 3162467)) (node (lf 319523) (lf 40136939708425) (lf 1941613) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (lf 125906229436549) (lf 8560262142083443769480) (lf 9298240007368015970476)) (node (node (lf 7379454313395251101828) (lf 138553766936676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 123709085573321) (lf 8389615675)) (node (lf 99516339626117) (lf 9002857885867424759972) (lf 6510305309) (lf 3227943)) (node (lf 4093911069) (lf 1859779) (lf 9003074085041039229092) (lf 83572547584016))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 1925327) (lf 16040714415)) (node (lf 44533509398543) (lf 11745419407) (lf 8855446076609906966728) (lf 141304224653501)) (node (lf 188423) (lf 8254890043) (lf 53332690034775) (lf 3178821)) (node (lf 51679194202134) (lf 918844288368394372) (lf 9076870068535266394278) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 117661166649416) (lf 11208351879) (lf 11208351879)) (lf 128104447385737) (lf 15906480269) (lf 9445818464107209818288)) (node (lf 10134659219) (lf 62125695639569) (lf 52232641372183) (lf 17249050865)) (node (lf 17593863946248) (lf 4094009373) (lf 6510338129) (lf 3342667)) (node (lf 6509830173) (lf 127007486189767) (lf 1049465172316979368) (lf 98966515908636))) (node (node (node (lf 40134926082057) (lf 123159664394326) (lf 40134926082057) (lf 40134926082057)) (lf 1925293) (lf 1712209) (lf 2023635)) (node (lf 46731190542357) (lf 417811) (lf 123709622509721) (lf 3227913)) (node (lf 7969822186296669536392) (lf 12819316910) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 29140078370853) (lf 360328107062231048) (lf 68727060930637) (lf 16107044899)))) (node (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 3154452519) (lf 876621) (lf 62129856897071)) (node (node (lf 112710479126669) (lf 138553901154406) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 123709085573265) (lf 16980599003)) (node (lf 1677910035) (lf 9002857885867424645268) (lf 6510256205) (lf 3195179)) (node (lf 103914654638235) (lf 55531042054213) (lf 9003074085041038983332) (lf 9664225296))) (node (node (node (lf 1543577607) (lf 15302418532) (lf 1543577607) (lf 1543577607)) (lf 26940786647049) (lf 1679437) (lf 62129856946225)) (node (lf 114909770817679) (lf 16040452239) (lf 5839167571) (lf 1153060609606910140)) (node (lf 118207768879251) (lf 16845873339) (lf 6510338127) (lf 3293509)) (node (lf 270365) (lf 56630151028807) (lf 132506789404901) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 13422649416) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123428) (lf 6376005711) (lf 1007667)) (node (lf 14161207443) (lf 132503030849705) (lf 51682885550102) (lf 141304157569248)) (node (lf 119307280507029) (lf 68723570810909) (lf 123710025179297) (lf 3293521)) (node (lf 6509830161) (lf 127008023109831) (lf 893035) (lf 10469670940))) (node (node (node (lf 84122371432583) (lf 15772336214) (lf 84122371432583) (lf 84122371432583)) (lf 128655344124076) (lf 62128917192783) (lf 2056371)) (node (lf 46731190509573) (lf 1482805) (lf 119311374549144) (lf 3195157)) (node (lf 10404369013426366930962) (lf 491552) (lf 59930162520101) (lf 3342701)) (node (lf 55528088969221) (lf 114912455614661) (lf 110016824881924623630434348) (lf 13087604776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfa34dc5e50d35 0x19c418f48ab837e 0x45c1078315862a 0x19c625f84da863f) (w 0x22b608881130431 0x292457c5c90825 0x19ac35f48b188aa 0x3f418346bf8d86)) (q (w 0x13a2459c2ef0d87 0x137a45ac6910aa6 0x3f40a944df8786 0x1664336859e916f) (w 0x167e09781528b33 0x1b2a45cc3770da1 0x61a45dc6770cfa 0x6320cdc19b01b2))) (q (q (w 0x22f60d381af067a 0xc9245fc66509b5 0x230e09d88c185de 0x13b2462c69d0d71) (w 0x4ec26e48c78d22 0x19dc27848c9897e 0x152c1ea84eb89d6 0x20ac301882089e3)) (q (w 0x15d42d348cb9052 0x233e3c7874e919b 0x1af2468c69d0d79 0x234e36c869d06d6) (w 0x235642c84f910ed 0x235427b84fb10ad 0x1861ed806091ab 0x165246bc6610b11)))) (q (q (q (w 0xf642dc48d98c06 0x23761ec84ee91b7 0x82c108889304fd 0x23861ed84ea91bf) (w 0x1b6446848e38a9a 0x239e153832291cb 0x1f8a474c4af0ae1 0xc22475c7dd09f6)) (q (w 0x17bc36048ed85de 0x23c630186be91df 0x1d52479c68b1035 0x9c421487250eda) (w 0x23de25e84ee91eb 0x6a47cc2fb0631 0x1bc439348fb87b6 0x198c2c4472784e2))) (q (q (w 0xdb434586bc91fb 0x2014195881c91ff 0x1f7c089881a9203 0x105422684169207) (w 0x241e30486be920b 0x23ea484c4bf09a5 0x17bc35f48fb8726 0x23862a388e09217)) (q (w 0x134a486c69f0a21 0x1c94138490f8cca 0x13240c185108e4b 0x182c171865a9223) (w 0x2456089817a9227 0x5ca48bc1fd0615 0xb641c249198122 0x2476088817a9237))))) (q (q (q (q (w 0x1e02353c6a70d0d 0x1b2a467c429119e 0x1d43cb491f8d3a 0x248e3c586e69243) (w 0x185a492c00d0e42 0x249e2ca859b052e 0xdae1b2836b04fd 0x10a400689230ea1)) (q (w 0x24a617783049247 0x1652495c78b0ea1 0xd141c0492d8c1e 0x24be30785968703) (w 0x24c617e86a10d0d 0x9fa499c2ef0645 0x1bba1b3c36706de 0xbec072436f8de2))) (q (q (w 0x1bc635186868ddf 0x23e249ac6610b09 0x7f412048f9821e 0x24e634f8686926f) (w 0x194249dc1fd0b11 0xe0a49ec6590522 0x24f430c493f85aa 0x1a9413f49418ca2)) (q (w 0x25162fc86b29287 0x1f5a4a3c48f0ab5 0x1b9c006494981ee 0x131435346e78dd2) (w 0x252e03b83f88dd3 0x253640c839f1041 0x23b24a7c11d02a5 0x2494138495181fa)))) (q (q (q (w 0x254e24483f4924b 0xc8a390c72104e1 0x19742c249558cc6 0x1d463a8842892af) (w 0xda61b4836304fd 0xc724acc39f07e9 0xb5449b495b8cfe 0x257e149831892bb)) (q (w 0x25224b0c0fd0611 0x26c0d7494981fa 0x1dc039879a92c7 0x259e308859692cb) (w 0x1b8637186e10019 0x1372371c5230fdd 0x17b44a14969825e 0x25ae09581569287))) (q (q (w 0x1f824b6c69d0d99 0x1b40ac496f8a46 0x25ce177832692e3 0x5624bac66509b9) (w 0x274063497781f2 0x25ee075815292f3 0x304064809f096d 0x148c3ea497d83c2)) (q (w 0x260604380c292ff 0xd7e1af8101060d 0x26024c1c06307f5 0xcf41b949818136) (w 0x261604a817a86e7 0x15a24c3c2d30709 0x17bc2cb498988d2 0xc2433185869317)))))) (q (q (q (q (q (w 0x19642278652931b 0x264615b80b0931f 0x169a4c9c0770489 0x18d413f49958cc2) (w 0x26662a584e8932f 0x266e262854709d1 0x235e1cf88d709a5 0x16c632b85b10cb5)) (q (w 0x267603b80710f45 0xc5239cc78f0e71 0xb418d499f83ea 0x134a4d0c11502f6) (w 0x268e1f584bf129a 0x269624e854b0add 0x1aca48ec08d1239 0xeec2de49a78be2))) (q (q (w 0xc524d5c61b1353 0x12341fe49ad8226 0x10424d8c075135f 0x39c4cf49b38732) (w 0x26d602d8230933f 0x180c35d49b7856a 0x26ee1e184dc9373 0x1b324dec0530b71)) (q (w 0x1a0c18b49bf8cf6 0x1a3c2dc49c18cda 0x19b4341831a9387 0x29e22b80a6938b) (w 0x16da1b7c36f0019 0x153427549c78d1e 0x272e03a83fc9393 0xdd24e6c48d0c91)))) (q (q (q (w 0x15d42d4427984f2 0x27461ee8416939f 0x231a4afc95f0635 0xb4c3d949d38a9a) (w 0x12d406549d585aa 0x27662ba85aa93af 0x5160a380150289 0x46600a800f0231)) (q (w 0x250a0a3c5790b69 0x276e36986cf0c5e 0x1cea4eec35b0fb9 0x24ae1d684291256) (w 0x1b4a4efc5f10bee 0x225a368c6d10ce6 0x522369c865073e 0xa5410d49e185f6))) (q (q (w 0xcc45849e38062 0x15e02b89909163 0x18e21f4c39307d1 0xe4c1f346398bd2) (w 0x15ee1cb857a87cf 0x132a1f2c39307c9 0xe441dc44cb872a 0xede1c883b68773)) (q (w 0x1852278c4f509e1 0x179c30b46158bce 0x18662f386188c2f 0x17fa300c5df0c01) (w 0x177c2fe45ff8bbe 0x8a60f782288bfb 0xf3a1d6c3890759 0xe2c1e943cf8716))))) (q (q (q (q (w 0xf461c583d087a7 0x188a102c1ed0409 0xe241d546238bc2 0x18962f086248757) (w 0x81a2bbc5e30aed 0x7b4104420783da 0x234e34588d28413 0x24ba471c4f511c5)) (q (w 0x1a244b3492f8d12 0x26060f0898092cf 0x277a4c8c13b0651 0x1bb400649df8bbe) (w 0x1b96372800c8ddb 0x9c2006c6eb0019 0x1c7c13846eb8e3a 0x9c639182708e3b))) (q (q (w 0x10a238fc74d0851 0x1d4c21447238e9e 0x1d3e3aa84288e9b 0x15da214c7570851) (w 0x1dd42bb47538ee2 0x1d5e3b985768eab 0x1a6a2bbc76f0aed 0x1e5434d476f8f22)) (q (w 0x1a6e3c9869a8ee3 0x1baa3a1c78d0e85 0x1e3438f46eb8f1a 0x15de3c685768e3f) (w 0x1c3237fc78f0dfd 0x1e3c3bc470d8f1e 0x1b963c786e48ee7 0x1c8a38ec78f0e39)))) (q (q (q (w 0x1e2c37b47238f1e 0x1c063c587008def 0x1c5a387c78b0e1d 0x1e2c39d47178f16) (w 0x1d1e3c587468e77 0x1cf23a9c78b0ea5 0x1e14006473d8f0a 0x9c63c28270801b)) (q (w 0x1c123a6c7850e99 0x1db438447058eda 0x1cfe3b6873e8e13 0x1d7a3a4c76d0e91) (w 0x1db43b3475f8eda 0x1bb63b686ec8ecf 0x1c4a3a7c76d0e9d 0x1cd438d47138e6a))) (q (q (w 0x1be639a86f88e37 0x1cca383c7350e0d 0x1cd439647338e6a 0x1cd6425801a8e5b) (w 0x6a219c4330035 0xe4400d4395872a 0x1db6424801a8723 0x6a1c3c3870035)) (q (w 0xe5c00d43938726 0x10b6216801a872f 0x6a21cc4390035 0x20fc00d47758ffe) (w 0x1e16417801a8ef3 0x6a3c5c8330035 0x213c00d478d90a6 0x1e4641b801a8f1f))))))) (q (q (q (q (q (q (w 0x6a3c9c8430035 0x20ec00d47958f7e 0x1ffe40b801a8f7f 0x6a3d0c7a10035) (w 0x6421e401b8fb6 0x4e009843c8033 0x1d5200bc0170879 0x7cc3ab443d83e6)) (q (w 0x15de0f985768eab 0x277a3a9c1f30ea5 0x7f44c647578712 0x205e0fe858a8fb7) (w 0x20be0fe88fd0609 0x20ce1a983550fdd 0x20de17982f11249 0xdd241dc13b0649))) (q (q (w 0xc6c2cb82f90c0e 0x84434689c5062a 0x12a4328483f8b9a 0xa6435e48438c0a) (w 0xdd418c48498c2a 0x212e33f86a512be 0xe12427c2ef060d 0x17c44e6485386a6)) (q (w 0x174420b48fd85b2 0x112447a495f895e 0x161c2c485df050e 0x20641e18822931b) (w 0x1b3c15e8376939b 0x1d3a4efc69d123e 0xe0a4f2c5430a82 0x19ac42549e785b2)))) (q (q (q (w 0xd541ad87d69097 0x212642486b893d3 0x153c4f5c49d0acd 0x27be1ad88aa93db) (w 0xc924f8c1fd0609 0xaec06049f385da 0xd418b40c1855e 0x130c260892293eb)) (q (w 0x27de24483fc9247 0xc1a4fcc1f50b11 0x1a7436749fb921e 0x27fe0ee893e93fb) (w 0x1b9a500c21d0481 0x121c2144a038242 0x17cc3214a0588fe 0x282611189ce940f))) (q (q (w 0x2492477c8ef0c91 0x1784322492585ea 0x144c2144a0b8bbe 0x1d3c3be8600941b) (w 0x4840768152941f 0x284e17b83249423 0x39c2694a158242 0x286634889fc942f)) (q (w 0x54a08fc11f02a5 0x19941924a1b824e 0xd84138872e943b 0x1c0e00687028e5f) (w 0xeaa50fc12702ad 0x28862c2858703fe 0x16aa511c3570709 0xf5445a4a258446))))) (q (q (q (q (w 0x28a607486ec944f 0x28ae03b839f07f9 0x32a516c221064d 0x190a517c09b0112) (w 0x1944b54a318bde 0x7cc2c387f49467 0x8fc0ab41ed83da 0x4ac50141f3824e)) (q (w 0x28d609383249407 0x229251bc5f10b09 0x28e62ef85e50d66 0x281451dc53f0ab5) (w 0x28fe0ee8382947b 0x1b52520c2f50ccd 0xcc418a4a438d22 0x55c0238242948b))) (q (q (w 0x1ddc2ff4a4780ca 0xa1c2228a498e3e 0x1ac1214a4b8bbe 0x29262ef8a48949b) (w 0x1bac3944a4f850e 0x294638f87588e53 0xe3c5104a538926 0x124c3ad87390e46)) (q (w 0x295e14385fe94ab 0x9c1d5836f0e81 0x178c5104a598712 0x1ce43b98a5714aa) (w 0x247a52ac4930eb6 0x29763138a5b8dae 0x297e0ab823d064d 0x162c530c02702b1)))) (q (q (q (w 0x4ac37281ff00d6 0x28843318a5f0242 0x1ce43b98a5703da 0x124c52a875b084e) (w 0x298e2f1858694ab 0xdaa532c6d71431 0x16aa533c5e90572 0xa841944a698cc6)) (q (w 0x1c0e381810894d7 0x273a536c0490b55 0x562537c2a50542 0x161a538c06b01f6) (w 0x119c2d34a738aea 0x1dc1d54a7588c6 0xdbc381874102b2 0x29860358a6094ef))) (q (q (w 0x5640ab80cf06dd 0x29b253cc23f03fe 0x1b9c3954a6d808e 0x29f622083aa94f7) (w 0x1962222c44514ad 0x15d42c24a7f8c4e 0x1b8453c8a4c9503 0x2922526c7770efe)) (q (w 0x26342c3826b0896 0x111c225858a94f3 0x3b407485329507 0x1d343738765150b) (w 0x13442c24a878ea2 0x19fc35e4a219442 0x112c5274a89863a 0x295c393877e949f)))))) (q (q (q (q (q (w 0x145c0844a8b8bbe 0x49438141098a26 0x2a3633185848e07 0xdba52cc4d114b1) (w 0x14142148a87023e 0x2a462258584951f 0x14ca544c68b1511 0xeac074873b0ec6)) (q (w 0x1622074c4d114b2 0x198c17b807714b2 0x291c52f815702a6 0x16d23b1c1271506) (w 0x189c2e28a5987b2 0x2a4e2ba8a6c94bf 0x295c39185e31441 0x1bfc39c87730212))) (q (q (w 0x29e2084c4930eb6 0x2a0c2828a8f0bc6 0xeac52b858a8dff 0x3b43ad87390ee6) (w 0x1bfc2ad81090926 0x1dc0a98a83148e 0x2a12084c15700d6 0x295c3be8a4d0ece)) (q (w 0x42421180e90b16 0x54c03b806b047a 0x3a65418a4702ae 0x562084c34506fd) (w 0xd2411e8a7709a2 0x178c392837f0646 0x295c2c585870cc6 0xb0c1b786ed0efe)))) (q (q (q (w 0x295237fca830596 0x14141e9855b1296 0x1d0c3b385330846 0x3cc52b87770efa) (w 0x90c0ac858b0446 0x1bfc0358a7114c2 0x291c54180e90242 0x7744ff82ff03e6)) (q (w 0x1ae2074c2c305a6 0x1a2c36b869d0bde 0x1fe43fb81ed03e7 0x21340f9858483db) (w 0x3a41c4838f10a2 0xfea074c9ff03da 0x177c53141ed80ee 0x1aac2bf866683e7))) (q (q (w 0x1aae4ab86b28aff 0x55c0ac80cf0e05 0x20c43f982ff038e 0x7fc11f85210a52) (w 0x1c0e01c83908dff 0x5623a1c6b10b15 0xd2c1bf476780ee 0x14843f987628ee7)) (q (w 0x3a607486ff038e 0x5643aa84cf0ccd 0xc8c19b823d0446 0xb0c39282f506fe) (w 0x284451986ed0596 0x1fd4448886b14e2 0x3a607481c7107a 0x1b7a37fc0250485))))) (q (q (q (q (w 0x1d8e36786d50c4e 0x21d2074c0e90705 0x189c2dd47f38d16 0x71c07447f58d22) (w 0x1fde0fa858a81d3 0x1fe62ef85e30b09 0x247a4abc127064d 0x1b5c46849ff8c5a)) (q (w 0xe4a523c68b1443 0x17bc32d4a4d8032 0x171431385b694ab 0xb0c165872494af) (w 0x4c00b879094c3 0x16d2531c87f0032 0xf6431384f30d02 0x19ec36a4a778b8a))) (q (q (w 0x29dc2da89b714f3 0xf6434986270fea 0x29de37d80aa8feb 0xc923fac5c50fe9) (w 0x11942d54a8585ea 0x2a3e11185751412 0x2a562e283d9082d 0x50a54bc6a10d75)) (q (w 0x1b9a54cc4e900ba 0x2a6e5198a1114e2 0x1d3a54ec0170e05 0xdb45444a9f8a26) (w 0x2a8e31286449543 0x286a552c5f10c91 0x17b43654aa781ee 0x19fc18d4aa98bd2)))) (q (q (q (w 0x4741dd84f29557 0xf541ed8a4c955b 0x6400b878e949b 0xd641c24aaf9146) (w 0x2ace1ec84ea9563 0x2ad648283b90829 0x16e42da82b90461 0x15ee2f5857a956f)) (q (w 0x2ae620b802f081d 0x18e24fac9f50631 0x286448f8abb857a 0x2afe08e8328957b) (w 0x2241d884a70821 0x2b0e26383949583 0x6ba4a0c62d1281 0x118c2ad4ac5813e))) (q (q (w 0xe0a563c47907ea 0x29ac1c14ac9858e 0x29be53783829597 0xf3a53aca750ab5) (w 0x1ca416d4acd8096 0x2b3e11283228e53 0x280c568c227064d 0x2b4e39287210dda)) (q (w 0x2b56230845d0b4d 0xeec1fa4a7594ea 0xe241fa882c95af 0xac0634ad98716) (w 0xb3c1c24adb8192 0x2b7e1ad87de95bb 0x14a629085290fbd 0x812570c55109d1)))))))) (q (q (q (q (q (q (q (w 0x1a4452f4ae38516 0x2b96093832894bf 0xf92573c3550d65 0x2ba602e846f09ce) (w 0x322575c1130631 0x2143ba4aed8152 0x23408a817a95df 0x2bce36d865695e3)) (q (w 0x1aaa57ac6030d71 0xe7c1fc4af78be2 0x26f602889bc95f3 0x161257bc35515ed) (w 0x12242ad4afb8bde 0x2bfe043817a95fb 0xe52580c48f0c91 0x21c3ba4b03810a))) (q (q (w 0x18741df85a6960b 0x2c2629e8670960f 0xc62585c13b0ce1 0x13c0bd4b0d8d1a) (w 0x1cdc1d64b0f82ea 0x8542cb4b118dc2 0x4443ba4b138c0e 0x15e42cb4b158216)) (q (w 0x4440438170962f 0x2c6e1458a489633 0x196a4d7c073135d 0xb643234b1d895e) (w 0x28541128924963f 0xc8a492c329064a 0x1e7a0f7c1ef03e2 0x12d41fb81f180e6)))) (q (q (q (w 0xfde1c4838b08ee 0x6ec0f281f102ad 0x1cc1ac872883e3 0xe0c0ab837f047a) (w 0x5fa590c7f1038a 0xb3c0da87250e12 0x55c3cf8383016a 0x1f643f881bb03ca)) (q (w 0xe341c5896882ff 0x2c8e07e84d28e13 0x287a592c389071a 0x74c0a94a1f8386) (w 0x3d40a941d381ee 0x2c9e0ee815281eb 0x2ca63ec85231061 0x2cae1c4838d09a5))) (q (q (w 0x2322596c5211061 0x20d4597c8310716 0x20c2599c4f71663 0x20541c4838d1646) (w 0x12bc27a85669647 0xe241c58952966b 0xdfc181858892a7 0x20f440a84d3039a)) (q (w 0xe34344868b1062 0x2cde428838f0712 0x2c9451a82f50e5d 0x26c0d781e10f7a) (w 0xb2416c83450f3e 0x7341c1837f050a 0x39c3ec8183070e 0xe3441884d30a46))))) (q (q (q (q (w 0x2ce61c488450fe2 0x1ae2138c2710edd 0x161441e4b3b8dae 0x2cfe2f78603167b) (w 0x2cea5a0c38f0712 0x2cdc59c884d167e 0x2144287838f0712 0xe3c1c485848a1f)) (q (w 0x2cfe108831c9673 0x2b625a1c6d90d71 0x23925a2c4770962 0x214428788390212) (w 0x13dc5a28568968f 0x7140e487bd0f3e 0x142c59788350376 0x2d2e25a856c9693))) (q (q (w 0x2d245a34b4d8dba 0x13b25a3c50f1072 0xc9441a811d09ee 0xbbc2868b4f9076) (w 0x2d462858b250f7a 0x20525a9c4af1059 0x19a4345883116a2 0x21442878839168e)) (q (w 0x2d1e2f88b388a1f 0x2c945a7cb4f0f79 0x142c28682ef1062 0x28d45a74b518cd2) (w 0x2c8427a882c969f 0xe0c41a82a109da 0x7143848ae5024e 0xbd442287bd0286)))) (q (q (q (w 0x232441a4b21969e 0x2b625aac38b09ee 0x2d542b48477095e 0x1f640c18b2103c6) (w 0x19a4285850d0a5e 0x20f45a3884d1062 0x143c5a888150d1a 0x29845a483829643)) (q (w 0x2684382832b0ffa 0x20c42698b55020a 0xbb417a82ef102a 0x60c0f18b4f070e) (w 0xe340a589ef0fb2 0x2c00288450fe2 0x60e285850d0712 0xd6438e80b514ed))) (q (q (w 0x1dcc5358157036a 0x1fc4210838306fe 0x49c0e28009108a 0x5f40c187bd016b) (w 0x20d20c1cb210a1e 0x60e0c18b2f0d22 0x60c4d0cb2d1071 0xf5c2da41838a1e)) (q (w 0xc521ebc68f0c66 0x1b2a287c32b0422 0x1f6253bc68f0c4e 0x32438e819d0692) (w 0x2ac04786fb018a 0x156c23b80b70f3e 0x2442287f10842 0x2a41bf82850582)))))) (q (q (q (q (q (w 0xe0c0be81b90546 0xcdc52040a9839a 0x2ac37d871d016f 0xa8c05487fd05a6) (w 0xdfc1c181b9050a 0x21143f8838d0842 0x7340be838f0012 0x1ff4287883c8013)) (q (w 0x21342f782d51672 0x1a743458a470d82 0x199c15082708153 0x20541778933068e) (w 0x134c42880e70152 0xd1414288310a42 0xe340e6838306fe 0xe3c1c488450fe2))) (q (q (w 0x2ae41c80a9884e 0x6761c7838d016d 0x22f2138c54b1311 0x62400982a38142) (w 0x9c437dc847070e 0x15344e984e901b6 0x274a4c4c69109ee 0x26240f1818901b6)) (q (w 0x78c0c4498989ee 0x7244f3884c9643 0x26c2b4879f093a 0x62437d88bd0a96) (w 0x262426383951642 0xe241c68a1709ee 0x125c2b446fb9062 0x1a4c52c49898a96)))) (q (q (q (w 0xe341c584dc9693 0xe2c03183f8969f 0x1bec5984b518712 0x16da055c1830156) (w 0x153c36841838492 0x4c1c346fb8c5a 0x2d5e24e8b558032 0x4045acc353060d)) (q (w 0xfe25aec2ef16b7 0x5da5afc3890716 0x1a4c46e4b61812a 0xe3c1c58a2491bb) (w 0x2d5e2548b5696c7 0x2d961c783890b11 0x20f25b3c7091069 0x134c4184b6596ca))) (q (q (w 0x5f405a4b6981ce 0x2d4a5b5c7bd016b 0x2ac5b543f787ee 0x8445b24b5390a2) (w 0xc6418e833103ea 0x1a2c07080d906da 0x20c407b84d281b3 0x2d963ec8389071a)) (q (w 0x2d4c05580d90f7a 0x36605587bd1646 0x1f64591c36d11c9 0x205434584d301ee) (w 0x20c41c4838d164a 0x2d4c0558b6d8f7a 0x1a0c2e7859a96df 0x85c1d9831d148a))))) (q (q (q (q (w 0x254c59c882d107a 0x291c360884d0bde 0x134c073868b0d3a 0x148c3ec836d071a) (w 0x1ef459288150712 0x2dce142872e96e3 0x2dc44184b75833a 0x3641c38b6f1072)) (q (w 0x5ca055c0ab16a6 0xae08881af0056 0xe0a06cc2ef1469 0x211c5ab4b5385a6) (w 0xd0c1a086ce96af 0x153446188348687 0x2dc61ec883496df 0x176274805d09d9))) (q (q (w 0xe0a5bbc3e109d5 0xd544594b79839a 0x2df602d84ee96f7 0x55a5bfc1e30ad5) (w 0x2aec3674b8180e6 0xb9432c4b838d96 0x2cb65968850970b 0xe0c1bf82a716e5)) (q (w 0x2b9451a81b505ea 0x2dd20dac8450fe2 0x1fc41c1837f14d6 0x2c940da42a7908a) (w 0x5f4418852103a6 0x251a0dac7bd03ba 0x197c19241d383b6 0x1ef409381b483b7)))) (q (q (q (w 0xe3450b8172836b 0xbbc33349478712 0x13ac29a800896e7 0x254c41683db09f2) (w 0x148442886d7109a 0x20d40da88310282 0xcb2004c0ab165e 0x67c4a381750106)) (q (w 0x134c07380ab06da 0x2cf20dac38d0712 0x23441c783890d12 0x5040da86bf0bde) (w 0x2cdc35c41b58156 0x254c4268b410d3a 0x1f640da84f9105a 0x20c429088510a46))) (q (q (w 0x20520dacb310012 0x2ca44188b2511fe 0x240da87bd0d3a 0x1a2457a4009965a) (w 0x5419e8186836b 0x40440a868b11ca 0x134c41c88310fb2 0x2ac1c4838d1062)) (q (w 0x13ec56c48d18012 0x14d42b6856b08ee 0x78c1c6838b09b2 0x1b64004883911a2) (w 0x1ef2468c0091072 0x622384c8d10e12 0x14344e941898a16 0x245b6883891a3))))))) (q (q (q (q (q (q (w 0x19cc33e805c92a7 0x2c8436c856a95eb 0x153446884f7002a 0x20d44a984f70282) (w 0x2441c80ab0e12 0x13dc0a088c68e13 0x254e0e489e691a3 0x142c28688d11661)) (q (w 0x2b62468c85116d6 0x44c40a4b2988ee 0x5cc2758b6f0312 0x21400a814107b6) (w 0x1ef45908b3109f6 0x234400a8851016a 0x2ac00488390e12 0x5045a788348313))) (q (q (w 0x251c4184b2d823a 0x545908b2d16a2 0x20b459980b50f7a 0x234405a87bd0312) (w 0x20e4055870910a2 0x6f40a940098012 0x15a205ac0f70157 0xebc20841898946)) (q (w 0x13d45b341bd8946 0x7c609381f08e13 0xd14468c1c506fd 0x7c4590c1a9128f) (w 0x2da4384882d0012 0x7c65b28389071a 0x7c60f88b330f79 0x2312384c2110635)))) (q (q (q (w 0x2422462c6890c06 0x17c4af4b2d81ce 0x59c1c383b704c6 0x180c41f810d022a) (w 0x8442cb859b08a6 0x59e0f1868d0656 0x1f6241fc14111c5 0x1942599c1e313de)) (q (w 0x180c1b58b1d0566 0x2ccc42886dd11e2 0x2d7a478c847095e 0x1e7c478882d00ea) (w 0x59c478c7fd03ce 0x1c40ac416783e2 0x7945a9879e963b 0x49c0a980f70fb2))) (q (q (w 0x6b259bc1bb1062 0x1f640f288b10212 0x49c0a980e701ee 0x166c41881bb0012) (w 0x1ff410885970c0e 0x1a340b387bd166e 0x181e36d857082cf 0x181a458c01716ad)) (q (w 0x152445843f787ee 0x15c42b584a9093a 0x59c458c6db108e 0x434072416783e2) (w 0x2cde3408683027e 0xe1c04283db082d 0x5c1f44b37966e 0x1524239809512be))))) (q (q (q (q (w 0x15c42b3865111e2 0x2cdc1d78579108e 0x240f884af0766 0x2cf636d81670b1e) (w 0x23c41f4846f0ad1 0x14c0468095166e 0x12bc59e840f0832 0x59c0f885790012)) (q (w 0x2ca65948606966f 0xcac1088a170635 0x20c459b8b2911e2 0x1a340f88389071a) (w 0x5fa0b3c1670d06 0x49c4688ac9033a 0x3dc3ec81e50f3e 0x2c422838d09a6))) (q (q (w 0x5fe0dd84270712 0x7c40b387bd07ee 0x79c30341679062 0x1d423b87bd0f3e) (w 0x20b45af8ad900ee 0x21045b187fc833b 0x59c2df85cd07ef 0xabc4df85b682cf)) (q (w 0x24f432c82e7055a 0x79c36d868f0c4e 0x2d8c4208607084f 0x131c07248f18ffa) (w 0x26fe09f810d05f6 0x238627888e1002d 0xb7c375833304fd 0x81432a870b05c6)))) (q (q (q (w 0x17bc145861b0552 0x16242c285a70b56 0x21045b187fd0ba2 0xe2c5978835152a) (w 0x1442287f1108e 0x12bc17f838f0712 0x1ef40bf8830952b 0x181c59bc0951653)) (q (w 0x59c41e8a95095e 0x23c45944b3d83e2 0x20f454a840d167a 0x7c4257860702ce) (w 0x1ef44b48b70881b 0x21042e28427081e 0xe341c587fd16c6 0x2cdc20c4427895e))) (q (q (w 0x181c20684270ba2 0x1ef2206c1f1095e 0x12542ff80731666 0x1c44389875f0efe) (w 0x10762aa841d0842 0x181c20e819d0409 0x2b641fc828b08ee 0x103441685890b0a)) (q (w 0x141c58167107a 0xbfc0f8838f0712 0x5c5aa40058c76 0x6763018a9682cf) (w 0x195a0b3c84702cd 0x5045bb440d855e 0xf6c0de88e0883b 0xfda0dec0850282)))))) (q (q (q (q (q (w 0x2cc21fbc5c10b9e 0x185a0dec847037a 0xfdc20c44218536 0x1442303c497084f) (w 0xe1c10b859b0cf6 0x244df84c50a8e 0x6f430381670d1a 0x1a1a470c3f703e2)) (q (w 0xe1c17d84c90d1e 0x166c49382170d3e 0x105447083e90af2 0x1a34423816707ee) (w 0x7c400281bd0c0e 0xfdc251842687ef 0x26fc59843f783e2 0xfdc1d98427870e))) (q (q (w 0xfde0f881bd0012 0x6f41fb808d084d 0x1f620dec1f10012 0x5fc26980f71642) (w 0xfde0048389071a 0x1ef2213c5790b35 0xe3450b81bd07ee 0x24320dec8310712)) (q (w 0x2cac41846078a8e 0x6fc39748e181ce 0xdf41c1821f05ea 0x21143f88329064a) (w 0xcac08e87fd05aa 0x23c617f817b02e6 0x6ec0f389e70f3d 0xe140ca87d8924f)))) (q (q (q (w 0x20d41a2836d1212 0xb5c17d89bf063a 0x2343fe879f070e 0x23c404a8091010a) (w 0x2ce42fa858903ea 0x20c4004838f0712 0x249c5a388510d16 0x20f4002884d03e2)) (q (w 0x6a2478c8e1037a 0x21440bf87d906da 0x1ef45958b4701ee 0x20f441888e111e2) (w 0x144268009037a 0x6f61fb883082ff 0x27c2a4854f02cd 0x78c0d3879f0ad2))) (q (q (w 0x2b643ec8477091a 0x21340f880090a5e 0x20c40de87bd000a 0x15c21fbc17f105a) (w 0x12343cf81e70db2 0x21444168ad908ee 0x1442681f107ee 0x2da40de87bd02fe)) (q (w 0x26e2002c389071a 0x78c458417f8d12 0x1ef426981010fb2 0x20541c4838d164a) (w 0x6f60f880051062 0xfde3cf82d906f9 0x20d42a3854b02cd 0x2d142b4853509b2))))) (q (q (q (q (w 0x59e1c6838b07ee 0x59c2288b6f0ad1 0x78c0d381a9068a 0x1ef426981010fb2) (w 0x241c4838d164a 0x144708831102a 0x160de884d03e2 0x262a486a30a21)) (q (w 0x16ea0b3c69d0d81 0x25120dec69307b2 0x131402e41f186b2 0xfde16a86468717) (w 0x2372228c3550609 0x27c065479f898e 0x126432c44ad895a 0x21143f887288fb3))) (q (q (w 0x1fc600289a08e53 0x20f600281dd1071 0x2c942918127054d 0x1441c87f11062) (w 0x8dc2eb42a7907a 0x20f631686508fe3 0x13a2458c62d0cb1 0x7341bf48e187ce)) (q (w 0x1afc493c34511e3 0x26860dd837e928b 0x20e415380a90f79 0x15442764005800a) (w 0x131427640a9898a 0x1ef60ef89e6854f 0x5e24dcc4af0831 0x1a2446c4a17810a)))) (q (q (q (w 0x1a743018b3a952b 0xcec35f4a978d12 0x2c8626389d295b3 0x1a34108810d0635) (w 0x2ca62a686ca964b 0x8624ffc54f13fd 0xd541bf4295852a 0x10ac24e89409657)) (q (w 0x22fc19349418db6 0x4c00c878a9663 0x2b0a599c871002e 0x1a4c27584ed07c6) (w 0x2cde04f81a69587 0x2ce610882f9062d 0x16d259dc4bf09b9 0x14142144b3d8d1e))) (q (q (w 0x16ea5a2c44b1683 0x2d1e31385bb8d1e 0xdba5a8c0390431 0x1e525aac0f10206) (w 0x1f3c00980170032 0x181e262860696af 0x4bc5afc8bf0649 0xa6419d827e96c7)) (q (w 0x2aba5b2c6bd0d72 0xc1a557c8a30026 0x13145704837906e 0x72c2ad4ae18d22) (w 0x4a426d4b678916 0x184c2ce4b69897e 0x4f451682068c27 0x1c9439086ed0e1e))))))))) (q (q (q (q (q (q (q (q (w 0xafc23a8638945b 0xc9c02584dc8c73 0xe7c2c44b6b827a 0x1b5429a84da96db) (w 0x2dc62bc8a5e96df 0x22aa5bac693156d 0x1a1418d4b77868a 0x189c347896c970f)) (q (w 0x17bc1a286c09713 0x77c5c5c649070a 0x29625c6c2d9091e 0x114c1db4a598af2) (w 0x1b5433e84f2971f 0x17f62fe86b29723 0x16e23ecc62d0fb1 0x23a25c9c22f07ba))) (q (q (w 0xd144854b9589f6 0x115c14d8614972f 0x261627d89849733 0x15c25cdc09502e5) (w 0x11dc2ad446b88d6 0x1e7e09f879e973b 0x23b24c1c3bb1305 0xe41db4b9f81ce)) (q (w 0x2e8e1a286be9743 0x15ba46ec4f911b9 0xff25d2c1e7096a 0xe3c3aa4ba780c6) (w 0x1d4e1c787528eab 0x15da21ec38f0879 0x115c210438f871e 0x111632084448843)))) (q (q (q (w 0x1e7a2bbc6d71711 0x1b6c4f6479f89f2 0x262627a898893db 0x2cda0cec6890339) (w 0x177c5a24b3783ca 0x2ce63468b38968b 0x212a592c32b1649 0x1904525484b8d3a)) (q (w 0x292e0e48ac88c83 0x283a4a0c4371281 0x1a4455e4a0f8bbe 0x1d8e3478762957b) (w 0x23b2564c2fb1649 0x2d545064b2583fa 0xfe4241847900d2 0x10a2241c1ef07ea))) (q (q (w 0x2e262898a0d8a3e 0x28a25d4c5751275 0x2a72079c1ef01e6 0x24843e04a298032) (w 0x2e5c40b4921933a 0x2e640d7499d905e 0x24ca5d5c6bf153b 0x80c1844bad8446)) (q (w 0x2c460f78b10975f 0x2d2a5d8c6d9123d 0x440c64b4b8db6 0x6b64f1821b035a) (w 0x1afa5d9c69f11fd 0x12bc27f4bb588a6 0x29ea5dbc56b0ada 0x1ca60f782db0e52))))) (q (q (q (q (w 0x16a253dc3350645 0x2ee6152895592aa 0x5525ddc3c30b4d 0x13dc5d24bbd825e) (w 0x198c1844bbf8a9a 0x2bae1958aea9783 0x16125e1c44f0c29 0x13142794bc58be6)) (q (w 0x14642144bc78d22 0xc9a5e4c1ef06de 0x18925e5c13505ee 0x1bf40824bcd8552) (w 0x8225e7c1ef0dc2 0x45457f4bd18506 0x4fc086817495ff 0x2cc60978b3097a7))) (q (q (w 0x1a3c2de85e9132d 0x161414585fe932f 0x15aa5eac6610b12 0x4f45e7446b88d6) (w 0x13ca5ebc12f026a 0x15b25ecc6910a9a 0xaa43234bdb8952 0x134440b4bdd8542)) (q (w 0x283a5efc5f10fb6 0x283e3218647050e 0x13aa56ec1d915b9 0x266a5f0c04f00a6) (w 0x136a5f1c69307b2 0xf4226dc1290a82 0xe9c2694be58e96 0x1d1439186e501f6)))) (q (q (q (w 0xca450a804b07a2 0x12fc338854112d2 0x1b0a1d3c1ef0252 0x127c00946c385e2) (w 0x184435c4be78956 0x7140ab4be99092 0x156a5f6c12917d7 0x7bc4c64bef8886)) (q (w 0x1b860f786e0931b 0x1b92006c1ef0019 0x7bc49146e583de 0xdbe0f7836e9247) (w 0x1bb2373c1ef0dcd 0x7bc39246ed83de 0x1c9e0f787268e4b 0x1baa390c1ef0e41))) (q (q (w 0x7bc38e46eb83de 0x23d60f788f48e3b 0x1cba530c1ef14c1 0x7bc54d472f83de) (w 0x2a1e0f78a869537 0x280a545c1ef1515 0x7bc5694a0383de 0x24960f7892495a7)) (q (w 0x2d5241bc1ef106d 0x7bc5164b5583de 0x28b623c88f483df 0x1c6637687190451) (w 0x6e25f8c74d0ec9 0x2962022c1b7008a 0x1bb439241b78b82 0x21e40fe880494b3)))))) (q (q (q (q (q (w 0x2fd610e825c97e7 0x122e432848b0f69 0x1f45fbc6e10de5 0x81c376871097f3) (w 0x2ff6244864697f7 0x6400980170f7d 0x12943284bff9116 0xdbc2144c018c12)) (q (w 0xc9c33185a89807 0x301e0fe8308980b 0x6ba604c6690d71 0x5ca605c29b0532) (w 0x2fea5f0c14117c2 0x30361828307004a 0xf0c1e28b550879 0x30460e2859e981f))) (q (q (w 0x2f3a48cc4f91231 0x14dc3a84c13819e 0x113c2b44c158a76 0x30661cd8c02982f) (w 0xbbc60dc12f0649 0x307e2f386be983b 0x10c42ca8ba10b2d 0x2aa25d0c5eb0bce)) (q (w 0x14c1f24ae995d2 0x308e2f8858a9843 0x306a612c5bf0b6d 0x60a60dc31705da) (w 0x60e2f585e904a6 0x309e2db805f0b69 0xf42614c5eb0bd2 0x21fa615c7510e8e)))) (q (q (q (w 0x1a2c35d4c2d9616 0x21c2617c5e70bda 0x44c618c7eb0a5e 0x30d611182449867) (w 0x5ea61bc11d1181 0x13ca06bc17901ae 0x88c5724c398cde 0x70e0e181569877)) (q (w 0x1b4434885351859 0x30b62f485ed0d9a 0x2cc261ec5f911e9 0x19c44384b318446) (w 0x310601b83b6987f 0x2ffc621c52110e1 0x10ee21d8431086e 0x2f92622c68f0d99))) (q (q (w 0x2cec4384be586de 0xc54620859c988f 0x17ac2f384310d1a 0x31262f886449883) (w 0x8c2625c8a71146 0x19944b44c299852 0x2d442ca4c4d864e 0x30a42db4b518b2e)) (q (w 0x313e25f88709853 0x1b02623c11d188d 0xba2628c8a70d16 0x9ec13b85c50b92) (w 0x31561a2831c98a7 0x17a425a86db0ca1 0x313c26c4c578bce 0x444085839298b3))))) (q (q (q (q (w 0x30a262dc1e102e6 0x9ec2f585e90d1e 0x222c0eb83829853 0x193c17382c1177e) (w 0x9ec13b82e91852 0x317e1cf887098bb 0x110c282845f1805 0x136426e83f5019e)) (q (w 0x177425f839f09a6 0x14b43a84c61908e 0x17743738bcf0a36 0x8744cb4c63908e) (w 0x9f413b8bcb18cb 0xd544534c678bd6 0x318c417c82f133a 0x318426983bd18ce))) (q (q (w 0x1bc034839f097e 0x14844454c6380ee 0x23fc0b988a709ee 0x31743f581e10226) (w 0x30a432782e70bda 0x317613d827705d2 0x90402d81fd104e 0x1a4c2de821d0462)) (q (w 0x1dc3e78c6310fe 0xb042f585e900c6 0x224c62988610c9e 0x9dc1748c290b7e) (w 0x912631c80f04f6 0x17ac13e8c6318ca 0x318e13b880f0582 0x16cc3278ae918b9)))) (q (q (q (w 0x21fc031894b0f9e 0xfe4034806f18c2 0x318c1dd880f073e 0x9dc17485bf1126) (w 0x30a4629886104f6 0x193c1cf882f104e 0x16fc4498c5310c2 0x9ec13b82e91852)) (q (w 0xe0a2d9c871101e 0x2ba60e6882f8582 0x237c2cb4c299116 0x179c13e827b1126) (w 0x43c39a48df8bd6 0xd6c18a87eb022e 0x2ec4453837d068a 0x30a416085e90d1e))) (q (q (w 0x16cc124824d045e 0x4bc50e89688493 0x17a412489c6943b 0x19a436042498bd6) (w 0xd5410e88a70b6e 0x17b41be8933068a 0xb042f585e70bd2 0x21fa124c249104e)) (q (w 0x1f3c27b8171165a 0xfe423b814f0ad2 0x474438839f12b2 0x271e0dd82ef064a) (w 0x1f3c1f18a1d10fd 0xc7c08781130726 0x2ec44534b2d8776 0xc5459687eb06b6))))))) (q (q (q (q (q (q (w 0x16f41dd89c7104e 0x30a42f585e90306 0x218412c824f04b6 0x170c449838318a6) (w 0x16cc124837d068a 0x1b0445341838582 0xc5c4138355138f 0x60c12986690cf2)) (q (w 0x92412c837d068a 0x16cc16085e70bda 0xeec29a8c588307 0xf8c43f81830493) (w 0x15345bc888a965b 0x2cb41f281830582 0x9dc4cb4b2d886e 0x2cf2629c5eb04fa))) (q (q (w 0x17ac2f48c53049e 0x92443f424f8b66 0x93c596818307b2 0x1fac1ad89c68307) (w 0xd142f385ed15d6 0x1b041728c4a8493 0x76419487b10b4a 0x9243e78a1d025e)) (q (w 0x237c1c1837d068a 0x226c16085e70bda 0x1a4443f86790306 0x230c41342498cd2) (w 0x1a4443f8249049f 0x16ce2a685688493 0x17a42f6854d0da9 0x271e0e6888b11bf)))) (q (q (q (w 0xd5445386d90d7d 0xb042f3837d068a 0x10a4099836e943b 0x276426b83288267) (w 0xddc09d8b6e89af 0x9f413d85e90bda 0x2cb60e2838295d7 0x313c5754b6f8f9e)) (q (w 0x312e012820495d7 0x313e1248aeb10fd 0xa36144828d0b0d 0x9f413d8377138d) (w 0x313c12482c10706 0x271e160837c8493 0x17a42f686911651 0xd1c1a887269653))) (q (q (w 0x22c1078262989f 0xc6c089837498a7 0x316613e8277062e 0x238262ec091082d) (w 0xdbc3a548e180ba 0x13e462e4c61879e 0x2ea61cf8ba898bb 0xb9c1748c571851)) (q (w 0x92613d82770492 0xe1203dcbf700f5 0x1c3c3904bf78512 0x1c8c28c8a7c9853) (w 0x2b54248875b0e72 0x161432480290882 0xb0442385dd0b0e 0x17c40c1889b0aea))))) (q (q (q (q (w 0x2cc1f585cf1126 0x10c41db40b3914e 0x13dc4f081708883 0x11040078aff006e) (w 0x167436c81e718b2 0x27862f585e70d1a 0x28d253ec9471881 0x3106346831b05da)) (q (w 0x27864f08a7d0f9d 0x271a623cc4702e1 0x174c4f0882706aa 0x96c12982590166) (w 0x228c17582e9114e 0x9ec13b864f0db2 0x2ba444582490306 0x27861aa884e8167))) (q (q (w 0x1a3408a84410b39 0x1ae2220c5eb0bce 0x27844538c578d12 0x311c0738441104e) (w 0x226c1e185e70bda 0x2ca443f88610306 0x29f4413444183ce 0xe1253ec0e713c2)) (q (w 0x31044138355038a 0x315a53ec2c114fa 0x229a620c5e70bda 0x11043e78c4114fa) (w 0x9642e785cd05d6 0x9ec13b825b04a6 0x2ba444580b30492 0x88c534832284b7)))) (q (q (q (w 0xf0c0c1889b0883 0x60c44d8b2910fe 0x203c17485cb10c2 0x92413d827704b6) (w 0x96e574888b0166 0x135e11184d71661 0x2ca443f81831136 0x1f3c0f38b9494d3)) (q (w 0xb9c17485d714d2 0x60c13d8277101e 0x19a457541839126 0xc5408987cf1836) (w 0xd541ad88270fd6 0x94c160837d068a 0x21fc124818304b2 0x2ba444580b31652))) (q (q (w 0x2874413418384b6 0xb041be8345185e 0x229c574888b0166 0x6ec1c140b38306) (w 0x92603b82468307 0x1e22129c05f16f9 0xf0c43042598e4e 0x96e27b84fb10fe)) (q (w 0x2924173c61f11e9 0x27ea174c8470bba 0x78448a45d781fa 0x28761a2837c922b) (w 0x2ca41fd83c310fd 0x10c43d884b900e6 0x12d44308477086e 0x162457185848973)))))) (q (q (q (q (q (w 0x29f617a832294d3 0x2b8e07e839f13f5 0x91a574c7110409 0x1252575c1f90596) (w 0x1b6c4454a5194a2 0x10ea598c8a31886 0xea42c44b7d895e 0x12d43d84c1b83fe)) (q (w 0x30be0ee81d91116 0x17a432b8b7d10c1 0x1ec25bec0b30bce 0x195c61784b516a6) (w 0x310605985e70bd2 0x145429284630ea1 0x1b9c620888b0ab6 0x56402480cf004e))) (q (q (w 0x7b403b83fd02ae 0x11dc42385dd16fa 0x179c2f48657185e 0x174425c41ed8166) (w 0x7b440785c71136 0x17a405986530cae 0x2cc421d88a30bce 0x1b5c45141ed8f9e)) (q (w 0x12e60f6843b914e 0x1ec41698381183d 0x203c0f688a7096a 0x17a425c8657185e) (w 0x1f3c45180b30bce 0x1ae43348aa89663 0x2cc4445855b0a6a 0x12e432b8477185e)))) (q (q (q (w 0x2cc2f385e90bda 0x7b445387cf1146 0xe761ce8a908973 0x1ec40398c5f07f9) (w 0x247a554c477096a 0x222c2ad85351812 0x30bc43088931552 0x195c2e885cd08ee)) (q (w 0x229c25c843b0ca6 0x17a42f688a303da 0x7b63e780b30bce 0x17b4345836d0d81) (w 0x12c42b4443b8bce 0x1fac21d88268973 0x1c8411086e68877 0x2cc634486c09553))) (q (q (w 0x1f3a5bec2d506f9 0x1a4446f4c09838a 0x307e111889a91bf 0x7b440782d516dd) (w 0x48c096836e96df 0x21fc36c8b288247 0x1f3c0978c3e9653 0x15d41cf8a36985f)) (q (w 0x3106168837c987f 0xddc46f4c5786b2 0x222c46fc27d04f6 0x30be617887f18b3) (w 0x1b041a3868b104d 0x144c23f834511ea 0x2fbc1bf82d10592 0x17b40ee8a3f0ab6))))) (q (q (q (q (w 0x7b442385e70bba 0x21c445387cf185e 0x7b46218c2e83db 0x3f407b843a83db) (w 0x1f40e785308877 0x1d443a686f70eca 0x8c1f78043088e 0x167c5de890908c6)) (q (w 0x177421d8b3b0a0a 0x7b45b78237108e 0x21c43e7812f114e 0x73e44588a71652) (w 0xd441a382c911e9 0x3ec02186e68877 0x167c4b4815701da 0x177425f8c15025e))) (q (q (w 0x1bde3e781ed108e 0x1a44594c3770da9 0x9f413d85e90bda 0x1bdc43f81ed0a6a) (w 0x1bde3e781dd0a3e 0x17ac2f386890b39 0x30be07e8a1a96df 0x31320e7c6f7039d)) (q (w 0x1bde09780430082 0xdba0e7c1cf10e1 0x14140f64c4d8096 0x1b9c295875098bf) (w 0x25a40ab84630dee 0x177407680fb025e 0x317c25f81ed108e 0x30242cf87cf039e)))) (q (q (q (w 0x1c520f6c7cf10fe 0x110c32447158e3a 0x7b60f688708f9f 0x7b2604c6931135) (w 0x1c5411441ed98b2 0x73c62181ec8e2b 0x7b616a8a1c839f 0x224a50ecc33039d)) (q (w 0x1fac5b78353122e 0x39c0888035006e 0x2940d74035839e 0x1b6c25a85b0814b) (w 0xb5416988a30f62 0x18c02882450466 0x87405985e704f6 0xddc6164233901e))) (q (q (w 0x9f413d86d90b63 0x1a345d0491790e2 0x226c2ec8c3f1126 0x2e86451887110c2) (w 0x15745d0868f1651 0x9ec2f485ed0db6 0x2ca60e784fb04fa 0x16c613e827b0b61)) (q (w 0x245c45388711652 0x228c23b8af29653 0x224c1cf88fd07fa 0x22c3d887351592) (w 0x17a40318083011e 0x2ce0e780b30bce 0x17b42b2855f1171 0x157e13e827b0bd2)))))))) (q (q (q (q (q (q (q (w 0x265c2b2c21d0651 0x4741dd825b1136 0xcac0598171188e 0x229c50e855f1652) (w 0x13ec4308871122e 0x73c2f5827d04ee 0x265c20585b684b7 0x1ec41698c351136)) (q (w 0x9f42f482770122 0x102e03181cf0bd6 0x1b6c5d08c21132d 0x10dc13e82770b62) (w 0x10de11984d50bd6 0x1a3c1698c351135 0x10dc048840b0f62 0x203c0e780630466))) (q (q (w 0x102e0f18c308467 0x28740e7823302e6 0x73a119c917114e 0x8cc438440b8816) (w 0xca42de8c1e8467 0x17a42f686d5136e 0x10de08e880f0bd6 0x226c2afc2230651)) (q (w 0x14d41dd84370d1e 0x47440786711676 0x222c12d823310e2 0x218405988708467) (w 0x8cc195817b130a 0x245c4538a1d0816 0x93c44581cf04b6 0x8ce0e4837e8167)))) (q (q (q (w 0x222c05988df10fd 0x93e3308a748167 0x14f412dc13b16bd 0x10de09d8b088817) (w 0x24ca2d8c0b310e2 0x2ca445c37d0472 0x8e418248a391e2 0x22e6177837d1266)) (q (w 0x1b5444d84e70b79 0x26d419382230d22 0x9ec2f485ed023a 0x2d82273c80f0bd6) (w 0x24643d848df89f2 0x2cc0e781bb03be 0x21c42908c50922f 0xd1405985e70bda))) (q (q (w 0x1b02413c8271146 0x26d62f385ed0cde 0x73c46e8bad1135 0xe7c5e0893a943b) (w 0x2dbc4498af383fa 0x26d450e8861076e 0x9dc0738035115a 0x203c43881cf0862)) (q (w 0x169c53a82e8806b 0x226c0fe857514e6 0x13bc46e88930776 0x1b04334866f0d12) (w 0x13e448b8bef0a26 0x21fc0e785e70bda 0xd1c1a883450b62 0x228c4388355114e))))) (q (q (q (q (w 0x2a2a13bc8270166 0x874120895d0586 0x120c28f83bb0b7a 0x24ec2c5889b1782) (w 0x17a40fe839f1752 0x2cc42385eb0bba 0x179c2f68b3085d3 0x30241744483868a)) (q (w 0x21fc24188931752 0x229c1a383510b62 0x209c451887106aa 0xd413b42e9901e) (w 0x229c1a285b110fe 0x228c1a987eb06aa 0xba4430880f104e 0xddc17784e6806b))) (q (q (w 0x21fc13e827b006a 0x13ba01ac8270b62 0x73c27c83db0d22 0x1c845ee85fe84ef) (w 0x161437384790ef6 0x147c33084c31246 0x224c1cf8baf09a6 0x24cc47681f516de)) (q (w 0x9dc43083b705de 0x42c4da8735007a 0x177421880e70222 0x16c443f81cf108e) (w 0x229c1a38351068a 0x21c41a987eb06aa 0x120447a42778166 0x78428987b11496)))) (q (q (q (w 0x245c0b9855b17de 0x211c2ee84f9012a 0x23d20e7c0b3039e 0xe0c28984790542) (w 0x211c2ee855b17de 0x218449981cd0166 0x16c443f8277039e 0xd4c3f5834706a2)) (q (w 0x209c05988a310e2 0xd64138c37006a 0x290a059c1df16a5 0x16c443f85e90bda) (w 0x9ec1bb80350a6a 0x13e45cd403584fa 0x9de08186e6839f 0x10c13dc04b0489))) (q (q (w 0x117c323427d87a2 0x7644f342e988ce 0x7fe0ff82468863 0xdf2240c04317d9) (w 0x27f20c9c3830326 0x5341c144838db2 0x5445fb8208829b 0x19120a8c2450482)) (q (w 0x1c440a885a5168a 0xba41e686ed06de 0x12fc0a6867109ba 0x53616a80ed01f6) (w 0x48c1b783cd09b9 0x139e1d28a9082a3 0x199a2d8c6dd1541 0x1d9429845dd8a12)))))) (q (q (q (q (q (w 0x108c29845e78e9a 0x17a637c807c8847 0x1b6c5db45eb8852 0x1374032827a8bdb) (w 0x2a1a13dc12306de 0xf1422187f90a0a 0x118c07d8a2b073e 0x1d3626d84288e6b)) (q (w 0x1aca3d8c68b1645 0x178460147eb8bf6 0x203e1118a091796 0x1d1411d81f30e45) (w 0x203c5f283d11796 0x111c1cf83a90dee 0x2cbc2698bbd0a0a 0x19c425f896908c6))) (q (q (w 0x1fe45e4480f825e 0x28ac1cf87350886 0x3b407d846317ca 0x1cd411083288e6b) (w 0x25a4597880f09ae 0x135e0978671097e 0xea40ec86f70bd5 0x2ef42828447073e)) (q (w 0x2cbc2f5c4d30b3e 0x19c425f896908c6 0x139c5a04827825e 0x118c597857502a2) (w 0x4bc33884bf12d2 0x203441380ed01f6 0x1ec4409484789ae 0x2e2421488070a56)))) (q (q (q (w 0x118c597836f0a0a 0x4bc33884bf12d2 0x3dc3ea80ed01f6 0x209e26b880d104e) (w 0x209c1d3c3c5074d 0x118c26b880d108e 0x2cbc09789690ce2 0x118c38f44d7897e)) (q (w 0x54c0918b88904f 0x90a091c5590a76 0x19426e88478096 0x139c3a6412d825a) (w 0x25a4231857502a2 0x3ec0978671097e 0x1cd20a8c80f01da 0x118c4078151074e))) (q (q (w 0x4bc33884bf12d2 0x25a423185ea82a3 0xe9e0978671097e 0x17f22f5c7610a61) (w 0x1c7c47a87770d2e 0x1a5c35945fd8a32 0x1c7c2fe85ea8e6b 0x1d3632188a08bd7)) (q (w 0x1d7420984910b96 0x22243d7873b0962 0x177c2f0889110be 0x1c42ac892b075a) (w 0x118c031807700d6 0x13740aa81530776 0xe641c484470252 0x135c25f84d30a0a))))) (q (q (q (q (w 0xb54122473b96d2 0xdbc5e8812c8ebb 0x199a096c71304f6 0x14ac214427b8d36) (w 0x1dc61d8be48d37 0x118c0e28bed1466 0x4a45a78b6909ba 0x12fc39d80fb01da)) (q (w 0x90c5e882448e77 0x8c1f7892a901f 0xfbe26e815508c6 0x1564430c02302b1) (w 0x48e25f84d30246 0x111c338850507dd 0x4a41f7c4bf09a6 0x135c40687fd10e3))) (q (q (w 0xb64324487f8e76 0x10a4240836e9127 0x1374231880d0ffa 0x2c8c40944818a0a) (w 0x1a3440384810a56 0x3b407d84d71012 0x19c443f80f70faa 0x120639d84bf0252)) (q (w 0x55c021836f1711 0x20343fe848103ba 0x118c43f80ed01f6 0x4a433884bf09ba) (w 0x7440ac44818e76 0x20540a844d780ee 0x232a0a8c0fd104a 0x1a741e886b9029a)))) (q (q (q (w 0x2fb403b80650db2 0x1d2c09484dd08c6 0x12fc0768815025a 0x20844158689103e) (w 0x1a6a032c0fd02a2 0x3f4096854309b6 0x209403284bf01da 0x3f440a8b6902a2)) (q (w 0x552032cc110902 0x3ec0358a710366 0x2da2032cb6900ca 0xc2a032c0650a7a) (w 0xe9a035c3510402 0x1fec07e880d0ffa 0x1ff443880650902 0x1943fd80fd101a))) (q (q (w 0xd643f5412d8902 0x1edc3d887d2829b 0x103a0a8c7bb0f8e 0x1e320d9c5c5095e) (w 0x1b6446243d1810a 0x20ac41088290903 0x17aa34dc81f09b7 0x17ae28c88f50696)) (q (w 0x300a39ac34b0e69 0x270a39dc3a1077a 0x282a3d8c5c10af2 0xcdc33347eb85aa) (w 0x231447f87e490e3 0x227243fc69d0dae 0x1ec644a88630f62 0x3fc28d852d1805))))))) (q (q (q (q (q (q (w 0x1bfe00f86fe9137 0x228e00f8025048d 0xef4453ca5107f9 0x17942f18666915b) (w 0x23762e28b469197 0x245e22e84650c85 0x16fc31385791679 0x1cf41de83ac9277)) (q (w 0x14c43b087650e3e 0x1d3c3aa473d888e 0xe3a3b2c3bd0786 0xeb449587370792) (w 0x1cf435786670eca 0x1d3c13d438f888e 0x2e5213dc3bd0eca 0x14643a8473783c6))) (q (q (w 0x106c21149b58a56 0x6c60d883388837 0x177219cc2cb1445 0x7f4223873b0eaa) (w 0xbbc46588ed09a6 0xff2211c3c3097e 0xaaa4e1c9330476 0x111c58842ab91ce)) (q (w 0xcdc3b848e789a6 0x7ec47647718a12 0x110c4e141fb8206 0x1da426885090a62) (w 0x1dc418249c38202 0x199c4da82ef1386 0x12fc17788cb181e 0x21c418343bd877a)))) (q (q (q (w 0x1d9439d82f304f6 0x21fc3d8427b897e 0x1b6436b888c8ecb 0x9ee1e2827a8ee3) (w 0xe6e1cd83c50e75 0x4e426e8043108d 0x211e22486488f63 0x1f3e2f3844b0f9d)) (q (w 0x1674018c0310529 0xba428287ce852b 0x281442384288f9f 0x137409a86e0908f) (w 0x111c298873d0ec2 0x35609a80d48e7b 0x199c23385ad0ea9 0x1dbc2118429043e))) (q (q (w 0x1bb4473836f03de 0xd340c880d5001a 0x14145b588cb03f6 0x134c22382ef060e) (w 0x3647681f7097e 0x1b9c13d813509b9 0x1cf429d8c151256 0x134c2828447001a)) (q (w 0xbbc5b588cb03f6 0x88c5f2400d897e 0x4ec26e8327077a 0x1b9c5aa82ef097e) (w 0x1da4080841b01e2 0x7ec585800d16aa 0x1425f82ef16d6 0x3563138c44801b))))) (q (q (q (q (w 0x36585853d0019 0x7f454185050a61 0x145aa87690202 0x64429d8b888323) (w 0x340fe88ed16aa 0x12fc17788cb16d6 0xfea006cb0b000a 0x10f41d685ad0476)) (q (w 0x189c61241918e82 0xfe20f7c68f0af2 0x17f213dc3c500d2 0xdf429582c305aa) (w 0x119c1b78190869b 0x1374099813508be 0x14ac357838f0cce 0x23b428283070a42))) (q (q (w 0x232c0fd852f09a6 0x4ce25f82ef16d6 0x26d20c8c2230b59 0x1b9c465838f8a86) (w 0xbbc5b5813301e2 0x2c2c0fd8005097e 0x87c4994133801a 0xd3c1ae86ed0e4a)) (q (w 0x7f4476830501e2 0x7ec4658b6b0266 0x1425f800d05de 0x1f1c5db87d0801b) (w 0x207c36e88288267 0x108e39f8710877b 0x11c1fd880f075a 0x118c22f84dd007e)))) (q (q (q (w 0x11c26e45318002 0x1c441e28069101e 0x4298874f1256 0x13741e6827c8a63) (w 0x1ec413d813917a2 0x1d1407780ff1136 0x1d3c39185e70e22 0x226a09cc4d1097e)) (q (w 0x1cec61540ef81de 0x20ec26e822305ee 0x12fc09d85431322 0x9f60f788a084f7) (w 0x9ec44c88910fd6 0x264410e82210446 0x12fc26984470a0a 0x1a3c31a8bb0879b))) (q (q (w 0x1cee2df85948bfb 0x90a39ec1351425 0x2f2c1b780290046 0x1d8600283cc8e83) (w 0xb544518193179d 0x7bc4144193800a 0x22623b7c8211046 0x2f9213ec89104fa)) (q (w 0xff23d8c0270736 0x110c5e78765003e 0x9f43d8813901de 0x88411181930ede) (w 0x144c8873d043a 0x12fc09d84dd0776 0x4e62a085430ec2 0x227c13ec1ef1151)))))) (q (q (q (q (q (w 0x87411082230326 0x4e444b89910e7a 0xb5432441398ec2 0x6640ca837e8327) (w 0x2c2c00681388333 0x15e439d4761825a 0x9fe01a827e8e77 0xda21b3c03506cd)) (q (w 0xd41b54369806a 0x4e01a801286d7 0x6200bc035002d 0xd45264019806a) (w 0x1dbe01a8b648ecb 0x28a23d8c03517cd 0x1aa409c4035806a 0x8dc0328b0b001a))) (q (q (w 0x2f2c37f81048273 0x2c2c29e81388dff 0x22843478a5c8273 0x822407c7eb1132) (w 0x1a5c52048718516 0x27f600987fe9387 0xd361a682cb06f9 0x199c12085a30ea9)) (q (w 0xd643578a610412 0x1d3c387834d0696 0x34426e8463136a 0x3425f8bcf1826) (w 0x2c2c2828065000a 0x17aa1a6c52b046e 0xb0c16582d50a86 0x8844c845eb9146)))) (q (q (q (w 0x17ac4f7834d0eab 0x1458589ef0a56 0x2d2c052434d886e 0x85410b81e317b6) (w 0xd1418e86db0fd2 0xbb434688a10a5e 0x224444487eb1472 0xd343e688251196)) (q (w 0x14d40068065097e 0x39c11b81391616 0x2c2c00283cd086e 0x2942918760814b) (w 0x283c13e434d846e 0x8741118bcd113e 0x22943a78787112e 0x134c298874084fb))) (q (q (w 0x2e24383827d0dfe 0x14dc1a685570a3e 0x29445287610a76 0x3458584bf0272) (w 0x29611b8065000a 0x4ce3e886db0265 0x2c2c00286e7071d 0x1d5405283a90e7a)) (q (w 0x9f6331883a8273 0xd3605281390b12 0x41426e88270df9 0x134c1a6802517ae) (w 0x12fc282873d0272 0x194002800d1616 0x36297852b046e 0x12bc27d81e30ad1))))) (q (q (q (q (w 0x14bc42f88890fd2 0x1fe4450839f0a42 0x19400687cd0fd6 0x29411b8b0b0a6a) (w 0x115c6058614801b 0x1960d78a470d82 0x139a09cc0190f19 0x142f3827d84fa)) (q (w 0x141421b800d014a 0x1a2c032434d9616 0x1e4a032c36d0d3a 0xe3e0098019002e) (w 0x14b444d827b09a5 0x26441a6873d0442 0x141400284bf0a86 0x2824407427b9616))) (q (q (w 0x17840528b0b0a6a 0x36006827b114a 0x296006812d0f71 0x4b6231845f07e9) (w 0x9ee04a85d11371 0xd3600c801713f9 0xf3600980190ee9 0x10de33c82f913bd)) (q (w 0x1a245d8864b1755 0x1a7435e86bf0cd2 0xbd439345318ada 0x17ae04d803a8a6f) (w 0x2fb41b7804309b9 0x192e25f80ed0252 0x264439e8c4d09b9 0x150437fc4290276)))) (q (q (q (w 0x170c21347078a86 0x4c00b81388e83 0x1d5627d8b9a8273 0xc14606828306f9) (w 0xd1c1a887248ec3 0x203e1ad87d48f27 0x207a413c1e31309 0x257a44dc7c701fa)) (q (w 0x1e62465c4fb012a 0xf1426e495f83b2 0x27f61b6850e878b 0x162213dc4fb04f5) (w 0x10dc18d4a138aea 0x288e1088a1d8d16 0x288c4e286b70b39 0xcac34582110a1e))) (w 0x1447 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,123709756686490),(6,5839167529),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(21,65288930955623952536486021),(24,98967322140813),(26,981897982156251301),(34,51679194202119),(43,13825794191),(46,9076798002144061571207),(48,64987179143083960426365063),(50,9335079421528614609044),(53,55528894341140),(61,178283313818643190094904737796),(82,92369177993301),(83,1067447680156934276),(84,1108005919353659542),(85,15944596504596),(89,6509895697),(90,46731190542358),(91,53881573187643),(96,7047444454062500708488),(106,1153058959735447742),(107,7969822190145161552008),(108,434201),(116,8412530502476195242009),(119,32039670517597260518432774),(121,14942159953224739758086),(122,238708374383042582),(132,1548320),(140,85772108734599),(143,17593863929875),(145,262472608284899506942170570772),(150,52232104517700),(153,557140120957336858682270154776),(156,1135026966690889852),(162,14362542231),(163,9076870068535266418886),(166,68727664844845),(168,5608368697541545656344),(179,139104597409980),(191,9445872513900143747260),(193,1318960),(196,8302034751047589240992),(200,60480052314153),(201,62129655382057),(204,237589),(205,102265387180181),(206,9445872508951535780027),(214,4624929188316085767854326434472084),(216,4501275802401721557015),(217,72846304040972138493558980),(218,1153060609606951141),(219,9076870067985376272585),(222,8781695141207319584934),(225,13745371881480),(231,64987179156600257604927636),(233,508960090515251217),(237,1007638),(246,12684501033),(247,132506655170726),(248,68727664943149),(249,7181475876),(253,46732801286149),(255,454889953395015685),(258,10773132750418941878276),(259,10773348923201055662084),(260,10773348927599370608644),(276,10847144907794660253702),(281,491537),(292,328789163828871193),(295,463924093503791136),(297,9076770979996205637767),(300,1652879341253935148),(301,770135),(312,8302007728900203405472),(315,119989023840511190087385094),(316,1135011021691650204),(317,8892344063958235553945),(318,55531176370253),(319,12483674284),(326,55531914371117),(330,604186074244249544311061151885),(337,65894021054729772913016965),(339,9076798003793396162710),(341,495423450023059494),(371,18777597050402363529304283675741339692),(372,62128782958640),(394,846777897163456660),(399,6936804533563372576901),(412,24741763350557),(417,1153056759436763291),(422,981897982156111924),(431,562996686222671901),(435,139100905914525),(436,103915996954781),(437,139100905971886),(439,1842008532686258180),(441,1135011022027194523),(448,12683968544),(451,80273342496835),(453,9076798003793396162695),(455,1035947774888738918),(456,108311694327940),(457,109411205955716),(458,116008275722372),(459,124804368744580),(461,2150158273491421285300415744196626),(462,55531914502217),(467,262473816915562198745632415764),(469,11953868503918762827780),(470,11953940561512800755716),(475,112163609419908),(476,125358017388676),(478,9482765963555997745204),(482,391858252457099271),(486,8043708269822064246824),(487,12027664488512367419398),(488,76169742915970285777748092),(489,12027736550504854511622),(491,1044962122311262409),(498,963883583378350214),(499,1035941177416278150),(500,1035945575865442438),(503,262473514684107295087332081684),(507,62129789599785),(517,794711),(518,77380144857966262831538351),(525,1567320846488952860),(526,8191327264457945718919),(528,138554573168781),(529,2662693),(531,9003056070092773687460),(532,15053020595190753755202),(534,112709740839044),(536,7583506449),(537,113809252466820),(539,1153060607727411379),(540,120406322233476),(541,2292174755704676234238832788545585),(542,224307217989731),(544,6912786473),(546,1639378441399312433),(552,68723033915428),(565,1153045214162182304),(576,139104396026081),(577,1139545960756265150),(581,9298059812248247607377),(598,72845344589573134576918664),(604,8302034751047320469649),(613,119861130453138),(619,328785314732777492),(621,8301845549279462850612),(623,463922444504735766),(627,55531914567757),(629,999917878962077846),(632,1013428127551529110),(647,8449455562006065258644),(660,10470006881),(664,633901772974240061695057961108),(667,1842030525133733932),(687,6912548886),(690,1368086),(699,139104396042430),(701,15436906723),(703,4612176966317611827237),(716,1062977070777794724),(719,47830903496724),(728,76473450434678256271859860),(729,1013428677844271264),(733,1071984270166769830),(747,382843355748802585),(750,53882177339442),(755,307041169819174324852864073756),(756,123615321566895229081010180),(757,59243416400319521383055493),(758,8892344075504315531416),(766,1139537714419056815),(767,13429788193594314162220),(768,13429788191944442740780),(771,1139534415481462938),(777,73752924623204367514050724),(778,1080994217999302828),(779,1135039063399170220),(780,1135037413527748780),(785,1648379043718479918),(786,1648378493358686254),(796,131957436235919),(800,37480722203630075017445425),(805,123615875171906912463790084),(824,51682885672982),(845,6641386374468595351604),(851,74357940935341590908985522),(853,563009333827764284),(863,140754468831420),(865,382838957635182617),(872,140753462083774),(873,9298185943824139460677),(880,1751936540138848260),(881,1134992876326625365),(882,1769950938648330244),(883,1787965337157812228),(884,74357940935341591244529842),(885,1751958533056086060),(886,1823994134176776196),(887,7748447747163028619411),(888,9076897086833690296498),(891,47830433603591),(892,3350793),(893,1153054010859184318),(895,262470492369544754316005883908),(896,3252501),(897,108312969494662),(898,3318037),(899,32040039493019930603307012),(900,73752924434039987816964244),(902,3219749),(903,3252517),(905,3350821),(906,262474118076930293647676858374),(907,3252519),(908,252559716987521837668862312452),(909,3350823),(910,1769972931565568044),(911,14352044320389790793794),(912,1783483730447679532),(913,14499618272979467206722),(914,1819512527466643500),(915,1842030525603495980),(916,18610368442077862137924355328336510980),(918,3350833),(919,307041168527758110209454997532),(921,3350845),(922,8389492795),(923,9445818456958035009689),(924,3219781),(925,9003096605238333579460),(926,712723),(927,3318085),(928,9003051565391419875492),(929,563005483322417188),(931,3252551),(932,3318087),(934,1080924390957080656),(935,14942340130748496445506),(936,14610298737421724516418),(937,218259904036963),(938,68009493705636830541693076),(939,309519165997544756919897989124),(942,62125158744072),(943,3318097),(944,247607957346947703477079523334),(945,9298285040065083850942),(946,8043748802220925706372),(947,328785314934104084),(950,80273342496875),(951,9445872513900344762542),(952,141304223629408),(953,8389091360),(954,756685010740740136),(956,1026900988382969956),(962,900800198816596040),(965,80273342496852),(966,1134987379439861884),(967,1080944183911415920),(968,963850593599782998),(969,1819512527668027438),(970,684627416702812184),(975,1040449724912705683),(976,657604719426961424),(984,1013429776952729733),(990,7584096273),(991,1008886589873487968),(999,307043285808320562871052664860),(1004,9445818460806728720560),(1005,486444288650321940),(1013,7584178217),(1016,1049465172316979241),(1017,134702322122836),(1018,8892371097102147199144),(1019,90716957876292),(1020,7181475908),(1023,810728206269186100),(1031,756690507694317608),(1035,486444289657053225),(1043,68009493773195773023035540),(1047,1450016),(1049,138548934582325),(1051,2150098844208105591415719610859524),(1053,712754),(1054,9445818463007429755087),(1055,1013428127148482695),(1057,77380144857964065217847501),(1059,8275502924778873322417430557376560),(1060,77380587633871627583520972),(1061,1130504673687732372),(1063,4026966036),(1065,29140279623709),(1072,310765968152494085),(1080,10773389486384832880644),(1087,1139543209023406108),(1093,32988905938981),(1097,62129655382033),(1101,8264952076524132671509),(1105,26391030702085),(1107,152464114598858756501397245106032220438536),(1109,491549),(1110,1248986026793850955542366939058972799765970952),(1111,69823140833611887920095368),(1112,9445818460806795878576),(1113,46733271146521),(1114,972895731106570438),(1115,382835107532316694),(1116,4026966057),(1117,140753462083795),(1118,8043501078399339872396),(1119,51682885394454),(1120,434198),(1121,712757),(1122,140754468872421),(1123,999917878962176150),(1124,5839167558),(1125,8892344063958369771673),(1126,60480052568134),(1127,13540387581146570522690),(1128,491545),(1129,139103321890989),(1130,977365238222078024),(1131,454910296507842580),(1132,76473561187228334476247236),(1133,74357498236005668642955430),(1134,1085494517279801510),(1135,64987179224159199817810068),(1136,609136020754362200886062203080),(1137,1013428127148458119),(1138,139104597319868),(1139,2028451434957481487536541967368196),(1140,9445818456959042003104),(1141,8006589573650897764380),(1142,3557064724),(1143,76473782561643820831342640),(1144,794684),(1145,139104663273524),(1146,262470492037476332793191841836),(1147,9076770979995400192083),(1148,9002857885867424587923),(1149,968384434159108228),(1150,563012082606874641),(1151,1153060609606459549),(1152,7896039713597162946600),(1153,689132662241525788),(1154,8560262140434176327816),(1155,1153060609002676412),(1156,47834460618772),(1157,140754468438125),(1158,1139532766213980314),(1159,46733808001044),(1160,1126021967331434643),(1161,77380587593332631719485609),(1162,65288783476246955034812552),(1163,62129655373895),(1164,64987179116064012466552977),(1165,62126433763345),(1166,65289410679057909577621637),(1167,1153060609338491102),(1168,900803498021822473),(1169,262468981064678267941168398340),(1170,262474420603524084838499926020),(1171,1548385),(1172,4026966052),(1173,2150183033198643116711202311913476),(1174,76473561146694288360972484),(1175,9335097462319832735908),(1176,76473634987712128386293907),(1177,434214),(1178,59380406575172),(1179,454892702644117542),(1180,76473634987712128990462130),(1181,132506655170758),(1182,9445818464106941382829),(1183,7583637536),(1184,9298244508218461790415),(1185,16845750444),(1186,140754468831329),(1187,1548313),(1188,810733700538114069),(1189,328801260268757017),(1190,8412616116498780954676),(1191,83015275585556),(1192,46732801245209),(1193,925713),(1194,7382818854),(1195,3355754521),(1196,454910296977907782),(1197,9261364506677514371220),(1198,508962286787174438),(1199,702640708921819161),(1200,382835108740366361),(1201,6936696433976766767237),(1202,756683907134595081),(1203,9335097462319832473764),(1204,47834259308569),(1205,17593863831559),(1206,1153060609338491070),(1207,963856088674517077),(1208,328780366661976069),(1209,3557081110),(1210,47833453846550),(1211,238708374114467845),(1212,62870636653085369849487502),(1213,238708374114582547),(1214,39881383643390443131807643919503704200),(1215,756690505815466024),(1216,7674552683927042113669),(1217,109410601533513),(1218,68009493773195773224362132),(1219,32988100558865),(1220,1013428127551529120),(1221,9003056068993060470893),(1222,2048766033420227578026672261546020),(1223,9445818464106941358256),(1224,712742),(1225,328789163828887577),(1226,60480052420678),(1227,8523413684433733386406),(1228,74357239914028594649227462),(1229,9076811514592278274246),(1230,9445872431974916202537),(1231,846777897162416149),(1232,1318972),(1233,68915412937760300121620500),(1234,77380144799408473029337248),(1235,563017031214735420),(1236,9076870067985174544455),(1237,9076838540034976899143),(1238,6936804533563037032601),(1239,508946894630887441),(1240,508946894631018513),(1241,7969930299079226622021),(1242,14610384314611207356482),(1243,105014636109975),(1244,72846340934460285912645768),(1245,463918595878494230),(1246,9076843046387410083975),(1247,968373436022988947),(1248,1022420481855627428),(1249,68726054076475),(1250,1022418282630906004),(1251,1450044),(1252,1013428677844189334),(1253,360328106927792145),(1254,8486403092793753395252),(1255,60480052568102),(1256,70126220906302428157116551),(1257,1013428677844287638),(1258,131951059410985),(1259,72846082459336082153635976),(1260,56631627399206),(1261,9445840983753674440876),(1262,900805695770263613),(1263,1153060609338359994),(1264,8389042196),(1265,125355601207437),(1266,14942340133497879494722),(1267,7583563793),(1268,98966516506685),(1269,9445818456959444779215),(1270,132506252411087),(1271,1024029),(1272,454896551270432809),(1273,1466390),(1274,9002857885867424759941),(1275,508960089106317320),(1276,90716488089668),(1277,382843355748802580),(1278,76473007514655506098757780),(1279,9445872511701120458959),(1280,91812442480676),(1281,1787965337627713540),(1282,123314603042287727034376258),(1283,508967237811044429),(1284,60480052568105),(1285,7584178224),(1286,123314344747334449828053058),(1287,2515298598550835422096582739853378),(1288,46731391868947),(1289,56631627382820),(1290,204819),(1291,65289410679057909309161607),(1292,1153060607727689918),(1293,2147688468),(1294,77380587507737848708366484),(1295,1677860872),(1296,139104597450940),(1297,626466879072812530390359285908),(1298,56631426072617),(1299,972895731106570441),(1301,3726625152843020312601),(1302,17614238560735380151456110419145769004),(1303,62871559003799854209179781),(1304,130299712094288),(1305,22542136057863),(1306,409625),(1307,563012082607079492),(1309,53331683303456),(1310,1010193228122421059865476087840),(1311,6509953049),(1313,1126030763626258622),(1314,6936791015617329299604),(1315,139104395690165),(1316,307042983687519092713074475052),(1317,385041),(1319,37480832969667857997119537),(1320,2271892347914856037619194541916176),(1321,2271892346101135253292025345753104),(1322,9445818460806795624557),(1323,9076883578784056942758),(1324,262463237744553761983627837444),(1325,1139545961830138078),(1327,1085494518957662409),(1328,1819512527466668073),(1329,981902380337037398),(1330,1139543211775811774),(1331,1139542110049312935),(1332,88255311515560969450618884),(1333,3288719382),(1334,56631425687559),(1335,56631627210784),(1336,382828510462550021),(1337,59380540940324),(1338,463924644199129120),(1339,1153058959735447774),(1340,1108016365452378302),(1341,4094124070),(1342,483366),(1343,9445818460808339390640),(1344,59380540940356),(1345,6778626084),(1346,483350),(1347,20605184092936967036127233118293770244),(1348,9445872479811256221844),(1349,307042983687456031321362907180),(1350,59380406452275),(1351,56631627472937),(1352,55531914502212),(1353,56631627014151),(1354,9335137996365948010692),(1355,16980517093),(1356,609133602681357536390898966674),(1357,14647097636780345917465),(1358,72544293960492768682025108),(1359,122407650382620728698175554),(1361,110620881945344067928195118),(1362,563012082606932016),(1363,46731391901721),(1364,2150098843603384418182525842767876),(1365,9261364504478491115668),(1366,9076798001593969074199),(1367,1080983771162443888),(1368,68722698330144),(1369,8523395679932774949014),(1370,70126110225834137407783044),(1371,74357498236005667501834374),(1372,8560262142083443769477),(1373,1080995317645164735),(1374,77380587588827933520355534),(1375,1237030),(1376,7969916788280344584325),(1377,8523395679932774531204),(1378,7564011834922329342097),(1379,436892599463739424),(1380,1031423831812808851),(1381,3154378774),(1382,12027664488512367419431),(1383,6912622639),(1384,56628204453895),(1385,17614360195764927892965315670062546948),(1386,56631426162767),(1387,109406776270916),(1388,1153060608667017403),(1389,7674638256168252850309),(1390,32988368936977),(1391,85770296262717),(1392,120411020517574),(1393,3726625148993857298457),(1394,311321),(1395,68727664902197),(1396,14905203422929881440260),(1397,55528357437448),(1398,7674638256168252801039),(1399,60754721230774898969837608),(1400,65289410679069454651039877),(1401,3726625148993387438100),(1402,1130525566757953671),(1403,563012082606833717),(1404,454910296508121096),(1405,130298906689604),(1406,508960090515644448),(1407,65288783476248604302254213),(1408,508966138030718993),(1409,7785431306752970793092),(1410,50780529785106249844572200),(1411,508963389319012425),(1413,6308946005),(1414,8449455563656138211476),(1415,7969822190145161560199),(1416,247610980104290664207699984388),(1417,73753367372096930460377261),(1418,6198813158030546354216),(1419,9003074085041173471396),(1420,55616491367525793297211525),(1421,307042983687519092713074475045),(1422,184665178586120209),(1423,62129789599761),(1424,1013428677843796115),(1425,1139544861244301469),(1426,55528894308372),(1427,53327991848980),(1429,8389042208),(1430,393241),(1433,119860593524820),(1434,9445818456959444771017),(1435,8301958157414907936913),(1436,8449455565305607004329),(1437,47834460635158),(1438,1071984270166999238),(1439,73752924452054386326446228),(1441,1139548161054703841),(1442,1837528577726857282),(1443,1085495069048881318),(1444,8781695141208057897161),(1445,1085491220153893009),(1446,9335137992517187010705),(1448,604186074354943536044875022504),(1449,2751725585),(1450,15089819494550180372486),(1451,981897982155882520),(1452,29140413816852),(1453,46732801359901),(1454,5704687645),(1455,6308945942),(1457,6308945945),(1459,53332622778385),(1460,51682885672985),(1462,454917444139032612),(1464,1085494519158989001),(1465,67076786634805),(1466,70126220951342272520454278),(1467,1548317),(1468,794672),(1469,68725181423641),(1470,7583793193),(1471,9445746397715736273049),(1472,328780366661992465),(1473,77380476935390587122335950),(1474,77380144857964063808102545),(1475,9002961468658854166676),(1476,15053020599039514230850),(1477,76473782561602586930446368),(1478,9335178535351878426641),(1479,130305551278212),(1480,74357719556396108056346774),(1481,74357498236005667703169159),(1483,140754467790909),(1484,131957302001805),(1486,114905475432480),(1487,9999654948),(1489,140754468831293),(1490,77380144799411771630887057),(1491,75321915809860),(1494,6912647209),(1495,454892702778163205),(1496,1139545961628704990),(1497,1153060607526084765),(1498,1153060606586691772),(1499,77380144799411771496726680),(1500,56628137549862),(1501,495452590436966473),(1503,9445818456958974501009),(1504,54429382639636),(1505,1080994217999343788),(1506,508962289807368260),(1507,999919528229519510),(1510,1648378493358686247),(1511,163423802254450952530827460612),(1513,65289927187903518518485139),(1514,110016824881920224040419396),(1516,1013428127752831126),(1517,9445818456959444689056),(1518,62127776063527),(1519,4612194980716322660393),(1520,67103352950413652806238343),(1521,8523409192380991725769),(1522,252563344724350999821138575364),(1524,77380587633871627583324333),(1525,1677901832),(1527,53332622811168),(1528,12876304794493026664514),(1529,8412679160296561352741),(1530,6789194545579271716903),(1532,178283314408939000453610389508),(1533,247607956756593339174915981316),(1534,508967237542551600),(1535,1008926177124515936),(1536,77380587593335931865243849),(1538,60480052051990),(1539,454892702778335252),(1541,1067448230181314708),(1542,2028404386586195586886435954900998),(1544,5838675988),(1545,163423802254450953630540414980),(1547,8744770122914773704864),(1548,17614096571487847391846150224063021060),(1549,454917444138770437),(1550,5838905369),(1553,563012082606833700),(1555,9076870068535266394247),(1556,1319612968828518444),(1557,2150187984958800258232302042628102),(1559,46732801212441),(1562,56628070391816),(1563,1237045),(1564,9076901588234025877654),(1565,6912548889),(1566,20771479616327491572077834781940203566),(1567,4612194981816908292169),(1568,7583793197),(1572,563012083211083824),(1573,10773132750418941878293),(1575,1842030525804879918),(1577,70124486754712069675884677),(1578,9002826357370357186621),(1579,8389533741),(1581,534850246823776878918754173062),(1582,70125630574459423940616337),(1584,212949263467218831024366600196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2079354,get4 s2079354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2079354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a63e880fd1051 0x25243db81010f75 0x290607e87c89473 0x1afa1e2c13d0789) (w 0xd9c2984a4d86ce 0x55c37b8a8694bb 0x12fc4b44a8781f6 0x3ec1d383ee92d3)) (q (w 0x1cf4194804b0dce 0xe9e09d800d12d2 0xb1c167834b11e9 0x7943cb838306fe) (w 0x19121f7c0050376 0xaa41be8aa18d62 0xbd4584c8f514d6 0x4cc41d899118ae))) (q (q (w 0x4ec1d387c707de 0x150c3a8853509aa 0x4ce282852b000a 0x1d4409983a70f6d) (w 0x14282852b0a86 0x1a341088c548267 0x139c167889706f6 0x2f941768663124a)) (q (w 0x1ed437b80731076 0x25a40dd81e502ae 0x16945e6437b825e 0x264432586430f12) (w 0x3b41bd85ed1152 0x111c26980e701f6 0x118c2f3844b0886 0x1f4c44787ef12d2)))) (q (q (q (w 0x14d425f84d50266 0x29605280050a0a 0x1f4c07b812f0155 0x1892052c0a50a5e) (w 0x192c15285a50f12 0x1dc432187cf1322 0x3ec221844b12d2 0x179c22384bf09a6)) (q (w 0x4ce35485050a86 0x54409989470d79 0x1a2c34e86a90a7a 0x1f1c5bb88e48267) (w 0x4cc2968751074e 0x1414052868b0a86 0x192052c0050a7a 0xd64392413393fa))) (q (q (w 0x14ac4f2837f1496 0x1a743b888fe86f7 0x20ec17a837b111e 0x6ec0f087a913ce) (w 0xdee0e4837a87df 0x192e17285d104c9 0x12440f88bdd11e9 0x13f432583eb111a)) (q (w 0xdec3d4808f02f6 0x264441d821d05ea 0x14ac38f875903b6 0x44c1f78133111e) (w 0x1428284d50fc6 0x34403832b0a86 0x173c13141338276 0x216444280950422))))) (q (q (q (q (w 0x3fc269839b0752 0x1c1c39e84dd043a 0x4ec099852d1322 0x3425f88070656) (w 0x294002853d0a0a 0x204462b8b088267 0xbd41bd879b1696 0x141429a89911076)) (q (w 0x3409d852b0a86 0x14bc00687d503c6 0x1e643b9837a83b7 0x14bc0dd81e303ce) (w 0x1a34108874087df 0x89462b88f48c97 0x1bde0258c2b10c6 0x7c1be8aa11159))) (q (q (w 0x2f34114890914d6 0x141400683c30742 0x12c4da87170a56 0x2d2c37b43c39676) (w 0xbd41bd83c30f46 0x2cec4c8883b0e0e 0x141425f8113130a 0x14f40ed832b0276)) (q (w 0x14ac4f2878707de 0x29409985350a86 0x23ac25c41db800a 0xdec3cc83c30fba) (w 0x264441d870705ea 0x1e1c09d83ef03b6 0x12fc297852b13ca 0x294002853d0a6a)))) (q (q (q (w 0x1f520edc1330a86 0x239447f83451156 0x204c34e868b0db2 0x9f443f43ef801a) (w 0x1fbc3cc89e70fda 0xd5c455427d8bce 0xe6c615822511ea 0x12c17a80ff09a6)) (q (w 0x20ec39e870709ba 0x9f407fc52d1322 0x12fc0dd81e303ce 0x1409d85430a0a) (w 0x2194511885a84fb 0x744c283fd076e 0x2f3c073801f09ce 0x134c26e804b0cc6))) (q (q (w 0x111c4c8883b0e7a 0x12fc2f3843f0886 0xcac09d814b000a 0x4ec1f7827d01fe) (w 0x2942a1813303b6 0x141429a84bf000a 0x1c3c4da40a58a7a 0x4ce0e4879681ff)) (q (w 0x76e04a84fb02ed 0x25a423183a71369 0x147c543812284fb 0x118c09785050ab2) (w 0x139c26d412392d2 0x1e7451a84310cc6 0x3dc51c85e703ca 0x118c28281bb0b3e)))))) (q (q (q (q (q (w 0x9f4091881f12d2 0x1f3a1cdc8150f76 0x76416c859f01ee 0x13fc258879d0246) (w 0x17b42b5856d1052 0x48c40f86d90736 0x13543dd827d1056 0x48e05288150a6a)) (q (w 0x20ec1e182f506f5 0x1d3c37f87871322 0x141425f84dd08c6 0x4ec13ec52b0a42) (w 0x20544c2839b9032 0x1f5c0f1800d0ff6 0xe9e290881f0a5e 0x12c417a837b0f39))) (q (q (w 0x9f42b488191076 0x14d408e815f04fb 0x148440f81e3102a 0xe6a1bdc52f0fae) (w 0x20c1bd817909f6 0xe9c08581110ffe 0x78c00687fb102a 0x207c091852f0fae)) (q (w 0x9f21bdc0a50a42 0x205429a811d02ca 0x207c29787d703c6 0x1d541cd41658a42) (w 0x1f5c0f187fb102a 0x34290881f0a5e 0x294091837b02ca 0x315c5ee853682cb)))) (q (q (q (w 0x150c4c8883b0852 0x15a436d84771052 0xdec0b2816b0ad6 0x14ac40f87d703c6) (w 0x141429a85210a5e 0x59609180a5102a 0x2940b5c53d103d 0x27341dd88ca84fb)) (q (w 0x279c4148a7709ba 0x6ec0f3879d0276 0xdee00687fb097e 0xe6e2fe89cd1191) (w 0x134a1d3c6d914b9 0x1bfc07783c38742 0x14b425f83c50a0a 0x206440a87d70a86))) (q (q (w 0x1a741bd856b09f6 0x14d40b2882b0db2 0x3be052827d0246 0x239407386891345) (w 0xe6c0778367074e 0xdec2b584fb1032 0x20ac34e827d0db2 0x29429a812302ca)) (q (w 0x42c08887be814b 0x29646180a481df 0x48e16f82e304fd 0x20040b2c4fb0971) (w 0x294585427d8f36 0xdee23886ca814b 0x23321cdc5d10829 0x5c00d43c58c36))))) (q (q (q (q (w 0x161a1f7c0130032 0x11dc1fe44db83ea 0x1b6436d88a889cf 0x12bc2e886588a6f) (w 0x10442e78bc28a87 0x167e04a84fb082a 0xc122f6c02911cd 0x2c7a100c3510402)) (q (w 0x17f41d346f7891a 0x78c0f387988bfb 0xf3600b83cc8dff 0x1c1e014835117f5) (w 0x306238bc2c90705 0x3ec1b7473d8742 0x844213477181da 0x1e1e24e856c884f))) (q (q (w 0x1f3e078810314b1 0x81a3aac1e30ea9 0x110c1fa487f8512 0x22440738b0c915b) (w 0x2242464c7f909a6 0x2eec44c839f0c96 0x29440685e30bc2 0x209a325c399001a)) (q (w 0x217c0a288278226 0x1fa444488c90c96 0x1acc2978521068a 0x3440685df09aa) (w 0x179433382ed104a 0x232605285e3097e 0x134c44880e70e11 0x136c58847098ff2)))) (q (q (q (w 0x232e07380270636 0x1b64469859f0d71 0x514444859f84f6 0xe64325885f0a7a) (w 0x229434e868b0e12 0x3440684d51192 0x179433382ed104a 0x13741dd80a50bc6)) (q (w 0x1a344484145897e 0x76a384c7f90e12 0x222460887cd0226 0x14bc29084d10fd2) (w 0xbb4384864b10be 0x20342f185e50cce 0x29441284bf001a 0x167c3e64145828a))) (q (q (w 0x232c29e8c111112 0x514452869d0d16 0x107c2ef84dd0776 0x217c1cc82f7108a) (w 0x199c17687090c96 0x3440685e30bca 0x5160528825097e 0x1fa444481130ea9)) (q (w 0x5120edc52f0a42 0x12c4c841458276 0x12fc0a2813d09ba 0x22443468b3e828b) (w 0x304407384d10ff2 0x1f342ef86b3068a 0x3440688250656 0x17940a2866705da))))))) (q (q (q (q (q (q (w 0x107e05285e3097e 0x7d410881f31121 0xc741b687e883e7 0x304434580e701ee) (w 0xcac3e6841f114a 0x12fc2f2866705da 0x20940a281f30bc6 0x516052800d101a)) (q (w 0x2294448868b084d 0x2f942e481db0752 0xe64325889910be 0xc8426c87090b52) (w 0x4d409e866705da 0x179425f8671023a 0x21142f185e1084a 0x5145b487cd0656))) (q (q (w 0x34052880d104a 0x179425f8b72801b 0x3600680a50bc6 0x2962cc84210075) (w 0x15c209ac62b0b6d 0x6d209ec6dd096a 0xdb44d641458dba 0x76e308827e836b)) (q (w 0x2ce44e0896704fd 0x98c13382ad06d6 0x22c041878c83e7 0x44c1b483148643) (w 0x7ce10881f2883f 0x2e3a213ca8d0649 0xde2cd8597006e 0x30f225fc29f04fd)))) (q (q (q (w 0x118432244dd8bee 0xaf41b344618c92 0x18cc3478bb08b3f 0x19c629a8a768c97) (w 0x8d2384c02913f5 0x146447a4235855a 0x160426947558a56 0x21160ec891a8b03)) (q (w 0x22da464c4a90ae1 0xd4410348cb838a 0x1bd2469c3070612 0x1c1c4b0470d8e1a) (w 0xfd2383c0fd060e 0xb6458048e788ee 0x24261b388e491d7 0x17b64fd85ed0615))) (q (q (w 0x179a492c07907f9 0x11a42b64485890a 0xe2439e446f88de 0xc2c5cb87da8bcf) (w 0x1f6e4f1895a8e7b 0x196210cc2930431 0x16c2dc49478c52 0xecc109874092b7)) (q (w 0x4c00b87848e83 0x21fc45949678032 0x2dcc412487f92a2 0x24b24b4c5e50bc6) (w 0x12644a3492d875e 0x2616305827e928f 0x19bc33581850a21 0x2d4414985969347))))) (q (q (q (q (w 0x27362df8b16935b 0x25724f1c6ed0f25 0x1a840ed49e5843e 0x27f630786b883b7) (w 0x1afa511c44f1091 0x76e1b386bd03b6 0x5c2511ca230d71 0x1e4a52ec11d03c2)) (q (w 0x18741734a6b8592 0x129c04f845885cf 0xc12543c60f075e 0x4444b141f783ee) (w 0x38c28684ca92c7 0x2a3603482448997 0x23922fec1e30bf9 0x13d45f14aa18d12))) (q (q (w 0x2c262a88bc69603 0x27fa0dbc693036d 0x1b6c5df49ff8db2 0x2c461958c52961b) (w 0x209a39bc6dd0e6d 0x79c0b248278656 0x27f634489fc82cb 0x2a2a1c6c38d1245)) (q (w 0x1403d4923850e 0x2a2e0028c1280f7 0x24aa0edc68903b5 0x177c26e492b8712) (w 0x232e09388ca89bb 0x2ee2173c5e105cd 0xe244234225844a 0x1a2c1b688f8908f)))) (q (q (q (w 0x14c636c8530962f 0x2672423ca0b108d 0xe7c269499d873e 0x1afc3508984963f) (w 0x1962594c3670d7a 0x562318c4990c62 0x2cc60ec8b2f80e6 0x4a46cc5cb11b1)) (q (w 0xdf259cc4a3092e 0x189259dc383032e 0xb045fa425984b2 0x2d0630d8a08967f) (w 0x5ca5a7c2231139 0x186c0c84b51810e 0x1a8414b81ac8323 0x6b65d986bf1512))) (q (q (w 0x1a863dc80f70fa9 0x23fa544c1010fcd 0x1b020d6c36d035a 0x1a2c54e81af0fb6) (w 0x6b60d686dd06da 0x1f6e16882c90e4d 0x2d861ff844d076d 0x5c00c8013072d)) (q (w 0x9ac1a38c0c96cb 0x1cf60fe873c96d3 0x1ac1858203106d 0xdfc535838296d7) (w 0x2dbe157827e94d7 0x2daa5c7c67b0edd 0xd5c3924b6b8f26 0x8c2c44b958692)))))) (q (q (q (q (q (w 0xd141bc88ee9737 0x3074006881a91df 0xc2c14183849743 0x2e843e14ba986a2) (w 0x7945a64ba1801a 0x2ee60ee837e9757 0x625ddc1d91701 0x1bf40834bbd9222)) (q (w 0x1e6a083c0050dc2 0x213a37ec2d505b2 0x11b400b4bbf86a6 0xbbc4f84bc3889a) (w 0xbbc111832693e3 0x9cc13a8376978f 0x2f2e2a48a769793 0x159a5e6c4a90acd))) (q (q (w 0x3143cd4bcf892e 0x192e2a7864a97a3 0x26ee41d86651375 0x8e44e74bd78276) (w 0x17144a34be394e6 0x8260108208928f 0x27da299cbf10a65 0x22821d1c06f0746)) (q (w 0x15e42ec47eb8fd6 0x17bc0fa859d0b32 0x272c32482470732 0xb5e1f582d700ea) (w 0x272e253849b0799 0x1d3c1bf87171729 0x2f9e21a897c97cb 0x1d325f6c0410dcd)))) (q (q (q (w 0xdfa3a6c5df0bc2 0x2640d74b95972a 0x2fc633d85bc8133 0x2fd631b82bf12f9) (w 0x2fde3a7879306fd 0xdfa5fdc52717c9 0x173c0f94c0386a6 0x28c6518859483e7)) (q (w 0x2e6e4bb82031735 0x302601080230b15 0x303e227844d0b29 0x22aa608c1e70ad1) (w 0x12940094c1386a6 0x74460144998932 0x12e60f284b8982b 0x26ea5b4c2f116d1))) (q (q (w 0x1a0c55b49bb825e 0x17c1f24c198cf2 0x1cba60ec5b50b6e 0x17245c9428d851a) (w 0x1bb233bc6810cee 0x1b024b8c0f312e2 0x1adc4d64b9388a6 0x64c2c18246935b)) (q (w 0x307e24482d513ee 0x30862a684f509d1 0x309645084890e99 0x16a2615cae71049) (w 0x1fe2616c5e30bc2 0x18a40a34c31873e 0x18a633784e8828f 0x169a619cab90721))))) (q (q (q (q (w 0x2aa261ec5e30bc2 0x17bc5734aa9843e 0x26d428e81069887 0x41e00286e70ea2) (w 0x16dc2da805f0461 0x311636c8abc8a3b 0x36c19e819f030d 0xa5c0cd803a988f)) (q (w 0x101c1c982750536 0x13a402e861507fe 0x1af435f86690d12 0x1af214bc0db188e) (w 0x246c4404c4d8702 0x314e449888098a3 0x17bc6298297054d 0x19bc288819f0d7e))) (q (q (w 0x11dc21788490cd2 0x3142424c69f001a 0x1af41a2819f0c0e 0x6ec34f88490d12) (w 0x12c40f484af001a 0x5da424c56b0ace 0x166c0cd83710622 0x1af45118be9067a)) (q (w 0x19d41ff8405080e 0xa5c27684eb0cd2 0x1a7c21784c50c0e 0x15ac0f18567095e) (w 0xc463348c4c852f 0x27141f4816d0829 0x15e42c685910b1e 0x288c5f4868706e2)))) (q (q (q (w 0x10bc21a86bd0d72 0x214c40e416d8d3e 0x5b21f4c00d0d16 0x66c0c382fb002a) (w 0x1af45f4833d06e2 0xfa4286869f085e 0x1f840dd869f0622 0x5b6257800d03c6)) (q (w 0x5b4288866f1899 0x212414b888105b2 0x342b581bb0d3e 0x2af20b6c567095e) (w 0x12c40b687a71602 0x342b38435095e 0x13ac00a83e682db 0x5619e8c47030e))) (q (q (w 0x23820cdc05d07cd 0x5600a86bd0cd2 0x78c262860714ee 0x159c2b581e70976) (w 0x5b4217869f086a 0x4041a989fa852f 0x29dc540887a8623 0x1ae42f7814510f2)) (q (w 0xe7c188881d0d16 0xa5c42b87e110f2 0x78c0f384bb028a 0x159c34f842f086a) (w 0x5160b6800d0ad6 0x1af43348a99054d 0x15ac2628607033e 0x1e9a14bc69f1222)))))))) (q (q (q (q (q (q (q (w 0x207407e8857165e 0x23fc14b800d0f8a 0x5b42b581bb03d2 0x159c25a869f028a) (w 0x1f1455387e086e3 0x1a2430a43e9801a 0x61c35e86bf04ea 0x1a4c15380db188e)) (q (w 0xfa42628607002a 0x5141b884bb03ca 0x1a7c217843502da 0x5162b581bb0ace) (w 0x1a2430a84b503d1 0x61c35e86bf04ea 0x1a4c15380db188e 0x1a7c2178435002a))) (q (q (w 0x181c26285670ad6 0x29dc25d416d852e 0x5b40f181e7002a 0x10bc21a84c50c0e) (w 0x562b585670d3e 0x1af20b6cc1311e5 0x78c3ef816d16ee 0x5b60a2856b0d3e)) (q (w 0x219c42a81291701 0x1af20f4c7c30f4a 0x6ec34f88f30212 0x3d214bc1450ad6) (w 0x1f0c43387df0252 0x5b40f481e5052e 0x540a2856b0376 0x1e940dd891a802b)))) (q (q (q (w 0x51425888730ad6 0xd142b38015095e 0x1afc2f7889281eb 0x12c43d2887301ea) (w 0x11dc0a28015095e 0x2ab41fd40158ace 0x19bc3b740f582ae 0x199417985ec828b)) (q (w 0x206c006881c82db 0xa5e006878a83d3 0x2a02179c54b179d 0x24844004371873e) (w 0x70a1f4c15912ca 0x1d940d9407180e2 0x4c557838f0722 0xffe27a80170032))) (q (q (w 0x1016531800d1665 0x1a4c27486810b79 0x143634084e8880f 0xf9a2c6c6911761) (w 0x13a22c7c469002e 0x151c00a45918d22 0x18a633486288bdb 0x2cf234fc6911841)) (q (w 0x54a35ec63307be 0x20a2424c157003e 0x282c450485395fa 0x1a442a684829127) (w 0x166c01782608907 0x24440c48e18426 0x17c0f7491b8f3a 0xd740fb49219276))))) (q (q (q (q (w 0x10402185aa83ef 0x29621aeca9302ae 0x21240ab82f50082 0x285456583250652) (w 0x19e434284e8938b 0xe4c1ca84e89447 0x2a9e290878a9533 0x180216bc48d05ad)) (q (w 0x281a556c7270efe 0xd541834487890e 0x197c6218598940f 0xd54185830703ea) (w 0x2af60068868955f 0x2cbe2a985510699 0x13e420782531865 0x94e1ec86930f3e))) (q (q (w 0x1d14207ca7d0e39 0xa1c1204b33879e 0x1c720fcc1f914e6 0x29b43c0832705ea) (w 0x1c760068b330c46 0xc8c02180d318c1 0x88c1128c350652 0x2cce1aa837c81a7)) (q (w 0x1632223c4471159 0xefc1fa458d8a9a 0x183c2ce48ad95aa 0x2e062a984ea95ab) (w 0x5fe34e86d702fd 0x2884360860f1539 0x1cae39582da953b 0x73e0ba81cf0659)))) (q (q (q (w 0xf9a13bc0f104ed 0x3f45794bcf88d2 0x30862f383f497d3 0x169a619c14309e5) (w 0x32a566c5a9159a 0x310e1db8455089a 0x311e2f8839f0d55 0xf9258ec1d91639)) (q (w 0x242c2c243e588de 0x1e52237c3450cc2 0xe4c2c884f7038a 0x2ffa2c8c54d072a) (w 0x10cc21c8591039a 0xd2c3c64591885a 0xb241a287210a62 0x7941c1837f05a2))) (q (q (w 0x1cc03387a10dce 0x3b407d83ef02ae 0x1e540a980e701ee 0x4743c2878b09ee) (w 0x15345ec869f1532 0xe4c21c83870eda 0x16441ca842d0866 0x2a1447a43ef8d22)) (q (w 0x47428f85130a7e 0x1db457e853509e6 0x1a441ca8393070e 0x16441c182c905a2) (w 0x10b421983ef17fe 0x14d45ce45318872 0x27123c2c4e90822 0x1e5409383870eda)))))) (q (q (q (q (q (w 0x259c049878509f2 0xe541c983910a62 0xb443de87a10d22 0x16441c182d50eea) (w 0x10b421983ef17fe 0x1bb21f7c78b0872 0x2b32298c0ed01f6 0x50a2c8c7510e8e)) (q (w 0xa5c531478589ee 0x10cc216843907de 0x162c18186aa852f 0x1721f7c39f163e) (w 0x1b6400a47a18a8e 0x19b433d8b92802b 0xc1c08182069217 0xbc61a382f1060a))) (q (q (w 0x2a1608681150f21 0x1e425c9c39f10cd 0x1e42626c08700fe 0xc92628c0830116) (w 0x188c4e740cf819e 0x110c102823b0326 0x23d435687890e16 0x2c39787270dd6)) (q (w 0x1f2005c3370006 0x1c00182050e1a 0x8ee0ef89868007 0x1ab616981c90709) (w 0x51a4c3c57514e9 0xb54120414787be 0x315616a8b3298a7 0x269a26fc53d09bd)))) (q (q (q (w 0x11cc275453d8cbe 0x256c55b447388e2 0x1a4c1ef899892b7 0x237e19588de9333) (w 0x11424b5c06712d5 0xdcc0d7445185de 0x11bc26941a7834e 0x11ec24243738bae)) (q (w 0x12162a382a688df 0x2d4a0d9c3d90365 0x1b6c53f49a78392 0x316609f84ee94ff) (w 0x1d963b283d50025 0x317e255849f0699 0x5ca151c42f0545 0xafc0584c618222))) (q (q (w 0x50409f87fe857f 0x147c53a859098c7 0x27dc03483d28b23 0xd32632c48912b2) (w 0x317a633c49d0952 0x7942b585710a8e 0xf1e1e383f898d3 0x2aa2635c5211035)) (q (w 0x14844154c6d85ea 0x39617e80e498df 0x1cea0a3c693028d 0x2cbc4634c718c0a) (w 0x2b841c583e698e7 0xafe23a82be98eb 0x11d603680670dcd 0xd3263bc4f703d1))))) (q (q (q (q (w 0x22aa63cc4971602 0x22ec45a49e993d2 0x2b42234c46d08d2 0xeec5124a6d94da) (w 0x1344430892a95a3 0x24ae30d8acc90c3 0x18c08e81c702ad 0x31743dd841709d6)) (q (w 0x148c3eb4c7b83d2 0x30643a0829698fb 0x2c24343805b01ba 0x18cc496834d098a) (w 0x6dc2bc85c10b72 0x2a5c414868907b2 0x37634e81e90d22 0x1eec3a0c21d15c9))) (q (q (w 0xc9a60cc1e909f2 0x198c2d187710256 0x2e24430859109a6 0x28d22d1c51f0a26) (w 0x116c2d185a70cc6 0x2c24279834d097a 0xfac26a8825102a 0x206c3dd81dd0afa)) (q (w 0x208c27a881f0d22 0x1a244968b2f01ba 0x2fe22d1c1e909f2 0x55c111822701da) (w 0x474602884902a6 0x206c1f588150b46 0x1a745c687bb03ba 0x13e434484f5103e)))) (q (q (q (w 0x208c54b882903d2 0x23843fd45a381ba 0x38416082d50726 0x1a1c2f785110c8a) (w 0x100427087650b2a 0x2cbc60c85a307b6 0x2a5c4148689125a 0x38634e81e90d22)) (q (w 0x20542b985130b21 0x206c1f584d5104a 0x13d440f87bb03ba 0x37441181e909f2) (w 0x173c49f87fa8803 0x1eec0ee840101c2 0x207c54b882909f2 0x28d2070c1e909ea))) (q (q (w 0x28fc168872f066a 0x187c63e818f1772 0x38430d81b71046 0x13e440f881b0f76) (w 0x20a40f4882509ea 0x13aa070c6a9152e 0x1eec08e806118b6 0x28d4192821d0576)) (q (w 0xccc19a8a7b04fe 0x148c04988f50fae 0x206c3fd851f0a26 0xdfc1c182d105aa) (w 0x183c3088b2f0daa 0x1a440708825102a 0x2e343ce861f0c3a 0x1a74344858d103e))))))) (q (q (q (q (q (q (w 0x7a430d81b71046 0x1b020dbca971052 0x6dc200c69d0212 0x163440f81cd0d12) (w 0x31f20dbc1e90c36 0xc92270c81b150e 0x4741dd85a70cc6 0x13845978c7309d2)) (q (w 0x7a434881b701c2 0x1a743448b8d0f3a 0x3744118a971052 0x168e0e6893e836f) (w 0x126c63d85cf0ff6 0x384597834d0eca 0x1a743448b8d0f3a 0x6dc2628a971052))) (q (q (w 0x2e343ce84e103d2 0x2a5c414869d0d12 0x1b641798aba836f 0x6dc40f858d0906) (w 0x37454b81e901c2 0xcbc3a0826481bb 0x24c2e482c10f76 0xb643ce82d50ff6)) (q (w 0x31a2070c7bb165a 0x207c3eb879d0db2 0x7a40e681bf0392 0x9843818414836f) (w 0xb0416a87fb0b92 0xca410e81b70706 0x1e7c6318141011a 0x7a41ec80e109f2)))) (q (q (q (w 0xbdc52c40e1823a 0xca4192822705ea 0x6dc1c182d10592 0x205427c8c63003a) (w 0x208c08e81e9104a 0x17cc1d544e181c2 0x1bd453985890e72 0x2fe403e80031422)) (q (w 0x15d40ab884906ba 0x208408e83eb102a 0x13843dd80e11046 0xb5416c82d101ba) (w 0x2cb427087bb038a 0x982001c4e10f76 0x233410e863f09b6 0xf6441185750b56))) (q (q (w 0x31cc27984090776 0x1a4406e8821165e 0x24c160800303d2 0xb643ce82d50ff6) (w 0xea431f8a8081c3 0x199c260838d0b22 0x63c3978337066a 0x15d453a835d18fa)) (q (w 0x7a426a8825102a 0x37440d882107d6 0xe0c16482d10d52 0x2ed43628b48866f) (w 0x172445784f31216 0x3112204c69107b2 0xcdc40f84db8a9a 0x129c204882309c3))))) (q (q (q (q (w 0x7a4070842b087e 0x1fec049863b0006 0xe0c16c879d05aa 0x168427040e1868a) (w 0x10fc215863b03d2 0x22bc1d883948813 0x102441183d90cee 0xb543fd8093094e)) (q (w 0x131c1c182d90f3a 0x2d221d8c1e901c2 0xcdc41185c90c66 0xd34278881f0a3e) (w 0x38434084c50762 0x1fec001881b03d2 0x3861bf838305aa 0x2e2a19bc08d1605))) (q (q (w 0x31f21d8c48f05b2 0xcdc1d8879d18b6 0x13ac33784c707b6 0x13e434e869109da) (w 0x1eec001881b03d2 0x114c20043b181c2 0x19bc59784f90822 0x131c19b83b109ca)) (q (w 0xcde07087bb03d2 0x1e740b382d90701 0x19bc19b84a7089e 0xcde0f483b1165e) (w 0x1f5c3ce891b18b5 0xf6c2ad8523091e 0xec429a833709de 0xc40d869107d6)))) (q (q (q (w 0x7a407087bb09f2 0x274c15e8144866f 0x207c2c684830db2 0x3843dd84f9066e) (w 0xe001869d03d2 0x7143dd84f9036d 0x296a001c1e90006 0xef459a40e18d22)) (q (w 0xc41481e9103e 0x20841e280e0828b 0xeec001882901ba 0x7a419bc3d91046) (w 0xef608489068763 0x1534597881f0396 0xc41481e90dae 0x72e0f483370f3a))) (q (q (w 0xcde25985d11709 0xb942e889f904c1 0x8744ec43c58126 0x10641cc8575078a) (w 0x37441085d10126 0x12cc1ec88230776 0x138c00188290396 0x2b420e5c1e90762)) (q (w 0x7a41ec88230aea 0x72c3fd80dd1042 0x207c2a681448397 0x28e40a9414583d2) (w 0x13cc27c811d0f76 0x1dbc33788f30c52 0x5140e587d70382 0x38453282bd0d22)))))) (q (q (q (q (q (w 0x20a436b869d03d2 0x268c4c241c18006 0x241c1a68b290d7e 0xaf40e081cb86ce) (w 0x1b5c0f48a6501c2 0x1f5a0e0c0031052 0x30041598523149a 0x182425286d70cb6)) (q (w 0x51440d80031052 0x294c5d1823a8567 0x208c4c385130ab6 0xacc2e885c50ff6) (w 0x10fc304881b039a 0x1b5c0e08535165e 0xfac0f48825102a 0xc41480dd1042))) (q (q (w 0x18b407040dd828a 0xc41480dd03d2 0xe06e81e90aa6 0x376316855301c1) (w 0x159a0a2c5bf028d 0x31dc2a6801518ce 0x31f20a3c6d703d2 0x7a4070862f0396)) (q (w 0x18244a241c18dae 0x7a440d81c1165e 0x8ee0a3881f0dae 0xfd41fe804307a5) (w 0xec64f487d68567 0xe0a1e2c53911e9 0x1a8c5c14409850a 0x1dbc15e891e89c3)))) (q (q (q (w 0x15a2271c69d0d9e 0x11e451d44e583ca 0x4408882a289e3 0x11541db459183c6) (w 0x24d458f45ab8066 0x2dba33bc39f0be2 0x295a362c33b051e 0x23b2381c66d0cd2)) (q (w 0x1ce64bb80f90042 0xeaa14ac29508b1 0x132435343ab8046 0x1a9e3468b128993) (w 0x24e23a0c2970f1d 0xed456a478f898a 0x218634682170026 0x167201dc1170075))) (q (q (w 0x22be3468217076a 0x1d76402875d1101 0x184e34682150c25 0x43e08781170e81) (w 0x23863e1800d0f89 0x200c48dc00d1009 0x24e60e487a8926b 0x2074441835f0fc1)) (q (w 0x171420a435f90ce 0x25161c983910e82 0x85c18c82fb052d 0x2d2a4bbc3150d1a) (w 0x261e2a6898583ca 0x29fc53b82af1285 0x156c28a8a2c855f 0x130c58f49a397de))))) (q (q (q (q (w 0x1c2c38886e10a62 0x138a4f4c06700da 0x28b634489f98db2 0x1eec51ac2d51659) (w 0x26a62b989a8949b 0xd641be82870d65 0x562a4801494a7 0x24b24b1c1e112c5)) (q (w 0x19b45c7492d8d12 0xbce27a82f294af 0x31623d0c4c50f41 0x13d40d94a59898e) (w 0x11a62a984688367 0xa8a52dc5df1559 0x128c63c42a38022 0x1ad635a89ac955b))) (q (q (w 0x73a4d6c69d1539 0xe2438341cf89f2 0xfa60a583e88713 0x2fea1b9c0fd06e5) (w 0x8dc16b470783ae 0x30c15880b085af 0x12bc53f42b18196 0x1f4c07e882a953b)) (q (w 0x69c14981ae9577 0x302c0d340318062 0x177c61542938842 0x2b561d78c7095a3) (w 0x19542db82ad0a39 0x1b6c3518bca9607 0x2ca61ac89c49627 0xe0a3ecc7d916ad)))) (q (q (q (w 0xd6456e4b2f8392 0x250c15685b69697 0xe0a5abc68f0cf6 0x4c3a04b6f83b2) (w 0x2c041d783fe970b 0x18ec2d081b3028a 0x9e613982788367 0x153436c862909c5)) (q (w 0x21e4006886a87ff 0x55c09587709717 0x1dc408f4b8f82b2 0x2e3c036806706de) (w 0x2e8e1418586823f 0x2ed62e083b30b35 0x2f2e09f81410f7d 0x236a5fdc3350649))) (q (q (w 0x236e34985790b82 0x3006348854d00b9 0x85c1088b611605 0x27342bc86930b6a) (w 0x1cee34685bf0e76 0xe3a4e6c1d516a5 0x344364b538956 0x2d4e24f8b52980b)) (q (w 0x3443d842b09b5 0x30642a68baa9833 0x15b260cc00d10f6 0x30641c7854b0db2) (w 0x3443d81e516a6 0x151c5d584da96a7 0x3443d8b53086a 0x127c2a5856896a7))))))))) (q (q (q (q (q (q (q (q (w 0x2d4e5a9886c9757 0xf9a602cc0510f5 0x159c57a84e90946 0x19ce33e86730856) (w 0x136a57ac54d1809 0x10ac57a85670952 0x11a42b34af5980a 0x17b457a838f0a96)) (q (w 0x2cc257ac6d9180a 0x1cc50f4c1981fa 0x13dc3e5885d143f 0x1eb457a8c0509ea) (w 0xd144834af596a6 0x30ae1aa823296a7 0x311643a800d1105 0x11a42b74c5989ee))) (q (q (w 0xe3423a83c698d3 0x130426188ad0ea2 0x66e0cd8628878f 0xfe2638c0fd163d) (w 0x12a409c4c738bce 0x31860468c6098f3 0x1b3263dc1890ec9 0xc6c327864d0cd2)) (q (w 0xdd417c833f05d6 0x2c4412e828f0d8a 0x454107831504f2 0xe0418a42798aca) (w 0x1b2c5a0889e851f 0x212c348854d14ee 0x225c4f388a90db6 0x204c169828f042e)))) (q (q (q (w 0x474006888304f2 0x78c0f387b50376 0x9e662c811502f6 0x30a2147c4f91565) (w 0xcfe46982eb86a2 0xdd608a810d0f19 0xf421c0c1130dc5 0x1fc3c643d1811a)) (q (w 0xf6462e4565810e 0x50409f878c8c9b 0x24448a87ee8c9f 0x204c4d387b50a46) (w 0x34441886509f2 0x193c46f484b90ea 0x344418113063e 0x23c41a286e310ea))) (q (q (w 0xc7e425886510ea 0x7d409b8a130451 0xc541368bfb14f6 0x1c6c399811306c2) (w 0x2b1c2918b890fde 0x214445288970da6 0xfac11b887505fe 0xe042874229868a)) (q (w 0xdfc14283450452 0x8a643a81cd0706 0x1b4c2c58ac7149d 0x9b61f58851112e) (w 0x1e341118921113d 0xc6417682fb0646 0x7d4136868d042e 0xd1416a83151152))))) (q (q (q (q (w 0x73428988f10706 0x21d418f82291026 0x6a2114c8750702 0x1fbc245811303c2) (w 0x9b643a85230ab6 0xdfc5fd82850e5d 0xc7e0e683831596 0x152c1ea82bf080d)) (q (w 0x88c1588981113e 0xca4258809b043a 0x78c40989a70f6a 0x63c18f888f104e) (w 0x47427c82ff114a 0x220c327808d0282 0x2aa2158c875001a 0xd24194832505ee))) (q (q (w 0x229440988ab0672 0x223a19cc1bf10a2 0xce419582790452 0x7404682b10fde) (w 0x34441811d0c9e 0xcac11442b190ea 0x122e3358aaa8693 0x2e1a2a5c349111d)) (q (w 0x9e42a5471b8cde 0xcac190878d02ee 0x142c0c5482790ea 0x2f4c463833d033e) (w 0x220c413813f0dde 0x1c6c18a8875001a 0x13dc2a5418b8656 0x34441818b033f)))) (q (q (q (w 0x13dc4e9418b90ea 0x1e342638349111e 0x220c0c5820f0c9e 0x5da0c5c875001a) (w 0x62c0a08083033e 0x21d400688830656 0x22a429b8bcc8317 0x12141f0813913ce)) (q (w 0x1ed434889c90a9a 0x5a41a4888f03ce 0x34441864f0376 0x454086878d10ea) (w 0xe0444741698316 0x5a40cfc17909ee 0xc8419581150c9e 0x34441818b021a))) (q (q (w 0x13e450b416990ea 0x67c0b8418b8282 0x67e43a800d1106 0xff2190c38110e9) (w 0x1d442f386e700de 0x14e429f8131026e 0x21444528557063e 0x147c17f88130a46)) (q (w 0x6e219ec87502d2 0xb040be847715da 0xd141c1826d0ab6 0x2cc3da88f1039a) (w 0xcf40dcc1691026 0x1142f3426d87d6 0xfe40e6851308f2 0x5f41dd853507f6)))))) (q (q (q (q (q (w 0x131c3778a59118e 0x18c0b78565019a 0x2cc3da832104da 0x220c34888a50452) (w 0x21d40b48813001a 0x1ed404381b8808b 0x220c32783eb16ce 0x5f643a8045001a)) (q (w 0x5f429c853f0ea1 0x88417b86e70a3e 0x193c1948325003a 0x21444528045023a) (w 0x5a4409800d1106 0x227a022c88f10ea 0xf44169879f186a 0x24640b987b500c6))) (q (q (w 0x219427c82b10642 0x34441888f008a 0x1160b488751026 0x5f627b813f1641) (w 0x13dc471837502e5 0x220c022817d07a2 0x6e61588875001a 0x1fbc3da834512c5)) (q (w 0x204c19c89a706fa 0xbd43768a61003a 0xca4192822105ee 0x744098851114a) (w 0x220c0b4811d0c9e 0x30d2114c875001a 0x5cc29b806305aa 0xf7c1ba86cb113e)))) (q (q (q (w 0x5a4409841d08e6 0x274c33e89c90a9a 0x11434884f70452 0x9b643a800d1106) (w 0x25c57c88af112d 0x5cc5f080630aca 0x6e4432817d02d2 0x27241dd89d30d02)) (q (w 0x12141368139182e 0x13dc2a686910452 0x11443a800d1106 0x67c189859c812f) (w 0x134c02988970732 0x25c0738375163e 0x19bc4e481b910ca 0x305c4e98681097a))) (q (q (w 0x8a4242826d0272 0x220c27b854d0d22 0x1160228875001a 0x220c327816104f1) (w 0x25e0228875001a 0x29dc45d8191113d 0xeec4f388a90a6e 0x274c4e487b50cfa)) (q (w 0x1140dd81e70a9a 0x3444181691026 0x784371416190ea 0x11440980b30f6a) (w 0x25a0b4c16910ea 0x13dc0b0804502c6 0x5a4447800d1106 0x7bc44f404590ea))))) (q (q (q (q (w 0xe3204bc21d0446 0x29420b0cb1f0896 0x13fa0b1c5190a56 0x1dc20b4c3eb0296) (w 0x76458e81570092 0x28ac22e842914a2 0xe7c4a5852b0a32 0x20d4623819180ee)) (q (w 0x2fa440e80e910fa 0x31240c8419f8afa 0x298439089930552 0x14c4373819f0696) (w 0x2074074887d106a 0x1dc575857d17d2 0x1d72076c0fb01da 0x6444a5863b0096))) (q (q (w 0xe7c11b887d106a 0x2fa440e80e900ee 0x642076c0ed0afa 0x21f441a80ed0cee) (w 0x15f45f4881d01d2 0x28ac260846e81db 0x1e9c09e8881163e 0x56458e81bb03a2)) (q (w 0x1dc43e883502d2 0x2fa440e80e910ee 0x4f607688830afa 0x4f407b8b230fc1) (w 0x21dc07688830d16 0x15f45f4881d01d2 0x4f61658ab081db 0x5a614d84570c31)))) (q (q (q (w 0x1b44633893d055d 0x67e36d86271626 0xd340dcc3e71335 0x199c005837c8453) (w 0x31942ba861f1426 0xdbc3a3852301a2 0x5842148751071a 0xe7c4ac851308ca)) (q (w 0x1a42f985f51036 0x307c1d1819307ee 0x206440a88250912 0x20ac0f484d50006) (w 0x6dc1c1400b85aa 0x2c526881f18ee 0x2b0a005c82b05aa 0x258c2a68c7718c6))) (q (q (w 0x26c4290879d103e 0x311c1cf8a4d068a 0x2c4f787d703d2 0x1eec038879c80d3) (w 0x15a408e81e303ca 0x153455684f509d6 0x7a41ec8521103e 0x27bc3eb80691032)) (q (w 0x1a600588231036 0x1c62f88be31891 0x110c17385191035 0xd2c1ac819300e2) (w 0x1a42f8881516fa 0x25d4192400b8016 0x1c633586ca80d3 0x8a20cdc66f0335))))))) (q (q (q (q (q (q (w 0x317c255849f0f42 0xf6c0488c5a836f 0x1984534422989d6 0x56458f806d13d2) (w 0x190c23d871e84db 0x7342ad42798a32 0xac634e86de855f 0x10a43a88475171d)) (q (w 0x37411d43139422 0x205441283130f76 0x20ac278851f0a26 0x8a2190c1cd0a42) (w 0x13c4189422989f2 0x2d42189c5130a3e 0xa942d643398222 0xc4a152c3830542))) (q (q (w 0x84c2ec4313838e 0x1eea19ec5950b3a 0x206406e823b0626 0x7a4635882b0006) (w 0x206c40f8815104a 0x17bc0e684008477 0x1a2440c84890326 0x31bc00588210006)) (q (w 0x8ec40d881f1052 0xc637423b8ff6 0x5ac585881a8693 0x206c1a4881e82d7) (w 0x734190885286eb 0x5ac40e881b103e 0x2062190c3751032 0x205441280030626)))) (q (q (q (w 0x31bc40f881b0f76 0x7021bac81f1036 0x14d40b5881d01ba 0x211a0e0c81f0642) (w 0x1e416086f905d2 0xfd41fd897d0742 0x52c1dd83e100b2 0x134a02cc03d0912)) (q (w 0x179c1b789f7003e 0x14fc18f81311712 0x12f426387ff007a 0x14841908815104a) (w 0x207440d881f0a26 0x4dc2f3401f82d6 0x1ffc066853f063e 0x13cc1dd805907ea))) (q (q (w 0x8dc4128c63003e 0x1f5c19085350d22 0x148441488190912 0x207440d881f0a26) (w 0x8ec3ce808f02d6 0x2fd436a401f86ea 0x26c1b382dd0182 0x1e74047801f12c6)) (q (w 0x1484415869d13ce 0xc8429a86910476 0x5ac40e83751036 0xd24414881f0fae) (w 0x1e7200fc81f1036 0x20a400f81e10f7a 0x7e40f87d706ea 0x207c00f81c118dd))))) (q (q (q (q (w 0xa6c053401f9036 0x29e4f7882a80b3 0x206c40f8523003d 0x7e40f83210ab2) (w 0x20742a684f70ad5 0x7c36d881b001a 0xec40a3882a819b 0x33600f80cd03c6)) (q (w 0x20720a3cc77003d 0x7c29a854d16c6 0x20840c8881a82d7 0x67c2e285bf1032) (w 0x155440a882502d6 0x3343dd863b003e 0x16340f4416b8ff6 0x5ac4154191803e))) (q (q (w 0x1eea0b5c6270322 0x1fec0b588231876 0x744136416b819a 0x206c3eb8949129a) (w 0xc0e5857d1032 0x155440a882b0d36 0x8dc06687bb0c76 0x18b431786db02d6)) (q (w 0x2ca20cfc01f0a9a 0x7064688127038a 0x3343dd8815104a 0x26ec40c419f833e) (w 0x7a20e5c81d1046 0x2dbc3ce419f833e 0x72c2a183370582 0x1b6c0b580cd0f76)))) (q (q (q (w 0x206a0e5c19f003e 0x17342f7882106e2 0x150c32c86571032 0x1a94351812318ce) (w 0x72c2a686910d96 0x5ac00f86db033e 0xb0459641239046 0x2c4c3138c670cb2)) (q (w 0x5ac09185c70db6 0x33600f80cd0f76 0x48e0e28c571389 0x3344148815104a) (w 0x15ac0f183b082d7 0x7c0f4854d028e 0x67c0b587ba833f 0x745f683fa833f))) (q (q (w 0xe2c4cd87ff0776 0xbdc17a8c5f0e42 0xc9462b879d17ba 0x1eec0be89530652) (w 0x20640cf856102d6 0x153440a8825155a 0x20a40f48691003e 0x6da0b5c477019a)) (q (w 0x7a4348801f0962 0x6de4a9879c833f 0x5ac0a3819f833e 0x20a20e5c0cd1052) (w 0x67e066816b033e 0x20640e58bbb0f75 0x7a400f819f09ea 0x317c24f84e08397)))))) (q (q (q (q (q (w 0x67c2b081cb0f3a 0x7c2a680cd02d6 0x13820b5c1e90d22 0x51c608419f886a) (w 0x72e0f4801f0a9a 0x20940e581230f75 0x5ac0668829102a 0x3344a988288247)) (q (w 0x2712091c1230f3a 0x20940e8837f06ae 0x79c0db416b902a 0x5ac3dd81470ad6) (w 0x1b642a688290fae 0x7a4091882b019a 0xe7c213416b803e 0x1afc41088f30bde))) (q (q (w 0x5ac0ed890906ce 0x1b640c88819057a 0x48c41580030906 0x1eea091c1e9003e) (w 0x49c091416b824e 0x5e412a87fa8323 0x18c03a85950b3a 0x1e7460b844d1042)) (q (w 0x317c1a6895907f6 0xeec2b4827108ee 0x2724153866f0d02 0x1eec0a381e313a6) (w 0x206c348854d0322 0x7c0f48123023a 0x7c0f1816a828f 0x51e0a388188323)))) (q (q (q (w 0x13d41538c7b1391 0x7c2a68191028e 0x48c08e81e90d22 0x15ac36c80a6828f) (w 0x1f5c00f81e90a9a 0x13dc0b54191828e 0x7c0f481230322 0x1eec51c826c82d7)) (q (w 0x20844a684f70016 0x138c337868913a6 0x153441488150db2 0x5ac0dd81470d22) (w 0x48c08e881b1032 0xc066801f03d2 0xe0a387d7014e 0xc8a005c96f10ed))) (q (q (w 0x153c3c3401f843e 0x3360768866814f 0x3b62a4854f14c5 0x265a091c12115a5) (w 0x16fc353414787c6 0x1a8c367416b8af2 0xd1404c41918d1e 0x5640738845017a)) (q (w 0x1ce16c81d900e6 0x2661fa89ab0c8d 0x67a05ec2f718d9 0x2e84433419f8aa2) (w 0x1ce450141b785fe 0x76e00688728397 0x23b20f4c127164d 0x220211dc72104ee))))) (q (q (q (q (w 0x148c3f64255801a 0x2a634880a884e3 0x2bc45e9818b0e81 0xba63888a688537) (w 0xbde3f0800d0fbd 0x13ca18fc0450fa5 0x2af443b43218eca 0x284c22483aa8693)) (q (w 0xd1c361434d94e6 0xdd6264801886af 0x2b9a1c0c3b50025 0x12ac2b843a38cbe) (w 0xec61ac87268757 0xc621d1c3a3060d 0x3a400143b586d2 0x39c1da86a081d3))) (q (q (w 0xf4629588f4876b 0x10542dd8bc3082d 0x19dc26783ee87c3 0x4fc27643ef8be2) (w 0x10060a0874087f7 0x1419280bd0651 0x301c11087ce817b 0xd1c1a8893713ca)) (q (w 0x109e16a800505de 0x11264358b5b0fc9 0x2b0a200c4011585 0x2742200c401027e) (w 0xe7c4014457937a 0x2ce455c44739002 0x1216009839488f3 0xf82264c80f1025)))) (q (q (q (w 0x1f821f0c04f00b6 0x5c5c244e186b6 0x135e07b84d689db 0x6ec0e881ad05ed) (w 0x33606688788a17 0xeaa276c01909d9 0x12ac27243ab83ca 0x14344ad84ea89cb)) (q (w 0x152e0938bea8a6f 0x19dc6118345133d 0x247a2abc39f188e 0x12122b2c6330aa6) (w 0x1c52242c375002e 0xbf41ba45ad868e 0xdd625184ec85fb 0x13b2251c4ab0ad9))) (q (q (w 0xeac2b5846b0a92 0x18a41bd819a88d7 0x1344183419b8cd6 0x110c173437b8d56) (w 0x2aba2a4c6450c92 0x14f41bd46298732 0x7444af453d8be2 0x1a6e1118c528c9f)) (q (w 0x204c350c5211005 0x1ff418988028d4f 0x3440146c3901a 0xdbc501897a8dc7) (w 0x1bbe29f84290ea2 0xa38dc5530799 0x17140de475d93ea 0x1e1e2638774837b)))))))) (q (q (q (q (q (q (q (w 0x198c330858112c1 0x149447a458181fa 0x1ff429f8539054a 0x7144058773101a) (w 0x281424785e8854b 0x1e76196817a8bd3 0x8123ddc5c51539 0x22aa3e7c58b15ee)) (q (w 0xa264c7d50992 0x1f5e073811313c2 0x5ec587813f1609 0x23241e647fb82ea) (w 0x103436647ff934a 0x44c001440d8c5e 0x10d42a88c748227 0xbee17d80028d9b))) (q (q (w 0xa105c20b0005 0xc6c0014317862e 0xc6618c80028637 0xa18ec31d0005) (w 0xbfc08d4315862a 0x45e08b80028237 0xa086c10d0005 0x1a2c0014115822a)) (q (w 0x1a3634680028d17 0xa195c32b0005 0xc34001420f841e 0xc3e1878002861b) (w 0xa17cc2f90005 0xd94001436386c6 0x846108800286cb 0xa10ac2150005)))) (q (q (q (w 0xbfc1974217842e 0xcb617f832c865f 0xa1b6c36d0005 0xda4001480f91fe) (w 0xdae1b5800286d3 0xa40ac9c10005 0x291c00147f38fe6 0x206e52280029033)) (q (w 0xa40eca670005 0x26fc001450f8a1e 0x20865648002903f 0xa411cbb30005) (w 0x16c4001482595fe 0x209e17f889a8b63 0x28a221bc4370005 0x194001482985fe))) (q (q (w 0x107e20f800280cb 0xa415ca1d0005 0x23e400141b5836a 0x6b60d68002908b) (w 0xa423cb170005 0xbfc35a41f383e6 0x73e17f81ce8d6b 0x8620d3c2ff034d)) (q (w 0xbfc018421985fe 0x212e17f8ad08063 0xa429c2ff1575 0x184c001403b8076) (w 0x218643080028c27 0xa5244dc2ff12d1 0xbfc1af429585fe 0x43e087800286bf))))) (q (q (q (q (w 0xa4a457c9770005 0x1cec001429385fe 0x11602280028e77 0xa245c48b0005) (w 0xa6c001431f863e 0x232654280028537 0xa1dac3b50005 0x142c001416b82d6)) (q (w 0xe2ab80028a17 0x2eba17fc2ff0f39 0x25822abc3a9121e 0x8c01084d30cca) (w 0x237e27b86cc8f3b 0x552471c5791769 0x14bc17b48f39406 0x40c384830a91f3))) (q (q (w 0x196c22685988e13 0x39c183465b8c0a 0x1b5415886d091ff 0xbe434342b18d1e) (w 0x125c1ba46a58d4a 0xbe41b1831c86eb 0xec61a583b086c7 0x172420389b70da9)) (q (w 0x19f427583d70c66 0xf6434984e90d02 0x2aa454686ec880f 0x17e46148870892f) (w 0xb7c31848718be2 0x15e4347895a8c63 0x243e509886a9213 0x1b2a143c2871745)))) (q (q (q (w 0x1b2e34886a30aa2 0xc6a412c1e71049 0x31a233cc6690cf2 0x1dac2a249158a9a) (w 0x157427945458e46 0x4dc193455d89de 0x1bc0ff42218442 0x7fe1cf874280df)) (q (w 0x21427c814102e5 0x1d841a88714810b 0x1afc441474396d2 0xb9a3b5c34506aa) (w 0x1b1432949198ee6 0x7d418d46c592da 0xdb40898318926f 0xaa615489329293))) (q (q (w 0x5c40bb81e709f9 0xc943d3811d00fe 0xbb417d8791134e 0xc5418c8805042e) (w 0x13f61f5868d0a1e 0xbb41918b3f0705 0x1a341088083062e 0x44c3f081bf1192)) (q (w 0x5fc44048c989fa 0x1f840df838305aa 0x138444188c9100a 0x13f61a284fd0226) (w 0x5c406480550f21 0x44c0f08845145e 0x24454b888309c2 0xb4c44087a70966)))))) (q (q (q (q (q (w 0xd1434682c105aa 0xc62422c4fd10ae 0x44c0bd48c985f6 0x1e9c3f080911297) (w 0x7340e481bf11aa 0x13f41c188570376 0x44c2708882929b 0x143c4108c5103e6)) (q (w 0x21144a641f3868a 0x13f442b81f3100a 0x5c408987e083e7 0x7cc1bf81bb037e) (w 0x97227ec82118a2 0x13f40a4805b138e 0x7cc108882118a2 0x13f60f788808293))) (q (q (w 0x21ec10e81f316fa 0xca40a488050446 0xbec49b450f823a 0x5c40318c4d0486) (w 0x7ce0f9837e8487 0x91c43d82d509f9 0x90c0fa821d0446 0x18c62682fb0636)) (q (w 0x524402868d02e2 0x1f820a4c50f0376 0x7cc0a48113037e 0x5240e487a68293) (w 0xe34638414983e6 0x90e33a8a7883e7 0x13621c6c5c11211 0x14ec30e83c9132a)))) (q (q (q (w 0x136636d86fa8793 0x159a27ec2c10189 0x1484409450f86ea 0x19d64018a970a77) (w 0x13e411480a90e35 0x1dd408489628df7 0x2a1c37d8141027e 0x148424788130f36)) (q (w 0x73457e855b1002 0x201440885230faa 0x123e4018675001a 0xdb401e8331115d) (w 0x212445b807d01ce 0x200c08e815702a6 0x1bee3dc81dd1022 0xcc438b8bf7108d))) (q (q (w 0xea38dc7fd101a 0x208650188b7042e 0x741d9809b0112 0x21160ee88030ffa) (w 0x134a38dc71b0ee9 0x154c0118321097a 0x2c240ac83cd00fa 0x1ff401e83db0ee2)) (q (w 0x1be440086911006 0x8c422871a8047 0x1d4454386f90df6 0x144c23f8813140a) (w 0x156c290879b1002 0x7740e98afd0a3e 0x34402848f0f72 0x148c3ea86751022))))) (q (q (q (q (w 0x74e40187fd101a 0x1b64348854d09c5 0x123e49a86890643 0x1e6c4b2848d01e9) (w 0x6ec29787d503ca 0x20042ec8c0f0ada 0x19cc27b84f50f72 0x20445c1867b0cfa)) (q (w 0x1a44401848f1026 0x1c82339c42b0a9a 0x292c5dd80fb1406 0x1e6c1f487731696) (w 0x20043fe880d130a 0x1f521f4c1bb1006 0x1ee41f486758a5e 0x12a42b3856d09ee))) (q (q (w 0x204c4018673166a 0x19ce2d0854d091e 0x13dc46f89ed0799 0x19d440148458d22) (w 0xf3426280f48ceb 0x15b405381d908ee 0x26141f4879b12ca 0x200442287b90992)) (q (w 0x1a4440985a1166a 0x1cc3cd40f58a9a 0x11dc234849f0ac6 0x1e6a039c2f31002) (w 0x1cc2b681e50862 0x13dc5bf40738a9a 0x13242a680730f72 0x3d4408819f079a)))) (q (q (q (w 0x1a4424785a10ce6 0x1b345d583cc80e7 0x1a4427b816503ce 0x2f3c27440f58a9a) (w 0x176460786811802 0x13dc0f181890ad2 0x7020b2c54d0d22 0x1ee4179c7fd101a)) (q (w 0x204c264816507d3 0x201c24780730db6 0x204a0b2c5a103a6 0x2462179c48f05e6) (w 0x1ff41ba85030392 0xcc19e44699022 0x2c543ba8681117a 0x12ec2c7841d116a))) (q (q (w 0x17e42fb846911be 0x11dc32386490bde 0x3d42b4879b0dfa 0x1ee427b817d03c6) (w 0x2044264816505e6 0x204c2d080730db6 0x201c2a68691091e 0x12e4264403383a6)) (q (w 0x175a0b2c54d09ea 0xcf61aa80fd0c52 0x1ee427b84e501e9 0x1f544c285d9067a) (w 0x30ac3cd81650a5e 0x200c2a680330d1a 0x201c24788130b42 0xce401891b03a6))))))) (q (q (q (q (w 0x6ba07ac2f30f71 0x2bf20b2c09b022e 0x204407a880703ba 0x2a5c0e9c7b91002) (w 0x1b6c42183cc883b 0x5142df86271626 0x11a6401800d100a 0x139640986a1100e)) (q (w 0xcc40581d3083a 0x202c54b84e483a7 0x85c2f5441d8066 0xe6426487d71182) (w 0x2a41dd811d07ea 0x15a404387b115c2 0x13dc354854d0802 0x148440381e7126a))) (q (q (w 0x2004019880b083a 0x16ca272c1d31006 0x13dc0f384e508ee 0x74c4018521100e) (w 0x254c3cd41d3926a 0x107440881d309cb 0x20440e68afc83a7 0x201a20ec801083a)) (q (w 0x74c409841d091e 0x1076247881283a7 0x6cc1ba8457156d 0x17042bc8b0109ea) (w 0xf320d9c3d90d26 0x204c22bc92d0d7a 0x6cc40385790d42 0x202c0e985c1126a)))) (w 0x5038066 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,55615199897253658359308340),(2,67),(4,123709756686490),(5,1008923974744850517),(6,712789),(9,119860593524869),(10,139103322202328),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(15,3355828265),(17,556737679423069598178004982560384377626640),(21,65288930955623952536486021),(24,76168525484912314399490101),(25,1031416680557559848),(26,981897982156251301),(27,73753035317191153793925269),(29,59243416400315122732539956),(34,138548733771828),(43,13825794191),(44,130302598029444),(46,9076798002144061571207),(48,64987179143083960426365063),(50,9335079409983541116980),(52,5839044630),(53,55528894341140),(55,454903697760395269),(56,1153056760980685022),(57,633899053038733407011916800040),(61,21761550277852453192908804),(66,7933005263191407755399),(75,9298244506562213519399),(76,4990044759106894406187790411268144),(82,5111761501465224958596606862622853),(83,1153054010859184288),(84,120411020517526),(85,15944596504596),(89,6509895697),(90,46731190542358),(91,53881573187643),(94,477405752508727300),(96,7047444454062500708488),(102,8412679115215712100377),(103,3355615251),(105,2089301138439589272497593195503620),(106,1153058959735447742),(107,7969822190145161552008),(108,434201),(110,139104395911375),(112,1139543212849610967),(114,7748474768760792842387),(116,8412152194057900466201),(118,1013432526067826774),(119,8264848494286016135264),(121,14942159953224739758086),(122,1031448021001502760),(127,10810355035427039723586),(131,2535563667321644799294094920695812),(132,1548320),(134,84122639949876),(135,1080950232232017972),(137,86321931657268),(138,84122639835188),(139,86321663090740),(140,85772108734599),(141,684629066775560245),(143,15089819498399343575065),(145,17614360195764927892965315670062587908),(150,52232104517700),(153,83572547657752),(154,74357830281905344559308966),(156,1135026966690889852),(158,68722496970784),(162,1085494519158989007),(163,69823804979442337566736519),(164,8449572657244570042420),(166,68727664844845),(168,5608368697541545656344),(176,2211045120614873819911350741155844),(177,2535578531065335105675312960651280),(178,6936696433976565342260),(179,139104597409980),(180,138554371768461),(181,1085494519158644788),(182,2028451431934945550567630908325894),(190,123709487784083),(191,139104396026044),(193,1318960),(196,8302034751047589240992),(197,7933005276386017091719),(200,1153048513099817150),(201,62129655382057),(204,237589),(205,633899658091961546534859497672),(206,9445872508951535780027),(207,9445840983204455735511),(211,76168673036345256067563573),(214,626466576951911978840079106100),(216,4501275802401721557015),(217,8523427210077968867496),(218,9334881253798960111668),(219,117657945407541),(220,4990042282926540199340384112410758),(222,8892402627247341117606),(224,68726590816281),(225,13745371881480),(229,14647012061239996260375),(231,64987179116064012466552885),(233,1031434277105680424),(237,16107044951),(244,6509764628),(246,12684501033),(247,132506655170726),(248,68727664943149),(249,17614319677993487670919285338238140420),(251,562979093835259945),(252,463926289976598566),(253,46732801286149),(255,4612140928723895951396),(256,55528894382125),(258,10773132750418941878276),(259,10773348923201055662084),(260,10773348927599370608649),(261,95119098552372),(263,92919806599220),(264,125905424130100),(266,125905692565556),(267,125905155432500),(268,851272699623800885),(272,3355779079),(274,6912614447),(276,67103315993873461336522897),(281,491537),(282,126455716831366),(285,2150145887743171664255145149235206),(289,130857119236286),(292,328789163828871193),(295,463924093503791136),(297,574474001627545014367587459225),(298,131955757547605),(300,33551602663459632861003820),(301,770135),(310,16783227632360673197199995386305126420),(312,1080949679992873045),(315,14647097636781151133702),(316,64636246876049689102260104358158475330),(317,8892344063958235553945),(318,557140119260236404448062406672),(319,12483674284),(323,55531914272813),(326,2515281264670128415047038104092700),(327,8523395679382079217814),(329,76171182140318101745598517),(330,4949492320208892321053154259304501),(331,80273342496881),(333,594276508784246998313030852660),(337,923325895078477957),(338,4665370194475595044468145724391449),(339,9076798003793396162710),(340,7449518127),(341,495423450023059494),(343,6510329936),(344,8855509139100526166206),(345,98531217821736868141146180),(351,16040190086),(363,73753330465034202215948305),(371,279808000370424893023302664236),(372,122105234464770586342391812),(373,10810269442293295915054),(376,88255274563521079140515880),(377,1031448021000585241),(379,14362574876),(380,12550823988),(381,12013690932),(382,74357940935334443680751763),(383,65288193085858804795506741),(390,103916265431092),(391,101716839407668),(392,46733808017437),(393,3911146639524423548953),(394,846777896022474804),(395,9002857885867223318580),(396,9002857885867223187508),(397,9002839868169239298100),(398,9002857882567748780084),(399,138546787024920),(400,139104597319895),(405,101716168220724),(406,12416516149),(407,12416385077),(411,9445818464104860688529),(412,65287897924442826694860933),(414,8560320643241081217049),(415,17614299336156716655798721020602515460),(417,1153056759436763291),(420,15034138720),(422,97926791872973894003752969),(427,46733204037657),(430,3800484196624749502471),(431,9298122869237550063666),(433,9002853371271070253108),(434,139100906020916),(435,139100905914525),(436,103915527053364),(437,139100905914420),(438,139100905775156),(439,1842008532686258180),(440,486445391383535689),(441,77380586962747860386750489),(442,1080987620258488521),(445,37782916814587378608283698),(448,1031444175261311109),(451,80273342496835),(452,2028451431027771525467597734821894),(453,9076798003793396162695),(454,8523427196882688213143),(455,1035947774888738918),(456,108311694327940),(457,109411205955716),(458,116008275722372),(459,124804368744580),(461,72845750530553640209686664),(462,55531914502217),(465,563009331076177940),(467,76472860125353250124963988),(469,9445746394416463192209),(470,11953940561512800755716),(472,1842040974185308206),(474,40545186275566254488463338508478906389),(475,112163609419908),(476,125358017388676),(478,1153060609002676256),(481,382851053202341893),(482,2150175607069564678944540112306220),(483,144296839372810255352891677163454158020612),(484,508963389251969103),(486,981897982156013608),(487,12027664488512367419398),(488,2535563670948754542750430791057452),(489,12027736550504854511622),(491,1044962122311262409),(496,574474001738252496559116836999),(498,77379554454049721255460998),(499,1035941177416278150),(500,92369178304552),(503,4612194980716322824245),(507,62129789599785),(509,74357129233564152391475347),(511,9335160510514921660614),(512,72544072572557683256926340),(514,119861130412236),(515,8523395679932774998217),(516,4094009376),(517,794711),(518,77380476935391137280688303),(519,1769972930760245286),(525,1567320846488952860),(526,1031448021001273384),(527,6789185535630768283700),(528,138554573168781),(529,2662693),(531,34156065568767196313067561),(532,15053020595190753755202),(534,112709740839044),(536,7583506449),(537,113809252466820),(539,1153060607727394868),(540,120406322233476),(541,2292174755704676234238832788545585),(542,224307217989731),(544,6912786473),(546,1639378441399312433),(547,5167980614),(548,1026906483658760242),(552,8389042212),(555,42041541457723529160050102813785915432),(560,62129655373872),(564,8892371100951108714536),(565,77380107905920321918836881),(567,2515298597341762028529913308921884),(569,900812291229392936),(570,14647043593583743614985),(572,70125999554385140944257157),(576,139104396026081),(577,139103322169534),(578,4990076945549834728880645088960690),(579,508967237811183693),(581,1130504672546816052),(583,1139536614906986536),(587,67294317402788548294547841876412743684),(588,1085487370991116421),(593,9445746397714998100113),(598,72845344589573134576918664),(604,8302034751047320445073),(607,12483657775),(612,138549740666920),(613,14363025563),(619,382846103252607001),(620,132506252337342),(621,9335133491666540486862),(622,309519165997544756919495245870),(623,463924093772177430),(624,963856090553565245),(625,1153060609338540254),(626,92368641335336),(627,114903864606728),(629,999917878962077846),(630,131956026753228),(632,53331616145440),(638,7674498634683864121393),(641,1031444172710330408),(645,5132014198391760067136552089952281),(646,9076820523440800456902),(647,77380107905923624346517705),(654,74357719601440902301991080),(660,10470006881),(664,14942245541958624911366),(665,307041169597786374370585231388),(667,609136625549340423675277000872),(669,1134999471584354344),(670,4612194980716322717749),(673,77380144857960215047700649),(674,262472306053458114634320543810),(676,279807093676060176553326542892),(677,204808),(683,454910295165534213),(686,77682560721752317327098006),(687,6912548886),(690,9445872511700449288399),(699,139104396042430),(701,15436906723),(703,4612176966317611827237),(704,454917993894682649),(710,139104194666711),(712,1013422626637553797),(716,1062977070777794724),(719,1139542110183596189),(721,7584096297),(725,13423386765),(726,2150187976193165593699170983927814),(728,76473450434668909953187892),(733,1071984270166769830),(747,382843355748802585),(750,53882177339442),(755,262470492295739760873408970758),(756,153825244086824920865449173177494369517572),(757,59243416400319521383055493),(758,9445872500154771898583),(766,76473081499819321599402132),(767,13429788193594314162220),(768,13429788191944442740780),(771,1139534415481462938),(777,8449626711987856973876),(778,1080994217999302828),(779,1135039063399170220),(780,1135037413527748780),(785,1648379043718479918),(786,1648378493358686254),(792,77380144830928721678819497),(796,131957436235919),(800,37480722203630075017445425),(805,139103724904655),(806,70126220901798828529885329),(807,85771570913305),(813,77380144830940816575168676),(824,1153058959735447647),(826,92369446740008),(827,4612194980716322824212),(828,1112490274037334068),(837,16980549684),(838,16443547700),(845,62129319518244),(847,1013428127752855750),(848,92367366135848),(850,9076897086833086128180),(851,138549740183592),(853,563009333827764284),(854,4026867729),(858,636377653311096785366848700469),(862,1044962122311327951),(863,140754468831420),(865,756658068611465241),(866,633901773749088908676670750909),(869,140753462059223),(870,9076834032590415126728),(872,140753462083774),(873,9298185943824139460677),(880,1751936540138848260),(881,11275001896),(882,1769950938648330244),(883,1787965337157812228),(884,74357940935341591244529842),(885,1751958533056086060),(886,1823994134176776196),(887,144295842390978565139435632540204430049284),(888,9076897086833690296498),(891,62129789542417),(892,3350793),(893,2944042771842851205749761313531542240969949200),(894,92368641335345),(895,1013398437112283152),(896,3252501),(897,1103514415360712870),(898,3318037),(899,34156065550755547723612189),(900,46733271146501),(902,2400521),(903,3252517),(905,3350821),(906,262474118076930293647676858374),(907,7583686688),(908,252559716987521837668862312452),(909,2821272963453877373398274058766589365548548128),(910,1248992834102988067605029651240836522819551270),(911,14352044320389790793794),(912,1783483730447679532),(913,14499618272979467206722),(914,1819512527466643500),(915,1842030525603495980),(916,18610368442077862137924355328336510980),(917,119687788433222472697184272),(918,3350833),(919,307041168527758110209454997532),(921,3350845),(922,8389492795),(923,9335137992515777699993),(924,29139205824517),(925,72846562344937014544752692),(926,9445872431973909471252),(927,3318085),(928,131951194325124),(929,144296673259828550656315061170883338059782),(931,3252551),(932,3318087),(934,16107003984),(935,14942340130748496445506),(936,14610298737421724516418),(937,218259904036963),(938,309517049491862665987245850668),(939,309519165997544756919897989124),(942,9002857885867223064628),(943,3318097),(944,247607957346947703477079523334),(945,9298285040065083850942),(946,981902929958609095),(947,328785314934104084),(949,9445795932904865898549),(950,80273342496875),(951,9445872513900344762542),(952,15089819494548301324294),(953,8389091360),(954,756685010740740136),(956,1026900988382969956),(962,8302012232496072245382),(963,7933050303584452771880),(965,80273342496852),(966,1134987379439861884),(967,76473634987712128990503090),(968,963850593599782998),(969,1819512527668027438),(970,684627416702812184),(974,3136185197056112009221),(975,1040449724912705683),(976,9076811514592278274183),(984,1013429776952729733),(989,1085494518890438832),(990,7584096273),(991,1008886589873487968),(999,5922773123432248464595466318053380),(1004,5192893615759504418732463919136792),(1005,1842034377115516977),(1013,16107003945),(1016,1049465172316979241),(1017,134698496589876),(1018,8892371097102147199144),(1019,90716957876292),(1020,7181475908),(1021,4381532844222440054032584299126824),(1023,5192893613643884288457754436436008),(1031,1153060609606262836),(1034,1022420481855488052),(1035,486444289657053225),(1036,139104395690036),(1037,6936732466622344888372),(1038,1139542110049198132),(1039,968358592548855860),(1040,4427009653125698854929904111651080178732572676),(1041,1153060607525888052),(1042,68010047175509187411091508),(1043,8264825944947502260245),(1044,8855121764102300934165),(1045,77380587507737847567384628),(1047,1450016),(1049,138548934582325),(1051,2150098844208105591415719610859524),(1053,712754),(1054,9445818463007429755087),(1055,1013428127148482695),(1059,1139511871331786804),(1060,17593863946245),(1061,68727664894005),(1063,4026966036),(1065,9297843628468399939605),(1072,76473007717344430653481012),(1080,2535581007852476854415173825634308),(1087,88255274563517779733061636),(1093,32988905938981),(1097,16107003952),(1101,7181320245),(1105,26391030702085),(1107,152464114598858756501397245106032220438536),(1109,491549),(1110,463924642991120452),(1111,69217939977452939333476404),(1112,9445818460806795878576),(1113,46733271146521),(1115,382835107532316694),(1116,4026966057),(1117,140753462083795),(1119,51682885394454),(1120,434198),(1121,712757),(1122,140754468872421),(1123,999917878962176150),(1124,9002857885865209913396),(1125,5704687641),(1126,60480052568134),(1127,13540387581146570522690),(1128,491545),(1129,88255274419400942389723140),(1130,977365238222078024),(1131,454910296507842580),(1132,76473561187226685007274180),(1133,1040457422434017446),(1134,1085494517279801510),(1135,74357424422003927749820569),(1136,14362542104),(1137,9003051565391755378821),(1138,139104597319868),(1139,114903864623172),(1140,9445818456959042003104),(1141,62129655521297),(1142,3557064724),(1143,76473782561602586930552865),(1144,794684),(1145,14647012045846028025860),(1146,262470492037476332793191841836),(1147,9076770979995400192083),(1148,117658214178901),(1149,968384434159108228),(1150,563012082606874641),(1151,81917643235378),(1152,7896039713597162946600),(1153,689132662241525788),(1154,8560262140434176327816),(1155,1153060609002676412),(1157,1139535514053419196),(1158,1139532766213980314),(1159,1026877345527005220),(1160,1126021967331434643),(1161,77380587593332631719485609),(1162,9445746394417134690464),(1163,62129655373895),(1165,117659019157544),(1166,65289410679057909577621637),(1167,1153060609338491102),(1168,132506655170695),(1169,37480832969660160073408558),(1170,5354754227835731798084245444935684),(1171,1548385),(1172,4026966052),(1173,98536272306184154365149256),(1174,9335097462319832735945),(1175,9335097462319832735908),(1176,76473634987712128386293907),(1177,434214),(1178,14362673192),(1180,123154966773793),(1181,132506655170758),(1182,9445818464106941382829),(1183,7583637536),(1184,9298244508218461790415),(1185,16845750444),(1186,69823435981488475943780484),(1187,9445818460256972906672),(1188,76473560930493464069742644),(1189,65288783381671362859958324),(1191,83015275585556),(1192,46732801245209),(1193,925713),(1194,7382818854),(1195,3355754521),(1196,454910296977907782),(1197,74357498236005667501834391),(1198,508962286787174438),(1200,382835108740366361),(1201,846763051877277829),(1203,981897982156275784),(1205,40134322102279),(1207,963856088674517077),(1208,1002753497152480338513062150150),(1209,3557081110),(1212,62870636653085369849487502),(1214,39881383643390443131807643919503704200),(1215,756690505815466024),(1217,109410601533513),(1218,1085491220153868433),(1219,1085491219684106385),(1220,1013428127551529120),(1221,9003056068993060470893),(1222,2048766033420227578026672261546020),(1223,9445818464106941358256),(1224,712742),(1225,328789163828887577),(1227,8523413684433733386406),(1228,8523409190731657134287),(1229,9076811514592278274246),(1230,77380586962747860722294825),(1232,1318972),(1233,20771337609746077662833545067477958688),(1235,335889),(1236,9076870067981147463751),(1238,76473561025074554004021396),(1239,508946894630887441),(1241,7969930299079226622021),(1242,14610384314611207356482),(1243,105014636109975),(1244,72846340934460285912645768),(1249,68726054076475),(1250,3911007005393234894870),(1252,1013428677844189334),(1253,8043721778971679006760),(1254,2751701009),(1255,60480052568102),(1257,1013428677844287638),(1258,131951059410985),(1259,72846082459336082153635976),(1260,56631627399206),(1261,9445840983753674440876),(1262,900805695770263613),(1263,1153060609338359994),(1264,8389042196),(1265,262463237855265752722788368388),(1267,7583563793),(1268,88557542911920581306949641),(1269,9445818456959444779215),(1270,132506252411087),(1271,1024029),(1272,55529364168745),(1273,1466390),(1275,508960089106317320),(1276,1139545962031358174),(1277,382843355748802580),(1278,1153060609606852813),(1279,1139545961830031567),(1280,91812442480676),(1281,1787965337627713540),(1282,123314603042287727034376258),(1283,68723033915412),(1284,60480052568105),(1285,7584178224),(1286,123314344747334449828053058),(1287,2515298598550835422096582739853378),(1288,46731391868947),(1289,56631627382820),(1290,204819),(1292,1153060607727689918),(1293,2147688468),(1295,4899151889),(1296,139104597450940),(1297,999917878962077875),(1298,56631426072617),(1299,972895731106570441),(1302,1139545961024725214),(1304,604184865318429929677389676624),(1305,22542136057863),(1306,7583637529),(1307,563012082607079492),(1309,53331683303456),(1310,1010193228122421059865476087840),(1311,6509953049),(1312,8412399899736201928725),(1313,1126030763626258622),(1316,307042983687519092713074475052),(1317,385041),(1319,37480832969667857997119537),(1321,8389607469),(1322,9445818460806795624557),(1323,1153060608063037614),(1324,9076770979995400216723),(1325,37480722248663321169739820),(1326,55616380669044203415732247),(1327,1085494518957662409),(1328,1819512527466668073),(1329,981902380337037398),(1330,1139543211775811774),(1332,88255311515560969450618884),(1333,1819516378978623520),(1334,56631425908743),(1335,56631627210784),(1336,382828510462550021),(1337,59380540940324),(1338,463924644199129120),(1339,1153058959735447774),(1341,4094124070),(1342,483366),(1343,8892375605650248040624),(1344,59380540940356),(1345,6778626084),(1347,9335083938325132976273),(1348,8486204891529061244949),(1349,15717068780757343856017412),(1350,328789163828887559),(1351,56631627472937),(1352,55531914502212),(1353,56631627014151),(1354,9335137996365948010692),(1355,16980517093),(1356,74357129233564148096352388),(1357,14647097636780345917465),(1359,122407650382620728698175554),(1360,139103590686908),(1361,110620881945344067928195118),(1362,563012082606932016),(1363,657599221734547553),(1364,262463237744544753136515039236),(1370,70126110225834137407783044),(1374,15033172055),(1375,1237030),(1376,7969916788280344584325),(1378,7564011834922329342097),(1379,436892599463739424),(1382,98531513046213137300832328),(1383,6912622639),(1385,17614360195764927892965315670062546948),(1386,9003096602489420095689),(1387,109406776270916),(1388,1153060608667017403),(1389,7674638256168252850309),(1390,32988368936977),(1391,85770296262717),(1392,120411020517574),(1393,3726625148993857298457),(1394,311321),(1395,68727664902197),(1396,14905203422929881440260),(1399,60754721230774898969837608),(1401,3726625148993387438100),(1402,1139537164662710374),(1404,454910296508121096),(1405,130298906689604),(1406,508960090515644448),(1408,1040455223679312073),(1409,4990069521537040652818874308886696),(1411,508963389319012425),(1412,120410953269398),(1414,1085491219684073617),(1417,132506655138011),(1418,6198813158030546354216),(1420,55616491367525793297211525),(1421,307042983687519092713074475045),(1423,454910297112125460),(1426,55528894308372),(1427,53327991848980),(1429,8389042208),(1430,393241),(1431,393233),(1432,40133852299281),(1433,8389042224),(1434,9445818456959444771017),(1435,8301958157414907936913),(1437,393245),(1438,1071984270166999238),(1441,1139548161054703841),(1442,1837528577726857282),(1443,1085495069048881318),(1444,8781695141208057897161),(1446,9335137992517187010705),(1447,1080990361922641959),(1448,65287897906426778783719557),(1449,1153060609002676285),(1450,15089819494550180372486),(1451,9261337509272361509036),(1452,29140413816852),(1453,46732801359901),(1454,5704687645),(1455,6308945942),(1456,114912321380484),(1458,124809201172684),(1459,53332622778385),(1461,1000287592003346619396503273478),(1462,454917444139032612),(1463,3221430289),(1464,1085494519158989001),(1465,67076786634805),(1466,70126220951342272520454278),(1467,1548317),(1468,794672),(1469,68725181423641),(1470,7583793193),(1472,972895730905170070),(1473,77380476935390587122335950),(1476,15053020599039514230850),(1477,15302574180),(1478,9335178535351878426641),(1480,74357719556396108056346774),(1481,963825851366449221),(1482,1819512526661222429),(1483,140754467790909),(1484,131957302001805),(1485,3726683684792017559557),(1486,114905475432480),(1487,9999654948),(1490,77380144799411771630887057),(1491,75321915809860),(1492,29140078297108),(1493,8302007728900203085969),(1494,6912647209),(1496,1139545961628704990),(1499,77380144799411771496726680),(1500,6510051353),(1501,40133852315665),(1502,9224371949235441213587),(1503,3557007380),(1504,54429382639636),(1506,508962289807368260),(1507,56628405936150),(1508,1564845),(1509,8265109703064537825376),(1512,515036255277526834930159779856),(1514,110016824881920224040419396),(1515,6912925769),(1516,1013428127752831126),(1517,9445818456959444689056),(1518,62127776063527),(1519,4612194980716322660393),(1520,67103352950413652806238343),(1521,4058770141607484596265),(1522,279806488733480985624857280541),(1523,39881383675576884153227531066880934024),(1524,3726625148993387438105),(1527,53332622811168),(1528,9261373541367915528358),(1529,8412679160296561352741),(1531,262470492037476332792856297504),(1532,178283314408939000453610389508),(1533,4094124054),(1534,508967237542551600),(1535,1008926177124515936),(1537,3557031965),(1538,15436791910),(1540,59380405968901),(1541,1067448230181314708),(1542,2028404386586195586886435954900998),(1543,9003056068993060839629),(1544,8302034751047790174353),(1545,434205),(1546,3557007385),(1548,382846104057880593),(1549,454917444138770437),(1550,609138438975003871660595593416),(1552,2150158272886773930571461776523270),(1553,563012082606833700),(1554,131948576776265),(1555,9076870068535266394247),(1557,8389042193),(1558,7181492262),(1559,46732801212441),(1560,58830650777673),(1561,609133602644441523648273203334),(1562,56628070391816),(1563,1237045),(1564,9076901588234025877654),(1566,7181492294),(1567,4612194981816908292169),(1568,7583793197),(1569,60453559790618005377974404),(1570,16913186940),(1571,4612194980716322824252),(1573,10773132750418941878293),(1575,1842030525804879918),(1578,68727060471849),(1579,8389533741),(1584,65289410570969868984828037),(1593,2150158272886700121075516044279814),(1596,76171218979794942963597436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2079354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf64281838d1611 0xcc40581d3126a 0x13144ad84f28067 0x170434985790a6a) (w 0x15e422b41d387b2 0x14ec01981d30b82 0x6ce40181b3100e 0x17bc0b386b506d5)) (q (w 0x138c40884890c86 0x14d430d86270c6a 0x200434985790066 0x74e35386890366) (w 0x2a5c15882b50a39 0x15e42db80330a6a 0x1a4c2aa86a703a6 0x13dc2c8840083a7))) (q (q (w 0x123c07a84c90c2e 0x8c413980330a6a 0x16dc61381d3100e 0x201c23486930af2) (w 0x18c5e8438d83a6 0x20441fa83f9091a 0x8c458182ad056e 0xeec2db8c271002)) (q (w 0x16ac01c8b610b6a 0xe342ca85970732 0x1a4c2bc85b50366 0x8c415a86d48073) (w 0x309c2db80390cd6 0x1a4c2bc80330a6a 0x4443fd84ba8073 0x10042b48591065a)))) (q (q (q (w 0x1af407a84f703c6 0x204c29787d50c4e 0x14d4401868d0d12 0x201c0d985790066) (w 0x165a15bc03903a6 0x100408882930062 0x189c07a84f703c6 0x201c2bc80330a6a)) (q (w 0x1aa415b803903a6 0x1074401852f0faa 0x239a018c1d3100e 0x79c2cd85690732) (w 0x10043cd83bb042e 0x204427b86f70a6e 0xadc018862701ea 0x74c40380390c36))) (q (q (w 0x1a4c2bc80330a6a 0x15a2018c1b31002 0x79c200899b0f62 0xcc29a80f509ee) (w 0xe601885bf0d26 0x9fc199852114b5 0x12dc21f844d0c26 0x74e40388030afa)) (q (w 0x1164300809f0ce9 0x1ba424287770a3e 0xccc17c86a50dd6 0x20342ce821504fe) (w 0xb240e985ef0afa 0x12243218bfd05a2 0x1bdc3cd8039100e 0x204440188010c36))))) (q (q (q (q (w 0x6cc2d786350c66 0xc42df85790d26 0xe645d38c42842b 0x2ff41608489042a) (w 0x1bdc3cd8039100e 0xc42df88110b5e 0x85630d81b31002 0x21c2ce85ab0195)) (q (w 0x17bc1608215042e 0x2ff416882c903a6 0xe440384890c86 0x200430d86f70f36) (w 0x16bc31a86331022 0x15e40d980310b7e 0x288c1da894e83a7 0x140419881dd09d6))) (q (q (w 0x85640388030f72 0x8540e981e112fd 0x1bdc3cd8039100e 0x14d430d85af0c6a) (w 0xc42df88110066 0x74e40181b31002 0x1f54289853f0e0d 0x20340f381e1100e)) (q (w 0x2f9a10ac8030ffa 0x5bc17d818d0576 0xc5418e81a904fe 0x302c19985930802) (w 0x1a7436089630226 0xb4440987d50e5e 0x148429183450582 0x203438b837f0706)))) (q (q (q (w 0xcc40182150a6a 0xc42df88110aaa 0x155415881cd0366 0xcc01885bf0a6a) (w 0x61c186896282df 0x1a8c28886870d4a 0x15a43d88825098a 0x201c27b817d0802)) (q (w 0xcc29a821502de 0x16fc40886930af2 0x1b0c403416f8062 0x6cc40087b901ea) (w 0x61c0b784e4830f 0xc42df881103a6 0x61e4a9881082df 0x79c1f18b150ff5))) (q (q (w 0xe607a803909ee 0x3d620081110ff5 0x1c5c321846717ed 0x1b04477851f0bde) (w 0xd5427988130cfa 0x141442783e3068a 0x2034073815f162a 0x1f5434985350ffa)) (q (w 0x57e244880316ba 0x1fe03f814102e1 0x260c58c878709e5 0x57c03f8c3702e2) (w 0x1a4c29a821501ea 0x12244018b5d0faa 0x1b0c3dc40f59022 0x1e6c01c880701ea)))))) (q (q (q (q (q (w 0xcb45ae87d5030e 0xc42df803302de 0x3d640181b31002 0x1e6c01c88f1100d) (w 0x204c0c387d506aa 0x1a34344832d16ba 0x200c01885bf01ea 0x147c21d83828063)) (q (w 0x14e429f81cd11e2 0x3d642387d48073 0xe0a0afc4f71821 0xdfa0b7c1df059e) (w 0x303c3b2418d8812 0x166c01684150832 0xecc26286810cde 0x201c0ef8382805b))) (q (q (w 0x272c1ba879b0dfa 0xa5443041b39022 0x16441f441d38c1e 0x74c40986df0992) (w 0x1a041ea87651706 0xb42e581b30766 0x1a4433e84c50cde 0x74e01985350062)) (q (w 0x2243dc81c30f35 0x104408e8063011a 0x172c0d981d309d6 0xcc29a83b3005a) (w 0xb3c5fc402d898a 0xe0c4e281571092 0x5043dc81c51422 0xf41ed84eb023a)))) (q (q (q (w 0x2034263802d072a 0xcc29a88030ffa 0x3d4409402d87d6 0xcc40e088cb016a) (w 0x1ff4406813f0f72 0x201a01ec11d1006 0x2b7440982f3054a 0x17ac1a2836d0f36)) (q (w 0x3f403182171036 0x54c0ab87d501ce 0x1ee401981c5016a 0xeec08e80311006) (w 0xf43ba83b309d2 0x14d4016805d118e 0xc7205ac6910066 0x1a8c28881a313e6))) (q (q (w 0x85c01d80a1079a 0xecc01985350d1a 0x47451381111182 0x231c01e8775011a) (w 0xcc29a869100ba 0xc7201dc02d016a 0xdfc192834505da 0x300c3468217022a)) (q (w 0x2d401d87d5037e 0x1a4402e803d0eea 0x14d401688c7023a 0x25fc401402d8066) (w 0x14fc41087508077 0x2e343cd80890136 0x204c54b869d1022 0x203429085130a3e))))) (q (q (q (q (w 0x774401803b0ffa 0x13e427a88070f72 0xecc00e8033005a 0x1bec011871a807b) (w 0x20443608b8d0c1e 0x1be454b869d0212 0x148428f8b891026 0xec1f587fd101a)) (q (w 0x13e43dc81dd1006 0x201c019803d0a72 0x201a011c02d09ea 0xcc01684f50a7e) (w 0x8c344853a807b 0xb427a8807007a 0x169461040239006 0xc941918131026e))) (q (q (w 0x63401c8361066a 0x2e24507873306fe 0x144c2ac851f0a46 0x1aa454b88110912) (w 0x15f43fe880d0d4e 0x2004018880b0066 0xcc29f88030046 0x20442ec8a30805b)) (q (w 0xb440380730db6 0x119c2d3857308be 0xcc096839908c6 0x8c40080311016) (w 0xe4503868c8073 0x169c096866309a2 0x8c40080311016 0xb4403848f1026)))) (q (q (q (w 0xcc23184671006 0x14ac28285448047 0x201c24788130046 0x1ff440684d5005a) (w 0x200c48d80331006 0x24cc02388c08047 0x15a42578186805b 0xa8c1e6854704fa)) (q (w 0x13e41f5813f0eea 0xc658a81e31312 0xc4630817d0ee9 0xc641f81e309f2) (w 0x44448e832d00c9 0xcb4089403389f2 0xcc3ba80850316 0x201c01185211026))) (q (q (w 0xe63cf88030062 0x1a045b284a504a5 0x2b8446e8a5f0aa6 0x17141ec84f90fea) (w 0x29645778ab4807b 0xaba023c4f90046 0x11c1dd88cd0c7a 0x20242f888130066)) (q (w 0x1a4401888071016 0xe401185d51022 0xf6c58a82fe80bb 0xe643cd8091082a) (w 0x8c4048a8111d6 0x1ce018880709f2 0xf6c3ba84c707f5 0x204c29a8033008e))))))) (q (q (q (q (q (q (w 0x202403985f100ba 0x2044348880b09f2 0xe601c80230baa 0xe408980650a75) (w 0x200c01888070046 0xe2c48887748073 0xd9a023c6910aa2 0x12943048907081a)) (q (w 0x11c039c3cd00bb 0x1b5c34e80dd0066 0x1a4401c85211026 0x201c27c80231006) (w 0x1ef440840338062 0x3843a2892a8073 0x147c29a88130e46 0x1ff4406855b0a42))) (q (q (w 0x15d44018a7509aa 0x2b32023c0231012 0x1d143c080898c46 0x29d402384430e46) (w 0x202c2ba8a4b0a26 0x1e6c01c863b007a 0x203401981bb03c2 0x8c40488030ffa)) (q (w 0xc440383eb09aa 0x1b5c34e80728063 0x277a019c69101ba 0xe62a8890d030a) (w 0x1b5c019803d898a 0xce34886a11026 0x11e2a686db0acd 0x23627a8073895e)))) (q (q (q (w 0x60a019c033100e 0x204425c85690dfa 0x2862a684f50066 0x1bf400a8aa51025) (w 0x28423b84b106ea 0x2044011880909ea 0x39c18e40a18066 0x3d61a28bb8816b)) (q (w 0x144c2f486ef0ab5 0x22dc5cd8159007e 0x1ff440680fd0b02 0x147c1f580231012) (w 0x1c8a0c2c1dd1006 0x1bd42ad864308ce 0x3024289807d0bd2 0x147c0a98159007e))) (q (q (w 0x13443fb881a80fb 0x1b042f7807d01ce 0x1a7407a868b171a 0x7740c285211026) (w 0x1ff440680a1100e 0xfac40180231012 0xcc40880310f72 0x39c07e81ac8063)) (q (w 0x2c7a019c0231006 0x19842c08205004a 0x2be203ec5850b16 0x15cc4f485b50776) (w 0x11ba03ec58500fa 0x1a2c36040a18912 0x2d9c03c40f586da 0x1b943a886f5025a))))) (q (q (q (q (w 0x191a096c0f104ee 0x27ec2328ac706f2 0x61624483f502c2 0x144c0c280fd0259) (w 0x167c35f41858be6 0x61e36c858d0906 0x12241fa80430309 0x68e0818556830b)) (q (w 0x61c40389f7030a 0x17c4409869d01ea 0x11cc3fe880d0bde 0x202401888011006) (w 0x10c09640f58046 0x144c4fb851f07ea 0x15342fe40438912 0x204c3dc8043100e))) (q (q (w 0x1ff440683ef0b02 0x9407383711016 0x162c2c28661163e 0x2004401847301ea) (w 0x10e01188090062 0x15a423b8ad70a6d 0x9e2096c1e309ee 0x1f3c03e870b0c36)) (q (w 0x194409852b03e2 0x1ee44d7879b03ca 0x1ff4406854d025a 0x202c348863b0bb6) (w 0x94073865d06e2 0x162c2c28661163e 0x2004401847301ea 0x10c01188090062)))) (q (q (q (w 0x1940f0881a80fb 0x23ac409879b06da 0x10c03e88070a42 0x19840fa8b1f01ce) (w 0x200c07a85850b16 0x2024018880108e6 0x249c51040438046 0x1f6021881100cb)) (q (w 0x249c48380390799 0x1b5c06e807d0cde 0x14ec34880431022 0x17b43ff40399006) (w 0x1f63dc81e309ee 0xc4239844b1501 0x204a07ac0231012 0x200c313858d0a56))) (q (q (w 0x4b407a880a825b 0xe440380431022 0x3ec2988ae881eb 0x2eec5988a93025b) (w 0x53c26088a6830b 0x2a4c096826d09a6 0x4b62ba88ad1426 0x134c0aa8021078d)) (q (w 0x81407f88128367 0x4b40d980fb0066 0x20340c2879b03ca 0xe440380430ffa) (w 0x20042ba88ad01ea 0x2a044018a130516 0x8c404803108e6 0x68c1e384d28067)))))) (q (q (q (q (q (w 0x1ff4406803301fa 0x3d423988011006 0xc401188090aea 0xd542608a488067) (w 0x2922096c9fb09a6 0x133c2bf86670a12 0x4b6145812d0602 0xff424a86b10465)) (q (w 0x1c4c3ad8a690042 0x204c28c84290e46 0x1ee409681130b62 0x284c45681f50066) (w 0x1ff440685751502 0x202423988011006 0x201c02188110046 0xce07a80310072))) (q (q (w 0x840c2c3d315f1 0x1c4c3a28a690002 0x2db426084290e46 0x117457c41b38cc2) (w 0x10419341c387fa 0x81438586e1007e 0xa2c0d981c30042 0x19842618b6d0b0a)) (q (w 0x200c3fe880d0cca 0x2024239880109aa 0xc401980f50046 0x414068857e83a7) (w 0x29a438889e90e0a 0x11cc0c787fd0b0a 0x7d42d88813004a 0x2c7c0738039100e)))) (q (q (q (w 0x200440180231012 0x34602188110062 0x27a438280cf0209 0x19740a682050e22) (w 0x63c3fe80d10cc6 0x7d42d88813004a 0x2c7c0738039100e 0x200c011880903a6)) (q (w 0x10c40880311002 0x81432e814c819f 0x70c214871314d2 0x16c44098519019e) (w 0x1ff440681f5004a 0x201c021881108e6 0x2c7c07380f50072 0x200c011880903a6))) (q (q (w 0x412067c0311002 0xf4c00380491776 0x26d40b187010e8e 0x1b741b686be800f) (w 0x2e405d83848093 0x1c00083d28177 0xacc24a80bb15f2 0x26d439187470eb6)) (q (w 0x26dc5ec40018a32 0x189c45d86d10b7a 0x1a4c1dd854d0db6 0x11f44c3879a800f) (w 0x7fc000800707ea 0x15cc2f780491026 0x2c7c06785890b16 0x200c3fe880d03a6))))) (q (q (q (q (w 0x11cc40084d5031e 0x10c40880231012 0x202c07a8039100e 0x15aa003c0310066) (w 0x78c27b854d0db6 0xd542eb87b90067 0x8c40484731006 0xe440380431022)) (q (w 0x1f2024c0070062 0x12440986dd06e6 0x20242398803000e 0x201c02188110046) (w 0x200c48d80310072 0x20142a68b34800f 0x1a2c27140318dc6 0x10e2a686910073))) (q (q (w 0xc44021852f1025 0x1b8c40280070faa 0x200c011880908e6 0x1c01d40318062) (w 0x1b6c01888070077 0xc429188068063 0xc600387d51006 0x153436c80150a1d)) (q (w 0x14bc409804389ea 0x201400387d51006 0xec40380310dc6 0x12600384c88063) (w 0xc8203ec54d13f1 0xc4402480bb8d16 0x1c3ea803108e6 0x201c40180231012)))) (q (q (q (w 0x1e37188050076 0x1592011c4ab02bd 0x2a440f940318d26 0xe7c2c082030ff2) (w 0x217c61888908077 0x33e34588e48093 0x34600284970e49 0xdb41a288ab05ed)) (q (w 0x4844b840f5819e 0x2544456803a820b 0xbbc2ba8a6d073e 0x219a0a6c8670077) (w 0x24920afc87d02c2 0xdfc1be81c9088a 0x3c43bf86e50dea 0x57c181886716aa))) (q (q (w 0x2a0450988ad0406 0x15d4536814d1726 0xbbc11b86a9000a 0x2be20a6cb8b01ea) (w 0x2be20afc0410096 0xe0c1e981c900f2 0x1da415086f50836 0x2d5438c86e50e96)) (q (w 0x68c078893302be 0x1aa42aa800516ba 0x1daa0b0c23710ce 0x19842c285ef0db2) (w 0x5841838867163e 0x2e2c07a82ef1726 0x1b641b9414d829a 0x2e2c0a68867073e)))))))) (q (q (q (q (q (q (q (w 0x3d4177883b01ea 0x2df41a288e4829b 0x586345814d000e 0x58e08981e30359) (w 0x79c5a6853504b5 0x58c17b89cd0f4a 0x534003816103b6 0x3420b0c8c3001a)) (q (w 0x109c1a38a831246 0x68c40b801f01e2 0x2fcc579820113e2 0xe7c43e800705de) (w 0x293c11f81c2803f 0x2db42c28b3b05aa 0x66458f86610982 0xe7c00f81630fc2))) (q (q (w 0x1aa4002816110ce 0x7e0a680071716 0x7c00380cd0f89 0x39c28540cd829a) (w 0x1dc0db815702aa 0x33400688e1025e 0x7e0a68007003e 0x1d82066c3471551)) (q (w 0x14f2097c00505de 0x13d425c414d86aa 0x1f1c3e0854d02af 0x1c9c47a8a0508f6) (w 0x190c16c82c90f2e 0x1f3400282e70c8a 0x58e1a2881482c3 0x32c02680a70161)))) (q (q (q (w 0x12d436d809d12f2 0x72416087c70f2e 0xdfc1be81bb039a 0xf12058c9ef0f6e) (w 0xbda0d6c9a309e2 0x4ac37041b786da 0x1c2c19281d38242 0x1a7a0f8c87f03b7)) (q (w 0xbbc0f841f387b2 0x80e34e8b4283e3 0x174424e86dd1079 0x186c3a58acc842b) (w 0x251c2a18727180a 0x2dbc1608287058e 0xccc1f5845b10fa 0x18c424e891304fe))) (q (q (w 0x9ec3e286dd0ba2 0x8542f785850732 0x104a10bc48110f2 0x1e9c19b809308e2) (w 0x1b742c28399042e 0x17442408879093a 0x301210ac2150bde 0x21e410a85750c96)) (q (w 0x304c3f042158902 0x7c42b42178e6e 0x85c34542338902 0x5453186090406) (w 0x1a10bc23309f6 0x2e943d389a7042a 0x13ec36e82170a9e 0x99c00342158466))))) (q (q (q (q (w 0x8ce29787e2842f 0x96e229844f0821 0x99e33686830631 0x2214108c211000d) (w 0x19bc342831884db 0x43417d831a84f3 0x215429187dc84f7 0x43608688c884fb)) (q (w 0x13ba143c8fb09dd 0x5040bb805304f2 0x20e041800680a7 0x2512131c263000d) (w 0xe6a13cc4f90f3e 0xa563a083910726 0xc72152c4cf0afd 0xf642864117822e))) (q (q (w 0x263a157c68f14be 0x4ac5fc42b3905e 0x4ae0a981590242 0xade0d78985021d) (w 0xaee0e681c50f8d 0x1e92163c1cd1271 0x1efa179c7a7001a 0x7743d442ff839a)) (q (w 0x77c3e343018f2e 0xdb406741d983b2 0xc3636e8906819f 0x1443a886f0381) (w 0x15442a984ec8623 0x313c51e88f48643 0xbc2193c1cd06a2 0x147c5c488f50e26)))) (q (q (q (w 0x173454a43358a26 0x25427c8294866f 0xdce2e28b74852b 0x289454780d30e39) (w 0x1e2c0fc8c1b1412 0x13541c3876d052e 0x15d4003822307d6 0xe4c1b9838f0ef2)) (q (w 0x10e42198741072e 0x1a2446c40d3885a 0x101414a80d286e7 0xdcc219842d0872) (w 0x1d041cb83910f1a 0xa562e8800681a7 0xe5434f81e90f7d 0x34c3ca80fd0726))) (q (q (w 0x10b421c840512ce 0x5fa069c78b0866 0x1a24301859d0432 0xe441cb8741066e) (w 0xc0c26941e98f1a 0x1df42c58bd506fe 0x147c563874f1492 0xbbc100839f0a26)) (q (w 0x7a43bc82ff0433 0x1e2c1c3876d052e 0x6a069c55501a6 0x54c0dd81d1074e) (w 0x13dc3ca811b01fa 0x163454c811d0c5e 0xe4c348854d17b2 0x10b421c8405072a)))))) (q (q (q (q (q (w 0x1efc3a0878b0866 0x206200dc78d01a6 0x1e343a088f1068a 0xdd2069c7bf0036) (w 0x1534076411b895e 0x7660ec830081db 0xce20f4c5e51095 0x1a440cf429783c2)) (q (w 0x29e36d80a6833f 0x101a17fc6910d99 0x1a2c4a443018aa6 0xa6e27c829a8607) (w 0x96219bc69111bd 0x1a441ff42598bc2 0xdce0f2846a8673 0xe8a0cdc6690335))) (q (q (w 0x177c438437586aa 0x9ae13582f0870b 0x1e72178c6d70d89 0x15d41ae40fb81f6) (w 0xb86170800686bb 0x1a171c2e3000d 0x1734003420b8416 0xe362e18006870f)) (q (w 0x1a1c7c5cf000d 0x172400343918b8e 0xb9617280068737 0x1a16fc2df000d) (w 0x93400342dd85ba 0x23e0478006849b 0x1a049c093000d 0x22c0034095812a)))) (q (q (q (w 0x20604080068117 0x1a107c20f000d 0x8b4003422b8456 0x8be1178006845b) (w 0x1a106c20d000d 0x94400342138426 0x95e12b800684a3 0x1a125c24b000d)) (q (w 0x97c003432b8656 0x97612e800684bf 0x1a132c265000d 0x8dc118400784c2) (w 0x86e11b821a8463 0x176a130c2370661 0x8dc1964331846e 0xb5e31d82d6846f))) (q (q (w 0x10cc21c80bb0809 0x34c3c6801b085a 0xdfc14289c48037 0x7d405a40d38706) (w 0x1a34108859a816b 0x6e553801a865b 0x3b45ec878509d1 0x1efc1d1c4d50d22)) (q (w 0x10b41ca83930036 0xe541c983a2874f 0x22b409643a3885a 0x341d38790825b) (w 0xf1615a8230876b 0x16d21e3c3b50f15 0xe5c3a086270726 0xdc43588ae28727))))) (q (q (q (q (w 0x1d041c88392872f 0x7944eb43938d1e 0x5540108308879b 0x7640ac40f981f2) (w 0x16f4118839083b3 0x29dc313867b0b6a 0xb8c16f827e8463 0x5cc11b80948613)) (q (w 0xecc052417582ea 0xa5420b40a58426 0x1340634237812a 0xd44620404d8196) (w 0x7844a987a88197 0xf5661b81748767 0x2ffa072c18101c9 0xf6e05487651702))) (q (q (w 0xfa61ee822f0b75 0x106402b84550189 0x10ac14a82e504ca 0xf6c0bc81eb094e) (w 0x1a1414340c5812a 0xc5418b811502b6 0xb941634287821a 0xfd65ac87e287df)) (q (w 0xc54084c1bb0211 0x454107832b02f6 0x39c07783f487f3 0xfd609889e281df) (w 0xfee08a820f0629 0x8d610b823504c5 0x23b2171c2e3042d 0xf1a013c029004e)))) (q (q (q (w 0x20c045825704f6 0x95e16383828053 0x2aa21ffca7d14c1 0x221a203c34b06b2) (w 0x102610e822303de 0x2ffc30482f10d7d 0x1a3c53b86270aa2 0x2db2178c0310d3a)) (q (w 0x1ae205acb1f016a 0x1056345869d0c12 0x286419d819d0af5 0x29dc21b89df0f1e) (w 0x1a2c20a8bff0aa2 0xd2434880dd0d3a 0x2eb4443419d911e 0xd242a88a77082f))) (q (q (w 0x27c444244198d3a 0x2ffc48389fd068a 0x37434e819d0832 0xbc20cec88f0692) (w 0x1a4401e42f18722 0x17fc1b88858807b 0x103413b877b094a 0x21a41a28367109e)) (q (w 0x2ffc21f8609120e 0xbbc5368201007a 0x1a7431d88390fc6 0x221c2ba869101ba) (w 0x223c1a4819d05e2 0xbc45ae886885e3 0xbc644788c5110a 0xdda1b3c17f0af5))))))) (q (q (q (q (q (q (w 0x2c2220cc62f0686 0x30ba201c0a90806 0x19bc27141c7838e 0x284c4568b1a8837) (w 0xc7a20ec57506e2 0x189c1f4442781d2 0x82c10b43e9852a 0x146115805104fe)) (q (w 0x4d61c8822d0269 0x2552215c68909c5 0x28541c4442d8446 0x198452087c909a6) (w 0x13cc1dd85a7119a 0xbbc460802d023a 0x1d41698c348713 0x15cc57d865280eb))) (q (q (w 0xe44315813505be 0x277c2278ad88867 0x10042f685670026 0x1a44018848309ee) (w 0x27b463c40318a9a 0x10e627b8337008e 0x2f6a038c66900e1 0x27ac3f7813903c6)) (q (w 0x21d4429810109ee 0x24f45ab4101988a 0x225a09cc62714fe 0x227c43a87d30076) (w 0x10fe5f488948877 0x4c00c8017078d 0x1f242f783708027 0x1b3c3518012802f)))) (q (q (q (w 0x22ec5ec401989b2 0xeec30d811d0887 0x88c220842d0652 0x14412f44458a9a) (w 0x16f402d8bd880a3 0x189c45d868f0462 0x8c62a68a770cf6 0x4c254860d0cad)) (q (w 0x1eda118c23107be 0x1e840dc425f8a5e 0x112e3a78a6a8373 0x734278851f0a26) (w 0x274170829c889b 0x8342cb444f841a 0xf1a106c6890c22 0x115e04184558116))) (q (q (w 0x217443683130f95 0xc4c43344599082 0x215222ec83510ae 0x4a6006812909be) (w 0x4a6094887d08b9 0xc7a22fcc2510bd 0x119e42888650626 0x10a2234c7db0851)) (q (w 0x23c428984f1189e 0x147c1778005159e 0x11ac226889c88d7 0xd1c193444d800a) (w 0x2b3c28f851308d7 0x113442e886306fe 0x73422f82ef000a 0x14cc2d28446889b))))) (q (q (q (q (w 0x313c5a285390c86 0x23c42788afd06a6 0x2b3c0028933039a 0x21b4439848905de) (w 0x1aa422f844d10aa 0x11ce1aa88f088df 0x1136237844d10ea 0x8426080a107f9)) (q (w 0x40c01388ed09a6 0x19041fe4103800a 0xdc41cf81c30d32 0x1e413581b106fa) (w 0x1c2c3908a6b0f26 0x1b8437386ed0de6 0x89c46080cb0262 0x2b3c002893312a6))) (q (q (w 0x9ae1778b5b0206 0xd540a681311819 0x9ac11388c10196 0x221c42c888d1266) (w 0x14226888910d2 0x174a1fec2ef0296 0x11be12e82650422 0x87453d852306c1)) (q (w 0x1cc41d3808308de 0xd143a783fb021a 0x144c278818d0582 0x7345bc88f10a3e) (w 0x1a2c22f832b000a 0x20e290814b063e 0x27dc3a7802105d1 0x2db42f98b070a26)))) (q (q (q (w 0x21e42ba8371073e 0x20c43d88810292 0x3422f832b000a 0x198c53a88f48107) (w 0x11bc10e832314f6 0x1c5c16082d106fe 0x7345bc851f0a26 0x1e8c047845f000a)) (q (w 0x218c42e832b12a6 0x149439740838106 0x87453d88f50a4e 0x14143d2808f08de) (w 0xb0416882c905b2 0x2de447884f115fa 0x117c1958005039a 0xff4041885510e6))) (q (q (w 0xba629080448107 0x199405a826d062d 0x87419182ed0cc6 0xe0c1a282c108de) (w 0x1efa05ac85906fe 0xdb4423807f07f6 0x6ec0df87e30226 0x21dc195868b016a)) (q (w 0x254c3d4808f157a 0x4744f9407f911a 0xecc08981710636 0x22143f1868d0422) (w 0x1fc022800313de 0xcac4a987a9011e 0x20c4348859111a 0xd44091407f87fa)))))) (q (q (q (q (q (w 0x7741ab8739116e 0x21743e08acf1166 0x1f0a041c2ef000a 0x40c19f40b581b2) (w 0x22cc5bd83570076 0x1f1c4138b5b159e 0x21a44438859111a 0x1fc177844d1112)) (q (w 0x13ac2f38ad684db 0x2fec113811d0262 0x1164168872f14f6 0x1c5c5bc88f109e2) (w 0x148c57e85050a6a 0x117c13685010912 0x4a443d426d80fe 0x3403f826d0f8a))) (q (q (w 0x1f42094c07f0576 0x117c00281290626 0x34a094c52100fe 0x774069c005024e) (w 0x1fc22f81290f82 0x49c16889c48253 0x9b60ee800516f2 0x117c09487c310e6)) (q (w 0x2224069412980fe 0x4a4168c2bb0f8e 0xd941b3407f80fe 0x131421b89df0d0e) (w 0x1b5c20a80130aa2 0x1a4434e80dd0d16 0xcfe289841c8253 0xa841a384f111e9)))) (q (q (q (w 0x24cc1bf818d0706 0x2d9c2828a970092 0x4a1b0c51f000a 0x23c0f08367895a) (w 0x1f943d5803d05ca 0x1431d80490432 0xd8406e86d70d52 0x4a1b0cb5d152e)) (q (w 0xd843ee803d077a 0xd865ae86d701ba 0xd8442b821910f1 0x1aa400680050c76) (w 0xcfa1b0ca970092 0x21e428f833f873e 0xd84094887b10ae 0x1431d86a9152e))) (q (q (w 0x81c5e04361801a 0x2b1c53a83a109a2 0x23c1b343a1866a 0x1c3c1d0436785ca) (w 0x23c41a883470e42 0x219444f8219159e 0x18ec1778521114a 0x1fc1b082e9000a)) (q (w 0xd8601e836685d3 0xba21b3c1e91149 0x11743e242e9839a 0x1f245a988b28743) (w 0x18ec54b80490432 0x73400286d70d52 0x20e42f8082874f 0x37417f83a70025))))) (q (q (q (q (w 0x2a5c43c43a78106 0xe9c3e2887b0076 0x34280807f0106 0x1054009403b85d2) (w 0x1b5c06e82ff0107 0x147c19f8b8a85ff 0x21ec42b8835152e 0x18ec354803b05fe)) (q (w 0xba4006850100fe 0x148418987d28077 0xcfe2908865000a 0x1ce45678ba90245) (w 0x227c4298357116e 0xbbc00285210fa6 0x77429087d28247 0xd9c19f41238246))) (q (q (w 0x119a174c03b05d2 0xec1748521114a 0xba628385dc8077 0x1d3c299819916d5) (w 0xe7453682ef05d2 0x2a5c435857514ea 0x2b3c354883110de 0xd843ef42e985de)) (q (w 0x6ec0ef81d70f4a 0x1b5c09480dd05d2 0xec436885500fe 0x14422a821683bf) (w 0x44c20f836305be 0xcac346827b070e 0xec41bf40518422 0x29d428a82e98852)))) (q (q (q (w 0x144435857514de 0x20c443785250a52 0x77c43a8473039a 0x77e01d886d00fe) (w 0x77c19fc40b10cd 0x21bc06941df8076 0x77c1b0c7c303ba 0x1b5c178403b8076)) (q (w 0x89c09741df911e 0xd542be812f9266 0xdc21d3c9e101e2 0xe7c2958575025a) (w 0x77c22883a7110a 0x8ca096c8390c76 0x22b4174423380a2 0x14ac28c857514de))) (q (q (w 0x20e41198885073e 0x27bc3f142339112 0x72416d405180a2 0x107c396829f06fa) (w 0x17ec0fa86b10852 0xdc45b687e3115a 0xe7c29585190aea 0x8cc02888850a5e)) (q (w 0x4b41958129008a 0x21dc44488390c76 0xcf2096c887001a 0x77c1cb8885070e) (w 0x20e444481c08467 0x8cc17f888f0f8e 0x21dc09685010f8e 0x21a44438859001a))))))))) (q (q (q (q (q (q (q (q (w 0x1dba01dc07f0076 0x3b203fc19b0c6e 0x1a7436c8a2d13fa 0x8ce348800d025b) (w 0x8cc45488a504d5 0x1fc2c642338296 0x1b6434e84db0906 0x22a203fc4f70a9a)) (q (w 0x8cc024807f04d6 0x21f413542338296 0xec00682331102 0x2a245df42338296) (w 0x8cc44f8af50fce 0x2eac27642338076 0xb6e61b817284d7 0x27840738b2b0376))) (q (q (w 0xba60be84f708ae 0x278417fc0f1025d 0x2204602853d072f 0xec006835505d2) (w 0x116c08342338466 0x16444b984ed044e 0x2f840b983a3023a 0x1c2442780e701e2)) (q (w 0x41e22b84f70296 0x136c2c6846d0ad9 0x21fa1d3c54d0db2 0x40c1ab88b305d6) (w 0x4b445488a50fa6 0xbae5ae800d0afa 0x163430d841b0711 0x1534175843b0db2)))) (q (q (q (w 0xbae1778acf0d22 0xbac44f8af50fcd 0xbae119803b16ba 0xbda1b9c6d906e5) (w 0x30641798373182a 0xbac27f87c5188a 0xbae119803b001a 0x11ec16486210c8d)) (q (w 0x81c385871f0dd6 0xd5c1ba830b0516 0x1f2c623852b01fa 0xd5428c8005113a) (w 0x20a461f812e8713 0xe241aa89e101e2 0xbac0f483550e12 0x235419c412f8466))) (q (q (w 0x136c2c684710aaa 0x7a6006885710ca 0x1f743d181e5074d 0x7a43e08c150862) (w 0x3442b886510c6 0x78c295810683d3 0x153442f817d066e 0x14bc3ee800d10ae)) (q (w 0x169a083c35510ba 0x198c0b682e70796 0xc2c295828b0eae 0xd5c2eb8375060e) (w 0x1c2408387c101fa 0x1464431814d105a 0x4bc0f4885d06aa 0x1fc02241078076))))) (q (q (q (q (w 0x4be05d87d280ff 0x1aec0638adb00b1 0xdac0dd864f0582 0xaf4236837f06fa) (w 0x1634345880f0c72 0x1b6434e84db0906 0x2e544b5810480b3 0x416468812e818f)) (q (w 0x1a2c35d842b002d 0x15343e986d90d3a 0x71450d40178d22 0x34e0e280d2825f) (w 0x1fc0828345002e 0x30f41f8854a802f 0x1fc00b87cd0e9a 0xe636c8038802f))) (q (q (w 0x15343488017113e 0x4161958148802f 0x3dc0558717018d 0x7c08287c503a2) (w 0x1b6434e880f05ee 0x220443e8835188a 0x41c01d800d002e 0x5ec04583a2802f)) (q (w 0x13dc08981e317c2 0x8c13540ab8656 0x13dc4a986ff0f32 0x15340be80ab066e) (w 0x27bc3f6402393de 0x5f40558023018f 0xec2a68017020e 0x15840d0804c8047)))) (q (q (q (w 0x3de0cf84c50012 0x32404f80af09d9 0x127c276409f809a 0x6e204fc09f0956) (w 0x20404f843501ee 0xdf43cb81bb0582 0x1f44348895306fe 0x2b413f40af821e)) (q (w 0x158402680c9013a 0x27c21a819f0372 0x30ca026c6910102 0x1a8c26283e7177a) (w 0x2063488435085e 0x36c071855d0ad9 0xa8c59b84ab0746 0xc9204fc01307ce))) (q (q (w 0x1d5434b82f50362 0x134040809f08b6 0x1e5c0dd82c1044a 0x254c62b837f06fa) (w 0x1f3400286910a9a 0x2bc1b187cb0fa2 0x30fc3e4868d0422 0x13612f87d10f96)) (q (w 0x1edc358851902c1 0x1341ac835b0696 0x1363e887cb0a56 0x1d3444c83f10b4d) (w 0x7042a585e10bc6 0x11d40ac4081800a 0x25ac39287210a62 0x152204fc0050e2e)))))) (q (q (q (q (q (w 0xde400286b10a32 0xd641a58a15013e 0x8c040804c813f 0x8e00b81070076) (w 0x21e408288d10f89 0x27c0068881187e 0x30fc43c81050f8a 0x8c4408c0510fa)) (q (w 0x5e083800d002e 0x1f72011c3f309a5 0x15340be80ab1156 0x23443e0404d90ae) (w 0xec0068107009a 0x2ac4ee404d802e 0x27e2a6817d00fe 0x27c056c0d30f81))) (q (q (w 0x5c42f8857009a 0x5e01d800d020e 0x39c61b89a102e5 0x5f427b8457109e) (w 0x27e46887c2809b 0x279c3d240af809a 0x1f7c1d381bb03ca 0x2bc1aa835310ea)) (q (w 0x22ac3ef40af90e6 0x2bc2a6817d0156 0x5c04f803b002e 0x1fc0558ade813f) (w 0x239203fc54d02fa 0x204064c8750fe6 0x27c1a2807f0f86 0x5c42a803b015e)))) (q (q (q (w 0x21b45eb885480ff 0x5e00b807f10ce 0xcdc0cd84e30201 0x1a442a686db09ee) (w 0xf4304801280ff 0x1f4c3db89ff030e 0x2d74459884f00fe 0x1a4401d80170db6)) (q (w 0x23845718b8a80ff 0x215c6228481042a 0xec006801700fe 0x1b6c30586be80ff) (w 0x9fc1a086068103 0xc34040862f0026 0x206241858d01ba 0x20421c88cb0fa5))) (q (q (w 0xec00b807f068a 0x206240801e80ff 0x5c03f8857188a 0x1e6203fc03b001a) (w 0x14bc58680331856 0x9dc615872a813f 0x2be1be802d0506 0x24a404f87cb159e)) (q (w 0x141778b7b109e 0xec1aa80170c76 0xd54057409f80fe 0x213c56780af88a2) (w 0x20d41aa863b05de 0x1fc04f8c05001a 0x34c18f407f802e 0x2ec071c8a5013f))))) (q (q (q (q (w 0x11a05dc07f0076 0xcdc4f580130952 0x153400b86db09ee 0x28c14e40478076) (w 0x82c35180130c1a 0x1b6c26c89db0d9e 0x22051c6910a9a 0x1b6c26286cb0832)) (q (w 0x22c207bc6910a9a 0x84432d8013093a 0x195a080c6db070e 0x4c25a86190c5a) (w 0x3dc5ed87970202 0xdf40dd81c90582 0x153436d89db06fe 0x9cc05841078d22))) (q (q (w 0xe0a058c6a9020e 0x41e16082e50266 0x4ce3e486b106e1 0x41c05180f70201) (w 0xd141ad87b70266 0xec00b87cb0162 0x28e02380bb00fe 0x19c39440b191a2)) (q (w 0x287c596826f00da 0x285400281c10a96 0x29c00940678c76 0xd641a5806680db) (w 0x2ec00b80a30162 0x19c42f80ac80cf 0x22640694047808e 0x103401084e680cf)))) (q (q (q (w 0x107c33c848b14d2 0x26d40fa81130e1e 0x284c45685ef05ee 0xe7c2ba83710a5e) (w 0x41410a8879188a 0x20d443e86db0656 0x34c3e240a3801a 0x215c43e80a30163)) (q (w 0x3403f8047180a 0x138a023c0170076 0x1fe348854d0db6 0x2b7c3ef81d506fd) (w 0x1e9403f88750066 0x1b6c27b8b0d0336 0x34c3e140338a9a 0x21bc01d80170066))) (q (q (w 0x2f5c4334017808e 0x11c42a886d002e 0xce290888c802f 0x247406b818b0035) (w 0x174009401b89f2 0x1a7436b80dd007a 0x13b412d81668077 0x13ac27785530cde)) (q (w 0x69405488fb007b 0x1a440ad810b0222 0x30dc0bb404789f2 0x6c27c8047808e) (w 0x1744a987b480bb 0x22a202ec01b03c2 0x13e4290805d008e 0x23dc44d401b8036))))))) (q (q (q (q (q (q (w 0x3184193810b11f6 0xdfc08e834702ea 0x734289851f1182 0xf2023c00509f2) (w 0x213c05488fb068a 0x39c0ae810b0222 0x11a01ec4f90d22 0x5c34882ef159e)) (q (w 0xf408e81ce808f 0x11c29088a91182 0x11e00b80950036 0x144c1bf87af08d5) (w 0x2b3c02ec51f12a6 0x28e0dd800505de 0x68c269824f0669 0x1c843768277004e))) (q (q (w 0xdfc09883470f26 0x1ecc0b788c1005a 0x1456780a31142 0x11c0f081bb05de) (w 0x11e61b81ce804f 0x6ec0f0871700b9 0x148444f803d008e 0x25400d8027113a)) (q (w 0xdfa00dc005002e 0x734289851f08d6 0x1fb43f38acf0fd2 0x6c177800516ba) (w 0x62c01e888e8037 0xf5407380ef13c2 0x22345ae87e30766 0x5c27c80950036)))) (q (q (q (w 0x1a4401d401b85de 0x7d45cf8174804f 0x230410e8007023a 0x2545bc89330582) (w 0x7d411d403b89f2 0xdfc10e8007068e 0x24cc16082cf005a 0x6ec0f087b516f2)) (q (w 0x148444f8acf0076 0xd9c1778005012a 0x1bb201dc295004e 0x112409887930346) (w 0x2a5c460802d06fe 0x2b3c29087ef039a 0x145ae87e70fd2 0x6c00b803b05de))) (q (q (w 0x2b3c05789e08077 0x18ec01d888703be 0x6e17780050036 0x112c01dc47f1475) (w 0x17628980050a3e 0x1bb45fc8a4b0e49 0x5645d4812501f6 0x20a41ab88b71422)) (q (w 0x28e002805d0fa2 0x280c5fc8a4b0e41 0x3ec057ca11024a 0x3f45d48357000a) (w 0x71407e815902a6 0x28e0e680a28177 0x234c2ba8a751711 0x28a06bc00505de))))) (q (q (q (q (w 0x1c5c44e40a38f9a 0x35e5d4872101ae 0x35c2ef88eb1141 0x484501870b06de) (w 0x54c09581d3007e 0x3f439c835702b2 0xfe00280a303ba 0x1f343db80270245)) (q (w 0x35e1f5803f16ba 0x7d4031882f042d 0x77407e895102b2 0xfac01f829501ae) (w 0x87412e403f865e 0xfe01f801681af 0x3ee00281cb02a5 0x6c01f80d90f8d))) (q (q (w 0x1ed408e82288037 0x20cc45489531182 0x10c2a6884f13c2 0x1fbc0f18046807f) (w 0x6ec02341078086 0xfc07381071656 0x1b6c59a403f96ba 0x6c2a6803f008f)) (q (w 0x108c103403f802e 0x14ac1458583075a 0xdd4384830b13f6 0xe5a083c0fd06aa) (w 0x1f443e9814d06aa 0x36606c80430f96 0x362085c1bb1655 0x6c01f854d008e)))) (q (q (q (w 0x26840e7401b802e 0xfe61b884f01ce 0x13e40bc803d02e9 0x3664a987a4807b) (w 0xf6439803d03c2 0xf4091c35510e9 0x30dc60987df007e 0x3ac07d403d812a)) (q (w 0xd441a38ad30e42 0xbbc38b87391772 0x21cc01e87c303ba 0x21b4418886f002e) (w 0x1f7a01ec01b10d2 0xd541a98875004e 0x2cac43a403f807e 0x77460187df004e))) (q (q (w 0x21a401e803f0f86 0x132013c01b002e 0x9c05a80430246 0x13d4039801b002e) (w 0x17200dc017004e 0xf643e8027839a 0xfe00688771102 0x313c3a487890111)) (q (w 0x15d45378a750f26 0x31140bf8879039a 0xfac478834506aa 0x21ec00b803f0c76) (w 0x6c006887710fa 0x1760f182f6809b 0x1f12039c2ff109d 0x2a8462240898176)))))) (q (q (q (q (q (w 0x21e4039834506aa 0xdcc1794073801a 0x13ec5ae895305ee 0x2ee0068881002e) (w 0x222075c4c316e5 0x1cc0a68c450176 0x21f4602801707d6 0x172039c00d1102)) (q (w 0x85462288e90a5e 0x1b6c044800d09f6 0x21f400b83eb00e6 0x13600d804d001a) (w 0x219a02ec611089d 0x13400d80739186 0x98c156836a8037 0xe3c1088217050e))) (q (q (w 0xcac27c80950d16 0xfec02983b4809b 0xcac089836d108e 0x2ee2a884ec8113) (w 0xad415c83211485 0x1c543805d04fe 0x24c34e838f0422 0x3ee21b878e80bb)) (q (w 0x48e52784cd1501 0x4fc11a820f0769 0xb8a092c32b0282 0x18fc53941338416) (w 0x1d1c0fa8575159a 0x2f943a882870fca 0xdfc289803b068a 0x1400683eb16f2)))) (q (q (q (w 0x6ec28f868b09f2 0x13e4044863b0536 0x18ec195829b009a 0xb040fa80d682b7) (w 0x282c4488a73139e 0x1340ad85df0bc2 0x254195863b0536 0x129c4d98a1281af)) (q (w 0x4341ed81f511f6 0xfe41a28bcb050e 0x25434888ab03d6 0x1f8c195829b09f2) (w 0x13e404480d7110a 0xcac14d804d0d16 0x2f9206bc6910c76 0x1f9c28f85130076))) (q (q (w 0x6ec06b88871132 0x114195829b0112 0x1a4400d801709f2 0x4aa06bc63b000a) (w 0x4ae00281590042 0xea42d3863f0b09 0x1f241b783cf0aea 0x2fec02e8131026e)) (q (w 0x23d43db87470666 0xd145f284290ea2 0xb0414282c90a3e 0xdfc289803b0f2e) (w 0xfac0698b79039a 0x2e3431d8005001a 0x35c00b868b0d3a 0x1dc4097405d8036))))) (q (q (q (q (w 0x16a456682270e96 0x10942f085e30f9a 0x27a097c005001a 0x5c1f5812f00ba) (w 0x1f1a02ec0d70036 0x174168409f81a6 0x19c3e5405d81ae 0xa6a02ec0d700ba)) (q (w 0x27c31d832b0766 0x1484444852f0fc6 0x17600d801700ba 0x136195804d0535) (w 0x13406bc0d30fa1 0x1a4409488a1112a 0x224138404d81c6 0x226094869109f2))) (q (q (w 0x2dc51f84c10245 0x22406b4123851a 0x48a044c1291142 0x29d453780050a46) (w 0x2ee4091c57503ba 0x22444f88a5063e 0x312026c521009a 0xcac09281770226)) (q (w 0x27c14a809509f2 0x1740268889111a 0x2f12026c01b002e 0x44c52e405d874a) (w 0x2f9423487e117f6 0x21f45bc837f0a26 0xcac53a800d106a 0x41443c857500ba)))) (q (q (q (w 0x1a743458b8d0f4e 0x21dc0e6800d10ee 0x14846224089801a 0x3443b80950112) (w 0x21ec00d80170162 0x226026800d10fa 0x7d410e8a7b1319 0xb041bf821704ca)) (q (w 0x3441a8b790a26 0xcac43b8a6f14ea 0x3408288790aea 0x2540e6800d10f6) (w 0x220414a88770036 0x5c006804d0112 0x21e4091837e818b 0x220443e8c45152e))) (q (q (w 0x1f1429081dd001a 0x21ec43b8089018a 0x136006801b009a 0x1bfa044c043002d) (w 0xa6c062c95313de 0x1e5a091c63b0656 0x14bc3db815712a6 0x5c18f854d0246)) (q (w 0x6c026863b0112 0x146423083d08247 0x4be45280d2824b 0x34c50582d90f5d) (w 0x1fa4069413782ae 0x48c097852f026e 0x18ec04480170a9a 0x4a40444123809a)))))))) (q (q (q (q (q (w 0x2ac06340898036 0x2342a687d102fa 0x5c00d8089063e 0x22840e088a88157) (w 0x2240558047109a 0x13400b854d0246 0x2ae0f1894a808f 0x2ac07a88f91889)) (q (w 0x48e27d80950656 0x203a097c87d01a5 0x3409741378d3a 0x13402381230f8a) (w 0x11e00d8017001a 0x107c131822b0469 0x2382026c0950656 0x9b43e1412f8382))) (q (q (w 0xe3c108804d02b7 0x21cc437801b002e 0xf1a0aec04710d2 0x44c1fd810d00a6) (w 0xdb434584f90656 0x21bc00d801702b6 0x14e02388730d22 0x56e19581e10535)) (q (w 0x56c0b0c1c10f85 0x21d42f888eb0f4a 0x5c0ae886b00a6 0x21cc418886f0036) (w 0x262a029c04710d2 0x187453a86430ae6 0x145c5f2415b88fe 0x844293815b02bb)))) (q (q (q (w 0x21cc418886f071e 0x10420adc68b03ae 0x92c1cc8061017e 0x7d40a08ab5121e) (w 0x43414383c711f6 0x7ac45583f9068a 0x25427c832b0536 0x14c3ef815b0d16)) (q (w 0x6c00b869110d2 0xd32030c04710da 0xd7407981590256 0x1cfc03087c3171a) (w 0x56c4358a6f172a 0x5c1f5869d0d16 0x21cc418886f0036 0x14c3ef81d710da))) (q (q (w 0x21d2030c04710d2 0x14c03080bf8a52 0x362029c04710d2 0x1862a6887302ae) (w 0x1843ef8adf1155 0x5c029808910ea 0x4fc1e34053808e 0x1340bb820f0282)) (q (w 0x25427c832b0226 0x6c029829506c2 0x21d42948047002e 0x11c00d80530252) (w 0x14c046804710d2 0x102c434404d802e 0x134023805390ce 0x25419580aa80c3))))) (q (q (q (q (w 0x21bc069408989f6 0x18404480ab8f86 0x366023801b002e 0x75c1e4852702b9) (w 0x219c418886f10d2 0x1f7c4368873009a 0x322026c04701b2 0x1f7c45589ef068a)) (q (w 0x11c00d804d01b2 0x98c02f8234809b 0x7d4108890e80bf 0x26e411b839900be) (w 0x21b403084af09f6 0x2540268295008e 0x2ac00d832b002e 0x15440094017808e))) (q (q (w 0x11e12f87d28037 0x862026c049004d 0x1344318895039a 0x11ec0c2404d8092) (w 0x1d2c3798bdd00f2 0x4c41b786e10e32 0x24cc4a9815f1182 0x2214446805f8346)) (q (w 0x1484026406190b2 0x13542d08061071a 0xafa026c005071a 0x15c2db85b907c6) (w 0xb40c685ac80af 0x7345bc88f10542 0x3262d080619266 0x262a06cc01708be)))) (q (q (w 0x223c32282510d12 0x3bc1aa82c902e2 0xf8c606874312fa 0x474098808f0c36) (w 0xb43d485b70b72 0x254c10e80cb1182 0xbbc2d080571266 0x15f444683b31112)) (w 0x1a3c2bc86bd0af2 0x47cb5d0fc6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51427642349297039298751667332292797643992612286316400447093702677),(1,55615199897253658359308340),(2,67),(3,8560081975006121230376),(4,123709756686490),(5,1008923974744850517),(6,712789),(9,14631420108),(10,139103322202328),(11,1884200),(12,77380329338911752434843838),(13,122609976590540),(15,1139536065151549513),(17,3136315832235188191241),(19,508965038519394357),(20,73753072007977181578166312),(21,65288930955623952536486021),(22,434183),(24,77380587588828483477495961),(25,1080987064260755541),(26,981897982156251301),(27,73753035317191153793925269),(28,1139545960756265012),(29,62128917176352),(30,7895715423637666963509),(31,1080987070233223221),(33,1139542662221324489),(34,138548733771828),(35,1134992878205575192),(36,125357748215893),(38,39881566246981132955067816108521488408),(40,596756318203556694512416227368),(41,15034138708),(43,74357498236005668642996367),(44,626470203914094998873518276633),(46,508962289807433805),(47,18777414496331392152193338993832951832),(48,477437642104283176),(50,139104597450849),(51,15435874329),(52,5839044630),(53,55528894341140),(54,1085491219885818016),(55,454903697760395269),(56,140753931976926),(57,14361985077),(58,56629748113425),(61,21761550277852453192908804),(62,1139545962031358167),(63,1139544862318403799),(64,1139543211977130057),(65,9445872508950797729844),(66,7933005263191407755399),(68,8301940143016330559528),(69,84121834528808),(70,132506252402889),(71,21925111760865534055458299977886886541530705076264),(73,110510650499112),(74,110511187370024),(75,9298244506562213519399),(76,4990044759106894406187790411268144),(79,123155503726688),(80,307043285808293533577176956956),(81,594257161617179083714173665304),(82,5111761501465224981105808101122088),(83,132506252337312),(84,120411020517526),(85,1245268),(86,109961364193352),(87,1182055203491266890291398699202661661615923204),(88,117657945587798),(89,6509895697),(90,10201235509),(91,53881573187643),(93,1080986520545509580),(94,477405752508727300),(95,138548934877268),(96,7047444454062500708488),(98,1013398437113077873),(99,131951865340016),(100,1040389794548850728),(101,7583735853),(102,2150098844510337037310529657520132),(103,139103321694260),(104,2150116174764008209491517925113860),(105,868377),(106,1153058959735447742),(107,131951596798058),(108,1080973868241690664),(110,139104395911375),(112,1139543212849610967),(113,16912449588),(114,7748474770410060284051),(116,8412152194057900466201),(117,549493036313649171),(118,123710025072726),(122,139103322161204),(123,1085491219953017023),(124,238718269719232517),(125,5192923330552646966292836066713652),(127,10810355035427039723586),(128,72846230253996941488062504),(129,307043285808271011179651104773),(130,8449572640197643239464),(131,4612068863981690093593),(132,1548449),(133,10805551157),(134,9002857885865545457716),(135,1080950232232017972),(137,86321931657268),(138,84122639835188),(139,73751411773994998611091508),(140,85772108734599),(141,123709689569481),(143,15089819498399343575065),(145,68009973465094082210988072),(146,20771479613851611308985580402705285164),(150,1139545961024725078),(151,963853891530473538),(153,72846340749789057327202344),(154,9076883578784056729640),(155,140754468184116),(156,77380513806356338425209040),(158,68722496970784),(162,1085494519158989007),(163,69823804979442337566736519),(164,8449572657244570042420),(166,563012082606972981),(168,5608368697541545656344),(176,684615869951279170),(177,1022418281489211444),(178,6936696433976565342260),(179,139104597409980),(180,138554371768461),(181,1085494519158644788),(190,123709487784083),(191,139104396026044),(193,1318960),(196,8302034751047589240992),(198,368672),(200,1153048513099817150),(201,62129655382057),(204,237589),(206,9445818456403111313449),(209,55531041890309),(211,76168673036345256067563573),(214,20771337609740637496645279236191780896),(217,9683585822810724056103795356985412945772724781096),(218,9334881253798960111668),(219,1139528366152908828),(222,8892402627247341117606),(224,68726590816281),(225,3726625152293264719880),(227,53332018634777),(236,8264825971331754524680),(237,1319590978058919940),(246,12684501033),(247,132506655170726),(248,30226281734124975140577284),(249,1040455223410835657),(251,562979093835259945),(252,463926289976598566),(253,46732801286149),(255,4612140928723895951396),(256,55528894382125),(257,139104597410017),(258,10773132750418941878276),(260,10773348927599370608649),(261,95118829191208),(262,9335097462319832473640),(263,90718635196456),(264,125905154768936),(265,125905155432488),(266,9335137992516650082390),(269,1026915284114505769),(272,3355779079),(274,6912614447),(276,67103315993873461336522897),(278,127005338427432),(279,127004801294376),(280,42540184515161070453434489000730935469),(289,130857119236286),(292,328789163828871193),(293,128104313167912),(294,101716705206312),(297,574474001627545014367587459225),(298,131955757547605),(299,15033565232),(300,4095636594410358423596),(302,6789194543930004275240),(304,12416385065),(305,8560118003803140194344),(306,8560118009300832550952),(307,1022420481855356980),(310,62129521303577),(312,1080949679992873045),(315,14647097636781151133702),(316,69823399088004176815374468),(317,9002839860471919697972),(318,109961632555080),(319,12483674284),(327,8523395679382079217814),(329,76171182140318101745598517),(331,7969700589106730508421),(338,37782953708075525356167189),(339,9076798003793396162710),(340,7449518127),(341,495423450023059494),(343,8892371097102214422729),(344,8855509139100526166206),(345,9445818464106941358112),(347,4564091863024485741366210504736820),(349,15033630753),(355,15033565217),(360,15033630816),(363,9003042494412235284497),(365,7969714099905478328373),(366,97318524297256),(367,132503030849576),(368,97318390079528),(370,132503030603816),(372,8302003191210211450920),(376,9445818456403111313461),(377,14362476560),(379,14362574876),(380,12550823988),(381,12013690932),(382,74357940935334443680751763),(384,1040450275608486089),(385,9334881261495541506100),(388,132503634845736),(390,1139543211977056444),(391,101716839407668),(392,16912121881),(393,3911146639524423548953),(394,846777896022474804),(395,9002857885867223318580),(396,9002857885867223187508),(397,9002839868169239298100),(398,9002857882567748780084),(399,138546787024920),(400,131956362371276),(405,101715093651496),(406,8560320698773867495464),(407,12416385077),(408,1080992018976014377),(414,8560320643241081217049),(415,14362091604),(417,1153056759436763291),(420,15034138720),(427,46733204037657),(431,9298122869237550063666),(433,9002853371271070253108),(434,139100906020916),(435,16912310325),(436,103915527053364),(437,139100905914420),(438,139100905775156),(440,486445391383535689),(445,37782916814587378608283698),(448,1031444175261311109),(450,309519165997400627436425879556),(453,9076798003793396162695),(454,128108608659496),(456,132506789404712),(457,1040411787265081384),(458,116008275722372),(461,128108608430120),(462,55531914502217),(464,7896107267043160236118),(467,9335133491666540486816),(469,9445746394416463192209),(474,80273342496853),(475,112163609419908),(476,125358017388676),(481,382851053202341893),(482,105014568730665),(483,9798992004),(486,72846082459334432886194312),(489,12027736550504854511622),(491,1044962122311262409),(496,574474001738252496559116836999),(498,77379554454049721255460998),(500,1085494517279285288),(503,1085490667377197089),(506,262463237855265752723123912708),(507,62129789599785),(509,6936804518167793008680),(511,1819512526862622758),(512,72544072572557683256926340),(513,986406529921523862),(514,119861130412236),(515,309517048790809816247446945796),(516,8892362090994416820263),(517,794711),(519,1769972930760245286),(522,1153060609002676276),(523,1035951066040410153),(527,6789185535630768283700),(528,138554573168781),(531,76170738909518935441702953),(534,7382818857),(537,633899657944392071698568478760),(542,224307217989731),(543,594280131761154084429535453209),(544,6912786473),(545,77380034118947329306837142),(546,1153045214094221353),(547,5167980614),(552,8389042212),(555,84122438541352),(560,62129655373872),(572,70125999554385140944257157),(576,139104396026081),(579,508967237811183693),(588,1085487370991116421),(593,9445746397714998100113),(607,12483657775),(613,14363025563),(619,382846103252607001),(621,9335133491666540486862),(622,309519165997544756919495245870),(624,963856090553565245),(625,1153060609338540254),(629,999917878962077846),(630,131956026753228),(632,53331616145440),(638,7674498634683864121393),(660,10470006881),(664,14942245541958624911366),(665,307041169597786374370585231388),(686,77682560721752317327098006),(687,6912548886),(699,139104396042430),(701,15436906723),(710,139104194666711),(712,1013422626637553797),(716,1062977070777794724),(721,7584096297),(725,13423386765),(733,1071984270166769830),(778,1080994217999302828),(779,1135039063399170220),(785,1648379043718479918),(786,1648378493358686254),(806,70126220901798828529885329),(824,1153058959735447647),(827,4612194980716322824212),(837,16980549684),(838,16443547700),(845,62129319518244),(850,9076897086833086128180),(853,563009333827764284),(854,4026867729),(862,1044962122311327951),(869,140753462059223),(872,140753462083774),(873,9298185943824139460677),(883,1787965337157812228),(886,1823994134176776196),(888,9076897086833690296498),(891,62129789542417),(895,1013398437112283152),(897,1103514415360712870),(902,2400521),(903,3252517),(906,262474118076930293647676858374),(907,7583686688),(910,1248992834102988067605029651240836522819551270),(911,14352044320389790793794),(912,1783483730447679532),(919,307041168527758110209454997532),(922,8389492795),(925,72846562344937014544752692),(926,9445872431973909471252),(928,131951194325124),(931,3252551),(934,16107003984),(935,14942340130748496445506),(936,14610298737421724516418),(937,218259904036963),(938,309517049491862665987245850668),(942,9002857885867223064628),(943,3318097),(945,9298285040065083850942),(947,328785314934104084),(949,9445795932904865898549),(953,8389091360),(969,1819512527668027438),(989,1085494518890438832),(1004,5192893615759504418732463919136792),(1013,16107003945),(1016,1049465172316979241),(1020,7181475908),(1031,1153060609606262836),(1038,1139542110049198132),(1039,968358592548855860),(1041,1153060607525888052),(1042,68010047175509187411091508),(1045,77380587507737847567384628),(1051,2150098844208105591415719610859524),(1053,712754),(1059,1139511871331786804),(1063,4026966036),(1093,32988905938981),(1097,16107003952),(1105,26391030702085),(1111,69217939977452939333476404),(1116,4026966057),(1119,51682885394454),(1120,434198),(1121,712757),(1125,5704687641),(1127,13540387581146570522690),(1130,977365238222078024),(1131,454910296507842580),(1133,1040457422434017446),(1137,9003051565391755378821),(1138,139104597319868),(1142,3557064724),(1144,794684),(1145,14647012045846028025860),(1146,262470492037476332793191841836),(1148,117658214178901),(1150,563012082606874641),(1151,81917643235378),(1152,7896039713597162946600),(1153,689132662241525788),(1154,8560262140434176327816),(1157,1139535514053419196),(1160,1126021967331434643),(1162,9445746394417134690464),(1163,62129655373895),(1167,1153060609338491102),(1168,132506655170695),(1171,1548385),(1174,9335097462319832735945),(1175,9335097462319832735908),(1176,76473634987712128386293907),(1177,434214),(1181,132506655170758),(1183,7583637536),(1184,9298244508218461790415),(1185,16845750444),(1193,925713),(1195,3355754521),(1196,454910296977907782),(1198,508962286787174438),(1200,382835108740366361),(1201,846763051877277829),(1207,963856088674517077),(1223,9445818464106941358256),(1224,712742),(1225,328789163828887577),(1227,8523413684433733386406),(1228,8523409190731657134287),(1230,77380586962747860722294825),(1235,335889),(1236,9076870067981147463751),(1238,76473561025074554004021396),(1249,68726054076475),(1252,1013428677844189334),(1257,1013428677844287638),(1258,131951059410985),(1260,56631627399206),(1264,8389042196),(1271,1024029),(1272,55529364168745),(1279,1139545961830031567),(1280,91812442480676),(1284,60480052568105),(1285,7584178224),(1286,123314344747334449828053058),(1305,22542136057863),(1306,7583637529),(1307,563012082607079492),(1313,1126030763626258622),(1317,385041),(1321,8389607469),(1322,9445818460806795624557),(1323,1153060608063037614),(1327,1085494518957662409),(1330,1139543211775811774),(1336,382828510462550021),(1339,1153058959735447774),(1341,4094124070),(1343,8892375605650248040624),(1349,15717068780757343856017412),(1350,328789163828887559),(1351,56631627472937),(1355,16980517093),(1357,14647097636780345917465),(1359,122407650382620728698175554),(1361,110620881945344067928195118),(1375,1237030),(1376,7969916788280344584325),(1378,7564011834922329342097),(1379,436892599463739424),(1386,9003096602489420095689),(1392,120411020517574),(1394,311321),(1395,68727664902197),(1402,1139537164662710374),(1404,454910296508121096),(1406,508960090515644448),(1408,1040455223679312073),(1412,120410953269398),(1414,1085491219684073617),(1417,132506655138011),(1423,454910297112125460),(1426,55528894308372),(1427,53327991848980),(1430,393241),(1431,393233),(1433,8389042224),(1438,1071984270166999238),(1443,1085495069048881318),(1444,8781695141208057897161),(1447,1080990361922641959),(1448,65287897906426778783719557),(1450,15089819494550180372486),(1453,46732801359901),(1454,5704687645),(1455,6308945942),(1459,53332622778385),(1462,454917444139032612),(1464,1085494519158989001),(1467,1548317),(1468,794672),(1469,68725181423641),(1470,7583793193),(1477,15302574180),(1478,9335178535351878426641),(1480,74357719556396108056346774),(1483,140754467790909),(1484,131957302001805),(1486,114905475432480),(1494,6912647209),(1496,1139545961628704990),(1499,77380144799411771496726680),(1502,9224371949235441213587),(1507,56628405936150),(1508,1564845),(1509,8265109703064537825376),(1517,9445818456959444689056),(1518,62127776063527),(1519,4612194980716322660393),(1520,67103352950413652806238343),(1521,4058770141607484596265),(1522,279806488733480985624857280541),(1527,53332622811168),(1528,9261373541367915528358),(1533,4094124054),(1538,15436791910),(1542,2028404386586195586886435954900998),(1549,454917444138770437),(1550,609138438975003871660595593416),(1553,563012082606833700),(1555,9076870068535266394247),(1558,7181492262),(1562,56628070391816),(1563,1237045),(1564,9076901588234025877654),(1570,16913186940),(1571,4612194980716322824252),(1573,10773132750418941878293),(1578,68727060471849),(1579,8389533741),(1593,2150158272886700121075516044279814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2079354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2234047805f1109 0x13406c88590f8e 0x135400280170b42 0xbbc09380f8809b) (w 0x36602480d2811f 0x13404781f10afa 0x3401e404d800a 0x1341a4804d04aa)) (q (w 0x19bc1c0859a809b 0xc2047c9d30152 0x30dc04740318db2 0x23e27b84010426) (w 0x69c140802d1819 0xb614985990b56 0xd5407380f103ea 0x1f4c08589e108a2))) (q (q (w 0xbbc5ae87b7025a 0x14026800d0d1e 0x23c00b838d0afa 0xe3435e804d0a9a) (w 0x1fba047c0170af2 0xb6a054c7e5029a 0x2d7405481e30222 0x13dc200803108ae)) (q (w 0x1f22054c54d02fa 0x168405487c100be 0x1aaa02fc005001a 0x11441aa80a9854a) (w 0xc41cf88a913c2 0x218c3e8889505de 0x13400b808f00be 0x78c016405f9196)))) (q (q (q (w 0x1f140fa88ff01e2 0xcf4228835513c2 0x15f41c6812d188a 0x3400280170d1e) (w 0x1345ae82f705de 0x534622402d80be 0x22040168879003e 0x134006805f10ae)) (q (w 0x5640578152803f 0x84c471402d838a 0x9fc26289310726 0x24b4344820d0026) (w 0x8b411785790736 0x2414276404d91b6 0x25427c8ae10602 0x1f1a02fc3d90736))) (q (q (w 0x23e02f83eb0146 0x28e031809303b1 0x98c057c21d1265 0xe6c47681f50146) (w 0x17c197808f01fa 0xfe01f8017003e 0x11e426383e10729 0x2c041ec81f31392)) (q (w 0x24b4202408f89ea 0x2420240a3802a 0x166406f80db075e 0x29414981730726) (w 0xbdc07381f503c6 0x2545ad89e1060a 0x28c622835505de 0x23c27d857907ae))))) (q (q (q (q (w 0x5c00f839b007e 0x1a3c2dc83dd0013 0x7c00b839b0af2 0x28c11780088147) (w 0x46c2b84009802e 0xbdc36c801503c6 0x21e40a68b5b188a 0x220427d82ef0012)) (q (w 0x5c00f839b011e 0x138a004c03f001a 0x1b64344892d01da 0x540838c44802b) (w 0x341f5868f0af2 0x5600b839b011e 0x3443e88350059 0x21e41ab806b0346))) (q (q (w 0x243e280fd002a 0x7c1cd808f07d6 0x2601f800d002e 0x5c00480af03dd) (w 0x263c1f782b2802b 0x37436b86cb0026 0x223c4528060803f 0xe4431385a1003e)) (q (w 0xe7c054401f802e 0x27842908859110a 0x7c1aa82ef08a2 0x6f200ac009002a) (w 0x243138015015e 0x2b8424c4015802e 0x25427c825304f2 0x189c0de83e90722)))) (q (q (q (w 0x7e52f868107b2 0x19642508a571839 0x10cc5b387a705ca 0x2a5c29a8879073e) (w 0x215c36b8577123e 0x1a3c0068c4510ee 0xb600b83910c4e 0xb401fc5210691)) (q (w 0x192030c0150012 0x21dc499821d0e06 0xfc00b800d188a 0x5600a800900c2) (w 0x4e435e84a90025 0x1b6c2a68a770cf6 0xf9449d403f9626 0xdea030c6db1242))) (q (q (w 0x78c0308879054a 0x11445bd89e10f8a 0x2041af8c4506aa 0xbbc01f800d10ae) (w 0xb9459787a680c3 0x3403087bb0582 0x241c88015007e 0xe6c0474009802e)) (q (w 0x92c0a38392802b 0xfec13382f90416 0x44c1818847036a 0xc52030c32b06da) (w 0x8442cb80370d6e 0x309a032c68b0af2 0x82c1c9827f0c6a 0x6d41fd826705f2)))))) (q (q (q (q (q (w 0xdb40898303108e 0x132035c32b0d1e 0xe6c347857907ae 0x15c23b84fc809b) (w 0x17bc5cc86430c8a 0x2d241eb861b02ce 0xdb4345839b0d1e 0x4a02bc04d0126)) (q (w 0x37436b84150d96 0x9fc17c831a811f 0x8443468135006e 0x2561c8857902d6) (w 0xdc49780bb1055 0xe3410880650d7a 0x1f92032c68b0af2 0xd940b340a38a46))) (q (q (w 0x162c1dd85ef132e 0x9f4050839f12b2 0x92c34585130a46 0x12400281f50416) (w 0x11403280610146 0x5c02f80090656 0x12241cf80988143 0x9fc17c83168133)) (q (w 0x1e8c17082dd06d6 0x1a2c12e82c10132 0xe4c1b583fa8133 0x9ec04c822f045a) (w 0x1a743478b8d0142 0x184051868b0052 0x24195804500ca 0x6ca014c01700be)))) (q (q (q (w 0x23d43ee80b7073e 0xec1bf818d17ca 0x1740e687170a26 0x28c13880290ae6) (w 0x12400284d50b42 0x184195805f00ca 0xa600b8009008a 0x2c7a01dc19911ad)) (q (w 0x145f281b3032a 0x176296851b073e 0x1bdc102870d00f1 0x245c1e084650bea) (w 0x70c23d802112b2 0xec02e8079873e 0x223442c88850fc6 0x168403080290077))) (q (q (w 0x194024814b09aa 0x24195805f008a 0x4341c94029802e 0x16e4117881d07f6) (w 0x176345832b0b6a 0x7340fa816306fd 0xeec02e857316da 0xcac347848912b2)) (q (w 0x9c413e80170012 0xcac02f80650146 0xec00b800900d6 0x194024802900d6) (w 0x52c195805f008a 0x135400480170b42 0x216c18987c88053 0x189201dc049000a))))) (q (q (q (q (w 0x190c48b82c9119e 0x147c0b385ef0c92 0x2564289892700bb 0x2b434580050912) (w 0xec02480618b42 0x47c5064099871a 0x2860ee8513158e 0x28e43187d1073e)) (q (w 0x124002803b0132 0xe34024809f071a 0x219436980a08133 0x12404c831f111e) (w 0x50a04cc005071a 0x15441c582a70022 0x1af449784ed076e 0x1a3c2bc82110b36))) (q (q (w 0x18405140118d16 0xee002803b0092 0x4401d8049013d 0x2401485010132) (w 0x4600480e3002e 0xee448826d0f91 0x50c105822f000d 0x100c48886150522)) (q (w 0x129c27681670aa2 0x1a2c34e839b0936 0x45a030c09306da 0x242c2c483b903ea) (w 0x15cc03084130732 0xa404980570d06 0x13434583d90736 0x241b680170022)))) (q (q (q (w 0x15c069879680af 0x1a2c34e8b8d0076 0xa40088017009a 0x34c3db40578012) (w 0x15e01480570a46 0x11dc1cc80930825 0x15c3a687f90f5e 0xf641cd8b8d0076)) (q (w 0x134004868b0d3a 0x4601480170022 0xa400888a101ad 0x24071802905a2) (w 0x642014c5210023 0x9cc13a855106ee 0x1af4229861709da 0x8443468597065a))) (q (q (w 0x2400b8579071a 0xee00886a90dbe 0x1f1c331802503b5 0x16142c583591896) (w 0x311c1cf86770656 0xec44280030be2 0x44002800910b2 0x1f1a01dc029111a)) (q (w 0xec02f804d8382 0x5c00880291112 0x23c0714011800a 0x4400485210c4e) (w 0x2b943e34029802e 0x7bc028803b843a 0x24313808f111e 0xda41334051802e))))))) (q (q (q (q (q (q (w 0x189c5a38b3d045a 0x8b413240578722 0x207a030c39105be 0x9fc10783930302) (w 0x18c0998061083e 0x15c1dd83e315f2 0xcac29787e30226 0x189c047888f0722)) (q (w 0x21640288885009a 0x23c4478889000a 0x5c00480110c4e 0x7c01d404d8052) (w 0x189c014804d037a 0x172008c0170022 0x25642898523036e 0x1224345887d106a))) (q (q (w 0x4141d0401f9102 0x21f442b801f10f2 0x25ba00fc00d188a 0x7c058839b00d6) (w 0x16840068c4510fa 0x14840088009002e 0x1f6200fc0110692 0xb04069806b1046)) (q (w 0x10540e683830016 0x311443e86d7005a 0xe440088009001a 0xe4a00fc017003e) (w 0x4d41eb827f05fa 0x8443468ad511c6 0xe44347857902d6 0x148400f402987d2)))) (q (q (q (w 0xe2008c0110692 0x38c00fc54d0d1e 0xb600b80090022 0x1c176821d0645) (w 0xa641db802f063a 0xdc22986170522 0x84434685970b36 0x1e00b8579071a)) (q (w 0x22c1fd810902f5 0xcac27b8401022a 0xc3e4402f8a9a 0x3fc10240378fa2) (w 0x308c1ac8079004a 0x1f241cf8c470cee 0xe400a80d88073 0x35c00a8049000a))) (q (q (w 0x2b401780150092 0x1c00a8049005e 0x5c00a801f005a 0x1f82016c0110012) (w 0x1a2c09b88e516ee 0x4400680090db2 0xe60e087c4805f 0x21f441a8009020a)) (q (w 0xee006802f188a 0x8143e2866303b5 0x7fc4808585004a 0xc1cf867706b2) (w 0x962f88835188e 0x9442b8123025d 0x21e443e88350012 0xbc62288810076))))) (q (q (q (q (w 0x96008800d005a 0xb636d89ff0105 0x404014824d0129 0xa6589868f03de) (w 0xacc0dd81ab11f1 0x5a41a0833b0db6 0x4e4328830901aa 0x250400984a9131e)) (q (w 0xfc0168c450052 0x189c1c88b130db6 0x2400b868f004a 0x32400b40098022) (w 0x46004886910de 0x111c1ce861b1351 0xc40394025890e 0x2d40048011002e))) (q (q (w 0xba4008402f8012 0x24017887500e6 0x1ca017c009016a 0x440178391007e) (w 0x14ca008c009002e 0xe4c117802517ca 0xd14282810d07f6 0x7344788afd09e2)) (q (w 0x1a2c032886b0656 0x20c4437868f0d52 0x17c42a80110656 0x960048873002e) (w 0x1dcc29283590359 0x1140e688f10e2e 0x5c02f8855004a 0x21cc008883110de)))) (q (q (q (w 0x9b2012c00910d2 0x943e1887310de 0x14a012c00910d2 0x1002012c0250012) (w 0x2ac19584f7104a 0x21ac43988fd0f4a 0x215400f8875000e 0x44012854d002a)) (q (w 0x3d2003c009002e 0x5600380250022 0xfb41088a3710d5 0x1c5414f8bdd083e) (w 0x1f7c33182f50096 0x20ec4c88c5700d2 0xcac437813b13de 0x219c00880170b42))) (q (q (w 0x215400a8875000e 0x1f0a017c00910e6 0x54017803b8622 0x27bc17b402f8012) (w 0x21d4017803b0112 0x1c0128011002a 0x39413f40078012 0x82c09a84c7027e)) (q (w 0xfec18a82670726 0xf8c49381130656 0x21a4195811300ae 0x440038391007e) (w 0x58400480170d1e 0x21a4294883110de 0x23c43a8391007e 0x5c00880070c4e)))))) (q (q (q (q (q (w 0x21a419f80158012 0x19c445f40258012 0x4ec25483250272 0xa40168941080a) (w 0x1a3c0128b130db6 0x1c00a88670722 0x1e00480170022 0x2d3a004c2bb0705)) (q (w 0x1c3f58933004e 0x1102008c007082e 0x1f4a00ac4eb0776 0x2eb4003401781a6) (w 0x2f1c08e8014804b 0x2bd462a889e8053 0x9444e8b5d0fce 0x1daa008c011000e))) (q (q (w 0x186c3228b7d0bde 0xb636c82d51762 0xbe36c891509b5 0x2b1201dc4611545) (w 0x9dc41b404b83c2 0x1c3f58026809b 0xd1c09880d080a3 0x2df410f88c10196)) (q (w 0x40c16a87eb1266 0x1fac008828f10b2 0x30dc028800716ba 0x332029c00718aa) (w 0x68c4ae820101e2 0xbbc0028b2513e2 0x183c0f686c080af 0x223c442869d0d12)))) (q (q (q (w 0x15442a9801300a2 0x315400387eb00ae 0xed2028c00700a6 0x13b45de8b0907c6) (w 0x270a029c4ed0d46 0x2d542678721087a 0x1b9a026c84f009a 0x1abc390875301d6)) (q (w 0xaaa026c04d069e 0xbbc10f82a9058a 0x15c5ef804c80af 0x7dc0fd80050442) (w 0x1f34013404d85de 0x1441688051038e 0x23041fa88b8804f 0xbbc1108933043e))) (q (q (w 0x213400381fb00a3 0x142013c0271142 0x15e00e8005114a 0x1c02b83670099) (w 0xc427b84010b42 0x15e013854d0022 0xb545be8b970c89 0x9c36c858d0c36)) (q (w 0x28d43e9405d800e 0x17602b800700ba 0x282c4ab823912c1 0x17402682ef0f9a) (w 0x15c00380110b42 0x1a2421f8862809b 0xc403e87d10086 0x7402840318d1e))))) (q (q (q (q (w 0x153427b80438802 0x1c02688a1109a 0x1f4202bc011004e 0xc4454805716f6) (w 0x440038027009a 0x9c01e8876804f 0x183c1014031801a 0x1e4c356403d8d12)) (q (w 0x3c403d86ed1496 0x267439e82470082 0x21e40fe81a312ba 0x20d401680ed007a) (w 0x1b6416a800d10fa 0xb634780070296 0x440168c551889 0x4601380070062))) (q (q (w 0x340088a350f89 0x9c12a8027000e 0x29ec30f872e8023 0x1a6c111842d0512) (w 0xe0c5be8887037e 0x1c3f582d516f2 0x168c00340278022 0x5945e58052805b)) (q (w 0xc63458113135a 0x9fc12081f506c5 0xcc201ec21d056a 0xf42dd85bd0af2) (w 0x18cc1ef82b11792 0x44c34586910062 0xf427c8300807b 0x44c4d683210062)))) (q (q (q (w 0x6ec0df83450fc6 0x1a2c12b838316fa 0xc6008800705aa 0xc201ec19716f9) (w 0x440228027005a 0x2616a8008804f 0x492013c007004e 0x30d430f8021070a)) (q (w 0x315c16a842d0d36 0x21456082788043 0x1484013402d8122 0x2df41a580208063) (w 0x221c44488390043 0xc401380070022 0x11649f80068083 0x49404e8343097d))) (q (q (w 0xd1435881af0352 0x315c5be81130696 0x1a444f782c70fc6 0x6ec16a88891072) (w 0x4436f8045000e 0x13601880270d52 0x9a416685f90075 0x2a6c0938783017a)) (q (w 0x30e418e403b94e2 0x20e401d802680af 0x1c02085a11112 0xaec018804d0f8e) (w 0xd14025403b809a 0x1f8c5be81130083 0xc8416a852f04ae 0x9c018803b0012)))))))) (q (q (q (q (q (q (q (w 0xada004c0070022 0x9e04d800f0a9a 0x19f435189990025 0x18d40608a428063) (w 0x21c04d802706d2 0x13dc2c880310a9a 0xbe00f802e804f 0x2f43d6811d052d)) (q (w 0x143f58c570042 0x2f843a089a7003a 0x5f42a684f70226 0xd1408e802a8063) (w 0x13dc62b8b7d017a 0x9c4ea8893003a 0xbc18f80070062 0x44c5f087410296))) (q (q (w 0x5f42a684f70022 0x2afc00a402b8012 0x2f2018c223002b 0x1f9a01dc7eb18ae) (w 0x1364f787eb0042 0xec3cc811d16a1 0x45400e89ef12a6 0x136002804d0802)) (q (w 0x13202ec54d0061 0xc7c01584f70a9a 0x440a58007005e 0x1eb2015c00909ee) (w 0x16344d3861b085a 0x79c0038011003e 0xc7a017c0090056 0x52c015802f018a)))) (q (q (q (w 0xc7a015c0090022 0x110a017c2d5165a 0x1362a6863307be 0x624580830109d9) (w 0x843e5405f89ea 0xb5459687eb005e 0xe9c0038011000a 0x24fa017c02b0012)) (q (w 0x8c123403d807a 0x186c0fa80e707ee 0x12f452183170632 0x8e16a867d0d0a) (w 0x16f2030c10f115d 0xc5c36381f51402 0xb5434886850046 0x265c04e80c28047))) (q (q (w 0x15402d804f0ac2 0x8c352855d09d2 0x8e1f1854d0d22 0x153402684a300a5) (w 0x199445183c2809b 0x13408e83250076 0xd14030800f0046 0x1c16a800916fa)) (q (w 0x44346802f0af2 0xdc34682d70f2e 0x155400887c102a2 0xac130818f0012) (w 0x28d4003400f800e 0x242a6805f001e 0x7c023400f805e 0xde26b87ee8047))))) (q (q (q (q (w 0x48400e840716f9 0x46417d81550e82 0x1418a831701ce 0x264c12481f503da) (w 0x1fa43f282d50d1a 0x1dc01b80030a5e 0xbc0078023003e 0xac13080110012)) (q (w 0x14bc3ee4003800e 0x3c00f800310ca 0xe0088009005e 0x13d4580811b0ad1) (w 0x242a6802f0006 0xc0dd893e8007 0x2a7c1ff4003800e 0x1a1418e81f50482))) (q (q (w 0x4741dd83bf09e6 0xc842af84410a3e 0x1d43d981e1135a 0x2234450884d0d22) (w 0xdb434581130446 0x3e4d387b28013 0x13e401883210096 0x44c1b6800910c6)) (q (w 0x2401988a88013 0x264468271113a 0x8f409883d318e5 0xbd453d8bfb0442) (w 0x147c3a888f50e8e 0x23c427882c30596 0x8e5bc81cd0a26 0x228442684d510c6)))) (q (q (q (w 0xc00485a1111a 0xb2015c011000e 0x13b45bc89d503c2 0x13e41ec830115c2) (w 0x2444681130056 0x9c400380110006 0x228406b8003111a 0x13dc00a40098006)) (q (w 0x1d9a00ac2230a9a 0x1d52015ca330a62 0x1104191846505ea 0xb0c165802d885a) (w 0x172017c2231326 0xde402c403389ea 0xbc1ff88a90056 0x1f4401988631326))) (q (q (w 0x213444e8223002a 0x9c00740159142 0x153427b840103c6 0x440018009002a) (w 0x7c45480c7000e 0x240018011002a 0xc45080d7000e 0x342d188768007)) (q (w 0x902004c0070006 0x87c38782450412 0x146423081250ea2 0x2a345458328801f) (w 0x3c10f806f0cee 0xd2c358852b024a 0x21f441a8b7d06b2 0x1a007c2d5001a)))))) (q (q (q (q (q (w 0x1bc401a401596fa 0x165c2ca830f075e 0x6bc0d484210996 0x5242bc85c107ae) (w 0x1a3c08980cf0d1a 0x91405c8490804f 0x49438f821f0eb2 0x14ac28c819308c2)) (q (w 0xd2c01388790be2 0x215c00a834506b2 0x114010887b001e 0x440c780cf188a) (w 0x60c2aa887d106a 0x3400482d50f8a 0x1a004c0070006 0xc00487e1007a))) (q (q (w 0x3443e80d3001a 0xe00182550006 0x21ca004c5250359 0xc43480070b46) (w 0xa4021886c801f 0x1534418886f09ee 0x2d40038003001e 0x10b443640118006)) (q (w 0x21d42c6801f0c36 0x4400780070006 0xa5c08e803a802b 0x240c5f083c7003a) (w 0x1e944f781e70fbe 0x15340be84f7134e 0x21cc00a8011001e 0xc05580070006)))) (q (q (q (w 0xe0c0df87de8023 0x4443388c3019e 0xc439800f05aa 0x3e0018875000e) (w 0x150412c84dd0c89 0xbd410f822308c6 0x264462b806916be 0x20c416a813b1076)) (q (w 0x21cc0088867001e 0x6a001c0070006 0x1b5c53280dd082a 0x27640fc871c801f) (w 0x88c5048a8f0aea 0x1b5c178800e8023 0xc006888f10ee 0x4745c8401596f2))) (q (q (w 0x1104194861b0776 0x6e3488223085a 0x9040ff84091109 0xc5c0898260803b) (w 0x216400e81f5063a 0x90c335867f14be 0x6c44386270ec6 0xd140018b790fc6)) (q (w 0x541ad83550d52 0x12a00dc00706fa 0x2de43f1801d8226 0x154415d82c70026) (w 0xd541ad801b0aa6 0xe0c1be8345002a 0x7bc49083c4802b 0x67436b888e8037))))) (q (q (q (q (w 0xbb40fa8056803f 0xc8c12083bb023a 0x8611184410652 0x1bc06881310179) (w 0x8a413f8859053e 0x258c0d48bcb0682 0x6c4428889068a 0xaec0898021110e)) (q (w 0x5434882571792 0xd541a283830376 0x7c1ad87e30696 0x2de4003837d0006) (w 0xaec00e8012802b 0x542a9855104ae 0x7c1aa835b0fc6 0xe0c1be834516f2))) (q (q (w 0x21da00ac0070006 0x56006801516f2 0xdf41ac81cd003d 0x5400180070706) (w 0x1a4436d8018802b 0x153436d8bdb0a9a 0x2f6c07b806c8033 0xc00c86db0a9a)) (q (w 0x6600a83830376 0x85418680ed176d 0x860dd80030db6 0x186c313842d1809) (w 0xc72013c0070006 0xbb40fa87c50226 0xca41918241029e 0x1012014cc350446)))) (q (q (q (w 0xa46028b13014e 0xc36d8bdb00e2 0x31142708b330376 0xdf41c183450042) (w 0x1c00c8027001a 0x741794029802a 0x3b40e089a70f8a 0x2ccc43e80050052)) (q (w 0xd140108c4509c2 0x541be80190706 0x219200ac00d000e 0x3ea00ccb71152e) (w 0x105404780130d92 0x1b5c06e800f0d16 0x142007c0e9063e 0x140fd80251132))) (q (q (w 0x18bc1b5401d800e 0x2c9a010c17f011e 0x1437685310242 0x25c45283fe804b) (w 0x7745198a71004a 0xc00e8021063e 0x14200ec007002a 0x1c010c1fb000a)) (q (w 0x22445f18898804b 0x5401285df0bc2 0x15ec0078025800e 0xc0038691003a) (w 0x2a5c001400f801a 0x188c2078780803b 0x7443c8a8f1412 0x21ec43e8c450446))))))) (q (q (q (q (q (q (w 0xb0c165801f001e 0x1c00a80030c76 0x14016400f801a 0xb2c11282231112) (w 0x540078521110e 0x2294011400f800e 0x1c00d80190aee 0x34001800f0b42)) (q (w 0x2e7432b4019800a 0x4c45c860906f2 0x23c07086cb0a6a 0x189c16086d701ba) (w 0x22940108426803b 0x540018019003a 0x66003800d001e 0x1b5c010880f0015))) (q (q (w 0x6443e8c450d3a 0x7c003800d0006 0x1484005c003000e 0x11441aa888a8033) (w 0x86003800b003f 0x4c35185510ec5 0x51400d873b0c0a 0x70c3a7401b8c4e)) (q (w 0xe7c11c823f07fe 0x70c11e83228047 0x162446b86630002 0x18ec1cf802303fe) (w 0x222441c800d0b42 0x629785190a56 0x8fc26888f30e41 0x17bc2c385850e6a)))) (q (q (q (w 0x193432a8c1b0f8e 0x171452f84b30ae6 0x189c160800110b2 0xb2c16188891072) (w 0x221400a82d30f52 0x3443b80210036 0xc007800b0d52 0x2952000c019000e)) (q (w 0x15f41f583710fe2 0x2a5c012868a8017 0x3e000800300fe 0x1b6c0078445113d) (w 0x3e00380010006 0x1243da8b0d002d 0xfc3dd858d0b7e 0xb4c160800f0c4e))) (q (q (w 0xc0008015000e 0x1eec0088c04801f 0x12040408b8b10ae 0xb0c007887d188a) (w 0x3400a82c10c76 0x3e00380010006 0x1b6c3138b130461 0xc43d6401184e6)) (q (w 0x1c0018b0d09ee 0x11143e540178a9a 0x88c616802e8033 0x1b6c00c8067000a) (w 0xb4c00b800f0006 0x660008015000e 0x863e580330f81 0x14007885f0381))))) (q (q (q (q (w 0xb4c00b80190042 0x2340038001002a 0x86a002c0010006 0xd1413083170eba) (w 0x2b9c359856d0dfe 0x12a432b85ef0a5e 0xad42de83df0026 0x19ec33f86951286)) (q (w 0x4403886d10b7e 0x189c01f8b1314ee 0xc36d82c1000a 0x5400382d3001e) (w 0x16000854d0d22 0x7942b783ab01d9 0x181401386568023 0x2c43c856d01da))) (q (q (w 0x12d400686db0582 0xc00a82d305e6 0x140008c05000e 0x444f787e08017) (w 0x340f3800b11aa 0xbcc25a800f0db6 0xc00a800705a6 0xe400280010aaa)) (q (w 0x3441a887d001e 0x18c0e1400b800a 0xf34295839f11ea 0x21e447c85190e6a) (w 0x215c2df85ef02d2 0x189c3dd8a7f0cae 0x1aa436d82c10016 0x21f416582c3001e)))) (q (q (q (w 0xbcc25a800d106a 0x5400382d3000a 0x10b2000c0030002 0x22002c0e10c36) (w 0x2de40e680098586 0xbd41148a5310aa 0xc8c3d2811d0cbe 0x20c443780b30652)) (q (w 0x1405f88750446 0x1600080070006 0x40028ae50f85 0x21d2002c0070446) (w 0xbd40478493035a 0x2fbc3af861b08ca 0x10b422083230ab6 0xb4c16182cb07fe))) (q (q (w 0x14d45bc81cd1266 0x21bc001863b000a 0x1c11180011062 0xcfc000886d10d2) (w 0x2de2002c00110d2 0x7c43a400b803a 0x443480030016 0x21a419f8007000a)) (q (w 0x13e4157400b8002 0x1dcc09e8008801b 0x3442a81cd16f2 0x1f0c43a883110de) (w 0x219c047801b01d2 0x2c00280030c4e 0x26000800710d2 0x4c1bf80410f49)))))) (q (q (q (w 0x154c2a881cd134e 0x3a43e181130012 0x219c04780bf0036 0x14313800110d2) (w 0x102c00580070006 0x219a002c00110d2 0x41118991088a 0x1c00180050db6)) (q (w 0xeec5f88a768013 0x87445f80690a6a 0x219c4c8883b0276 0x269c3e187a5161a) (w 0x1436d886f01a6 0x21b4313868f000e 0x180010012 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h27 h28 h32 h44 h46 h52 h58 h60 h64 h81 h91 h106 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2079354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,Z1846,Z2778⟩,⟨⟨Z173,Z4129,Z173,Z173⟩,Z1076,Z2020,(R u121 Z2942 121)⟩,⟨Z478,Z1296,(R (R Z2275 u106 106) u124 124),Z3415⟩,⟨Z650,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2551,Z3820⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z944 27),(R u37 Z1878 37),Z2816⟩,⟨⟨Z291,Z4154,Z291,Z291⟩,(R u21 Z1130 21),Z2047,(R u121 Z3138 121)⟩,⟨(R u27 Z515 27),(R u27 Z1355 27),(R u46 Z2341 46),Z3521⟩,⟨Z702,Z1727,Z2594,Z3905⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4089,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1906 37),Z2875⟩,⟨Z400,Z1182,(R u57 Z2070 57),(R Z3209 u110 110)⟩,⟨Z547,(R u85 Z1487 85),(R u15 Z2395 15),Z3641⟩,⟨(R u15 Z781 15),Z1772,Z2676,Z3928⟩⟩,⟨⟨⟨Z139,Z4109,Z139,Z139⟩,Z1038,(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨(R u65 Z449 65),Z1220,Z2198,Z3317⟩,⟨Z596,Z1525,Z2478,Z3742⟩,⟨Z814,Z1809,(R u37 (R u21 Z2716 21) 37),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4026,(R u1 Z11 1),(R u1 Z11 1)⟩,Z908,Z1852,Z2793⟩,⟨⟨Z180,Z4135,Z180,Z180⟩,(R u21 Z1081 21),Z2028,(R u121 Z2977 121)⟩,⟨Z484,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u46 (R u37 Z2284 37) 46),Z3447⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4046,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R u37 (R Z1888 u5 5) 37),Z2838⟩,⟨⟨Z300,Z4163,Z300,Z300⟩,(R u21 Z1142 21),Z2051,Z3158⟩,⟨(R u15 Z519 15),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u46 Z2345 46),Z3545⟩,⟨(R Z720 u110 110),Z1732,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R u37 Z1911 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z404,(R u32 Z1191 32),(R u121 Z2109 121),(R u127 Z3257 127)⟩,⟨(R (R Z564 u79 79) u91 91),(R u32 Z1503 32),(R u127 Z2411 127),Z3649⟩,⟨(R u32 (R u15 Z785 15) 32),Z1782,Z2683,Z3932⟩⟩,⟨⟨⟨Z151,(R Z4115 u106 106),Z151,Z151⟩,(R u21 Z1044 21),(R u101 Z1985 101),(R u121 Z2930 121)⟩,⟨Z460,(R Z1230 u96 96),Z2217,Z3322⟩,⟨Z604,Z1543,(R Z2483 u110 110),Z3749⟩,⟨(R (R Z824 u79 79) u96 96),Z1817,(R u101 (R u85 Z2742 85) 101),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1866,Z2797⟩,⟨⟨Z185,Z4142,Z185,Z185⟩,(R u85 Z1106 85),Z2033,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z496,Z1325,(R Z2325 u110 110),Z3495⟩,⟨(R u46 Z681 46),(R u101 (R u65 Z1692 65) 101),Z2574,Z3870⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4081 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z983 u81 81) u91 91),(R u101 Z1892 101),Z2842⟩,⟨(R (R Z352 u69 69) u79 79),(R u85 Z1158 85),Z2055,(R u46 Z3178 46)⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R (R Z1445 u91 91) u96 96) u124 124),(R u46 Z2353 46),Z3603⟩,⟨(R u15 Z725 15),Z1751,Z2627,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1026,(R u101 Z1935 101),Z2906⟩,⟨(R u1 Z414 1),(R u32 Z1197 32),(R u46 Z2135 46),(R u127 Z3261 127)⟩,⟨Z576,(R u32 Z1511 32),(R u127 Z2420 127),Z3665⟩,⟨(R u32 Z789 32),Z1788,Z2692,Z3936⟩⟩,⟨⟨⟨Z158,(R Z4119 u106 106),Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u121 Z2934 121)⟩,⟨Z469,(R u57 Z1242 57),Z2221,Z3328⟩,⟨Z612,(R Z1547 u96 96),(R Z2487 u110 110),Z3769⟩,⟨(R u21 (R u1 Z847 1) 21),Z1825,Z2764,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z930 u81 81),Z1870,Z2804⟩,⟨⟨Z247,Z4148,Z247,Z247⟩,(R u85 Z1111 85),Z2043,(R u57 Z3124 57)⟩,⟨(R Z507 u106 106),Z1337,(R u46 Z2335 46),Z3505⟩,⟨(R u46 Z690 46),Z1712,Z2590,Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,Z990,(R u101 Z1898 101),Z2855⟩,⟨Z371,(R u85 Z1168 85),Z2059,(R Z3205 u110 110)⟩,⟨(R u15 Z530 15),(R (R Z1470 u31 31) u157 157),(R u15 Z2386 15),Z3633⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R Z1763 u106 106),Z2644,Z3922⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4105,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1033,(R Z1957 u110 110),Z2910⟩,⟨(R u65 Z437 65),(R u32 Z1202 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3293 127)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1515 32),(R u46 Z2439 46),Z3689⟩,⟨(R u32 Z794 32),Z1799,(R Z2698 u124 124),Z3947⟩⟩,⟨⟨⟨Z162,Z4125,Z162,Z162⟩,(R u85 Z1066 85),Z2016,(R u121 Z2938 121)⟩,⟨Z473,(R u121 Z1268 121),Z2258,Z3359⟩,⟨Z616,(R u32 Z1620 32),(R u121 Z2516 121),Z3811⟩,⟨Z896,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2768,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4023 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,Z1849,Z2790⟩,⟨⟨Z175,Z4131,Z175,Z175⟩,(R u21 Z1077 21),Z2022,(R u121 Z2943 121)⟩,⟨Z479,Z1305,Z2276,Z3417⟩,⟨Z651,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2560,Z3821⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z945 27),(R u37 Z1879 37),(R Z2830 u63 63)⟩,⟨⟨Z293,Z4155,Z293,Z293⟩,(R u21 Z1132 21),Z2048,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z516,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R u46 Z2342 46),Z3522⟩,⟨Z705,Z1728,Z2610,Z3906⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4090,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u46 (R u37 Z1907 37) 46),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z401,(R u32 Z1187 32),(R u57 Z2074 57),(R Z3210 u110 110)⟩,⟨(R (R Z559 u79 79) u91 91),(R u85 Z1493 85),(R u15 Z2400 15),Z3642⟩,⟨(R u15 Z782 15),Z1773,Z2677,(R Z3929 u106 106)⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,Z1039,(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨(R u65 Z450 65),Z1221,Z2201,Z3318⟩,⟨Z597,Z1532,Z2479,Z3745⟩,⟨Z816,Z1811,(R u37 (R u21 Z2719 21) 37),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4027,(R u1 Z16 1),(R u1 Z16 1)⟩,Z920,Z1854,Z2794⟩,⟨⟨Z181,Z4136,Z181,Z181⟩,(R u21 Z1083 21),Z2029,(R u121 Z2979 121)⟩,⟨Z486,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3488⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4048,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R u101 Z1889 101),Z2839⟩,⟨(R Z323 u5 5),(R (R Z1154 u31 31) u151 151),Z2052,(R u46 Z3166 46)⟩,⟨(R u27 Z520 27),Z1434,(R u46 Z2346 46),Z3547⟩,⟨(R Z721 u110 110),Z1734,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1019,(R u46 (R u37 Z1913 37) 46),Z2888⟩,⟨Z405,(R u32 Z1193 32),(R Z2112 u106 106),(R u127 Z3258 127)⟩,⟨Z565,(R u32 Z1504 32),Z2413,Z3651⟩,⟨(R u15 Z786 15),Z1784,Z2685,Z3933⟩⟩,⟨⟨⟨Z155,(R Z4116 u106 106),Z155,Z155⟩,(R u21 Z1046 21),(R u101 Z1986 101),(R u121 Z2931 121)⟩,⟨Z462,(R Z1232 u96 96),Z2218,Z3323⟩,⟨Z607,Z1544,(R Z2484 u110 110),Z3752⟩,⟨(R (R Z827 u79 79) u96 96),Z1818,(R u101 (R u85 Z2745 85) 101),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,Z925,Z1867,Z2798⟩,⟨⟨Z186,Z4143,Z186,Z186⟩,(R u85 Z1107 85),Z2034,(R u121 Z3039 121)⟩,⟨Z497,Z1328,(R u46 Z2330 46),Z3496⟩,⟨Z683,(R u101 (R u65 Z1698 65) 101),Z2580,Z3871⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4082 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z985 u81 81),(R u101 Z1894 101),(R u127 Z2849 127)⟩,⟨Z353,(R u85 Z1159 85),Z2056,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z525 15),Z1447,(R u46 Z2354 46),Z3604⟩,⟨(R u15 Z731 15),Z1754,Z2628,Z3914⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1028,(R u101 Z1937 101),Z2907⟩,⟨(R u1 Z420 1),(R u32 Z1199 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 Z3262 127)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1512 32),(R u127 Z2425 127),Z3666⟩,⟨Z790,Z1791,(R Z2694 u124 124),Z3938⟩⟩,⟨⟨⟨Z159,(R Z4120 u106 106),Z159,Z159⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨Z470,(R u57 Z1245 57),Z2222,Z3351⟩,⟨Z613,(R Z1548 u96 96),Z2488,Z3773⟩,⟨(R u21 (R u1 Z849 1) 21),Z1831,Z2765,(R Z3995 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4039 u106 106),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z932 u81 81),(R u37 Z1873 37),Z2806⟩,⟨⟨Z284,Z4149,Z284,Z284⟩,(R u85 Z1112 85),Z2044,(R Z3129 u63 63)⟩,⟨(R Z509 u106 106),Z1338,(R u46 Z2336 46),Z3506⟩,⟨Z698,Z1723,Z2591,Z3900⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,Z992,(R u101 Z1901 101),Z2859⟩,⟨Z372,(R u85 Z1169 85),Z2060,Z3206⟩,⟨(R u27 (R u15 Z531 15) 27),(R u85 Z1475 85),Z2387,Z3635⟩,⟨Z777,Z1765,Z2645,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1034,Z1958,Z2911⟩,⟨(R u65 Z443 65),Z1205,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3298 127)⟩,⟨Z592,(R u32 Z1516 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z795,Z1800,(R Z2699 u124 124),Z3948⟩⟩,⟨⟨⟨Z163,Z4126,Z163,Z163⟩,(R u85 Z1068 85),Z2017,(R u121 Z2939 121)⟩,⟨Z474,(R u121 Z1271 121),Z2267,Z3384⟩,⟨Z617,(R (R u32 (R (R Z1627 u28 28) u31 31) 32) u160 160),(R Z2537 u81 81),Z3813⟩,⟨Z897,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2771,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4024,(R u1 Z7 1),(R u1 Z7 1)⟩,Z904,Z1850,Z2791⟩,⟨⟨Z176,Z4133,Z176,Z176⟩,(R u21 Z1078 21),Z2023,(R u121 Z2944 121)⟩,⟨Z480,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u46 (R u37 Z2278 37) 46),Z3418⟩,⟨Z654,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z954 27),(R u37 Z1880 37),(R Z2832 u63 63)⟩,⟨⟨(R Z296 u69 69),Z4158,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),Z2049,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u15 Z517 15),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R u46 Z2343 46),Z3524⟩,⟨Z709,Z1729,Z2613,(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z402,Z1189,(R u121 Z2102 121),(R u127 Z3245 127)⟩,⟨(R (R Z561 u79 79) u91 91),Z1500,(R Z2403 u63 63),Z3644⟩,⟨(R u32 (R u15 Z783 15) 32),Z1774,Z2679,Z3930⟩⟩,⟨⟨⟨Z149,Z4112,Z149,Z149⟩,Z1040,(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨Z455,Z1227,Z2207,Z3319⟩,⟨Z601,Z1533,Z2480,Z3746⟩,⟨Z818,Z1813,(R u37 (R u21 Z2720 21) 37),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,Z1860,Z2795⟩,⟨⟨Z182,Z4137,Z182,Z182⟩,(R u21 Z1085 21),Z2030,(R u121 Z2981 121)⟩,⟨Z488,Z1315,(R u101 Z2320 101),Z3489⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1677 1) 37),Z2568,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4079,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u101 Z1890 101),(R u127 Z2840 127)⟩,⟨Z332,(R u85 Z1156 85),Z2053,Z3167⟩,⟨Z521,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u46 Z2347 46),Z3551⟩,⟨(R Z722 u110 110),Z1735,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4095,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1020,(R u101 Z1932 101),Z2892⟩,⟨Z406,Z1195,(R u46 Z2122 46),(R u127 Z3259 127)⟩,⟨Z566,Z1506,(R u127 Z2414 127),Z3661⟩,⟨(R u32 (R u15 Z787 15) 32),Z1785,Z2686,Z3934⟩⟩,⟨⟨⟨Z156,(R Z4117 u106 106),Z156,Z156⟩,(R u21 Z1050 21),(R u101 Z1987 101),(R u121 Z2932 121)⟩,⟨Z463,Z1235,Z2219,Z3325⟩,⟨Z608,Z1545,(R Z2485 u110 110),Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),Z1819,(R u101 (R u85 Z2746 85) 101),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z927,Z1868,Z2802⟩,⟨⟨Z187,Z4144,Z187,Z187⟩,(R u85 Z1108 85),Z2035,Z3105⟩,⟨Z499,Z1335,(R u46 Z2332 46),Z3500⟩,⟨(R u46 Z684 46),(R u101 (R u65 Z1703 65) 101),Z2588,Z3872⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z988 u81 81) u91 91),(R u101 Z1895 101),(R u127 Z2850 127)⟩,⟨Z359,(R u85 Z1166 85),Z2057,Z3197⟩,⟨(R u27 Z528 27),(R u21 Z1452 21),Z2382,Z3613⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),Z1757,Z2641,Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4103 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1030,(R u101 Z1938 101),Z2908⟩,⟨(R Z429 u137 137),(R u32 Z1200 32),Z2170,(R u127 Z3263 127)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1513 32),Z2435,Z3668⟩,⟨(R u32 Z791 32),Z1796,(R Z2695 u124 124),Z3943⟩⟩,⟨⟨⟨Z160,(R Z4122 u106 106),Z160,Z160⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨Z471,(R u57 (R u27 Z1248 27) 57),Z2254,Z3352⟩,⟨Z614,(R Z1550 u96 96),(R u57 Z2490 57),Z3774⟩,⟨Z883,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2766,Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,Z936,(R u37 Z1874 37),Z2812⟩,⟨⟨Z287,Z4150,Z287,Z287⟩,Z1128,Z2045,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z512,Z1339,(R u46 Z2339 46),Z3517⟩,⟨Z699,Z1724,Z2592,Z3901⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,Z995,(R u101 (R Z1904 u69 69) 101),Z2862⟩,⟨(R Z379 u136 136),(R u85 Z1170 85),Z2064,(R Z3207 u110 110)⟩,⟨(R u27 Z532 27),(R u85 Z1481 85),(R u15 Z2389 15),Z3637⟩,⟨(R u15 Z778 15),Z1770,Z2646,Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4107,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1036,(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨(R u65 Z446 65),Z1214,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3304⟩,⟨Z594,Z1518,Z2467,Z3691⟩,⟨(R u32 Z796 32),Z1801,Z2700,Z3949⟩⟩,⟨⟨⟨Z164,Z4127,Z164,Z164⟩,(R u85 Z1073 85),Z2018,(R u121 Z2940 121)⟩,⟨Z475,(R u121 Z1280 121),(R (R Z2270 u106 106) u124 124),Z3412⟩,⟨Z618,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2541,Z3816⟩,⟨Z898,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2776,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4025,(R u1 Z9 1),(R u1 Z9 1)⟩,Z906,Z1851,Z2792⟩,⟨⟨Z178,Z4134,Z178,Z178⟩,(R u21 Z1080 21),Z2025,(R u121 Z2945 121)⟩,⟨Z481,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u46 (R u37 Z2281 37) 46),Z3420⟩,⟨(R (R Z665 u69 69) u79 79),Z1659,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z956 27),(R u37 Z1882 37),(R u127 Z2837 127)⟩,⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),Z2050,(R u121 Z3150 121)⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u46 Z2344 46),Z3525⟩,⟨(R Z719 u110 110),Z1730,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u46 (R u37 Z1910 37) 46),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z403,(R u32 Z1190 32),(R u121 Z2106 121),(R u127 Z3246 127)⟩,⟨(R (R Z563 u79 79) u91 91),(R u32 Z1501 32),Z2409,Z3645⟩,⟨(R u15 Z784 15),Z1775,Z2680,Z3931⟩⟩,⟨⟨⟨Z150,(R Z4114 u106 106),Z150,Z150⟩,Z1041,(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z459,(R Z1229 u96 96),Z2214,Z3321⟩,⟨Z602,Z1536,(R Z2482 u110 110),Z3747⟩,⟨Z821,Z1814,(R u101 (R u85 Z2736 85) 101),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,Z1865,Z2796⟩,⟨⟨Z184,Z4139,Z184,Z184⟩,(R u85 Z1104 85),Z2031,(R u127 (R u121 Z3036 121) 127)⟩,⟨Z491,Z1316,(R u101 Z2322 101),Z3491⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),Z2573,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,Z972,(R u101 Z1891 101),(R u127 Z2841 127)⟩,⟨Z333,(R u85 Z1157 85),Z2054,(R u46 Z3168 46)⟩,⟨(R u27 Z522 27),(R (R (R Z1443 u91 91) u96 96) u124 124),(R u46 Z2348 46),Z3602⟩,⟨(R Z723 u110 110),Z1750,Z2626,Z3912⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1022,(R u101 Z1934 101),Z2903⟩,⟨(R u1 Z408 1),(R u32 Z1196 32),(R u46 Z2124 46),(R u127 Z3260 127)⟩,⟨Z570,Z1507,(R u127 Z2416 127),Z3663⟩,⟨Z788,Z1787,Z2689,Z3935⟩⟩,⟨⟨⟨Z157,(R Z4118 u106 106),Z157,Z157⟩,(R u21 Z1052 21),(R u101 Z1995 101),(R u121 Z2933 121)⟩,⟨Z466,(R u57 (R u27 Z1239 27) 57),Z2220,Z3327⟩,⟨Z611,Z1546,Z2486,Z3765⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,Z2753,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,Z1869,Z2803⟩,⟨⟨Z190,Z4146,Z190,Z190⟩,(R u85 Z1109 85),Z2042,(R u57 Z3112 57)⟩,⟨Z502,Z1336,(R u46 Z2333 46),Z3501⟩,⟨(R u46 Z687 46),(R u101 (R u65 Z1704 65) 101),Z2589,Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R u101 Z1896 101),(R u127 Z2852 127)⟩,⟨Z363,(R u85 Z1167 85),Z2058,Z3199⟩,⟨(R u27 (R u15 Z529 15) 27),(R u21 Z1456 21),Z2383,Z3632⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),(R Z1760 u106 106),Z2642,Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1031,(R u101 Z1941 101),Z2909⟩,⟨(R u65 Z434 65),Z1201,Z2188,(R u127 Z3292 127)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1514 32),(R u46 Z2437 46),Z3670⟩,⟨(R u32 Z793 32),Z1797,(R Z2697 u124 124),Z3944⟩⟩,⟨⟨⟨Z161,Z4124,Z161,Z161⟩,(R u85 Z1064 85),Z2011,(R u121 Z2937 121)⟩,⟨Z472,(R u57 (R u27 Z1251 27) 57),Z2256,Z3353⟩,⟨Z615,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2511,Z3810⟩,⟨Z894,(R (R Z1840 u44 44) u164 164),Z2767,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z941 27),(R u37 Z1876 37),Z2813⟩,⟨⟨Z288,Z4152,Z288,Z288⟩,Z1129,Z2046,(R u121 Z3137 121)⟩,⟨(R u15 Z513 15),Z1340,(R u46 Z2340 46),Z3519⟩,⟨Z700,Z1726,Z2593,Z3904⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4088,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1001,Z1905,Z2863⟩,⟨Z388,(R u85 Z1171 85),(R u57 Z2067 57),(R Z3208 u110 110)⟩,⟨Z542,(R u85 Z1482 85),(R u15 Z2391 15),Z3639⟩,⟨(R u32 (R u15 Z780 15) 32),Z1771,Z2674,Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨(R u65 Z447 65),Z1215,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3316 u96 96) u124 124)⟩,⟨Z595,Z1519,Z2468,Z3694⟩,⟨(R u32 Z797 32),Z1808,(R u37 (R u21 Z2710 21) 37),(R Z3950 u106 106)⟩⟩,⟨⟨⟨Z172,Z4128,Z172,Z172⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2019,(R u121 Z2941 121)⟩,⟨Z477,Z1288,(R (R Z2273 u106 106) u124 124),Z3413⟩,⟨(R Z643 u5 5),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2548,Z3817⟩,⟨Z899,Z1845,Z2777,Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
