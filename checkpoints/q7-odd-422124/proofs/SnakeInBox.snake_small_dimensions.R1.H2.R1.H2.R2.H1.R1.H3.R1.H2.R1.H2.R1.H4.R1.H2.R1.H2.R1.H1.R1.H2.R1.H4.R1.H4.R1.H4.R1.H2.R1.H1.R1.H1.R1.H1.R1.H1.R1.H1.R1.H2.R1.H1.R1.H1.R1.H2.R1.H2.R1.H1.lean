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
private def s2080943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 97926681115943859833552900) (lf 486445941139210276)) (node (node (lf 79791760533807327459983364) (lf 98966247473176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 876603) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 10182836929063844724740) (lf 15772057652) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 11879653521) (lf 15101206729) (lf 16980598971)) (node (node (lf 88521223397525) (lf 16912449643) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311925) (lf 139103322218653) (lf 3277079))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 56630687883271) (lf 131407277777095)) (node (node (lf 7379454313395251101828) (lf 12886179904) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 7315497029) (lf 16040911055)) (node (node (lf 10268893331) (lf 1597524) (lf 10268893331) (lf 10268893331)) (lf 33538661834773) (lf 64877494984774) (lf 9445872513900345131228)) (node (lf 999887088542466190) (lf 139101174472877) (lf 15101321431) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (lf 26940786663433) (lf 44535120453701) (lf 7047258153)) (node (node (lf 13892968591) (lf 1597475) (lf 13892968591) (lf 13892968591)) (lf 7449468967) (lf 6375989319) (lf 1153052362061512880)) (node (node (lf 18143619768341) (lf 117661166649416) (lf 18143619768341) (lf 18143619768341)) (lf 12349489302) (lf 123709622395033) (lf 17248821441)) (node (lf 12953329821) (lf 35738356260897) (lf 53332555735073) (lf 3227955))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 128105521160359) (lf 119310502109321) (lf 909419)) (node (node (lf 3422724115) (lf 123156577386536) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 53331750412305) (lf 1859763)) (node (node (lf 119309428072601) (lf 126458199326806) (lf 119309428072601) (lf 119309428072601)) (lf 4228358203) (lf 9224371956933029675162) (lf 3211529)) (node (lf 123708011454617) (lf 581699) (lf 9445746396616225063072) (lf 3350935)))) (node (node (node (node (lf 286727) (lf 3211601) (lf 286727) (lf 286727)) (lf 125906229469349) (lf 125907840311429) (lf 8707908163813707907236)) (node (node (lf 92919001325703) (lf 109961363914776) (lf 92919001325703) (lf 92919001325703)) (lf 1925293) (lf 1925325) (lf 130307497500845)) (node (node (lf 99516339626131) (lf 109964048269376) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 8265082710607389065360) (lf 2072701)) (node (lf 103914654638221) (lf 11658900736126696767532) (lf 1135030266232520860) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (lf 10847144907794593103878) (lf 127007486189767) (lf 1071984270166999238)) (node (node (lf 95118293082253) (lf 1278036) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 15906513101) (lf 16040960209)) (node (node (lf 14429659287) (lf 15033983072) (lf 14429659287) (lf 14429659287)) (lf 32988906012692) (lf 122610110881991) (lf 9335178535360133824700)) (node (lf 122056126677134) (lf 139100905971869) (lf 1843423) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (lf 468400752277372964) (lf 57729259970569) (lf 128108608659657)) (node (node (lf 1771031555610981269512) (lf 15033172003) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11879702695) (lf 6375989263) (lf 1007715)) (node (node (lf 17593863946260) (lf 13422649416) (lf 17593863946260) (lf 17593863946260)) (lf 12953526453) (lf 123159866572952) (lf 17248821441)) (node (lf 15100813465) (lf 35738289143840) (lf 53332622835744) (lf 3178813))) (node (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 1958123)) (node (node (lf 10403111059) (lf 15771959336) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 12396576851988690042896) (lf 16980549813)) (node (node (lf 7969822190145161576596) (lf 125359358771296) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8254906427) (lf 68725718605909) (lf 3178765)) (node (lf 811043) (lf 1728707) (lf 15504023779) (lf 3260741)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342673) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 1630279) (lf 1892455)) (node (node (lf 110510650499205) (lf 125354526933016) (lf 110510650499205) (lf 110510650499205)) (lf 128655344124076) (lf 1794243) (lf 1648378493627318350)) (node (node (lf 99516339626117) (lf 125357211287616) (lf 99516339626117) (lf 99516339626117)) (lf 1482931) (lf 981902380672499858) (lf 68726792364093)) (node (lf 8117288054694580748428) (lf 139101174472891) (lf 53332690034775) (lf 3178789))) (node (node (node (lf 2508919334607006007301) (lf 3309923) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15503532199) (lf 127008023109831) (lf 1071983720075411622)) (node (node (lf 112711552835717) (lf 15436316774) (lf 112711552835717) (lf 112711552835717)) (lf 15906218125) (lf 15906611405) (lf 17248936113)) (node (node (lf 1237139) (lf 15436636262) (lf 1237139) (lf 1237139)) (lf 6936804533563976614036) (lf 999917878962176198) (lf 17181917406)) (node (lf 53330676293657) (lf 9298023808194401632412) (lf 14967038159) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 468418346611163144) (lf 128108608430249)) (node (node (lf 6493974569610265067656) (lf 16912449571) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 14966972615) (lf 2056437)) (node (node (lf 88520954929301) (lf 15033172052) (lf 88520954929301) (lf 88520954929301)) (lf 12953526425) (lf 8255168603) (lf 3227907)) (node (lf 88521223381137) (lf 869298094524989600) (lf 123709890961569) (lf 3309885))) (node (node (node (lf 40134925950983) (lf 125353990062096) (lf 40134925950983) (lf 40134925950983)) (lf 385069) (lf 647245) (lf 68726792429645)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 11879702673) (lf 15101206735) (lf 974935)) (node (node (lf 155037179535378) (lf 138553498501216) (lf 155037179535378) (lf 155037179535378)) (lf 12685107355) (lf 68725718556749) (lf 3195157)) (node (lf 29139809902597) (lf 55530505183301) (lf 59930162520101) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (lf 1026919682362613892) (lf 47833655336967) (lf 4058752127208773959718)) (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 5436448837) (lf 16040911023)) (node (node (lf 47830433718279) (lf 138551351017536) (lf 47830433718279) (lf 47830433718279)) (lf 1466515) (lf 5704810516) (lf 563017030879117372)) (node (lf 10805797015) (lf 106115557138605) (lf 123710025195735) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 8486430125394151096454) (lf 7047274569)) (node (node (lf 113809185431687) (lf 11274616867) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 1695823) (lf 1153052362330144976)) (node (node (lf 14429642887) (lf 1925315) (lf 14429642887) (lf 14429642887)) (lf 9002857884217955877012) (lf 999917328870719638) (lf 17249050849)) (node (lf 1297089473536073752) (lf 1432179870104240174) (lf 1843297) (lf 3260721))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 101716705222823) (lf 110514274869385) (lf 15638012073)) (node (node (lf 7674638256168252850312) (lf 13087604776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189333009) (lf 16040714383) (lf 2056419)) (node (node (lf 88520954912905) (lf 1925204) (lf 88520954912905) (lf 88520954912905)) (lf 101716973658265) (lf 16846135515) (lf 3318163)) (node (lf 123705863938193) (lf 1153027619828400288) (lf 8302034753247350751392) (lf 3244351))) (node (node (node (lf 22541666230281) (lf 138548129792016) (lf 22541666230281) (lf 22541666230281)) (lf 385059) (lf 745551) (lf 16980484325)) (node (node (lf 29138736029701) (lf 123157382692916) (lf 29138736029701) (lf 29138736029701)) (lf 12953460909) (lf 114912724066449) (lf 8389615675)) (node (node (lf 102814874558611) (lf 138553766936676) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026805) (lf 123709890977949) (lf 3326229)) (node (lf 55528894275589) (lf 55531042086981) (lf 59930162274341) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (lf 95119098552453) (lf 125907840344261) (lf 130307497435301)) (node (node (lf 79791760605864921497911300) (lf 105563317338136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318609442) (lf 1695949) (lf 15906480301)) (node (node (lf 10182981059645083369476) (lf 138550545711156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12953460881) (lf 123709085524113) (lf 2056411)) (node (node (lf 86322065875085) (lf 16913358972) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311917) (lf 139103053652125) (lf 3293463))) (node (node (node (lf 1409359877) (lf 3244383) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 98530627489893313900199942) (lf 131407277777063)) (node (node (lf 1207006484530044932) (lf 1278019) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12685025453) (lf 7315628109) (lf 16040911023)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 51682885550102) (lf 9445872513900345131196)) (node (lf 122056529363094) (lf 139101174472861) (lf 15101321431) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786647049) (lf 40136939708425) (lf 57731139051561)) (node (node (lf 927837190414786694) (lf 13422362659) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243471) (lf 7449731143) (lf 1153051262549885104)) (node (node (lf 13745439023113) (lf 123158724870216) (lf 13745439023113) (lf 13745439023113)) (lf 101167016493206) (lf 123159866687688) (lf 17249050849)) (node (lf 15100813469) (lf 35738221944865) (lf 53332622934096) (lf 3277107))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 101716705222821) (lf 119311039013001) (lf 876643)) (node (node (lf 3422740499) (lf 125355600674856) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 53331750395977) (lf 1728691)) (node (node (lf 119309428007049) (lf 14362173526) (lf 119309428007049) (lf 119309428007049)) (lf 4094124083) (lf 1810525) (lf 3227913)) (node (lf 303139) (lf 811075) (lf 1859683) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (lf 125905424130181) (lf 918844288368394372) (lf 9003056068993060733092)) (node (node (lf 110511187370119) (lf 10201235480) (lf 110511187370119) (lf 110511187370119)) (lf 1532079) (lf 1695939) (lf 139104127393965)) (node (node (lf 86321931657349) (lf 12885590080) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 14698602707) (lf 68727732019293)) (node (lf 121508719730837) (lf 11658900734477227950124) (lf 1135028616763637916) (lf 3244321))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (lf 11745435815) (lf 127008023060679) (lf 1071984270166999206)) (node (node (lf 112710479126669) (lf 14362574934) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 14832738501) (lf 16040960177)) (node (node (lf 10268893319) (lf 15301640259) (lf 10268893319) (lf 10268893319)) (lf 29140413874196) (lf 122610110881943) (lf 9445872510601273245884)) (node (lf 1318945) (lf 139100905906333) (lf 14967070935) (lf 3195179))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (lf 468396903785332744) (lf 468418346611163204) (lf 128108608659625)) (node (node (lf 2951623176328392572936) (lf 15301640227) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040468655) (lf 14027448519) (lf 1007667)) (node (node (lf 13745371906056) (lf 15772221512) (lf 13745371906056) (lf 13745371906056)) (lf 12416622761) (lf 1794139) (lf 3162371)) (node (lf 12953329809) (lf 35738289045536) (lf 53332488618016) (lf 3195197))) (node (node (node (lf 22541129293831) (lf 9664364560) (lf 22541129293831) (lf 22541129293831)) (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 1925347)) (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (lf 11879702697) (lf 12396644407632502292496) (lf 16443547829)) (node (node (lf 7969822186296669536392) (lf 126458870415456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840795) (lf 53332555767885) (lf 3244301)) (node (lf 1351717) (lf 1859779) (lf 1053968771944571074) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 47834058006599) (lf 56631493189671)) (node (node (lf 92919001325701) (lf 126454038577176) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 1925339) (lf 1648378493627121710)) (node (node (lf 810733704834072708) (lf 126456722931776) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550840499) (lf 51132995510293) (lf 68727664902236)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 53332690001999) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (lf 11745419399) (lf 118211393151111) (lf 1908841)) (node (node (lf 112711552966797) (lf 1278059) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 14832738445) (lf 17248919761)) (node (node (lf 14429642899) (lf 876611) (lf 14429642899) (lf 14429642899)) (lf 9002857885867424759972) (lf 999917878962176150) (lf 17181819102)) (node (lf 53330676293649) (lf 9298010295745849426076) (lf 14967038159) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3277179) (lf 4765048839) (lf 4765048839)) (lf 101716168335525) (lf 468418346611146760) (lf 15638241481)) (node (node (lf 7674566190327676371080) (lf 98967321215016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1071953480082833550) (lf 16040714439) (lf 2007267)) (node (node (lf 119307280507029) (lf 15301640276) (lf 119307280507029) (lf 119307280507029)) (lf 12416524441) (lf 549490837760466970) (lf 3252619)) (node (lf 106113677893785) (lf 1153027620096901296) (lf 141302345474257) (lf 3326269))) (node (node (node (lf 22541666164741) (lf 126453501706256) (lf 22541666164741) (lf 22541666164741)) (lf 368675) (lf 745549) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 109963242962996) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 14027448465) (lf 7986798679)) (node (node (lf 10537361555) (lf 126459138850916) (lf 10537361555) (lf 10537361555)) (lf 16845873339) (lf 12839492374438441861196) (lf 3227925)) (node (lf 55528894308389) (lf 55531042054213) (lf 55531981545509) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3293533) (lf 1597575) (lf 1597575)) (lf 1026919682631049348) (lf 56629748359175) (lf 4353900032388126785574)) (node (node (lf 110511187435657) (lf 1277987) (lf 110511187435657) (lf 110511187435657)) (lf 4094009381) (lf 6241787981) (lf 1958095)) (node (node (lf 1252013892092182534) (lf 13422362691) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12550824083) (lf 50583239688212) (lf 68726725247036)) (node (lf 14966595735) (lf 106115557138589) (lf 15101321435) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 8486466154191170060422) (lf 7047274537)) (node (node (lf 11745239183) (lf 12080021539) (lf 11745239183) (lf 11745239183)) (lf 7449485359) (lf 5436465223) (lf 1153052362330144944)) (node (node (lf 1761431) (lf 16912449603) (lf 1761431) (lf 1761431)) (lf 9002857885867424645268) (lf 123709622509769) (lf 17249050817)) (node (lf 1297089473536073744) (lf 174826644299822) (lf 53332690051153) (lf 3309873))) (node (node (node (lf 13355786375) (lf 10470162448) (lf 13355786375) (lf 13355786375)) (lf 97318121824393) (lf 119311039013063) (lf 1049465172316979368)) (node (node (lf 7674638256168252833928) (lf 109962437656616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 8781650092566125265038) (lf 2056403)) (node (node (lf 101715631349909) (lf 16912449620) (lf 101715631349909) (lf 101715631349909)) (lf 106115288604825) (lf 14832853147) (lf 3326211)) (node (lf 123708011454621) (lf 9445602263833815416992) (lf 9445746397716005191840) (lf 3277119))) (node (node (node (lf 40133852274697) (lf 10470227992) (lf 40133852274697) (lf 40133852274697)) (lf 483375) (lf 876623) (lf 15906676941)) (node (node (lf 46730922074117) (lf 125356405981236) (lf 46730922074117) (lf 46730922074117)) (lf 11879686289) (lf 15101206733) (lf 13946297033705294348346)) (node (node (lf 120407060603027) (lf 15435915366) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311931) (lf 139103053766813) (lf 3162391)) (node (lf 88253503491431971867082756) (lf 55531042021381) (lf 486445941139456068) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (lf 125905692598437) (lf 112713432342661) (lf 9003074085041039229124)) (node (node (lf 84122371432583) (lf 10201096216) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 1679555) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 14027399313) (lf 2056379)) (node (lf 121506572230805) (lf 68723570810925) (lf 1135030266232520908) (lf 3326231))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (lf 10846892702916925472774) (lf 98531217785703672605851654) (lf 128108608413863)) (node (node (lf 86321394720901) (lf 1597596) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 14027432133) (lf 16040714415)) (node (node (lf 10268893319) (lf 14362894422) (lf 10268893319) (lf 10268893319)) (lf 33538661720085) (lf 64877494984726) (lf 9445872513900345000124)) (node (lf 122056529363086) (lf 103915996946589) (lf 15101321423) (lf 3309863))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 57727649128485) (lf 57729259986953) (lf 7047028777)) (node (node (lf 1187857) (lf 688163) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 5302181903) (lf 1007735)) (node (node (lf 18143619768329) (lf 125357748158536) (lf 18143619768329) (lf 18143619768329)) (lf 12349390998) (lf 123159866687640) (lf 17249050817)) (node (lf 10805780625) (lf 292768064666468384) (lf 436900847076114464) (lf 3309875))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (lf 97318121808009) (lf 8560262142083443769540) (lf 1007723)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 11215841098488869093392) (lf 53331750395921) (lf 1126034062429536434)) (node (node (lf 6789122479188201341064) (lf 15772336214) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8254890043) (lf 53332555817045) (lf 3293449)) (node (lf 319523) (lf 1614019) (lf 6913040483) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (lf 99517413499013) (lf 1026930679425286276) (lf 9003074083391570215076)) (node (node (lf 110512261111943) (lf 117657945423896) (lf 110512261111943) (lf 110512261111943)) (lf 1925295) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 14430134419) (lf 68727732019261)) (node (lf 121508719730829) (lf 106115557187765) (lf 1135030266232406172) (lf 3293473))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 118210990497927) (lf 1044962122311188646)) (node (node (lf 95118293049477) (lf 15033663584) (lf 95118293049477) (lf 95118293049477)) (lf 15906218149) (lf 15906480325) (lf 17248936169)) (node (node (lf 118207768879239) (lf 15302418532) (lf 118207768879239) (lf 118207768879239)) (lf 32988905898004) (lf 119311441649815) (lf 140754267521246)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 14967070935) (lf 3244331))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (lf 468400752277372936) (lf 360328107062231048) (lf 15638257865)) (node (node (lf 2951695233922430500872) (lf 15435874339) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11745419407) (lf 14966989007) (lf 811059)) (node (node (lf 17593863946248) (lf 138551887888456) (lf 17593863946248) (lf 17593863946248)) (lf 12416622745) (lf 6376104027) (lf 3187075)) (node (lf 15100813457) (lf 35738154827808) (lf 123709890961617) (lf 3244349))) (node (node (node (lf 22541666164743) (lf 117657408552976) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 2056427)) (node (node (lf 14161240211) (lf 105565196386356) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 123709085573321) (lf 138554908639412)) (node (node (lf 7969822190145161576584) (lf 15033262176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4501284810151336230938) (lf 68725987057749) (lf 3260685)) (node (lf 29140078370853) (lf 1613893) (lf 1876069) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 1204357) (lf 1204357)) (lf 810742502202318980) (lf 56630151028807) (lf 4353927054535982596166)) (node (node (lf 110511187370117) (lf 10201423896) (lf 110511187370117) (lf 110511187370117)) (lf 3288703013) (lf 1053962173398220994) (lf 1958119)) (node (node (lf 1237015) (lf 12885778496) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 6174711876) (lf 68727664902204)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 1576312652513886286) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 15503581351) (lf 127008023044231) (lf 7047274597)) (node (node (lf 918828891648401540) (lf 1925276) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 15906480269) (lf 17248886961)) (node (node (lf 14429642899) (lf 1925187) (lf 14429642899) (lf 14429642899)) (lf 9002857885867424759956) (lf 972895731106496662) (lf 16779165918)) (node (lf 1297071879269580816) (lf 1432179870104240174) (lf 1827031) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3309947) (lf 9597689991) (lf 9597689991)) (lf 92919941079177) (lf 114912455614661) (lf 15638241449)) (node (node (lf 7674638247921714299016) (lf 105564391079976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 13893165199) (lf 2007251)) (node (node (lf 119307817394327) (lf 15435874388) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703145) (lf 14967087323) (lf 3260675)) (node (lf 123705863938201) (lf 1153027620096901280) (lf 123709890896033) (lf 3162431))) (node (node (node (lf 40133852209157) (lf 9664552976) (lf 40133852209157) (lf 40133852209157)) (lf 483373) (lf 876621) (lf 13429720636300764741676)) (node (node (lf 46730922074131) (lf 12080283700) (lf 46730922074131) (lf 46730922074131)) (lf 11879686313) (lf 123709085556937) (lf 2056315)) (node (node (lf 12550643867) (lf 15301697636) (lf 12550643867) (lf 12550643867)) (lf 1126003273486450842) (lf 12839492372788973043788) (lf 3277077)) (node (lf 55528088969221) (lf 46734143692805) (lf 59930430971973) (lf 3260743)))) (node (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 56630687948871) (lf 4353927054535982366758)) (node (node (lf 110512261177481) (lf 11275567144) (lf 110512261177481) (lf 110512261177481)) (lf 7315234853) (lf 7315529805) (lf 1958063)) (node (node (lf 1252047976952643590) (lf 13423370312) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1482805) (lf 1761367) (lf 141304224768189)) (node (lf 14966546575) (lf 139101174472885) (lf 15101321435) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 8486466157489704943750) (lf 57731273269289)) (node (node (lf 13892722831) (lf 12885426211) (lf 13892722831) (lf 13892722831)) (lf 4228243495) (lf 6376005711) (lf 1071986469257216176)) (node (node (lf 14429642887) (lf 16913031292) (lf 14429642887) (lf 14429642887)) (lf 12013854871) (lf 123709622509721) (lf 2105569)) (node (lf 10805813401) (lf 174826577149998) (lf 53332690051105) (lf 3162419))) (node (node (node (lf 11208351879) (lf 9663963152) (lf 11208351879) (lf 11208351879)) (lf 128104984289447) (lf 128106595147913) (lf 1925227)) (node (node (lf 1204243) (lf 11274977320) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 1712209) (lf 2056371)) (node (node (lf 101715094446217) (lf 123159664394326) (lf 101715094446217) (lf 101715094446217)) (lf 864792845361676440) (lf 14967070931) (lf 3350935)) (node (lf 106113677861009) (lf 1597507) (lf 9445746397716005126304) (lf 3309887))) (node (node (node (lf 40134926016521) (lf 10200834072) (lf 40134926016521) (lf 40134926016521)) (lf 876591) (lf 745539) (lf 15906676909)) (node (node (lf 46732801155093) (lf 126455917625396) (lf 46732801155093) (lf 46732801155093)) (lf 106114751733905) (lf 123709085556881) (lf 2072827)) (node (node (lf 12550627475) (lf 15772467302) (lf 12550627475) (lf 12550627475)) (lf 68723570860085) (lf 139103322218701) (lf 3211543)) (node (lf 88255274378863047984037892) (lf 97926090784102505085681668) (lf 486445941139456036) (lf 3195211))))) (node (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (lf 99517145063557) (lf 125907571875973) (lf 9003074085041039229092)) (node (node (lf 110510650499207) (lf 13087473688) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 1794253) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 15101206673) (lf 16846119099)) (node (lf 121506572230797) (lf 11658630518499585720364) (lf 1008927827197264028) (lf 3195163))) (node (node (node (lf 4630585349) (lf 3293535) (lf 4630585349) (lf 4630585349)) (lf 10847144904496058220550) (lf 118211393167559) (lf 131407143297191)) (node (node (lf 112709673787525) (lf 13423050824) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 14832771277) (lf 17248936173)) (node (node (lf 1253527) (lf 15033172035) (lf 1253527) (lf 1253527)) (lf 32988906012708) (lf 64877025083414) (lf 9445872513899808129212)) (node (lf 122056529330318) (lf 139100905971885) (lf 15101321423) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1543577607) (lf 1543577607)) (lf 216195324652584968) (lf 44535120437257) (lf 15638257893)) (node (node (lf 44533509398541) (lf 14362001443) (lf 44533509398541) (lf 44533509398541)) (lf 4058562945784431820814) (lf 7449862223) (lf 974899)) (node (node (lf 18143619751945) (lf 126457259802696) (lf 18143619751945) (lf 18143619751945)) (lf 11946737814) (lf 119311374549144) (lf 141304224555201)) (node (lf 12953329817) (lf 35738289143856) (lf 53332622934048) (lf 3326259))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 1941739)) (node (node (lf 14161191059) (lf 11275165736) (lf 14161191059) (lf 14161191059)) (lf 11215908654132681342992) (lf 53331750363153) (lf 16980549861)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228341811) (lf 68725987057755) (lf 3326217)) (node (lf 417827) (lf 1630403) (lf 106993846205060452603936802) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3293521) (lf 548883) (lf 548883)) (lf 125906229502117) (lf 1026932878448541828) (lf 9003074085041038983332)) (node (node (lf 84122371432581) (lf 123155503644696) (lf 84122371432581) (lf 84122371432581)) (lf 1925307) (lf 1925327) (lf 1957999)) (node (node (lf 99516071190661) (lf 123158187999296) (lf 99516071190661) (lf 99516071190661)) (lf 11289668610479358230546) (lf 14698569875) (lf 68727731888189)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 1826911) (lf 3326241))) (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (lf 11342766215) (lf 127007083520135) (lf 1071984270166769830)) (node (node (lf 112710479093893) (lf 15302099044) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 13758931085) (lf 17248936145)) (node (node (lf 14429659287) (lf 15435874371) (lf 14429659287) (lf 14429659287)) (lf 103916265447589) (lf 122609976533143) (lf 17181917422)) (node (lf 53328528744465) (lf 9298023808194401697964) (lf 1827035) (lf 3260715))) (node (node (node (lf 2617434119) (lf 3195259) (lf 2617434119) (lf 2617434119)) (lf 468400752277356552) (lf 468414498119122952) (lf 15638257833)) (node (node (lf 114910844559501) (lf 1925155) (lf 114910844559501) (lf 114910844559501)) (lf 16040452263) (lf 16040730831) (lf 67078128943154)) (node (node (lf 17593863929864) (lf 14362001492) (lf 17593863929864) (lf 17593863929864)) (lf 12953526441) (lf 8255152219) (lf 3195139)) (node (lf 15101075617) (lf 106115557171377) (lf 141302345474265) (lf 3277117))) (node (node (node (lf 40133852209159) (lf 123154966773776) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034107016) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460911) (lf 14027448521) (lf 974951)) (node (node (lf 7969822190145161560200) (lf 15772418144) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107379) (lf 68725987057741) (lf 3178773)) (node (lf 55528357437477) (lf 46734412161093) (lf 59930162520133) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 56630687899719) (lf 4353927054535982596134)) (node (node (lf 110512261111941) (lf 15771828248) (lf 110512261111941) (lf 110512261111941)) (lf 4094042157) (lf 1679437) (lf 16040911055)) (node (node (lf 47830433718291) (lf 15772155968) (lf 47830433718291) (lf 47830433718291)) (lf 1532083) (lf 6174711828) (lf 68727664771132)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 1576312102422495310) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (lf 15503515783) (lf 7896134315035445444742) (lf 57731273498697)) (node (node (lf 9731956871) (lf 16912711804) (lf 9731956871) (lf 9731956871)) (lf 3288719399) (lf 8707854109071898083468) (lf 17248690353)) (node (node (lf 1237127) (lf 1597547) (lf 1237127) (lf 1237127)) (lf 9002839869819446395028) (lf 999917878962077846) (lf 2105597)) (node (lf 1297089471455625232) (lf 174826644299834) (lf 1827023) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3342715) (lf 10134560903) (lf 10134560903)) (lf 128104447402149) (lf 119310502125765) (lf 128108474212521)) (node (node (lf 7674638256168252850316) (lf 11274838056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 16040845519) (lf 2007219)) (node (node (lf 101715094462601) (lf 876628) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703129) (lf 14832853203) (lf 3293443)) (node (lf 106113677893777) (lf 1153027620096835744) (lf 9445746397716005191888) (lf 3211583))) (node (node (node (lf 40134925950981) (lf 15771762704) (lf 40134925950981) (lf 40134925950981)) (lf 876589) (lf 647235) (lf 13429788191944845393964)) (node (node (lf 46732801122323) (lf 117659824472116) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 14027432137) (lf 8389615707)) (node (node (lf 14698127515) (lf 15772450916) (lf 14698127515) (lf 14698127515)) (lf 1548349) (lf 139103322218715) (lf 3293461)) (node (lf 55528894341157) (lf 55530236715013) (lf 57731139018789) (lf 3293511)))) (node (node (node (node (lf 106662426886276) (lf 3162463) (lf 106662426886276) (lf 106662426886276)) (lf 25841275035655) (lf 56630151012359) (lf 4353927053985891008550)) (node (node (lf 110512261243017) (lf 12080873524) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 6241755205) (lf 16040714415)) (node (node (lf 10268893331) (lf 688195) (lf 10268893331) (lf 10268893331)) (lf 33538661834789) (lf 52232641372183) (lf 141304224719069)) (node (lf 87971266216078) (lf 106115557073053) (lf 123710025162959) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 1646665) (lf 7047258185)) (node (node (lf 11745222791) (lf 548899) (lf 11745222791) (lf 11745222791)) (lf 3154436111) (lf 7449747535) (lf 1153052362329948336)) (node (node (lf 1253401) (lf 13422461000) (lf 1253401) (lf 1253401)) (lf 12349489318) (lf 119311441666201) (lf 2105537)) (node (lf 10805813393) (lf 1581121) (lf 53332689952801) (lf 3195187))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 101716168335497) (lf 114912455598217) (lf 893035)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 53331750412361) (lf 1859795)) (node (node (lf 119309428007061) (lf 125358687682646) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 14698569883) (lf 3178761)) (node (lf 123705863905425) (lf 565315) (lf 9445746397715736690848) (lf 3326271))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 483363) (lf 876635) (lf 16980484301)) (node (node (lf 46732801122309) (lf 12080472116) (lf 46732801122309) (lf 46732801122309)) (lf 12953460905) (lf 14027432081) (lf 16980599003)) (node (node (lf 981886983818403986) (lf 138553901154406) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 123709890863261) (lf 3227927)) (node (lf 88255274414894044026257412) (lf 97926681079912863791333380) (lf 468429893160960036) (lf 3244363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148237dc6650df5 0x164c2904985882e 0x1b5c19d4987883a 0xc441a043318662) (w 0x44410383308677 0x262e3a085e09313 0x1c9e39586d10e4d 0xcd2395c0fd0651)) (q (w 0x14c24c6c39b06ae 0x3f40a4498f8b62 0x1cbc16783469323 0x1c9c1cb83ab0522) (w 0x1824369860e9327 0x183e16880c28c13 0x1cb24cac6e10c55 0x1b1c29249978db6))) (q (q (w 0x266637e87208d8f 0x63a4cdc1290a65 0x7a4cec1730212 0x14da4cfc11f024a) (w 0x1e8a4d0c59f084e 0x19e447d47a3908a 0x73c48c49a39206 0xd5c46a49a592e2)) (q (w 0x179430a49a786b2 0x1bf439d87249353 0x26b642887fc9357 0x26aa4d7c6fd0e49) (w 0x176a4d8c39d0dd2 0x26d62d489b38e82 0x1ce437e83a70e49 0x26e62168066936f)))) (q (q (q (w 0x235448486571221 0x26f632b88909377 0x26fe1a8835311a9 0x26fc43f834f1105) (w 0x270e118862c9383 0x14ca4e2c42b0a69 0x150448749c78b46 0x1bf439149c99212)) (q (w 0x273621685369397 0x80410489770521 0x26be39c89ae939f 0x1e1a4e8c63512d1) (w 0x1df408d478790a2 0x27560de819e93a7 0x5924ebc2010521 0xbcc14849d9821a))) (q (q (w 0x22841ad889c93b7 0x277e28085e093bb 0x278645385411159 0x1e0a4f1c6790e4d) (w 0xab414847598eb2 0x23b41ad88d28f07 0x20a440149a7934e 0x279614184810f62)) (q (w 0x279e334869d0521 0x7a4f4c2ff07a5 0x80419849eb885a 0x27be34e86ba93db) (w 0x71c1ec49f18cf2 0xa0c3ae87b293e7 0x27d611783448f67 0x17fa4fbc3190681))))) (q (q (q (q (w 0x1ba439249f98d9a 0x1c0414849fb8752 0x27fe2da899a93fb 0x234a500c84b0efd) (w 0x2272501c34d06a6 0x212c4114a0586a6 0x1d743c2477f8efe 0x239a411c11b0f0b)) (q (w 0x19fc3934a0786a6 0x27ea505c5831413 0x8c43174a0d8dfa 0x28461d48334941f) (w 0x23b2509c22b0689 0x27aa50ac8f903c2 0x78448549eb87ce 0x74c4874a1792a2))) (q (q (w 0x19bc3934a1983aa 0x28762d185369437 0xa0a50fc6e30685 0x16a42ef47b18f62) (w 0x16044fd4a218392 0x289636b87209447 0x5ec2b049939326 0xbd4137417b8a1e)) (q (w 0x28a617f83d8944f 0x28ae34082f50d85 0x28b60e785a9034d 0x267a517c6d10e61) (w 0x28424cfc129124a 0xf6a508c3110dd2 0x59a518c1d30746 0x42c0b74a338136)))) (q (q (q (w 0x28de38386e4946b 0x1cb251cc1eb0491 0x1f442c4a3b8dfa 0x28fe4258750947b) (w 0xa42520c0110f5a 0x1ffa521c395074e 0x28fe2408011147e 0x1cd2522c66f0e29)) (q (w 0x275c19b4a478dba 0x292642587fe93af 0x172a525c6c90bf9 0x15ec2b04a4d8366) (w 0xddc19a4a4f82ee 0xe5c1d5829094a3 0x1d6e3ae875a8757 0x18123aec3170dc9))) (q (q (w 0x922529c51507da 0xc5c1484a5583e6 0x29660888a1094af 0x17fa52dc1eb0655) (w 0x242252ec1f30c86 0x125252fc91107e6 0x1b0435d84cb0d06 0xa9c35c4a6187ce)) (q (w 0x1ae43468a638d82 0x299e382829094cb 0xf62534c3810799 0xfcc28a4a6b8382) (w 0x29be26e85ca94db 0x42538c66f0e25 0xf4a3a8c7530ea2 0x12a434647538592)))))) (q (q (q (q (q (w 0x113a539c6bb0d82 0x5d40d14a758c86 0x29e603c814c94ef 0x29d251bc50b146d) (w 0xfcc47d4a7580fe 0xe0438b4a7b91e6 0x29fe08a814894fb 0xd02540c4a10e25)) (q (w 0x1032541c23514ae 0x3c428d4a858082 0x2a261888332950f 0xa42545c4e710c1) (w 0x2904141422d845a 0x2a361078a889483 0x3f4547c6cb0651 0x234c548ca7d0702))) (q (q (w 0xe045474a9391aa 0x1eb41414a8f94fa 0x2a5611888da8f5b 0x113a54bc6c90bf5) (w 0x1ffc2404a9980fe 0x2a6e1c682908fff 0xe4e1d283930521 0x275a54ec9171142)) (q (w 0x275e33686dd06e6 0x158254fc58f0e69 0x2a8638185af02ee 0xcaa551c2a90669) (w 0x3f444f4aa581fa 0x1fc03d885e954f 0x1a1e34386069553 0x1452555c1b11141)))) (q (q (q (w 0x1d2c0084aad8ad6 0x5cc0d1474b8e9a 0x2abe08a85228e9b 0x2a92533c66d14cd) (w 0x1cd2558c1e303ce 0x171a559c7030b5e 0x1bf43974ab58b1e 0x2ae607c814e956f)) (q (w 0x2aee0f986430495 0x171c08a858f0a65 0x2afe05480d6957b 0xca4560c6cb0e2d) (w 0x2b1617d80d69587 0x3ba563c07f1575 0x8c446a4ac982e6 0x2b3652f85149597))) (q (q (w 0x165c24089ad1041 0xdc61b883ae935b 0x30a1d7c7050e69 0x27c0b74acf859a) (w 0x2b4e08a852695a3 0xd0256ac2e30799 0x2a6a523c127148e 0x3ac2884a9b8732)) (q (w 0x158c0d585dc95af 0x2b6e26585d895b3 0x5f6098817d0351 0x2b7619586cd0bf9) (w 0x2b7e36084a90d75 0x1b92570c07f0499 0x124c335893915ae 0x2ec06c44938cda))))) (q (q (q (q (w 0x2b8e054819695af 0xa42572c6a30521 0xf641ea82a3071e 0x4d4286853495cf) (w 0x1afc31186c295d3 0x2bb62d0873095d7 0x2bbe03f807910d1 0xe3e1c7839f0521)) (q (w 0x1462578c5a90e61 0x21443f24af394be 0xd0257ac8090fcb 0x85c1994af7822a) (w 0xd0a57cc2870626 0x18aa57dc06300ca 0x4bc1a04afd8bd2 0x5bc01a833695ff))) (q (q (w 0xbbc5734b01821e 0x13d42f04b0387b2 0x167c2ef4b058afa 0x15e42ed4b0789e2) (w 0x4ac11c4b098b32 0x2c2e19f83410592 0xcfa586c0951469 0xd0a587c72f0c46)) (q (w 0xcc2588c21d022a 0xb241ec4b13821a 0x2c5e05d82d2962b 0x3c439286dd0669) (w 0x2c6628a85190ac6 0xdd258dc4110c35 0x16842984b1d82ea 0x2c863138734963f)))) (q (q (q (w 0xf52576c74115d9 0x18ec4a34b238e82 0x19e43914b258c8a 0x2ca620b8526964f) (w 0x1492595c0bf034d 0x1b8419b4b2d8de2 0x1d6c0084b2f8da6 0x17a4323862c8eb7)) (q (w 0x2cce1778a9a9663 0x69a58acb15067d 0x2dc06c4b358176 0x2bae2808aea966f) (w 0x2ce63758213066d 0xcfa59dc68f0e5d 0x1bf43978b3d859e 0x2d062f28616967f))) (q (q (w 0x1b92551caa3066d 0xb241a24b4386e6 0x2d1e28380da968b 0x105c5a4c5e50c35) (w 0x2cfc5214b4b8de6 0x299c3974b4d8622 0xe841c88290969f 0xa1414583b296a3)) (q (w 0x2d4e36e872e8767 0xf625aac5e90c51 0x1a745334b45968a 0x1f9a5abc7330e62) (w 0x29261ff84811492 0xc445acc1270681 0xf6459983d496b7 0x2d7636c860c9667))))))) (q (q (q (q (q (q (w 0x299c3984b5f8e42 0x25341f9897896c3 0xe4155821696c7 0x183e26c860e96cb) (w 0x10f2567c05d159d 0xf9c21c443d87ce 0x17ae1f585ea8873 0x144221bc3e7086d)) (q (w 0xf94207451187d2 0x102e1f2840a881f 0x2682206c3e50819 0xf9c21d49a18a76) (w 0x1a36333868c8877 0xcea542c3e51509 0xd345ad4b678692 0x2636086898c96d3))) (q (q (w 0x19d233bc65f0ced 0x79411346758cbe 0x8960f28224844f 0xc3a114c1e50451) (w 0xf7c200430f83ce 0xffe1ef83fe8803 0x1092211c3e10845 0x78c0fd442587c2)) (q (w 0x1a4e330869283f7 0x1a421fec3df07f9 0x198c2f346918cc2 0x7f60f181fc8bcf) (w 0x26da0ffc1e303fd 0x4dc4fa49b78dd2 0x1a1e373868696d7 0x26125a5c6371695)))) (q (q (q (w 0x1bcc4c349858de6 0x2d7e3738b5e930f 0x275a530c28914c1 0x1bcc30e49d78da2) (w 0x264e37e899296db 0x2ca258cc6e91631 0x1d5c0084b298de6 0x1d3e3a780108eaf)) (q (w 0xa0a008c7550021 0x1eac14147558f52 0xa0e3d782828f53 0xc3a3d5c7c1061d) (w 0x1efc18747af8f86 0x1f063e2830e8f7f 0xc3a3dec7bd061d 0x1fec240430f8f8e))) (q (q (w 0x1f163fe84808f87 0x12023e3c8010901 0x201424047fb9006 0x1ff641785e68903) (w 0x179a400c8330bcd 0x20b42f348039062 0x201642986fa8bcf 0x1bea416c8570df5)) (q (w 0x215437d482f909e 0x1f5642687d48df7 0x1e723bdc84d0ef5 0x21343f7479d909a) (w 0x207e426881e8fdf 0x1d52418c84d107d 0x21343de4755909a 0x1f0e42687c28f7b))))) (q (q (q (q (w 0x1dc22f3c84d0bcd 0x21443c9477190a2 0x1f2e42887ca8f27 0x20da40ac8511029) (w 0x21443a7483390a2 0x1ea642887a88e9f 0x1f123dfc8510f7d 0x214441747c590a2)) (q (w 0x1d8e4258762905f 0x1e523b9c84b0ee5 0x212c3d047959096 0x1f9e42587e68f43) (w 0x1eaa3f9c84b0fe5 0x212c3fe47ab9096 0x1e5e42287968ffb 0x1db23f4c8450fd1))) (q (q (w 0x21143dc476d908a 0x1fd642287f48f73 0x42406c8451019 0x21141414011908a) (w 0x1f1e42287c68507 0x1dda3b2c8290ec9 0x20a43c647779052 0x1fae41487ea8f1b)) (q (w 0x203a3fbc8290fed 0x20a440d480f9052 0x209e41488269037 0x1fea3abc8290ead) (w 0x1f843ef47fb9052 0x1e6e3f0879a8fbf 0x1d9a3d3c7e10f4d 0x1f843bc47678fc2)))) (q (q (q (w 0x1f4e3f087d28ef3 0xc3a3c7c7e10f1d 0x24e400f430f8fc2 0x122e245801e8fc3) (w 0x7a1f4c3e9003d 0x230400f43e587ca 0x20de49b801e9053 0x7a1eec3dd003d)) (q (w 0xfac00f43e787ce 0x1216242801e87d7 0x7a248c491003d 0x24b400f483f91b2) (w 0x212e48e801e908b 0x7a426c921003d 0x24f400f484f920e 0x214e492801e90a3))) (q (q (w 0x7a42ac931003d 0x24a400f4857910e 0x2306478801e910f 0x7a433c867003d) (w 0x7424a401f914a 0x5e00b8494803b 0x2daa00dc01b0929 0x7a44004495869e)) (q (w 0x200e0f488029003 0x1ff22f3c1e90bcd 0x2a0c1a247fd83d2 0x23660f98adc914b) (w 0x23c60958121109d 0xc9a483c1f30c01 0x24860f9891d93f2 0x2512492c381116d)))))) (q (q (q (q (q (w 0x2902494c6450c82 0x7c4496c30b0612 0x85a498c32d0652 0x24de19b8aa3006a) (w 0x24e6095812107c9 0x1b0c38082f50759 0x1b9c33c87270e42 0x13ec35c43ad8caa)) (q (w 0xec419a493d8cf6 0x27e636e87051546 0x2a0e280865908d9 0x197c14c84a113c9) (w 0x23f256ec5fd0bfe 0x1aea5b5c8f3082e 0x1b444fc4b6f8d2a 0x2dc61c0889e93f3))) (q (q (w 0x2dce2d284f10bad 0x2dd6479863f11f5 0x1a543278995067d 0x193c4ca4b778462) (w 0x4844604b798d2a 0x8c43154b7b8256 0x17a45bfc69516fb 0x7cc1934b818caa)) (q (w 0x2e1601e83329707 0x65a57ccaf90626 0x2e261988b8796ca 0x2e2e2fe86c90e25) (w 0x1c9c39282a713f9 0x8841118a40854f 0x290637e873093fb 0xcd401e82ad042d)))) (q (q (q (w 0x1c9c39286dd0666 0x7ac10e8248807b 0x1d543e4838a971b 0xc4c57c8334971f) (w 0xbdc176829095f3 0x2e46084884c85ef 0x2e4e00887810239 0x2e563d487d70779)) (q (w 0x1c04189c3131639 0x9225cbc3d705ee 0x293a5ccc1e503c6 0x293e37f85ad0a16) (w 0x1434099c13301dd 0x2e6e0848173062a 0x21125cec5650901 0x2e4a5cfc0a51736))) (q (q (w 0x93407d80f5009e 0x2e865cc814f029a 0xd245d1c13b0681 0x3c428c4ba58622) (w 0x5c60b8836c974f 0x14521b6c1ab14fd 0x8a41244a7f8aca 0x92458881489753)) (q (w 0x2eae2da8a409623 0xeea50dc5631435 0x1b3a1dbc3b704f6 0x17bc36743bb8be6) (w 0x2ebe3778614975b 0xce25d8c5b50e69 0x2ed60788bb383d6 0x14642ff8bb78622))))) (q (q (q (q (w 0x2ee61ef83e31256 0x1c925ddc5650b8d 0x188c2344bbd8e02 0x2efe39d8baa8c47) (w 0xff25e0c2a1042d 0x2f0e2fd85fd03ea 0xcd40f580f11621 0x2c4618883491512)) (q (w 0x2f1643181bf1141 0x1c925e3c29f171d 0x744274bc98962 0x114a5e5c0170036) (w 0x35a5e6c07f07e6 0x24406d4bcf833a 0x1cec1eb4bd1814a 0x2f5639d8a4097a7))) (q (q (w 0x2f5e0d58bd31555 0x145a59bc087166d 0xd241e84bd98ac6 0x2f765d28aaa97b7) (w 0x5c27c80a701b5 0x143428583e90122 0x189c29b85390a92 0x2dc05e82cd0472)) (q (w 0x16d41a381a70e6a 0xfec01840a78276 0xc60fa807301f6 0x232a27cc11516cd) (w 0x2f7e0f181e90bfa 0x2f861ce83a91141 0x27325f1c07f0299 0x15b42e549cd8272)))) (q (q (q (w 0x199438a898097cb 0x1f241c34be78cbe 0x2fae1b2875517d3 0xaca5f6c39b116d) (w 0x4440cb820d0962 0x21145cf8291002e 0x2f405d817702ea 0x25dc0d381a3016e)) (q (w 0xa0c3ed4b9f9736 0x10a1dcc3610772 0x17941144bef841a 0x1bbc4d44bf18bfa) (w 0x2fce208842b12fe 0x1c6c389866517d5 0x2fd6332871297d7 0x2fde38b86f71359))) (q (q (w 0x2f425fcc6f90e2d 0xf7c28a4bfb8a0a 0x2ffe39d89ca97fb 0x2f445cd8b37109d) (w 0x2f5a600c8630a0a 0x21425ebcaab073a 0x2e6c2828bd1166e 0x2f4a601c8b710f2)) (q (w 0x6ac60081ab0752 0x2f5e5eb81af0362 0xce25d9c3111765 0x13c1254c018622) (w 0x2902602c06d029a 0x30262c78c078e6e 0xb545eb8c0b8b8e 0x6ac0d78c0297af)))))))) (q (q (q (q (q (q (q (w 0x1cfc0e083d69807 0x29a607c39b181b 0x4ec0df85390db6 0x20c43498bf30622) (w 0xb5c43c84e9100e 0x22dc607891905c6 0x172c2e3858f097a 0xfe45eb89831806)) (q (w 0x16e409f843f0a2a 0x2b32053c2d50476 0x24625ebc1b1177e 0x2f5e0d88bd7174a) (w 0x303e3e188350ced 0x2f5c28a8c0b16c5 0x1cc12540a7814e 0x303e32f8c0e97af))) (q (q (w 0x2f4a608c1b11215 0x242c0d582d5073a 0xa646074bd38362 0x30560f5824a9827) (w 0x1ed260bc73f07ad 0x180260cc2e70eaa 0xe6c60b4c1b805a 0x2f4c45b8919183b)) (q (w 0x29c16a81ab0362 0x307e3e1880697a7 0xf8c5e14c2189d2 0x13a440487e50f8a) (w 0x309614c86769847 0xb41fe875b0fd9 0xd2419a4c2787be 0x1dbc0814c298622)))) (q (q (q (w 0x8d458b4c2b8e96 0x25541488699162f 0x28ea616c86b12b2 0x1a5451d4c2f8e6e) (w 0x30ce016814e9863 0x302a61ac2e31215 0xf7c53a4bd397a6 0x198c2fe4c0b87c2)) (q (w 0x30e63d587ac986f 0xb3c5214c3b86ce 0xe645ab4c3d8cd2 0xe6639f834907a6) (w 0x30fe09e813510a1 0x29e0538bd312b5 0x14145e880b7109d 0x218c09d8b9b034e))) (q (q (w 0x6ac5ee8c1d1212 0x2f345e9c1af0362 0x31062df858f05aa 0x6ac5ee8c1d1215) (w 0x197c5fa4bdd8362 0xb546208bdc97eb 0x310e2f286ce9883 0x31160f281e30495)) (q (w 0x1c4c3388a6d09d1 0x30643dd86f9101e 0x311e25e8bf505ce 0x19cc624c2970e35) (w 0xfcc40684e89897 0x2fdc1c385150f9e 0x2ff42e584bd17ea 0x313e1fc8514989b))))) (q (q (q (q (w 0x312c623827b1899 0x13a2623cc4f0b96 0x1fc3dd8c4d901e 0x311c13c8c4505ce) (w 0x313c2e584bd1896 0x1ec41f98c4c988f 0x2fd45fb837b0a2a 0x2fe2626cbfd097a)) (q (w 0x31342e54c5186f6 0x1a5432686bc989b 0x108c3498619119a 0x230c40387ef1062) (w 0x3114337807f09d2 0x79400481e917be 0xb5462382d7189a 0x172c25e84dd1896))) (q (q (w 0x30145c94619989e 0x3d45f585150bf2 0x53c0a68c450062 0x1e417180c705b2) (w 0x172c6258bfd0c32 0x40c000811c8063 0x1fc0a7814d01be 0x1c4c33880c789d2)) (q (w 0x1be43b8877b101e 0x30643db87b50f76 0x12f46258bf505ce 0xd2448546198b96) (w 0x92c07881eb0662 0x1f2c1c3477b829e 0x1dec03f84e91012 0x2fd418e8bf706ee)))) (q (q (q (w 0x72c60b477b897a 0x24144328a9b0f6b 0x1dee2e5877b126a 0x19c424c8a970e25) (w 0x9ec15b877a8ce3 0xb5418e8619056a 0x31042e586711896 0xff43f587ba8c33)) (q (w 0x31142ff82e700fe 0x140f181e904f2 0x172c3388c4b0c32 0x203c06346199882) (w 0x2fd43d887770eb2 0x31442e58671097a 0x1dee57a84e8818f 0x31142ff807f07fa))) (q (q (w 0x31c00281e303d2 0x312c18e861905ae 0x31042e58671097a 0x186660688a8818f) (w 0x1eee37c871706ee 0x165c23e838717ed 0x1ec43aa88270f92 0x30d45fa831d0f76)) (q (w 0x1e417182d9188a 0x12f40188671018e 0xb5418e8c410b96 0x2f4a053c0a71896) (w 0x2f7416a8a6d0b6a 0x29e16a80a70b8e 0x472063c0510c35 0xadc5a047bb80da)))))) (q (q (q (q (q (w 0x3ec0a748078576 0x17942fe4af580e6 0x30d6263861497a7 0x1cc6194c418982) (w 0x53406f875a9867 0x311e12181f5029e 0x30a25f6c39d17d9 0x31a625c6e9073a)) (q (w 0x2eac48c40c7809e 0x314e24c83fc989b 0x17ea62ac6950d81 0x1fc1254c578bca) (w 0x306e0fa8c1a98b3 0x20f43a58c4717ad 0xe745444bd7906a 0x242a623c3490dd2))) (q (q (w 0x11cc2744c5b96ce 0x1a7455b4c5d88f2 0x318610e824a98bf 0x17f413a84a3181d) (w 0x128c3004c6395ba 0x3d42ba4c65893e 0x1f1c3a8881918cf 0x4ec1a34c698ffe)) (q (w 0x17ea636c31118d7 0x1c925e1cbc30a26 0x20f2637c3390dba 0x31c632f8c250f66) (w 0x2452639c5650205 0x246263ac9811362 0x207c2cb4c7796ce 0x11c42b581030ede)))) (q (q (q (w 0x26b263cc0df0a9a 0x1cfc48c4c7b8a9a 0x2fb41984c7d8e6e 0x2e946264c7f8692) (w 0x128c2fd4c8198fa 0x31be3748c6e9907 0x16d4642c6950e65 0x205c2ba4c8792fe)) (q (w 0x15d628983fd0fce 0x205e63d8c091301 0x1a5432685050d79 0x322643c897f129a) (w 0x322e16a866f0e6e 0x1934646c42b0c51 0x25342f18c8f8d2a 0x144c39b85fb12fe))) (q (q (w 0x3244603895a9923 0x17940634c8b9916 0xe9c5ab4c918dde 0x32446458c8718de) (w 0x205c2608b9308a2 0x29c2b1858f0b76 0x3c40fa81eb05c6 0x90c0a6814f01be)) (q (w 0x2f0a40bcc810362 0x31cc61287c50cc6 0x20243b887e51066 0x30f45d8477189d2) (w 0x300438e8311068e 0x29d4289895b0dd2 0x3c408a8b9300a2 0x53c0fa81eb01be))))) (q (q (q (q (w 0x1c760d88243029a 0x2f0e1a38c3d156d 0x3244643831118de 0x1c74639c1151726) (w 0xb8c2b1831d0ee2 0x37c07881f503d6 0x6c4121814d029e 0x32442da8c8a8e3b)) (q (w 0x137c63980df1726 0x158c40b85c90e3a 0x7d40f582e3014e 0x5340a780df01e2) (w 0x1c7664081b10486 0x1c7424d8c790b91 0x90c0fa814d029e 0x32040d880a7063a))) (q (q (w 0x31ec3318c628e3b 0x180240bcc650a9a 0x1f9441983fd184a 0x1dc427480f51012) (w 0x52463288170b92 0x1dc60a6807300fe 0x20ec5eb881b18cd 0x11e42ba8601184a)) (q (w 0x1fc03982410ee2 0x3194602814d0292 0x198c2b287c48aeb 0x309430085fd18a6) (w 0x13a440487e51066 0x30945f8477198ca 0x1d6c3a7883d0f3e 0x2f5e125814f01be)))) (q (q (q (w 0x1dc640b87710b91 0x17f240bc50508d1 0x10ac33786290bc6 0x253464486950c9a) (w 0x318e16a873712fe 0x321a5a4c6ef1691 0x13045a48c631482 0x2f0c3924c678b1e)) (q (w 0x318c64386e90dfa 0x172425d8b490622 0x1fc120877118ce 0x3194602856317ae) (w 0xb8c16b8575022a 0x8a22bac31d0362 0x17943b8c8350f3a 0x92c30085ff184a))) (q (q (w 0x31942ba80731866 0x6c4053871d180a 0x2eaa2bacc8105ae 0x19bc390471d8e6e) (w 0x2eae37487370dfa 0x17ea5e1c8d117be 0xf7c1f1893b1756 0x29c2b18bc30aea)) (q (w 0x2eae03f84508aeb 0x1c525e1c65f186d 0x2f725ebc673052e 0x1b3a5eec56d05aa) (w 0x1c5261bc70b0be2 0x45462d4a97952e 0x90c2b68bdd029a 0x165c27485c897bb))))))) (q (q (q (q (q (q (w 0x30b61d28c2c98b7 0x1cd429c862712a9 0x30b460086d10daa 0x318e18883471152) (w 0x11ec3aa835f0b6a 0x23142b3856f18b6 0x316e40f81eb0ada 0x114426f89570f85)) (q (w 0x144648880d18b6 0x40c615876f0eea 0x53c08a80f101be 0x6c417182d7029a) (w 0xa5412181f517ba 0x159c2b782d5063a 0x40e2b6891f118a 0x21aa5eec0df1855))) (q (q (w 0x2d940cb8c5b837e 0x30b64548c2d18c6 0xf92631c23712a9 0x4444264c678082) (w 0xd7c1a38c63185a 0x1802616c3111152 0xef41fe83c90e22 0x1ea43aa87d70fc6)) (q (w 0x16d46164c739786 0x310e3778c42985b 0x38c63986f9185a 0x15bc11d8b9301ba) (w 0x158c2b688c5123e 0x31e608a81b1180a 0x8a43d287590239 0x30cc12585ff0bca)))) (q (q (q (w 0x53a619c00300e6 0x2f7463c8c7b80fe 0x231448f831d1866 0x30ce0d88c050ada) (w 0x15bc639813b1859 0x30b62b1856d118a 0x31cc61686f91885 0x1cc61580dd01c2)) (q (w 0x30cc0a6814900fe 0x247c2b7823b063a 0x6c4602856d118a 0xb5417182d705ba) (w 0x40e05385750206 0x1864616c39b1151 0x30ce2b682d51216 0x292e3398a4b17ad))) (q (q (w 0x29c2ba81031865 0x29c2b68952814f 0x1c9c34082168207 0x36405b88448aeb) (w 0x53c03481bf17a2 0x53a06ec0dd01ea 0x2ed60368c05176a 0x1fc4a2850501b9)) (q (w 0x232c5c980f5029e 0x36a06ecaf51256 0xce42828b65037e 0x1a403f80f1128a) (w 0x2ed406e814d0292 0xb5411d82e310e2 0x25e445783a90dd2 0x29642ba40dd8622))))) (q (q (q (q (w 0x24441a48c470e8a 0xea42b1823b01ba 0x3764a98979115e 0x21c41d48745172d) (w 0x6c40d788af1222 0x40c4bc80dd0356 0x92a06ec0a712ee 0x3d428b41038056)) (q (w 0x1e540ff8c048aeb 0x29663d887ad0eae 0x2e4c5da83a9115d 0x296462889790dd2) (w 0x232c4ba831d0aea 0xc440d88af51256 0x2e5e24c851494b3 0x3d43a8880b09d2))) (q (q (w 0x5340a4807f00da 0xb8c49588cb14b2 0x2bd425e82dd05ae 0x171c2e589530362) (w 0x6c4224a598362 0x24425dac017003a 0x31225ebc58f0732 0x2f5c2e34c338532)) (q (w 0x30744574bd785aa 0x29644888bd70356 0x29e16a80a701ba 0xf2c1b08b991729) (w 0x10ac2a440dd879a 0x296636d85330a72 0x29645ebc6950e69 0xc441a38c630472)))) (q (q (q (w 0x26b42608b4914b3 0x16d452c4c498b1e 0x308c25d8b4914b3 0x1e4611cc490b92) (w 0xad415e824d00fe 0x16e409f811501ba 0x308a06ec3cb0476 0x2e5415a82bd0276)) (q (w 0x3740a6807f00f2 0x2e6411d85b9027e 0xf341c183cb06c2 0x15bc2b3871112ae) (w 0x30145f840dd879a 0x1e8c0f7829f0492 0x2e643eb87db0f52 0x93a5cac361077a))) (q (q (w 0x3725f8c1f500e6 0x1bbc5a040dd923e 0x37438e895a980b 0x1f243ea83bc81bb) (w 0xc745ca82770716 0x2ee25cac56d06c2 0x11a25dcc93b0dd2 0x2fcc2828c238c9a)) (q (w 0x2fce4a6887912fe 0x312637e87370e49 0xfb45f98c638dd2 0x1e43a580f50a32) (w 0x1f24034807f00da 0xaf41c58ba1180a 0x2ee45ca8271058a 0xddc5cc8563063a)))))) (q (q (q (q (q (w 0x2fc41e683cb06c2 0x37605380dd0ada 0x5340a7804f17b9 0xcc25cacb99049a) (w 0x92407881eb185a 0xcfc08a821d0292 0x242c1a4831116ce 0x2ee6374895a9743)) (q (w 0x2e8606e80a71741 0x21325eec6950c5d 0x28325f9cb9b016e 0x93a506c91918fa) (w 0x22825dbc14f176e 0x28362b68563141a 0x21e40eb830307a1 0x1ba45884c2d916e))) (q (q (w 0x2fb403c8349185a 0x31fc0f5824e9623 0x2c44616c14f01e2 0x15b406e80a7141a) (w 0x2fcc06c40dd9742 0x24fc282830317a2 0x1fc506c8a910d6 0x2444264b1180d2)) (q (w 0x2e6c435893f010e 0x1862506ca0d1152 0x22a41cd886b0606 0x3740d78c110c33) (w 0x2e1e5c38c009743 0xa9c20786b508d1 0x34c06c82c90156 0x21c21685051372)))) (q (q (q (w 0x44442780b70272 0x2e6c37483a9170e 0x245c43189191212 0x6bc0d881ab1556) (w 0x1d1418183d6854f 0x300a4dcc94d10d2 0x300e0d788790606 0x6bc5f689b91356)) (q (w 0x26e460186e90356 0x15b45e682a717da 0x6ac0d785c11742 0x37611d856301ba) (w 0x247c5ca807918b5 0xa9e454831d17e2 0x52408a8bf3034d 0x2e1c43580f10222))) (q (q (w 0x1e415388a90b1e 0x247c2e38377172a 0xc7448583cd17e2 0xa9e06e80a70476) (w 0x170648f8bf11729 0x2f2a4dcc58f0a6d 0x2f5c4aa4ba1922e 0x1ea416282bd180a)) (q (w 0x163c25e84e91012 0xf2c2e585c70ce2 0xdec2e0807f00f2 0x255c48583cd0706) (w 0xa9c3688bb9118a 0xa9e06e80a7063a 0x1e443581d71621 0x247c18e8bf1172a))))) (q (q (q (q (w 0xa9e15380a71152 0x13a407a87511015 0x2ff403680790a2e 0x2edc1bb8bf68b83) (w 0x2bd46278bf50b82 0x2462588c4bd17fa 0xddc1e688a10752 0x2e5c57a85c1176e)) (q (w 0x172c2e384bd1622 0x10444dc4b119732 0x53422785c7022a 0x10fc03f83f30a92) (w 0x29c2dc813f1622 0x1c4a4dcc2a701ba 0x1ffc28a85510bf2 0x9342ba804f0ea2))) (q (q (w 0x2fd42e0814d049e 0x15d625e8bfd15ea 0xd8415e81ef171d 0xf341e5824f049a) (w 0x15d44c089190b82 0x172c2e38b97097a 0x5325e5cb9915ea 0x10fc03f8549157a)) (q (w 0x26e436a86e91796 0x29c18e85b9027e 0x17024dcc2a701ba 0x171c5cb84bd15ea) (w 0x2e5c2ba8c2d0b96 0x29c5cc85cb0b8e 0x29b44dc82a701ba 0x242a153c0dd054e)))) (q (q (q (w 0x1bd439a45c1941a 0x93410e8c6c9373 0x6bc2e0807f141b 0x29c15381ab0362) (w 0x2af60a385168b83 0x2fce1cd8303182d 0x1704506cabd1419 0xa9e06e80a7054e)) (q (w 0xaf4602813b14b1 0xe0c3d482b5058a 0x4fc1e683cb18a2 0x2fd45cc823b0b72) (w 0x13a440480a71216 0x172c2e384bd0ce2 0x4722e0c07901ba 0x314415e87ad1402))) (q (q (w 0x13c5fa8b990796 0x5340a780df049a 0x93c0f7890b023b 0x280403f85c09403) (w 0x1dea2e0c0dd014e 0x2f1a3bdcc530932 0x9245e18601057a 0x165a500c3611732)) (q (w 0x1f3c40f880d18ba 0x28040f7838b0f92 0x1e43bd8361097a 0xf341e58377176e) (w 0x171c25e8bf1063a 0x29c4858bb90b96 0x2e522cbc5c101ba 0xc742cb807f1816))))))))) (q (q (q (q (q (q (q (q (w 0x17ea2cbc0a717e2 0x165a2e0c65f0cc6 0x1a6c51d4597974a 0x2c443748bca8ef7) (w 0x272a406c31d14da 0x280637483a70d02 0x165c06e80a71019 0x15d41df8c8094b3)) (q (w 0x2e642e585c7172e 0x165c06e80a714da 0x12ac021459794b2 0x213c5d0806903d6) (w 0x6140c3824d0492 0x87402e80bd0ab6 0x4ec63681a70346 0x2aac0d585b51736))) (q (q (w 0x6160d781b110c6 0x61252ccaf90521 0x6162cb82a7014e 0x37450681af0c31) (w 0x37605381850b2e 0x61605e84f301ad 0x2e7c5e881391089 0x1cd2153c1bf1736)) (q (w 0xbc45338b570d62 0x1e443882a705f6 0x22bc26e858f023a 0x15b41c185cb0b8e) (w 0x254c0d883cd06ee 0xddc6318979023b 0xd1a153c1b1079a 0x1b5c08a8597843a)))) (q (q (q (w 0x18665db814d049a 0x25e2358c01d07cd 0x171c2c7811d180e 0x1fc4a282a70ac6) (w 0x6c41e683770c32 0x29e06e8911014e 0x7045ab82f907ad 0x22bc1cd811d8e7e)) (q (w 0x254c2b685c70b1e 0x18664d88979054f 0xa9c506ca4112f1 0x18642b185c70b1e) (w 0x20ec33a42a78e7e 0x1fcc3ff46198ff6 0x2f4459b88449557 0x2fcc4384abd8a0a))) (q (q (w 0xa9c0d581af115e 0x1b0a053c0dd014e 0x15b42e340dd8cde 0x25e439b8ab6854f) (w 0x1b6439a858f054e 0x18cc4a986950c52 0x24a431d89730856 0x1cd257cc0a70c82)) (q (w 0xc0c55e4b11956a 0x22bc48888711736 0x2be40d581b1035e 0x29e05389290c82) (w 0x2e4a55ec6f70e2d 0x2bd41f9844f00a2 0x1fc0a6814f01be 0x1a543154af98c82))))) (q (q (q (q (w 0x1a745214b378c9a 0x2e5663187371476 0x2e7e16b82dd0f61 0x2e9634c82350c55) (w 0x22ac5dbc3a918c5 0x259a5dcc56d12ce 0x171c2c78031172a 0x259418e8bb9101a)) (q (w 0x29c4a7895f0c82 0xc46038966972b 0x163c18e894f101a 0x19045ca85630b8e) (w 0x253a406c0a712be 0x253a5cac5631772 0x19042e3831d0062 0x2d5a018c95f172a))) (q (q (w 0xe6639f839905f2 0xc44a78af90ae9 0x231c2e385cb0ce2 0x257c5ca86411246) (w 0x5c00d88528063 0x16dc2bac965003a 0x2ffc25883990aaa 0x259c374839d1362)) (q (w 0xc6053880d0062 0x19c61cd83031819 0x6bc455890d10da 0xc605380310362) (w 0x18a2053c7db0779 0x10ac34a85390dbe 0x1b6439a480d8c9a 0x10ac34a862915f3)))) (q (q (q (w 0x29665218a58972b 0x2d3a5dcc73f16ad 0x2f1e39f82f905de 0x2e525e5c3f7089d) (w 0x72c1eb4b958c9a 0x1a5456f4bf38606 0x104429b4bf78c9a 0x302e38087229807)) (q (w 0x8e2608c01d1095 0x87c1264c2d827a 0x316e00d8c6698a7 0x31ba58dcb1b0a71) (w 0x8f42ff4c5d8752 0x31be2b185c698db 0xa42272c4e50b95 0x1cb2639c2f905de))) (q (q (w 0xcda63cc6690cda 0x104429c4c818dba 0x10b43584c87822a 0x101423746b1884e) (w 0x322e37a87129913 0x14da649c3830799 0xb545e84c958856 0x17ae33585ea992f)) (q (w 0x3266236803708c9 0xfa25c2cb850669 0xc445d14c9b8a1a 0xbec1788b4e993b) (w 0x327e34d8a64969f 0x35a650c69d0e5d 0x1b02651c2f10176 0xc5419c4b4f969e)))))) (q (q (q (q (q (w 0x329e40383ca994b 0xa42654cbfd123d 0x1af41d782f505d6 0x310662085c89957) (w 0x108a655c6951955 0x1fac41d4cad80a6 0xb4657c67507fe 0x1852658c517053e)) (q (w 0x310425fc4bf0976 0x32ae3278caa9883 0x246a420c8410d25 0x32ce1f083df0896) (w 0xf3265ac6950d79 0x8ac19f42e185c2 0x32e61188bdc996f 0x14c265dc6590856))) (q (q (w 0xa740fd4cbd8b56 0x1a543268628997f 0x2dfe3278b7e9983 0x330e1fd80fb0a35) (w 0x1b2439a868f0c2d 0x331637787170dea 0x10e2663c3810e29 0x18863108cc989a6)) (q (w 0x18c268852f086d 0x1634243858889a3 0x443c0811a8b13 0x6bc27385c88b1b) (w 0x3336045883e9997 0x1c82667c58f0a41 0x5cc41f4cd18cf2 0x2b9e5a28ae699a7)))) (q (q (q (w 0x1a545e34cd58e82 0x33661f9844e99af 0x14d42cf805b0871 0x19ec3044cdb8a66) (w 0x337e33d86c299bb 0x2ffa670c017107d 0x1a745a883d30d56 0x189c11c46ab956e)) (q (w 0x2ada671c065059e 0x287c29a4ce58e76 0x22c1f44ce7825e 0x33ae047883e99d3) (w 0x2140e2812502d9 0x7400d8ce099db 0x2ad60d58ab499df 0x33c646d863911c9))) (q (q (w 0x11a2597cb2f0c15 0x1f8c1ff4cf389ba 0x183c39a4cf58e96 0x33e608a8b2c99ef) (w 0x33da67dc0a901b5 0xe7c1e84cf78dba 0xfcc2b1851499fb 0x83c3034cff9712)) (q (w 0x85c1984d018cfa 0x340e2f48606842f 0x3416085808f02c9 0x1492683c109107d) (w 0x2d4c19f4d098de6 0x342e11a86a316a7 0xd12686c0610471 0x3f428b4d0f843a))))) (q (q (q (q (w 0x344e14e8c0e9a23 0x149408b81190eb5 0xb2c1c74d158902 0x29ac0e083d50e66) (w 0x1cc459e8a669a2f 0xb2411c4d198e66 0x347628086c29a37 0x2ce2546c3a51519)) (q (w 0xfcc28d4d1f8222 0x341e0888d069a43 0x159c691c5910b8d 0xe0c61983cc9a4b) (w 0x34a628085de9a4f 0x153428b4d2b8a76 0x113403d88649a5b 0xf7c1f084dd0a0e))) (q (q (w 0x14640a18526889b 0x34be37883df07c2 0x228c3a481db1665 0xd2449a856d124e) (w 0x34c649d83df0a2a 0xf7c699c0fd0a31 0x34d469888ee9a6b 0x1d141ce8b189a63)) (q (w 0x23bc1ef83491a62 0x24c51a4b199a6a 0x34c62b68bfc946b 0x69a69bc69d0e65) (w 0x146269cc73305a2 0x34cc48f4d3b87be 0x34fe4778d3d87be 0x3506280853b0bad)))) (q (q (q (w 0x1c8269ecd3d1109 0x18d42fd4d438e6e 0x351e28385dc9a8b 0xce26a4c5011235) (w 0x10a43144d4b8426 0x19042ff4d4d8d42 0x354634a872c9a9f 0x149a56dc59f15b5)) (q (w 0x5cc4514d5387c2 0x355e2b18ca89aab 0x356634d85a50e65 0x356e00e801707b9) (w 0xf846aec645089d 0x7cc6a74d5f87be 0x8526a7c3e307be 0xe8c3934d61855a))) (q (q (w 0x28c617f8a309ac7 0x248a6b2c2ff13e5 0x359e08a81290a4e 0xd541984d6987c2) (w 0x1fc6af4d6b8412 0x35be5a4892e9adb 0x247a6b8c5a90e65 0x16dc3994d738a32)) (q (w 0x271448d4d758d36 0x11346a44d77925e 0x352639e85dc889b 0x35e61d48581135d) (w 0x59a6bdc3a9135d 0xce08581970066 0x592519c1c51465 0xf2a6bec1c50132))))))) (q (q (q (q (q (q (w 0x7342ef4d7f85c6 0x14c403185329b03 0x4e421985369b07 0x10ce33c86068273) (w 0x5326c2c1c30bb5 0x2e9c0b34d8780f6 0x34c449d4d8987be 0x34fe3748d3e9b17)) (q (w 0x360a668c6e719a1 0x168c4e64d8d8db6 0x363e6af88d68b47 0x35aa6c8c5a11a55) (w 0x1ba46bd4d938736 0x1b9c33c89989b2b 0x365e03c814e9333 0x3ba6ccc1c31145))) (q (q (w 0x48c08383150a1a 0xc562d085d68247 0x302a6adc01b1ab5 0x24d46ad4c0b8cf2) (w 0x3c469d891e9ab7 0xf7c1f0844e9a77 0x2c9e3738b269b37 0x1cca6cec5a90bb1)) (q (w 0x36026cfc4cd099e 0x142c6c14d818b52 0x368e1c083269b43 0x369627f80ab01b5) (w 0x369e37e83a9164d 0x317a6d4c4ef0d81 0x1a7c35d4dab8e6e 0x196e11d865a8d3f)))) (q (q (q (w 0xf726d6c08b0915 0x14526d7c0890126 0xf7c6a24db18ada 0x36b42354d4587c6) (w 0x24d43588d5b15d2 0x142c2d585329b5b 0x36b60978dad1b67 0x8541428239068d)) (q (w 0xc6457f834d06a6 0x10b4215860907ba 0x4bc237846b0952 0x8741264dad9b5a) (w 0xb8c6dbc3471b6b 0x2bfc31d8351120a 0xc6428689c5125e 0x22c46b886507ba))) (q (q (w 0x36b4034809f0136 0x142c2994dad825e 0x36cc27b8d5a9b73 0x254237846b0996) (w 0x21926d6cdad025e 0x112c27388a303a2 0xd126d9c3df07c2 0x24bc46b823106a6)) (q (w 0x36226ddc6390c8a 0x4bc6dd891f1b66 0x228a6d9cdad1236 0x249c6c48dbd83aa) (w 0x3626097891f1b66 0xf726d9cba702d5 0xc6402c860b006a 0xd041a286d70dc2))))) (q (q (q (q (w 0x363e1a98d8e9b7f 0x36bc6e0c3190685 0x191449788d70462 0x4bc6c78d9b0c72) (w 0x8c466d4d8f80d2 0x36bc18c850d0686 0x363c6c44cdb825e 0x18126c4cdad1236)) (q (w 0x1b5436f860b1ac2 0x35846aa80ee9ac3 0x25404583dd0632 0x5740ab8d5f1236) (w 0xd341a988d700d2 0x576280846e82af 0x4540b381bd1145 0xf8428c852701e2))) (q (q (w 0x55c48f86f107be 0x296a0abcd891246 0x1b840b5860b01e2 0xd046df83070dae) (w 0x55c1f08527022a 0x55e6c489230de2 0x55c52dcb6911dd 0x3556118826a82af)) (q (w 0x3586095808b02d9 0xf7c6cd80691b65 0x36260ab8633123e 0x11746734d8f825e) (w 0x186c078821d02d6 0xf8c1ef83e10a32 0x24bc377812f0c66 0x363c48d891f0c92)))) (q (q (q (w 0x454687445d82ae 0x24bc293861b1b1f 0x18cc1f183e10c92 0x117449186f102ae) (w 0x36b46c4891a9b5b 0x117449186f115a6 0x1bc4293445d87c2 0x45409789231b13)) (q (w 0x24ba6d7c3e11b5b 0x194c48d4dbf8c8e 0x6f40b380691abe 0x247c451851901e2) (w 0xd4c46b815707be 0x1bc46a9415788ba 0x55a6a9c92308bb 0x24d445241579b5e))) (q (q (w 0x14a4603893a9abf 0x17a434a86291a62 0x249c48f86ef125e 0x55c37889230a7a) (w 0x370e377892f0c8e 0x11dc2ca877f0235 0x148423e800f0016 0x1b5c305477f8a4e)) (q (w 0x77c07881649b8b 0x248a6e3c8650a32 0xf842dc853d0efe 0x19e46a14dc9827e) (w 0x24ec6a1c6e70dfa 0x37244934dcb9a62 0x372665485631b96 0x247a6e6c2c10d25)))))) (q (q (q (q (q (w 0x1a3c6174dc99b92 0x148430a893b0b1e 0x373e1f183e11a62 0x55e6e18dc902ad) (w 0x8746b7c2311add 0x163c34a8a469b87 0x1bc41f0892f0a42 0x149c6c78b48948f)) (q (w 0x291c31a86f107c2 0x363e0ab892b148f 0x23bc6e8cd4f11ad 0x363c6e9c34d06a6) (w 0x35da6c7c1571256 0x37426bbc63f0c6a 0x366c48d8dd5813e 0x5ac508806911de))) (q (q (w 0x34c4078893b1146 0x4bc1ef8d770a32 0xd026bbc91f1ba6 0x4bc6bb8dd78dc6) (w 0x28444514d779ba6 0x353c078893b11de 0x247c1ef85191a62 0x37646b788d69bb3)) (q (w 0xd1410e863f07c2 0x35dc29f891b1adf 0x363c4918dd3025e 0x11ba6c7c1571256) (w 0x246c46b8501013e 0x55c495863f0c82 0x24aa6eccd8f124e 0x5b26eac1571baa)))) (q (q (q (w 0x36f44934ddb9b5e 0x37540ae4ddd9b1e 0x376a6efcd8f124e 0x37866ee8d9b00d2) (w 0x37666ec8ddf1236 0x36bc0348ba702c9 0x246c31f8d9b1bba 0x249c1ef8541123e)) (q (w 0x2e9e0ab892b1b1e 0x2e9c6ec86331bc1 0x37546de8dda9bb3 0x2e9e5d38d8f124e) (w 0x2e9e5d38dd91235 0x24ac5d383531ba1 0x1ce4520415782ae 0x246a6c7c5a1174f))) (q (q (w 0x8c41a14dd1889e 0x55e0ab8a5a9bab 0x296e01b803f02d5 0x11640ef8cdb0141) (w 0xf74574816b02d2 0x2860ab812f14b6 0x370a66dc50d138d 0xc1c1944dc387c2)) (q (w 0x376e37885209bb3 0x36ca6eec2310689 0x55c1ef845708b2 0x129435e4457923e) (w 0xa8422b840b08b3 0x17a434a86291abe 0x115e0ab86031272 0x366c034807d1b8d))))) (q (q (q (q (w 0x180e48f83df1b76 0x5a26d9c6871abd 0x14640788dbb9b7a 0xf7c301891b0a82) (w 0x36f60ab8939123e 0x247c6c585e91b65 0x249c22b81571272 0x377446b44579b7a)) (q (w 0x115e0ab893908ae 0x235c20386031235 0x115c01b80411aaa 0x1a1c49d460382ae) (w 0x180c4938d5f1a62 0x115c02085e9123e 0x115e1f08dad02ae 0x180e18886eb066d))) (q (q (w 0x24e63778dc902d1 0x18ec6b48d0f0c35 0x355637783e307c2 0x3c46b381bd1271) (w 0xf7c1f088a30a32 0x115c49786ef123e 0x24e604f816c88af 0x36fa6afc65508ad)) (q (w 0x115c6af88d71aaa 0x14f46b7892688af 0x55c21f840d14b6 0x248c09784571256) (w 0x28744934d558de2 0x246c29f842b1aee 0x248c497812f1aaa 0x115c49586f10dde)))) (q (q (q (w 0x24ac29f8d769aab 0x291c4914d5f88ae 0x291e22b892b1abe 0x36ea6aacd551ad1) (w 0x291c49385411a76 0x4546a94a479aaa 0xfc0098a5b0142 0x55c22b8a47081a)) (q (w 0x228c0ea81648143 0x14f4491845d022a 0x103401f80370142 0x2860ab8457148e) (w 0x99c273830110c9 0x246c31f8dc31966 0x24ac5428d4f11ae 0x115c523840d006e))) (q (q (w 0xde050892702ae 0xc4419b86e91b15 0x284493803711de 0x291c2068a85007e) (w 0x374c48f815708ae 0x2862d2877a806f 0x356a133c369078d 0x2b6c2ec850b094a)) (q (w 0x14f450e85a1138e 0x1bc43bf415782ae 0x4fc1f081571246 0x228c0ea85150ac6) (w 0x249c48f8daf07be 0xda63d0822882af 0xf7c28a85631b95 0xdc495891f02ae)))))))) (q (q (q (q (q (q (q (w 0x55e1558214806f 0xaae275880f0f49 0x9a222bc0371a79 0x1dee11882d50c9e) (w 0x1dfe347858f1371 0x30ec1e483631871 0x22fe0078933117e 0x89416e83bd0795)) (q (w 0x1ebc3df87a30fae 0x3c00588bf04ea 0x5046b9400b8582 0x186c3bf86cf0016) (w 0xf8c1ef83e10c2a 0xd02005c037110a 0x2c31d88d70696 0xf842938521022a))) (q (q (w 0x115c47783111246 0xf7405682908017 0x64c0cb817302ea 0x3c44518d570726) (w 0x247c2a285191b32 0x8dc01b83df126a 0xc4408a8347046a 0x2c497845711de)) (q (w 0x2e49183e10a4e 0x180a007c34b0669 0x1cd222bc34b0412 0x24ec37e83470a56) (w 0x87434789271a62 0x246c30d86150a76 0x115c46b8d6d0c76 0xc4400583e307c2)))) (q (q (q (w 0x14640788d3511de 0x247c1ef8037110a 0x34fc1d483388a57 0x1dfe1888037110a) (w 0x22fc29d81471ba1 0x24ec6988c37124e 0xa740f582c10efe 0x2d246a285ff0c2a)) (q (w 0xf84295892b0c6a 0x34d4477800b07c6 0x146445180f11952 0x247c01b888507be) (w 0x51c3bd83cc8a57 0x35b46cd88d700d2 0x1c44493853b1236 0x7ac3bf893b1a62))) (q (q (w 0x2c1f185ff0bf6 0x3c46548d3511de 0x22141ef85191146 0x14ac497891f006e) (w 0x249c5088d8a8ef7 0x246c46b853b0696 0x2c3bd863f0c82 0x228c0788d3511de)) (q (w 0xdc44283df0a32 0x5e41ba477b923e 0x84c14883dd0e02 0x24ec1c9877f041e) (w 0x18b46988235046e 0x14ec324842b124e 0x115c46b8d6d1236 0x24bc3bd892b0bd2))))) (q (q (q (q (w 0x146407888a30a56 0x247c69a88ef0622 0x22141ef89350016 0x35b4442400b806e) (w 0x1b8c1a34179806e 0x1dee1cd88a28a57 0x247c01b8b191109 0x24aa005c00b120a)) (q (w 0xd2c19f477f9a9e 0x17a401848bf8622 0x32ec647892711ae 0x248c01b88850a76) (w 0x18bc2968342948f 0x235c118864f0696 0xc44523891b02f2 0x24bc34a86f11246))) (q (q (w 0xf22523c00b0dde 0x14b41a34a5b8702 0x8c45bc864f0c5e 0x1bc4491817911ae) (w 0x2c377892f0d2a 0x235c2f4877e8a5b 0x14b448d8cbb191e 0x248c4978a4711de)) (q (w 0x2e00586f10dde 0x119464c84ad081d 0x120c2788c9e8a5b 0x74426477f8e7a) (w 0x24be4ac801b002e 0xa4453383930625 0x326a523c2fb05e2 0x2a1629b8533086a)))) (q (q (q (w 0x2b6e082810b1099 0x1aea4edc2e913b5 0x1c9c1d5869905d6 0x134c02d843c9633) (w 0x120261cc46508de 0x85264dc4a30a9a 0xb0411242158082 0x270a64fc6150c36)) (q (w 0x5142e449c38bd2 0x3dc07f875a9953 0x6c00e88569967 0x6a65dc897002e) (w 0xd1269dc4ed09ea 0x24b41944d3d824e 0x32f62858cbc925b 0x5940b4809b0a85))) (q (q (w 0x12ec2208c209a7f 0x14842e186f7093a 0x15b428a87170e36 0xbc2c64d4f8de2) (w 0x144c194832d0616 0x4bc29e85368b1b 0x270e32589c29aa7 0xe14193829d0e35)) (q (w 0xd443a08b029aab 0x356e25d84249aaf 0x357e0f181e71b45 0x232a6b3c7fb0df5) (w 0x18ec31a88b908ae 0xcd407288289ad3 0x20a40878b389adb 0x35be188812b0242)))))) (q (q (q (q (q (w 0x79437984170c35 0x4bc29a4d7383d2 0x78c0f28c588a6b 0x151428e803098b3) (w 0x119c35f873d1192 0x186c1f6868f0822 0x17fc33786ef0c2e 0x14144658bdf119a)) (q (w 0x1a442e86530c9a 0x2e6412582d505c6 0x21f462c88c31aef 0xd241a688b9117a) (w 0x7a40f181e50696 0x4fc6bb4d8b8c66 0x18cc0f481e303ca 0x1a4c418875e9aef))) (q (q (w 0x186c17184c30102 0x1bbc5cc824b0c2e 0x140f2864d119a 0x9e40f481e30012) (w 0x20c66bb843f0c66 0x22e26bbc5a11aa5 0x17fa418c8310cb2 0x7a40f18d9987e6)) (q (w 0x35cc5d188c69b37 0x366c465864b119a 0x230c6c586330622 0xcea6d6c8c51062) (w 0x21f46cd88cb1ade 0x230c6d688b918b2 0x362c46286331062 0x2e165c28d6c9063)))) (q (q (q (w 0x22f46b6c39b1135 0x2c3c11c4d6f9062 0x1b4439f833f0ea6 0xcfc0308d6f170a) (w 0x22f45b383111b16 0x1cfc1e94b859062 0x8ac12e8a9b1adf 0x20c445e833f170a)) (q (w 0x20c618888cf1b16 0x20433b88330ec1 0x2f7c2ff8d9b0942 0x2c9c52c4b859196) (w 0x1cdc5a68b3f1402 0x1bf43748311119e 0x1aae39d86aa9403 0x78c00480051709))) (q (q (w 0x20a2139c27303d2 0x2f7a52cc12b0242 0xe4c44d4b858cde 0x2d9c45e4d8b8662) (w 0x36be084889a9b5b 0x36ce41481111135 0xc441a1822f1b5e 0x1846d94daf8696)) (q (w 0xc446d780e5067e 0x81c6c54daf8696 0x4c409b822b1052 0xc444678341067e) (w 0x231a6c5cdaf0696 0x2d6c43e4daf8276 0x1cd42c7852496b7 0x36bc19d4dbb8de2))))) (q (q (q (q (w 0x36f662c88c29b5f 0x2bf26dfc64518b1 0x6241d84afd846a 0x141450080d501b2) (w 0x36fc461828b050a 0x21740348b9905aa 0x78c0f2824b00f2 0xcd46c588b916b6)) (q (w 0xc4419a8d6d0622 0x1b446dd40d5859a 0x4541888b3d01aa 0xc4419f8daf0676) (w 0x233457e88ca81ab 0x2cf406a863b0c82 0x362c45c88310622 0xcfc1198db281ab))) (q (q (w 0x35419d80e50622 0x104440b885c81ab 0xb8c03488c307da 0x92c62c85190c36) (w 0x79431d88c51732 0x22e441881e903c6 0x3c41a488bd1b16 0x3541a6887d0de2)) (q (w 0x232c33785fc8313 0x1a642828afd0d7a 0xb5417188c310ba 0x7a40f18b9918b2) (w 0xec634c8afc8467 0x233411986411196 0x22e441881890467 0x21f41a488bd1b16)))) (q (q (q (w 0x2cc20c4c0d5069a 0x190446188cb0856 0x10ac6de4a018c8a 0xd3443e88310c5e) (w 0x231c11a8a0101aa 0x28063518d8b1172 0x1a4c21187f31085 0x316430d86170986)) (q (w 0x9e40f4800903ca 0x18ec377834d10fa 0x2334598cd8b1172 0x3540c48a019402) (w 0x280650080d48313 0x1b04236873d0a89 0x1044347885d0a0a 0x185c16a82e300d2))) (q (q (w 0x7945cc824b0c36 0x1bc428e81e903c6 0x35a462c88c316b7 0x6246c588b91062) (w 0x22f41a6887d1402 0x21f411980d50692 0x3541a4834d117a 0x3566c588b91062)) (q (w 0x6263788c8f118d 0x232c119c5e9191d 0x230c31d88cd0c82 0x1bd43674a018c8a) (w 0x17a40c481e903ce 0x191446186411196 0x362c45c863b119a 0x35a454f85209ad3))))))) (q (q (q (q (q (q (w 0x62434a86290822 0x230c31d88cd0bd2 0x232c50088c70c8a 0x20c46c588b90c82) (w 0x35a6086889a8313 0x36b26b6c1d11135 0x5946b6885d05c6 0x92c0348b991ad2)) (q (w 0x22e40c481e303ca 0x35a6093834d1b16 0x6245cc82d51add 0x2a6c1a48d8b1172) (w 0x32d26b6c0d5119e 0x22f45ad88cd0a0a 0x2e6416a88311ada 0x1e442e8c591186))) (q (q (w 0x7941258d6910fa 0x362c45c818903c6 0x35be53386e4996b 0x1044290858f075d) (w 0x17a414886950c52 0x2d6c4668bdf0cfa 0x32d43378d6d117a 0x35441888cf0de2)) (q (w 0x35a443e8c591186 0xebe6c588b90312 0x2cc419d8c2d067d 0x3541888233119a) (w 0x35a443e8c591186 0xebc4638d8b1172 0x3560c4866f17be 0x8cc46686ef0c2d)))) (q (q (q (w 0x79428286bd0d1e 0x62441882d503d2 0x140c29d846e9663 0xc42ff88c907da) (w 0x231c06a8b311196 0x1e4461885d075e 0x1a46b4887d18b2 0x78c0f28b990496)) (q (w 0x362c45c883103d2 0x7441440d58312 0x1a1a0c4c0170036 0x1a5455b43af841e) (w 0x21243b380808d0f 0x92c5cc869305c6 0x35cc30b861b083a 0x2400281e50c76))) (q (q (w 0x1613c81e903c6 0x14142e481b310b9 0x12b4205427989ba 0x1cd436d85389063) (w 0x2d6e36d85329663 0x233c2d685b30311 0x2f7e2b685168313 0x35f2616c6750e29)) (q (w 0x139c2e54c5986b2 0x35a608a8538996b 0x5926b6c4410b85 0x20a26c5c12b0112) (w 0x5941a180930632 0x10ec09382311b16 0x10ee6c5843f0a3a 0x22ea414c6391ae5))))) (q (q (q (q (w 0x36a26afc0d51abe 0x80c1374d738d36 0x36b618b833e9b53 0x226c0e9873f07a9) (w 0xc9c45e837706a2 0x22ec0f181e71abe 0x2ac443e4daf81aa 0x22ec4628daf1b67)) (q (w 0x2ac445d4daf81aa 0x15044ef4ab181aa 0x366e31f8d9a93bf 0x230a6ddc1d51135) (w 0x33444ef88cb1b36 0x226a6ddc7431b76 0x15045684dbd8b02 0x23446de8dba95a3))) (q (q (w 0x79c36786f51b5e 0x36ee558887d03d2 0x10ec46689c31195 0x59221dc8291b36) (w 0x230c04f8829824e 0x27c2a1443b8876 0x5a26dec16902ca 0x2543028a5908c2)) (q (w 0x233437386790bd2 0x191431d88cb1186 0x1a412586330c82 0x22e441481e303ca) (w 0x10ee6d788d10876 0x20bc00287f10849 0x149c59684c10b22 0x166d7827f0012)))) (q (q (q (w 0x242c888231059 0x1ca2004c27f001a 0x12bc20786e70cf2 0x14542b181970076) (w 0xb8c139400d87da 0x18cc3298c451732 0x148413c841108d2 0x150c21f80050012)) (q (w 0x21f46d7851d02ce 0x26c42e40059192 0x91c32282e31186 0x3400280690496) (w 0x7941a888bd024e 0x1b3c37a8daf11a2 0x78c193837703d2 0x35445d889b0876))) (q (q (w 0x79c558887d1b76 0x21f421d83531172 0x79c19540059562 0x2606a88bb03c6) (w 0x226c0de800501e2 0x2d42002cab110fa 0x27c0b3400d8d3a 0x9e626685e084e7)) (q (w 0x231213fc3171639 0x6c41e64005800a 0x163788004881f 0x231a21dc56d1585) (w 0x118636a800513fe 0x231a411c3771435 0x92a417c0050252 0x1a41a988b91402)))))) (q (q (q (q (q (w 0x231c0f2816702d2 0x78c00480f1000a 0x5a6417889b037a 0x160c42ec0410815) (w 0x1b9c39386070c0a 0xc9c1bb8b270db2 0x366c46586791136 0x5a429f88c51186)) (q (w 0x1446381e303ce 0x23120b4c0d51176 0x22ec004c00901fa 0x5a60b4887d01aa) (w 0x22e633f84fb0d85 0x1c8a464c53f1389 0xddc36d8b27170a 0x20bc19384610a66))) (q (q (w 0x1446381e303ce 0x5a431980d51176 0x1bbc61888cc88c3 0x1b6c58d88cc938b) (w 0xddc4658b270c8e 0x79409783271b36 0x22ec0f481e303ce 0x27140b4863301aa)) (q (w 0x231c462853f1186 0x21f20b4c461000a 0x35445d81690012 0x226c50581888013) (w 0xddc0048005118e 0x22ec0f188d1064e 0x1cc2002c1e701aa 0x357c00240098dea)))) (q (q (q (w 0x74c4678ae6800b 0x22f444d8351105e 0x35445d8db3000a 0x357c45e4005918a) (w 0x5a639b800481ab 0x14468873f01a9 0x140c5e8400582d2 0xde01b888481ab)) (q (w 0x1ff20b4c3e31005 0xf8c400418987c6 0x7961f185e683c7 0xda0f3c53b0b45) (w 0x1cdc34341e99a6a 0x168e39e8b7288c3 0x30122f3c6351691 0x18d464847fd8c6a))) (q (q (w 0x1ed618187b49003 0x2a32401cd2f006d 0x113401b482f8dd6 0x21f63738c0a889b) (w 0x326a442c7371b4d 0xd4c6c5489b8cbe 0x22f637e89f89177 0x313a461c63517a5)) (q (w 0x123c3bf48c58ae2 0x231e1a48b328eff 0xf2465c6431799 0x1cfc599403d8dd2) (w 0x233e3798526919b 0x292a468c1d31aad 0x76c66a49c5852a 0x27fe3278b1893f3))))) (q (q (q (q (w 0x2e5a500c49b172d 0x1bc46e74a1b8ae2 0x18ec32089729497 0x341c043885e94b3) (w 0x21c431a8872951b 0x32cc5ce85149563 0x113c27184df00e2 0x1202573c0050896)) (q (w 0x17fa58cc5650ad6 0x316a58dc5e503e6 0x2c946784b33803a 0x2bbc51e88889693) (w 0x2dce31a8b1a947b 0x24845368823120d 0x7e419548238c7e 0x88c036824a970b))) (q (q (w 0x2e660028cf4972f 0x351a51dc7391475 0x2f643904b9d8e7a 0x2f4e2c088a0979b) (w 0x27ee37f857b13f5 0x2172602c4ad0e4d 0x32cc58c4c0b8956 0x30c60028a6d0a32)) (q (w 0x1bcc20b81170a4d 0x17742808546988b 0x105c30a4c5b8bb6 0x25dc5da4c918bca) (w 0x326e37e86e4976b 0xe9e34083a70e4d 0x33564818b691131 0x1492678c6cd0655)))) (q (q (w 0x4c0894cf5822e 0x107451f41138032 0x146848521022e 0x34264108594947f) (w 0x142c29c4d2f8f8a 0x351e2b485149a6b 0x1d6c5cc8d578902 0x2a0428a4d5f800a)) (w 0xa818ae2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,35),(4,17181687931),(5,1777731),(6,1139542113069310141),(7,9002857884217955917972),(8,14794586003383372529668),(11,1053962173398220933),(13,1053962173398220935),(14,1053962173398220947),(15,85771705958532),(24,8412530502476195242009),(25,544758906216522944908151144581),(27,548888),(30,633901773084911518939671339176),(80,140754468741327),(83,219906553888814),(99,4353900032388126400519),(106,68009493737162028201681029),(110,1153049061915754605),(129,3837107435808439205893),(137,98966516703367),(142,122058744234141),(145,968373436022988947),(153,7933045805483725848723),(156,999917878962151559),(171,810740302977540228),(174,8560302678878136598664),(180,222108194734179),(184,698235057715145910666859528210),(188,4899495977),(189,9224371956933029240979),(190,122058341245070),(194,932341890627543180),(196,218259904036963),(241,224307217989731),(242,213861857525859),(243,123709488177287),(244,5704802357),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(266,887308094182588581),(267,564557484216872358152156381316),(274,1324083581899038726),(275,1324114368224616454),(276,1324114368627269638),(278,8634116660276118233255),(281,127008962699465),(307,553978492321488944),(313,65289410611503914898604180),(316,77379554494593114159308960),(319,137451571470493),(321,14794766160564486242338),(339,563003286044188704),(341,10884011393588319059984),(368,292766964148076561),(379,1053948428160475281),(391,1842004136921817106),(393,1126003273486475421),(394,9445746396616225120464),(408,846777897163456660),(413,12349513878),(436,1787985130246430726),(438,88520819679252),(440,9298023808193998979227),(455,1053948428361777309),(457,1053946228801650845),(460,14899749045),(467,1153060607593193645),(469,1139539361270186141),(470,5192923325413826708133835431026844),(471,9335097462319832539309),(472,127558852845743),(473,1135011022027219100),(475,21341143103),(476,32038895686789422668677154),(477,4501537034271128436773),(494,80273342496835),(498,108311694327940),(499,109411205955716),(500,116008275722372),(501,124804368744580),(510,11953868503918762827780),(511,11953940561512800755716),(512,11953940565911115702276),(517,112163609419908),(518,125357748953220),(519,436884902009765913),(529,12027664488512367419398),(530,12027736546106405347334),(537,9335151507164830122148),(539,963883583378350214),(540,1035941177416278150),(541,4612122914324513988628),(542,1035945575865442438),(550,15101206595),(555,125906229469332),(556,8781713156154913759408),(558,5839020054),(560,2072807),(576,15053020595190753755202),(578,112709740839044),(581,113809252466820),(584,120406322233476),(585,1099007516057419927),(586,12953395335),(607,4353900032388126875727),(616,122608969900183),(626,436899746557460497),(636,12953493527),(648,119861130453138),(661,14161330326),(662,71637415128356456089854150),(666,972895731106496665),(698,981902380337037398),(708,138553499295900),(710,15453999626671632325746910228285415430),(715,11946606631),(721,123709823844559),(736,58830852235332),(755,56631627399206),(757,15436906723),(769,1031425481885646996),(772,1062977070777794724),(775,131401304367238),(780,269902968788186869195566759980),(784,1076488417469587590),(785,591805161919245383289701458056),(813,1049465172316979241),(824,106115020071057),(826,1639370194458083372),(827,1639378441399271468),(835,17181941991),(838,1135037413527748780),(840,201218077802574),(841,201218077605934),(847,9445795942808591663279),(853,1139544861848379576),(856,70730204196258027646017668),(867,51682885394454),(893,1819522427433730106),(910,2072791),(915,1153060608667254972),(917,382838957232504857),(933,14351864145614343290884),(934,999887088743792787),(935,14499438098204019703812),(936,14647012050793696116740),(937,9445602263833815408807),(938,14352044302795457003554),(939,14942159955973048942596),(940,3318039),(941,15089733908562725355524),(942,1126034062429536443),(945,3252489),(946,3318025),(947,3350793),(950,3285261),(952,1643869942170574854),(953,3252501),(955,3318037),(956,3350805),(957,106115557138499),(959,1135034664748851407),(961,1067481767030931621),(962,3350807),(963,3219739),(966,3318049),(967,3350817),(969,3219749),(970,3252517),(971,3285285),(973,3350821),(974,3186983),(976,3252519),(977,3285287),(979,3350823),(980,14499618255385133416482),(981,1787960941393371154),(982,14610298719827390726178),(983,1801471740275482642),(984,14905446625006743552034),(985,15089914065743839068194),(986,12953550993),(988,3285297),(989,84023517487858735846146057),(990,1751932144374407186),(991,1769946542883889170),(992,1819486138784964626),(993,14352044320389790793794),(994,14499618272979467206722),(995,14794766178158820032578),(997,3219773),(1001,3350845),(1002,3187007),(1007,3350847),(1008,129202415255684),(1010,3219781),(1011,3252549),(1012,3285317),(1013,3318085),(1015,3187015),(1017,3252551),(1018,3285319),(1019,3318087),(1021,14942340130748496445506),(1022,60480052568102),(1023,14610298737421724516418),(1024,56631627014151),(1025,47834460610569),(1026,1801508028924248122),(1027,4353900032388327940143),(1030,1040453574143320214),(1031,3318097),(1034,3219805),(1035,8560194582591139094664),(1037,3318109),(1039,3187039),(1041,633901768398830475038045937705),(1043,3318111),(1044,828750302635262088),(1046,1837536825943212090),(1047,1031425481885720733),(1048,130305551278212),(1049,3219821),(1051,80273342496875),(1055,756685010740740136),(1056,215511728767022),(1058,1026900988382969956),(1061,900800198816596040),(1062,80273342496852),(1063,864771401797632064),(1064,1134987379439861884),(1065,963850593599782998),(1066,1035908187637710950),(1067,684627416702812184),(1070,112163609419941),(1075,657604719426961424),(1086,1153060608197230779),(1090,139103590326429),(1091,1008886589873487968),(1101,15053034108739421585474),(1106,1053969318747144342),(1116,9445872504003465158832),(1117,761196308224704647),(1118,9261130317297867784340),(1119,12148088998),(1120,810728206269186100),(1121,59380540940324),(1122,68726255427661),(1123,1153050160420790432),(1124,8523364151435908554902),(1125,3726625152843020312601),(1126,1053948428026290336),(1127,56630687875094),(1128,1053966020816117913),(1132,3984965149811403989012),(1144,864775251229179968),(1155,3984965149812410720297),(1166,3837377668281373466660),(1168,3837377668281373466665),(1170,1134992872366907445),(1172,125357748199465),(1174,17613609731752801004877582749682155524),(1175,119860593524820),(1176,17613609731752801004877586598912491526),(1179,604183654732200676539210301577),(1180,65289410679062857581273238),(1182,9445804950009323200717),(1218,56631157776457),(1219,56631359103055),(1220,6936804533563372576901),(1221,8302025743848535761056),(1222,9002880402216092672153),(1223,972895731106570438),(1224,382835107532316694),(1225,77380587570815733899436182),(1226,1071984270166614182),(1227,140753462083795),(1228,140754468774108),(1229,999917878962176153),(1230,6936791011218812985484),(1231,84122774044758),(1232,1013428127551529110),(1233,1067452076055625780),(1234,1134995625105686592),(1235,833250047998459944),(1236,4353927054535982620742),(1237,1139544860908855484),(1238,32040039506532928642973762),(1239,1139544861244620988),(1240,139102986444981),(1241,8302034753247350628512),(1242,1013430876934512800),(1243,1139534415548293293),(1244,15973728379),(1245,8597047484457519939624),(1246,8597088054792686436376),(1247,101715093749800),(1248,101709120864280),(1249,127008962560169),(1250,563007134804353069),(1251,1013428677844287638),(1252,8006751703237483102272),(1253,1153060609204256956),(1254,999917878962102407),(1255,6863004042621361627236),(1256,1026943867390058592),(1257,1765424249612419078),(1258,707149814161391758),(1259,75867068878839691840135316),(1260,55617266144289887205113992),(1261,1053948428160475305),(1262,833251703238688808),(1263,9445746396615218036889),(1264,977366891314806856),(1265,1153060608197492924),(1266,2150158270771006118241827568320546),(1267,16040542380),(1268,1153027620096901289),(1269,968384434159108228),(1270,6936804533563641110676),(1271,1153051262549622959),(1272,9445872504003733356719),(1273,1153027619828400281),(1274,101166412382343),(1275,12349259923),(1276,8634089642527449915542),(1277,1153060607526084765),(1278,17614360195764927671581866039235985412),(1279,633901773380122498155723169949),(1280,5704917069),(1281,101715093651496),(1282,101715295805480),(1283,101715094102056),(1284,1153060607593390268),(1285,1153060606586618013),(1286,1153046863831597156),(1287,1071984270166769833),(1288,1139511872942481556),(1289,101166815191190),(1290,6641553030194527731764),(1291,725163659089313856),(1292,725165861937872960),(1293,68725181653069),(1294,1013428677844189334),(1295,116010826121366),(1296,1153045214162190489),(1297,9445872513899069612189),(1298,9445872513899808129203),(1299,8560118007651766665352),(1300,1153027619828342944),(1301,9445872504002324045993),(1302,123708011364494),(1303,17181876446),(1304,77380587377133458709258393),(1305,7969898747490334834833),(1306,65288783422205409042309253),(1307,9003029041897000100018),(1308,743151116342337574),(1309,139104194666718),(1310,900803498021822473),(1311,160630891546948053997577512417430362701828),(1312,17181941982),(1313,1139539361270243502),(1314,130300517498940),(1315,1053941830486565009),(1316,2150183033198643116711202311913476),(1317,3837386691425359011907),(1318,436899746759057425),(1319,139102919516317),(1320,9002839869819446263869),(1321,73753182904656193364131925),(1322,3837377660034230853670),(1323,128654874362028),(1324,126459138875433),(1325,562985691710398496),(1326,3726683695789549985833),(1327,8412616123095850721344),(1328,77380034150470326601253037),(1329,1153052362061512877),(1330,633901471222454571343560704204),(1331,16845750444),(1332,562985691106377760),(1333,1153027619828400285),(1334,55531511914569),(1335,114905475416096),(1336,130300517498972),(1337,633901471222454571343560442028),(1338,3726571104149598183449),(1339,999901932352151702),(1340,184665178586136593),(1341,8412616116498780954676),(1342,563017029805154357),(1343,53332421550148),(1344,68727664713805),(1345,8302007721203017785480),(1346,8523395679932774531204),(1347,81919790981188),(1348,1098981675520925860),(1349,6641476438213530296372),(1350,497706605884873588310320414736),(1351,563000535318700052),(1352,4612100396326712680473),(1353,475423382946137693177195593753),(1354,1040441476293132328),(1355,4612172464368527114300),(1356,3837251568591855493145),(1357,1053948428361834670),(1358,864795044452089920),(1359,16779165791),(1360,120960977617053),(1361,9002839869819446468756),(1362,382835108740366361),(1363,810733700538114069),(1364,756683907134595081),(1365,12064648055249806393410),(1366,53332018831428),(1367,83019436843078),(1368,1035953268285317136),(1369,1949915),(1370,122606351818844),(1371,17181941998),(1372,238708374114467845),(1373,3726571094801937383432),(1374,68725651497020),(1375,62870636653085369849487502),(1376,68725651243059),(1377,563000534983155732),(1378,7674624745369370738828),(1379,3726571094801937383449),(1380,7748434238013413949587),(1381,1040437078246555688),(1382,8412616123096320614464),(1383,113260906021007),(1384,68009493773195773224362132),(1385,83021047455814),(1386,292766963879641105),(1387,7674638264415596716168),(1388,9445746397715198877729),(1389,707149264137011284),(1390,141574248130456179305083031190782160961570),(1391,1153052362061488304),(1392,3837251556495415623705),(1393,66497856833787026402869393),(1394,1076488969305669804),(1395,144297005506027315841188187230833469628437),(1396,118761685827731),(1397,77379960358994280560591015),(1398,137454054727873),(1399,900799093062967305),(1400,17181917409),(1401,8412616123095850680340),(1402,382828510462550021),(1403,12349489175),(1404,15973769438),(1405,109413756452999),(1406,1071984270167023791),(1407,118209849475225),(1408,604180027954741832651149353093),(1409,9445786914167316545693),(1410,77380587521266241387438240),(1411,9445746394417134690464),(1412,77379554476576516559077533),(1413,8486331034106244432025),(1414,65289410679057909577621637),(1415,9445858993754741342386),(1416,1126030755236642848),(1417,6936804533563037032601),(1418,9445602261634389500064),(1419,1071983716719779985),(1420,123314344747336099095494722),(1421,3837386693623106936873),(1422,1126003273486450845),(1423,1013428677844287686),(1424,1126026915335430311),(1425,1013416031648415904),(1426,126457259827241),(1427,1153060609606852796),(1428,56630687899670),(1429,999895335282327687),(1430,6308945942),(1431,604184865318294815096062640276),(1432,1071978771534889110),(1433,8634058124478226407589),(1434,999895335282327697),(1435,127008761258150),(1436,8449437547608159715461),(1437,17181917295),(1438,131403989008559),(1439,1153060605177249967),(1440,4353927054535982620710),(1441,9003029036947452944562),(1442,9445602261634188050582),(1443,8301827554674377588872),(1444,126457260343401),(1445,463926292795432998),(1446,9445872505100560695477),(1447,1153052362061512849),(1448,1139539361538744494),(1449,140753461772454),(1450,1071984270167023814),(1451,17181687980),(1452,12349489305),(1453,1130525566757953686),(1454,9261364533069014925476),(1455,77380587570812985120686244),(1456,140752387948716),(1457,9298185943824139460677),(1458,125355601207437),(1459,12953493654),(1460,1482905),(1461,8486403092793753395252),(1462,4058752127208035762214),(1463,1153051262550073520),(1464,810733703222796349),(1465,463926291520200745),(1466,1026930678283706420),(1467,15503655081),(1468,127005606879398),(1469,810732055700734004),(1470,1071984270166999209),(1471,15503999145),(1472,15504023721),(1473,454896551270432809),(1474,454892702778163205),(1475,4949472510446778586668704984178836),(1476,4624934140076169162931527503552660),(1477,4612172464368527310884),(1478,752191854459879465),(1479,307041168527758110209454997538),(1480,6678428501746964791380),(1481,25994340245067289839321092),(1482,127008492937417),(1483,3837386660635610390535),(1484,247610980104290664207699984388),(1485,118209647976595),(1486,1013431976714305681),(1487,122105418783587037975224354),(1488,981897982156210240),(1489,14429913266),(1490,127558852821167),(1491,16980386014),(1492,727940178934465571109608914950),(1493,3837283095438648746009),(1494,4501537038671322587186),(1495,495453140528414790),(1496,16779165911),(1497,1098981675319328805),(1498,1026940575633997924),(1499,139102986346653),(1500,14899749036),(1501,436900847009046560),(1502,9445872510600199241915),(1503,16980304065),(1504,1026918033095172228),(1505,58830852235300),(1506,105563921317904),(1507,15973490865),(1508,77380587633871627382005948),(1509,3837377671030823256069),(1510,77380587633871627313913876),(1511,67405289081771745413832844),(1512,62871559003799854209179781),(1513,1139534415615492160),(1514,16980361409),(1515,16779108574),(1516,14831755284),(1517,869298094323663008),(1518,127558852591782),(1519,68725986992148),(1520,139100905971776),(1521,328785314934104086),(1522,563003285440167968),(1523,16912310332),(1524,14314961665113761153068),(1525,309517654212963832241597022242),(1526,106115557138556),(1527,59244043661675621210194053),(1528,3837377657284981891077),(1529,140750441906321),(1530,8389484636),(1531,1153048511958818992),(1532,68725651243067),(1533,7416383839137124458629),(1534,6174711875),(1535,1139544861982597308),(1536,1098981675319459988),(1537,999917878961684551),(1538,9445872497405053149372),(1539,2072798),(1540,2072671),(1541,121509458256037),(1542,106115489988765),(1543,37480722203628425615786028),(1544,579421832443704368595286917192),(1545,37480722203628425615786033),(1546,743151115872550920),(1547,106115489988768),(1548,262462633281657466569179283472),(1549,3984965149810598518789),(1550,869294245697290397),(1551,12433582936723997425730),(1552,262470492148165809933201719312),(1553,8523332621290513662088),(1554,1639378441399271473),(1555,207996898847158477818943389702),(1556,1098984424568430740),(1557,207993875794582045163639586820),(1558,110016861820443817507520556),(1559,16980492510),(1560,17614319707706164307739722080800120838),(1561,68725651152941),(1562,35667149065323536305479750),(1563,37783285785506448125870117),(1564,591805464962424588981524570308),(1565,262462330828850641226625728530),(1566,1139542110049312935),(1567,1135025313731870844),(1568,35667149065323536439697440),(1569,67077122334770),(1570,463918595274121235),(1571,139101174407332),(1572,139104597278908),(1573,139101174407316),(1574,1153039714992750656),(1575,55531511914573),(1576,68725651284027),(1577,3837138965954975301639),(1578,1153049063459520688),(1579,486445941273698372),(1580,6678482547142590365841),(1581,77379554490089514397335704),(1582,77380587498728999045275796),(1583,17181941935),(1584,752158315127275528),(1585,139102986404021),(1586,468429892825489444),(1587,108312969494662),(1588,1382790497486574173689316830798016512346079236),(1589,14429864102),(1590,31435797993673398038110247),(1591,121502545199136),(1592,307042075775525141743355133986),(1593,128655813984433),(1594,990891432146198592),(1595,1135006621967024192),(1596,17181794526),(1597,328785314934104084),(1598,17247993920),(1599,869294244891885692),(1600,9261364504478491115668),(1601,3837377684776262672452),(1602,17181761758),(1603,999917328869679127),(1604,70125667467949770584162437),(1605,137997098778716),(1606,8781695141208057897161),(1607,127008761372873),(1608,35667370430758769629257801),(1609,562985690770808864),(1610,8523395679932774949014),(1611,62871558931740610098405425),(1612,8560262142083443769477),(1613,1139544861311647922),(1614,14429913269),(1615,727944410248868925175312482310),(1616,17181917359),(1617,936844940499099788),(1618,9002857884217016221843),(1619,292185285143143903719556767776),(1620,3579091732646768861193),(1621,8707917172112205938857),(1622,12027664488512367419431),(1623,32946918275626545650696196),(1624,269901155104287022974534983741),(1625,123615801299355078483943430),(1626,436899746289025041),(1627,101167016566953),(1628,127558852591785),(1629,981897982155882520),(1630,120411020517574),(1631,10773389459995748507652),(1632,127008761258182),(1633,454914145603756037),(1634,67099995143061338853965862),(1635,563017030878896181),(1636,1076486768202145926),(1637,436900845800595473),(1638,60754721230774898969837608),(1639,122603466055750),(1640,1153060609606852828),(1641,6198813159129051332648),(1642,138546787024920),(1643,15503728817),(1644,3837377677628094857224),(1645,1013428677843796115),(1646,1044961021390258340),(1647,9445777926760882086064),(1648,579421832443704351003906195496),(1649,131404995559591),(1650,16980492481),(1651,7969961822626411495577),(1652,7785431306752970793092),(1653,50780529785106249844572200),(1654,972878684850626695),(1655,8634058124478226169896),(1656,54429382639636),(1657,8560194582591139020881),(1658,531476438914899987),(1659,999897533231784070),(1660,10134208599),(1661,62870636653085369849487496),(1662,7121271971551957483677),(1663,310368759222208376348527636174021447032905),(1664,9003056068993060610221),(1665,9003074085041173471396),(1666,55616491367525793297211525),(1667,6678478045741919027240),(1668,1765463836863447118),(1669,140752992010415),(1670,1035923583082487959),(1671,12349259815),(1672,50583239565337),(1673,37480722203628425615786021),(1674,160630891364396463137371789455407859310596),(1675,9445786930110839324829),(1676,1153043562747019436),(1677,1035925232349929606),(1678,9445795942809799827632),(1679,8449437547608159789189),(1680,454914145604149268),(1681,436899747497435168),(1682,563003285842878496),(1683,563000535318634528),(1684,9445746397715736633504),(1685,9445746397715669524640),(1686,52232909922324),(1687,32040076422541273222185026),(1688,68725986992195),(1689,46733808017433),(1690,999919528229519510),(1691,17181687983),(1692,1153043562142892182),(1693,8634089656273023344775),(1694,12349391001),(1695,554661821920322225003855773841),(1696,9445746397716005183689),(1697,16980418780),(1698,59380540940355),(1699,68725584339012),(1700,1013431976714698912),(1701,73752924452054386326274181),(1702,1044962122311262409),(1703,2535563673064706809012201162506256),(1704,140754267463902),(1705,1013431976379072665),(1706,563000534513369133),(1707,1010196854899825853960200683586),(1708,17181712591),(1709,12027736547755672788998),(1710,328801260268757000),(1711,170158797759864815615706548080821821030404),(1712,7969898764533436194951),(1713,9445872506202152771741),(1714,1153027619828342937),(1715,307046308122842568501047607354),(1716,999917328870719511),(1717,8449478083853298245780),(1718,3579091739247060246597),(1719,9003029036946714640556),(1720,17181819105),(1721,1153049061848850608),(1722,2097359),(1723,123709488152729),(1724,1139544861244301469),(1725,9335151503315935076509),(1726,6789163011584847675537),(1727,292768063391268881),(1728,1153045214162190481),(1729,999917878962176135),(1730,9445746397716005191837),(1731,328780366661992465),(1732,5839044630),(1734,1130525566757953671),(1735,16980386007),(1736,1153045214095024288),(1737,8449478080004202143892),(1738,1139534415548293277),(1739,184665178586120209),(1740,3837377684775725768740),(1742,1013430876934635680),(1743,17181581519),(1744,999919528296767623),(1745,562985691106394148),(1746,7563957791726800871560),(1748,70124486732196270763475077),(1749,2072751),(1750,12550865062),(1752,68725986992196),(1754,752158315597078536),(1755,6567716487362532155400),(1756,999919528296767638),(1758,554661821920362761248994148500),(1760,101166211055763),(1762,8560320698773868535972),(1766,201218077605927),(1770,1040432680939102358),(1771,14161477782),(1772,98410317651988),(1773,6308945990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080943,get4 s2080943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143a5876f0201 0x366e1ac8dbc9b17 0x221a6d3c29503fd 0x19a45724daf8242) (w 0x176a6d9c63115cb 0x1604394427984f2 0x36fe2d085389b77 0x370e27d857f0bb9)) (q (w 0x17726e3c34f0689 0x15d26e4c4ed0b4a 0x8c419f4dcb8b36 0x3f446c4dcf869e) (w 0x3e188800e9ba3 0xb826e9c3830e2d 0x16c29b42e1835a 0x1fe4212405780ae))) (q (q (w 0x377e5ec85d89bbb 0x69a395c3090e55 0x171a6f0c6290c1e 0x24c26f1c5c90936) (w 0x144fe4931800a 0x2b760028adc93fb 0x423a5c0050e95 0x143a74011800a)) (q (w 0x1d6e002875a8e9f 0x1d5a3a8c0050ea1 0x143d84757800a 0x1ece00287b28f63) (w 0x1d523d6c0050f59 0x143d44755800a 0xa0e00282828f53 0x2e4a5f5c00517d5)))) (q (q (q (w 0x144f24b93800a 0x30ee0028c3a93cb 0x30625cfc005173d 0x145c74c19800a) (w 0x31a60028c68971f 0x309a615c0051855 0x146384c27800a 0xee600283b898e3)) (q (w 0x163268ac0051a29 0x14496458d800a 0x160028cb2925b 0x186a659c3531131) (w 0x7cc46f4de58836 0x139c43c4de792be 0xa8435e4de9929a 0x1d2c3af4deb855a))) (q (q (w 0x145c2a78d669bdb 0x20143674d678d9e 0x5c00d8886900b 0x1ae26f7c96f003a) (w 0x12026f8c67f09ee 0x15ec65d4df38eb6 0x135c65d4df58b06 0x1cec6728a410aaa)) (q (w 0x1ba45ff89b10962 0x75c1eb4bff873a 0x143409a85329bef 0x37ee33c86c29bf3) (w 0xcaa602c4ab1809 0x346724dfd83e6 0x289636e8a24801b 0xcea672c0fd1151))))) (q (q (q (q (w 0x15c0b34dff869a 0xd441a04057825a 0x106400281e2825b 0x1d3c4e94e01882e) (w 0x29e14180a693a7 0x362a544c34b1511 0x16443ff4e0381be 0x8ac52b4e058b26)) (q (w 0x2ce252bc3450682 0x18c259cc10f069a 0x21743034e078462 0x19ac33384890c0a) (w 0x15b439389829c13 0x25da705c6670ac6 0x191c3154e0d8c12 0x38460f9824e9c1f))) (q (q (w 0x384e31580650c51 0x31e270ac66b0cd2 0x14a463c4e178b1e 0x31e62d08c789c33) (w 0x1fcc2124e1b92de 0x3940b74e1d8ffe 0x4ac3f04e1f82da 0x6bc2e54e218242)) (q (w 0x389607e814a9c47 0x389e334866d0e5d 0x19a46b84e298e7e 0x33ce2088cf29ae3) (w 0x343619f8d0d0681 0x2ec2715c56d12b1 0x172a5d8c6690cda 0x1d6c6ee4e2d9c56)))) (q (q (q (w 0xd1c2088aae9bbb 0x1ad47134aaf8c62 0x19a43358b7c9c5f 0x181c10a860496fb) (w 0x19ac33382891c63 0x38d608581649c67 0x38863f08e2113ed 0x5b271bc12716cd)) (q (w 0x1cf435c4e39825e 0x199c33485071c77 0xfb41f98e0c9c7b 0x14a439a4e0d8cce) (w 0x123c334866d086e 0x19a43368a9e8a53 0x32346ed8964953f 0x14a454f86690cd6))) (q (q (w 0x18a2294c4111c2a 0x1482646c66b0cd2 0x38fe20886f1153e 0x59c085810507cd) (w 0x4bc45a8e4183a2 0x934034807f112e 0x2594215894b0c8a 0x18ac70a821d1c7e)) (q (w 0x19ac3348c8d0a52 0xa2418288e905aa 0x2402294c28d1c52 0x2bfc1a68c8d9c22) (w 0x1a404783e70632 0xb5409788b51c82 0x25dc319830511d2 0x38a414682890c8e)))))) (q (q (q (q (q (w 0x323257fc4350a52 0x32364bb82d50062 0x2bfc44b807f1c36 0x252c35a863311d2) (w 0x147429486470c9a 0x323603f8c8c95ff 0x2bfa721c3a91305 0x2bfe29486b51c32)) (q (w 0x9240f98dff1201 0xb546468897025e 0x87470d851d12ee 0x19ac3348aff0c62) (w 0x252c35a863311d2 0x2bfe29486470c9a 0x10dc1888063068d 0x8740f986311202))) (q (q (w 0x19a403f824d049e 0x23a416a866b091e 0x18cc57f864d1296 0x3236294864712ee) (w 0x25dc22783f312b1 0x153425e8df29c33 0x149c22580df0936 0xfcc28c85150a42)) (q (w 0x1dc4ac89350cba 0x104421b80451c32 0x25dc4a588e9091e 0x38461b407792ca) (w 0xddc4c18a971b16 0x3c419b83310dd2 0x25641f985190a2a 0x1c44808311069a)))) (q (q (q (w 0x9340f5802503e6 0x1dc318821d0492 0x25943788c8d112e 0x24d4335866915fe) (w 0x252c31988e905aa 0x14a432389770c9a 0x25dc4e7860680ef 0x19ac333828f051a)) (q (w 0x14a650f8532866f 0x273e21b80630689 0x2bfe21a8e3f12c9 0x123c57f8bb1086d) (w 0x19ac3348e0695ff 0xa3c1448db2991b 0x974314428f8cd6 0x1dc3358669051e))) (q (q (w 0x2bfc3268b7c851f 0x34f203bc077051e 0x6ac537428f86a6 0x225c29f8a3508de) (w 0x1041f980fd1296 0x99410d85ff0a2e 0xc7414481eb04c6 0x1dc4be89770bca)) (q (w 0x25bc394856312b2 0x199c1c089831b76 0x245c45a866d06ee 0x1adc237421b9c52) (w 0x3f444b853f013e 0xe044c1872312b2 0x245c33683770cce 0x252c28b83ed1c52))))) (q (q (q (q (w 0x1ca42b189591c1a 0xddc33383811306 0x99671489170cda 0x9942ff83250a35) (w 0x19b439485630436 0x25dc2f286350cce 0x260c1bb807712fa 0x38a448b89590702)) (q (w 0x199c39b87268437 0x21dc26e8a4c84cb 0x199c33483010d72 0x1c7c526ce29122e) (w 0xd1a38fc2650ac6 0x34f60a48aff822a 0x19a433685a90e69 0x6c414788969b67))) (q (q (w 0x245c16a83cb1b77 0x381e6d9896f1c52 0x260c2e3856304c9 0x245c1bb83810782) (w 0x1cd42c7896f1c52 0x36cc334866d1c0e 0x9946dd83cc84cb 0x245c16a8db312de)) (q (w 0x81c3f042659c52 0x31641358125023e 0x22d443b810d0132 0xb541ac83cd0366) (w 0x225a1acce29122e 0x16a44b78359081e 0x1cd4714891705aa 0x99448086690cda)))) (q (q (q (w 0x25dc375833686b3 0x4c409b87e0866f 0x22d41a583431312 0x31661bb89010dae) (w 0xd2c18884930685 0x994480835918b2 0xa6c14f85fc84cb 0x9965d8826486b3)) (q (w 0x124e1bc837f0f65 0x316629f809b08d9 0x256458dc3f31635 0xc444808e3312ee) (w 0x7cc4bb4dbb8dae 0x1dc6dd897c9c0f 0x7c41274dbb91d2 0x5346dd8afe9c33))) (q (q (w 0x23a431d81b100fe 0x245c132807712fa 0x38cc7034e1b9c52 0xd1c1a686d71202) (w 0xd1a703c8e9068a 0x386c44b81271b76 0x25f413288e90c76 0xc1471e896f00ee)) (q (w 0x38a4146828904ca 0x37b66f680809b77 0x245c0d882a712b1 0x49c7034e1b9c52) (w 0xc1c6d189009c0f 0x381c1a28347069a 0x163c70d8897024e 0x1ae439b89830e6a))))))) (q (q (q (q (q (q (w 0x19b46dd894b0a0a 0x25bc48b86670cd2 0x38a413283051c7a 0xf2a132c28d0512) (w 0x28d43f042898362 0x35f2182ce1f19da 0x99251ac105023e 0x15a438942659c5e)) (q (w 0x36cc4b74ced8dee 0x4ec50f85389b67 0x36ee0948536943f 0x225a703c1ab0795) (w 0x14ec29f896f0362 0x38f603f824e9c37 0x16602c825b0471 0x199c12e82510c0d))) (q (q (w 0x2e3a12dc2650cd6 0x1ecc4244b8f8e22 0x19421c4e3f8d26 0x97412886089c8b) (w 0x39260f583269c8f 0x1c5c6d886cb1c1a 0x24044c1856d0702 0x38bc70486eb0dce)) (q (w 0x245c6d989591296 0x107c5244e099c52 0x1b2437b8b990c36 0x1c6c01680f70942) (w 0xe045618db10e2e 0x99410e89350cba 0x17b403b897d0dde 0x38a448b8e09087e)))) (q (q (q (w 0x107e6d989590ada 0x1bac4748a390c0d 0xb543358667066e 0xcde2f68265043a) (w 0x260c373825b1c65 0x194c19b8901083e 0x36c44c143379c12 0x96c72386e707da)) (q (w 0x199c19b863b11d2 0x256403b897d04ca 0x382c526425b9b66 0x11a46d989590d6e) (w 0x36cc1bb871e866f 0x107e12d831d0dda 0xf340d88b59112d 0x36cc16a86d7083e))) (q (q (w 0x99412c8e29122e 0x38840858d3e883f 0xc1429f822f024e 0x6c443b8897116a) (w 0xb541e681ab0366 0x36cc2dc828d00b2 0x96403b8e29122e 0x38142e1430584ca)) (q (w 0x3dc234875109ba 0x145c1f683fb07f2 0x1ca421085630a2a 0xe0410d898312ca) (w 0x19b420f830506ee 0x16449a86670cba 0x179c2088959051a 0x25dc71489171b66))))) (q (q (q (q (w 0x87403b897d04b6 0x106c618421b84ca 0x197410d894b07e6 0x2d042618959126a) (w 0x36cc31a85e70dde 0x1dc4be825b12ee 0x23a412e8265043a 0x99410e82d514aa)) (q (w 0x25f412d89770c6a 0x1843f0421b80ee 0x28d408680431b36 0x21dc44b88b5019e) (w 0x6ac0d981b11c36 0x11a423582590b72 0x9444ac8e0d1296 0x245c6d985e70822))) (q (q (w 0x25f412d89771c52 0x99402c825d043a 0xc161f6828d00ee 0xa3402c83ed066d) (w 0x96c4bb85e70822 0x97410e807712fa 0x2ec44b2425d84ca 0x256412e8518866f)) (q (w 0x86c480833101e2 0x976132825904a2 0x15b44c186e90e51 0x9744a58d210ac6) (w 0x199c336833101e2 0x36cc12d897712b2 0x94412c821b1202 0x36c4721425d84ca)))) (q (q (q (w 0xddc1e68305116a 0x36cc4ac82d504ba 0x86c4808e29122e 0x22d41a689d884bb) (w 0x245c0d581b1112e 0x1dc13280591c52 0xd8471f4059851a 0x1641e683cb058a)) (q (w 0x8e4124806103de 0x86c480825d11d2 0x130c16a865d051a 0x18d42f386ef1682) (w 0x25dc71489171b66 0x87403b897d04b6 0x15b4548405984ca 0x327c3ab87a480ef))) (q (q (w 0x17e02f84388437 0x259212dc02d1855 0x1ec63c8451082e 0x123c24488770a12) (w 0x976283894b09ba 0x1ff2132c56d14d9 0x32fc2fd428d843a 0xc2419343058bfe)) (q (w 0x107e71489168837 0x19a43368e2b1621 0x122620f88970362 0x3f4336c3f30a31) (w 0x1c7e3cc81fa8ddb 0x20d23f0c3f31a8d 0x1d5c5cf48b58eaa 0x7bc16e824e92b3)))))) (q (q (q (q (q (w 0x276660f84ea92cb 0x1226244873d12dd 0x14044b781b11c59 0x28e654f85c8946b) (w 0x293608b80f50295 0x2c460fa83fb0bfd 0x88c5acc4210bcd 0x25bc28388769763)) (q (w 0x252a60fc1b1035a 0x19a435f84dd146a 0x1ffa51ac0590cce 0x17242b3856f0982) (w 0x1d446b8896f0b96 0x53c02880df005a 0x2eac03f8453029a 0x18cc49a865d146a))) (q (q (w 0x1afc60f84dd0d76 0x197602c86670cd2 0x25f432c863304b9 0x1afc32e88e90c9e) (w 0x199c33480590d76 0x974716896e84bb 0x122435f84dd183e 0x107c02c86670cd2)) (q (w 0x1cdc4c1425d912e 0x12266b8825d84ba 0x12244b78e170b91 0x97435f84dd183e) (w 0x107c02c86670cd2 0x320c2e5425d912e 0x1b3a1f8c4e307e2 0xb043d944898f56)))) (q (q (q (w 0x1bdc2a687128cbb 0x2cb40a08516912f 0x45c08c875a92df 0x1be41be8714946b) (w 0x31e62fc8326983f 0xcea64fc3770e4d 0x19444e74cbf8696 0x123c5be8231191a)) (q (w 0x32361f68518939f 0x15ca52dc1b114b5 0x172a3e3c7c71032 0x2b3c0d34d218ad6) (w 0x366e4008d889ae3 0x358e3a385811ac5 0x14142e481b310ed 0x1af4704cdb309ba))) (q (q (w 0x383636486169c17 0x199c33486591c15 0x26144be4e0b80b2 0x9741a9851d139e) (w 0x385e03e8450939f 0x386e034854302cd 0xc2c363802d13a5 0x7cc5b98327065a)) (q (w 0x194c4be89771762 0x19a470486bd0c9a 0x4fc02c89350cce 0x274a710ca9f04ba) (w 0xc2c29086c70832 0x7cc490832707ee 0x1bc412e813f126a 0x2a7c4c243f7953e))))) (q (q (q (q (w 0x18a470a8436926b 0x25dc49a897d0c8e 0xe04710894b07ee 0x19ac47487371306) (w 0x19a45b489011c4e 0x245c12e851d091e 0x273c705894a84bb 0x1cfc48b8a9f04ba)) (q (w 0x15bc272425d9c4e 0xaf4162861687ef 0x97612e8336891f 0x2f5a19bc2231bc9) (w 0x15b438b44e58b6a 0xfcc6788a5c8cd7 0xc64564490183e6 0x24d60d98d7e922f))) (q (q (w 0x252c35e8a9f1c11 0x199c33488e90c8a 0x23a612e863300b2 0x141443b81b31471) (w 0x18e44a586bd09ba 0x199c3348b7d12fa 0x36cc12e863300b2 0x3fc3a8405991d2)) (q (w 0x16602c841e84bb 0x107e03681190295 0x12c333c0530499 0x28d42938669884a) (w 0x21de3e284810fe2 0x2cb429080511c05 0x3622474c0370de2 0x1fcc080866901be)))) (q (q (q (w 0xdc24087ff0ef2 0x8c0fa824e9297 0x5cc383837483eb 0x20fc1c98291003a) (w 0xc4405b80bb017a 0x16a45d3497780b2 0x93a4c1c89912fb 0x130429349cf805e)) (q (w 0xd1a52ec5251473 0xa6c3d84a9f8622 0x93c3ab82bd06c2 0x4641e583cd049a) (w 0x149a564c1410286 0x2df651a875b0842 0x12041ff854d0a29 0x11c6c44d7f8fda))) (q (q (w 0x36ce1118421049a 0x69c02e82cd0471 0x38260e18de5868e 0x1f041b38363078d) (w 0x145444d85fa9c17 0x13042a887ff07f2 0x1bc456485250a4e 0x1b3c33280f501f6)) (q (w 0x2df43ab87511c16 0x36cc07a80fb0de2 0xd845c745fb8bca 0x259411083cb079a) (w 0x200c6a285e70282 0xf844998bfd08ba 0xdac2a945fb8bf6 0xfe4641851486d7)))))))) (q (q (q (q (q (q (q (w 0x200e60389708aa7 0x199414087af0d9d 0x179c2618692971f 0x3094461823d1682) (w 0x130e403883d1092 0x158c33783a90e4d 0x2ff46a288a31276 0x1bc45be84c29907)) (q (w 0x24ec3a18c829a8b 0x3d407d8d45124e 0x2d02641c5e50aa6 0x1ffc51f823d098e) (w 0x314428985690bfe 0x179416b82dd0f62 0x3d407d87510eae 0x3d407d8011171e))) (q (q (w 0x31b42f34e158bca 0x320c70a83e107be 0x1bc42f28bb10aa6 0x160462e4c6d863a) (w 0x50452e4c5d8e86 0x15a41b387ff0792 0x1be4628837b0d9e 0x3ec3ab87510f62)) (q (w 0xffc6ab4a5d81ea 0x153c3674c838fda 0x1d5c40e8e0b0ae6 0x8fc5a04d5796fa) (w 0x1f0c710c6611786 0x34b426085731026 0x45c52685250a4e 0xf7c18e86f11aae)))) (q (q (q (w 0x14641fd8517093e 0x30d26abcbb10bca 0x120461aca3f083a 0x1d5c70586cf0cca) (w 0x38843e24e2796fa 0x149c26085951042 0x389c08b8a4d0a4a 0x2ec42f286f10ad2)) (q (w 0xf7c18e8d571c4f 0x14641fd8517093e 0x38262d48e089aaf 0x25ac4588e298622) (w 0x169c6774d579aae 0xea44fd8c5b1416 0x27ee02c81c30e86 0x20a677c4211b35))) (q (q (w 0x304c4614d9b835a 0x149c1218d2d0982 0x351408b8a4d0a4a 0x145c24f83df0de2) (w 0x1ffa715c51907f6 0x443a88b8f186a 0x1c2c18686ce986b 0x90c26088c315ba)) (q (w 0x45c52685250a4e 0x2ec47158569186a 0x127c1ef86f10bca 0xb5c28c83fb0a2e) (w 0x135405b843c861b 0x2e7256ec46901b2 0x38b60e68e2b8b52 0xb8c186887312d6))))) (q (q (q (q (w 0x145c2b1831d1aae 0x34b440e85729aaf 0xf7c2938521146a 0x38be28b8519093e) (w 0x11ac23485010a89 0x38cc2088e2e9c67 0xfb409f86f10a3a 0x15ca71fc64d0a32)) (q (w 0x38bc3348e4388f2 0x52c51a87f9103a 0xf7c3788e3f00d2 0x184428b8519093e) (w 0xaf438783c69c7f 0x1e7c70582290d9e 0x4642f9874f0eae 0x29340a5824d049e))) (q (q (w 0x922723c3fb07be 0x198c2f987b1057a 0xd8438783830d9e 0x1d5c1e583cd1c16) (w 0x10442938117028a 0x391c034806d1c66 0x1bc428e864d1c7e 0xf7c1f68517027e)) (q (w 0x184428c83fb07e6 0x1092725c31d1c7f 0x2074726c57308f2 0x52c08c8a350ff2) (w 0x14742088e3300d2 0xfb43788e2f027e 0xfcc28b849f07be 0x1934308851907f6)))) (q (q (q (w 0x92c2fc87149c9f 0x1e7c3d882290df2 0xf0c3a7875717ce 0x29340a5814f0232) (w 0xb5c16e83fb07be 0xd9c3674e518e12 0xdec38a83c90bde 0x5143ab87b10df2)) (q (w 0x2f0c2088527022e 0x1a403682431c66 0x14743268e4f1ca2 0xf7c1f6813f0de2) (w 0xb74308851907f6 0x3934717414585ae 0x46451a87f9103a 0x146424f83df0296))) (q (q (w 0x51472543678a2e 0x365445341459aae 0x355e4a185170ac6 0x2bbc28381cd0bc1) (w 0x389c6ab8b62839b 0xf7c2f6831d061a 0xfcc1fd8517093e 0x1d0c0e64d578a32)) (q (w 0x158c28c8b6306ce 0x36720e6c9430a2e 0x158c7238aef0a0e 0x2940558c1086cf) (w 0x36c2ce85a7016e 0x1a428385d901b2 0xb541718e5110d2 0x73445381c306ce)))))) (q (q (q (q (q (w 0x145c2b185ed0de2 0x4fc28e854707f6 0x16428c83f31286 0xc740a28d5701b3) (w 0xe2c13883bc828b 0x6c414483cd06c2 0x17246ad8520839b 0x90c5e18e0506cf)) (q (w 0xfcc24f81cd061a 0x1d440a785170ada 0x1d3c3eb8a350ff2 0xf7c08b87570fa2) (w 0x1bc40d881490232 0x16520e6c51907f6 0x36240fc4c1103e 0x389c43b897b1c7e))) (q (q (w 0x1bc440f88130ae6 0xfcc28b849f07be 0x34b40e6851907f6 0x2f0c55540d98982) (w 0x3641868243084a 0xfcc28b849f07be 0x1b42608d2d0a32 0x149406cc5270296)) (q (w 0x1bc40e68145022a 0x1d9c0414145863a 0x33bc26081ad0902 0x1494293814b0292) (w 0x38a447581150ad2 0x4fc378851d13f6 0x145c24f83df0ac6 0x227430888e707e6)))) (q (q (q (w 0x23840a2851907f6 0x38ac42f4083828a 0x316a0e6c14f035a 0x14842c7830d8e7a) (w 0x7340348e330822 0x1474326889d0386 0xfb42b1813f0de2 0x238446d85170a32)) (q (w 0x14641f9808311ca 0x4547044083828a 0x38144c38366839b 0x28d43a887f90902) (w 0x15940a481170232 0x51447380830362 0xf7c24f83f307f6 0x20e37885170a32))) (q (q (w 0x20c636831d0bf6 0x149c0368666828b 0xf121b3ca350eb6 0x8a413d82bd0716) (w 0x5040a18965049a 0x149c26084248ccf 0x149c2608668903f 0x9f456448778a4a)) (q (w 0x9343a7879f0452 0x1fe443b81430232 0x3d407d86f106ce 0x4540a18db690ef) (w 0x14924fdc45d0622 0x1e7c2b4854d0cce 0x1d443a784810f9a 0x170453a84190826))))) (q (q (q (q (w 0x232c1f98a6d1402 0x1bc44fd836710ee 0x199e07a80fb063a 0x21de4588c5d12fd) (w 0x16a44fdc73d0e65 0x21de43b8aab8d2a 0x21dc4b8846112d5 0x2cb40a1824b03d6)) (q (w 0x21dc4014aef81e2 0x21de3318b8e9007 0x200e12581eb1005 0x163c40f80f10286) (w 0x1fe43cf822915de 0x3ec378875b0e9e 0x200a40fc2d701ea 0x1494293858f00a6))) (q (q (w 0x1bc440f811900da 0x1c52401c66701e2 0x92c36485f106f6 0x21dc1148a5d0f5a) (w 0x1d443a780110f3e 0x3d407d81430232 0x31422f8c2d705ba 0x207e3ff87ad0ad2)) (q (w 0x34ba52ec5691579 0x5341e18a5d17ce 0x149c2608ddd00da 0x1c2446285f10a4a) (w 0x3ec18e86f11006 0x13aa401c66701ea 0x1064209875b1022 0x232c1f98a0114ea)))) (q (q (q (w 0xb8c07a80fb1006 0x2c2ec48038cce 0x158c22681d90b1e 0x249c45188650a42) (w 0xb8c40183e117fa 0x31a2005c6f10cce 0x106450085c10a9a 0x3ec46583f314da)) (q (w 0xea45d9444d8982 0x21dc56446678dd2 0x1bc408c85f10022 0x17c646280f501f6) (w 0x2e04181450015 0x17ec2a98e151a89 0x1bc452585e51762 0x1ffa0a2c0f501f6))) (q (q (w 0x378c2e384bb0aca 0x17ee37885c90a42 0x200e58c8a010b95 0x20462fd85931c0a) (w 0x28d43a8801110ee 0x21960d886f10232 0x164c036807f1bb9 0x21942928527029a)) (q (w 0x24ea525c1b10de2 0x34c445185ff0cce 0x51452583df07c6 0x3ec078831d0016) (w 0x732005c08301ea 0x207c47541458c22 0x2e9c0e6c27504f6 0x1d5c2a886cf0f82))))))) (q (q (q (q (q (q (w 0x107421084810ea2 0x51429285270b1e 0x1bc42f28b7d0aa6 0x2e1a0a2c8e711ae) (w 0x199e37483a90b02 0x29400b857f032d 0x2f40b98177107e 0x16a442f81a70346)) (q (w 0x28c11b82c30192 0xd841c183470f62 0x239c1e583cd06ee 0x32602c889d0386) (w 0x1fe424087e10849 0x1a5439e8b4e8587 0x334a40fc5010c9a 0x68c11b850317a2))) (q (q (w 0x217c2d48a4b868e 0x12ec26288db0196 0x235c29082c30826 0x29d60e188e511ce) (w 0x19bc1a3873d15d5 0x12043f0889711b6 0x2af616a88e711ae 0x32c46d8a4b10bd)) (q (w 0x2af425e84c908a2 0x28c53a858f0a3e 0x231406482d5138a 0x1dac0e1866711d6) (w 0x46451a87510eae 0x1bc408a81410286 0x239446b80f10bda 0x3d444e8311028a)))) (q (q (q (w 0x2c18e808301f6 0x27163748d788ed7 0x2382161c75b0585 0x6b442f88db103e) (w 0xb0c20c804b029a 0x13044e288eb118a 0x23943b585250a4e 0xc7437888e1028a)) (q (w 0x239c46b80f501f6 0x2c1888083113a 0x2c646278480828b 0x12c2c985910eb6) (w 0x21940a685250a4e 0x235c47381450362 0x20c07d80f50016 0xb0a005c31d0de2))) (q (q (w 0xfcc2268a010b82 0x3ec2608ddd1196 0xb546da408381ea 0xd245f68bdb068a) (w 0xd2401e41459232 0x36544508bed0e8e 0x4445e0403d8bda 0xea46258c4717b6)) (q (w 0x51401e88ad121e 0x11362f6814f0356 0xbdc1d481bf17b5 0xf4456886f121e) (w 0xc0c5ed403d80b2 0x269448c887917da 0xd7c2268079007a 0x153c2b486cf0f82))))) (q (q (q (q (w 0xc7428b85630aca 0x2cb408b81150016 0x1f0201ec5e50de2 0x22821b5c6cb06d6) (w 0x31841a3444d96ce 0x300418881eb0e8f 0x454374876b97c2 0x512432c0f1165a)) (q (w 0x51648c88b70382 0x15a437b836b0d9d 0xf40a18865028a 0x2c442a98757186a) (w 0x2c18e86f10bca 0x2cb408c8117022a 0x5165f08c62807b 0x25f448748658ac6))) (q (q (w 0x145c00588649403 0x8d440f80c290cb 0x16a41a381a7046e 0xc442b6890f0386) (w 0x297c45089191226 0x34ec307481f8bda 0x177439981770a06 0x16a43a08a2d0346)) (q (w 0x207a307c059039e 0x377425c886516ce 0x145c28c83f307f6 0x45437885210016) (w 0xf45968119022e 0x93c15b8228903f 0x2f8460048658496 0x3c40058a4b8dd2)))) (q (q (q (w 0x1d3c3cf886503d6 0x207c0a1811701f6 0x29d65968119007a 0x65c55080ab1741) (w 0x15e42bf8ba0957b 0x158c2e2890f15d7 0xe4c60086d5157a 0xc445e28347046a)) (q (w 0x164226891310c6 0x12ec26280cb16ce 0x231416180a30972 0x7ac0f78a7518ee) (w 0x1e7c3b4887710ca 0x50c3a7874b0022 0x207c07880fb0282 0x45408b8119007a))) (q (q (w 0xc743788b2d0a42 0x18419f403d8016 0x13162de81ba8587 0x207e28187490bb9) (w 0x3884240878f0989 0x149c0a480790982 0x34b461a8117149a 0x2c18e86f10a2e)) (q (w 0x154c5888bb1007a 0x30a450044c58bca 0x2462526c6e917c2 0x26945914a7594ba) (w 0xd2438b897117da 0x1f041b18a4d14ea 0x16442a685510d9e 0x3c407a8c350eae)))))) (q (q (q (q (q (w 0x2ec45888553098a 0x2c18e86f10bca 0x13043e144c5807a 0x34b42b98e2f1026) (w 0x154e28b8519093e 0x164c0a48a351631 0x52a526c5170b7a 0x29d651a875b00da)) (q (w 0x1fc429380070849 0x12043e28a3514ea 0x4440488bee957b 0x5d44278291014a) (w 0x1741668acf02e6 0x70c0d381a3068e 0x13044508527022a 0x2af4188890f0972))) (q (q (w 0x1bc448a8af3149a 0x127c1f68d2d0b1e 0x2bbe02c85170a32 0x2bce26084f90a4d) (w 0x8dc19f4b4f8de2 0xcc40888109106e 0xc441a488b30736 0x20de5e1897b03d6)) (q (w 0x2bbc41b8b4f1579 0x34b424f83f307f6 0x17b437885170a32 0x2af6029824a906f) (w 0x2bbe08c806d0a4e 0x149c3cf814310c9 0x3ec57780830e9e 0x1ef45f4408381ea)))) (q (q (q (w 0x17cc38c86cf06c6 0x15342a885150bf2 0x231448a8d2e969f 0x3d404181ef169e) (w 0x2e1e378831d106e 0x9342818c97109d 0x87411b8acf02e6 0x70c1a381a70346)) (q (w 0x2eac08a81431212 0x12e426084bd0a4e 0x163c378890f170e 0x244c18888371142) (w 0x17e46458bd6970f 0x24645c3856d0a2a 0x3c42c789131496 0x2c41b808303d6))) (q (q (w 0x292e378803d098a 0x1704579caf31a5d 0x2fd457945c18a26 0x31fc5a788c50b82) (w 0x20c0f780f103d6 0x1bc418e883701ea 0x1c4c37c83868b83 0x17e43e98af38e36)) (q (w 0x164c28a8bf50902 0x23145a785c10ada 0x7ac0f78a4b18fe 0x20dc07880f50106) (w 0xc74378803d098a 0x1dec198403d8016 0x14642ff80f103d6 0xf7c1f189050692))))) (q (q (q (q (w 0xf6005803d0107 0xf8e46a84f91659 0x2c8a262c03d0016 0x163c1cc44f983b6) (w 0xf400588d5098a 0xf640985728017 0x1b3c0ff82750f81 0x1e7c3cc854f10ca)) (q (w 0x78c03f84131a2a 0x28d45cc874f0eae 0x14841f08119022e 0x87431644c5893e) (w 0xbc484824b0c92 0x17a426283f5004e 0x244429084111226 0xbc3a345c1922a))) (q (q (w 0x170420b8b99004e 0x45c08a831d0622 0x14841f08b2d0232 0x145c28c849f0de2) (w 0x1d1e10e8a9e8b83 0x9c017877b8496 0x20de1f084171732 0x45c00888770989)) (q (w 0x131629083e10232 0x20d4525c6f91859 0x2c8e2b487c313ca 0x1c5241bc49f106d) (w 0x11e42b98b4f8df2 0x21dc33a84250f52 0xb7440a88330fee 0xadc3cf87a50f46)))) (q (q (q (w 0x219412781b10786 0x9c0178af50496 0x170441b84c507ea 0xc7428b8519093e) (w 0x45c08a86f10a42 0x1daa2e0cb2d0232 0x24443758b2d022a 0x1714704890e8ed7)) (q (w 0x357c2b885150932 0xf843088417083a 0x8a240ac6f10a42 0x369c0ff824d04e2) (w 0x205448c483790ca 0x454450876b0622 0x20dc0088877165a 0x1d3c3cf87570f32))) (q (q (w 0xc74378852107c2 0xa6c1de83c48ed7 0x369c0ff827504e2 0x1e643b5877b078b) (w 0x50c3a787570fae 0x170407880fb0282 0x45c08a800b063a 0x14841f08b2d0232)) (q (w 0x105c5cc45c18de2 0xf8408c8117098a 0x1132262c49f0a42 0x6ac16a83bf183a) (w 0x9c0178af5049e 0xc7428b8519098a 0x1dae3788b2d022a 0x7ac40ac3490661))))))))) (q (q (q (q (q (q (q (q (w 0xb540e08bda970f 0x11341cd8b87049e 0x1dac0788143170f 0x2cb408a85c1077e) (w 0x12f424045c18016 0x445cc88771756 0x147c08b83df146a 0x243c71488a08ed7)) (q (w 0x1f0c591803c9767 0x87408a8a9e807b 0x1dac013802f0496 0x1464696841f093e) (w 0x145c378831d0016 0x194c2344b238b82 0x25244b688750a06 0x1e42de8a4912ea))) (q (q (w 0x1304034807f00e6 0x149c0a581490822 0xfb41ef849f1646 0x1bc428b85191a5a) (w 0x292a591c5c10016 0x1d1c30e4a4b86f6 0x1d6c08a8d7f098e 0x20dc378801110ee)) (q (w 0x1d3c3cf87570f32 0xc7408c80fb01ea 0x147c0a18513089e 0x11c42b585948e8f) (w 0x20842e0854d0e8e 0x2c8c07d80f50e9e 0x13aa3a3c00b0232 0x2ecc1e2824f05c6)))) (q (q (q (w 0x38145cc84791756 0x1d4428f81150ed6 0x4443b88090fae 0x1d5c3cc88370c22) (w 0xc7408c874f0f3e 0x4643a78d08878b 0x11c423984990b96 0x1bc43a38515078a)) (q (w 0x3d407d85c10016 0xf1659181430282 0x1d1e08a83bf170d 0x11cc5c3c4710b29) (w 0x3c43a383c49783 0x20da1e2cb230286 0x209430887930f46 0x249c2ca8e091042))) (q (q (w 0xc4423e8477063a 0x34c4442893a88ef 0xf1449588a308ee 0x2c08a81190286) (w 0xf1659180fb0b82 0xd9c3ad8da715dd 0x7fc57744778f36 0x9dc43b87970022)) (q (w 0x11dc415859484ef 0x2c07d80f508ba 0xf1429384c1063a 0x2c8c2e0854d0de2) (w 0x149c26082771632 0xf1422e84770b82 0x2c59180fb01ea 0x1b3a3a3c6f1063a))))) (q (q (q (q (w 0x1e6441b48778df6 0x2fa63a787570f3e 0x2fbe03f84170832 0x9dc2ca84731afe) (w 0x11dc41585270982 0x1bc407d80f508ba 0x2c59183c50b82 0xa5c1274277863a)) (q (w 0x304637c83870536 0x301c48c8a810e36 0x1454250858f063a 0x30b60a385ca983b) (w 0x10845778da70cd1 0x1f243e7874b0f2e 0x307461ac4770ff2 0x12041f78499185a))) (q (q (w 0x11dc29384c1122a 0x3ec07a83c508ba 0x1bc418e800b1646 0x17042c887470a2a) (w 0x12641ff4c1d84ee 0x6c40a685cb00fe 0x11dc3f68277183a 0x3ec07a83c508ba)) (q (w 0x1bc418e800b1646 0x165213bc7470a2a 0x20ac29384c10a9a 0x3ec07a845d08ee) (w 0x16523a3c6f1063a 0x149c26083ff08e6 0x117423b882b0fda 0x2fbc28a86f1063a)))) (q (q (q (w 0x3d422e85270e8e 0x1d1e378831d01f6 0x13e25f7c5d912d9 0x22bc4b4839b0692) (w 0x92c6d3824c89f3 0x2c642b68c74983b 0x312c4bc4c2d8ac6 0x312e3758c28988f)) (q (w 0x3042623cbed188e 0x172c389871b028e 0x30d424c84a1188e 0x1fb429380f107fe) (w 0x1bc418e845d08ee 0x19c443a4147877e 0x53424081af1166 0x14540a3807f07de))) (q (q (w 0xefc3a38591185a 0x149c260847704ee 0x3ec07a83c508ba 0xc7437885c11646) (w 0x60c06941478016 0x341c54680b70342 0x25dc0d3418390be 0xce40cb820f0156)) (q (w 0xe4c6a5883e84ef 0x8dc11a81731a0e 0xd1c2d48e090346 0x238c375889d0386) (w 0x2cb418881150016 0xf1602c814711c2 0x117601384431731 0x11740a781b10789)))))) (q (q (q (q (q (w 0x2cb429081170232 0x127c46b800b0de2 0xf160a385170a32 0x13f40bb817319c1) (w 0x382442f81a3046e 0x11446ef807b068e 0x10fc25c84bd0a8e 0x147451a8b990902)) (q (w 0x239c46b800b027e 0x163c28b8519093e 0x45c08a81c31a5a 0xc441e2851f0232) (w 0x9da2e0c059028e 0xe4a13bc3110dd6 0x140c0c18277166a 0x236c0a781ad10be))) (q (q (w 0x170401083f5004e 0x146400588e3022a 0xf142c785170ac6 0x60e02c81470386) (w 0x130401384431491 0x53a2e0c5270296 0x29342de8671804e 0x23aa3a3c5190a2e)) (q (w 0x60c44e4a4d92fa 0x34b42e0874711c2 0x235c00586f1078a 0x145c28c849f11ce) (w 0x5d40cf4183828e 0x341c164805d0522 0x30a45ed8345105e 0xe6c37581150692)))) (q (q (q (w 0x34b42e043c580b2 0x145c28c849f0a4a 0xf160e083c4951b 0x60c46a8a8d113a) (w 0x238c47388d70de2 0x38220c1c1470016 0xffc2388ddd0c22 0x2932591c31111ae)) (q (w 0x12041b586cf0dee 0x105c1f7841303c6 0x239c18e85131646 0x14843f688d70eae) (w 0x35441f436b8de2 0x5cc6f080d585aa 0x23ac2f486490192 0x25f470482370346))) (q (q (w 0x1d5c47183470b52 0x235c3a587690622 0x104444e88e10386 0x2c8e46d86f10a42) (w 0x238459185711499 0x151c26e8d9c9647 0x158c591843f08a6 0x3c428e836b0a2a)) (q (w 0xdae44e88e10386 0x84c10782770169 0x9de1d48339032e 0x2c8e6e98675112d) (w 0x12042c0855111d6 0x151c26e84bd0bb2 0x2f045cc843f08a2 0x20ac473851d0a26))))) (q (q (q (q (w 0x23840e188d7107a 0x2b3a5edc58f113a 0x8dc064817301aa 0xd1c70481a3034e) (w 0x235c6bf85730972 0x23840e1881d11ce 0x236c2a6858f113a 0x15c413b88ea8193)) (q (w 0x113c2b180c9092e 0x163c28f8bdb0a2a 0x1bac47081c306d6 0x45444e80f111c6) (w 0x1d2c3b483110eae 0x1d4446a881111ae 0x5040a183c5146a 0x239c46b813f0232))) (q (q (w 0x3d407d800b11c6 0x3260a38183113a 0x182c1af82350f05 0x1924187862d0c0a) (w 0x79447286cf0bd2 0x29243f184210aa2 0x236c1ff8b991afe 0x104447188e711ae)) (q (w 0x35602c83ed0982 0x1b3c3e0897d0399 0x1d440b484810aa2 0x105c20c87570eb6) (w 0x239c46b86f101aa 0x238c375831d0982 0x5f441f40d591aa 0xab4109829112ee)))) (q (q (q (w 0x1814305885f046a 0x17a432481ad0c5a 0x11402588e5029a 0x2084415874f16fa) (w 0x163c37588d71782 0x235437885270822 0x236c02c849707da 0x149447180d507de)) (q (w 0x2c47086f10a4e 0x60c44e80f501f6 0x34ba06ac1470192 0x149c26088e711ae) (w 0x23aa0bec54d0de2 0x158c0be85711af6 0x1bac47080d50a2a 0x149444e800b11c6))) (q (q (w 0x3560a386f10192 0x1d6c0bec8030901 0x6c42c8814d0096 0x239c46b88d501aa) (w 0x13040c180f501f6 0x51c06485250a4e 0xe6c61440c98de2 0x3c444e80c901ab)) (q (w 0x51c47186eb0306 0xc1c1a0400b8016 0x37742f286cf0193 0x1bc42b984790a9e) (w 0x1c44196414787c2 0x7366e881f30307 0x70c39e85a918b5 0x51c0e688f904ef))))))) (q (q (q (q (q (q (w 0x45409f851d07e6 0x146424f85630232 0xf8453a881d0a2e 0x2cb408b86f10a42) (w 0xc1c57b8b2c855b 0x20742b9854f0d9e 0x105c3ab816914ea 0xf8408c81171732)) (q (w 0x146428b849f0a42 0x2452187c6f1165a 0xd7e32f8665198e 0x104c18785691a2a) (w 0x45c15684c51732 0x14841f08b2d0232 0x145c28c849f0de2 0x240c4be88f8855b))) (q (q (w 0x127c08a8146861f 0x29d440e81190a2e 0x45c378852107c2 0x51e28c83f3165a) (w 0x145c0a381cd113d 0x25f44564147855a 0x15a4240436b916e 0x2e6420988b306d6)) (q (w 0x45c53a82ad028e 0x14841f08b2d0232 0x145c28c849f0de2 0xe2414187ce828f) (w 0xbc687824a855b 0x45428c8147004e 0x1cf45784147965a 0x3f447c83410dba)))) (q (q (q (w 0x2cb408a835d028e 0x23020a3c13f0016 0xc241c4436b803a 0x7cc552832d053e) (w 0x1f441df830f1ba2 0x14841f081170eae 0xf1659681190de2 0xb6412682bf0199)) (q (w 0x153c36783090f62 0x15cc05181bb08fe 0x11040b4886503da 0x11745cc814f082e) (w 0x1d5c1df83c5098a 0x1e7c3c48a35103a 0x45c3a587690e9e 0x464378852107c2))) (q (q (w 0x145c28c849f165a 0xf16307889e857f 0x17b40e688f914f6 0x26d44b6447f8ac6) (w 0x104c68a81ab0a8e 0x11745cc814f087e 0x127c15f856908fe 0x147428b85190ac6)) (q (w 0x46408b8115027e 0x1bc429083e1165a 0x104c30788f2857f 0xf842b185690902) (w 0x5c460447f91fe 0x15fc2bc81730036 0x183c0d1873309b2 0x29ec3a085a9145a))))) (q (q (q (q (w 0x17b4462847f0a2a 0x1b741a3447f80b2 0x8743a08af1098b 0x704187847f183a) (w 0x3f4553814311f2 0x28d43ab8799057e 0x2cb408c8117022a 0xafe378852107c2)) (q (w 0x45447c83c511e5 0xd1a23fc563165a 0x11fc3b4caa5060e 0xfd4017824b043a) (w 0x3ec03985170a32 0x2cb408a8147057e 0x197c2a941478016 0x14641ef86f11ba2))) (q (q (w 0x1dac2e042bf861e 0x11fe1ef841f11fe 0x1b3a2e0c51f1c5d 0x117433286630616) (w 0x1e0e293814b151a 0x1bc415f847f0b82 0x127c1ef8d2d083e 0x188a15fc5170a32)) (q (w 0x230411c85030122 0xb3c02e8acf19c6 0x1b7418c8735034e 0x120425c8341068a) (w 0x23fc2c78115146a 0x227c0e180d90b83 0x73447688f914f6 0xfb469686f10bda)))) (q (q (q (w 0x145c28c849f07be 0x2c0a3835d057e 0x2fbc24040d9827e 0x53c26e84bd0356) (w 0x10fc03f8bab0a8e 0x45c28f8a351732 0x107c2c7813f0a3a 0x107c23f878307be)) (q (w 0x127c1ef85631a5a 0x183a20fc5170a32 0x207c430447f822a 0x76c23f814b00f2) (w 0x73444f88f914f6 0x107c2f680d9057e 0x1bc428b85190ac6 0x3660a3858f0016))) (q (q (w 0x2b220e6c0fd061d 0x1bc408c85f11c2a 0xafe46280f501fa 0x2bbc20fc7570f81) (w 0x31442f785f90d9e 0x15342a888970a2a 0xafc29384c11a5e 0x3d437881cd118a)) (q (w 0xafe07e88ff11de 0x47608e839f16ad 0xafc476858f0e82 0xafe07e88f9154e) (w 0x35fc2ed843f0a8d 0x163c0e1859508e6 0x20ac47c88ff11de 0x15342a88b2288ff)))))) (q (q (q (q (q (w 0x3f423b883d08e6 0xf922f8c6f101ea 0x170418c805d080e 0x23cc1a08345034e) (w 0x12f42938bab022a 0x17c42ca84710982 0x23e4553858f0386 0x7341ae882b11f6)) (q (w 0x3d415f847711da 0x4fc0a388ef0de2 0x73606c80fd0016 0x367c00b801b06d5) (w 0x151c2ef847f094e 0x152c6bf843f0e82 0x163c28e847908e6 0x23e40ed88ff11de))) (q (q (w 0x158c307447f80b2 0x4643b588f30a2a 0x12f42938bab022a 0x23fc47784810982) (w 0x23e409f847f170e 0xafc23b81cd1056 0x3f455380f511de 0x51c00586f101b2)) (q (w 0x4fc1ae834481b3 0x158c47c88f3078a 0x52c08a83f50a2e 0x1464017824b043a) (w 0x364039800b01f6 0x1e7c30a8864828f 0xadc4f287a9098e 0x51a0e6c24b049e)))) (q (q (q (w 0x454125821d0ed2 0x1cc28c814b005e 0x23f206cc0d901f6 0x46451f814788c2) (w 0x23fc378852107c2 0x240c2b58565165a 0x26aa15fc5170ada 0x23b41e2c6e70746)) (q (w 0x2bd41fd81b111f6 0x15b4481889f057e 0xafe28b85190ac6 0x28d424084bb0b91) (w 0xafc07d88ff0282 0x2cb4378852107c2 0x17061fc8aac88ff 0xafc0a08bbb08fe))) (q (q (w 0x12645cc447f965a 0x107458c85150b8a 0x1e6423f8837082e 0x28d43a787570f3e) (w 0xafc07d81410286 0x2cb408c811711fe 0x506378852107c2 0x28fc25d8ca910c9)) (q (w 0x1d3c32f8b190f3e 0xfec6e881f3146a 0xf845968119022e 0x159428c86f10a42) (w 0xafe07e85170ad6 0x22cc43a83a30f69 0x120223fc9151302 0x45c51a8b990826))))) (q (q (q (q (w 0xab22e2c3e10232 0x93c1848297056e 0xbc552832d0496 0x6c40d7847f0b8a) (w 0x15b415f845d029e 0x145c28c85650ad6 0x4641f0814101fa 0x1bc45968521022e)) (q (w 0x2f5457989028283 0x6c428a88ed0bf2 0x2bbc14a814d0b7a 0x1f2451a836700da) (w 0x38143e184810ea2 0x16442c9858f0de2 0x23fc3a380f501f6 0xab62e088ef0282))) (q (q (w 0x218215fc1b10b95 0x172c1bb81af0f6a 0x23b45ea89030e36 0x145424c84a1057e) (w 0xab423b84811632 0x23fc3a380fb01ea 0x164c2c786f111de 0x36400581410b22)) (q (w 0xc1c1ae8340855b 0x5243678bd5022a 0x16f433286631302 0x3f428b87470ada) (w 0x5042c782ad03d2 0x4fc00586f101b2 0xdfc0fb832c81b3 0xc1c1c083288283)))) (q (q (q (w 0x7de4be834111d6 0x234c07e88d506ba 0x4fc0058b2d022a 0x183c44e42ad81b2) (w 0x14641f9836791b6 0x234c07e85170ac6 0x2cb447082ad022a 0x358a23bc0d90016)) (q (w 0x15a444e88eb0cf2 0x238424f88e70b8a 0xfd41b3447f91c6 0x454156847708fe) (w 0x158c3788b2d0a42 0x234c07e85170a32 0xab606c88e10016 0x52c0a4804b1b35))) (q (q (w 0x1bc43b38a350a4e 0x7de08a81f686cf 0xd9c24084c10a4e 0x235c37883fb07e6) (w 0x145c28c849f11ce 0xd741568d2d11c2 0x234c07e813f11aa 0x2a321b3c0d90016)) (q (w 0x23541ae836703ee 0x238447388d70de2 0x2c06c88d301fa 0x1d0462d41f7827e) (w 0xab42c781f7039e 0x145c2b1851d11c2 0x2c06c88d301fa 0x118447241f7827e)))))))) (q (q (q (q (q (w 0x146424f83fb147e 0x15b447586f10aca 0x1d1c59681190a2e 0x239c46980fd03ee) (w 0xab606c800b11ae 0xcb446a83771355 0x1b9c0a7802f0362 0xab4471845d0b8a)) (q (w 0x148447581170232 0x1d1c2b2856d165a 0x14642b1849f03ee 0x235c47380fd0a2e) (w 0x1bc400580d911a6 0x2d94652884e8017 0xcc0b381970116 0x75408686e917c2))) (q (q (w 0x242445089191392 0x271444c4033921e 0x7de440888f10f6 0x1d5c3ad84c31c15) (w 0xab62f286cf01c6 0x9c415e838b078d 0xb8c124822904f6 0x1d9c2f988650102)) (q (w 0x1fe436787cb0f4e 0x377421280e30fe2 0xab60288037055a 0xcc24f86f10a42) (w 0x7dc2f68563022a 0x34ec00b836a8067 0x75413c85e1160a 0x240c44f85410e72)))) (q (q (q (w 0x7dc01988f914f6 0x11e42a5854f0ad2 0x17b42b18b2d0016 0xce02c83f307f6) (w 0x1fcc21286111c51 0x14408a80370ffe 0xdae36c872e86cf 0x1cf432686950c52)) (q (w 0x223c28c83f31112 0x21ec1b3841d1126 0x2cb40058881111e 0x1bc42908411093e) (w 0x145c28c803307e6 0x230c11e8b4086cf 0x119211ecc130d26 0x4546ff44778a02))) (q (q (w 0xc3c1b3847f965a 0x8841628b408987 0x1c3c5cf83c7077a 0x38c3678bb30df2) (w 0x12043fd87df0eb6 0x45430885e5083a 0xe945c4454b80a2 0x16a439e85da8b83)) (q (w 0x29ec44f854103aa 0x11fe2f6856308fe 0x11a42328163126d 0x1b7c5508def09ee) (w 0x1a5431486d30dc2 0x38744b584b90c9a 0x250c456810d0a96 0xd9c261847f11f2))))) (q (w 0x158c00580370066 0x104428b849f07da 0x2cb4378852100a2 0x14641f983fb0bda) (w 0x67 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,17181687931),(5,756661917842055193),(6,139103925969085),(7,1098981675319500948),(8,1805979735667294212),(11,1053962173398220933),(13,1053962173398220935),(14,1053962173398220947),(15,85771705958532),(24,8412530502476195242009),(25,2141100226423891257076697055307283303187685396),(27,548888),(30,1182075624421513838253808121558093394920980524),(43,67103352950413652806238343),(44,235),(47,1035941177416278159),(59,4612122914324849532953),(65,6678189784575146221632),(80,140754468741327),(83,477416199010238508),(99,4353900032388126400519),(100,12349259827),(106,1098984424098472084),(108,6198574430962116272153),(110,1153049061915754605),(129,3837107435808439205893),(137,98966516703367),(142,140752388104349),(145,968373436022988947),(150,106114818711702),(153,7933045805483725848723),(156,999917878962151559),(160,454899300049461268),(162,139102986346560),(163,139100301344820),(171,810740302977540228),(174,8560302678878136598664),(180,222108194734179),(184,698235057715145910666859528210),(188,4899495977),(189,9224371956933029240979),(190,1010191112170163812991410651168),(193,4612176961917619044372),(194,932341890627543180),(196,218259904036963),(230,723417223406414272396168302601731627726755276753735843846),(241,224307217989731),(242,213861857525859),(243,123709488177287),(244,5704802357),(250,3837377657284981858309),(251,684615319524114456),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(266,887308094182588581),(267,564557484216872358152156381316),(269,19608222563471558257265569583452962820),(274,1324083581899038726),(275,1324114368224616454),(276,1324114368627269638),(278,8634116660276118233255),(281,127008962699465),(286,33433232760777272392510504691745118669231547072553),(301,25389988159855548705161222),(302,119989023840511190087385094),(306,563005485268770889),(307,553978492321488944),(313,65289410611503914898604180),(315,1013430876800000152),(316,9445746396616225054880),(319,137451571470493),(321,1806001728584532012),(324,436884902143983641),(326,91816603738213),(327,11342758041),(339,563003286044188704),(341,10884011393588319059984),(342,6227632867635113679408276809735671945114759027003467805941764),(351,436899746759057433),(353,101167016370311),(368,292766964148019217),(379,1053948428160475281),(386,722988418740655753939327975428),(390,8302034753247216140440),(391,98964368785460),(393,1126003273486475421),(394,9445746396616225120464),(408,846777897163456660),(411,35667149065323534828773383),(413,12349513878),(428,468429893160902701),(431,105561505751093),(436,1787985130246430726),(437,17181819107),(438,88520819679252),(440,9298023808193998979227),(455,1053948428361777309),(457,1053946228801650845),(460,14899749045),(467,1153060607593193645),(469,1139539361270186141),(470,5192923325413826708133835431026844),(471,9335097462319832539309),(472,127558852845743),(473,1135011022027219100),(475,21341143103),(476,3910998008641286946860),(477,4501537034271128436773),(482,1139536614571647133),(494,80273342496835),(497,6678478011103141429288),(498,108311694327940),(499,109411205955716),(500,116008275722372),(501,124804368744580),(504,31435797993689342836023328),(507,563003284902903825),(510,11953868503918762827780),(511,11953940561512800755716),(512,11953940565911115702276),(517,112163609419908),(518,125357748953220),(519,436884902009765913),(525,32989308690468),(527,19949416080169151068422148),(529,12027664488512367419398),(530,12027736546106405347334),(537,9335151507164830122148),(539,963883583378350214),(540,1035941177416278150),(541,4612122914324513988628),(542,1035945575865442438),(550,99516272525376),(555,125906229469332),(556,8781713156154913759408),(558,247610980067397176060280905734),(560,2072807),(571,8560302678878136615108),(576,15053020595190753755202),(578,112709740839044),(580,119990389133784566712401938),(581,113809252466820),(583,4353900032388126728239),(584,120406322233476),(585,15089914069593136472110),(586,12953395335),(607,4353900032388126875727),(610,16845684886),(616,122608969900183),(626,16779108567),(636,1026926830060077152),(648,119861130453138),(660,8191327264456402321558),(661,14161330326),(662,71637415128356456089854150),(666,972895731106496665),(681,168799662255896436576777326550007685480452),(698,981902380337037398),(708,138553499295900),(710,1886474563802689492889026456379398),(715,11946606631),(721,123709823844559),(736,4624934138867132626823659052572820),(755,56631627399206),(757,15436906723),(765,980480551227332701892322541600),(769,1031425481885646996),(772,1062977070777794724),(775,8302025735601191624854),(780,269902968788186869195566759980),(784,1076488417469587590),(813,1049465172316979241),(814,15089936610131060293671),(819,626466576951970530033482834068),(820,807168341448865030987638505513),(821,563017030140862524),(822,55531042054164),(824,310765968152494085),(826,1639370194458083372),(827,1639378441399271468),(835,17181941991),(838,1135037413527748780),(840,201218077802574),(841,201218077605934),(847,9445795942808591663279),(853,1139544861848379576),(856,70730204196258027646017668),(867,51682885394454),(886,454910296507981849),(893,1819522427433730106),(910,2072791),(911,14905203422929881440260),(915,1153060608667254972),(917,382838957635182617),(931,262472608284899506942170570772),(933,1751936540138848260),(934,999887088743792787),(935,1769950938648330244),(936,1787965337157812228),(937,9445602263833815408807),(938,1751958533056086060),(939,1823994134176776196),(940,3318039),(941,1842008532686258180),(942,1126034062429536443),(945,3252489),(946,3318025),(950,3285261),(952,1643869942170574854),(953,3252501),(955,3318037),(956,3350805),(957,6678396951804319662088),(959,1135034664748851407),(962,3350807),(963,3219739),(966,3318049),(967,3350817),(969,3219749),(970,3252517),(971,3285285),(973,3350821),(974,3186983),(976,3252519),(977,3285287),(979,3350823),(980,1769972931565568044),(981,1787960941393371154),(982,1783483730447679532),(983,1801471740275482642),(984,1819512527466643500),(985,1842030525603495980),(988,3285297),(989,84023517487858735846146057),(990,1751932144374407186),(991,1769946542883889170),(993,14352044320389790793794),(994,14499618272979467206722),(995,307041169819187842248950251586),(997,3219773),(1001,3350845),(1002,3187007),(1007,3350847),(1008,563005484866117705),(1010,3219781),(1011,3252549),(1012,3285317),(1013,3318085),(1015,3187015),(1017,3252551),(1018,3285319),(1019,3318087),(1021,14942340130748496445506),(1022,60480052568102),(1023,14610298737421724516418),(1024,56631627014151),(1026,120897157285471835579170866),(1027,4353900032388327940143),(1030,1040453574143320214),(1031,3318097),(1034,869298094323564692),(1035,8560194582591139094664),(1037,3318109),(1041,633901768398830475038045937705),(1043,3318111),(1044,828750302635262088),(1046,1837536825943212090),(1047,1031425481885720733),(1048,130305551278212),(1049,3219821),(1051,48855051566222284086320996748709904388),(1055,756685010740740136),(1056,215511728767022),(1058,1026900988382969956),(1061,900800198816596040),(1062,80273342496852),(1063,864771401797632064),(1064,1134987379439861884),(1065,963850593599782998),(1066,1035908187637710950),(1067,684627416702812184),(1070,112163609419941),(1074,88859885123832280323784710),(1075,657604719426961424),(1083,122106083105086464753877042),(1086,1153060608197230779),(1090,139103590326429),(1091,1008886589873487968),(1099,68726725271643),(1101,15053034108739421585474),(1106,1053969318747144342),(1114,1643872141999194156),(1116,9445872504003465158832),(1117,761196308224704647),(1118,9261130317297867784340),(1119,12148088998),(1120,810728206269186100),(1121,59380540940324),(1122,68726255427661),(1123,1153050160420790432),(1124,8523364151435908554902),(1125,3726625152843020312601),(1126,1053948428026290336),(1127,56630687875094),(1128,1053966020816117913),(1132,3984965149811403989012),(1140,3468379727613890043908),(1144,864775251229179968),(1152,3726625148993387438100),(1155,3984965149812410720297),(1163,945842243478126739),(1166,3837377668281373466660),(1168,3837377668281373466665),(1170,1134992872366907445),(1172,125357748199465),(1174,2150098844208105591415719610859524),(1175,119860593524820),(1176,2150098844208105591415721020260358),(1178,436884902143926289),(1180,65289410679062857581273238),(1182,9445804950009323200717),(1189,79328117759325935279808695556452717576550173362003972),(1196,2150098845719447346883892655210500),(1202,3837377666631099293704),(1207,3468402264857574121497),(1214,2072801),(1217,123705259687960),(1218,56631157776457),(1219,56631359103055),(1220,6936804533563372576901),(1221,8302025743848535761056),(1222,9002880402216092672153),(1223,972895731106570438),(1224,382835107532316694),(1225,77380587570815733899436182),(1226,1071984270166614182),(1227,140753462083795),(1228,140754468774108),(1229,999917878962176153),(1230,6936791011218812985484),(1231,84122774044758),(1232,1013428127551529110),(1233,1067452076055625780),(1234,1134995625105686592),(1235,833250047998459944),(1236,4353927054535982620742),(1237,1139544860908855484),(1238,32040039506532928642973762),(1239,1139544861244620988),(1240,139102986444981),(1241,8302034753247350628512),(1242,1013430876934512800),(1243,1139534415548293293),(1244,15973728379),(1245,8597047484457519939624),(1246,8597088054792686436376),(1247,101715093749800),(1248,101709120864280),(1249,127008962560169),(1251,1013428677844287638),(1252,8006751703237483102272),(1253,1153060609204256956),(1254,999917878962102407),(1255,3837233542096905895941),(1256,1026943867390058592),(1257,2435078316766309433348),(1258,707149814161391758),(1259,75867068878839691840135316),(1260,262472305868950137102397882384),(1261,1053948428160475305),(1262,833251703238688808),(1263,9445746396615218036889),(1264,977366891314806856),(1265,1153060608197492924),(1266,262470492037476332793191841836),(1267,16040542380),(1268,1153027620096901289),(1269,968384434159108228),(1270,6936804533563641110676),(1271,1153051262549622959),(1272,9445872504003733356719),(1273,1153027619828400281),(1274,101166412382343),(1275,12349259923),(1276,8634089642527449915542),(1277,15973753054),(1278,2150190453584585897409895756611588),(1279,633901773380122498155723169949),(1280,139101106602048),(1281,101715093651496),(1282,101715295805480),(1283,101715094102056),(1284,1153060607593390268),(1285,1153060606586618013),(1286,1153046863831597156),(1287,1071984270166769833),(1288,1139511872942481556),(1289,101166815191190),(1290,6641553030194527731764),(1291,725163659089313856),(1292,725165861937872960),(1293,68725181653069),(1294,1013428677844189334),(1295,999917328065298598),(1296,1153045214162190489),(1297,9445872513899069612189),(1298,1153060608667254963),(1299,8560118007651766665352),(1300,1153027619828342944),(1301,9445872504002324045993),(1302,123708011364494),(1303,17181876446),(1304,77380587377133458709258393),(1305,7969898747490334834833),(1306,15089828501747556081668),(1307,9003029041897000100018),(1308,531476988671156246),(1309,139104194666718),(1310,900803498021822473),(1311,160630891546948053997577512417430362701828),(1312,17181941982),(1313,1139539361270243502),(1314,130300517498940),(1315,1053941830486565009),(1316,2150183033198643116711202311913476),(1317,110016861721351430827630636),(1318,123706333429800),(1319,139102919516317),(1320,9002839869819446263869),(1321,73753182904656193364131925),(1322,3837377660034230853670),(1323,1053943479418560662),(1324,126459138875433),(1325,4612122903329531928601),(1326,68725584339004),(1327,8412616123095850721344),(1328,77380034150470326601253037),(1329,1153052362061512877),(1330,633901471222454571343560704204),(1331,16845750444),(1332,562985691106377760),(1333,1153027619828400285),(1334,55531511914569),(1335,114905475416096),(1336,130300517498972),(1337,633901471222454571343560442028),(1339,999901932352151702),(1340,184665178586136593),(1341,8412616116498780954676),(1342,563017029805154357),(1343,53332421550148),(1344,68727664713805),(1345,8302007721203017785480),(1346,8523395679932774531204),(1347,81919790981188),(1348,1098981675319500964),(1349,6641476438213530296372),(1351,563000535318700052),(1352,4612100396326712680473),(1353,475423382946137693177195593753),(1354,1040441476293132328),(1355,4612172464368527114300),(1356,3837251568591855493145),(1357,1053948428361834670),(1358,864795044452089920),(1359,12148064406),(1361,9002839869819446468756),(1362,382835108740366361),(1363,810733700538114069),(1364,756683907134595081),(1365,1892577),(1366,53332018831428),(1367,71939609680743873169309783),(1368,1035953268285317136),(1369,1949915),(1370,122606351818844),(1371,17181941998),(1372,238708374114467845),(1373,3726571094801937383432),(1374,3837242545447534395399),(1375,62870636653085369849487502),(1376,68725651243059),(1377,563000534983155732),(1378,7674624745369370738828),(1379,3726571094801937383449),(1381,1040437078246555688),(1382,8412616123096320614464),(1383,113260906021007),(1384,68009493773195773224362132),(1385,83021047455814),(1386,292766963879641105),(1387,7674638264415596716168),(1388,9445746397715198877729),(1389,707149264137011284),(1390,38552277361872608571644550915801882760),(1391,1153052362061488304),(1392,3837251556495415623705),(1393,66497856833787026402869393),(1394,131407143190700),(1395,144297005506027315841188187230833469628437),(1396,118761685827731),(1397,8302030241949530955840),(1398,137454054727873),(1400,17181917409),(1402,382828510462550021),(1403,12349489175),(1404,15973769438),(1405,109413756452999),(1406,1071984270167023791),(1407,11946737687),(1408,604180027954741832651149353093),(1409,9445786914167316545693),(1411,9445746394417134690464),(1412,77379554476576516559077533),(1413,8486331034106244432025),(1414,65289410679057909577621637),(1415,9445858993754741342386),(1416,3837377684775725506565),(1417,6936804533563037032601),(1418,9445602261634389500064),(1419,1071983716719779985),(1420,123314344747336099095494722),(1421,31435871794169839217975337),(1422,1126003273486450845),(1423,1013428677844287686),(1424,1126026915335430311),(1426,126457259827241),(1427,1153060609606852796),(1428,56630687899670),(1429,999895335282327687),(1430,6308945942),(1431,604184865318294815096062640276),(1432,1071978771534889110),(1433,8634058124478226407589),(1434,999895335282327697),(1435,127008761258150),(1436,1031423832416788613),(1437,17181917295),(1438,131403989008559),(1439,1153060605177249967),(1440,4353927054535982620710),(1441,9003029036947452944562),(1442,9445602261634188050582),(1443,8301827554674377588872),(1444,126457260343401),(1445,463926292795432998),(1446,9445872505100560695477),(1447,68726724984891),(1448,1139539361538744494),(1449,140753461772454),(1450,1071984270167023814),(1451,17181687980),(1452,463926292795146247),(1453,1130525566757953686),(1454,9261364533069014925476),(1455,77380587570812985120686244),(1456,140752387948716),(1457,9298185943824139460677),(1459,12953493654),(1460,1482905),(1461,8486403092793753395252),(1462,4058752127208035762214),(1463,1153051262550073520),(1464,810733703222796349),(1465,463926291520200745),(1466,1026930678283706420),(1467,15503655081),(1468,127005606879398),(1469,810732055700734004),(1470,1012670619247540825065447899140),(1471,15503999145),(1472,15504023721),(1473,454896551270432809),(1474,454892702778163205),(1476,4624934140076169162931527503552660),(1477,4612172464368527310884),(1478,752191854459879465),(1479,14757926742554120192018),(1480,6678428501746964791380),(1481,3173137230899041058820),(1482,127008492937417),(1483,3837386660635610390535),(1484,247610980104290664207699984388),(1485,118209647976595),(1486,1013431976714305681),(1487,14905446628855839596585),(1488,981897982156210240),(1489,14429913266),(1490,127558852821167),(1491,16980386014),(1492,727940178934465571109608914950),(1494,4501537038671322587186),(1495,495453140528414790),(1496,463926292795170823),(1498,1026940575633997924),(1499,139102986346653),(1500,14899749036),(1502,9445872510600199241915),(1503,16980304065),(1504,192420978090061),(1505,58830852235300),(1506,105563921317904),(1507,15973490865),(1508,77380587633871627382005948),(1509,3837377671030823256069),(1510,77380587633871627313913876),(1511,67405289081771745413832844),(1512,62871559003799854209179781),(1513,1139534415615492160),(1514,16980361409),(1515,16779108574),(1516,14831755284),(1518,127558852591782),(1519,68725986992148),(1521,328785314934104086),(1522,563003285440167968),(1523,16912310332),(1524,17282032998591435869878471911140278276),(1525,37782916774043436552929324),(1526,106115557138556),(1528,3837377657284981891077),(1529,140750441906321),(1530,8389484636),(1531,1153048511958818992),(1532,68725651243067),(1533,7416383839137124458629),(1534,6174711875),(1535,1139516820744765464),(1536,1098981675319459988),(1537,999917878961684551),(1538,1153060606586691772),(1539,2072798),(1540,2072671),(1541,121509458256037),(1542,106115489988765),(1543,37480722203628425615786028),(1546,743151115872550920),(1547,106115489988768),(1548,32038895664264827462058000),(1549,3984965149810598518789),(1550,722988418703555085364703068164),(1551,68726724976693),(1552,262470492148165809933201719312),(1553,8523332621290513662088),(1554,1639378441399271473),(1555,25390246441303524251942918),(1557,25389877416323669033009156),(1559,16980492510),(1560,17614319707706164307739722080800120838),(1561,68725651152941),(1563,37783285785506448125870117),(1564,591805464962424588981524570308),(1565,32038858743756181790359570),(1566,1139542110049312935),(1567,1135025313731870844),(1568,35667149065323536439697440),(1569,67077122334770),(1570,463918595274121235),(1572,139104597278908),(1573,1031430430157873300),(1574,1153039714992750656),(1576,68725651284027),(1577,3837138965954975301639),(1578,1153049063459520688),(1579,486445941273698372),(1580,70125630574459423940616337),(1581,77379554490089514397335704),(1582,9335065910730000933012),(1583,17181941935),(1586,468429892825489444),(1587,108312969494662),(1588,168797668150216573936684183442075429158916),(1589,14429864102),(1591,121502545199136),(1592,37480722140567033904218156),(1593,128655813984433),(1596,4021845109568224796722),(1597,328785314934104084),(1598,17247993920),(1600,9261364504478491115668),(1601,67793163348704680587185952576523223044),(1602,17181761758),(1603,999917328869679127),(1604,70125667467949770584162437),(1606,13221142548),(1607,127008761372873),(1608,35667370430758769629257801),(1609,562985690770808864),(1610,8523395679932774949014),(1612,8560262142083443769477),(1613,1139544861311647922),(1614,14429913269),(1615,1153060608667254845),(1616,17181917359),(1617,936844940499099788),(1619,292185285143143903719556767776),(1621,8707917172112205938857),(1622,12027664488512367419431),(1623,32946918275626545650696196),(1624,269901155104287022974534983741),(1625,1135008822265348120),(1626,436899746289025041),(1627,101167016566953),(1628,127558852591785),(1629,981897982155882520),(1630,120411020517574),(1631,12148088982),(1632,127008761258182),(1633,454914145603756037),(1634,67099995143061338853965862),(1635,563017030878896181),(1636,1076486768202145926),(1637,436900845800595473),(1638,60754721230774898969837608),(1639,122603466055750),(1640,1153060609606852828),(1642,138546787024920),(1643,15503728817),(1644,3837377677628094857224),(1645,1013428677843796115),(1646,1044961021390258340),(1647,9445777926760882086064),(1649,131404995559591),(1650,85765463941141),(1651,7969961822626411495577),(1652,7785431306752970793092),(1653,50780529785106249844572200),(1654,68726725238869),(1655,56631627538439),(1656,54429382639636),(1657,8560194581487600410695),(1658,531476438914899987),(1659,999897533231784070),(1660,10134208599),(1661,62870636653085369849487496),(1662,7121271971551957483677),(1663,310368759222208376348527636174021447032905),(1664,9003056068993060610221),(1665,9003074085041173471396),(1666,55616491367525793297211525),(1669,140752992010415),(1670,1035929081311772840),(1671,12349259815),(1672,50583239565337),(1673,37480722203628425615786021),(1675,9445786930110839324829),(1676,1153043562747019436),(1677,1035925232349929606),(1678,9445795942809799827632),(1679,8449437547608159789189),(1680,436895898468458528),(1681,436899747497435168),(1682,563003285842878496),(1683,563000535318634528),(1684,9445746397715736633504),(1685,9445746397715669524640),(1686,52232909922324),(1687,32040076422541273222185026),(1688,68725986992195),(1689,46733808017433),(1690,999919528229519510),(1691,17181687983),(1692,1153043562142892182),(1693,8634089656273023344775),(1694,801731995284742164),(1695,554661821920322225003855773841),(1696,9445746397716005183689),(1697,16980418780),(1699,68725584339012),(1700,1013431976714698912),(1702,1044962122311262409),(1703,2535563673064706809012201162506256),(1704,140754267463902),(1705,1013431976379072665),(1706,563000534513369133),(1708,17181712591),(1709,12027736547755672788998),(1710,328801260268757000),(1711,170158797759864815615706548080821821030404),(1712,7969898764533436194951),(1714,1153027619828342937),(1715,168799662255901385314287837108813141786644),(1716,999917328870719511),(1717,8449478083853298245780),(1718,3579091739247060246597),(1719,9003029036946714640556),(1720,8191282202070238806160),(1721,1153049061848850608),(1722,2097359),(1723,123709488152729),(1724,1139544861244301469),(1726,6789163011584847675537),(1727,67792777968065419576748815993490915332),(1728,1153045214162190481),(1729,999917878962176135),(1730,9445746397716005191837),(1731,328780366661992465),(1732,5839044630),(1733,19949194593122984313012228),(1734,1130525566757953671),(1735,16980386007),(1736,1153045214095024288),(1737,8449478080004202143892),(1739,184665178586120209),(1740,3837377684775725768740),(1743,17181581519),(1744,999919528296767623),(1745,562985691106394148),(1746,7563957791726800871560),(1747,10773348927599706152964),(1748,70124486732196270763475077),(1749,2072751),(1750,12550865062),(1751,8264830478786988376160),(1752,68725986992196),(1753,3837386685925183266823),(1756,999919528296767638),(1757,999917878962077849),(1758,554661821920362761248994148500),(1759,1013428127752831126),(1760,101166211055763),(1761,9445746397714998100125),(1762,8560320698773868535972),(1763,106114214838422),(1764,9445746396615621025952),(1765,8302039253547772117078),(1766,201218077605927),(1767,127006546477225),(1769,563017029805154349),(1770,1040432680939102358),(1771,14161477782),(1772,98410317651988),(1773,6308945990),(1774,252563344724350999821138575364),(1777,53332622811168),(1778,8486502170891480465558),(1779,8412679160296561352741),(1780,9298059812248247607377),(1781,1071984268623061157),(1782,178283313818643190094904737796),(1783,1008926177124515936),(1784,9445872507302469804233),(1785,262470492037476332790507159556),(1786,9335047910074916995096),(1787,9445602263833278390417),(1788,122060287959187),(1789,9445872504003733618864),(1790,454892702778335252),(1791,12147957910),(1792,2028486098790218399601680219283477),(1793,19949194593124084025966596),(1794,119687567288493311217205314),(1795,88515048620080),(1796,8486515681690362552470),(1798,4538430527368699109414),(1799,1071983720276967590),(1800,3837377660034230853640),(1801,1071984270166999175),(1803,3837283095438648746001),(1804,3837161484502867968005),(1805,554661822510618035362561425417),(1806,2150187984958800258232302042628102),(1807,7969822190145161552008),(1809,436899746758729745),(1810,382835107062530056),(1813,123709823385745),(1814,15101296785),(1816,604186074354943536044875022504),(1818,55616491367525793297137797),(1819,12953493657),(1820,7969961814928219381896),(1821,1071986469257355472),(1822,3837251556495415607321),(1824,534850246823776878918754173062),(1825,12839492374438441771084),(1826,1035941177416278183),(1828,90713736257586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9e4408bff1131 0x2224447860f10f5 0x4341cd8b8888ff 0x26d2261c3570973) (w 0x152e0f084c313c2 0x152c4568a190971 0x26d225cc3bf06ae 0x29ec2a5ca150a82)) (q (w 0xefc23f84b911f2 0x2cb408a800b0066 0xfcc2f685170ac6 0x445c740338a32) (w 0x199433186cf01c6 0x2c01b83fb0066 0x1bc429080510a32 0x1e8441b4033965a))) (q (q (w 0x17163e187ff0f22 0x16a436786951371 0x1f8c20e81e51126 0x2e641ff8a4901c6) (w 0x20da2f8c051006e 0x105c2e246238f4e 0xdc2f884130886 0x166c65d45f180a2)) (q (w 0x1b0c6e48b9d0cf6 0x140c0ec873d0ca6 0x93c16a82e310b2 0xfd4013802f1112) (w 0x7dc2b4887b0be2 0x158c3788521165a 0x223c28b8519093e 0x151c2ed45039122)))) (q (q (q (w 0x21ec2d481cf0c1e 0x223c28188830e82 0x158c59681150a3a 0xd3450845038a2e) (w 0x1e4431145f1821a 0xc3a307c1e503c6 0x153c2e2462396d2 0x2fa4071860f0d9e)) (q (w 0x104c22184170b8b 0x1da61a683428ecf 0x23b23b5c7590235 0x7fc12447839bfe) (w 0xef413882bd0f13 0x1be43878b9f078e 0x1f540f2879b0d9e 0x38c3f187ed0fd6))) (q (q (w 0x29245cc83ff083a 0xf23dac051093e 0xf62b489e506f6 0x1ea23e0c37b169d) (w 0x1e7c3e7c8331496 0xb7401e841d10ca 0xbc127824b056e 0x1ed2401c49f004e)) (q (w 0x1bc43c188030ece 0x15a4028849f022a 0xfd42098df28ecf 0x20462a08a328f6b) (w 0x146401b87670c45 0x2cb437885210a2e 0x188e00580330a06 0x312a3b3c3510689))))) (q (q (q (q (w 0x113427c810d0736 0xd444fc44f9877e 0x16427c88f9113e 0x188c596811509f3) (w 0x140e019800b0a06 0x188e1bb834d0669 0x22cc38a881f821a 0x158c39e89991302)) (q (w 0xc1c375865f0a2e 0x199437886630d9e 0x22544b688ff12ea 0xce00580330a06) (w 0x2264281cbb710f5 0x158c00588339102 0x17c445048758ada 0x8844f249379232))) (q (q (w 0xda43d64977883a 0x3874423823c86d3 0x99a11ec2d70ff6 0x1fec15686fb06ca) (w 0xd943674267806e 0x141461188fc855b 0x8f443089870136 0x8f620886f105c6)) (q (w 0x1bc41338987028d 0x23b453d823d1206 0xfec1f9887516d2 0xfb400580370bda) (w 0x1bc42908051093e 0x51e2b68565165a 0x29243c280030235 0x110c2e2423d9632)))) (q (q (q (w 0x127c4c283f50826 0x221443d426780a2 0x15b444088911132 0x127c01b823c87eb) (w 0x268c302423d8aca 0x261c47e85e90c92 0x8f448188fb0dce 0x99c1fa8b6911e6)) (q (w 0xfb40058037028e 0x2cb4378852100a2 0x74c26141478ada 0x99c4d888b684cf) (w 0x1c9436b812c87eb 0x227c37e873b0746 0x17b41b383f51206 0x2cb42b181150016))) (q (q (w 0x2632261c1470ada 0x1bac1df844d0622 0x2cb42b1811507ea 0xf1444f43f58ada) (w 0xd9c1fa890311f6 0x158c00581470986 0x17c445941478ada 0x51c44a88ff1302)) (q (w 0x145c28c80330ada 0x24dc44140338016 0xd9e11b862c828f 0x40a1fac12b003d) (w 0xac12741038046 0x114c4e444c38046 0x243c2ee85db09ba 0x16a447480230e7a)))))) (q (q (q (q (q (w 0x158c48788830392 0xc443b445c58a26 0x8c015877a8df7 0x1c96596811511d2) (w 0x22b442d81c91c55 0x21640ec8e2a8ed3 0x21a23bdc88f10f6 0x198c36747859c56)) (q (w 0x277c3c248478cca 0x19345ee47858e7a 0x140e5b4850290d3 0x45428186fb1131) (w 0x1bee2a0894c8a07 0xcb243ac2d90f59 0xcb249bc1ed06fe 0x2fa24d8c1ed052e))) (q (q (w 0x11924dac02d07e6 0x26e62a085010ca6 0x2364196829f0ced 0x105c43249c583e6) (w 0x1bec0b649e18886 0x87412680690886 0xd441e8834505aa 0x1bee1df8899134a)) (q (w 0x21920a3c14711d9 0x1eb44bb89f98f42 0x26145244a338496 0x1a1c4b94a4b930e) (w 0x1a1c33c8b5e8d0f 0x1a545aa468787da 0x25f44b44a758c8e 0xdc0f889d2951b)))) (q (q (q (w 0xdc4e94aa180a2 0x2e7a577c0511593 0x2bbc013824f0ed6 0x144550832b0612) (w 0x226409689188ed7 0x1b3c1838c7d0d0e 0x1ed40b4854f0ad2 0x7cc3ab8b99082e)) (q (w 0x158c01b81eb03e2 0x1c441c44687893e 0x27845cc88d906b2 0x1d443a787cd0f3e) (w 0x14428b8519093e 0xcb459686f10a42 0x2a8619583090d9a 0x28cc3e485690711))) (q (q (w 0x93c4d882b70eaa 0xc2455080270496 0x1dac343832b065a 0x146424f8115006e) (w 0x1bc429080510a2e 0x19e43064687965a 0x178c1f68a8d0dce 0x25fa306c54f0d9e)) (q (w 0x25323e4c4171556 0x22644bc87c91372 0x10441f6860d12e2 0x18361c081f303d6) (w 0x1f0c3f4841307fd 0x127c2b988131032 0xdc1c0860d0f93 0x1fec0b4460d83e6))))) (q (q (q (q (w 0x79240cc413082e 0xffc52487e3083a 0x1f2438786cf1032 0x1b9c4d547c9893e) (w 0x24624d8ca01151a 0x15a44d889710df6 0xddc2b180370f92 0x20643fd88768df7)) (q (w 0x183437d48778826 0xc2c195832903e6 0x146408a86870006 0x2cb437885210a2e) (w 0x2f9c1c089808c1b 0x4b448a873d1332 0x211c46c830712ea 0x183432f889512da))) (q (q (w 0x2cb408a85170ac6 0x183600586f10066 0x1a1e2b885690ffd 0x245216fc2df10e9) (w 0x22544b688b311a2 0x160445346fb80b2 0x194c30448759286 0x2f4c48749b18cf2)) (q (w 0x22bc46889109543 0x2bbe02c89691122 0xb7c15b8ded0495 0x2bce01b87510f5a) (w 0x26d220dc37d0835 0x7da4dac4170886 0x390a0a3c1470ece 0x32c17341f788e2)))) (q (q (q (w 0x27f457982488197 0x184c12442e7806e 0xe2441682970d9e 0x1d443e682e7070a) (w 0x3fc4e94af3806e 0x37c0058037160b 0x1bc429080510c1a 0x126c1554b23965a)) (q (w 0x130c229886505c6 0x145447480230056 0xdc2098417136a 0x126e06f8ac88557) (w 0x2cb4378852100a2 0x23cc40888609593 0xb8c39288f91102 0x2c1558ac90986))) (q (q (w 0x183406f811501e2 0x2cb4378852100a2 0x90c06542ab9646 0x12043d382288e4b) (w 0x23ca408c413082e 0x17b425c88f90a96 0x15a4408847f09f2 0x158c2e281470ae2)) (q (w 0x92c28a821d056e 0xb401584c30df6 0x2c01b8ac90046 0x148402881150c1a) (w 0xaac5918b2d0de2 0x146424f8b98828f 0xd9441642ab8a2e 0x128438d447f8a9e))))))) (q (q (q (q (q (q (w 0x1a1c6af85150973 0x211c43b454b8ea2 0x15942c6831f06f2 0x11041f7824f0b86) (w 0x148402880370886 0x25d46a18980863f 0x18360028b190b8b 0xc7c28a85190ac6)) (q (w 0x104c5968051006e 0x21da18fc6f10a42 0x1ed4408830b04f6 0xc1c096481187de) (w 0x20b644a8847122a 0x14408a80371022 0x24644cc89109023 0x20442b285c29593))) (q (q (w 0x14842218441049a 0x204618f8b2d0de2 0x24544ba83c51301 0x158c0028b191166) (w 0xc7c40885150a32 0x104c5968051006e 0x163218fc6f10a42 0xdc22085c90786)) (q (w 0x183428c43c580a2 0x14401b8563078a 0x35b428a43c58826 0xca21e2c3c50c1b) (w 0x1ed41858877055a 0x1428c82ad9032 0x104c2b2856b1632 0xf14416860d1023)))) (q (q (q (w 0x14408a8037063e 0xc7e59686f10a42 0x148418f856d0c19 0x794402431f8de2) (w 0xca43f187e906f2 0xc185898707fe 0x1484028876b047a 0x15ac2b28b2d0de2)) (q (w 0x158c18f85c50a26 0x2e6422e8e18878b 0x1b3c52581688b8b 0x1f4c1c48365108e) (w 0xcac3f687eb03da 0xc18583ff0652 0x92c183859686cb 0x2e6422e81f10656))) (q (q (w 0xdc28983c506ca 0x1bc42908051022a 0x15ac2b2831f165a 0xdc06f8b0486cb) (w 0x1bc42908051078b 0xd9428c860d965a 0x2e6424c85c286cb 0x145c28a80df01fe)) (q (w 0x1484028803706ca 0x51c18f8b2d0de2 0x126464143658016 0x170c07f80050976) (w 0x15b428b851517ea 0x1484028831f06ca 0x2c01b86f1165a 0x350c481431f828e))))) (q (q (q (q (w 0x92c10e850311f6 0x2cb447480230056 0x51c2b685630016 0x23a21b2c31f0066) (w 0x2c281c515005a 0xc7e1b2831f0066 0x27121b2c44d113d 0xfec185875b107a)) (q (w 0x1464195856b0ada 0x18340f980370a2e 0x1bc42908b2d00a2 0x113618f800b028e) (w 0xadc02887711849 0x2c4460d824b0bca 0x23a4011802b03ea 0xc7c0a3800b0ad6))) (q (q (w 0x1484596844d0066 0x21a4489460d8de2 0xfec474476b94be 0xc7c005860d0a2a) (w 0x140a18fc44d0066 0x51c005831f0ada 0x385a019c44d0066 0x177443c894d09ba)) (q (w 0x72439e8b9d13be 0x147c60489711132 0x2e7a0a3c5630b1e 0x1064156431f8612) (w 0x25e44dc894d055b 0x301c4c089711132 0x1bc40a385270822 0x127c696858f006e)))) (q (q (q (w 0x51e28c83ed0a2e 0xd1c226c05d0471 0x1ccc36e869d0d2a 0x385c43c460d8e62) (w 0x260402280b7047a 0x10fc70d8450847b 0x2144010810b07fe 0x68c0d38173047a)) (q (w 0x22dc3ff81bd0fce 0x147c60389811132 0x163c01b851d022a 0x16ec2c985b9093e) (w 0x171418f832a847b 0x2924001800103e2 0x301c4c087fb055a 0x51c2c9823d0a4e))) (q (q (w 0x34b42c780370de2 0x51e28c8517093e 0x1ed211ec45107fd 0x2d5a156c3ef0832) (w 0x1bf459389b10552 0x69c26c8734863f 0x1dc62a08d288b8b 0x1836093860d034d)) (q (w 0x22dc2c7873d03aa 0x21440478de88fd3 0x59c034805508a2 0x147421f82ad0a86) (w 0x2142402c9711302 0x21e405e80b7002e 0x125c24c85cb0366 0x3c428988051492)))))) (q (q (q (q (q (w 0x201602c89711302 0x2d5240cc41915cd 0x1084234897f0d5e 0x21e2357c6530822) (w 0x93416a82e317f6 0x1abc293804f008e 0x20644a68407012a 0x2c64002804510a2)) (q (w 0x5dc0b988050a2a 0x6f40d181a70c1a 0x25c42c98591024e 0x22644bc88b70fd2) (w 0xdc3788c091302 0x51c07b80ff0b1e 0x7da0a3c00b0066 0x303c41d85931036))) (q (q (w 0x34b449b8c650cee 0x19de0f9851711b2 0x2902357c04b1579 0x11c12548058b1e) (w 0x104410e85271033 0x193436c86290c56 0x2ec44bf869517ae 0xfe45b18e050ea2)) (q (w 0x2f0c2f6858f0de2 0xdfc607481b92e2 0x1454483892118ca 0x25c42c985911036) (w 0x7cc60488990fd2 0xcc33b80f701fe 0x206233bc00b006e 0x1abe3578527009e)))) (q (q (q (w 0x18320a3c677028d 0x246444c88b703a6 0x51c2c78c7d100a 0x55a0a3c00b0066) (w 0xc2c3ad40398072 0x236419583fb1136 0x55e0f985170a32 0x130433bc9d30a4d)) (q (w 0x55c1fd830b0fd3 0x7cc01b85190656 0xb9e18482e682af 0x19d2402c6950e5d) (w 0x7c449b874b106a 0x2066194830b065a 0x27940388b9f18a5 0x1d5240dca490ff6))) (q (q (w 0x19d4126883505ae 0x13042938047009e 0xc2438a88191036 0xca45f381f10d96) (w 0x1bc41c08937065a 0x1ed433b48198e12 0x1bc41858b990df6 0x8fc2284677806e)) (q (w 0x1fb40f183ff0c3a 0x90c11f82c69037 0x794110861c847f 0x8fc22883ff0fc6) (w 0x206c3ef87b3076e 0x34bc25e84c9098e 0xdf438787c90d9e 0x211c195832903da))))) (q (q (q (q (w 0x20642b686f10cee 0x146469685170ae2 0xb64275423f806e 0x202410f8451049a) (w 0x1f144f2841900e2 0x4b448744eb9492 0x1dec3b48a190f0a 0x9341ff87e705be)) (q (w 0x454023804f08a2 0x13ac26084bd0a4e 0xdc18383090df6 0xb7e37886af03da) (w 0x18741ff87eb02d1 0x131c023804f08a2 0x13ac3678527097a 0xca41be870f0f92))) (q (q (w 0x1abc0f682df108e 0x15b42b186f1047e 0x34b428b85711032 0x73211fc0370a32) (w 0xe1415b86fb1466 0x92c12786cd0612 0x7c4013832b065a 0x15c440c823f0002)) (q (w 0x145c28c8d2d0ada 0x149a0e6c0370de2 0x12845cc89d313c2 0xc8436585130e32) (w 0xc8c357874f0f3e 0x7c601b80f701fe 0x1abc3a887e90d0d 0x8fe01b80f701fe)))) (q (q (q (w 0xc840f8851517ce 0x73438486f10646 0xb7e250867483e3 0xe046aa84eb8e36) (w 0x15443674677907a 0x274c29382ad1c02 0x211c07b80ff006e 0x242450c87708df7)) (q (w 0x1da644188a1121e 0x1dee2f486951c1d 0xc941be8af31bb9 0x11cc4e9854b0a4e) (w 0x19dc37d83ff08e2 0x3fc01b80050fda 0x1bc40f8884701ee 0x1c6a2a5c1cd0a26))) (q (q (w 0xffc3f5883b0cea 0x12f4293804708a2 0x3fc01b8d2f0982 0xc940f68513108e) (w 0xc9452e84b90d5e 0x7c4289854b0d5e 0xcc0a381cd0de2 0x128430c44b98016)) (q (w 0x12e42c985910e36 0x152c35781ed064a 0x211c0e680370a26 0x2c019814703e2) (w 0x46c29344b98de2 0x12043c0854b8982 0x3fc01b80050022 0x15b4697401181ee)))))))) (q (q (q (q (q (q (q (w 0xf2233bc5710a9a 0x1e343ed81b7077a 0x20e237dc7b10506 0x1b3c3c2c6750312) (w 0x1bec37c8b4f0fbf 0x93430e82e305ae 0x131c2938047009e 0x211c01b86770982)) (q (w 0x1fa62b8856d0de2 0x211c404c0371a5d 0x15c42a6856d0de2 0x1b3c3c287149033) (w 0x243c39f87308f0b 0x206c39e87309037 0x5c240dc7850dea 0x187440d4171876e))) (q (q (w 0x13042638527009e 0xc9400887e91032 0x15342b8823f03da 0x211c25c85150ada) (w 0x2c37881cd03e2 0x7360a380330b1e 0x230c367867305cd 0x15442938ddd0bca)) (q (w 0x444e98a6d08f2 0x55c07f80f7047e 0x7cc4628bc30d5e 0x2c01b86f1039a) (w 0x20da0a3c1470066 0x55e2938b290886 0x21920e6cc5b111d 0x301c66a41f18f46)))) (q (q (q (w 0x8fe0a3800b0b1e 0x1fac3cc42e78066 0x30743f4c3ff0973 0x149c023804f08a2) (w 0x206600084c1097a 0x1c460e804f0a4d 0x1fec52487990832 0x55a40dc0011032)) (q (w 0x55e06f87990f4a 0xdc4e989b50a4d 0x2da4447482d805a 0x1fec0ab882c906f) (w 0xdc01683ef1036 0xb401b8a4902af 0x180c0f586ae90ef 0x25d41a680e1083e))) (q (q (w 0xdc1408895108e 0x1b64302489b81e2 0x241e5b4888291d3 0x1812351c6a31475) (w 0x7841ea49b18c8e 0x17a44d849b586ae 0xa4602c82909363 0x22924c9c0591325)) (q (w 0x16453948a580b2 0xeae02c83aa938b 0x2a6a1c9c0590725 0x1641c749e180b2) (w 0x28ce02c8a64871f 0x2d42463c059118d 0x1645214a4b80b2 0x299602c8b4c9487))))) (q (q (q (q (w 0xbda00bc059002d 0x16400d42f780b2 0x7602c801c8037 0x32aa355c0590d55) (w 0x1646394a7380b2 0x233602c88cc9537 0x1ac255ec0591605 0x16468b46b180b2)) (q (w 0x234602c88d095cf 0x27fa4edc05913b5 0x16452349ff80b2 0x2bce02c8d3a948f) (w 0x8b2581c0591665 0x164006422d80b2 0x16602c8a56801b 0x295e11d870905cd))) (q (q (w 0x2ea2582cbf51301 0xe1c1388c330536 0x1fc43fc87cb0f4e 0xdc7018527084a) (w 0x1dd43cb81fe8f97 0x1c35781010536 0x2a0438d86f90f96 0xb9c0ab88770942)) (q (w 0x51c06c86f1160a 0xcc2c8859314ae 0x1f2e01685130476 0xb9a591c29d03fd) (w 0x1f2e11d87cb1b62 0x79436783630f5d 0x297459187910f2e 0x2fd443b8551112e)))) (q (q (q (w 0xb428982e701b2 0x51c40c86af000e 0xd8e378823b0066 0x149c36784430c1d) (w 0x1bc441680df01c2 0xb411d814701b2 0x1f8c0f286ce8887 0x110c6af83ff01c2)) (q (w 0xcc37888770aa2 0xb9c06c8037028e 0x7961b1802d0476 0x28e2221c89b11fd) (w 0xcc1b181e50936 0x3640a3802d0886 0x30720f2c6f10476 0xd8e293804f008e))) (q (q (w 0x1ebe3578da70cd2 0x1ebc24d84250a4d 0x208441287930fea 0x11c423983ef0b2a) (w 0xcc06c86f103ca 0x796016823b028e 0x792212c9e11029 0x13041b147af8f96)) (q (w 0x1dbc3ba87c30f2e 0x1c00081010886 0x13046974363806e 0xdc24d84438a4e) (w 0x1f143ac854a8fc7 0xac432879f0f4a 0xdc3f180030046 0x38dc48a454b86c6)))))) (q (q (q (q (q (w 0x152e2a5889511fe 0xd343c18d1f11e1 0x1e0e44188a10622 0x14542a685710a95) (w 0x51c37882e70f5e 0x1f2c11d803301b2 0xf6416589e08a97 0x1d041ab81e1136a)) (q (w 0xc1c3758a508f5f 0x25d448a871906ae 0x199444a88ff108e 0x37c08043578cbe) (w 0x120452487791652 0x183238cc02d006e 0x24423bcc8ed0e7e 0x1e5c6d347838f06))) (q (q (w 0x362c3ba86af1b66 0xdc0a386f10202 0x23323cbc23b01b2 0x22023e5c7830692) (w 0x6ac11d87cb0ef2 0xd5c38c84990b96 0x364378856d1b62 0x152c078858f028e)) (q (w 0x8ec01985910b26 0x223a1abc23b05ce 0x149a2a5c1c7039e 0x11c426088190936) (w 0x28543a0860c88e3 0x1c6647c888111da 0x1de60e981e11159 0x1cca3e5c0d51159)))) (q (q (q (w 0x21ea3d7c7410f5e 0x1bac3e587af01aa 0x1c6406acaef0f06 0x1ebe3a488c68e33) (w 0x163c0a380d90e31 0xd5c078823b0066 0x272408a8b2886af 0x1e0a38cc16f02ca)) (q (w 0x8ec0a388ed01b2 0x1f2e41b88f88f07 0x1bac188898d1159 0x364447896911f2) (w 0x2f7c3c1823b028e 0x41c1fa47e386ae 0x41e27c810d021e 0x1d04188882f1a31))) (q (q (w 0xd2406a810710f6 0x234444f40d595de 0x3643f180d51102 0x8ec019858f028e) (w 0x3561ab8bdf0f06 0x2302083c74115cd 0x354173410f802e 0x88433440d58476)) (q (w 0x1d7c3d487ef06af 0x126c04085270ec2 0xfd63578249049e 0x20429383570499) (w 0x1ddc080800701be 0x1e643f787550eca 0xf0c1fa81ff0f22 0x172c38d81b30706))))) (q (q (q (q (w 0x21dc0ab84990942 0x16442c9814701b2 0x314452b8b050066 0xb406a823b0ada) (w 0x9220abc6f11b62 0xe0c3d481ff0442 0x12843c98b9f0e36 0x16546978821104e)) (q (w 0xdc0a3803303ca 0xb4628815701b2 0xd5e11d80d50a2a 0x1ecc59182d70491) (w 0x1b3c6bf86130f36 0x3846e985271652 0x11cc2a8889701be 0x1bc40f283570f2e))) (q (q (w 0x36401b81470066 0x14540168c5102ae 0xb4238823b01aa 0xcc06c86f10a2a) (w 0x110a0f2c23b028e 0xdc0a386f11c06 0xcc2a6815701b2 0x1df21abc5710476)) (q (w 0x149c1fac11b0f9e 0xb5c16e803d0982 0xd8c1ab80030986 0x1bc40f2854d0ae2) (w 0x36401b81470066 0xf60ab80d50476 0x2f9c37583070c45 0x225447f884712ea)))) (q (q (q (w 0x51c06c86f1007a 0xf6078823b14ae 0x1c3c3d681890d9d 0x6dc1e5415786f6) (w 0x92403e82bd0313 0x1e3c3f581ff07fe 0x78c0b482d70f36 0x1b3c1c1860f02ae)) (q (w 0x9040c441578e1e 0xffc1de845100fa 0xa0c3f6878d0fb6 0x187411087b30f62) (w 0x149c4e980e302ae 0x34bc26084bd098e 0xdec37880371036 0xb8c37d41578706))) (q (q (w 0x1f41ff416985ae 0x1e643c687eb036e 0x626124824d03fe 0xf340c482bd06d1) (w 0x1e1437c8169078e 0x9040db83cc8313 0x1fac1ff845100fa 0x19d441e883b0f1e)) (q (w 0x185430e86c90e2a 0x385c0db41898312 0x1f743f2878d07fe 0xf1c1e683bd0fae) (w 0x62413a827105ba 0x131c29389d301c6 0x206c69784c1097a 0x51c0ab86f1006e))))))) (q (q (q (q (q (q (w 0xcc696851901b2 0xf428b857117be 0xfd20abc23b01aa 0x93c29382d705ba) (w 0xc01780271006 0x15c428c881b17be 0x35401e8d2d0a2e 0x36401b8033028e)) (q (w 0xf60ab86f10476 0x22cc18386eb103d 0x23fc423897517ce 0x364378803d112a) (w 0xb9c11d8a57028e 0x11c293403d8476 0x107c36740d5849a 0x23e41cc890e82af))) (q (q (w 0x29ec50a87708313 0xd641c341e39102 0x2794403824883cb 0x17e4339824192ee) (w 0x1b3c37c81e50e36 0x3842938e1d0bca 0x1f4c080800701be 0xfe470284810ee6)) (q (w 0x16446d883fb07e6 0xdc0a386f10b26 0xf411d803301b2 0x13041208e1c85cf) (w 0x19cc3578e030a4e 0x1c5c38d86f90bf2 0xdc0a3803314ba 0x29b4462823b01b2)))) (q (q (q (w 0xf4378851507f6 0x79637c81e48483 0x1abc36780e11b15 0x154444b85f90bde) (w 0x7943894357806e 0x1ddc2f985f90fa2 0x37c24d81010d5e 0xd5c40484c10a4e)) (q (w 0xcc0a380d90482 0xfec46282e70476 0x145c01e86f10a2a 0x243c13388ac83cb) (w 0x2022133c88f11f2 0x9ec06542e78a9a 0x1e2c3de80a30372 0x1dcc61b876d0f72))) (q (q (w 0x1abc126876f0eea 0x126c02780470202 0x12f4264852701be 0x32e33982e70982) (w 0x1e1c3d487d902e1 0xadc432879f0f42 0x2c4408186cd0bca 0x4011802b03ea)) (q (w 0x1c2c33980cb0006 0xcc2a686f1152e 0x51c01e856d0ae2 0x794289823b01b2) (w 0x40e06f84428197 0x153401b81718de2 0x7942b685710066 0x9320fac23b01b2))))) (q (q (q (q (w 0x9ec392804f008e 0x28c1c381b90a4e 0x1e2c26084bd0992 0x1f0c3b687b90fa2) (w 0x1dbc3ba87770ee6 0x7bc0fa81011b16 0x32c3888c1b0c02 0xcc2a680370de2)) (q (w 0x51c01e856d0ae2 0x794289823b01b2 0x2c442f288648147 0x40400080230056) (w 0x6e63858bac8197 0x78e476874903c5 0x152c0fac39b07a9 0x78c48383490e92))) (q (q (w 0x1304293811506ca 0xcc2c786f105ce 0x99c05185190ae2 0x17b40f285630ada) (w 0xf411d80d9028e 0xcc40f58bc28147 0xd44459810d0736 0x28c44a88ff122a)) (q (w 0xf411d814701b2 0xb1449a80808147 0x1c1108b41049a 0xe0c080894b0f66) (w 0x9043b18773173e 0x1fec5368c5107f6 0x36c45ef8e050902 0x1bc42c985910ada)))) (q (q (q (w 0x36401b81470066 0x78e11d803d118a 0x352081c0370205 0x1d545cf84c1043e) (w 0x362c3b787770f86 0x40c06ac0370202 0x9041fd838306ae 0x1bc428b851518a2)) (q (w 0x23140a3803301b2 0x4060f1823b007a 0x2652081cb3d0e69 0x23f41a386950c9a) (w 0x92410e8a9f14f6 0x27e210fcb9f03cb 0xb5c17187ad0102 0xe0c10f876503ca))) (q (q (w 0x17f4364871506f6 0x2061f983fb0bda 0x18320e6c73d0399 0xf340d581cd0e7a) (w 0x1b3c37c870f02d2 0x26a404081ef0be6 0x1f2c08a80e30372 0xb9c26084c70a4e)) (q (w 0x364378851d000e 0x2314019858f028e 0x4042b181e30476 0x5a2003c03d0146) (w 0x12243d64081969e 0xb5c040837b0e1e 0x259412685f30bf2 0x274c02780470d5e)))))) (q (q (q (q (q (w 0x1c69784c10a4e 0xdc0a386f107f6 0x78c01e88c501b2 0xcc05181010a9a) (w 0x15340b840078476 0x1dcc3d080ca8103 0x8c0f887808197 0xdc3578d8b0236)) (q (w 0x6dc61d83c881c7 0x93454b82e3186e 0x13c023827b06f6 0xac0f78d8b01aa) (w 0x131c29389a901c6 0x32c3c586870982 0x1bc400385190102 0x231406c8037028e))) (q (q (w 0x4042a681e3007a 0x1e11d80330146 0x7ac1bb8b131165 0x23fc5e18be7069a) (w 0x51c06c8007112a 0x8fc384803d0476 0x3462003c23b0066 0xd341888739136e)) (q (w 0xf600e88508067 0x13d42768af3002e 0x7400d88548103 0x2c43f40a3802e) (w 0x81c212400b800e 0x3c4098822b10ae 0x12541888b67067e 0x2704441889917be)))) (q (q (q (w 0x1202065c00b000e 0x2ff407a83f916fa 0x1bc466185170a2a 0x3661cc891281ab) (w 0x216a071c3111b9d 0x4065e281cb0382 0x3640718acb0ed5 0x120451a85270822)) (q (w 0x330c28a80d507f2 0x163c00386f10106 0x32c2c885930bda 0x27841ea40cb8016) (w 0x152c3a08311162a 0xc744e088830f96 0x130426389a881ab 0x14545fe83f91a5e))) (q (q (w 0x1d040fa411b8de2 0x2a7a0a3c1c306aa 0x62406c81471596 0x1c08a8365063a) (w 0x34bc2608527063a 0x46c041851507f2 0x892041c58f0de2 0x1d5c20f87a504f6)) (q (w 0x17944d486170842 0xb045ac841e8237 0x212408d869304f6 0x330c28b80e116fa) (w 0x179400386f10d9e 0x22fa08dc31d01c3 0x46c06c80e31596 0x20c23c847d0aa2))))) (q (q (q (q (w 0x1c06a858f000e 0x276a041c0cb0016 0x32e1ec83d5071a 0x1cfc57340d58e82) (w 0x1c4e0887b01b3 0xd3c39f8a2881c7 0x51e55381c10237 0x5a65ef893b0e8d)) (q (w 0x2c2c780e3028e 0x3f40b440e38106 0x20c07188ed1106 0xf6438289da81c7) (w 0x27042a587410e62 0xd3c0834147911e 0x145c07e8aa711f2 0x163c0058007028e))) (q (q (w 0x220a071c0e30106 0xe3a083c8ed1a22 0x51e1ec83d505d2 0x5c61a781698e82) (w 0x38c083418983b6 0x1cfc6b240838106 0x1c06c889c81c7 0x2704041858f01c6)) (q (w 0x366041813f000e 0x22840de89c11051 0x2f7c52f80f1013e 0x20c09f85ed1b62) (w 0x6e648c800711aa 0x72e26084bd0895 0x163c536873d0ed1 0x3640dc890f027e)))) (q (q (q (w 0x19640ae40838106 0x104456940d9813e 0x150404f8a8302d6 0x19543758b2e8373) (w 0x70445741e38412 0xfb439f81e30196 0x3c400583551b62 0x25e45f68d6a8197)) (q (w 0x145c00580f10196 0x73c45640cb8106 0x364c45641e58382 0xd540f280d512d2) (w 0x32c041800b01e2 0x1a741c740cb8a2e 0x1cfc17f8733181a 0x7be005887b01ab))) (q (q (w 0x163c0f780d5154d 0x43a065c0cb0016 0x43e00e80d58036 0x1954102867d0c0d) (w 0x32e065851683df 0x163c08ec73f0239 0x38a0f8c007113a 0x32e06581f106b6)) (q (w 0x1822071c12700b1 0x7c632a82050cfa 0x1c46a80f108ad 0x20c0658911020e) (w 0x38c46a41f58a2e 0x1cc2071c13f1382 0x49c10fc3410dba 0xfb40f880e28443))))))))) (q (q (q (q (q (q (q (q (w 0x246400388d51b62 0x33dc0d340e39222 0x22ec09383411afa 0x228450c858f047f) (w 0x38c00388d501e2 0x27040fa80830196 0x145c0fa813f000e 0x32e2c78bd50107)) (q (w 0x276a071c9db07a1 0x71c4f983d50722 0x9061ad873b03eb 0x99e00b801d107d) (w 0xf541c889db07b1 0x27a2173c73b04f7 0x22821abc39d0e76 0xd2c08380f11422))) (q (q (w 0x41c00388d50a2e 0x8fa041c0830196 0x3c44508359837a 0x270428b800711aa) (w 0x4fc065858f000e 0x1aa451d40838106 0xdd2065c5dd0e4e 0x16414883170332)) (q (w 0x224467788928333 0xda607e800506c7 0x1cd43568c3914f6 0x14742a283ed17ae) (w 0x23f407a8b7c870f 0x1ec21dec6f11102 0x196423743f59a4e 0x2164444809d0a0a)))) (q (q (q (w 0x172c44881b314da 0x109628a83ed057e 0x110e4a38b411491 0x1cd423784410d1e) (w 0x8c412a82570a4e 0xcfc08a86d1043a 0x1264188833b001e 0xcc40f1842509ba)) (q (w 0x3c42c885930b1e 0x145401683ed17fa 0x151400585170de2 0x299a12ac5b90a3a) (w 0x17b41c386dd196e 0x45429384411492 0x137401686f100b2 0xef212bc4990902))) (q (q (w 0xe1c36c8b7f06d2 0x1264240825703e2 0x95e01683ed09ba 0x4542508b291491) (w 0xe0444980590e36 0x22042f68b8103e2 0x95c15f84251132 0x2ff42c885930b1e)) (q (w 0x145c28a802d07da 0x16e428e85450016 0x1ab461c844284af 0x149c39a84410d1e) (w 0x8ac118811513ae 0x147419f8341043a 0xc4424c84dd07da 0x95c0f18255084a))))) (q (q (q (q (w 0x3c42c885930b1e 0x145401683ed17fa 0x151400585170de2 0xfd20f1c5b90a3a) (w 0xd2c005425598a2 0x3f41b1801084af 0xe1c36c8b7f077a 0xd8e016858f0de2)) (q (w 0x224c02783811989 0x3f400885271132 0x2e0452483bd0882 0x126424083630bda) (w 0x16442c9858f09ba 0x1bc428a802d17fa 0x16e412b85170016 0x3924304404f83c6))) (q (q (w 0xd8e38b866f0d96 0x220432a83810e36 0x13c15f84251132 0x2c2a281e304ae) (w 0x16e428a83ed0a3a 0x10a0f1cb69009f 0x78c0414369814a 0x1e542fc81fc83c7)) (q (w 0x1b2c70283271aaa 0xe0438d87170942 0xf221c3c8eb11a6 0xe0412a83cd0572) (w 0x8c466288fc84ab 0x6f41a28b71043a 0xfd6481823f024e 0xfd412a8359116d)))) (q (q (q (w 0x163c24c85bf0ff6 0xe1c07885910b26 0x14545fe8517005a 0xe0438d4255800e) (w 0x172c0d5823e884b 0x1c0f1838704aa 0xb45fe80f10b1e 0x20c02785170a2a)) (q (w 0xd341a9838683c7 0x2ff4003804f03c6 0x20c28b8515005a 0x1d6c0258526809f) (w 0x6c407a8a35029a 0x28bc55141e38de2 0x3c42c783111a32 0xc9a12ac04f0a2e))) (q (q (w 0x29f444c44438d96 0x2262238c1e3077a 0x120424c8a81057e 0x1bd419f823108e2) (w 0xb45fe87310dba 0xe1c11085170a2a 0x164c2c7800704aa 0x14540168bfd0b22)) (q (w 0x95602780830a2e 0x220212bc34d04ad 0x1202238c89914fa 0x2ff415f81e30932) (w 0xafe28b8515005a 0x2223ec25704a9 0xafc2c78471009e 0x11f404185930b22)))))) (q (q (q (q (q (w 0x241a982548013 0x2ff4016847d070e 0x20c00385170a2a 0x5c00d803c8013) (w 0x13e2a08272807b 0x9561bc837f0f61 0xbd419882af1a39 0x196439e8d190402)) (q (w 0x223c4488a6d1112 0x149a139c4570622 0x2469784c115ee 0x95c18886f117fa) (w 0xe1e39e8d18857f 0x1c6c1bb83310402 0xafc1fc84a112d2 0x242c7800b08ae))) (q (q (w 0xc4428a851701e2 0xb1a15fcb6904ae 0x1340a683c10786 0x149c34880530096) (w 0x1eac08c88430f5a 0x3842f786cf083e 0x14540168c5117fa 0x1bc46e98717063a)) (q (w 0x2112026c51701ea 0x1341a081370262 0xcc40058273040e 0x1c5c1bb83350dd6) (w 0xc4428b80f104ae 0x11e42a8889716d2 0x20c004858f057e 0x223c07e88f8809b)))) (q (q (q (w 0x10941c08c7884e7 0xafe23888810d96 0x23f41188b79068d 0x131c29389a9022a) (w 0xafc07e8d2f0982 0x14545fe800907f2 0x13400580830a2e 0x192c44942bf8de2)) (q (w 0x131c0f586150c12 0x34bc33783270982 0x1b2c36484250702 0x2423888811122) (w 0x20c28a83ed17fa 0xafc005804d0de2 0x4642288b9888fb 0x130425e85270286))) (q (q (w 0x2423e80f51a5e 0x1bc428a802d17fa 0x2f020a1c2bf0a2e 0x270c1de847d9056) (w 0x28d423e44898822 0x220447d84890a4e 0xafc0a184a1084a 0x14540168bfd0012)) (q (w 0x13404185170de2 0x29cc47e41438016 0x17b453d80e10a02 0x2c5fe85150b1e) (w 0x19bc23c800904e6 0x154423880fd112e 0x13404185170286 0x23f45948c8281c3))))) (q (q (q (q (w 0x104428f89c3077a 0x20f433a42bf91f6 0xafc2938a35077b 0x11c46e980fd01c2) (w 0x11e42398551112e 0xb45fe800b0286 0x20c28b86f10a2a 0x110c38b40e1809a)) (q (w 0xe0415fc5f90287 0x11e64698471884a 0x1bc447c81b914f5 0x11e41a984710bda) (w 0x192422888da8373 0x1854304804711ca 0x12f426381eb0a4e 0x1b2469783270982))) (q (q (w 0x1c5c52e80110d96 0x10941c0866f0942 0xfb45fe88d311c6 0x13407081b9027e) (w 0x145c07886f10a2a 0x11c600380830012 0x3c4026858f07e9 0x11c41a980830a2e)) (q (w 0x1fac11e43f581c2 0x7f42938799008e 0x355419384c1097a 0x297400886cb1a5e) (w 0x10941c084a10e2e 0x38409f81b907ea 0x14545fe802d009a 0x1c378851701e2)))) (q (q (q (w 0x2622008c0090106 0x4c411588510726 0xc441a0833f026e 0x1c475804d916e) (w 0x2a0a041c2570022 0x8fa070c541013e 0x226465988b703aa 0x240c28b80f101fa)) (q (w 0x4447589710106 0x262c780070012 0x1822008c1ad10b5 0x362041c6550cf2) (w 0x17942ff40d98a82 0x290c37e81028373 0x8f639b831e8207 0x177218fcaa710f5))) (q (q (w 0x3f444843f58386 0x22b223cc8fb08e3 0x8fc23ec1bd0392 0xeac065448986a6) (w 0x2660480088197 0x3a0f1c0fb03c5 0x3e37483110206 0xf7c5db874710f5)) (q (w 0x13400780f10a32 0x15b42b1858f0016 0x3e5b482570012 0x20fa081cb2b0521) (w 0x17640b38af3012a 0x2db44b544958a82 0x131c19f821d0462 0x15c44938d2f0982))))))) (q (q (q (q (q (q (w 0x95c18880090a9a 0x126e007800711c2 0x126c4b88bb71159 0x126e00780090ac6) (w 0x7541c3882f0b81 0x1c005889d021a 0x36221c3c2570622 0x26241ee8d2f0982)) (q (w 0x454098822b0726 0x15341a08137067e 0x242b183870ae2 0xe1e18882570b1e) (w 0xd0426081151b11 0x15341c388a31a5e 0x242b882570622 0xc4465b8a9c870f))) (q (q (w 0xcfc117884e87bb 0xc440c9833b01d2 0x3c1c340e99312 0xf74074400f8936) (w 0x23ac019800a81d3 0x2edc0264033800e 0x1ce453289ae870f 0x95c1c388b70dd2)) (q (w 0x15040b540338066 0x3c0194387813e 0x163c00485630936 0xce39c80ca801f) (w 0x32e2b68c071205 0xf7600780090b1e 0x147424dc1c30619 0x23e427cc5630b1e)))) (q (q (q (w 0x3c004889f07ba 0x16fe4fa88c08a97 0xd4c082810b16f6 0xd4c0ea823f0b83) (w 0x234c2c7889f0a96 0x3c1ee88f9000e 0xb8416d892c801f 0x243c4378381079a)) (q (w 0x46401381e5037e 0x249c0d58149029e 0x8c44b541e5915a 0xc1c36683470c2a) (w 0x46c48783810652 0x13042638527022a 0x9cc28c81e50cee 0x3c18e86f1111e))) (q (q (w 0x15b400388e1124e 0x4ac4fa41e58012 0x414085888685c3 0xbac17a829087bb) (w 0x9a632c82690a97 0xd4c24482e107b9 0x15b447088ad03ca 0x796004858f000e)) (q (w 0x3f4244cc071131 0x17bc3a384888bdf 0x122600781e90b1e 0x7942448c0912e1) (w 0x32cc11f88ea8913 0x359a2f7c13f11d6 0x1d44185832906f2 0x17fe28c83fb0bca))))) (q (q (q (q (w 0x90645b82411141 0xb8418c810b10a1 0x49c0de83410bde 0x17be09f88eb1966) (w 0x17ba1acc35306b1 0x163c0f28489180e 0x301c45b4489800e 0x7942c784890c03)) (q (w 0x20ac002851883cb 0x15346978595093e 0x2427c81e48913 0xd3c3a0821e89f3) (w 0x149c08a84f91142 0x1304005858f0de2 0x242a685711a5e 0x73210fc1e50b72))) (q (q (w 0x7f20e6c5b90b1e 0x1d2c2fc829d0f22 0xcb4365802f0e2a 0x46408b8d330652) (w 0x73227cc00701fa 0x362427c887b0386 0x34bc260821f0702 0x3c2a685630a3a)) (q (w 0x242b881e50b72 0xe220e6c00f03d2 0x6ec18480cd052e 0xcac19687d30f1e) (w 0xbc014881d029e 0x12f426481f7004e 0x154c00084890a32 0x3c00486f101fa)))) (q (q (q (w 0xb1a014c1e50b72 0xdfc3ce8755044e 0xc2430a83c30782 0x130426484c71026) (w 0x53c1958cf1065a 0xbc00087c70ae6 0xa42a9849f004e 0x260c07e81e90a32)) (q (w 0x153400386f1039a 0x7942dc800f0012 0x21ec0c488828003 0x26940e78a008053) (w 0x2352066c30d0b72 0x213a0ddc89d11a2 0xd6417081050216 0x1d0411041cd82e2))) (q (q (w 0x11f40dd81cd1142 0x22820e6c9bf0b72 0x297a0fbc1e103aa 0x1c6456889131386) (w 0x87e2dc80930216 0x297c20b89c31225 0x272449c8908844f 0xa5c21f8226852f)) (q (w 0x16e4208821f11e2 0x1c2c781cc843f 0x11f20e6c1e50002 0x72c46d42278b72) (w 0x163c0788513092a 0x42c24a41cb8ac6 0xd1c41f8451152a 0xc1c02280471c12)))))) (q (q (q (q (q (w 0x72c28c83290b1a 0x163c0d1817302ee 0x130409f80370ac6 0xd620e5c115097a) (w 0xca214bc58f01e2 0x72c1a982970192 0x34bc2608527022a 0x16e42a680070de2)) (q (w 0x4113813f006e 0xe04004857103ca 0x17ba004c1cd001e 0x163c003800912fa) (w 0x3762004c1e50002 0x49c11f834101e2 0x2274113858f0702 0x22da064c007140a))) (q (q (w 0x73400480c912fa 0x600081e5001e 0x5a2004c0071499 0x229c484800f86b6) (w 0x1bac1048a888193 0x1444b789d282d3 0x2ff429085c7005a 0x2cb428b80df0a2a)) (q (w 0x51402641cb8de2 0x1362b685630016 0x51639d83a313d1 0x1344768903113e) (w 0x1360e5856d0016 0x73612b834f11d9 0x1462026c00b009a 0x78e0f18a350ce2)))) (q (q (q (w 0x78c2e484bb1631 0xf8441981b103c7 0x15b40268b2d0a42 0x437881cb0ac6) (w 0x1641798cfc809b 0xc7c0d581151382 0x2f7c1538b2d01fa 0x72e18e800b000e)) (q (w 0xf4c17482f30331 0x79667c80588333 0x1bf439d81990742 0x270444c82e71132) (w 0x1c08381cb1a22 0x21ea083c31d0016 0x5164418899028a 0x28fc3fc8d5b0b91))) (q (q (w 0x6ac0a78027146a 0x1bc429081190f6a 0x33f445b41cb822e 0xc5c173805913b6) (w 0xbc51f42278682 0xc1c1188aa51226 0x72c1138af7068a 0x45408c81e90a32)) (q (w 0x1bc40a280fd165a 0x15ac2b685650016 0x516000804d020e 0x19441fd8a3f1225) (w 0x218a0e5c9091376 0x1a404e814f035e 0xd3c48481cb08d6 0x14841f682ad0822))))) (q (q (q (q (w 0x46408b81e90a32 0x5144e08b2d01fa 0x1bc408385650ad6 0x15140058001000e) (w 0x41e02685b90a3a 0x1445ef80770789 0x51659686f10a42 0x148402883c50a2d)) (q (w 0x26f20e5cb2d0de2 0x222470e84650bfe 0x1428c83ed0882 0x17ec26e84bb1632) (w 0x16e428e85450b92 0x1bc4290841103d2 0x11aa002c56b0aca 0x89e1f6809d0cb2))) (q (q (w 0x8fe37883f31021 0x146411f82271111 0x140d98859078a 0x14742a2800b0396) (w 0x14420881e90b72 0x51459686f10a42 0x16000804d020e 0x140d881e31a21)) (q (w 0x41c59681e90a42 0x1600086f1009a 0x234a026c5030a2d 0x2e82083c00707c6) (w 0x1a044c941458af6 0x89e02c81e38e6e 0x1d6c2f9847f0d9d 0x104c11f8c30852f)))) (q (q (q (w 0xb2c521423f9022 0x13dc6f887230d86 0x2e82163c6e90cfe 0x1afa165c5af0b6e) (w 0x290c2a582e78d3a 0x1c8439184a7072a 0xc3637486fd0cfe 0x8fe2b686f1047d)) (q (w 0xcac1948b85052d 0x72c02642978a32 0x23ac65f8902809b 0x22742f888d28397) (w 0x42c08285be86b3 0x14745db81bd1b7a 0x227a1c4c1150b72 0x72c1ac83890676))) (q (q (w 0x2cb400381151406 0x4fc026856d0ac6 0x25e20e5c001000a 0x7ac1028c0f1186) (w 0xbd44bf826f130e 0x1641498b770cb2 0x27c09f80371966 0x45400388eb129a)) (q (w 0x8fc2b5856d0aca 0x1bc42908b2d00a2 0xdc000804d0396 0x165a1acc005027e) (w 0x23941488b41062e 0x2adc230868f0d3a 0x1cdc4cc81e311c6 0x158c59686f1022a)))))))) (q (q (q (q (q (w 0x1c09f804d113a 0xe261ac80050002 0x158c08a8353044d 0x4fc000804d165a) (w 0x89e1c48359000a 0x1a0413782a90e4d 0x16439b865905ea 0x158c08a8007140a)) (q (w 0x89c453809f06b2 0x14845968051047e 0x402681cb0de2 0xe24002813f006e) (w 0x1360c488ec800b 0x2bda0c4c0011659 0x13447c41cb8622 0x62408a83650396))) (q (q (w 0x13600581cd000a 0x3c422b83871599 0x2d9c4878b670a2e 0x269c0838b2d022a) (w 0xbcc0f24189800e 0x23b447c874107b2 0x1c4d38107142a 0x286408680e8839b)) (q (w 0x2cb408a8b671142 0x41c0e681890ac6 0x140268007134e 0x72c596404d8002) (w 0x44442b40e98002 0x2a02083c87b0212 0x1ff430b8d5f0d92 0x1a3c010843f083a)))) (q (q (q (w 0x1cd44608b6b11fa 0xd1410e822f0462 0x148436e83190b52 0x46408b830f0682) (w 0x220447c8b2d022a 0x437880e911de 0x23f2074c00b000a 0x1a5447d86cf0bca)) (q (w 0x2bc439981f10dea 0xfb420f873d16ae 0x145c28a8c5101f6 0x1bc4290805107c2) (w 0x62659685a9022e 0x6242b1849b113d 0x220447c830f0b52 0x428e80e904ae))) (q (q (w 0x136005804d000a 0xcea074c4dd08a5 0x2cb408a80071406 0x375418c88c08313) (w 0xe1c0b28b6b0126 0x234c50185c11176 0x62447c889f03aa 0x1bc459681150a42)) (q (w 0x4002804d000e 0x6262088520809b 0xf443a886871349 0x10741bb802f1356) (w 0x1b5c4b583290656 0xd0411882f3060e 0x243c1a78dc700b2 0x158c00388e1124e))))) (q (q (q (w 0x13e20e6c5191a22 0xbc15541e58702 0xcac14b8417044f 0xd04118830712d6) (w 0x146449386f1068a 0x25a41838296847f 0x249c1308657068e 0x53c0d6886e861f)) (q (w 0xc3c2358069013a 0x25a2187c51907da 0x105c1f9896b1386 0x79411f830f1286) (w 0x14642908411039a 0x2cb408a8119022e 0x151444782731a22 0xc7400086f10a3a))) (w 0x1c4708927009a 0x1cd800a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,477438741481971797),(2,477438741616189525),(3,57180443811881),(4,8301791506083397427285),(5,756688307261988949),(6,16980123837),(7,8301904120816851984537),(8,702640711069343769),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,85771705958532),(20,1013402835091980312),(24,8412530502476195242009),(25,76472860125378539831951517),(27,548888),(28,98967322140813),(30,1135026966690889852),(38,477438740945084468),(39,68009493705636830541693076),(43,67103352950413652806238343),(44,101166613864598),(47,1035941177416278159),(59,4612122914324849532953),(64,9298172442926567202940),(65,1139536612960837796),(80,140754468741327),(81,1035947774888738918),(83,477416199010238508),(99,4353900032388126400519),(100,68009456812148683121950784),(101,8191165069992523374644),(102,68010268698601194085384256),(106,8043708269822869651508),(108,1013420430231675033),(110,1153049061915754605),(112,1013420430365892761),(113,7121289991448763375776),(116,941309501624582152),(128,10805051408),(129,8191192132826470465671),(131,815235105438089240),(135,981897982156111924),(137,98966516703367),(141,12953395360),(142,14899749021),(145,968373436022988947),(150,106114818711702),(153,7933045805483725848723),(156,999917878962151559),(160,454899300049461268),(161,563000534983155748),(162,76472712479359561232523328),(163,9445602261633785397405),(171,2474746155115892953479952189145092),(174,8560302678878136598664),(180,125906699329705),(184,1013416030373150877),(188,4899495977),(189,9224371956933029240979),(190,1010191112170163812991410651168),(193,4612176961917619044372),(194,932341890627543180),(196,109409326579799),(204,77380476696671216481935521),(220,468430992873914404),(221,1013402285403275304),(229,12349513751),(230,8264825950446335746133),(241,1139531663614910614),(242,2535558718281902982474613693554711),(243,123709488177287),(244,5704802357),(247,1099004218327802025),(248,125907236135081),(250,9445872482560236658841),(251,123705863905344),(253,10773132750418941878276),(254,10773348923201055662084),(255,10773348927599370608644),(266,887308094182588581),(267,564557484216872358152156381316),(269,19608222563471558257265569583452962820),(271,2509095202268162410627058941297766358864928832),(272,140752388030617),(274,1324083581899038726),(275,2028451431935056258044872756445190),(276,1324114368627269638),(278,1040433780048076967),(281,127008962699465),(286,1139536614705930436),(288,761194109201252416),(298,14905446628856040955950),(299,833265443845890133),(301,25389988159855548705161222),(302,119989023840511190087385094),(306,563005485268770889),(307,8043708269822064246824),(308,7416428880081804624008),(313,8264952076524132671509),(315,1013430876800000152),(316,9445746396616225054880),(317,9445872482560236658848),(319,137451571470493),(321,1806001728584532012),(324,436884902143983641),(326,91816603738213),(327,11342758041),(328,12483674284),(331,168799662154476957895193805736968791932934),(339,563003286044188704),(341,247613700187371261035693522948),(342,2150158273491421285300415744196626),(351,37782953708079374922121269),(353,101167016370311),(355,77380587633865028164722869),(357,122609238278208),(367,1639370194458026028),(368,101166412406919),(371,1153051260939010223),(379,106115355779217),(386,722988418740655753939327975428),(390,1153060606586560681),(393,1126003273486475421),(394,9445746396616225120464),(399,810733705034899477),(408,846777897163456660),(411,35667149065323534828773383),(413,12349513878),(427,1139516820946329769),(431,105561505751093),(433,574473396463276071850569334837),(435,1044962122311188615),(436,59243416400319521383055493),(437,17181819107),(438,88520819679252),(440,9298023808193998979227),(455,106115557081245),(457,103915996954781),(460,14899749045),(467,1153060607593193645),(469,139100905914525),(470,5192923325413826708133835431026844),(471,9335097462319832539309),(472,127558852845743),(473,1135011022027219100),(475,21341143103),(476,3910998008641286946860),(477,4501537034271128436773),(478,1837528578062385196),(482,3136185196506557620230),(494,8264848494286016135264),(498,108311694327940),(499,109411205955716),(500,116008275722372),(501,124804368744580),(504,31435797993689342836023328),(506,9445746397716005126301),(507,563003284902903825),(510,11953868503918762827780),(511,11953940561512800755716),(512,11953940565911115702276),(517,112163609419908),(518,125357748953220),(519,436884902009765913),(525,68723436593188),(529,12027664488512367419398),(530,563009333223759925),(537,9335151507164830122148),(539,963883583378350214),(540,1035941177416278150),(541,4612122914324513988628),(542,1035945575865442438),(545,67623992074276),(550,1035923583082487951),(556,8781713156154913759408),(558,247610980067397176060280905734),(560,2072807),(568,8412399899736201928725),(571,8560302678878136615108),(572,8412526029114077519893),(574,10805780576),(576,15053020595190753755202),(578,112709740839044),(581,113809252466820),(583,4353900032388126728239),(584,120406322233476),(585,15089914069593136472110),(604,2662693),(607,4353900032388126875727),(609,468400752277233669),(610,16845684886),(616,122608969900183),(626,16779108567),(629,110016861721360227189096492),(648,119861130453138),(660,8191327264456402321558),(661,14161330326),(662,71637415128356456089854150),(666,972895731106496665),(677,12483698857),(698,981902380337037398),(708,138553499295900),(710,1886474563802689492889026456379398),(715,11946606631),(721,123709823844559),(738,1126021966526152854),(755,56631627399206),(757,15436906723),(759,9298158898588821717032),(768,14899445884),(769,1031425481885646996),(772,1062977070777794724),(780,269902968788186869195566759980),(784,1076488417469587590),(813,1049465172316979241),(814,15089936610131060293671),(819,626466576951970530033482834068),(821,563017030140862524),(822,55531042054164),(826,1639370194458083372),(835,119688268305299409180672066),(838,1135037413527748780),(841,201218077605934),(847,9445795942808591663279),(849,1139537714419056815),(853,139104597057720),(855,4353900023588208279559),(856,8043748802220925706372),(867,51682885394454),(886,454910296507981849),(910,2072791),(911,14905203422929881440260),(915,1153060608667254972),(917,382838957635182617),(933,1751936540138848260),(934,999887088743792787),(935,1769950938648330244),(936,1787965337157812228),(937,9445602263833815408807),(938,1751958533056086060),(939,1823994134176776196),(940,3318039),(941,1842008532686258180),(942,1126034062429536443),(947,106114013405334),(952,9445746397714729664665),(956,106113677860960),(957,15504023718),(959,1135034664748851407),(964,5922721126019523290836145675747332),(966,3318049),(967,3350817),(969,3219749),(970,3252517),(973,3350821),(976,3252519),(977,3285287),(979,3350823),(980,1769972931565568044),(982,1783483730447679532),(983,123708011618464),(984,1819512527466643500),(985,1842030525603495980),(989,84023517487858735846146057),(991,1769946542883889170),(992,68726725025851),(994,14499618272979467206722),(996,10779756650939830535590430053608769228442752663556),(997,123151745187864),(1002,3187007),(1007,302093036919161048847396257836),(1008,563005484866117705),(1010,3219781),(1011,3252549),(1012,10810242428942808555524),(1013,3318085),(1017,3252551),(1019,3318087),(1022,60480052568102),(1023,14610298737421724516418),(1024,56631627014151),(1026,17181917415),(1030,1040453574143320214),(1031,3318097),(1035,8560194582591139094664),(1041,633901768398830475038045937705),(1048,130305551278212),(1055,756685010740740136),(1056,215511728767022),(1058,1026900988382969956),(1061,900800198816596040),(1062,80273342496852),(1063,864771401797632064),(1064,1134987379439861884),(1065,963850593599782998),(1066,1035908187637710950),(1067,684627416702812184),(1070,112163609419941),(1075,657604719426961424),(1076,127007083511974),(1082,1139532215182164040),(1086,1153060608197230779),(1090,139103590326429),(1091,1008886589873487968),(1106,127005942448278),(1114,1643872141999194156),(1116,9445872504003465158832),(1118,9261130317297867784340),(1119,12148088998),(1120,810728206269186100),(1121,59380540940324),(1122,68726255427661),(1123,140750441848992),(1124,8523364151435908554902),(1125,3726625152843020312601),(1126,106115221594272),(1127,56630687875094),(1128,123708011421849),(1132,3984965149811403989012),(1140,9261364533069216522436),(1152,3726625148993387438100),(1155,105565263495192),(1163,945842243478126739),(1166,3837377668281373466660),(1168,3837377668281373466665),(1170,1134992872366907445),(1172,125357748199465),(1174,2150098844208105591415719610859524),(1175,119860593524820),(1176,2150098844208105591415721020260358),(1178,436884902143926289),(1179,292763115857453076),(1182,9445804950009323200717),(1196,2150098845719447346883892655210500),(1214,2072801),(1217,123705259687960),(1218,56631157776457),(1219,56631359103055),(1220,6936804533563372576901),(1221,8302025743848535761056),(1223,972895731106570438),(1224,382835107532316694),(1226,1071984270166614182),(1227,140753462083795),(1229,999917878962176153),(1230,6936791011218812985484),(1231,84122774044758),(1232,1013428127551529110),(1233,1067452076055625780),(1236,4353927054535982620742),(1238,32040039506532928642973762),(1239,1139544861244620988),(1240,1099008066954502340),(1241,8302034753247350628512),(1244,8449622206189340754073),(1247,101715093749800),(1248,101709120864280),(1249,127008962560169),(1250,77380550686333686760472748),(1251,1013428677844287638),(1253,1153060609204256956),(1254,999917878962102407),(1255,3837233542096905895941),(1256,1026943867390058592),(1258,707149814161391758),(1260,262472305868950137102397882384),(1261,106115355779241),(1262,833251703238688808),(1263,9445746396615218036889),(1264,106115557138606),(1265,1153060608197492924),(1266,262470492037476332793191841836),(1267,16040542380),(1269,968384434159108228),(1270,6936804533563641110676),(1271,1153051262549622959),(1272,9445872504003733356719),(1273,1153027619828400281),(1275,12349259923),(1277,15973753054),(1278,2150190453584585897409895756611588),(1279,77380587570814084632092829),(1281,101715093651496),(1283,101715094102056),(1284,1153060607593390268),(1285,1153060606586618013),(1286,1153046863831597156),(1287,1071984270166769833),(1289,101166815191190),(1291,725163659089313856),(1293,68725181653069),(1294,1013428677844189334),(1295,999917328065298598),(1296,1153045214162190489),(1297,9445872513899069612189),(1298,1153060608667254963),(1299,8560118007651766665352),(1301,9445872504002324045993),(1302,123708011364494),(1304,77380587377133458709258393),(1305,77380550686333686760734924),(1306,15089828501747556081668),(1307,9003029041897000100018),(1309,139104194666718),(1310,900803498021822473),(1312,17181941982),(1313,139100905971886),(1314,130300517498940),(1315,99517681868945),(1316,2150183033198643116711202311913476),(1317,139101174472878),(1319,139102919516317),(1321,73753182904656193364131925),(1322,3837377660034230853670),(1324,126459138875433),(1325,4612122903329531928601),(1326,68725584339004),(1327,8412616123095850721344),(1328,77380034150470326601253037),(1329,1153052362061512877),(1330,1153060605512843445),(1331,16845750444),(1332,562985691106377760),(1333,1153027619828400285),(1334,55531511914569),(1335,114905475416096),(1336,130300517498972),(1338,15504023750),(1339,999901932352151702),(1340,184665178586136593),(1343,53332421550148),(1344,68727664713805),(1346,8523395679932774531204),(1347,81919790981188),(1349,6641476438213530296372),(1350,139103522553952),(1351,563000535318700052),(1352,4612100396326712680473),(1353,475423382946137693177195593753),(1356,3837251568591855493145),(1357,12953534641),(1359,12148064406),(1360,1139532214645293120),(1361,9002839869819446468756),(1362,382835108740366361),(1363,810733700538114069),(1364,756683907134595081),(1365,1892577),(1366,53332018831428),(1367,71939609680743873169309783),(1368,1035953268285317136),(1369,1949915),(1370,122606351818844),(1371,17181941998),(1372,238708374114467845),(1373,3726571094801937383432),(1374,1153027619828269213),(1375,62870636653085369849487502),(1376,68725651243059),(1377,563000534983155732),(1378,7674624745369370738828),(1379,3726571094801937383449),(1380,9445723863218750521408),(1381,1040437078246555688),(1382,8412616123096320614464),(1383,113260906021007),(1384,68009493773195773224362132),(1386,292766963879641105),(1387,7674638264415596716168),(1388,9445746397715198877729),(1389,707149264137011284),(1390,38552277361872608571644550915801882760),(1391,1153052362061488304),(1392,3837251556495415623705),(1393,66497856833787026402869393),(1394,131407143190700),(1396,118761685827731),(1397,8302030241949530955840),(1398,137454054727873),(1399,1026875697064837144),(1400,17181917409),(1402,382828510462550021),(1403,12349489175),(1404,15973769438),(1405,109413756452999),(1406,1071984270167023791),(1407,11946737687),(1408,604180027954741832651149353093),(1409,981897982156251301),(1410,16912310364),(1411,9445746394417134690464),(1412,77379554476576516559077533),(1413,8486331034106244432025),(1414,65289410679057909577621637),(1415,9445858993754741342386),(1419,1071983716719779985),(1421,31435871794169839217975337),(1422,1126003273486450845),(1423,1013428677844287686),(1424,1126026915335430311),(1426,126457259827241),(1427,1153060609606852796),(1430,6308945942),(1432,1071978771534889110),(1434,999895335282327697),(1435,127008761258150),(1436,1031423832416788613),(1437,17181917295),(1438,131403989008559),(1439,1153060605177249967),(1440,4353927054535982620710),(1441,9003029036947452944562),(1442,9445602261634188050582),(1443,8301827554674377588872),(1444,126457260343401),(1445,463926292795432998),(1449,140753461772454),(1450,1071984270167023814),(1451,17181687980),(1453,1130525566757953686),(1454,9261364533069014925476),(1456,140752387948716),(1457,9298185943824139460677),(1459,12953493654),(1460,1482905),(1463,1153051262550073520),(1464,810733703222796349),(1465,463926291520200745),(1466,1026930678283706420),(1467,15503655081),(1469,810732055700734004),(1470,1012670619247540825065447899140),(1471,15503999145),(1472,15504023721),(1473,454896551270432809),(1477,4612172464368527310884),(1478,752191854459879465),(1480,6678428501746964791380),(1481,3173137230899041058820),(1482,127008492937417),(1483,3837386660635610390535),(1484,247610980104290664207699984388),(1485,118209647976595),(1486,1013431976714305681),(1487,14905446628855839596585),(1488,981897982156210240),(1489,14429913266),(1490,127558852821167),(1491,16980386014),(1495,495453140528414790),(1498,1026940575633997924),(1500,14899749036),(1502,9445872510600199241915),(1503,16980304065),(1507,15973490865),(1508,77380587633871627382005948),(1509,3837377671030823256069),(1510,77380587633871627313913876),(1511,67405289081771745413832844),(1512,62871559003799854209179781),(1514,16980361409),(1515,16779108574),(1516,14831755284),(1518,127558852591782),(1519,68725986992148),(1521,328785314934104086),(1522,563003285440167968),(1525,37782916774043436552929324),(1528,3837377657284981891077),(1529,140750441906321),(1530,8389484636),(1531,1153048511958818992),(1532,68725651243067),(1536,1098981675319459988),(1537,999917878961684551),(1538,1153060606586691772),(1539,2072798),(1540,2072671),(1541,121509458256037),(1542,106115489988765),(1543,37480722203628425615786028),(1546,743151115872550920),(1547,106115489988768),(1548,32038895664264827462058000),(1551,68726724976693),(1552,262470492148165809933201719312),(1555,25390246441303524251942918),(1557,25389877416323669033009156),(1559,16980492510),(1561,68725651152941),(1563,37783285785506448125870117),(1564,591805464962424588981524570308),(1566,1139542110049312935),(1567,1135025313731870844),(1568,35667149065323536439697440),(1569,67077122334770),(1570,463918595274121235),(1572,139104597278908),(1574,1153039714992750656),(1576,68725651284027),(1578,1153049063459520688),(1579,486445941273698372),(1580,70125630574459423940616337),(1581,77379554490089514397335704),(1582,9335065910730000933012),(1583,17181941935),(1587,108312969494662),(1588,168797668150216573936684183442075429158916),(1589,14429864102),(1591,121502545199136),(1592,37480722140567033904218156),(1597,328785314934104084),(1598,17247993920),(1600,9261364504478491115668),(1602,17181761758),(1603,999917328869679127),(1604,70125667467949770584162437),(1606,13221142548),(1607,127008761372873),(1608,35667370430758769629257801),(1609,562985690770808864),(1610,8523395679932774949014),(1612,8560262142083443769477),(1613,1139544861311647922),(1614,14429913269),(1615,1153060608667254845),(1616,17181917359),(1617,936844940499099788),(1619,292185285143143903719556767776),(1622,12027664488512367419431),(1623,32946918275626545650696196),(1624,269901155104287022974534983741),(1625,1135008822265348120),(1626,436899746289025041),(1627,101167016566953),(1628,127558852591785),(1630,120411020517574),(1631,12148088982),(1632,127008761258182),(1633,454914145603756037),(1634,67099995143061338853965862),(1635,563017030878896181),(1636,1076486768202145926),(1637,436900845800595473),(1638,60754721230774898969837608),(1639,122603466055750),(1640,1153060609606852828),(1642,138546787024920),(1643,15503728817),(1644,3837377677628094857224),(1645,1013428677843796115),(1646,1044961021390258340),(1647,9445777926760882086064),(1649,131404995559591),(1650,85765463941141),(1651,7969961822626411495577),(1652,7785431306752970793092),(1653,50780529785106249844572200),(1654,68726725238869),(1657,8560194581487600410695),(1658,531476438914899987),(1660,10134208599),(1661,62870636653085369849487496),(1663,310368759222208376348527636174021447032905),(1664,9003056068993060610221),(1665,9003074085041173471396),(1666,55616491367525793297211525),(1669,140752992010415),(1670,1035929081311772840),(1671,12349259815),(1672,50583239565337),(1673,37480722203628425615786021),(1677,1035925232349929606),(1678,9445795942809799827632),(1679,8449437547608159789189),(1680,436895898468458528),(1681,436899747497435168),(1682,563003285842878496),(1683,563000535318634528),(1685,9445746397715669524640),(1686,52232909922324),(1688,68725986992195),(1689,46733808017433),(1690,999919528229519510),(1691,17181687983),(1692,1153043562142892182),(1694,801731995284742164),(1695,554661821920322225003855773841),(1696,9445746397716005183689),(1697,16980418780),(1699,68725584339012),(1700,1013431976714698912),(1702,1044962122311262409),(1703,2535563673064706809012201162506256),(1704,140754267463902),(1705,1013431976379072665),(1706,563000534513369133),(1708,17181712591),(1710,328801260268757000),(1712,7969898764533436194951),(1716,999917328870719511),(1719,9003029036946714640556),(1720,8191282202070238806160),(1721,1153049061848850608),(1722,2097359),(1723,123709488152729),(1724,1139544861244301469),(1728,1153045214162190481),(1729,999917878962176135),(1730,9445746397716005191837),(1731,328780366661992465),(1732,5839044630),(1734,1130525566757953671),(1735,16980386007),(1736,1153045214095024288),(1739,184665178586120209),(1740,3837377684775725768740),(1743,17181581519),(1744,999919528296767623),(1745,562985691106394148),(1746,7563957791726800871560),(1748,70124486732196270763475077),(1749,2072751),(1750,12550865062),(1751,8264830478786988376160),(1752,68725986992196),(1756,999919528296767638),(1757,999917878962077849),(1758,554661821920362761248994148500),(1759,1013428127752831126),(1760,101166211055763),(1761,9445746397714998100125),(1762,8560320698773868535972),(1765,8302039253547772117078),(1766,201218077605927),(1769,563017029805154349),(1770,1040432680939102358),(1771,14161477782),(1773,6308945990),(1774,252563344724350999821138575364),(1777,53332622811168),(1778,8486502170891480465558),(1779,8412679160296561352741),(1781,1071984268623061157),(1783,1008926177124515936),(1784,9445872507302469804233),(1786,9335047910074916995096),(1787,9445602263833278390417),(1788,122060287959187),(1789,9445872504003733618864),(1790,454892702778335252),(1791,12147957910),(1794,119687567288493311217205314),(1795,88515048620080),(1796,8486515681690362552470),(1798,4538430527368699109414),(1800,3837377660034230853640),(1801,1071984270166999175),(1807,7969822190145161552008),(1809,436899746758729745),(1810,382835107062530056),(1814,15101296785),(1816,604186074354943536044875022504),(1818,55616491367525793297137797),(1820,7969961814928219381896),(1821,1071986469257355472),(1822,3837251556495415607321),(1824,534850246823776878918754173062),(1826,1035941177416278183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de445683dd1b79 0xd6c28e82e106b6 0x33e400388e1121e 0xb8609f83c4847f) (w 0xab438a85f90555 0x1464365830b005e 0xab652e8329065a 0x249c187c38105c2)) (q (w 0x1a2c394435980a2 0x16dc1bb86d71bde 0x301c2c683410b5e 0x16437e813f124e) (w 0xd962b18353022a 0x145c1958297044d 0xd9428c42978a32 0xd644b882e10a2e))) (q (q (w 0x2384378852100a2 0x73411f8b2d000e 0x736000804d000a 0xeea014c0fd0051) (w 0x8fe194832b0e1e 0xcac11f802f0f91 0x8fe1f086f10652 0x14741a782771141)) (q (w 0x15a411f830715ee 0x146428b8563000a 0x2c0148001165a 0x33211fc04d039a) (w 0x158c11f851d0b52 0x73400580290a2e 0x43788521009a 0x7941e282ac8053)))) (q (q (q (w 0x33602881e90702 0x1440f2c0fd0789 0x459686f10a42 0x1b9c4d7423f809a) (w 0x3344c181cc84ef 0x459686f10a42 0x11a2156c04d0052 0xd041a3826104be)) (q (w 0xa5c4a683070102 0x20628c83ed03d2 0x97e5b189c312fd 0x5dc040843f082e) (w 0x22dc0e185a90346 0x25f428c84110de2 0x33402881150016 0x2cb408b86f10a42))) (q (q (w 0x734014823f055a 0x2422005c001009a 0x22c2014c8a702e2 0x2bbc4e1891311a2) (w 0x10643a8868714da 0xdc20884170826 0x2b440148521027e 0x1c37889bf0376)) (q (w 0x3dc07880050002 0x2c02681f701fe 0x15fc00d4029839a 0xbdc15280c3032e) (w 0x5d40bb83d70522 0x68c39984d9071e 0x1d042d48a2d1a72 0x322040c8d5113a))))) (q (q (q (q (w 0x1a8c01940c383ee 0x246448985a91542 0x105c12081f7001e 0x204290804f0186) (w 0x7dc0148b2d022a 0x400386f101e2 0x3e00581cd000a 0x1bc428c821f0a41)) (q (w 0x7dc0dd89bf02e2 0x1d0417983d88053 0xcc01488a08067 0x7dc0dd8cf900b2) (w 0x7340008007137e 0x1452007c00f0016 0xdc18740298d0e 0x99a019c051027e))) (q (q (w 0xcc004404f8036 0x459686f10a42 0x1340e6800b001e 0x2062d485ee8013) (w 0x27c2a0835302d9 0x229c4be80808187 0x9da040c1150186 0xdc2c68a8d06ee)) (q (w 0x105c1f9825f0ac6 0x104409f8081087e 0x2428c851700a2 0x1484019800708fa) (w 0x2c0008b2d0de2 0x3c11f8005039a 0xc446ea4001809a 0x260ba80e2800b)))) (q (q (q (w 0xbf405a400b8326 0x2c0c783d10966 0x47c3a640098012 0x268c32a86ba8017) (w 0x4dc443400f91f6 0x3ec3ad40338262 0x11f40b2404d81ea 0x13c42ee408181e2)) (q (w 0x30e3a48abc816b 0x28c2064ca770521 0x24244a688a70e8a 0x8c430b897a819b) (w 0x38e3318661043a 0x239c3788171867e 0x23fc12b8311000e 0x5c447341938002))) (q (q (w 0x19943678307000e 0x5c600086f10cc6 0x331c4c0897d12d9 0x239c0b8834f122a) (w 0x197c3328193000e 0x16f469e41bb8002 0x344407183070376 0x281c44a80fd11ce)) (q (w 0x1bc4367800702e2 0x40c986630cca 0x5c457f8b2c82e3 0x1bc4367830701c6) (w 0x447386630cca 0x10142334001800e 0x27b4004400789ea 0x18aa004c39b1312)))))) (q (q (q (q (q (w 0x299c18941718d32 0x6cc65a41938522 0x7363a18cd08377 0x7de33c86550c0d) (w 0xcc208fc11f1089 0x20c210fc10d0726 0x8fe3058607007e 0x9062bc857f0039)) (q (w 0x51a12bc6a50e69 0x100c304414783b6 0x1a744e2425f8cf6 0x352130c38f073e) (w 0x3a06ac5790482 0xe5c1d5854b0d3a 0x624235400f8e12 0x11bc265843c8313))) (q (q (w 0x101c304426788d6 0x146213bc6570416 0xaf41dc4297805e 0xb8645a8674855b) (w 0x1b0a17bc5a90441 0xd3c0a3430f89ee 0xc4e2d48d84828f 0xf521acc67d0d85)) (q (w 0xe3c1ed4365871e 0x74c1b2438783a6 0xd9417483d886cb 0x2b944ca436583a6) (w 0x7f21c4c33f062e 0xee6194832b06fe 0x1a7a1ddc4370c61 0xe5e1cb83ab0a96)))) (q (q (q (w 0x89e28c82270659 0xd3c13d86fd0331 0xf0627384508333 0x29020a2c5830289) (w 0xf1637e872f09ae 0x365a1edc1af14f1 0x1d4c68643e3835e 0x1a5c3604413867e)) (q (w 0x102c1d08c048833 0x18143038041042a 0x17a437386790c8e 0x85604a8e348083) (w 0x182a1d0c2c90c5d 0x102a20ec4070426 0x115e109841f980a 0x1b0a232c4611125))) (q (q (w 0x2a6c2018b0309de 0x119e30386050dfe 0x11fe470864112d1 0x9b2219c6e70865) (w 0x1b64233448993b6 0x19e43738b2710fa 0x7d61ad81f488cf 0xe445258a9b13dd)) (q (w 0x18cc52c8679164e 0xd9445844958dfa 0x118424a88e506b6 0x22421b2c00108ca) (w 0x190446944658c82 0x1254472449b91f6 0x115a24fc461092b 0x1043038605073a))))) (q (q (q (q (w 0x238c37385e90cf2 0x1812020c6331692 0x7dc33c820b083e 0x22921cec6e70bd2) (w 0x1cec1b2441f8242 0x2224233889086cb 0x236c23388e288af 0x18cc22b81f508cf)) (q (w 0x18ec31a8c7d0002 0x7d61b287090002 0x115e0e381271689 0x1aea264c9dd10f5) (w 0x292c33c8489059e 0x33445789db013e 0xe8c1c88709113a 0x7d41d184c8819b))) (q (q (w 0x12261b280010c76 0x224452589db13e1 0x1224066839110fe 0x18d431d863303ea) (w 0x1c2463e83650002 0x158c36c8a52819b 0x1b9c33c89e3164e 0x33431c800083eb)) (q (w 0xdb450940cd86ca 0xc2c155427b84f6 0x18ec24f42ab83d2 0x212a1b2c0010476) (w 0xdb600e80170036 0x119c23086350929 0xd9400081990c66 0x9ee1a7827a86cb)))) (q (q (q (w 0x1cec1b28c5f1495 0x1aec34c8a4a86cb 0x23f44d182ff073a 0xe46319870916ea) (w 0x31f431f81990081 0xd9421f86450e12 0x9ec52541998002 0x3341c880fd0332)) (q (w 0x31f431f80410c72 0xd9421f86450e12 0xd541ab40cd8002 0x18fc63e8041019a) (w 0xd9421f80010c8a 0x1a5c5d040418e12 0x301459386bb0dfe 0x38c430282a90542))) (q (q (w 0x1b9c33c85e90c0e 0x190431d89111226 0xeb2066c6330476 0x102c25284ab13fe) (w 0x17a40fb86050416 0x244448986790dce 0x18cc21f863f0c72 0xb2a0ccc0cd11aa)) (q (w 0x18cc6a886951be2 0x40cc89090dfa 0xe5c0a241998082 0x2b2433c8b271142) (w 0x66448986351222 0x33446a86330e12 0x33602080010dfa 0x666148822d02e1))))))) (q (q (q (q (q (q (w 0x1b0a0fbc4ef0831 0x7dc5d084f70cfe 0x7de37f87010a96 0x7dc16382cb1aa1) (w 0x18d446a89091226 0x431986410c7e 0x1ae20fbc0cd0082 0xa445d0869909de)) (q (w 0x19e4593887d0dfe 0x1aec22a83a0845b 0x8b452186990d72 0x17a41d786050806) (w 0x191431d89091226 0x8b633c86e90c66 0x1b0c61e845f04d1 0x18e417589090d76))) (q (q (w 0x2c9c4898a43072a 0x20c30386d90bd2 0x19e411688d50412 0x431981f71222) (w 0x10606686e90082 0x106020870918f9 0x2b5a066c205144d 0xb2435d41f785e2)) (q (w 0x36ac13f8290845b 0x317c1d5427b8dfa 0x8b6167822c84ff 0xeaa165cd0f0491) (w 0x1bf44e582cf9942 0x181a1abc6790dce 0xc7a1b2ce310542 0x191c681439184fe)))) (q (q (q (w 0x89e08b8226872b 0x5b21cbc4e10b91 0x160c390439d824e 0x1b40a643a18d0a) (w 0xebe11a8346875b 0x144220cc1ed064d 0x1d741ba80ed0abe 0x1c412640ed862e)) (q (w 0x2fc16883ba86eb 0x16ac69a40bf8182 0xb461888b388183 0x97a002c34b0009) (w 0x1ce4050425f8ca6 0xeee3a08af08143 0x107222ac7431171 0x19346a6441d8dd6))) (q (q (w 0xe8637383a088bf 0x3242233c29918e1 0xf7c5cc44898de6 0x127e3218b1a892b) (w 0x1172264c3e11bb9 0xe4c0c9445d87c2 0x30e0ed80c28327 0x9fa186c7370619)) (q (w 0xf7c524427f8e6e 0x261aa800887bf 0x2fa1abc73706ad 0x1cdc00740bf859a) (w 0xb363798b7c801f 0x1222130c73f04c1 0x12c22e44898c6e 0x107e1a8841e88bb))))) (q (q (q (q (w 0x3a004c1c10011 0xe8c130400f8752 0xe8e1f9882284c3 0xea60d6807b029d) (w 0x28ac21e806300b1 0x1ce428080e116ee 0x23a439444e18142 0x322277c56307da)) (q (w 0x1a6452140c9966a 0x102c27d8c050d72 0x17a41ca86050426 0x19e43a186e90c8e) (w 0x13e65e489ca89eb 0x21ea281c1770345 0x1a423445538362 0x1cca2b9c14d0abf))) (q (q (w 0x194c16385870aaa 0x290c34e888519a2 0xb1e39b86fd164e 0x23922c3c92911b5) (w 0x163652c88e30c6a 0x18cc28c84ef0a2d 0x18ec4b544ef8002 0x18ec449459591c2)) (q (w 0x119443f45bd90fe 0x161c31f88e288cb 0x11842c645879252 0x1a7435c45bf8002) (w 0xb1c59385011486 0xb1e33c86fd0e6e 0x4319836516dd 0x16fc2f486790dce)))) (q (q (q (w 0x8b40b843658e6e 0x19e42f481f51486 0x431983650e6e 0x126424a41718b7e) (w 0x14842e180df00a2 0xfb411e858f0a4a 0x158c28b8515005a 0x2d242ca843f1a86)) (q (w 0x17b400086f102e2 0x1b841a041718b7e 0x28c31d804e83eb 0x1ae42bb857d0d36) (w 0x18cc5a485011a86 0x13d2116c7430cf2 0x18cc1168365058e 0x5c60b885bf0002))) (q (q (w 0x8b62a58a610331 0x28c196867f193d 0x9ea1b2c6350bee 0xd9445781e304fe) (w 0x79428c85170ac6 0x4542d783c50002 0x163c292852100a2 0x78e37887371482)) (q (w 0x79647d863511f9 0x78e000846103c6 0x25aa13dc35300b1 0x158c6a1436593a2) (w 0x181424cc3ed0a2a 0x19e437380010c66 0x11c224822689eb 0x13bc0a7814906ee)))))) (q (q (q (q (q (w 0x407e81b10a32 0x1040f486e70bda 0x89e1ab887a8083 0x89c09383530681) (w 0x19e427a86e10082 0x9fc456404182e2 0x1b9c02087371396 0x9ea020c1e30cf2)) (q (w 0x3361a98b7b019a 0xf3416a8a6f0d85 0x272c007889e844f 0x1b9c2f680410e6e) (w 0x3e0b881e30cf2 0x15dc2be80a10145 0x1bf45e640419a86 0x1d0c0f186790dce))) (q (q (w 0xd4c270427b801e 0x350c4e588750722 0x1474020863904f6 0x19e437380010c66) (w 0x16e4230817103c6 0x28a007c00f0e86 0xc3455b84d70aba 0x2ed2020c737180e)) (q (w 0xc3455b84d70aba 0x1cdc0208635180e 0xc4423085eb1936 0x18d444940418dd2) (w 0x10400041e39122 0x22ba020c00f02e2 0x1264041427b8c6a 0x5c4020800f0412)))) (q (q (q (w 0x290c5de8290801f 0x18d44a340418dd2 0x18e44b940838c7e 0x662041c083128a) (w 0x24b20b8c6e1062e 0x5060a0832d03f2 0xf620fcc0490451 0x2fc169422983ae)) (q (w 0xc361bc8b9e817f 0x69a1c8c64111b1 0x119c2fe4499817a 0x135e184832888cf) (w 0xdfc19682950799 0x13be02584c889c3 0x361a1d6c1190759 0x9fc50544f5835a))) (q (q (w 0x149c2c984ee8b7f 0x2dc06944ef8a4a 0xa3e118828e81a7 0xe52293c2e30985) (w 0xc2c61343958dce 0x18d44ba45c1865a 0xbfc1ad83d28bd7 0xbfc1aa83d28bdf)) (q (w 0x17ce2cd8d508be3 0x148a2fbc7a11085 0xe9c02045fb8b1e 0xe9e2f28c408083) (w 0x115a178c2f10521 0xd441ec445786a2 0xa0c3ed41dd83ba 0x17f61838af68507))))) (q (q (q (q (w 0x7cc5c185c11241 0x17fe0398a348b83 0x15ca306c0731571 0x25ea28fc4110a3e) (w 0x21022b9c6610912 0x12245a587c50582 0x9c20042c18ae6 0x1d6a200c4510896)) (q (w 0x2452244c0f901e6 0xddc113457397aa 0x19e46a18b270ac6 0x183e39b82278dfa) (w 0x12a625484a50c09 0x184e48986351221 0x188e47e863911e5 0x18c644986391111))) (q (q (w 0x7d4129c253068d 0x105c54c464b8dc2 0x19a60e788d48caf 0xd1a338c6cd091d) (w 0x1d45e54673826e 0x46421085228cef 0x105c622821a8843 0x18ac03284368437)) (q (w 0x8dc33946858c52 0x1a1e11888be8ce7 0x2322345c55b0b09 0x14ec2984691825e) (w 0x2984148469f8b42 0x1c0c3828ba50c52 0x1a5466b872f0db2 0x15b44ab46a38e7e)))) (q (q (q (w 0x1bee4c086ad960a 0x25ec37fc69513f5 0x118437d47018b42 0x258c4bd870112da) (w 0x874377861e8e03 0x104433186610a52 0x2eba294c5a11aee 0x4ec4e3461f8c76)) (q (w 0x1c443718ba28e23 0x104410e8a1e8e23 0x198c33086150c2e 0x14ec4a486390dde) (w 0x258a388c5a10e22 0x1aac48a47198276 0x1c86319860e8d57 0x6c43908d0f0c2d))) (q (q (w 0x198437d86e70d56 0xd12355c6ef0cc6 0x230c0f988e701c6 0x38e31a86ef0cbe) (w 0x23fc188828d0685 0x1c64355897501c6 0x1c04388896d0cc2 0x315c4ba40e392c6)) (q (w 0x17242b1844119a2 0x1cdc603858f0b8e 0x198432f86390c2a 0x1bbc37d86fd0cc6) (w 0x1efc367428d8e02 0xf8c06f874f01f2 0x198c140866507b6 0x30242e442819266)))))))) (q (q (q (q (q (q (q (w 0x202c112828109d2 0x1fc43fc87f30f4e 0x185430b80530846 0x198423a827d08f6) (w 0x1c0437786fb0cc6 0x2452029c28d112a 0x239c4ba834f0c1e 0x14c319863b0c6a)) (q (w 0x225407187010df6 0x6c42da857280a7 0x258c44a86fb00a6 0x1fc712895680a7) (w 0x1a7c6df8949022a 0x1bbc31d86150822 0x2bb447f88e70db6 0x198c3308349069e))) (q (q (w 0x8742958dbe84fb 0x18e430a86170822 0x198429d89490dde 0x239a140c96d0cc6) (w 0x198c330834b0c3e 0xa3466388fe851b 0x28742088d8f1302 0x2454332865f0502)) (q (w 0x14c09d896d04fa 0x1c044b1889501c6 0x331c38e898080a7 0xd341a888ff122a) (w 0x14a2071c6650cbe 0x25b213ec12f0a7a 0x1c744c0827d0d5a 0x258c380805301c6)))) (q (q (q (w 0x38e34b8b5480a7 0x331a13ec5490a6d 0x12f429042818cde 0x5346438450851b) (w 0x1f603e886a8687 0x23da1f1c065068d 0x1cc2211c8f5001e 0x109c29844418b36)) (q (w 0x11ee1f98c5688eb 0x11d2294c39112bd 0xfa223ac59f0a76 0x11d44e68df91932) (w 0x167c29d84ed084e 0x15d4007892e88eb 0xf9c1f48b1e8a57 0x1a8421886288ae7))) (q (q (w 0x4f409a83e48c1f 0x349c62887ac8c3f 0x29d4032877a8cc3 0x10661c2841880cb) (w 0x534024804b0c35 0xc6409940499002 0x15b442641338a1a 0x242c000890c8cc7)) (q (w 0x1a861c788a88ccb 0xa44533836f161d 0x342c1ec83d50546 0xdbe18b8a9a8547) (w 0x18220e5c1cb0299 0xca40f586cb0502 0x25421eac381065a 0x16ac08746ab801e))))) (q (q (q (q (w 0x265c34f46ad8b62 0xe041e3469f8b42 0xe5633c83948df7 0x376a380c53d0bbd) (w 0x168451d47118a9a 0x12fc20a844a8e33 0x1bf439b8b26897f 0x135426c8b308e43)) (q (w 0x3dc12e44d9834e 0x13662d984d884bb 0x1a6c391c4390a71 0x1c9639887330db6) (w 0x1c02394c4cb0871 0x2402380c7410b42 0x32b430a473b81fa 0x1fb41fe46178c2e))) (q (q (w 0x1b2c387832887fb 0x1d160d68d968e1f 0x36fa3a3c13b0191 0x1d361f483e70276) (w 0x1d5a3a9c5b50a71 0xe3a3afc0f501f6 0x4ec29c47618176 0xfa41f385b50ec7)) (q (w 0x1da6054818e8ecb 0x26ca3b5c5991b05 0x8b4314476d83c2 0x193c36c87030e0a) (w 0x8b639e8d510d2a 0xc441a482c316cd 0x1d3e079874e8587 0x1dbe2f2848f194d)))) (q (q (q (w 0x2b523b9cac11705 0x1dbc4f247758366 0x1bc379821a8eef 0x15bc2e5407580ea) (w 0x10c4071421b89c6 0xd0418b829081c7 0xa7c14c83cc8ef3 0xa7e3228e3c8533)) (q (w 0x172c2e384bd09d1 0x2e0de800a89d3 0xdc60c88371032d 0x31522ccc5991b71) (w 0x163c153477d8e7a 0x286c2e547818362 0x11439247838ada 0xc3e341830e8f0b))) (q (q (w 0x109e3588427002d 0x155426684a7021d 0x1e1e02683a88d63 0x1e2e27884fb021d) (w 0x1e5e09e81351181 0x2c1c6e180d50bb5 0x1e761c783d681ab 0xf4a3cfc5b50239)) (q (w 0x74c1ec47a186de 0xe7c34c89c48f4b 0x18cc351439f871e 0x1a66000863b11fa) (w 0x1a6447b879f113d 0x1e9e27b8cde8d33 0x26c2077c31b01dd 0x1ab429947ab8cf6)))))) (q (q (q (q (q (w 0x32f46d084388d5b 0x1ee628086228f6b 0x1ef647b800111e9 0x1efe26786b1185d) (w 0x129c087857b113d 0x158c53747bf8f7e 0x1d840d247c391f2 0x23b417e834f07a2)) (q (w 0x22040d788610362 0x16142ad87c30356 0x1efc3588589094e 0x141447942fd91f2) (w 0x218417e88d30c8a 0x220447c87c3035e 0x19145c088d285fb 0x1d86479862316ea))) (q (q (w 0x9da3e1c53f1335 0x234c06687350d52 0x18cc53a88fd0c76 0x126a13bc45b08c6) (w 0x116c13b81e51972 0xa3c24d42778c66 0x1ac45eb445b83ca 0x4c203826688c7)) (q (w 0x18ec469809f019a 0x9dc22d846311fa 0x18cc35887610f86 0x16142ac855705fa) (w 0x10da066c7bf094e 0x227a133ca7500ca 0x129c276810f0af2 0x8b44694277819a)))) (q (q (q (w 0x1ac413b88f30c8a 0x1612066c0cd0f72 0x4ec2994277891a 0x1e2c2ac8d5085fb) (w 0x354222dc6b10ba6 0x15645eb44638e7e 0x1efc253845b0b0a 0x14fc356445b8d62)) (q (w 0x129c21385570252 0x126e358853f1b76 0x14044308e2311f1 0x137424d88810a0a) (w 0x2dc0d0449b8ac6 0x32f40d0c72900c6 0x13cc087855b0a92 0x1ac409f81af10c2))) (q (q (w 0x6ac2dc849b094e 0x158c26e845b0b96 0x4a40d080c089db 0x1ac4279810f0ab6) (w 0x172c0d5849b094e 0x22042b184dd08b6 0x9dc28441a189da 0x1efc25385b90342)) (q (w 0x44c02b41a18936 0x15c3948cbc80af 0x173406a878b0936 0x23e42e985d50d62) (w 0x145a02bc45b0342 0x35447a8057063e 0x23e42e985cd0baa 0x15e35885630342))))) (q (q (q (q (w 0x1ef206ac997131d 0x35202bc0cd00ae 0x181a066c4cf0996 0xb41ef4113971a) (w 0x68628a8517005b 0xc7e371833d0a71 0x12da19ec09519d1 0x108a22dc405015e)) (q (w 0xc0c6fb449b8e3a 0x1a6c2d88c2e899f 0x13ce1f78aac89db 0x34a071c64701c5) (w 0x6fc3a34085810a 0x177c02b85da81a7 0x142639f86c280af 0x6822abc1c1113d))) (q (q (w 0x72402b41a18b22 0x7260d78d8680af 0x32122acc38f07a1 0x94c1a045cd8e7e) (w 0x174e4f3873484a7 0xee01d84af0815 0x152a257c0f90e9d 0x1756360872d0e0a)) (q (w 0x2cda146c4bb0519 0x13441a346ad8da6 0x193c11889950c5e 0xd1c567819e89a3) (w 0xb02317c31702ea 0x10bc1b342c18c22 0x102c22f801c8d63 0xcbc3058607095a)))) (q (q (q (w 0x1bac2f480ed0676 0x3ac28686db002a 0x17a41888d6f0a1e 0x56143828b0dd6) (w 0x1b946a687030039 0xabc19c80e7047e 0x83c3058607095a 0xc442f482350522)) (q (w 0xd1a073c0150dd6 0x39e073831101ca 0x83c30382af0671 0xec414840eb8dd6) (w 0x17a400a80e701d6 0x14445a140158622 0x19f424683390522 0x10743038437047e))) (q (q (w 0xf9c37580130426 0x18ac3148afd046e 0x1a5400a83110bd2 0x8fc35883e481cf) (w 0x83c075860b007e 0x5437583110bd2 0x3ae3758d00807f 0xd9a076c07f1ab9)) (q (w 0x1a5c00b423f886a 0x1d92197c3e50812 0x28dc197860b0426 0x18a411a803f0522) (w 0x5437583110c5a 0xcbe2f480e7047e 0x5c51b8ba50521 0xf9c109860b0812))))))) (q (q (q (q (q (q (w 0x543758311007e 0xcbc21885e9047e 0xd2419f401581ce 0x563238014807f) (w 0x39e445800f1119 0x8fe46e800f11bd 0x12da197c35107a1 0x12744f240398072)) (q (w 0xf341e4871b0572 0xe521b3cd2718a2 0xe5633c89b11816 0x66636c87050331) (w 0x1bbc2f38dcd1351 0x10760ec8b9c87a3 0x35d20bac1750349 0x78438044358e7e))) (q (q (w 0x10de381844083c3 0x1e9a220c50b0ed5 0x16c4066449d8ca6 0x12b631f8cd8819b) (w 0x352287c63d0cad 0x6fc06440d58b62 0xb1e32982c68193 0x1d2146c6f30519)) (q (w 0x2fd4330407580fe 0x12631a80488a23 0x25fa1b3cbf506cd 0x25e2316c94d0c72) (w 0x1df231ec97f0c6a 0x3f448146578a02 0x32341ea46619132 0x4319869781fa)))) (q (q (q (w 0x144c1b184248d63 0x97a1b1c38107da 0xd6201cc67b0072 0x2fd4016435985f2) (w 0x1eaa016c5150a2e 0x11f42ec46d38806 0x145223ec5b90a82 0x15a452e8ced1962)) (q (w 0xf9c53a45d988e6 0x7400d80170dcb 0x19ec34a8e3a8de7 0x4319845f0de6) (w 0x17ca22fc5e90a02 0xfd22f9c73d0e06 0x117a1fac5790b3a 0x1cf421b445f8be6))) (q (q (w 0x100c0f88b568e03 0x17562ea869b007a 0x152c13182511b59 0x169401e825f093a) (w 0x18cc280873d0baa 0x25fc31d88eb0e02 0x946007800108be 0x98e5ab83591225)) (q (w 0x83c34d825f0145 0x1ac447e8b5714c6 0x224c39e85a904c6 0x117c28080010c66) (w 0x13a051c2510e02 0x1a6c17a82a104be 0x140433e8a631a3a 0x94631d863316ae))))) (q (q (q (q (w 0x98e33e82f51a39 0x28c38085a904a1 0x2882051c73d0002 0x9462a085010e7a) (w 0x9841eb40a38146 0xbfc458874903b6 0x431980a30b1a 0x18d40a388ae84c3)) (q (w 0x42c6874904c2 0xfb42af41478146 0x431985190296 0x2ac20a5cd890822) (w 0x147c23481ad013a 0x986208858d0c66 0xd6628081ab1a91 0x13426485eb0901))) (q (q (w 0x15c41ac814d0096 0xfb428a85630ad2 0x52c07d80f504c2 0x2cb41f084c10b1e) (w 0x184c280843f1b12 0x3c051863d028e 0x17d428a404b8002 0x42b48ced0bb2)) (q (w 0x79414086c28297 0x2bc465f82f50dea 0x45439e85a916ae 0x163428086330096) (w 0x28c31e81470c26 0x11f2025c001001e 0x148428a858f0ac6 0x38406c841107da)))) (q (q (q (w 0x1634280804b03c6 0x12e37880010146 0x36602585a90459 0x3864bc864111d5) (w 0x12c42088ccf0bad 0x1cf451986b90a5a 0x36423285410d2a 0x4319800f0de2)) (q (w 0x28e02580a30a02 0x1b6453382c90c55 0x3642d48d5081b3 0x18cc34a873d0efa) (w 0x51e02585010002 0x51c34a873d14c5 0x431985010096 0x1bcc31f8bb48097))) (q (q (w 0x298c27884fb06da 0x1cf431986950be6 0x102c21b8016828f 0x7c436184f109f6) (w 0x2d2404182f50cfa 0x51e39e8633028e 0x7c639e85a916ad 0x8b645386391161)) (q (w 0x12c2d4814716ad 0x23aa130c73d0002 0x23ca140c94d0c8a 0x5446942c9802a) (w 0x14d2164c2c90c8a 0x25aa1acc3e707d2 0x1c5a1f0c96916e6 0x2ed2205c6f70a9a)))))) (q (q (q (q (q (w 0x254a22fc4fb09e2 0x13264af847d801e 0x12da28fc4e31a41 0x34fa296c0b30d06) (w 0x10a29ac127069a 0x12941b881970552 0x4d43914371894e 0x98448640198032)) (q (w 0x3c4aa44a59216 0x3c6c789608a97 0x152c4b0454d92aa 0x157e07e83a88a97) (w 0x284c0f7c1ef0521 0xc5c0f745d583ea 0xc5c2ea41ef8dc2 0xb1430e45d58682))) (q (q (w 0x338c1a342c5857a 0x1b6c37185370e6a 0x16d409387c30a7e 0x1c0c369803c8bd7) (w 0x6f428146b18da2 0x129c2ef46b98b5e 0x12cc06d45db8bb6 0x190e3218e108967)) (q (w 0x15860bb85790ac1 0x16d4094853f1929 0x1bce04b8da88da7 0x1d444a68e050311) (w 0x1a422480270ad6 0x53c28b81170232 0x260428c83ed0292 0x4fc2a286331276)))) (q (q (q (w 0x25c437880010a3a 0x1594634411784c2 0x14942e380510976 0x26042908de30b92) (w 0x3ec13089711276 0x362422284ee8313 0x451a82cd029a 0x164c2c8817d0de2)) (q (w 0x45c07d80f50312 0x9844b8893b1302 0x1b5c2ea41178de2 0x2b7c2d7803c82fb) (w 0x10d41c7869d1a6e 0x21e43198bf30606 0x22dc0d88919035e 0x41308971022e))) (q (q (w 0x45c0d889190e7e 0xf6208bc26112e2 0x32ca0c4c2ff06b6 0x5f431e4445822e) (w 0x4093828f0682 0x45e22281171132 0x1cd20bec20b04dd 0x1044290858f0d62)) (q (w 0x1a542f48a751a9a 0x384140863b12fe 0x4319811711d6 0x16bc39840e18de2) (w 0x193421e41178e06 0xa3e39f8c548503 0x11164b380e112b5 0x315a224c6d11901))))) (q (q (q (q (w 0x15c44ec44ef8c6a 0x4fc2a345698ad2 0x17b467f45d5887e 0x25740ed83490736) (w 0x3c42f6823b0062 0x243445580fd11ee 0x534028804c8c7b 0x12044ec81ad0e8a)) (q (w 0x23143f088cb0976 0x248c03f83f301da 0x1cec47b803112c6 0x35e445546b18bda) (w 0x257435889670dd2 0x17b439d88f70062 0x262a31ec63d0d63 0x22ac0ed88cb09ba))) (q (q (w 0x25741f9851b0ac6 0x1cec47b85ed0062 0x18f4358890d0baa 0x5242ff814e8a37) (w 0x17fe16e8c928bab 0xac615884b50d19 0x2f9225ac65d1091 0x2cf4686463d8362)) (q (w 0xbc617d82f08cbb 0xa9a358c0971911 0x26c72047018362 0x1d1e29b8723885a) (w 0x109c46084f71911 0x36e4286833d085a 0x9da19ec5330a6e 0x19d467642778906)))) (q (q (q (w 0x2b12216c83d0902 0x1b5c0f7474f8152 0xc64098834683df 0x10bc43447618462) (w 0x25c134442f8462 0x1d8421788c10406 0x23da134c231050e 0x163c29784110a46)) (q (w 0x4540cc8735141e 0x8c43288171068e 0x1cd20b8c69504d2 0x2dfc34a86d909a2) (w 0x19043de417182e2 0x1a8a0ccc17111a6 0x1d0421b42698c8e 0x1cf449e810e885f))) (q (q (w 0x1d72268c6950be6 0x2a02291c29114ce 0x164c39a81a10dea 0x23d42b685210b1e) (w 0x29d4268841111f2 0x10fc3248d4d0d2a 0x240c47b86f111fe 0x66447d85e90846)) (q (w 0x108c16487bc8847 0x6660b8819911f6 0x23b434887811101 0x168435186df11f2) (w 0x23d45ca864d191e 0x23cc164c49b1206 0x134659085388847 0xdc42558deb0085))))))))) (q (q (q (q (q (q (q (q (w 0x299c08780b1032e 0x10c40b0816302be 0xd0411a86250a92 0x10fc26285330a72) (w 0xddc38186dd0db6 0x15b4211871716e2 0x23d4399873d11f2 0x1a5439a86f50332)) (q (w 0x118448185cd11da 0x6642da81990276 0x4cc0b98b708163 0x15b40af88c10e2e) (w 0x23e42a48341046e 0x1cf436e86f5098a 0x16d454287330e6a 0xb2434c890311da))) (q (q (w 0x5c4469869508c2 0x23d40cc80b10f2e 0x43e1a982388163 0x1d1a0afc4df0b91) (w 0x172a0b1c12f0a7e 0x5c60d581c51516 0x1b8c5d1810f18d5 0x1a6c34e84390ec6)) (q (w 0x1b6c3b1410f8b6a 0x43c26c84390e6a 0x69c0dd8861016e 0x16d409380cb02e2) (w 0x15a065c0b1087e 0x15e2da873d0a7a 0x14fc2f586590679 0x15c47c80cb11e6)))) (q (q (q (w 0x15e3de81270b6a 0x280c50981ef0681 0x15c31d81e511a6 0x15e05888fd024e) (w 0x1cf42d4826316ad 0x33b46578a7e8197 0x145c0d080fb135a 0x15b43c18d27097a)) (q (w 0x23e40d882a70c7a 0x126c46989030196 0x188c31d81e50c6a 0x23bc47f86330c72) (w 0x15c44080b111fa 0x94c36b86048197 0x43e32a86090c96 0x23bc2f2804902ad))) (q (q (w 0x55e05888fd0dde 0x13446981ff172d 0x23ec216810f0f36 0x29fc33783ed02ae) (w 0x3ec07a86f719da 0x12f46288517135a 0x18f42b687831a4e 0x23bc47f81b1054e)) (q (w 0x15c44080b111fa 0x301c481813b0002 0x13606587bd0b6a 0x271c29c853b1c89) (w 0x2bc46ba86db098a 0x16d402688f90e7a 0x32c3de813b0162 0x15e1b385ca809b))))) (q (q (q (q (w 0x2c615b82bb0c39 0x32e37782c50796 0x23b2026c04d11e9 0x234a087c04d0aae) (w 0x23b447a811b0d32 0x5f2026c10f009a 0x9c4e74097812e 0x46e33d86bc821f)) (q (w 0x17a0abc73f0311 0x267c19d405f89aa 0x35642ba417185a2 0x1bf40e685770afa) (w 0x2d62d280b482fb 0xd441ec836f1615 0x6664f0804c8313 0x15d20d0c46112c1))) (q (q (w 0x22aa0e6c5770afa 0x16942ba41e5871e 0xa3461041ef8b36 0x47e092811e846f) (w 0x69c0bb85b71769 0x2ac08f81bf13aa 0x94e1b98290824b 0x98e2ce85a71769)) (q (w 0xb162d985ad1769 0x1a9416980cf09b5 0xe6c0048216819f 0x2607884790692) (w 0x25a40078bdf12f1 0xb144af895304c6 0x254c09f80090156 0x2442004c0a9014a)))) (q (q (q (w 0x25e42c780090e02 0x25a4162895f001e 0x264a980ab04c6 0x85e0df810d0a69) (w 0x85c02683811a9d 0x25a4062892b12ea 0x254c4af800f12f2 0x240928890818b)) (q (w 0x4140774125814a 0x2ed414888450aba 0x2f405d80b7033a 0x224408f80ab0152) (w 0x2609280a50012 0x5ec18d818d1639 0x2ed414888450e0e 0x2a405e80bb016e))) (q (q (w 0x3be00480a50156 0x21140318061019d 0x5dc0b98291176a 0x3bc0d28175034e) (w 0x29405580a9037e 0x4cc06240098012 0x25a44a980771122 0x68c2c7818b0482)) (q (w 0x25e41c9804d017a 0x5cc0cf80bb0756 0x16a44b440bd837e 0x4144a9889100ee) (w 0x1344bc80bd0322 0x67c05d83930756 0x240df81310346 0x129c5da40bd82e6)))))) (q (q (q (q (q (w 0x39426681910aaa 0xbb40d2819f01ae 0x2f4488838f0176 0x2f60b98009037e) (w 0x158c078851712a5 0x5cc05e8195031e 0x14ca004c009037e 0x2f62d481a30ba2)) (q (w 0x31602680151221 0x10ea067c8bd0099 0x3f45ef40e581fa 0x47e1e7839e81df) (w 0x2fe2092c59d0ac1 0x1284657413386fa 0x12520bbc5f902eb 0xb0c0264045808a))) (q (q (w 0x1204702839682f7 0x6361a4804c8317 0x25c35886f30d19 0xd3c17f86591a3a) (w 0x25e280874912fa 0x104a0cac5a116ad 0x10ac64c419f8f42 0x1b7432e42178c9a)) (q (w 0x1d242d08aed0e66 0x140429d8217012e 0x17842bf8016812f 0x1d240ed8b09160e) (w 0x52455388a8842f 0x6ac4e3811510f6 0x16845768d2b0db6 0x25c1a48351042e)))) (q (q (q (w 0x25e28087490a76 0x85e37886ef12c1 0x22a2120c2f9061d 0x47a131c8ab04c2) (w 0x3c44aa81970c9a 0x254c0f983911186 0x14a446f411f91ba 0x1d2408f804b01fa)) (q (w 0xe4337804b83b6 0x98c2bf80af08b6 0x25c2028501069e 0x98a01cc31d12fa) (w 0xe604b80390186 0x28e44580a31119 0x2540ae8281000d 0x101424180130a82))) (q (q (w 0x1340e787ae800f 0x25c00380a30072 0x10dc6ac8016800f 0x3472003c0070e92) (w 0x98449740138ca6 0x10dc6ac80398aea 0x231c02640978e92 0x2ba42cc8426815f)) (q (w 0x6a08fc53b026a 0x14ec09e84411342 0x14ec08f857282bb 0x25e003809702ba) (w 0x79c242813519b5 0x9844aa411f8a76 0xe64026415d92c2 0x4dc098848483cf))))) (q (q (q (q (w 0x196412080588503 0x12a02cc749069e 0x1a7435f866f0562 0x15fc06183d7071e) (w 0x2d9c026826303b6 0x1d2424e897d0a02 0xbe420f82388097 0x115c1ec8345090a)) (q (w 0x1d242a083511ac2 0x98a061c1cf00b2 0x12c1818a9b0c5e 0x1640e780c30146) (w 0x25c08f82810906 0x35641b64007800e 0x16846e18749086e 0x9844a081db0e92))) (q (q (w 0x1c4538007127e 0x12e15186a2800f 0x346a02cc29d0659 0x25e1e985f119ae) (w 0x2d9a051c00112a1 0xd2446683990336 0x1aac4ae40c3809a 0x90607a8494823f)) (q (w 0x140a140c3790e55 0x102400b42a38b5e 0xb163658cc68587 0x1eca164c5810e4d) (w 0xb1419442d18706 0x22a400788aa85a7 0x242c39d890885db 0x158c3b943039222)))) (q (q (q (w 0xc6018804c8637 0x5a181c3031105 0xc219ec57f0af2 0x4445c8434980ee) (w 0x2f7c070436d9152 0x1a2c0c7436f801e 0x2160e2808486e3 0xde646d83f311b9)) (q (w 0x1da20d2c0bb0349 0x5cc0d281930726 0x2a40c941098212 0xfa20c7c1a5031e) (w 0x3c4864391802e 0x35a40a643979216 0xe4600d83908733 0x162a1cdc3ed07a9))) (q (q (w 0x120c2eb85df03aa 0x49c682439f891a 0x1bd453843d5837e 0xb2202c72d0d7e) (w 0x104e54087130bea 0x107e31986a31691 0x3332211c79f1139 0x4b40b282150632)) (q (w 0x21fc4e0812703a6 0x107c07880c301de 0x237c1df800106de 0x108c44e823f11d6) (w 0x107e2db85c4847f 0x2372211c5b70931 0x98446e423f847e 0x17740bf80bc8877))))))) (q (q (q (q (q (q (w 0x13c27d813b0032 0x4742e681170db6 0xefc33483bb086a 0x16845dc82870e82) (w 0x238446e826111be 0x364446f40bd847e 0x2f40e788dd04c2 0x2f611f88e10e82)) (q (w 0x2afc068805b0e51 0x237a02dc05f0152 0xd9a068c8dd0002 0x261c610417f8816) (w 0x52c46a81b31436 0x10fc47388d7017a 0x195a11fc00f11d6 0x98446f43678c9a))) (q (q (w 0x110605e88d48777 0x57a22bc5b516ad 0x434026415f8b26 0x6a40c081a6821b) (w 0x12342d587b48303 0x116e2b385c68353 0x2d7223cc7c113c9 0x45436344838da2)) (q (w 0x331c14a8442891b 0xa561bf8299079a 0x33214ccdc3125d 0x132066c1e10e82) (w 0x834026437f874a 0x806100804c841b 0x132199c3330099 0xcd4026433b8676)))) (q (q (q (w 0xe361c6804c866b 0x13219cc3390099 0x267402643318662 0x110e4c4804c874b) (w 0x132088c1110099 0x1bac02644958dd2 0xd561aa804c8933 0x132103c2070099)) (q (w 0xd34026434b8696 0xc46188804c869b 0x132104c2090099 0x84c026420f841e) (w 0xd7618e835c8427 0x2a4a10cc31d0431 0xe4c026449b863a 0x13365b3804c8727))) (q (q (w 0x13226acb690099 0x290c02644db9546 0x14a6532804c8a07 0xeca29acb010099) (w 0x2e6c02643b3863a 0x1576600804c8aaf 0x1322b0ca230099 0x48c0264573993a)) (q (w 0x162e68f804c8247 0x1322ccc8850099 0x291c026459d8c06 0x169e6ff804c8b4b) (w 0x1322d6ccbf0099 0x2a7c02645b398ba 0x1746483804c8b8b 0x132139c31d04e5))))) (q (q (q (q (w 0x140264107820e 0x64e0c9804c800b 0x1320b4c1690099 0x199c026421f843e) (w 0xb1e163804c8be3 0x132301c6870099 0x72c02640418082 0x5600a804c8397)) (q (w 0x13218ec31d0cc1 0xfc02640eb81d6 0x1126224804c807f 0x1320b8c1710099) (w 0x25c026436d86da 0x426084804c812f 0x1462026c18f0099 0x9c28c418f87f6))) (q (q (w 0xfee29e81a8804f 0x18762eb81610bb9 0xa5e07f82970659 0x178413c84fb1b95) (w 0x9e63a4813f18b6 0x10dc6ac857f0ae9 0x2344446854704f2 0x1c3a4843f04c6)) (q (w 0xf3c1734279839e 0x2b8c0c942e7871e 0x1b1470643cf8726 0xb461bd82d0886f) (w 0x13602681a50725 0x6962cd85790839 0x370a2cdc35910ad 0x16a414c45e18386)))) (q (q (q (w 0x1cb214cc73d07ea 0x382311c7030b56 0x5401840e1801e 0x169e09785a68c5f) (w 0x16840f084a70ed9 0x19ec329860483c3 0x128c33a46498806 0xe0438b8cc70c97)) (q (w 0x11cc6578cec8caf 0x1cfc17783d288e7 0x22ac16489668cbb 0x36c2164c3770702) (w 0x19862b68a8f06c6 0x106c60f81f30c95 0x12c0c4427584ea 0x1cfc0e3815706a2))) (q (q (w 0xd442f7819e8097 0x12e025890c82af 0xf5a0c4c1c11155 0x62639f818903ca) (w 0x13fc6cf85af0ae9 0x79458e88aa833f 0x62454d83170e0a 0x6bc153894e8313)) (q (w 0xb9a0e0c88d10da 0x67c1148377148a 0x704455873f099e 0x34dc2c782ef12ba) (w 0x62434e872f0dea 0x2adc4b3873f04f2 0x12c39f81890d3a 0x19246f7404b921a)))))) (q (q (q (q (q (w 0xf8a0c4c6d90e06 0x83c304406380c6 0x1cfc650419f8cfa 0x17541d684888383) (w 0x79600a88e4838f 0x64a114c73d1ab1 0xb9e1c98339041e 0xbbe1bf820d0671)) (q (w 0x36a1ebc20f0671 0x20fa1f1c08519d6 0xf8c05280a90206 0x4a40058a7705e2) (w 0x8fc5a4400b8b6a 0x217c00588df01a2 0x6ac0d881b310fe 0x15b42e185c709ba))) (q (q (w 0x22743088d4311d6 0x2e46e80bd11aa 0x13ec2ee81c31139 0x168c02741038b42) (w 0xd0a11fc53d07f6 0x6b426e804f0a16 0x217c55485dd016a 0x21fc44e841d0386)) (q (w 0x350446d8b49047e 0x40c2d088d50c22 0x40e47080bd0e7a 0x2c47083bb0016) (w 0x142c092400b91ba 0x4440cb41258e06 0x24f402740a5814a 0x191c34a85f30e7a)))) (q (q (q (w 0x237413088df01c6 0x8fe3308014832f 0x65c46a88eb11c2 0x239432380bd1a86) (w 0x23aa005c8dd0016 0x2f446a88dd047e 0x65c47043439a86 0x14f44cd41978686)) (q (w 0x3f40c18d108687 0x65e32381968307 0xfbe1f784e30895 0x21fc42f81631139) (w 0x109a0b1c1b10366 0xd4235846f0952 0x142c36f86d50c16 0xfa201ac653080e))) (q (q (w 0x163c2868035139a 0x2c2c782fd0016 0xbf66a188ea806b 0x235446e844b8c7a) (w 0x14ec470887f017a 0x351a237c0350a7e 0x1e0c69389ad08e6 0x235c473823d11d6)) (q (w 0x2f446a858f0bda 0x12f42dd88dd087e 0x1474010840708de 0x21fc05e88d50362) (w 0xd429f853b11c2 0x11441f40218016 0x155c28a80f501f6 0x11646e8d110a2e))))) (q (q (q (q (w 0x16ec0228a1b05f9 0x237444e843f0bda 0x14fc29d88e110fe 0x26b2022c00b006a) (w 0x1142e585650ad6 0x147400588d711ce 0x235429d88e10362 0x237429f887f017a)) (q (w 0x112a010c021006a 0x2f446a88dd097a 0x14fc29d88e110fe 0x86010800b006a) (w 0x102c14e84f30c31 0x239c1c084250286 0x23ac2b685ed11ae 0xf3a01ac8db11ba))) (q (q (w 0x22740df82e1056a 0x34b46768dd301e2 0x235c47389ad0aa2 0x2f446a856d18a2) (w 0xd427988dd11d6 0x23ac2b681bb10be 0x235428e800b0bda 0x237401088db017a)) (q (w 0xe0450140359a86 0x1a438b80f102ca 0x114409486c90a2e 0x6ac0d8887f0c2a) (w 0x15b437786390b96 0x130426f8d4311d6 0x2c46e8035098e 0x2f446a819711ca)))) (q (q (q (w 0x2394081802111b6 0x141456e4021832e 0x21fc42f82f10136 0x18f40d581b30516) (w 0x67c50d87830326 0x184431c8b49005a 0x18cc330856d0bda 0x23846d883ed01a2)) (q (w 0x237c46e80e104c2 0x235433081e5005b 0x164c2c880bd113a 0x344130863311c2) (w 0x8446f80e10016 0x1cf4583400b91ba 0x2c2bf8579009e 0x10ec46f81d50a7a))) (q (q (w 0x1a943964021913a 0xddc1c987170dea 0x1161078194806b 0x40e46e80f10a2d) (w 0x4d628681350a71 0x126401a80450ab9 0x40c13088df0b3e 0x13c43f83bf0936)) (q (w 0x1604475857f0af2 0x2c2e7856311ba 0x95a01ac89d0042 0xddc1c987170dea) (w 0x37e441f82130aba 0x158c43f849b0932 0x4e41df88dd0016 0x237c2cf8103006a)))))))) (q (q (q (q (q (q (q (w 0x15fc2bc804f04c2 0x158c44e858111d6 0x110446e80210016 0x7f43cd83bc8043) (w 0x17b40a184f3084a 0xd654780ff0702 0x19ac01a86cb1aa9 0x2f446a80358702)) (q (w 0x236c005856311ba 0x26c209cc02111c2 0x36c438d83ed0cde 0x23842b188dd0932) (w 0x65e09c80210016 0x384c2ad8123107d 0x1a542c282130d0a 0x9dc32387ab0c16))) (q (q (w 0x21fc010800b0e12 0x48e2f481390932 0x162401d84ab06e1 0x4340cb83770246) (w 0x4e40dd885f03a2 0x1624470856311b6 0x21fc010800b0e12 0x1340c383e28247)) (q (w 0x13742d285570b6a 0x217c0e8810d0b86 0xf8a0cbc5630376 0x13c25385570b4a) (w 0x3440e8855b030e 0x217c0e8810d009a 0x65c2c785630376 0x16240918b4901a2)))) (q (q (q (w 0x4e443f800b04ee 0x84470870911b6 0xc44173404d8882 0x314421687b3056a) (w 0x137c2718d270206 0x126c0d884990b96 0x162402680bd11aa 0x17b446b88e70e12)) (q (w 0x84470800b0ac6 0x13a026c8dd11b6 0x40e2bd858309da 0x237c475800b113a) (w 0x13646e804d01c2 0x48e25e838102fd 0x235c091810311d5 0x2c2b185cb0b8e))) (q (q (w 0x22742da804d02c6 0x48e163804c8207 0xfb409cca870671 0xe4c0c9819f041e) (w 0x194c21687b3056a 0x23ac3c18d2718a2 0x40c24c83110246 0x58c2e385cb097a)) (q (w 0x17b446b88e70b6a 0x2374026800b0ac6 0x1764016400b913a 0x198400a88e5130e) (w 0x237c06880e10c66 0x17b446e889d0016 0x2e220804d087e 0x2e005802111c1))))) (q (q (q (q (w 0xe0421282bf1b61 0xb3c50540218ada 0x1363498616805b 0x1d4438e851111d5) (w 0x330c28b804901ea 0x16342f286ef0ede 0x235c2da8b9511ca 0x23540d8800b11c6)) (q (w 0x13a081c8dd017a 0x13b439b83ab1416 0x23ac091ca4f1b56 0x21fc46e81030ada) (w 0x1a6c06a41038bd6 0x15e402780d5884e 0x168439e85d70afe 0x40c470853b0a02))) (q (q (w 0x3c407e85f0809f 0x63a081c00b11ba 0x36c4475416381fe 0x2c47183790246) (w 0x29b2091c8dd009e 0x236c46e84ef0946 0x2c471804f06f2 0x61e005858682ff)) (q (w 0x1a5438c88c511d5 0x63e00588e311ba 0x23840c7817f11c9 0x1d7c38f417f8246) (w 0x13d41d4880101f6 0x23ac3ca8028831f 0x146407d810303f6 0x239c0c7885f03b2)))) (q (q (q (w 0x12fc09188e111ae 0x6e414e88db0bca 0xde427788dd030e 0x2c47186ef009e) (w 0x238c1bc88dd1a66 0x303a014c04f0016 0x145461b86cf0a9e 0x40e14e85190646)) (q (w 0x9425684111aed 0x351c240879b060a 0x40c08685b311d6 0x12fc0f5802910fe) (w 0x179437784ef0372 0x236c46e88d711ce 0x238400588e306f2 0x5fc02781870246))) (q (q (w 0x114c25d84ac8053 0x5fe2d086fe809f 0xa4472812311c2 0x23741dd80298882) (w 0x163c380887e8247 0x1a5437a873509aa 0x145401085f50e26 0x3442c680bd11aa)) (q (w 0x38409188e10ada 0x2c471802911be 0xdd2005c89d11ba 0x15f450440298c8a) (w 0x3461ad800a817b 0x222a091c75b07f9 0x63e0f181878002 0x135a0b4c1690015)))))) (q (q (q (q (q (w 0x65e1bd8c510a26 0x11ea0ddc5630809 0x61c44641e58c6e 0x84e130888a83f7) (w 0x8f600b82c319b9 0x32da0bec74302f9 0x24741d58de706a6 0x257c1648727144a)) (q (w 0x7bc5ab42578b02 0x9fc12b8a0b0d02 0xfcc31f87431156 0x25040be895f129e) (w 0xd3459f804084af 0x2840e682570622 0x2a020c2510e86 0x43445641cd84de))) (q (q (w 0x826104800a84a3 0x95e28f89ad0b8d 0x64a137cdb101c1 0x7de0fb85a519f6) (w 0x211442686410001 0x1b4436e833484ef 0xafe31d80008517 0x1afa044c0890015)) (q (w 0x9ac00542c38cfa 0x335c26586c084d7 0x1cfc53a869504ce 0x1b6423142cf8c8e) (w 0x1732173c5b10c1e 0x35340c442fd8b6a 0x1b4417e8647059e 0x1cfc34a872f0db2)))) (q (q (q (w 0xa3c6cf8dee8313 0x1cbc3818cd715be 0x28a167c73f0d2a 0x25740c4830588fe) (w 0x626167864f05fa 0x2572066c53d0199 0x15d2167c1b115e2 0xe4a1adc5550962)) (q (w 0xd2c188833f0456 0xdd626a889286e3 0x4c442b858b031d 0x15cc1a0888d026e) (w 0x2dc11c418f8622 0x16d406981a7050a 0xc441a381fb06f3 0x4ec0fd43ab8b7a))) (q (q (w 0x63c1a585bd0756 0x6cc26a88590aa6 0x84c446418f8356 0x7ee0c7888f0276) (w 0x16a40fd85ad1bc9 0x63c44781ab0622 0x2ec226418f89aa 0xd1c2d481a70b5a)) (q (w 0x63c0d583110022 0x441888e088023 0x441a583408023 0x165405140118622) (w 0x16b41bc80bb92ba 0x44456886f068e 0x6c40d681ab0622 0x4ec05d4011831e))))) (q (q (q (q (w 0xd2c1b884428177 0xce45680330176 0x8a428382610531 0x5a05dc86710a6) (w 0x1cf411485e1022e 0x146c4a041fb8b52 0x4c40fd80ba8427 0x44019813b026e)) (q (w 0x6ac0c781ad0362 0x2ec09d82628177 0x63c0d880110066 0x2572019caab0023) (w 0x4ec00a81b1060a 0x2ee00880330c06 0x2ec4468465030d 0x4ec00880150c06))) (q (q (w 0x154c45640bb89aa 0x13920c3c0111556 0x419c888d0da2 0xe9442b888b041a) (w 0x11940d988590152 0x64c0d5888f020e 0x16d410941078726 0x1b44048800117ae)) (q (w 0x12ac19c836912a2 0x221c08880a5041a 0x2a423f8def074a 0x6c443789690846) (w 0x64c1c98107035a 0xcc33983af0546 0x540d58311030e 0x4405d80050016)))) (q (q (q (w 0x984435400589aa 0x2d8c4ad403390da 0x272c1e2835a8123 0x12546248737180e) (w 0x2ee0bc891a814b 0x13e205ec7430179 0x1e1c24041078dfa 0x61e28a8d470ad2)) (q (w 0x116a0d6c73d0629 0x14fc1ac41fb8816 0x84e32c800a841b 0xe4214cc1290ea5) (w 0x16840f74305803a 0xc560e88d0483df 0x245a05ac73d0169 0x3bc07043398262))) (q (q (w 0x78629e81e086b3 0x3821adc2a701c1 0x1b9c1ca43699502 0xfe188803e86e3) (w 0x5c200cc50d0031 0x1cf40ca4379869a 0xb8632f82e0832b 0x18620a5c14b01c1)) (q (w 0x14fc39143918cbe 0xb4e1c082d2872b 0xf3a1d2c63507a1 0x18fc02743ab837e) (w 0x9e07d8026809f 0xa2a024c5e50091 0x1b7436884db04a6 0xbce179800a84a7))))))) (q (q (q (q (q (w 0x2a17ac2f50015 0x80400542038406 0xba6174800a8403 0x2a17fc2ff0015) (w 0x193c00543af8caa 0xef6328800a8777 0x2a1a7c34f0015 0xc04005435586aa)) (q (w 0xbae175800a8603 0x2a12cc2590015 0x27400540998132 0x27e04f800a813b) (w 0x2a049c0930015 0x81c005408d811a 0xd4e1a9800a840f 0x2a1a5c34b0015))) (q (q (w 0x8c4005422b8456 0x816102800a8463 0x2a105c20b0015 0x9b4005422f845e) (w 0x8e611d82388017 0xd7210cc23b0431 0x104c070423b8476 0x124438e852a84db)) (q (w 0xd7642884850916 0x182a1e7c53b08ed 0x21521e8c4990412 0xbfc00543e394ea) (w 0x101e330884e87fb 0x104e29f809f08d5 0x104c42b83e90731 0xf941f3884b0426)))) (q (q (q (w 0x1a442682a70b1e 0xd742e584dd08d2 0x122c24883cf1bde 0xf9c4258213090a) (w 0x27440b439987ca 0x198c1cc409d8426 0x215c04e8867035e 0x84c1e78def0826)) (q (w 0xf9c1ae83e51096 0x2762458491090a 0x6be53685630359 0xe6604f821308d5) (w 0x5660ac815b0399 0x8ac20381d30ab1 0x26e40058887003e 0x211442583d1013e))) (q (q (w 0xd7431986350c72 0x21341f383eb07ca 0xb161628da282b7 0x18d404e800110a5) (w 0x56a10cc8450432 0x198442780d105fe 0x194c42980010c76 0x10fc1ae82190eca)) (q (w 0xafc4294219909a 0x214a15fc7650412 0x211431a80010532 0xfa44268219057e) (w 0xfac1f38cc110aa 0x1acc354872e8433 0x182c30484690da2 0x18d431d8845013e))))) (q (q (q (w 0x330442a83e50c66 0x86610c83eb07ce 0x864000820d10a5 0x3443d2420d909a) (w 0xafe106884a8433 0x212a1e7c3af07a1 0xfa6443820d04ca 0xf3c422835d109a)) (q (w 0x272203c3e507d6 0x2134203803914da 0x21142458491090a 0x101e1f283eb079e) (w 0x5bc0d7806901d1 0x27429e83f30c7e 0x7c01c810d03aa 0x2114203856d110e))) (q (q (w 0xfac1f28a03079e 0x1244242835d109a 0xf9c6bb401f8916 0x17b413b8853013b) (w 0xd7442683e9003e 0x431d83e281d3 0x3a4422876510a6 0x7e42683e7003e)) (w 0x214a074c645057d 0x3a4000816f8eca 0x9840b740e9909a 0x3a642680e9110e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(2,4362502177),(3,15101075528),(4,1026907036569444452),(5,8560118009300832550952),(6,16980123837),(7,16979255381),(8,126448199696417),(9,9445795941160532385968),(10,15504023604),(11,119860593524869),(12,8486502191234996043923),(13,119860593524871),(14,119860593524883),(15,689131016330182708),(16,4612140935321771057205),(19,46730921975813),(20,328789163828887559),(22,1153060609606656157),(24,8412152194057900466201),(25,123709420601360),(26,4644981313565899581563070233092136),(27,548888),(28,1013429777288773836),(29,13423386765),(30,1135026966690889852),(31,12953370676),(32,9335065928871204012097),(34,9445764413763446153268),(36,4353895527684558233607),(37,14362001472),(38,60818793164875976773037784278365700142),(39,3726625152293264719880),(41,876630),(43,2535541388632694783153534759567392),(44,490925348289355796),(45,569512871704852527901645709457),(47,126457260597391),(49,13356122247),(50,15504023687),(58,257522661627167865631523676169),(59,4612122914324849532953),(62,648564530729000969),(64,6789090952340602355733),(65,126459139653737),(66,936832844864520327),(68,84121834545192),(70,110510113611816),(72,1135032463845720133),(73,84121834528808),(75,77378373745326615291805748),(76,84122371432488),(78,8302003191211621400708),(79,110511187370024),(80,16980385999),(81,123152282419287),(82,1139528366086078516),(83,477416199010238508),(87,140750441676852),(88,4353900032386247565359),(90,123709823770784),(93,13422321705),(94,139103322087612),(95,589329282504815957286772400294),(96,120410953269398),(97,1581108),(98,1040437073750261812),(99,4353900032388126400519),(100,999893685813559441),(101,3837386676580475330592),(102,1013428127551463577),(103,9261130317296189997108),(104,106115288473640),(105,999917326320246929),(106,77379296208648135450919113),(108,9261337509272361509036),(110,1153049061915754605),(112,8322211925),(113,127008962699471),(114,4612122914324513988633),(115,139102583455768),(116,689131016330182697),(117,1044961022799355956),(118,328801260268757017),(119,563003285439946777),(128,10805051408),(129,160631389966891556142551477628871681417253),(131,1153060609204003004),(132,8191075030988949168180),(134,86321931657268),(135,468412297619251205),(136,86321663090740),(137,4949492321115697447272464794386473),(139,2097371),(141,8781695140107338227888),(142,14899749021),(143,139103255052384),(145,207996898847158495410928009220),(146,123709756727453),(150,106114818711702),(153,68725651234869),(154,122060220711059),(156,604171565252566992884712636468),(160,2150185501824687082370019671310342),(161,563000534983155748),(162,9335047910077265846336),(163,123708481314921),(165,50033618231368),(171,1153047961397592217),(172,70124191530241297738801192),(173,3732399168212535464947072732291112),(174,126458938441830),(175,436896997912944672),(177,55531041890309),(180,125906698272808),(184,1031425480005959732),(186,4021840607618468773892),(187,4021714505177957179396),(188,4899495977),(189,12953116724),(190,1139536614907363414),(191,15503990999),(192,999885439006580878),(193,4612176957519572533273),(194,932341890627543180),(195,11419163611825754759656693363947790914426700505094),(196,127008626974816),(197,67798659881706363680014104443079622673),(198,12953526324),(199,1035863651913048088),(201,95669055627316),(202,15101255852),(203,4612068862333228113973),(204,106115557081140),(207,1044961020786090036),(208,139102583046230),(210,123709756252305),(212,1035948325315731656),(214,1013430876934693072),(220,468430992873914404),(221,77380034105435980198969469),(224,16778797231),(227,123615875086331373792002073),(228,436889297707253777),(229,828690920886181896),(230,8560118009300698333224),(238,1153027619291340945),(240,1013428127417245849),(241,1035953268822188056),(242,486445391383535689),(243,14899748916),(244,5704802357),(247,123710025072726),(248,1843372),(250,15235219606),(251,7674566196924947431476),(252,1324114368627269641),(253,563003285842657312),(254,10773348923201055662084),(255,10773348927599370608644),(256,95118829191208),(257,95118829854760),(258,125905692565544),(259,90718635196456),(260,125905154768936),(261,125905155432488),(262,7416280248647569932385),(263,125905692565556),(265,15638011944),(266,60755311558116503454924933),(267,15436791927),(268,9445602257234933522472),(269,563003284903239712),(271,6789185535630768283700),(272,140752388030617),(274,1324083581899038726),(275,77380587552798578355740704),(276,1843407),(277,11745419304),(278,126457260245097),(279,11208286248),(280,15503515688),(281,127008962699465),(283,2150190460839210892906375840022544),(284,1035923583015108649),(285,864792843481686057),(286,8560320694376492990597),(287,70126220964803586600640577),(288,2028451433144092771628146067816452),(296,1008890439170523188),(297,1130504673217904692),(298,14905446628856040955950),(299,17614238565689860760680695702181396512),(300,101716705206312),(301,25389988159855548705161222),(302,14647097636781151133702),(303,125907840344228),(304,15100207189),(305,15101247644),(306,563005485268770889),(307,1040457422366949576),(308,15504023745),(309,8560118003803140194344),(310,2474713966862368378508934271008837),(311,53332153114692),(313,8264825944947502260245),(314,13429792686745225437225),(315,8412372896833289773097),(316,123709421002838),(317,125354795409511),(318,67708037221171845160698006),(319,16980091037),(320,382841706414252057),(321,1436706559140151340),(324,436884902143983641),(325,1130506872912248884),(326,56630687965263),(327,1044962121103188144),(328,12483674284),(330,562985691106353184),(331,46733271146501),(332,118211594469529),(335,328789163828871193),(337,120407261946006),(339,563003286044188704),(341,247613700187312731283102154756),(342,3910998008641286930471),(344,138554371768461),(351,5645361285776857112648),(352,255046176790539395337235800130),(353,9445804948358646071469),(354,563009331411722276),(355,139103590490164),(356,633896635039470614642577350709),(357,6789077416247046774820),(358,123616465476724470424158212),(359,77380476791190725576630297),(360,15089999660526313381934),(361,563009331411722260),(367,1639370194458026028),(368,4021840609816753848364),(371,1044962121573064897),(372,106114751782952),(373,11879702568),(374,16980295836),(375,73751042816591677388529716),(376,12483698833),(377,106114751766568),(378,11879686184),(379,140752589357209),(382,15503909057),(383,12953460776),(384,11879456808),(385,68916151280438042413146153),(386,119860929085644),(390,122105418783588687511167017),(391,9445777913566272553133),(392,1466420),(393,1153045214430691485),(394,6789108968389319204997),(397,8154023886062407295017),(398,9297843628468399939605),(399,999917328065257639),(407,869298093987987609),(408,846777896022474804),(409,9002857885867223318580),(410,9002857885867223187508),(411,35667149065323534828773383),(412,115459258220691),(413,12349259828),(414,1013431426018943109),(417,1013431976379170969),(420,564538440425052069116923682841),(421,12415565864),(422,12416393268),(423,12953526312),(425,12416393256),(426,106115287646248),(427,16980418717),(428,436896998315434009),(429,436900846740611104),(430,80273342496892),(431,105561505751093),(433,574473393843658247406673633301),(434,1035953273654026336),(435,127008694149296),(436,67076048461901),(437,17181819107),(438,81922609545268),(439,53332153114644),(440,1139537714687484104),(442,126450682724376),(444,125904349741108),(447,103915459944500),(451,77378373727307819205763225),(452,1044962119492403366),(454,106115557187636),(455,106115557081245),(456,32946918338680239438708780),(457,103915527053364),(458,64987179291706597158600849),(459,139102583783488),(460,7969898772232433508392),(461,70126146709422142042578964),(462,972878685320454280),(463,633901470742785173434148708505),(464,9445872513899338244253),(465,77380586962747860722294825),(466,1648374095245066310),(467,35667149065325185707139104),(468,328798508603834385),(469,8117351105088961257524),(470,391835709717291015),(471,15638241320),(472,127558852845743),(473,1135011021691519029),(475,21341143103),(476,722987208486467894123423760388),(477,15638257704),(478,128108608430120),(480,3837359656632313847816),(482,17181941967),(487,1031448572635545640),(488,8560320698773867495464),(490,828748653367795845),(491,73752924452052736723288116),(493,436871705521209361),(494,8264848494286016135264),(495,262473514794756239832910438404),(496,69521647351997886754103337),(497,8449500578758536495206),(498,108311694327940),(499,109411205955716),(501,124804368744580),(503,3837359663229853835334),(504,31435797993689342836023328),(506,1153045214363517085),(507,563003284902903825),(509,8486515704233505390745),(510,8560158546095525396520),(511,11953940561512800755716),(512,802216581217963559589350285382),(514,77380034105428831225487452),(517,68725852823612),(518,125357748953220),(519,436884902009765913),(524,562979093835259945),(525,68723436593188),(526,1013431976714281105),(527,137452846317718),(528,463922444504342535),(529,113810192122001),(530,563009333223759925),(531,981902929958609095),(534,8275532635339926829490472726577196),(535,15101288641),(537,1139538264443338916),(538,1695937),(539,554003234286264358),(540,1035941177416278150),(542,1035945575865442438),(546,16913186940),(548,1130504672546816052),(554,1139538264174731440),(555,17181630636),(556,8781713156154913759408),(558,3689691127350883926025),(559,1026944424730042468),(560,2072807),(561,137454457438401),(563,2515276312909971341079932716826660),(568,8412399899736201928725),(570,1044958823038181577),(572,20771378196846996932004104413680877612),(574,139103522553943),(576,15053020595190753755202),(577,1130533264211607716),(578,112709740839044),(581,113809252466820),(582,83019436843059),(583,4353900032388126728239),(584,120406322233476),(585,15089914069593136472110),(586,16980549684),(588,16443547700),(590,1153047412447191216),(591,3800484189480675614761),(594,123709420994624),(598,454910296508121096),(599,14499438108649850052614),(601,66800826302577616448790664),(602,13540410107939457957927),(604,2662693),(607,35667149065323535231688772),(609,468400752277233669),(610,16845684886),(612,139103523487844),(614,12953239604),(616,75566387121593706102448278),(618,1253428),(619,32989308690452),(620,118211392831638),(624,292763115857379348),(628,101553347930352102320373776),(629,110016861721360227189096492),(630,16980304079),(641,139100905914420),(644,1062977069368484016),(647,3800421132488487018521),(648,14610384306913283522592),(655,436895898267099168),(657,1099002567986626732),(659,3837215523848763613189),(660,1153060605512843316),(662,8117504253867792375965),(666,604180027954728311956192665652),(677,139103657705574),(678,139103657795686),(683,118208037281844),(687,3136275291041106698257),(688,9445872513899069415476),(715,11946606631),(716,139103590129716),(717,7969961794035753451544),(718,1031425480744665140),(722,97317316337716),(723,14429659188),(735,140754468577437),(736,2109620688057955812204622354128902),(738,11141300276),(742,15503966401),(744,105557411659800),(745,137453853163692),(746,123615875086324776118198292),(749,9445746397715736666272),(752,1153045214564819101),(755,56631627399206),(761,15503991003),(763,3006759),(765,122601385541654),(766,12348448791),(767,562985690569449504),(768,14899445884),(772,1062977070777794724),(774,238713322386694149),(775,1044962122311327951),(777,1035953271506542656),(782,77379554490089513994887321),(783,118210721669252),(784,1076488417469587590),(785,140753462059223),(790,1135033563357347945),(791,8522832658500157775897),(792,1035937875659399192),(798,4612122914325856264217),(801,3726571094802407170056),(804,1099004218328064201),(811,110016861820443816769265708),(813,1049465172316979241),(814,106115490054319),(816,70126146709437536547643445),(818,117660629925952),(821,563017030140862524),(822,55531042054164),(824,4353900032385777819695),(825,15503605895),(826,1639370194458083372),(827,3837377671030823395333),(843,70126146709430938135601177),(847,9445804946160092782790),(848,106115557081172),(849,15571148993),(854,134705678196902),(855,4353900023588208279559),(860,120407060586646),(873,127008023060633),(882,1040457417802956932),(886,454910296507981849),(893,562985691710398512),(903,563017579627978772),(904,51133398310982),(908,139104194666711),(910,2072791),(912,16980418748),(914,77379738957527501774176390),(915,1153060608667254972),(930,292756517445337105),(933,1751936540138848260),(934,1013428123457339524),(935,7674624745370176069774),(936,1787965337157812228),(938,1751958533056086060),(939,1823994134176776196),(940,3318039),(941,1842008532686258180),(943,14942245541958624911366),(945,122060220809414),(946,118207298977924),(947,106114013405334),(951,35667149065325183559393312),(952,9445746397714729664665),(953,4612140932571314167849),(954,436884902009708561),(955,10779756656385511643081031379726276966579412762656),(956,101166748106902),(957,15504023718),(958,1044962122244161712),(959,1135034664748851407),(961,563003285440143392),(962,77379738957527501774176263),(964,5922721126019523290836145675747332),(966,3318049),(967,3350817),(969,3219749),(970,3252517),(973,3350821),(974,9445602257236074430621),(975,14429986973),(977,3285287),(978,9445602261634255134873),(980,1769972931565568044),(981,1099005318041018564),(982,1783483730447679532),(984,1819512527466643500),(985,1842030525603495980),(989,84023517487858735846146057),(992,68726725025851),(993,999917328870744217),(994,14499618272979467206722),(997,123151745187864),(1002,3187007),(1007,302093036919161048847396257836),(1008,563005484866117705),(1010,3219781),(1011,3252549),(1012,10810242428942808555524),(1013,3318085),(1019,3318087),(1022,60480052568102),(1023,14610298737421724516418),(1024,56631627014151),(1026,17181917415),(1030,1040453574143320214),(1031,3318097),(1058,1026900988382969956),(1062,80273342496852),(1063,864771401797632064),(1064,1134987379439861884),(1065,963850593599782998),(1066,1035908187637710950),(1067,684627416702812184),(1070,112163609419941),(1091,1008886589873487968),(1122,68726255427661),(1125,3726625152843020312601),(1127,56630687875094),(1128,123708011421849),(1168,3837377668281373466665),(1170,1134992872366907445),(1172,125357748199465),(1174,2150098844208105591415719610859524),(1176,2150098844208105591415721020260358),(1178,436884902143926289),(1179,292763115857453076),(1182,9445804950009323200717),(1196,2150098845719447346883892655210500),(1214,2072801),(1217,123705259687960),(1218,56631157776457),(1219,56631359103055),(1224,382835107532316694),(1226,1071984270166614182),(1236,4353927054535982620742),(1238,32040039506532928642973762),(1248,101709120864280),(1254,999917878962102407),(1263,9445746396615218036889),(1265,1153060608197492924),(1266,262470492037476332793191841836),(1269,968384434159108228),(1273,1153027619828400281),(1275,12349259923),(1278,2150190453584585897409895756611588),(1281,101715093651496),(1286,1153046863831597156),(1291,725163659089313856),(1293,68725181653069),(1298,1153060608667254963),(1310,900803498021822473),(1312,17181941982),(1319,139102919516317),(1322,3837377660034230853670),(1324,126459138875433),(1325,4612122903329531928601),(1326,68725584339004),(1327,8412616123095850721344),(1329,1153052362061512877),(1331,16845750444),(1332,562985691106377760),(1333,1153027619828400285),(1334,55531511914569),(1338,15504023750),(1339,999901932352151702),(1343,53332421550148),(1344,68727664713805),(1351,563000535318700052),(1352,4612100396326712680473),(1357,12953534641),(1362,382835108740366361),(1365,1892577),(1367,71939609680743873169309783),(1369,1949915),(1370,122606351818844),(1373,3726571094801937383432),(1374,1153027619828269213),(1377,563000534983155732),(1379,3726571094801937383449),(1381,1040437078246555688),(1382,8412616123096320614464),(1388,9445746397715198877729),(1389,707149264137011284),(1391,1153052362061488304),(1392,3837251556495415623705),(1397,8302030241949530955840),(1398,137454054727873),(1400,17181917409),(1402,382828510462550021),(1404,15973769438),(1405,109413756452999),(1410,16912310364),(1414,65289410679057909577621637),(1419,1071983716719779985),(1422,1126003273486450845),(1426,126457259827241),(1432,1071978771534889110),(1437,17181917295),(1440,4353927054535982620710),(1443,8301827554674377588872),(1445,463926292795432998),(1449,140753461772454),(1451,17181687980),(1453,1130525566757953686),(1456,140752387948716),(1465,463926291520200745),(1473,454896551270432809),(1477,4612172464368527310884),(1478,752191854459879465),(1481,3173137230899041058820),(1483,3837386660635610390535),(1487,14905446628855839596585),(1488,981897982156210240),(1489,14429913266),(1490,127558852821167),(1491,16980386014),(1498,1026940575633997924),(1500,14899749036),(1503,16980304065),(1507,15973490865),(1511,67405289081771745413832844),(1512,62871559003799854209179781),(1515,16779108574),(1516,14831755284),(1518,127558852591782),(1519,68725986992148),(1521,328785314934104086),(1522,563003285440167968),(1525,37782916774043436552929324),(1528,3837377657284981891077),(1531,1153048511958818992),(1537,999917878961684551),(1539,2072798),(1542,106115489988765),(1546,743151115872550920),(1547,106115489988768),(1548,32038895664264827462058000),(1552,262470492148165809933201719312),(1557,25389877416323669033009156),(1561,68725651152941),(1563,37783285785506448125870117),(1564,591805464962424588981524570308),(1567,1135025313731870844),(1568,35667149065323536439697440),(1569,67077122334770),(1570,463918595274121235),(1574,1153039714992750656),(1576,68725651284027),(1580,70125630574459423940616337),(1581,77379554490089514397335704),(1587,108312969494662),(1589,14429864102),(1591,121502545199136),(1597,328785314934104084),(1598,17247993920),(1602,17181761758),(1607,127008761372873),(1616,17181917359),(1617,936844940499099788),(1634,67099995143061338853965862),(1635,563017030878896181),(1636,1076486768202145926),(1637,436900845800595473),(1639,122603466055750),(1640,1153060609606852828),(1642,138546787024920),(1643,15503728817),(1650,85765463941141),(1651,7969961822626411495577),(1654,68726725238869),(1657,8560194581487600410695),(1658,531476438914899987),(1672,50583239565337),(1673,37480722203628425615786021),(1681,436899747497435168),(1682,563003285842878496),(1683,563000535318634528),(1688,68725986992195),(1689,46733808017433),(1691,17181687983),(1696,9445746397716005183689),(1697,16980418780),(1699,68725584339012),(1702,1044962122311262409),(1704,140754267463902),(1705,1013431976379072665),(1706,563000534513369133),(1720,8191282202070238806160),(1721,1153049061848850608),(1722,2097359),(1728,1153045214162190481),(1734,1130525566757953671),(1735,16980386007),(1740,3837377684775725768740),(1746,7563957791726800871560),(1749,2072751),(1750,12550865062),(1751,8264830478786988376160),(1752,68725986992196),(1759,1013428127752831126),(1760,101166211055763),(1761,9445746397714998100125),(1762,8560320698773868535972),(1771,14161477782),(1777,53332622811168),(1783,1008926177124515936),(1786,9335047910074916995096),(1788,122060287959187),(1789,9445872504003733618864),(1790,454892702778335252),(1795,88515048620080),(1807,7969822190145161552008),(1810,382835107062530056),(1814,15101296785),(1820,7969961814928219381896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080943 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214c000863f057d 0xf8a0b7c84d0eca 0x213c06882ff02b6 0x18cc0b788450cc2) (w 0xd743b288530002 0x3a41f3801f109a 0x221c04e8038803f 0x1214248848b003e)) (q (w 0x1a541f38628803f 0x17e4699409d87d6 0xeec04e40e98306 0x56e35785c0813b) (w 0x1d445cf82750a21 0x20f449880f30eae 0xe040e383ad0c1a 0xb942b7818a82df))) (q (q (w 0x1d443ad87b70a22 0x50407c80f3095e 0xae40d8838103f6 0xd64443418b94b6) (w 0x214c00f885704c2 0x2e8a00fc84d0eca 0x15a0d7c3110696 0x71e2e584bd0816)) (q (w 0x1243b787510a21 0xafe0e385c684eb 0xf3c31d86e510a9 0x400f83eb07ca) (w 0x21521aec76510a6 0x211413b8635013a 0x1d94429800106ba 0x212213bc84d013b)))) (q (q (q (w 0x311420b83a5059a 0x1d42288677051a 0x72c0d580ae80eb 0x36020e5c18d0e7e) (w 0x2544435873d0a0e 0x2443842cd8a8e 0x7645a34009915e 0xf3e3fe897886bb)) (q (w 0x9aa1f1c34f07f9 0xcfa135c353013e 0x31043bb43e5869e 0x6c428b856b0aca) (w 0x34ca1f3c6ef0bca 0x22da1f4c95b07da 0xfae2af887903b2 0x13f4055867b096d))) (q (q (w 0x24642af887912e2 0x4fc18e85170ac6 0x2e403343fd916e 0x14e4428850b060a) (w 0x1712033cc3f026a 0x2e609d813f0476 0x4ec1a384d91ae1 0xc161178276826b)) (q (w 0x242203c4c517ad 0xd04076823b002a 0x104421586dd129a 0x101c118876309a2) (w 0x1b6c5eb40919132 0x13fc35e40918122 0xf409a82fb0d06 0x189c312843102c2))))) (q (q (q (q (w 0x299c29987630682 0x2f5c36d86dd0e06 0x24620382350122 0x1b74368811105dd) (w 0x4463af851681db 0xa4209ac35507a5 0x10920b0c2f505d6 0x8bc67342eb8ada)) (q (w 0xbee39b85be85df 0x1b0a1aac23107c9 0x19ec17f8749075e 0x15406b43e589f6) (w 0x4ac13b405581b6 0x9da095ce1f02da 0x7f2203c12b0112 0xc2420d83290056))) (q (q (w 0xae3c987a906fa 0x102e117813d0689 0x190414f8bf10245 0x3cc185832a8247) (w 0xa7e090827681e7 0x9da195c3511579 0x5ac04a808b13ee 0x1b4126408b825e)) (q (w 0x25603581b680db 0x87436e8b3b0ff9 0xbba0b5c767025a 0xf7445641b793d6) (w 0xd14115829085df 0xb2a1eec341062e 0x1672165c1ed05ba 0x4846e044138412)))) (q (q (q (w 0x1096044809304ee 0x19044a182310d59 0x44b483650c7e 0xc4419a89510932) (w 0xe4c4564335869a 0x94615a8251066a 0xcd611883bb0015 0x82c1178daf07b9)) (q (w 0xebc0e6800b040a 0xcd44b587fd12d2 0xadc16d886f0132 0xb6e1a982d50576) (w 0xbbc13b809302c9 0xd141a0822f0632 0xb6c53481ab024e 0x2acc6f742db86a6))) (q (q (w 0x17a434a825f1a9a 0x25a4177c96b1286 0x190431d864503d6 0xcd612682470c66) (w 0x28c31d864505dd 0x1d2c3c7809485df 0x8c32b8835107a 0xc9c19686cb0616)) (q (w 0x249c4b482ef03d6 0xe0419a8a69027e 0x147408f8971121e 0x2563208a548047) (w 0x25401186330145 0xb6c16b83c7057a 0x25c448782510702 0x8e138851d023e)))))) (q (q (q (q (q (w 0x34417f83871159 0x2544000863b0e7e 0x62401182b512d6 0x18ec05140238046) (w 0xc64096425192d6 0xb6e1be84d684e3 0x22b2128c18904a1 0x34439f82ff0f4a)) (q (w 0x484138425184a2 0x82c14f83dc84e3 0x250c04f81cd040a 0x8bc4b583650c72) (w 0x82e31983530462 0x18cc10584250015 0xf72105c3530146 0x5846d68259024e))) (q (q (w 0x82e1a9820b05ea 0x9660f683230fbd 0x8d41498a670e69 0x1c2c12c841b05c2) (w 0x29c1e3425992d6 0xb143e081ed048a 0x15c4290858f04b2 0x1dec53a85150822)) (q (w 0x25a44b583630d2a 0x431986410c76 0x8c4b6838112a2 0x94448786f10416) (w 0x96628e811f12e2 0x18ec4b4801512d5 0x28c105829f8c82 0xb8212cc2590147)))) (q (q (q (w 0x2b0c16d81f30946 0xe04196893705a6 0x8c10582590146 0x47c4b88251121e) (w 0xbf44b540238a3a 0x1e7c45640a3921e 0x5ec04b833e8417 0x8e204bc18d0622)) (q (w 0xbe46d6877900c2 0xf4c32e82ff1536 0x664115803e80c3 0x25c438e811e807f) (w 0x41c650850282f7 0x2282083c4950dfa 0x342768d43028a 0xd3c03041458e42))) (q (q (w 0x63621c827c80c3 0x7940dc84bf1a25 0xc466a42518bca 0x84c11783e284b3) (w 0x12345c1408d811a 0x1e7c45b416b82d6 0x8ac5a9427d888a 0x5541ee42ef8d3a)) (q (w 0x6c00e874c82ab 0xcd62be8577002e 0xfcc5da845f096d 0x115442e434d87da) (w 0x1b640b086050866 0x19e44f18cd106e6 0x1b0a0b0c3af0dce 0xdce1d7867d05ea))))) (q (q (q (q (w 0x18221c3c4f1073d 0x1a7a1cfc3af0412 0x15e401e84270d36 0xf62d08d410afe) (w 0x179431c841700e9 0x26a425a83a480eb 0x191c49e43d38bce 0x36653180d887c7)) (q (w 0x522212c6950efa 0x109e4ad8899063a 0x1a2410884090905 0x7400d801e8423) (w 0x1bb44574409802e 0x76c6e1442b9152 0x3341fd84088863 0x1c0c20440cd83c2))) (q (q (w 0x7862d082290e62 0x1a6c36082c30cb5 0x76c3ce42c389e2 0x6c00b827683b7) (w 0x1a0c35f4017803a 0x454467401b89f6 0xfee0318dbe803b 0x196c108801f027a)) (q (w 0x1b740ca86830a12 0x168457680190db6 0x10bc114801709f6 0x1afc33d865a827b) (w 0x66454d869d15be 0x66604b838d007e 0xfe17f803f0269 0x2260448093003d)))) (q (q (q (w 0x1cd42058621063d 0x24e2da83451746 0x4d61a282030609 0x101a090c1210675) (w 0xc161888a030a6a 0x6321c6ca030675 0x14dc37184d300c6 0x18e2da85330e6a)) (q (w 0x844a0803512bd 0x257201ac0010ada 0xd44a740238046 0x101e100821e831b) (w 0x1b6c6c68cc90a61 0x2892204c7310e66 0x301c1a0858f18de 0x4bc1ee86810e6e))) (q (q (w 0x3104081443386a6 0x17940f283f31b32 0x147c13f872112be 0x85c4b0894105da) (w 0x409f80370866 0x29fc12889788207 0x10c0e683ed075e 0x7c08580ad0406)) (q (w 0xd0420583190112 0xf7417a813f006e 0x25fc45b8353025e 0x15b415f40438a3e) (w 0x10c22240ad8702 0x2b44bf86ef129a 0x10e09f80370206 0x1352056c5290149))))))) (q (q (q (q (q (q (w 0x2641ce40438086 0x1c742a1886d06a6 0x2e8a081c1b30356 0x369418a8067063e) (w 0x21e42da805b0132 0x4bc1ee82f5116e 0x1e5441c405b86a6 0x36c416f806783fa)) (q (w 0x842b682970286 0xa4c02d838105d6 0x16e1a9812f07ba 0x135402d80350889) (w 0x10c0d581b30206 0x9fc11640358002 0xc12021c0830e42 0xe34090815302a2))) (q (q (w 0x16e1a984990826 0x18cc02186610c59 0xd601a808300b6 0x10e39b83af044d) (w 0x5a081cd75002d 0x229a090c4d90546 0x45c081415185f6 0x1c74176810385f6)) (q (w 0xd2c05641538e6e 0x2d6c03140ad8e6e 0x89e09d85b500c7 0x1524113818d0889) (w 0x6360a980350002 0x3d407d827502e9 0x1cd207dcd4719da 0x67c36c84570d4e)))) (q (q (q (w 0xebc2da83d1073e 0x9d61f68db0844f 0xddc0b487e112bd 0x15b425e81c704ae) (w 0x248c0d882a70c7a 0x22344a0844512c6 0x40a9818d035e 0xe841164153806a)) (q (w 0x1bf439b84ed002e 0x25020c6c1a90106 0x3840c689610c72 0x20c31986610c5a) (w 0x8ac1c9822c831b 0xd2c1888169067e 0x15240a9818d0106 0x24c0e64035806a))) (q (q (w 0xc643b280890406 0xf741a0840b0dba 0xf7417a8353025e 0x24e2d38353025e) (w 0xe9440085f70449 0x57c065847d1696 0x54e31c84170086 0x6cc0b6809910d5)) (q (w 0x233c08a81530356 0x54e4a7841706a6 0xfc416087111a45 0x10c0af847d0bca) (w 0x11e20b6c639082e 0x32c69282c10722 0x105c14a821b02be 0xf54095418d8c72))))) (q (q (q (q (w 0x21ac454809906a6 0x255c0c681ab0366 0x54c4ad84d5123e 0x25540498543129e) (w 0x22a2049c035127e 0x6a4276801705f6 0x45460183c082a7 0x332c0e4807b0b1e)) (q (w 0x1f141d3802a80f7 0x7ec15c82e50f6e 0xe0452d8a69052a 0x9da0e4c1b10dde) (w 0x5c11e84ff00aa 0x824113803b030a 0x6ba01dc301075e 0x256c10d807b0392))) (q (q (w 0x152448f895702a6 0x18e4049888b0362 0x54e01a893f12aa 0x261402b85bb0801) (w 0x12043ff82d10fce 0x32c10d8d250582 0x105c0b6815f12b6 0x222c0d88153129e)) (q (w 0x247c4aa86390126 0xd601a893f12ae 0x6a4060812f0a91 0x125c1f78ba10822) (w 0x297c4888a7f04a2 0x241438484ed028a 0x244c31c86650dde 0x15e01a89091216)))) (q (q (q (w 0x4bc0e6820507b9 0xc0404c813f1382 0x15b42e584e710c6 0x24e1328911075e) (w 0x19f410282750c11 0x1a745984099875e 0x29dc0d3829100be 0x26445085b50252)) (q (w 0x99448880930356 0x242448986390cca 0xd448580571232 0x155c080803a8127) (w 0x3bc03d88a110c6 0x152444181a9159a 0x15c48c856d0126 0x244c48486390cca))) (q (q (w 0x20201ac0351216 0xc1c18c83290112 0x25741a9812f0682 0x5ec1c086390002) (w 0xee4b584d5121e 0x1bb44b483af0d2d 0x257202bc90f02f6 0x250c31c8001035e)) (q (w 0xec447805712a2 0xd44a8896b1286 0xd4c0978dd6806b 0x7ba01dc5a10686) (w 0x1bf439c8ba70742 0x1ee4be844480af 0x38e2040c54d12fd 0x4ec090408986a6)))))) (q (q (q (q (q (w 0x22641f583e907fa 0x15e13085b900ae 0x24e18e866d12f1 0x5c204cc2830769) (w 0x31c71240c19406 0x7f43c8874b00de 0xca419686cd0616 0xec4c180fd0dda)) (q (w 0xa4c0f482970dde 0xcd2037c081032a 0x1bc01a40818142 0x18b4040816080df) (w 0x20e01a873d0106 0x20c0378a411299 0x1be01a873d0b42 0x10407386ed0991))) (q (q (w 0x1bc4a0844502fa 0x1c9a037c03504c2 0x1cf42768681066a 0x249402b80928107) (w 0xd40ca803b0106 0x5a02bc06f06ee 0x15c4a640838afe 0x2d5a02bc0351b1e)) (q (w 0xb2405e868103de 0x1bc1bb8057088a 0x15e01a82610e7a 0xe1c3718afb0871) (w 0x14f41a983431aa6 0x14641918c3680df 0x1c5c66388910372 0x2cc37a8373069a)))) (q (q (q (w 0x121c27d86830afe 0x21ec11481e10e62 0x6542d083810e7a 0x19c32b40938dde) (w 0x2a44196870f00cf 0xe0414b80fd0dda 0x28404988928143 0x1cf40ca829300de)) (q (w 0xd42d080570e12 0x24c0a381948127 0x3a40ba4093806a 0x3f4699829705a6) (w 0x65403782931112 0xd439e85a10126 0x1be02b83810e12 0x24e39e835305ed))) (q (q (w 0x3f4050805905a5 0x1bc4a08093111a 0xd413080570702 0x16608b801680af) (w 0x6ba037c73d0452 0x1a6c20240a180ae 0x1a6c0dd80b4817b 0x1784092801709e2)) (q (w 0x2d62d0873d0386 0x112465040c7914e 0x98c0f5810d043e 0x3044af83f30372) (w 0x98431c873d1406 0x15e427880388197 0x70c2f083130bbe 0x98c073c5a90e7a))))) (q (q (q (q (w 0x5744a080cb0a8e 0xd413080570142 0x1c9411784c480af 0x168439e813b15e2) (w 0x101c0c940a1806a 0x339407540cb9406 0x39c5b083a90db2 0xb342d48af11a6e)) (q (w 0x151c03a8953075e 0x2844a780931116 0x15c49f891f12aa 0x15e01a873d0b72) (w 0x2d203ac71d0949 0x24e450845705ea 0x2462050c0b51141 0x15c25280750126))) (q (q (w 0x27ca01ac0350e7a 0xd439f82ff01a2 0xf7409a81cc80af 0x24e2da840880eb) (w 0x21ec03082ef071d 0x34639f83bf1382 0x1cfc02b85490125 0xf942154057806a)) (q (w 0x1d0406881e103b6 0x16845dc828505fe 0x24e01a8057019a 0x1a073c1e70069) (w 0x15c2d080e70126 0x1e7c4544057806a 0xbfc10c822c8127 0x250a073c0010e7e)))) (q (q (q (w 0x3f41b7896b0c72 0x12c00080e70c62 0x39e02b8035077e 0x1cfc1a78a6b1151) (w 0x39e01a80e705fe 0xba400ec01d0ef1 0xd3c0e783d905e6 0x98449f84170e82)) (q (w 0xd4073815d04f2 0x1cfc01f405780ae 0x5a01ac03500ae 0x1cdc2768a4f005a) (w 0x6dc106402d8dfa 0xd4c04581050216 0xc645d1403f8a7e 0x84c17a8159026a))) (q (q (w 0x4bc044808b07ba 0xd429f809f06a6 0x22617a830e80af 0x1c9c2d5868116ad) (w 0x1cdc2768df5002e 0x22e44c82fb04fe 0x22c01086611121 0x4063f483b881cf)) (q (w 0x15ac016897f07ce 0x2e4c18585170a32 0x53c2708027008e 0x3f403b82811322) (w 0x14c21f80e70362 0x39e10981e90a3a 0x39c43d80770c01 0x31f462640e78b6a)))))))) (q (q (q (q (q (q (q (w 0x39c44180fd17be 0x42e14e817481cf 0xa5c699832d01d2 0x9cc0bd838105a6) (w 0x10fc073890f111e 0x402073c057006a 0x145c28c856b005e 0x1984045887a805f)) (q (w 0x2a92045c63303c6 0x11c01382ab005e 0x25fc31a814f0292 0x3f403b85b5180e) (w 0x2462013c08b0362 0x184c44180ef028a 0x42c28c4027804e 0xe041698297065a))) (q (q (w 0x18d42da8c0712e2 0x9c4b5890f04e6 0x15c01a843f01ce 0x7f2017c03b004f) (w 0xa742fc83ff0972 0xa5c19685190ae2 0x3f41c08a9105a6 0x166c19e887a8077)) (q (w 0x14ec4e68df908ea 0xf601e88b680af 0x84c21f80570076 0x168439e8d410102) (w 0x3504040803c80af 0x15a01ec5a10e7a 0x15e01a8027005e 0x3f439e8bd91a81)))) (q (q (q (w 0xd402b802f1106 0x22a2013c0270b42 0xb6c053402f807e 0x106c61b8066807f) (w 0x1be418487c118a2 0xae401f80f9014e 0x256c52d8a69052a 0x6c437788a9005a)) (q (w 0x242c017888b12ae 0xb6c17082d2805f 0x1be4033841a807f 0xfdc01f80f9014e) (w 0xae401587b705ca 0x6c414a840f0792 0xbc4a8402b8702 0xbe0138955006a))) (q (q (w 0x1cf4454857f03c1 0xbc29d8501035a 0x272013c035004e 0xd1410a8105045e) (w 0x27c1a9812702ca 0x4455802f837a 0x1fdc424804c80af 0x1dbc62082550926)) (q (w 0x15c01a404d8bca 0x1343b7814080af 0x1114023804312be 0x3f403b8991029e) (w 0x258c02b888d0362 0x10fc000895d12c2 0x10e10b81e9006a 0x22ac33083570889))))) (q (q (q (q (w 0x15b40e3405792be 0xf7a033c0e106b6 0xbac1af89870942 0x22e070814b04de) (w 0x384222872112bd 0x15a073c3770702 0xa5c109843f0116 0xec447405781ce)) (q (w 0x22e08f802312e2 0x25ca02bc63500ad 0x152c4bf80210cc2 0x84c021808b00ae) (w 0x10e0138035087e 0x27c1a98b0d0255 0x15e2a0826303aa 0x15c446803b00f5))) (q (q (w 0x10c01a8261087e 0xbc450403b804e 0xbc0778882805f 0x12941cb890f088a) (w 0xbe01380350076 0x71435c8423002d 0xd141178ada8077 0xd4c09381bd02ca)) (q (w 0xbc01a88a9013e 0x22a439b81028087 0xac024818a80af 0x256c0d88a69052a) (w 0x2544021888b00ae 0x253c4aa891f12ae 0x9c10b802f1216 0xca433880a6804f)))) (q (q (q (w 0x2245ab402b85b6 0x16a4109873d00de 0x6bc013c027006a 0x145c07d89ac805f) (w 0xa9c25e8a1b1a4e 0x52408a833a8087 0x36ac06540498696 0x7da02bc0011156)) (q (w 0x6cc43688ab0a0a 0x33cc1e940898356 0x31442e58d2707da 0x15c222856d1b62) (w 0x257c2f280891882 0x2584013809f0182 0x85c332895d12c6 0xd4000802f0426))) (q (q (w 0x4056844480af 0x15b4021863c8113 0x15c44681b10112 0x25844b1892312ba) (w 0x10fc01782170cca 0x10e0008027006a 0x181c1f686e10271 0x5a02bc4990c12)) (q (w 0x14ec2bf857901aa 0x2262d0873d1a82 0x5a419f822b0725 0x1582056c34b0622) (w 0x1a6c53140c18dfa 0x17841fa8193002e 0x140410985a91a6e 0x10c01782630e7a)))))) (q (q (q (q (q (w 0x732021c027006a 0xf340a782d500d2 0x5a4209837701e2 0x257a065c34b0412) (w 0x3c2a585990c6a 0x80458e85d2801f 0x145c078828b0662 0xa9c2c781c706ee)) (q (w 0x2b41b2856d1a62 0x1114188834b000a 0xbc0218027001e 0xddc01b8066801f) (w 0x5a4065888f111a 0x22c202dc00500b6 0x9c007805b04f6 0x3e01780430c66))) (q (q (w 0x3c30980ad1141 0x98a007c043004e 0x97c0f78d370326 0x140439e820906e6) (w 0x9840ae863512be 0xd4021802f001e 0x9c26a400f804e 0x17843bf80388087)) (q (w 0x16a439e83f50182 0x1410980ca8073 0x11b435b872e80b7 0x81c208868f039a) (w 0x186c5a0825300d2 0x874115814d04ee 0xcfc08a81370262 0xd2c18885450682)))) (q (q (q (w 0x18d402480f10bca 0x16c109800512a6 0x2bc2033c6ef1116 0x140439e8039019e) (w 0x16c02480f100ce 0x10c445834b000a 0x242c4aa802f0426 0x3e01a8027001e)) (q (w 0x9e2013c5ab002d 0x17f40a4402f84c2 0x4bc03a40398652 0x3441a7809f04e2) (w 0xe62021c2ff0426 0x73463382a902aa 0x234109809f04e2 0xd3c17f873f07b2))) (q (q (w 0x13741b98bb88093 0x1cfc1ad8be50b1e 0x402481e3111e 0x10c025843d088a) (w 0x2341098d73077e 0x6ac030800d006a 0xd3c17f873f07b2 0x3f401c400d801e)) (q (w 0xf641bb81ab001a 0x1cfc17f834f00c2 0xd421f8007001e 0xbbc350400d801e) (w 0x1cfc006834f00c2 0x16bc00b400d801e 0x3c00680c2806b 0x24441328918801b))))) (q (q (q (q (w 0x8c447400f9212 0x2c15083888047 0xef404f835304d6 0xdc46a1400b8462) (w 0x34118877a8073 0x2be429783468087 0x8c45ee862b132a 0x12600683bb0d2a)) (q (w 0x111202dcacb0ef5 0x19e006806188c2 0xcfa03ac3bb0cc1 0xeec118899506a6) (w 0x18fc000408d8d2a 0x234446888908e2 0x1dc2b68a8f00ea 0x25a204fc067001a))) (q (q (w 0x257400080430c7e 0x10e024809f1286 0x2a3c005802108e1 0x19c045856d00ea) (w 0x1240068043087e 0x18fc02d89108087 0xd64441405b9212 0x243c02d890d0016)) (q (w 0x3402480430cca 0x183c27d80168017 0x16846a886d9084a 0x18aa021c5f30e7a) (w 0xeec34a823106d6 0x34005805b8e7a 0x188c17380168017 0x118a033c6950e7e)))) (q (q (q (w 0x1c4c2e186f50b1e 0x19bc03384450ada 0x1aec56f846109ba 0x1a541dd8189051e) (w 0x2c00682ff0e7e 0xd5436e8aec80cf 0x340058067005e 0xd2c118833e8017)) (q (w 0x2c017c00d0622 0x41c31180168017 0x17ea033c4ed0e6e 0xa540c58af90232) (w 0x10440d8895b14d2 0x18ac445846112a6 0x234485877b17ba 0x247c4ab86a30462))) (q (q (w 0x341dd869512a2 0x16c0058049129e 0xf22005c02f001a 0x145a006c3cb061a) (w 0x974496402f81ee 0xdf437c866a8093 0xd1437184d080b7 0x1d65d1813b0dba)) (q (w 0xf5a045c62f1105 0x61a046c49906fe 0x534256804f00a2 0x14603f83f31196) (w 0x149204fc54900c5 0x141e540ad822a 0x37f42b583fe8183 0x3dc017830b0a32))))))) (q (q (q (q (q (q (w 0x43c28c40038006 0x68422240cb81fe 0x2c94230894c819f 0x25e2068c00b0c8a) (w 0x2c3208a5908c2 0xb1c119897e81ab 0x17411c40e9819e 0x1b8c39a8c6b0d3a)) (q (w 0x1f0c02f40f98db6 0x24402fc0f90532 0x226409781bd034e 0x24638e85b5116e) (w 0x49c0de841f00b1 0x22ac37e873705f6 0x1660488445111a 0x3712048c71d12fd))) (q (q (w 0x25e41a081f50ca6 0x39c1f6871d129a 0x3cc04a851903d6 0x4540238b93057a) (w 0x7a411d80a718f6 0x138457a8991029e 0xa0407e81b1081e 0x14c0bd8059027e)) (q (w 0x11e00583bf01c2 0x2c1df80e100b1 0x1e543e6838a81e7 0x874124829b03fe) (w 0x1c84222831118d6 0x17b457a837706c2 0x38401881b1081e 0x1c744b840f98016)))) (q (q (q (w 0x3a406840fb92ba 0x3ec01880f90c76 0x384005804701e6 0x31345df827c808f) (w 0x3ce02580e998fa 0x25a2023c0e1008e 0x1d2a07cc9430466 0x29c41a82bd0052)) (q (w 0xbac0f682df02ea 0x14540a18021032e 0x3fc07b8077006e 0x14c1c0856d1586) (w 0x5d417540298002 0x19ac28a86cb1aaa 0x3fc01486450c82 0xe04005856d1586))) (q (q (w 0x8443b24029808e 0x19432383b114ce 0x16d402f403797ae 0x25a410e8a5480bf) (w 0x1965eb8037098a 0x8ec13982cb0055 0x1944b5805f0dde 0x69c0d1812102e6)) (q (w 0xe041df83cd0356 0x11c00588ad12da 0xae014813b0b6a 0x19144b5880d1285) (w 0x16d409d802b0c76 0x25a2015c0290016 0x18cc32085190736 0x2574011800101fa))))) (q (q (q (q (w 0x2c02380290056 0x224c1bc8a588053 0x1b4c448402b8c76 0x147401580151252) (w 0x1e22032c00b0c82 0x29c21682bd0f36 0x17b41c18783097a 0x6c457a8be5054e)) (q (w 0x34c40298349081e 0x5da03bc56d18a2 0x29fc6768025088e 0xaf44d68249049a) (w 0x1e0c2e380a7097a 0x314400285cb1a4e 0x14c2b6800b1a62 0x3ee02380290a3a))) (q (q (w 0x64c02e81810119 0x4ec63582b50472 0xdec45880a70b6a 0xf3431783490706) (w 0x18ec188800500ca 0x2c28e805301f6 0x5a02ec0470052 0x135444640fb8c92)) (q (w 0x1de005800100ee 0xdd400a84d51121 0x9bc1f6819e8203 0x22c405382b50326) (w 0x18cc52c896112f6 0x902081c00b0c76 0xeb4137836f0f06 0x404081862f15ea)))) (q (q (q (w 0x1dc31d86450c82 0x141e6838306f6 0xa4005804700ba 0x6fc054805480bb) (w 0x21bc11c850505e2 0x9344a18079101a 0xa1c10e85b515c2 0x4ec63582b50326)) (q (w 0x44ae87cb014e 0xe0c1bd88ad053e 0x25b41888005079a 0x11c005802900ba) (w 0x7b424780988053 0x15638b81430d92 0x27f4124832517bd 0x32c02d8055070a))) (q (q (w 0x1562b6802f0dde 0x22c439f81d30655 0x242202ec9131126 0x1de35189110466) (w 0x1cfc0f38ab5015d 0x30c03b89128203 0x18cc31d86450c82 0x68c0b980368207)) (q (w 0x16d445081bd0242 0xbf444189110276 0x93c15e81f8806f 0x172082c1f314aa) (w 0x15408280ef006e 0x1e8c28e805303d2 0x2c01483b70fb6 0x1e7c4584037808e)))))) (q (q (q (q (q (w 0x191432080771226 0xdc02ac6330c76 0x7fa01bc0290016 0x934662829b00e6) (w 0x244c2f6821d0492 0x16d431780310b8a 0x2c08085d10276 0xdc08180738a3a)) (q (w 0x2c1db87d70f26 0xde023856d0052 0x1de06180c51225 0x1ac19282ad048d) (w 0x1b2c0da871b0832 0xffc1b487830942 0x9bc58280ff04ba 0x1c240f4835906de))) (q (q (w 0x432086450ada 0x1f643f2878d00ee 0x19041db87d70fba 0xdc02580010c76) (w 0xde01480470016 0x18ec000820b12b9 0xdc487818912d6 0x9a014c00b0052)) (q (w 0x1cdc60384ed020e 0xde25082e0804f 0x11e2b684eb1b61 0x1c5c38a857105c1) (w 0x30fc2cb8ae080ef 0x1b443248211129a 0xcfa062c6dd0db2 0x3141e7821d0172)))) (q (q (q (w 0xd0c00b897f1132 0x1b74381868f0d2a 0x1cc45ab87330db6 0x2c39e8d8f0b42) (w 0x1ec1df80290452 0x2b6438b40b98052 0x38b451e40c5879a 0x1c4c2b18d410c3a)) (q (w 0x7fc3cd883d0cea 0x9340f580250666 0xdec05382bd0492 0x2c06283770702) (w 0x1b4405c826100a6 0x13ec24b86f50dba 0x16843988703002e 0x9601482290e7a))) (q (q (w 0xaf43fe85e11161 0x14c062837b014e 0x5c01284fb04c2 0x1bd4381868f0d2a) (w 0x1cf42d087310e66 0x9605c80290452 0x16a403785e11155 0x94014873d04c2)) (q (w 0xd9c32680d8804b 0x140439e8695100a 0x31621f813c8173 0x246400381e705f2) (w 0x21ea06cc5a10016 0xeda077c8830862 0x1c5433a88350faa 0x1cf40774103892e))))) (q (q (q (q (w 0x2444324890881df 0xd0c077807f000e 0xd8404c82bd049a 0x1b6436880530206) (w 0x1c0c00b86f50db6 0x1a5406c82290e62 0x1cf42d08b570e66 0x94130804b1b1e)) (q (w 0x1032077c00b0052 0xc0c45084b701da 0x196c36182f9054a 0x158c2eb8d410a7a) (w 0x244a081c68309f6 0xaf404a87fd012e 0x1c5c1bb83610132 0x2c07785ed0206))) (q (q (w 0x5c37a868f00a6 0x36411487310e06 0x16845ab87330d2a 0x9840258d8f0e7a) (w 0x3ea012c029004a 0x2c9436886d90e06 0x1684021873114b2 0x18cc114873d0016)) (q (w 0x57405c8940812b 0x2c31d8645012a 0x9414981f0812b 0x960148261012a) (w 0x5ec1df828900b1 0xe0400240298016 0xa61e583c70052 0x145a04bc001004a)))) (q (q (q (w 0x27f41248cc5064a 0x15b401780cb00b6 0x87403681108133 0x4ec03985c50f32) (w 0x14c00580990ba2 0x1b62b689050002 0x191c3bd866f0225 0x1c24005800f0e26)) (q (w 0x1b4437a8c8f0ada 0x244c34a8bd715f2 0x25c074890f00da 0xddc60688b0801f) (w 0x2c0f487170132 0x15b42e6800100a6 0x40439f87310dea 0x82c5dc856d05f2))) (q (q (w 0x16d404b80e9001e 0x1b60478da4801f 0x962039c20b121d 0xa4025406780ce) (w 0x3e0008025001e 0x50a014c00101e5 0x7b4014856d070a 0x1cc02540998016)) (q (w 0xa6c66240b98002 0x244c2e2821d0492 0x404045813b0b6a 0x2642b6800b0b4e) (w 0x402580b90052 0x370a007c00f012e 0x301c0f088b71c0e 0x3c01285a10e7a))))))))) (q (q (q (q (q (q (q (w 0xf2a045c0250182 0x1bf4020888d059e 0x4012808b088a 0x5a020c00f0e7a) (w 0x1cf411487310e06 0x1bec060408b8b42 0x362020c0250082 0x301c0ca87330d2a)) (q (w 0x228204bc5a10e7a 0x168439e808b0bc2 0xbe406280068133 0x1a540ca800b0132) (w 0x2662d0873d0e66 0x14b404e861f07f5 0x22457580ed0032 0x1ccc34a81950452))) (q (q (w 0x1b7436d808b09f6 0x228439e85a10e62 0x104000804b0132 0x168404c81e7001e) (w 0x3c00080410096 0xac3308058801f 0x9452c896b0512 0x18ec28e83bf0c66)) (q (w 0x35200cc00b001e 0x11c2015c0d10466 0x198454789290da6 0x1062b686410c66) (w 0x3e4020862f00c9 0x190428e80190056 0x66005800f0c8a 0xe611980391299)))) (q (q (q (w 0x190401280e7078d 0x64060800b001e 0x1540054019804a 0x30c1ac805c804b) (w 0x2c31d896b1226 0x9b2020c0250096 0x163c2c98bd70dea 0x9bc53a84110a42)) (q (w 0x1a8c48789110ada 0x19140a580e10c66 0x12c378800b0c82 0x64012c041004a) (w 0x98404a4019801e 0x36c2007c00f0032 0x6602d82eb006e 0x14c053828100b1))) (q (q (w 0xde16e82d7077e 0x402c80fd18f5 0x16202ac00b077e 0x316202dc3bf0362) (w 0x53a032c12f072a 0x226418e84270f76 0xc329850500ca 0x1543ac87eb129a)) (q (w 0x22dc43c805b001a 0x14c0bd80370e3a 0x2c00782e30002 0x74402f81a6801b) (w 0x113a01bc5b5025e 0x128c1c88243082a 0x1f0462881970836 0xe0452e81e905ba))))) (q (q (q (q (w 0x124364833680bf 0xb5c02f87ad00ee 0xe0414b81e905ba 0xfe2b8803e8093) (w 0x19444782731522 0x1244a186530a0a 0x25ac43788ad0dde 0xb5c17185ed0032)) (q (w 0x4029800d05ba 0x18a006c00b001e 0x15242da8019822a 0x17e005843f17c6) (w 0x1d3c5e880b70139 0x14142ab81bf01a6 0x25342da88b700c7 0x135466a801100be))) (q (q (w 0xb8c16a802710f2 0x9e005800d001e 0x172c27484df0859 0x20d402383c30f06) (w 0x1ec43aa87b3101e 0x17e698856d18a2 0x4ec2da8063013d 0xde403bc8ad00cb)) (q (w 0x17c437800105aa 0xb8c2f682d705ba 0x34013800f0016 0x92a006c00100a6) (w 0x97402e89fd00d6 0x11c07e80ff064a 0x1d5460c883517be 0x30cc01781e90f5a)))) (q (q (q (w 0x15b40058133001e 0x1c5c21b805c804f 0x92a023c56d01ca 0x2a0428a832508ba) (w 0x1bbc21b80b117be 0xaec15b856d005e 0x244c0eb8c16805f 0xddc01788731162)) (q (w 0xadc15d82d9008e 0x14c00782d5004e 0x3052013c00b0002 0x19bc431805700f2) (w 0x2c4508beb00ca 0x220c0078c3305aa 0xb64431402f89aa 0xddc450802f00ca))) (q (q (w 0x27c10e8653198a 0x244c2da813b068e 0x2c26a83110202 0x15b42f6802705aa) (w 0x1cc007800d01d2 0xb4457400d801a 0xfe4233402d92f2 0x2e0c49086cd0612)) (q (w 0x2e5c048402f83e6 0x154001875700b2 0x58c0f483bf00b6 0x124c3f6825503e6) (w 0x3c00582d7005e 0xe016800100a6 0xc018871d19a9 0x34000800b02f6)))))) (q (q (q (q (q (w 0x203c00284e88007 0x844628265173e 0x14c2b6805f18a2 0xb7416b82e30002) (w 0x11e289832c805b 0xe041f081f30ee6 0x169c03b405792d2 0x2c171886f05aa)) (q (w 0xc0168057001e 0xe006800f0016 0x1c341908c4300b9 0x2e2c0a185171a22) (w 0x15b4005802703e6 0x15b408085d0804f 0x2c01380578062 0xc07480730002))) (q (q (w 0xf0c0264003801a 0x29416b802f093e 0x22ac13f87210992 0x4025800f088a) (w 0x994274400d8016 0x2e7c1a4818f101e 0x31442f68021118a 0xb74006856d00be)) (q (w 0x257410b82e305ae 0x14c001804b12c2 0xe007800b0002 0x25fa006c7371bf5) (w 0x21cc282800d00be 0x25ec17182d705ba 0x2964592804112d6 0xc319863b0c82)))) (q (q (q (w 0xe00782d50016 0x30cc17182d700bd 0x16c02a400d8ada 0x40018039002a) (w 0x8600180610016 0x54427f83a310e1 0x5c33f8bf70d7e 0x2c39b84ed0c46)) (q (w 0x9e34a800f05aa 0x253464785b515f1 0xbc1e1869500aa 0xc171802712f2) (w 0x3c00582d70042 0xc34a800b00ce 0x184406780210002 0xa40bd80010006))) (q (q (w 0x1c0c3d580168043 0x137408d40278da2 0x163c2d585c3002e 0x5c33e84588053) (w 0x2f5c3818a67004e 0x191c07180290762 0xb5400186950ada 0x84016804b001e)) (q (w 0x9e000800b001e 0xa6488879f115d 0xbe48486d31105 0x229c44481d3065d) (w 0xbc39f86bb0c9a 0xddc5c58d110cde 0xa4132877303e6 0x15b4001869505aa))))) (q (q (q (q (w 0x3c010802d0096 0x15c01380010016 0x3c005802d004e 0x2562013c0210002) (w 0x113c12180710836 0x2b0a014c0f706c6 0xe0414b8029007e 0x29d400a80f90822)) (q (w 0x25b449385ed0c8e 0x184405182dd05ae 0x1dcc02389208053 0x18a016c38103e6) (w 0x223c02889430b6a 0x249c16a88ad0b4e 0x2314171886f12da 0xa44b4802d000a))) (q (q (w 0x28c0058021001e 0x9c4ae80030c22 0xac03040018002 0xa010c0010006) (w 0x840008633047e 0x9c4ba800c804f 0x2c00780010c82 0x3600080250042)) (q (w 0xa7c07081830589 0x3e4487895d0046 0x1904122800d0312 0x2c00180010c8a) (w 0x107445b4001801e 0xe2d08d4310f2 0x20445b85790105 0x1cf416a82c30006)))) (q (q (q (w 0x654007800b05c6 0x2834000803d0002 0xe00085a10e7a 0x10c38c864712f1) (w 0xe00080030d2a 0xc4af817d0889 0x372001c00104c2 0x17b421f81e50cb6)) (q (w 0x253404488b6801b 0x25fc43c8507001a 0xb8c39e82d5180e 0x1684001800f0016) (w 0x1cf42d08c850002 0xe000807b0002 0x413080970095 0xb5406340038006))) (q (q (w 0x860008003001e 0x22c2011c6ef0091 0xb540108023016a 0xc0058001001e) (w 0x9633e80128047 0x6540118089115e 0x14c39e800f05aa 0x5a011c00104c2)) (q (w 0x2162013c563017a 0xacc07880a918f6 0x1e12014c37f011a 0x3d40a68b930276) (w 0x21ec57a8c7b00fe 0x442d382610052 0x2ec2d080450622 0x8c0ca867d0026))))))) (q (q (q (q (q (q (w 0x3c16a873d05c6 0x4c010800b0002 0x40ca873d0cfa 0x22ba009c00f05aa) (w 0xc16a8013016a 0x21ea009c001001e 0x1442b18859083a 0xb8c2dc817914da)) (q (w 0x400188c5001e 0x360442d40238016 0x8404485010a76 0xb42d380110046) (w 0x2c17180030e7a 0x98402985a1001e 0x2009c0130002 0x652009c0131556))) (q (q (w 0x10c4a38973004a 0x18cc31d86450c82 0x3c16a800b0026 0xde2009c0010e7a) (w 0xb54006895f0092 0x7ba006c21712c6 0x277c3b8809b0966 0xb540ef800d1282)) (q (w 0x141c001873d04c2 0x3c00582e30066 0x36000801302ba 0xb5462d8dc3004d) (w 0x76428380030e7a 0xb8c0098033034a 0x16a4000800f0016 0x4009800d04c6)))) (q (q (q (w 0x2794034804e801b 0x1f041ae88c507e6 0xac44af826319da 0x1afc4a086470cde) (w 0x3434a83670efa 0xc384873d05aa 0x248c4b182dd05ae 0x4c019850704c2)) (q (w 0x4007800b05c6 0x18ec3be815c801b 0xcc283800d0c66 0xb5400582e30026) (w 0x282006c001001e 0xc00782d503ce 0x98402580990b42 0x21aa000c001001a))) (q (q (w 0x169c1c08775006e 0x400588a912b6 0xe603800112a2 0x10fc5f185490031) (w 0x254444581b10016 0x2f444f5400d8002 0xd140df8319063e 0x21ac282813b1746)) (q (w 0x8ec534877505aa 0x301c4ad83bf0702 0x444581b10016 0x37c1118b92801f) (w 0x1e41ed824d0986 0x97a009c2e30e8a 0x34c0df8121041e 0x247c009886b0276))))) (q (q (q (q (w 0x147401880011152 0x222c454800f0016 0xc006893f0002 0x16d4000895512a2) (w 0x36c047801e8007 0x13fc17880b702e6 0x69c06481a30166 0x6fc093803b14ee)) (q (w 0x17fc16b816e801b 0x3e44581b1081e 0xe043ba886b001a 0x256c4a7891f12ae) (w 0xc4a88c071152 0x31ea009c0010016 0x662878c4504b6 0x178c4a9865301d5))) (q (q (w 0xad4247876f0326 0x2f4404382768043 0x1414084802383ee 0xf3443582d5037e) (w 0x84053837b0eea 0x222c1d68019127e 0x4c00885ff09aa 0x2554377891f12ae)) (q (w 0x301c454895b129e 0x4005800312a2 0x24fc28280228043 0xeb40df80190212) (w 0xf2c16a84d51116 0x24d443580130022 0x254448f88a90042 0x2c001894f12aa)))) (q (q (q (w 0x49c01d40138002 0x22a417d80348043 0x44ad8737078a 0x17240fd82368047) (w 0x1b2012c381031a 0xc6418b801f05e2 0x2b40428239068e 0x328c01281b11116)) (q (w 0x6fc24b84ff0156 0x16bc2db886b002e 0x247c4ab83810eea 0x22a42c789550dde) (w 0x25444a780130046 0x9600180010016 0x643ad85271841 0x1bbc1d68cf50baa))) (q (q (w 0x222a00cc28d0902 0x159c00c802789aa 0x442e385c91bc6 0x4c2c78023004a) (w 0x25544a8891f12ae 0x2c0018001129e 0x1d4006823a8007 0x1dd443583bf1152)) (q (w 0xc230895b0702 0x46000800b12a2 0x6c4009c00d1115 0x8e31780268033) (w 0x2544001894f0022 0x56a008c0010016 0x5bc009402583e6 0x255c14a8a6905ae)))))) (q (q (q (q (q (w 0x21ac00888a9123e 0x11844ad83810eea 0x400589510006 0xe043ba886b0032) (w 0xc23088a912b6 0x4e000800b12a2 0x8d432686b5017d 0x9dc0768523174a)) (q (w 0x1b4436d836d0672 0x1cd4339873315f2 0x4428e80130622 0x400188a90d2a) (w 0x3c45e781908023 0x29c01082db0156 0xb5c0b7888b03a2 0xf342b184dd05aa))) (q (q (w 0xa542e385c90792 0x21ac2c7891f12ae 0x400583810eea 0x254c03486428027) (w 0x10fc2a1826702ce 0x1dec5c6825e8033 0x6449f802512a6 0x2200cc497129e)) (q (w 0x7c13381910636 0x35c047809b033a 0x2b6c00c82d51b4a 0x8427f80ab010a) (w 0x6c444581270b6e 0x253c37880130356 0xe043ba886b0b6a 0xc23088a912b6)))) (q (q (q (w 0x4008800b12a2 0x2c00080228013 0x1d145f88c2a8027 0x169458b401985c6) (w 0x33d400c886b0756 0x19cc445836d075a 0x158c00986f109aa 0xc4400289530b8e)) (q (w 0x442c78009002a 0x2544005891f1152 0xe00080030d2a 0x1cf403785e11151) (w 0xc2d480010006 0x1044667800c8007 0x1dd443588a914ea 0x54230895b0702))) (q (q (w 0x254c119894f0de2 0x24fc31d89550c82 0x400580030c8a 0x11844ad8381001e) (w 0x253c48f8957002a 0x24fc32089530466 0xc31d89550c8a 0x5a002c0010016)) (q (w 0x1a5439e85f307c6 0x2400289508013 0x24fc4a98a750852 0x18ec322864112aa) (w 0xe000800b0006 0x400180931215 0xabc3298606800b 0x704148893f03d6))))) (q (q (q (q (w 0x1b5c18b8985064e 0x7d44a983070dba 0x1cfc056816b025a 0x13541a8800b0dde) (w 0x4001890b06ee 0x242c782208013 0x242c39f835102ae 0x144a789550006)) (q (w 0x30e45e340098002 0x1cfc24e84030ca6 0xb54606400d89ee 0x7cc012812306ee) (w 0x24fc006895316e6 0x163c67a8421130a 0x1bbc48f88a9023a 0xc48589550c76))) (q (q (w 0x125c000894f0016 0x2bc0cd84cc801b 0x45c00b800d03ce 0x244458545086a) (w 0xc485873f000a 0x173448540058002 0x142da80010006 0x77403e8aba8013)) (q (w 0x2b1c0e5400d89aa 0x874006888b00fe 0x1b6436e893f155e 0x1cbc4a9864d0b1e) (w 0x253c13486a30b9a 0x1434a8cd70012 0x4001890b0e7e 0x105c00e40058016)))) (q (q (q (w 0xecc1ec894f05f2 0x23441a88157019a 0x25f42dc873f142e 0x2621f890b12aa) (w 0x6640ca82f90279 0x8a400b873f09f6 0x339463d400d885e 0x163c2ed84310356)) (q (w 0x344a78547130a 0x13ec0cc80091116 0x10bc21f8229002e 0x242c39f8955000e) (w 0x400180050016 0x2abc11a8a66800f 0x163c36c86dd0036 0x8a42e6872f002e))) (q (w 0x335c2f9817f129e 0x1cfc00280070d2a 0x80031216 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h60 h64 h79 h81 h91 h106 h120 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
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
  have u56 := (R u120 Z2859 120)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,Z920,Z1737,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z163,Z3923,Z163,Z163⟩,(R u21 Z1057 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2794 120)⟩,⟨⟨(R Z480 u14 14),Z4045,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u120 Z1227 120),(R u120 Z2054 120),(R u121 Z3138 121)⟩,⟨⟨Z698,Z4158,Z698,Z698⟩,Z1513,Z2371,Z3427⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,Z943,Z1785,Z2626⟩,⟨⟨Z190,(R Z3946 u14 14),Z190,Z190⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R u127 Z2849 127)⟩,⟨⟨(R u91 Z541 91),(R Z4082 u106 106),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1294,(R (R (R Z2191 u41 41) u44 44) u171 171),Z3205⟩,⟨(R u79 Z772 79),Z1541,(R u127 Z2414 127),Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,Z995,Z1819,(R u60 Z2662 60)⟩,⟨⟨(R u79 Z346 79),Z3990,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u120 Z2910 120)⟩,⟨⟨Z566,Z4104,Z566,Z566⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2267,(R u127 Z3300 127)⟩,⟨(R u79 Z806 79),Z1609,Z2450,Z3557⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1024,Z1859,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z414 1),Z4025,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,Z2020,(R u121 Z2943 121)⟩,⟨⟨Z610,Z4126,Z610,Z610⟩,(R u21 Z1449 21),Z2325,Z3352⟩,⟨Z822,(R u37 (R u1 Z1672 1) 37),Z2487,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3690,(R u1 Z10 1),(R u1 Z10 1)⟩,Z924,Z1757,Z2590⟩,⟨⟨Z175,Z3928,Z175,Z175⟩,(R u85 Z1064 85),(R u101 Z1892 101),Z2798⟩,⟨⟨Z491,Z4067,Z491,Z491⟩,(R u57 Z1242 57),Z2059,Z3158⟩,⟨Z711,(R Z1524 u14 14),(R Z2378 u106 106),Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z962 u27 27),Z1797,(R Z2641 u123 123)⟩,⟨⟨Z287,(R (R Z3950 u14 14) u106 106),Z287,Z287⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u120 Z2888 120)⟩,⟨⟨(R u79 Z545 79),Z4086,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2201,Z3209⟩,⟨(R (R u79 Z776 79) u95 95),Z1545,(R u127 (R u79 Z2418 79) 127),Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1011 u28 28) u148 148),Z1834,Z2676⟩,⟨⟨(R Z374 u136 136),Z3999,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1156 85),(R u37 Z1973 37),(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4108,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u91 Z1421 91),(R (R Z2275 u106 106) u124 124),(R u120 Z3310 120)⟩,⟨(R u79 Z810 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3598⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,Z1038,Z1867,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4029,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,(R Z2034 u56 56),(R u121 Z2979 121)⟩,⟨⟨Z614,Z4133,Z614,Z614⟩,(R u21 Z1462 21),Z2335,Z3372⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3696,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z928,Z1765,Z2594⟩,⟨⟨Z180,Z3932,Z180,Z180⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1898 101),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z502,Z4071,Z502,Z502⟩,(R u121 (R u91 Z1265 91) 121),(R Z2112 u106 106),Z3178⟩,⟨Z719,Z1530,Z2383,Z3488⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3773,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u91 Z971 91),Z1808,(R Z2646 u123 123)⟩,⟨⟨Z292,(R Z3954 u14 14),Z292,Z292⟩,(R u85 Z1112 85),(R u101 Z1939 101),(R u120 Z2894 120)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4090,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,Z1335,(R Z2217 u123 123),(R u127 (R (R Z3260 u95 95) u123 123) 127)⟩,⟨Z796,Z1550,(R u127 Z2425 127),Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R (R Z1843 u44 44) u164 164),Z2683⟩,⟨⟨Z400,Z4013,Z400,Z400⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z2931 121)⟩,⟨⟨Z592,(R Z4115 u106 106),Z592,Z592⟩,(R u91 Z1426 91),(R u37 Z2290 37),Z3321⟩,⟨Z814,(R Z1653 u95 95),Z2474,Z3603⟩⟩,⟨⟨⟨Z151,Z3910,Z151,Z151⟩,(R u21 Z1044 21),(R u37 Z1873 37),Z2770⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,(R u120 Z1218 120),(R u120 Z2045 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4139,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R u85 Z1481 85),Z2346,Z3413⟩,⟨Z897,Z1724,Z2548,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z933 u81 81),Z1774,(R Z2617 u179 179)⟩,⟨⟨Z184,Z3938,Z184,Z184⟩,(R u21 Z1080 21),(R u37 Z1906 37),(R u120 Z2839 120)⟩,⟨⟨Z521,Z4077,Z521,Z521⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z751 79),Z1537,Z2409,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z985 u81 81),Z1814,(R u60 Z2655 60)⟩,⟨⟨Z333,Z3981,Z333,Z333⟩,(R u21 Z1131 21),Z1958,(R u120 Z2906 120)⟩,⟨⟨(R u79 Z556 79),Z4094,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1339,(R Z2222 u123 123),(R u127 Z3293 127)⟩,⟨(R (R Z800 u14 14) u15 15),(R (R Z1577 u15 15) u63 63),Z2435,Z3548⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1020,Z1848,(R u120 Z2692 120)⟩,⟨⟨Z404,Z4021,Z404,Z404⟩,Z1188,(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨Z602,(R Z4119 u106 106),Z602,Z602⟩,Z1434,(R u101 Z2310 101),Z3326⟩,⟨Z818,(R Z1657 u95 95),Z2483,Z3609⟩⟩,⟨⟨⟨Z158,Z3916,Z158,Z158⟩,(R u21 Z1049 21),(R u37 Z1879 37),(R u120 Z2790 120)⟩,⟨⟨Z473,Z4041,Z473,Z473⟩,(R u120 Z1223 120),Z2050,(R u57 Z3112 57)⟩,⟨⟨Z650,Z4146,Z650,Z650⟩,Z1501,Z2359,Z3420⟩,⟨Z903,Z1729,Z2560,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,Z1750,Z2586⟩,⟨⟨Z164,Z3925,Z164,Z164⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u120 Z2795 120)⟩,⟨⟨(R Z484 u14 14),Z4048,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u120 Z1228 120),Z2055,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z702,Z4159,Z702,Z702⟩,Z1515,Z2375,Z3428⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,Z1787,Z2627⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z3947 u14 14),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1104 85),(R u37 Z1913 37),(R u127 Z2850 127)⟩,⟨⟨Z542,Z4083,Z542,Z542⟩,Z1296,(R (R (R Z2192 u41 41) u44 44) u171 171),Z3206⟩,⟨(R (R u79 Z773 79) u95 95),Z1542,(R u79 Z2415 79),Z3503⟩⟩,⟨⟨⟨Z87,Z3821,Z87,Z87⟩,Z1001,Z1822,Z2663⟩,⟨⟨(R Z349 u69 69),Z3993,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u120 Z2911 120)⟩,⟨⟨Z567,Z4105,Z567,Z567⟩,(R (R u91 Z1391 91) u123 123),(R (R Z2270 u106 106) u124 124),(R u120 Z3304 120)⟩,⟨(R u79 Z807 79),Z1620,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3559⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1026,Z1862,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z420 1),Z4026,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,Z2022,(R u121 Z2944 121)⟩,⟨⟨Z611,Z4127,Z611,Z611⟩,(R u21 Z1452 21),Z2329,Z3353⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),Z2488,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,Z925,(R Z1760 u106 106),Z2591⟩,⟨⟨Z176,(R Z3929 u106 106),Z176,Z176⟩,(R u85 Z1066 85),(R u101 Z1894 101),Z2799⟩,⟨⟨Z496,(R Z4068 u106 106),Z496,Z496⟩,(R u57 Z1245 57),(R u121 Z2102 121),Z3166⟩,⟨Z716,(R Z1525 u14 14),(R Z2380 u106 106),Z3471⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z967 91),Z1799,(R Z2642 u123 123)⟩,⟨⟨Z288,(R Z3951 u14 14),Z288,Z288⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u120 Z2889 120)⟩,⟨⟨(R u91 Z546 91),Z4087,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2203,Z3210⟩,⟨Z777,Z1546,(R u127 Z2420 127),Z3519⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1013 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2677⟩,⟨⟨(R Z375 u136 136),Z4001,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4109,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u91 Z1422 91),Z2276,Z3317⟩,⟨(R u79 Z811 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3599⟩⟩,⟨⟨⟨Z147,(R Z3907 u106 106),Z147,Z147⟩,Z1039,Z1868,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1215 120),(R Z2035 u56 56),(R u121 Z2981 121)⟩,⟨⟨Z615,Z4134,Z615,Z615⟩,(R u21 Z1464 21),Z2340,Z3375⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R Z2537 u81 81),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,Z1770,Z2610⟩,⟨⟨Z181,Z3933,Z181,Z181⟩,Z1076,(R u101 Z1901 101),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R Z510 u106 106),Z4072,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u121 Z1268 121),Z2135,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z720,Z1532,Z2387,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z979 91),Z1809,Z2647⟩,⟨⟨Z293,(R Z3955 u14 14),Z293,Z293⟩,Z1128,(R u101 Z1940 101),(R u120 Z2899 120)⟩,⟨⟨(R u79 Z551 79),Z4091,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1336,(R Z2219 u123 123),(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨Z797,Z1551,(R u79 Z2426 79),Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3870,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1017,(R (R Z1844 u44 44) u164 164),(R u120 Z2685 120)⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,(R Z1180 u95 95),(R u101 Z1996 101),(R u121 Z2932 121)⟩,⟨⟨Z595,(R Z4116 u106 106),Z595,Z595⟩,(R u91 Z1428 91),(R (R Z2299 u41 41) u173 173),Z3322⟩,⟨Z815,(R Z1654 u95 95),Z2475,Z3604⟩⟩,⟨⟨⟨Z155,Z3911,Z155,Z155⟩,(R u21 Z1045 21),(R u37 Z1875 37),Z2771⟩,⟨⟨Z462,Z4038,Z462,Z462⟩,Z1219,(R u120 Z2047 120),(R u57 Z3013 57)⟩,⟨⟨(R u79 Z645 79),Z4141,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1482 85),(R Z2353 u14 14),Z3415⟩,⟨Z898,Z1726,Z2551,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3747,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z934 u81 81),Z1775,(R Z2618 u179 179)⟩,⟨⟨Z185,(R Z3941 u14 14),Z185,Z185⟩,(R u21 Z1081 21),(R u37 Z1907 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4079,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R u121 Z1280 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z757 79),Z1538,(R u127 Z2411 127),Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,Z1815,(R u60 Z2656 60)⟩,⟨⟨(R u79 Z334 79),Z3983,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R u120 Z2907 120)⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4099,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,Z1340,Z2254,(R u127 Z3294 127)⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1578 u15 15) u27 27) u63 63),Z2437,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3896 u14 14),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,Z1849,(R Z2697 u124 124)⟩,⟨⟨Z405,Z4022,Z405,Z405⟩,Z1190,Z2009,(R u121 Z2940 121)⟩,⟨⟨Z603,(R Z4122 u106 106),Z603,Z603⟩,Z1437,(R u101 Z2311 101),Z3327⟩,⟨Z819,Z1658,Z2484,Z3610⟩⟩,⟨⟨⟨Z159,(R Z3918 u14 14),Z159,Z159⟩,(R u21 Z1050 21),(R u37 Z1880 37),(R u120 Z2791 120)⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,(R u120 Z1224 120),(R u120 Z2051 120),(R Z3129 u63 63)⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,Z1504,Z2365,Z3422⟩,⟨Z904,Z1732,(R (R Z2562 u58 58) u178 178),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,Z1751,Z2588⟩,⟨⟨Z172,Z3926,Z172,Z172⟩,(R u85 Z1060 85),(R u101 Z1890 101),Z2796⟩,⟨⟨Z486,Z4065,Z486,Z486⟩,Z1229,(R u120 Z2056 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z704,Z1518,(R Z2376 u106 106),Z3430⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z957 u27 27),Z1788,Z2630⟩,⟨⟨Z284,(R Z3948 u14 14),Z284,Z284⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R u127 Z2852 127)⟩,⟨⟨(R u79 Z543 79),Z4084,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1305,(R (R (R Z2193 u41 41) u44 44) u171 171),Z3207⟩,⟨(R (R u79 Z774 79) u95 95),Z1543,(R u127 Z2416 127),Z3505⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,Z1002,Z1828,(R u60 Z2667 60)⟩,⟨⟨Z353,(R Z3995 u106 106),Z353,Z353⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R u57 Z2919 57)⟩,⟨⟨Z570,Z4106,Z570,Z570⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R Z2272 u106 106) u124 124),(R u120 Z3305 120)⟩,⟨(R u79 Z808 79),(R (R Z1627 u28 28) u160 160),(R (R Z2457 u44 44) u176 176),Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3904,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,Z1865,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1205 u56 56),Z2026,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z612,Z4128,Z612,Z612⟩,(R u21 Z1456 21),Z2330,Z3357⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,Z926,(R Z1762 u106 106),Z2592⟩,⟨⟨Z177,Z3930,Z177,Z177⟩,(R u85 Z1068 85),(R u101 Z1895 101),Z2804⟩,⟨⟨Z497,Z4069,Z497,Z497⟩,(R u57 Z1254 57),(R u121 Z2106 121),Z3167⟩,⟨Z717,Z1527,(R Z2381 u106 106),Z3473⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,Z1800,(R Z2644 u123 123)⟩,⟨⟨Z290,(R Z3952 u14 14),Z290,Z290⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u120 Z2890 120)⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2205,(R u127 (R Z3258 u123 123) 127)⟩,⟨Z794,Z1547,(R u79 Z2421 79),Z3521⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1014 u28 28) u148 148),(R (R Z1840 u44 44) u164 164),(R u120 Z2679 120)⟩,⟨⟨(R Z376 u136 136),Z4003,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4112,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u91 Z1423 91),(R u37 Z2278 37),Z3318⟩,⟨(R u79 Z812 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2472,Z3601⟩⟩,⟨⟨⟨Z149,Z3908,Z149,Z149⟩,Z1040,Z1869,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4035,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,Z2042,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z616,Z4135,Z616,Z616⟩,(R Z1470 u157 157),Z2341,Z3376⟩,⟨Z894,Z1712,Z2541,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z930 u81 81),Z1771,(R Z2615 u179 179)⟩,⟨⟨Z182,Z3934,Z182,Z182⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,(R u121 Z1271 121),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z721,Z1533,(R (R Z2406 u15 15) u63 63),Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z980 91),Z1811,(R u60 Z2649 60)⟩,⟨⟨(R Z296 u69 69),(R Z3956 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,(R u101 Z1941 101),(R u120 Z2903 120)⟩,⟨⟨(R u91 Z554 91),Z4092,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1337,(R Z2220 u123 123),(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1575 u27 27) u63 63),(R u127 (R u79 Z2427 79) 127),Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3871,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1018,Z1845,(R u120 Z2686 120)⟩,⟨⟨Z402,Z4019,Z402,Z402⟩,Z1182,(R u101 Z1997 101),(R u121 Z2933 121)⟩,⟨⟨Z598,(R Z4117 u106 106),Z598,Z598⟩,Z1431,(R u101 Z2304 101),Z3323⟩,⟨Z816,(R Z1655 u95 95),Z2476,Z3606⟩⟩,⟨⟨⟨Z156,Z3912,Z156,Z156⟩,(R u21 Z1046 21),(R u37 Z1876 37),(R Z2776 u56 56)⟩,⟨⟨Z463,(R Z4039 u106 106),Z463,Z463⟩,(R u120 Z1221 120),Z2048,Z3105⟩,⟨⟨(R u79 Z647 79),Z4142,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1496 u95 95),(R Z2354 u14 14),Z3417⟩,⟨Z899,Z1727,Z2553,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,Z1782,(R Z2619 u179 179)⟩,⟨⟨Z186,(R Z3943 u14 14),Z186,Z186⟩,(R u21 Z1083 21),(R u37 Z1908 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4080,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,Z1288,Z2170,Z3188⟩,⟨(R u79 Z765 79),Z1539,(R u79 Z2412 79),Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,Z990,Z1817,Z2657⟩,⟨⟨(R u79 Z335 79),Z3987,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1140 21),(R u37 Z1960 37),(R u120 Z2908 120)⟩,⟨⟨(R u91 Z558 91),Z4100,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1381 91),Z2256,(R u127 (R u120 Z3298 120) 127)⟩,⟨(R u79 Z804 79),(R (R (R Z1579 u15 15) u27 27) u63 63),Z2439,Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3898,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1022,Z1854,Z2700⟩,⟨⟨Z406,(R Z4023 u106 106),Z406,Z406⟩,Z1193,Z2011,(R u121 Z2941 121)⟩,⟨⟨Z605,Z4124,Z605,Z605⟩,(R Z1446 u124 124),(R u101 Z2313 101),Z3328⟩,⟨Z820,Z1659,Z2485,Z3611⟩⟩,⟨⟨⟨Z160,Z3920,Z160,Z160⟩,(R u21 Z1052 21),(R u37 Z1882 37),(R u120 Z2792 120)⟩,⟨⟨Z475,Z4043,Z475,Z475⟩,Z1225,Z2052,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u79 Z656 79),Z4149,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1507,Z2369,Z3424⟩,⟨Z906,Z1734,(R (R Z2563 u58 58) u178 178),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,Z923,Z1754,Z2589⟩,⟨⟨Z174,Z3927,Z174,Z174⟩,(R u85 Z1062 85),(R u101 Z1891 101),Z2797⟩,⟨⟨Z488,Z4066,Z488,Z488⟩,Z1235,(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨Z706,(R Z1521 u14 14),(R Z2377 u106 106),Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3755,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z960 u27 27),Z1796,Z2639⟩,⟨⟨Z286,(R Z3949 u14 14),Z286,Z286⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u120 Z2887 120)⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4085,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u41 41) u44 44) u171 171),Z3208⟩,⟨(R (R u79 Z775 79) u95 95),Z1544,(R u79 Z2417 79),Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1010 u28 28) u148 148),Z1831,(R u120 Z2674 120)⟩,⟨⟨Z369,Z3997,Z369,Z369⟩,(R Z1154 u151 151),(R u37 Z1972 37),(R u57 Z2922 57)⟩,⟨⟨Z576,Z4107,Z576,Z576⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2273 u106 106) u124 124),Z3306⟩,⟨(R u79 Z809 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3561⟩⟩,⟨⟨⟨Z139,Z3905,Z139,Z139⟩,Z1036,Z1866,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z4028,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1206 u56 56),Z2029,(R u121 Z2977 121)⟩,⟨⟨Z613,Z4131,Z613,Z613⟩,(R u21 Z1458 21),Z2332,Z3359⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2511,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3694,(R u1 Z16 1),(R u1 Z16 1)⟩,Z927,(R Z1763 u106 106),Z2593⟩,⟨⟨Z178,Z3931,Z178,Z178⟩,(R u85 Z1073 85),(R u101 Z1896 101),Z2806⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,(R Z1256 u27 27),(R u121 Z2109 121),Z3168⟩,⟨Z718,Z1529,Z2382,Z3475⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z970 91),Z1801,(R Z2645 u123 123)⟩,⟨⟨Z291,(R Z3953 u14 14),Z291,Z291⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R u120 Z2893 120)⟩,⟨⟨(R u91 Z548 91),Z4089,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1325,Z2214,(R u127 (R (R Z3259 u95 95) u123 123) 127)⟩,⟨Z795,Z1548,(R u127 (R u79 Z2424 79) 127),Z3522⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3867,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1015 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),(R u120 Z2680 120)⟩,⟨⟨Z395,Z4006,Z395,Z395⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u185 185)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z4114 u106 106),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u91 Z1425 91),(R u37 Z2284 37),Z3319⟩,⟨(R u79 Z813 79),Z1643,Z2473,Z3602⟩⟩,⟨⟨⟨Z150,Z3909,Z150,Z150⟩,Z1041,Z1870,Z2753⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,(R u120 Z1217 120),(R u120 Z2043 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z617,Z4136,Z617,Z617⟩,(R u85 Z1478 85),Z2343,Z3412⟩,⟨Z896,Z1723,Z2547,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z932 u81 81),Z1773,(R Z2616 u179 179)⟩,⟨⟨Z183,Z3935,Z183,Z183⟩,(R u21 Z1078 21),Z1905,(R u120 Z2838 120)⟩,⟨⟨Z516,Z4074,Z516,Z516⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z723,Z1536,(R (R Z2408 u15 15) u63 63),Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z982 91),Z1813,Z2650⟩,⟨⟨(R u79 Z331 79),(R Z3959 u14 14),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1130 21),Z1957,(R u120 Z2905 120)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4093,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,Z1338,(R Z2221 u123 123),(R u127 (R u120 Z3292 120) 127)⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z1576 u15 15) u27 27) u63 63),(R u127 (R u79 Z2428 79) 127),Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3872,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1019,Z1846,Z2689⟩,⟨⟨Z403,Z4020,Z403,Z403⟩,Z1187,(R u101 Z1998 101),(R u121 Z2934 121)⟩,⟨⟨Z599,(R Z4118 u106 106),Z599,Z599⟩,Z1432,(R u101 Z2307 101),Z3325⟩,⟨Z817,(R Z1656 u95 95),Z2482,Z3608⟩⟩,⟨⟨⟨Z157,Z3913,Z157,Z157⟩,(R u21 Z1048 21),(R u37 Z1878 37),(R Z2777 u56 56)⟩,⟨⟨Z469,Z4040,Z469,Z469⟩,Z1222,(R u120 Z2049 120),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z648 79),Z4143,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1500,Z2358,Z3418⟩,⟨Z901,Z1728,Z2557,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3750,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z942,Z1784,(R Z2620 u179 179)⟩,⟨⟨Z187,(R Z3944 u14 14),Z187,Z187⟩,(R u21 Z1085 21),(R u37 Z1910 37),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z539 79),(R Z4081 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1293,Z2188,Z3196⟩,⟨(R (R u79 Z771 79) u95 95),Z1540,Z2413,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,Z1818,(R u60 Z2661 60)⟩,⟨⟨(R u79 Z343 79),Z3989,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1141 21),(R u37 Z1961 37),(R u120 Z2909 120)⟩,⟨⟨Z565,(R Z4103 u106 106),Z565,Z565⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2258,(R u127 (R u120 Z3299 120) 127)⟩,⟨(R u79 Z805 79),Z1606,Z2444,Z3555⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,Z1857,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z408 1),Z4024,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1194,Z2016,(R u121 Z2942 121)⟩,⟨⟨Z607,Z4125,Z607,Z607⟩,Z1447,(R u101 Z2320 101),Z3351⟩,⟨Z821,(R u37 (R u1 Z1666 1) 37),Z2486,Z3612⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,(R u21 Z1053 21),(R u37 Z1885 37),(R u120 Z2793 120)⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,(R u120 Z1226 120),(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨⟨(R Z669 u69 69),Z4152,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1511,Z2370,Z3425⟩,⟨Z908,Z1735,(R (R Z2565 u58 58) u178 178),Z3665⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
