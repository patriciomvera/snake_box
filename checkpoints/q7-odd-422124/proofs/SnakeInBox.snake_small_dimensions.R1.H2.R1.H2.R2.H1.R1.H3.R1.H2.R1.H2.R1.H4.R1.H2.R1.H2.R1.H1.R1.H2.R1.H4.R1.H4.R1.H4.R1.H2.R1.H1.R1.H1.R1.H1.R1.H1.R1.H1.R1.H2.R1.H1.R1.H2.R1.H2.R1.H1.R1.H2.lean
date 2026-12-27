import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2080597 : Store4 := (node (node (node (node (node (lf 155653) (lf 12819226791) (lf 549489738181656602) (lf 688163)) (node (lf 1543675923) (lf 34638307680279) (lf 132506789404841) (lf 1925187)) (node (lf 414364153214615564) (lf 12819325111) (lf 2023603) (lf 414364153214615564)) (node (lf 1035923583082487942) (lf 8560262142083443769480) (lf 3162431) (lf 1035923583082487942))) (node (node (lf 11074084997) (lf 62125695639569) (lf 106993846205060452603936802) (lf 11275075624)) (node (lf 3556941829) (lf 101717107974313) (lf 1941613) (lf 16107044948)) (node (lf 10805780625) (lf 869299194305118384) (lf 8255135803) (lf 10805780625)) (node (lf 101716705222821) (lf 7315628109) (lf 3178833) (lf 101716705222821))) (node (node (lf 7305658333200028598407) (lf 132504104607889) (lf 4353927054535982596166) (lf 15772057652)) (node (lf 10268893331) (lf 8254873627) (lf 132507192058031) (lf 15435915366)) (node (lf 88255274378863047984037892) (lf 46734143692805) (lf 3318163) (lf 88255274378863047984037892)) (node (lf 483375) (lf 62128917192781) (lf 3309947) (lf 483375))) (node (node (lf 92919001325701) (lf 33538661834773) (lf 62129454243881) (lf 12885606464)) (node (lf 119307817394325) (lf 106115557138605) (lf 1085498367919390896) (lf 119307817394325)) (node (lf 56628540153895) (lf 98531217785703672605851654) (lf 3309861) (lf 56628540153895)) (node (lf 7315365933) (lf 14161559698) (lf 109961363914776) (lf 7315365933)))) (node (node (node (lf 1106053) (lf 1450033) (lf 6241869909) (lf 15435874339)) (node (lf 14161207443) (lf 531458844581576742) (lf 128108474212521) (lf 13422559304)) (node (lf 1318945) (lf 1564847) (lf 2007269) (lf 1318945)) (node (lf 22542605918217) (lf 745551) (lf 3227973) (lf 22542605918217))) (node (node (lf 13221798021) (lf 132503030849705) (lf 55531981545509) (lf 15771959336)) (node (lf 99516071190675) (lf 101717107875993) (lf 132507057823949) (lf 876630)) (node (lf 303139) (lf 869298094524989600) (lf 16376496316) (lf 303139)) (node (lf 128105521225897) (lf 14832738501) (lf 3309923) (lf 128105521225897))) (node (node (lf 40134925950983) (lf 3691421747) (lf 131407277777063) (lf 109963377180726)) (node (lf 100615582834823) (lf 855787295844221082) (lf 1974385) (lf 16108052592)) (node (lf 99517145063557) (lf 97926681079912863791333380) (lf 3211529) (lf 99517145063557)) (node (lf 1532077) (lf 101553901350691461298487368) (lf 100065222246416) (lf 1532077))) (node (node (lf 110512261243017) (lf 29140413874196) (lf 7584161893) (lf 12885778496)) (node (lf 7969822190145161560200) (lf 1564735) (lf 974899) (lf 7969822190145161560200)) (node (lf 88859811084653856798556166) (lf 44535120453701) (lf 3227943) (lf 88859811084653856798556166)) (node (lf 15906349229) (lf 46734747664404) (lf 125354526933016) (lf 15906349229)))) (node (node (node (lf 106662426886276) (lf 62126769446959) (lf 6241820749) (lf 98967321215016)) (node (lf 3556941843) (lf 105015642742935) (lf 1925227) (lf 15772221512)) (node (lf 4362346513) (lf 35738221944865) (lf 974935) (lf 4362346513)) (node (lf 468396903785332744) (lf 1679555) (lf 3211591) (lf 468396903785332744))) (node (node (lf 2617434119) (lf 106114751766697) (lf 486445941139456036) (lf 13087703092)) (node (lf 47830433718291) (lf 106115288604825) (lf 15906676909) (lf 15435874400)) (node (lf 1351717) (lf 811075) (lf 16510730430) (lf 1351717)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 3211631) (lf 8560081976655523119240))) (node (node (lf 22541666230281) (lf 3691405331) (lf 9076870068535266164902) (lf 125356540198966)) (node (lf 18143619768341) (lf 4094124085) (lf 508967238281003088) (lf 18143619768341)) (node (lf 125906229436549) (lf 1026932878448541828) (lf 3211543) (lf 125906229436549)) (node (lf 1925307) (lf 132505178579089) (lf 126453501706256) (lf 1925307))) (node (node (lf 11745239183) (lf 134702322458773) (lf 7584161865) (lf 1597524)) (node (lf 4093861909) (lf 1432179320012849198) (lf 811059) (lf 4093861909)) (node (lf 127005338443943) (lf 468418346611163144) (lf 3195179) (lf 127005338443943)) (node (lf 7449485359) (lf 64877025181718) (lf 131951596797976) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 35737416605713) (lf 6510313504) (lf 13087604776)) (node (lf 5704458261) (lf 9076626847213796245654) (lf 1007723) (lf 15301640276)) (node (lf 53328528744465) (lf 35738289045536) (lf 7986667575) (lf 53328528744465)) (node (lf 101716705222823) (lf 6241787981) (lf 3195211) (lf 101716705222823))) (node (node (lf 11208302727) (lf 132503030833297) (lf 8707908163813707907236) (lf 12080382004)) (node (lf 47832446984211) (lf 4228358203) (lf 62129856897103) (lf 126459138850916)) (node (lf 55528894308389) (lf 1613893) (lf 3227907) (lf 55528894308389)) (node (lf 385069) (lf 1712209) (lf 3252619) (lf 385069))) (node (node (lf 79791760533807327459983364) (lf 12148170899) (lf 57731273498697) (lf 131953610063926)) (node (lf 13745371906056) (lf 4094074925) (lf 132507192107185) (lf 13745371906056)) (node (lf 1368103) (lf 56630687899719) (lf 3244315) (lf 1368103)) (node (lf 3288702989) (lf 6107603027) (lf 98966247473176) (lf 3288702989))) (node (node (lf 2951695242168969052172) (lf 9002839869819446395028) (lf 132506789404901) (lf 1597536)) (node (lf 6241624097) (lf 12953575607) (lf 2007267) (lf 6241624097)) (node (lf 100617059360903) (lf 128107668971721) (lf 3326251) (lf 100617059360903)) (node (lf 7449468943) (lf 1777816) (lf 12885426211) (lf 7449468943))))) (node (node (node (node (lf 286725) (lf 11745419407) (lf 1810525) (lf 704547)) (node (lf 3422740499) (lf 30239992635415) (lf 128108608430249) (lf 1925315)) (node (lf 10805797015) (lf 1564859) (lf 1859763) (lf 10805797015)) (node (lf 1035927981531652230) (lf 647245) (lf 3277119) (lf 1035927981531652230))) (node (node (lf 10000375941) (lf 62126769446929) (lf 15504023779) (lf 125355600674856)) (node (lf 5704425477) (lf 101717107974297) (lf 13429734148749316948012) (lf 786518)) (node (lf 12953329817) (lf 869299194305118368) (lf 1702428286225432634) (lf 12953329817)) (node (lf 97318121808009) (lf 14027432133) (lf 3342673) (lf 97318121808009))) (node (node (lf 1122313) (lf 7084346957107568115856) (lf 4353927054535982596134) (lf 131953475846196)) (node (lf 100615582834835) (lf 4501284810151336230938) (lf 16175194287) (lf 15772467302)) (node (lf 88255274414894044026257412) (lf 55531042086981) (lf 3326211) (lf 88255274414894044026257412)) (node (lf 876603) (lf 62128917192777) (lf 3342715) (lf 876603))) (node (node (lf 92919001391241) (lf 33538661720085) (lf 7047274569) (lf 12885688384)) (node (lf 6789122479188201341064) (lf 12953559221) (lf 1085498367650955440) (lf 6789122479188201341064)) (node (lf 56627600613383) (lf 127007083520135) (lf 3326245) (lf 56627600613383)) (node (lf 12685025453) (lf 51132995510293) (lf 10201235480) (lf 12685025453)))) (node (node (node (lf 1597573) (lf 35737416622121) (lf 53332555767885) (lf 876579)) (node (lf 1220629) (lf 531458844581576726) (lf 132506789159081) (lf 125357748158536)) (node (lf 2214797329) (lf 1581121) (lf 2007221) (lf 2214797329)) (node (lf 26940786663433) (lf 876623) (lf 3293509) (lf 26940786663433))) (node (node (lf 1543577607) (lf 106114751783057) (lf 57731139018789) (lf 131952670539816)) (node (lf 99516071190661) (lf 106115288703145) (lf 16175177933) (lf 1925206)) (node (lf 319523) (lf 565315) (lf 16376365244) (lf 319523)) (node (lf 128105521160329) (lf 15906480325) (lf 3342691) (lf 128105521160329))) (node (node (lf 22541666164741) (lf 3959857203) (lf 9076870068535266394310) (lf 12214501430)) (node (lf 12282159251) (lf 1548349) (lf 62129856946257) (lf 12282159251)) (node (lf 125906229469349) (lf 125907840344261) (lf 3326217) (lf 125906229469349)) (node (lf 1925293) (lf 101553901283135817486237712) (lf 9664364560) (lf 1925293))) (node (node (lf 9887797121270329483268) (lf 32988905898004) (lf 62129454227497) (lf 15772155968)) (node (lf 1270064576834265106) (lf 35738356244535) (lf 1007715) (lf 1270064576834265106)) (node (lf 88859811120685952352403462) (lf 40136939708425) (lf 3309863) (lf 88859811120685952352403462)) (node (lf 1433647) (lf 50583239688212) (lf 126454038577176) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 35737416605737) (lf 1810636) (lf 100066832859176)) (node (lf 46732801122323) (lf 7010591510958326464662) (lf 893035) (lf 131954818023496)) (node (lf 6509830161) (lf 292768064666468384) (lf 974903) (lf 6509830161)) (node (lf 468400752277372936) (lf 1925325) (lf 3227975) (lf 468400752277372936))) (node (node (lf 4764917767) (lf 132503030833321) (lf 468429893160960036) (lf 109963242962996)) (node (lf 30238247673863) (lf 864792845495992488) (lf 15906480301) (lf 876640)) (node (lf 29140078370853) (lf 1614019) (lf 3162371) (lf 29140078370853)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 3244399) (lf 8560118005452542083208))) (node (node (lf 40133852274697) (lf 92484965266054652776169490) (lf 9076870067985174806694) (lf 126456051843126)) (node (lf 13745439023113) (lf 35738221977645) (lf 508967238281003056) (lf 13745439023113)) (node (lf 810742502202318980) (lf 1630279) (lf 3227927) (lf 810742502202318980)) (node (lf 128655344124076) (lf 132505178546321) (lf 15771762704) (lf 128655344124076))) (node (node (lf 11745222791) (lf 6936804533563976614036) (lf 7584161833) (lf 704579)) (node (lf 6241345557) (lf 106115691405495) (lf 679987) (lf 6241345557)) (node (lf 100616656707719) (lf 468418346611146760) (lf 3244331) (lf 100616656707719)) (node (lf 4228243495) (lf 531472590289027094) (lf 11274616867) (lf 4228243495)))) (node (node (node (lf 4630683653) (lf 62126769446957) (lf 6510215200) (lf 109962437656616)) (node (lf 29138736029701) (lf 9076653869361651826838) (lf 1941739) (lf 15435874388)) (node (lf 53330676293657) (lf 35738154827808) (lf 2023655) (lf 53330676293657)) (node (lf 97318121824393) (lf 6241755205) (lf 3244363) (lf 97318121824393))) (node (node (lf 11208351879) (lf 106114751733905) (lf 9003056068993060733092) (lf 125356405981236)) (node (lf 47832446984199) (lf 8254890043) (lf 62129856897071) (lf 15301697636)) (node (lf 55528894341157) (lf 46734412161093) (lf 3252619) (lf 55528894341157)) (node (lf 483373) (lf 53331750412361) (lf 3162491) (lf 483373))) (node (node (lf 79791760605864921497911300) (lf 12550856883) (lf 57731273498665) (lf 13087801408)) (node (lf 17593863946248) (lf 106115557187765) (lf 1085498367919587536) (lf 17593863946248)) (node (lf 30239724216359) (lf 47833655336967) (lf 3244321) (lf 30239724216359)) (node (lf 7315267629) (lf 5704933395) (lf 100065759117336) (lf 7315267629))) (node (node (lf 6493974569610265067656) (lf 9002857884217955877012) (lf 128108608659657) (lf 15302418532)) (node (lf 6241296397) (lf 12953575607) (lf 2007219) (lf 6241296397)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 3211569) (lf 127005875364007)) (node (lf 11879702695) (lf 6241869907) (lf 548899) (lf 11879702695))))) (node (node (node (node (lf 286727) (lf 16040452263) (lf 53332555817045) (lf 786467)) (node (lf 10134659219) (lf 34638307581975) (lf 132506789388489) (lf 13422461000)) (node (lf 1319063) (lf 12819292335) (lf 1728691) (lf 1319063)) (node (lf 1384489) (lf 745549) (lf 3350935) (lf 1384489))) (node (node (lf 11074183301) (lf 91882494582086001678942224) (lf 1053968771944571074) (lf 126455112319016)) (node (lf 5704687637) (lf 106115288719529) (lf 13429720636300764741676) (lf 15301640278)) (node (lf 12953329809) (lf 869299194305052832) (lf 15906611389) (lf 12953329809)) (node (lf 128104984289445) (lf 14832771277) (lf 3318163) (lf 128104984289445))) (node (node (lf 22541666164743) (lf 8855301943827497320616) (lf 4353900032388126785574) (lf 105565330604086)) (node (lf 10268893319) (lf 12819341499) (lf 16040911023) (lf 131956831289446)) (node (lf 99517413531813) (lf 55531042021381) (lf 3350935) (lf 99517413531813)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 9663963152) (lf 10994736881380318609442))) (node (node (lf 110511187435657) (lf 32988906012708) (lf 7047274537) (lf 125357211287616)) (node (lf 7969822190145161576596) (lf 12953559213) (lf 1085497268139327664) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 109964519030918) (lf 3162407) (lf 56628540203047)) (node (lf 15906250925) (lf 50583239802948) (lf 10201251864) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 26941189333009) (lf 6510321749) (lf 1925155)) (node (lf 1677893651) (lf 531454995955236886) (lf 1080992019110461640) (lf 126457259802696)) (node (lf 4362346521) (lf 35738356260897) (lf 16443547829) (lf 4362346521)) (node (lf 26940786647049) (lf 876635) (lf 3342661) (lf 26940786647049))) (node (node (lf 2617319431) (lf 132504104607919) (lf 59930162274341) (lf 100067638165556)) (node (lf 1237015) (lf 106115288703129) (lf 16175177901) (lf 16107044950)) (node (lf 417827) (lf 581699) (lf 15839494332) (lf 417827)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 3178861) (lf 6789194545579406164104))) (node (node (lf 40133852209157) (lf 3557187603) (lf 9076870068535266394278) (lf 12214517814)) (node (lf 12282159239) (lf 35738222026805) (lf 62129856946225) (lf 12282159239)) (node (lf 125905424130181) (lf 125907571875973) (lf 3178765) (lf 125905424130181)) (node (lf 1532079) (lf 132505178579145) (lf 9664380944) (lf 1532079))) (node (node (lf 1216014783430647814) (lf 99517816152213) (lf 7047258185) (lf 131954281152576)) (node (lf 2214813717) (lf 35738356211759) (lf 1007667) (lf 2214813717)) (node (lf 100617059377319) (lf 44535120437257) (lf 3326247) (lf 100617059377319)) (node (lf 3288719399) (lf 64877025181766) (lf 10201423896) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 26941055115281) (lf 6510313552) (lf 105564391079976)) (node (lf 1677893637) (lf 9076653869361651925158) (lf 909419) (lf 704596)) (node (lf 6510092321) (lf 35738289143856) (lf 7986798679) (lf 6510092321)) (node (lf 468400752277356552) (lf 15705145538) (lf 3342663) (lf 468400752277356552))) (node (node (lf 4765048839) (lf 106114751766673) (lf 9003074085041039229124) (lf 12080283700)) (node (lf 47830433718279) (lf 833265998702641304) (lf 8855504637150434525356) (lf 1925216)) (node (lf 55528357437477) (lf 1630403) (lf 3187075) (lf 55528357437477)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 3285391) (lf 8560118009301034123400))) (node (node (lf 40134926082057) (lf 12282405043) (lf 1908841) (lf 12214689846)) (node (lf 18143619768329) (lf 4362575925) (lf 508967238012370992) (lf 18143619768329)) (node (lf 1026915284316102788) (lf 47834058006599) (lf 3277079) (lf 1026915284316102788)) (node (lf 3288703013) (lf 1728595) (lf 10200834072) (lf 3288703013))) (node (node (lf 1187857) (lf 9002857885867424759972) (lf 62129453998121) (lf 1597526)) (node (lf 4093911061) (lf 12953575611) (lf 549504032302579762) (lf 4093911061)) (node (lf 127005875314855) (lf 114912455614661) (lf 3260715) (lf 127005875314855)) (node (lf 7449468967) (lf 64877025083414) (lf 12080021539) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 35737416572945) (lf 53332488618016) (lf 11274977320)) (node (lf 46730922074117) (lf 9076653868811560468630) (lf 1958123) (lf 876628)) (node (lf 53330676293649) (lf 106115691421873) (lf 2023607) (lf 53330676293649)) (node (lf 128104984289447) (lf 7315497029) (lf 3293515) (lf 128104984289447))) (node (node (lf 11208417415) (lf 132504104607913) (lf 9003074085041038983332) (lf 126455917625396)) (node (lf 10256632912558071889926) (lf 4228341787) (lf 13503521126143666798638) (lf 15772450916)) (node (lf 55528894275589) (lf 55530505183301) (lf 3260675) (lf 55528894275589)) (node (lf 876589) (lf 62128917192783) (lf 3187075) (lf 876589))) (node (node (lf 92919001325703) (lf 12282388627) (lf 7584161895) (lf 109964048269376)) (node (lf 17593863929864) (lf 12953559227) (lf 1085498367919587504) (lf 17593863929864)) (node (lf 56628003282983) (lf 56630687948871) (lf 3178789) (lf 56628003282983)) (node (lf 4094009381) (lf 6107619411) (lf 105563317338136) (lf 4094009381))) (node (node (lf 7674638256168252850312) (lf 9002857885867424645268) (lf 128108608659625) (lf 15436636262)) (node (lf 6241624085) (lf 12953575599) (lf 2023651) (lf 6241624085)) (node (lf 127005875298439) (lf 8560226109437932765320) (lf 3277107) (lf 127005875298439)) (node (lf 12819243183) (lf 8255152219) (lf 1597475) (lf 12819243183))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 6510321755) (lf 15301640227)) (node (lf 14161191059) (lf 279253416822489110) (lf 132506789388457) (lf 13422477384)) (node (lf 855771900466610318) (lf 1564855) (lf 1108019663920054450) (lf 855771900466610318)) (node (lf 26940786663461) (lf 876621) (lf 3178821) (lf 26940786663461))) (node (node (lf 13221666949) (lf 106114751783081) (lf 1876069) (lf 11275165736)) (node (lf 46732801122309) (lf 106115288719513) (lf 16175177957) (lf 15435874390)) (node (lf 106113677861009) (lf 869299194036617376) (lf 16376496348) (lf 106113677861009)) (node (lf 101716705222793) (lf 15906513101) (lf 3162467) (lf 101716705222793))) (node (node (lf 40133852209159) (lf 1466419) (lf 4353927054535982366758) (lf 13087719478)) (node (lf 12282175639) (lf 12685107355) (lf 1080995317913796782) (lf 16107044971)) (node (lf 125905692598437) (lf 97926090784102505085681668) (lf 3178761) (lf 125905692598437)) (node (lf 1433773) (lf 62128917192721) (lf 92368640737296) (lf 1433773))) (node (node (lf 110512261177481) (lf 32988906012692) (lf 57731273269289) (lf 126456722931776)) (node (lf 7969822190145161576584) (lf 12685058221) (lf 974931) (lf 7969822190145161576584)) (node (lf 56628540137479) (lf 1646665) (lf 3211559) (lf 56628540137479)) (node (lf 12684992677) (lf 50583239802900) (lf 10201333784) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 62125695688745) (lf 6510321741) (lf 16107044899)) (node (lf 29138736029715) (lf 531458844581478422) (lf 1049465172316979368) (lf 13422649416)) (node (lf 6509830169) (lf 35738356162593) (lf 974951) (lf 6509830169)) (node (lf 468400752277372964) (lf 12175328519692063703106) (lf 3162439) (lf 468400752277372964))) (node (node (lf 4764803079) (lf 132503030849681) (lf 486445941139456068) (lf 105565196386356)) (node (lf 30238247673875) (lf 101716973658265) (lf 15906676941) (lf 15301640288)) (node (lf 811043) (lf 680003) (lf 134156258083004) (lf 811043)) (node (lf 8560118009301034123428) (lf 14832738445) (lf 3342701) (lf 8560118009301034123428))) (node (node (lf 40134925950981) (lf 3959873587) (lf 9076843046387410583718) (lf 12214599734)) (node (lf 1253401) (lf 4362575931) (lf 62129722499121) (lf 1253401)) (node (lf 125906229502117) (lf 918844288368394372) (lf 3244303) (lf 125906229502117)) (node (lf 1925295) (lf 114912724066449) (lf 9664462864) (lf 1925295))) (node (node (lf 9731956871) (lf 103915996881045) (lf 7047258153) (lf 688195)) (node (lf 1812111373) (lf 1432179870104240174) (lf 811091) (lf 1812111373)) (node (lf 96218610196615) (lf 468418346611163204) (lf 3162411) (lf 96218610196615)) (node (lf 4228259887) (lf 47834259308566) (lf 15771828248) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 62125695672361) (lf 53332488618016) (lf 11274838056)) (node (lf 3556974613) (lf 9076653869361651925142) (lf 876643) (lf 786516)) (node (lf 35736342700049) (lf 35738289143840) (lf 7986798647) (lf 35736342700049)) (node (lf 97318121824421) (lf 5436448837) (lf 3162443) (lf 97318121824421))) (node (node (lf 10134560903) (lf 132504104607917) (lf 9003074085041039229092) (lf 12080300084)) (node (lf 47832447000599) (lf 864792845361676440) (lf 1957999) (lf 16107044960)) (node (lf 29139809902597) (lf 1859779) (lf 3195139) (lf 29139809902597)) (node (lf 8560118009301034107016) (lf 5302181903) (lf 3342703) (lf 8560118009301034107016))) (node (node (lf 79790579942186610048679940) (lf 12550840499) (lf 7047274597) (lf 15772074038)) (node (lf 17593863946260) (lf 4362575917) (lf 508966138500743216) (lf 17593863946260)) (node (lf 1026919682631049348) (lf 56630151028807) (lf 3293463) (lf 1026919682631049348)) (node (lf 4094042157) (lf 5839167571) (lf 92369177608216) (lf 4094042157))) (node (node (lf 2951695233922430500872) (lf 9002857885867424759956) (lf 7047028777) (lf 786499)) (node (lf 6241394709) (lf 106115691372719) (lf 2023669) (lf 6241394709)) (node (lf 127004935774343) (lf 114912455598217) (lf 3309867) (lf 127004935774343)) (node (lf 7449600047) (lf 1777864) (lf 12214255651) (lf 7449600047)))) (node (node (node (lf 10000343173) (lf 62126769446953) (lf 6913040483) (lf 11274993704)) (node (lf 46732801155093) (lf 106115288719541) (lf 1925347) (lf 1925204)) (node (lf 10625756967207516176400) (lf 106115557171377) (lf 16577781943) (lf 10625756967207516176400)) (node (lf 128105521160359) (lf 5167947789) (lf 3342667) (lf 128105521160359))) (node (node (lf 13356032135) (lf 132503030800529) (lf 1892455) (lf 12080472116)) (node (lf 10256777027746147745798) (lf 8254906427) (lf 16175194343) (lf 131956697071716)) (node (lf 88253503491431971867082756) (lf 55531042054213) (lf 3293443) (lf 88253503491431971867082756)) (node (lf 385059) (lf 53331750395977) (lf 3219847) (lf 385059))) (node (node (lf 110512261111943) (lf 1482805) (lf 62129454243913) (lf 12885590080)) (node (lf 88520954929301) (lf 12685107381) (lf 8892402629997261095088) (lf 88520954929301)) (node (lf 30239321546759) (lf 56630687883271) (lf 3227941) (lf 30239321546759)) (node (lf 3020201997) (lf 5839151123) (lf 13087473688) (lf 3020201997))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 132506789404873) (lf 876611)) (node (lf 270233571573268492) (lf 1581247) (lf 2023635) (lf 270233571573268492)) (node (lf 819750800968704134) (lf 8560262138234951729288) (lf 3309875) (lf 819750800968704134)) (node (lf 16040468655) (lf 8255135771) (lf 13422362659) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb2291c4990a45 0x117432c46cb86b2 0x140414d46cd8ca6 0x13ec13e42938526) (w 0x95414b427384e6 0xa6e1eb83f084fb 0xbd617a82fd03a5 0xfbe1fa84e707dd)) (q (w 0xfd6124809f04cd 0x10f2273c35907dd 0x113221cc43909f2 0x35a21ec5010a06) (w 0x13cc1f846cf816e 0xf5c1f346d189d2 0x30406280108da7 0x1b5604b8266818b))) (q (q (w 0x1b5e32184a70c75 0x1b6615782ad0c29 0x110236dc12301cd 0xb8c29546dd883e) (w 0x1b86285852a8dbf 0xc1c14946e385c6 0x147418382968dcb 0x185415486448dcf)) (q (w 0xa9c15886128dd3 0xa942ee46e98dd2 0x1ba637485db0bae 0xb061ff82c101d5) (w 0x17721ffc6e70c89 0x1bae36c85d70556 0x5140a586bd03a5 0x1bbe22b86ae8ddb)))) (q (q (q (w 0x2fa378c5510179 0x8c40e940bf8aa2 0x1bce12482688aa3 0x18422a0c5410aad) (w 0x155e36c862f0562 0x167236cc50b0c69 0x7141c785770b4a 0x1bde11e83208deb)) (q (w 0x129c37cc4c309b9 0x48c17f83268df7 0x1bfe165852a8dfb 0x15142bc47018806) (w 0x147414b4579838a 0x1c1627884328e07 0xe022a9c5b90aa5 0xfa21c0c37f0746))) (q (q (w 0x11a42f443a387ae 0x5b414947078be2 0x1c2e18081d28e13 0xfa2386c4a10a59) (w 0x15dc0e2470f89e6 0x31633880c48aef 0x14e2388c131031d 0x1c2b987138b72)) (q (w 0xb7c17381d28e2b 0x1c389859a8e2f 0x16e42cd4713871e 0x1c6e08e841c8e33) (w 0x10da38ec4af0869 0x924144471f895e 0x150e2a285428e43 0x63a2a2c25b0a0d))))) (q (q (q (q (w 0x11ae23587238272 0xf9a392c25b03a5 0x1ca62068727814a 0x1cae1eb851907d9) (w 0x106a396c3c30839 0xcfc1f2472f878e 0x1cce1dc841c8e63 0x14e629d8539000d)) (q (w 0x14ee10081fb0641 0x1cd613484f307cd 0xa5a39bc0ad01ad 0x9d239cc17b0e4a) (w 0x5c40e9473b84aa 0x1cfe04f86f28e7b 0x10ea38ac7150389 0x7123a0c1310672))) (q (q (w 0x166c1c745738ae6 0x1d0e16d81d28b37 0x10da3a2c09f04d1 0xce41f447478962) (w 0x1d2e20583e48e93 0x14ce29a8533000d 0x106229ac40d07cd 0x2dc1f9474d881a)) (q (w 0xbec298474f8a32 0x1d4e02885cc8ea3 0x36a3aac33907c9 0x13a414347578166) (w 0x13406e4287851e 0xa3e124828c809b 0xa5a274c09b01b9 0xf5c3944759848e)))) (q (q (q (w 0x1d7605282668eb7 0x1d0a3afc21d0635 0x2241f0474385c2 0x9a427884308113) (w 0x138c1d384dc87c3 0x1a0c0448506874f 0x13bc2204089893e 0xc8c11587428ec3)) (q (w 0x12c417a4763864e 0x1d9617185290646 0xc8c194823505e9 0x1c6038807c8ecf) (w 0xffa3b4c4c503a5 0x55413a43ff815a 0x11120aac1c904ae 0x108c22641c989de))) (q (q (w 0x1db611683268ed7 0xa5c0fd80c90301 0x8d4194476f852a 0x1d8c17e82f50e86) (w 0xf94201852a8ec7 0xbdc11b81d28ee3 0x1dce191832905e6 0x74a3bac1c907e5)) (q (w 0xbec14a477785e6 0x8413947798a3a 0x147413e477b803e 0x11dc232868c8efb) (w 0x1e0625385288eff 0xa6a3c1c35907e5 0x140c13a47858a22 0x146c227478789f2)))))) (q (q (q (q (q (w 0x13e428182788f13 0x150e2a180068f17 0x1afa3c6c22d0e85 0x1d0a3c7c47308de) (w 0x1e46194832705ee 0xa52385c3050e15 0xc142988793840a 0x80414c47958a3a)) (q (w 0x110a3cbc25504fa 0x1c2c13e4799883e 0x1e7620f84448f37 0x14743cd479f86b2) (w 0x1e7e28a879e8f37 0x1c5a3bec2fb0ef9 0x1a823d0c2550f2a 0x14c2110c5cb0442))) (q (q (w 0xb740e947a38a3a 0x7fc29847a585ca 0x1c642c447a78f4a 0x1b9a2c4c349071e) (w 0x1dca38cc255018e 0xca23b9c7910f1a 0x131a3c6c2e1046e 0xcdc21244c7893a)) (q (w 0xcd619a8364884b 0xd3a1a8c33306a1 0x126c25a434f8666 0x12d614f877c86cb) (w 0x129238cc2a30e31 0x124c25144a58926 0x5ae095816a8947 0x94a0b4c12b02d1)))) (q (q (q (w 0xcac1a44253825a 0xd8619683608693 0x12f209fc129027d 0xcac1a344bd892a) (w 0x108624b8420868f 0x50a0a0c1290281 0x142438f41438252 0x1d1e28487468e3f)) (q (w 0x1b2a3bec4590f3d 0x142429346cb8a2a 0x1ce628f87388f23 0x1d9a1ffc0b707fd) (w 0x14243b24767824a 0x1e0e28a87828ecb 0x1a29fc53f000d 0x14f400345378a6e))) (q (q (w 0x14f62b781c4800f 0x7122b7c5710389 0x15f412941c58aea 0x94e2bf82528ae3) (w 0xe3a2bac597071d 0x16741c7457d8b32 0xe3e2cf838e8aff 0x10822cbc5ab0841)) (q (w 0x169c21045998b52 0x16762e185228843 0x148a2cfc5c10a45 0x16f42c045238b76) (w 0x15962de85648b03 0x14f22c7c5bd0b1d 0x16f42ba453d8b7a 0x10862de84208aeb))))) (q (q (q (q (w 0x14da291c5bd0a45 0x16fc2b745378b7e 0x15f62df857c8adf 0x15a22afc5b90abd) (w 0x16e42c945698b72 0x1e2da80068b27 0x162a0e2c5b50389 0x169429f458b8b4a)) (q (w 0x15fe2d2857e8a7f 0x15b22b1c5850ac5 0x16142a5456d8b0a 0x161634180108a97) (w 0x42199c3330021 0xcdc00845a58bfa 0xe461c88010866f 0x422d3c6190021))) (q (q (w 0x19c400845a98cf6 0x16d632d80108b57 0x422dcc6750021 0x19f400845bb8c8e) (w 0x16fe2ef80108b7b 0x422e0c6790021 0x3c1ca40118c62 0x2e0058394801f)) (q (w 0x165a006c00d0729 0x4bc2cc4395825e 0x108609784208b2f 0x1e9a2ccc7390525) (w 0x4e41f0431d863a 0x4e4382826487c3 0x11dc237868a8b87 0x93412587148bbf)))) (q (q (q (w 0x9ac13381370bfb 0x5d428f844e8c33 0x142425385268c63 0x196e12482668c8f) (w 0x19c60a5825904f1 0xc6a33ac70b0e05 0x12fc26e467985aa 0xd6c29c467b8902)) (q (w 0xd6e1f883ef07be 0x9e233ec2230631 0x1a0e28582550292 0x1c0e32184690c75) (w 0x1c1632884690cb1 0x1ce623484710d15 0x1e7e22b84690d89 0x1e9e319846d0c75))) (q (q (w 0x1ea628d84bf0a61 0x9923d5c1750899 0xbf419347ad8272 0x1dda18ec7a5063a) (w 0xca4191822b046a 0x1ebe17b83268eef 0x9d218ec31d0645 0x55412b8025804a)) (q (w 0xf6c1ec871282ab 0xdce1e183728f63 0x1c52387c70f04cd 0x9da3d9c15d02c6) (w 0x74a0aac25702aa 0x14e2115c2350456 0xf041c74235815e 0x25406e47b5877a))))))) (q (q (q (q (q (q (w 0x1ee60b087988f6f 0x134a3ddc2ff0649 0x63a3dec493092a 0xa2a3dfc12b0252) (w 0xa5a3e0c0af04a2 0x42439b47c385f2 0x1f160b5818e8e6f 0x1cea3e3c4050831)) (q (w 0xeb41b247c9853e 0x1f36279828a8f97 0x14aa3e7c2d70635 0x23429f47d1875a) (w 0x3400785b48fa7 0x57c14645b58016 0x1f5620183e682bf 0x103420e47d78a5e))) (q (q (w 0x4bc21886068fb3 0x2cc11a47db8252 0xbbc0e28582846b 0x133c20e42ef8572) (w 0xcbc19583e4899f 0x15d42d684a28fbb 0x1f7e0ed85ad8926 0xf2e1e585750b41)) (q (w 0x6c1a385430b19 0xa7c13b45a18656 0x125c21847e184aa 0x127410287168fc7) (w 0x7bc0f682868fcb 0x1fa60f782888fcf 0x11123f5c1250f75 0x7b43cc47ed8066)))) (q (q (q (w 0x27406e41f183e2 0x107c21847ef8096 0xfac1a187b08fe3 0x9ca3f9c7dd07ce) (w 0xb8c3f047f585c6 0xc43f647e18a16 0x1fb620f842e8063 0x1cea3fbc0550321)) (q (w 0x1fe614f850b05c6 0x19a23fdc1590321 0xe8421747fd8dc6 0x1ffe20186e28743) (w 0x2006287841f0061 0x1eda3cec50f0f39 0x124c3f147b78096 0x200e01483328fc7))) (q (q (w 0x642402c05501b9 0x342d448078032 0x1e622d4c00b001e 0x62414648098a1e) (w 0x16d633585b48313 0x202e2498497085d 0xb9c406c4ad0a51 0x5540e9480f8a16)) (q (w 0x82c10985769023 0x20563a686949027 0x106240bc5130f71 0x342dc48198806) (w 0x16e6355800f0016 0xbc240ac10f1029 0x1c5c40845838b06 0x8dc17a85309023))))) (q (q (q (q (w 0x1ee41da84449037 0x58428b841f08b6 0x74c38b880c8f73 0x1d8e0928762901b) (w 0x207611b822d03a5 0xc8240fc80f05e9 0xd441bf4821903a 0x127c21243518702)) (q (w 0x9601282768703 0x130c212c3090a61 0x20860aa88209047 0xc62412c7e70631) (w 0x1f74337482783e2 0x642af813e9053 0xbb40b28288827f 0x59c146482b8a2e))) (q (q (w 0x15cc29f8235105b 0xec4220482f8aee 0x20c620d83b38766 0x137a419c5b10979) (w 0x86418d4835897e 0x20be28b882e8433 0x155600385550179 0x20de08c83c50835)) (q (w 0x14c241cc1150e99 0x147418e483b898e 0x12fc40d431d85f6 0x12a4272481b8a36) (w 0x188c234862a907b 0xc8426c8528907f 0x136629884c30f4a 0x135a420c3c30835)))) (q (q (q (w 0xbd41914843878e 0x118c31248458f1a 0x1e2c21d48478c36 0x14cc2c383489093) (w 0x7260e486ca9097 0x1e4a426c423086d 0x145414d4207840e 0x1e5422484c68f27)) (q (w 0x147417d853109b2 0x131429844498ef2 0x213e01e818089b3 0xa54042803d0b4d) (w 0x27c1f345a7852e 0x2c405a854290a3 0xd6e2cd838f06b6 0xfaa429c1e50641))) (q (q (w 0x4b41444855867e 0x96440148578256 0x35a401c27304ee 0xcbc1f44859812e) (w 0x20a242dc0a50656 0x9ca414c66f081a 0x19da42ec2af0296 0xb5413348299052)) (q (w 0x924430c0a510bf 0x19c6286867090c7 0x21960a582ab04e5 0x12c428482e50a51) (w 0x48403180e290cf 0x1c7c1a7843a90d3 0x21ae11f84e28e3f 0x1cba436c08b04cd)))))) (q (q (q (q (q (w 0x5dc3c4472f8232 0x9e21b1c3630846 0x14406e47898296 0x21c6211843a90df) (w 0x13523c0c5090f01 0x45418b4873843e 0x21de084874c90eb 0xa6243cc1f50979)) (q (w 0x142c13c487b82ea 0x21fe28883ec90fb 0x14ba429c8530a51 0x9e2440c3e50806) (w 0x21f2441c2550a1a 0x15a40b5487d84aa 0x1474183829c910b 0xa840a58882910f))) (q (q (w 0x222e368828c9113 0x34005800f0b55 0x20438a488d8d3e 0xa24415828d05d6) (w 0x52c12b8274911f 0x154611385509123 0xfca449c51f0529 0x146c225489587ae)) (q (w 0x151628f8544912f 0x12fc228c51b08a1 0x226e01481529133 0x9bc0db81fb0365) (w 0x108c318426f8e2e 0xdc406a841a8c63 0x3400785be81ab 0x1b122dfc5ef0016)))) (q (q (q (w 0x1e8a44ec46308e2 0x1b4414547a38e16 0x74a368c0b70a32 0x14ac29381e9058a) (w 0x227e063829283d3 0xfda2fec5fd04cd 0x228607180e500ca 0x924126801d0aa9)) (q (w 0x15561f1826704d6 0x502318c47d0c61 0x14fc2af80bb02be 0xfca2afc5770ae6) (w 0x228e05d828d006a 0x167a452c3b106c1 0x18c2f948a78afe 0x22a6111821f0b8a))) (q (q (w 0x115c2f988890c0d 0xd6422248ab88ca 0x22b6097812b0a2a 0x1fde094812b0fed) (w 0x183c457c21f0f7d 0x37c06b85d49163 0x37e08480ad0116 0x1e5440787811021)) (q (w 0x142c12a860d0f42 0x183414f84489023 0x2042224c50b04aa 0x17e422a88b1030a) (w 0x12dc3d148b18892 0x18242878443101e 0x87c2ff860f08fe 0xa8c2ea87bf0fee))))) (q (q (q (q (w 0x4bc306812b1162 0x112622485f908aa 0x18340a587a104e9 0x203e150850b04aa) (w 0x142c30687a10a51 0x203c30384310942 0xa8422a812f0252 0x1a0a224c4490be6)) (q (w 0x1692407c2a10156 0x22c640780c90186 0x1e6a43ec2a110f9 0x22c4306887d028a) (w 0x2ac2d2487d8542 0x5cc43e88b38152 0x95428e88b10532 0xe04283487d8542))) (q (q (w 0x17e2138c2710296 0x10c06e4381896a 0x17e40db88b1821a 0x142c13a874303c6) (w 0x21c138830103a6 0x21f42ea84490c1a 0x5d413e87970116 0x21e15082550532)) (q (w 0x74c0f1850b0049 0x52400f81b70602 0x9f40b980870b4a 0x95430682990f2e) (w 0x6ca012c2a10892 0x1c2a043c149003e 0x169401b81b3028a 0x11243068291010e)))) (q (q (q (w 0x35a01bc0850542 0x1fe42fc4087821a 0xf42d28149010e 0x2b40428037052a) (w 0x17541508255004a 0x106a012c08b10fa 0x7f40d740378232 0x9628e802482e7)) (q (w 0x32c06686830b49 0x9415082550dce 0x32e28883f0804b 0x183a0bdc17b0ed5) (w 0x1efc2fc821f1022 0x9c63f080250be6 0x11bc304817b0c0d 0x1474103827108ca))) (q (q (w 0x942f9844904aa 0x37c03d85c4840f 0x7c2ea80d70216 0x5e42d280ab0046) (w 0xc1414a820303f6 0x21405682550116 0x183a00fc2070f2e 0x8e2e2837d07a6)) (q (w 0x8a00fc51d003d 0x10c2ff833906a6 0xfa4222821f043a 0xf5c3df81910fee) (w 0x4a409584650c02 0x942f98449025e 0x1444045829f0bf2 0x8e00f82a30baa)))))))) (q (q (q (q (q (q (q (w 0x137c30384a10861 0x171426083d302f6 0x87c10e85ff0c1e 0x4a43df87f70412) (w 0x5ea03dc51f025e 0x11bc30786070982 0x182428f807b08e6 0x17cc224802300f7)) (q (w 0x175414f85f9004a 0x8e301801f0546 0x183c2e283d309c5 0x82410f821d096e) (w 0x4bc09587bf0886 0x1fdc2ff80df8a22 0x942f984491156 0xa8c2ea86030046))) (q (q (w 0x1ec00f829f0bf2 0xa7c15185f90baa 0x942f98449003e 0x8e2888602803f) (w 0xd4c28383d507d9 0x147c03dc4bf0896 0x119430484230046 0x143430184730c1e)) (q (w 0x942f9846f0c0e 0x2202011c2550892 0xe5c1e5417987ae 0xfac20e83d906d6) (w 0x1814206811507ce 0x12d42fc821f043a 0x143c2228443076a 0x22cc0be86010c12)))) (q (q (q (w 0x182c2fd812f0116 0x4a409581910f7e 0xa6401285f30046 0x9da0bdc2a304aa) (w 0x17e418b82cb0a16 0xe020bec109024e 0x38c0be85c5043a 0x95413e82e902f6)) (q (w 0x4ac0c880430f7e 0x942f980230252 0x5ee063851d0546 0x1efc10482fb0641) (w 0xa7c01285f30046 0x7e00f860d0e86 0x183c30483d31069 0x7c2fc821f01be))) (q (q (w 0x17fc3df82090892 0x175402885c50fee 0x4a4095819102f6 0x5f601285f30046) (w 0x1f6c286842300f5 0x37c30786090a3e 0x128400f85f9043e 0x112412a851102fa)) (q (w 0x17543fb85ff0f7e 0x942f9802302f6 0x8e25387da803f 0x22ba00fc01f0c05) (w 0x129c426402588e6 0x118c30386090296 0x1ee22a850b08da 0x37e38b88b31005))))) (q (q (q (q (w 0x1e2c3c3806904dd 0x129c03d84370bfe 0x5ee0a5850b0c1a 0x10ec0b8817701bd) (w 0x183a06fc4230366 0x17ca03dc47100f6 0x1d1a03dc07b08ee 0x2dc146414f829e)) (q (w 0x144c2ea81778c06 0x4b4095801f0bee 0x80e28d853082fb 0x8742db854b00b1) (w 0xd740c887bf097a 0x11944568443088a 0x183c3d48609040f 0x215c1748603004a))) (q (q (w 0xabc15685f30bf2 0xc095817d019e 0x6fc0978129000a 0x5f600f85f70a26) (w 0x14001812b040d 0xe0df812f0252 0xf4c20d811d0b89 0x128401140058772)) (q (w 0x17fc245800509b6 0x4ac22188ad096e 0x5ec3034005825e 0x17cc002845508ae) (w 0x180c05b85d50006 0xa34264817d0c0a 0x4ac00f85f70a26 0x8f44104003825a)))) (q (q (q (w 0x183417183210f02 0x17e2002c17d0a16 0x215c17480050006 0xe00f85f70a26) (w 0x18243d482e910ad 0x7c2fb85130006 0x1a40a580de8007 0x17fc2f986090c0e)) (q (w 0x1ec239845d08d2 0x5f4285860d08aa 0xc82002c0030c1e 0x9410485f905c6) (w 0xc307817d0f7e 0x17dc289885705d2 0xc6a011c005003e 0x100c2fc8115099e))) (q (q (w 0x14a429382cb05c6 0x4bc09484310942 0x1814001860f0a16 0x22cc4344005800a) (w 0x88c0d685c502de 0x45418d82091152 0x181430682cb0e2e 0x2b4001860f02fa)) (q (w 0x52c096812b051a 0x8c2f980050c0e 0xe00f85f70a26 0x22c20186d30c01) (w 0x180c001885d0a56 0x181c01185f30a16 0x22442a84003800a 0xc2fc82e30642)))))) (q (q (q (q (q (w 0x8c2f980050c0e 0x142c306885705d2 0x5f400f85f70a26 0x4b409581768007) (w 0x17dc28980030baa 0xb2c2974003803e 0x135c18d84030942 0x88c1e3811d083a)) (q (w 0x7e2018414800b 0x21a2011c3ab069d 0x11942214025855e 0x143416d889080f7) (w 0x42c06e40df8556 0x4ae1b484148217 0x1e343a182f50ed9 0x96c14a412f908a))) (q (q (w 0x4b4052826882ef 0x180400185f50252 0x4a620187548007 0x1c32096c4030e4d) (w 0x1a41fb417b8596 0x1e920bec0e501c6 0x14743a841ad8986 0x110c103c4b7037f)) (q (w 0x7960f2836484df 0xd3a138c11b0635 0xcc42cb427d8052 0xd9619883948523) (w 0x1e72198c3310841 0x115c404438188ae 0xf2e22b8800872b 0x22421eac2410fd5)))) (q (q (q (w 0x115c3f843d98a1a 0x108614f877287d7 0x2252224c51f09b1 0x146445144cf8a22) (w 0x141e285880c89b3 0x205a2cbc5191115 0xc1422445a588b6 0x119423786b8860b)) (q (w 0x171609c86f28893 0x1756202840b071d 0x17ce20f81390865 0x17d600180950fa5) (w 0x1c522fbc77f108d 0x7bc15c80810062 0xa340c7826904ca 0x58428b82490e42))) (q (q (w 0x75c13245f98006 0x58412485f9031e 0x17e400982688bf3 0x12542fcc8290492) (w 0x58422d81910b4a 0x4f413445fb883e 0x1806001884a8bff 0x14b2301c7d50a4d)) (q (w 0xee41b843ab8756 0x11061ac84408c0b 0x2dc06c4607883e 0x16a635e85a88c13) (w 0xfb4058835d0e25 0xa32305c0030f26 0x5f2306c0b904a2 0x7540a1460f855e))))) (q (q (q (q (w 0x1c362ae81428d07 0x1a4a389c0b70b2d 0x1c5639c86bf08da 0x1c9e28885130c99) (w 0x146c229849d0ed1 0x7b40fa84d48e73 0x1d5604f83e08ea3 0xd8210cc1170431)) (q (w 0xe6420c47698b2a 0xc30c43998836 0x1dae00187b28c33 0x1a299c0030a65) (w 0xc29b40078006 0x1db600187b08a6f 0x14e22a1c0030a85 0xc29f45398006))) (q (q (w 0x15de00185768a7f 0x15ca2bcc0030af1 0xc29e45738006 0x15be001856e8a7b) (w 0x1fca0e2c0030389 0xc37a47738006 0x1e3600188128deb 0xbba2d0c0030b41)) (q (w 0xc11a42ef8006 0x1e4e001882e846b 0x223a1adc00306b5 0xc2aa47978006) (w 0x17f600185fc8aab 0x5a2001c0030abd 0x194a2afc53f0ad6 0x15da3cec65108ae)))) (q (q (q (w 0x10f414c47b18a7e 0x1a9409c861e8f67 0x151e29985468f7f 0xf0c26a47d380b6) (w 0x1dcc1fe88a68fab 0x342e0477389ea 0x1f6e35a800f0016 0x1fae25583cd09b5)) (q (w 0x1e323f8c543071d 0x1fce18b831b05d6 0x14a437183ad0b7d 0x13923fbc2e30a16) (w 0xea41d547f9894e 0x200609c82688757 0x6ba0d6c1ad0a61 0x149a010c1b50042))) (q (q (w 0x1132401c53109ee 0x202628185010906 0x1bc2406c73d08a1 0x7142c146f18a6e) (w 0x160e150873a838b 0xa4c33a816d0e49 0x204628f887a8e4b 0x92428c80b70515)) (q (w 0x114e0ba84529027 0x205e24d85090a51 0x27c05680e50bdd 0x39636987850116) (w 0xe4c21a827d086d 0x14b213ec49f0936 0x1af21c9c49b0806 0x147c3d548218872))))))) (q (q (q (q (q (q (w 0x20be23c844c8f57 0x1274226803f0895 0x142c2944835893e 0x5840c948458936) (w 0x212e14a8656908f 0x95406681810529 0x213c14b40cd896a 0x29434f484d852a)) (q (w 0x14a432b82cb0cb6 0x126c29884f70a3a 0x1a7a427c49d05fe 0xb8c42248578f0a) (w 0x21144278640908b 0x1da62a18768909f 0x1d3a434c4cf0d3d 0x21a23a7c28d09e6))) (q (q (w 0x5d41a98657016e 0x127c355844d0896 0x226c21a4869893a 0x126c0e5887b886e) (w 0xf5c34f487d893e 0x222e049869e9103 0x223e05480ab0b09 0x126c19c833f1041)) (q (w 0x144444083ec9043 0xc6417487a89103 0x19ac10486b5022a 0x73c42781cb048a) (w 0x225608a83189123 0x10442cd48a385d2 0x10da208c5390812 0x7440e786bd0dda)))) (q (q (q (w 0x1eaa376c49f0936 0x22023d5c49f093a 0x114a440c6ab06a6 0x114e24f849d0a3e) (w 0x127c0e881cb0e71 0x7440ce889683a3 0x746448849f093a 0x742395c72b0d3d)) (q (w 0xaa444f41d19102 0x1a7c1eb87d68e73 0x126c15782770116 0x68413d47d78596) (w 0x2dc06b808b04ee 0xb2c18687d70bde 0x1ad213dc84f0cd6 0x213c33588818236))) (q (q (w 0x227e42b86aa9123 0x22c1f3840d0d69 0x1df4348806901c6 0xf5c44f80ad050a) (w 0x22442f782af0d3e 0x82413d831b0212 0x147432b86ab0a02 0x13dc376884f0cd6)) (q (w 0x17ba448c1d10d86 0xc6418a87d7021a 0x1aac28082091122 0x2246427866b09ee) (w 0x59c29c83df07e1 0x15cc2878681051a 0xa143cb489f8922 0x4ec09e889f0176))))) (q (q (q (q (w 0xc54132826705d6 0x143c10486810922 0x74436182491056 0x14e244fc84f0cd6) (w 0x1b4c1f2801b0126 0x14bc1eb840309b2 0xb4c16685730d3e 0x126c248889f0596)) (q (w 0x1b0c124882b0d02 0x229e427866b03a2 0x99416581790d3d 0x10dc21a81310672) (w 0x190412488a70d7a 0x147435586571122 0x5e624f849b09ee 0xf5c21a81290a5d))) (q (q (w 0x126c165869f0a12 0x9244254129893e 0x4c40d08265048e 0x68428484368343) (w 0x126c094831505d2 0x19ac0bc8209093e 0x19aa094c6ab109e 0x1c6a0d0c84f05aa)) (q (w 0x8fc26d85d30772 0x213c335849b093a 0x14e405385fe8e37 0x92441585731097) (w 0x32c32b83cb0172 0x19ac34084910e72 0xf5c0e886c3109e 0x15cc05c884a8197)))) (q (q (q (w 0x924415828b09b2 0xf5c06583070cae 0xb4c16685ef0d3e 0x124418c83150236) (w 0x1b0c28782090d02 0x1ad4427866b03a2 0x195c39c85ee8197 0x68418d889f0236)) (q (w 0x1aac35a80cb05d2 0x19ac10481290d7a 0x5242c240cb909e 0x45418d40c18182) (w 0x213c33582090253 0x143437643cb8d6a 0x142c32044d98d7a 0x95404482988ddb))) (q (q (w 0x1b442f740898542 0x35a13dc7d704f6 0xbac1868573027e 0xabc2f780b70516) (w 0x124409881dd0366 0x1ad209fc641030a 0x1ce618682998836 0xabc071826d0365)) (q (w 0x42405680b70bde 0x19ac10483190516 0x195c13d8247109e 0x744361850f0112) (w 0x190435583cb0dda 0xfb2136c1790196 0xdf42bf835307ba 0x1ce42bb83b90766)))))) (q (q (q (q (q (w 0xe740f0826d05d6 0x4fc21984310672 0x20ac20f86810922 0x22432b827b048e) (w 0x136422b83cb0dda 0x19040e886c30a1e 0x213c33581790196 0x17c2c247d78d56)) (q (w 0x9643eb81a70ef6 0xb2c044865704f6 0x5e435583cb0dda 0x17ba3ebc0cb0c82) (w 0x1614045805d0c12 0x69c0d1877b04e6 0xecc41941a38086 0x1ce40f084cb0ade))) (q (q (w 0x4fc136843105d6 0x1f5c34884410346 0x9ec12382591056 0xb2c37680890cae) (w 0x19ac24886ab0796 0x115c20f8179109e 0x143c065864109b2 0x10c2044c1d10d86)) (q (w 0xa52065c1dd03c2 0x9343b5413f89f6 0xcfc2f941798496 0x190443e86bd0d3e) (w 0x74436184fb04aa 0x14dc05f41a38c52 0xba4056829c834f 0x15418c80db0346)))) (q (q (q (w 0x119428e82090236 0x2240e886c30c52 0xa7212cc84f0cd6 0x17bc18380c70346) (w 0x224314846504b2 0x68e28e81d10d86 0x111429b8359017d 0xa1c14484f104a2)) (q (w 0x744361868105d2 0xd640e440bf8cae 0x195c0b086ab0393 0x119428781a304a3) (w 0x1ad40e886c30c52 0x151c02c41a38112 0xa1c08d80bb04b3 0x2ec3ba426d8632))) (q (q (w 0x77418d427b86be 0x14e412c85730236 0x9b417582ed04f6 0x1a0424886ab0c1a) (w 0x1b0c28780750412 0x54427866b03a2 0x1a441e984da80eb 0x91424d849d0346)) (q (w 0x72c42780890486 0x13c05f4089839e 0x195c0b088470092 0x1b0c2878209060e) (w 0x1474128404983a2 0xc62027c49d0a62 0xba402480bf8236 0x19ac104850f009e))))) (q (q (q (q (w 0x11540e886c3109e 0x1d40c740498112 0x1d632b8161108e 0x72c12182090a3a) (w 0x6140e886c3039e 0xc1c03a41a3909e 0x90c02481a30a62 0x73c24e81cb030a)) (q (w 0x744361884f0412 0x228a024c08908aa 0x1d6427866b0412 0x9d40d1c2cb0251) (w 0x1aac32b88a70c82 0x14c427b85010a3a 0x127424486bd00ea 0x18a40d481a50412))) (q (q (w 0x213c33580890092 0x195c1ac872a80eb 0x1274298851d0d56 0x12320d2c1d10d86) (w 0x4742e9823f102e 0xba418a83190596 0x82403a8691034a 0x18a40e8884f0cd6)) (q (w 0x19aa024c0890092 0xb2c40b4075822a 0x213c3358209062a 0x12602486b48113) (w 0x69634884850d79 0xe601c819b0301 0x126c0ce8197086d 0x16da0cdc049093e)))) (q (q (q (w 0x66a0d4c4bd0af2 0x91211fc6290a12 0x73c0e5819d090a 0x9f2121c049109e) (w 0xba402742518a12 0x1240ce86290112 0x1b0c287869108c6 0x10da044c25103a2)) (q (w 0x136428686290e22 0x564104849f0936 0x21f2128c4270092 0x90c12885090336) (w 0x119411f40898112 0x2260e886c30112 0x135c36483930e35 0x22435e84570412))) (q (q (w 0xee435a81d10d86 0x16b425d86f48337 0x4a211fc6810922 0x19ac35a82090342) (w 0x45435a41a1909e 0x946427866b0487 0x32c15c8405047d 0x94418d8319083a)) (q (w 0x2084348837d0772 0xfac219839d0672 0x1a7c0e780390412 0x143c3cc83b5083e) (w 0x1ad422b838106a6 0x22435e884f0cd6 0x6740ac81d10d86 0xdf211fc049032e))))))))) (q (q (q (q (q (q (q (q (w 0xe419c842d0336 0x1af41c08353039e 0x5640e886c30112 0x1aaa01cc049033a) (w 0x8fc34f80390746 0x68432082730116 0xe60248199032e 0x2154201850b0a5d)) (q (w 0x9cc04580390d22 0x22435e869f0936 0x65c0cc81a10c82 0x1ad410481a30092) (w 0x1d201cc84f0cd6 0xae40d44075909e 0x1d418d831903ee 0x9140c784c9026a))) (q (q (w 0x73c0e580390c52 0x1e641da82090922 0x1ad422b83810a1e 0x22435e884f0cd6) (w 0x1240ac81d10d86 0x1260f986f48073 0xd6422f80d507dd 0xbfc10140758786)) (q (w 0x1b520cbc49d0113 0x12740df41998596 0x67605b84e68337 0x137424586910d56) (w 0x1b0c01c849b093a 0x6860cd8657032e 0x46406d80b71029 0x68e1e985d300a2)))) (q (q (q (w 0x68c34882ff009d 0xe426e845509c2 0x18a4287849b093a 0x1b0c0cd86570342) (w 0x15ca0cbc6b5032e 0x5641ca41a1846a 0x33614f80cc8347 0x1b242f781970cd5)) (q (w 0x27c19f870e832f 0x4d410981948353 0x58c1af83808397 0xee44408298839f) (w 0xe424d849d09c2 0x65e2f781970d92 0xefc19e83a10839 0x8fe05b829a83a3))) (q (q (w 0xba40b082030d85 0x2dc24e86d10b2e 0x122122c6ab0cae 0x1a7c169846b080a) (w 0x142428586bd0c82 0xef416582b90a5e 0x106c18d83990806 0x126c248811b0832)) (q (w 0x1ad431485ef0d02 0x66c1224049832e 0x18a42f780490cd6 0x1e1406886d28093) (w 0x94617f8320848b 0x195c15a82490332 0xe442286410336 0x2d42a141998bde))))) (q (q (q (q (w 0x664335426d8162 0x17bc02480bf0333 0x87c0cc40498d6a 0x1260cb86290092) (w 0x115422e87ab0d85 0x14b20ccc049032e 0x2dc3c2427d8596 0xcf605b88568533)) (q (w 0x3521bec48310d1 0xd4c34883ef0786 0x12428f845306fa 0x65c35a85ef0332) (w 0x66619c83a281ab 0x14e41a9809d06f6 0x166c1f680b1016a 0x10141eb829b07f2))) (q (q (w 0x17bc35a86810922 0x10641cc869f0d56 0x174c03383bd0772 0xf0c3488049078e) (w 0x65c2f7811b0836 0x17ba024c50f0d6a 0x66c3354197867a 0x195c06a86c30092)) (q (w 0x14c2024c6ab032e 0x35628e849d060e 0x2dc017802d0e9d 0xf04207841c832f) (w 0xcf615686fc8337 0xf4c20d811d0ba5 0xdee26f86b50772 0x4842e9821d0cf1)))) (q (q (q (w 0xdea1bec0490212 0xe424d849d0916 0x4cc4458002877f 0x196c13280190272) (w 0x92428886810922 0x1ad408a86788007 0x1016314821f0797 0xcd622588350669)) (q (w 0xc6c16588190a5d 0x142c35a849b0486 0x1072207c21f0c82 0x149c1dc8403022a) (w 0x142c20786c909c2 0x190401c849b093a 0x101c37a440f8d6a 0x124420d8419077a))) (q (q (w 0xbac35a819b0d02 0xc6c18b81ef0436 0x9ca222c0d50cae 0x1bc44780250182) (w 0x100c20e83b900fa 0x90c22282cb0a5e 0x174c157812100c6 0x142c20780050c52)) (q (w 0x190402480390936 0x1633586c90d6a 0xee420182430839 0x127428584e10a4e) (w 0x1435a80390936 0x1352002c6410cd6 0x2114002406383ee 0xbb400140058c82)))))) (q (q (q (q (q (w 0x35432b831505d6 0x10140024003800a 0x14e2037c6c90cd6 0x1f630685970176) (w 0x15ca037c84f00dd 0x61c03e872105d6 0xc09b81330416 0x1444340849104ca)) (q (w 0x1406a86570492 0x13841bc83f68007 0x1a7c1c980e509ba 0xacc1be80030596) (w 0xe424d849d0cd6 0x354002862904be 0x4e40d2400380de 0xb2c3618265009e))) (q (q (w 0x48c3dd820309ba 0xe424d849d05fe 0x18a412485110092 0x1bc06a8657000a) (w 0xa1442b40038006 0xf2a027c0d50cae 0x13c03e85730436 0x1a0424882eb05da)) (q (w 0x99c13280190a22 0x1406a86570492 0xcd2027c6b510ea 0x127c24e84810a36) (w 0x75408e822480df 0x14dc18a83170af6 0x59c27380b9050a 0x1bc361882b0392)))) (q (q (q (w 0x13c36483bf0d22 0x1a0413382650032 0x35432b82490a22 0x1ad40018185000a) (w 0x1bf2002c00505aa 0x19ac15880490072 0xe0018049000a 0x110a002c16704f5)) (q (w 0x99200cc1f303ee 0x92418a8721030e 0xe00186aa8093 0x4e420f85f90321) (w 0x21842798728809f 0x13bc131843280df 0x1a4203ec73110aa 0x11cc23b86c906f6))) (q (q (w 0xe424d849d0c52 0x1b22060c00308aa 0xee426c84df08d2 0x1034037841d0c82) (w 0xe424d849d022a 0x30435a800308aa 0xe605385388007 0xe00188450cd5)) (q (w 0x1ad41eb87290c81 0xe34f86ab0006 0xd84060c3b509a9 0x2d429b8591114a) (w 0xf5c14d83ed0162 0x11405a80d881ab 0xbc01a819281cb 0x10242be402f86c2))))) (q (q (q (q (w 0xf5c1f6802f0b22 0xec406040358f7a 0xd61eb83ed006a 0x3520d2c10d0fdd) (w 0x3561eb83ed065a 0x302112c01d0329 0x150c2ca802f114a 0x14443c283ed0066)) (q (w 0x3d418a402f87ae 0x88c06a40c18632 0x5c29b854900b6 0x3741f480b1016a) (w 0x175c086809901ae 0x16e1eb85110c2e 0x142c08686ff0635 0x3561eb83e70806))) (q (q (w 0x12640e1857109e9 0x70e1fe84f481eb 0x90e00380f50c15 0x43420480d70162) (w 0x97c288841f039e 0xd141f3839b0656 0x90a131c3d707d2 0x98c358424387ae)) (q (w 0x9ee1fc837e84c7 0x9ea159c10d01b9 0x9ee06783531162 0xb3c18b82bd01fd) (w 0x63403587e30aee 0x14fc29980dd0a9a 0xfcc05880b5021a 0xcac19c851104f6)))) (q (q (q (w 0xfa41a283e70736 0x82c109821d07ae 0x35410f86b708fe 0xcfc344406b84c6) (w 0x1ae03583d707d2 0x1ac06ac3d70a69 0x2c405a824280d7 0x1444086840901ae)) (q (w 0xf9c1f4839b0656 0xfb207fc41f07ae 0xf5c1f4833904f6 0x1444312861b08fe) (w 0xd1419f825f01fe 0x82e03583d707d2 0xf5c1f4834501fd 0x33c105862b00b6))) (q (q (w 0xf5c1f4833f04be 0xc1c3d4405b80d6 0x3fe24b80f480d7 0x1fc202dc09900b5) (w 0x5842d2860d092a 0x16e14c805a8417 0x198a109c7fb110d 0x1034121c50b0dbe)) (q (w 0xf5c1f3840300b6 0x6540f6816a80b7 0x26402d42638322 0x50c0dd825280b7) (w 0x15841fe826309ea 0x1541aa835b0ace 0x180429b853f06ca 0x2d405880b704da))))))) (q (q (q (q (q (q (w 0x1561cd83ed065a 0x64423d8159089d 0xd0400b801d0cba 0x199c28f842300aa) (w 0x19941eb83ed06a6 0x94e05b86450cd2 0x180400b801d0425 0x191412a825306b2)) (q (w 0x2c405b80ad04be 0xfb41968785016a 0xf9c1f4839b0a22 0x694300421387ae) (w 0x152129c32d06b2 0x2c405b800701fe 0x6941f6832d016a 0xf5c1f6825f04a6))) (q (q (w 0x84c1cd80b50162 0xf5c28883e707d2 0x6e40b540558f0a 0x98c34181430326) (w 0x774178831281ff 0x1a0c0a181bb0372 0x16c04c805482d7 0xf5c3ff83e680ab)) (q (w 0x1b1a02ac0550132 0x82419241a589a2 0x94e2cf84f48427 0x14fc2b3856101fd) (w 0x1a0c0c8427b8a6e 0x1da42b08161108e 0x1a0c0c942bd8a7e 0xdac30042f18322)))) (q (q (q (w 0x2c405a82b3002e 0x16c288878507da 0xf9c1f4839b0c2e 0x37202dc05507ae) (w 0x1b8c30a42b3802e 0xf5c1f3840300b6 0x18e202ac09900aa 0x182c01a405b813e)) (q (w 0x128c2bb8409041e 0x9ac24981e10496 0x18e43aa81390e8a 0x14fc13685af067e) (w 0x14441f6832d0162 0xfa41cd8785016a 0xd6a01ac3d707ce 0x18041aa84090d66))) (q (q (w 0xfb419680b1006a 0xe6c3c280b50a22 0x2641eb83e707d2 0x18e407c826a806b) (w 0xa7628e829c866b 0xf9c1f4801d0669 0xf5c01a809d0fde 0xec420d403580aa)) (q (w 0x18fc068826d071e 0xfb419680d5013a 0xcd63c283d70a22 0x1f1c19a83430e95) (w 0xf5c3c280d501a2 0x105c1cb8600866b 0xd641ae85d507ca 0x159c2b0833501fe))))) (q (q (q (q (w 0x34c13685370a7e 0x18fc06a809d01a2 0x1e1405a80b1016e 0xf5c28883ed065a) (w 0xd402a83d70e52 0x18443ad8621006b 0x109201ac03500aa 0x1e6202ac51b098a)) (q (w 0x1f7c25e83eb030e 0x1c64327409d843e 0xafc04e831481a3 0x13d43b981c1059e) (w 0x20c1b0841f0cc6 0x15f42a185930b62 0x20a4288838f0b36 0xd1401983e70736))) (q (q (w 0x2761eb83e9067e 0x1adc37088230e2d 0x198c358851b10e6 0x2741d883b506ba) (w 0x100c28883ed0f0a 0xc1eb83e70812 0x1fdc2ec409d8c72 0x274371863881a7)) (q (w 0x2761eb83e70806 0x1c07a820b0ed1 0xe3424b84f50106 0xcfc04e84990716) (w 0xfa41cd8829068a 0x14441f6803307ce 0x3fa003c78507ae 0x15d42cd855d0ad2)))) (q (q (q (w 0x13d414182f0813b 0x15742b680fe81eb 0x1622198c33106ca 0xcd61cd835d0812) (w 0x148c0b581c10f89 0x16427a821d0222 0xd8407f82910712 0x162c04183d7066a)) (q (w 0x20a401986010172 0x161c2c785650b02 0xd242c6854b0ac6 0xff404e40598736) (w 0x9ec041833109ea 0x15841fe80f48107 0x150c29f838f06ca 0xdac1ac80830172))) (q (q (w 0xf5c331805906aa 0x166019839b1052 0x20e31d86470c85 0x20a42cd85530179) (w 0x15ac2a080bc813b 0x102404e835d04c6 0x11ec44c409d8066 0x1abc34486b10d6e)) (q (w 0x198c10f809d02c2 0x740ca819102b2 0x1640008341002e 0xfb41a9839b0f0a) (w 0x63a02cc3d70a22 0xd543f8409d8286 0x1641f440bd8682 0xd400383d707ce)))))) (q (q (q (q (q (w 0x100c121863880b3 0xf9c02c830b01eb 0x87c3de405987ae 0x3fc32386c681ff) (w 0xf5c1f3840301ff 0x16431f86bb0ffa 0xf5c1f38403000e 0xd740ae86f4800f)) (q (w 0x576442857280b3 0x5ae2b98135031d 0xa2427581870861 0xc3c188824f0586) (w 0xaec27a41c18f1a 0xa0c2148577062a 0x64c0ca815b050a 0x7060e584a30382))) (q (q (w 0x1a0e5c2a70f85 0x1e1eb83e7081a 0xa5c17982f703a5 0x28c20842438006) (w 0xc3e009880684f7 0x20441480a30de1 0xf5c28883ed0066 0x125c27a43118f0a)) (q (w 0x11fc44c43318932 0x4d41ae8364866b 0x63c27a827b0ae6 0xa04142859f0662) (w 0xf5c18982eb05da 0x150c20480fd01ee 0x204051853f0a72 0x1acc3f943418066)))) (q (q (q (w 0x28c29f80fd01ee 0xf5c1f680330102 0xc4428888290f0a 0xd6e00380350cc6) (w 0x9aa106c20d0ae5 0x98a1b0c13303ae 0x9621b2c36b06b2 0xdee0ca837980f2)) (q (w 0x15cc02c856904c5 0x108c44b42638322 0x1bc21bec479097e 0x14740e543899052) (w 0x180420480bc871b 0xe6c41481370272 0x63c02c802e871f 0x128c2b9820f0812))) (q (q (w 0xd9430083e10196 0x14e429b85af0ace 0xf9c1f4839b0a86 0xf5c28883ed0066) (w 0x92c278826b0f0a 0x1024131402f84d2 0x6440ca836103da 0x9a4125802f002e)) (q (w 0xfa41cd8829071e 0x14441f6803307ce 0xa42017c78507ae 0x1661aa83590afe) (w 0xd5402c857f04a5 0x148c14884f480b3 0x16242c3858b06ba 0x102416880590692))))) (q (q (q (q (w 0x93413482670272 0xe6c414802f0002 0x14441f683e707d2 0x3fc334402f87ae) (w 0x147412386bb0396 0x17b432a833107c2 0xf9c201802f0926 0x14440038785015a)) (q (w 0x1e8a017c03507ae 0xc38540598006 0x64610a820c81ff 0x64a0e5c4eb0585) (w 0x2041c441ed86f2 0xbc01a8310841b 0x7b641481ec805f 0x70a10ac52109e9))) (q (q (w 0x4e41cd80bd0522 0xcc437983e707d2 0xd6428883d70492 0xfa41cd860084a7) (w 0x5843cb426387ce 0xff415d859c8587 0x29c09b86f28577 0x17141298262826f)) (q (w 0x94e09b853f07ae 0x94a1b0c82906f5 0x2ec05c8829014a 0xf94198827a84a7) (w 0x6540c7836b0506 0x18fc19e866886cb 0x202c13d43798bda 0x4021bdc33f0e62)))) (q (q (q (w 0xaf407582590222 0xf943008383070a 0x15641eb85110682 0x20a405d80b90a72) (w 0x38c156863881d7 0xe2633180d3070b 0x18041cb81ed0212 0x9ec0b0804307ca)) (q (w 0x2b43b482bd00da 0x22c1eb851107da 0x2ec05c85390a9e 0xc4a1c7c8290f0a) (w 0x13b4140840101e2 0x852078c2c30222 0x44625d8573049e 0x65421680f507c9))) (q (q (w 0x3d641483d704b2 0x1e607d80f700f1 0x22c05680350711 0x14441f68253000e) (w 0x10c1eb802f0f0a 0x1da425e85a4842b 0x13d2161c5430b6e 0x61c2148289057e)) (q (w 0xcf431c4187849e 0x94c15fc5e70cc6 0x1e141eb851107da 0xe12189c035005e) (w 0x7c416143858246 0xb0408043898ed2 0xa0c18a84f5023e 0xda41788077050a)))))))) (q (q (q (q (q (q (q (w 0x1b413d83e506d6 0x7740ef81b9037a 0x15642a783650286 0x14fc2b085390ab6) (w 0x148405e406d9052 0xa0c19884f50f1a 0xf941b5833b05e2 0x1b42b0830b06b6)) (q (w 0x20a429f83590522 0xfb4129800706aa 0xbc3c280b90176 0x1de28883d7006a) (w 0x75c0ec811f0201 0xb0429085730322 0xbc40ad828309ea 0xf941b5833b017a))) (q (q (w 0x82403b837904f6 0xd541ac829100da 0x14441f68253000e 0x14e42ad855907ae) (w 0x20a405c853f0ac2 0xbc3c280bb006a 0xe7c0ee80ea80db 0x18040c783310ae6)) (q (w 0xa1414082ed05d6 0x14441a080c107ca 0x2ec05c853907ae 0x6e404e40779052) (w 0xe7c3b4838f02c2 0xfb43008383070e 0x14fc2b083d70a22 0x1e1405d88290172)))) (q (q (q (w 0x2f63fe863e813b 0x50c27a81bb0b39 0x7b41b082910506 0x9ec1d883b706ba) (w 0x3ec20480f7017a 0x1dc04e83e50806 0x150c1eb851107da 0x20a405c853f0ac2)) (q (w 0x180203bc7850176 0xd6c15e83e50706 0x20a4185821d04b2 0x1b403b80bb0172) (w 0x14441f68253000e 0xd4017878507ae 0x1b403b8209057e 0xfb41298007006a))) (q (q (w 0xbc3c283d70a22 0xf5c1aa837a80db 0x13b4077840080ef 0x7dc0fc828903da) (w 0x150c2d182c30792 0x20a43b485a502c2 0x3c410a81090222 0x63c24a8259026a)) (q (w 0x169420f88470416 0x1dc29c876902c2 0xd441480b90176 0xfb4129800707c6) (w 0xbc3c283d70a22 0x5aa04ec06d0686 0x30414282ed05d6 0x65409887f4817b))))) (q (q (q (q (w 0xe1431c8043055a 0xe2c05e866301a6 0x14e404580ad013a 0xfb4129800700da) (w 0x2e405d83d70a22 0xd4414802f0f0a 0x15cc0e5842e813b 0xa14141813501ea)) (q (w 0x1e40f6836102b6 0xd0413d83b1076e 0x3f407d80f301ee 0x14e404e83e51016) (w 0x94c003806d00ee 0x2ec1eb851107da 0x20a401787850172 0x61c1f54079806a))) (q (q (w 0x85c24a84cd0ae6 0x1da41c485a503e2 0x3b40e0409d8a72 0x96417582cf062e) (w 0x14fc10e821f0f1a 0xc4c41485430b5e 0x1dc1a1809d0716 0xfb4129800700da)) (q (w 0x2e405d83d70a22 0xd4414802f0f0a 0xafa03bc0790412 0x202c07e80f70fe6) (w 0x1e4104807707ca 0x94c003806d0a7e 0x2ec1eb851107da 0x20a401787850172)))) (q (q (q (w 0x94c00380a3006a 0x1444017878507da 0x191c336402f87ae 0x1d6c017406d8cca) (w 0x1e6206802e80ef 0x832051c1150831 0x96205ec0330036 0xe5c15e84170226)) (q (w 0x4ac41486010706 0xfb400d8033017a 0x14443c2808107ca 0x1c017803507ae) (w 0x1ea205ec07900ee 0x27442340c185fe 0x44c1d888a504b2 0x16541888419082a))) (q (q (w 0x1cc41f283450a86 0xbc01a882900f2 0x1dc0038081017a 0xf5c28883ed0066) (w 0x10c0c940078f0a 0x4cc16c826a805f 0x1e605c83f280ef 0x146c21184bf105d)) (q (w 0x2f60b08446813b 0x179a075c0c90b81 0x12c40a940d181a2 0x3be00182f481db) (w 0x1662078c00303a5 0xc3a140f38006 0x3de001876481eb 0x1d9a07dc0030841)))))) (q (q (q (q (q (w 0xc3d241018006 0x47e00187168223 0x1e6a095c0030f41 0xc33a41358006) (w 0x2e001800a8287 0x8aa0a9c0030eed 0xc006416b8006 0x3e001800e801b)) (q (w 0x1d8a0c3c0030a0d 0xc40e41918006 0x4be001812e8327 0x206a0dcc003103d) (w 0xc18e41bb8006 0x70600181e8837b 0x20320e5c0030aa1 0xc39e41d38006))) (q (q (w 0x6b600181ac83af 0x3da001c0030e49 0x44c20e41d98246 0x1e0c2800683bf) (w 0x63a0f4c0c301d5 0x179a0f6c1310412 0x34431c41f18246 0x7e6176857681a3)) (q (w 0x82e005800f0b75 0x2c007800d0b79 0x1c01a85d6842b 0x85e1838892806b) (w 0xc9c19182db0395 0x17740f8822b85fe 0x143442441f18dd6 0xca411880ee84a7)))) (q (q (q (w 0xc1c00142598646 0x155a140c0c704f7 0xb740e54285814a 0xa2609186fd04b2) (w 0x6e437b42918562 0x3bc0e583268373 0x96612c82e505ba 0x72a0dcc2e30371)) (q (w 0xaf6194832305e6 0xb7408881cb0f5d 0x1ca42ab42bd857a 0x96c08182c8857f) (w 0x94a001c00301e2 0xd2081c14b0912 0x176a129c2a30542 0x11f443842a38132))) (q (q (w 0x16e02d85e68583 0xb0e24384a70871 0x10ca164c4af0b7d 0xc0c07842db883e) (w 0x183c31042f18612 0x14340a582c085eb 0x5240f481348613 0x8cc0784149828a)) (q (w 0x122c0d881e98452 0xc4614886628363 0xc4e286814b0b05 0x1912069c0d30bb9) (w 0xffa18ac2530556 0x914378431d896a 0xfb420c801b0066 0x1b4c04083e50fba))))) (q (q (q (q (w 0x91628883d70f0a 0xc5431682a50c5d 0x9162068244862b 0xc8411382310005) (w 0x29c106400385f6 0x8361238886814f 0xa641eb872901a5 0x5f2118c2451072)) (q (w 0x1b4c04584190212 0x228408985c682fb 0x185420c82bf0246 0x10341eb83e70116) (w 0x8c40038785015a 0x1e14056817c848b 0x10a415d84f482fb 0xa140be42bb8a86))) (q (q (w 0x47a0bec0070da6 0x1fac29484e503fe 0xa1628584ab079a 0x47c0f484c309c1) (w 0x149c29483a505be 0x8c215fc50b0956 0x5f6206824502fa 0x9a413385ff0575)) (q (w 0x1cc020423187d2 0x5d441d404182de 0x1ce28e83070dca 0x5f2122c1e70a59) (w 0x95418e417d9072 0x2b425a85dd015a 0xc543c2864f0c72 0x176215dc03502fa)))) (q (q (q (w 0xd415d829903e2 0x188201ac17d000e 0x48c11541f1800e 0x7c400385570cc6) (w 0x5f431c817d006a 0x193c12a86e6806b 0x18e40be8785015a 0x94c32741f182fa)) (q (w 0x7c60be81f10c72 0x5f40f882990bcd 0x524173827484a7 0x142c1578255026a) (w 0x1adc15f87da826b 0xbac3e785728577 0xaec111867d05da 0x9429c81090b9e))) (q (q (w 0xf94045801b05ea 0x193c05c80bb07ce 0x18843c280ad026a 0x94c414800707ae) (w 0x5f431c817d006a 0x9e404280ea862b 0x9540a48135101e 0x14e2042c50b055e)) (q (w 0xfa42b986af068a 0xb2c07e82d710ba 0x88c17682eb0636 0xaec08485cf0cfa) (w 0x20a41eb82f5004a 0x1c31080850c9e 0x3ae08f86e0804b 0x2ac2e0805d0082))))))) (q (q (q (q (q (w 0xfb41a980250152 0x1e1405680b90176 0xf5c31080850c9e 0x9620180070a22) (w 0x94a020c35307d9 0xc540be8035004a 0x99a012c17d0c72 0x1b9c12384fb0dfe)) (q (w 0x1c3108663054a 0xd61eb88510806 0xd64042c01d04c5 0x91c35882690462) (w 0x144437286e702ea 0x2a61eb83e90cee 0xa7435782470461 0x2ae33b819f0912))) (q (q (w 0x19c06e81170b9d 0xce4055837f0086 0x18c4357406787d2 0x1a241ac833f0d62) (w 0xc1c01a80a900ce 0x2c41f483ed06a6 0x1e1432780ad016a 0x179c02d88510532)) (q (w 0x97c28883d707f2 0x5f40038621004a 0x1c1888620806b 0x19e06780a680b7) (w 0x13ec3ed84b30a5d 0x19dc2aa86e70596 0xaa4056827b019e 0x212054c4030c9e)))) (q (q (q (w 0xfa41f382690462 0xf9c05483e8810b 0x14441f6803300ce 0x1e14003862107ae) (w 0x19e012817d006a 0x2a6169813b04c9 0xd402d886300cd 0x29a012c02502fa)) (q (w 0x8cc26e4035813e 0x82a02dc481097e 0xbcc0784067801a 0x2ae25d84d4814f) (w 0xc6207ec2551021 0x29a08bc2ed0422 0x52c43840a785ee 0x840ab81ae826b))) (q (q (w 0x4ee0ee81408043 0x5640ba84430d81 0x1aea0a0c497092a 0x1104360833f0612) (w 0x189c24b84950a22 0x52619c8007004a 0xfa435d808b0f11 0x143435d41579016)) (q (w 0x4d20abc80b02ae 0x120c1a286bb0a16 0x524360868f0ed2 0xfb40ab84430672) (w 0x2ec27a82470506 0x14441eb87850172 0x125c24a838b0932 0xa642f682af0cfe))))) (q (q (q (q (w 0x94313863f03e2 0x2b444340b9800e 0x1e120abc0d70293 0x92432a81410292) (w 0x14441eb84f5048e 0x9431384970932 0x179a003c0b9000e 0x51c3a340258132)) (q (w 0x129c24384368173 0x1e1c3a380f08283 0x6dc0fd811f07b2 0x1a424481498366) (w 0x52c0a4417d8296 0x10dc01380228293 0x140413c80238876 0x514078402789fa))) (q (q (w 0x67e13b827304ae 0x7c6254834b0871 0x8a105c3ad0825 0x362011c8650f0e) (w 0x13f421d40d9808e 0x7ec0c1421189ee 0x94e21483e88463 0xaa413d81c700e5)) (q (w 0x98e244836280e7 0x5020fcc2eb03f1 0x1cc37381470a06 0x1ce28480c70502) (w 0xaf2132c01504d5 0x99a001c2a50006 0x219c07742738e02 0x46608c886e84f7)))) (q (q (q (w 0x54c19382dd02d5 0x21320a9c2f9024a 0x1862140c2950a76 0x5ec1f0407780ee) (w 0x1454220417b84d6 0xa7625680ee8507 0xaee3d484ad01fd 0x226c1a782e50755)) (q (w 0x11e421a84370052 0xa62118509094e 0x10ea179c1fb08a1 0x3b6284843501da) (w 0x12fc3d4829d09b9 0x54421d429d8376 0xeac1a742f5869a 0x14a20a8c15105ef))) (w 0x80c26281110592 0x17a4284886701de 0x17ac14e85f108d2 0x164c00708aa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,106115490046121),(2,4353900032387388465159),(3,6980034645),(5,1671301),(6,1671303),(7,1671315),(8,810728206269186100),(12,4353900032388126728239),(15,14831853648),(16,574473093789347045242760929446),(17,40546159957504972716079358812433490084),(18,83569326858261),(19,611616132442295032659236528292),(20,72846304058977740373000360),(23,617050326775963686),(24,4353900032388126400519),(26,3136189716049103593478),(27,53331682861073),(28,119989023840511190087385094),(32,109409326522450),(36,35665710034617308832768041),(38,328780366661976069),(39,262474724200294771623815618598),(42,1892527),(44,15973408940),(45,1085497268071932073),(49,4169432579004298559535),(51,13691699254),(53,16175128759),(54,990897478654787648),(55,53332018733109),(56,7674638264415596716168),(57,1031425482019905689),(58,4169428084752130842649),(59,262463237818372264576912883718),(60,4353823459647710224403),(61,4353927053985890770982),(62,257522056942888122233301475381),(65,990890881585020980),(66,19607837145687749060081554063139946502),(67,35735805804564),(68,15973802177),(78,132506655170726),(81,6510313537),(83,106115691372716),(84,454899300049502253),(85,4169432591649823129647),(92,1044961022799356073),(94,35667370430758767548620841),(95,436884902143983641),(96,16175128769),(98,84122774044756),(101,468429893160902701),(102,609136019684333933426464112808),(104,52780182437912),(105,83567179104280),(106,53332153114644),(108,328776518169952263),(111,1031430430090764457),(114,391835709247488007),(117,14765433006),(118,70126147164355531113824388),(119,12953575596),(120,12483674284),(121,8523251547150365327510),(122,106115557138606),(123,1031430429889437856),(125,1085473625350774944),(126,8523224525002711048342),(127,12819292332),(128,106115490054289),(129,69218419646861845674139796),(133,13745237663752),(136,12953559214),(139,508942495712141344),(140,436871705521192977),(143,12685058222),(148,53330676514864),(149,103916198355125),(150,121501739794485),(151,1085473625417883808),(154,73753035326200002047811753),(155,382836208453361669),(157,10773348932546904498180),(159,9076901570639759335590),(160,9003096601389706846372),(161,828762948696899734),(164,8560320675683117637768),(167,1044961022799421613),(168,8449509613998962024613),(169,106115221610641),(170,73752887558569537844977832),(171,6752310062972980633620),(174,262474118076966323544475885574),(175,4353679326865501896711),(180,10847144907794660253702),(181,106115355779217),(185,70124745022643199228035236),(187,9076653871010986516646),(188,2150190453584401461496005454520324),(189,66494757456464638369890324),(190,8449514110451293954201),(195,132503634878638),(196,35665341045682192544612361),(200,106115221594257),(201,132504104681649),(203,4353823444801282973703),(204,108307734503444),(205,62128917159968),(206,463918595274367001),(207,73751411801025943365296276),(208,2150098843603716468584700197396484),(209,91816603738213),(210,8854932610720404930640),(211,25994340200031293565616132),(212,3726625148993857298457),(214,1108018012437856445),(216,72845197060661489580671112),(220,1085473625417883817),(221,132506654875825),(222,106115221610656),(223,15973490871),(224,134155184103598),(225,4353873005292334759986),(226,3910993502292410744876),(228,4353900032387388612646),(229,106115355779241),(231,463926292795170823),(232,31435797993689342836023328),(233,71939646596761015184359593),(235,1040433780048076967),(236,1031430429889437849),(239,53332488618001),(242,1080994217999302833),(244,132503634845865),(246,797227850733527078),(248,8892375604549394178212),(252,14905446628856175190060),(257,15973802174),(259,12953509999),(261,1941725),(262,100616455241779),(264,1112516666678870180),(265,869299194304921649),(266,15436709990),(267,1040432681274720422),(268,292766964148019217),(272,1080943081043664937),(274,3837233542096905895941),(277,869295895300350112),(280,1035927981732978822),(282,14647012062339038109700),(287,531472590490230809),(289,74356059178275094828253334),(290,129757137445029),(296,106115490054320),(297,3726688205987186515988),(300,106115221495968),(305,1040457421494231175),(306,270245116042616837),(310,15089828501747556081668),(311,58337422836218772922843174),(312,436884902009765913),(313,1098929439926272020),(317,15369511103),(318,15839494205),(320,4990042273254063605149242020479144),(321,4058752127208774099017),(322,1085495067304075445),(323,34088551759894),(324,106115221495961),(327,531454996156563478),(328,12953395353),(329,855785096552431766),(332,47834460512281),(333,64877025206294),(334,132506722296001),(337,819738700769837077),(345,310765968152494085),(349,132507057840311),(350,869295895434567840),(351,132504909947049),(352,9003051565391419875492),(353,1085493417432391844),(356,7121127815676179423256),(365,468430992873914404),(375,3910998008641286946860),(376,1564844),(377,8781695141206178537647),(378,73753035317191153861173381),(379,109964384764036),(386,15503646895),(388,1040457421158785193),(391,468396903785209861),(393,1031427681043259561),(408,64878367359026),(409,108311694327940),(410,1085494517279801510),(411,124804368744580),(414,106115020226713),(419,11953868503918762827780),(420,11953940561512800755716),(423,112163609419908),(424,70126110225834137407783044),(441,4169432588350818648072),(446,132506655170758),(448,56631627399206),(454,869295345343078550),(456,112709740839044),(458,60480052568102),(460,6510190624),(464,3837377684776262672452),(465,47834460618772),(467,1085498367650930864),(473,4353900032388126875727),(490,132504104698001),(496,3984965149811403989012),(501,59380540940324),(503,5839044630),(506,382838957366747161),(540,1062977070777794724),(542,1071984270166614182),(548,126459138875433),(593,1639371844329504812),(594,1639370194458083372),(602,106115154485398),(606,1648379043718479918),(611,131957436235950),(615,47834460635158),(628,238708374114467845),(665,1751936540138848260),(666,53332018872340),(667,1769950938648330244),(670,1751958533056086060),(671,1823994134176776196),(673,1842008532686258180),(674,9003051563743092105399),(683,833250047998459944),(687,252559716987521837668862312452),(695,1769972931565568044),(697,1783483730447679532),(699,1819512527466643500),(702,14499618272979467206722),(703,14942340130748496445506),(720,25390246441303524251942918),(722,495452590638030889),(723,4989943235330579381132507864924200),(724,15302492260),(725,80273342496852),(726,33853944744784538091667500),(730,13691781184),(732,1671254),(737,3837377668281373466665),(751,125357748199465),(762,1823994134646661126),(763,126457260343401),(765,3800484172986658922532),(766,2150098844208105591415719610859524),(767,454892702778163205),(768,247610980104290664207699984388),(769,1099008057155403796),(770,941309501624598536),(771,35667370430758769629257801),(772,391843405828882440),(775,6678482550991082406036),(803,16175112412),(813,32989040254996),(824,8449437547607555735699),(828,35737685065760),(829,1085497268071956649),(869,56630687973449),(870,1080990366620786742),(871,391843406298685460),(875,1067452075250319412),(876,16442359860),(877,7969862735735947444360),(878,4353927054535982620742),(880,14765490357),(881,14765531317),(882,101167352037526),(884,833201119059836952),(887,125351372841056),(889,30240126828564),(892,1085497268139065519),(893,1085495068914483375),(894,106115221553305),(897,1080989266974941236),(898,1080989267109158966),(899,1080989265095893016),(900,7010591510958125162646),(902,14315123789751604518916),(905,47832447107097),(906,131956697792617),(908,12282405017),(910,9003056068993060806852),(911,73753035317191153793925252),(912,531458844581601318),(913,3837377660034230853670),(915,1491063),(916,53332018872373),(918,508960090381426720),(919,62128916733969),(921,114905475416096),(922,414377898519330836),(923,88520819679252),(925,9002857885867559002276),(927,382836208453320729),(928,9003056068993059692581),(930,382835108740366361),(931,1044961022799356068),(932,108307600261140),(934,6510256160),(935,35666521727382599151853590),(936,508963937866604583),(937,648565628093014025),(939,247715573369208839),(940,9076653869361651695667),(941,53332153114677),(942,46733271146546),(943,292766963879641105),(944,4353927054535982473286),(948,252563344724350999821138575364),(950,262468981064678267941168398340),(951,4990042272347147856988088550359193),(952,1098981668876337220),(956,869295895434641574),(958,463926292795432998),(959,126457259827241),(960,16175112380),(961,463918595878494230),(962,5839167510),(965,1022418282630906004),(967,131956697014313),(968,15839568092),(969,144296838723706290810476723457673614475268),(970,101167352135855),(971,1315888263552030488972578404796024352996900868),(972,4353927054535982620710),(974,1035953270835454006),(975,131956831232101),(979,1026930678283706420),(980,16175128766),(982,454896551270432809),(984,262463237744553761983627837444),(985,609138438975003848568770707606),(986,123314603042287727034376258),(987,22542136057861),(988,463926292258414633),(989,106115489988768),(990,62129588469808),(991,1026913079789002789),(992,531458844581371923),(996,9002880406064719110308),(997,1080994217999442092),(998,531470389923471382),(1000,134156325068988),(1001,178283314408939000453610389508),(1002,4169459613798484222000),(1004,53332018855968),(1005,1671264),(1008,106115154485396),(1010,131404324577447),(1011,30239858483222),(1012,4353679326866038972454),(1013,1085498367650930889),(1014,486445941273698372),(1020,1085495068914745520),(1024,454892702778335252),(1025,130857723199678),(1026,328785314934104084),(1028,8781690621112601616550),(1029,58830852235332),(1033,391847256133115929),(1036,14831853600),(1041,16510754991),(1042,2398355982998862823446),(1043,292185285143143903719556767776),(1044,67),(1045,463906499438460975),(1046,4353895502396998729735),(1048,35667149065323536439697440),(1049,1765472634030112814),(1051,53331213099025),(1052,6510256193),(1053,1108017465165070510),(1054,8892375604549595537584),(1055,1080989266169634856),(1056,62128917127200),(1057,4169450606599229276177),(1059,3837386668332997222408),(1065,9002880407164566306989),(1068,29139205824534),(1069,5704802357),(1071,35737685082132),(1073,46733606707253),(1077,8892402627796626907281),(1078,81917643235378),(1082,53330676531260),(1083,10805321813),(1084,1648379043718479911),(1085,604186074354943536044875022504),(1087,5839142982),(1089,8449437548707872800916),(1091,100617260679318),(1092,1031424932129874068),(1094,1671252),(1097,8523251547150365376678),(1098,53330676531248),(1099,1071984270166999238),(1102,131956831232073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080597,get4 s2080597 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080597 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe6310846f0d5d 0x6d2188c78f107d 0x115414e43158396 0x2c19980ec8633) (w 0x14a41d6800d001e 0xc4428484230a56 0x80a076c4550632 0x9ec088831d898a)) (q (w 0x3b607683190622 0x9ee35b84690d5d 0x3b219dc4c50899 0x1be21a0c25f0522) (w 0x1e0416e81110326 0x112423986c5094e 0x1ca4358434388aa 0x1c1eb82c90682))) (q (q (w 0x18ec23786108593 0x72c0eb81ae8683 0x108c06f814b0172 0x11cc3c086c48173) (w 0x76418840df8892 0x76607682ad0632 0x764188c3430c49 0xd0e105852883b3)) (q (w 0xb24069829103b1 0xb8c0a840d3800e 0x129c0148437086a 0x18ac31185090846) (w 0x10d2014c4550bee 0x504253814d05ee 0x1b120a8c5090846 0xb020ecc62508e6)))) (q (q (q (w 0x131a160c34d029a 0x1e042f442c983fe 0x1e0431142f78be2 0xbdc14883458c56) (w 0x1c232845d08ae 0x81426e42f781a6 0x129c3574355862a 0x1a418a820509ba)) (q (w 0x1ba4124875c840b 0x1c23282f70596 0x72c37d431581a6 0x175c2f885e90222) (w 0x1bec311435b85ba 0x1d6c102868886c3 0x119422a819306c2 0x18aa102c00708ae))) (q (q (w 0xb7408882050512 0xd6c003845d08ca 0x119422a82f7062a 0x34c003845708ba) (w 0x4440e58354840b 0x155c32186d700d2 0x81431985d90c22 0x115417b82e305ba)) (q (w 0x1c22b845d08ca 0x118c003420581a6 0xa72069c0d3040a 0x3bc18e420588fe) (w 0x1c22144c11105ca 0x194215ec2bd0e6e 0x37a17bc6590f02 0x11940c2825f01da))))) (q (q (q (q (w 0x1e041a040df800e 0xc5623981850c86 0x2b405b84b505ed 0x11bc06f83150f0a) (w 0xc4206fc00708e6 0x37c17180ed81da 0x37e003818508ca 0xace1d182b30c01)) (q (w 0xbd40a780a70b4d 0x147c14f87e104aa 0x188c0ec86130846 0x53e28584550c36) (w 0x115436680b90e09 0x115c18840b98556 0x18f20ecc3450632 0x814329429d853a))) (q (q (w 0xa9412842058c92 0x115c11f820504a3 0xbd611e80070a22 0xbd4001823f05ed) (w 0xaac0dc42f58a22 0x1c17a81d885ef 0xc11f865883b3 0x76628881d90c56)) (q (w 0x4ee39f813b07e9 0x14ac29483ad00cd 0x19e00187050a12 0x117426480ed0532) (w 0x2e211fc00703b2 0x8fc14c814f0006 0x764234845d0992 0xe8a05cc0df000e)))) (q (q (q (w 0x34a0a7c6f30856 0x5b401040b98172 0x7663288021854a 0x8fe15280a70579) (w 0x109c22a829d0e05 0x814382429d88ae 0x72c010829d07ea 0x1154213845701da)) (q (w 0x14d431c4021800e 0xb8c04c83d707ea 0x130c31542058596 0x3b4309845d00b2) (w 0x8fc14486cc81db 0x3b40e581d90df6 0x11540888021040a 0xb9416580df000e))) (q (q (w 0x2e4171809905ba 0x117435c402181a6 0x7ac03b40b98d7e 0x1374260811081bf) (w 0x1b5c11e80ed82a2 0x11543d386430c7a 0x194c25380ec82a3 0x8a076c23d0ca2)) (q (w 0x34a011c2ab0296 0xc07641cb8532 0x118c0e5806708aa 0x11c423b846d0052) (w 0x19e003802106ce 0xfd411f80ed0cb1 0x19c16582e50222 0x11540698151013e)))))) (q (q (q (q (q (w 0x11dc236802908c6 0x1c010836708e2 0x8c0dc86be80cf 0x19c28582e30556) (w 0x11c423684550052 0x841b3800708ee 0x21ec0f387808043 0x14242538423086e)) (q (w 0x1194332866d0cce 0x11540c2846f08e6 0xa60a780068047 0x5341a783a90c8d) (w 0x14242118141086a 0x19b43328667094e 0xd9c238846d08c6 0x19e011861508aa))) (q (q (w 0x115425f87eb0b69 0x8400380670cba 0x115c096806c81a7 0x18bc1eb80d30cce) (w 0x1b62648021000e 0xcea02dc4ad00b5 0x34e28d80f103ae 0x16d4076c34b0e39)) (q (w 0x199433385090846 0x1b4336846908ba 0x1c22a80670cba 0xa142da40678042) (w 0x1c22a846d0cba 0xbca036c0670042 0x130426d84dd06ea 0x108c21a8781023e)))) (q (q (q (w 0x11dc232865d0cce 0x4b6253850b08aa 0x13943f283770361 0x118c114865d09ba) (w 0x1e04333811f05be 0x52c16184370846 0x1994253812d0c2a 0x84003845500da)) (q (w 0x1dc2036c0670a16 0x4b628581350672 0x1d1c09682df01a5 0x1994333814b0846) (w 0x11cc234845d0c2a 0xf5c033806d0cda 0x86010800708aa 0x1eca033c22f00e1))) (q (q (w 0x1ca4357406d8a3e 0x34e07f80f280e3 0x36a079c4af0c05 0x9143a34045808a) (w 0xa8407e412d8962 0x4d624281f081fb 0x181a0a0c32f0ed9 0xcac300414f8a2a)) (q (w 0x6c6232884682a3 0x2f20dcc32d0ed1 0xaac11540bd8a2e 0x5f6157817c8397) (w 0x120e4c5150391 0x13dc01340058a32 0x65e28c8196804f 0x17ea039c2a900e5))))) (q (q (q (q (w 0x145c3cb41d78272 0x53e22c814e83b3 0xfa20f3c2a70379 0xc0c0c341f1867e) (w 0x14a40f28328830f 0x1540c387a883cb 0x61e3e8852880ab 0x104a102c4b70b49)) (q (w 0x8ae3238485050a 0xcca11fc0a50c79 0x19c40a4834d00be 0x47c0cf41038206) (w 0x67e2ef861a823f 0x112431184570c49 0x188423286b0848b 0x188423986b6850b))) (q (q (w 0xace05882b2853b 0xaf623684770c45 0xb541d1874104d5 0xbce0038455014a) (w 0x82020c041112d 0x100c05142f59072 0x80427c81c10147 0xfb41a98335112e)) (q (w 0x8422a851107ae 0x12fc3d482bd033e 0x1c17c8007048a 0xf942018646833f) (w 0x108c21a83390383 0x11541eb84a70a12 0x542122c19f000e 0x10540408033072e)))) (q (q (q (w 0xf9400d83f107da 0xd9c323840307ce 0xf5c12285f7050a 0x67c21380070a22) (w 0x54417a829c82a3 0x16c07f4151800e 0x12fc020405b8f52 0x1444003845507ae)) (q (w 0x3c4256867a8083 0x1ea4411830303d2 0x10602084fd02a2 0x85413584ab04f9) (w 0x100c03884570856 0x1c01a83a307ce 0xfc41f6803304fe 0x18f201ac51107ae))) (q (q (w 0xa20cfc63b08ae 0x67c22b8653047e 0xf5c01a8071000e 0xa60038041033e) (w 0x70201ac6ef0d61 0x94079407187ae 0xf5c3ad87db00e6 0x1ce0a880290a12)) (q (w 0x1cc3ad88630c9d 0x1ccc27240738042 0x454079c31b0412 0x18e429484030596) (w 0x115401080730106 0x129c2848427000e 0x852014c4c90052 0xafc2d44073857e))))))) (q (q (q (q (q (q (w 0x16e02d807308ae 0x17aa039c50b023d 0x1052041c5e908ae 0x8a426184e30772) (w 0xa6404182af00e6 0x1e7420683e70116 0xf5c02d8041006a 0xa40a8800708aa)) (q (w 0xb0c19c8070806b 0x54401a80290296 0x11b422b868c8053 0x1a2c23186b8806b) (w 0x2c19b4035806a 0x212005c00d001e 0x2b405a80b1041a 0xf5c42d851101ae))) (q (q (w 0x2b40ba80fd0e06 0xd9c36780d70e0a 0x26408d80070e2a 0x1c38381510042) (w 0x1e7c05c400d8052 0x104006827a8083 0x9ea006c029000e 0x1c01487030eb6)) (q (w 0x1c06a827a80b7 0x42430740718052 0xb2c267831b015a 0x74c404835304ee) (w 0x5c40da820903fe 0xabc03981c7039a 0x1c4045805b0a16 0x1c54020800d00d2)))) (q (q (q (w 0x54400384550042 0x2d4159400d8052 0xcac2f5829b0236 0xf5c28883e70736) (w 0x117431e40418746 0x117435b405b8c86 0x3c00840718d62 0x18cc16080ed04c6)) (q (w 0xa4284864308e2 0x115400681510846 0x142421182f3000e 0x1c2007c021001a) (w 0x1c007805b0eb6 0x664184400f8052 0x460a8800d001e 0x3ac0b681730529))) (q (q (w 0x52c21c82110a4a 0x1d2418982a104aa 0x340a8845507ae 0x17c202dc007001e) (w 0x544349829902fa 0x1c6007800d0052 0x1ac4346817d0081 0x16c366807108ba)) (q (w 0x1c0108011113a 0x3400784270052 0x103435b401182a2 0x19240be82a28043) (w 0x544007808b1112 0x10342f34041801a 0x8423880410532 0xc2419c83d707ca))))) (q (q (q (q (w 0x544014800f001a 0x1a22020c011000e 0x1041578103081a 0xf5c1f2802108e2) (w 0x1154008808b0052 0x5441848339000e 0x17c2010c00d001e 0xa642f540418532)) (q (w 0x106003804108ba 0x1e2c08180610e3d 0x1b3402082af0292 0x4404588890042) (w 0x1424014800708aa 0x544006800f0296 0x1a4c22e868c801b 0x4609c817a801f))) (q (q (w 0x1a82010c2890a55 0x14aa014c00d00d6 0x2b414b84fb1032 0xb2c05f80d705d2) (w 0x147c014821f0636 0xadc30e800d0c96 0x4b2020c00d0616 0x1994069842308f6)) (q (w 0x197406b80ad0022 0x201431782b70046 0x6343de87b48047 0xcbc1ee82690a86) (w 0xef40dc83ed09e6 0x11cc288843f0836 0x16c36c802080b7 0x35c02580b1001a)))) (q (q (q (w 0x201401480e501ba 0x10420c84030046 0x442010c00d0c3a 0x172408082cb01be) (w 0x195415a811901ca 0x20a432286130c5a 0x8608780410042 0x86010800d0bc5)) (q (w 0x84011c00d0d2d 0xa623783e08043 0x1062020c1fd01e1 0x2b4443824704e6) (w 0x1a5c32f811b01ae 0x840ba800d0c6a 0x197c08d815680b7 0x3402d84fb0d2e))) (q (q (w 0x15da02dc02102ea 0x15da038c2cf05ae 0xa039c2d105b2 0x192c010805b0512) (w 0xe00685e3001a 0x159c1ef83310add 0x77415c81690abe 0x196c0f98015032e)) (q (w 0x1bcc409828d0c12 0x2dc41485190492 0x146412486f30312 0x3431a4021816e) (w 0xc21f86090042 0x9ac0ea831a8007 0xc2f1402185a6 0x2d40224003801a)))))) (q (q (q (q (q (w 0x18d404b8002808b 0xe00685e3001a 0x39a02dc0910a7d 0x2ec0af4083854e) (w 0x244050853e810b 0x1eb2039c0730123 0x2842ff40998492 0x9ac12685a08143)) (q (w 0x2e606386e48163 0xa3205dc2d905dd 0xc82069c24902c2 0xa5206ac23d0562) (w 0x72206fc4ff0a0a 0x3bc0d640e582c2 0x13bc14140e785ca 0x2dc3a740ed8d96))) (q (q (w 0x3e44e800e81fb 0xfba017c209005d 0x2dc06d4101816e 0x13e0b0804e8207) (w 0x16c42d287b90979 0x41e1638106823f 0x1b3a096c22f01e1 0x86c0fc4149821e)) (q (w 0x170a0a8c31b062e 0x2c609c87ad0162 0x1062025c04b04d9 0x101c3da4157880e) (w 0x1c20afc41b0832 0x5a62bf8151022e 0x5c624a814f0d81 0x5ce24984950349)))) (q (q (q (w 0x1df42be81f51065 0x5420a7c171029e 0xf7c03c415180e2 0x5c02b85490a6e) (w 0xd64002836f06e2 0x23c2a140579052 0xb2c07940798136 0x129c32387810806)) (q (w 0x17ac23185e0811f 0x5c613280dc81e7 0xfba0bdc7cd0f05 0x54205ac0b506be) (w 0x5f608680870bea 0x1362fa804d0a7d 0x1ce40080730f59 0x5ca0c4c2fb0f51))) (q (q (w 0x1ea0b9c6c70786 0x4a203dc497092a 0x11d43ea418d843e 0xecc27783ec832f) (w 0x67e08e841a8333 0x1134225803f02fd 0x18d40068636834b 0x4fe27b813e8373)) (q (w 0x70630f846f0d49 0x7262dc800d1119 0x73606d801301ad 0x14640b3835f01f9) (w 0xdf401f809c81fb 0x93c01687b082cf 0xa2c14381cd01b6 0x74e28987c1104a))))) (q (q (q (q (w 0x756326800d0c95 0x7a632f80070cc1 0x21fa0f9c25b0325 0xd5c1b741f587ba) (w 0x24c01c41fd8766 0x8361ed83e68073 0x209a108c3910391 0x1d7a00cc41f0032)) (q (w 0x1340a8411d823a 0x96c078404d815e 0x76c18d42158486 0x11c3ab41db83c2) (w 0x14c41648320808f 0x8be0f9832083c3 0x1e0211fc3cd1079 0x91611682438222))) (q (q (w 0x21aa018c0311059 0x662127c3d30916 0x30c2d541998762 0x78c02040c98192) (w 0x543794041858a 0x179204dc4e90136 0x98e31b81e3812e 0xd1a0a7c43f029d)) (q (w 0x342f24265802e 0x3430f42698bc6 0x25c08542738c3a 0xe0443c86dc8217) (w 0x31c04142778a1e 0x8fe242823e8107 0x212041c1230105 0xb5405d40858a32)))) (q (q (q (w 0x1ee287807a8177 0x20920ccc5150331 0x145c018427b85da 0x13e22d804e8063) (w 0x15a0bdc51702f5 0x118c32940578a2a 0x3fc0bb427d8c92 0xa0e006869882ef)) (q (w 0xa1614f80a70529 0xa1e32f800d0cc1 0x1a6a145c7e9031d 0x7c2146c6a7001a) (w 0xebc03f41f1813e 0xa5e087885880ff 0xa6611e82b1064d 0x1fb214dc54302bd))) (q (q (w 0xb94429429d88ae 0x35c02580dc8547 0x4b611c812c8097 0x106a11cc54501e1) (w 0xbb429e42b38776 0x5e00b8224856f 0x362112c4a909bd 0xb5c0e940d98166)) (q (w 0x64433041d3862e 0x106408985cd1072 0x179415686a3081a 0x20e420c8661021e) (w 0x64a0c8c6a3081a 0xcf40e5824502aa 0x556156850b05c6 0x6e20adc15b0515)))))))) (q (q (q (q (q (q (q (w 0x7b411f415582aa 0x11e40d24135826a 0x69628d84bf0846 0xa9c19381f30edd) (w 0x9043a981b083db 0x3d40dc41f38412 0x9160528694847f 0x6e2145c7a90d4d)) (q (w 0x98c32d42b985c6 0xb2c06780f50372 0x98e057879281eb 0xaf6356800d0d41) (w 0x99a15fc10f0e99 0xa02123c2470596 0x143c353422f845e 0x3ec0dc42818a22))) (q (q (w 0x1384254848e81f7 0x1c34b42c189c6 0x41425a42c38d46 0x6e415e829f025e) (w 0x8e01186a2853f 0x1ca151c2fb0545 0x924414815b010a 0xada039c5190272)) (q (w 0x1f9c031408585d6 0x56e003861c80c7 0x13c427782530e89 0x4241094253813e) (w 0x1a8425b8841032e 0x146c14487a90a62 0x65e00382ff0046 0x424201872d0d41)))) (q (q (q (w 0x8c0e586e305ee 0x72e003819702b6 0x56c0e582910005 0xab40dc415b832e) (w 0x43404b8020832f 0x5160a281b88043 0x6e20e5c2750371 0xb840dc421384f2)) (q (w 0x9e628581b884eb 0x6e2148c50d0371 0xabc0dc42ab8556 0xa8615081b8855b) (w 0x6e212ac2550371 0xb7c0dc425784ae 0x52e0a581b8855f 0x6e215ac25f0569))) (q (q (w 0x1cec0dc42b785ce 0x3de07b81b8858b 0x6e2163c4b50371 0x4ac0dc42c98e32) (w 0xb3e37081b88257 0x6e216bc7c90371 0x4bc0dc42df8dc6 0xb8644181b8825f)) (q (w 0x6e2066c0cd0371 0xbdc0dc42e38626 0x9e01381b885cb 0x6e202ac0550371) (w 0x3ac0dc422b8456 0xe12f800281d7 0x6e212fc2850371 0x69435341918322))))) (q (q (q (q (w 0x6ec0f986a6834b 0xc9c01780e28373 0x14e029810a805f 0x7ce16581e304cd) (w 0x2e22683a70015 0x1a8a142c2db0d31 0x1d441b682650e52 0xa4219839d09e6)) (q (w 0x57412685430b1a 0xb4125867302f2 0x13c413580cb0d52 0x1c8c09c86f31002) (w 0x16bc251861f08de 0x1c8c00b802d0a86 0x32c1268673032a 0x13c4219839d04d6))) (q (q (w 0xa423781391002 0x8f412840178c3e 0xb611683208053 0x49c20e83c50b99) (w 0x10426e40cb8212 0x69435640418a62 0x187c23984650382 0xa3c056802e82bb)) (q (w 0x1a9c32d81610116 0x6ec165815d005f 0x9fc1938323045a 0x57630f82ff0a26) (w 0xc8c1658289005d 0x144c0ae86ad08e6 0xae412c861f05fe 0x1a52017c2ff0646)))) (q (q (q (w 0x264352415d8322 0x16e416583a708f2 0x2660dd84bf0f76 0x4d434386050581) (w 0xcc05e84b70b72 0xc3c04081a70056 0x19cc165831f0cb6 0x584147802f019e)) (q (w 0x144c23281d70d4a 0x187c0aa80990d4e 0x1e0409182ff0532 0x26435381d70d4a) (w 0x55417f82990c3e 0x6240f640338246 0xa64019864d0a3a 0x8ba019c12305fe))) (q (q (w 0x1982040c2a701aa 0x7c2019c6ad0066 0xb640d040998282 0x92413380d705a2) (w 0x42404d81e30212 0x19342f286730d52 0x26c07a83248137 0xb942f2864d05fe)) (q (w 0xe540b286ad047a 0x12dc33080330c9a 0x1ab425f86a70986 0x2f607a85e48137) (w 0x1a9432686ad0f02 0x198401984c30136 0x80c353409b8d5a 0xee401b40d588ae)))))) (q (q (q (q (q (w 0x122c12784e30b9a 0x3d61d385b8806f 0x2f20a0c3d10b71 0xc9c19281ab00ce) (w 0x16ca033c23d0212 0xdb413b80db046a 0xfac00e883106d2 0x19cc06a841f053a)) (q (w 0x1384250864d0e4e 0x1ab441b85cd0282 0x121c35240bd8836 0x1a9c0a08067017a) (w 0x20dc2e680f50902 0x1a8c17f80370d0e 0x1ab4330823d0136 0xde01985e50c9a))) (q (q (w 0x19e15a81f30641 0x19a04dc40305bd 0x193420c809b0492 0x1a8c2f282ff021e) (w 0x187c0dc864c80cf 0x198401b85e500ce 0x5a01bc0330d5a 0x1e640f180dd0316)) (q (w 0xc9408482430d4a 0xa0406684650222 0xbec25b84bf0d4e 0x14c42f2861f0a3a) (w 0x42a00bc51d05f6 0x90406685cd00a2 0x147417d80170376 0x16200bc5e50c3e)))) (q (q (q (w 0x1ab400b81c70986 0x5e01b86610066 0x147400b81ad0051 0x1ab4330803705f6) (w 0xa610780aa802f 0x57a019c08d0535 0x21a01bc7b704da 0x1edc02280370066)) (q (w 0x12c0228078806f 0xd743b083ec808b 0xf140cf404b8972 0x166158827280a3) (w 0x1f440583a10131 0x7f419f8253027a 0xc419f81a90e7e 0x14aa018c249083e))) (q (q (w 0x9ca033c5290f96 0x2cc299407985c6 0xf1c0ef407d815e 0x172c00685cc8133) (w 0x19340b1826e8137 0x99c32d807709e2 0x7ac16586730d52 0xa24140828d0222)) (q (w 0x914185801708e6 0x14a4105852a8157 0x103439a87bf0a12 0x1a5405586a3030a) (w 0x1a52052c695014a 0x49c2e683c70fb2 0x198400b81090d46 0xbc0f3864c8157))))) (q (q (q (q (w 0xc2c0558661032e 0x2be0db82728157 0xae416f83ad0a51 0x52c13940b384f2) (w 0x1a840918154817b 0x3562398006819b 0x2aa07ac45d000d 0x17413940ab801a)) (q (w 0x2cc07b81e480bb 0x13240cb82790572 0x2ae05580cd0246 0x17f2066c1b304e5) (w 0xac18b802103de 0xb5406e80d70636 0x46c4204021812e 0xb2408a85e681ef))) (q (q (w 0x4342f3410b821a 0x1c326413d822a 0x52e32584710283 0x19ba0aac48b04e5) (w 0xbf4016415f801a 0x58e12a825e805b 0x392014c4610051 0x145402540e588ce)) (q (w 0x59641481a68097 0x9ca0bcc23304e5 0x89c1394145828a 0x62e11d82728313) (w 0x9ca0cac23d04e5 0x12241394197890e 0x6862408272833f 0x9ca0d2c2a504e5)))) (q (q (q (w 0x8a413941a78556 0x1a603482728353 0x9ca030c06104e5 0xaa4139405f80be) (w 0x6b615082728357 0x9ca0b6c16d04e5 0x5d4139416f82de 0x51e0a3827282eb)) (q (w 0x9ca0a6c14d04e5 0x6bc13941b3855a 0x6d60da8272835f 0x6020bfc18502fd) (w 0xbec0404181830a 0x616100817e8103 0x56e0f4815b0519 0x14cc06b80f90419))) (q (q (w 0x8203ec0d900fa 0x8604b82d502e2 0x3c206bc1a70641 0x1de206cc1790352) (w 0xa3207cc175034a 0x8140aa41718006 0x3320d4c4e509c2 0x3c20dbc0af0462)) (q (w 0x3fc12d829302da 0x5e405740ff8286 0x72c07081068287 0xec07882570426) (w 0x2f4170403b82de 0x5d40d081b481c3 0x41e12e838c81e3 0x6e00e801b0de5))))))) (q (q (q (q (q (q (w 0x5da00ec0c3020d 0xf40c041078a3a 0x64c11b8107042a 0xbec190802d032a) (w 0x8fc0b68162807b 0x69401e410784ea 0x3be0a280ee807b 0x25c056875904cd)) (q (w 0x5140534163852e 0x65408380d705ae 0x1740308210814f 0x1861e187d880bb) (w 0x19620b6c1450589 0x1a1a0a5c6490296 0x5be08d86ad1082 0x46c0b7815f0041))) (q (q (w 0x57c0b9868e82bf 0xadc0b6415f84d2 0x20ea0b6c279035a 0x31c07f81c7060e) (w 0x5be0ea851d0356 0x4ac0b6807900cd 0x4ae0a0864a80cf 0x3c0f4800f02bd)) (q (w 0x5060b7800f0586 0x19e0d6827900cd 0x7a20a0c14b0282 0x15a0a5c00f00de) (w 0x1a8434a83c300a2 0x52c028c6850d36 0x8c00781e9019e 0x1c0ae40578282)))) (q (q (q (w 0x3c028800f0297 0x7a402b80cf0282 0x1572028c023001e 0x177202bc13b00fa) (w 0x18203ec65f057e 0x17c2030c051027a 0x1860288061057e 0x14403082bf0bc1)) (q (w 0x1413d817c80c3 0x178c07b86a0819f 0x1f402880610d0a 0x134043406180a2) (w 0x179c3598829004a 0x179c35b8047022e 0x198c09e86890cc6 0x50402880610d2e))) (q (q (w 0x11e0cb808e804b 0x53a026c3fb0385 0xa0c20f81d103ea 0xd6426480470566) (w 0x1a54337811508c6 0x20e4342869b004a 0x199c23181e8804b 0x1a8a012c0250cba)) (q (w 0x1a243588463000e 0x1bf2012c0250d2e 0x20a402b405180b2 0x4c379405787ea) (w 0x4e00d8373002a 0x6e00e805d0105 0x17940a980530135 0x1a1c01281a50036))))) (q (q (q (q (w 0x32a00dc00f000e 0x7602c802f081a 0x179404f803100ad 0x6c0958013003a) (w 0x1a8c35686a70d0e 0xfdc012800f000e 0x3400b40138502 0x4c00ec4c90037)) (q (w 0x2ea009c0250616 0x22c0bd865b00c6 0x48c36d80e9015a 0x1a7402c80830c96) (w 0x1a5c1e183710086 0x178a018c46306b2 0xc634b803100ea 0x69401e82cb02c5))) (q (q (w 0x40432582ff0a3a 0x1a840ca80510bc6 0x1a5434b83590062 0xfdc00986850d36) (w 0xafc2f24013804a 0x3c00386a30063 0x3e01280130156 0x424021810304f9)) (q (w 0x4bc0578027014e 0xd407980bd0522 0x65400b800708aa 0x2ac185800f0992) (w 0x3e0128013034e 0x1e40ac877d0d31 0x147412a81070ef2 0x6743254027834e)))) (q (q (q (w 0x1a6c34a85e3004e 0x4c055800f0d0a 0x19bc010400f804a 0x4e2f1869d0236) (w 0x86143806f0045 0x51c0a680c901fd 0xb5418d8209015e 0x67c03481ab022a)) (q (w 0x24442f4025801e 0x20ac002811502a2 0x1a84012864b0492 0x1a6434d866f0d3a) (w 0x9408a8046804b 0x92c43640258d32 0x31c09081c501c6 0x6410d82230b96))) (q (q (w 0x45416a88750636 0x1a5c34e864b0356 0x28402d402780d2 0x1408a815110be) (w 0x1a7401382491056 0x68a013c6970cde 0x82429881b5096e 0xb5443a867905d2)) (q (w 0xd628e81ab022a 0x217c050805b03f1 0x1405482d510ea 0x55401a864b0492) (w 0x1a7401280270d42 0x1a434b869b0cde 0xa0432f8695001e 0x197c34b80130042)))))) (q (q (q (q (q (w 0x28c32340058042 0x1a8432f80138d2e 0x1422e84570d32 0x50a002c0210d36) (w 0x140a54025828a 0x82402180ae804f 0xb2c045831b01ba 0x6b405e807901c2)) (q (w 0xa3422e86ac806b 0x14e0138043801a 0xa3411584570d49 0x140078053001a) (w 0x4540ab4027804e 0x5a4164864a80a7 0x454025819b00a6 0x1a7432f80050d2e))) (q (q (w 0x1a8422e86950cde 0x33a025c0270d36 0x15e086845d016e 0x178c02b80670c95) (w 0x197c00286a10096 0x1a5434d866f0d3a 0xe742d6404b804e 0x19bc1f5828503b6)) (q (w 0x31401d835080af 0x1a40d980cd007e 0x15c09881b70012 0x11c141841f1062) (w 0xbc408a805304f2 0x132434a869b0a1e 0x5540d98069004a 0x197c002800f0096)))) (q (q (q (w 0x1a62004c0270d2e 0x3c00484570456 0x9c025869b000a 0x862004c0050592) (w 0x74c3e981f900e2 0x2542fa827b01b6 0x3f40868087011a 0x197c1b3864b016e)) (q (w 0x9634a866f0d3a 0xd608581550069 0x5643cc84b70a61 0x95428e8307052a) (w 0xd434c8457035a 0x178c012850f0bc6 0x197c34d804b0012 0x160078005004e))) (q (q (w 0x49c2e6840d0131 0x8c0958009805e 0x16415e845d01ea 0xc2012c28d000a) (w 0x960218025000e 0x9e35880f50d45 0x1e52012c2bd004a 0x147441d81e1048e)) (q (w 0x21dc0de402f85f6 0xaf40138025034a 0x41c03c4025800a 0x81c1ca40278a3a) (w 0xbec12a829502b2 0x2dc14b40358a3a 0xba01fc5e30077 0x624088402f812e))))) (q (q (q (q (w 0xbfc09186fd0646 0x1a52021c00500b2 0x1a5c02185e30076 0xba023c0250077) (w 0x178c023864b034a 0xbe01280050086 0x43c0a481cd0065 0x1a5c34a80b701fa)) (q (w 0xaf434d866f0d3a 0x1401780ab0bc6 0xce012864b004a 0xcc01380350d31) (w 0x9434d802f034e 0xc2c00d4025800a 0x6e00280250992 0x2bc0d7805f0305))) (q (q (w 0x9e0ca8155005a 0xb628e80e70079 0xb400d803b0c95 0x9a00dc005004a) (w 0x69c0ca80d701de 0x6c15c84c9053e 0x160078005004a 0x14a2007c1ab0171)) (q (w 0x12fc28d82bb0082 0x17406c80f08037 0x1b444980c30602 0x6840ba843d0356) (w 0xa8c11c4025897e 0xc1409f80df0a06 0xbec0d2817501f2 0xc402c8008804f)))) (q (q (q (w 0x1a8c35680270c9a 0x3040108005001a 0x85a004c021000a 0x8612a81ad02ea) (w 0x26004800d02b9 0x3e0028175001d 0x66c0b483bd0835 0x192c013c11500a6)) (q (w 0x10fc0b8800f005b 0x1a84337869d000a 0x2432f86970d2a 0xf1c089841a801f) (w 0x1a5c028818b0b96 0x3e00780090d42 0x1400780030d29 0x94001400f8012))) (q (q (w 0x2434a8005001e 0x5e40ac800a804b 0x1ea417482f10e42 0x140d084bf0a36) (w 0x192c34a8511001e 0x9a005c009004a 0x1a5c350866f0d3a 0x1400580210c96)) (q (w 0x104c16f400f8012 0x3c010c65f0166 0x2c02a80090016 0x2943304005800a) (w 0x2e049820c8013 0x22007c0390bf9 0x1406a86a300de 0x9600686ac8013))))))))) (q (q (q (q (q (q (w 0x3540c840098012 0x260128009000a 0x24350818d0d2d 0x79a012c2d5000a) (w 0x192c012865f0246 0xf0425240278012 0x7dc00c802909a6 0xb342d781c502e2)) (q (w 0x46c138804505a6 0x19bc34e821f017e 0x662f1851108e6 0x25c19282cb00ed) (w 0x7ac0ff85cb024a 0x6fc263872f016a 0x19bc34e800302e2 0x6432f82fb0bc6))) (q (q (w 0x1a8434a8697004e 0xe004864b000a 0x12dc17f801f1005 0xf1c42184d50942) (w 0x1a8423985cb0442 0x6600480050d2e 0x1fa00fc0e502b5 0x12bc16e879102d6)) (q (w 0x72428483cf030e 0x1a1403280730d32 0x197c00c8127003e 0x1a84239869d004a) (w 0x2434a80050006 0x1a5c34a8003007e 0xb416480038012 0x197c34b866f0d3a)))) (q (q (q (w 0x2435080030156 0x1a7408d80368033 0x178c34b86950cde 0x2400286a10032) (w 0xe00480030042 0xfa4400840b0691 0x24c1ed800b049a 0x4a401140018002)) (q (w 0xd0c167400985aa 0x45413c831b0596 0xafc351400b81a2 0x5c00680090016) (w 0x2600184c9001a 0x41f4836d0835 0x3c2c383db061a 0x2142b981d902ca))) (q (q (w 0xac03d818f0266 0x20a40d880d302c2 0x4dc17682eb0a26 0x21438640018492) (w 0x409982628017 0xbac414824901a6 0x5840c7801505da 0x628981b108ca)) (q (w 0xbac2b7811f0015 0x774094400b85da 0x63c00a80010016 0x1aa423281b102c2) (w 0xc264800d0516 0x6004800505d2 0x4004c01d0005 0x400686a28003))))) (q (q (q (q (w 0x444a80228003 0x2740b381848003 0x600080088017 0x5a005c00b0d49) (w 0x1c00184c91072 0x1fe2003c0070d46 0x2410e85d107a6 0x115423284490efe)) (q (w 0x8240018005000e 0x142400d40018002 0x1154001864d0d4a 0xa2a004c00508de) (w 0x2413f843f0016 0x11bc0008003001a 0x172a000c005000e 0x9840264007823a))) (q (q (w 0x4e400880b100ae 0x191c34c81cf083e 0x106c1cc84030332 0x1428784c90832) (w 0x3b408a80030002 0x2628e8531096e 0x130c085881901d5 0xc18385310012)) (q (w 0x192c28e80010d36 0x2600086950d2e 0x1402780130d31 0x2e000869d0006) (w 0xb2c157812d000d 0x9e434c81870352 0x14255800b0456 0xc1e680010d2e)))) (q (q (q (w 0x2407281c90d0a 0x4002869b0d2a 0x192c001806b000f 0xb5402440098002) (w 0x1c00187a905d2 0x15400280090a26 0x1a6a003c0070006 0x1c001846500d6)) (q (w 0x892004c001000a 0x5fc0fd81c9079a 0x27425f84550012 0xc237869902ce) (w 0x119434d84770d0a 0x1e0008005000e 0xc00380e70cbd 0x197c04080010a3a))) (q (q (w 0x428e8003000e 0x25c08c85ca8013 0x197c00180e707aa 0x2e0008005000e) (w 0x2c07d8105058d 0xc28e80090bc6 0x4003865f0d2e 0x1a6409a81c88013)) (q (w 0xc34e80ab009e 0x119400080070cbe 0x178a005c00502c2 0x394342800b0e26) (w 0x2432581610d2a 0x1600080050d36 0x12fc00380890cbd 0x8003000a)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h14 h15 h28 h44 h58 h60 h64 h79 h81 h106 h111 h126 h127 h128 h188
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080597 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),(R (R Z2299 u47 47) u173 173),(R Z3995 u106 106)⟩,⟨(R u1 Z408 1),Z1353,Z2680,Z4092⟩,⟨(R (R u14 Z695 14) u142 142),(R u127 Z1592 127),(R u121 Z2938 121),(R (R u14 Z695 14) u142 142)⟩,⟨(R Z985 u81 81),Z1869,Z3606,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z64 65),Z1201,Z2511,(R Z4025 u112 112)⟩,⟨(R u14 Z476 14),Z1422,Z2753,(R Z4120 u106 106)⟩,⟨(R u79 Z808 79),(R Z1654 u128 128),(R u57 Z3124 57),(R u79 Z808 79)⟩,⟨Z1026,(R u37 Z1913 37),Z3689,Z1026⟩⟩,⟨⟨Z139,Z1228,(R Z2615 u179 179),Z4045⟩,⟨(R u79 Z539 79),(R u21 Z1467 21),Z2839,Z4148⟩,⟨Z906,Z1727,Z3326,Z906⟩,⟨(R u21 Z1050 21),Z2025,Z3871,(R u21 Z1050 21)⟩⟩,⟨⟨Z181,Z1294,Z2654,(R Z4069 u107 107)⟩,⟨Z604,Z1537,(R Z2909 u128 128),Z604⟩,⟨Z945,Z1788,Z3495,Z945⟩,⟨(R u21 Z1085 21),(R (R (R Z2112 u106 106) u107 107) u109 109),Z3928,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,(R u14 Z2336 14),Z4003⟩,⟨(R u65 Z447 65),(R (R Z1363 u28 28) u155 155),Z2689,(R Z4105 u112 112)⟩,⟨Z777,(R u127 (R u79 Z1599 79) 127),(R u126 (R u121 Z2977 121) 126),Z777⟩,⟨Z992,(R u37 Z1879 37),Z3635,Z992⟩⟩,⟨⟨(R u65 Z71 65),Z1215,Z2551,Z4029⟩,⟨Z488,Z1428,Z2791,(R Z4127 u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1658 u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1033,(R u101 Z1936 101),Z3773,Z1033⟩⟩,⟨⟨Z151,(R u57 Z1239 57),Z2627,Z4053⟩,⟨Z546,(R Z1496 u125 125),Z2859,Z4155⟩,⟨Z923,Z1735,Z3352,Z923⟩,⟨(R u85 Z1062 85),Z2032,Z3902,(R u85 Z1062 85)⟩⟩,⟨⟨Z187,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2658 60),Z4073⟩,⟨Z617,Z1553,(R u57 Z2922 57),Z617⟩,⟨Z959,Z1819,Z3501,Z959⟩,⟨(R u85 Z1111 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3932,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1191,(R u14 Z2347 14),Z4017⟩,⟨(R u14 Z465 14),Z1384,Z2700,Z4109⟩,⟨(R u14 Z791 14),Z1620,(R u60 (R u57 Z3002 57) 60),(R u14 Z791 14)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1890 101),Z3644,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),Z1219,(R (R Z2563 u58 58) u178 178),Z4037⟩,⟨Z516,Z1437,(R u126 Z2797 126),(R Z4134 u112 112)⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z883⟩,⟨Z1038,(R u37 Z1959 37),Z3820,Z1038⟩⟩,⟨⟨Z158,(R u57 Z1251 57),Z2645,Z4057⟩,⟨Z566,(R u14 Z1506 14),(R (R Z2880 u64 64) u184 184),Z566⟩,⟨Z929,(R Z1763 u106 106),Z3424,Z929⟩,⟨(R u85 Z1073 85),Z2053,Z3911,(R u85 Z1073 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1334,(R u60 Z2664 60),(R Z4082 u106 106)⟩,⟨(R u14 Z677 14),(R (R Z1579 u15 15) u63 63),(R u57 Z2927 57),(R u14 Z677 14)⟩,⟨Z969,(R (R Z1843 u44 44) u164 164),Z3519,Z969⟩,⟨(R u21 Z1133 21),(R (R (R Z2193 u44 44) u47 47) u171 171),Z3936,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1196,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z4021⟩,⟨(R u14 Z472 14),Z1391,(R u37 (R u21 Z2720 21) 37),(R Z4116 u106 106)⟩,⟨Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3015 57),Z795⟩,⟨Z1020,(R u37 Z1907 37),Z3663,Z1020⟩⟩,⟨⟨(R u65 Z117 65),Z1224,Z2590,(R Z4041 u112 112)⟩,⟨Z528,(R u21 Z1449 21),Z2812,Z4141⟩,⟨Z898,Z1712,Z3321,Z898⟩,⟨(R u21 Z1044 21),Z2011,Z3854,(R u21 Z1044 21)⟩⟩,⟨⟨Z163,(R u121 Z1271 121),Z2650,Z4061⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u14 Z1517 14),Z2889,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z936,Z1773,Z3445,Z936⟩,⟨(R u21 Z1079 21),(R u57 Z2070 57),Z3923,(R u21 Z1079 21)⟩⟩,⟨⟨(R Z377 u136 136),Z1338,Z2674,(R Z4086 u112 112)⟩,⟨(R u14 Z687 14),(R u79 Z1585 79),(R u121 Z2932 121),(R u14 Z687 14)⟩,⟨Z979,Z1861,Z3525,Z979⟩,⟨(R u21 Z1145 21),(R (R (R (R Z2272 u106 106) u107 107) u112 112) u124 124),Z3987,(R u21 Z1145 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1167 85),Z2329,(R Z3997 u107 107)⟩,⟨(R u1 Z420 1),Z1355,Z2683,Z4094⟩,⟨(R u79 Z751 79),(R u127 (R u79 Z1595 79) 127),(R u121 Z2943 121),(R u79 Z751 79)⟩,⟨(R Z988 u81 81),(R u37 Z1873 37),Z3610,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z66 65),Z1202,(R u121 Z2516 121),Z4026⟩,⟨(R u14 Z477 14),Z1423,(R Z2777 u62 62),(R (R Z4124 u107 107) u112 112)⟩,⟨(R u79 Z809 79),(R Z1655 u128 128),(R (R Z3129 u62 62) u63 63),(R u79 Z809 79)⟩,⟨Z1027,(R u101 Z1932 101),Z3696,Z1027⟩⟩,⟨⟨Z141,Z1229,(R Z2616 u179 179),Z4046⟩,⟨Z541,(R Z1470 u157 157),(R u127 Z2841 127),Z4149⟩,⟨Z908,Z1729,Z3327,Z908⟩,⟨(R u21 Z1057 21),Z2028,Z3872,(R u21 Z1057 21)⟩⟩,⟨⟨Z184,Z1305,(R u60 Z2655 60),(R Z4070 u112 112)⟩,⟨Z612,(R u126 Z1539 126),(R Z2910 u128 128),Z612⟩,⟨Z946,Z1801,Z3496,Z946⟩,⟨(R u85 Z1104 85),Z2135,(R Z3929 u106 106),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1187,Z2340,Z4005⟩,⟨Z459,(R (R Z1364 u28 28) u155 155),Z2692,Z4106⟩,⟨(R u14 Z788 14),Z1606,(R u126 (R u121 Z2979 121) 126),(R u14 Z788 14)⟩,⟨Z995,(R u37 Z1880 37),Z3639,Z995⟩⟩,⟨⟨(R u1 Z90 1),Z1216,Z2557,Z4030⟩,⟨Z499,Z1431,(R u126 Z2793 126),(R Z4128 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1035,(R u101 Z1937 101),Z3774,Z1035⟩⟩,⟨⟨Z155,(R u57 Z1242 57),Z2641,(R Z4054 u106 106)⟩,⟨(R u79 Z550 79),Z1500,Z2862,(R u79 Z550 79)⟩,⟨Z924,Z1750,Z3359,Z924⟩,⟨(R u85 Z1064 85),Z2034,(R Z3907 u106 106),(R u85 Z1064 85)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2660,Z4074⟩,⟨(R (R Z644 u5 5) u15 15),Z1554,(R u57 Z2923 57),(R (R Z644 u5 5) u15 15)⟩,⟨Z962,Z1822,Z3505,Z962⟩,⟨Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3933,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1193,(R (R (R (R Z2377 u78 78) u106 106) u109 109) u112 112),Z4018⟩,⟨Z469,Z1388,(R u37 (R u21 Z2710 21) 37),Z4110⟩,⟨(R u14 Z792 14),(R (R Z1627 u28 28) u160 160),(R u60 (R u57 Z3003 57) 60),(R u14 Z792 14)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1892 101),Z3645,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),Z1221,(R (R Z2565 u58 58) u178 178),Z4038⟩,⟨Z520,(R Z1442 u124 124),(R u126 Z2799 126),(R Z4135 u112 112)⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),Z3317,Z894⟩,⟨Z1039,(R u37 Z1961 37),Z3821,Z1039⟩⟩,⟨⟨Z159,Z1256,Z2646,Z4058⟩,⟨Z567,Z1511,(R (R Z2881 u64 64) u184 184),Z567⟩,⟨(R Z930 u81 81),Z1765,Z3425,(R Z930 u81 81)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2056,Z3913,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1335,(R u60 Z2665 60),(R Z4083 u107 107)⟩,⟨(R u14 Z678 14),Z1580,(R u57 Z2928 57),(R u14 Z678 14)⟩,⟨Z970,(R (R Z1844 u44 44) u164 164),Z3521,Z970⟩,⟨(R u21 Z1140 21),(R (R Z2194 u44 44) u171 171),Z3981,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1197,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z4022⟩,⟨Z473,Z1392,(R u101 (R u85 Z2736 85) 101),(R Z4117 u106 106)⟩,⟨Z796,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u127 (R u121 Z3036 121) 127),Z796⟩,⟨Z1021,(R u37 Z1910 37),Z3665,Z1021⟩⟩,⟨⟨(R u65 Z126 65),Z1225,Z2591,Z4042⟩,⟨Z532,(R u21 Z1456 21),Z2813,Z4142⟩,⟨Z901,Z1723,Z3322,Z901⟩,⟨(R u21 Z1046 21),Z2016,Z3865,(R u21 Z1046 21)⟩⟩,⟨⟨Z164,(R u121 Z1274 121),Z2651,Z4066⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1527,(R Z2906 u128 128),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z941,Z1774,Z3471,Z941⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),Z3924,(R u21 Z1080 21)⟩⟩,⟨⟨Z400,Z1339,Z2676,Z4088⟩,⟨(R u14 Z689 14),(R u127 Z1586 127),(R u121 Z2934 121),(R u14 Z689 14)⟩,⟨Z980,Z1866,Z3546,Z980⟩,⟨(R u85 Z1156 85),(R u37 Z2281 37),Z3989,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1168 85),Z2330,(R Z3999 u112 112)⟩,⟨(R u65 Z434 65),Z1358,Z2685,(R Z4103 u106 106)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u127 Z1597 127),(R u121 Z2944 121),(R u111 (R u79 Z757 79) 111)⟩,⟨Z989,(R u37 Z1875 37),Z3613,Z989⟩⟩,⟨⟨(R u65 Z69 65),Z1205,(R Z2537 u81 81),Z4027⟩,⟨(R u14 Z478 14),Z1425,(R Z2778 u62 62),(R Z4125 u107 107)⟩,⟨(R u79 Z811 79),(R Z1656 u128 128),(R u126 Z3204 126),(R u79 Z811 79)⟩,⟨Z1028,(R u101 Z1933 101),Z3756,Z1028⟩⟩,⟨⟨Z149,Z1230,(R Z2618 u179 179),Z4050⟩,⟨(R u79 Z543 79),(R u85 Z1475 85),(R u127 Z2850 127),Z4150⟩,⟨Z920,Z1732,Z3328,Z920⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,Z3898,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z185,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2656 60),Z4071⟩,⟨Z614,(R u126 Z1541 126),(R Z2911 u128 128),Z614⟩,⟨Z954,(R (R Z1813 u103 103) u107 107),Z3498,Z954⟩,⟨(R u85 Z1106 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3930 u107 107),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1188,(R u14 Z2342 14),Z4006⟩,⟨(R u14 Z460 14),(R (R Z1365 u28 28) u155 155),(R Z2694 u124 124),Z4107⟩,⟨(R u14 Z789 14),Z1609,(R u121 Z2981 121),(R u14 Z789 14)⟩,⟨Z1001,(R u37 Z1885 37),Z3641,Z1001⟩⟩,⟨⟨(R u1 Z91 1),Z1217,Z2560,Z4034⟩,⟨Z512,Z1432,(R u126 Z2794 126),(R Z4129 u107 107)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1036,(R u101 Z1939 101),Z3810,Z1036⟩⟩,⟨⟨Z156,(R u57 Z1245 57),Z2642,(R Z4055 u107 107)⟩,⟨(R u79 Z555 79),Z1501,Z2863,(R u79 Z555 79)⟩,⟨Z925,Z1754,Z3372,Z925⟩,⟨(R u85 Z1066 85),Z2049,(R Z3908 u107 107),(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1322,(R u60 Z2661 60),Z4075⟩,⟨(R u14 Z672 14),Z1558,(R u57 Z2925 57),(R u14 Z672 14)⟩,⟨Z967,Z1831,Z3506,Z967⟩,⟨(R u21 Z1130 21),(R (R (R Z2191 u44 44) u47 47) u171 171),Z3934,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1194,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z4019⟩,⟨(R u14 Z470 14),Z1389,(R u37 (R u21 Z2716 21) 37),(R (R Z4114 u106 106) u107 107)⟩,⟨(R u14 Z793 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3013 57),(R u14 Z793 14)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),Z3651,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),Z1222,Z2588,(R Z4039 u106 106)⟩,⟨Z521,(R Z1444 u124 124),Z2802,(R Z4136 u112 112)⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),Z3318,Z896⟩,⟨Z1040,(R u37 Z1970 37),Z3823,Z1040⟩⟩,⟨⟨Z161,(R u121 Z1265 121),Z2647,Z4059⟩,⟨Z570,(R u14 Z1512 14),(R (R Z2884 u64 64) u184 184),Z570⟩,⟨(R Z932 u81 81),Z1770,Z3427,(R Z932 u81 81)⟩,⟨(R u21 Z1077 21),Z2064,Z3920,(R u21 Z1077 21)⟩⟩,⟨⟨Z353,Z1336,Z2666,(R Z4084 u107 107)⟩,⟨(R u14 Z683 14),(R u127 Z1583 127),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u14 Z683 14)⟩,⟨Z971,Z1845,Z3522,Z971⟩,⟨(R u21 Z1142 21),(R (R (R Z2195 u44 44) u47 47) u171 171),Z3983,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1199,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4023 u106 106)⟩,⟨Z474,Z1393,(R u101 (R u85 Z2742 85) 101),(R Z4118 u106 106)⟩,⟨Z797,Z1634,(R u127 (R u121 Z3038 121) 127),Z797⟩,⟨Z1022,(R u37 Z1911 37),Z3668,Z1022⟩⟩,⟨⟨(R u65 Z128 65),Z1226,Z2593,Z4043⟩,⟨(R Z533 u15 15),(R u21 Z1461 21),(R Z2830 u63 63),Z4143⟩,⟨Z903,Z1724,Z3323,Z903⟩,⟨(R u21 Z1048 21),Z2019,Z3866,(R u21 Z1048 21)⟩⟩,⟨⟨Z175,(R u121 Z1277 121),(R u60 Z2652 60),Z4067⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u126 Z1530 126),(R Z2907 u128 128),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z943,Z1782,Z3488,Z943⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),Z3925,(R u21 Z1081 21)⟩⟩,⟨⟨Z404,Z1340,Z2677,Z4090⟩,⟨(R u14 Z690 14),(R u127 Z1588 127),(R u121 Z2936 121),(R u14 Z690 14)⟩,⟨Z982,Z1867,Z3559,Z982⟩,⟨(R u85 Z1157 85),(R u37 Z2284 37),Z3990,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1170 85),(R u14 Z2333 14),Z4001⟩,⟨(R u65 Z441 65),(R (R Z1362 u28 28) u155 155),Z2686,(R Z4104 u107 107)⟩,⟨(R u79 Z771 79),(R u127 (R u79 Z1598 79) 127),(R (R u121 Z2945 121) u125 125),(R u79 Z771 79)⟩,⟨Z990,(R u37 Z1876 37),Z3632,Z990⟩⟩,⟨⟨(R u65 Z70 65),Z1213,Z2541,Z4028⟩,⟨Z479,Z1426,(R u126 Z2790 126),(R Z4126 u107 107)⟩,⟨Z820,(R Z1657 u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z820⟩,⟨Z1032,(R u101 Z1934 101),Z3765,Z1032⟩⟩,⟨⟨Z150,Z1235,(R Z2619 u179 179),Z4052⟩,⟨(R u79 Z544 79),(R u85 Z1481 85),(R Z2855 u103 103),Z4154⟩,⟨Z922,Z1734,Z3351,Z922⟩,⟨(R u85 Z1060 85),Z2031,Z3900,(R u85 Z1060 85)⟩⟩,⟨⟨Z186,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2657,Z4072⟩,⟨Z616,(R u126 Z1544 126),(R u57 Z2921 57),Z616⟩,⟨Z956,Z1818,Z3500,Z956⟩,⟨(R u85 Z1107 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3931 u112 112),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1189,(R u14 Z2344 14),Z4009⟩,⟨Z462,(R (R Z1366 u28 28) u155 155),(R Z2697 u124 124),Z4108⟩,⟨(R u14 Z790 14),Z1614,(R u60 (R u57 Z3001 57) 60),(R u14 Z790 14)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z3642,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),Z1218,(R (R Z2562 u58 58) u178 178),Z4035⟩,⟨Z515,Z1434,(R u126 Z2796 126),(R Z4133 u112 112)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),(R u126 (R Z3209 u125 125) 126),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1037,(R u101 Z1940 101),Z3817,Z1037⟩⟩,⟨⟨Z157,(R u57 Z1248 57),Z2644,(R Z4056 u112 112)⟩,⟨Z565,(R u14 Z1503 14),Z2875,Z565⟩,⟨Z927,(R Z1760 u106 106),Z3385,Z927⟩,⟨(R u85 Z1068 85),Z2050,(R Z3909 u112 112),(R u85 Z1068 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1331,(R u60 Z2662 60),(R Z4081 u106 106)⟩,⟨(R u14 Z676 14),(R (R Z1577 u15 15) u63 63),(R u57 Z2926 57),(R u14 Z676 14)⟩,⟨Z968,(R (R Z1839 u44 44) u164 164),Z3517,Z968⟩,⟨(R u21 Z1131 21),(R (R (R Z2192 u44 44) u47 47) u171 171),Z3935,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1195,(R (R (R Z2457 u44 44) u47 47) u176 176),Z4020⟩,⟨(R u14 Z471 14),Z1390,(R u37 (R u21 Z2719 21) 37),(R (R Z4115 u106 106) u112 112)⟩,⟨Z794,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z3014 57),Z794⟩,⟨Z1016,(R u37 Z1906 37),Z3661,Z1016⟩⟩,⟨⟨(R u65 Z116 65),Z1223,Z2589,(R Z4040 u107 107)⟩,⟨Z522,(R Z1446 u124 124),Z2806,(R Z4137 u112 112)⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),Z3319,Z897⟩,⟨Z1041,(R u37 Z1971 37),Z3825,Z1041⟩⟩,⟨⟨Z162,(R u121 Z1268 121),(R u60 Z2649 60),Z4060⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u14 Z1514 14),(R (R Z2885 u64 64) u184 184),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z934 u81 81),Z1771,Z3428,(R Z934 u81 81)⟩,⟨(R u21 Z1078 21),(R u57 Z2067 57),Z3922,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z376 u136 136),Z1337,(R u60 Z2667 60),(R Z4085 u112 112)⟩,⟨(R u14 Z684 14),Z1584,(R u121 Z2930 121),(R u14 Z684 14)⟩,⟨Z972,Z1857,Z3524,Z972⟩,⟨(R u21 Z1144 21),(R (R (R (R Z2270 u106 106) u107 107) u112 112) u124 124),Z3985,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1200,(R u57 Z2490 57),(R Z4024 u107 107)⟩,⟨Z475,Z1421,(R u101 (R u85 Z2745 85) 101),(R Z4119 u106 106)⟩,⟨(R Z802 u15 15),Z1643,(R u121 Z3040 121),(R Z802 u15 15)⟩,⟨Z1024,(R u37 Z1912 37),Z3670,Z1024⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2594,Z4044⟩,⟨(R Z534 u15 15),(R u21 Z1462 21),(R u127 Z2837 127),Z4144⟩,⟨Z904,Z1726,Z3325,Z904⟩,⟨(R u21 Z1049 21),Z2022,Z3868,(R u21 Z1049 21)⟩⟩,⟨⟨Z177,Z1288,Z2653,(R Z4068 u106 106)⟩,⟨Z592,(R u126 Z1533 126),Z2908,Z592⟩,⟨Z944,Z1785,Z3491,Z944⟩,⟨(R u21 Z1082 21),(R u57 Z2080 57),Z3927,(R u21 Z1082 21)⟩⟩,⟨⟨Z405,Z1341,Z2679,Z4091⟩,⟨(R (R u14 Z692 14) u142 142),(R u127 (R u79 Z1589 79) 127),(R u121 Z2937 121),(R (R u14 Z692 14) u142 142)⟩,⟨(R Z983 u81 81),Z1868,Z3560,(R Z983 u81 81)⟩,⟨(R u85 Z1159 85),(R u37 Z2296 37),Z3993,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
