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
private def s2080911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (lf 123708011454609) (lf 581699) (lf 59930162520133)) (node (node (lf 79791760605864921497911300) (lf 548899) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123400) (lf 128107668906183) (lf 110016382146554406048989228)) (node (node (lf 46731190542357) (lf 1925315) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 62128917192777) (lf 2023651)) (node (lf 7969822190145161576596) (lf 12550824091) (lf 123159866572952) (lf 3260675))) (node (node (node (lf 2483200005) (lf 12886081552) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 97926090784102505085681668) (lf 9003074083391570215076)) (node (node (lf 110512261243017) (lf 109962437656616) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 1794253) (lf 9298226494919463764140)) (node (node (lf 99516071190661) (lf 15301640276) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 132505178579089) (lf 2056315)) (node (lf 2214830101) (lf 139100906021045) (lf 8389402709) (lf 3227941))) (node (node (node (lf 2617434119) (lf 12886147096) (lf 2617434119) (lf 2617434119)) (lf 56627600613383) (lf 56630687948871) (lf 132506789404901)) (node (node (lf 2951695233922430500872) (lf 125356405981236) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3288719399) (lf 14027432077) (lf 62129856946225)) (node (node (lf 5838659603) (lf 15772418144) (lf 5838659603) (lf 5838659603)) (lf 134702591025301) (lf 14698569875) (lf 9445872513900345131196)) (node (lf 4228128795) (lf 9298023808193998979228) (lf 6510338135) (lf 3244349))) (node (node (node (lf 22541129293831) (lf 12886179868) (lf 22541129293831) (lf 22541129293831)) (lf 22542538801160) (lf 1646665) (lf 893035)) (node (node (lf 12013707411) (lf 16107700336) (lf 12013707411) (lf 12013707411)) (lf 12819226767) (lf 16040730831) (lf 9445818464107210014896)) (node (node (lf 17593863946248) (lf 138554572243056) (lf 17593863946248) (lf 17593863946248)) (lf 106115288703129) (lf 122609976631495) (lf 17249050865)) (node (lf 6509830169) (lf 106115557171377) (lf 141302345490649) (lf 3293515)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 319523) (lf 1630403) (lf 59380406698020)) (node (node (lf 92919001325703) (lf 14362001443) (lf 92919001325703) (lf 92919001325703)) (lf 483375) (lf 128107668971721) (lf 132507057823949)) (node (node (lf 29139004465157) (lf 16913031292) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766673) (lf 101553310987325458780586000) (lf 2056403)) (node (lf 1269787) (lf 33539064504349) (lf 1007707) (lf 3178761))) (node (node (node (lf 11074084997) (lf 9664364560) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 112713432342661) (lf 61029808136231)) (node (node (lf 112709673787525) (lf 125355600674856) (lf 112709673787525) (lf 112709673787525)) (lf 11879686309) (lf 1925327) (lf 13503521126143666798638)) (node (node (lf 810733704834072708) (lf 16107044948) (lf 810733704834072708) (lf 810733704834072708)) (lf 12148170899) (lf 132506252353681) (lf 2072827)) (node (lf 103914654638235) (lf 139101174472885) (lf 8389402653) (lf 3211559))) (node (node (node (lf 10134560903) (lf 10201235480) (lf 10134560903) (lf 10134560903)) (lf 96218610196615) (lf 98531217821735768159698950) (lf 132506789404841)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3154436111) (lf 1062963875027648652) (lf 62129789599792)) (node (node (lf 712727) (lf 15301697636) (lf 712727) (lf 712727)) (lf 9002857885867424759956) (lf 46734747664404) (lf 1153060609204256956)) (node (lf 6375858209) (lf 12953575611) (lf 123710025195735) (lf 3178821))) (node (node (node (lf 40134925950983) (lf 10469670940) (lf 40134925950983) (lf 40134925950983)) (lf 128104447402149) (lf 43985364631620) (lf 1941739)) (node (node (lf 12013756563) (lf 688195) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 13893165199) (lf 1007715)) (node (lf 119307280507029) (lf 101716906541208) (lf 9076798002144061571270) (lf 17248952513)) (node (lf 53328528777233) (lf 141300197728417) (lf 1153045214564909264) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3277179) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 46734412161093) (lf 130307497681061)) (node (node (lf 92918464454789) (lf 876579) (lf 92918464454789) (lf 92918464454789)) (lf 1925293) (lf 8560262138234951729288) (lf 132507057627309)) (node (node (lf 83417800140907063963435012) (lf 125357748158536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030800529) (lf 114912858284177) (lf 1728691)) (node (lf 120409073885339) (lf 68723570810909) (lf 1126021967331868826) (lf 3244301))) (node (node (node (lf 11074183301) (lf 9664552976) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 1026930679425286276) (lf 60480052314150)) (node (node (lf 112710479093893) (lf 138549740404776) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 1679437) (lf 132507192058031)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 1728595) (lf 2056379)) (node (lf 103914654638229) (lf 103915996946589) (lf 8389238813) (lf 3195179))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 95668787273862) (lf 127008023060679) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 13423345736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4058562945784431820814) (lf 7449747535) (lf 132507192107185)) (node (node (lf 83573018345606) (lf 15435915366) (lf 83573018345606) (lf 83573018345606)) (lf 4228276263) (lf 51682885648454) (lf 16577716415)) (node (lf 423355958903881742) (lf 106115691421857) (lf 15101321423) (lf 3342661))) (node (node (node (lf 40133852209157) (lf 126454307012636) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289445) (lf 43985364615176) (lf 1941613)) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (lf 62125695639569) (lf 53331750412361) (lf 679987)) (node (lf 88520954912905) (lf 4094124083) (lf 9076798002144061472918) (lf 141304224555201)) (node (lf 106113677893785) (lf 7121298999747529801888) (lf 9445746397715736690848) (lf 3162467)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 55530236715013) (lf 9003074085041039229124)) (node (node (lf 110512261111941) (lf 98967321215016) (lf 110512261111941) (lf 110512261111941)) (lf 128655344124076) (lf 745551) (lf 139104127393965)) (node (node (lf 99516071190675) (lf 131954818023496) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 132505178579145) (lf 16443547829)) (node (lf 981886983818403986) (lf 106115557187765) (lf 8389353557) (lf 3277077))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 96216999387271) (lf 109963242962996) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 7315497029) (lf 16040911023)) (node (node (lf 1677910023) (lf 138552827412566) (lf 1677910023) (lf 1677910023)) (lf 32988905898004) (lf 6107619411) (lf 8389615677)) (node (lf 846764701413228692) (lf 7084401006900703232156) (lf 1826911) (lf 3326251))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 22542605918217) (lf 127008023044231) (lf 1049465172316979368)) (node (node (lf 3422740499) (lf 15302393956) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 7449862223) (lf 132507191877809)) (node (node (lf 18143619768329) (lf 16107044971) (lf 18143619768329) (lf 18143619768329)) (lf 3355754518) (lf 122610110881991) (lf 1153058960070918334)) (node (lf 1318945) (lf 141300197744825) (lf 1843297) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 138548935098396) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 110514274869385) (lf 68727060930637)) (node (node (lf 46731190509587) (lf 15435874371) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 62127843434513) (lf 2007267)) (node (lf 119307817394313) (lf 8254906427) (lf 119311441666201) (lf 3187075)) (node (lf 123708011454621) (lf 9445602264933327044768) (lf 106993846205060452603936802) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (lf 864779649611399312) (lf 680003) (lf 55531981545509)) (node (node (lf 84122371432583) (lf 1597475) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034107016) (lf 119310502125705) (lf 110016824881924623630434348)) (node (node (lf 29138736029701) (lf 16107044931) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 53331750363153) (lf 2023635)) (node (lf 7969822186296669536392) (lf 16845856923) (lf 1794139) (lf 3293443))) (node (node (node (lf 4630683653) (lf 9664225296) (lf 4630683653) (lf 4630683653)) (lf 88255274414894044026257412) (lf 97926681079912863791333380) (lf 9003074085041038983332)) (node (node (lf 7379382255801213173892) (lf 11274977320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009381) (lf 1925325) (lf 1957999)) (node (node (lf 99516339626117) (lf 15435874388) (lf 99516339626117) (lf 99516339626117)) (lf 483379) (lf 132506252353737) (lf 8389615707)) (node (lf 4093911069) (lf 139100906021021) (lf 6510256157) (lf 3309861))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (lf 6912598055) (lf 56630687883271) (lf 128108608659657)) (node (node (lf 2951695242168969052168) (lf 126455917625396) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 4228259887) (lf 15906480325) (lf 62129722499121)) (node (node (lf 5838659603) (lf 131956428636256) (lf 5838659603) (lf 5838659603)) (lf 103915996881045) (lf 5704933445) (lf 1153060609606975676)) (node (lf 2214780943) (lf 1564735) (lf 6510338127) (lf 3277117))) (node (node (node (lf 40133315338247) (lf 10469531676) (lf 40133315338247) (lf 40133315338247)) (lf 26391030841352) (lf 44535120453701) (lf 909419)) (node (node (lf 14161191059) (lf 16913006716) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 14027448463) (lf 9445818464107209818288)) (node (lf 17593863929864) (lf 101716973658265) (lf 122609976631447) (lf 17249050849)) (node (lf 6509830161) (lf 141300197728441) (lf 141302345441489) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 417827) (lf 1728707) (lf 55531914428452)) (node (node (lf 110511187370119) (lf 15033172003) (lf 110511187370119) (lf 110511187370119)) (lf 10994736881380318609442) (lf 8560262142083443769540) (lf 132507057823917)) (node (node (lf 46731190509573) (lf 13422461000) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607917) (lf 101553901350691461298487312) (lf 2056371)) (node (lf 1946378259) (lf 68723570860085) (lf 14967070875) (lf 3211529))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 125907571875973) (lf 60480052543558)) (node (node (lf 95118293082253) (lf 11275165736) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 1794243) (lf 13503516619794991923246)) (node (node (lf 1237015) (lf 16912449620) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 8855446076609906966728) (lf 16980599003)) (node (lf 86322065875085) (lf 106115557073053) (lf 8389304397) (lf 3227943))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 118211393167559) (lf 128108608430249)) (node (node (lf 7674638247921714299016) (lf 138550545711156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468967) (lf 1695823) (lf 62129655382064)) (node (node (lf 5838659591) (lf 15772450916) (lf 5838659591) (lf 5838659591)) (lf 9002839869819446395028) (lf 1761367) (lf 17248936159)) (node (lf 6375858203) (lf 12953575599) (lf 15101321435) (lf 3227973))) (node (node (node (lf 13745036271621) (lf 117658213859356) (lf 13745036271621) (lf 13745036271621)) (lf 97318121824393) (lf 360328107062231048) (lf 1958123)) (node (node (lf 14161240211) (lf 1597524) (lf 14161240211) (lf 14161240211)) (lf 62125695688721) (lf 16040845519) (lf 1007667)) (node (lf 101715631349911) (lf 105565532782744) (lf 8191327264458147414166) (lf 17248821441)) (node (lf 53328528744465) (lf 141300197695665) (lf 1013431976446263456) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3309947) (lf 1597575) (lf 1597575)) (lf 55528357437477) (lf 55530505183301) (lf 130307766132933)) (node (node (lf 110510650499205) (lf 1925155) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 8560262142083443769480) (lf 139104127590605)) (node (node (lf 83418980732527781374738436) (lf 126457259802696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607889) (lf 132506252353743) (lf 9224480056518695862450)) (node (lf 102265051635858) (lf 68723570745373) (lf 6510305365) (lf 3326223))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 1026932878448541828) (lf 131407277777095)) (node (node (lf 918828891648401540) (lf 12886376500) (lf 918828891648401540) (lf 918828891648401540)) (lf 11611185293) (lf 5436448837) (lf 16175194319)) (node (node (lf 1677910023) (lf 14362173526) (lf 1677910023) (lf 1677910023)) (lf 32988906012708) (lf 5839167571) (lf 16846119099)) (node (lf 103914386137229) (lf 139100905971885) (lf 12839366270349736509468) (lf 3244331))) (node (node (node (lf 13355835527) (lf 10201423896) (lf 13355835527) (lf 13355835527)) (lf 126455515504774) (lf 118210990497927) (lf 132506789159081)) (node (node (lf 1204243) (lf 1572948) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 6375989319) (lf 141303419363561)) (node (node (lf 117657878806662) (lf 15772467302) (lf 117657878806662) (lf 117657878806662)) (lf 4228276247) (lf 51682885648406) (lf 16040845503)) (node (lf 423372451980984342) (lf 141300197744829) (lf 14967070935) (lf 3211591))) (node (node (node (lf 40134925950981) (lf 10469859356) (lf 40134925950981) (lf 40134925950981)) (lf 128104447385737) (lf 114912455614661) (lf 68727060930661)) (node (node (lf 29138736029715) (lf 15033983072) (lf 29138736029715) (lf 29138736029715)) (lf 11215841098488869093392) (lf 62127843434569) (lf 67076786634802)) (node (lf 101715631349909) (lf 8254890043) (lf 9076798001593970114710) (lf 141303419248833)) (node (lf 123705863938201) (lf 9445602264933595545776) (lf 1153045214162190496) (lf 3228003)))) (node (node (node (node (lf 1409359877) (lf 9663963152) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 55531042086981) (lf 9003074085041039229092)) (node (node (lf 92919001391241) (lf 12886278184) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 12175328519692063703106) (lf 9298240007368016167084)) (node (node (lf 99516339626131) (lf 138551887888456) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 114912724066449) (lf 2023655)) (node (lf 119859250946194) (lf 106115557187741) (lf 6107602973) (lf 3277083))) (node (node (node (lf 1543577607) (lf 10200834072) (lf 1543577607) (lf 1543577607)) (lf 3154452519) (lf 56630687899719) (lf 9076843046387410583718)) (node (node (lf 113809185431687) (lf 12080283700) (lf 113809185431687) (lf 113809185431687)) (lf 15906218125) (lf 893005) (lf 16040714415)) (node (node (lf 47830433718279) (lf 125359358771296) (lf 47830433718279) (lf 47830433718279)) (lf 101716973740181) (lf 5839151123) (lf 8389500989)) (node (lf 846764701413228684) (lf 9298023808194401697948) (lf 53332690034775) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 10469269532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786663433) (lf 7896134315035445444742) (lf 1080992019110232232)) (node (node (lf 3025491222364862709779) (lf 15436611686) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226791) (lf 4058707078566841466894) (lf 132507057856721)) (node (node (lf 18143619751945) (lf 16108052592) (lf 18143619751945) (lf 18143619751945)) (lf 4161060886) (lf 122610110881943) (lf 1153058959534047422)) (node (lf 2214830105) (lf 106115691323553) (lf 6510338081) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 11274616867) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 119311039013063) (lf 68727060930605)) (node (node (lf 46732801122323) (lf 15436636262) (lf 46732801122323) (lf 46732801122323)) (lf 97318524493969) (lf 53331750395977) (lf 2007251)) (node (lf 119309428007049) (lf 12819341499) (lf 123709622395033) (lf 3195139)) (node (lf 106113677861009) (lf 9445602263833815416992) (lf 15504023779) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 1008894837687255184) (lf 811075) (lf 59930162274341)) (node (node (lf 92918464454791) (lf 13422362659) (lf 92918464454791) (lf 92918464454791)) (lf 385069) (lf 128106595147913) (lf 110016824868412175078228012)) (node (node (lf 46730922074117) (lf 16107724912) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 62127843385361) (lf 2023603)) (node (lf 7969822190145161576584) (lf 9224227824150620029082) (lf 778331) (lf 3326211))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 97926681115943859833552900) (lf 1892455)) (node (node (lf 9887797121271134789636) (lf 117659019165736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234853) (lf 1695939) (lf 62129856897103)) (node (node (lf 702645114753925252) (lf 876628) (lf 702645114753925252) (lf 702645114753925252)) (lf 417811) (lf 123709085524113) (lf 8389615675)) (node (lf 4093878293) (lf 106115557138605) (lf 8389402701) (lf 3326245))) (node (node (node (lf 4765048839) (lf 13087473688) (lf 4765048839) (lf 4765048839)) (lf 6912532487) (lf 98530627489893313900199942) (lf 128108608659625)) (node (node (lf 114910844559497) (lf 12080472116) (lf 114910844559497) (lf 114910844559497)) (lf 7449485359) (lf 13758931085) (lf 62129789829200)) (node (node (lf 188423) (lf 138553498501216) (lf 188423) (lf 188423)) (lf 6936804533563976614036) (lf 5704933397) (lf 1153060609606910140)) (node (lf 4228128791) (lf 516155) (lf 6376087639) (lf 3326269))) (node (node (node (lf 22541666164743) (lf 13087506460) (lf 22541666164743) (lf 22541666164743)) (lf 26391030824968) (lf 40136939708425) (lf 876643)) (node (node (lf 10403111059) (lf 13422362691) (lf 10403111059) (lf 10403111059)) (lf 16040452239) (lf 14966972615) (lf 9445818464106941382832)) (node (lf 88520954929301) (lf 106115288604825) (lf 118211661586583) (lf 17249050817)) (node (lf 18143888220177) (lf 106115557105825) (lf 123709622460577) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 811043) (lf 1859779) (lf 486444291670442020)) (node (node (lf 110512261111943) (lf 15301640227) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 7969930299079227113608) (lf 139104396091597)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 123709085573321) (lf 1859795)) (node (lf 10404369013426366930962) (lf 33538661785629) (lf 14698569883) (lf 3227913))) (node (node (node (lf 11074117765) (lf 123154966773776) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 125907840311429) (lf 60480052543526)) (node (node (lf 112710479126669) (lf 15771959336) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 1925339) (lf 16175194343)) (node (node (lf 1677910035) (lf 123159664394326) (lf 1677910035) (lf 1677910035)) (lf 102266662445202) (lf 8265082710607389065360) (lf 16980598971)) (node (lf 103914386186389) (lf 139101174472877) (lf 5704884253) (lf 3309863))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 127007486189767) (lf 132506789388489)) (node (node (lf 7674638256168252850316) (lf 1572931) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243471) (lf 5436465223) (lf 132507192107241)) (node (node (lf 118207768879251) (lf 131956697071716) (lf 118207768879251) (lf 118207768879251)) (lf 9002857884217955877012) (lf 47834326425623) (lf 17248936127)) (node (lf 6375858199) (lf 105565935583406) (lf 123710025162959) (lf 3260741))) (node (node (node (lf 22541129293829) (lf 123155772080156) (lf 22541129293829) (lf 22541129293829)) (lf 128104984289447) (lf 40136872591368) (lf 1925347)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055115281) (lf 16040714383) (lf 811091)) (node (lf 119307817394327) (lf 1531963) (lf 9076798002144061571222) (lf 141304224686305)) (node (lf 10625756950164750401552) (lf 141300197695649) (lf 1153045214564909216) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3342715) (lf 1597587) (lf 1597587)) (lf 29139809902597) (lf 55531042054213) (lf 130307766132901)) (node (node (lf 92919001325701) (lf 16107044899) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 8560262142083443753096) (lf 139104127590573)) (node (node (lf 83418980840616371454885892) (lf 13422649416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8855301943827497320616) (lf 123709085573265) (lf 16980549861)) (node (lf 119857237680274) (lf 11658617006051033448476) (lf 8389402715) (lf 3178773))) (node (node (node (lf 13221798021) (lf 131951059927056) (lf 13221798021) (lf 13221798021)) (lf 810742502202318980) (lf 1630279) (lf 131407143297191)) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 663629) (lf 16175194287)) (node (node (lf 204823) (lf 15772336214) (lf 204823) (lf 204823)) (lf 32988906012692) (lf 6107603027) (lf 2072701)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 12839492374438240419868) (lf 3260715))) (node (node (node (lf 11208417415) (lf 15771828248) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 127007083520135) (lf 1080992019110461640)) (node (node (lf 1543675923) (lf 14362869846) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 7449731143) (lf 132507192074449)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 4161159206) (lf 47834259308566) (lf 1153058960071049438)) (node (lf 423372451980951566) (lf 106115691389105) (lf 14967038159) (lf 3227975))) (node (node (node (lf 22541666230281) (lf 15771861020) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222793) (lf 119310502125765) (lf 62129722662989)) (node (node (lf 46730922074131) (lf 15301640259) (lf 46730922074131) (lf 46730922074131)) (lf 11216124826914795126824) (lf 62128917192783) (lf 2023669)) (node (lf 119307817394325) (lf 4228341811) (lf 123709622509769) (lf 1157563658807279808)) (node (lf 106113677893777) (lf 9445602264933595545760) (lf 1859683) (lf 3309923)))) (node (node (node (node (lf 2483101701) (lf 92368640737296) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 46734412128261) (lf 8707908163813707907236)) (node (node (lf 110511187435657) (lf 11274838056) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 1695949) (lf 8855504637150434525356)) (node (node (lf 86321931657349) (lf 14362001492) (lf 86321931657349) (lf 86321931657349)) (lf 434227) (lf 132506252353741) (lf 2023639)) (node (lf 1286173) (lf 139101174472891) (lf 8389353501) (lf 3326241))) (node (node (node (lf 2617319431) (lf 92369177608216) (lf 2617319431) (lf 2617319431)) (lf 2751782919) (lf 47833655336967) (lf 9076870068535266164902)) (node (node (lf 113811198713999) (lf 117659824472116) (lf 113811198713999) (lf 113811198713999)) (lf 8707709976289488437388) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 5838675991) (lf 126458870415456) (lf 5838675991) (lf 5838675991)) (lf 99517816152213) (lf 14698602707) (lf 68727664902204)) (node (lf 846764701413179532) (lf 9298023808194401632412) (lf 6510338139) (lf 3309873))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 8486430125394151096454) (lf 1080992018976014504)) (node (node (lf 10134659219) (lf 1572971) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 14027448519) (lf 141303419314353)) (node (node (lf 17593863946260) (lf 16912449643) (lf 17593863946260) (lf 17593863946260)) (lf 34088216215574) (lf 135804250415303) (lf 1153056760510791870)) (node (lf 6509830173) (lf 141300197744817) (lf 6510223393) (lf 3244363))) (node (node (node (lf 79790579942186610048679940) (lf 12080021539) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560081976655523119240) (lf 128107132035271) (lf 68726792429645)) (node (node (lf 15944596496389) (lf 1925187) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849705) (lf 62127843418185) (lf 2007219)) (node (lf 6789122479188201341064) (lf 12685107355) (lf 123159866687688) (lf 3227907)) (node (lf 123705863905425) (lf 1597507) (lf 1053968771944571074) (lf 3309933))))) (node (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (lf 303139) (lf 1614019) (lf 59380406698052)) (node (node (lf 110510650499207) (lf 688163) (lf 110510650499207) (lf 110510650499207)) (lf 385059) (lf 119310502109321) (lf 139104396091621)) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 62128917192721) (lf 2056419)) (node (lf 7969822190145161560200) (lf 1548349) (lf 745555) (lf 3350935))) (node (node (node (lf 10000343173) (lf 109960827043856) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 125907840344261) (lf 56631493189671)) (node (node (lf 86321394720901) (lf 123156577386536) (lf 86321394720901) (lf 86321394720901)) (lf 7315365933) (lf 1794255) (lf 62129856897071)) (node (node (lf 810731505810817156) (lf 1925204) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550840499) (lf 132505178546321) (lf 13946297033705294348346)) (node (lf 88521223397525) (lf 106115557138589) (lf 6510190621) (lf 3162407))) (node (node (node (lf 9597689991) (lf 109961363914776) (lf 9597689991) (lf 9597689991)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 132506789404873)) (node (node (lf 6493974569610265067656) (lf 15772057652) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 15906480269) (lf 62129789829168)) (node (node (lf 5838659591) (lf 126459138850916) (lf 5838659591) (lf 5838659591)) (lf 9002857885867424759972) (lf 5704818709) (lf 1139548161054703804)) (node (lf 6375612439) (lf 516143) (lf 6376054863) (lf 3350935))) (node (node (node (lf 40133852209159) (lf 109961632350236) (lf 40133852209159) (lf 40133852209159)) (lf 97318121824421) (lf 44535120437257) (lf 1007723)) (node (node (lf 12013723795) (lf 13423370312) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 16040714439) (lf 9445818463007429755056)) (node (lf 101715094462613) (lf 105565532881064) (lf 122609976533143) (lf 17248952545)) (node (lf 53328528777241) (lf 141300197728433) (lf 141302345375905) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1613893) (lf 59380406452260)) (node (node (lf 84122371432581) (lf 15435874339) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 8560226109437932765320) (lf 139104396091565)) (node (node (lf 46732801122309) (lf 123158724870216) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607913) (lf 132505178595529) (lf 1859763)) (node (lf 120407060603027) (lf 68723570810925) (lf 16846119067) (lf 3326217))) (node (node (node (lf 13221601413) (lf 126453501706256) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 918844288368394372) (lf 56631426072614)) (node (node (lf 95118293049477) (lf 131952670539816) (lf 95118293049477) (lf 95118293049477)) (lf 15906250925) (lf 1053962173398220994) (lf 132507192058063)) (node (node (lf 1677910035) (lf 125358687682646) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 8855378520966094717072) (lf 2056411)) (node (lf 88521223348365) (lf 139101174472861) (lf 8389304349) (lf 3162411))) (node (node (node (lf 10134610055) (lf 125354526933016) (lf 10134610055) (lf 10134610055)) (lf 127005338427527) (lf 113812943986823) (lf 132506789388457)) (node (node (lf 7674638256168252850312) (lf 1597632) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 6376005711) (lf 132507192107217)) (node (node (lf 118207768879239) (lf 138553766936676) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424645268) (lf 52232641372183) (lf 17248805055)) (node (lf 279240770828025870) (lf 106115691421873) (lf 15101321431) (lf 3293509))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 97318121808009) (lf 43985364631560) (lf 2056427)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 1712209) (lf 811059)) (node (lf 119309428007063) (lf 4228358203) (lf 9076770979996205891734) (lf 141304224686273)) (node (lf 88521223381137) (lf 141300197630113) (lf 1153045214564843680) (lf 3318163)))) (node (node (node (node (lf 106662426886276) (lf 83572547584016) (lf 106662426886276) (lf 106662426886276)) (lf 55528894308389) (lf 46734143692805) (lf 128108474179749)) (node (node (lf 110511187370117) (lf 16912449571) (lf 110511187370117) (lf 110511187370117)) (lf 1925307) (lf 647245) (lf 130307497500845)) (node (node (lf 86321931657363) (lf 15772221512) (lf 86321931657363) (lf 86321931657363)) (lf 8855234388183685070992) (lf 123709085556937) (lf 16980549813)) (node (lf 119859250954395) (lf 11658900734477227884572) (lf 6510305309) (lf 3227925))) (node (node (node (lf 7231862348606289805445) (lf 138548129792016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026915284316102788) (lf 47834058006599) (lf 9076870068535266394310)) (node (node (lf 9961593105863934074886) (lf 13087703092) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992653) (lf 630853) (lf 16040911055)) (node (node (lf 5838675991) (lf 131955757547606) (lf 5838675991) (lf 5838675991)) (lf 29140413874196) (lf 5704933395) (lf 8389615725)) (node (lf 720662262378037388) (lf 139100905906333) (lf 12839492371139302883356) (lf 3309867))) (node (node (node (lf 13355901063) (lf 131951596797976) (lf 13355901063) (lf 13355901063)) (lf 26940786663461) (lf 127008023109831) (lf 1080992019110461608)) (node (node (lf 3422724115) (lf 15033958496) (lf 3422724115) (lf 3422724115)) (lf 11879702671) (lf 5302181903) (lf 132507192074417)) (node (node (lf 18143619768341) (lf 138553901154406) (lf 18143619768341) (lf 18143619768341)) (lf 4161159190) (lf 51682885550102) (lf 1153058960071049406)) (node (lf 423372451578298382) (lf 106115691389089) (lf 1008928926708973774) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 131951865233436) (lf 40133852274697) (lf 40133852274697)) (lf 128105521225897) (lf 128106595147973) (lf 62129722662957)) (node (node (lf 29139004465171) (lf 15302418532) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126800) (lf 53331750412305) (lf 2056437)) (node (lf 119307280490633) (lf 4228341787) (lf 123709622509721) (lf 3162371)) (node (lf 123705863938193) (lf 9445602264933595480224) (lf 6913040483) (lf 3342691)))) (node (node (node (node (lf 4630585349) (lf 98965710602256) (lf 4630585349) (lf 4630585349)) (lf 88253503491431971867082756) (lf 55531042021381) (lf 9003056068993060733092)) (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 1679555) (lf 9298240007368015970476)) (node (node (lf 99516339658901) (lf 15033172052) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 123709085556881) (lf 16577781975)) (node (lf 4093878299) (lf 103916399665309) (lf 6510256205) (lf 3178789))) (node (node (node (lf 4764803079) (lf 98966247473176) (lf 4764803079) (lf 4764803079)) (lf 6912548903) (lf 56629748359175) (lf 9076870067985174806694)) (node (node (lf 113261375774854) (lf 123157382692916) (lf 113261375774854) (lf 113261375774854)) (lf 1433647) (lf 15906513101) (lf 1974385)) (node (node (lf 188435) (lf 15033262176) (lf 188435) (lf 188435)) (lf 103916265447589) (lf 14430134419) (lf 1153060609606975724)) (node (lf 2214813719) (lf 9298010295745849426076) (lf 53332690001999) (lf 3178813))) (node (node (node (lf 13745036271623) (lf 98966515908636) (lf 13745036271623) (lf 13745036271623)) (lf 26391030841380) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 10403094675) (lf 1925312) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 14966989007) (lf 9445818464107210014928)) (node (node (lf 13745371906056) (lf 16913358972) (lf 13745371906056) (lf 13745371906056)) (lf 106115288703145) (lf 119311441649815) (lf 1126035162746568894)) (node (lf 2214797329) (lf 141300197744801) (lf 53332622835744) (lf 3260747))) (node (node (node (lf 79791760533807327459983364) (lf 1572899) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118005452542083208) (lf 114912455614601) (lf 68726792429613)) (node (node (lf 29139004497941) (lf 1597547) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 62128917192781) (lf 2056439)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 119311374549144) (lf 3252619)) (node (lf 123708011454617) (lf 565315) (lf 1876069) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1542393c6670e4d 0x1bf41a749638876 0x48c1148345868a 0x259e299855292cb) (w 0x25a615882b30369 0x25ae1e483cb0531 0x1d124b6c76b0be5 0x155a3a2c7490dee)) (q (w 0x41c19a47498b82 0xd841a4496f863a 0x17542b44971874e 0x1bbc1ac49738e3a) (w 0x41c0ae49758c5e 0x187437c862292ef 0x188e09e815c8c3b 0x25e638187090ea9))) (q (q (w 0x37e0d380df0325 0x6dc0de837d0335 0x25f6378855292f7 0x5244bfc31d06ad) (w 0x260e38e856c9303 0x261629981490aa9 0x15ae2b587030ae1 0xcd22b8c5cd0896)) (q (w 0x4dc3a4498781fe 0x24ac34389208e93 0xd8444d49899252 0x17dc315498b86c6) (w 0x1ca43b28742931b 0x26462998550931f 0x1d0a4c9c80f0fb5 0xea44c749958e52)))) (q (q (q (w 0x266638b898e932f 0x1dac2f6499b8752 0x1ca41d98742933b 0x15ec485499f8ec6) (w 0x15e449649a1923e 0x15ec48649a3921e 0x182a4d1c9a30aee 0x194446c49a58dda)) (q (w 0x18624d3c89b11a2 0x114431d49a98d0e 0x26b6228856e9357 0x262c41e835f1081) (w 0x23442bd88d6935f 0x26ce39487409363 0x894115894b0531 0x26de229856a936b))) (q (q (w 0x1d8c4ca49b98b9e 0x26f638283489377 0x25aa4dfc3030531 0xb241aa49c1924e) (w 0xc3c1fd42c9859a 0x270e29185f2859b 0x1d1a4e2c31d066d 0x1a1c3a249c78ce2)) (q (w 0x1bf438587409393 0x273611c83549397 0x262c45983651131 0x273e38b88ba9317) (w 0x126c3db87ef0fc1 0xca41a449d18516 0x275618783f293a7 0x1d0a4ebc453002d))))) (q (q (q (q (w 0x276e38b89d98752 0x1ee614587870f71 0xea4112896b07e5 0x277e377860a93bb) (w 0x27861da87170e85 0x22ea4f1c72d0531 0x124a4f2c869023e 0xa624f3c491097a)) (q (w 0x1bec3a149e98552 0x1a343a249eb8ade 0x27be299854893db 0x213a4f8c72913c1) (w 0x7fc45949f38ce6 0x10244eb49f5917e 0x247c0ff88d293af 0x24b40ff88d493ef))) (q (q (w 0x7cc0f888d693f3 0x27f6338874493f7 0x16424dbc5c9136d 0x1bc42a449ff8e56) (w 0x1ede3db828a9403 0x164237ec6fd0e7d 0xa0a501c541031e 0x61a502c303044a)) (q (w 0xfea503c1f1023e 0x5fa504c1f1075e 0xb4c1f84a0b813a 0x3bc0c14a0d85b6) (w 0x4740c34a0f8256 0x1cce39987129423 0x264e24d89931001 0x205a509c7290ea9)))) (q (q (q (w 0x202c3be4a1580f2 0x286600487b3142f 0x186430f82b50d3d 0xe841d982989437) (w 0x2450b87dc943b 0xc741994a178936 0x288640587dc943f 0x1862511c6e90c11)) (q (w 0x1cb43894a258d26 0xc741aa432b8656 0xe8c1db8298944f 0xede3c387848747) (w 0x181a3c2c32901d9 0x46c4e947878dda 0x28a610b825e93a7 0x1c4a515c6ed0a91))) (q (q (w 0x85c3054a2d8e56 0x236420a88d0945f 0x28ce1c383f69463 0x1b8426e8691095d) (w 0x1b7a51ac4090dca 0xa6251bc6e5055e 0x141c2ef4a398e62 0x28f6080885e9477)) (q (w 0x1df63bf877d0011 0x1dfe16d82d307ed 0x1b8437284bf0d41 0x28fe03a81608d43) (w 0x11b2399c53d0e65 0x10544604a4180f6 0x4ac0ae4a439172 0x291e1258298948b)))))) (q (q (q (q (q (w 0x2712524c50108dd 0xc340684a4b820e 0x286650c828a949b 0xa2a527c50108d1) (w 0x1bbc1aa47b38f66 0x294e374860694a3 0xa623eec7dd0935 0xe7c14c4a558732)) (q (w 0x237c4308a578762 0x296e20a846894b3 0x186a52ec70b0699 0x280419b4a5f8d2e) (w 0x298e080886694c3 0xcda532c2b10691 0x41c51e4a67820e 0x29a605381bc947b))) (q (q (w 0x22535c31b0699 0x21e23bbc7790eee 0xe1c1f847798b46 0x29be09e855494db) (w 0x299a51cc66f1471 0x20aa538c2070416 0x4e40b04a7380ea 0x29de077815c94eb)) (q (w 0xd6a53cc7290ead 0x168c4354a7b8786 0x29fe18e835894fb 0x2a062aa86f106b1) (w 0x332541c10302c5 0x2b42954a858156 0x2a1e0f780c7019e 0x5f2544c08f0191)))) (q (q (q (w 0x43419a4a8b8256 0x1c4a547c391151b 0x1cf21c0c3830702 0x61a548c67b071e) (w 0xe9452a4a938142 0xeec14783c094ab 0xf0637786088777 0x12fc3704a95866e)) (q (w 0xb7405f4a978dca 0x2a6603d826285bb 0x155454dc6ed0c55 0xfd417f8a54953b) (w 0x1a544b54a9f87f2 0x1ca41d4874107ea 0xfec184896a9543 0x1c3c3104aa387ea))) (q (q (w 0x1c2c1548346954b 0xa62553c2af0e82 0xaac18b4aa98d72 0x2aae1fc83f505b2) (w 0x15a2556c5cd0ad1 0x1522557c53d0b92 0xd124d2c415134a 0x209a558c3fb0552)) (q (w 0x2952559c07b00ea 0xa6255ac3a912be 0x152255bc39b0756 0x8dc1a34ab99462) (w 0xfea55dc28f064e 0x83c1a24abd83f2 0x2b061d383f0957f 0xfe2561c6ed0c5d))))) (q (q (q (q (w 0x145c2f94ac58602 0x2b263388740958f 0x11842998a430a91 0x144c2e685f09597) (w 0x2b3e04b8a10959b 0x18fa568c6730e79 0x13bc2f94ad3886a 0x2b5e351875495ab)) (q (w 0x2b660c280270301 0x11c256dc11f0689 0x2b7e03c8add8a0a 0xd22570c2d307f1) (w 0x152407787430e16 0x2b96561855495c7 0x2b9e01380290689 0x1d7a574c5cf0ad1))) (q (q (w 0x3bc55f46358c6a 0x2bae02a8250957f 0x1a1c3a04aed85b6 0x2bc621d855495df) (w 0x27a2579c77113c1 0x13431d49e985aa 0xd3c19389e895eb 0x196a1a7c3fb0692)) (q (w 0x1c1c3ab4af78c7e 0xd1a57cc71b0c7e 0x1d5a57dc6f90e1e 0x12fc2f94afd85b2) (w 0x193429186e495ff 0xede1db80089603 0x2c0e2fd871b0c71 0x11c2582c5cf0ad5)))) (q (q (q (w 0xf0c1fa4b0780f2 0x14143654b09870e 0x2c3614983bc9617 0x2c3e38c82330695) (w 0xd2a588c5f70c59 0x173c4c14a6594ca 0x3400581529627 0x2c562fb862e82a7)) (q (w 0xbc442b4b178876 0x28e43ab4b19902e 0x20a417889289637 0x148c3238492963b) (w 0x440058124963f 0xeb41ce8298824b 0xa3414983be9643 0x2c8e2fd8636877f))) (q (q (w 0x2084592c2f111c1 0x2c7e22a8b1e964f 0x1d743ac86b51471 0x18fc47d84ae9653) (w 0x1d5433787070e5e 0xd5c1e187589657 0x1f2a596c6eb0e42 0x108c510c49b1442)) (q (w 0xe9418583fa965f 0x1c2c33487409663 0xea41fa8349069e 0x1d6c37f875c869f) (w 0x246c20a894e8eb7 0xb415982368ebb 0x14602882dc9667 0x1af216ec40908bd))))))) (q (q (q (q (q (q (w 0x102422e445f8cd6 0x17f620685fc88bb 0x10ca22dc40908b5 0x101c2174433880e) (w 0x10c62038430885f 0x1a722b8c5750ae1 0x19a434f469d8cd2 0x1a6e334869a8d3f)) (q (w 0x1a1235ec11f12e1 0x198434146858cc2 0x1a0633086808d07 0x1092123c209048d) (w 0xffc211442587fe 0x111620084448847 0x111a224c4010891 0x81c10f44478802))) (q (q (w 0x1aa633186a8843f 0x1aaa210c3ff0841 0x19942fc46ab8cc6 0x88610382208bf3) (w 0x267a111c2070445 0x15d44dc49718e2e 0x26e61b08a06933f 0x2a9a502c35f1409)) (q (w 0xa4451a4a078766 0x2a8638a8aa0946b 0x22553c71715c5 0x1dec00447838f06) (w 0x263c080088ef7 0xa2a3c0c7af0515 0x1ed414547af8f62 0x1ec63ec849a8517)))) (q (q (q (w 0x126a3dac7db0935 0x1f8424d47d98fbe 0x126e3f1849a8fb7 0x17e23efc7f30bf1) (w 0x1fd42fc47e18fee 0x17e63f885f88fc7 0x1c9a3f8c8110e4d 0x204c39347f3902a)) (q (w 0x1e9e40687a68e4f 0x1ec23c0c80d0f01 0x20342fc47b1901a 0x1dee407877a8bf3) (w 0x1ed23d7c80f0f5d 0x202c3c647b5901e 0x1e5e40587968f1b 0x1eaa3d0c80b0f41))) (q (q (w 0x202c3e547ab9016 0x1f5640587d48f97 0x1f323efc80b0fbd 0x201400447cd900a) (w 0xa2e402828a8013 0x1f3a3ecc8050fb1 0x1fbc3c147cf8fde 0x1f6e3f787da8f07)) (q (w 0x1e923c9c7c70f25 0x1f1c3c747a58f8e 0x1f163e387c48f1f 0x5a3cec7c70f39) (w 0x129400b47c79202 0x102e2058016894b 0x5a203c407002d 0x23fc00b47ef9106))))) (q (q (q (q (w 0xff61fe80168feb 0x5a204c409002d 0x127c00b440d881a 0x12ae2558016893f) (w 0x5a3fbc89f002d 0x239c00b480591ee 0x203647580169017 0x5a407c8cf002d)) (q (w 0x241400b48119212 0x205647780169027 0x5a441c8fb002d 0x23cc00b4845908a) (w 0x22de45b8016913f 0x5a412c825002d 0x54257401790ca 0x3e00784ae802b))) (q (q (w 0x1f82009c013095d 0x8343f144af841a 0x17e610685f88fc3 0x281a3efc20d0fbd) (w 0xd7c4ee47e38e2e 0x233e3b28aa090cb 0x183a473c2171529 0x277c19948eb842e)) (q (w 0x22c58f48ef842e 0xc8418f8a1891e7 0x2994014823691ef 0x10ac24a48fb8696) (w 0xd5a47fc64d0a46 0x174400949018292 0xae43a149058b96 0xef41a449098d3a)))) (q (q (q (w 0xef6385873114ca 0xd2a4eec31d0669 0x15224efc22b0652 0x19cc5854a07821a) (w 0x192435686e0952b 0x1d6417183cc9543 0x1df2571c7291426 0x154c2ab853b087a)) (q (w 0x171c2e287da963f 0xef637b83bc966b 0x17a2484c9090e7d 0xcca59bc5d10a26) (w 0xf2c1fc4b39842e 0x2b443758b389677 0x2cfe27780d0967b 0x2d0616a82e1018d))) (q (q (w 0xc9c5a1c031068d 0x1f8c16a82991576 0xd3e1a783fb07ea 0x6f23f1c7c90841) (w 0x285a55dc3451666 0xd5a50bc5370a6a 0x140423843c18782 0x2d1e0808162968b)) (q (w 0x182a5a4c36f13a1 0x1bfc3a14b4b841e 0x2d3e5008334969b 0x1d143a182af13c5) (w 0x2d46394875893c7 0xd3a5a9c6a30d8d 0x8da1a7c3a90e2e 0xd1c1a48031056a)))))) (q (q (q (q (q (w 0x2d563a287430e16 0x2d5e18482ff0531 0x2ccc132805d01a1 0x1df25acc255041e) (w 0xf0c1f84b5b825e 0x2d7e11f862c96bb 0x19725b0c76511a5 0x126a5b1c63f08a2)) (q (w 0x1d1a5b2c4f509fe 0x2b41a6869d0e16 0x1c5c0de8b330156 0x2d9e384856e9667) (w 0x58a5b4c25b06b5 0x8fc5884b6b81fa 0x271e4e386ca96db 0x18e25b7c7171329))) (q (q (w 0x95c30485f516c6 0x28625b1c2550472 0xd5410c8b718646 0x1b045b14b7384c2) (w 0x248c38f86bf0d46 0x18225b1c921047e 0x4bc3778b7304ba 0x2d8c1ad83550272)) (q (w 0x23a444389210d82 0x1b0617782e9124a 0x234a5b0cb6116dd 0x1b1a5b0cb610752) (w 0x97a5b1c6610cc6 0x126a5b7c209040e 0x2ccc4314b738b26 0x208c2a480ef0202)))) (q (q (q (w 0x18fa599c40307fe 0x1ff43424b7588a2 0x4e41db47fd8fb6 0x58c0b0810501ea) (w 0x4bc07a815c96ef 0x1bc03283b696f3 0x1d1a5bbcb7916ee 0xc941ab4a5d94ba)) (q (w 0x15225bec12f16f7 0x7645224b7f81de 0x2e0633889b2948b 0x1b2a5c1c71d16a1) (w 0x2e043034b8593fa 0x2e061ff840511ea 0x2d925c3c12d02b9 0x2e145c4c59316ee))) (q (q (w 0x2d8c38b8b8103c2 0x2e063b28b6116de 0xd5a5c5c13502b9 0x2afc3054b8d8de2) (w 0xffc20288f50a92 0x164c5b24b8f8806 0xdac5c78b889723 0x7844e3825502aa)) (q (w 0x2dbc5c087170e52 0x1d0a5c0cb6116c6 0x243cc4b938e5a 0x2e5609a81608f33) (w 0x181c30482190841 0x2e6611f862e972f 0x1e0a5cdc44b12e5 0x544074b9d81e2))))) (q (q (q (q (w 0x1b2a5cfc00f0026 0x140423882650c0a 0x168c5b04ba180f6 0x2e041d483b510c2) (w 0x2e8e20a84709703 0x8f41ac4ba580f6 0x29c04980d0974f 0x2eae3b28b509753)) (q (w 0x3425d6c6710d89 0x29c049800f0a22 0x29d60328a74975f 0x81c10686091119) (w 0x4d412e81609763 0x19944a486091767 0x2e263618bb11712 0x126c33884d90d89))) (q (q (w 0x177c2cf85930e8e 0x1ca45bb8b91176b 0x2ccc4cc887f11ba 0xbc438b86bf04aa) (w 0x181c1f689fc9333 0x101447a8b8f119a 0x1ca45da43ed87fe 0x263c43f88dd16ee)) (q (w 0x26641f687171712 0xfb60f08b611702 0xed44ccc5a310c1 0xfb65b083ed0752) (w 0xd64599c13916b5 0xc9408a815e96b7 0x98410c8b5b06a6 0x1ec0b04b5b8f2e)))) (q (q (q (w 0x2da65b4816096c3 0x6ea5c0c13506ad 0x19cc30341bb8336 0x101447a89071713) (w 0x1cf44ae4b8f87fe 0xe525c8c6610cce 0x168444b47bf8f7e 0x2ede2e185de976b)) (q (w 0x167c2c9849b16ca 0x2ddc2d08b8f12ba 0x2ed65da8b8f03c2 0x95c3d98b5b06a9) (w 0x1ba4392860904ba 0x13645a44b5b8dd6 0xba42ef86c50d82 0x1b06492888705de))) (q (q (w 0x183c0b180230ef9 0xd5412b825b047a 0x1ee4191836f16fa 0x1b0427a8b650fba) (w 0x16542d48b5b15a2 0x249433981e10b4a 0x2ed44958921110e 0xbbc1748b8f065e)) (q (w 0x13642ef46c187da 0x2d8c5b2849b0d92 0x2e3c2cf8b770b26 0x1b041f681e116de) (w 0x1c8c5108b969693 0xa243554a218dd2 0x8e412f8213072a 0x248c38f84510c7e)))))))) (q (q (q (q (q (q (q (w 0x20045cb85f50bee 0x1ec43da87c50f92 0x2b442ca85a916ca 0x13d427f86a31442) (w 0x2e8436586c71216 0x2d2449589210ce6 0x2d8c1f68b8f065e 0x168447142898d82)) (q (w 0xfda360c8d309ff 0xc8c37947c58786 0x2d2638e875e9443 0x24e45adc5a11239) (w 0xa261f6828916ef 0x2e521f6c7651365 0x1041304b9780ea 0x1a0a5d0c06502c2))) (q (q (w 0x2ed633087b10ff2 0xbde17b87810f75 0x15a25dcc0230c1d 0x1a0a5ddc71f08a2) (w 0xedc3e84bbd8542 0x2efe1ff80230842 0xd625e0c7611425 0x29025e1c16104b6)) (q (w 0x29aa5e2c40107fe 0x19943044a6b841e 0x2f263b08b82978f 0xd525e5c6ef0c5d) (w 0x81c1304bcd8586 0x1e6408a4bcf8412 0x1e66021862e822b 0x58a5e8c6ad12ad)))) (q (q (q (w 0x18225e9c06f020a 0x13643154bd58bee 0xe9c43c4bd789a6 0x1043cc4bd98752) (w 0x108625984208f33 0x1b925edc3c306a9 0x17dc3034bdd8d5a 0x2ee610c8bb897bf)) (q (w 0x2f8638b83a91365 0x2f8e25b84bb0c1d 0x1fac07a80f10b6d 0x16de3ee87d90efa) (w 0x241c481876f1199 0xd34385874297cb 0x2fa638b83a917cf 0x2fae30383a913f9))) (q (q (w 0x19845de87b90ffd 0x25744cd88dc977b 0x1d843b288e097db 0x2fc6099811497df) (w 0x2efa5f9c6ef0c0d 0x1da44714bf58a8e 0x181a5fbcbef12c2 0x1c5c5f34bf98976)) (q (w 0x2fee356875a97cf 0xc9403d8bf50c15 0x2f0c0b0815d0dde 0x2e8609a8be31742) (w 0x21fa5d9c1e11766 0x2ecc44b8bc39336 0x2fd622886369767 0x1e625fec6ad0c8e))))) (q (q (q (q (w 0x1ec2374bff8bee 0x300e33f860e9803 0x1cf25e3c661178d 0x3545f84a5394a6) (w 0xcbc0f0816102c6 0x16842d488e9110e 0x4525f8c21904ba 0xd42034c0581aa)) (q (w 0x302639d860e980f 0x2e82605c07b02c5 0x2fc40f085a1110e 0x16844904ba19766) (w 0x1bca5f8cba11767 0x263c46c4c0d8a8a 0x24842d1886f076a 0x2e845f8894f0e2e))) (q (q (w 0x2fc601082609743 0x3c00a80131009 0x8640378264981f 0x304e12c83589823) (w 0x5840b180411809 0x24aa602cb6f04c6 0x1ab431e4c158e2e 0x13142194c178e3a)) (q (w 0x11440de8ba9091e 0x7d429383130c8e 0x24a448588291246 0x4541928359047e) (w 0x29d4197815d01de 0x2dbc4348135074e 0x1ec469807500ba 0xcbc60888e9180a)))) (q (q (q (w 0x263c48d4c058b52 0x241c5f28bea9833 0x24aa5f5c3ff080a 0x30144698c15132e) (w 0x27c24cbcba10512 0x27c643088e317ee 0xca414c80b91021 0x2e2a602c95f064e)) (q (w 0x30141a68c1b81de 0x2d6406780d10156 0x7d429383131752 0x2f644b08879106e) (w 0x30644c7807500ba 0x6325acc07b17b2 0x170c0e881d506ee 0xc4c06780b5026a))) (q (q (w 0x20dc3ee81f50a4e 0x25844ae88791236 0x1ec03a8b590e2e 0x243cd877d00ba) (w 0x29d45e98b6f16f2 0x164c4f88beb172a 0x265c2d0859f0b46 0x6e20c6cba10512)) (q (w 0x7840c641d181de 0x7560e6815c831b 0x181a3cdc8df173d 0xd624cbc6610cca) (w 0x1a3c4d949f1826a 0x26521d9c7170766 0x2dbe38b8b598ec2 0x23625cfc0150811)))))) (q (q (q (q (q (w 0x2ecc4a74ba1831a 0x1f543ee4ba99336 0x2e825f5c4491767 0x2dba0c6c18d1752) (w 0x24e44358ba1876a 0xa2449b85a10b46 0x20520c6c18d123a 0x24d400a800f0026)) (q (w 0x15cc38686368513 0x2ea632384510d5a 0x2bb4602c7070ebd 0x1ab460b8ba90c6e) (w 0x2ca260bc4510e3e 0x2c6a60cc76912d6 0x1da4185830112d6 0x307620c846c9637))) (q (q (w 0x305a60fc23f04c1 0x25e42b44c178c8e 0x2db426a862e9843 0x2a5a611c23f0bee) (w 0x2c6c612c6470d5a 0x33a613c7690d5a 0x10d42b540bd817a 0x30ae00880be9853)) (q (w 0x1d02616c72d0e81 0x30be14c8a1d0d1e 0x30c62b4805702a1 0x29d45bc8bd30ef9) (w 0x30d60098c069867 0x1b2a61bc6ab0d8d 0x4045c54c398ce6 0xc2c18082989877)))) (q (q (q (w 0x19ac3378754987b 0x31061d9896a987f 0x1d6a621c70b0695 0x10d42b94c458d72) (w 0x114c5cf4c478256 0x4c4094b9f8896 0x1252624c95b002a 0x11442b54c4b8852)) (q (w 0x279c2198490989b 0x18dc16f8250989f 0x19b42fe4c518c76 0x124c015848a8bfb) (w 0x3156219848a98a7 0x117a5a1cb430691 0x2e0c5098c5785c6 0x10a428d848c98b3))) (q (q (w 0xe1c56440938126 0x316e29f840a9593 0x1d5a62ec0ad0379 0x1f5c2244c5f8d6a) (w 0x824105835898c3 0x2f5e5eb85de98c7 0xd52632c0450889 0x9141ac4c678486)) (q (w 0x1ecc3c18b3318d3 0x13343154c6b8f6e 0x2f5e5eb8c6d89a2 0x2392637c43508d1) (w 0x31c620083ff08d2 0x31ce2d085a910d1 0x2ff263ac5d30ad1 0x139c22e4bfd8e3a))))) (q (q (q (q (w 0x13942b3845a98ef 0x3940cd4c7980ae 0x7ac28185de98f7 0x31fe28685f098fb) (w 0x61a640c4e505b9 0x2ac2641c0970242 0x2ac63b5896b074a 0x2c6a642c6870e7d)) (q (w 0x11b2643c71b0d5a 0x12c57a4c89882a 0x322e34486e695eb 0xfb2646c5c10aa5) (w 0x1ad459083f30da2 0x1d9453c46d194f2 0x324628085de991f 0x1b2a319c63308bd))) (q (q (w 0x22c2054c938a0e 0x1a9421c862a992b 0x2cc44b583f4992f 0x326e2e089669933) (w 0xd2264ec14912cd 0x1240c34c9f8e32 0x1f242114ca18302 0x2b0c4b14ca38eee)) (q (w 0x2b0e27780ce92c7 0x186a652c5c10bbd 0x23c0be4ca78bf6 0x31043684ca9823a) (w 0x32ae0fa881c8da3 0xeda656c2a51769 0x126c58f81310276 0x17dc5c44b1f8fba)))) (q (q (q (w 0x32c63d087dc995f 0x2b72659c99b1161 0x148c3734cb580ee 0x32e63c38548996f) (w 0xd5c5be824316e1 0x148c2f84b7186b6 0x82c1aa4cbb8aea 0x1dc4114cbd8412)) (q (w 0x10045374cbf82c2 0x41c2a44cc18806 0x33161ff84031987 0x19c4343860d11e9) (w 0x1dbc5f38745041e 0xb325f3c40507fe 0xdfc4f442cd86be 0x2e52663c3fb07ea))) (q (q (w 0x208c03a8cc983be 0xacc4b54ccb8626 0x191c65b4ccd91fa 0x290430388e50ce2) (w 0xd3447c871911ea 0xd5c1ad831b047e 0x4d420283ff0802 0x332c1fb83c3199a)) (q (w 0x7e40de82cd113a 0x241c2d088f10ee6 0x40443183a717ce 0x100c481854901de) (w 0x2f9e66288b507fe 0x5725a3c1e7168d 0x1ad43ad4ccb81fe 0x218c2d188e8999b))))))) (q (q (q (q (q (q (w 0x28ea668c3af199f 0x33444c74cd383c6 0x100c2a44cd5920e 0x85c44e4cd787fe) (w 0x30f41fd860d06ca 0xffc3a286710d3a 0x1d9447e88f5080a 0xebc0de83fd015e)) (q (w 0x218c0f8818f0322 0x22d466b80ef021a 0x335438a871711d2 0x23a2306c4a1120e) (w 0x18363068cd58b42 0x336647484011309 0x33762bb8cdb91da 0x183447881ff133a))) (q (q (w 0x76c5c5460d8b16 0x1a7c552834c99bf 0x2bc016802f0e32 0x2bcc1fe81bd171e) (w 0x218c0c783a703f2 0x1afc2a480ef0202 0x12841ff840317ce 0x23a2057c8e90b1e)) (q (w 0x63e1ff84031986 0x210c057858f916a 0x15d42f440af8c1a 0x10045274aa58a46) (w 0x63c4214a4f87fe 0x241a306c60d031f 0x183445a8cd51336 0x1cfa057c0af11e2)))) (q (q (q (w 0x181c47a460d8ec2 0x10141ff86710d0e 0x10141ff86069987 0x338e29485ee99c3) (w 0x2bc4664ce58eda 0x339e3398ce0815f 0x18da674ccd511e1 0x1c6c35b844d889a)) (q (w 0xd8c115834499d7 0x1c6c356875499db 0x33c61b98a2099df 0x652679c0b112f5) (w 0x14342f54cf583e6 0x1c7c5fa4cf78b9a 0x100c200855497eb 0x33ee02e846c99f3))) (q (q (w 0x18e267ec3ff0802 0x17443ad4cff84ce 0xff2681c6b31a03 0x144c682c015001e) (w 0xdf41d381989a0f 0x342e67e88e49a13 0x15ba686c1f10329 0xffc5174d0f8e3e)) (q (w 0x1dac2f74d11880a 0x23b42be85510b72 0x1d12689c4030802 0x218c6618d15875e) (w 0x168c483890317ca 0x15dc47885a1149e 0x1e441181fb1a26 0x1184234846d09de))))) (q (q (q (q (w 0x330e47483ff0802 0x2394689c57919b5 0x33ec0be4cc39986 0x15f42aa81ff0256) (w 0xffc201840111da 0xc3c5044cfb91ca 0x241c5f2890310c6 0x23c42d08a4f0b46)) (q (w 0x344c4728cfb0aee 0x100c474854901de 0x330c44e836507fe 0x61c0728d0c9413) (w 0x2840c14a4f8306 0xd940508a4e97cb 0x343404b8186949f 0x168c4314cc387fa))) (q (q (w 0x7fc0f888f119f7 0x330c6854d0d91d2 0x330e0c0818701ca 0x2e624d6c71f1359) (w 0x2672685c4050802 0xebc3a14d138b9e 0x241c43187650e2a 0x344c47885a10b46)) (q (w 0x23d466c88ed0e42 0x227418e8d110de6 0x330c1b08365116a 0x23a450484050806) (w 0x2dfc46680af1a1a 0x330e1ff840311d2 0xd12683c51d1a0d 0xd7c1a24cc7998e)))) (q (q (q (w 0x190c47c4d118456 0x23942158d0b0c3e 0x63268bc89d178a 0x2bcc4788d1714de) (w 0xca444e819907fa 0xd7c385870f064e 0x100c2008345069a 0x1c5c0578cc31086)) (q (w 0xffc30541998752 0x23d41078af3880a 0x1c7c22b8c509a2f 0x29bc68588ed11f2) (w 0x1a4c30a8611002a 0x227420188fd0802 0x344411983fd07da 0x1c5c1d481991a2e))) (q (q (w 0x6660578cc31086 0x1dac4b585cf1889 0x17ec38f83810532 0x227447e8d0b11f2) (w 0xfb666088ec8703 0x3ac66a88f10702 0x8cc118822b07fa 0x241c66188430e32)) (q (w 0x2bcc47a46118332 0x314a308c20f0c22 0x23c42ba84510a46 0x63447c88e50c8e) (w 0x342c5e2890311da 0xd7c44e8b8f14de 0x10041fe8d09068a 0x194c13d4af38806)))))) (q (q (q (q (q (w 0x227411c830f06be 0x2e3c6858b151206 0x33a2622c8f50802 0x311447c89ad0aea) (w 0x2c5447c4c45920e 0xa0c13c86490472 0x227402e830f06be 0x2e3c5e2846d1206)) (q (w 0x345e47a83ff0802 0x345c4728c4507d9 0x2bce57980eb01ca 0x1c4429f8d090699) (w 0xd34193819a988b 0x184457987191a12 0x330c42180af0332 0xe941c08ce89a13))) (q (q (w 0x3a41a5834d06be 0x1c644838c451a12 0x2bc0cc861115e6 0x210c1f68cc31086) (w 0x152447440af9986 0x100c05780e981de 0x330c0c740af87fe 0x3152057c0af116a)) (q (w 0xeb43a0418f98a6 0xd5a0ccc7150e52 0x184609a83818786 0x23320ccc6950331) (w 0x4042a440af815e 0x2bce1ff840311d2 0x218c622c3b51375 0x22d438b85490202)))) (q (q (q (w 0x23a41ff8403198a 0xc745c04c559086 0x342604d817c9987 0x341a68bc6a30c55) (w 0xdfc3ac4d0791fa 0x7e42f743838706 0xe0c29e819a9a33 0x15a402b856c9a37)) (q (w 0x347e03b81609a3b 0x315e3aa8c570eb1 0x241a188c3110dc9 0x23343b28cd599aa) (w 0x28ee0f58a3a9a43 0x5fa691c6eb06ad 0x34961ff840316fe 0x27aa693c31d0de5))) (q (q (w 0x218c0bf83af009a 0x34342d180ef1412 0x168448387290a92 0x1c740a783ff0806) (w 0x348405788cd11d2 0x1c5c2c749eb99b6 0x33144f088b48b1f 0x210c3948ccf11d2)) (q (w 0x27ae66a8d2113d6 0x64a642c7151909 0x1c5c4dd801106fa 0x23a4431810d116a) (w 0x100c474854911e2 0x333e4f580af07fe 0x17b4277857b18e1 0x10042a885b90bde))))) (q (q (q (q (w 0x23c466781f30806 0x27ac478876313d6 0x333c6608842999f 0x2bce57988629983) (w 0x210a667c58d1625 0x31544784af395e6 0x1c2468e4c5593d6 0x2bfc3a24cd58dfe)) (q (w 0x33d43b185ec95ff 0x17b267ac5770022 0x33d2690c77103fe 0x15dc0a785cf199e) (w 0x2bc66088ed18aa 0x31c262ac9eb11e2 0x33e44764cc189de 0x23a2667c12b029e))) (q (q (w 0x7fc6678a091a4a 0x145c4824a0999fa 0x23f43b5896d0bda 0x23942bd81ff120b) (w 0xd840944a099412 0x572094c18502fe 0x33d60808ccf83b6 0x282442188e90256)) (q (w 0x2bc4f588f1119a 0x26dc1f64cfd90c6 0x210c0088cfd032a 0x27ac47888cd1412) (w 0x145c2f54cfd815e 0x145c213848c9a4b 0x34ae2e78cba9a53 0x233467e81f91209)))) (q (q (q (w 0x241605789eb11e2 0x33f62c58cc10bd5 0x76c67e8201197d 0x32fe4728863032a) (w 0x32fc0fc8cc112d9 0x210c0088905026a 0x27ac47888cd1412 0xe9c6884905815e)) (q (w 0x2e3c45a80ef197f 0x23a45f38cc50a92 0xffc2018bc5113a 0xfb25e2c84311ca) (w 0x2bcc4218bc50aea 0x31544668a09120a 0x2be05789eb11e2 0xfb60fc83a70371))) (q (q (w 0x3bc08088b510c6 0xffc2018549198a 0xc3c373490591d2 0x2334057890493d7) (w 0x241466e8842920b 0x2bce0ff88cc9413 0x23325e2c07502c5 0x574080886303f2)) (q (w 0x210c0ec88e9026a 0x173c2f64be795e6 0x172c0098d0698ab 0x17cc2f6851d0a26) (w 0x28245f3876711fa 0x3306482884297cf 0x337647c8d0b1139 0x464194853f01d9))))))))) (q (q (q (q (q (q (q (q (w 0x26dc0094cfd829a 0x4c68249b78ae2 0x30b63438c2c9a0b 0x1b8a682c8fd1a09) (w 0x25c47f4d0785aa 0x114c69489b691ff 0x33724dbc08b029e 0x336a66ec6430ca2)) (q (w 0x1a7a685c8fd136e 0x337424a4d298576 0x1642697c50d1a5b 0xff4119861f0e0e) (w 0x2bc67e853d0b92 0x342c6978d050e32 0x1c4a698ccdd1412 0xff419485410e36))) (q (q (w 0x187c50d82330e56 0x124469882dd0bf6 0x1c6447e8d0519ba 0x28245f38d0b1a5e) (w 0xb7428b8d2c85bb 0x33f466d42dd9412 0xb74215854187fa 0xb765048d0b015e)) (q (w 0x342c16e80970a81 0x187a16eca09015e 0xb7466045418bf6 0x336e2e489fe85bb) (w 0x335e0778cd711d1 0x61c66ec3611199 0xca466e834a9a17 0x342c045809707fa)))) (q (q (q (w 0x10141ff860b041e 0x2bcc67389070e2e 0x23d45f389031412 0xb766608cd705ba) (w 0x2b42e585d11a09 0x7cc0db88230bd6 0x31c443184ef0a0a 0x240c50480af0b5e)) (q (w 0x23a4482884317ce 0x17ca579c2dd11ca 0x141441181fd0ec6 0x241c4728c7109de) (w 0x2f9c4818a0915e6 0xb76482884305ba 0xb72472c77113b1 0x3a61ff840301d2))) (q (q (w 0x23b216ec71515dd 0x137c2a88d050b92 0x17b42f985b90982 0x6dc3b584030802) (w 0x23345048cd7015e 0xffc2018a06920b 0x218c0fc890493b3 0x22d447488cd13b2)) (q (w 0x1cbc2c840e981d2 0x13843ad49058b96 0x1ca43a34a0789be 0x2bbe04b848c9413) (w 0x2bce38f84510c79 0x34725f3c2b90d3d 0x14fc4d64c718a7a 0x23ee05088fa9983))))) (q (q (q (q (w 0x218a66ec0ad01a1 0x168448385a31742 0x331445a80e911e2 0x339e28786e49743) (w 0x23a2682c0a70369 0x3a46744ba19742 0x23a40e8854899d3 0x79c4668863075e)) (q (w 0x2bc1ff840303b2 0x3a44788ce9120e 0x22745cb88229a17 0x6e44668d1103ea) (w 0x22d40778863076a 0x23a466285490b46 0x241c05783ff0806 0x342c07488f119d2))) (q (q (w 0x342e2dc85de9047 0x22d443183b514b9 0x335c4748cc50b46 0x2e3c2c78ce10ce2) (w 0x3a4478860b041e 0x2e8448183ff080a 0x18722c7c82311ea 0x95432c4823841e)) (q (w 0x297622e856891eb 0x2e3e0f8811f0371 0x23c25d0cce9120d 0x33165d080e919a2) (w 0x27642a481d110c5 0x100c66288e91a1a 0x163c42180af07fe 0x2e3c46641d1919a)))) (q (q (q (w 0x163c42180af076a 0x33ec0e888b51742 0x2be07488f111d2 0x3a629e85d30ad9) (w 0x15b20e8c23904c5 0x22c0c2458f8a7a 0x218e38a89a89087 0x18324ecc76d1391)) (q (w 0x183638a87290d0e 0x1d125d0c2cb0d51 0x14fc5894cc586f6 0x8ac08c834a99a3) (w 0x2840c24cd78e32 0x23ee47d818299c3 0x8d2674c5cf0ea9 0x130c2194cfb8566))) (q (q (w 0xd62686c48b18a6 0x544064d2d92fa 0x34be4938013001e 0x34c608c81211019) (w 0x15ac2b6845918b5 0x2b40db4c5b8e3e 0x8ac1938346836f 0x26fe17c89be9a67)) (q (w 0x18da69ac5330aa9 0x1c6c31e4d378e36 0x22ca69cc6ad0c7b 0x404083886113c2) (w 0x34f601a82349a77 0xeda69fc3b510c1 0x21126a0c0fb021e 0x21540078013002a)))))) (q (q (q (q (q (w 0x336e29e8cda9a87 0x351628685170025 0x4f44bec97d06ad 0xae41bd82989a8f) (w 0x24a26a4c7430e7e 0x3c6244d4b820e 0xcec1964c4992b6 0x76c66540e181c2)) (q (w 0xc40138278865b 0x23de47b83348677 0x31d638e853d18e9 0x353628181e30bbd) (w 0x353e29981370aa5 0x88234bc6970c41 0x1e0c3d0814b174e 0x117a6a8c7b70f66))) (q (q (w 0x15526a9c2e509da 0x35560a58359008a 0x22404a89df0fdd 0x35662998af09aaf) (w 0x6be06781af0195 0x834104843b0c5d 0x35762bc88849ab7 0x81c6afc4150c15)) (q (w 0x4843f74d61841a 0x7ac2ef4d638232 0x359e2fd8bfc9acb 0xd2a6b4c71f18a1) (w 0x5241ac4d6b8e22 0x22246b6c20b0412 0x82c10489f09adf 0x1c6c53c4d719076)))) (q (q (q (w 0x1d9443f4d738d5a 0x35de2dc875a9aeb 0x15ca6bcc4c3085d 0x35f63af8d7b8e12) (w 0x1bca6bfc1ff07f1 0x221c106820b0a66 0x53404a87ee9b03 0x15dc0ff8181030e)) (q (w 0x36162d088869b07 0x2f0c44b8d831116 0x11646b1887f06c2 0x5f40fd881a9b07) (w 0x2f3c095805d00f2 0xd84105820906b2 0x360c43d8d8790fe 0x114422c88851ac6))) (q (q (w 0x36262d7885a9b07 0x225a6c5c11f110e 0x2ba26c2cbc31b0a 0x36144454ae98aee) (w 0x360e6c1871f15d2 0x36226abcd631aad 0x21fc37d87110d7a 0x2f0c44b8d83110e)) (q (w 0x4ac2b94d839ae2 0x35be6c18d6e9b0b 0xd7c38c83991a65 0x216c0f281629a67) (w 0x1fbc4ef80ef0236 0x27c04c883b1036 0xa0c02e80a1011a 0x8ac1af87190ca2))))) (q (q (q (q (w 0x224c43f8d33137e 0x2ba42d4888a8fdf 0x356c3178889086a 0x2f0c44b820d0412) (w 0x1c4442d8d6f111e 0x34441a583a70e0a 0xd7c38c82491ac6 0x1fbc442822b10fe)) (q (w 0x1c640448d568fdf 0x9e240dc87f06be 0xd7c115881b0fde 0x224c43f8d33137e) (w 0x29546c58cec8fdf 0x225c449887f0fde 0x35723f7cd711786 0x2f3c02e81831b0e))) (q (q (w 0x4ac0a488891b16 0x21ec5e1889718c6 0x35c23f7cd710fde 0x1fbe43f87ef06c2) (w 0x2cc452a896b1589 0x14d4379481b9932 0x11143e987b50e46 0x82c2a58887082a)) (q (w 0x19f44488881000e 0x225c103860b1762 0x18bc31684d51786 0x223c3f7888d041a) (w 0x1aa2003c2091ade 0x220414387231326 0x2ec4339867d1122 0x18b426a8bc3112e)))) (q (q (q (w 0x1fbc446820d0c5e 0x36041048d6f111e 0x339a003c0071112 0x12fc30c420d8d66) (w 0x19f6538883a850f 0x27f23f7c57b1385 0xaec34e483b870e 0x6f438a8881898e)) (q (w 0x15ec549488f8e8a 0x5f4050857c9123 0x1ad459048938302 0x270e050817e9327) (w 0x21ea26fc4df0be5 0x5fc1b2805d179e 0x4ac63149df8302 0x216c43f81f113be))) (q (q (w 0x82c19b80ef021a 0x221c003887d040e 0x29c60a68cc093bf 0x10ba549c0ef1389) (w 0x7c41fb4035806a 0xf0c1c382e710fe 0x216c65e8b85158b 0xcdc199810d070e)) (q (w 0x140444382070416 0x15e444285771116 0x21f44ef8d6d1112 0x1d1244ac895000e) (w 0x22543438333070e 0x221c4428d61111a 0x81c10589df0af2 0x1c43e8d6d1112))))))) (q (q (q (q (q (q (w 0x15e44d648859ae2 0x22361e18b509113 0x27b2442c885112d 0x2b1465e4895875e) (w 0x32f45848332935b 0x1c43e82070416 0x26b412f49df83e2 0xccc4ef836510f6)) (q (w 0x2a3c42d82070412 0x21fc105800710fa 0x1c43e867d110a 0x16844454007910e) (w 0x8266ba8006840f 0x81c003876b10fd 0x1c1048896800f 0x10143f04007910e))) (q (q (w 0x82620287de840f 0x17e2105c405095d 0x131c6944405880a 0x6663b28198895f) (w 0x29c22fcc7611ae5 0x1dbc44a467d8af2 0x1f862bd88f28fbf 0x33da42dc767166d)) (q (w 0x1c54616487b8aea 0x21fe2bd88fe90fb 0x2e3a442c71711c9 0x7dc0db4887874e) (w 0x222e1b18cd6836f 0x2ea21dec7290779 0x15e44db48958e3a 0x21963b28864912f)))) (q (q (q (w 0x1ff2472c6f51699 0x1c6c61347fd8cc2 0x23fe38e8c5891e7 0x206a4d6c71716a9) (w 0x1da4620481b8ed2 0x277e3818d1a936f 0x1b42538c717185d 0xca444546d18ed2)) (q (w 0x23ce25188f29117 0x1b424efc0eb13bd 0xcc62746d18e2e 0x85c4e24ac58922) (w 0x1a46a08b7295d3 0x11a423684fb09e2 0x167c24d4b31800e 0x17dc5174b378b26))) (q (q (w 0x1c07e8b9c969b 0x2d5600a8c3481fb 0x28565598a15108d 0x2ace477883b11d5) (w 0x1d145b9c8810379 0x1adc2e88754970b 0x28625c7c6f70dea 0xb0c1b780d50f32)) (q (w 0xd6412f83370666 0x1c11f831d144e 0x97c14f83329433 0x286611f831d1432) (w 0xc7450c801b066d 0x2db43318a19815e 0x2e762fb823f04c2 0x328a5d4c21d066d))))) (q (q (q (q (w 0x1d8c5094bb1800e 0x2f3e3b38ce29787 0x1552613c4c30e89 0x30b621d853b0262) (w 0x17b42f785230afd 0x2946528862c985f 0x57a61ac2c50586 0x252c6074c41827a)) (q (w 0x31663b28d14981f 0x154a631c6ef066d 0x19d43034c998262 0x104e37684131947) (w 0x32f638e853d0ae5 0x1c1db85990935 0x50c19283589983 0x338e16586aa99af))) (q (q (w 0x1c3bb87950221 0x224e1b1889299cf 0x142a67bc29d0445 0x602176c2ef05da) (w 0x34b2285c14d0232 0xb7c13c4d1b827a 0x355e35c863c9a53 0x24e2511ca2315a1)) (q (w 0x20626adc86b0b52 0x2aa26aec1dd03c6 0x2aa638d863f0cd6 0x4c00780151049) (w 0x137c2f64d619066 0x50c0a58ce689bf 0x173c2b94d63827a 0x14742f74d6d8e3a)))) (q (q (q (w 0xb0416586c89adf 0x14342e885ee9ae3 0x2b1c2e582889ae7 0x1d944d181ff0bda) (w 0x239a6bac90d125a 0x151c4754d81820e 0x1ff26c1c67311ce 0x1ff636286c90542)) (q (w 0x361e024804d0ad5 0x362638f8451155d 0x362e09b85c50aa5 0xedc6c6c7d7088d) (w 0x5840ae803f020a 0x15226c7c00716f2 0x1ed43bd8105083a 0x2df402284470fa6))) (q (q (w 0x29bc6c781c906b6 0x4dc29989670b8a 0x1454007441d800e 0x1a5439f4d8f8a3e) (w 0x12d42ef4d919212 0x1dde00387769b27 0x1dea004c0070011 0x1c50b477b800e)) (q (w 0xede00383b6942f 0x1e0a3bec0070ef9 0x1c3db4783800e 0x1ee600387b88f6f) (w 0x1e023d9c0070f65 0x1c3d74781800e 0xa2e003828a8f5f 0xbda4e8c00713a1)))))) (q (q (q (q (q (w 0x1c61942f7800e 0x16de00385b69867 0x2efa08ac0070229 0x1c5de4bbf800e) (w 0x2cce0038b32977b 0x2dc2635c00718d5 0x1c58f4b71800e 0x23de00388f6963f)) (q (w 0x35426a0c0071a81 0x13c44e84007800e 0x1e0c3d682469aa3 0x365e3c187b69b2b) (w 0x366649782171149 0x366e48d8503106d 0x2043c4c7770f11 0x8843c187a29b3b))) (q (q (w 0x368628086c89b3f 0x540078013113d 0xedc24d4da39282 0x2af655b8abc9b4b) (w 0x18b26d3c1f507ed 0x8fc6d4c3590dde 0x36b61e189809b57 0x36be41c810d1091)) (q (w 0x323a6d8c217066d 0x1c2c37e49939326 0x29e437a873e8dfb 0x3fc4344db38e52) (w 0xae40de4db5820e 0x361c0bf4db78576 0x1fa42d94db9829e 0x846cf45b38f62)))) (q (q (q (w 0x14ba6cfc333066a 0x36ee26e845d0d5a 0x82a6dec3611905 0x36fe21d843d1a82) (w 0xa4e14682930771 0x1c7c12684590c75 0x282e2bc8a0a9b83 0x370e2df85bb0fb9)) (q (w 0x3716007871d187d 0x2b4a6e3c4111b49 0x4f41ab4ad38472 0x1d126e5c31d1b93) (w 0x360c4ad4dcd8cd2 0x99403c88330626 0x257c6e7c21705ce 0x37461e783dd1b9a))) (q (q (w 0xc3c6e9c52f0be5 0x11846e888ad061a 0xf741ed84a90946 0x3756128863e9ba3) (w 0x27407280b30369 0x32840c381810f8e 0x43442a8875159e 0x128c14880ef020e)) (q (w 0xc7411c835c9baf 0x173c31c89350292 0x148c18b864b0ea2 0xa442f685f30a4a) (w 0xf0c33682950cd6 0xf6c6e8891707ba 0xf7429285f286bb 0x148c36f475187b6))))) (q (q (q (q (w 0x18e26e8c6690cd6 0x187430c82670dea 0x374418b8549081e 0x2fd449a85330ea2) (w 0x19ac14886431bae 0xf543368669052a 0x252c1e783dd07b6 0x128c6e9431786ba)) (q (w 0x74431c47518952 0x186a0e8c66d0cd6 0x1bd401ac619006a 0xc3c456807903a2) (w 0xb9c6b087510c82 0x19a425684a90946 0xc5c48b83db0cda 0x7461ee835d1296))) (q (q (w 0x19b433484a30069 0x18fc63c8c3e806b 0x19b4335818515da 0x1d4611c863e86bb) (w 0x19ac6008ad31531 0xd7442a4c798cda 0xd76456891718f2 0xd5c42a812b0309)) (q (w 0x1c7c49a831d1b96 0xb9c27780c506ba 0x74418685f30786 0xf741ed83d5062e) (w 0x7463a2895e818b 0x368c18bc6690b42 0x12b425484a3018a 0x21d2062c3cf07ba)))) (q (q (q (w 0x314493435d8722 0x85c30e894a818b 0x8e423a825f041e 0x19a433586390c6e) (w 0x1f2223ac71b0cda 0x151c21082cb0f02 0x183c36586c7003e 0xe2c514826511ce)) (q (w 0x85c3398b3d071e 0x191c607895b03a2 0x128c45684750c86 0x19a432f84ad0952) (w 0x36b449a442188c2 0x10843258bf508eb 0xf3c336866b05ce 0x289a210c3dd018a))) (q (q (w 0x1bd431c8b3d8472 0x19cc4a58645006a 0xf0c336866b0d96 0xc346b0850505ce) (w 0x245c25184ad0952 0x744187895b0842 0x7461ee83cf0cd2 0x31e61e783dd1b99)) (q (w 0x24d26e8c6730c1d 0x30fc2dc85591322 0x19b4335863f086a 0xc7454583569ba7) (w 0x15fc217802b0066 0x374c37a871f0c42 0x994131820f0472 0xf0c33686690946)))))))) (q (q (q (q (q (q (q (w 0x964549817c9ba7 0xc741ab8a270256 0x1ec42a8a9380ba 0xb9c6e7894b1ba6) (w 0x3141ed83d50786 0x22b4210891707ba 0x31663c895f03a2 0x249a0e8c6410c71)) (q (w 0x9c467f40c5818a 0x18da210c66d0cd6 0x19ac67fc63900b2 0x29bc6a14dcf8cda) (w 0x18141ca873c9ba7 0x257c2a482130b5e 0x1c5c07787c1181e 0xd1c1a2877d0e32))) (q (q (w 0xc8c192820f003a 0x97c13186eb0de2 0x8e413688ad06aa 0x12b425484a305ce) (w 0x30fa1cac8c711fa 0x24d44c886058b72 0xe5431f843508b2 0x19b433580391b9e)) (q (w 0x30fa1cac9270786 0x12a4240845b0ab2 0x250456a84688f83 0x105438b895f0b42) (w 0x128c2568719181e 0x264621a89170952 0x4ac09e818510a9 0x121422889351a6a)))) (q (q (q (w 0x1f1a56ac4351322 0x2d0c1a4871301c6 0x942071c66d0cde 0x19ac56a863f04da) (w 0x374a56ac66d052a 0x14cc2d788751372 0x26441358bf5126a 0x18e431b8251086a)) (q (w 0x19b414a866b15aa 0x249c1ee83db07aa 0x314463871712be 0x264625484a3095a) (w 0xc3c6b08a9512b5 0x12a425182e7061a 0x1f0431f4a95895a 0x1f06336866b0c72))) (q (q (w 0x21d4537811f10a9 0x2fd449a85330b5e 0xd1431b8917086a 0x944133826d152a) (w 0xa5433589910f82 0x1c5c4af89270cda 0xe540718719181e 0x231c1ea83cf07ba)) (q (w 0x12a425184ad018a 0x1f743ea844681c7 0x38e38d80e284cf 0x19ac22c89cd0c7d) (w 0x327449a426d8cda 0x30fc2dc826d072b 0xf7418d89270786 0x3752136c0e30e0a))))) (q (q (q (q (w 0x5f40c384210abe 0xa543358121068a 0x350a2afcae70cda 0x12a4251855f0c22) (w 0xf3c18d8705095a 0x38c194826d0f8e 0xf541ed80c5118e 0x18fc240845a8abf)) (q (w 0x61c21082510c72 0x372442a8121068a 0x1f1c573855f126a 0x1c1418d832904da) (w 0x19ac06288c701c6 0xf0c33684a9052a 0x3161e783db07aa 0x2d0a071c60512cd))) (q (q (w 0x249a136c6f50e0a 0x1d52210c26d01c6 0x9b421082890ab6 0x4840be81870256) (w 0x128c335866f15ce 0xc5a136c4ad0952 0x1d02210c3dd079e 0x157e334866f0e2e)) (q (w 0x15dc49384211b45 0x108625684a90946 0x21d4302c5af124d 0x264638286bd0f83) (w 0x32723e0c11f0f81 0x24d44c88c3f0b72 0xf742af895f0842 0x2a2a4c8c927079e)))) (q (q (q (w 0xd1411b80e304de 0x1bd438c89270f82 0xa4421089351322 0x257c1ea83db04da) (w 0x38e1ee83cf0abe 0xd140c3826f046d 0x257c13682910f82 0xf3c07183dd0abe)) (q (w 0x1f1a210c3d507b6 0x32840c0834901ce 0x9b421087190f82 0x38c1ee855f12be) (w 0x38e1ea83db079e 0xd52073c23f04c5 0xf0c136c31d047e 0x1f06095897e8843))) (q (q (w 0x10844568089030a 0x254c1ed83d50786 0x108607188c7018a 0x3bc08b835d0669) (w 0x257c1ab812b0302 0xf541e1831d1b9a 0x231c1e783dd07b6 0xd7621087c701c6)) (q (w 0x3760c280dd030d 0xf6c56c812b0701 0x231c18e835d07aa 0x10ec4c2435d81c6) (w 0xc5c4a08577126a 0xf6e2bc8474862f 0xf6c4938317122d 0xf7407188c706ba)))))) (q (q (q (q (q (w 0x38e0628953079e 0xc5e11f813506b5 0x35841a281df14ed 0x231c456830d04e2) (w 0xf541e18cc3062e 0x4d40628953079e 0x12a425680e31a86 0x77c5c5435d8946)) (q (w 0x26d433d8608879f 0x1ac13f8b71041e 0x256c0ef816100ba 0x914186830f1ac2) (w 0x231c37788ad0472 0x330c5c0831706b6 0x197c14b8295026a 0x350c1ea83c311fa))) (q (q (w 0x128c25484ad01c6 0x257c1ae80c512a6 0x168c43a406b98f2 0x38e0ef8160818b) (w 0x57a1aec07901cd 0x15e42b643db820e 0x1c742dc83948843 0x19ac33787570eb6)) (q (w 0x346a23ac927072b 0x3fc43a4985847e 0x4344934991866a 0xe1c1d7887513ba) (w 0x1d9464786f50e82 0x19bc335806b0cd2 0x2a2e3398c92939b 0x157a54ac967124d)))) (q (q (q (w 0xa544af8ab50eca 0x2b662d0892695ab 0x12b425184a91b46 0x1ae03584750ed6) (w 0x257c56a89cd118d 0x10ec234406b80d6 0x273638d875688eb 0x36325a1c18d118d)) (q (w 0x4d40af4b71876e 0x31e633986c6981f 0x35861ac86f114dd 0x257c14a8ab50abd) (w 0x186c69e86188abf 0x363638d8c8e9a7b 0x1d1a6e4c1430aa5 0x252a6e6c95f0e2e))) (q (q (w 0x1ac46f4dcf882a 0x4f45c68a6e80d7 0x126c0a083b6971b 0xa8c15386088283) (w 0x19bc38e8ce89ba7 0x2742494ce98cd6 0x297668e8a5c9bab 0x375e22283b70fad)) (q (w 0x2d326eac5791ba9 0x10ec4b14b4d882a 0x1fe3c4807e92c7 0x1e26221814b15c9) (w 0x16e449a823f12c5 0x19bc3ab875b0e3a 0x45c3e349638cd6 0x37663d087b295cb))))) (q (q (q (q (w 0x2f2e11f8bcb06a9 0x376e37a8705068d 0x20226eec07b04c9 0x1a9c4e84ddf8f72) (w 0x378e3398bd49bc3 0x2d3a6f2c3a710e9 0x14c22e4de7820e 0x76c011811480a7)) (q (w 0x57c5d28471047a 0x2df4661835b02c2 0x245c1e1807b026a 0x191c4e688ad1296) (w 0x23f43378aa10c82 0x1da437184ef0dc2 0x45603586690cd6 0x1d141c383af1321))) (q (q (w 0x257c2af88c7063a 0xe9c1fd455f8cd2 0x14b42d4887503ea 0x1ac25484a31282) (w 0x10ec03b846e9323 0x33a429489351066 0x245c277835f1322 0x4544a986530abe)) (q (w 0x19a433586e30dc2 0x24d22afc76900d6 0x1dc674846f0876 0x12a425188330a5a) (w 0x177a296c91709de 0x2e040f083c31aee 0xc7429685291282 0x1b84329855f118e)))) (q (q (q (w 0x19a433586e309de 0x1da408a895300d6 0x85c09e8b428abf 0x1d40f5826102c2) (w 0x1934293894b1066 0x2d0e1e183169323 0x1b8c4c8891712c6 0x19a4335806b0dc2)) (q (w 0x1da42af88ad047e 0x14b22afc11512a6 0x157c4a085230a52 0x1da4371811512a6) (w 0x45603586690cd6 0xcca296c0f318d5 0x45446f455f863e 0x182a08ac95b10aa))) (q (q (w 0x2c524b1c219083e 0x572120c2410886 0xed43a349919666 0x37a6334866f0e2e) (w 0x11c26f5c07b0889 0x14942f54ded80f6 0x21d46f488c69bdf 0x1ecc11e877c9bd3)) (q (w 0x1d1a6f9c3591be3 0x1dac46f4df58e2a 0x24d46fccce91bef 0x37f611f8d2c9bf7) (w 0xf0c11f89cd12a5 0x19ac3378d471a5a 0x8fc4a94dff827a 0x37fc49a4e0186b6))))))) (q (q (q (q (q (q (w 0x237c3b58ce91bff 0x380e4a08855115a 0x19ac1e18df70eb5 0x37de4a08e030b72) (w 0x24d438d813d1c01 0x237c3b58ce90eaa 0x16e4335866f1bee 0x250445688551c06)) (q (w 0x323c38e8dfe9bef 0x215433588df0eca 0x257a6ffc3c3115a 0x37fe6fb8dff15b2) (w 0x380656a8cc3118d 0x4ec1db4e0390aa 0x2b647014e058262 0x37fe6ff8df711be))) (q (q (w 0x1b2c16782a50f6d 0x1bbc1918b650c5a 0x335c1ac8783076e 0x8fc037806504be) (w 0x254c2dd813d01ce 0x1d7c38e871b126a 0x197c335866f0786 0x37dc456885511fa)) (q (w 0x2d966ff85b9022a 0x231c0778c9f0319 0x330c09a815d0636 0xf641e981e11702) (w 0x24d438e875f187e 0x16e45b288df0b82 0x2154335866f1bfe 0x1cf25b2cdf7115a)))) (q (q (q (w 0x2da264fc7250716 0x1d7c1e181e1026a 0x16e42e089350e3a 0x22b46fb8b651bfe) (w 0x2d9642a866b0cde 0x2da649a876319d1 0x2a5642a813d1529 0x33a62fb84151711)) (q (w 0x24d46fbcdf91281 0xa843624df9952a 0x1d943ab4dff8d92 0x237c335866f0e3a) (w 0x257c1e18a95126a 0x215470088de952b 0x2b646fc4a95952a 0x4046f44a95952a))) (q (q (w 0x12ec3624de9820e 0x7942da4df9896a 0x1f643c687eb0102 0x119401f84b70fba) (w 0x31044f784d3003e 0x37a469a85850c46 0x2d9412a88fd0cbe 0x215409e895f152a)) (q (w 0x25044af8b69124e 0x1e340f088548f1b 0x2da60838b8a8f1b 0x237c3c68ad5118e) (w 0xf46b0478d90aa 0x249a69ac13d007e 0x14942bf478d8f1a 0x2a526f4c5ef0bda))))) (q (q (q (q (w 0x19cc1e04e018b0a 0xfc410789b50786 0x237c1af83a7068a 0xa54077810110ea) (w 0x1e345b2806b052e 0x215409e81d9022a 0x1e3c0ef8080822b 0x7c23280818936)) (q (w 0x27bc62085ab1a6a 0x197c53784d3022a 0x2a545b2825511fa 0x24d43c68e010a66) (w 0x16ac3ee411590aa 0x5842698d350efa 0x3d4082813d14de 0x14cc54a88fd0cbe))) (q (q (w 0x188c42a878d1c02 0x231c42a8935022a 0xf063d787a8822b 0x1b1208ac115124d) (w 0x1d6a33cc679096a 0x237c6e583c30ed6 0x250454a85b90cd6 0x37dc08a8855126a)) (q (w 0xf061e08246822b 0x4563c68ad90229 0x18723c6c7711a29 0x2b5223cc48508f2) (w 0xfec1d388750c0a 0x7fc03583610ed6 0x12164a088df022a 0x237c3b58dad0729)))) (q (q (q (w 0x12144638941124e 0xcca1cac9411bf6 0x1dbc4af4485853a 0x21d42d189268c0b) (w 0x21560a48c9a8f1f 0x35da4a0c395124e 0x1bd43a049b58786 0x27be0a48d2c8e83)) (q (w 0x18b254ac2450f11 0x10ba56cc2c7059e 0x454251817d0056 0x7a46f283f096cb) (w 0xd841ca806b03b2 0x16843024c9b822a 0x141c4ad89270dc6 0x19ac64d85df09de))) (q (q (w 0x18161ca806b0cd2 0x7ec1f883a70f1d 0xe5403586051066 0x1e3e08a83610c0b) (w 0x45450581e31065 0x37ca64dc1d9072a 0x3ec1e283c7038a 0x249c18e88fd0cbe)) (q (w 0x1b8a68ac8c7115a 0x1ac334866b0ed2 0x7ec5054d2d89de 0x140428389171066) (w 0x34542ef8d2d12b6 0x250449a8395022a 0x345607783c30f1e 0x1d7c4a985670c7d)))))) (q (q (q (q (q (w 0x2bac1ac823f0e3a 0xa54335866f0256 0x3452696c8ad0cda 0x34b419982150422) (w 0x1e3c463831d13ba 0x250449a88df0786 0xf0c302478f915a 0x237c08a878f06ca)) (q (w 0x26c6a688328c0b 0x5f4696c9171a2b 0xe5408a81d91936 0x15e45f24c9b81de) (w 0x20cc0fd8d0897cb 0x177c5f289170a06 0x4541b283951936 0x25413c4c9b81de))) (q (q (w 0x5341ac87c70472 0x454035812b029e 0x2774199820f1936 0xd944a08935063a) (w 0x231c46f81150f1e 0x10d458a46058c0a 0x256c320894a8f1f 0x10d42368a49082a)) (q (w 0x254c38f863f0c72 0x19b43358239047e 0x326e4a08935072a 0x237c1ca85a115a9) (w 0x7c40624ad5924e 0x11c2684c395022a 0x1f1c281888b1b9e 0x25404d80891066)))) (q (q (q (w 0x373e1ca811500ba 0x190448b8a4912b5 0x18e44a5843508a2 0x85c12c871f0c7e) (w 0x9b4199823912a6 0x19b4335831d144e 0x256e4a08935072a 0x4540c0857916c9)) (q (w 0x22b4302895a96cb 0x9e24adcad5118e 0x8e41078be51a5a 0x2774513833301de) (w 0x24d41ca806b063a 0x2b5446386051282 0x237c08a895b06ca 0x2b5446386050f82))) (q (q (w 0x254c38f8b748c0b 0x19b43358239047e 0x249c2d08dcc92b7 0xe1c1ca86690cde) (w 0x318c5174ad58c0a 0x257a5bac217082a 0xfdc631c5a10eca 0x18141c3806b0786)) (q (w 0x34b646f83951a12 0x21d41c88df512bd 0x257e1c386690cde 0x24d44ad8d2d144d) (w 0x373656a88c71282 0x2cc26f2c2a70d95 0x18fc4e284350a8e 0x326c4a982590e3e))))) (q (q (q (q (w 0x34b4513826d0472 0x197c3358dcd122e 0x250449a88fd0cda 0x197e56a88c7072a) (w 0x85c2fb8a1904c1 0x22b432f892691fb 0x28662bc8ce08cbf 0x2243e381170189)) (q (w 0xcec4e2820f04f2 0xe5408a806b01de 0xcec68a817c8677 0x289c11c8a19122e) (w 0x1ac68483f10786 0xe5408a8365126a 0x231c30283871282 0x249c46f865f15aa))) (q (q (w 0xf0c68483f08677 0x18141c3806b06ae 0x4ac46f865f06ca 0x231c08a833b063a) (w 0x254a19dc92715aa 0x10d422886ef0c5e 0x15e44ad856b06aa 0x16e44a08935022a)) (q (w 0x1c7438946058676 0x19b4337853f0652 0x15ca32fc941126a 0x474572495b8e22) (w 0x1342b94ad5822a 0x197c38287110f8e 0x2b9c11b87190692 0xe9c08f817d068a)))) (q (q (q (w 0x250449a829103e2 0x4541b0833b0b72 0x19ac3378b488523 0xcec2dc8941126a) (w 0xa4406283948cbf 0xf6461f429191be 0x326c4a98a930e3e 0x1814513826d122e)) (q (w 0x250449a81150786 0x7c432f833b0b72 0xa4446388ad022a 0x257c4a543d991be) (w 0x4344e28335042e 0x231c18e83d910ea 0xa4649388ad0522 0xa5c14a83cd0cbd))) (q (q (w 0xa5e2bc89c2852b 0x245c08f8dcf02f9 0xa541b281f11432 0x4544a089350522) (w 0x9e41e18b3c87b3 0x27141c3820f07e2 0x2b54044831d066a 0x7c41b2806b01de)) (q (w 0x9cc310406b822a 0x15cc4a586f5006a 0x11bc2388435082a 0x20cc3e385030a7e) (w 0x17404a809b0112 0x231c0358b6502fa 0x7c450c891707b2 0x250449a866d0cd2)))))))))) (w 0xd941ca833b0b72 0x3141488115052a 0x1ac927072a 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,144296340689158281091032394228289358675972),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(26,1925270),(40,13825794191),(41,1035941177416278159),(63,178283313818643190094904737796),(64,1182062010135729164664361580079936821027454980),(73,7969916788280344584325),(87,67),(94,62871780364736985262334088),(110,7969822190145161552008),(111,102265387180181),(112,102266997989525),(113,13745371881480),(115,56628070391816),(116,1108005919353659542),(126,14942159953224739758086),(138,1925272),(146,85772108734599),(148,4381478367606713826228097866858628),(160,2150158273491163044391430826016772),(169,14362534021),(198,8412530502476195242009),(199,70126110225837986101665990),(204,139103590424749),(215,62870636581021727692275848),(219,8301958157414907936913),(221,65893393982526506971316364),(232,74357830308926942525276326),(234,427876601364160532),(259,222108194734179),(260,218259904036963),(261,224307217989731),(262,9445818460806728720560),(271,10773132750418941878276),(272,10773348923201055662084),(273,10773348927599370608644),(288,463926292795170823),(291,10847144907794660253702),(307,2150187984958800258232302042628102),(310,56629010014249),(323,73753035317191154398240964),(324,981902380337037398),(325,1806001728584532012),(329,864795044384989340),(330,1925312),(331,64987179156600257604927636),(356,3355828239),(358,77380144655277889508679840),(366,9445872513900143747260),(374,831924723608170158329017245737),(379,33853833920188962826453008),(392,77380144857964063808102545),(395,56629009915929),(405,76473634987712128386293907),(406,29139004497942),(413,1925214),(418,846777897163456660),(423,5192923326925279062998908862267552),(430,463910897015136273),(448,12818202646),(449,1153056759436763291),(458,1925216),(465,1139539361270186141),(473,1153060609002479789),(475,1842008532686258180),(477,1135012671898681500),(478,9261130317297867784340),(479,1135011022027219100),(480,262474118076930293647676858374),(487,1677885457),(493,382835107062530056),(502,8301904127413720400020),(510,80273342496835),(514,213861857525859),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(521,508962288800735305),(526,262474119147017109002143678489),(528,74357129229057803381055638),(529,11953940561512800755716),(530,11953940565911115702276),(535,112163609419908),(536,125357748953220),(537,125358017388676),(546,12027664488512367419398),(547,12027736546106405347334),(548,12027736550504854511622),(550,74357719601440902302261449),(557,963883583378350214),(558,1035941177416278150),(559,1080995317645164718),(570,463918595744276548),(572,8707894637619850805385),(578,270245118056210477),(589,15053020595190753755202),(591,112709740839044),(594,113809252466820),(597,120406322233476),(599,138554573168781),(623,1153045214162182304),(639,138551350796373),(645,65289927187903518518485139),(662,144296838723706290206013813650359027146756),(672,9003056070092773687460),(687,32989308690468),(693,999917878962077846),(696,1013428127551529110),(711,9076798003793396162710),(729,262472305868963647901279993884),(731,20605184092936967036127233118293770244),(764,139104396042430),(766,15436906723),(774,16980517093),(776,12818202649),(782,1062977070777794724),(785,47830903496724),(793,8855513643798457016494),(794,75566940564452161588019367),(798,1071984270166769830),(828,68727060938829),(830,1040449724912705683),(832,13429734148748914294828),(833,13429788193594314162220),(834,13429788191944442740780),(843,73752924623204367514050724),(845,1135039063399366828),(846,1080994217999302828),(847,1135039063399170220),(848,5192920853161189796119410466226348),(852,1648379043718479918),(853,1648378493358686254),(862,9002880402216092672153),(864,16913006689),(872,76473634974205726409818293),(894,140754468831411),(915,1819522427433730106),(921,74357940935341591244529842),(928,9445872513900546457788),(930,140754468831420),(932,53332152991769),(936,9076870067985174806567),(941,140753462083774),(942,9298185943824139460677),(955,1751936540138848260),(956,1134992876326625365),(957,1769950938648330244),(958,1787965337157812228),(959,9445602263833211363488),(960,1751958533056086060),(961,1823994134176776196),(962,7748447747163028619411),(963,59380406575172),(964,56630687612935),(966,1139540463197888669),(967,109408320004134),(969,3350799),(971,3252501),(972,56631425687559),(973,119860593524928),(974,3350817),(976,3252517),(978,3350821),(979,3186983),(981,3252519),(983,1769972931565568044),(984,14352044320389790793794),(985,1783483730447679532),(986,14499618272979467206722),(987,1819512527466643500),(988,1842030525603495980),(991,14314948152665208881180),(992,10133946421),(994,9445602263833278414911),(995,129202415255684),(997,3252549),(998,3285317),(999,3318085),(1002,3252551),(1004,14794766178158820032578),(1005,14942340130748496445506),(1006,14610298737421724516418),(1007,1139543210634780829),(1008,8892371098750474723463),(1009,14315051745353585434628),(1015,9445818456958035034265),(1016,1801508028924248122),(1017,1837536825943212090),(1018,80273342496875),(1019,756685010740740136),(1022,2515298598550835422096582739853378),(1026,1026900988382969956),(1029,900800198816596040),(1030,80273342496852),(1031,105562915258500),(1032,1134987379439861884),(1033,1080944183911415920),(1034,963850593599782998),(1037,8892384591956030169248),(1041,1062977070777794597),(1042,657604719426961424),(1053,140754467790909),(1057,65289410679057909309161607),(1058,684627416702812184),(1066,6510272597),(1069,132506252411087),(1073,9335137996365948010692),(1074,76473192036146037067686053),(1085,1013428127551529120),(1086,9445872508951535780027),(1087,8892362091551219982469),(1088,131957302001805),(1089,1035908187637710950),(1090,1139548159779283125),(1091,869294244422172825),(1092,8523364151435908554902),(1093,1031423831812808851),(1094,1153060609338359871),(1095,633901773712190889436732694676),(1096,68009493773195773224362132),(1097,554661821809682296806736838804),(1098,8892371097102147199126),(1099,70730610069669692843434119),(1103,1008886589873487968),(1115,810728206269186100),(1127,76473192198282221259759776),(1138,140754468921532),(1139,486444288650321940),(1141,486444289657053225),(1143,454900949786730537),(1145,1085494517548261569),(1146,1049465172316979241),(1147,2150098844208105591415719610859524),(1149,40546078795680418987359757708767182996),(1150,3911173669916938412070),(1151,77380587588827933520355534),(1152,5838979122),(1154,123709756686490),(1156,77380587633871627583520972),(1184,1925207),(1197,9076798001593164652694),(1201,454917444138770437),(1202,6936804533563372576901),(1203,51682885672982),(1204,6383316631413488566420),(1205,128655814025388),(1206,1013428677374386336),(1207,46733271146521),(1208,139103321890989),(1209,972895731106570438),(1210,56629546762262),(1211,382835107532316694),(1212,140753462083795),(1213,8043501078399339872396),(1214,51682885484566),(1215,4161183766),(1216,5838979125),(1217,999917878962176150),(1218,463922444504473625),(1219,270245118056046617),(1220,1067421288924741716),(1221,101715093651496),(1222,60480052568134),(1223,139104597057724),(1224,14647012049694654365700),(1225,76473634974205726409867453),(1226,140754468896956),(1227,7181475908),(1228,105563586043989),(1229,16980123829),(1230,1013431976446140576),(1231,1013428127148458119),(1232,977365238222061640),(1233,977365238222078024),(1234,454910296507842580),(1235,1049444273005068328),(1236,76473561187228334476247236),(1237,74357498236005668642955430),(1238,77380587534761645697310888),(1239,101716972601368),(1240,977386682524106824),(1241,1153060609204256956),(1242,140753461043263),(1243,9335137997463043432629),(1244,7969862734086948462728),(1245,139104597319868),(1246,9113790554088039424148),(1247,1053948428160475305),(1248,106115691282516),(1250,3557064724),(1251,76473782561643820831342640),(1252,1153060609002873020),(1253,1153060608666992819),(1254,1153058959534121150),(1255,139104663273524),(1256,262470492037476332793191841836),(1257,9002857885867424587923),(1258,77380144655278989490192553),(1259,968384434159108228),(1260,1139543212245655740),(1261,1153060609606557877),(1262,4026966036),(1263,1153043564827664539),(1264,1153060609606459549),(1265,77380587606844528771080366),(1266,689132662241525788),(1267,8560262140434176327816),(1268,1053947328648847525),(1269,77380144848956864553558185),(1270,1153060609002676412),(1271,6308945958),(1272,3355754521),(1273,8412399913481976782872),(1274,810736453881167924),(1275,88520954478676),(1276,963858841211764822),(1277,88521223381088),(1278,140754468438125),(1279,1139532766213980314),(1280,46733808001044),(1281,1126021967331434643),(1282,8560158544446727987336),(1283,140751515803838),(1284,139104597409980),(1285,64987179116064012466552977),(1286,7121289990348647751840),(1287,7969822186295728988181),(1288,65288783381671362859958405),(1289,1153060609338491102),(1290,900803498021822473),(1291,262468981064678267941168398340),(1293,5111771407403575510474127448834244),(1294,1139539361270243502),(1295,4026966052),(1296,67076786634811),(1297,4612194984565687156772),(1298,76473561146694288360972484),(1299,4161183782),(1300,454892702644117542),(1301,54431530385428),(1302,76473634987712128990462130),(1303,454917442998018089),(1304,1026930679088848965),(1305,9445602264932790042685),(1306,633898146676441616215547707565),(1307,9445818464106941382829),(1308,16845750444),(1309,508960090515251217),(1310,810733700538114069),(1311,184665178586136593),(1312,328801260268757017),(1313,8412616116498780954676),(1314,88520819679252),(1315,8634116660276118233255),(1316,508960089106333704),(1317,46732801245209),(1318,62871263824369476659413128),(1319,539807146539145395109910225044),(1320,60480052248614),(1321,563009333827764284),(1322,1053948428361834670),(1323,1053946228801650845),(1324,864795044452089884),(1325,454910296977907782),(1326,609136020754362200886062203080),(1327,73753035317191154129543332),(1328,382843355278901268),(1329,7379400237759766667285),(1330,9002839869819446468756),(1331,382835108740366361),(1332,6936696433976766767237),(1333,9002857884215941685285),(1334,7121298997547969544253),(1335,47834259308569),(1336,633901773896662859063968047278),(1337,7895855029175781105673),(1338,22542136057863),(1339,81915763957782),(1340,1153060609338491070),(1341,12818104342),(1342,963856088674517077),(1343,3557081110),(1344,47833453740054),(1345,238708374114467845),(1346,62870636653085369849487502),(1347,39881383643390443131807643919503704200),(1348,62870046267194771252543621),(1349,4612194980717127925777),(1350,382838957232504861),(1351,562996686222671901),(1352,563017031214342189),(1354,6912925703),(1355,9445818464106941358256),(1356,328789163828887577),(1357,60480052420678),(1358,495452589698629654),(1359,633896029395861154103377002641),(1360,9445818463007362384041),(1361,77379886400860857776210065),(1362,9445818456959444771017),(1363,633901771609009859601386586180),(1364,8523413684433733386406),(1365,5192891141994123632034088530215056),(1366,74357239914028594649227462),(1367,9076811514592278274246),(1368,579423947584214792691799818388),(1369,9445872431974916202537),(1370,869298644079460476),(1371,1053948428361777309),(1372,8412616123095850827796),(1373,564557484216872355952596328596),(1374,633896030576466285619334987933),(1375,846777897162416149),(1376,58337681387915716360143005),(1377,6493974569610265034833),(1378,70126110225834137407889544),(1379,9445746394416463552672),(1380,9445872513900344090685),(1381,68915412937760300121620500),(1382,77380144799408473029337248),(1383,65289410679057909577621637),(1384,563017031214735420),(1385,9076870067985173766183),(1387,1153058960070918255),(1388,56631426015279),(1389,6936804533563037032601),(1390,508946894630821896),(1391,508946894631018513),(1392,77378373754333815083688096),(1393,9445872511699845120186),(1395,846777897163235461),(1396,55528894308372),(1397,95668787273879),(1398,105014636109975),(1399,65289669010057028514816133),(1400,463918595878494230),(1401,8781695141207319584934),(1402,9076843046387410083975),(1403,4990067045656851374555240179499174),(1404,9445804949457486725286),(1405,1022420481855627428),(1406,9445859000898815402159),(1407,77380587521266241387331744),(1408,77380144857962415681773744),(1409,1071984270167023782),(1410,1013428677844189334),(1411,360328106927792145),(1412,9445602261633180622909),(1413,508966136420106257),(1414,9298023808193663434908),(1415,8449437547608159715461),(1416,60480052568102),(1417,1013428677844287638),(1418,56631627399206),(1419,463926292795432998),(1420,8855121781692070961176),(1421,9076883582632884445361),(1422,1080943081043664937),(1423,17614177713508382658974751463701684228),(1424,1139539361538744494),(1425,9076870068535266418886),(1426,1080969466973855761),(1427,1080969473349263401),(1428,9445840983753674440876),(1429,5192905996973433584918596347543654),(1430,1153056759436238870),(1431,2150183033198643116711202311913476),(1433,1787965337627713540),(1434,14942340133497879494722),(1435,15053020599039514230850),(1436,454896551270432809),(1437,9445602261634255282336),(1439,6493974569610130817105),(1440,7047444454062500708488),(1441,105010273001497),(1442,508960089106317320),(1443,436895895045480456),(1444,1126030763626258622),(1445,90716488089668),(1446,3800484189480675614761),(1447,382843355748802580),(1448,1153060609338359998),(1449,131399223705648),(1450,8634058124478226407589),(1451,1053948428160475281),(1452,139104597450940),(1453,117656133574742),(1454,7121289990348714803263),(1455,60480052543529),(1456,328785314934104086),(1457,7584178224),(1459,9261373529272213880982),(1460,46732801212441),(1461,144131132672245765),(1462,60480052568105),(1463,139104395690165),(1464,252563344724350999821138575364),(1465,72544293960492768682025108),(1466,3726625148993387438100),(1467,138552827191382),(1468,46731391868947),(1469,4160929811),(1470,4160954387),(1471,81919321194564),(1472,4161159193),(1473,1153060607727689918),(1474,633901773527669405504108732564),(1475,17593863929875),(1476,563012082607079492),(1477,2147688468),(1478,47833453936665),(1479,1153056210285240527),(1480,16912310332),(1481,1153060609203863739),(1482,2147688456),(1483,22542136057873),(1484,56631426072617),(1485,972895731106570441),(1486,463926290513469476),(1487,70730204196258027646017668),(1488,1648379043718479911),(1489,454910296977907720),(1490,3726625152843020312601),(1491,27490542338055),(1492,454892702778163205),(1493,1139545960554700990),(1494,130299712094288),(1495,4746623650774252489188737853563013),(1496,247610980104290664207699984388),(1497,12064648055249806393410),(1498,307042983687519092713074475052),(1499,53331683303456),(1500,486444287844851717),(1501,8523395679932775022793),(1502,307042983687456031321362907180),(1503,25390246441303524251942918),(1504,1139545961830138078),(1505,1139545961628704990),(1506,184665178586120209),(1507,7181475876),(1508,1139543211775811774),(1509,56629546958889),(1510,27491079413798),(1511,1085491220153893009),(1512,1135039613288546406),(1513,382828510462550021),(1514,59380540940324),(1515,463924644199129120),(1516,869298644079050780),(1517,12818202662),(1518,9445818460808339390640),(1519,59380540940356),(1520,1153060608667033781),(1521,6778626084),(1522,64987179224159199817810068),(1523,1135039063399170237),(1524,9445872482560035291284),(1525,2150187984959095415146879673450502),(1526,12147720299),(1527,17249050736),(1528,184668476852469765),(1529,59380406452275),(1530,8781695141208057897161),(1531,17247993968),(1532,55531914502212),(1533,1153054011261960382),(1534,1085494518957662409),(1535,56631627014151),(1536,360328107062009881),(1537,563005483322286116),(1538,1108016365452378302),(1539,108312969494662),(1540,563005483322417188),(1541,328785314934104084),(1542,549493036313624597),(1543,1677885448),(1544,454889953395154949),(1545,225202523840102409),(1546,134702322122836),(1547,8892371097102147199144),(1548,9076883580433055883436),(1549,9999482905),(1550,454903699236519941),(1551,56627600588808),(1552,77380329325399303882727622),(1553,56631627472937),(1554,9445818460256838688944),(1555,1153060606586691772),(1556,999917878961684551),(1557,113261375807631),(1558,463918595274121235),(1559,77380144799411771496726680),(1560,609133602681357536390898966674),(1561,14647097636780345917465),(1562,56628137549862),(1563,110620881945344067928195118),(1564,563012082606932016),(1565,46731391901721),(1566,1085496166010273969),(1568,47830433693704),(1569,9261364504478491115668),(1570,1139544861244301469),(1571,9076798001593969074199),(1572,1080983771162443888),(1573,70125667467949770584162437),(1574,8523395679932774949014),(1575,70126110225834137407783044),(1576,74357498236005667501834374),(1577,8560262142083443769477),(1578,1153045214162247840),(1579,77380476935390587122335950),(1580,139104060186781),(1581,8523395679932774531204),(1582,7564011834922329342097),(1583,9445859000902238060719),(1584,15053002578593220976646),(1585,1157554309803286613),(1586,12027664488512367419431),(1587,56629009989679),(1588,56628204453895),(1589,17614360195764927892965315670062546948),(1590,56631426162767),(1591,109406776270916),(1592,9076798003793396162695),(1593,10470006881),(1594,120411020517574),(1595,1076486768202145926),(1596,563012083211083824),(1597,119859250946199),(1598,436900845800595473),(1599,77379554490087314904653984),(1600,1035950524204638342),(1601,65289410679069454651039877),(1602,1153060609606951141),(1603,1085496168560468145),(1604,454910296508121096),(1605,77380144830940816776732848),(1606,53332153090070),(1607,1139545961628442814),(1608,508960090515644448),(1609,508966138030718993),(1610,7785431306752970793092),(1611,508963389319012425),(1612,423386199231766547),(1614,6308946005),(1615,68726724976693),(1616,7969822190145161560199),(1617,508962289807368260),(1618,53332153073696),(1619,9003074085041173471396),(1620,55616491367525793297211525),(1621,7121199905710507622416),(1622,307042983687519092713074475045),(1623,563012082741321796),(1624,10810269458237556883522),(1625,869294245160124456),(1626,508946894630887441),(1627,77380144848956865694474416),(1628,486444290798026772),(1629,77380144799411771564171424),(1630,999919528229519510),(1631,8449478080004202143892),(1632,2535563669437339004807910449528836),(1633,4161183769),(1634,1153060608667017403),(1635,5192876272810820787438569567510676),(1636,1677860872),(1637,238708374383042582),(1638,1153054010657718447),(1639,15944596504596),(1640,1013428677843796115),(1641,62128917299217),(1642,1130525566757953671),(1643,5838782483),(1644,712771),(1645,1139534415481462938),(1646,62871706577752443885592712),(1647,1946361876),(1649,1648378493358686247),(1650,9335137992517187010705),(1651,163423802254450952530827460612),(1652,4612194981816908292169),(1653,1044962122311262409),(1654,8449455562006065258644),(1655,1153058959735447774),(1656,53881573187643),(1657,65894021054729772913016965),(1658,46731190542358),(1659,10773348927599706152964),(1660,5839020054),(1661,810740302977540228),(1662,968373436022988947),(1663,9076870068535266394247),(1664,1153052361591742654),(1665,1153054010859184318),(1666,56825417187140972093513861),(1667,77380144857966262831538351),(1669,122602056712224),(1670,71637415128356456089854150),(1671,8523368657784919343254),(1672,8449478083853298245780),(1673,1013428677844148384),(1675,131398552535110),(1676,9445746397715199697053),(1677,51682885287961),(1678,9076798002144061571207),(1679,328780366661992465),(1680,9335065933273479258265),(1681,8254898198),(1682,8302034751047589240992),(1683,67076786634805),(1684,72240106916522971331068040),(1685,9445818456958974894240),(1687,119860593524820),(1688,815235655193903188),(1689,1031430430090764457),(1690,47830433603591),(1691,1071984270166999238),(1692,1085495069048881318),(1693,77380587633843029877661717),(1694,604186074354943536044875022504),(1695,1139516271526060060),(1696,15089819494550180372486),(1697,981897982155882520),(1698,8634089656273023344775),(1699,51682885484569),(1700,77380587633871627180564654),(1701,1080925486777049109),(1702,53332622778385),(1703,51682885672985),(1704,17614238560735380151456110419145769004),(1705,131957436235919),(1706,47834259144711),(1707,1044962120431952038),(1708,463918596079820822),(1709,1135024764311314518),(1710,85771571437601),(1711,454917444139032612),(1712,391851653038546966),(1713,26296571781038489540403204),(1714,436900846270357521),(1715,1085494519158989001),(1716,70126220951342272520454278),(1717,9002961468658854166676),(1718,1013428127752831126),(1719,9445818456959444689056),(1720,62127776063527),(1721,1153045213558153376),(1722,626462345010679638975304089672),(1723,140753461821535),(1724,130305551278212),(1725,9261373532570748764310),(1726,74357719556396108056346774),(1727,77379554359468630516039833),(1728,3984951630216428855321),(1729,4612194980716322660393),(1730,9076798001593970114583),(1731,999917878961578119),(1732,8523409192380991725769),(1733,50033618206745),(1734,1139541563112169662),(1735,8634089656273022886021),(1736,77380587633871627583324333),(1737,53332622811168),(1738,252559716987521837668862312452),(1739,262463237744553761983627837444),(1740,8412679160296561352741),(1741,9298059812248247607377),(1742,178283314408939000453610389508),(1743,2028404386586195586886435954900998),(1744,508967237542551600),(1745,1008926177124515936),(1746,262470492037476332790507159556),(1747,77378373754336014173970577),(1748,60480052051990),(1749,60480052076566),(1750,12818505781),(1751,702645108310474773),(1752,454892702778335252),(1753,1153060608801603774),(1754,85765463941141),(1755,1067448230181314708),(1756,67103352950413652806238343),(1757,72241029379841192283472006),(1758,65289410719601851297374341),(1759,2028486098790218399601680219283477),(1760,8560329705974398263431),(1761,119687567288493311217205314),(1762,77379443791607924314964101),(1763,17614096571487847391846150224063021060),(1764,51682885648403),(1765,47832916992025),(1768,563012082606833700),(1769,55531914371117),(1770,70125630574459423940616337),(1771,212949263467218831024366600196),(1772,1319612968828518444),(1773,1112492474403037348),(1774,328789163828871193),(1775,1652879341253935148),(1776,18777597050402363529304283675741339692),(1777,563012082741321764),(1778,508950742452011053),(1779,382843355748802585),(1780,77379554490086212238508177),(1781,807162900397201507375384698886),(1782,360328106927792153),(1783,8302034751047320469649),(1784,2150098843603384418182525842767876),(1788,7584202829),(1790,463922444504473622),(1791,62129789599789),(1794,15089828501747556081668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080911,get4 s2080911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c2dc8c631b89 0x128c254814f029a 0xa541ca833b095a 0x250449a8115006a) (w 0x43c3be4035924e 0x19409d815e80d7 0x4560228262818b 0x1b22139c447007e)) (q (w 0x1552148c4d9099e 0x1d8c5a8429584ce 0xedc22185548677 0x106c5fc43959c0a) (w 0x128e2c486f287b3 0x12a63ec87eb0b69 0x38142c287ed0b69 0x12dc1ff85550aa2))) (q (q (w 0x16d2256c5330a92 0x19408a44998932 0x45670283b70aaa 0x12d44cb85850b6d) (w 0x4145d28415087a 0x362c24d460589a6 0x19a638b8c448cbf 0x2db466b86631b49)) (q (w 0x2f1c3da466b847e 0x111c66b87d304b2 0x107c69a866b16e2 0x31042c284b7082a) (w 0x29bc2698cd90a92 0x19b609e89670a66 0x181425a89971981 0x134c5b88ba5082a)))) (q (q (q (w 0x1072302c0f5020a 0x195c247466f887a 0x1f661d48d3e8f8f 0x1f1a419c5250bdd) (w 0x1f1e29285ef0ee6 0x1fa443ac4d30f61 0x12dc2c285b5095a 0x2cda256c5330a92)) (q (w 0x176c2df815d1c0a 0xedc032815e915b 0x1422348c79c0a 0x381446387d30aaa) (w 0x98246fc49b0f6a 0x1942aa8917808a 0xf6432f49278276 0x134c32fc5f7072a))) (q (q (w 0x4f44b3853314de 0x24d633680f5020a 0x19b449a866f0c09 0x259c2998a6f09a6) (w 0x151c4cb4605827a 0x19b6057866d0c0a 0x24d61d487711359 0x105420f8d350101)) (q (w 0x188c6208585096e 0x14cc53784d30a92 0x197a040c13d12ce 0x29bc26988ab113a) (w 0x197e09e89670a66 0x7e43b88c2f1709 0x25042e088a69283 0x33024a5c5b90a96))))) (q (q (q (q (w 0x14cc53784d30cde 0x3d432f894b1162 0x3bc080885d020a 0x259c44e88ab0102) (w 0x16ac0aa85ff027a 0x21741d3894b1162 0x259c04080ef0202 0x2274455889b027a)) (q (w 0x197e0aa85ff0cda 0x1934336c6c512b1 0x14943f3848f0a12 0x245449f88310f96) (w 0x108c33086631292 0x1bc03a85db165e 0x10d4269805d00f6 0x4dc2aa815f02ba))) (q (q (w 0x161420783ff096e 0x353c32f85330a92 0x1f9e17383f68a13 0x4541db8cf7124d) (w 0x1c6462241158f4a 0x236443088d711c6 0x1c9e39386f29297 0x252c4a9c5ab0935)) (q (w 0x4042c285c111ba 0x4546a7855509a6 0x41407a813719f2 0x14cc197865f0a12) (w 0x24ec4a0894e92bf 0x29ac49349ad90de 0x2d7c5b849279aaa 0x21cc38c83a7124e)))) (q (q (q (w 0x270e33186651292 0x83c35482ef04bd 0x1bbc3db834d0c5a 0xd641e383c50636) (w 0x10743c1823f062e 0x2f644d68719124e 0x152c4e1849b0b56 0x454404855502aa)) (q (w 0x14cc6c5832f19f2 0x20262f5893e883b 0x13bc25a81d90fba 0x37b42bf81610efa) (w 0x1074230807b087a 0x3bc0aa854b0a8e 0x33e407a81050202 0x10762998d8b0aaa))) (q (q (w 0x249e1308cf704c5 0x155426985b90839 0x4dc4af85c10a66 0x107632f8d4f0a12) (w 0x142600f84651761 0x134c00f8465165d 0x58a4afc55502be 0x152445685db003e)) (q (w 0x16144af48ad8a66 0x14cc2a484b712ce 0x22744e1c137135b 0x286620e865f1156) (w 0x19ba535c41d1135 0x161424d83b7072a 0x3d408288ab113a 0x259c299855509a6)))))) (q (q (q (q (q (w 0xe5620e8a19026e 0x8cc2bf85250165 0x2fa46db85ed0bde 0x6f4458878d0ee2) (w 0x7e41ca84b10b56 0x22a40aa854b114e 0x259c2dc80ef0cbe 0x217453583a7026e)) (q (w 0x170420e8a190202 0xce21cac13712ce 0x10766c082170e76 0xa2e1cb828b0f85) (w 0x198425681a30c45 0xffc6c082170672 0xe5e45985330a92 0xffc462813d12bd))) (q (q (w 0x133c46e849a895b 0x153c7028bb11802 0xffc2c280c50262 0x197e2998549096e) (w 0x199c33283210de5 0x15540af89ad0a12 0xe5c256865f0cdf 0x12dc1ff8585018a)) (q (w 0x22ca1cbc5330a92 0xe546a78397083a 0x764404849a872f 0x15fc0b184ef099e) (w 0x2ec4230807b1802 0x152c098854f1c0a 0xffc06285b902aa 0x161406284ad0cde)))) (q (q (q (w 0x14cc2a484b707fe 0x764419881e8263 0x4dc0af815d00ea 0x22fc4658a430ee2) (w 0x17fc29985490b72 0xba414844ad8262 0x1edc3ff849b0d06 0xc7c6e988c70f06)) (q (w 0x180453383390642 0x12b46c082170cc2 0x12dc1ff8585018a 0x31609885330a92) (w 0x237c40f86250f8d 0x10d4269805d00ea 0x7e409b855502be 0x217c46288bf1486))) (q (q (w 0xe5c06285af083a 0x12dc09885ff082a 0x15242c2840f07fe 0x353c2dc83950a66) (w 0x4c61d78940818b 0x41c46288b50c09 0x171c6c589528523 0xe5408388b2872f)) (q (w 0x3c059441d818a 0x1cac2bf850d0a4a 0x6f42f682bb0d26 0xebc38a87430bde) (w 0xd40fc87710f1a 0x12b41cb88ca895b 0xa444608115083a 0x3d445a88c5117e))))) (q (q (q (q (w 0x3140778107147a 0x5541ca85330a96 0x57a062cd4f0b72 0x4140378bd3038e) (w 0x263a062cd4f018a 0x17046a74115875e 0x227404040c5818a 0xe5444c81071156)) (q (w 0x22ac44e89c3018a 0xe540628899020e 0x20e433488588523 0x31221cac83f109a) (w 0x266c42c43978a2e 0xe9c55d441d907e 0x9822a7c361023e 0x10ec11f8bb1004a))) (q (q (w 0x10dc6d246018a12 0xdcc3794605882e 0x153e0f8854e8cbf 0x266c43c466990f2) (w 0x3692337c41d0a9e 0x1f0e085859b0b5a 0x9923e3c01b17e1 0x26c2404c01b0042)) (q (w 0x17bc2f684ef08e2 0x1994379483391ae 0x1354362489d8cce 0x17ec69b48c7899a) (w 0x108a46fc6410d5a 0x1fac3d887cd086e 0x1f3625b85b50fd2 0x10dc21d87db040d)))) (q (q (q (w 0x1f2422084048fd7 0x1bcc3f58423165e 0x101625b87cd0e72 0x10dc3f587db0e4d) (w 0x25060f987ee8e4f 0x254e17782e90f65 0x257e2d585990fb9 0x12622afc38b0abd)) (q (w 0x81c2514499892e 0x152410b84b70c0a 0x14cc18e889d138a 0x96423849678876) (w 0xb42535ca271433 0x12dc5d842c98592 0xdcc3f942d18a92 0xebc1fb43738b12))) (q (q (w 0x43c10a89c49527 0x12d41bc8a6a95ab 0x151c2c485b50fe6 0xcca2c4c10d0fda) (w 0x257c18e858906e6 0xc7444e8dbf0de6 0x1bca1b9c4370a66 0x23121bcc35506f2)) (q (w 0x197c19a458997da 0x1fac30283210e4e 0x1834464465f8a66 0xd12393c8c11196) (w 0x10f432f47eb86c2 0x104421e86048cbf 0x155401f89168c0b 0xb467d4917828e))))))) (q (q (q (q (q (q (w 0x1d8c46b4a6b8c42 0x1741314ae58eca 0x15540a187769663 0x12dc2da87cd0fd2) (w 0x1fa60a180da8f9b 0x1bcc26c8631040d 0x1fc44b3849b0476 0x1e0c16883b7000e)) (q (w 0xe240cf87e90012 0x16146aa889d15aa 0x152425b831d066a 0x264e282110a66) (w 0x1df432f81430aa9 0x1f342df8dc3165e 0x15242c284b70012 0xc746aa889d15aa))) (q (q (w 0x8fc5b840098a66 0x5242aa835906e6 0x1df46a0831d0a66 0x1fb4086849901f6) (w 0x2b5464e80091a82 0x2bc299831d1aaa 0x16d2004cc9d0b82 0x43410b8be30b0a)) (q (w 0xb460578d410fda 0x350416885bf166d 0x35540048217138a 0x2bc299831d113a) (w 0x9642374009993a 0x1f4410584230c62 0x17ec35681d085a3 0x1a423641d18e36)))) (q (q (q (w 0xedc1684373887a 0x5040a184cf09b2 0x1ce420286f30aaa 0x161419a85a10b56) (w 0x2b542d78549138a 0x14cc18e8d55113a 0xb4611f86308283 0x2274202c5c712bd)) (q (w 0x35540a080fb0efa 0x2b540578533063a 0x289a0a0c009193a 0x1edc11d8a290586) (w 0x3ec1c5838f0f06 0x50410b89c50666 0xc7456a889d1aaa 0x2605785330012))) (q (q (w 0x5064268c2f10ad 0x126646b899b117d 0x62c3f445b5928a 0x22fc3b688c88317) (w 0x108c3e787a28cbf 0xec020846f124e 0x426984cf0aaa 0x249c02085548847)) (q (w 0x2cbc3d1843d00d2 0x600084230fb6 0x33dc2aa844304e5 0x1f0c48b8373028e) (w 0x1e8c3e980f90216 0x14cc3ed87b50952 0x46d240698a8e 0x1f0a085c5c50b8e))))) (q (q (q (q (w 0xc940c540f981f2 0x180422341478216 0x51c3e98003082e 0x162400084a90f6a) (w 0x16140a485c70aaa 0xe2998549096e 0x51e38d86b91785 0x50c5bd418b943a)) (q (w 0x26ec0c588da84e7 0x62e01a87171336 0xedc012801f04c1 0x2bc001442399ae) (w 0x230c0e888c88007 0xebc42f44cf9182 0x1ca403487430b5a 0x231446088b30e2a))) (q (q (w 0xfd23e1cae5015e 0xd41b081ff1562 0x2eaa3e7c3a90f9b 0xd844b583490e0a) (w 0x24ec46b81990752 0x1f4601a8717109a 0x1f3e42987cf11b9 0x1a44cd85ad1295)) (q (w 0x2b943e187d10f9e 0xc07785b9015e 0x25823e1c5c50b8e 0x2f643e647cf83a2) (w 0x238c3b580690b5a 0x25744658859128a 0x2bc2e385c50f86 0x25aa034c00301de)))) (q (q (q (w 0xd414c45c5806a 0x1f0e01a88648533 0xe8a350c0350d41 0xd452b43a3806a) (w 0x1fb601a8a1a8fa3 0x2ada3f8c03514a9 0xd44674865806a 0x252e01a89e8919f)) (q (w 0x28724b3c0351641 0xd454f496b806a 0x3e01a800e93d3 0x2a8a1a7c035069d) (w 0xd44f14a1b806a 0x287601a8b5693c7 0x52009c0350025 0xd458d4015806a))) (q (q (w 0x295e01a8a7094ab 0x3062538c035175d 0xd45584a9f806a 0x1b4601a86d09547) (w 0x206a558c0351879 0xd44db481b806a 0x2ade01a8c86936f 0x225a58dc035173d)) (q (w 0xd46634897806a 0x2cbe01a8d489643 0x35124dfc035137d 0xd46c74b3d806a) (w 0x2d5601a8b5496af 0x291a55ec0351579 0xd44c94a47806a 0x2439a8068806b)))))) (q (q (q (q (q (w 0x264e12a80c5193a 0x4421bcc32306f1 0x264a5afccd70f8e 0x88a4c9cc9d0b82) (w 0xba43654223854a 0x207a5b2c6c50d56 0x2dee41f89f5179e 0x1b225cfc22304bd)) (q (w 0x7444a14baf85de 0x1fc25f4c93b127a 0x7fc3e683f905b2 0x21445f6c76b06c2) (w 0x1dac3ad8b2d0e36 0xbb43634be997d2 0xf1439b87b716ca 0x201c06b82730de6))) (q (q (w 0x27441e281ce96cb 0x2c9417780b703da 0x6245b28ce71012 0x238435c8a590372) (w 0x1c6c0e889fb0c7e 0x236446d88610bf6 0x1e4c0a480ef1082 0x1ec43f2849b0f3a)) (q (w 0xf0c5f440b7815e 0x3bc06b82730de6 0x73e3928a2081af 0x6c40482ed08e1) (w 0x133c06b80b683db 0x1edc0f6811116ca 0x8f411d8267039e 0x1f945af8ce30472)))) (q (q (q (w 0x1ec43cb8209100e 0x16ac4af8435166a 0x171c03485550b5e 0x31405780090292) (w 0x151c2c288550b72 0x2de12a8c9d0a66 0x1c642d786bd10e5 0x25244ae88dd0636)) (q (w 0x2dc42988c5113a 0x95400480c50a66 0xb9c12f40b79326 0x7fc43640d7841e) (w 0x2fb43ad41ed83e2 0x1dac0f68aa305db 0x1f1c2d78ce6899f 0x2411f8cd70f12))) (q (q (w 0x2dc12a80c5015e 0x2464e885500d2 0x26c2034c255018a 0x5f40c0805d08de) (w 0x23845d787b6816f 0x81c0e88463039e 0x8fc67188db088e 0x1f5421182390476)) (q (w 0x15544af849b100e 0x23640a485c7166a 0x264c47185ab0002 0x1a42c2854911ba) (w 0x14cc0578c9d0012 0x1fa40e582728847 0x180413341cb864a 0x327429980010c0a))))) (q (q (q (q (w 0x133a000c0af0012 0x449f8873023e 0x5242e385550396 0x168421185b906c2) (w 0x16bc64e85850a92 0x603485330b56 0x1cbc364870115ad 0x12246a18b190fda)) (q (w 0x15fc6b985170a4a 0x30bc2f785ed09de 0x1dac38c81f90282 0x4426884f1072) (w 0x32742dc80c50a96 0x1684211899304aa 0x14cc2a4840f0b5e 0x3c45b400180d2))) (q (q (w 0x105c0e5810a8283 0x1dac2f6857b1172 0x22fc41f88c513ea 0x16842a485ab0002) (w 0x31405780090a66 0x1a412a8c9d0b72 0x170400140018846 0x1a40048c9d0002)) (q (w 0xe38c86bc8003 0x338c4ab87fd0f9d 0x201c4a78239047e 0x1efa034c95d0fb6) (w 0x83c5e3410b8f02 0x72e08f83a7068a 0x300a211c3c513a1 0x99c20a84230426)))) (q (q (q (w 0x155411d823f09a6 0x140a18cd704e6 0x42d580af0a66 0x1012002cc9d0b0a) (w 0x14cc48b81438efa 0x107c0028c9d015e 0x2bc0a142678002 0x420f8005193a)) (q (w 0x134c1e384228287 0x52c11e855506b6 0x14cc13382130286 0x161400085ab015e) (w 0x108c4804143993a 0x8ec2e385ab015e 0x19fc3778ce70f8e 0x24307860b122e))) (q (q (w 0x32742c280c5015e 0x50c2a4800504aa 0x1e52133c0010a66 0x358c088855510ea) (w 0x50c2a482670042 0x32742998585000a 0x95406280af0012 0x21ca002c5af0b56)) (q (w 0x23741b081cb0b5e 0x3140028853118a 0x1600082550012 0x1d7421e80f90a91) (w 0x17b42aa857b1236 0x24d43b581490b8e 0x2bc299866f06c2 0x464e85ff0b72)))))))) (q (q (q (q (q (q (q (w 0x16d4062841d03fe 0x954004800510aa 0x217c1d78b848223 0x171c5bd80ef01f2) (w 0x290c1b98b071596 0x17bc2bd84ef1172 0x4444658ae51a42 0x314057841d03fe)) (q (w 0x42ff8c9d0b72 0x2400288550b6a 0x258c33540f984aa 0x17dc611824107b2) (w 0x238a088c001015e 0x16d407c88b30316 0x215400285b90012 0x3e664e85850222))) (q (q (w 0x1d1c2638db70d39 0x1a72088c1bd16de 0x17a439f85230a2e 0x1c5c3b1872912e2) (w 0x72e00a88108287 0xed439487170221 0x5400988828223 0x170449f4241801e)) (q (w 0xd843b2834f03fe 0x42ff8c9d11ba 0x2446280c510a6 0x1407c895d04aa) (w 0x4148883c8003 0x263838754800b 0x3163b587691285 0x229c551876b05d9)))) (q (q (q (w 0x99e18e8d5481f3 0xe942e242919a82 0xd3e1fc83fb05db 0x1fc41b9c5c507e9) (w 0xd3e1a782f90606 0xfe41fd83ab0b89 0x10160628943061e 0x133e49d8cbf10d9)) (q (w 0x502300c76b069d 0x17120a0c0150026 0x18161fa83fb0606 0x7b2031c06308dd) (w 0x2bc446d466b821a 0x236444d89a70c8a 0x1f0c19389be8cdf 0x1c5c1d483450692))) (q (q (w 0x1e264db89d48d7b 0x1e4e00780150fed 0x1e5e2e289bf07f1 0x1d9430283ad073a) (w 0xea43b28788873b 0xd944fa839c8f13 0x1f0e0ff839c8f3b 0x1f3e382832715c5)) (q (w 0x1c545e186cf1709 0x1ca43a187450dea 0x1bd44de47e58bde 0xa4629982908ffb) (w 0x1502403c6eb0665 0x4c0e545418c8a 0x189c12341cb801e 0x213408388be90eb))))) (q (q (q (q (w 0x24061da8cec9107 0xd2a48bc5f70c15 0x24d611587170f9e 0x25c642b81071191) (w 0x28f441c810d107d 0x269e351875a9327 0x16da4dec3a30fc9 0x275608281611a6a)) (q (w 0xd3a510c53314dd 0xeda565c76b03f2 0x5845bc81051a6a 0x26b256bc1490c46) (w 0x1df408289ad8102 0x724139835b008a 0x5240008a2115ae 0x2b5e0fc884084e7))) (q (q (w 0x26bc1d3876b0c09 0x9cc4268ad71082 0x126c3ee80050002 0x16142d580af0b8e) (w 0x2b5c139883895af 0x16ac2e387dd0936 0x238a56bc0af0b0a 0x2c841f64b2583f2)) (q (w 0x238c1af8bd90ed6 0x12dc2a480ef164a 0x21e451084d30952 0x14cc56b8859128a) (w 0x1600280af0b0a 0x4041f6c13d199d 0x1600285af10b2 0x12dc2a48ae51a75)))) (q (q (q (w 0x161429983950952 0x266c39487350b82 0x9cc4204ad78b8e 0x2b5c2d687dd0936) (w 0x1614002899b0b8e 0x442002c0af0b82 0x3e444d49019202 0xe9c3b58b2081f3)) (q (w 0x2da56bc11f110e 0x229a05bc5550256 0x32cc44d4b259126 0x11845ea829496bf) (w 0x83c01c8ca10afa 0x3941a28673113e 0x221c1d384cf080a 0x24044a283630a96))) (q (q (w 0x16ac46b886d023e 0x2404592894502a6 0x152c436811f13f6 0x171c05785850a66) (w 0xa560a48001114e 0x170414a85af0b69 0x262c07c4295800a 0x442e811f03e6)) (q (w 0x218207cc5af0b72 0x16bc202c1ff03e6 0x15f61078dd0899f 0xd8c676834511b2) (w 0x19bc2fa8b888b6b 0x29645238d571552 0x47c2da839f0762 0x15022dac555086a)))))) (q (q (q (q (q (w 0x28c42a0c7190456 0x236c2da866f881e 0x14cc3b388e115e2 0x203a52cc8d10002) (w 0x54c0698b2b00aa 0x339c6b785130d5a 0x17400d88e102fa 0x19bc2a488330b6a)) (q (w 0x10f421d88db0e36 0x14cc2a580b7086a 0x23440aa80af0002 0x224452c85ef09de) (w 0x16bc1b18ad7023e 0x133c2e080f90292 0x2de00282950b72 0x133c05b860110c1))) (q (q (w 0x17042d780f906c6 0x281a05bc295000a 0x45af40f985aa 0x23444d8814282a7) (w 0x62c1b189351ab2 0x3e413c41438ec6 0x92425f80f98f36 0x37c40785e9120a)) (q (w 0x4841a1817102ea 0x2b8c38181430232 0x26ec39f83a112d6 0x238c39487170ec6) (w 0x5242dc81ff06c6 0x2404471417582a6 0x62e1b1811f15ae 0x62c43c899b10c1)))) (q (q (q (w 0x241412480f88317 0x5dc3818193101e 0x2b8c08c81210686 0x12fc1d0896b0286) (w 0x1cfc4dd85ef0bda 0x238c39487170ec6 0x62c0ce83630c02 0x2dc0a4815302ea)) (q (w 0x17042dc8005052a 0x257c139849a800b 0x288426985850b56 0x167c4ea88ac816f) (w 0x134c09e85850bb6 0x7e445940f99442 0x22fc0ec86231326 0x22d441f80b701f2))) (q (q (w 0x1f9425b8b7e8287 0x1d8c0ce83af0952 0x54c51e89ac82a7 0x3e445f81431166) (w 0x4f426980b71196 0x4299883f1442 0x1445a85850b72 0xe6c1d58796816f)) (q (w 0x22cc07cc76b0c0a 0x217c0f980011132 0x168445f80b70b5e 0x2dc000898b000a) (w 0x142e088be8287 0x5d63ce88b282a7 0x15220c5c7631379 0x17640ba4273882e))))) (q (q (q (q (w 0x50c46580011132 0x160028153016e 0x108a05bc05f02c1 0x26044ee83c7071e) (w 0x227a0a1c49b0522 0x50a0a9c117023a 0x161400285ab11e2 0xa620bac5c70b42)) (q (w 0x270a14ac2fd060e 0x171c25440818102 0x14cc2a484b70b0a 0x4dc19642fd91e2) (w 0x213444182fd0737 0x5d4002832f0b82 0x108e1b2839c85fb 0x251443688d713f6))) (q (q (w 0x1df42e387dc899f 0x1524012819f0fd2 0x4342d689c5066a 0x229c133831d099e) (w 0x5d417e80af0b82 0x142c280010a66 0x16142e3814282eb 0x50e00285ab015e)) (q (w 0x1fcc3d488750de5 0x43c07d82910ef6 0xf1c1e284b70a92 0x260425483590aaa) (w 0x40a185c70292 0x99c0ba85d90b0a 0x14057831d0a66 0x1bcc30182208287)))) (q (q (q (w 0xedc3bb87f30f3e 0xe240cf838d0fd2 0x271419a8549004a 0x2bc0a1810d0b5e) (w 0x14cc0028267063a 0x2102002c5850002 0xe744654143883a 0x160028c9c82eb)) (q (w 0x20820cfc4e70ea9 0x7640f785df0a0e 0xa46329849084cf 0x1b8a17ec6a31319) (w 0x4c00b44cf8d6a 0x62a2aac00f002a 0x4c3c94147828e 0x6ee08b81ba8317))) (q (q (w 0xa0a2c2c2c7048d 0x8ac6998651137e 0x92404482788b6b 0x176e20b8dc68b8f) (w 0x19be07a8105076d 0x17ba1ecc5f707b1 0xa8c11047938a26 0x121614f84848f2f)) (q (w 0xfda098c4ad0261 0x2b2c49f44ad9562 0x16242d785a110e6 0x231400088ab11ba) (w 0xd7c46e479d800a 0x445588c50f3a 0x14cc6934001800a 0x400286650cce))))))) (q (q (q (q (q (q (w 0x187425780368003 0x21b4080884c800b 0x145c214848c895f 0x1fa6153810a8f3b) (w 0x18e23f9c5f50c75 0x1db464248338d62 0x22ae1da8ada90eb 0x2b12456c6950531)) (q (w 0xfc2480c64b08aa 0x224408493583ea 0x1f441a249ad812a 0x2fcc1ab49b1823e) (w 0x270e337849a937b 0x35e24eacd71048d 0x281e30f861b0066 0xd1419382250531))) (q (q (w 0x29663e88a218692 0x1a9e35382430c59 0x22ca562c6a31759 0x3652565c85f075e) (w 0x13443634ad79ae2 0xf46ca44d18d96 0x2bc617183a295b7 0x2f0a592c4ef18dd)) (q (w 0x1872595c6b70e36 0x281a5afc689084e 0x1a825b2cd1115f6 0x2dbe43283ab0d6a) (w 0x7dc0b08077103d 0x13bc3654b7b83b2 0x2eb6033815e96ff 0x2d3a5d7c6a30c79)))) (q (q (q (w 0xb4c1294be9804a 0x2fc617386c897db 0x16ac5f9c59913a1 0x180e30185489807) (w 0x3e260cc5190dcd 0x219430240f983f2 0x7c443283fa987b 0x30f60f88c3c987f)) (q (w 0x30f41e582f907f1 0x11046d24c3d83e2 0x9146cb4c458886 0x2ebe21a8bae98c7) (w 0x2e12643c5070d91 0x350459b4c9b861e 0x32861d189ba993b 0xa2a659c3870379))) (q (q (w 0x140c2374cbf8546 0x12a627e84a89983 0x9924f1c2d513c5 0x140c5834cc785ce) (w 0x17dc10b86088a07 0x33660cc85c4999f 0x1b5c52a4ce18eb2 0x1d5c2758b508daf)) (q (w 0x7ac51f4ce38e52 0x33de0f58bc499db 0x239a2edc3ff0bb5 0x16da41dc3391076) (w 0xb7c22f45b789ea 0x33ee219848e99f3 0x8d2684c68f0b89 0x342437042358562))))) (q (q (q (q (w 0x342655b86ad0bf2 0x344621582330c3d 0x1b8268ac0550c75 0x143c3734d2d8d46) (w 0x1cac558842716aa 0x21f4383861b0c32 0x2d56343871505ba 0x18e269dc6b91b19)) (q (w 0xb6422f4d3f8d72 0x2a3618e8a8c9a8b 0x259c1d685c51a75 0x2d563268b549a77) (w 0x5400780131015 0x1e261af87889a93 0x1e5e525879712dd 0x199c3328d271189))) (q (q (w 0xd7c1158b648ccf 0xa645238d3e96cb 0x109c5124a478e36 0x24060468900944b) (w 0x164269fc68f0531 0x353e37d86f70322 0x2eba226c6af0899 0x19046534baf8472)) (q (w 0x355622f8a78994f 0x1cfa456c72d1159 0x1940b04d598d26 0x35e625f89089ac7) (w 0xe8c3a188ad0e89 0x35566718d54915b 0x1d126bccd790e7d 0xe8c14c8d818d32)))) (q (q (q (w 0x365e3528de09b1f 0x29a26dbc2110665 0x162c0cd4a69823a 0x36262ba8d888337) (w 0x2d7a65ec5d31979 0xd7c35e4b5f8c9a 0x344638c8d108d7b 0x3562226c6470899)) (q (w 0x100c50b4d598e2a 0x2ef61508bbc942f 0x339a6c5c5391b15 0xffc5d84ce7815e) (w 0x1fe057807e9763 0x14225b8c40116e1 0xd7c2da45098802 0x18061af86008b6b))) (q (q (w 0x30f21a7c35f069d 0x1da46844c3d86ca 0x22b638a88ac9a13 0x31123e6c76b0f99) (w 0x1c645b244018802 0x31163318d9696cb 0x2e7261ac2431869 0x99c4fd4b9d842e)) (q (w 0x27ee3b48b6e84cf 0x274a034c90700d1 0x14225b7c717076a 0x1d8c3f24509807e) (w 0x99e0f882668fcb 0x2aca4fdc3af13f5 0x10542a44ab3882a 0x13f40398da49b2f)))))) (q (q (q (q (q (w 0x1d143968d3e9b7f 0x58a6e1c3a30e86 0x1c1c3a34dc580ee 0x26a632689a89b8f) (w 0x373628b850d001d 0x36fe2348dbf08d9 0x1aaa6e7c7ff0d05 0x85419b46ab9bbe)) (q (w 0x37862e88c7e9bbf 0x2172531ca63108d 0xf326f9c83d0202 0xa4e1498d5506f6) (w 0x37d6428810110e1 0x17ec65382b11a79 0xa5451a8a46994f 0x28d61c38a1e852b))) (q (q (w 0x1c5c4b58b930531 0x1c1c37c8742948f 0x34f62e58c489727 0x37de42b80a11231) (w 0x263a41dc2171075 0x239c4a64dfb9a76 0x278c1fd4e019192 0xb5414c49e387ea)) (q (w 0xe241c687b69c07 0xc7e18f83349c0b 0x1ea429d889d0f5d 0xa8c1b782471b2a) (w 0x2774163801d1a6a 0x27146e583591882 0x91e09e80af063a 0x4f418e89c51826)))) (q (q (q (w 0x304e00088ba913b 0x22763128c41113a 0x52c1ac80450aad 0x444e88489c0f) (w 0x33960fb8ce4913b 0x18dc22686431709 0x137c27284eb0afe 0x6f42c584c71a5e)) (q (w 0x1e340988b930372 0x113643483af03f2 0x358a272c4b308d9 0x844003413b8276) (w 0x1e057831d042e 0x234a275c51f1a5d 0x247c38d8763089a 0x3fc07780010a96))) (q (q (w 0x280c00a444d913a 0xf0c2dc8d469ac7 0x1d8439485f919de 0x382e1638d949c13) (w 0x177c6c9803f0b6d 0x17043a48d8b02c2 0x2494494813703c2 0x40c000873511d2)) (q (w 0x1136704844d113a 0x16de24e84a10bad 0x1136000844d1175 0x154a031c50500c5) (w 0x1e54089489d8a72 0xcca704c0af0eee 0x3722706ce090042 0x11344244dc98a76))))) (q (q (q (q (w 0x1384009444d8002 0x52c5d34e0f897a 0x3dc0848782974f 0xc7459c4e059c0a) (w 0x384e1c38b389c23 0x31aa70ac1091751 0x8fc1ac4e178436 0x329a70dc31d1c33)) (q (w 0x5246fe4ca78c82 0x20ee077883a9bfb 0x386a70ec1490aad 0xd7c1f94e1f827a) (w 0x8941a34e21861e 0x171401a4e2386be 0x2b2459c4e25875a 0x33ba564c31d199e))) (q (q (w 0x8fc58b4e278b96 0x86420c860a962f 0x38a60f28d1e8833 0x3582715c0ff13b9) (w 0xf0c4d34e2d827a 0x38be09e8b8d153a 0x20b2718c50d0bd1 0xb9c5984e3380f2)) (q (w 0x38bc2dc85569663 0x5244be4e2f827a 0x2cae2e88b2a9c6b 0x291a71bc0ef1709) (w 0x1f0a1d9c6b10766 0x8fc47e46b186ca 0x23f63468d2e8f87 0x291e5ea82571621)))) (q (q (q (w 0x2b2a71cc36d13a1 0x27424647d98fb2 0x2dae0378b6a9597 0x263271dc06f1505) (w 0x196a71ec6a50882 0x83c310861d0bf6 0x1b2c132840f0ce2 0x11841788079160e)) (q (w 0x29ee11c8a7a960f 0x6860d181a113b9 0x27aa706ce0d13b9 0x198c33649eb8ede) (w 0x3dc4ee466d8cc2 0x390621d8e2e9c7f 0x204a706c31d1c19 0x181a721c08d0132))) (q (q (w 0x7c3074e45804a 0x3a723cd9d003a 0x3072287c50f0a32 0x14ec64c4e4980e2) (w 0x37be0fb8dee9933 0x11b269ec5d11a79 0x76c0b04e4b80e2 0x1d1a727c1371c9b)) (q (w 0x3547044e518986 0x36c47028b389ca7 0x173c2ba85689cab 0x25742d089249caf) (w 0x396e0fb85ee9cb3 0x19b64ac85010cd9 0x18b272ec1e102b9 0x265a332c6650cc6))))))))) (q (q (q (q (q (q (q (q (w 0x1abc5914e5f882a 0x2c8e3b98d188d5f 0x752730c6fb0ad1 0x14c42b941d58392) (w 0xfcc1c28ab09cc7 0x37c611d8df09ccb 0x1f744af859d1c11 0xd622cec0af0efa)) (q (w 0x3cc0818df11666 0x1641284e67863a 0x2b82734c6390c6e 0x1d8c47f4ae185b6) (w 0xdf40d481929cd7 0x37c01b4e6d81ca 0x102414782bb056a 0x347434e847308fe))) (q (q (w 0x1d1437a87150ad2 0x39be0728e6d0e86 0x37c1dc833f0305 0x35e46c8837d0c3e) (w 0x11cc23e847f0e86 0x15b42b586f50e02 0x128429e8cdb1cde 0x7cc2f485230e56)) (q (w 0x176469089f90bda 0xf445a840df8bda 0xee651e8b8a867f 0x235442589db03f2) (w 0x42f681d90e56 0x11cc6c488fe88e7 0x148c00084a701be 0x4422e40df8bd2)))) (q (q (q (w 0xdf473681930ad6 0x11f668e845c88e7 0x11cc3a186f514b9 0x14f466d8cef08e7) (w 0x17b40fe852f03e6 0x128439584a70bd2 0x469088d501be 0x1bd4618858e88ff)) (q (w 0x14f466d81a90e86 0x29763958a030bda 0x41c4868dc51055 0x2974000884b117a) (w 0x17b40ec820313c2 0x14a4395847f01be 0x31bc2b44c318bd2 0x336c20a84730e3e))) (q (q (w 0x211c425884f0a7a 0x42f484ef094e 0x7e4395887501be 0x31be23f85ed1862) (w 0x163c68e80e502a1 0x14f466d84730e3e 0x17b40fc872b094e 0x243403b8ba29af3)) (q (w 0x31bc6bc882b125e 0x1cac43a85291862 0x11fc00085e909de 0x30ec435487581be) (w 0x1a725d1c0011096 0x1d141478c318e2a 0x39473681930e86 0x336c239871f0b1e))))) (q (q (q (q (w 0x14bc0fb8ba30a7a 0x129c06f847f10ea 0x7642f4872b0942 0x35e410140df8bda) (w 0xa3c38a869d0a52 0x39b40c987430e8a 0x11cc38f858f01ca 0x17b439584a1094e)) (q (w 0x297466d853d0bd2 0x11cc677852e88ff 0x336c23f81f303fa 0x1cac25084a70a7a) (w 0x234a239c5ed0bd2 0x347a23fc0df1a42 0x20a448e890b026e 0x80446948759092))) (q (q (w 0x17b40ec847f10ea 0x22ea239c0df08e6 0x276c69088491c56 0x16440d4886911a6) (w 0x1d0c1c380df0bda 0xcfc10148758e56 0xcfe0fc88d28407 0x1c0c101c9f70406)) (q (w 0x1764395874310ea 0x17a423985250bda 0x1764101470381be 0x149438186f50bda) (w 0x80e06f85e908e6 0xe6c072858f1239 0x212419f88690326 0x1d1434e828f08fe)))) (q (q (q (w 0x1c544e785910406 0x148c38186f50df6 0x17b42f480df08e6 0x234a06fc72b0942) (w 0x4dc0ae80ef0262 0x129c2978575123a 0x212441481df0942 0x311c237413181be)) (q (w 0x242c03b819382c2 0x17940988523185e 0x20a40ef80df09de 0x4cc1db41319092) (w 0x17ba096c49b025a 0x4c62c68131067e 0x80e3a183af11a5 0x1cac09885910df6))) (q (q (w 0x4c437a82028263 0x51c47f41318e56 0x2fc0634147835a 0xaec093800b004e) (w 0x1a745c2828d055e 0x51c3a187450e2a 0x7dc6f48ce519b6 0x280c25084a70262)) (q (w 0x332a098c72b13c2 0x234c4ed88bb026a 0x4c4424886903b6 0x22344c041318e56) (w 0x51e45d8577123a 0xf1435880071145 0x15dc48e89251302 0x21a415f810901ee)))))) (q (q (q (q (q (w 0xebc4b389dd0666 0x51c37a8743070e 0x234c4ed88bb063a 0x4c606f81310e56) (w 0x51e5218cb91181 0x1d120d6c1df1041 0x22f2101c68f075a 0x242a147c8bb0002)) (q (w 0x203215dc82900ee 0x1734718433f8002 0x11ce20a8bde8737 0x11fe21a86a315ed) (w 0x14be2ba85cd18fd 0x34ba2c6c07501c5 0x18fa2f2c2890002 0x1c0e38f85690e1a))) (q (q (w 0x2f0a43ac70d0ad1 0x4c22e488d8e3a 0x7fc62a4a5d89ba 0x37a57bc7710aee) (w 0x1bd47304ba38b92 0x30be17c82789787 0x2d9a62ac71d1cad 0x29142b846ff8dfe)) (q (w 0x2c0a845718a5e 0x1adc22b8d36948b 0x31be1c88e2a96cf 0x32e633d86731b3d) (w 0x33960b0801b02b9 0x110e12284431c59 0xcee38e85cf0675 0x348646f805903a1)))) (q (q (q (w 0x18ba6bcc38f1b6d 0x2ffc0b0803d007e 0x1c14388856897ff 0x36de2d0880c9b23) (w 0x234c6e2c00111a9 0x38c62828b069c57 0x395e3dc87ff0d09 0xfd2730cc450d89)) (q (w 0x39be0fc8e6d90ca 0x39c636485051059 0x2882739c001123d 0x1952510c35f0fe2) (w 0x9fc18789bf1a66 0x226273ac35f04f2 0x22ec52188b91bda 0x17542e981409cef))) (q (q (w 0x1eba60bcc171cf3 0x111450b87d306f2 0x2f54150825e86f3 0xc8c3d742a18426) (w 0x1aa43cc880106b2 0x375a1bcc00106f2 0xd6c1aa803f01b2 0x8fc61a8ad901ce)) (q (w 0x1f4e2bb85f08f5f 0x11a2446c5cf1119 0x188256ccc6d0872 0x17542b54dd78d26) (w 0x1ca43b082dc9cf7 0x1d1c3498b729cfb 0xa5c1b34e7f96b2 0x3ec03542978302))))) (q (q (q (q (w 0x91421f863080d7 0x3a0e26e845c9d03 0x1f4e3b585cf0fa5 0x2dd2742c1e116c1) (w 0x5442b94e87820e 0x2ece5d984449d13 0x18ae3168c650c55 0x319637587390669)) (q (w 0x294a745c4f3142d 0x181a746c673082a 0xe1c4fec6ed13fa 0x4143c14e8f9b2e) (w 0x1f543154e9181ea 0x1ec1ed4e938fba 0xfd44a583fa9d2b 0x3a660f089769d2f))) (q (q (w 0x352441285791595 0x12ac27785010a0e 0x127c2528409080e 0x239e07788e69597) (w 0x1fdc38a8805170a 0x30f445b898f0ce2 0x1d944ed83af18b2 0x76440885550e52)) (q (w 0x1afc2ef85a10b46 0x368c56585b90f36 0x12ac24f84a50b9e 0x223c4c747f7901a) (w 0xebc09381f5111f 0x1ca43b289db104a 0x168c40885070aaa 0x78440685a10bbe)))) (q (q (q (w 0x173c6d187f7108a 0x12943cd86bf0b72 0x3a24093c49f0956 0x155638e840b0812) (w 0x168440847f782aa 0x196a412c3c31756 0x1c4c11587311552 0x233c532834b0fda)) (q (w 0xc7411c88b70e32 0x20941ab835b0636 0x5a40b7816d101a 0x1afc3fb8d430af2) (w 0x12943cd8407081a 0x4ac2b4849f0956 0x102c20481270ae6 0x15dc0a841698e3a))) (q (q (w 0x12940b48da30cb7 0x15a42b9849f0956 0x1c742058409024e 0xe7432e8c5082d3) (w 0x1684408876511fe 0x5bc0b68da3101a 0x5a42aa85770af2 0x12943cd840d0d7e)) (q (w 0x15a42b9849f0956 0x1c742058409024e 0xe3c10d8806824f 0xcfc14441699522) (w 0x129424f84ab024e 0x183c1988a52824f 0x34720b7c4151b2e 0x7fc4ce43318b92))))))) (q (q (q (q (q (q (w 0x1cc414a8d368aab 0x1ab432487070e5e 0x37a14ac76719de 0xa1c3f640df8ec6) (w 0xe4c39e42878916 0x1fb609a8cec8727 0x1fde37c87071ca1 0x2d14463803f17d5)) (q (w 0x167c2c9850114b6 0x25440a4807882a 0x10dc3ed48258112 0x1abe22b86ae886f) (w 0x138e06884e3018d 0x307a467c6eb15a1 0x345462849db80f6 0x1c7c22b8aac9597))) (q (q (w 0x2fae1b18be4955b 0x37c268ac4bd0dc5 0x3cc0818d378716 0xd644e28a1f1af2) (w 0x12cc2124e51863a 0x12a627984a88967 0x9ea74dc5c90b1d 0x2f9a74ec35f061e)) (q (w 0x1d9c5ee4be78752 0x30663488c189d3f 0x3a750c14d0add 0x50258dcb1b0896) (w 0x33ca751c51f0a2a 0x4740bf4ea58942 0xb9617280be9d4f 0x1d5a56fcadf103d)))) (q (q (q (w 0x53445b4aab9556 0x2431f48b7829e 0x2d1e03d8b468013 0x3a4e2cf8bd71d25) (w 0x3aa6289851d0281 0x23245c281f715bd 0x3a8c0ef881e95bf 0x3aae5d181d90be6)) (q (w 0x2f12756c4351319 0x7e441f881f1326 0x2f160ec81ff0402 0x2fa757c5a11175) (w 0x33406886b3008e 0xf2c15c82b70dc6 0x7ec1fd83f90b8a 0x35141f94eb18626))) (q (q (w 0x21941fb4d458eae 0x3ad61918df09d67 0x2cee0f88b3b187d 0x290275bc43505a1) (w 0x10d422888b91486 0x3aee432885e9d73 0x1b2a696c6711a59 0xe041fb4ebd85de)) (q (w 0x2adc6128c168703 0x343475688c0982f 0x2a5c37386a30d12 0x445e8c171186) (w 0x1f4a612c51904aa 0xde2686c8bf13ea 0x2db43178c230f5e 0x23042fb82a112c6))))) (q (q (q (q (w 0x22d42588c250c9a 0x15e423086bf118a 0x22f460b88c3047e 0x3082612c2550002) (w 0x2db458a86a3086a 0x31d2610c23f0e3a 0x1b840a086a31d6e 0x2304326868b041a)) (q (w 0x95460b88c31842 0x22f438e8e79153e 0xc2c54f4c218002 0x22f438e8e791842) (w 0x2d7c4604c218002 0x97c351820f1622 0x308461282e714aa 0x15e460b88c3047e))) (q (q (w 0x445e871d04aa 0x230c1ae881e9843 0x30961738ab70626 0x1b8c09486b51855) (w 0x2b405484c7116e 0x7ec29080d1019e 0x22f402e8079103e 0x1d62054c49d0002)) (q (w 0xf141aa41298e12 0x105c49348b78646 0xbdc3d08503082a 0x30d414e88b70f66) (w 0x231411f80e704c2 0x22de2d088ca8f43 0x11c427786e30d1a 0x1ab454b86411486)))) (q (q (q (w 0x2a435f87a11186 0x3432054c8b9184a 0x1c9a3d0c8bf0a3a 0x207c28184150b42) (w 0x2cda393c6bf0a42 0x105c23289270f4a 0x10e411f88c5116a 0x1f1c06a877c8f4b)) (q (w 0x1e942c985490fba 0x18c474086ed0872 0x230c11f862d1b52 0x1a2437186a30d5a) (w 0x12c446288b51182 0x1b9c356865881ab 0x5ec06884c70dc6 0x140c40f81fb1d62))) (q (q (w 0x1c9c06a85ff082a 0x22f412a87a10152 0x308445c8c250002 0x2db469684728153) (w 0x22e412a88c30cb2 0x284c45b40d58bfe 0x1b8232cc0d50d5a 0xd6a393c6ad0c82)) (q (w 0xf0c3978a5d1b0a 0x1d6c3aa89790dc6 0x10d465e47a18e3a 0x36a431881410256) (w 0x8fc3d086a30d66 0x39e434587271186 0x34343978ea88e4f 0x35432c8cef117e)))))) (q (q (q (q (q (w 0x39e454f87271182 0x308445c8c250152 0x2a600088bd0e3a 0x22fa06acc330fb9) (w 0x2f1446586598b42 0x2d0c1f983f9006a 0x445e871d06d2 0x230c12a80a9107e)) (q (w 0x207c03a80e6806b 0x230c01a82e70626 0x22da01ac0a9107e 0x22fc5a3885f0fbe) (w 0x2a441f85cf1cf2 0x22f401a8c171172 0xfea393c2550002 0x5840ec81db1d76))) (q (q (w 0x2a7c1468369026a 0x305c45c807b0e4e 0x2a441f8035156e 0x445e82550e3a) (w 0x2a628c8c8a806b 0x1172357c71f0d5d 0xb92393cc7518e2 0x19c3be42e589da)) (q (w 0x15dc14744ed80e2 0x237c690845a8f43 0x14346c4814088b7 0x14dc6f883588f4b) (w 0x1da46774a5d8de2 0x2f167418c74968f 0x138426e897912e5 0x1e663cc8c6892e7)))) (q (q (q (w 0x217a60bc6a30c55 0x217a610c5a318b2 0x33646714c25822a 0x1c746704c2b8e3a) (w 0x7641dc4c698eca 0x322e3b28c2a8773 0x1ca46348d591cf1 0x22cc1478ce18eca)) (q (w 0x3616045848c9a5b 0x3252735c5cf1cd5 0x168c6124c95812e 0x309645d86fb1166) (w 0x57408087d90e85 0x1dc441f8eab026a 0x309445f857515ee 0xa3c38486fb1176))) (q (q (w 0x2b1c0a04c259166 0x1dc45d181f90736 0x2e2a740c28f0aea 0x1dc475588bb1326) (w 0xa3c57b883f0aea 0x2e6c0a04e819d02 0x3a0674088b29d57 0x30966128eab051d)) (q (w 0x315a755cc75051d 0x1afc228871d1cf2 0x1cac253828f1d56 0xeb46c04c25984a) (w 0x1c7453c85c5075b 0x1144461898d0d46 0x22cc69688c1086a 0x16e447f4d81851e))))) (q (q (q (q (w 0x28ec40f4eab851e 0x195c050809f107e 0x1d1425f848b091a 0x3aac2d187d9184e) (w 0x34b46c0849d0d7e 0x3a0445f8c251176 0xb9c6d3881e9b03 0x1a8c36286c70a0e)) (q (w 0x19c434c85c5191e 0x168c69d885f0e8a 0x22ec4598d810e3e 0x309474088bf051e) (w 0x39e234cc8b30eca 0x323c50985c5075a 0x3a4c35187650e3a 0x230c2fb81e10b26))) (q (q (w 0x11842a588c5116a 0x22fc4598d2d1182 0x15e441f88bb1d02 0x391a612c28f0d32) (w 0x30cc0ae81630266 0x7d45c280ef16f2 0x316440f87dd0ce2 0x177c42f850709ea)) (q (w 0x118446288b50b46 0x22cc69d87650d7e 0x23042c9859f184a 0x15e441f81e11a5a) (w 0x1a6445d8e81117e 0xf43374133851e 0xf0c0b0815d06b6 0x170c5d5849b026a)))) (q (q (q (w 0x167c2c981330b72 0x22ec45988c5116a 0x20fc0f08c250e3e 0x22fc14786990af2) (w 0x1c745e041339d02 0x22fc32f8aa48d33 0x197e09988c9051e 0x34b446082fd0d31)) (q (w 0x230c21a81331192 0x1f7c45942fd88a2 0x22fc45d85a310be 0x232414785cf1cf2) (w 0xbf614782fd0266 0x27ae44c865313d5 0xc4629386530621 0xa3c45f85cf0cbd))) (q (q (w 0x2f064c9815c8cbf 0x15cc2bc812b107e 0x2cbc37d89cf1786 0x197c17e885f03ba) (w 0x1a645e482e30e3a 0x23243b08729051e 0x353c69f42fd8266 0x27b40a08dc30e8a)) (q (w 0x1a6417182fd0746 0x23243b0828f1792 0xd44f542fd8266 0x22cc09988c90ec2) (w 0x39e428c868d1176 0x4cc464828f05fa 0x197e1898da685fb 0xbf414786b30d31)))))))) (q (q (q (q (q (q (q (w 0xa3c2ea81331192 0x175434c413385fa 0x190435742fd8d66 0x15cc0b685688d5f) (w 0x11c401f844882db 0x16840ba444988d2 0x17ec3228dc082eb 0x7c41b2817493d7)) (q (w 0x30962de8da482eb 0x343a696c71d153d 0xa8c3074d0f88b2 0x29361008a4c9a7f) (w 0x315a68fc1eb1a3d 0x36060a08d4f8e5e 0x284a5fdc76917f5 0x1ca43ac8b2f05c6))) (q (q (w 0x369e2788bb6965f 0x1f726e1c2e1017d 0x15743af4e4789da 0x474752455d8ab2) (w 0x10ba73cc1f3001a 0x51a017c02f098a 0x365a740c8c10ce6 0x1e1e20a86730f0e)) (q (w 0x284228864b189d 0xdec1558e029d27 0x2c1429f81508557 0x380e38e85cf0ad2) (w 0x2a0c081801d1389 0x3aae2fd865c9507 0x21aa535ca6b0991 0x22f4756c84b01fe)))) (q (q (q (w 0x22e4714881e9d63 0x12dc5d840ff81fe 0x49c4094bb18a92 0x28b629e8a2c9027) (w 0x8cc007842d1bad 0x1cc45544dd78e32 0x1c6411886969c53 0x46c09188128d2f)) (q (w 0x2124000884a8237 0x228c00088a49d77 0x24e4547886a9d7f 0x219a760c91d117a) (w 0x2a3e485891b151e 0x2a023f4c36f0fd1 0x1cfa540c03f007a 0x2cac3aa85cb11fa))) (q (q (w 0xecc60a87290e36 0x439a8155089a 0x4ec3be43b38eda 0xca4093413b96d6) (w 0xd1438c82330692 0x238414a889a91fb 0x2e844c6429591ae 0x14a472d4b15962a)) (q (w 0x2e860fb8bce96d7 0x364c2ef85951aa1 0xd5c2c28358982b 0x3a4429b8d968b0b) (w 0x1c43cf87a30eee 0x1d8c5974d5180ce 0x1d7a748c7151cb7 0x1ba639086e91a2e))))) (q (q (q (q (w 0x29a206fc5cb01bd 0x1c545124a6983de 0x345e1d28e22944b 0xe6a3e9c1ff0fa5) (w 0x14f4198439b8aea 0x2a632680a88663 0x25ca711c53f1d41 0x1dbc5aa49738baa)) (q (w 0x13ae28a84ea96ab 0x3a9272bc6611cad 0x145c3d24ea1801a 0x38a63838e288f4b) (w 0x39fa3f4c6610fd1 0x43c1394e7f8e52 0xa5e2bc829684e7 0xeea071c07701c5))) (q (q (w 0x100c52e42938526 0x100e12a8e308777 0x34406482d7017d 0x29762918e9e817f) (w 0x38c642c81071195 0x389e3b3872f1c4d 0x18e2752cab71d3d 0x1c6c3838a3905a6)) (q (w 0x34663b58d1885a7 0x1c6c3ad8a7b0c71 0x3b1600788129d87 0x2cba586c28d1619) (w 0x3b1e2e787631786 0x24bc764c0011241 0x58409c866e9d97 0x19bc5c34ecd82c6)))) (q (q (q (w 0x3b340388067076e 0x2e1e1da81bc80e3 0x261a5e6cbcd04bd 0x10ac30f49878722) (w 0x53c44f4ecf8c86 0xdbc1ab4ed1829a 0x190c4d5437186e2 0x2a4a4d5c71f0bf6)) (q (w 0x173c68e4a938ee2 0x4140af4ed38e3a 0x44914ed580de 0x395e72b86c49daf) (w 0x332276bced71261 0x78c6524cc980ee 0x449c4ca58a0e 0x3b6e2bb8ed99256))) (q (q (w 0xc741ab8b090669 0x25ce4b985f09613 0x365a23ec47d1785 0x1d742384edd820e) (w 0x3b8635c8a389dbf 0x25d2753c0971d4d 0x79c6654ee3847e 0x3b960ff88e29997)) (q (w 0x3b6e76d8121030e 0x28a2626c5791899 0x4644084ee7847e 0xbc403f4ee98242) (w 0x19a203fc26104be 0x47c3bc46698b46 0x2a0601d8a809dd7 0x381650f8e051389)))))) (q (q (q (q (q (w 0x3bb604780831021 0x20425eec76917b9 0x2fac777c14f029a 0x449c811f12ca) (w 0x267c4a24ef19256 0x3bbc08c88110b46 0x48449580011272 0xd8c7788ef390f2)) (q (w 0xd141148eee9de3 0x449c8ef117d6 0x238a778c3631256 0x251477ac5a317b2) (w 0xd8c5f58eef1db6 0x28449580011272 0x47c7794beb9de2 0x1bdc6214beb97d6))) (q (q (w 0x2fdc0ee8c909887 0x173c4a288e317b2 0x246c3ab875f0b72 0x449c871d17d6) (w 0xf4c4714edb9256 0x238c1e8834e87a7 0x35aa1e8cedb07a6 0xf9469443d38df6)) (q (w 0x26b40c388e3156a 0xd8c1a28c4307a2 0x6a42c5819687a3 0x1e14285898306fa) (w 0x449c83d1029a 0xd8c1e983451256 0xdf677a892a8353 0x26b46cd888b1dbd)))) (q (q (q (w 0x2fac48d805d0136 0xdf44a243d19256 0x24e41a281a90aee 0x6a649583630002) (w 0xdf647181f10ef1 0xf440be458b9256 0x24e477783630b16 0x6a4114892b0002)) (q (w 0x25142bb8b1287a3 0x3bbc408853f07a2 0x449c81a90452 0xdf40be41a99256) (w 0x2240c18577128a 0x24e41b181a9029e 0x25120d4c92b0002 0x25121bec58b1dca))) (q (q (w 0xf460c285771dd6 0xd8c0908eef06fa 0x24e40d48119135a 0x210a0d4c92b0002) (w 0x25121b1c14f0af2 0x5f22c5c8790b46 0x24ac000893907a2 0xc1cc819687a3)) (q (w 0xca429f878511fa 0x20dc0418eed1dd2 0x1d7465e8719160e 0x1745248b45086a) (w 0x449c81a91162 0x258428084611256 0x65e471881b07a2 0x65e0cb836111c5))))) (q (q (q (q (w 0x238c1b08b0f0cd1 0x24e40a78ee91dde 0x4ac1ab831b0002 0x65e49581a9032e) (w 0xa9433b806904bd 0x258428082ef1d7a 0x167c4e883611036 0xf142de85c311c6)) (q (w 0x22c4483895d078e 0x25140cb892b0352 0xfc41938a1c80d3 0x19a443c8bd90006) (w 0x27a45fb8c9103ba 0x3534471883706c2 0x6a40cb83c300d2 0x2042034c92b128a))) (q (q (w 0xd846de83630a16 0x24ac00089390af2 0x1a6034891b11c6 0x65e2bb814d19a1) (w 0x173c2bb855511c5 0x24ac000893900d2 0x173c2bb855480d3 0x1a61be80688353)) (q (w 0x8e411f81d112ad 0xdf62278492854b 0xf466cb84bb142d 0x113e03d81db02c5) (w 0x11ba2dec66f18c1 0x200c3da84ed09ca 0x2aba272c6a91002 0x1de60a0866988ba)))) (q (q (q (w 0x22fc45989f51339 0x28f43ec8ade8f0b 0x17fc0a380ef0202 0x4cc45c84150d7e) (w 0xa3c57b883f0ee2 0xf420a3c8b31196 0x304454c8993047a 0x51c33886c30f1a)) (q (w 0x2bdc41f8ba509e6 0x4cc45c828f118a 0x30820a3c8b31196 0x51c45f88b30ce2) (w 0x11cc40346c39196 0x23140a388bf0d86 0x22e4147854b116a 0x51e45d88cb0266))) (q (q (w 0x207a361c7b10fc5 0x7cc0fb883f0b1a 0x15d42b585eb0256 0x168445f85cf0f4a) (w 0x16bc42f828f08a2 0x31423dac1471186 0x13cc2de85f50072 0x39dc7408a410c0e)) (q (w 0x1ed445c865d1486 0x19cc35f8255116a 0x51c75c871f0002 0x16f6461828f0bfe) (w 0x22ea3dac3691435 0x34322dec83f0b7a 0x22f445d88b30b42 0x13bc0a385bd1826))))))) (q (q (q (q (q (w 0x1f8e0a386730d96 0x207c0fd87a11a25 0xa3c2de87e305e2 0x16f60a386591166) (w 0x25b42aa85cb1d45 0x16f445d455583f6 0x15563d085548b7b 0x51c2aa8eaf117d)) (q (w 0x19cc5238c788aab 0x344c0268c808cb3 0x1e14245849513ea 0x13bc28287a11172) (w 0xbc464986cb117e 0x2f7c2078555103e 0x1afc12a85ff0cae 0x16f431281470ce6))) (q (q (w 0x168436145559166 0x51c67488ba8fc7 0x2d0c3ad48078b7a 0x222e3b585cf1087) (w 0x23142d285950fc5 0x35dc4c247e3916a 0x1dac44588bd1686 0x1a9440387e3117e)) (q (w 0x2f5432c82190d46 0x20fc2de867317be 0x51e45981470aaa 0x8642fa875104c1) (w 0x1bec23e45558832 0x1454198877888fb 0x30722decea30a3e 0x10d42aa465980e6)))) (q (q (q (w 0x1ec22aac65900e6 0x19662cc86c509e6 0x1dd231ac6350ae5 0x1da401a47518e52) (w 0x1f742768ecc806b 0x167c6d38b790936 0xb1431844ed8b26 0x339420047758582)) (q (w 0x7843a481371932 0x78427644018b82 0x12b63b784ac89db 0x22ea3bcc2e71bb9) (w 0x18ba01ac899006a 0x14c43768359188e 0xd4459462f8de2 0x22cc67088b6806b))) (q (q (w 0x23240a3828f1182 0x226445f88bb006a 0x51e3b48c3c806b 0x231409984ed1171) (w 0x22fc45d883f116a 0x1f8e45f88bb116e 0x22fa403c2391355 0x1f8c45d803502ea)) (q (w 0x365c21a8e62806b 0xd4459417594b6 0x19245ee403590be 0x168c01a47e3861e) (w 0x17b201ac8bb117e 0x445e85cf0aee 0x222e01a87671176 0x2fd23d0c7a10069))))) (q (q (q (w 0x223414748b790ea 0x12c12948bf806a 0x193c113827b0506 0x77c0c948c3860e) (w 0x3aa440f853d00ee 0xd42e784ef0a52 0x7645c541938e3a 0x34641dc85ee918b)) (q (w 0x173c55288b90326 0x1dcc45d8001117a 0x2eb20c9c0351166 0x27d444543b98272) (w 0xd42ec8193107e 0x3fc10088b28327 0x7645bd815d10be 0x57a07fc8b9006a))) (w 0x222e03d8ded0a8e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,8449478080004806123673),(2,5111761501465224958596606862622853),(3,2150150837085292667578302660231172),(4,77380329325404252087566502),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(23,13423386765),(26,15033860148),(40,13825794191),(41,1035941177416278159),(49,508946894765039623),(52,138550613057660),(53,14647097636781151133702),(56,15089819498399343575065),(63,2292090560971187618407957768749060),(64,32039744336098753486462996),(73,7969916788280344584325),(84,9445818459157327061168),(87,67),(91,144128933447737351),(94,62871780364736985262334088),(95,62871743399174749788635270),(98,141300197097568),(106,2150158272886700134584117446836249),(107,97317852356646),(110,7969822190145161552008),(111,139103322202328),(112,102266997989525),(113,40133852315665),(115,56628070391816),(116,1108005919353659542),(124,1013416031379857565),(126,14942159953224739758086),(127,7379508365930923237398),(133,32038784983802034472189980),(136,9335079421528614609044),(138,139104597057693),(141,1080963426908545158),(146,85772108734599),(147,80273342496881),(148,1153056759436959934),(150,262470492037476332790977060868),(152,9445872500154973249620),(153,139101711269940),(157,982950687764323439362969903122),(160,981897982156111924),(161,83571205636120),(163,1085473624411054233),(169,8264848494286016135264),(180,563012082606710829),(182,74357129229057803179794585),(183,37782916814587380084842549),(186,4990022472861050915551807011364884),(197,981897982156013608),(198,8412530502476195242009),(199,70126110225837986101665990),(201,16174710836),(203,123709487784083),(204,139103590424749),(205,122608030015634),(207,9445859000900963131591),(208,3557040157),(212,123709488111769),(214,105562780213273),(215,62870636581021727692275848),(219,8301958157414907936913),(221,539798683504857145109493489804),(229,1135026966690889852),(231,68726054076475),(232,132506655170726),(234,52231030382612),(246,869283249036984348),(257,1153060609002578093),(259,222108194734179),(260,218259904036963),(261,224307217989731),(262,9445818460806728720560),(271,10773132750418941878276),(272,10773348923201055662084),(273,10773389486384832880644),(282,851279296895164548),(288,1035947774888738918),(291,3763527633344072458260),(307,725165861938012254),(310,56629010014249),(313,382851053202612229),(323,41875631369449486008200264007363903684),(324,981902380337037398),(325,37480611392548597035008028),(327,14362771508),(328,72845750530553640209686664),(329,633899657907494089303277338780),(330,8523395666731722342440),(331,532374972499509613531246018708),(332,12483674284),(336,463926289976598566),(338,9298244506562213519399),(341,12819341489),(349,900799095948648457),(356,4058562946884010631206),(358,77380144655277889508679840),(360,60480052314153),(361,9261337509272361509036),(366,9445872513900143747260),(370,16040190086),(374,106115691421877),(379,33853833920188962826453008),(382,139104395911375),(392,9445818464104860688529),(395,56629009915929),(399,32989308690452),(405,76473634987712128386293907),(406,29139004497942),(408,9076811514592278274183),(413,139103322169534),(415,80273342496855),(418,846777897163456660),(423,1153027619627016352),(430,463910897015136273),(433,7933005276386017091719),(440,4094124054),(441,9445602263833815384224),(444,83818490240791988222528740582297692281824029912121348),(446,70125667467950870095790215),(448,77378373745322216774844438),(449,1153056759436763291),(457,563017030878732317),(458,5608368697541545656344),(459,72543851193610551338541168),(461,1153045214095073481),(462,1139516820946231456),(465,139100905914525),(470,1153060606586658989),(473,9335137995815922622489),(475,1842008532686258180),(476,40133852299271),(477,262468981064588178354757353476),(478,9261130317297867784340),(479,1135011022027219100),(480,262474118076930293647676858374),(487,1677885457),(488,2211045120614873819911350741155844),(489,950360688592978068),(492,56631627522125),(493,382835107062530056),(502,47830702170132),(510,80273342496835),(512,32040334685965505014628377),(513,73753330465034202215948305),(514,123705863905308),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(521,508962288800735305),(524,454917443333464069),(526,869278299288141848),(528,74357129229057803381055638),(529,1139516819939524761),(530,11953940565911115702276),(535,112163609419908),(536,125357748953220),(537,125358017388676),(539,1002763471676183598563062243394),(545,56630687506439),(546,12027664488512367419398),(547,12027736546106405347334),(548,98531217821736868141146180),(550,1139537711398584407),(551,328785314732777492),(557,8892371100950370828488),(558,1035941177416278150),(559,1080995317645164718),(569,486445391383535689),(570,463918595744276548),(572,8707894637619850805385),(574,609140554521360683072675758280),(575,4990067044145435728508737131765831),(578,29140413980717),(588,139103254085684),(589,15053020595190753755202),(591,112709740839044),(593,53882177339442),(594,113809252466820),(596,2515298597341762028529913308921884),(597,120406322233476),(598,76473450290568017609179296),(599,8264843990133075779605),(601,11953940565911451246596),(615,9445818463005818880175),(616,62129655373872),(623,1153045214162182304),(625,7637744768020833730696),(626,152464945569180218110223820248575415361554),(629,1013429776952729684),(630,3911146639524423548953),(639,138551350796373),(641,436889300593090577),(644,3689691127350883926025),(645,65289927187903518518485139),(647,1085487370991116421),(662,144296838723706290206013813650359027146756),(663,9445746393866841956512),(672,1040457421158785193),(679,8412584591856715931801),(682,74357719596865824150069253),(686,9224444012877531635902),(687,68723436593188),(693,999917878962077846),(696,77379554458557169306640404),(702,743162665576996932),(706,10847144909993683369990),(708,8322375732),(709,1135030261869674581),(710,22541666271249),(711,9076798003793396162710),(718,2535563667321644799294094920695812),(729,262472305868963647901279993884),(730,8449514115399096279176),(731,123160269340877),(734,40878426381733310581711202631927603252),(738,12953575596),(739,55617081744409742328144007),(749,262470492295739760873408970758),(754,119861130412236),(764,139104396042430),(766,15436906723),(768,1013416031178530976),(769,3726688205987186515988),(770,9445602263833815359648),(774,16980517093),(776,12818202649),(782,1062977070777794724),(785,47830903496724),(789,98531513046213137300832328),(791,9076798001586788524070),(793,8855513643798457016494),(794,5071211537235903418585006428446870),(798,1071984270166769830),(812,64636246876049689102260104358158475330),(813,8302012232496072245382),(815,77380144655278989489971345),(818,7181492262),(819,12080472146),(820,4990042282926540199340384112410758),(821,58336611337101117405700117),(822,131948576776265),(823,15089819494548301324294),(828,68727060938829),(830,1040449724912705683),(832,13429734148748914294828),(833,13429788193594314162220),(834,13429788191944442740780),(843,8449626711987857039533),(844,1139543212849610967),(845,1135039063399366828),(846,1080994217999302828),(847,1135039063399170220),(848,633901471333153050184327233708),(851,62129319985199),(852,1648379043718479918),(853,33551602663459632861003820),(855,1085494519158989007),(856,1139534413736255641),(862,1139516820744904852),(864,16913006689),(865,2150158272584468679683760567369732),(872,9335160519309470924981),(875,1108018015122235569),(884,9076797987844235518022),(894,140754468831411),(895,1130522268155822230),(897,71939609662750368669941926),(915,609136020754375712235035672776),(921,74357940935341591244529842),(928,9445872513900546457788),(930,140754468831420),(932,53332152991769),(936,1157563109051465920),(941,140753462083774),(942,9298185943824139460677),(954,56629546852399),(955,1751936540138848260),(956,797177268970749977),(957,1769950938648330244),(958,1787965337157812228),(959,9445602263833211363488),(960,1751958533056086060),(961,1823994134176776196),(962,8191327245212867887156),(963,4612194980716322824212),(964,1139543209829376169),(966,1139540463197888669),(967,109408320004134),(969,9445818456959444705440),(971,88255274563517779733061636),(972,56631425908743),(973,119860593524928),(974,68010047270111171421732997),(976,119309092462644),(978,69823768085966836477624372),(979,3186983),(981,3252519),(983,17115798334821213194556893758048509956),(984,14352044320389790793794),(985,1783483730447679532),(986,633883637721697618623464669329),(987,1819512527466643500),(988,1842030525603495980),(991,14314948152665208881180),(992,10133946421),(993,477438192128532521),(994,9445602263833278414911),(995,22542538678277),(997,3252549),(998,8301904131263621701780),(999,9445872498503692230835),(1000,103915996954781),(1001,1013428127618572441),(1002,3252551),(1004,139100904914972),(1005,14942340130748496445506),(1006,14610298737421724516418),(1007,1139543210634780829),(1008,8892371098750474723463),(1009,1085494517749522601),(1010,76472860125360946706358420),(1011,9445602264933595349041),(1012,4021673968383801278492),(1013,7121289988698641997972),(1014,53329065615377),(1015,9445818456958035034265),(1016,106115557138606),(1017,9076843046385531273315),(1018,80273342496875),(1019,1139535514053419196),(1022,1112492474403037332),(1026,1026900988382969956),(1027,1040457422434017319),(1028,26391030702085),(1029,900800198816596040),(1030,80273342496852),(1031,105562915258500),(1032,1134987379439861884),(1033,131951194325124),(1034,963850593599782998),(1037,1085473625417883808),(1041,1062977070777794597),(1042,7895967656007152246870),(1049,74357830281905344559308966),(1053,9445872458365409861673),(1057,9445804944503307837465),(1058,684627416702812184),(1066,6510272597),(1069,132506252411087),(1073,9335137996365948010692),(1074,106115557081245),(1082,9076820523440800456902),(1085,1013428127551529120),(1086,9445872508951535780027),(1087,8892362091551219982469),(1088,131957302001805),(1089,8264952076524132671509),(1090,1139548159779283125),(1091,869294244422172825),(1092,8523364151435908554902),(1093,3136306820635739496470),(1094,139104194666711),(1095,633901773527511779517150765204),(1096,68009493773195773224362132),(1097,554661821809682296806736838804),(1098,8892371097102147199126),(1099,8449622213886123122823),(1102,51683154124822),(1103,1008886589873487968),(1109,9334881263145278742681),(1110,1153060608197116061),(1115,4990062092083231698630300707397830),(1119,139104194297908),(1121,72846267165480795585749161),(1122,10804731924),(1123,62129655373895),(1127,563012082606768179),(1135,132506655170758),(1138,140754468921532),(1139,671095724884533289),(1141,486444289657053225),(1143,454900949786730537),(1145,1085494517548261569),(1146,1049465172316979241),(1147,2150098844208105591415719610859524),(1149,40546078795680418987359757708767182996),(1150,69217939977471082215030897),(1151,77380587588827933520355534),(1152,69823878770930478168055943),(1154,123709756686490),(1156,77380587633871627583520972),(1163,56631627382820),(1171,88255274414892394825711620),(1178,58337681405931764137042065),(1184,9445818456958035009689),(1189,105015844151461),(1193,14610330271413866733609),(1197,9076798001593164652694),(1199,14610384314611207356482),(1201,454917444138770437),(1202,6936804533563372576901),(1203,139101174472878),(1204,6383316631413488566420),(1205,139100905971886),(1206,1013428677374386336),(1207,46733271146521),(1208,8855247886883912065045),(1209,77379554490087315441574048),(1210,56629546762262),(1211,382835107532316694),(1212,140753462083795),(1213,8043501078399339872396),(1214,51682885484566),(1215,4161183766),(1216,5838979125),(1217,999917878962176150),(1218,463922444504473625),(1219,562979093835128857),(1220,1067421288924741716),(1221,101715093651496),(1222,60480052568134),(1223,139104597057724),(1224,14647012049694654365700),(1225,810733705034899477),(1226,140754468896956),(1227,7181475908),(1228,105563586043989),(1229,16980123829),(1231,1013428127148458119),(1232,977365238222061640),(1233,977365238222078024),(1234,454910296507842580),(1235,140752388079727),(1236,76473561187226685007274180),(1237,1040457422434017446),(1239,101716972601368),(1240,6789217066326187810969),(1241,1153060609204256956),(1242,140753461043263),(1243,1139543209829458101),(1244,7969862734086948462728),(1245,139104597319868),(1246,486444289657126934),(1247,106115355779241),(1248,106115691282516),(1249,2150158272886700134584116373004294),(1250,3557064724),(1251,76473782561643820831342640),(1252,1153060609002873020),(1253,1153060608666992819),(1254,1153058959534121150),(1255,139104663273524),(1256,262470492037476332793191841836),(1257,9002857885867424587923),(1258,88860217165247047841144838),(1259,968384434159108228),(1260,1139543212245655740),(1261,463910896545333273),(1262,4026966036),(1263,1153043564827664539),(1264,1153060609606459549),(1265,77380587606821988782768288),(1266,689132662241525788),(1267,8560262140434176327816),(1268,77378373754333815486283921),(1269,1040457422433755271),(1270,1153060609002676412),(1271,6308945958),(1272,3355754521),(1273,8412399913481976782872),(1274,810736453881167924),(1275,88520954478676),(1276,963858841211764822),(1277,72846340947958439605567645),(1278,9445872479805886849092),(1279,1139532766213980314),(1280,46733808001044),(1281,1126021967331434643),(1282,8560158544446727987336),(1283,73753035317191153793925269),(1284,139104597409980),(1285,64987179116064012466552977),(1286,7121289990348647751840),(1287,7969822186295728988181),(1288,65288783381671362859958405),(1289,1153060609338491102),(1290,900803498021822473),(1291,32039670540121858879045636),(1292,2951807851952473432101),(1293,9445602263833815285905),(1294,106115355779217),(1295,4026966052),(1296,9002880402215824334996),(1297,4612194984565687156772),(1298,9335097462319832735945),(1299,4161183782),(1300,454892702644117542),(1301,54431530385428),(1302,76473634987712128990503090),(1303,454917442998018089),(1304,1026930679088848965),(1305,9445602264932790042685),(1306,12684009508),(1307,9445818464106941382829),(1308,16845750444),(1309,508960090515251217),(1311,184665178586136593),(1312,328801260268757017),(1313,8412616116498780954676),(1314,83573018345605),(1315,4058770141607484596265),(1316,508960089106333704),(1317,46732801245209),(1318,68009752068145200797679752),(1319,539807146539145395109910225044),(1320,60480052248614),(1321,563009333827764284),(1322,1108018015457779889),(1323,77380587633869974691815598),(1324,73751264213558706180432020),(1325,454910296977907782),(1326,8892375605650247983280),(1327,73753035317191154129543332),(1328,382843355278901268),(1329,7379400274594278998037),(1330,9002839869819446468756),(1331,382835108740366361),(1332,846763051877277829),(1333,4949492320208892321053154259402920),(1334,7121298997547969544253),(1335,47834259308569),(1336,539803519761609985081052635269),(1337,7895855029175781105673),(1338,22542136057863),(1339,81915763957782),(1340,1153060609338491070),(1341,12819161110),(1342,963856088674517077),(1343,3557081110),(1344,5838544903),(1345,29139205824517),(1346,62870636653085369849487502),(1347,39881383643390443131807643919503704200),(1348,62870046267194771252543621),(1349,4612194980717127925777),(1350,46733271146525),(1351,9298059818841827352626),(1352,563017031214342189),(1353,76472859994757658098008221),(1354,6912925703),(1355,9445818464106941358256),(1356,328789163828887577),(1357,60480052420678),(1358,495452589698629654),(1359,1108018014384038060),(1360,9445818463007362384041),(1361,68009198656824039009681556),(1362,9445818456959444771017),(1363,633901771609009859601386586180),(1364,8523413684433733386406),(1365,42540367076657262849410783290076692624),(1366,8523409190731657134287),(1367,9076811514592278274246),(1368,132504104681649),(1369,77380586962747860722294825),(1371,132506654875825),(1372,8412616123095850827796),(1373,564557484216872355952596328596),(1374,77379554359465331444269213),(1375,846777897162416149),(1376,58337681387915716360143005),(1377,6493974569610265034833),(1378,131407545245776),(1379,9445746394416463552672),(1380,633901773896676297839133237289),(1381,74357498236005667501834391),(1382,77380144799408473029337248),(1383,65289410679057909577621637),(1384,563017031214735420),(1385,9076870067985173766183),(1386,46732801286149),(1387,2292164849161604518157858751168516),(1388,463924642991120452),(1389,252559716987521837668862337028),(1390,508946894630821896),(1392,9445602261634188107936),(1393,9445872511699845120186),(1394,17249050720),(1395,846777897163235461),(1396,55528894308372),(1397,95668787273879),(1398,105014636109975),(1399,65289669010057028514816133),(1400,1139542110183596189),(1401,8781695141207319584934),(1402,9076843046387410083975),(1403,1139534415212847257),(1404,9445804949457486725286),(1405,1022420481855627428),(1406,9445859000898815402159),(1407,77380587521266241387331744),(1408,77380144857962415681773744),(1409,1071984270167023782),(1410,1013428677844189334),(1412,77378373727299014991462420),(1413,508966136420106257),(1414,1135012671898640540),(1416,60480052568102),(1417,1013428677844287638),(1418,13503521121745284743238),(1419,463926292795433001),(1420,8855121781692070961176),(1421,981902929958609095),(1422,1080943081043664937),(1423,17614177713508382658974751463701684228),(1424,633883637721715640168799756436),(1425,8892344075503913148573),(1426,114912320364612),(1427,1080969473349263401),(1428,9445840983753674440876),(1429,139103724904655),(1430,1153056759436238870),(1431,1153060609338540254),(1432,97315973308454),(1433,1787965337627713540),(1434,14942340133497879494722),(1435,15053020599039514230850),(1436,454896551270432809),(1437,9445602261634255134873),(1438,1013429776953188487),(1439,6493974569610130817105),(1440,7047444454062500708488),(1441,105010273001497),(1442,508960089106317320),(1443,1126032413497737409),(1444,1126030763626258622),(1445,90716488089668),(1446,3800484189480675614761),(1447,382843355748802580),(1448,1153060609338359998),(1449,131399223705648),(1450,9335137994714801250492),(1451,1013429776952729733),(1452,139104597450940),(1453,117656133574742),(1454,7121289990348714803263),(1455,1085493418036633764),(1456,328785314934104086),(1457,7584178224),(1458,70126147047260292071727273),(1459,1044962122311327951),(1460,46732801212441),(1461,9445818456959444295825),(1462,60480052568105),(1463,1139511872942481555),(1464,30830486416546749686530052),(1465,72544293960492768682025108),(1466,3726625148993387438100),(1467,138552827191382),(1468,46731391868947),(1470,4160954387),(1471,114906549289008),(1472,4161159193),(1473,1153060607727689918),(1474,633901773527669405504108732564),(1475,9334867740801054703756),(1476,563012082607079492),(1477,2147688468),(1478,47833453936665),(1479,1153056210285240527),(1480,16912310332),(1481,140754468757692),(1482,2147688456),(1483,22542136057873),(1484,56631426072617),(1485,972895731106570441),(1486,56631627259945),(1487,722989929860829607499663720452),(1488,1085491220153868433),(1489,9445872500154771898583),(1491,47832111587335),(1492,454892702778163205),(1493,1139545960554700990),(1495,1044962114592628775),(1496,247613700556333164107648778244),(1497,2150158273188931589491075288940550),(1498,307042983687519092713074475052),(1499,53331683303456),(1500,486444287844851717),(1501,8523395679932775022793),(1502,37480832969660160073408558),(1503,25390246441303524251942918),(1504,54407417951403184994066454),(1505,1103503968993730758),(1506,69521315274641193368617094),(1507,7181475876),(1508,1139543211775811774),(1509,56629546958889),(1510,225205822643552292),(1511,1085491220153893009),(1512,1135039613288546406),(1513,382828510462550021),(1514,59380540940324),(1515,463924644199129120),(1516,869298644079050780),(1517,12818202662),(1518,8892375605649107067056),(1519,59380540940356),(1520,1153060608667033781),(1521,6778626084),(1522,64987179224159199817810068),(1523,8855504620655411175605),(1524,3136216737647807332357),(1526,126455716831366),(1527,17249050736),(1528,97314363261008),(1529,2535563669437339004807913134211116),(1530,8781695141208057897161),(1531,17247993968),(1532,55531914502212),(1533,1085494518689046718),(1534,1085494518957662409),(1535,3800484196624749502471),(1536,360328107062009881),(1537,309517049491862665987245850668),(1538,1108016365452378302),(1539,108312969494662),(1540,563005483322417188),(1541,328785314934104084),(1542,549493036313624597),(1543,1677885448),(1546,20771337609746077662833545067477958688),(1547,98536272306184154365149256),(1548,77380144830927622167199917),(1549,9999482905),(1551,56627600588808),(1553,56631627472937),(1554,2150175607069564678944537427623940),(1555,1153060606586691772),(1556,999917878961684551),(1557,9445872502353526644929),(1558,463918595274121235),(1559,58337459986447837458366600),(1560,9335156015163040694444),(1561,14647097636780345917465),(1562,6912614447),(1563,110620881945344067928195118),(1564,563012082606932016),(1565,46731391901721),(1566,1153027618821611673),(1567,77378373727307819205763225),(1568,47830433693704),(1569,1130504673687797908),(1570,279808000370424893023302664236),(1572,1080983771162443888),(1573,70125667467949770584162437),(1574,8523395679382079217814),(1575,70126110225834137407783044),(1577,8560262142083443769477),(1578,1013428127752855750),(1579,77380476935390587122335950),(1580,139104060186781),(1581,8523395679932774531204),(1582,7564011834922329342097),(1583,9445859000902238060719),(1585,2150190453584585906418744278794244),(1586,68727731560468),(1587,56629009989679),(1588,9335178527112857051329),(1589,17614360195764927892965315670062546948),(1590,56631426162767),(1591,68723033743385),(1592,9076798003793396162695),(1593,10470006881),(1594,120411020517574),(1595,1076486768202145926),(1596,563012083211083824),(1597,119859250946199),(1598,436900845800595473),(1599,77379554490087314904653984),(1601,65289410679069454651039877),(1602,1153060609606951141),(1603,508967237542346769),(1604,454910296508121096),(1605,1139536614236217537),(1606,53332153090070),(1607,1139545961628442814),(1608,508960090515644448),(1610,950370032562618505),(1611,508963389319012425),(1612,51682885181459),(1613,42540427879306027327241897563533844628),(1614,262472607915924082625100292102),(1615,68726724976693),(1616,1139544861244244125),(1617,508962289807368260),(1618,62128917241873),(1619,604187585659801015770146046120),(1620,55616491367525793297211525),(1621,7121199905710507622416),(1622,307042983687519092713074475045),(1623,563012082741321796),(1624,10810269458237556883522),(1625,720662261975318589),(1626,508946894630887441),(1627,77380144848956865694474416),(1628,20771479616315401206964439781539463174),(1629,77380144799411771564171424),(1630,120410953269398),(1631,37480611392548597034950684),(1632,436889300727111688),(1633,4161183769),(1634,1153060608667017403),(1635,97309530816520),(1636,4899151889),(1637,436878302859436054),(1638,1153054010657718447),(1639,486445391383273513),(1641,62128917299217),(1642,1130525566757953671),(1643,5838782483),(1644,139103590424767),(1645,1139534415481462938),(1646,62871706577752443885592712),(1647,1946361876),(1649,1153060609338237118),(1650,17593863946245),(1651,15717068780756244143063044),(1652,4612194981816908292169),(1653,1044962122311262409),(1654,436871705521209361),(1655,1153058959735447774),(1656,53881573187643),(1657,65894021054729772913016965),(1658,46731190542358),(1659,436871705521192977),(1660,1080995317645164711),(1661,574473094674898860917516206212),(1662,968373436022988947),(1663,9076870068535266394247),(1664,1153052361591742654),(1665,1153054010859184318),(1666,56825417187140972093513861),(1667,77380144857966262831538351),(1668,1139543212447031489),(1669,122602056712224),(1670,64987437519114675711377460),(1671,8523368657784918950023),(1672,8560320698774204096645),(1673,1013428677844148384),(1674,77380144857966262630260912),(1675,9002880402216092803241),(1676,1013431975909269661),(1677,51682885287961),(1678,9076798002144061571207),(1679,436889297707253777),(1680,132506655170695),(1681,8254898198),(1682,8302034751047589240992),(1683,67076786634805),(1685,9445818456958974894240),(1686,1085489570416959660),(1687,119860593524820),(1688,815235655193903188),(1689,1031430430090764457),(1690,47830433603591),(1691,20771337532983820851159295846537904132),(1692,1085495069048881318),(1693,139103724642493),(1694,1080987620593991792),(1695,486444289657118765),(1696,15089819494550180372486),(1697,981897982155882520),(1698,42540367076657264214541907287900389560),(1699,51682885484569),(1700,981897982156275784),(1701,1080925486777049109),(1702,53332622778385),(1703,77380329334410901586665678),(1704,88557542911920581306949641),(1705,131957436235919),(1706,77380587615855029379383470),(1707,1044962120431952038),(1708,1153060609606852813),(1709,1135024764311314518),(1710,85771571437601),(1711,454917444139032612),(1712,391851653038546966),(1713,9224371949235441213587),(1714,436900846270357521),(1715,1085494519158989001),(1716,70126220951342272520454278),(1718,1013428127752831126),(1719,9445818456959444689056),(1720,62127776063527),(1721,1153045213558153376),(1722,626462345010679638975304089672),(1724,562979093835259945),(1725,9261373532570748764310),(1726,74357719556396108056346774),(1727,77379554359468630516039833),(1728,5192905997578191714689784240046132),(1729,4612194980716322660393),(1730,65289669010057028514816135),(1731,999917878961578119),(1732,1040455223679312073),(1733,6107619353),(1734,1139541563112169662),(1735,9445872489157440684189),(1736,999917878962077875),(1737,53332622811168),(1738,252559716987521837668862312452),(1739,454910297112125460),(1740,8412679160296561352741),(1742,178283314408939000453610389508),(1743,2028404386586195586886435954900998),(1744,508967237542551600),(1745,1008926177124515936),(1746,262470492037476332790507159556),(1747,53331616145440),(1748,60480052051990),(1749,60480052076566),(1750,12818505781),(1751,702645108310474773),(1752,454892702778335252),(1753,1153060608801603774),(1754,85765463941141),(1755,657599221734547553),(1756,67103352950413652806238343),(1757,72241029379841192283472006),(1758,65289410719601851297374341),(1759,153825243944818340661019213899207897399302),(1760,8560329705974398263431),(1761,113262516625542),(1762,14362869845),(1763,1139544861982875836),(1764,6308945939),(1765,47832916992025),(1766,1013429776953188485),(1767,15053101672080754704428),(1768,563012082606833700),(1769,55531914371117),(1770,70125630574459423940616337),(1771,76473007717344430653874309),(1772,1319612968828518444),(1773,1112492474403037348),(1774,328789163828871193),(1775,238718270792957957),(1776,9445746394416597770400),(1777,563012082741321764),(1778,508950742452011053),(1779,382843355748802585),(1780,77379554490086212238508177),(1781,807162900397201507375384698886),(1783,8302034751047320445073),(1784,262463237744544753136515039236),(1785,6198808653876867432469),(1786,8486204919017993052181),(1787,8855198339041673674776),(1788,7584202829),(1789,139104597369025),(1790,56631157776425),(1791,62129789599789),(1792,72543961702884874863845396),(1793,8302007728899599040646),(1794,32038969428721474224758790),(1795,51682885386247),(1796,25388475337673277540712452),(1797,252559717614711136174987067396),(1798,25389656059902232839208966),(1799,1076480171736342663),(1800,55529364168745),(1801,851235858467405865),(1802,454892702778236933),(1803,1182079708640136682583808553542768724264763396),(1804,56628204609558),(1805,56628405936150),(1806,6308945990),(1807,463918593932075033),(1808,77380144655278989490167977),(1809,9076770979995400216723),(1810,1139545961829769405),(1811,132506655138011),(1812,1130530513351966886),(1813,1753280),(1814,47833453740057),(1815,1152978135294722073),(1816,9297969744653746610197),(1817,8264789916149677891593),(1818,6308945982),(1819,633901773527669405504108732437),(1820,463021614547717266309927780396),(1821,238713322386694149),(1822,508963389520404559),(1823,32988905840659),(1824,1152978135294746649),(1825,8855342471824217809008),(1826,486444291670188037),(1827,2150158270771006149771421596925961),(1828,454903699236659205),(1829,328801260268625925),(1830,15944596504584),(1831,47830702170120),(1832,309517048790773787450226712598),(1833,25388475337674377253666820),(1834,2150185501824244315472405742198790),(1835,2515298598550835377058386100469804),(1836,16912310369),(1837,1139545962031358174),(1838,53327991848980),(1839,58830650777673),(1840,2292179711394285029385142635282476),(1842,5192915901399372249449101197197466),(1843,8052379075887457743594241323638805),(1844,74357719601440902301991080),(1845,9335133491666540486862),(1846,77378373754333815016521885),(1847,77379554359468630516023453),(1848,67705159069679699609854000),(1849,15033172055),(1850,569512871483514114816647397512),(1852,1013422626637553797),(1853,972895730905170070),(1854,139104396026044),(1855,76473561025074554004021396),(1856,564561110846505015429707497492),(1857,1035942826683719814),(1858,436889298781020182),(1859,3726625148993387438105),(1860,609133602644441523648273203334),(1861,2292174754193703449684779915591684),(1862,4612194980716322824252),(1863,633901768398830475038046003220),(1864,1139545961024725214),(1865,571997214891525545141025841284),(1866,3136275284443231625238),(1867,77378373745327715944538272),(1868,436895896656093206),(1869,9076811514592278274198),(1870,72846340790325854235574436),(1871,8892375605650248040624),(1872,923325895078477957),(1873,8302016732799110881332),(1874,8892375605650248040641),(1875,65289410570969868984828037),(1877,8855486621102590460072),(1878,7895909108658213396501),(1880,7896017197252722999317),(1881,77378373754329416970010781),(1882,262463237486290336104581316612),(1883,109408789782569),(1885,14362542104),(1887,14362673192),(1888,9298122882436387487794),(1889,77380034150477475239149590),(1890,8855419053362740609158),(1891,9335160510514921660614),(1892,15301640279),(1893,15302574180),(1895,73752998423703006441930885),(1896,8265109703064537825376),(1897,1013428677844287623),(1898,382828509992763397),(1899,15436791910),(1900,16913186940),(1902,3726625153942532038681),(1904,138004750196908),(1905,56629546786838),(1907,463926290513526825),(1911,9298127371192272715900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080911 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c3ac85c51165 0x173c30c861d0dee 0x22f6147871d006a 0x3421a81511979) (w 0x12f421784690282 0x1b1433888bd081e 0x19147618b670d46 0x22640aa85fb13d6)) (q (w 0x23242e788bb1116 0xa3c3d288b90326 0x87a0a0c4ef006a 0x11c4365829f1aa2) (w 0x19cc7468dd1020a 0x5044608e811486 0x13bc45a88bb1116 0xd414787a51172))) (q (q (w 0x1e120a0c1931192 0xa3c2e785d90f42 0x50441f44bd806a 0x1dac4594141897a) (w 0x16f20a0c0350282 0xa3c38e80350a4a 0x145c2868d808a4b 0x38c45988b90ed6)) (q (w 0xd42e78525103e 0x64c0a0828f0e3a 0x20fa292c4bd107e 0x15d445c84bd01c6) (w 0x12f614780350a4a 0x207c75185151a9d 0x50429285e3097a 0x1c7401a85cf0326)))) (q (q (q (w 0x129c6a74141851e 0x20fc2ba80fe8327 0x1dac68685e90bde 0xd414785cf0bb2) (w 0x22ea07fc8b30282 0x2bdc41f81db1782 0x3fc4658035051e 0x26f20a0c8b310be)) (q (w 0x23044e78671082a 0x22b465083a30e8a 0x22e41e182e30282 0x4cc19d8763117e) (w 0xa3c01a80ff1196 0x4ce09a883e81ff 0xd41478d131165 0x5042bb81328283))) (q (q (w 0x50601a828f01fe 0xd42ec89f50265 0x14a01ac0ff0282 0x40442b405389d2) (w 0x29f449640ff90ee 0x50611d8bcc8267 0x1792147c3611035 0x2b1c25ec0df1bc2)) (q (w 0xd408383ce89d3 0x172c6f4899b1056 0x15ec4258d730512 0x20aa25ec91d097a) (w 0x9d4526815d03be 0xfd41fb888106d2 0x37ec69d87150e8a 0x9d642581351336))))) (q (q (q (q (w 0x77c1fb830d1055 0xcd40ae88a5070e 0x4d413a89311c36 0x212c01a831d020e) (w 0xeb46ba899b0b8a 0x247425e849d0a2e 0xd213ac92d08c2 0xf14296428f851e)) (q (w 0x14962e88792897b 0x24c2296c39113b9 0x35c05445bd862e 0x190473440d796be) (w 0x1e1638d86ad0bf6 0xb9c1898a7301cd 0x1e863f880348f27 0x16f645287850b79))) (q (q (w 0x1e96435810d1239 0x207e1c383af13ba 0x2504425483f93b2 0x247420a8a67121a) (w 0x1e943c6867111d6 0x20fc4978d991b62 0x3a923d2c31d114a 0xd241fc5230c8e)) (q (w 0x172c098485f9a66 0x222e1d480348263 0x3ac44ee4899903e 0x5543f88865006a) (w 0x174414447f1870e 0x116455442898b96 0x22d601186c29167 0x22e61d2830907ed)))) (q (q (q (w 0x22ee38d872f0eb1 0x22da45ec5a31255 0x22de38f84510aea 0x2b6a45fc76d0bd1) (w 0x19cc47548c1878e 0x232e0a78d0e9193 0xd23ddc7bb05e5 0xc9475a43bd877a)) (q (w 0x34f463f8c4891d7 0x17cc2e483969283 0x64a1cbc52f0bda 0xb6c129452f8ba6) (w 0x26b609a8e1a933b 0x39aa4dec0011251 0x39744a145718ae2 0x24dc09a8bef0ae2))) (q (q (w 0x25822b8cd4b137a 0x7e41cb49cf8b42 0x31bc43b49eb8aea 0x273c4a180c513d6) (w 0x15c62b889611252 0x15c44fac9bd126d 0x85c72845719232 0x290e2e98c48947b)) (q (w 0x352c526c1351cb9 0x21dc095832c94e7 0x11444f58575160a 0x29cc4a180c513ea) (w 0x32fa2b8c5711232 0xd641ab8371058e 0x29ce2d0892893d7 0x449b4ab592c2)))))) (q (q (q (q (q (w 0x11446c28812958f 0x29aa56dc5790cfa 0x1f0c4a687151b8e 0x293c4578adb12aa) (w 0x131426384c10162 0x7c41d781bd0372 0x2564077810d10ee 0x13162508579065e)) (q (w 0x356445786711c01 0x2fdc211872918b2 0x293e42b81f10e6a 0x25fc1ac82c718c5) (w 0x168c43b4a6b863a 0xcbc2628a4f15bf 0x131642b89bd126e 0x2c6c38e8bef0a5d))) (q (q (w 0x5fc0458812949f 0x31d46244b079d4e 0x204c4a684531856 0x15e4077811715d2) (w 0x108c45789bd126e 0x293c7114b0f83e2 0x293e38e85790cfa 0x15e47538b0f160d)) (q (w 0x26f449b8a4f03e2 0x2eac6718a42949f 0x293c095897f0786 0x168c43b8bf70e3a) (w 0x24dc39a8857098a 0x3a2262c929137a 0x131455a40e98e3a 0x3122262c5711232)))) (q (q (q (w 0x1c7406285170a5e 0x114422589430fa6 0x31d449b4a4393ea 0x215c2bd89290002) (w 0x1f4c28b8940949f 0x7fc0008937018a 0x215c5218a4f0af6 0x15c426289291286)) (q (w 0xd8c40944c59232 0x27d42b8cc830a16 0xd41b081ff0af6 0x24dc3b583969283) (w 0x21da1cbc919137a 0x3fc0ae49bd8b5e 0x7640fc81351252 0x13144a08857072e))) (q (q (w 0x15d44fa40ff9232 0x24da07fc91901fe 0x24a407f894310aa 0xe9c4de8960872f) (w 0xe744e743a98752 0x28fc457494186be 0x24a409a81e31282 0xd842bc85709283)) (q (w 0x24a438b89ce937b 0x26f44a0885693eb 0x21dc2d189289283 0x25064a08942947f) (w 0x24a41d4898f139d 0xd438c80ff1286 0x16a443b43a9898a 0x28142e283f1074e))))) (q (q (q (q (w 0x273e1a78bf706be 0x3c41e18ac110ed 0x17dc5ff8d9d16fa 0x33944e7864b12aa) (w 0xd7c186809f02ba 0x25340c688af02c2 0x25040f088350752 0x24644de8857026a)) (q (w 0x250c26280351206 0xea61cb854b01fe 0x3fc4a181f5147d 0x28e41c249418752) (w 0x28824e7c2990b8a 0x204c140824914ee 0x25944fa89d31c86 0x55409a8205074e))) (q (q (w 0x25961af81d91286 0x3a4c627878f12a9 0xa044a682290472 0x37dc2bc85b50506) (w 0x3fc48c896510ae 0xd41af83a9072e 0x2f921cbc941098a 0x28fa4b2c119029a)) (q (w 0x24a2502c94303e2 0xf1433f89d10b26 0xc6c1078b8117aa 0x25842d28bd7057e) (w 0x1af452c8349068a 0x27d41d3815d01de 0x281442b8205026a 0x7644a1890312b2)))) (q (q (q (w 0x25542fb803506be 0xe5c328864b129a 0x3fc26289191282 0x69c4e743978752) (w 0x281410289f51442 0x26fc181830d064e 0xd41cb83e505f2 0xea407f8943098a)) (q (w 0x7d45cb8834834f 0xe5e4578a3f03b2 0x250c4cd85a912c1 0x215c01a81f110ee) (w 0x250c1d481a7072e 0x16d207fc4c501fe 0x10045b841a78142 0x177c6c984cd007e))) (q (q (w 0x5842e085950e92 0x30621cbc1e119ca 0x163441443a98616 0xf9600081371146) (w 0x1316435800110d1 0xf94452858d1055 0x16d652b803487cb 0x24b235ec06910b1)) (q (w 0x168c48e47499ce6 0x12e625c8bbe9283 0x27d619a80f31b3d 0x17ec228842b050d) (w 0x10ae270852a850f 0x22ea216c42d001d 0x1304215452b8b96 0x234c74388d08857))))))) (q (q (q (q (q (q (w 0x63401a4a0591b2 0x28fe742891a9443 0x2102511c6731445 0x35344144a05940a) (w 0x293e09585849487 0x227252bc5ab13a1 0x10f42ab45bb8b76 0x383c249443d8296)) (q (w 0x5ba44ec4910c7a 0x5be33987870a8a 0xd6a52cc14f1025 0x23ae057835711d6) (w 0x11aa53bc6b71a01 0x296462d446b886a 0x2b0620285ec956b 0x2bc0a08ba71ca9))) (q (q (w 0x34da587c217063a 0x316a5afc0af071e 0x27a255acab5029a 0x2d7a176ca1b05da) (w 0x287a4f4c0fb021e 0x93c5544a1b841e 0x2dee6e68c5296e3 0x22725cbced511d5)) (q (w 0x229244ec04900aa 0xe7c5b8418d831a 0x3b125b8c7d10762 0x6344964ba58026) (w 0x2e9600a8ba4975b 0x2d2a5e0c72b0bc9 0x9346e0827f0bea 0x37441c38abe9697)))) (q (q (q (w 0x2afe20a8e8d0f0e 0x2f3635b85d51425 0xd5c47586ef0831 0x2f9621a8af88833) (w 0x264251fc135147d 0x2bc53a8bd30cde 0x2fae09a832c9323 0x2e925f7c2bb02c1)) (q (w 0x16a44354c1198ea 0x145e28b8ba49827 0x3a121e0c38b0781 0x8e469c4c1d826a) (w 0x311e28f85ee9843 0x1bdc5e1819f08f9 0x1d5427085e8833f 0x231c4c6447d98ae))) (q (q (w 0x1b2c25a8c449893 0x19cc46c44b58d8e 0x2e9459e837c98a3 0x314e38e819286fb) (w 0x30c63a28c310e85 0x62a630c3a70069 0x173c62b4c638ba6 0x31fe37d86f71736)) (q (w 0x320611883a5068d 0x1e8e3c187a30f2d 0x3682641c7311439 0x168c4514c9385ce) (w 0x20f46f98b8a997f 0x4ac21088a099a3 0x330c4bf8501107a 0x2eac35183c30d8a))))) (q (q (q (q (w 0x108638e87651426 0xb9c2838cab07ed 0x323c35186c70d8a 0x174c0c583ad0b8a) (w 0x3afc38e84210baa 0x19c437d899b006a 0x4541d787650e8a 0x1a346318a9e8843)) (q (w 0x108445782fd0d1e 0x1c741d787650e8a 0x168445144219d7e 0x108642e84211162) (w 0x337226dc43909b5 0x1082458c1f50626 0xb940634421997e 0x32ae00088a298c7))) (q (q (w 0xe5e64c8137072d 0x229c64cc5cf1d7d 0x34644534cbf8842 0x10844538c990842) (w 0xfe41d383689933 0x17ec45443a787ee 0x3bc1a08d970e26 0x6f43da831b0de2)) (q (w 0x219455e8b810156 0x1ae41e185c5143a 0x14bc3ac87550322 0x62c29e872f0b22) (w 0x38c40e851f0a2a 0x15dc450883d026a 0x32fc0fc876b0aea 0x229c00088a50e3a)))) (q (q (q (w 0x32fc45185ed0842 0x7e435f876b1932 0x30ea1a0c421114e 0x337c42e47b583b6) (w 0x20f442ecdf30682 0x22942e785ed0aee 0x1084453876b0002 0x2172454c8a30682)) (q (w 0x22a40ff883d0682 0xd064518421114e 0x2f3a42eccc91141 0x173c42e881d0402) (w 0x22bc4518001114a 0x207621088a70682 0x62c7138c711789 0x7fc3e98acd0a3a))) (q (q (w 0x1c7440e883d0aee 0x228c00088a50b9e 0x22bc21088a70ed6 0x1f4c75f418b8682) (w 0xd04457818b0a46 0x22923e9c421114e 0x207645180011a56 0x7e40ec87d319a1)) (q (w 0xd04457818b103a 0x228c21088a70ed6 0xd063238af28317 0x14b2210c9af0069) (w 0x180c53347d381de 0x180e08386ef0dda 0x2a14063804d1d05 0xe5a029c0530156)))))) (q (q (q (q (q (w 0x191c52e43978b82 0xcc459e85e8903b 0x62e0c5889a907b 0x217635a8d070ead) (w 0xd2450cc2d1c8d 0x174c393411f823e 0xca401a4727894e 0x36840ec87e68653)) (q (w 0x1f9e35185b91922 0x17e453c8b511252 0x229e38d8d3b0eca 0xa6c49081490831) (w 0x10661e185c519b2 0x24843768463145d 0xd42a985570d8a 0x22140a486710d26))) (q (q (w 0x1d242958ba50e8a 0x229c49486a30b72 0x17e453c8ce316a2 0x34ec394871b0832) (w 0x4492854b0eca 0x22164cd844c8833 0x229e2a587490d62 0x7ec41485c11a99)) (q (w 0x229c4cd844d0846 0x106600084191956 0x2122101c76f0405 0x10641d9890b0fde) (w 0xfda1d9c0010ede 0x25f465583c3061e 0x3aec2dc813d130a 0xebc29187ef1646)))) (q (q (q (w 0x248c3b7854b098a 0xd2453c0010766 0xc3c1668a931b5a 0x229c4858b171956) (w 0x1e344c483b31246 0x1afc39a84c5075e 0xb36000854b0ede 0xd21d9c1491c31)) (q (w 0x19145b2436186c2 0x12dc27e8470914f 0xec61d880349153 0xd2117c22f0069) (w 0xd1c01a4225844a 0xd2e1a58034868f 0xd21a4c3490069 0xe9401a43998732))) (q (q (w 0xd361a68034874b 0xd21a2c3450069 0x46401a41238246 0x48609080348233) (w 0xd238bc7170069 0xd7c01a47198e32 0x8a6114803486bf 0xd219ec33d0069)) (q (w 0xe7c01a4327864e 0xe861d08034873f 0xd2115c22b0069 0x8cc01a42318462) (w 0xda619783688467 0xd21b3c32f06cd 0xed401a43438686 0x22be4dc8034876b))))) (q (q (q (q (w 0xd24bec9e10069 0x2b9c01a47d18fa2 0x26be5538034930b 0xd24dcca650069) (w 0x2bec01a496b92d6 0xefe19783be93c3 0xd24cdc99b0069 0x2a8c01a4a2f97b2)) (q (w 0x1b46368803494bb 0xd2532cabb0069 0x26dc01a481b9036 0x2a165908034936f) (w 0xd2549ccfd0069 0x23ec01a4aa39a62 0x221e443803491f7 0xd2449c8930069))) (q (q (w 0x36f401a450b8a16 0x2aee6ed8034954f 0xd23e6c7cd0069 0xcbc441454f8a9e) (w 0x1f3e3e780349107 0x264a001c0030069 0x150401a4993865e 0x25c619789708a83)) (q (w 0xd2300c6010069 0x44401a434f869e 0x1ff63fe80348223 0xd23c4c7890069) (w 0x22ac01a49b19362 0x274e4e980349157 0xd255ecb6f0069 0xcbc1494acd9a22)))) (q (q (q (w 0x2b9e1978ca68527 0xd2579ce210069 0x39d401a4afb9a2e 0x1136197844c962f) (w 0xa5a3f5c7eb0069 0x2f9c01a4297865e 0x8d619782349643 0x38c259ece9d0069)) (q (w 0x1a5c01a4b51865e 0x2d966eb80348d2f 0x3b02333c32f0ccd 0x46c01a432f865e) (w 0x23f647e80348237 0xd25b7cb870069 0x310c01a406980d2 0xf4e1e98034970f))) (q (q (w 0xd24dec9bd0069 0x15c401a46bd8d7a 0x22e645c80348ae3 0xd25e2cbe10069) (w 0x69c01a496592ca 0xbb61768034834f 0xd25b8cb710069 0x2eb401a418d831a)) (q (w 0x2afe55f8034975b 0xd25e7cc810069 0x28045d44035914e 0x1bc453348a7883e) (w 0x7e00f801d0a92 0x210a5ecc1f511a9 0x4ac11f8da90d46 0x210e49185cf0ece)))))))) (q (q (q (q (q (q (q (w 0x1c243518eb71ad9 0x1c745a187590eb6 0x210c49187670b9e 0x2d0e2bb87269087) (w 0x271409f821516bd 0x2f864bf8a2713ba 0x1fba5f3c2f104c9 0x1d0a3b9c1ff0ee6)) (q (w 0x3b3a26fc4df1782 0x17141fb47ef8bf6 0x22643d28203061e 0x266c3b885d904ea) (w 0x15fc57f84de84eb 0x1c5c44589e306c2 0xa242f644df8ee2 0x326c26245ed8ee2))) (q (q (w 0xd94077810d07f6 0x183c3768d991b2e 0x247476584150c0e 0x19c413a84df121a) (w 0x2f23d2c7710e8a 0x100c4158515143a 0x5ec2f28299114a 0x278c395872d06ca)) (q (w 0x1c5434a89370e86 0x17b42bf87a51392 0x1dc43a28275121a 0x1a4c3d2857e817b) (w 0x1dc43a280bd15fe 0x2a3426240bd84ea 0x137c05e8387075e 0x131205ec91d04ea)))) (q (q (q (w 0x7fc0fc8ebb0f6a 0x212a05ec91d017a 0x131448e81ff0f6a 0x137e300827583f2) (w 0x137c18e80f9065d 0x20aa07cc0bd06ca 0x18441fb830d079e 0x25bc08383870ed6)) (q (w 0x212c48e8275063a 0x3e613a860101f2 0x2f8226fc1351095 0x47c3e645ed93d2) (w 0x24cc26f85ed0e5b 0x3b642d784c5070e 0x3e4452891d017a 0x2adc26889368bdb))) (q (q (w 0x17141db83f70936 0x212c14d829f1daa 0xdc439683250216 0x24c42f6897f06ae) (w 0x24cc11e823f0476 0x3e4452827511da 0x16ac2cc83870ed6 0x3b642d784c50e76)) (q (w 0x137a2f6c91d017a 0x17b4513835b0e5a 0x3b641c385af098a 0x13122f6c91d017a) (w 0x137c39687a58b5e 0x137e05e8ed9123a 0x137c3d2cc610f49 0x137e48e80bd1db2))))) (q (q (q (q (w 0x37c41058545039d 0x35e4708823d076e 0x9b44ee810f01f6 0x116a44cc31d144e) (w 0x24dc49784cb107e 0xedc33d867f0936 0x1cb44258ed511d6 0x16ac49884c518c2)) (q (w 0x8f411f85af0b32 0xd5c1ad873d064a 0x17b444c84df1a46 0x2f476c88ed1266) (w 0x137e07c88a5123a 0x17b676a83c50775 0x19bc3dc837701b5 0x17b4379820b076e))) (q (q (w 0x3b5439e8ad10cf6 0x1cdc5a989cc86ef 0x2adc49b83770e42 0x8fc16383511262) (w 0xf0c4768933047a 0x2b445cf435185ce 0x1dac32f83e486ef 0x1e7c032877687cb)) (q (w 0xf9449b837704c6 0xd6437583250e7a 0x212c1738ed506a2 0x1314630872d07ee) (w 0x2f476c88ed0b5e 0x3e4452891d04ea 0xd4626f83c30ed6 0x1c946a0820b1819)))) (q (q (q (w 0xd646f8823d047e 0x43c07d8d791c22 0x24cc1a8831d13ba 0x247405e8ed911da) (w 0x349a1a8c0f9114a 0x82410a83bb0e72 0x27a43d98ae9138a 0xb4a1bbc23f071e)) (q (w 0x1d5c57c890d0902 0x13bc3518ddd12da 0x1b2c363829b0546 0x24cc2d7873b0216) (w 0xdbc48e80bd1db2 0x2adc49b871b05ce 0x212c07c88a507ee 0xf0c1c383f506c2))) (q (q (w 0xddc3b5827509be 0x8e411f82c71262 0x247405e8ed91266 0xd441b780f9114a) (w 0x1ddc3df437789be 0x98c12f80650546 0xd844258ed50b5e 0xddc1ac831d064a)) (q (w 0xdbc1fa83f705ce 0x3b644768351070e 0x229448e8275017a 0x137c1e1876b01f2) (w 0xd84425813506a3 0x9d426f83c307ea 0x1e4c49842758ed6 0x1e9413a4377956e)))))) (q (q (q (q (q (w 0x9d648e80bd1db2 0xeee1fc8b3102f9 0x1e0c1e283c70f6d 0x120609f835087cb) (w 0x5142408ad507c9 0xd441a982751af2 0x24cc07c88a509be 0x2f476c891d11da)) (q (w 0x43c5f48338817b 0x8e423f861c81f3 0x19c4364846f0df2 0x100c131840f041e) (w 0x2b745f38b0b0a0a 0x118435f82f100f2 0x2b4c237427584aa 0xf84267435184c6))) (q (q (w 0x40c6ef435390ca 0xebc756833487c3 0x2f4496447f870e 0x1d7c3a8875a8903) (w 0xa4c4b544cf8e36 0x10cc3098c2b1366 0x2c6c3837d091a 0x12745d185cf1c06)) (q (w 0x328473584e70a1a 0x1d8c38e857518fe 0xa4e19d888d05c6 0xdf639883270e25) (w 0x288a26fc50d0a2d 0xd32286ca65070e 0x314a28bc327073e 0x17c465d84df1b12)))) (q (q (q (w 0x2bbc56d45ed8b9e 0x2bb43af461388a2 0x33ac35b864b0e06 0x15a438687090ad6) (w 0x88a379c4510e3e 0x88e339867b1bb2 0x378a392c0ef02bd 0x1c6c565472d8436)) (q (w 0x172c5d047378bf6 0x1d4607f88e08b97 0x13a23c9c8851245 0x242c3c989f71342) (w 0x248c2ec891d0832 0x114476347a58ee2 0x1e94491871f0aea 0x27043b283f28f73))) (q (q (w 0x221665289288f7f 0x1c742dc8d1b1239 0x2db43518c8f0eb6 0x26dc2fc8923047e) (w 0x222c5aa89210ede 0xd8447286d09133 0x1e2445188991092 0x1d7a368c88b0ede)) (q (w 0x27da1efc75507be 0x22bc4de876f98e6 0x313a44cc5790142 0xa0c114880d08a6) (w 0x259444c830f0ca6 0x22662bc83610142 0x22c1b188af0edd 0x15ba3b7c57906c2))))) (q (q (q (q (w 0x14fc47d86f50f1e 0x24842bc814d0652 0x22be0f88c728f1f 0x1e3c4068aa713ee) (w 0x228c11f876f1546 0x1dbe2bc83611132 0x24823c7c1fb051d 0xe1c1a98b390d12)) (q (w 0x197c1a9cb3b063a 0x13bc41483130f1e 0x242c63985df1a9a 0x2e743b748998ed2) (w 0x248c11f80d71242 0x1dbe3b4889911e6 0x333c161836d1779 0x2484773829904da))) (q (q (w 0xb7449186b5178a 0x17e47128a790d1a 0x24a43b4892b0e52 0x14841a942dd8962) (w 0x21a4189878f0cbe 0x1dbc0f181dd1052 0x146445843538ed2 0x1d4639890b1052)) (q (w 0x7840b0805d00f6 0xb741a98849026a 0x174c2ea891f1a5e 0x34b44e085b90b9e) (w 0x1d5203ac71d1252 0xb7638e872f0ba6 0xd4e23c84870ad1 0x55c3be8d930fb9)))) (q (q (q (w 0x104c74541578206 0x236455c8e4914b6 0x392a23cc8d111ba 0x13cc27e8a170bb6) (w 0x15023aac5350a6e 0x11a420784170f46 0x1d562ff85370eaa 0x1e9c3bb812f0b09)) (q (w 0x150418e87970f3e 0x1d542a4840f082e 0x189446e88cd1136 0x303a3aac5ff0772) (w 0xee423c875500f6 0x2b45b7447991a2 0x257c2c188e30f36 0x13cc27e81f70936))) (q (q (w 0x151c65a84691042 0x2374466866f0efa 0x41c07788d108ae 0x40443080f5020a) (w 0x10d422888e108f2 0xbbc6ec40f591a6 0x98c49382c306ea 0x226c11e835b06b2)) (q (w 0x11b446c840f0a82 0x3d409c80671912 0x234c23c8107020a 0x2344470843511ba) (w 0x5ac1a5406788a2 0x3d65e18d910ad6 0xb0e37a87050695 0xb421bac5cf12e5))))))) (q (q (q (q (q (q (w 0x11e65e583c3134e 0x6f227ec36105d9 0x17842b945418756 0x7041ab45838ade) (w 0x5141ac41bf837e 0x105460441c1847a 0x1a2432686188bc3 0x53c0bf4619884e)) (q (w 0x127a337c08b0af2 0x2ca382c11d022e 0x1684240402d805a 0xbfc0fd83f08167) (w 0x1da418083f285ff 0x1d561078d5e8903 0x1dbe53c82ab0dc1 0xd221a5c20f0695))) (q (q (w 0x304a3c7c3b5023e 0x1d9449c87a38a1a 0x252c11883fb125e 0x24dc496820f044a) (w 0x171440d8a5d0fd6 0x2cc48e48998792 0xfec5588b849137 0x226c49c87650332)) (q (w 0x3662451c3c90b8a 0xcbc4e284230332 0x21ac18e891d021a 0x171444c88a30333) (w 0x2f8466c89388847 0xf0c49988a51b32 0x209413c4899938a 0x289c11c88990606)))) (q (q (q (w 0x6644e28117041e 0x108c07785c50786 0x209408f8a7c904b 0x108c48e80bd125a) (w 0x1e841d581988847 0x6662e283cb0846 0xb2e16582cf144d 0xe7448e80b31271)) (q (w 0xba416586c8873b 0x20962128b448847 0x3bc53f812b0775 0x34ec49889dd047e) (w 0x24e43b283f5070e 0xe7445281991136 0x2e1c1618aaa8777 0x24c43218b029133))) (q (q (w 0x24bc03c823f121a 0x83c511826504be 0xb9c16c882b1132 0x6641fc84fd15c2) (w 0xe1c452881b126e 0x226e44589390f42 0x226c3b585a91259 0x3184445886b1272)) (q (w 0xd241938aa89137 0x23f438c85fb00ae 0x15c3d1892e80af 0x8e411f817d1262) (w 0x24e4132825f00ba 0xb9c10782a9125a 0xfc43f587cd0eca 0x206c49b819907ea))))) (q (q (q (q (w 0x4ca02bc89b114a 0x15c08f891d017a 0x29f202bc39d0776 0x8441f2413383e2) (w 0xc744ee83330f8e 0x35e403683e48333 0xc4c49c80e71056 0xe1c1fb8e7d05ce)) (q (w 0x2e7409f892f0332 0x8fc1368a7f0382 0xc743b488ed1266 0x36643388ae68333) (w 0x1c841c383330e7a 0x27341fb89390dee 0x24c455b86ad0bf2 0x229418e87690332))) (q (q (w 0x18fc235890c8333 0x1b8c2fa864709de 0x8c338860b0dc2 0x24e2189c01b1772) (w 0xe764998b5f0406 0x36c41ce871b0625 0x1e144978d991c22 0x24c409f82390d5a)) (q (w 0xf2c136835706aa 0x6641e185c507aa 0x15c18e8365114a 0x21aa0ccc769051e) (w 0xc4e4fc81f11282 0x66649b88d50332 0x347a1ceca171db9 0x3ab45ec882b026a)))) (q (q (q (w 0xfda1ddc84b118a 0xc7430883bb0fe2 0x1e245bb43bb9096 0x243405e892d0776) (w 0xeee49b830f0ed2 0xfcc1eac2250b89 0x1da41af87a1167a 0x3cc25c446b861e)) (q (w 0x299c30489c5122e 0x29225cc31d0bee 0x135c06180c103ca 0xbd4315849718da) (w 0xedc3de87910fae 0x205406987830efa 0x26404f808d1056 0x86c10e827d00ba))) (q (q (w 0x194c23584b9041e 0x90c12283bb08c2 0x17dc588898d0472 0x9540cc884b11da) (w 0x1ad435188d5061e 0x29649b86ad1262 0x24b2060c7f11095 0x261c43581f916b6)) (q (w 0x3041fb8e7d1272 0x212c49b87690c22 0x230c14c40c3863a 0x24bc061835f10be) (w 0x66435686b5014a 0x29649b88d5061e 0x17145798c611ab5 0xd12061c7690f12)))))) (q (q (q (q (q (w 0x8941d282f59836 0xd7c05e892d0186 0x24dc3b4834f03b2 0x13bc6b240c39096) (w 0x194c18886e51056 0x13bc0f085de8623 0x1d6c2dc86e50777 0xeee2dc83ba88d7)) (q (w 0x200a24bc1e11095 0x119c58a81611666 0x2f540128bd708c6 0x19c447685f717be) (w 0x177c49b83bb0dc6 0x24ba26bc75b0b72 0x24c424b84d70c9e 0xc44486846b0c92))) (q (q (w 0xc74308875b0b72 0x29405e892d0186 0x24dc46a8769061e 0x302052c1991096) (w 0xfcc0fa847f077e 0x2cca060c36907f2 0x302c27887dd0042 0x24342ca89db16c2)) (q (w 0x190432689391262 0x23b44998bad1336 0x55a061c5d9114a 0x13dc49c80f30b2a) (w 0x20ac23f8cf719da 0x212c47689330182 0xc741b483f3114a 0x16e42ef8d930186)))) (q (q (q (w 0x229453a87690eb6 0xc740c640c19096 0x30e2e286110d16 0x7640f383a710d5) (w 0x212c37180c30182 0x3932060c7690dca 0xe9c068886b00ba 0x131c2c6882b0402)) (q (w 0x22943ad8289026a 0x24b43b4884b0dc6 0x391430440c18182 0x1bbc09a88eb125e) (w 0x1714308829b0d16 0x212c49980c10786 0x1da43718671114a 0x24b428e82888183))) (q (q (w 0x2eb2061c75b0776 0x20ac2948cc30b7a 0xf0c1e581350b1a 0x229442587690186) (w 0x55e1bb88a48187 0x212c0ab80c30181 0x8fc09a8da88183 0x30435186ad1262)) (q (w 0x24dc46a80a5114a 0x3012052c1991096 0x1da462f40c18e02 0x55e32187368187) (w 0x15420c6cd8b0801 0x16fc35284411536 0x79e2e08d928333 0x340a188ccb10441))))) (q (q (q (q (w 0xfc1db43778ece 0xec4117834c8777 0xefe118834c845f 0x17a2065c2e70195) (w 0x14c42a4440189be 0x1c742e78b2e88d7 0x48c0de447f8ec6 0x13cc3624497814e)) (q (w 0x20c0a7817c898f 0x104427d84688107 0x289c020897e8823 0x27b442e83a28083) (w 0x2b8a26bc5190d1a 0x14f42e989ff0322 0x173c3b385e889e3 0x13ee2ba852309ef))) (q (q (w 0x1d12254c5010951 0x1d8c446833b15e2 0x154608788a68a53 0x1fea153c2a71a7d) (w 0x32222dec68300d6 0x2cba266c471099a 0x37c20045bf8e2e 0x37e2ba85cf0ec6)) (q (w 0x11fa200c5cf1cb5 0x76c4f5447f8e2e 0x4d44e28b8b066a 0x173c45f462b863a) (w 0x193606f85750a46 0x2772370c0010179 0x266c08a83871b6a 0x385c25c47019376)))) (q (q (q (w 0xf141e380f30206 0x3b2c4bf862b0886 0x266c380831d0e2a 0x2f4492813d0f26) (w 0x2bc0aa864d0dc2 0x13a2221c4610e6a 0x1dc4424857b03fe 0x110e221864d0dc2)) (q (w 0x62a274c00d1489 0x16e470e436586ca 0x1ac423c818a8c9b 0x242c3d2843b0c9a) (w 0x1dc457b86e1017a 0x1e344c9464d8886 0x1544020867107a2 0x213c1e1841517be))) (q (q (w 0x2cac6158b8310a2 0x110c42384cb0ee2 0x3aec2e6884910a6 0x3a3c54647018c9a) (w 0x1cde20a88391326 0x1f923c2c71f1799 0x36d40fc83af0ba2 0x1c0439a862b01de)) (q (w 0x2fe41ce4791924a 0x1054301821d132e 0x76428a85ee873b 0x18ac6648b8b1062) (w 0x1e4437081070b9a 0x173638087710e6a 0x41c48a87350c55 0x1c0422185cd1216))))))))) (q (q (q (q (q (q (q (q (w 0x173c2e28b828b9b 0x36d46d747018ee2 0x1f7c3a2838713ba 0x34ba3c8c7710d1a) (w 0x397c4a441318262 0x27643158793922a 0xe1c08384430e6a 0x20cc42847a392de)) (q (w 0xa6423986f50efe 0x19c45c987430db6 0x1e341d78b230322 0x3214427873703f2) (w 0x172466d872b0406 0x1dc43d188471a86 0x4c437085cd0886 0x17262e687710f22))) (q (q (w 0x1a8c1e189891b65 0x62c1688bcb161e 0x249448586b10876 0x1b8405e82cd0f4a) (w 0x1cd42e48af703fe 0xb3635f84430ee2 0xe1c1d78a8d1071 0x2dcc0778d968b93)) (q (w 0x1cdc30386ed03f2 0x1a4c36dc84f082a 0xb343b887450ce2 0x110c42485c9108e) (w 0x19c434a86da8eff 0x2e9439587451862 0x211c42485c90efe 0x110c16685cd0ee2)))) (q (q (q (w 0x1b6e1d687008b93 0x30c434a89490c55 0x1cd45d2872b0e8a 0x41c16685cd0ee2) (w 0x1b6c2e4896f070e 0x245431542cd8ee2 0x180c0838607082a 0x181c330862a8c0f)) (q (w 0x110c39a8107059a 0x1b6c09842cd8b92 0x4c62e68771059a 0x39043d242cd8dc2) (w 0x3aec166891d1216 0x4c622187710262 0xc7435883b30315 0x2bdc370891d0f4a))) (q (q (w 0x1c5c4dd41318262 0xd12098c1311116 0x2062166c35f0452 0x4041d9c13501c6) (w 0x27f44d7444394c6 0x2b641ce45c9882a 0x17dc3cc84151496 0xf144c0439d863a)) (q (w 0x181e32388b68b9b 0xeea315c5751bdd 0xeee23884690036 0x11a400d803f19cd) (w 0x2c6464346b188e2 0x1dda36dc857102e 0x1612380c12f0272 0x1c0453f83db007a))))) (q (q (q (q (w 0xf63cb879f0f4e 0x21e21edc23913e1 0x235a395cc73117a 0x173c14a477180ce) (w 0x15dc560429591ae 0x17ac2078b248eff 0x1e462288c548f1b 0x263a01ec31d0079)) (q (w 0x2ba476587a38e2a 0x7c444747a5903e 0x434083886b1d76 0x207c48e87a501de) (w 0x1e963b280a50d7e 0x15a189c31311a9 0xc4e18988d506c2 0x12323d3c2451b49))) (q (q (w 0x16bc03447e58a1e 0x7b448f899b0fe3 0x4841b08187103f 0xa0e141818a9067) (w 0x1a4447c5af10d9 0x228e445889b98c2 0x247c1b08833130a 0x2296630888e9067)) (q (w 0xd841478abf1285 0x4843f582331276 0x22de2d781ec914f 0x266c034889b114e) (w 0x20ce48f88331346 0x173c3b58a5d0eb1 0x61c0148b870586 0x48441981ff0aee)))) (q (q (q (w 0x204a014c31306c2 0xd840ff850b051e 0x222c1a442c38aee 0x2afc06248338e2e) (w 0x2a141a487191276 0x20cc0348a93123e 0x46428589a30652 0xc4c01482c3113e)) (q (w 0x20cc03488a506c2 0xd8444f81190652 0xc4c01482c3123e 0x34b445d81928a17) (w 0x22dc28541938e3a 0xca44198069123e 0xc4c161889f0232 0x1232014c3610052))) (q (q (w 0x245a08cc4c3097e 0xd22161c20f082a 0x2aa2285c6f90e1e 0x1e841478d571d56) (w 0x331a1ccc3a50732 0xe641a283f1041e 0x174044804b0316 0xd1a44dc36102fa)) (q (w 0x99437d8711041e 0x2240bb818b1a1e 0xd1a452c14f00ba 0x197438c874b12b6) (w 0x1c7c31d863f0dba 0x1fc236ec9e108b2 0x2874719474b8e2e 0xd1c11c832704c6)))))) (q (q (q (q (q (w 0x62c173890f0dba 0x32f40ca89ce8dbb 0x97c11c805b05ae 0x1b74107833d0552) (w 0xb9c22c80110316 0xd1c1388b4a867b 0x26fc49d8327082a 0x22943a5833d006a)) (q (w 0x243c1fa83f105ce 0x116444d811f10da 0x53c48f836106c6 0xe640448c2e806b) (w 0xd43d08343049e 0xd841b184591136 0xd740c54035829e 0xb9c17f82f9105a))) (q (q (w 0xc9c3a58346849f 0x20b44d88a1d10da 0x39c12f8079041e 0x9c61738361047e) (w 0x19dc33a859b1889 0x1414585886d0d92 0x217c416811f1276 0xc340be894306da)) (q (w 0x62c044830f137e 0xfc4173824f04e2 0x2bc01a893d1146 0xd841b1890f029e) (w 0xf743024035923e 0xd1a138c361049f 0x217c193893b0586 0x1643a785728587)))) (q (q (q (w 0x2bec55d8b170e22 0x1d2c1618299044a 0x47c436827107f6 0x243c0a7808902fa) (w 0x166312836106c6 0x152413085ad0a11 0xd1c077820f1b2e 0x24ea138c74b0692)) (q (w 0x21b400189b10eaa 0xc6c37786f104e2 0x2f2c1ad835501b2 0x243c02c818b047e) (w 0xe1e1836106c6 0x30fc02cc6d31285 0x99431f82e705e2 0x20b402e804b15ea))) (q (q (w 0x20c0be850b041e 0x53c1b0811f1362 0xfea06cc4590e3e 0x18fc17382f100b2) (w 0x1740258af504ca 0x20c0be850b105a 0x116438f814f06c2 0x24ec11885c48097)) (q (w 0x83c02580ef134a 0x12e1b08363121e 0x15cc11c87530c7d 0xd1c18d871106aa) (w 0x1c7c1e1814f0e32 0x133202cc9e108b2 0x16b41aa8a1704b2 0x365c4d286f10432))))) (q (q (q (q (w 0x3bc02c893b082a 0x364436804b0fd6 0x24f41e1893f0072 0xd841b1890f0006) (w 0x9e2025c91f006a 0x2241ea824d049e 0xc49e804b0316 0xe48f8361006a)) (q (w 0x1c3428581770add 0x1c7c22c863f00b6 0x307c0c5404b829e 0x62a02cc05d0112) (w 0x2f2c49d80838456 0x16c0778435134a 0x166107805902fa 0x1d2c1aa831b068d))) (q (q (w 0x47c0c5886d047e 0x24f402c87eb0b8e 0xb8c17082d50096 0xf0c0a78003141a) (w 0xd841b1890f006a 0xc4c014881f123e 0xc1d285c48007 0xa4189881f006a)) (q (w 0x6142e78d868007 0x53c00181ff0aee 0xe18983610052 0xa637d87110691) (w 0xd142e282310a9d 0x31cc08f8c6107e2 0xc1738361115e 0x47c63087ea806b)))) (q (q (q (w 0x9941078c730097 0xc01a805d0316 0x3d4603848c806b 0x1660a7814d0af2) (w 0x20a458e8a8b1241 0xc08f8c7280b7 0x53c072880c81b3 0x12c2a7817d0466)) (q (w 0xd84395888703e2 0xd406c85a10e6a 0x1a201ac0030626 0xd601a80d99336) (w 0xe140be80e514b1 0x26fc13783270e62 0xb3411285c507e2 0x47c63081f10096))) (q (q (w 0x174c0ca404b86c2 0x1a40258c7281eb 0x51c639404b9336 0xc4c025878900d2) (w 0x219a001c003006a 0xd1a01ac90b0b46 0x51e37d804b8e22 0x13220bbc3270709)) (q (w 0xa42b741958ce2 0xa60a78183009a 0x86637b870b0691 0x4115c72b123d) (w 0x4ac3768c8c849f 0x19cc28688930c12 0xc2a5820f06c2 0x9be0018e7303e2))))))) (q (q (q (q (q (q (w 0x3b241378a731285 0x1fac3e681f1051e 0xd2438c883300d2 0xa137c00306c2) (w 0x20cc3e6826f049e 0x2bf41f9426f86c2 0x93a138c5c50532 0x1cd4115424f8e6a)) (q (w 0xc3e6824e8587 0x25a450e802c859b 0x16dc0cd83f1036a 0x1502016ce970e9e) (w 0xb43af85c50566 0x1ff4001854b03e2 0x1fac3e683610432 0xb341378329064e))) (q (q (w 0x247a016c99b00d2 0x7c4166419b8b82 0xb643b283f100d2 0x8643fe829904e2) (w 0xb4137832706c2 0x1a40f8824e8433 0x864154899b07e2 0x1fac3e683610006)) (q (w 0x266c12780688433 0xf2c4a5874d187e 0x9bc193802d0432 0x1fac1b080030f9a) (w 0x8660ff828e805b 0x83c4e0876b1131 0x62c0008b1d04ca 0x1741d28003049f)))) (q (q (q (w 0xb410c8187013a 0x15ec1b081ff1122 0x9be0ff84fc84cb 0x242c03c828f049d) (w 0xb41d283611052 0xc0c5826503fe 0x1dac13780030002 0xa127c1ff0c02)) (q (w 0x318416142658002 0x93c016888b00d2 0xe4c3d9402d84ca 0xf141e386eb0446) (w 0x614095835b06b2 0x1e403689a10efa 0x335c073825f00ba 0x62c4148b1d047e))) (q (q (w 0xa3c1a784fd1252 0xe432680690ed6 0x42628aa3124a 0x47c2a58361015e) (w 0x7fc2ec8003005a 0x88e2d4891e80db 0x93e001800113ca 0x1b606c802d00da)) (q (w 0x247c36885a900d1 0x9c64cd872a84df 0x17ca044c0890315 0x69c480428f8af6) (w 0x1b401689231546 0x2c743398b7e834f 0x55c27e8921051e 0x6140d3818b0ed6))))) (q (q (q (q (w 0xd843dc857b00d2 0x2a8c22a808b0d7e 0x22e036802d1246 0x22c06c824f0059) (w 0x2214414408b84ca 0x22c0fd89f701b3 0x22e35f82650006 0x8ac0ff876b09f9)) (q (w 0x22c48589230832 0xb408f826500da 0x19cc49041578006 0x62c58e82751616) (w 0x20a435f871b0c02 0x1a411581ff02ae 0x47c045890b0832 0x99403689230006))) (q (q (w 0x864494408b805a 0x1a411182650116 0xc4f2890b0832 0x994016806d1246) (w 0x55c3f0826e82af 0x2a8c491808b1252 0x1b4016826513ca 0x1cfc1f48746805b)) (q (w 0x22e13f818a80db 0xa420abc52d1289 0x69e40984070812 0x13cc259854d1b7d) (w 0x2d7c21187c914fe 0x85410b80070eee 0x14e429d831d174e 0x10dc23642198716)))) (q (q (q (w 0x1edc03980231152 0x8644e281411c12 0x14ec29c8e0d0716 0xc746bc8ba7015e) (w 0x2adc26e86e48433 0x1da446f86ad08b6 0x2a5c6d142238c82 0xe02127c6af0c82)) (q (w 0x213408981ed027e 0x1e043d987951cce 0x24fc2af85e10722 0xc746d8821711e2) (w 0x1712089ce11070e 0x1ab438e8c8f0406 0x5046bc811284cb 0x44e10b831d0aaa))) (q (q (w 0x17545b38707168d 0x192425f8da304df 0xb7455b8aa10fc6 0x18fa13fc6ad0ed2) (w 0xf2c383857315d6 0x115c5fd8b4712f2 0x1da438d86ad0baa 0x20b4664884c851f)) (q (w 0x1b8c08985210006 0xe9c43642918d22 0x4d40b081d903b6 0x44c001884d00f6) (w 0x25142a5818b0e36 0x2adc127893b04ca 0xa3c6d188f3121e 0x1ab43b482dd04fe)))))) (q (q (q (q (q (w 0xc14885c48007 0xa3c6d188f3121e 0x25140c5824f1276 0x152c132827f05ba) (w 0x2adc3b4871b0d5a 0xd32089c7490007 0x8e46b0424f8246 0x4f431b8639086a)) (q (w 0xd6c21a8c2084cb 0x99406083c3171a 0x99638d86ad027a 0x1c6c5fe845110e9) (w 0xa3e441891e84ff 0x3672148cab30315 0x5740b1812f0272 0x29c1f181bc8273))) (q (q (w 0xaf618582bc8567 0x6f2161c0211ca5 0x46a166c3b10156 0x20a216ac1bd1742) (w 0x27b2170c82b0002 0x17545d242e38eda 0x12844bd42ff8ba6 0xd0e3278862867b)) (q (w 0x69e0508579034d 0x202a1a7c6471ad1 0xcfc40a85790522 0xe1c3a04361900a) (w 0x4ac50f856f0dfe 0x8fc6678a7f0ce2 0xa446a4834f0482 0x2054206881306c2)))) (q (q (q (w 0x12942058409067e 0x201410b849f0956 0xde2148c80d0316 0x2e6461187af07b2) (w 0x2034150896316da 0x152c1fe87f5024e 0x17dc0c5823f08c2 0x10241a78241100a)) (q (w 0x12ac2528813081a 0x1c544d44127893e 0x362c6728b1e8483 0x4de0f081370b82) (w 0x49a19fc3d108e5 0x127c25585e5034e 0x101c4088241094a 0x2d62093c813081a))) (q (q (w 0x41c18e8335070e 0x204c0938845101a 0x194c0c541a79022 0x3154526889e8483) (w 0x211408384090816 0x12ac2f28d49024e 0x49e40684a5093e 0x20341fe87f509d9)) (q (w 0x8d473e4127824e 0xd0c38a86870c42 0x2044203840d1026 0x204c3b08290846b) (w 0x12ac0938d431022 0x8d611a84a5093e 0x203461e85a3002d 0x203c40888130ec2))))) (q (q (q (q (w 0x12ac0938d43046a 0x203a00bc4a5093e 0x204400b889f0262 0x49e0278dc2802f) (w 0x107211ac52309bd 0x173c1444291805a 0xd0e335802c8513 0x14ba1a7c1ef1951)) (q (w 0x1d9c29243618e3a 0xe0638e872686f3 0x22c21c9c719179d 0x175437943998a42) (w 0xf462ba85ec874f 0x12021eac7170f1d 0xf2c06143d98796 0xf8e3948c688187))) (q (q (w 0x2d0a1f4c5790ae1 0x198c35543fd8e3a 0x10de2bc8612883b 0x22d222ac3ff0d85) (w 0x1bd40cf43ff87fe 0x64e2e28192833f 0xa1a22dc71b0c69 0x15d441e42878c86)) (q (w 0x79e0f081e68903 0x1a259c7610edd 0x41400f4007842a 0x41605783e4803f) (w 0x62a1f2c5f717fd 0xc140c543038606 0xc1e183818a860b 0x62a112c2250315)))) (q (q (q (w 0xc340c542f985f2 0xc3e187818a861b 0x62a26ec64f0315 0x19440c544df8c8a) (w 0x1426324818a89fb 0x62a286c64b0315 0xbec0c5435f86be 0x9de13b818a85f7)) (q (w 0x62a135c26b0315 0x27c0c5409b8136 0x286050818a813f 0x62a04ac0950315) (w 0x2140c540918122 0x236046818a810b 0x62a114c2290315 0x92c0c542498492))) (q (q (w 0x936126818a8497 0x62a113c2270315 0x2640c5422d845a 0x9a6134818a8133) (w 0x62a13dc27b0315 0xa040c5427984f2 0x62e13e818a8503 0x8da128c25504a1)) (q (w 0x9541b5423784aa 0xc5612a831484fb 0x195a1b5c2550cb9 0x9541b4452584aa) (w 0x95612a836686d3 0x13921b3c6bf0805 0x30c40744038cc6 0x1ca43b0837d0b6a)))))))) (q (q (q (q (q (q (w 0x1c5c409840d0e3a 0x12ac2f2840b002e 0x5e408849f094a 0xf140e683c71829) (w 0x9b453f8d79038a 0xbda1bec23f063a 0x139666489f10646 0x122e2ba82350915)) (q (w 0x14be38c80830c3d 0x15a229ccdb7002d 0x1c741448d6d0cb6 0x14e444f853b8a96) (w 0x150624f840b0812 0x14ea2a6cdb71b45 0x14ee24f840b0812 0x1242245c48b0a99))) (q (q (w 0x122a248c5790142 0x204c203880b0482 0x12ac24f8409002e 0x5cc1414017894a) (w 0x150440a417182e2 0xd9459d44078002 0x94224fc30f0917 0x101c40644a585b6)) (q (w 0x1ab420486368957 0x204c284840d1026 0x4dc0f08da68813 0x1c6c2044137872e) (w 0x231c17786848813 0x27ba206c4d50d92 0x7419b45418472 0x62a2a6c10302be)))) (q (q (q (w 0xcfa2a7c307044e 0x68c4f5433f8872 0x14220d1c70102ba 0x1c1c31b863f04a2) (w 0x8ba21cccef0d5a 0x48e38586f70246 0x23ba117c35f07e5 0x131a2aac4151966)) (q (w 0x28745ae44c78d4a 0x15c618d832706ae 0x11e06880470199 0x3363ad8ee10eb1) (w 0x4f4537862714fd 0x113476b40d18dda 0xc8419b444d8a96 0x22b45c2432181e6))) (q (q (w 0xebc53c83f705b2 0x2c6c73d8da285b3 0x2f6c5a4433781d2 0xb445cc86a30dde) (w 0xb9c0c545b5847e 0xcc1ef81868b6f 0x368c768856309c2 0x12444f38493066e)) (q (w 0x14f4384871d06ca 0xc41f781708067 0x15840c1818518ae 0xcc2b2844b13ae) (w 0x14fc384871d06ca 0xfbc67c82788067 0x61462b803107be 0x112c4eb85610306))))) (q (q (q (q (w 0x1c2438e83650aca 0x16bc4a240318a7e 0xd940c2806d02e3 0x55a036c6fb0e12) (w 0xb42b18c5715ca 0x1b438488d70e3a 0x247c0868da30232 0xc429e802d10da)) (q (w 0x2b94484403191ae 0x13f4018849d02e2 0x21b438486fb0066 0x55a018c91f11ae) (w 0xb4436891f021a 0x48411483448067 0x614044815280db 0x2fb404541538302))) (q (q (w 0x131c3ee41578506 0xcde17c82988303 0x319a1efc88f123d 0xfbe49e802d063a) (w 0x8e01280231389 0x27144ee838b000d 0xc7e1c5831e8923 0x124e33f821b0c11)) (q (w 0xe46b80031279 0x12cc3a245619286 0x156424745638d1a 0x1c544ca4559892a) (w 0xb6443645659a76 0x3814077828f0686 0x14340e082171b62 0xf0c1e382390c76)))) (q (q (q (w 0x24fc478835714fe 0x11442b2893b0e3a 0x2132147c31d0e92 0xa3c09581351112) (w 0x265437d86f91336 0x21b2147cd3b0e92 0x3bc0868343170a 0x171c4fe8d968b8f)) (q (w 0x247c20ac93b082a 0xc322e3c5651a76 0x7d41fb82d91076 0xcb441683c310da) (w 0x213409a8cc912fe 0x24ec69d871d0b8e 0xbda2b2c7490aca 0x37c4514826100c2))) (q (q (w 0xe341c48e0501ee 0x384410b8db10282 0x3892030c31d1c2a 0x70408241418e3a) (w 0xfe41b28d7904da 0x21b443283010796 0x247c086834301f6 0xc744ee83330042)) (q (w 0xe1c089893d127e 0x12bc48f42f7805a 0x318443681db1716 0xd0e4a282f7109a) (w 0x1374635821b1275 0x330c54b8e1b078a 0x1cbc2ea8da3026a 0xf2c06186b5199a)))))) (q (q (q (q (q (w 0x21b443282bf0602 0x31bc50f80f30206 0x21341a189dd063a 0x24fc478838705ee) (w 0x1c74089893d128a 0xe3c50d818a8187 0x3cc02e8c6b0482 0x2e2c0b083c5121e)) (q (w 0xfdc41681d901c6 0xc3c11c82c70cbe 0x386c53f854d0786 0x21b449f88f112fe) (w 0x24f409a831d130e 0x1f1c4e242bf8226 0x35e410ac105042a 0x51418e823f04da))) (q (q (w 0x24fc24f82f7827e 0xf7c4268113127a 0xc3c1b283f28603 0xc044bf8e1b0786) (w 0x44c49e82bf109a 0x76411282f4857f 0xd7c117881b0b8a 0xbd6016884d061e)) (q (w 0x7646728a750ef5 0x295435483f71002 0x135416783250786 0x36ac1ac835b0d46) (w 0xb3e11f86bf1dc6 0x213417a8301826a 0x24f447882bf005a 0x30c15fc71d0226)))) (q (q (q (w 0x1a3439f40c3928a 0x17f217ac7170e52 0x28b45c1837b10fa 0x174c67787cf15c6) (w 0x1ca438b82f51b46 0x25143a4871d05fa 0xf0c136893c8687 0x1d242e98b8319de)) (q (w 0x384449d438d8e52 0x368c4f68d59070e 0xbf43948343071a 0x13c21a1c9450e92) (w 0x39f42fe438d8e3a 0x1e6c35a82dc87bf 0x50417e82f512d6 0xb742b1879a87f3))) (q (q (w 0xbf438e86ad0a12 0x1ad41d18998893f 0x1c7434684b3095f 0x12bc46944b391a6) (w 0x350456c849a895f 0x74c5a781450b26 0x218438280ed0312 0x148441081e30b46)) (q (w 0x29e41e182ab0dc6 0x5342b985b9095e 0x11745188de71082 0xe1c259824111a2) (w 0xbd446987450dfa 0xbf438e84b10d1a 0x237446684ab0a7e 0x236424f88db0bee))))) (q (q (q (q (w 0x1ad41c183cc81db 0x174c16e8b830b22 0x1c7439480ed0f36 0x1834255853f05fa) (w 0x21842d188d281db 0x74e39485d31406 0xbd44f683871c21 0x236407681d30f36)) (q (w 0x3b6255860d05fa 0x1d4c0cf816d0b01 0x5b638e83f307f6 0x74e076814113d9) (w 0x32f2155cdab1245 0x34b21c1c0e908f6 0x74c00a85d30406 0x3b617e84ab01da))) (q (q (w 0x4ac5c183c312fd 0x10a404b87e483a7 0x159c2ad800f02a2 0x3417e81d30ba6) (w 0xe140b584ac83a7 0x1f7c4e580f51cca 0x1a345c187290282 0x2b6464e833e81eb)) (q (w 0x28c42fb898d048a 0x236446d88d311a2 0x54400780f511ba 0x2e0c53c85d30d46) (w 0x74c1ab8a7f0786 0x6400682fd0e3a 0x36095831d015e 0x3d612080990ab1)))) (q (q (w 0x2da219fc1410e89 0x234c420838583c2 0x236456488da88f7 0x15b437d89950282) (w 0x251a256c71d0e52 0x8fc49189131566 0xf0c2568579144e 0x1bec59744ad9706)) (q (w 0x1c7422e8573095f 0x143c62544b385fa 0x15e4120858f001e 0x1c7425680950966) (w 0x9b446d44ad85fa 0xf0c3a986e30dae 0x967 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(1,1085490669927841888),(2,5111761501465224958596606862622853),(3,262469584605138265085242023954),(4,77380329325404252087566502),(6,348491185451037920365804526108931175227445),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,7932757550916841308200),(15,382835107062423557),(17,4630945797),(20,4990007617581981817374267178803252),(22,12953264180),(23,13423386765),(24,2676402520824007455200700845466764092065447976),(25,9298167925579487322208),(26,109961632555080),(30,252569994295951701054561918980),(32,4161183751),(35,7674638256168252833927),(37,9002961470858078748724),(40,13825794191),(41,569512871704852527901645709457),(43,7896075759441579024470),(44,302206469047418984472669723915337593847860),(45,594280132941925871125227274281),(48,33853834113853093121957917),(49,508946894765039623),(51,72544072586067931309801497),(52,138548733771828),(53,14647097636781151133702),(54,6936804518167793008680),(56,15089819498399343575065),(58,7932969240988706570281),(63,2292090560971187618407957768749060),(64,32039744336098753486462996),(65,125905154768936),(66,79723788034088),(68,84121834545192),(69,8560118003803140194344),(70,110510113611816),(72,79723788017704),(73,7969916788280344584325),(74,84121834528808),(76,110510113595432),(77,84122371432488),(79,110510650499112),(80,110511187370024),(82,14362214486),(84,9445818459157327061168),(87,67),(89,963876431518679125),(91,144128933447737351),(94,123709421002838),(95,62871743399174749788635270),(96,130857119236286),(97,77380550699840086723797088),(98,141300197097568),(101,7674498634683864121393),(102,9445840978256116301996),(104,463925193283641369),(106,2150158272886700134584117446836249),(107,77380144817416823283982374),(108,1080943081916391508),(110,7969822190145161552008),(111,1139542662221324489),(112,102266997989525),(113,40133852315665),(115,56628070391816),(116,120411020517526),(118,77380587593323280904257633),(122,596754504483033619009541021736),(124,46733271146501),(126,14942159953224739758086),(127,131954348261448),(130,3910993494593413103620),(133,32038784983802034472189980),(136,9335079409983541116980),(137,1085494518823264352),(138,139104597057693),(140,8744729581171271843976),(141,1080950232232017972),(143,86321931657268),(144,84122639835188),(145,1130498624762978356),(146,85772108734599),(147,113262516691087),(148,1153056759436959934),(150,262470492037476332790977060868),(152,16980385985),(153,64684652517758771890143317),(155,37782843009597785846071321),(156,178283314409002055796934180868),(157,982950687764323439362969903122),(160,1139543211305869501),(161,83571205636120),(163,950362887817560116),(169,4543794596931436826768734006542376),(171,70126183868674899044253736),(180,563012082606710829),(182,23386758363929429317681911762133044595280986964144),(183,4612194980716322824245),(184,1135030257842823197),(186,4990022472861050915551807011364884),(187,9224227824150619832372),(192,8032114010139848287084097596629058),(197,8560081975006121230376),(198,3911173667720197144601),(199,70126110225837986101665990),(201,9445732885267519905964),(202,936861435589394541),(203,123709487784083),(204,508963389251969103),(205,123151678365780),(207,77380292395882359444660424),(208,3557040157),(209,64636226576295624982332424741865029636),(211,73751891245209232631365685),(212,123709488111769),(214,105562780213273),(215,62870636581021727692275848),(219,8301958157414907936913),(221,539798683504857145109493489804),(223,3355713563),(224,3355779079),(229,1135026966690889852),(231,68726054076475),(232,132506655170726),(233,5192923329040419667989245392363573),(234,52231030382612),(243,53332153049113),(246,869283249036984348),(257,139104395731117),(259,222108194734179),(260,218259904036963),(261,224307217989731),(262,9445818460806728720560),(266,262462330865712601427471384582),(268,170159960956060538612809491312212711800856),(271,10773132750418941878276),(272,10773348923201055662084),(273,8892371100950370779329),(274,95118829191208),(275,125905692565544),(276,90718635196456),(277,138553498763348),(278,125905155432488),(279,77378373754336014173110312),(280,125905692565556),(281,125905155432500),(282,123709689569481),(283,1026915284114505769),(288,132506789158952),(291,3763527633344072458260),(292,96218475716648),(293,127005338427432),(294,127004801294376),(295,73751411773994998611091508),(296,95668719894569),(298,105565531840553),(306,8892375605650045722649),(307,725165861938012254),(308,128104313167912),(309,97317987360808),(310,56629010014249),(311,8892375605649576943809),(312,106113341857844),(313,382851053202612229),(314,9076829470707073490961),(315,128105521225768),(316,6789194543930004275240),(317,8560118009300832780328),(318,105565532651561),(319,8892371097102214422729),(320,8560118009300832550952),(321,8560118009300698333224),(323,5111771407403464816491738745610373),(324,123710025072726),(325,37480611392548597035008028),(327,5192923328738778612506229983674453),(328,106111194005528),(329,76473413563732299668332696),(330,8523364141534330748968),(331,532374972499419537690206568501),(332,12483674284),(336,463926289976598566),(338,9298244506562213519399),(339,55529901105197),(341,1035888393072222230),(345,636359517689497836690338881669),(349,900799095948648457),(350,72846488364282292471103628),(351,633898146159856207213381001312),(353,25388807397082652425232390),(356,4058562946884010631206),(357,7449518127),(358,6383294111765480218676),(359,42540285934625242786635494074890788886),(360,60480052314153),(361,9261337509272361509036),(362,4564091863024485741366210504736820),(364,5192923330552499243703862541131924),(366,140753462059223),(368,14362476560),(369,1139543211977056444),(370,16040190086),(374,9445602261633181294644),(378,1153060609002676276),(379,4612163456616295112727),(380,106114751782952),(381,97318524297256),(382,139104395911375),(383,131956362371276),(384,5192905997879057957352965585313817),(385,106114751766568),(386,97318390079528),(387,132503030833192),(390,106114751537192),(391,132504104607784),(392,17614299407963284412071133995791065092),(393,117658012532788),(394,8855301943827497320489),(395,56629009915929),(399,68723436593172),(400,29139474259987),(403,12550823988),(404,12013690932),(405,76473634987712128386293907),(406,29139004497942),(407,9298122869237550063666),(408,9076811514592278274183),(411,869296994543566888),(413,139103322169534),(414,7563885732482891530380),(415,9445872508952005763265),(416,8892402627247341117606),(417,77380144794891673154617385),(418,846777896022474804),(419,9002857885867223318580),(420,9002857885867223187508),(421,9002839868168164769829),(422,9002857882567748780084),(423,6789108968389319204997),(424,4990062091780815136696132941717512),(425,40878548086096266194750714608914563209),(430,463910897015136273),(431,106115287646248),(432,1153053461439013079),(433,7933005276386017091719),(434,106115288473640),(435,9003042494412235284497),(436,101715026550825),(437,1080992018976014377),(440,4094124054),(441,9445602263833815384224),(442,9445746394417134690464),(443,132506252337342),(444,132506252337312),(446,309517050156031024882537373737),(448,1035948325315731656),(449,986406529921523862),(450,53332018634777),(454,9445872496855968383133),(457,8449478081654073696308),(458,5608368697541545656344),(459,4612163453320042184729),(460,8892253987565024190600),(461,1153045214095073481),(462,3800484189480675614745),(463,103916399468596),(464,139100906020916),(465,139100905914525),(466,106115557072948),(467,1040450275608486089),(468,77380144830927622167339181),(470,1153060606586658989),(472,103915459944500),(473,702640711606173721),(474,139100905775156),(475,1842008532686258180),(476,40133852299271),(477,123615616863447787264712722),(478,9261130317296189997108),(479,73752924452052736723288116),(480,20771337622115503679715684487864311814),(487,1677885457),(488,1153045214095024288),(489,950360687451996212),(490,9334881261495541506100),(492,1085473625686343855),(493,11207589913),(495,1139543212312780988),(496,238718270792998917),(497,1139536614706045121),(498,463926289104052231),(500,72543482182154136499462196),(502,47830702170132),(503,69521499638465046589718575),(508,9445872508950596263988),(510,8486515704233505390745),(511,262470492258846274375459053589),(512,1139545962031358167),(513,18611443511307611374461214762048102418),(514,123705863905308),(515,80273342496853),(516,1040411787265081384),(517,116008275722372),(518,7383104139014794921884396546482217),(520,436895898267099206),(521,508962288800735305),(522,2854839791048708569434180849284227256428339253),(524,1139537712270467145),(526,4095636594410358423596),(528,101708315557912),(529,508950741915131945),(530,11953940565911115702276),(533,8855513638850856026253),(534,1031444175261311109),(535,112163609419908),(536,125357748953220),(537,125358017388676),(539,72544072541028086879649945),(540,633899657944392097543602159750),(542,51682885574663),(545,60452047049508770017386517),(546,12027664488512367419398),(547,12027736546106405347334),(548,98531217821736868141146180),(550,1139494275454263349),(551,328785314732777492),(554,262470492258846274375459053572),(557,619039843300095640392799936662),(558,1035941177416278150),(559,1080995317645164718),(565,116004181540884),(569,486445391383535689),(570,463918595744276548),(572,1153043557310316585),(573,105563317608501),(574,633900867054719689706377560280),(575,139103322169396),(576,77380329266852508659687559),(578,29140413980717),(581,9445602257234933522472),(584,309517049565537041295142453266),(585,563005485335617581),(587,6936696433976565342260),(588,139103254085684),(589,15053020595190753755202),(591,77380587593332082433589288),(593,53882177339442),(594,105014568730665),(596,307043285808293533577176956956),(597,9798992004),(598,2854839791214902643638788659337508964594130997),(599,1153060609338360019),(601,348490022376556465356598160981408967204905),(602,279807093676060176553326542892),(604,31133566421667903223046150),(606,144296838723718669606406667453108018388996),(610,14362574876),(611,508966138433626185),(614,3726625152293264719880),(615,72544330867511510353576126),(616,62129655373872),(619,633901773896685380911670829213),(621,33249260492063837212188686),(622,132506789388328),(623,128108608659496),(625,7637744768020833730696),(626,277330608027590305685589770265),(628,10201784453),(629,1013429776952729684),(630,3911146639524423548953),(635,1085491219751690448),(637,132506252402889),(638,128108474212392),(639,138551350796373),(641,436889300593090577),(644,132506789404712),(645,1022420481855356980),(646,128108608430120),(647,1085487370991116421),(651,9002853371271070253108),(658,1080992019110461481),(660,1139540463198068893),(661,1153048513301143742),(662,68723033743380),(663,8560320698773867495464),(668,80273342496865),(669,1013428123457339524),(672,11207950423),(678,238718269719232517),(679,72846340952451042572828712),(680,55531041890309),(682,3245574294492023746230093177331753),(686,9224444012877531635902),(687,68723436593188),(688,1008924521548005472),(690,5192923328738778612501825427415093),(693,999917878962077846),(696,477901681466886725111348887574),(702,743162665576996932),(705,77682560721752317327098006),(706,10847144909993683369990),(708,8322375732),(709,1135030261869674581),(710,22541666271249),(711,9076798003793396162710),(718,2535563667321644799294094920695812),(729,262472305868963647901279993884),(730,9224371954176464830505),(731,8560036937908456136744),(733,53332421566486),(734,20605305834438426059178568243730358278),(735,1153060609338359860),(738,12953575596),(740,633901771609009815620921401396),(741,1085491219952541841),(742,5838954549),(749,262470492295739760873408970758),(764,139104396042430),(769,454917993894682649),(771,72846562322415717403254985),(774,16980517093),(776,12818202649),(780,9003096601389707141321),(782,1062977070777794724),(785,47830903496724),(789,8302034750497564631185),(791,9076798001586788524070),(793,8855513643798457016494),(798,1071984270166769830),(812,64636246876049689102260104358158475330),(815,77380144655278989489971345),(818,7181492262),(819,7181320245),(820,4990042282926540199340384112410758),(822,131948576776265),(823,7933005263191407755399),(828,68727060938829),(830,1040449724912705683),(832,13429734148748914294828),(833,13429788193594314162220),(843,8449626711987856973876),(844,1139543212849610967),(845,1135039063399366828),(846,1080994217999302828),(847,1135039063399170220),(848,633901471333153050184327233708),(851,62129319985199),(856,198092471690860207566194122770),(862,138546787024920),(864,16913006689),(875,1108018015122235569),(877,72541157635654984176836632),(880,123709421002837),(884,9076797987844235518022),(896,1751936540608749572),(897,71939609662750368669941926),(907,16980549684),(908,16443547700),(914,81915294171144),(917,16912711777),(918,4612194981816908029997),(921,74357940935341591244529842),(923,5192923303348421261028837311291416),(930,140754468831420),(932,15034138720),(936,16107044936),(941,140753462083774),(942,9298185943824139460677),(952,72544072541023138472525849),(953,1085491218744877209),(954,56629546852399),(955,1751936540138848260),(956,797177268970749977),(957,1769950938648330244),(958,1787965337157812228),(959,9445746397715669131292),(960,1751958533056086060),(961,1823994134176776196),(962,1153060608331669711),(963,4612194980716322824212),(966,68010268680578552258887753),(968,1040455223410835657),(969,125357748215893),(971,88255274563517779733061636),(972,56631425908743),(973,119860593524928),(974,68010047270111171421732997),(976,106115557081140),(977,139103590424764),(978,9335016377725934280745),(979,2150190460838878828989551158116356),(981,3252519),(984,14352044320389790793794),(985,1783483730447679532),(986,5704491033),(987,1819512527466643500),(989,14314894102872073764880),(991,76471679380615644015067220),(992,10133946421),(993,477438192128532521),(994,9445602263833278414911),(997,3252549),(999,9445872498503692214324),(1000,103915527053364),(1001,81922005311517),(1002,3252551),(1004,139100904914972),(1005,14942340130748496445506),(1006,14610298737421724516418),(1007,1139543210634780829),(1010,596752993362621062023832731781),(1011,5192888661278341782817217364893769),(1012,4021673968383801278492),(1014,53329065615377),(1015,9003051565391755378821),(1017,9076843046385531273315),(1019,1139535514053419196),(1027,1040457422434017319),(1028,26391030702085),(1033,131951194325124),(1037,1085473625417711668),(1038,1085494518890438832),(1041,1062977070777794597),(1042,6571780516258744250361220679401476),(1055,1085494518890438849),(1057,72846267147483433465618457),(1066,6510272597),(1069,132506252411087),(1070,77380476935391137280688303),(1074,106115557081245),(1085,1013428127551529120),(1087,8892362091551219982469),(1088,131957302001805),(1089,8264825944947502260245),(1093,139101174472756),(1094,139104194666711),(1095,1008892086827352149),(1098,8892371097102147199126),(1099,8449622213886123122823),(1102,574474001738252496559116836999),(1104,17614360255194815524008566988963258377),(1109,9334881253798960111668),(1113,69823804979442337566736519),(1116,77378373754327766762922036),(1117,1153048513099817150),(1120,252559717614711136174987091972),(1122,10804731924),(1123,62129655373895),(1124,4612194980715181809705),(1125,8523368657784918974599),(1127,563012082606768179),(1139,671095724884533289),(1141,3910988990995329368068),(1143,454900949786730537),(1145,1085494517548261569),(1146,1049465172316979241),(1147,2150098844208105591415719610859524),(1150,69217939977452939333476404),(1151,77380587588827933520355534),(1154,123709756686490),(1163,56631627382820),(1178,58337681405931764137042065),(1193,14610330271413866733609),(1199,14610384314611207356482),(1203,139101174472878),(1207,46733271146521),(1208,8855121764102300934165),(1210,56629546762262),(1211,382835107532316694),(1212,140753462083795),(1214,1153060609606262836),(1215,4161183766),(1216,5838979125),(1217,999917878962176150),(1219,562979093835128857),(1221,101715093651496),(1222,60480052568134),(1223,139104597057724),(1224,15091224628078475214873),(1225,702645110458195989),(1228,105563586043989),(1229,16980123700),(1230,126456656355462),(1231,1013428127148458119),(1232,977365238222061640),(1235,140752388079727),(1237,1040457422434017446),(1238,56628405936153),(1242,140753461043263),(1243,1139543209829457972),(1244,9002839868169843277876),(1249,2150158272886700134584116373004294),(1250,3557064724),(1251,76473782561643820831342640),(1254,1153058959534121150),(1256,262470492037476332793191841836),(1257,9002857885865813893172),(1258,88860217165247047841144838),(1259,968384434159108228),(1261,463910896545333273),(1262,4026966036),(1263,1153043564827664539),(1264,1022420481855488052),(1267,8560262140434176327816),(1269,37480611392544198384386070),(1270,1153060609002676412),(1271,6308945958),(1272,3355754521),(1273,8412399913481976782872),(1274,2028404386586195586886435954958342),(1275,88520954478676),(1277,72846340947958439605567645),(1280,46733808001044),(1281,1126021967331434643),(1282,8412616123100346884137),(1283,73753035317191153793925269),(1284,139104597409980),(1285,64987179116064012466552977),(1287,7969822186295728988181),(1288,65288783381671362859958405),(1289,1153060609338491102),(1290,900803498021822473),(1291,32039670540121858879045636),(1292,2951807851952473432101),(1294,106115355779217),(1295,4026966052),(1296,8412152194057900466201),(1297,563012082606768164),(1298,9335097462319832735945),(1299,4161183782),(1300,454892702644117542),(1301,54431530385428),(1303,869298640253255708),(1304,1026930679088848965),(1305,9445602264932790042685),(1306,12684009508),(1307,9445818464106941382829),(1308,16845750444),(1309,508960090515251217),(1310,309517050082104426002456453142),(1311,9298059801251318931481),(1312,328801260268757017),(1313,648571678964219977),(1315,4058770141607484596265),(1316,508960089106333704),(1317,46732801245209),(1318,6509764628),(1319,10847365614963398082566),(1320,60480052248614),(1321,563009333827764284),(1322,1108018015457779889),(1323,2535563670948754542750430791057452),(1324,8855405513423243591812),(1325,454910296977907782),(1327,73753035317191154129543332),(1328,382843355278901268),(1329,7379400274594278998037),(1331,382835108740366361),(1332,846763051877277829),(1333,2150190453584585937943940529537028),(1334,7121298997547969544253),(1336,539803519761609985081052635269),(1338,22542136057863),(1339,1153048513301045438),(1340,1153060609338491070),(1341,12819161110),(1342,963856088674517077),(1343,3557081110),(1344,5838544903),(1345,29139205824517),(1347,39881383643390443131807643919503704200),(1348,62870046267194771252543621),(1350,46733271146525),(1351,9298059818841827352626),(1352,563017031214342189),(1354,6912925703),(1355,9445818464106941358256),(1356,328789163828887577),(1358,495452589698629654),(1359,1108018014384038060),(1362,9445818456959444771017),(1364,8523413684433733386406),(1366,8523409190731657134287),(1367,9076811514592278274246),(1369,77380586962747860722294825),(1370,72544072572557683256926340),(1371,132506654875825),(1374,1139511871331786804),(1375,55615199897253658359308340),(1376,9445746397715736240156),(1377,6493974569610265034833),(1378,131407545245776),(1379,131955757547605),(1382,8560320698774203703348),(1383,65289410679057909577621637),(1384,563017031214735420),(1385,9076870067985173766183),(1386,46732801286149),(1387,2292164849161604518157858751168516),(1388,463924642991120452),(1391,1080949679992873045),(1393,9445872511699845120186),(1394,17249050720),(1396,55528894308372),(1403,1139534415212847257),(1408,77380144857962415681773744),(1410,1013428677844189334),(1411,4868313155727798286914064020045970),(1412,77378373727299014991462420),(1413,508966136420106257),(1414,1135012671898640540),(1416,60480052568102),(1417,1013428677844287638),(1421,981902929958609095),(1422,1080943081043664937),(1424,8855504620655411175476),(1425,8892344075503913148573),(1427,1080969473349263401),(1428,9445840983753674440876),(1430,1153056759436238870),(1431,1153060609338540254),(1433,1787965337627713540),(1434,14942340133497879494722),(1435,15053020599039514230850),(1437,9445602261634255134873),(1439,6493974569610130817105),(1440,7047444454062500708488),(1442,508960089106317320),(1444,1126030763626258622),(1446,3800484189480675614761),(1448,9297843628468399939605),(1451,1013429776952729733),(1455,309517048606306346713332465668),(1456,328785314934104086),(1457,7584178224),(1458,76473007717344430653481012),(1459,1044962122311327951),(1461,9445818456959444295825),(1464,69823804902882792161992756),(1465,72544293960492768682025108),(1466,3726625148993387438100),(1468,46731391868947),(1469,70125999554385140944257157),(1470,4160954387),(1472,4161159193),(1473,1153060607727689918),(1474,633901773527669405504108732564),(1476,563012082607079492),(1477,2147688468),(1478,47833453936665),(1479,1153056210285240527),(1480,16912310332),(1481,140754468757692),(1482,2147688456),(1483,32039670445527572657938454),(1485,972895731106570441),(1486,56631627259945),(1488,1085491220153868433),(1489,9445872500154771898583),(1490,131956026753228),(1491,47832111587335),(1492,454892702778163205),(1493,1139545960554700990),(1495,1044962114592628775),(1496,247613700556333164107648778244),(1497,2150158273188931589491075288940550),(1498,307042983687519092713074475052),(1499,53331683303456),(1501,8523395679932775022793),(1503,25390246441303524251942918),(1505,1103503968993730758),(1507,7181475876),(1508,1139543211775811774),(1509,56629546958889),(1512,1135039613288546406),(1513,382828510462550021),(1514,59380540940324),(1515,463924644199129120),(1518,8892375605649107067056),(1519,59380540940356),(1521,6778626084),(1522,9445804949456949657671),(1525,3557007385),(1527,7379346194011798052886),(1528,97314363261008),(1529,2535563669437339004807913134211116),(1530,8781695141208057897161),(1531,17247993968),(1533,1085494518689046718),(1534,1085494518957662409),(1536,360328107062009881),(1537,309517049491862665987245850668),(1541,328785314934104084),(1543,1677885448),(1544,8855410051111422886086),(1547,98536272306184154365149256),(1548,77380144830927622167199917),(1550,53331213230105),(1554,2150175607069564678944537427623940),(1555,1153060606586691772),(1556,999917878961684551),(1558,463918595274121235),(1561,14647097636780345917465),(1562,6912614447),(1563,110620881945344067928195118),(1564,563012082606932016),(1568,47830433693704),(1570,279808000370424893023302664236),(1571,9445746397714998100113),(1572,4169459615997910360143),(1574,8523395679382079217814),(1576,1026926276546273389),(1578,1013428127752855750),(1579,77380476935390587122335950),(1580,139104060186781),(1581,8523395679932774531204),(1582,7564011834922329342097),(1584,106115556941876),(1585,72239811696543703319511174),(1586,68727731560468),(1589,17614360195764927892965315670062546948),(1591,68723033743385),(1592,9076798003793396162695),(1593,10470006881),(1594,120411020517574),(1595,1076486768202145926),(1596,563012083211083824),(1597,119859250946199),(1598,436900845800595473),(1601,138001662746769),(1605,1139536614236217537),(1607,1139545961628442814),(1608,508960090515644448),(1609,797199263834316873),(1610,950370032562618505),(1611,508963389319012425),(1615,68726724976693),(1617,508962289807368260),(1618,62128917241873),(1622,307042983687519092713074475045),(1623,563012082741321796),(1627,77380144848956865694474416),(1628,20771479616315401206964439781539463174),(1630,120410953269398),(1632,436889300727111688),(1633,4161183769),(1634,1153060608667017403),(1636,4899151889),(1637,436878302859436054),(1641,62128917299217),(1642,1130525566757953671),(1643,5838782483),(1644,139103590424767),(1645,1139534415481462938),(1650,17593863946245),(1652,4612194981816908292169),(1653,1044962122311262409),(1655,1153058959735447774),(1656,53881573187643),(1657,65894021054729772913016965),(1658,46731190542358),(1661,574473094674898860917516206212),(1663,9076870068535266394247),(1666,56825417187140972093513861),(1668,1139543212447031489),(1669,122602056712224),(1674,77380144857966262630260912),(1676,1013431975909269661),(1677,51682885287961),(1678,9076798002144061571207),(1679,436889297707253777),(1680,132506655170695),(1681,8254898198),(1682,8302034751047589240992),(1683,67076786634805),(1686,1085489570416959660),(1690,47830433603591),(1693,139103724642493),(1696,15089819494550180372486),(1698,42540367076657264214541907287900389560),(1699,51682885484569),(1702,53332622778385),(1704,88557542911920581306949641),(1705,131957436235919),(1706,77380587615855029379383470),(1708,1153060609606852813),(1710,85771571437601),(1711,454917444139032612),(1713,9224371949235441213587),(1715,1085494519158989001),(1718,1013428127752831126),(1719,9445818456959444689056),(1720,62127776063527),(1724,562979093835259945),(1725,9261373532570748764310),(1726,74357719556396108056346774),(1727,77379554359468630516039833),(1729,4612194980716322660393),(1732,1040455223679312073),(1734,1139541563112169662),(1735,9445872489157440684189),(1736,999917878962077875),(1737,53332622811168),(1738,252559716987521837668862312452),(1742,178283314408939000453610389508),(1743,2028404386586195586886435954900998),(1744,508967237542551600),(1746,262470492037476332790507159556),(1747,53331616145440),(1748,60480052051990),(1749,60480052076566),(1750,12818505781),(1752,454892702778335252),(1754,85765463941141),(1756,67103352950413652806238343),(1757,72241029379841192283472006),(1762,14362869845),(1764,6308945939),(1765,47832916992025),(1767,15053101672080754704428),(1768,563012082606833700),(1769,55531914371117),(1770,70125630574459423940616337),(1774,328789163828871193),(1778,508950742452011053),(1781,807162900397201507375384698886),(1783,8302034751047320445073),(1784,262463237744544753136515039236),(1786,8486204919017993052181),(1788,7584202829),(1789,139104597369025),(1790,56631157776425),(1791,62129789599789),(1793,8302007728899599040646),(1794,32038969428721474224758790),(1795,51682885386247),(1796,25388475337673277540712452),(1797,252559717614711136174987067396),(1800,55529364168745),(1801,851235858467405865),(1802,454892702778236933),(1805,56628405936150),(1806,6308945990),(1807,463918593932075033),(1810,1139545961829769405),(1811,132506655138011),(1812,1130530513351966886),(1813,1753280),(1814,47833453740057),(1815,1152978135294722073),(1818,6308945982),(1819,633901773527669405504108732437),(1820,463021614547717266309927780396),(1821,238713322386694149),(1822,508963389520404559),(1823,32988905840659),(1831,47830702170120),(1835,2515298598550835377058386100469804),(1836,16912310369),(1840,2292179711394285029385142635282476),(1843,8052379075887457743594241323638805),(1845,9335133491666540486862),(1846,77378373754333815016521885),(1847,77379554359468630516023453),(1848,67705159069679699609854000),(1852,1013422626637553797),(1854,139104396026044),(1855,76473561025074554004021396),(1859,3726625148993387438105),(1860,609133602644441523648273203334),(1862,4612194980716322824252),(1864,1139545961024725214),(1866,3136275284443231625238),(1868,436895896656093206),(1869,9076811514592278274198),(1871,8892375605650248040624),(1872,923325895078477957),(1881,77378373754329416970010781),(1896,8265109703064537825376),(1897,1013428677844287623),(1898,382828509992763397),(1899,15436791910),(1900,16913186940),(1905,56629546786838),(1911,9298127371192272715900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080911 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7c278c5a310e1 0xb4446d89230ab3 0x10d42598a790d46 0x10a407a87e5092a) (w 0x1c7404b85790a1e 0xbf42e9800f0d1a 0x84409f8104812f 0xb446d5825f0086)) (q (w 0x1b7c37386a305ce 0x32b207ac26d047e 0x17dc239891715b2 0x27b4709849e820b) (w 0x127e17a88d9063a 0xb74009868d067e 0x251a19fc2fd0d5a 0x28c45ef44b384da))) (q (q (w 0x217425885190d06 0x1fec1c683a30026 0x2a3410d806b10c2 0x1d141c38a1f13ba) (w 0x233401c871d0e52 0xbf446c833f11b6 0x2b8c1bf8590867f 0x4c29e85d31706)) (q (w 0x1c74394833f0d1a 0x171219fc60d05fa 0x1a2c67d450f844a 0x174c65e8d2d0092) (w 0x4400589d70026 0x1882008c6cf0d9a 0x1af228cc6891a2a 0xb740e5455b9442)))) (q (q (q (w 0x28fa2b1c6ad11e6 0x7042de459188c2 0x2dd430788ef054e 0x19044a7875d042e) (w 0x72c48d84b1152e 0x2fec38385d517fa 0x2adc18e8907139a 0x16f676c86ad05ba)) (q (w 0xedc30784bb1b9d 0x289c08780fb047a 0x1d7448d821716ea 0x9440e88341129e) (w 0xf0c2e283cb0536 0xa4448386ad0b7a 0x1e441b423d9db2 0x1b8c107852104c2))) (q (q (w 0x2a434485191236 0x1bdc38385d50396 0x295416e87570eb6 0x9cc07a40798e3a) (w 0xfdc48d86d70db2 0x7c443280d70d12 0x168c65e88790396 0x18b431886ed086a)) (q (w 0x1e435186b50d66 0x253c1e18e1b0256 0x255c11f87c3144e 0x25741488859047a) (w 0xd1206bced90e3a 0x3d61af822f0a1e 0xfec31981790501 0xd941818cbd0b1e))))) (q (q (q (q (w 0x8e44bf8ab30256 0x64c35c83c3144e 0x174c16e8d3b1706 0x2534016871d06c2) (w 0xfd40f88ade82f3 0x2acc1b283ad0b8a 0xebc56f41cb805a 0x25340bc8ba50396)) (q (w 0xf341bd874282f3 0x8f611f8a508397 0x234a128c13111b1 0x12fc66242738262) (w 0x2e8c2f4800f15c6 0xcec2bb8af7156a 0xdee2e7871d0f0a 0x17643b887c10ae5))) (q (q (w 0x2c0488c62879b 0xfd628e879a8123 0x137434583070dcd 0x13dc42d83f4860f) (w 0x12aa1fac57707fa 0x2e5225dc87f112e 0xb4a26ec07b03b2 0xb4e3568e9f146e)) (q (w 0x2162013c0270145 0x2532051c957062e 0x18443ac44f79d0e 0xe4e1af83928a33) (w 0x297a2c7c20105d9 0x2e9435c8299044e 0x22ec3ad86f70e62 0xfca2e3c5fb0eb2)))) (q (q (q (w 0x1ae414c87a10606 0xd7c3ac875b0e62 0x179610088b88bc3 0x2e922f6c135172d) (w 0x35fa295ca770a56 0x4c25545f386ca 0x35ba007c00f002a 0x153c427401383f2)) (q (w 0x1a8c21a804d131a 0xb7465e8dbb0daa 0x562e785cb1646 0xddc3ac872f001d) (w 0x21c2026c71d0b9e 0x153e4ab885118de 0x4ac2e5c9791ad9 0x8f41ad84350d46))) (q (q (w 0x17f62e7823f08f2 0x20ba300c1f91d65 0x38e489885101c6 0x2f7454b8513001d) (w 0x1ab47138509061e 0x18fc02a8d6c8c0b 0x1ab44bc871b0872 0x10e62e78cef0e0e)) (q (w 0x3c28e86910dc5 0x184621c84570c1f 0x17c42bf84570871 0xad4385834707ae) (w 0x17445c786e319de 0xf2c01686ad0a26 0x10e630783a50616 0x19a2289c5af1071)))))) (q (q (q (q (q (w 0x332441b43318662 0x94c1eb827a8aff 0xea415a8011009a 0x32dc41f85cf1a5a) (w 0xc3c37286b5041a 0x1202008c2410a46 0xd6a026c71d0b9e 0xaac3518d1b136a)) (q (w 0x33c21580c68557 0x1a8c6a986c905ce 0x1d1c1d188608753 0x89c30d43a38b46) (w 0x12aa1ebc7150d2a 0xa0a044c089012a 0x214215ac2af056a 0x244c491842b89da))) (q (q (w 0x3a64420448191f2 0x13b442045d191a6 0x24522f8c8d311a2 0x13b435e460f8cda) (w 0xeea309c9071236 0x2d121ddc0fb0a8e 0x18861db85db003a 0x27144f58145027e)) (q (w 0x168c59b83bb13ba 0xc7405785931b4e 0x1a9424d46278a02 0x164c2cf83bb1bfe) (w 0x2bc0e283c514d6 0x277407d80f90a02 0x136e35284da8c63 0x70c0e38d41166e)))) (q (q (q (w 0x2774318897f0082 0x3792318c501015e 0xf1c1454633853e 0x188459b4635878a) (w 0xeec53046218b26 0x136c59b85db0c42 0x70c0e3813f0b26 0x18cc31a897f0082)) (q (w 0x2bc31381dd0c62 0x234447081c38a02 0x183c39a88d311b6 0x12a423841c78d82) (w 0x27142a4801d0a6a 0xeee057810f0046 0x23620e3c1c711ad 0x22ac338808308e6))) (q (q (w 0x168c3ec88610e8e 0x11c639487171316 0x236c23885a100d1 0x235c0e388d311a2) (w 0x1e5c0d1879e838f 0x11c627688568347 0x17c2254c4d31319 0x71e0e380af11ba)) (q (w 0x1c2466a8c770ad1 0x136e38e87590eb6 0xf7a0e3c1c711ad 0x1f3c57187130742) (w 0xbd400785d30a7a 0x1ca417e87170ec2 0xbd400743a18e3a 0xf7e3b082fd0702))))) (q (q (q (q (w 0x184a29ac5a110b1 0x161c25145db92ba 0x4ac6148cc08947 0x31f468f80770b72) (w 0xe8400680ec80ef 0xe0465e8581029e 0x12c4208879b086a 0x28c446c8593020a)) (q (w 0x1cd43b082fd0c1a 0x38ac46681c70d7e 0x13fc46888d311b6 0x16bc430400d91a6) (w 0x3600688d6820b 0x71e0cf86bb0395 0x1d8c7488d590511 0x71c44641cb8e52))) (q (q (w 0x1d8c3948e6b0676 0x2cba0e3c5770b9e 0x1c742bb8763033e 0x3471588e30b9e) (w 0x914265859c833f 0x4ac73c8a7f174a 0x3ec6dc817f0a76 0x55407c89dd01de)) (q (w 0x1e7a144c0890aee 0x8c1108c450cb2 0x15244e285990e76 0x2c4c0bf853101de) (w 0x2246748577015e 0xe2c1c785ab032e 0x1ac11089c482ff 0x643c087b30f3e)))) (q (q (q (w 0x25fc29d82c7048a 0x5fc095814f14fe 0x1014144838f0716 0x33a42d585af10c2) (w 0x23842e7819707fa 0x67c46e8e2b11b6 0x35b20bfc00d015e 0x67e09585490a62)) (q (w 0x39ac44684e10bdd 0x942144c5cf0ec6 0x14a40e5867108e6 0x76403841cb8e3a) (w 0x16b42cd85ef0936 0x132c27081cb10c2 0x43b18e6b111a 0x236c2e788dd015e))) (q (q (w 0x2a4464b831080e3 0xcd419c86eb0dde 0x16ac05780f90b32 0x72e39d84c681f3) (w 0x1dd42318a2b0c59 0x311425a86c50582 0x72c2cc873b1806 0x16ac18f80f9071e)) (q (w 0x41c03888e319d2 0x38ac46d88e11082 0x340bf80af11ba 0x71c034407191a2) (w 0x5fe3b185be81f3 0x36e40c380950a75 0x262c2bb811f03e6 0x2e404280c6812b))))))) (q (q (q (q (q (q (w 0x6ce3e8811b0366 0x33c05680bb1749 0x14545d240bb808e 0xa6205dc0bb0a3e) (w 0x11c06780ab0172 0x129c1b083310bc6 0x2e638e80850176 0x14f422e8d631d11)) (q (w 0x1c7425384a10e5e 0x3ac2c185ee838f 0x6dc28f853b01ca 0x3ae007845d1d42) (w 0x2ec398819102ed 0x2140fb81b30172 0x138406441b38236 0x2d240d58d5308be))) (q (q (w 0x1f4414c8a3902ee 0x2140d9830505f6 0x21608d85cf03ee 0x311460184f30d91) (w 0x2bc2cc87351722 0x25408241b38b56 0x173c420819701f2 0x1e043dd81b2836f)) (q (w 0x71c35d80ea8367 0xbec39080b91692 0xa6c33d82990e7a 0x7dc04285170366) (w 0x33241e283c71042 0x55438e85cf11ba 0x16bc43087190106 0x11fc4718ce911b2)))) (q (q (q (w 0xf0c0db88e111b6 0x1cf433d81b28173 0xd6c69183230486 0x2e466481351702) (w 0x23740db847f11c6 0x12a05cc8db11c2 0x236476980830e32 0x3e40368abf0a76)) (q (w 0x210421081970aee 0x12e05c838711c2 0xd34351870b1691 0x218414f80850d8e) (w 0x208467a810b0fd2 0x23746648135078e 0x236438c80830b9e 0x236c23f88e319d2))) (q (q (w 0xf0c025838711c2 0x1522042c0b906de 0x3bc392863308ce 0x1bc4121834d0216) (w 0x2e041b8835b0636 0x16bc0428387026a 0x33a446c80830e32 0x2e4025847f11c6)) (q (w 0x237471588db11c2 0x234c4688071001a 0x1d9c34787448097 0xa641bf8cda80e3) (w 0xb8c03886b5001e 0x1c619d888d05fa 0x12a042c379001d 0x2e60068e2b07ea))))) (q (q (q (q (w 0x208467a8ba110c1 0x21044688cc9026a 0x234c71585cf0172 0xdca006c00d0096) (w 0xebc0f8804b8606 0x2e63b283650916 0x21b443b88730385 0x3e611c827a81d7)) (q (w 0x171432a8a270606 0x1c745d583e30786 0x10520d9c02d06ca 0x17542d18d4519b2) (w 0x27141c3820f0366 0x1c74075810d151a 0x1ca43b2802d06ca 0xd448740eb8172))) (q (q (w 0x3ae00680b901d6 0x244c43881dd0c4d 0x3ac49e895512a2 0x3ae006802d0172) (w 0x25744ab81c31235 0xb4075894512c2 0x9144ba40eb801a 0x602086c43f028a)) (q (w 0x277407d806b1972 0x2c2a0a2c31d0b32 0xb9c186882d0e76 0x6062d5893f028a) (w 0xfbc0dbc1cb1805 0xe2c0c083f10786 0x24fc0a28387071e 0x2bc1b285ab0b42)))) (q (q (q (w 0x250a0c0c02d021a 0x7b40c041c78b42 0x6062d781c70b42 0x24f20e3c5a1121d) (w 0x71c0c081ed8b42 0x11c2075c00d01d6 0x606057860f0386 0x4d45258cf513d5)) (q (w 0x60449f884d12de 0x183c2764181863a 0x7dc4cd894483ef 0x60605781810522) (w 0x4d4433897712f9 0x168c0f087650e52 0x604487891b108e 0x9464cd86128303))) (q (q (w 0x24f44a8842b1225 0x3ac00680af0302 0x72c1e38bf28303 0x25bc661831f071e) (w 0x250c42688830b56 0x71c05785a1127e 0x31842b883468397 0x20c38c886d03ea)) (q (w 0x332449d8cf5105a 0x250c4268ce9026a 0x72c0e3835f0b42 0x24f44a88480838f) (w 0x340758181038e 0x21e4306886e81d7 0x369c5da84730b46 0x76414d85930b3e)))))) (q (q (q (q (q (w 0x1afc1f983fb0b8a 0x2a3443c41818ed2 0x6040e3c3870282 0x25120c0c4f1006a) (w 0xfcc2e281810406 0x2cec057802d038e 0x3ac3b4830f06ca 0x30c2d08181801a)) (q (w 0x3ac3b481810e6a 0x1f7c39b4181801a 0xbf4306800f109e 0x71e1c2876910b2) (w 0xe040e383df0bb5 0x211c1c283de838f 0x16042d081c71236 0x72e00680eb0302))) (q (q (w 0xf7c73e839d1275 0x243c42680c30282 0x6042c081cb127a 0x3ae00680eb0ed2) (w 0xfea0c0c3030b89 0x1dac0fc8c610096 0x2bc0d1404b86be 0x68e525896f063a)) (q (w 0x68c54181a10775 0x25745a8839d0343 0x163c2bf41cb90b2 0x255c42c81cb06be) (w 0x4c43b581a912c2 0x1cc418183368397 0x6da160c75907ee 0xb041e18a270486)))) (q (q (q (w 0x5141c3838f0716 0x214c42880af021a 0x20e40fc88570b56 0x330a0a2c5af0ed6) (w 0xb8e16081b78786 0x25bc0838387118a 0x5163b5814505f7 0x72c0a2804b0a25)) (q (w 0x3ac38e85cf0352 0x16bc1d94305801a 0xd7c025858f060a 0x173c38e81cb028a) (w 0x34075876b0352 0xe1c0fc82e2828b 0x4c418e896f151e 0xf3c41341cb8ed6))) (q (q (w 0xd7c025858f14c6 0x6a40a288470396 0x173c006876b0e3a 0x504038414581d6) (w 0x8e400a80848397 0xf0c4bf8a270256 0x20e40fc80130c02 0x1dac42888590b5e)) (q (w 0x173c696828d061e 0x1c7417d81a90396 0x3ac0a285cf0ed6 0x9c13c4015801a) (w 0xfcc07a8125133a 0x12c1d282250b1e 0xc3c3b5802d06be 0x5146968015001a))))) (q (q (q (q (w 0x5600680eb0b9e 0xac427386fb02d9 0x23fc59785c50552 0x16e43ac81b31426) (w 0x2e443481dd1922 0x24a438e87650e52 0xd9400a890b123e 0x1a8c5a44027801a)) (q (w 0xbe46d08a39010b 0x3ae1f882e70606 0x2d1400e801b1389 0x22413c401d8046) (w 0x382453f80d30472 0x287c4ee820f0586 0xd940aa838707ce 0x382418f87b2824b))) (q (q (w 0xa6c09f82430efa 0xf0c2e2897f144e 0xc342dc8a42828b 0x4940a283f101d6) (w 0x24940ce81f1021a 0x24ac1b2815511d2 0x24a4006801d004e 0x544858923123e)) (q (w 0xbe40a28e6c81d7 0x7c4075848b021a 0x24ac00e872b033a 0x340aa8365004e) (w 0x242c48f88e9124a 0x9e00a89291246 0x32441e185b91755 0x3ae38e81e11702)))) (q (q (q (w 0x369c2d280f31849 0x784526810d1922 0x1cec7304125803a 0x15a20a2c5950b4a) (w 0x494495416d8e12 0x9c424831d01d6 0x23a4492800d1252 0x54491890b123e)) (q (w 0x50410187be804f 0x42407b8da481d7 0x3ac495852d0b2a 0x7740868da70b4e) (w 0x24941b2848b10d2 0x3ae3b4830f11d2 0x136c1cc85d5001d 0x5841e18db500ba))) (q (q (w 0x4d45c08a4d1052 0x21241c081e11992 0x1da418e80eb0b02 0x242c491800d004e) (w 0xd1a013c015123e 0x14c1128bc31b22 0xfc417685c50e9e 0xc341af8c6103ea)) (q (w 0x266c03b88290e56 0xb42c0891f1092 0x54485800d004e 0xe1c56889f4804f) (w 0xf0c59682c11522 0xc746618135021a 0x24a4637886903f2 0x173c3b588e90e3a)))))))) (q (q (q (q (q (q (q (w 0x1802029c2731256 0xa346378869036e 0x2124029830f1a5a 0x1dac48589230352) (w 0x9c139892b0b9e 0x20a2029c015001a 0xd7c424858f1992 0x9c3b58053005a)) (q (w 0x5600680151216 0x15a013c1f11421 0x1de1b280538266 0x41c1ce80b30345) (w 0x24cc00e80771096 0x24b449b8931121a 0x1de00a800d0002 0x1afc059c0010149))) (q (q (w 0x387203bc01500ee 0x2474485843b0336 0x1de00a80771246 0xc0c17c85c51cdd) (w 0x3ae1b2876b1676 0x16c42ce8cb9098d 0x14b41c8810901ee 0x2a5418e80eb098a)) (q (w 0x24ac474892502aa 0x43605e800104e6 0x434092ce2f1091 0x242c21d876b1252) (w 0x17ca086c0bd0002 0xc3c092876b1b5a 0x4485843b021a 0x1dc3b580bd1dae)))) (q (q (q (w 0x212a03bc015001a 0x243449988ed09da 0xb400a8001125a 0x2282086c00d00ee) (w 0x66423a846f096e 0x100a092c43b0a02 0x16ec2ab812509b2 0x38b41218a9d185a)) (q (w 0x247c424843b027a 0x24944748923123a 0xb400a810d1216 0x582086c00d00ee) (w 0xb8415d813d03ca 0x426288490b1e 0x4343b580bd0096 0x5403b802d06be))) (q (q (w 0xd8c29c400d801a 0x562bc8acf01ba 0xbf41c684d7001d 0x282203bc7290ec2) (w 0x175437d8ba50232 0x275c06ec56b0ade 0x45c08e81b101d2 0x4362bc871d02ca)) (q (w 0x2d244e886a31bfd 0xf0c1e383c50233 0x4340c1812b12fe 0x141c2d088e30e52) (w 0x167c2c985b90b86 0x237447082671042 0x540f780af0af2 0x275c1c380dc821b))))) (q (q (q (q (w 0x45c08e89dd01d2 0x15e438e80ef02ce 0x1a8c5f8809081bb 0x159c05f8b4909de) (w 0x9dc6ea40918896 0x31d45d28a710a22 0x284053833d0122 0x53433787290af2)) (q (w 0x168406e88e28123 0x16e42e1811881bb 0x141c66985930b3e 0x3439480911042) (w 0x13fc47088dd015e 0x12ac1e183c7078a 0x19bc095814d12fe 0x28408680dd052e))) (q (q (w 0x151c48b4091801a 0x83c11689c511b2 0x69c0588429006e 0x114c58d86fb0a7e) (w 0x16e42b5856d0b42 0x5cc07488e104ce 0x15e438e809102d6 0x236c00680a1021a)) (q (w 0x1da048c8d71332 0x12b203bc4ff0e3a 0x183407681d3012e 0x16bc4718bf7067e) (w 0x1afc006807710c2 0x2eda03bc8d70122 0x7c599409189ea 0x2442cf81630fba)))) (q (q (q (w 0x2bc2e881e10b26 0x88200fc841020e 0x1e7c59b84d90952 0x4e438083b71476) (w 0x574541803b025e 0xa8c08380af02c6 0x9e201dc96f1496 0x11ec46b40978472)) (q (w 0x2a9203bc0770163 0x14dc06d40dd8ece 0x275c0c4801914d6 0x3a6c55789050256) (w 0x1c7443d8ba50a7a 0xc7c1c7831d0aea 0x349446e88cd13ba 0x1ba2076c5cf0aea))) (q (q (w 0x2a4433d895f118e 0xf141228a6b00d6 0x4ac4bf8a7f0786 0x3bc07d810f052e) (w 0x238c2d7840501da 0x173c38e88e101be 0x65c46d88dd119a 0x3403b85cf01ba)) (q (w 0x4ac0d6815c81db 0x37bc43d8ba51d36 0x173c2ba8d250e3a 0x16bc430810f918a) (w 0x210408380df11c6 0x173c00680ed01ba 0x1df203bc8d300ee 0x14dc69340b7816e)))))) (q (q (q (q (q (w 0x1de03b8e2a81bb 0x2af40368029080d 0xa64c5811f076a 0x5340ab8229080d) (w 0x25a076c98b029e 0x2f5458882e7041e 0x19843318b631292 0x15e40148998812f)) (q (w 0xa6471871d0286 0xd34122831b13e1 0x339407787dd0efa 0x29342c9809116f2) (w 0x1c5c2cf80af026a 0x237446b85a30fb2 0x45e46b81e10106 0x2bc52685931385))) (q (q (w 0x167c08cc3e517ae 0x23642fb88dd11ae 0x106c6514117822e 0xa40f08116824b) (w 0x168446b88db11c6 0xe8427f402991ae 0x3446b802911c2 0x168476c402980ee)) (q (w 0xa60148e2a822f 0x295a097c0df0019 0x101a099c59909a2 0x65c0908165133e) (w 0xadc18c82788243 0x11dc586803704a6 0x5c02c822900da 0x11f40a780ed0bce)))) (q (q (q (w 0x7f409083bd0306 0x2840cb83e9012a 0x1c7423088410842 0x4bc00685750b9e) (w 0x8e42db401780ee 0x1a9427c8da90d92 0x17402f877d12be 0x4d45bc8ce502c2)) (q (w 0x238c3158821035a 0x20c27e88dd119a 0x32bc2a3810e806f 0x16bc430803711b2) (w 0x4bc47188db002e 0xa42e780770d7e 0x13ec4704017801a 0x5e0148017001a))) (q (q (w 0x109c24382b50d3d 0x20c27e852f0c36 0x5c71540298e32 0xde639892a802f) (w 0x115200bc01711a5 0x9471e87230b62 0x24945c48a2315a2 0x54a02cc9210bee)) (q (w 0x7c401380151da2 0x562bc83650142 0x1d5c17c82df0501 0x1d943948cd91aaa) (w 0x13f438e872b004f 0x5c00680a106ca 0x1c7400a80270066 0x5c27e83650142))))) (q (q (q (q (w 0x14c3a44027801a 0xd94000802700a7 0x4fc4f54027802e 0x35043be89dd138a) (w 0x17dc24d87dd0f32 0x21bc2c980910aa2 0x17e2d1859f063a 0x61c09580ef1611)) (q (w 0x1d9402f81d9030a 0x25c2bc872b0e6a 0x5c1b2800d0142 0x17141d6800e80bf) (w 0x1d943948d4506c2 0x2a340198b9b070e 0x3fc02f886d0062 0x1c7401380af08c2))) (q (q (w 0x541b280a10af2 0x24f2013c00d002e 0x3400a802709e2 0xd940008053002e) (w 0x6a405e4027802e 0x9e00b80270002 0x29b2018c1e110b1 0x83c1138a1f0b8a)) (q (w 0x356400740338506 0x1d943948c8b06c2 0x3fc01d853480a7 0x17e2e9800e8077) (w 0x14c01d85a10061 0x5c0298e59004e 0x62a01dc00d08c2 0x77c11c882d061a)))) (q (q (q (w 0x3427e8b8b13e2 0x83c00b884d063a 0xec0138883138a 0x1dc02e8c0e80ef) (w 0x9c01d8883109a 0xec0f689568077 0x305a01dc01700a6 0x16e43ee8a130faa)) (q (w 0x78c66980910b26 0x2e9404f84e280ef 0xf241e580ab1b1e 0xc340fa83f70b8a) (w 0x1da04ac3af0eca 0x213c40b85f7024a 0xd8404a838510a6 0x152c23080ff0eca))) (q (q (w 0xe1429a40778e3a 0xe14428407780ee 0x4d44f5407780ee 0x1a946244095927e) (w 0x2541c586731806 0x27143018dd30d4e 0x220c426893b13ba 0x67403b893f127a)) (q (w 0x1de18e846101fe 0x293404bc5a31071 0x43e01380ed9326 0x43c4368beb1099) (w 0x3400b803b00ee 0x212a01dc027015e 0x9c0008077870a 0x4496410f8076))))))) (q (q (q (q (q (q (w 0xee01d810f0243 0x574087c51310b1 0x11f43848b130256 0xf440ec81f91326) (w 0x1c7414985cf0aea 0xec3b58001017a 0x9e00b800d004e 0x1e8a01dc30d1269)) (q (w 0x2e6c60840bd9116 0xa4388842713ae 0x274c1a3852f159a 0x13f41af8c6113c2) (w 0xa0a097c7190106 0x21b20a0c30d013e 0x2f4097872b02e2 0x4be00b8027001a))) (q (q (w 0x4620a9c5a10521 0x253c2fb81250062 0xea08cc95712ba 0x462092c2250b8a) (w 0x3fc0a9802d0b42 0x5c013800d08c2 0xc940df80da8233 0xe40ef85431b3a)) (q (w 0x3bc08d815d02be 0xd7c6308345026a 0x83c447802d109a 0x2e24339841f0c12) (w 0x24f44a2893b0bee 0x3fc097899b0232 0x5c013800d08c2 0x8d42f44039815e)))) (q (q (q (w 0x1dac2e7857506c2 0x5c0068039025f 0x31844c78ed88073 0x42d1886b0b42) (w 0xe409080270e32 0x5c01c86e1002e 0x4844cd811882a7 0x9c01c81530dc2)) (q (w 0x208c50f4027802e 0x2e941c384270d26 0x1d9464587a306c2 0x27c404887a68073) (w 0x27c0fa80328233 0x1b1a019c4fd061a 0x1cec6358c45186a 0x157c1998103071e))) (q (q (w 0x54e18e89c50642 0x17742838a830271 0x277418f838f028a 0xc740f581188273) (w 0x27c1ed818a8233 0x3cc08c8829061a 0x54c10781390206 0x23a449285950b4a)) (q (w 0x13f401c892b063a 0x34230801701fe 0x5442480271246 0x247c27e80390e56) (w 0xe60068017004e 0x45600b87150229 0xd940198ca51051 0x34230801701fe))))) (q (q (q (q (w 0xe5c4244119804e 0x249408a892b0232 0x4560068461004e 0x287c17c820f0505) (w 0xd944c7838712ce 0x4f466541198142 0x1cac38a81191092 0xe448e811510d2)) (q (w 0x247c00684fd002e 0x2ccc05b4039804e 0x2de0f580910fba 0x3ac0c387d310d1) (w 0x2841b2857b03fe 0x5c01382731256 0x37e42d94115801a 0xd6422086290946))) (q (q (w 0x247409e8e2f01a2 0x261c43481f907a2 0x249418e81151092 0x118407f892311d2) (w 0x24ac3b585d9001a 0x9c00b803904e6 0x16542d284548073 0x24ac71e8b890046)) (q (w 0x249400a80b9123a 0xe449085f7123e 0x34230801701fe 0x1df200ac0271246) (w 0x27443ee83891c7e 0x77404885a70b2e 0x3854702821b01a3 0x1a9c3cc801510d2)))) (q (q (q (w 0x3fc4748925063a 0x24842fb800d08c2 0x9c48f89230072 0x12f45264015802e) (w 0x86c10e831d1702 0xc7435387990972 0x24842fb88e9124a 0x247c00a88490072)) (q (w 0x34230801701fe 0x372200ac0271246 0x2df41e8891d03aa 0x21a463581f901e6) (w 0x31bc0118c9f0d4e 0x4543968bdf1092 0x17dc4748925063a 0x24ac339876b1246))) (q (q (w 0xe4490801504e6 0x118400b80ff004e 0x19cc4954015801a 0x20c490899b17aa) (w 0x3423080ff041e 0x5c00a80271246 0xd140778a4c8073 0xb4424835f18c2)) (q (w 0x247c01c8271022b 0xe600b8027002a 0x66c0f08d930319 0x1e8208cc91f124a) (w 0x55c1a2808b0492 0x22e1af84fd0106 0x17404581a500b1 0x4f4311816101de)))))) (q (q (q (q (q (w 0x20a40f2812f123a 0x9cc2c788691256 0x248c01c876b0096 0xd7c006846101fe) (w 0x5c00a802d1092 0x174c54f4015804e 0xa0c1a9861c804f 0x14f469682270d16)) (q (w 0x834054800f0ba6 0x1c743b48241061e 0x3a42418cbc8073 0x8e4095800f0502) (w 0x1714513897f1832 0x8344fd83f30786 0xe43b48241061e 0x271450783588073))) (q (q (w 0xa0c140820f0472 0x16618e80a10af2 0xe402c80971099 0xe0a01cc30f0482) (w 0x1d6418383c30f82 0x3c2e9872f1a5a 0x904187820d0152 0x9a045c71d0ed2)) (q (w 0x1c743ef800f0406 0x213404b8535004f 0xc3c106803906ca 0x543b4800d0482) (w 0x5435f80b3002e 0x9ec04682528073 0xc3c12083d90506 0xe1415f8094812f)))) (q (q (q (w 0x271418e8769033a 0x2ce4b78387020e 0x2cc1c287b510d9 0x2ce01c8017002a) (w 0x29429986670101 0x2bc01c81070166 0xf4201cc0150d7e 0xe437080118022)) (q (w 0x5c00a8769001a 0x9041b280588073 0x5c00a830f001a 0x17dc2498c6a80b3) (w 0x248416383c51256 0x22c6618359004e 0x57400d8db501e6 0x212409a81e102c2))) (q (q (w 0x904187820d00b2 0x5c00a8769001a 0xc7449188e9124a 0x150202cc039123e) (w 0x2841b282810336 0x22e08c88488103 0x90402c891d0102 0x5c00a830f001a)) (q (w 0x21a202cc0391246 0x372c63783c30c02 0x247435a87731092 0x9cc00886e51256) (w 0x3412080590a46 0x5c00a8769061e 0x143c04b40118072 0xd7c3b4830f045e))))) (q (q (q (q (w 0x2c0429382048073 0x1e8435a86a10dca 0x222c01687691036 0xd7c01c83a518c2) (w 0x540088241061e 0x2342006c00d002e 0x36a008c7930c4e 0x1dec07d8537027e)) (q (w 0x78c01f807d0f16 0x14042348b45037e 0x444688a310776 0x16844708793063a) (w 0x235c26f80118b46 0x11641724015815e 0x5e02886390c76 0x208401cc09b150d))) (q (q (w 0x189c0ee81e310c2 0xfe30788d10b42 0x1ca438a824b0745 0x1a8c47186710c72) (w 0x14046d085a10d96 0x5c01f82e711a2 0x542fd8b670e36 0x444708841001a)) (q (w 0x1532008c8d7015e 0x5540584015826a 0x187a008ce2b0022 0x2c4c07486fb085a) (w 0x1663b1837a807f 0x47431d878d0009 0x29fc43084050472 0xfc471812b0b5e)))) (q (q (q (w 0x2ad402c8089045a 0x173c38d81970aee 0x162fd84df16ce 0xf4012819f0a99) (w 0x2104033810714ce 0x2bc31285ff000a 0x12bc1e64005863a 0xcec02c83c31082)) (q (w 0x23640b788e30ec6 0x173c46888e1000a 0x38ac008800d0e36 0x102411687ee800b) (w 0x3c14c853d0656 0x1434512871507ae 0x26ac125824d0bf6 0xe9c4f38ba48023))) (q (q (w 0x1434050857918ea 0x7c46b402588a2 0x1401288dd11c2 0x215446a403f801a) (w 0x102a01fc03f11ae 0x2c145bd853f113a 0x15d46c484510f22 0x143401f8e2b00cf)) (q (w 0x13fa002c00d000a 0x1e6a01fc0050c1a 0x2fdc17e849f05ba 0x1f635686bf11c6) (w 0x1446b803f0b42 0x3a01fce2b001a 0x1c1c1698b670a3a 0x389c3b385cf19de))))))))) (q (q (q (q (q (q (q (q (w 0xfc04bce2b0113 0x1600680050a12 0x1d7c2ae85670309 0xfc4181826b1472) (w 0x18dc125886506ca 0xfe0f8871b0c72 0x36341f986a31925 0xfc2058c7651a76)) (q (w 0x287c1c3872b03e2 0x2ce1b28279041e 0x135433a86771c71 0x368436582990596) (w 0x2cc173830305f2 0x11a42c98b4500ba 0x1404058894f0eba 0x141b280af001a))) (q (q (w 0x742808ad68167 0x1e140bc40db815e 0x189a074cbf712c2 0xc741ac8a27038a) (w 0x137c05982390233 0x4fc06d412f801a 0xf0c513804112fe 0x1894074812f01b7)) (q (w 0x183c00684df000a 0xd605c8034825f 0x4be002812f1236 0x16e41fb81d91921) (w 0x34ec0588bab04ee 0x293209cc71b0eca 0x4e20a2c53516a2 0x4e6312814501b6)))) (q (q (q (w 0x54e42b89711499 0x54c09c8385108d 0x4be002800d025e 0x2c631280db0161) (w 0x1cac41b830d0071 0x183c00b862703c6 0x4bc38d85fb16ce 0x3400283650162)) (q (w 0x2cc0c082808073 0x2d1402e81190472 0x183c05880390eba 0x141b2812f001a) (w 0x258405c8ade8073 0x37ea01cc0050072 0x1f9c5d540b18e2a 0x2ce3b2871b1b1a))) (q (q (w 0x343128d3b01b6 0x54c01c8145000a 0xd442340398072 0x1401c891b070a) (w 0xc0c11380f8806b 0xe61e185c5144e 0x159201ac5a10069 0xb9c73840db8eca)) (q (w 0x1ae443283f10076 0x7c41b2803f0d46 0x137c01c84df0bf6 0x5401e403986ca) (w 0x5bc49d8039109a 0x36c4a285af10da 0x2bc01a8943121e 0x140068625063a))))) (q (q (q (q (w 0x7d41c28816802b 0x141c17383c307ee 0x8e436286c706aa 0x19c45fa863b0d46) (w 0x114438d8c591726 0x1d9418e846101fe 0x14340a28d3b01da 0x3400a8025000a)) (q (w 0x2fac04a40358b42 0xf6c4d54039863a 0x150c693403d863a 0x24ec3018b8918ca) (w 0x25bc4e28039007a 0x3fc01a884d1106 0x3400a8461004a 0x2e453e4015800a))) (q (q (w 0x476c892d00ee 0xcba01ac015000a 0x215418e805703e2 0xe639a83650e92) (w 0x213444182471259 0x5401a80390b42 0x56002800d0c4a 0x1da416e826f001d)) (q (w 0x342408b80358d5a 0x1ab42848113152e 0x3400a830f0ed2 0x293c0ba4015800a) (w 0x285c3bd84f30f52 0x15245d485370826 0x257418e875d129e 0x17fc0d040399236)))) (q (q (q (w 0x257448d83b90072 0x1434033403992c2 0x21645a88038807b 0x211c0b7884e8073) (w 0x137c17d803f90ae 0x173c05781310072 0x189438d876b0c0a 0x5437081a9007a)) (q (w 0x367a02bc00d000a 0x13bc09f8d710782 0x289c020897f0536 0x171c1e185c51a32) (w 0xfc0b785fb16ce 0x215c087884710a6 0x2bc0988039063a 0x1dac30285cf0352))) (q (q (w 0x173c17d86250e36 0x1b8401e871b0ed6 0x15c0068005002a 0x9a44598408800b) (w 0x1b42858327044a 0x47c1ea8abd1156 0x33fa00ac98b076a 0x89420482990d72)) (q (w 0x22ac036850b064e 0xed408f83d5157a 0x4201cc98b0e36 0x143438d85fb19d6) (w 0x5c27780ca8023 0x19c444086c50d8e 0x2fd467586a31412 0xed438b850d0e36)))))) (q (q (q (q (q (w 0x3a00bc011013e 0xbf43b082f505ba 0x1a400a8998807f 0x5646b800d000a) (w 0x3400280391331 0x14034801511ae 0x50c27688d0802b 0x5446b80af11ba)) (q (w 0x9340c54039800a 0x1a741578151044a 0x28242e983831406 0x1434288851b174a) (w 0x27c1da87170e52 0x10cc107824e80af 0x123c20787f70c16 0x5c38785f500ae))) (q (q (w 0x11442868015013e 0x3401c80110e2e 0x102200bc005076a 0x2da02bc08d0132) (w 0x164c09a8b7919ca 0x5c41081eb0b3e 0x50c46c85a310c2 0x5405788dd11c2)) (q (w 0x3401c8011000a 0x235c2d088e311ae 0x1ab401f88e28023 0x3400880050b42) (w 0x162a008cdc511ae 0x2c4503834518c2 0x17ec26f80830e32 0x14008800d06be)))) (q (q (q (w 0x543c98250802b 0xd1200ac0050022 0x187c50384c31642 0x137c04187190c36) (w 0x5200bc35f0bf6 0x49441b40158b42 0x339407780b7068a 0xc409a8b8b16f2)) (q (w 0x266c2c48a2f10f2 0xb42c985a30b3e 0x50201cc29106be 0x2bc01c406d824a) (w 0x5423080ff000a 0x130c60840158022 0x186c30f802919d6 0x14342fd80830e32))) (q (q (w 0x168400a402988a2 0x142454b8034802b 0xd618787690d5a 0x25143b2888b0b91) (w 0x243c00b893b157e 0xd400a894306be 0x1de00680050022 0x544a28765051d)) (q (w 0x1dc0068011006a 0x31841af806c811b 0x151c2be834480db 0x20b40ef8b8b01de) (w 0x16bc4368c6100da 0x24ec016884d06be 0x143404687350052 0xd400a894300ee))))) (q (q (q (q (w 0x34002801106be 0x2942d08038802b 0x1400880af0002 0xca402b4011802a) (w 0x130c34f8393056a 0x20c38c861b0c3e 0xa6286835f0bf6 0x4600a80110241)) (q (w 0x562e7871b02fd 0x34002801111c6 0x354426687b08073 0x86010821f0f3e) (w 0xd641e1812b08b5 0x1c2c388823906aa 0xac1a6818b0636 0x1a7c15782b9085e))) (q (q (w 0x186c30f8a070986 0x17ec26f80830e32 0x2afc470402b801a 0xf446c88d11316) (w 0x3744153802080af 0x16ac74685990f0e 0xa5446c8a311082 0xf43c980af0bb2)) (q (w 0xac01e88d100ae 0x173c01e80150072 0x38ac0088005001a 0x8428480968043) (w 0x246a010c011001a 0xae14888371992 0x215c4278abf108d 0x3bc0ec802b1716)))) (q (q (q (w 0xc0c1d280f507f6 0x542f080170b8a 0x18142c785cf007a 0xb41af876b0dc2) (w 0x1c6c00280110042 0x464698005801a 0x289c02087ab13a9 0xf0c2d385970fba)) (q (w 0x140405981dd0122 0x249431280251216 0x34ec494891f11d2 0x3400880b910d2) (w 0x342c5d54017800a 0x20a42e2850703d2 0x1434040830d0606 0x5c48e84191216))) (q (q (w 0x3438d80b910d2 0x440028929123e 0x327c17589d0802f 0x10943398c3902d2) (w 0x1f743e587d50892 0x78c04885a50b2a 0xbca010c01d0a02 0x30e40b486c5058a)) (q (w 0x1ef422484250ce6 0x1f743ed87cb0faa 0x49c01d402b8a02 0x287c077838702fa) (w 0x14413c820f138a 0x26c01584cb150e 0x16542d28829061a 0x249431281f10042))))))) (q (q (q (q (q (q (w 0x5c495836511d2 0x242c48f801d0a96 0x340088929004a 0x5c48f872b000a) (w 0x37246ca4025800a 0x17044f783c7087a 0x23a4312801d1302 0x2efa015c005001a)) (q (w 0x374466b8a7f0296 0x83c11c89c517c6 0xcc0a082811242 0xd946528829061a) (w 0x3428685a910d2 0x14015890b0142 0x5c4958025123a 0x440028929123e))) (q (q (w 0x58407988c08023 0x330c09a89f119ca 0x3431281e1149a 0x4418e884911d2) (w 0x234a008c005123e 0x440028017806a 0x122c01b4025801a 0x234c18787691a12)) (q (w 0x340088509123e 0x381c705402b800a 0x16e408180f314fe 0x994123813d1b96) (w 0x247418e802b1092 0x144748625004a 0x4600680110a12 0x234a012c00504e6)))) (q (q (q (w 0x44002802b8352 0x18c18688288067 0xf1c6ca85f3008a 0x5244c08a7f0786) (w 0x2840c3403591d2 0x42401a890b1342 0x131429680f701de 0x27dc3b5836501d6)) (q (w 0x1894019891d11a6 0x24a400885d9001a 0xce00280251256 0xc343ad86b90c01) (w 0x332466188290786 0x443b58005001a 0x173c01e890b11a6 0x31bc4348011001a))) (q (q (w 0x9449580331092 0x7242ab4025800a 0x365469a804502c2 0x40c0798a7f058e) (w 0x24746e58247027a 0x18940198849004a 0x9600288e9001a 0x943b3860511a5)) (q (w 0x46002800d0022 0x1b1c36282e7167d 0xce4cd88d2804b 0x45201ac0050022) (w 0x2fbc1158c61024a 0xd40f0813506be 0x234c0168849123e 0x374201bc0050022))))) (q (q (q (q (w 0x16542d2820f07fe 0xa4490822b022a 0x2440ae803708c2 0x24a449281e1026a) (w 0xb442480351256 0x247c006801111a6 0x33244854035800a 0xb4424800d007a)) (q (w 0xd43b5858f1052 0x1400888d306be 0x16140d288ce806f 0xa407e89210f5a) (w 0x5840ae8bef1502 0x79401b891d027a 0x21242c788691052 0xd7c3b5804b1256))) (q (q (w 0xd44698273005a 0x23a400686251252 0x5c014c011000a 0x38d200bc005001a) (w 0x99201ac3c30336 0x764277891f1a16 0x212440d8bdd0c0a 0xb41af830f0ed2)) (q (w 0x5c48e850911a6 0x1400680110052 0x10d46bd8758800b 0x386c23c83c30256) (w 0x1252006c71d04da 0x309c04e851b0a4a 0x5e3d288d48023 0x236c46e87350385)))) (q (q (q (w 0x43404e88208053 0x73423d8cd3006f 0xa4468800504aa 0x236c4cc826d1c36) (w 0xa60028001002e 0x71404885931765 0x12c416880430386 0x1754647800f0d46)) (q (w 0x386c00686650786 0x1c7439a823f04da 0x5c3b28361015e 0x14c4a340398002) (w 0x5c01c87651566 0x13840c7403b8002 0x284c292849d0896 0x1d9438e83e311fe))) (q (q (w 0x14c1d78010807b 0x334c0078871105e 0xf42dc85d50b46 0x214401d89130af2) (w 0x1d941b08039070a 0x1400080170052 0x2d34029894c8023 0x444aa88e10ea2)) (q (w 0x460028001002e 0x27446a082111389 0x2442cf8593166e 0x19941e283c7038a) (w 0x2bc11f826d1c36 0x255a014c31d0382 0x1400880290b42 0x1c2421a85b48053)))))) (q (q (q (q (q (w 0xe638e856d0ad6 0x25643a8837d12c1 0x44014890312aa 0x14c4a24011800a) (w 0x24f449f82f68053 0x386c5ce893b0052 0x4449e88d70242 0xbdc70d4011800a)) (q (w 0x238c11f86650053 0x173c00687630ed6 0xe201dc0050022 0x10670d803d8256) (w 0x2c22021c1a911b5 0x153c025c1f9026a 0xda446d81310ed6 0xec0218851020e))) (q (q (w 0x235201dc011000a 0x401d80438dc2 0xdd473540118022 0x134461b403b8ec6) (w 0x15e0f78c5c80a7 0x2862031c06b11ed 0xc744ee83330a8e 0x32f422c840680d7)) (q (w 0x15a036cba51ac6 0x15e25080ad0376 0x954410834f00da 0x31645628a1280ef) (w 0x1ca438d80770eca 0x1d94559886e80ef 0x1400888610162 0x20409580768103)))) (q (q (q (w 0x4fc3be87dd0996 0x18cc145836d06e2 0x164c2cf806b070e 0x4640ec81e30846) (w 0x19b41dd86270a02 0xc740e080af0022 0x38dc5744077800a 0x2c43b281f11222)) (q (w 0x1446888671a76 0x95408688608103 0x32544bf83c31756 0x19f46268bbb0256) (w 0x1c6c03b80810af2 0x1b203bc0050022 0x15c036cba50e5e 0x4fc3be87dd0996))) (q (q (w 0x29a44bf836d1dde 0xe1c31986350516 0x20dc2c9859f00d6 0x140408c81e30846) (w 0x70405783bb0c4e 0x21e40f8895d063a 0x33ca02bc8e30b46 0xe9c55a800f023a)) (q (w 0x11442bc867d18ea 0x238c0f880571236 0x142d1807710f2 0xdc46840578022) (w 0x15a01bc25510c2 0xa3c48740578b42 0x1de46b8ae501b6 0x15143d9820b039d))))) (q (q (q (q (w 0x20e4ee80631a82 0x1ecc10480dd0ef9 0x20e041838b0e72 0xb2c17483c70591) (w 0x20a046c31d0476 0x2bc0e0808d1b06 0x20e18e8d7915aa 0x24fc03bc077128a)) (q (w 0x443128057012b 0x150c2344057800a 0x25e103840d19e2 0xdac6af84350fe5) (w 0x25c2ff821714b6 0x1df43c187f90fba 0xa2c1b8813f0eee 0x8e403585930c66))) (q (q (w 0x118433685010232 0x70456a80af0c4a 0x1ae04685a3063a 0x146c25f8c591031) (w 0x2043b28c27086e 0x3bc23540819a76 0x123433788cb081e 0x2b42288579017e)) (q (w 0x246c0f8809d0a36 0xdc0408879106e 0x1c6c2d18cd300d6 0x12c42dc80050022) (w 0x15c2ea85d3001e 0x4431280950b42 0x1a8c36d4037800a 0x8e422881f50c7e)))) (q (q (q (w 0x1fc4238b93170a 0x85c55980ef01f6 0x2c43b2884f15d2 0x216441c801f1a76) (w 0x7042d185a110a6 0xdc008871b070a 0x7e0028ad5063a 0x7c49f862500ed)) (q (w 0x3a200fc011000a 0x3bc5ba40378162 0xdc3a840578aaa 0x444b0894311c2) (w 0x302c3a84037803e 0xdc4b8885703c2 0x168400f8943000a 0x20a00fc01f1286))) (q (q (w 0x189400288e311ba 0x7c00880590352 0x1c540988a04806f 0x4438d840101be) (w 0x1ae01b8005003e 0x4d44e2832d13d5 0x2d444ae831d12de 0x1ae01b806b10b2)) (q (w 0x2d8c4f8825714cd 0x1ac041831d10a6 0xdc00280110c4a 0x1c5427b8918806f) (w 0x164200885701be 0x6a447040598e36 0x12a035c01f006e 0x21dc1b488e1018a)))))))) (q (q (q (w 0x1ac42b89710b5e 0x176401b805912c2 0x460088005003e 0x45c0028001002e) (w 0x10c0008011125a 0x32f2008c0110002 0x2e946b1849714b2 0x47c0f78e7f0e52)) (q (w 0x1f6438b802d10c2 0x152409f86b0802f 0x1cc23283c311d6 0x83c1d482611692) (w 0x1c441ea834d02f6 0x1c5c0aa80390ae6 0x10d411f871d0c5e 0x7bc08f87290b6a))) (q (q (w 0x36ac1e18084803f 0x2c9a01bc23f06b6 0x83c12f82ef003e 0x1f64430811f069a) (w 0x1c4411f88dd0e2e 0x16d421a871d0ae6 0xe42bc88d10a02 0x236c39480370256)) (w 0x235c2d1802d11ae 0x1f805a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,712789),(1,1085490669927841888),(2,40),(3,262469584605138265085242023954),(4,77380329325404252087566502),(6,9445732883060979310633),(7,14631420108),(8,16106823733),(9,77380144799411770893017245),(10,1139537714418999348),(11,42041703694713205687948129211951513628),(14,508960089106194437),(15,344405636829372145581922042480265846489129),(16,170159960956097680743107696483039455911953),(17,4630945797),(18,48362382970945264964976748),(19,9335137987018555400349),(20,563008234450231337),(21,123709487784020),(22,12953264180),(23,13423386765),(24,1134990677303369761),(25,16979230772),(26,123158120816724),(27,9224371954176464592918),(28,8191327264454120103977),(29,76473413563732299735556256),(30,8191327264450965479447),(31,1139543212849553460),(32,8191327264450965577769),(33,123709420126293),(35,7674638256168252833927),(38,1153045214095024263),(40,13825794191),(41,13503525628093758046254),(43,396188268075284813098009403433),(45,594280132941925871125227274281),(47,122609976590540),(48,33853834113853093121957917),(49,65965089436714193438302656806399295492),(51,1044962122244219081),(52,138548733771828),(54,39881525659876284529472651010858057813),(56,1139543211977138364),(58,7932969240988706570281),(60,348491019297558254594180623303074390548518),(62,8892371100400682008700),(68,1085495069049102551),(69,1008889886327627860),(70,62125964124201),(72,62128917176352),(73,7969916788280344584325),(81,9298194924635114946601),(82,14362214486),(84,9445818459157327061168),(87,67),(93,4868335443787030466444542472159367),(94,139103590424628),(96,130857119236286),(97,77380550699840086723797088),(98,141300197097568),(102,9445840978256116301996),(104,18777495616060240634780689434182467588),(106,2150158272886700134584117446836249),(107,348491019297446811275299050966775706755096),(108,1080943081916391508),(111,1139542662221324489),(112,102266997989525),(113,8486403077404416065558),(115,56628070391816),(127,131954348261448),(130,105563586273365),(133,32038784983802034472189980),(135,1134992878205575192),(136,9335079409983541116980),(137,1085494518823264352),(141,1080950232232017972),(143,86321931657268),(145,1130498624762978356),(148,1153056759436959934),(150,262470492037476332790977060868),(152,16980385985),(153,20771479613851611308985580402705285164),(155,37782843009597785846071321),(157,982950687764323439362969903122),(161,83571205636120),(163,950362887817560116),(182,9261373532570816012486),(187,9224227824150619832372),(201,9445732885267519905964),(202,936861435589394541),(203,123709487784083),(212,123709488111769),(215,62870636581021727692275848),(224,3355779079),(227,328070421398196344169104739667250730672201),(229,1139543211977138369),(232,132506655170726),(243,53332153049113),(251,72542928311403132301623321),(257,139104395731117),(266,262462330865712601427471384582),(268,170159960956060538612809491312212711800856),(273,8892371100950370779329),(280,125905692565556),(281,125905155432500),(282,123709689569481),(283,1026915284114505769),(286,60480052248617),(307,725165861938012254),(310,56629010014249),(313,16980385876),(314,9076829470707073490961),(318,105565532651561),(319,8892371097102214422729),(323,5111771407403464816491738745610373),(324,9335133491666540486816),(328,106111194005528),(329,76473413563732299668332696),(336,463926289976598566),(338,9298244506562213519399),(339,55529901105197),(341,633894816558854335662597021718),(345,636359517689497836690338881669),(350,72846488364282292471103628),(353,25388807397082652425232390),(358,6383294111765480218676),(359,42540285934625242786635494074890788886),(360,60480052314153),(362,4564091863024485741366210504736820),(364,5192923330552499243703862541131924),(366,140753462059223),(378,1153060609002676276),(382,139104395911375),(383,131956362371276),(384,5192905997879057957352965585313817),(393,117658012532788),(394,8855301943827497320489),(395,56629009915929),(399,68723436593172),(403,12550823988),(404,12013690932),(413,139103322169534),(416,8892402627247341117606),(417,77380144794891673154617385),(418,846777896022474804),(419,9002857885867223318580),(420,9002857885867223187508),(421,9002839868168164769829),(422,9002857882567748780084),(424,4990062091780815136696132941717512),(430,463910897015136273),(435,9003042494412235284497),(436,101715026550825),(437,1080992018976014377),(440,4094124054),(443,132506252337342),(446,309517050156031024882537373737),(458,5608368697541545656344),(461,1153045214095073481),(463,103916399468596),(465,626473226745202396469490622549),(466,106115557072948),(467,1040450275608486089),(472,103915459944500),(475,1842008532686258180),(479,73752924452052736723288116),(488,1153045214095024288),(489,950360687451996212),(490,9334881261495541506100),(496,238718270792998917),(497,1139536614706045121),(502,47830702170132),(506,72846267147483441251483801),(508,9445872508950596263988),(510,8486515704233505390745),(515,80273342496853),(517,116008275722372),(526,4095636594410358423596),(536,125357748953220),(539,72544072541028086879649945),(540,2854823457162850215153952901933796577412227124),(545,60452047049508770017386517),(546,12027664488512367419398),(547,12027736546106405347334),(550,1139494275454263349),(551,328785314732777492),(572,1153043557310316585),(578,29140413980717),(584,309517049565537041295142453266),(587,6936696433976565342260),(588,139103254085684),(594,105014568730665),(597,9798992004),(601,8486529149601176789033),(605,72846230253995293899169938),(615,72544330867511510353576126),(621,77379738957528052537032894),(622,88515585318937),(625,7637744768020833730696),(626,277330608027590305685589770265),(628,10201784453),(629,1013429776952729684),(637,132506252402889),(641,436889300593090577),(649,702645113142812696),(652,9445859000900961845273),(661,9445813956658553520318),(679,9298194926836017578037),(684,626470506145459818446455578709),(685,76170738909518935441702953),(688,1008924521548005472),(689,5192920853160931456119690149503100),(693,999917878962077846),(696,477901681466886725111348887574),(709,1135030261869674581),(710,22541666271249),(712,9297717512834621186073),(733,53332421566486),(734,348491019297540912552375603452619893678121),(738,12953575596),(741,77380034118947329306837142),(742,5838954549),(754,77379554359468629777588276),(758,3911092583682565021721),(764,139104396042430),(766,9445746393859861495849),(771,72846562322415717403254985),(774,16980517093),(776,42540184515161070453434489000730935469),(777,76169705891855756247605300),(780,9003096601389707141321),(791,9076798001586788524070),(794,4575269946479180349468),(798,1071984270166769830),(815,77380144655278989489971345),(828,68727060938829),(832,13429734148748914294828),(843,8449626711987856973876),(844,1139543212849610967),(845,1135039063399366828),(862,138546787024920),(897,71939609662750368669941926),(907,16980549684),(908,16443547700),(914,81915294171144),(921,74357940935341591244529842),(941,140753462083774),(952,72544072541023138472525849),(956,797177268970749977),(957,1769950938648330244),(958,1787965337157812228),(959,9445746397715669131292),(961,1823994134176776196),(968,1040455223410835657),(969,125357748215893),(974,68010047270111171421732997),(977,139103590424764),(985,1783483730447679532),(987,1819512527466643500),(993,477438192128532521),(994,9445602263833278414911),(997,3252549),(1000,103915527053364),(1002,3252551),(1004,139100904914972),(1006,14610298737421724516418),(1014,53329065615377),(1027,1040457422434017319),(1028,26391030702085),(1033,131951194325124),(1038,1085494518890438832),(1042,6571780516258744250361220679401476),(1055,1085494518890438849),(1057,72846267147483433465618457),(1093,139101174472756),(1094,139104194666711),(1098,8892371097102147199126),(1123,62129655373895),(1124,4612194980715181809705),(1139,671095724884533289),(1141,3910988990995329368068),(1145,1085494517548261569),(1146,1049465172316979241),(1150,69217939977452939333476404),(1193,14610330271413866733609),(1212,140753462083795),(1215,4161183766),(1216,5838979125),(1217,999917878962176150),(1224,15091224628078475214873),(1235,140752388079727),(1237,1040457422434017446),(1238,56628405936153),(1243,1139543209829457972),(1244,9002839868169843277876),(1250,3557064724),(1251,76473782561643820831342640),(1254,1153058959534121150),(1256,262470492037476332793191841836),(1261,463910896545333273),(1262,4026966036),(1263,1153043564827664539),(1270,1153060609002676412),(1271,6308945958),(1272,3355754521),(1273,8412399913481976782872),(1275,88520954478676),(1280,46733808001044),(1282,8412616123100346884137),(1285,64987179116064012466552977),(1289,1153060609338491102),(1290,900803498021822473),(1294,106115355779217),(1295,4026966052),(1296,8412152194057900466201),(1299,4161183782),(1300,454892702644117542),(1303,869298640253255708),(1304,1026930679088848965),(1305,9445602264932790042685),(1306,12684009508),(1308,16845750444),(1310,309517050082104426002456453142),(1311,9298059801251318931481),(1312,328801260268757017),(1315,4058770141607484596265),(1316,508960089106333704),(1321,563009333827764284),(1322,1108018015457779889),(1325,454910296977907782),(1332,846763051877277829),(1338,22542136057863),(1341,12819161110),(1343,3557081110),(1344,5838544903),(1348,62870046267194771252543621),(1356,328789163828887577),(1362,9445818456959444771017),(1364,8523413684433733386406),(1366,8523409190731657134287),(1370,72544072572557683256926340),(1371,132506654875825),(1375,55615199897253658359308340),(1376,9445746397715736240156),(1377,6493974569610265034833),(1379,131955757547605),(1385,9076870067985173766183),(1386,46732801286149),(1396,55528894308372),(1410,1013428677844189334),(1411,4868313155727798286914064020045970),(1413,508966136420106257),(1422,1080943081043664937),(1427,1080969473349263401),(1428,9445840983753674440876),(1434,14942340133497879494722),(1440,7047444454062500708488),(1444,1126030763626258622),(1451,1013429776952729733),(1455,309517048606306346713332465668),(1456,328785314934104086),(1458,76473007717344430653481012),(1459,1044962122311327951),(1461,9445818456959444295825),(1464,69823804902882792161992756),(1465,72544293960492768682025108),(1468,46731391868947),(1470,4160954387),(1477,2147688468),(1478,47833453936665),(1490,131956026753228),(1491,47832111587335),(1493,1139545960554700990),(1495,1044962114592628775),(1496,247613700556333164107648778244),(1501,8523395679932775022793),(1505,1103503968993730758),(1507,7181475876),(1508,1139543211775811774),(1509,56629546958889),(1512,1135039613288546406),(1513,382828510462550021),(1522,9445804949456949657671),(1531,17247993968),(1533,1085494518689046718),(1534,1085494518957662409),(1536,360328107062009881),(1550,53331213230105),(1561,14647097636780345917465),(1562,6912614447),(1563,110620881945344067928195118),(1568,47830433693704),(1570,279808000370424893023302664236),(1571,9445746397714998100113),(1574,8523395679382079217814),(1576,1026926276546273389),(1578,1013428127752855750),(1579,77380476935390587122335950),(1580,139104060186781),(1581,8523395679932774531204),(1584,106115556941876),(1592,9076798003793396162695),(1593,10470006881),(1594,120411020517574),(1596,563012083211083824),(1597,119859250946199),(1601,138001662746769),(1608,508960090515644448),(1630,120410953269398),(1633,4161183769),(1636,4899151889),(1641,62128917299217),(1643,5838782483),(1650,17593863946245),(1652,4612194981816908292169),(1655,1153058959735447774),(1658,46731190542358),(1663,9076870068535266394247),(1666,56825417187140972093513861),(1676,1013431975909269661),(1677,51682885287961),(1678,9076798002144061571207),(1680,132506655170695),(1682,8302034751047589240992),(1686,1085489570416959660),(1699,51682885484569),(1702,53332622778385),(1708,1153060609606852813),(1710,85771571437601),(1715,1085494519158989001),(1718,1013428127752831126),(1724,562979093835259945),(1726,74357719556396108056346774),(1732,1040455223679312073),(1736,999917878962077875),(1744,508967237542551600),(1749,60480052076566),(1750,12818505781),(1752,454892702778335252),(1754,85765463941141),(1756,67103352950413652806238343),(1764,6308945939),(1774,328789163828871193),(1781,807162900397201507375384698886),(1784,262463237744544753136515039236),(1786,8486204919017993052181),(1790,56631157776425),(1793,8302007728899599040646),(1794,32038969428721474224758790),(1796,25388475337673277540712452),(1800,55529364168745),(1805,56628405936150),(1806,6308945990),(1807,463918593932075033),(1810,1139545961829769405),(1811,132506655138011),(1812,1130530513351966886),(1821,238713322386694149),(1831,47830702170120),(1835,2515298598550835377058386100469804),(1843,8052379075887457743594241323638805),(1852,1013422626637553797),(1854,139104396026044),(1855,76473561025074554004021396),(1862,4612194980716322824252),(1866,3136275284443231625238),(1898,382828509992763397),(1905,56629546786838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080911 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x218408f82671cfd 0x168c38b802d0fb2 0x7c025c5b905fe 0x1401688d700d2) (w 0x1ca44e3401f8022 0x395a02cc5010e2e 0xf145a4859f0d46 0x125c036406b8786)) (q (w 0xe8a039c8610fb2 0x1c4416d834d0c2a 0x2d9c26785730c7e 0x39fc03986b708ae) (w 0x17ec1b3882103de 0x1c5c00f80050e52 0x47c03487d90e3a 0x4401688d710c2))) (q (q (w 0x5c3868b6680e7 0x140c21a88210ae6 0x23641b58a3114b6 0x14034871d00e6) (w 0x235c4688501003e 0x23aa039c011005a 0x16417482ef00d6 0x237400287290bfe)) (q (w 0x234428080690fb2 0x4ac008802d11ae 0x5340a784070032 0xdfc63d401980e6) (w 0x129c35b81b5099e 0x208400b81ef014e 0x28c452d8503086a 0x53c203801911b2)))) (q (q (q (w 0x23442808073029a 0x1f6400f88d7000a 0xb4430811f00d2 0x5ac08840178022) (w 0x31d438683d516ca 0x2eec55a83a71b22 0x5c2288579189a 0x1a40168861023e)) (q (w 0x235c2d1801f0022 0x235c0258011005a 0x5e008802d00d2 0x167c048859301a9) (w 0x237446680050033 0x152c51080bd03c2 0x4400280170286 0x12e0f08018803f))) (q (q (w 0x7e008801f0931 0x25144ae89070031 0x1400b8143003e 0xc945d840198022) (w 0x1940ac815b06b2 0x8fc0738a9900de 0x5c018801880b3 0x168400bc01f128a)) (q (w 0x7e01688d68033 0x5843eb86a51bd5 0x4d41db8ee31b56 0xc65e98a7516f2) (w 0x7c42688f10a96 0x640028011127a 0xbbc150805880d7 0x16ac6224059847e))))) (q (q (q (q (w 0x4d41e28dab0b32 0x1ac02cc059062e 0x7c426823f0c5e 0x1438e8011127a) (w 0x1ae00c88f1002e 0x1ce00c8011003d 0x27c411c82cd1551 0x1de18d870f064e)) (q (w 0x23ac1e283c70f65 0xbbc33d805280ff 0x4d4401807f050a 0x5c029cbd31866) (w 0x1ac312893f11e2 0x64039884d000a 0x16040a889828103 0x38403b845108b2))) (q (q (w 0x1c4419383290ae2 0xd22041cc61026a 0x15b462d86fb0566 0x3940dc408598c2) (w 0x1c7468e8095880e 0x2e9426080c6812f 0x12435b83eb019e 0x102c5a48349009e)) (q (w 0x1c2437d853d0a7e 0x13a416685c5012e 0x216630871d010a 0x15b462d89df1a09) (w 0x171409440998e3a 0x26427482cd012e 0x243c03d8725010a 0x2134002871d0b02)))) (q (q (q (w 0x92042c01118c2 0x2e94056851b032a 0x18fa012c6a30d6e 0x1c2438e8b4914f6) (w 0x103c01240978e1a 0x3bc08d8549010e 0xacc023840a804b 0x146c012834907d6)) (q (w 0x25c35b8ba5015a 0x32f437d85310a7e 0x1144630871d0ae6 0xb9c27781ae812f) (w 0x2663398c790d8a 0x30424483dd019d 0x264351863f0c7a 0x15402489ab1276))) (q (q (w 0x114438e811b009e 0xfac56186c48137 0x2d2433983450d46 0x26ac714893b046e) (w 0x114402780550092 0x1416685c5012a 0x14c4012409598c2 0x1546388bbb0e06)) (q (w 0x13a404a811b0136 0x214228871d012e 0x77c41680110106 0x213409a81db10da) (w 0x2040ec801711ae 0x256035801900e6 0x940da80ab0b89 0x14c44ef89790eb2)))))) (q (q (q (q (q (w 0x1c742b98cbd0e12 0x22012c45118c2 0x26ac49d80990d46 0x46c02780550092) (w 0xfda004c4510e3a 0xb342e287591906 0x21404a80250012 0x21b44168c610106)) (q (w 0x440ed813503be 0x235c0ec884d0e3a 0x6403580730102 0x1bc402c4009802e) (w 0x8fc018813506b2 0x152c49e801f109a 0x1c940de402591e2 0x294a027c13500f6))) (q (q (w 0xf1c2078133054e 0x1a6c0eb84c90ce6 0x5dc4d581891276 0x1442e2836d0e62) (w 0xb9c1848a1d016a 0x46c04380470192 0x318449f88f10e6a 0x243c0de851b015a)) (q (w 0x21b463080ad009e 0x163467a81d9105a 0x213446b813500a6 0xbfc0128625003e) (w 0x24fc00485b90baa 0x4400b801911e2 0x173c16a4009800a 0x3a005c0a70016)))) (q (q (q (w 0x5e384872f155a 0x1f4435c8b411691 0x173c04780a70016 0x5e2bb8e79002e) (w 0x666c483a7001d 0x234200fc0150075 0x9617888db06ba 0x138c54482d70629)) (q (w 0x23c05382cd16ae 0xff400780251042 0x36e44098e79005a 0x65c2e78577023e) (w 0x10d43848c548077 0x173c7718037008f 0x2c1c09588db00a3 0x15dc08f802d0076))) (q (q (w 0x9d4628403b832e 0x208400c88d11616 0x1c7401d8017164e 0x7c35e8005005a) (w 0x36e44098e7902aa 0x173c2bb8011023e 0x41200bc009032e 0x4ac0284019805a)) (q (w 0x6201cc5cf0072 0x55400f86bd002e 0x5e00485770022 0x1a8c1e1823d105d) (w 0x223419d80df004a 0x14008802d002a 0x66004801703fa 0x7cc00c81050d79))))) (q (q (q (q (w 0x440168155002e 0xec41df40178012 0x1de41fb40198e32 0x641a685c5041e) (w 0x172a00cc71918c2 0x7e2e786b708ae 0xb32012c5c50199 0xe9c5d2403b8e4a)) (q (w 0x1462ba8d251b12 0x21e448d8101089d 0xc4317805880a7 0x238c46d8031847e) (w 0x156057854b1082 0xd9c3988a1d102d 0x213c3ac83f70e32 0x211c2fe8ce90786))) (q (q (w 0x173c38e885110b2 0x36aa02cc76b000a 0x28c4ab83c3134e 0xc6c385851880d7) (w 0x84c1b8810a80e7 0x37744a3823b1d1a 0x20603d80e71532 0xbbc1fb83c311d5)) (q (w 0x643c9808105ce 0x31840ce807b0e4a 0x6401889128033 0x4d476a806b00e6) (w 0x1543b58c6100b2 0x173c38e854b0022 0x241448005015e 0x1ec0734019802e)))) (q (q (q (w 0x15202cc9571236 0xf443b585cf0e3a 0x2400b82890032 0x16bc0a14019800a) (w 0x33d443040559072 0x21c2035c055026a 0x4d40298cf50062 0x152c035813100aa)) (q (w 0x1405785cf0e3a 0x21842d788e28063 0x5c008803080ab 0x21c2018c0190012) (w 0xa4c01c89570b5e 0x5c00c80310aea 0x23f200cc0050012 0x311c03640318236))) (q (q (w 0x210200fc5cf003e 0x51c6b6406b802e 0x46c39284590256 0x147c264406d868a) (w 0x64400783490356 0x185430b832702ee 0x2aa471486b70e9a 0x98411c863f0c76)) (q (w 0x1c74036820f0462 0x1ce38c85fb00f6 0x8e403b834b04c1 0xec45b88aa90236) (w 0x1de38c85fb073e 0x2aa405d83270e65 0x7c17382390092 0x8c41198ddd04c2))))))) (q (q (q (q (q (q (w 0x1b40188073041e 0x1c641b3882100ee 0x1ec55f88d90bf6 0x1ac47188d10ee2) (w 0x142ec871d04fa 0x440048019002a 0x9d44f94031802e 0x2802024c2f11616)) (q (w 0x23ac1ab80ef082e 0x2c00f812b059a 0x205c2f283c30536 0x214c42383950092) (w 0x1dac0ce85d90e3a 0xdac5d7404998c2 0x9d454c8c010d92 0x1f12036c2f10a0a))) (q (q (w 0x13c76a88eb055a 0x20c414d8c61026a 0x7c095803a809f 0x1ec036804f0016) (w 0x2e630876b0e3a 0x7e47583c30bc9 0x4d42c68ed5104e 0xa6c024800b122a)) (q (w 0x1c74018876b004a 0x6400280170b9e 0x173c02880110012 0x43a005c0190012) (w 0x5402a4031802a 0x4400480190016 0x246c2d788668077 0x17941e185ec8093)))) (q (q (q (w 0xa6c3b588731032 0x1c7403680530b5e 0xec3b580250092 0x5c2e7871d0062) (w 0x2400c8015000a 0x17aa005c00b0022 0x2c2ba8d89046a 0x2e00485cf0032)) (q (w 0x2c42084dd11a1 0xa4200ac005002e 0x110c0b140198a26 0x7e41008a150032) (w 0x140048011002a 0x5600581d9002e 0x542ba803911b5 0x8da00cc0050012))) (q (q (w 0x1741e989b90f3a 0x4ac0ae816101de 0x36445e18643001e 0x1e446c483a70ad6) (w 0x9f400c845100ce 0x173c002801100d6 0x15d400581d9002e 0x11e200cc009002a)) (q (w 0x1c744288c57008e 0x13470140318b9e 0xe6c018803b88a2 0x542ba8017000a) (w 0xc600480190ed6 0xee3b585750075 0xec5c580391be9 0x15d400c81f90062))))) (q (q (q (q (w 0x5c00581d9002a 0xda004c0050012 0x10d40b6400b807a 0x2e38e84790016) (w 0x2ad463a84291749 0x15e422883a7086e 0x5e00488e0802b 0x3fc42b846103ed)) (q (w 0x444a18017005a 0xe200cc0091206 0xa7427240318aea 0x8fc4ed80e7186a) (w 0xb442b807b12b2 0x7c41a403781fe 0x256409a8cc91daa 0xa6c07f802d10ae))) (q (q (w 0x31401b8955004a 0x642ec85cf002e 0x44002871d0012 0xc4c025884a8013) (w 0x24b449988ed0022 0x10c00280010012 0x2456380090002 0x36d40fa82d88013)) (q (w 0x1f72008c76501de 0x194079877d0b4a 0x24471d816102ba 0x2442ca812d0b2a) (w 0x5e0f085a51c76 0x3134704801d1215 0x8ec095813f1c0a 0x289c4bf82171b62)))) (q (q (q (w 0x341e189211246 0x23a44928bab07c6 0x5543b2891f0e3a 0xc7400289290382) (w 0x6600488d3005a 0x19c45b988e71241 0x21a462c83af1ab2 0x1d943948c9103ba)) (q (w 0x7e00280091252 0x2ba41c387a31241 0x2450580ef13ba 0xde0fd802d000a) (w 0x53c2b380930955 0x242c2bc8037029a 0x334c41481fb003e 0x24a4469802d123e))) (q (q (w 0x6417f85b90012 0x330c1e180108033 0x222c3d18a208023 0x5743f688290022) (w 0x64424813503c2 0x247c002871d0a96 0x29fa008c00911a6 0x277450f82c304b2)) (q (w 0x1b2c351873b06a2 0x292200cc5011b42 0x1cec12e89d1118e 0x35e44ee89c5063e) (w 0x7e2d28595063a 0x1fc12d87cb1049 0x7c704813f14fe 0x3442ff85fb0032)))))) (q (q (q (q (q (w 0xc746bc81c1003a 0x12aa00cc5a5011a 0x1a8c2fa80d319fe 0x1b143048e0914d2) (w 0x19cc10b8db1070e 0x64490836b1c22 0x248c068882918e6 0x14041be801d0042)) (q (w 0x55447489251216 0x23418e81c11af2 0x146c02d40199252 0x2f0c63a8287001e) (w 0x5422883a7156a 0x24ac49480411246 0x232449040158af2 0x248c21b840f084e))) (q (q (w 0x334c414851b0052 0x6400a85b905fe 0x247c38e854b124a 0x1449480111256) (w 0x5600488d3005a 0x386c11f813f0429 0x6618e81c104da 0x24ac00a80171091)) (q (w 0x23a4494891f0022 0x760048005124a 0x3b8c4f888071245 0x1f543be8445064a) (w 0x2445b087dd1216 0x33942d2859514ea 0x23a4492813503c2 0x212400e8a210a96)))) (q (q (q (w 0x247c008892b002a 0x152c0048929000a 0x56004802b0023 0x7600482730021) (w 0x1fc0af83c51ccd 0x249403d81351986 0x7e18e8d7911d2 0x190c0958a3d1241)) (q (w 0x248c2288067160a 0x7c48585750072 0xf8400888e9124a 0x1418e80151092) (w 0x76004801d1256 0x64a00fc02d11a5 0x34640de84eb0156 0x3bc0ed886918c2))) (q (q (w 0x242c03d815f02c2 0x20a43b5820107a2 0x173c09a858d11a6 0x2124002801d0022) (w 0x24aa008c009002a 0x36448f4015802e 0x5e0088009123a 0x381407782d910d1)) (q (w 0x248c003871b138a 0x173470d83c31b92 0x5244c085c1011a 0x247c49488e9124a) (w 0x2474002831d174e 0x7ec3b280110012 0x2449588d3002e 0x111c39d88c6802f))))) (q (q (q (q (w 0x1c10c87d5143e 0x38746e485530f66 0x2342e685a91c36 0x35e45d381490b82) (w 0x247c0aa8017063a 0x24944948011123a 0x52003c009000a 0x1c4248e1f089a)) (q (w 0x1449488e9124a 0x44004891f123a 0x1c004801e800f 0x1c019892a802b) (w 0x79c09b40078012 0x247c00a8849000e 0x4448e88e9124a 0x2413980078012))) (q (q (w 0x124200ac0091256 0x2cd46e487831012 0x386c491852b0962 0x17340a483c30f6e) (w 0x1dac5d38981011a 0x5418e8d7911a6 0x23a44948011123a 0x1c0048005124a)) (q (w 0xfdc12b8a34802f 0x26040a483c314fe 0x804008891d05ce 0x5c469876b163a) (w 0x5e0038009000a 0x5c004801f1091 0x1bc4048c40803b 0x98c5408782803f)))) (q (q (q (w 0x16e4012402199ae 0x37c44918dc90e36 0x2474469876b047e 0x1449288e90022) (w 0x179401080070012 0x16341e287b71052 0x1dac09e8017078e 0x7c49288e911a6)) (q (w 0x4448e8007003a 0x861e180050012 0x155c491823917c9 0x1d6c2dc8dfd13de) (w 0x8433d86c70d46 0x234c3b5813d0786 0x4448e8015003a 0x1c00480051252))) (q (q (w 0x8fc4008c368043 0x1143bd82850cf6 0x2df4475835b09a6 0x7c0108b8d1a8e) (w 0x24a400a88e9124a 0x4448e813d000a 0x4ea00fc01d0012 0x76c1f6895301e2)) (q (w 0xfdc6308869078a 0xb9c3b580170786 0x234c00f8b1d0402 0x24a4008891d003a) (w 0x24002892511d2 0x19e459a4007800e 0xc8c11f841d0f6e 0x351c1ab835b09a6)))))))) (q (q (q (q (q (q (q (w 0xba41778007171a 0x249400e813d003e 0x4448e801511d2 0x1e00280091252) (w 0x264a285f91279 0x17a008c0fb1be1 0x1d845e482fd05ea 0x70403187b2802b)) (q (w 0xc7405783c7078a 0x25743068948802f 0x2b5400b401d800e 0x18d200bc01d000a) (w 0x5e00e80170b46 0x28a41b78bc70021 0x5c708821715d2 0x460028ad5015e))) (q (q (w 0x144f682a5129d 0x7600386bf17ee 0x3c00e8547054d 0x97c2ea85d3070e) (w 0x84459489c5143e 0x2fdc00280110536 0x1afc00080a50e3a 0x20da008c3c3000e)) (q (w 0x162c517865f0fda 0x5435e88e30b46 0x45fb80a50022 0x141e180070d7e) (w 0x389473e40118b42 0x1f0c38e88d71276 0x2514004892d002a 0x24fc00280070002)))) (q (q (q (w 0x235c3b480c28013 0x400fc92d003b 0x1c00880090e6a 0x4c41c40118786) (w 0xbc15e40139082 0x132409184308043 0xc2c1568a0510c2 0x2a942bb88f50dce)) (q (w 0x1a4428e85af0bd2 0x3402c86bc804b 0x142e789570062 0x4a014c0070ece) (w 0x1fec2bb81d91322 0x1a042f485ef0ffe 0x12c435f873d0b5e 0x12ec26d40138a3a))) (q (q (w 0x6a40cb857711b2 0x1d9c2e7875b0d5a 0x3411883468057 0xbe46d88d904fa) (w 0x23d434b82310041 0x18644a340218d22 0xfcc1b480210062 0xac017830b0dce)) (q (w 0x1bdc0028013070e 0x1ab4390870b0e0e 0x3c348851d0eb6 0x2ca41bb87590e5e) (w 0x1afc05285cf0e3a 0x4e00387670002 0x2ca400285ff0049 0x1cbc007875b0d5a))))) (q (q (q (q (w 0x2942e7871d0eb2 0xddc3b380010d7e 0xa4009c013000e 0xcec2e7875b0d5a) (w 0x1d9c00086bf014a 0x861e180070022 0x1d9c38e85cf1651 0x8414d80a5004b)) (q (w 0x1afc1e180110002 0x4ac6be4011800e 0x2f2c1ad86a3086a 0x8638e823f047a) (w 0x2f240108bd10eb5 0x255c2ac88da8043 0x17e42de88e28053 0x2fdc002826d0052))) (q (q (w 0x175400780070d7e 0x158c309402b8ba6 0x1a4471895d0146 0x842ea802b002a) (w 0x1c35f800917ee 0x4d4428402b800a 0x72017c8db005a 0x1c01587350b42)) (q (w 0x3484252401d8022 0x1d844a2403183a2 0x9c43840338686 0xbf430684b300c2) (w 0x2bc4ab88db12a2 0x1413680070d7e 0x164422c80d6804f 0x25e403e891b0ae6)))) (q (q (q (w 0x1ab401888951426 0x144bf812b004e 0x1c35f8bf70e3a 0x1a64351823c804f) (w 0xde14886bd11b6 0x554510860d0145 0xde0038005006e 0x1ab4018803f0ab5)) (q (w 0x1c0028027006e 0x15c48d40278002 0x357410181d9129e 0x13bc29084c10bbe) (w 0x171452a86910dc6 0xa4018834100fa 0x1c741368a270472 0x1c35f8bf7000a))) (q (q (w 0x28fc6b380a28053 0xfc35e80691442 0x174c3a9800f0052 0x1c01385b90baa) (w 0x1684013c0050002 0x26da014c01d0022 0x1da4061803784da 0x7401488d70ac2)) (q (w 0x4400386bf000a 0x400386bf014a 0x294013802a803b 0x9e00080070d7e) (w 0xfe2014c31d1af1 0x183455283f5140a 0x1ca40e5807119de 0x1dfa015c5cf0ece)))))) (q (q (q (q (q (w 0x4a01cc5cf0ece 0x173c01280210536 0x1400086bf014a 0x2142010c0070ece) (w 0x255c2d78cc30072 0x23ac76a8850804b 0xa6c012802f005a 0xac4a888db0b8a)) (q (w 0x2b02012c005000e 0x238c3b385770b5e 0x1c2e780050056 0x290456982628073) (w 0x28c401c884100f6 0x181c018871d11a2 0x9467787070d5a 0x4400285fd0042))) (q (q (w 0x435f80a50b9e 0xee003801d0ece 0x171455b83cb0c21 0x943568e270076) (w 0x1d9c05285fd0042 0x1afc0028001003a 0x2542008c011000e 0x19843318949148e)) (q (w 0x442428016803b 0x1a42c081c6802f 0x3c054891b002e 0x1bbc21a812b197a) (w 0x1acc31682d11b56 0xa9447180790d46 0xb9c2ff860d12ae 0x405280050022)))) (q (q (q (w 0xf0c00386bf17ee 0xa7c31a4021804e 0xc7400b8e110b46 0x1af200bc0050022) (w 0x7400b8a21002a 0x4401383c30042 0x1c35f80a5000a 0xf0c01b40158002)) (q (w 0x24f40198009128a 0x260028007002a 0x2439a85a1003d 0x184a004c0070002) (w 0x238c3838bfd0b7a 0xf0c2fc89cd12ba 0x1afc5fb8027014a 0x400380090d5a))) (q (q (w 0x44c0194015800a 0x240038005002a 0xc00340158b42 0x449680090c4a) (w 0xe941804003802a 0x1d9c00686bd0013 0x238c696871d015e 0x1afc05285cf0056)) (q (w 0x140018001000e 0x1ab47138610801b 0x255a00ac28d0ece 0x238c6968015001a) (w 0x1405285cf0056 0x4417380070d7e 0x92006c0030002 0x1d9c00584db0786))))) (q (q (q (q (w 0x1afc05285cf000a 0x2e0018001000e 0x7e41d587c50bf9 0x1d9c42088511a5a) (w 0x318416740178b9e 0x1c743b380e31042 0x15dc00b8135015e 0x435f80a50016)) (q (w 0x1c00882e70006 0x332474a8b6b000a 0x441738017026a 0x2c2bb85cf0ece) (w 0x1afc052800508c2 0x5e0018001000e 0x2c2bb85130019 0x1c35f80a508c2))) (q (q (w 0x7600b80030002 0x276c1e1829d0025 0x343b380110bfa 0x400386bf014a) (w 0x57a00fc0050006 0x7c6fa854f005e 0x15dc00b801d00f6 0x3439a84610016)) (q (w 0x400386bf014a 0x4a005c0050006 0x34b42fe829b0786 0x343b388d11226) (w 0x1c35f80a50b9e 0x2c00280030002 0x1c35f80a509f6 0x34b2005c0030002)))) (q (q (q (w 0x2902006c5cf002a 0xe431f8841086a 0x28c400a8a3905b6 0x1904383800d11a2) (w 0x22440e8cef0eb6 0x1d9c00882e70d5a 0x2942e7871d000a 0xc00080070d7e)) (q (w 0x15e413f40018016 0x249400c802c8007 0x234c00280750536 0x2e00386bf0002) (w 0x2c42489ad0011 0x23a435f871d00ea 0x446980070ed2 0x52470d4009800a))) (q (q (w 0x1400088d3005a 0x248c004891d0116 0x8c23640098002 0x18fc5af801b086a) (w 0x8e409f8e1115d2 0x242c513897f1242 0x24ac38383c30062 0x1a64677875b0006)) (q (w 0x1c6c0028769124a 0x234c01680070d5a 0x148441440038002 0x1a4448586e31a9a) (w 0x16e42ea800f11e6 0x1da435682dd156e 0x1403a8003001f 0x1c004891f0d7e))))))) (q (q (q (q (w 0x242a001c00111a6 0x33bc3838bfd183a 0x1afc03a800f0ed2 0x234c004891f000a) (w 0x40018849000e 0xb1c26589d08007 0x17344f785d70b76 0x16942dc81491302)) (q (w 0x2734495872f0052 0xb46d685f917f6 0x234c3b488e9124a 0x24356891f000a) (w 0x4001891d000e 0xc01a891c801f 0x2b4c2ab40118002 0x27342dc87071a36))) (q (q (w 0x212409e801117f6 0x1c6c4698769001e 0x247400380090d5a 0x2472001c0010006) (w 0xb40058e1b0292 0x26000800511a6 0x140008843000d 0x247409e82aa8017)) (q (w 0x8fc00488490016 0x234c49180070ed2 0x260008003000a 0xb46d68a331c21) (w 0x21a2005c8d313ee 0x3e1fb8c611c9e 0x76400784390b89 0x1ec09e8a3d02c2)))) (q (q (w 0x23a4492800b1092 0x9cc49585d90ed2 0x248448e8e270d5a 0x242c55b800d0446) (w 0xc0038009107e 0x2800111a6 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,Z823,(R u37 (R u1 Z1672 1) 37),Z2547⟩,⟨⟨Z164,Z3989,Z164,Z164⟩,Z1040,Z1852,Z2776⟩,⟨⟨Z472,Z4094,Z472,Z472⟩,Z1217,Z2028,(R u121 Z2936 121)⟩,⟨Z614,(R u85 Z1490 85),(R (R Z2275 u106 106) u124 124),Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3903 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,Z1734,Z2592⟩,⟨⟨Z187,Z4022,Z187,Z187⟩,(R u21 Z1080 21),(R u101 Z1891 101),Z2804⟩,⟨⟨Z499,(R Z4116 u106 106),Z499,Z499⟩,(R u57 Z1245 57),Z2053,Z3105⟩,⟨(R u46 Z684 46),Z1533,(R u46 Z2341 46),Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3925 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,Z946,Z1782,Z2674⟩,⟨⟨(R Z376 u136 136),Z4042,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1130 21),(R u101 Z1935 101),Z2863⟩,⟨⟨(R u15 Z525 15),Z4136,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1330,(R u121 Z2109 121),Z3206⟩,⟨(R u15 Z727 15),Z1552,(R u15 Z2389 15),Z3601⟩⟩,⟨⟨⟨Z147,(R Z3946 u32 32),Z147,Z147⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1818,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z440 65),(R Z4075 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1169 85),(R u101 Z1987 101),Z2907⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4163,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1432,Z2207,(R u127 Z3292 127)⟩,⟨(R u15 Z784 15),Z1643,Z2467,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z175,Z3997,Z175,Z175⟩,(R u21 Z1050 21),Z1861,Z2791⟩,⟨⟨Z476,Z4100,Z476,Z476⟩,Z1222,Z2033,(R u121 Z2940 121)⟩,⟨Z618,Z1506,(R u46 (R u37 Z2284 37) 46),Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3907 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,Z1751,Z2613⟩,⟨⟨Z286,Z4026,Z286,Z286⟩,(R u85 Z1103 85),(R u101 Z1896 101),(R Z2830 u63 63)⟩,⟨⟨(R Z510 u106 106),(R Z4120 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u121 Z1271 121),Z2057,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z700,Z1539,(R u46 Z2345 46),Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3929 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,Z968,Z1791,Z2680⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,(R u21 Z1141 21),(R Z1957 u110 110),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4142,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,Z1337,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3210 u110 110)⟩,⟨(R u15 Z734 15),(R u127 Z1583 127),Z2409,Z3632⟩⟩,⟨⟨⟨Z151,(R Z3950 u106 106),Z151,Z151⟩,Z1019,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z449 65),(R Z4081 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1189,(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨Z595,(R (R Z1444 u91 91) u124 124),Z2217,(R u127 Z3299 127)⟩,⟨Z792,Z1648,(R Z2482 u110 110),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3870,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1723,Z2574⟩,⟨⟨Z179,Z4005,Z179,Z179⟩,(R u85 Z1064 85),Z1868,Z2795⟩,⟨⟨Z480,Z4106,Z480,Z480⟩,Z1227,Z2044,(R u121 Z2944 121)⟩,⟨Z654,Z1519,(R Z2325 u110 110),Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3912,(R u65 Z69 65),(R u65 Z69 65)⟩,Z927,(R Z1762 u106 106),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z291,Z4032,Z291,Z291⟩,(R u85 Z1107 85),Z1905,Z2839⟩,⟨⟨Z516,Z4126,Z516,Z516⟩,Z1305,Z2064,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z709,Z1543,(R u46 Z2349 46),Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z983 u81 81) u91 91),Z1799,Z2689⟩,⟨⟨Z405,(R Z4067 u32 32),Z405,Z405⟩,(R Z1154 u151 151),(R u37 Z1961 37),Z2889⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4148,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u27 Z1352 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3256 127)⟩,⟨(R (R u15 Z746 15) u143 143),Z1635,(R u127 Z2416 127),Z3641⟩⟩,⟨⟨⟨Z156,Z3954,Z156,Z156⟩,Z1028,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,Z1201,Z2016,(R u57 Z2928 57)⟩,⟨Z602,(R u21 Z1452 21),Z2221,Z3306⟩,⟨Z815,Z1653,Z2486,Z3765⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,Z899,Z1728,Z2588⟩,⟨⟨Z183,Z4017,Z183,Z183⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1879 37),Z2799⟩,⟨⟨Z488,Z4110,Z488,Z488⟩,Z1232,Z2049,(R u121 Z2981 121)⟩,⟨(R Z669 u69 69),Z1527,(R u46 Z2335 46),Z3417⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,Z936,Z1771,Z2642⟩,⟨⟨Z332,Z4038,Z332,Z332⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R u127 Z2850 127)⟩,⟨⟨(R u27 Z520 27),Z4131,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u46 Z3168 46)⟩,⟨(R Z720 u110 110),Z1547,Z2382,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3938,(R u65 Z130 65),(R u65 Z130 65)⟩,Z992,Z1811,(R Z2697 u124 124)⟩,⟨⟨(R u1 Z420 1),(R Z4071 u32 32),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1159 85),(R u37 Z1972 37),Z2895⟩,⟨⟨Z570,Z4154,Z570,Z570⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2201,(R u127 Z3260 127)⟩,⟨Z777,Z1639,Z2435,Z3661⟩⟩,⟨⟨⟨Z160,Z3959,Z160,Z160⟩,Z1036,Z1848,Z2767⟩,⟨⟨Z466,Z4089,Z466,Z466⟩,Z1213,Z2021,(R u121 Z2932 121)⟩,⟨Z609,(R u21 Z1462 21),Z2258,Z3318⟩,⟨Z819,Z1657,Z2511,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z824 u79 79),(R u37 (R u1 Z1677 1) 37),Z2551⟩,⟨⟨Z172,Z3990,Z172,Z172⟩,Z1041,Z1853,Z2777⟩,⟨⟨Z473,Z4095,Z473,Z473⟩,Z1219,Z2029,(R u121 Z2937 121)⟩,⟨Z615,(R u85 Z1493 85),Z2276,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3904,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,Z1735,Z2593⟩,⟨⟨Z189,(R Z4023 u106 106),Z189,Z189⟩,(R u21 Z1081 21),(R u101 Z1892 101),Z2806⟩,⟨⟨Z502,(R Z4117 u106 106),Z502,Z502⟩,(R u57 (R u27 Z1248 27) 57),Z2054,(R u57 Z3111 57)⟩,⟨(R u46 Z687 46),Z1536,(R u46 Z2342 46),Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3926,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z954 27),Z1785,Z2676⟩,⟨⟨(R Z378 u136 136),Z4043,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z2875⟩,⟨⟨(R u27 Z528 27),Z4137,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1331,(R u46 Z2122 46),(R Z3207 u110 110)⟩,⟨(R u15 Z729 15),Z1553,(R u15 Z2391 15),Z3602⟩⟩,⟨⟨⟨Z148,Z3947,Z148,Z148⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1819,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z441 65),(R Z4077 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1170 85),(R u101 Z1988 101),Z2909⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1434,Z2209,(R u127 Z3293 127)⟩,⟨(R u15 Z786 15),Z1645,Z2478,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z176,Z3999,Z176,Z176⟩,(R u21 (R Z1059 u5 5) 21),Z1865,Z2792⟩,⟨⟨Z477,(R Z4103 u106 106),Z477,Z477⟩,Z1223,Z2035,(R u121 Z2941 121)⟩,⟨(R u15 Z619 15),Z1507,(R u101 Z2317 101),Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,Z1754,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z287,Z4028,Z287,Z287⟩,(R u85 Z1104 85),(R u101 Z1898 101),(R Z2832 u63 63)⟩,⟨⟨Z512,(R Z4122 u106 106),Z512,Z512⟩,(R u121 Z1280 121),Z2058,(R u121 Z3137 121)⟩,⟨Z702,Z1540,(R u46 Z2346 46),Z3501⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,Z969,Z1796,Z2683⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,(R u21 Z1142 21),Z1958,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u27 Z532 27),Z4143,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1338,Z2170,(R u127 Z3245 127)⟩,⟨(R u15 Z740 15),(R u127 Z1588 127),(R u127 Z2411 127),Z3635⟩⟩,⟨⟨⟨Z152,Z3951,Z152,Z152⟩,Z1021,(R (R Z1841 u52 52) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z450 65),(R Z4082 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1192,(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨Z597,(R (R Z1445 u91 91) u124 124),Z2218,(R u127 Z3300 127)⟩,⟨Z795,Z1650,(R Z2483 u110 110),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3871,(R u65 Z27 65),(R u65 Z27 65)⟩,Z896,Z1724,Z2579⟩,⟨⟨Z180,Z4006,Z180,Z180⟩,(R u85 Z1066 85),Z1869,Z2796⟩,⟨⟨Z481,Z4107,Z481,Z481⟩,Z1228,Z2045,(R u121 Z2945 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1520,(R u46 Z2330 46),Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,Z929,(R Z1763 u106 106),Z2626⟩,⟨⟨(R Z296 u69 69),(R Z4035 u32 32),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1108 85),(R u37 Z1906 37),(R u127 Z2840 127)⟩,⟨⟨(R u15 Z517 15),Z4127,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨Z714,Z1544,(R u46 Z2351 46),Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z988 u81 81) u91 91),Z1800,Z2692⟩,⟨⟨Z406,(R (R Z4068 u32 32) u106 106),Z406,Z406⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2890⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4149,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R u27 Z1353 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3257 127)⟩,⟨(R (R u15 Z747 15) u143 143),Z1636,(R u127 Z2420 127),Z3644⟩⟩,⟨⟨⟨Z157,Z3955,Z157,Z157⟩,Z1031,Z1845,Z2764⟩,⟨⟨Z462,Z4086,Z462,Z462⟩,(R Z1203 u32 32),Z2017,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z603,(R u21 Z1456 21),Z2222,Z3310⟩,⟨Z816,Z1654,(R Z2487 u110 110),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,Z1729,Z2589⟩,⟨⟨Z184,(R Z4019 u32 32),Z184,Z184⟩,Z1076,(R u37 (R Z1888 u5 5) 37),Z2801⟩,⟨⟨Z491,Z4112,Z491,Z491⟩,Z1235,Z2050,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R (R Z670 u69 69) u79 79),Z1529,(R u46 Z2336 46),Z3446⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3920,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u27 Z941 27),Z1773,Z2644⟩,⟨⟨Z333,(R Z4039 u106 106),Z333,Z333⟩,(R u85 Z1112 85),(R u46 (R u37 Z1913 37) 46),(R u127 Z2852 127)⟩,⟨⟨Z521,Z4133,Z521,Z521⟩,Z1317,(R u57 Z2080 57),(R u46 Z3178 46)⟩,⟨(R Z721 u110 110),Z1549,Z2383,Z3545⟩⟩,⟨⟨⟨Z139,Z3941,Z139,Z139⟩,Z995,Z1813,(R Z2698 u124 124)⟩,⟨⟨(R Z429 u137 137),(R Z4072 u32 32),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1166 85),(R Z1983 u167 167),Z2897⟩,⟨⟨Z576,Z4155,Z576,Z576⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2203,(R u127 Z3261 127)⟩,⟨(R u15 Z778 15),Z1640,(R u46 Z2439 46),Z3663⟩⟩,⟨⟨⟨Z161,Z3981,Z161,Z161⟩,Z1037,Z1849,Z2768⟩,⟨⟨Z469,Z4090,Z469,Z469⟩,Z1214,Z2022,(R u121 Z2933 121)⟩,⟨Z611,(R u85 Z1475 85),Z2267,Z3319⟩,⟨Z820,Z1658,(R u121 Z2516 121),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z825 u79 79),(R u37 (R u1 Z1678 1) 37),Z2560⟩,⟨⟨Z173,Z3993,Z173,Z173⟩,(R u21 Z1044 21),Z1854,Z2778⟩,⟨⟨Z474,Z4096,Z474,Z474⟩,Z1220,Z2030,(R u121 Z2938 121)⟩,⟨Z616,Z1496,(R u46 (R u37 Z2278 37) 46),Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3905,(R u1 Z45 1),(R u1 Z45 1)⟩,Z920,Z1737,Z2594⟩,⟨⟨(R Z272 u5 5),Z4024,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1083 21),(R u101 Z1894 101),Z2812⟩,⟨⟨(R Z507 u106 106),(R Z4118 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u57 (R u27 Z1251 27) 57),Z2055,(R u57 Z3112 57)⟩,⟨(R u46 Z690 46),Z1537,(R u46 Z2343 46),Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z956 27),Z1787,Z2677⟩,⟨⟨Z398,Z4044,Z398,Z398⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4139,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,Z1335,(R u46 Z2124 46),(R Z3208 u110 110)⟩,⟨(R u15 Z730 15),(R u27 (R u15 Z1565 15) 27),(R u15 Z2395 15),Z3604⟩⟩,⟨⟨⟨Z149,Z3948,Z149,Z149⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1822,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z443 65),Z4079,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1171 85),(R u101 Z1995 101),Z2910⟩,⟨Z592,Z1437,Z2211,(R u127 Z3294 127)⟩,⟨Z788,Z1646,Z2479,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z177,Z4001,Z177,Z177⟩,(R u85 Z1060 85),Z1866,Z2793⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,Z1225,Z2042,(R u121 Z2942 121)⟩,⟨(R Z643 u5 5),Z1517,(R u101 Z2320 101),Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3909,(R u65 Z67 65),(R u65 Z67 65)⟩,Z925,Z1757,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z288,Z4029,Z288,Z288⟩,(R u85 Z1105 85),(R u101 Z1901 101),(R u127 Z2837 127)⟩,⟨⟨(R u15 Z513 15),Z4124,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1282 u81 81) u91 91),Z2059,(R u121 Z3138 121)⟩,⟨Z703,Z1541,(R u46 Z2347 46),Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,Z972,Z1797,Z2685⟩,⟨⟨Z403,(R Z4065 u32 32),Z403,Z403⟩,(R u21 Z1143 21),(R u37 Z1959 37),Z2886⟩,⟨⟨Z542,Z4144,Z542,Z542⟩,Z1339,Z2185,(R u127 Z3246 127)⟩,⟨(R u15 Z743 15),(R (R Z1600 u79 79) u91 91),Z2413,Z3637⟩⟩,⟨⟨⟨Z153,Z3952,Z153,Z153⟩,Z1022,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,Z1194,(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨Z598,Z1447,Z2219,Z3304⟩,⟨(R Z803 u32 32),Z1651,(R Z2484 u110 110),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3872,(R u65 Z32 65),(R u65 Z32 65)⟩,Z897,Z1726,Z2580⟩,⟨⟨Z181,Z4009,Z181,Z181⟩,(R u85 Z1068 85),Z1870,Z2797⟩,⟨⟨Z484,Z4108,Z484,Z484⟩,Z1230,Z2046,(R u121 Z2977 121)⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1521 u32 32),(R u46 Z2332 46),Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z930 u81 81),Z1765,Z2639⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,(R u85 Z1109 85),(R u46 (R u37 Z1907 37) 46),(R u127 Z2841 127)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4128,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2070 57),Z3158⟩,⟨Z718,Z1545,(R u46 Z2353 46),Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3935,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,Z1801,(R Z2694 u124 124)⟩,⟨⟨(R u1 Z408 1),(R Z4069 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2891⟩,⟨⟨Z565,Z4150,Z565,Z565⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3258 127)⟩,⟨(R (R u15 Z749 15) u143 143),Z1637,(R u127 Z2425 127),Z3645⟩⟩,⟨⟨⟨Z158,Z3956,Z158,Z158⟩,Z1032,Z1846,Z2765⟩,⟨⟨Z463,Z4087,Z463,Z463⟩,(R Z1204 u32 32),Z2019,(R u121 Z2930 121)⟩,⟨Z604,(R u21 Z1458 21),Z2254,(R Z3316 u124 124)⟩,⟨Z817,Z1655,Z2488,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3900,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,Z1730,Z2590⟩,⟨⟨Z185,Z4020,Z185,Z185⟩,(R u21 Z1077 21),(R u101 Z1889 101),Z2802⟩,⟨⟨Z496,(R Z4114 u106 106),Z496,Z496⟩,(R u57 (R u27 Z1239 27) 57),Z2051,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z671,Z1530,(R u46 Z2339 46),Z3475⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3922,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u27 Z944 27),Z1774,Z2645⟩,⟨⟨Z336,Z4040,Z336,Z336⟩,Z1128,(R u101 Z1932 101),Z2855⟩,⟨⟨(R u27 Z522 27),Z4134,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1322,(R u121 Z2102 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z723 u110 110),Z1550,(R u15 Z2386 15),Z3550⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z1001,Z1814,(R Z2699 u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z4073 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),(R u101 Z1985 101),Z2903⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4158,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2204,(R u127 Z3262 127)⟩,⟨(R u15 Z781 15),Z1641,(R u46 Z2450 46),Z3665⟩⟩,⟨⟨⟨Z162,Z3983,Z162,Z162⟩,Z1038,Z1850,Z2770⟩,⟨⟨Z470,Z4092,Z470,Z470⟩,Z1215,Z2023,(R u121 Z2934 121)⟩,⟨Z612,(R u85 Z1481 85),(R (R Z2270 u106 106) u124 124),Z3321⟩,⟨Z821,Z1659,(R Z2537 u81 81),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z174,(R Z3995 u106 106),Z174,Z174⟩,(R u21 Z1049 21),Z1859,Z2790⟩,⟨⟨Z475,Z4099,Z475,Z475⟩,Z1221,Z2031,(R u121 Z2939 121)⟩,⟨Z617,Z1500,(R u46 (R u37 Z2281 37) 46),Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3906,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1750,Z2610⟩,⟨⟨Z284,Z4025,Z284,Z284⟩,(R u21 Z1085 21),(R u101 Z1895 101),Z2813⟩,⟨⟨(R Z509 u106 106),(R Z4119 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,(R u121 Z1268 121),Z2056,(R Z3129 u63 63)⟩,⟨Z698,Z1538,(R u46 Z2344 46),Z3498⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3928,(R u65 Z115 65),(R u65 Z115 65)⟩,Z959,Z1788,Z2679⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,(R u21 Z1140 21),(R u101 Z1941 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u15 Z530 15),Z4141,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1336,(R u46 Z2135 46),(R Z3209 u110 110)⟩,⟨(R u15 Z731 15),(R u27 (R u15 Z1570 15) 27),(R u15 Z2400 15),Z3613⟩⟩,⟨⟨⟨Z150,Z3949,Z150,Z150⟩,Z1016,Z1831,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z446 65),Z4080,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,(R u101 Z1996 101),Z2911⟩,⟨Z594,(R (R Z1442 u91 91) u124 124),Z2214,(R u127 Z3298 127)⟩,⟨Z790,Z1647,Z2481,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,Z1712,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z178,Z4003,Z178,Z178⟩,(R u85 Z1062 85),Z1867,Z2794⟩,⟨⟨Z479,Z4105,Z479,Z479⟩,Z1226,Z2043,(R u121 Z2943 121)⟩,⟨Z651,Z1518,(R u101 Z2322 101),Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,(R Z1760 u106 106),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z290,Z4030,Z290,Z290⟩,(R u85 Z1106 85),(R u101 (R Z1904 u69 69) 101),Z2838⟩,⟨⟨(R u27 Z515 27),Z4125,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1288,Z2060,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z708,Z1542,(R u46 Z2348 46),Z3517⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3932,(R u65 Z125 65),(R u65 Z125 65)⟩,Z981,Z1798,Z2686⟩,⟨⟨Z404,(R Z4066 u32 32),Z404,Z404⟩,(R u21 Z1144 21),(R u37 Z1960 37),Z2888⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,Z1340,Z2188,(R u127 Z3247 127)⟩,⟨(R (R u15 Z745 15) u143 143),Z1634,(R u127 Z2414 127),Z3639⟩⟩,⟨⟨⟨Z155,Z3953,Z155,Z155⟩,Z1027,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,Z1195,Z2011,(R u57 Z2927 57)⟩,⟨Z601,(R u21 Z1449 21),Z2220,Z3305⟩,⟨Z814,Z1652,(R Z2485 u110 110),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3895,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z898,Z1727,Z2583⟩,⟨⟨Z182,Z4013,Z182,Z182⟩,(R u85 Z1073 85),(R u37 Z1873 37),Z2798⟩,⟨⟨Z486,Z4109,Z486,Z486⟩,Z1231,Z2048,(R u121 Z2979 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1524 u32 32),(R u46 Z2333 46),Z3415⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,(R Z932 u81 81),Z1770,Z2641⟩,⟨⟨(R Z323 u5 5),Z4037,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1110 85),(R u46 (R u37 Z1910 37) 46),(R u127 Z2849 127)⟩,⟨⟨(R u15 Z519 15),Z4129,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u46 Z3166 46)⟩,⟨(R Z719 u110 110),Z1546,(R u46 Z2354 46),Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3936,(R u65 Z129 65),(R u65 Z129 65)⟩,Z990,Z1808,(R Z2695 u124 124)⟩,⟨⟨(R u1 Z414 1),(R Z4070 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1158 85),(R u37 Z1971 37),Z2892⟩,⟨⟨Z566,Z4152,Z566,Z566⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 Z3259 127)⟩,⟨(R (R u15 Z750 15) u143 143),Z1638,(R Z2430 u79 79),Z3651⟩⟩,⟨⟨⟨Z159,Z3957,Z159,Z159⟩,Z1033,Z1847,Z2766⟩,⟨⟨Z465,Z4088,Z465,Z465⟩,(R Z1206 u32 32),Z2020,(R u121 Z2931 121)⟩,⟨Z606,(R u21 Z1461 21),Z2256,Z3317⟩,⟨Z818,Z1656,(R u57 Z2490 57),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3901,(R u1 Z39 1),(R u1 Z39 1)⟩,Z904,Z1732,Z2591⟩,⟨⟨Z186,Z4021,Z186,Z186⟩,(R u21 Z1078 21),(R u101 Z1890 101),Z2803⟩,⟨⟨Z497,(R Z4115 u106 106),Z497,Z497⟩,(R u57 Z1242 57),Z2052,(R u121 Z3039 121)⟩,⟨(R u46 Z681 46),Z1532,(R u46 Z2340 46),Z3488⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3923,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z945 27),Z1775,Z2646⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4041,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1129,(R u101 Z1934 101),Z2859⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4135,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1325,(R u121 Z2106 121),(R Z3205 u110 110)⟩,⟨(R u15 Z725 15),Z1551,Z2387,Z3598⟩⟩,⟨⟨⟨Z146,Z3944,Z146,Z146⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1817,Z2700⟩,⟨⟨(R u65 Z437 65),(R Z4074 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1168 85),(R u101 Z1986 101),Z2906⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4159,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1431,Z2205,(R u127 Z3263 127)⟩,⟨(R u15 Z782 15),Z1642,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨Z163,(R Z3987 u32 32),Z163,Z163⟩,Z1039,Z1851,Z2771⟩,⟨⟨Z471,Z4093,Z471,Z471⟩,Z1216,Z2025,(R u121 Z2935 121)⟩,⟨Z613,(R u85 Z1487 85),(R (R Z2273 u106 106) u124 124),Z3322⟩,⟨Z822,(R u37 (R u1 Z1666 1) 37),Z2541,Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
