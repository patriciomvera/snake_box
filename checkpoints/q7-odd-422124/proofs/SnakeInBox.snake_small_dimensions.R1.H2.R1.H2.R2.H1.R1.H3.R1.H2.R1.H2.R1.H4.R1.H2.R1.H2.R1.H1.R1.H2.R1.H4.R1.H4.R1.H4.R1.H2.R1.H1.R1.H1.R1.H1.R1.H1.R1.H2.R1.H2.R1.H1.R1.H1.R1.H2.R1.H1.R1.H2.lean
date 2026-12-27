import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2080858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1638507) (lf 57349) (lf 57349)) (lf 1433773) (lf 16040730831) (lf 974931)) (node (lf 84122371432581) (lf 106114751766673) (lf 999917878962176150) (lf 3178761)) (node (lf 46732801187861) (lf 35738221912093) (lf 141302345490593) (lf 3318163)) (node (lf 106113677861009) (lf 118211393167559) (lf 132506789404841) (lf 14362001443))) (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 12396716465226540220432) (lf 1859795)) (node (lf 1171471) (lf 1466515) (lf 4501428942933745877018) (lf 3326235)) (node (lf 5838659603) (lf 4362592303) (lf 59930162520101) (lf 3187075)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 1925347) (lf 11275165736))) (node (node (lf 7231862348606289805445) (lf 7449600047) (lf 8855378520966094717072) (lf 8255152189)) (node (lf 6493974569610265067656) (lf 1581237) (lf 51132995575837) (lf 3178801)) (node (lf 14563877013) (lf 12953559217) (lf 1892455) (lf 85772107743256)) (node (lf 56628003282983) (lf 1794243) (lf 62129856897103) (lf 13087801408))) (node (node (lf 13355835527) (lf 26941055115281) (lf 50583239802900) (lf 137454927200446)) (node (lf 14161207443) (lf 8254906427) (lf 123710025162959) (lf 3227973)) (node (lf 8117414155484147122316) (lf 55531042086981) (lf 1071984270166769830) (lf 92369446043676)) (node (lf 468400752277372964) (lf 13758931085) (lf 62129722499121) (lf 15033172035)))) (node (node (node (node (lf 286727) (lf 15033172052) (lf 286727) (lf 286727)) (lf 1925295) (lf 13893165199) (lf 1007667)) (node (lf 110512261111941) (lf 132504104607889) (lf 123709622509769) (lf 3293453)) (node (lf 86321931657363) (lf 4094074925) (lf 9445746397716005191888) (lf 3342691)) (node (lf 864779649611399312) (lf 127007083520135) (lf 128108474212521) (lf 1925155))) (node (node (node (lf 4630683653) (lf 131956428636256) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 132506252353743) (lf 16443547829)) (node (lf 9961593105863934074886) (lf 33538661720085) (lf 14698569883) (lf 3260709)) (node (lf 10268893319) (lf 1581247) (lf 59930162274341) (lf 9663963152)) (node (lf 95119098552453) (lf 647245) (lf 7584194637) (lf 12080144436))) (node (node (lf 2617319431) (lf 11745419407) (lf 6107603027) (lf 8188035132)) (node (lf 7674638256168252850312) (lf 1581209) (lf 123709890863261) (lf 3162419)) (node (lf 1269787) (lf 17248559265) (lf 4353927054535982596166) (lf 105563317338136)) (node (lf 127005338443943) (lf 6241787981) (lf 13503516619794991923246) (lf 123158187999296))) (node (node (lf 7305658333200028598407) (lf 35737416572945) (lf 1761367) (lf 141303419248833)) (node (lf 15944596496403) (lf 12685107355) (lf 14967038159) (lf 3227975)) (node (lf 6375858199) (lf 125907840344261) (lf 7047274597) (lf 13423050780)) (node (lf 97318121824393) (lf 8707854109071898083468) (lf 508966138500743216) (lf 15435874371)))) (node (node (node (node (lf 1204357) (lf 1925204) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 62128917192783) (lf 549504032302579762)) (node (lf 7379454317793297612932) (lf 8855301943827363070096) (lf 123159866687688) (lf 3293455)) (node (lf 810731505810817156) (lf 106115557187741) (lf 9445746397715736690848) (lf 3309933)) (node (lf 811043) (lf 7896134315035445444742) (lf 1080992019110232232) (lf 11274838056))) (node (node (node (lf 10000343173) (lf 131956697071716) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 114912724066449) (lf 2056315)) (node (lf 44533509398541) (lf 32988905898004) (lf 6241869909) (lf 3227943)) (node (lf 14429642887) (lf 1581121) (lf 486445941139210276) (lf 9664225296)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 117659824472116))) (node (node (lf 4764917767) (lf 8781505959783715618958) (lf 14698602707) (lf 17248936127)) (node (lf 1812111379) (lf 12953395353) (lf 6510338139) (lf 3178813)) (node (lf 119859250946194) (lf 581699) (lf 4353927054535982366758) (lf 10201235480)) (node (lf 15503581351) (lf 5167947789) (lf 16175194319) (lf 15772155968))) (node (node (lf 22541666164743) (lf 91882494582086001678942224) (lf 531476438915366934) (lf 3195139)) (node (lf 46732801122323) (lf 1548349) (lf 53332622934096) (lf 3244363)) (node (lf 51681207468046) (lf 918844288368394372) (lf 7584161893) (lf 125354795368476)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 141303419314353) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 53331750395921) (lf 2007219)) (node (lf 95118293082253) (lf 3959840787) (lf 1794139) (lf 3293461)) (node (lf 47830433718291) (lf 864795044787683500) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 29139809902597) (lf 119310502125705) (lf 876643) (lf 117659019165736))) (node (node (node (lf 13221601413) (lf 16107044971) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 132506252353737) (lf 2056379)) (node (lf 360314359609671688) (lf 1564839) (lf 53332555767837) (lf 3244331)) (node (lf 1677901844) (lf 4362584124) (lf 8707908163813707907236) (lf 123154966773776)) (node (lf 1026919682362613892) (lf 1925325) (lf 130307497500845) (lf 12080472116))) (node (node (lf 11208302727) (lf 62125695688745) (lf 51132995625029) (lf 140754267521246)) (node (lf 5570224147) (lf 4094124083) (lf 6376087639) (lf 3277119)) (node (lf 51129237020685) (lf 1630403) (lf 131407143297191) (lf 126454038577176)) (node (lf 26940786663461) (lf 15906513101) (lf 131407143362735) (lf 688195))) (node (node (lf 9740061023700435124228) (lf 132504104607919) (lf 122610110881943) (lf 3285391)) (node (lf 29138736029701) (lf 4094124085) (lf 123710025212121) (lf 3211601)) (node (lf 123705863938201) (lf 56630151012359) (lf 132506789404901) (lf 12080021539)) (node (lf 483375) (lf 5302181903) (lf 9445818464107209818288) (lf 14362935382))))) (node (node (node (node (node (lf 155653) (lf 1925320) (lf 155653) (lf 155653)) (lf 1532077) (lf 14027448463) (lf 974899)) (node (lf 92918464454789) (lf 132504104607917) (lf 972895731106496662) (lf 3211529)) (node (lf 46732801122309) (lf 4362575917) (lf 123709890961617) (lf 3162467)) (node (lf 123705863905425) (lf 127007486189767) (lf 128108608430249) (lf 15033172003))) (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 123709085573321) (lf 1859763)) (node (lf 1140973575) (lf 1482805) (lf 14967087323) (lf 3178789)) (node (lf 5838659591) (lf 1432179870104240174) (lf 55531981545509) (lf 3219847)) (node (lf 88253503491431971867082756) (lf 8560262138234951729288) (lf 2056427) (lf 15771959336))) (node (node (lf 1105927) (lf 11879702695) (lf 8855446076609906966672) (lf 7315628093)) (node (lf 7674566190327676371080) (lf 1482921) (lf 6241820701) (lf 3211569)) (node (lf 10805780617) (lf 12953559201) (lf 61029808365639) (lf 10200834072)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 62129856897071) (lf 13423345728))) (node (node (lf 11208417415) (lf 62125695672361) (lf 46734747664404) (lf 17248952545)) (node (lf 14161240211) (lf 8254873627) (lf 15101321431) (lf 3293509)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 1071983720075411622) (lf 98966515908636)) (node (lf 468396903785332744) (lf 15906611405) (lf 508967238281003088) (lf 15033983072)))) (node (node (node (node (lf 548883) (lf 15301640276) (lf 548883) (lf 548883)) (lf 128655344124076) (lf 14966972559) (lf 811091)) (node (lf 110511187435657) (lf 7084346957107568115856) (lf 123709622509721) (lf 3162383)) (node (lf 99516339626131) (lf 4094074909) (lf 8302034753247350751392) (lf 3178861)) (node (lf 303139) (lf 127008023109831) (lf 132506789159081) (lf 16107044899))) (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 123709085573265) (lf 974951)) (node (lf 113811198713999) (lf 32988906012708) (lf 1810525) (lf 3309861)) (node (lf 118207768879239) (lf 12953575599) (lf 486445941139456068) (lf 92368640737296)) (node (lf 125905692598437) (lf 745549) (lf 7584194605) (lf 13087703092))) (node (node (lf 4764803079) (lf 16040452263) (lf 5704933395) (lf 67077457805372)) (node (lf 7674638256168252833928) (lf 1384601) (lf 121510666272924) (lf 3227955)) (node (lf 10404369013426366930962) (lf 9445602264933595480224) (lf 4353927054535982596134) (lf 10201096216)) (node (lf 11342766215) (lf 7315529805) (lf 16175194343) (lf 125357211287616))) (node (node (lf 1122313) (lf 62126769446953) (lf 52232641372183) (lf 141303352131776)) (node (lf 29138736029715) (lf 16845873339) (lf 1008928926708973774) (lf 3342663)) (node (lf 34086605471758) (lf 112713432342661) (lf 57731273498665) (lf 10469670940)) (node (lf 11342766217) (lf 1695823) (lf 132507192107241) (lf 15436636262)))) (node (node (node (node (lf 1597573) (lf 16107044948) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 53331750412305) (lf 2056437)) (node (lf 9887797121271134789636) (lf 1466419) (lf 123159866687640) (lf 3178773)) (node (lf 810733704834072708) (lf 103916399665309) (lf 9445746396616225063072) (lf 3342701)) (node (lf 1351717) (lf 8486430125394151096454) (lf 1925227) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 15435915366) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 132506252353741) (lf 1007707)) (node (lf 216182128902242312) (lf 12685058213) (lf 51133398294557) (lf 3326247)) (node (lf 963853893275631750) (lf 35738356260913) (lf 130307497681061) (lf 13422952464)) (node (lf 125906229502117) (lf 1695949) (lf 132507057823949) (lf 123157382692916))) (node (node (lf 4765048839) (lf 1450033) (lf 14430134419) (lf 17248805055)) (node (lf 3422724115) (lf 105565197238424) (lf 53332690001999) (lf 3277117)) (node (lf 1286173) (lf 680003) (lf 131407277777095) (lf 117657945423896)) (node (lf 15503515783) (lf 7315628109) (lf 16175194287) (lf 131954281152576))) (node (node (lf 22541666164741) (lf 91882494649641645491191824) (lf 531472590289027094) (lf 3227907)) (node (lf 15944596496389) (lf 35738222026805) (lf 6510329948) (lf 3293515)) (node (lf 51681207435278) (lf 1026932878448541828) (lf 62129454227497) (lf 126454307012636)) (node (lf 483373) (lf 5436465167) (lf 9445818464107210014928) (lf 16107044931)))) (node (node (node (node (lf 106662426886276) (lf 14362173526) (lf 106662426886276) (lf 106662426886276)) (lf 3984766962290204639244) (lf 62127843418129) (lf 2056419)) (node (lf 112710479126669) (lf 11289668610479358230546) (lf 6376104027) (lf 3244315)) (node (lf 1677910023) (lf 864795044787617948) (lf 15504023779) (lf 3309935)) (node (lf 55528894308389) (lf 114912455598217) (lf 1007723) (lf 123156577386536))) (node (node (node (lf 11074183301) (lf 16108052592) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 123709085524113) (lf 16846119099)) (node (lf 360314359609655304) (lf 1564823) (lf 6510321741) (lf 3260715)) (node (lf 13745371906056) (lf 35738289143856) (lf 9003056068993060733092) (lf 126453501706256)) (node (lf 1026919682631049348) (lf 1695939) (lf 1080994218401956012) (lf 15772057652))) (node (node (lf 13355786375) (lf 35737416622097) (lf 46734814781461) (lf 140754267521214)) (node (lf 10134659219) (lf 4094124059) (lf 6376054863) (lf 3350935)) (node (lf 6936696433977169445004) (lf 1728707) (lf 1071984270166999238) (lf 10201423896)) (node (lf 22542605918217) (lf 14027432077) (lf 16040714415) (lf 1597524))) (node (node (lf 110510650499207) (lf 132503030849681) (lf 118211661586583) (lf 3293443)) (node (lf 46730922074117) (lf 4094124061) (lf 141302345490653) (lf 3244369)) (node (lf 106113677893777) (lf 56630687883271) (lf 128108608659657) (lf 12885426211)) (node (lf 876591) (lf 7449862223) (lf 9445818464106941382832) (lf 15034024032))))) (node (node (node (node (node (lf 286725) (lf 16107765872) (lf 286725) (lf 286725)) (lf 1925293) (lf 14966972615) (lf 1007715)) (node (lf 110510650499205) (lf 132503030833297) (lf 999917878962077846) (lf 3227913)) (node (lf 83417800140907063963435012) (lf 4362575901) (lf 141302345474257) (lf 3228003)) (node (lf 123708011454617) (lf 127008023060679) (lf 132506789388489) (lf 15301640227))) (node (node (node (lf 1409392645) (lf 15033262176) (lf 1409392645) (lf 1409392645)) (lf 12684992677) (lf 132505178595529) (lf 1728691)) (node (lf 3154255887) (lf 33538661834773) (lf 16846135515) (lf 3195173)) (node (lf 10268893331) (lf 12953575611) (lf 59930430971973) (lf 83572547584016)) (node (lf 88255274378863047984037892) (lf 8560262142083443769480) (lf 1941613) (lf 131952670539816))) (node (node (lf 1006706695) (lf 12819243183) (lf 1728595) (lf 8188166236)) (node (lf 7674638247921714299016) (lf 1482905) (lf 105180088500219139439820828) (lf 3244337)) (node (lf 14563942553) (lf 17248559293) (lf 56631493189671) (lf 92369177608216)) (node (lf 10846892702916925472774) (lf 1679437) (lf 61029808201775) (lf 12885590080))) (node (node (lf 13355901063) (lf 35737416605713) (lf 414377900465750036) (lf 17248952513)) (node (lf 7748434236364146507923) (lf 4501284810151336230938) (lf 15101321423) (lf 3342661)) (node (lf 1812127759) (lf 11953868503918561476612) (lf 1908841) (lf 105563585773596)) (node (lf 468400752277372936) (lf 14832738445) (lf 508967238281003056) (lf 15301640259)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 16040714383) (lf 811059)) (node (lf 110512261177481) (lf 8855301943827497320616) (lf 119311441666201) (lf 3244303)) (node (lf 86321931657349) (lf 4094009373) (lf 9445746397716005191840) (lf 3195245)) (node (lf 319523) (lf 118211393151111) (lf 1080992019110461608) (lf 98967321215016))) (node (node (node (lf 2508919334607006007301) (lf 15301697636) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15906218125) (lf 123709085556937) (lf 974935)) (node (lf 113261375774854) (lf 32988906012692) (lf 53332555817045) (lf 3326245)) (node (lf 14429659287) (lf 1564859) (lf 486445941139456036) (lf 98965710602256)) (node (lf 125906229469349) (lf 876621) (lf 7315693645) (lf 13423247412))) (node (node (lf 4764852231) (lf 16040583343) (lf 6107619411) (lf 7248511036)) (node (lf 1204243) (lf 12953493657) (lf 1826911) (lf 3277107)) (node (lf 120409073885339) (lf 1597507) (lf 4058752127208773959718) (lf 13087473688)) (node (lf 15503532199) (lf 6241755205) (lf 132507192058063) (lf 126456722931776))) (node (node (lf 13745036271623) (lf 62125695639569) (lf 531476438915366982) (lf 3162371)) (node (lf 46730922074131) (lf 16845889723) (lf 1843297) (lf 3162443)) (node (lf 51678791516174) (lf 125907571875973) (lf 7584161895) (lf 117658213859356)) (node (lf 11879653541) (lf 5436465223) (lf 132507192107217) (lf 876611)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 62127843434513) (lf 2007267)) (node (lf 86321394720901) (lf 3959857203) (lf 119311374549144) (lf 3227925)) (node (lf 1237015) (lf 106115557073053) (lf 1859683) (lf 3211631)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 893035) (lf 13423149096))) (node (node (node (lf 13221568645) (lf 15772467302) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 123709085556881) (lf 1007675)) (node (lf 360297316978098184) (lf 12685058197) (lf 53332555767885) (lf 3162411)) (node (lf 1253401) (lf 35738289143856) (lf 9003074085041039229124) (lf 9664364560)) (node (lf 125906229436549) (lf 1679555) (lf 132507057823917) (lf 125356405981236))) (node (node (lf 9597689991) (lf 35737416622121) (lf 14698569875) (lf 16846282943)) (node (lf 5570207763) (lf 1531963) (lf 6510338135) (lf 3326269)) (node (lf 33537051025429) (lf 811075) (lf 131407277777063) (lf 123155503644696)) (node (lf 1035923583082487942) (lf 14027432133) (lf 16040911055) (lf 1638467))) (node (node (lf 22541666230281) (lf 132503030849705) (lf 531476438915268630) (lf 3252619)) (node (lf 29139004497941) (lf 35738222026781) (lf 6510329936) (lf 3342667)) (node (lf 88521223381137) (lf 1630279) (lf 7047258153) (lf 131951865233436)) (node (lf 876589) (lf 6375989319) (lf 9445818464107210014896) (lf 16107724912)))) (node (node (node (node (lf 1089541) (lf 15772336214) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 62128917192721) (lf 2056403)) (node (lf 112710479093893) (lf 1482931) (lf 6376087635) (lf 3277083)) (node (lf 5838675991) (lf 1564735) (lf 1876069) (lf 3342703)) (node (lf 55528088969221) (lf 8560262142083443769540) (lf 1941739) (lf 125355600674856))) (node (node (lf 13221666949) (lf 3154436111) (lf 132505178546321) (lf 8255283293)) (node (lf 88520417992841) (lf 12819161239) (lf 6510321693) (lf 3309867)) (node (lf 1677901832) (lf 4362584112) (lf 9003074083391570215076) (lf 15771762704)) (node (lf 1368103) (lf 1794255) (lf 1067481769849749676) (lf 131953475846196))) (node (node (lf 10134610055) (lf 62126769446959) (lf 51132995510293) (lf 140754267390142)) (node (lf 14161191059) (lf 8254890043) (lf 123710025195735) (lf 3178821)) (node (lf 8117288054694580748428) (lf 1859779) (lf 1071984270166999206) (lf 15771828248)) (node (lf 26940786647049) (lf 14832738501) (lf 8855513644349823500462) (lf 14362001475))) (node (node (lf 110511187370119) (lf 97318390276241) (lf 122609976533143) (lf 3326211)) (node (lf 46732801155093) (lf 35738221977645) (lf 141302345490649) (lf 3293521)) (node (lf 123705863938193) (lf 12027664488512300269574) (lf 128108608659625) (lf 1638435)) (node (lf 876603) (lf 14027448519) (lf 9445818463007429755056) (lf 15302459492))))) (node (node (node (node (node (lf 155655) (lf 14362001492) (lf 155655) (lf 155655)) (lf 1532079) (lf 16040714439) (lf 1007699)) (node (lf 110511187370117) (lf 132504104607913) (lf 999917328870719638) (lf 3244301)) (node (lf 83418980840616371454885892) (lf 33538661785629) (lf 141302345441489) (lf 3309923)) (node (lf 123708011454609) (lf 118210990497927) (lf 132506789388457) (lf 15435874339))) (node (node (node (lf 2483200005) (lf 15772418144) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 114912858284177) (lf 1126034062429536434)) (node (lf 5301739535) (lf 29140480991253) (lf 14832853147) (lf 3227941)) (node (lf 118207768879251) (lf 12953575611) (lf 57731139018789) (lf 85771570872336)) (node (lf 88255274414894044026257412) (lf 8560262142083443753096) (lf 7584194661) (lf 105565196386356))) (node (node (lf 1543577607) (lf 11879702671) (lf 5839167571) (lf 8188166204)) (node (lf 7674638256168252850316) (lf 1581225) (lf 123709890977949) (lf 3309873)) (node (lf 7969714099905612644488) (lf 17248559281) (lf 61029808136231) (lf 98966247473176)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 13503521126143666798638) (lf 117660629778496))) (node (node (lf 13356032135) (lf 62126769446957) (lf 50583239688212) (lf 17248821441)) (node (lf 1220629) (lf 12819341499) (lf 14967070935) (lf 3211591)) (node (lf 4228046863) (lf 11953940561512599404548) (lf 62129454243941) (lf 10469531676)) (node (lf 468400752277356552) (lf 15906480269) (lf 508967238012370992) (lf 15302418532)))) (node (node (node (node (lf 1106053) (lf 876628) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 1712209) (lf 679987)) (node (lf 110512261243017) (lf 8855301943827497287824) (lf 123709622395033) (lf 3260687)) (node (lf 99516339626117) (lf 95507501207548606221221916) (lf 9445746397716005126304) (lf 3244397)) (node (lf 417827) (lf 127008023044231) (lf 1049465172316979368) (lf 105564391079976))) (node (node (node (lf 9463472261) (lf 15772450916) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 132505178579145) (lf 7986798679)) (node (lf 26939175854089) (lf 29140413874196) (lf 6510321755) (lf 3211559)) (node (lf 14429642899) (lf 1564847) (lf 468429893160960036) (lf 105562780467216)) (node (lf 125905424130181) (lf 745551) (lf 7315693613) (lf 12080283700))) (node (node (lf 2617434119) (lf 16040452239) (lf 5839151123) (lf 17248936159)) (node (lf 1543675923) (lf 12148088985) (lf 53332690034775) (lf 3309875)) (node (lf 119859250954395) (lf 565315) (lf 4353900032388126785574) (lf 13423018008)) (node (lf 127004935774343) (lf 7315497029) (lf 132507192058031) (lf 12885778496))) (node (node (lf 22541129293831) (lf 62126769446929) (lf 423386199232135190) (lf 3187075)) (node (lf 46731190509587) (lf 9224227824150620029082) (lf 53332690051153) (lf 3195211)) (node (lf 51681207468054) (lf 125907840311429) (lf 7047274537) (lf 123155772080156)) (node (lf 15637815465) (lf 6376005711) (lf 141303419347153) (lf 1925187)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 62128917192781) (lf 2007251)) (node (lf 95117487743109) (lf 3557187603) (lf 123159866572952) (lf 3277077)) (node (lf 1677910035) (lf 103915996946589) (lf 6913040483) (lf 3244399)) (node (lf 55528357437477) (lf 119311039013063) (lf 909419) (lf 11274977320))) (node (node (node (lf 11074117765) (lf 131956831289446) (lf 11074117765) (lf 11074117765)) (lf 3288719375) (lf 132505178579089) (lf 2056411)) (node (lf 360314359609671692) (lf 9002857884217955877012) (lf 6510321749) (lf 3195179)) (node (lf 13745439023113) (lf 35738289143856) (lf 9003074085041039229092) (lf 117657408552976)) (node (lf 810742502202318980) (lf 1794253) (lf 132507057627309) (lf 126455917625396))) (node (node (lf 10134560903) (lf 26941189333009) (lf 981902380672499858) (lf 16040845503)) (node (lf 3422740499) (lf 4228358203) (lf 6510338127) (lf 3244351)) (node (lf 51129237069845) (lf 1614019) (lf 128108608413863) (lf 125354526933016)) (node (lf 1384489) (lf 14832771277) (lf 16040911023) (lf 1638595))) (node (node (lf 9739988966106397196292) (lf 106114751783057) (lf 122610110881991) (lf 3260675)) (node (lf 46731190542357) (lf 4362575931) (lf 6510313552) (lf 3178833)) (node (lf 106113677893785) (lf 56630687948871) (lf 7584161833) (lf 11274616867)) (node (lf 385059) (lf 7449731143) (lf 8892402629997261095088) (lf 1638484)))) (node (node (node (node (lf 1409359877) (lf 131955757547606) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 12396644407632502292496) (lf 2056371)) (node (lf 112711552966797) (lf 1532083) (lf 8255168603) (lf 3293467)) (node (lf 47830433718279) (lf 4362592315) (lf 59930162520133) (lf 3252619)) (node (lf 55528894341157) (lf 7969930299079227113608) (lf 1958123) (lf 126455112319016))) (node (node (lf 13221798021) (lf 7449468967) (lf 132506252353681) (lf 8255283261)) (node (lf 97317584773257) (lf 104465551376534) (lf 6241820749) (lf 3326251)) (node (lf 1677885448) (lf 4362567728) (lf 9003074085041038983332) (lf 131951059927056)) (node (lf 25841275035655) (lf 1925327) (lf 1957999) (lf 12885450816))) (node (node (lf 11208351879) (lf 35737416605737) (lf 50583239802948) (lf 140753462083774)) (node (lf 10403111059) (lf 4228341811) (lf 15101321435) (lf 3195205)) (node (lf 8117414157133615939724) (lf 1613893) (lf 1044962122311188646) (lf 131951596797976)) (node (lf 57727649128485) (lf 15906480325) (lf 1974385) (lf 14362894422))) (node (node (lf 110512261111943) (lf 132503030833321) (lf 999917878962176198) (lf 3350935)) (node (lf 46731190509573) (lf 4362575925) (lf 141302345490641) (lf 3178845)) (node (lf 123708011454621) (lf 12027736546106338197510) (lf 132506789404873) (lf 688163)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 1007735) (lf 15436677222))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f61bb84d308d9 0x117a41fc44708e1 0x82a420c6450c0e 0x144a193c3270656) (w 0x180423748438cce 0x11d626a846f88ea 0x11fa422c0fd0559 0x3f409c484789d2)) (q (w 0xf841ee81609093 0x14e430a853e9097 0x14fe311855c8a73 0x54230ac61d0cb1) (w 0x21360ae816305d2 0x213e301860f08e1 0x1212428c44708c1 0xab2429c4e10702))) (q (q (w 0x47423a485581ea 0xb3c166878e88eb 0x215e333850c859b 0x2166404848f0fed) (w 0x205242dc56d0bcd 0x1fe242ec7fb091a 0x217642e848b091e 0x1e3a42fc5cb0cb5)) (q (w 0x1d22430c2c90596 0x21843a28863858e 0x219e0e6855e90cb 0x1f0c3e68869870a) (w 0x157a435c7c70f1e 0x160c3e6486d870a 0x21ae3c787c310d6 0x1f22437c3850905)))) (q (q (q (w 0x1212438c7c3091e 0x19e43474873870e 0x1a3e27188728cf3 0x1e3243ac4390a25) (w 0xb3616687a705a2 0xec435e87010de5 0xe1c00d487783fe 0x7fc33f86be90f3)) (q (w 0x1a60e580688d7f 0xcf20e5c60d0a5d 0xb2c3c6487b863a 0x1d8243fc2c510fb) (w 0x87410548818596 0x221616587a09107 0x1d5a443c44708c5 0x1582444c75f0ae2))) (q (q (w 0xcb4105488b839a 0x1ecc0c287a6911b 0x21e61ac8878911f 0x5de0bc81770f91) (w 0x118a439c4dd10e5 0x1af40ff48918c1e 0x224e0cd82b08d7b 0x51a44ac5a70c99)) (q (w 0x25406048978116 0x226e137833e9133 0xab244ec63b0c4d 0x1c7c339489f8c1e) (w 0x228e00686b91143 0x14d429d82290b75 0x3445086f0914b 0x1c7c37848a18762))))) (q (q (q (q (w 0x22a6302852c914f 0x189a33ec67f0cf9 0x182c295467f8c6e 0xa7c31348ab88be) (w 0x22be0cd81e0915b 0x17d41fe85b70785 0x17ca458c3590bf6 0xcf2459c5fb0446)) (q (w 0x22cc2de48b584d6 0x18e410548b78be6 0x22ee17f833e9173 0x1d8a45ec5ab0c8d) (w 0x103c27b48bf81ee 0x230e2d286449183 0x19ce33a86730019 0x19d6157860f08c1))) (q (q (w 0x17d42fd83d90b79 0x231e03a813c918b 0x192244ec4511139 0x45409c48c985fe) (w 0x23361e786449197 0x82a467c0e708cd 0x228c0ff41c98392 0x234630482ac9147)) (q (w 0x234e46482ff01fa 0x234246ac78f0f1a 0x7fa468c8c905fe 0xc7433046b98d72) (w 0x1184303864491af 0x236e302852a91b3 0x82a378c6f10761 0x192246ec3170626)))) (q (q (q (w 0x238622f88df8c0e 0x1da2471c891055d 0xcc04848e581ee 0x23a607e82ae91cf) (w 0x118a45fc0fd117d 0x19b400648eb86be 0x12e4279466d8cde 0x23b6194865a8cdf)) (q (w 0x23a245cc5a31171 0x13ca477c18b031e 0xd7c22f48f1899a 0x23d614f82ee91e7) (w 0xc6e11582eb0635 0x31a47bc0f9027d 0x182432448f98132 0xab247ec2ad11f7))) (q (q (w 0x191247fc30b0202 0xc2432349018b4e 0xba418c49038b56 0x18e4196866085d3) (w 0x2416134833e8633 0x11b2483c30b0ec9 0xff428549098c0e 0x2436182833e9217)) (q (w 0x243e157860d0a59 0x24462fd83d90be9 0x1182124c2490159 0x17ac11749138986) (w 0x137423f45eb8506 0x114c241491588a2 0x138c32e4917825e 0x1d439949198652)))))) (q (q (q (q (q (w 0xc4418a820a9237 0x1be439186de8623 0x247628d855c8dbf 0x247e21484e10a21) (w 0x248626e84c70a19 0xe7a491c5a70c8d 0x138c23f492586be 0x24663338918924f)) (q (w 0x2142494c56f0ffd 0x914441492b8986 0x24b602d855e9107 0x17ea497c62d107d) (w 0x32498c5850872 0x138c242467d8cfa 0x23b630988ec9267 0x24d62bb85751061))) (q (q (w 0x152a446c32f1119 0xe241d249378a2e 0x24ee27184809273 0x24f618e85bf0cc1) (w 0x24fe13582690e7d 0x153a175c2eb0c4d 0x22e432d49418a2e 0x251608089129287)) (q (w 0x1f4a4a3c51b0ab5 0x24124a4c72f04da 0x174c45c494b860a 0x1da24a6c65f0cba) (w 0xc7432e494f860a 0xec445386e092a3 0x16a44a9c367114f 0x15dc40249558b4e)))) (q (q (q (w 0x2566489877492af 0xe5202fc05f0491 0x167c2ee424986b2 0xe4e1ac8392872b) (w 0x115a1c8c3590721 0xd5c1b9445786b6 0xdc61ab837086e7 0x16ea2eec48910a5)) (q (w 0x16742de45bb8b3a 0x16c62ca85b08b7b 0x71a0e2c18d0389 0x63c14d41c7831a) (w 0xd9e1a783668537 0xdfa1bec35106f9 0x62c0d1437f86a2 0x171e2cb85c68347))) (q (q (w 0x17221b2c34f06c9 0x166428c45c98b2e 0x6960c581a48a33 0x1a3a0d3c18b034d) (w 0x18bc41e468f8912 0x214e10288b0907b 0x2552458c4bd09e5 0x19ec00649558b2a)) (q (w 0x19c6338800c8cf7 0x7fa006c6770019 0x1adc0ff46778d6a 0x7fe35d81fe8d6b) (w 0xa6a35bc6cb0535 0x1b3c14d46bb8d9a 0xa6e364829a8d97 0xec2364c6ed0761))))) (q (q (q (q (w 0x1bcc1d846cd8dde 0xec637a83b08d9f 0x1462376c7050a31 0x1c1c28c46ef8e12) (w 0x146638185188de7 0x19da345c7210d15 0x1c8414d46778e42 0x1b2639086c88537)) (q (w 0x1a9228cc7210a31 0x1c8c38646a58e46 0x19c639186708deb 0x1b3235ac7230d69) (w 0x1c7c34246cd8e46 0x1a5638f86948d0b 0x1ac2353c71f0d4d 0x1c7c37046b18e3e))) (q (q (w 0x1ba638f86e88dc3 0x1bb235bc71f0d6d 0x1c6435446ed8e3e 0x3638c800c8d53) (w 0x1a220ffc71903fd 0x1c0434846898e02 0x1a6638086988d23 0x1b8a34fc7010d3d)) (q (w 0x1c0437e46e38e02 0x19ee380867a8dfb 0x1ab2367c7010d9d 0x1b6c35046ad8db6) (w 0x1ace36d86b28d43 0x6a36ac6db0da9 0xd6c00d43bb8776 0xd5e1ab801a86b7)))) (q (q (q (w 0x6a36dc7f10035 0xd6400d434d869a 0xd761ae801a86b3 0x6a1dac3b50035) (w 0x1e4c00d43c18782 0x1c0e3f3801a8e03 0x6a382c7d70035 0x1f0400d47078fb6)) (q (w 0x1c363fa801a8e13 0x6a38cc7df0035 0x1d3400d471f8fd6 0x1c8e3f1801a8e43) (w 0xf0a00dc7ab0035 0x4c1e140198032 0x5e00b83c28027 0x1bca1e1c1910ddd))) (q (q (w 0x64428c46ef8322 0x1bb60c886ec8a33 0x243a379c34f12a9 0x66c298474d8336) (w 0x66c0e582aa8f27 0x1eae2ba87fc8397 0x1f0614b82951145 0x1f5e15882ad0332)) (q (w 0x161421c836d074d 0x4a409283568fb7 0x16cc21985f28fbf 0x137c27280168fc7) (w 0x1fae08084628fcf 0x1fc621c858b0749 0x165410983cf10ed 0x1b3a3fac52d0a5e))))))) (q (q (q (q (q (q (w 0xcf2487c4db09b2 0xd641d1495584de 0x1f7e09281290fbe 0x256e3de85710f69) (w 0x204a4aec5710ff9 0x20da4afc80b0ae2 0x1d8a4b0c5690ae2 0x14224b1c2ff060a)) (q (w 0x15724b2c4e50852 0x79a4b3c5cb039a 0xaaa4b4c26d00ea 0x248c304896b8336) (w 0x25be36e836492db 0x25c629686050c89 0x25ce22584491141 0x13da4bac0f7027d))) (q (q (w 0x22441564977882e 0x7040e188a292f3 0xa0413b820a9147 0x104420b83b084ef) (w 0x25f6085870692f7 0x13ca4bfc0f3027d 0x9ac19f498189a2 0x16542cb85e49307)) (q (w 0x6340c581e0930b 0x262607b8460930f 0x3ec076811b0cf9 0x4e24c5c13f027a) (w 0x19f44c6c0ed022e 0x262e4c5807300e2 0x25ea4c7c4ad1301 0x15224c5c98f1316)))) (q (q (q (w 0x12d44bb49918c56 0x265600686969327 0x14ac296819d06c9 0xc06180833e932f) (w 0x19ea4ccc381108d 0x64384499b81d2 0x32a4cec013002e 0xb24cfc095010a)) (q (w 0x67403980fb06c6 0x1c408d813c805b 0x64429687849343 0x263c4bd49a38316) (w 0x269e2d3852a934b 0x26a61a783550fca 0x191a4d5c4b709ed 0xc3a4d6c5950b36))) (q (q (w 0x1afc4bd49af8da2 0x191427b863305ba 0x12dc4b849b18c9a 0x269427b49b38b4e) (w 0x26d626b84f4934b 0x169c4d849b792f6 0x1dec3e787c5096e 0x96413182c10f96)) (q (w 0x26e62bb89a904d6 0x18cc16e86c9135d 0x19343228411082e 0x26cc2d381970bd2) (w 0x19824ddc4b7130a 0x26fe26689bd8652 0xec42f383fb09e9 0x262a4e0c98512f6))))) (q (q (q (q (w 0x26a425b84f7130e 0x15dc4dc898b930a 0x18cc45389969387 0x7e42e448a78c0a) (w 0x6f40f08197061e 0x145c40683850ac6 0x1b7438a89970a2a 0x25ec36486cd0daa)) (q (w 0x248c32284af097a 0x104420b85bf114e 0x169c2f485e50fee 0xa8c19889c31016) (w 0x15dc4dc89851352 0xcf412089b09387 0x169c4dd81970bca 0x26ee25b89851366))) (q (q (w 0x1afc4d884af1381 0xbdc18184170482 0xcfc19e85e90bca 0x262c40587c50b4e) (w 0x26e44c389851386 0x19124c5c5771352 0x26c64d889b98b36 0x26c64d885e109ed)) (q (w 0x79c298807306c9 0x90419e830e9387 0x270c0cb85c903f2 0x1b7438a89970a2e) (w 0x270436486cd0daa 0x248c32284af097a 0x17942088417114e 0x1b564c285a70bd2)))) (q (q (q (w 0xbec453c6350c91 0x265e25b880685f7 0x1e0412c82631362 0x118407b89ba9363) (w 0x1b5425b86450c0e 0x1e0440b85a71362 0x15dc15189a91316 0xd4c1a7845e8dab)) (q (w 0x263c08d88a09317 0x26c614e82b69353 0x1c409e804f03c5 0x1be44c786cc9377) (w 0x19dc36046f98842 0x1b2437b49c184e6 0x1b924e3c421138b 0xd3c01483650cfa))) (q (q (w 0x272e014813e9393 0x14b24e6c2690f89 0x1adc35c49cf8b32 0x18342a746b785be) (w 0x26e62ca89b893a3 0x78a4e9c5170c21 0x19324eac18d0316 0x27662d789d78422)) (q (w 0x276e2d683611155 0x13dc1f789b90df1 0x10824eec9db1316 0xbdc45349df8dfa) (w 0xb407689a893c3 0x2c409f813d13aa 0x262c4ed89dd00ea 0xb627b83ef1372)))))) (q (q (q (q (q (w 0x1bf432285ad0841 0x9cc4e086c70c6a 0x13dc1f789d91372 0x16942e585f88163) (w 0x153429586650fd2 0xd3c1aa87f30f7e 0x13444e3454d86a2 0x103c2a683ef1372)) (q (w 0x236c322454d89ee 0x15324d4c5ad078e 0x94c05882390466 0x1b1a058c4f71352) (w 0x14bc13983650dc6 0x140c5819103ee 0x13dc4d489d90162 0x26e44ef86bc8163))) (q (q (w 0x278427b89a907de 0xd9436f84208a9b 0x140c581910a5e 0x276405882550a9a) (w 0x1627b89a907de 0x2732058c995020d 0x1b5401680050582 0x1442a7400589e6)) (q (w 0x8e411989368d8f 0x1cc07d813e8dbf 0x273628b852c932b 0x1184233836112e5) (w 0xfec2a449d59316 0x272a4eec3f513b3 0x13c36349cb80e6 0x277e1e383648d8f)))) (q (q (q (w 0x14aa4f1c5cb0bf5 0x52c0b849e58a2e 0x5cc1f980a893cf 0x1b1413981f30646) (w 0xc8a0b9c6d70d1a 0x1b0436c827303e6 0xfcc054868b0cf2 0x19cc068816f02da)) (q (w 0x4f409c807302e6 0x46c05841739342 0x1a2e1e9852a8cf3 0x156a4f4c5cb0cbd) (w 0x172c2bf89eb870a 0x18ac28b86c693db 0xce416d817093df 0x268433986b9063e))) (q (q (w 0x2506315894093e3 0x14c24f9c11713e1 0x1b7413983650b5e 0x16544e743658d82) (w 0x18f42908610939f 0x236e46d864693eb 0x4f409f80cf0cf1 0x1dfc15181dd033a)) (q (w 0x19e625b84bd0fb2 0x13d24fbc0cf0161 0x135c4f889f987e6 0xd5a4f8c67d0762) (w 0x45c4f849fb807e 0x1dfc3ec84af0976 0x27c64dd89cf096e 0xce4357831f0d69))))) (q (q (q (q (w 0x14c428b8643038e 0x1cc4e581e30a5e 0x12dc3bf89f1139e 0xc7c19c49f19376) (w 0xfcc0b649fd85ee 0x27f443b84d709ea 0x1cc05880d102db 0xa8c4f8813d0272)) (q (w 0x1dfc3ec84af0976 0x26ec4e784b7097a 0x1433c825504be 0x279e11b89e693e3) (w 0xd9426b81f9046a 0x19f4336869d0762 0x273c3bf8117001a 0x9cc35886c48d3b))) (q (q (w 0x8cc28b8213038e 0x272c0f1852f0a62 0x2d2298c69d00e6 0x1abc3668413014e) (w 0x272c2978517038e 0x4fc06780b1004a 0x14c403a825703c6 0x964e7877f0546)) (q (w 0x1b2426b817309e9 0x1d403989cf06ca 0x8dc0b540a7827a 0x2c406880a7046a) (w 0x9409e813900e6 0x27c43bf82a31376 0x12bc25e87d90cf2 0x1b5400284b70976)))) (q (q (q (w 0x1425b880a800b 0x29e07382b6804b 0x11820b9c02703c5 0x26ea06cc0ed01b2) (w 0x1ae433d86a7034e 0x3641b2c9e10d7a 0x1f943c2882d0546 0x3b41b24531932a)) (q (w 0x20b415185310272 0x97c12a87e50f0a 0x1f2a1b2c80b132a 0x84c4eb45318582) (w 0x941b285308cf3 0x6744f94005800a 0x5a427a83f31386 0x261c43b86770dba))) (q (q (w 0x9619f833d05ae 0x197433085cb0cd5 0xcf4190802486cb 0x344190816c804b) (w 0x4e403980710162 0x261c1518025027a 0x203c19f8303067a 0x12ec25784bd0c86)) (q (w 0x1cc0f34025867e 0x1f64012416d833a 0xfce3158936804b 0x92298c3210679) (w 0x27da012c005096e 0x79409e813f009e 0xb043e2469d930e 0x172c2b04025804a)))))))) (q (q (q (q (q (q (q (w 0x270e332834a9377 0x1532012c4b70049 0xcfc4c383210606 0x1a7403a84f3067a) (w 0xa8c3e2816d0fb2 0x5b601280050daa 0x26722a6c90d0f89 0x15340b6469d8fa2)) (q (w 0x19cc37d416d800a 0x1d44ea842101da 0x22aa2a6c98b00e2 0x191237dc3c70796) (w 0x1bc422f849f0a52 0x364027867312e6 0x153409e81e703ca 0xfbc4c589951372))) (q (q (w 0x13dc27986fb01b3 0xb040b6454d930e 0x1436a854c82db 0xafa002c16d004a) (w 0x641ac4025837a 0xf1c1e5884082db 0x26844c688a08a9b 0xfbc2a68995131e)) (q (w 0x20b425b84f709e6 0x267640587e50f0a 0x272e36787110b61 0x121a002c0051339) (w 0x13ca4cec661057a 0x275e26689d5896e 0x156c30d8621133a 0x159440589bb0b96)))) (q (q (q (w 0x15bc4158385126a 0x1600285750f56 0x1af24f8c6330c91 0x15724f9c25504be) (w 0x201a4fbc5cf03a2 0x265c2ba84f3005a 0x364403402d902e 0x13cc27b89a9005a)) (q (w 0x205c4cb85750f02 0x4c00b8718805b 0xb206cc81d0032 0x312002c0050daa) (w 0x18842ad402d815a 0x15fc1c285cb090e 0x1b5630d8660818b 0x26ec062855b057a))) (q (q (w 0x12824cbc3850b96 0x112422f49ff82aa 0x1994193894c9403 0x9e419389429407) (w 0x265a4a1c6650506 0x172c48849978afe 0x19942e589430afe 0x26344ca8672940b)) (q (w 0x76429749a19342 0x28262d385e8940f 0x82a20cc41909ed 0x196213cc28304f2) (w 0x157a505c59f0b46 0x22aa506c4870c42 0x5b2507c4b70b4e 0x1c320b6c381070e))))) (q (q (q (q (w 0x284641d8019002e 0xe9a509c97b09ed 0x191250ac43106d6 0xc0c19f4a178c66) (w 0x286e1c284849433 0xe7250ac0851429 0xe7250ec3a5006a 0x9341ca4a1f86e6)) (q (w 0xdac218839e9443 0x4c42424a23810a 0x114c1ad4a25870e 0x28a62e888b6944f) (w 0x244a298c25b0a61 0xbc40534a2b81ee 0x28b636f833c814f 0x52a517c98b0fb1))) (q (q (w 0x277427a4a3181a2 0x28ce029837c93bb 0x16c41b386e30e21 0x118410c8029146b) (w 0x16b41b08840946f 0xfc41f685488b5b 0x31a4eec9dd1083 0x17da017c0c9005e)) (q (w 0x28ee2c08a398b96 0x1daa51ec265067d 0x12f43b54a3f860a 0x139c23f4a41896e) (w 0x172c2bf855a9487 0x259e2c08966948b 0x291e1b180fb08cd 0x181433085bf0a95)))) (q (q (q (w 0x292631586490c62 0xe42525c2ff0c8d 0x2936032840508fa 0x11b2527c4050491) (w 0x169c46d4a51899a 0x250e2e5894294a7 0x17f2496c0591259 0xbfc5294a558b66)) (q (w 0x295e096848094a7 0x29663ce85710f49 0x13da52dc4d509e5 0x1ab44bd4a5d883a) (w 0xd8c0d184f7131e 0x298620783a094bf 0x298e33686dd06cd 0x1c02532c4d509e1))) (q (q (w 0x13d2533c109021a 0x42c3804a6989aa 0x29b6317883e94d7 0x269a537c0fd08c1) (w 0x10e42fe4a718a2e 0x145c2b3852c94e7 0x29ae0878a6a94eb 0x29de25784cf09e5)) (q (w 0x29e61818679067d 0x122453dc4390a21 0x126c24e846094fb 0xd4c07e8462893b) (w 0xbfc4b64a7f869e 0x2a0607b813892db 0x4e2541c4b71315 0x12e42334a8581ea)))))) (q (q (q (q (q (w 0x174c32f4a8781ee 0x10e424485089513 0x2a362b4852a9517 0x1f52547c43f0a1d) (w 0xe0c2ad4a918872 0x14ba54ac5d51527 0x172c32c4a978aea 0x242e270890a9533)) (q (w 0x11ca54dc09d1099 0x197a54ec35306a2 0x2a862e88a9f89ca 0x2a8e00c80130699) (w 0x2a963ec84ab1315 0xd541a7819b152d 0x287e50e8a1e952f 0xcf2553c27f1221))) (q (q (w 0x16fc2a44aa984d2 0x11fc03284809557 0xe361c68484955b 0x1972557c0630905) (w 0x157a510c6591442 0x73e1c4851b039e 0x142a558c61d1559 0xda41cf4ab3885a)) (q (w 0x1d409f4ab5885a 0x5a55cc0f7156f 0x1422439c5dd10e6 0x5c5514abb89c6) (w 0x4ac1c64aa38fde 0x2af604387da871b 0x4ac1c38ab510e5 0x39c0a3487380fa)))) (q (q (q (w 0x2afe11685ba956b 0x197a560c51b0a75 0xe7a561c3ff0802 0xe142b04ac5810e) (w 0x22f618188bc958f 0x2ab2564c22b0b75 0x9ac2f34acb88a2 0x2b3e17f82aa959b)) (q (w 0x1fa2568c45310dd 0x64c29c4ad38a9e 0x2b5e0eb858e95ab 0x117a56cc07d0775) (w 0xd3c5464adb896e 0x2b641d14a8d86aa 0x1fbc0b68aa3122e 0x1144273848095b3))) (q (q (w 0x2b660968ad915bb 0x75456fc31d057d 0x1efc0db820112aa 0xa8416482c50596) (w 0x1fcc3988539069a 0x10c41ec8387070a 0x4b41d383a3085e 0x6f40f24ad995b2)) (q (w 0xcf418e82bf15c3 0x15bc16487bf04d2 0xa84229886f0fd2 0x1f43c88731069a) (w 0x2b64035808f0116 0x1144240486f825a 0x10bc49f88ba95b3 0x1e4456e8aa3142a))))) (q (q (q (q (w 0xb1416587bf0f52 0xe9c1d183fd0592 0x1f54437812d010e 0xaa40b4833490df) (w 0x79c231847308da 0x18b41a7835306a2 0x1f8421c850a82d3 0x11b425584cd09aa)) (q (w 0xd3c1a9835108be 0x1f640b485770fe6 0x1f54045873104d2 0xb243df806b0286) (w 0xb143d482cb0f22 0x50e43787dd0c5a 0x1f820b4c439074d 0x1d9c50ac17909aa))) (q (q (w 0x39c0808115028e 0xd44231847308da 0x1f64316834f06a6 0x1f7416287a90286) (w 0x1354236414390de 0x18b41a9835110df 0x2b9617f833895c7 0x18b42394ae7863a)) (q (w 0xd4408a812d0fba 0x138c3f04ae986a6 0x2bb62408aeb9506 0xd440de855715a5) (w 0xce2569c56506aa 0x121456982bf063a 0x15ec3ea4ad395d6 0x1894569862b0fd2)))) (q (q (q (w 0xb143d482ff15da 0x50c3ec82c90f7e 0x79c154833e95a7 0x1f542c2808b127e) (w 0x39c50a814700d6 0x1fac3b3846308da 0x2b4c3ee862d0fb2 0x15941a7835306a2)) (q (w 0x1e4416487bf0286 0x50e16287a90596 0x50a3f5c62d1539 0x123c3ea414395d2) (w 0x2a7654187d8942b 0x1f82569c26b1175 0x50e54e8143142a 0xe9a50aca970f21))) (q (q (w 0xb2c50a4a97811e 0x1ea20a1c1430fca 0x24ea0a1c143058a 0x2a0c3f04a1588a6) (w 0x11441ea8aa2953b 0x138c49d890b0a16 0x50e0a1848b1266 0x1efc16288bb0f51)) (q (w 0x1e44135890b8592 0x2a8e16487bf0596 0x11b421f84cd0a1d 0x9a43ee87310c5a) (w 0x1fcc48586630286 0x1d9c0bc8ae91546 0x118c22f81010956 0xd3c1a983510fc2))))))) (q (q (q (q (q (q (w 0xb2c3c882c90f7e 0x50e3ec82c50f52 0x50a485c2f1067d 0x6da0a1c7d91506) (w 0x4742394aa3844e 0xd4c1a887dd15d3 0x2a72575c1430e96 0x2bac54ec7d50912)) (q (w 0x2a743ec4aeb8fb2 0x2a76575862d0fba 0xdca573cae70cc1 0xdce1ce8a1d07be) (w 0x198c1d984291451 0x4c00c87069453 0x289a575c811002e 0x289e2428481071e))) (q (q (w 0x2bb6264809b02b9 0x922577c44708e5 0xe741d3840700b6 0xf4c24d83b095e3) (w 0xfe01f81b695e7 0x15242a7823f0389 0x2bde28d886695eb 0x2be607881030cf9)) (q (w 0x1c8257dc4b711c1 0x1d7400980170032 0x20ec0098a1095fb 0x1f063e082ac9423) (w 0x11c2521c4511485 0x2bfe223862d023a 0x20c0d4827d03e1 0x4b424584848107)))) (q (q (q (w 0x2c0e2dc853c9603 0xe5257bc57d15ed 0xdfa582c24f081a 0x63c5674b0787da) (w 0xb0c3bb4b098316 0x4b42414b0b8ade 0x2c3e1828338961b 0x1e0c24984690009)) (q (w 0xdd41cf85f90cc6 0x152c2a7835f0b7e 0x1e1c29785a50c56 0x15fc21e87851346) (w 0x1ac3c587290b0a 0x78c129826b04d2 0x1dec3a1877d130e 0xb0c16082c50eee))) (q (q (w 0x15940c8818b031a 0x2c4e13589869623 0x24aa58ac4e31601 0x74448e4b1781ee) (w 0x1e142d2852c923b 0x173c21e891d0bee 0x9a43be878b0e52 0x62c4c3825304d6)) (q (w 0x173c48e4b198322 0x15dc2ba878b0f0a 0x1df258cc7871632 0x7445888561070a) (w 0x1dea58dc5d70f02 0x1ddc2b782c11626 0x1ba438b4b138586 0x152c1fb85c706fa))))) (q (q (q (q (w 0x644004818d0a9e 0x1ddc2b7862b03ee 0x263c38b130586 0x198c24941f79636) (w 0x1ca421e85fb074a 0x1ac1ba85bf0f16 0x152c129826b04d2 0x6344c381e30a9e)) (q (w 0x18b423481910316 0x2c44585877d06fb 0xb140fb82c30eee 0x1dec58c82c10ef6) (w 0xb0c3bb8b110582 0x18b44f6878083ef 0x2c2e28d89ec8e2f 0x15bc3c385750f0a))) (q (q (w 0x2c4e2bb878b0efa 0x18c430884470efd 0x1e2c38b8191031e 0x15d43c2851b0aee) (w 0x1ddc2b787870efa 0x13543c1418f8586 0x11b426686150cc6 0xdd40c78627088a)) (q (w 0x146c38b85cb0ab6 0x1e2c3be856f0f0e 0x18a458987810aee 0xb0c3bb85750f0a) (w 0x28e20c7c29d1622 0xdf43c58787087a 0x2c44160877b04d6 0x1ca43be898704a6)))) (q (q (q (w 0x78c162874300ea 0x1ddc0c7818b031a 0x22e431347178586 0xc62589c4451473) (w 0xdd4589846d099a 0x146c10585cb0ab6 0x1e1c4d186290b6a 0x1dec135837d0f16)) (q (w 0x18b438b85a50582 0x7dc588829d0f12 0x63c162877d130e 0x220fbc2c30eee) (w 0x7dc3c0877d1616 0x260c785a51346 0x1e2c13582c10ef5 0x1ddc0c789870012))) (q (q (w 0x18ac2a540098586 0x17dc2df8b0b0f0e 0x1dec135878b087a 0xb041298191031a) (w 0x63c16187771622 0x10ec24483a686fb 0x14297878306be 0x1e04004837d0f0a)) (q (w 0x1d43be872903ee 0x78c03582c50e86 0x6440c5818d130e 0x63c16187771622) (w 0x62e28d89ea8013 0x121a0c6c3df06e1 0x29820c7c6610c3a 0x12dc428419180d6)))))) (q (q (q (q (q (w 0xdf62d8864683ef 0xe4238bc115090d 0x1ca6433855d080e 0x1dde0048b090ef1) (w 0x1dde3bb82c90ef5 0x1d0a3bdc37515ed 0x1de43bf877711de 0x123c43a40098012)) (q (w 0x1dde04781468e87 0x21a23bcc4b711f9 0x49c568477d8a36 0x60c21f85108eff) (w 0x5f421d899e8f03 0x50e0a1874a8f07 0x1bb2377c3550ddd 0xd541e146ed86aa))) (q (q (w 0x14661aa85188787 0x50a3a5c3e7157d 0x12343bf478594fe 0x1e1e33189648eff) (w 0xfca3c4c5691281 0x15a44f743f38ad2 0x21a62478abc8f17 0x2bca43ac17d15d9)) (q (w 0x15f43be48ef8b2a 0x25062b489cc8efb 0x21ca2d6c4bf0b59 0xefc5144873891a) (w 0x25962b889a6877f 0x28624c3c62d15dd 0x80414849a384ce 0xee4502428f851e)))) (q (q (q (w 0xee625f89da8523 0x26a237dc3c90df5 0x12fc2a649a78792 0x15bc2ba882a8a9b) (w 0xf741f0815e9353 0x12b425a83b093b7 0x145c0cd852e896b 0x24079899a93df)) (q (w 0x266e494879481e7 0x27ba48dc91b0e9d 0x68415749ef8ad2 0x70c03881e2940b) (w 0x29860048a629453 0x11ca531c663151d 0x125253fc44f0232 0x2a3e286850f0872))) (q (q (w 0x2af6271848b0f01 0x272255fc0490389 0x2409f813d019e 0x2bb608c847095a3) (w 0x11b408c83771141 0x121a450c00914da 0x12c422f4a6d88a2 0x19f45308aef8762)) (q (w 0x233422f4af38012 0x1a4c0824b09897e 0x69a588c0090cda 0x25744024b13841e) (w 0x2c662eb856092bb 0x143a58dc4e3090d 0x143a58ec4330992 0x245258fc42309ca))))) (q (q (q (q (w 0x13642384915870a 0x1bac1bf4b21823a 0x211614a88449647 0x2c9621a842b0025) (w 0x13ca593c11d0279 0x1f5a594c4f50792 0x2445147d78012 0x1fd600487f49147)) (q (w 0x32336c0090cd9 0x24338400d8012 0x25ce00489728ce3 0x19ca33ec0090cf9) (w 0x2433d46738012 0x1af600486bc8cf7 0x1ae235fc0090d7d 0x2433b46b98012))) (q (q (w 0x1ad600486b48cef 0x21da0ffc00903fd 0x2435b48778012 0x27ce00489f28d6f) (w 0x26824e0c0091381 0x2405849a18012 0x272600489c88163 0x2be23e0c0090f81)) (q (w 0x15ec0c540098012 0x2be633d86bc8317 0x5be06780d102dd 0x271c595c26510ed) (w 0x2cbe0548170965b 0x146c0e6857d0ab9 0x2cce0a881609663 0xee008803b006e)))) (q (q (q (w 0x1e459ac66d0d01 0x1af434d89e6966f 0x7124f3c67b0ce6 0x1c8a0e2c6b90d62) (w 0x209c00c8013002e 0x2cee33e83b09673 0x5ec1a54b3d87da 0x114c0978480967f)) (q (w 0x2d0e07a876a9683 0x2d16116822b02c5 0x131636486ff0989 0x20413b80970181) (w 0x2d1e08e81388dff 0x225a5a4c11b0ce5 0x33c5884b4b891a 0x134c26786f0969b))) (q (q (w 0x130c08088fc969f 0x2d4e446866096a3 0x15725aac4b708c1 0x138c5054b578af2) (w 0x1bc4374837e9417 0x2d6e07e813a96b3 0x2d762cf85a30cb5 0x107a5afc3290cca)) (q (w 0xca45ae4b61938a 0x21da5b1c34716bb 0x12dc4084b658b56 0x1d40f24b6789ee) (w 0x2dae00287ba96d3 0x14d2591c67d1645 0x17ca01fc537007e 0x167c21f8b6d8cc6))))))))) (q (q (q (q (q (q (q (q (w 0x21ec3304b6f8b3a 0x434084835896e3 0x196a084c175028e 0x168c5b84b7390f6) (w 0x167c2d188d696e3 0x2dc62cf8b7096eb 0x2d8c3e882531175 0x2b7e08a8ade96ef)) (q (w 0x167c2d184e30cc1 0xec4090867c96f3 0x2df616187ba96f7 0x8642964b7796ee) (w 0xbf435f4b7f842a 0x22c1d24b8185e6 0xa5414b88a29707 0x2e1e1818876970b))) (q (q (w 0x21ea5c1c48d1705 0x2d8c3e88b8984a6 0x2cd659a80769717 0x20425c6c215067d) (w 0x19842668b8f93aa 0x209c2cf85a31716 0x2ddc145828d16de 0xa2e104820516c6)) (q (w 0x167c2d18b8b0cb5 0x8240f7828c96df 0xa2c5b785f1040a 0x1a9c35c41ef96c6) (w 0x12c432242058346 0xa2e4ef82098c66 0x2ad22f8c4cd15fd 0x111c4978461022a)))) (q (q (q (w 0x1640f481d493bf 0x7a60338aae80b3 0x2de2557c6bf0e39 0x170c43b4ab5863a) (w 0x2dbe25b88d296c7 0xe4a5bbc0fd12f1 0xa541554b8b80c2 0x20ec5af87d09723)) (q (w 0x1eec593800496bf 0x2e5633b870a9727 0x209a5cbc663104d 0x103c5ccc43916ce) (w 0x16742cf858b0bee 0x27ba5cdc80303de 0x1e2c5b78ad195a2 0x2e4e4178b93027a))) (q (q (w 0x192426782ff16d5 0x271c31984af09e6 0x269c4ee8b9300ea 0x17dc2c2882f0a2e) (w 0x18ac2b78b67081e 0x1fbc2ce85930b3e 0x20be401883b03de 0x17dc40e840f14d1)) (q (w 0x20bc41a857f13da 0x7bc2d0859d0b3e 0x20ec5cd87a31006 0x6741b1852e8b43) (w 0x70c1bd8788905f 0x20ec2d08b96906b 0x200a2d0cb5f0eba 0x167c2fc840f1732))))) (q (q (q (q (w 0x168441d81ef0b3a 0x200e21d850a8b43 0x20fa5afc26b066d 0xcf43e84b67823a) (w 0x2de43338b6b863a 0x1d745b3881d1416 0x24645b58b789417 0x168c505862d103a)) (q (w 0x2d763338b5c9417 0x2de61358b6b8fa2 0x282e2d087a31416 0x282c5b584cd16e1) (w 0x20442d087a316f2 0x13345ba4811904e 0x18cc24d86449417 0x13d4257897a96e3))) (q (q (w 0x2e3c4084b7589e6 0x46408f867c9023 0x2e4e505881096f3 0x2e4c19e89bd0fa1) (w 0x167c2d18811099a 0x18d417c86469727 0x1f444df8810972f 0x168c3d18b9304d6)) (q (w 0xaaa408c5a10b3e 0x7c05849bf8a52 0xbfc182804b089e 0xcfc23784710272) (w 0x2d9c3f78b27023a 0x19ca5b3c75d0c5a 0x4e4025844f003e 0x47435c846f08e2)))) (q (q (q (w 0x1fbc2c98b2713fa 0x974133875d0c5a 0x209a2c9cb670b42 0x164e2c987d116ba) (w 0x164c40e8ab5104d 0xce417f8b7c8ebb 0x20442d189190fa2 0x1d742c9881d104e)) (q (w 0x1d761af88868b27 0x12522c9cb8f0b25 0x1fbe287850d0876 0x20463dd82c31021) (w 0x13342cf85a315cd 0x209c5b588110b26 0x1984194866a9023 0x177c2cf85a30cb2))) (q (q (w 0x20442768593099a 0x168c4de45938b42 0x111c58445a18b3e 0x204616285928b47) (w 0x1cf4331843f0bf1 0x167c13582691076 0xbfc19f81ef0b3a 0x7bc16587a283df)) (q (w 0x20443dd87d10b26 0x7be4138b5d104e 0x10622c9c6050a95 0x264c43b44198976) (w 0x8ec120854a8b3b 0x78414980248b3f 0x2e3c0f7473d8556 0x1e8e40887ba83df)))))) (q (q (q (q (q (w 0x1e8c5728a0b03dd 0x13342d047a38fa2 0x19ca0f7c1ef0f46 0xfdc2f345a18206) (w 0x1b3c0cb86bc8f47 0x1f4602981e48f77 0x1e8a408c37f0096 0xfbc2f347a387da)) (q (w 0x1445a6481d87f6 0x18b4497846d104f 0x2c9a41dc143088e 0x48433849bd8096) (w 0x1e8c02888110dce 0xd8c1a7892f08da 0x1e8e316844708c6 0x17a420f85310b91))) (q (q (w 0x1bdc38d85a70bca 0x127440e86c90d9e 0xd3c13589850f46 0x111c2318461079a) (w 0x1c6e01581e68def 0x8ec16b82150d79 0xcfc0f281e70cf6 0x1e8e09b811f067a)) (q (w 0x282e0f08b8d034d 0x2de433e837b08e5 0x7940238986956b 0xcda0e1c1c306f6) (w 0x2b9e36582df05b2 0xd8422f88ef0a55 0x11cc1fa849f0de2 0x111c31687a3107e)))) (q (q (q (w 0x18442cd80ed01f6 0x2ad433d867315ce 0x3b407d84470c5a 0xcfa0e1c5170386) (w 0x70c4c58a8d0c86 0xd84345845e8387 0x7f435d86108d17 0xfec49b46bb8b36)) (q (w 0x14bc37888a103b2 0x1af44f0845d0962 0x145c12a825f088e 0x3b407d86730cf6) (w 0x3ec223800d0d76 0x1e22297c51701da 0x14bc1a8834f140e 0x18b428b88350d16))) (q (q (w 0xce23c4c2a3088e 0x18d417b861105be 0x3ec223867b0d7a 0xd9c57742df81da) (w 0xddc4ec4a078dca 0x19cc35d86f11142 0x124a450c447001a 0x124e1d183a10872)) (q (w 0x1e2415181c3168d 0x1c43e84789968e 0x1f465bc867d08e6 0x276623983f506fd) (w 0x20fc23983f51021 0x7ec3d14a8d888e 0x79433886af038e 0x1bac5468137023e))))) (q (q (q (q (w 0x3ec223862d0fa2 0x4743f54a8d81da 0x166435d4ae7951a 0x2bfc08e89d895df) (w 0x111c316867d0dd6 0x2c9a4ecc0ed01f6 0x27664ec8b5d80e2 0x181429082f70c8d)) (q (w 0x71c16f86b903c6 0x19c400686af15de 0x111c09b811f0ce6 0x95412f80ed01f6) (w 0x1ae425889e085bf 0x12c44f845218de2 0x133454e850a96cf 0x11b42558a9102fa))) (q (q (w 0x262c3f087670e62 0x2b9c13489d906a2 0x276607b84470c5a 0xb7c0068aef0f45) (w 0x3ec223862d023e 0x2d7433942df81da 0x97c12a88390a42 0x11cc1fa8a8d04d6)) (q (w 0x111c31683b905be 0x276457f80ed01f6 0xb7e1518b470f12 0xd3c1aa89650fe5) (w 0x2d1c3c489d905be 0x70c345852e85bf 0x18b45718517106a 0x12b437841c3888e)))) (q (q (q (w 0x11b459484f307da 0x12b6223862d09ea 0x2d3c25a86fb09ed 0x3457784ad09a6) (w 0x18b408f8b790ce6 0x1c459144ad888e 0x20fc239813d09a6 0x2a0c223862d095a)) (q (w 0x3ec15182df0386 0xec20e1cb4701da 0x47423983771642 0x18b428b8ab50d16) (w 0xb7e3d08791088e 0x11cc1fa89bd1645 0x18b416f811d107e 0x1e4407680fb088e))) (q (q (w 0x2c8a0e1c1c3168e 0xb7e07680fb07ea 0x71a256c2c10ec9 0x12d60f181e70466) (w 0x148626384c90d39 0x127445081190271 0x20d457f82a30c5a 0x111c28b868b105e)) (q (w 0x3b459088a08a5f 0x20d4417868b0a5e 0xa8c223862d0a2e 0x19f4038813a8a5f) (w 0x1c1bf478996f2 0x2de43c486e708e6 0x1f3c26d83b10d9a 0x118c1e6849d0c5a))))))) (q (q (q (q (q (q (w 0xd8c160844708c2 0x78a3c4c44708c6 0x1c423987a380a6 0x4dc25a48a1823e) (w 0xb7c33884730d5e 0x3b407d84471142 0xb6414d89ae826f 0x14a4291864b0c22)) (q (w 0xa6e24d849f08be 0x2de43e881dd0279 0xee43e780fb0762 0x3b409b81970536) (w 0x111c151878901ee 0x14bc0e184db0c5a 0x1efa09bc2c115fe 0x4de0e181370582))) (q (q (w 0x4dc0e182c10f1d 0x70e26a879a826f 0x1c2c14dc63506f9 0xb6625886c910ee) (w 0x12d21bec6350c8d 0xbdc14d45238d66 0x14be1e384f68537 0x1f4433e8b131141)) (q (w 0x69c45046b38d5a 0x7d457786a9001a 0xce416d816a83eb 0x9544f980a9063e) (w 0x7d425f83b08f13 0x3ec07687eb0d66 0x126c31684470546 0x47457f847307ea)))) (q (q (q (w 0x18b42238137168e 0x85410881e683eb 0x2c243268635061e 0x228458988108fa3) (w 0x1b4c33686a906f6 0x1b4e35986eb0da2 0x111c22f83cf0fa1 0x1f4c10885e88fa3)) (q (w 0x19342c28635061e 0x1cbc21d83a11612 0x1b4c3e8806b00ea 0xec41e383cf0f86) (w 0xdd43e587cf0f92 0xa8c3f586b308e6 0x18b4590845f06be 0x161424946d3888e))) (q (q (w 0xb5c53c88a28927 0x1e2419f833d1416 0xeb44d0868d00ea 0x1acc372845f06ce) (w 0x1c4591867b0d56 0x3ec223862d08e6 0x2c9c15187eb01da 0x4dc0fa84d50da6)) (q (w 0x2d1c07680fb01ee 0x18b408e847307ea 0x7920facaff088e 0x7d2369c1e31626) (w 0x8c53041f58582 0xfd401189528fa3 0x20fc24e84730276 0x111c2308463079a))))) (q (q (q (q (w 0x1e843c8862d023a 0x17a23f5c1f5026e 0x124c03c87a504de 0x1e5434183c7079e) (w 0x1ac02586710fa2 0x4d4234835f164e 0x3ec09b879d0f22 0x11cc1ba87eb01da)) (q (w 0x1e3c223862d023a 0x26f433e413783ea 0xfd43d087910762 0x12fc24d862d08e6) (w 0x3b407d813708be 0x18b408e883f0fd6 0x4de16081f5088e 0x19f20fac6430561))) (q (q (w 0x1ee43d483b116ba 0x4f2249c62d1642 0x1a2c28b82df00e2 0x47423983f50926) (w 0x1ea407684470c5a 0x19ec36542df81fa 0x1aac4518a0a8927 0x19ec1bf878914f2)) (q (w 0x1c403a84bf0d1a 0x27f423983b11342 0x47426d8b21164e 0x3b407e86b30dd6) (w 0x1ee43d3862d088e 0x3f43d48aff05be 0xec21bfcb47026e 0x18c426d8b211612)))) (q (q (q (w 0x133433383290cba 0x111c07682df0d66 0x2bfc3d487b90c5a 0x2d1c07e87b306fe) (w 0x152425a42df826e 0x21dc35a83fb0d5e 0xdfe0f181e70466 0x2bfa16fc99505bd)) (q (w 0xac216fc2df09aa 0x2d1a0cfc2fd033e 0xb7c3c6868b81fa 0x50c5bd4137826e) (w 0x223432d46b380a2 0x172c2ad88b30c36 0x1d7c33184390afe 0x1d643aa874f0dee))) (q (q (w 0x1d24359837703de 0xdd41e6892f026e 0x12c41b1862d08da 0x1ace223846108c6) (w 0x1b2e2bf84390739 0x1edc3658acd0f79 0xdd41f683f706ee 0x1eb43d3848f16f6)) (q (w 0xd7c09b8143058a 0x18b42368051079a 0x12c41b1892f088e 0x1bdc16287b28def) (w 0x111c23184610d66 0xb2416087468d67 0x1ace09b86b30def 0x184406b800d0d75)))))) (q (q (q (q (q (w 0xd8c359859b0b32 0x14423181370286 0x24bc223862d08da 0x1ace0908a6081af) (w 0x2bf235dc0510286 0x2c7c53185b309be 0x5f433185850bfa 0x9ac392875f0876)) (q (w 0x1d3c0f3825304d2 0x1d0435d80230056 0x18b4236892f1256 0x118423183cd0956) (w 0x1aee3ab8755088e 0x1d1c35d82c10e91 0x151429183c28d77 0xb143d343c383c6))) (q (q (w 0x1441e686b28a47 0x21dc17b82d88d67 0xbdc1be47898962 0x1bd414d86b48fd7) (w 0x1e241bb84b50d5e 0x78c119825f04d6 0xf34011802b03ce 0x50c02885230d66)) (q (w 0x18b4236846108c6 0x35c35d892f088e 0x4dc35d82c9026e 0x9ac4c240d781ae) (w 0x1d6c16287b88537 0x35e09b80d70a47 0x1ace1bb81c110ed 0x111c23084b701ad)))) (q (q (q (w 0x1aee0e9855e81af 0x3fc25984c11675 0x5ce00f81728967 0x130600f802703cd) (w 0x17e237ac2c50e91 0xafc32b888d168a 0x10fc0be8a630cc6 0x1d04392875f053a)) (q (w 0x6f416281ef0eaa 0x78c129826904d6 0x20ec00f80270982 0x24bc08a84ab01ce) (w 0x79405b8076907f 0xc8418f81c713e6 0xfb41fc837702e2 0x1a0c3578aef0966))) (q (q (w 0x55c338867b001a 0x50c41f80ff02b2 0x18b42368051019e 0x18420abc92f088e) (w 0x26ea0acc59b0b32 0xfdc2f143f98afe 0x21c44ef44b387da 0x95c35c468380d6)) (q (w 0x65417e82b0907f 0x65410882b090e3 0x10e42c2839c8423 0x2dc59a48a1891e) (w 0x1acc35884b492cb 0x251a4c2c1e30d72 0xcda4dec5790b96 0x1ae44f989d98642))))) (q (q (q (q (w 0x14c459a81e693bf 0x19cc33d86b913e6 0x2a3602881431417 0x50c0cc819b14c1) (w 0x190c3a64a91879a 0x118423183cd14c2 0x111c316846d00a2 0x2612571c2b1125e)) (q (w 0x79c10882330962 0xa54571802303c6 0xf340a18a91055e 0x11b4028846108c6) (w 0x48449784470c5a 0xbfc4d64211925e 0x8443ad82c90f9e 0x277a108c13701ae))) (q (q (w 0x277e0a1867b0ce6 0x1ae2446c1ef1119 0x1bc2131c26304b2 0xafa548c4bf0962) (w 0x98441f4ae3911a 0x1d6c16487ce84c3 0x27cc10d89de907f 0x50c33d8295054a)) (q (w 0xca434182d293bf 0x5dc3b24683857e 0xa4c19486830e92 0xa8c09b82ab0e7a) (w 0x6f40f3892f022a 0x2cd40f1417783c2 0x19cc35c82610466 0xbe45c846838286)))) (q (q (q (w 0xb744e981c68e7b 0xc8435c49d383f2 0x2cd40f24ae7863e 0x1ae40b880a5047a) (w 0x2b9c19a82f502aa 0x1e9a0aac1430ce6 0xc840e343358dea 0xa944f981e1066e)) (q (w 0x2b9c19c46f5852a 0x19cc0ca82a91627 0x1844152833e963f 0x27ca5b5c1e10a8a) (w 0x2b9c2d8833706fa 0x1bd41554b7b935a 0xddc5668b7b032a 0x26b41d883ed07ee))) (q (q (w 0x19cc17f8b67097e 0x1abc00487130cf6 0x33c02881030ce2 0xbfc0e54b7b8286) (w 0x2c7a5bdc45d16f6 0x2a3258fc143019e 0xaac546c2fd05e6 0xf3c1e88b1f13be)) (q (w 0x33c0818a61075a 0x2daa1d6c0510286 0x182414a86f513e6 0x66c4e78a8d0556) (w 0x111c5bd845f075a 0x19c4357867b0c5a 0x50c06780510206 0x8ec11e8170875b)))))))) (q (q (q (q (q (q (q (w 0x8dc11a81708deb 0x277e37a81e1046f 0x277e4ef8323165d 0x79459a80a5016d) (w 0x52c11b80a58286 0x19cc34d88a30d72 0x79211bc14300a2 0xb942a2816512ca)) (q (w 0x259602881430c22 0x76c0b880bb0151 0x259430282e30a96 0x14459186730d1a) (w 0x79205dc1f90286 0x2dc3088b350a8a 0x171c05d816705c2 0x50c0288b230bd2))) (q (q (w 0x9b459740bb83f2 0x152c17182e10b8e 0xb92171c1f90c22 0x9cc05a816702ca) (w 0xb8c30285430bc6 0x7e405d81d903ba 0x1a0c0f040b5846e 0x277a05dc1431146)) (q (w 0x52c05d821b04c2 0x1a3436b8295054a 0x20fc0a186730d36 0x59e057817082cb) (w 0xf0c2a28b3503c2 0xb7416b82db0c22 0x29637a80a483f3 0x1ae4052823513cd)))) (q (q (q (w 0x24c30886350296 0x1a6c3438195054e 0x2960a180cf0ce6 0x9840f086f5038d) (w 0x20fc339869b0296 0x19c435784b5166a 0x111c316846d00a2 0x29439e8143125e)) (q (w 0x2a441f683770dde 0x19ec33984bf0962 0x1440a180cf0206 0x18b423683ad107e) (w 0x296080892f088e 0x65415382a90169 0x19cc362868d0e3a 0x33c0a180511646))) (q (q (w 0x7e418480ba816b 0x2c8c05a81650556 0xeac1e383cf07a2 0x29422f8a610752) (w 0x33c02881030012 0x11b41d6883f0286 0x40449784470c5a 0x1e4c32181ca814b)) (q (w 0x84c0bb40b588ba 0x66c4a080bb0432 0x40c1d6883f016a 0x11b402880a50202) (w 0x4dc108892f019e 0x18420b2c4470c5a 0x147c0bb82a50c7e 0x12d459a897104c2))))) (q (q (q (q (w 0x2d422f819b02ca 0x19c435783ad107e 0x29408081030ce6 0x24bc067846d00a2) (w 0x18b409b81430422 0x59c59a40b5888e 0xb5c16d88af03c6 0x2d414a82ab13a6)) (q (w 0x19c435780a50336 0x33c09b81430206 0x18b423680510422 0xce2052c92f088e) (w 0x55457389f305ea 0x2d60a1867b0ce6 0x2bbc05a825f0601 0x33c0a1883b001a))) (q (q (w 0x111c316846d00a2 0x60c44b400d925e 0x1d1c3d6872d091e 0x117c13481570f66) (w 0x4dc00680290982 0x111c108811501ce 0xcd2006c0a5125e 0x29409b80b58dee)) (q (w 0xf34530400d801a 0x1932052c46108c6 0x18cc4ff4155879e 0x55e261844716ce) (w 0x59653083c709e1 0x241f683c7140d 0x117c4dc84f10206 0x11b402884b708c2)))) (q (q (q (w 0x50c223862d125e 0x320b3c00d026e 0x50c0b24177896e 0x11b40288029019e) (w 0x111c316892f08be 0x59c06b800d026e 0x12b43b1416582ee 0x11b4014882682cf)) (q (w 0x111c316892f08be 0xbe45b341778286 0xfb458380bb0762 0x16b44b884f10b5e) (w 0x2407886eb096e 0x11b40288b550206 0x18b40cd892f139e 0x3409b8143088e))) (q (q (w 0x55c59e41f982ca 0x117c0bb84f106c6 0x14425b85ad1372 0x18b449780cf08da) (w 0x3409b8143088e 0x360fc80d702ca 0x1e8a06bc48f14f5 0x55e09184730096)) (q (w 0x136c26c83b10012 0xb243e94165888e 0xde01b8aa282ef 0x228c2a541f98a7a) (w 0x86e03581e48423 0x8de0ca83070561 0xd8c47782970cf9 0x1184231874d055e)))))) (q (q (q (q (q (w 0x50c22384db0336 0xec440e85b084c3 0x19b433e82550e16 0xac40cc88710fae) (w 0x19da139c2ad052e 0x16c40f2870b04aa 0x11cc5668047009e 0x254c1fa83ef07f6)) (q (w 0x182414a864704e6 0xac415689ad0332 0x9ce31682ff10e2 0x254a16dc4db0761) (w 0x50c41f82e389b6 0x127423084bf04e6 0xb96223814308c6 0x8cc41f898506fd))) (q (q (w 0x79c30682950612 0x8c15782b103c6 0x9cc17280010332 0x1184231849d097e) (w 0x9ce22381430c5a 0x192c2ca83cf02c9 0xa9c152860908ba 0x50c0b242e58286)) (q (w 0x117c4d682f5897e 0x18b415382a505ca 0x2d5a172c273088e 0x1972180c51b0b96) (w 0xaa432643078652 0x1dc11e80b6866b 0x2ec34184b503c2 0xaac17c83090d7a)))) (q (q (q (w 0x19b4340867b066a 0xf440a186710d5e 0x1b941b383c7079e 0x3c408181430012) (w 0x18b422382e502b2 0x254a05bc27308ba 0x16c432640bb8206 0x1c44308863504c6)) (q (w 0x1b7437186e10a32 0x13c0f2855106ce 0xfd41fd8473008e 0x56408181430176) (w 0x55c154819508ba 0xaa45b38155088e 0xb9422e80b702ae 0x34139862d088e))) (q (q (w 0x2416d40b7826e 0x9ac16c41558286 0x8f619f84bf04aa 0x18442d886ed0e1d) (w 0x52c11a816a85b3 0x1bb4308863510ee 0x14c1bd804d03ca 0x1a8409184730096)) (q (w 0x2a440ac81430762 0x18b422381590286 0x55426d84bf0936 0x126c25f82f5032a) (w 0xb940ac80b708be 0x4dc316827301e2 0x1362238945001a 0x273c0ab816504c1))))) (q (q (q (q (w 0x18b4026819b0772 0x3409b8143088e 0x2de26d8a90809b 0x1d7a0a5c8a10f79) (w 0x254a0b2c755151e 0x1b8c35542618002 0xa44a9427386ce 0x17a216dc4d909b6)) (q (w 0x7bc19342e584d6 0x82e0f7820a85eb 0x2372193c1ef1189 0x7bc452433583de) (w 0xc460f7831086ff 0x220a1d6c1ef116d 0x7bc00943c383de 0x9de0f782768027))) (q (q (w 0x6200bc1ef002d 0x7bc3f3401983de 0x12b60f78a0287a3 0x250a13cc1ef04f1) (w 0x7bc0b6451983de 0x150e0f7887282db 0x2d4a325c1ef1649 0x7bc37f468383de)) (q (w 0x7260f781c88d0f 0x7be0eb84d50019 0x11cc02780470da5 0x1a5c36486a907ea) (w 0x408285230d26 0x2d2346c143000e 0x1a5e0eb804d05be 0xb6a34dc0130035)))) (q (q (q (w 0x148c22f864d079e 0x3422384c3060a 0x75c16f8143009a 0x48c5a646a18d2e) (w 0x6cc44646a98286 0x18a433182b70cba 0x1d543ab875f053a 0x1aae07384cd058a)) (q (w 0x1ecc3a3814b0f69 0xdd417286ab0f5a 0x18c417886a908e6 0xf1c1e785a30c9a) (w 0x134006862d05b6 0x1a840f782df0286 0x1a5c22f802906be 0xcfa0a5c44703ae))) (q (q (w 0x1bba0f7c23d04be 0x69c30881e10a8a 0xbdc181864113e6 0x2a4436786a703de) (w 0x2d34069847307ea 0x13431684471622 0x126c34b82df0286 0x7be25f81d7001a)) (q (w 0x97c13584db0f11 0x7bc260823d84aa 0x52c24d84bf0d1a 0x134006862d088e) (w 0x1a5c0eb82df0286 0x13416f85230d42 0x50c171414b83ae 0x3424e846305be))))))) (q (q (q (q (q (q (w 0x111c0a58461097e 0x8f40f341ef83ae 0x12fc231802b0046 0x3434b814b08c2) (w 0x111c0eb82df0286 0x13416f852303de 0x11c239414b83ae 0x1b7c0f041ef83ca)) (q (w 0xb6e3598877047b 0x2d6211ec6b30479 0x2d3423983f505b6 0x18d429485af02ae) (w 0x345b386490c9a 0x75c16f8143009a 0x18b422f83630772 0x2c4216dc14b088e))) (q (q (w 0x147c0ab861101a6 0x50c24f8b710a52 0x12761fa8b5885c7 0x9c41785170969) (w 0x60828001003e 0x184414c823d0d79 0x145c296863d0b5e 0xa6633b89ae847b)) (q (w 0x27cc298807703c9 0x1bc436788770d0a 0xfd403bcb590d66 0x50c00380cf08e6) (w 0xfd40df81ee896b 0x1a64364867713e6 0x50c0828b110d26 0xd8c18182e3096a)))) (q (q (q (w 0x214422f89e105b6 0x3416f862d088e 0x75c0a583b9009a 0x1fac0a18076820b) (w 0x2d6411e81970a52 0x50c367812108e6 0x59203bc0070936 0x1da090c75f0cc6)) (q (w 0xb7c316844709b6 0x4140eb83b9001a 0x1de0a583630d2e 0x14a440887eb13e5) (w 0x48c41a815708e6 0x1bc436786e90ce6 0xd8c03b84db0c5a 0xee416f8143088e))) (q (q (w 0x1a5c082849b0296 0x14aa03bc1d7001a 0x59628b823d13ea 0x1b3c0b2849b0939) (w 0x33c069847307ea 0x59624d862d000e 0x2dc34a86b10001 0x111c03b846302ca)) (q (w 0xee416f8143009a 0x3434b81050296 0x55c505400183ae 0x3bc07f85290b5e) (w 0xbec495845f0c9a 0x111c00084c3060a 0x52c16f81430c5a 0xb7c29181d70d2e))))) (q (q (q (q (w 0x1c7a000c1d7009a 0x360098019002e 0x13600081370e89 0x29bc3a440778586) (w 0x13403b82c70f4e 0x162c0b440b7888e 0x443040ef811e 0x1a6a05bc0b701ff)) (q (w 0x14da082c019002e 0x4de2c381ab0b6a 0x161c0d585b50a71 0x596446894c8297) (w 0x6fe00980190e01 0x1020f7c9890ec9 0xbfc326423d812a 0x19f4025847285b7))) (q (q (w 0x111c0768b79027a 0x182415542df8c5a 0x1de162807685c7 0x2b021dcc8c90e8d) (w 0x123c3bb449d8afa 0xbcc17e86bc896b 0xb7e16f83b08a3f 0xc143b0452389b6)) (q (w 0x1d5407e87b28a8b 0xb6c17f89be8b5f 0x19061dc87470c12 0xa44c583610a46) (w 0x1dc05b885108be 0x15f43ac4523888e 0xfec0c985490a72 0x2ec2d282ab07ea)))) (q (q (q (w 0x182430282db05fe 0x21441dc87470eae 0x2dc22f835f1316 0x13403b84470c5a) (w 0x47c53043b98a46 0x3b416f83f508e6 0x117c014898b0772 0x148c42884470c5a)) (q (w 0x1a0429880788773 0x19cc3368b270d72 0xdd457b87b706f6 0xc0c574874701da) (w 0xb6c32687470f6a 0x429183b9079e 0x117c01489e11316 0x2dc42884470c5a))) (q (q (w 0xee626c804d00ee 0x14a426cc2e30c91 0x1e3416d82ff0a47 0x15ec3ca46818596) (w 0x64c2a485390f3e 0x2ec15583f507f6 0x19245b386090c0a 0xb6c17f85a5079e)) (q (w 0xd7c4c5878d0f3a 0x117c03b83b90d02 0x2dc428862d088e 0x2de1dc82cb0002) (w 0x1fc205dc2730349 0x3ba139c48f011e 0x3f43de40ef891e 0x4043a343b98ebe)))))) (q (q (q (w 0x1d5a1fdc8bf0e82 0x162c539468181fa 0x2d1c07d82de8d1b 0x1a5605b849b05bf) (w 0x127234bc2f70671 0xb7a34dc629035a 0x2dc24d84bf09b6 0xb7e26a87550fc2)) (q (w 0x1a52350c06d0279 0x12fc3d4874709b6 0x21f234ac077016e 0x1a5603b86950002) (w 0x96c132831f10ed 0x1aae17f833f0672 0x12dc359c2cb0f35 0xb7e05b82df0002))) (q (q (w 0x1b1613a827f0415 0x2a12369c58b03e2 0x1a8c0d246d7823a 0x191c3368529042e) (w 0xab415886090056 0x3f408f811916ee 0x1a2c34a41198002 0x1c941908b2a8cdb)) (q (w 0x5f44fe8339067e 0x2bdc3ac46dd8286 0x1d5c239837506f6 0x11740aa8a530246) (w 0x13424d862d088e 0x123897e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,57180443811881),(2,8412530502476195242009),(4,15089819494550180372486),(6,1035947774888738918),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,810728206269186100),(18,104465551245351),(22,515045322516465967765447049350),(23,7674638256168252850309),(27,98967322140813),(29,66498963705999737574629509),(31,604186074354943536044875022504),(38,756688307261988949),(44,1035925232752582793),(47,13825794191),(52,7305671843998910709895),(59,99512782348373),(65,8560068465856640852101),(82,247613700556306142509884555268),(83,9002826357370356473877),(88,207993875794555023565875363844),(90,4295393304),(91,3911178170220648521813),(93,30225949706237499448532996),(98,8892371097102147199126),(107,77380144799411770624311449),(108,981902380337037398),(119,8892344063958235553945),(121,14942159953224739758086),(127,689107923431497792),(130,981897982156111924),(132,534850246823776878918754173062),(140,257517825444179478458503733271),(144,4564091872697884560157849827409944),(145,1695010460332556172927833323387971587153264661),(155,9003096601389706879145),(161,548888),(165,1085493417432424617),(171,35667148993257142550298631),(172,64878367359026),(178,140753663410348),(179,85766202359836),(180,72846340934460285912645768),(182,8043748802220925706372),(183,51681207427091),(185,468396903785209861),(187,131951663906880),(197,1071983720276877513),(198,130305551278212),(199,8781650096413811916950),(200,8560194582591138570249),(207,454899300049461268),(209,10773132750418941878276),(210,10773348923201055662084),(211,10773348927599370608644),(223,8043708269822064246824),(225,1008898681883779112),(226,32038674249289998237229062),(227,1324114368627269638),(228,1040433780048076967),(229,3837377668281373466665),(231,8560329707622726180999),(244,972895731106242695),(247,58034195140031098231717913),(250,490943490231140372),(251,53332153114644),(252,604186074244249544311061151885),(255,1806001728584532012),(258,262460819671553603842240454660),(260,7248502869),(261,12483674284),(264,1315893708569132548068715563213403113769811972),(269,617050326775963686),(283,238715522013962260),(286,59243416400319521383055493),(292,1035945575865442438),(304,262473514794756239832709087239),(305,14610330271413866733609),(313,8892344063958369771673),(315,106115355779217),(316,132504104681649),(325,11953976598556760907780),(327,1080969475564830864),(328,1085494517548261569),(332,262462633392378466706752110620),(333,508965588744806441),(358,84116934918184),(364,20273120537384713750988959751904575532),(365,59379802447925),(367,8264618783763361095765),(369,67623992074276),(370,4169450606598088564777),(372,864795044384964763),(373,9003029036947452944562),(378,12953575596),(381,6174498845),(384,132506655170726),(387,140754267390145),(392,106115557081245),(396,15973728443),(397,1130533811484336284),(403,77380144857964065150337196),(410,103915996954781),(422,80273342496835),(427,108311694327940),(428,109411205955716),(429,116008275722372),(430,124804368744580),(434,9224412491528900444350),(435,1459221259950268420),(440,112163609419908),(441,71637415128356456089854150),(446,7248248891),(447,73753330478608783041462468),(454,8191327264457945718919),(456,963883583378350214),(457,1035941177416278150),(458,1080995317645164718),(470,77380144857964065150599372),(472,15053020595190753755202),(474,112709740839044),(476,8855247886883912065045),(477,113809252466820),(479,1085495068847775951),(480,120406322233476),(481,105015844151461),(488,123710025072775),(505,60480052568102),(508,1085494517279801510),(509,810733705034899477),(524,6510190609),(555,119861130453138),(567,51682885550102),(570,53332152991769),(585,19949416080169151068422148),(590,9003051565391419875492),(598,132506050896044),(601,508966138500735047),(602,68009493705636830541693076),(608,468400752277233669),(610,2150173130585465956269840052797468),(620,50581561843748),(652,132506654875825),(655,14905446628856040955950),(656,8302030241949530955840),(657,4021845122213212553269),(663,53332488593477),(664,4362461201),(668,1062977070777794724),(671,1071984270166614182),(673,8449622213886123122823),(674,756690503667785768),(678,5704917069),(713,4538430527368699109414),(718,18777495616067495370434125211292254252),(719,4353900032388126728239),(720,119989023840511190087385094),(721,67076048461901),(726,6778691661),(727,8264952076524132671509),(728,13429734148748914294828),(733,131957301805228),(734,130307430383788),(739,1648379043718479918),(740,1648378493358686254),(750,1013428127551529110),(757,596759340850327303037004316812),(760,122601385664537),(778,140753462083795),(800,54407270147770865095811096),(805,1013429776952729733),(822,3911178170220312961049),(823,53332622876701),(824,1769950938648330244),(825,1787965337157812228),(826,414377898519330836),(827,1751958533056086060),(828,6174416941),(829,1823994134176776196),(830,1842008532686258180),(831,1099002568590901426),(832,8412399899736201928725),(833,137454927200428),(834,3252489),(835,477901076598062975933941399685),(836,3318029),(837,47834460495897),(838,77380144848953015792959657),(839,1013428127148458119),(840,3318031),(842,3911178170220312961076),(843,4362584123),(844,3318037),(845,1040457421158785193),(846,981897982156210240),(847,3318043),(848,13745371881479),(850,3219749),(851,3252517),(852,26296055164115835592810500),(853,262470492037476332793661661201),(854,3350821),(856,3252519),(857,123155570753576),(858,1769972931565568044),(859,32038858743756181790359570),(860,1783483730447679532),(861,1044962122311188615),(862,1819512527466643500),(863,1842030525603495980),(866,132503634845865),(867,4353900032388126400519),(868,14352044320389790793794),(869,72846304040972138493558980),(870,14499618272979467206722),(871,14942340130748496445506),(873,72845197060661489580671112),(874,130857119236286),(875,47832312815641),(877,80273342496875),(878,306280884126974462134089333012464906240024),(879,4353900032388327940143),(880,3252549),(881,3318085),(888,14610298737421724516418),(889,4169455102501000355844),(892,2271892348216903025082114740076560),(893,468429892288651341),(894,3318097),(896,756685010740740136),(897,1026900988382969956),(898,109960961769604),(899,80273342496852),(900,864771401797632064),(902,1080944183911415920),(907,999917328870719511),(908,963850593599782998),(909,3837233542096905895941),(911,1035908187637710950),(912,684627416702812184),(913,1008886589873487968),(916,574474002033391393987513073798),(926,3959857188),(929,77380144799410671112683673),(933,16108069005),(934,3984965149811403989012),(942,108307734503444),(956,436895897126084628),(957,127008962322503),(958,1040457422434017449),(959,1040449724912705683),(960,77380144799411771630887057),(961,8301940153461960220805),(962,5704802357),(963,1085491220020134095),(965,56631627014151),(981,125357748199465),(989,17614319690372888063741565640026431525),(992,2150098844208105591415719610859524),(1000,30225949706249592599814150),(1003,2150098844208105591415721020260358),(1005,72846230253995843654844549),(1007,70125667436395982534803588),(1009,77380144857964065217847501),(1013,7248289851),(1015,633893310382813301942974087313),(1018,17282012711237326575327518455906025508),(1025,68010268698602296885641361),(1054,463924093772251215),(1056,4353900032388126875727),(1057,8302025743848535761056),(1058,382838957635182617),(1059,972895731106570438),(1060,46732801155094),(1061,7564052382712138514580),(1062,66498963579883003948712076),(1063,51682885394454),(1065,633898146676441616215547707565),(1066,270245118056046617),(1067,8302034753247350628512),(1068,119307280056404),(1069,508967237945262128),(1070,119307280056406),(1071,1153058959735447742),(1073,92918933618712),(1074,4295295000),(1075,1044962122311188649),(1076,8892362091551219982469),(1077,8338793068526037368872),(1078,8560329705974398525606),(1079,531478088182808646),(1080,292763115857453076),(1082,8301958157414907936913),(1083,262470492037476332793191841836),(1084,968384434159108228),(1085,12818325552),(1087,10268082216),(1088,85772174950428),(1090,10268532776),(1091,47834460618772),(1092,1080989265095893016),(1093,1071984270166769833),(1094,1564844),(1095,6641553030194527731764),(1096,46733808001044),(1097,454896551270359060),(1098,62129185718332),(1099,65289410570967669760229521),(1100,53198639728292136364343429),(1101,62126769537041),(1102,9003029041897000100018),(1103,45633759518740),(1104,72846230253987597116801177),(1105,2150190453584585897409895756611588),(1107,6174507067),(1108,554002134774620196),(1109,3984965149814021595204),(1110,1126034062429536443),(1111,3837377660034230853670),(1112,6510329885),(1113,9445818464106941382829),(1114,62126769553449),(1116,16845750444),(1117,4362510384),(1118,67077793128493),(1119,810733700538114069),(1120,14026547292),(1121,15905800284),(1123,22541666271249),(1125,10133643284),(1126,67076383940677),(1127,81919790981188),(1128,50581897388052),(1129,414377899324776473),(1130,58035080926024056462180377),(1131,137454927200319),(1132,59379802611732),(1133,486445941139210300),(1135,6174695484),(1136,50583239688252),(1137,382843355278901268),(1138,900805693085523989),(1139,7379454324941129851014),(1140,382835108740366361),(1141,108307600261140),(1142,140753931976897),(1143,15053034108739421585474),(1144,14966071388),(1145,108308070047826),(1146,1126004373065261210),(1147,29138735923205),(1148,62870636653085369849487502),(1149,6174507059),(1150,50581561843732),(1151,46732801359901),(1152,67077793423452),(1153,67077793030189),(1154,35738154770449),(1155,864776894657568821),(1156,554007631661555782),(1157,12684107824),(1158,4362469405),(1159,14942340133497879494722),(1160,9445818464106941358256),(1161,46734747344916),(1162,8523409192380991725769),(1163,118761685827731),(1164,137454054727873),(1165,900803498021822473),(1166,1071984270167023791),(1167,77380144799408473029337248),(1168,77379554476576516559077533),(1169,67077793423420),(1170,7969930299079226622021),(1171,1013428677844287686),(1172,126457259827241),(1174,1044962122310688903),(1175,51682885672982),(1176,77380144857962415681773744),(1177,1013428677844189334),(1178,131956697014313),(1179,4353927054535982620710),(1180,70126220906302428157116551),(1181,1013428677844287638),(1182,137453852549183),(1183,1080943079768596521),(1184,59380540940324),(1186,46734747541533),(1187,1071984270167023814),(1188,8855301925678172479529),(1189,35736879603729),(1190,1153054010657718444),(1191,109961632292925),(1192,140754267390015),(1193,262473514794756239832709087236),(1194,62126769553425),(1195,131954817966121),(1196,8855139778500810653716),(1197,1080989266974941236),(1198,131956697792617),(1199,131956697014356),(1200,131956831232101),(1201,98966516015165),(1203,132506655146153),(1204,4169432557562009690129),(1205,454896551270432809),(1206,508962287592579113),(1207,1747442840008957956),(1208,486445941139406884),(1209,262468981064678267941168398340),(1210,46731190542344),(1211,62128917282893),(1212,382843355748802580),(1213,123314603042287727034376258),(1214,6678428501746964791380),(1215,15944596389893),(1216,6510313563),(1217,62126769537065),(1219,47834460635158),(1222,5704458259),(1223,6510305365),(1224,495453140528414790),(1225,62128917225549),(1226,46731995848709),(1227,1085494518689226953),(1228,972895731106570441),(1229,126457260343401),(1230,75566645376010738036424871),(1231,62871559003799854209179781),(1232,1787975785739788313),(1233,7583834157),(1234,123314603042287727168626754),(1235,57181383303245),(1236,126459138875433),(1237,6510256208),(1238,876604),(1240,1098981675319459988),(1241,4169432590551452655652),(1242,6510215247),(1243,123314603042287727034359874),(1244,876636),(1245,1085495069048881318),(1246,132506655170758),(1248,277330607695589446404865884176),(1249,8892199942722308931744),(1250,12433582936723997425730),(1251,277330608654923736974124138512),(1252,3099395315889445421062),(1253,2271899778577775274351287710793772),(1254,486445941273698340),(1256,4353900032386247581734),(1258,6510329941),(1259,14966071381),(1260,35738154827823),(1261,7564052382712339865754),(1262,4353900032388127006799),(1264,6174548027),(1265,9445818460808339390640),(1266,486445941273698372),(1268,1153054011261960382),(1269,8781695141208057897161),(1270,1085494518957662409),(1271,463926291520200745),(1272,6174761020),(1273,14905446628855839596585),(1275,1085495069049110703),(1276,53332622827535),(1277,108312969494662),(1278,532539),(1280,50583642480708),(1282,454892702778163205),(1284,508963939276161072),(1286,70126220933327874010955926),(1287,4169432590551452655684),(1288,1080983771162443888),(1289,123314603042287727168667714),(1290,1013428677843796115),(1291,7248511067),(1292,4362469421),(1293,8523395679932774949014),(1294,8560262142083443769477),(1295,70126110225837986101665990),(1296,9445858997602965242062),(1297,7969916788280344584325),(1298,999917878962102407),(1299,8523395679932774531204),(1300,3837386660635610390535),(1301,46734747344921),(1302,35667149065325183559516207),(1303,753731),(1304,10404369013426366930965),(1305,1468220762757849127),(1306,33853944789819434383802372),(1307,2271899776764091374508365482336317),(1308,9003029036946714640556),(1309,8892393620047616409769),(1310,35738154803217),(1311,85767544643645),(1312,10469777501),(1313,120411020517574),(1314,1085494518957547718),(1315,454914145603756037),(1316,67102393219790921095675942),(1317,67077457584181),(1318,122608969900183),(1319,1035950524204638342),(1320,1004367593928802374),(1322,77380144830940816776732848),(1323,999917878962176153),(1324,1080989266169634856),(1325,6510313559),(1326,62128917282833),(1327,1260136400224025753728053108804600303205023781),(1328,30225949706249592599789572),(1329,8892344075504718184593),(1330,53332488675408),(1331,6198813158030546354216),(1332,6510272592),(1333,6678478045741919027240),(1334,999919528229519510),(1335,414377900465627161),(1336,508963939410550852),(1337,77380144848956865694474416),(1338,508966138433806372),(1339,6510305367),(1340,6174548013),(1342,77380144799411771564171424),(1343,531472589483352083),(1344,46731190542358),(1345,6510256195),(1346,29139004497942),(1347,436895897662758937),(1348,1153054010657718447),(1349,77380144799411771899830473),(1352,14610298739071461736514),(1353,8781695141208057831625),(1354,1044962122311262409),(1355,70125667467947571225632921),(1356,1153058959735447774),(1357,544759511306622050728527675525),(1358,1777731),(1359,1153052361591742654),(1360,1153054010859184318),(1362,1810499),(1363,77380144857964063606808745),(1364,35738288988177),(1365,8818075149170713051206),(1366,999917878962176135),(1367,1652879341253935148),(1368,1130525566757953671),(1369,68010268698602297154412704),(1370,8295797712875854511016283685928964),(1371,22541666254865),(1372,382828510261223441),(1373,9445746396616225120464),(1374,9445818456958974501009),(1375,1324083581899038729),(1377,140751515803838),(1378,65289669010057028514816133),(1379,8781695141207319584934),(1380,131957301805245),(1381,999919528296767623),(1382,4169459613797343305769),(1383,35737685082148),(1384,2089338278454304056201834943021062),(1385,62126769479721),(1386,1062977070777794597),(1387,1049465172316979241),(1388,999919528296767638),(1389,53332018872388),(1390,120411020517526),(1391,97867675459607),(1392,752158315597078536),(1393,97868078956694),(1394,4362584117),(1395,1783483730917580844),(1397,119860593524820),(1398,4353854987594685947923),(1400,591805464962424588981524570308),(1401,17614299395585093018868970260237697028),(1402,727944410248868925175312482310),(1403,127008962560169),(1404,262463237744553761983627837444),(1405,53332018757692),(1406,981897982155882520),(1407,51682885672985),(1408,1013431976379072665),(1409,73752924623204367514050724),(1410,131957436235919),(1412,67075914219597),(1413,1085494519158989001),(1414,972895731106496665),(1415,4362584093),(1417,1783483730917556268),(1418,123709488152729),(1419,47834460299289),(1420,1044962120431952038),(1421,1013428127752831126),(1422,77380144799411770892746909),(1424,531474789647925273),(1425,30830486412040401280090116),(1427,5838675976),(1428,6510329933),(1430,152464114477142015958780054190553332850734),(1432,130857387729065),(1433,544759510679549845812714553484),(1435,19948751844240868136501252),(1436,1008926177124515936),(1437,262470492037476332790507159556),(1439,77378373754336014173970577),(1440,122060287959187),(1441,702607724915138581),(1442,8744747577974843482260),(1443,5838675988),(1444,14647012045846229434372),(1445,64987179116064012466552977),(1447,119687567288493311217205314),(1448,46733271146525),(1450,53332018872340),(1452,262474119257666047147430658054),(1453,382835107062530056),(1454,47831507476487),(1455,508942496182009897),(1456,262472305868950137102397882384),(1457,18777597050402363529304283675741339692),(1458,2292182188181057955849465059819566),(1459,6107603004),(1460,3837138962656239230993),(1462,8892402629997261234384),(1463,436895897461628953),(1464,7248535643),(1465,1153058959532761136),(1466,15053052129185513586754),(1467,382843355748802585),(1468,15089828501747556081668),(1471,468429893160902701),(1472,15089914069593136472110),(1473,70125630574459423940616337),(1474,2150190453584401461496005454520324),(1475,2150158270771006118245676865765422),(1476,12819243073),(1477,1035941177416278159),(1482,1643872141999194156),(1483,7248240693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080858,get4 s2080858 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080858 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac49182610ce5 0xab41588609052e 0x1b74090812308c6 0x11a425f8a9105fe) (w 0x126c25584cd088e 0x50c26d84ed016e 0x13433688630e82 0x2dc261869505be)) (q (w 0x6140bc87648243 0x55607f81208247 0x136c130c4bf0d55 0x126c0bc81830e4e) (w 0x200a336c1350286 0x1cac3ca86ab891e 0x50c26d82610596 0x1334255849b026a))) (q (q (w 0x4840aa866d0002 0x130c05b869505be 0x145c57a40b7816e 0x55605b89d48243) (w 0x1d1a130c11d10c5 0x4743aa42df823a 0xcee36f833a8cdb 0x1c82336c66d125d)) (q (w 0x1a563a0810b021e 0x2dc497807705bd 0x1b76000887e85bf 0x11b2374c35f01dd) (w 0x1b7416f46eb86ea 0x46617f811885bf 0x19b236ec02b0149 0x292336c155016e)))) (q (q (q (w 0xa5c01586470a52 0xab415884630c12 0x435946ed888e 0x24ba0aac1550cda) (w 0x98602680b704c2 0x40c339820d1625 0x19b63c282ff0dda 0x190416d83cf06cd)) (q (w 0x1906151844708be 0x160c4338623057d 0xddc3a78759039a 0x19b444686411522) (w 0x40c00486730dca 0xbfc08c86ed019e 0xdd43c28115009a 0x24bc316846d00a2))) (q (q (w 0xb7c1308447016e 0x2b9a026c0ff0013 0x33e19f833904ca 0x1cac0bc848f112d) (w 0x33c16587610f2a 0x40c33980e7022a 0x251417f86ed01e2 0x4d40a18001088e)) (q (w 0x111c316846d00a2 0x2402680b7125e 0x6fa004c2df02aa 0x160c433404d802e) (w 0x3ec33e40b78e3e 0x2dc38240cf81da 0x5e425a40b786ba 0x2403b87b881ff))))) (q (q (q (q (w 0x2214345875a80ef 0x603b80010012 0x14e4004c74b0081 0x10b41b5839e80ef) (w 0x5562e7855c8233 0x14ec29b803d0319 0x6fe2d48b64831b 0x98626384c90031)) (q (w 0x17a42f283f116c1 0x17a41f885e484cb 0x12d618b82b685bf 0x24c2320c37106fd) (w 0x14e213ac5d304ea 0x14e2336c5b306d2 0x1a2e2c481af06da 0x260d7836d0012))) (q (q (w 0x21da015c02b12f1 0x16c2359c4bf0962 0x19cc57346e5972a 0x1bbe21785fc8ddb) (w 0x2cea37ac5b50bf9 0x73a1bbc37b06ee 0x1b7415841cf8b12 0x9dc1a5437b92f2)) (q (w 0x8de11b87d68dbb 0x6da37bc29711d1 0x6d429d46ff844a 0x15d4410470f86da) (w 0x24d452c47778f36 0x1e4e4ab87948f13 0x1e8e3b085770ee9 0x1f9e41485711041)))) (q (q (q (w 0x1d5a3f8c5d70ab9 0x15dc3af48118aea 0x15dc3c6481d8e8a 0x15dc41b48278f7a) (w 0xa5c052482f8f3e 0x5c38240a58f0a 0x20aa41ac0190026 0x1fc2418c8310ada)) (q (w 0x2a4a0e4c20b0392 0x15ac4e647f18b9a 0xfc10e85369077 0x30c123828c907f) (w 0x104c27a48518196 0xbe325802e90c3 0x147a325c2250a79 0x175c48e451f84ba))) (q (q (w 0x219e2e08b6290c7 0x115a439c1950555 0x22b417780e30952 0x90c02c40e3853e) (w 0xbbe244891480b3 0x19b2254c4e714d9 0x198c55e466d8b0a 0xa6e2bb829a90fb)) (q (w 0x1c3a355c1830d55 0x15fc3f8470f8c52 0x220e1a989728fe3 0x2982226c44d1641) (w 0xd445914885869e 0x1f461a887d0912f 0x22354c11d0d51 0x198c13a40098112)))))) (q (q (q (q (q (w 0x22961a7895284eb 0x6fa456c35116b1 0xd441bb41bf8b2a 0x219e2cb886686ef) (w 0x2ad245bc56b115d 0x220c57948c58c5e 0x1f4602587d09193 0x2d42343c1810d0d)) (q (w 0x2bc42f948dd8616 0x24ae30f82be922b 0x24c621684230025 0xe822e4caaf0b91) (w 0x254e09e894380d6 0x1d82472c8e50e9d 0x1dca4abc74501ee 0x1afa080c7b70202))) (q (q (w 0x1e524b2c26704ba 0x15a43cf47ab8f56 0x1d124b9c9a90f3a 0x15bc3d248119022) (w 0x15dc41c49858ada 0x214c0e449898f42 0x15a43db46c58d8a 0x15a43ac498b8f6a)) (q (w 0x15a43ff49af8eae 0x4c1ae49bf8ffa 0x20c24e6c0170032 0xa7c0e4483192c2) (w 0xdd443749618c46 0x1ef42b687b690df 0x20142b687fe939f 0xac40d087c093a7)))) (q (q (q (w 0x1240e341a1833e 0x277e14982be838f 0xcf24f3c1d10415 0x1d3228fc3390a3e) (w 0x734394474d8aea 0x27d656f83388e53 0x22344ffc29f057d 0x281e14a82ac9407)) (q (w 0xbf4158820f067d 0x294e21a8aea9417 0x29661d983b709d5 0x2986135826f0e55) (w 0x29b61ea8401002d 0x272615882971391 0xe4253dc5691059 0x137c54c4405880a))) (q (q (w 0x176c1958a9e951b 0x2a3e21185088657 0x11ba10dc2530435 0x22cc4464a91899a) (w 0x2a8e36b876a9527 0x76641d81d907e5 0x82a41dc2530191 0x71c0f0427b84f6)) (q (w 0x7fe0ff86d8838f 0x72a36cc021034d 0x27260cd896b1392 0x2de2557c1d11631) (w 0x1cc4bf4ab580e6 0x23de03988f692ff 0x22b214dc29b1071 0x146236847100a2))))) (q (q (q (q (w 0x22b621884270099 0x11ae1ba846b12a5 0x254e07c80eb0cf9 0xf561ec83d50a69) (w 0x2af63ac856d0ebd 0x2b063e9856d0f99 0x15c63e985710f95 0x4a11bc0f5046d)) (q (w 0x2bb2212c425085e 0x5f44014adf889e 0xc9619288f49007 0x92c2ac84070729) (w 0x197c30e892b090e 0x122423f48f58cba 0x214c1054ae989c6 0x18dc31c89f70ab6))) (q (q (w 0x172c28c865b0c36 0x2ba2429c3290cca 0x203a4fbc9190c3a 0x2094576c9b9096e) (w 0x206c1c289f715df 0x2002578c8331002 0x198c54c861b13da 0x1ee2579c4e31066)) (q (w 0x16541618af59496 0x5f42874b078b36 0x2bbc579829a9623 0xa6e578881b0f9e) (w 0x2bbe1c285830abd 0x195e50686570ac1 0x1e845788b070f9d 0x292c3e7429b8536)))) (q (q (q (w 0x26462b78990941b 0x1922578c4891001 0x2ba44004af3896e 0x18ac2b7854906ea) (w 0xb1c48c87a10c3a 0x1e82400c5990b2e 0x1ee424982c3132a 0x20920fec7ed03fa)) (q (w 0x26443d0449395e2 0x2bd42cc85970586 0x124c49987ed86ea 0x20043e7859b0b2a) (w 0x16543f64493904a 0x1fb640087cf0b36 0x4f42a4804b03f9 0x4e430880fd01da))) (q (q (w 0x198c31588390ada 0x11fc30e84450cba 0x4542cc85970b36 0x138c3f6880f0576) (w 0x2bb4412849315e2 0x7f614d881b0eb6 0xb141648a0d0f71 0x7f60fe859b0b2a)) (q (w 0x11fa14dc5cd128d 0x28741ab42bb8c2e 0x165e44f84608927 0xafa2ccc5a51495) (w 0xf3c2d847ed825a 0xfbc305846c9003 0x15cc2f2489f9082 0x2a8c40349478b4e))))))) (q (q (q (q (q (q (w 0x46c33e49918ea2 0xce2506c3b1022e 0xa5c1bd495192a2 0x19c15f437b8c1e) (w 0x2bb626f83069547 0x2a3a578c38108fd 0x89c01f4a8f89c2 0x1d3440b403f8a6e)) (q (w 0x13842448af095eb 0x2d0450e835a95e3 0x108c1c08af1144a 0x158a583c4e10912) (w 0x1b2a4f3c51b13ce 0x2844006835702da 0x122400b80190026 0x11fc31085629423))) (q (q (w 0x2c66310847e9627 0x2c7e1fe80170725 0x249e1ac835b124d 0x2c862ea838b0ab5) (w 0x2c8e098812f06ad 0x198c4de84050cbd 0x4f400f8138880b 0x29e44f086b8803f)) (q (w 0x2cae0c380c8964b 0x2cbe396808b0f59 0x19e4de80670601 0x220a439c30910e5) (w 0x119c23080470046 0x153a59ac139027e 0x1e2c09e80490096 0x96c12e89c68f17)))) (q (q (q (w 0xa8409780e484b7 0x189423f40e588a6 0x2cf625b87069677 0x2d363c983690f11) (w 0x2d463e280010f8d 0x64c30485990a71 0x2d4e17f82b1055a 0x4125abc23510ed)) (q (w 0x124a5acc4e909ce 0x1dfc246839d03d2 0xbfc19b41e9870a 0x1dfe24585108927) (w 0x142a5b0c0010e0d 0x9ac4a34b63886a 0x2ace2648ab296cb 0x63e204840d031d))) (q (q (w 0x11822d0c0f10b41 0xe4c2434b6b8896 0x2dee1fe839296f3 0x1dfa5bec8df08c1) (w 0x15223bfc66709c6 0x285a519c54b1466 0x12dc46c4a17895e 0x2e3e07b8b7c971b)) (q (w 0x237e26188df1225 0x1c12489c3290cbd 0x2e461ad835915d2 0x16725c9c9d50e0d) (w 0x1c1c19e89fd04ba 0x2e4c4d184d109ae 0x2e4459c834d0db6 0x16761e083b50776))))) (q (q (q (q (w 0xc7c19086bf1349 0xd3436d8b3d1346 0xed41dd8b390b3a 0x16763838b910782) (w 0x6a4d2c4ab0c91 0x2e4c59c4b958582 0xf041dd84cd09c6 0x21245ca4b93876a)) (q (w 0xeec2ce869d0e0e 0x121c08a83b50782 0x2e561ad83591726 0xeec5ca812d15f9) (w 0x2e4c24383b50782 0x2d8257ec35b06b2 0xeec57e80d90aee 0x1d325b0c3c1076a))) (q (q (w 0x15b405b4b938b4e 0x2d8438083590002 0xf0457e80d90e0e 0x2ab205bc3bb076a) (w 0x61442b4b6189ba 0x18e4362855a90af 0x172c2c0861b0c6e 0x11ca362c6631532)) (q (w 0x14f25cac5ff0c0e 0xe8218dc2b30636 0x3ac3384b998862 0x145c2cf833a9737) (w 0x77410782048677 0xcfc19c82e10fea 0x145c001800b0676 0xb942e38936840b)))) (q (q (q (w 0x1a8c4d381a303b6 0x19dc43b863f0e3a 0xb74001800b0d7e 0x145c2cf8a2c8017) (w 0x2c31f852c8347 0x127c1028b7f0346 0x3ac069861102b2 0x2e28b813d0272)) (q (w 0x27720acc8fb12d5 0x13da0edc5170ad6 0xe2c14d42058976 0xb7613584928537) (w 0xcfa170c6091245 0x56a10cc2190426 0xac219dc0db01be 0x54224fc0f50616))) (q (q (w 0x23bc32344a7894e 0x11cc46283f509b2 0x183c14b884f01f2 0x18b415582b10c12) (w 0xc342d5864c852f 0x47c3508270861b 0x1af435a867b0d86 0x15ae19f8339046a)) (q (w 0x13dc27983ef0841 0x57417481628843 0xba626e8ad882bb 0x251226ec3850d95) (w 0x198c4f1459f8c1e 0x1c76573833c8d97 0x1fd625b854d09ed 0x17f2377c5b70ddd)))))) (q (q (q (q (q (w 0x1cb2427c5b30b0e 0xe04009408d811a 0xf5c082416d82da 0x2a6a1ffc4a307fe) (w 0x51a251c3b70992 0x93c05648c5821a 0x4ac093801a849f 0x10a4219810491df)) (q (w 0x4c4097801a92d7 0x2a6e50e801a945b 0x1d1c39683fb156d 0x2b660c2818702fe) (w 0x2da25bfcac30a21 0x173c1934b6984da 0x214a193c311062a 0x42b787b70aca))) (q (q (w 0x1ecc447877e8b9f 0x27543d9488f8662 0x1ec45cec4cd09c6 0x26843784b9f8b9e) (w 0x26ac1f784d11743 0x1d1c3dc87a913aa 0x192c2c74ba38592 0x29f41a585fd07ba)) (q (w 0x1ecc56c84330a1e 0x4141e285b71746 0x184c30d86370ba2 0x2e7c0b283070cbe) (w 0x75c2e787b10652 0xa0c5cf84ac8b1f 0x2e7c48944ad8b1e 0x2952256c4ad0b96)))) (q (q (q (w 0x24343b1458f885e 0x192e5ac84808b9f 0x29565218acb0725 0x273a127c40d049d) (w 0x1eb2206c7ad0872 0x43d74acb8876 0x122c5cfc7b116b3 0x2e9625588c09747)) (q (w 0x123452b4ba78f66 0x26f403383909753 0x131c13785ce9757 0x108c21c81050f7a) (w 0x2e9c565872d07ae 0x2c5c3a345cf8f5a 0x15dc1668acb8ec6 0x10e408287bd098e))) (q (q (w 0x1ec42e787ad0846 0xb365d387af07ae 0x173e21182ef0209 0x2e9c20682cd0f5a) (w 0x13dc3d942cd87ae 0x43d885cf175b 0xf5c255840f0f5e 0x2eb25d7c7ad059a)) (q (w 0x2ece2078bb18872 0x2ecc5d385051441 0x12ac1fe816d094a 0xffe5d783d707fe) (w 0xf5c2118a430209 0x103c5d6848d07fe 0x1f4409f43ff8956 0x24042d488670a92))))) (q (q (q (q (w 0x181c305844b0c8a 0xbec186846108ce 0x131c3d7876307f6 0x1ecc21181050932) (w 0x12ac3d487bd174a 0x1edc31582cd07ae 0x2ec41ff8747175e 0xffe3d684ab081e)) (q (w 0x302252c615108d 0xffc5cf450584ee 0xff425242cd859a 0x260c43f43ff8802) (w 0xfec5be4ba5860a 0x54c18284c3174a 0x2a5e2c58a96974b 0x229243dc87b057d))) (q (q (w 0x117c2308ba78052 0x11fc1ba8548975b 0x1e325d7c4450c16 0x2ec63a387a91342) (w 0x2ece1b5809d07d1 0xa6a59fc289167d 0xb34286429b8af2 0x220c22f4bb58a22)) (q (w 0x133c5d6488381f6 0x199c5da4bad888e 0x18dc5104bb789c6 0x27a633289e89773) (w 0xcf419f8321170d 0x5f42854b8793fa 0x11de23b86609777 0x5e4008810d0945)))) (q (q (q (w 0x2cc20d8092821b 0x19cc34480a30172 0xc8418f8ae70d7a 0x1e2c57c409384de) (w 0x28e31585170dbe 0x2ce01c83e106e1 0x227a05cc0f91735 0x182443944a387da)) (q (w 0x293415f4689917a 0x16040e6853f0ac2 0x7e60fc83e88dbf 0x1bb608b811b0dd9) (w 0x19da439c1171691 0x221244fc321063e 0x22f62318461079a 0x38a526c3890d75))) (q (q (w 0x93415f4af9911a 0x2d260e8891d049b 0x146c15f82e715f1 0x18741018629053a) (w 0x62070c0e108a6 0xf7c1b885bb0fe2 0x38c159853b0a6e 0x80c00886290a36)) (q (w 0x4622a84530c3a 0x28e400882b901c1 0x81c314851b053a 0x28fc3e240118406) (w 0x2a5431b801881c3 0xadc06e818d0c4e 0x14ec29b83df0456 0x146c0e8820b0366)))))))) (q (q (q (q (q (q (q (w 0x38e0088629053a 0xace15f86550c4d 0x18a414e80db01ba 0x37628d80e30aba) (w 0x6cc29b822b056d 0x218c10540e38c52 0x146c00880dd01c6 0x246c4ba4011853a)) (q (w 0x1e643a988070eda 0x82c22b82ea81bb 0x6342da83bd056e 0x6d438785370722) (w 0x16ea115c629001e 0x14dc0c6836f01c6 0x6d4387822b0a76 0x156c48e81d306b2))) (q (q (w 0x18a414e851b0aba 0x29341b8422b8022 0xdfc29b81b513f6 0x189c22b83b70b76) (w 0x18a414e851b1172 0xb9e11585cb0022 0xf40c68a4d06ad 0x146c0d980e30a76)) (q (w 0xf60088629053a 0x1c3c1c840e385ce 0x2d242af806506b2 0x146c07181d10bb2) (w 0x38e1158011053a 0x1aea0c6c0b70e19 0x17342dd422b871e 0x27ec1b785370026)))) (q (q (q (w 0xb9e314851b06ae 0x6d457e85cb0e19 0x82c44e82e70a76 0x157c2ad81d1007a) (w 0x8ac0088629053a 0x16ea173c51b01c6 0x227410581d102aa 0x14ec29b836f0026)) (q (w 0xa7401e8359036a 0x146c11580110c52 0x4607182e70716 0x201201ec5b91119) (w 0x38e008857b0af2 0x29e55b80a71135 0x64c05382c10f85 0xa743a7879512d2))) (q (q (w 0x5560878040814f 0x159431480a70e65 0x29e008857d0af6 0xafc44681b30969) (w 0x18a414e812f0216 0x2f405f82508457 0xcd41f1888d109a 0x55415b853d062e)) (q (w 0xd640da836f021e 0x146c053809b0456 0x155c2a98629053a 0x29e1db838f0022) (w 0x1a5205ec5a50c8d 0x2f409c8749060a 0x14f418d82b701ce 0x189c0da836f0c62))))) (q (q (q (q (w 0x454097847b06b2 0xa7428d82bf0582 0xe3c00885570c52 0xf405ec0e3014e) (w 0x6d41b7853c807b 0xcf43e140bf8c52 0x39415a822f04a6 0x2cc446831d029e)) (q (w 0xbb444681b30a7a 0x2fc57e84530c4e 0x18a414e851b007a 0xedc1c780110af6) (w 0xb0405e80e3014e 0x4c228867e807b 0x114c33f8018814f 0x29c1ac40bd853a))) (q (q (w 0xa7428d803d017a 0xb141c5838f0c52 0x442bd87f6807b 0x2f600087f8814f) (w 0xf4008857b0aca 0x744126403d814e 0xf414e820b13ce 0x18a40d98b02814f)) (q (w 0xb142718496817f 0x4bc2298917090e 0x53e58d849681cb 0x6d415b82f11305) (w 0x6f45714155831a 0xa740c981b303c2 0x29a115c0110aca 0x8ac15b8313062e)))) (q (q (q (w 0x552115c629053a 0x24343b4822b0262 0x9ac2bc8629053a 0x1594000857b0ff2) (w 0x15ec3fc80e50022 0x159400080e3007a 0x138c33540e58022 0xafc2aa83190cb6)) (q (w 0xa74053888d0c72 0x29e16080110af2 0x1e520aac95711bd 0x442be857b01ca) (w 0x396008857b0fee 0x8ae261830516f9 0x43c0c681d310f5 0xa7448687690216))) (q (q (w 0x1114475424d84d6 0x19540268627017e 0xafc25480a70baa 0x1d8453581d30ac6) (w 0x1e5c00087990456 0x18a414e851b049a 0xf42bc857b0aca 0x39c008857d01c6)) (q (w 0x8ac34a403d81ca 0x446587530262 0xb1401e87f701ce 0x442bd856501ca) (w 0x442bd87c2807b 0x130c5c740118582 0x42c087818c814f 0x4601e8010817f)))))) (q (q (q (q (q (w 0x125201ec93f1291 0x4a4098855f0af6 0x241a071c1d30a36 0x260a072c2ab05fe) (w 0x1e9c3de878d12c6 0x53c24a410b81ca 0xca415f86250592 0x1e6416e87c6829f)) (q (w 0x3c4442422b903e 0x12dc57d8b7d0052 0x10c17f800110ba 0x14743e187ad078a) (w 0x15ec0a782d30aca 0x74c57b851b0abe 0x1eba126c011031a 0x1e5c40987c515a6))) (q (q (w 0x44071814f049a 0x157c2bd8af7002e 0x38e0c681d30a36 0x6ac0a7ca030415) (w 0x9362be849d10c6 0xad61c783890929 0x201c3d888ff0ed9 0x1d4448d8b2685cf)) (q (w 0x23fc3b442eb8f2e 0xad407142ed8fee 0x3945d142b5831a 0xf740c986ff02c6) (w 0x16e429a8537007e 0xa4c30c829f0416 0x1f1201fc0110a36 0x43cb881315a6)))) (q (q (q (w 0x8ae5d180e58456 0x50401f82bf063a 0x4443182c9028a 0x1244032801703a6) (w 0xe2415a8793071e 0x196a01fc18d01c6 0x506495866109fa 0x4424887930455)) (q (w 0x154c0a0831d0652 0xe3c0e98491007e 0x38c15a80650712 0xfe15a82cb031a) (w 0x42a0a0c79301c9 0x57c089410b82f2 0x14d41ee810b028e 0xc7415f82930c32))) (q (q (w 0x74c28d8b9f0282 0x1e4c032805b071e 0x1bfc0c9818d0712 0xb240a88011006e) (w 0xc74072410b8596 0x2e7c30f865d0283 0x50415f41458f26 0x19452c81450283)) (q (w 0x19ac3c98b9f031a 0x441c7838903a6 0x80c2dc810b0596 0xb240c68017007e) (w 0x14dc30c81408217 0x442dc8b9f0216 0xb2c3c9838f002e 0x74c03282c90712))))) (q (q (q (q (w 0x218c0a7851b031a 0x42e0c6806503a6 0x51c061809b0225 0xa3c275850109fe) (w 0x196c14f820b04a2 0x223449582bf0cc2 0xe3c01f80170022 0xb24165806100b6)) (q (w 0x154c0c681d300ca 0xdc1f441418216 0x276c17882ac828b 0x39c0fc8b9f0226) (w 0x13fc27d8151028e 0xa4c30c866b0a02 0x24ac15f86610cb6 0xe3c01f80110a36))) (q (q (w 0xe24165879300b6 0x154c0e980650592 0x5042dc82030216 0x2e7a01fc18d002e) (w 0x1e4c1c7801101ca 0x63416483890596 0xb4a01fc03f063a 0xc1a072c03f0022)) (q (w 0x42e1a4818709d6 0x42c06083db0191 0xf6c0fc410b84ee 0x44e1f283e707c2) (w 0x175c32d834704a1 0x264400082e68283 0x14dc37f8b33173e 0x44428d865b0aa6)))) (q (q (q (w 0xe243c9829f0526 0x1864008892b071e 0x1940e98329057e 0x4175414f831a) (w 0xd241a2816301ba 0x1e4c088838f029e 0x4430c81130712 0x50410585b90a36)) (q (w 0xafc14f80611256 0x63403281d30652 0x1d3c07e87f681bb 0x64c3c98b9f055e) (w 0x37428d83dd0a7a 0x42c0a0820b0b72 0xafc1498619053e 0x4407283291256))) (q (q (w 0xe241c7801703a6 0x634030806500b6 0x6ac0e44061807e 0xacc1ef829f0a6e) (w 0x2cc42be851b049a 0xbb456587ae81bb 0xfec4ac40e585ce 0xdec3d6410b9026)) (q (w 0x1fdc3e1894f11ca 0x87c42580e50faa 0x16e40d581f10a72 0xafc446832d02a2) (w 0x115c08880dd0c32 0xfc030857d058e 0xe3c1c4805b00ca 0x74c02180110a3a))))))) (q (q (q (q (q (q (w 0x21da01fc18d002e 0xce432682350796 0x18653c89e1067e 0x37630d86390391) (w 0x298a072c43f1621 0x91445c411182fa 0x1c72089c6cb1532 0x220c23341419342)) (q (w 0x18145558660829f 0x261441741518c62 0x726333832a82bf 0x1dfa0fcc2030d0d) (w 0x18dc576421f830a 0x9162448a8e8457 0x2d820c7c40b031d 0x16142c7424d88a2))) (q (q (w 0xa3e24484dc84a3 0x294a157c4e907fd 0x10b42e742b38856 0xb9e27484a4856b) (w 0x1012175c62f0945 0x7ec12d406780ce 0x96e3008bae83f7 0x2c920fdc1fb1659)) (q (w 0x15a43c542ed9372 0x1864dc80608627 0x2b2051c5690145 0xc6606580c3048e) (w 0x261a18dc4390d95 0x11841e6813b0fa2 0x2292195c887088e 0xcac497800307ea)))) (q (q (q (w 0xcae08e8003930e 0x221c23083cd0962 0x1474008882701fa 0x1e244c4815f103a) (w 0x422382c9058e 0x1f4c2bb878e868b 0xdbe3ae8b528693 0xe3e000856501fa)) (q (w 0xe3c1c8c011104d 0x41a4878902be 0x1e241c8815e8797 0x15941b743918002) (w 0x169456a436f8002 0xd7c22e82db09b2 0x8940b143db85fe 0x57201bc03702ba))) (q (q (w 0x51a0aec74b168a 0x6320a3c39b0fbe 0x2a541e884df0032 0x2d341b681470a16) (w 0x12ac01b815d0a72 0xdbc07383db08be 0xa8c4a287a302f2 0xf2c40e848f0722)) (q (w 0x1e240af851b0692 0xd140008565088e 0x1d220a3c2cb006f 0xf3425887cf0656) (w 0x111c443846106de 0xa844fa432b8a3a 0x29341ba872108e6 0xbfc28d8af7039a))))) (q (q (q (q (w 0x39c07e80090e92 0x42b284470656 0x18b41a28037028e 0x2b041c78abc8013) (w 0xd140a380010012 0xdec08f80028013 0xab444383cd0a4e 0x234c5b389ad0562)) (q (w 0x15c444482ff01fa 0x51c00087850012 0xb0c4ad4003868a 0x2600080370006) (w 0x2401b877b130d 0xcac16189ce8657 0x47400180370002 0x2af40088746806f))) (q (q (w 0x2400181470002 0x5143364003806e 0xa0c37a40098b66 0xc440a68324806f) (w 0x61406b41458c76 0x26e45d341478cd2 0x28020a6c45f08c2 0x12c45b38209146e)) (q (w 0x26f2192c4470756 0x5c009832b86b2 0x172c5b643458032 0x15943f883450b66) (w 0x146c00184390002 0x198c31b8a8c868b 0xd1600183450693 0x1cec0bc894b0ee5)))) (q (q (q (w 0x1d64247878101ae 0x15bc3c7436f8ade 0x9fc19e83918f9a 0x22342da8a7304a6) (w 0x18dc26f865d063a 0x42b286630456 0x28f21cdc3450006 0xdc3e643ab8606)) (q (w 0x19b4006403782ca 0x59445981b30ba2 0x17c401b838f0f6e 0x42b287590cc6) (w 0xe6c1a280030872 0x874336804c806f 0x22cc53985d104fe 0x5941c7c4390b6a))) (q (q (w 0xafa1e5c56f0aca 0x4cc1d0829f03d6 0x4c52783570416 0x4ce27283d10032) (w 0x4cc33681ed04a1 0x15942b7838f0872 0x1d12099c2750796 0x1334446813315fe)) (q (w 0x1594234838f0796 0x15bc1cd83450006 0xc3318001006e 0xdd41af88a0806f) (w 0x1334255846d08be 0x19a40c281470e86 0x12ac3c34133888e 0xd7c1b4845f009a)))))) (q (q (q (q (q (w 0x11b41ba82731142 0x123c1cd8003088e 0x18b4000856f006e 0x12ac331850883d7) (w 0xdc24780030872 0xc143544275899a 0xfac0a683cf0c9a 0x1f41ed89870492)) (q (w 0x22840b4839106ea 0x117c1af802901de 0x4cc0f5827508c2 0x111c3168469064a) (w 0x147400185df0aca 0x401b848f068a 0xda42d9891480fb 0x3fc16781008267))) (q (q (w 0x261c443811501ce 0x9cc077837506be 0x1f401b83450006 0x1334331836e8203) (w 0x1e7c01b81350002 0xc1a2807d0202 0x12fc1f580508203 0xd7c1b4845f001a)) (q (w 0x40423683751142 0x177c223862d064a 0xdc1cd851d0006 0x1461a2807d1066) (w 0x51c09984e50019 0x1f402887cd0cd2 0xd141cd8037091e 0x10e4000856508d2)))) (q (q (q (w 0xd7c4a1400d8006 0x42b288870276 0x11aa01bc98706ea 0x29ec1d840518aca) (w 0x4f402580cf112e 0xd7c22f84b1097e 0xdc07d80ed00a2 0x261c497835107ea)) (q (w 0x340018439088e 0x149450040378002 0x42588209064a 0xde08e803680a3) (w 0x45407380ff1101 0xdd41af8987110e 0xdc4d7827301de 0x344b989a90006))) (q (q (w 0x1ba44d740378002 0xdc2618b1708be 0xc223800112e6 0x13343624037801a) (w 0x111c139837508da 0x1f631680370006 0x146406e8b730e91 0x198c36588b304a6)) (q (w 0x159403e84390b96 0x1f601b80030002 0xf8c1ba8a510a11 0x198c1d685f306e6) (w 0x1f4408848f0b96 0x42b284470c5a 0xdc00680030872 0x1f628c86ca801b))))) (q (q (q (q (w 0x186c45c82430ab9 0x3b42f88a9881db 0x15942e586630d96 0x3400184390002) (w 0x198c45940ef806e 0x10e401b80ef0b96 0xe00085650006 0x22cc21484331069)) (q (w 0x198c2b285cb0692 0x7c415c865c806f 0x4c01a863709be 0x17f4214843306e2) (w 0x9fc2da814b0356 0x159401b899b137e 0xb0c3d640378cc6 0x1eaa077c33f05fe))) (q (q (w 0x19e2e586df00ce 0x94c14380ef0f85 0x26fc41a8433109e 0x139426f80671336) (w 0x198c2348165111a 0xde0008003006e 0x1ca400a800f007d 0xedc1d9851b15ee)) (q (w 0x14240bc8494807f 0x23cc34d40678a1e 0x25743c988dd0f5a 0xfa077c4c313a6) (w 0x25743c9856508d2 0x4001803713a6 0x18b43758af6807f 0x111c3c9895d13a6)))) (q (q (q (w 0x3fe0008003006e 0x1434033817d0881 0xdfc30c82bf0ca2 0x5c1b88495098e) (w 0x194203800f0596 0x2bdc0e68b310e52 0x4c0c640678a36 0x3bc03387688203)) (q (w 0x274c01f80ff099a 0x11a401b879312ba 0xc0008565088e 0xfe00887ac806f) (w 0xa6c17783691421 0x19e2ef8541051e 0x3be1ac835b1619 0x3fe41089ef1045))) (q (q (w 0x4ce319849b0c91 0x27e04f85b707d1 0x1a0a0a3c20f0a59 0x5361018207072a) (w 0x5600a812f16f1 0x7ae3e280370f8d 0x21b2121c30b10a9 0x4ea13ac51b0af6)) (q (w 0x142a09dc07301f6 0xe4a147c42b09c2 0x1424558847f085a 0xafa14dc61d0766) (w 0x81c14642b98262 0x9042a842078406 0xabc28842cf8476 0x14341eb8510864b))))))))) (q (q (q (q (q (q (q (q (w 0xdbe1f280ca868b 0x287a1b8c0871189 0x5b21b9c39d07ba 0x123450d438f9566) (w 0xe5643789bc8723 0x9221cdc3691731 0x19944f143ad8afe 0xf2e26b86ce876f)) (q (w 0x28521e8c4d70de1 0x27921efc48b024e 0x2ad409f43e18ad2 0x97c50c43e38272) (w 0x10164bd820487ff 0x2dd426984cf0762 0x8b41f385bc8817 0x1e3425687ae845b))) (q (q (w 0x44a1f3c6690b16 0xd2432f896b1166 0x192a089c6630b96 0xe1c1ef88ef06b6) (w 0x2a5c13987b106d2 0x1ebc247878d006e 0x10344c5856f10d2 0x159408987b70f5a)) (q (w 0x2ea430e89508227 0x138c5da817912c6 0x2432139c6631746 0x1b244b7440d84de) (w 0x9043dd852c88ab 0x248c19b86050c66 0x9ac4a383f106fa 0x15cc2d382e5134e)))) (q (q (q (w 0x1d1c463872c86fb 0x142c08a817902fa 0x138c15a8489090a 0xe1425584b70f66) (w 0x2b845894457973e 0x251c1cf85bf00d6 0x169c2b988ab06be 0xad4244838504d6)) (q (w 0x1eb422b8b9f09c6 0x11ae2b98ba50ec6 0x18c42df89d70cb1 0x1ecc3358901128e) (w 0x1d8c3d6845708d6 0x15cc2ef87af174a 0x11ae13583310f6e 0x1d8a23dc9a115cd))) (q (q (w 0x17a222bc4c308ae 0x964364894707e2 0x3dc18782990da2 0x193446c81970c6a) (w 0x1eb422b89711202 0x1ea43dc85ad0412 0x11ac3db85a70ae6 0x2d6214cc7470f5e)) (q (w 0x12dc447430f8ae6 0x1ec43d7846b0f4e 0x249222bc299061e 0x223c20e88ab165e) (w 0x115c3d68385091a 0x1e9c3db85a70ae6 0xc3c3d887af08d6 0xe7a187c40f0532))))) (q (q (q (q (w 0x2cbc1af8385091a 0x1ebc20e8a0f0f5a 0xc3c2f4441d881e 0x2eda187c5a70ae6) (w 0x9b439681811746 0x1e9c5cf8299061e 0x13da136c57308d6 0x9b43d984b7083a)) (q (w 0xa643db8573173e 0x7644a3426d8f5e 0x8243d741d98b4e 0xb940ec89a710ce) (w 0x1ee41be82f70606 0x9b42d385730f52 0x1b8c14542998f4e 0xa2e1e386bd10ee))) (q (q (w 0x7062e181c10a95 0x199c32f84e3173d 0xf1c102430f8652 0x18d425b8900840b) (w 0x169c50b887708aa 0x8163d487b9040a 0x1704102830f0f65 0x7640cb819d0b7e)) (q (w 0x18ac1f08a750382 0x9b428b85a70ae6 0x1acc0a741978532 0x676142827a829f) (w 0x21da0e0c3d90a71 0x22c08441d989ae 0x8162428109870e 0xce2136c53f057d)))) (q (q (q (w 0x2a6a13dc7a712c6 0xa6624482b5122e 0xad61c584e11601 0x2e7a187c06b0279) (w 0x5841668a3b12b6 0x19cc0258b9482c3 0x258c573856b1246 0x8943da816104f6)) (q (w 0x7c40d58229044e 0x160c0eb87a90f72 0x27f409e806b041a 0xb363d887a7003e) (w 0x2b9c1bec06d0ce5 0x94c13e833d0e5a 0x37c09e801f059a 0x1ee408a812f01b6))) (q (q (w 0x21fc3a381cd0f52 0x83416387a703ae 0x11459b427d819a 0x5840a4816b015e) (w 0x8a4113822501ce 0x9ec00f81390356 0xcf4035825303e2 0x1ea43d8811d027a)) (q (w 0x1e9c18e858303ae 0x2be1c28656808b 0xa8413e82bf008a 0x1d1c16381cd019a) (w 0x5262c181d710fe 0x4e402280d102d5 0x2bc05087b1023a 0x1d1c15f8069063a)))))) (q (q (q (q (q (w 0x1fc16381d710fe 0xe242c18a4d0c46 0x4c45cf4045839a 0xe241fc895b008a) (w 0x1eba022c1cd039e 0x90420d83f1029e 0x17942f4835f00da 0x10419e813d0fd6)) (q (w 0x1ea43dc813901ce 0xc742df826c80d3 0x1a408a833d0bca 0x1a2c3da895b0b4e) (w 0x94c11082230f7a 0x20c0f886d30e5a 0x11400d81a90112 0x734101820d0292))) (q (q (w 0x1d1c16387a70b06 0x1ec2022c1d710fe 0xe14266806988de 0x175c557868306ea) (w 0x11f41ba806880ff 0x374341888b099a 0x160c4b082bf022a 0x1a6022888d039a)) (q (w 0x1044133825d0515 0x1ecc2f285e30a56 0x14543da82990b4e 0x2e7c577877d070a) (w 0x1a42df85cb0f7a 0x1ee403f820b05aa 0x37416387a70f52 0x160c4b082bf022a)))) (q (q (q (w 0x3c022888d039a 0x261c3d7407f803a 0x2862e580688107 0x45457b83750105) (w 0x7342c18961057e 0x7c2041c045111a 0x6ec129826f011a 0x256c2d3807f0bca)) (q (w 0x1a42df80830f6a 0xb1c3d38583039a 0x1a605087bd008a 0x1df42ce895b00fd) (w 0x1a43d88131025e 0x258415f80a10f7a 0x7342c18045111a 0x1163d682c70f4e))) (q (q (w 0x1143c68575173d 0x1fe333822a80d3 0x412041c827173d 0x172c1a486630fc6) (w 0x2eb431885a2811b 0x11b426684d30cc2 0x1ecc3d78447096e 0x172c4de808d06ea)) (q (w 0x1ee42bd8a950106 0x146c3d8862d008a 0x1ed401f80690f6a 0x2e744cb403f80d2) (w 0x23041d040698f5e 0xdb452e872d010a 0x1ed42bd82990f66 0x3c022878d032e))))) (q (q (q (q (w 0x1ecc25b87ad070a 0x65c3da857b0532 0x1eb41c280690f7a 0x1ebc00780450f1a) (w 0x1a43d64083807e 0x19aa046c03f00d3 0x12243d640a189da 0x289c47a80a10f66)) (q (w 0x23401f8083145a 0x38a050c03f173a 0x2a54254848708a6 0x199c24b83850af6) (w 0xb245ce8a2711ea 0x65c3da851b0142 0x1143c6808d0f7a 0x1ebc01f8083145a))) (q (q (w 0x1fd40ec89d4807f 0x954041c98f13fa 0x8343d487b9067a 0xca43d387af0f1a) (w 0x11401f831d111a 0xdc03487b0811b 0x1ef404687b30f5e 0x1e9c3c6833d04d6)) (q (w 0x11401f831d0652 0x24dc18981c4807f 0x4dc3da898b0a2e 0x1e342df86130c36) (w 0x11ec190865f0cba 0x8343d487b9063a 0xfc3db862b02ca 0xd8c32183e0808b)))) (q (q (q (w 0x8ba034c0a3148e 0x52c0d5868d0166 0x95435c408d8b6a 0x1ed4046878d1342) (w 0xce412982f100d2 0x27f44c68045067a 0x1edc3d487b90e8e 0x198c0b2820d007e)) (q (w 0x44c13987ac808b 0x271a022c4e3008a 0x20c4d584d70a62 0x29e43fa898f13aa) (w 0x177c3d487b9096e 0x1912022c0450f66 0x16c411982390b26 0x21dc19081a3067a))) (q (q (w 0x1c4431589fd14f2 0x12dc52d40698d9e 0x1ec401b87b3011b 0x12341024045808a) (w 0x29e412e80828143 0x27544c984d7170e 0x1ea43dc84b7131e 0x235a041c0450f7a)) (q (w 0x2c144cc833d0c3a 0x267c061831904a6 0x5f421d8085012a 0xdf404940af8912) (w 0x1cb41d5895515ce 0x1ee43a3898d015e 0x1ef45d287630f52 0x744e78b9f173a))))))) (q (q (q (q (q (q (w 0x4b40bc83708127 0x2d04512801b0126 0x1ef45d287630912 0x2e7c5ce80830f66) (w 0x1eb401f8045139e 0x11606986108037 0xc14041c06109ed 0x8e42a84093897a)) (q (w 0xb3c19e80af8466 0x7c1bb40d38c56 0x6e00d87ae81bb 0x372071c9d50f5d) (w 0x135423a811d15be 0x6c16387a68227 0x2ec43fa86f0826f 0x4dc16487a90f72))) (q (q (w 0x1e9c3d784d709a2 0x1e32071c0e30036 0xfc3db856f026e 0xf9c2fe413796b2) (w 0x197c2e881050b6e 0x9e427181650652 0x4dc3d889190c72 0x1e9c334822b12d6)) (q (w 0x1eb407187b30036 0x4de08e846e820b 0x14d429e81af0b21 0x2e7c2448bb68293) (w 0x273c07187b315b2 0x1e343d6803f020a 0x1ebc00d87a7058e 0xfe011871a8037)))) (q (q (q (w 0x2ee2071cb1913d5 0x12241c74105877a 0x53e1c789328297 0x1f20b0c4091715) (w 0x233203ec4390afe 0x139406c4197879a 0x18dc32e41a989be 0xe1424480e28377)) (q (w 0x73e273810481c7 0x7da0ecc0fd0ef1 0x2004233420581fa 0x8861a083268417) (w 0x28d2112c0371025 0xfbc27b4227879e 0x9b6160801a8453 0x90c18584bd11f5))) (q (q (w 0x9ee08a884884e7 0x225a13ec8dd0ee9 0x2ca41f6804b0226 0x7c2378adf09ea) (w 0x135408e8a77027a 0x135c59a428b8c5a 0x3f425b89d50fea 0x20a441c88130533)) (q (w 0xb34164875e859b 0x2d3c43042cd84da 0x132442142cf8762 0xb56216848902fe) (w 0x1dd4085860f0485 0x4d4160801b05aa 0xb560b689f68217 0x45416083b90271))))) (q (q (q (q (w 0x4d408582d505d2 0x632085c8130912 0x207a16ac131025e 0xb243af82250216) (w 0x592085c805059a 0x132c122422589c6 0x144c2648012859b 0x19a40bf8921123e)) (q (w 0xecc1de82cc864f 0x6c45f8b42859b 0xac21b8c1390683 0x1d043a8830b07f6) (w 0x4540c9801b06e2 0x1bbc1f2893b0bd6 0x4c30e82830686 0x197c1128a7d0a12))) (q (q (w 0xca4271822b1232 0xb041648327059a 0xc9e21c86690912 0x9221a1c2830ddd) (w 0xecc21c83a100fa 0x1f61b5800f0066 0x1e5c405830b1125 0xa8c1a080370ed6)) (q (w 0x201c46e876c8493 0x161403e866c8683 0x88203ec3410492 0x39c40681630afe) (w 0x202c0cd874d1282 0x2bd43cc42218f2e 0x19a4110800301fa 0x242d2800382fe)))) (q (q (q (w 0x1f4264809d1766 0xc9c1b58439058e 0x343a940098546 0xeb408c400d8ea2) (w 0x3c247808702d2 0x1cd203ec36b0766 0xdc08e8797118e 0x1db455c87368443)) (q (w 0x9b21b8c8070f32 0xc9c03e800d0012 0x8ac55080128013 0x19d203ec6690652) (w 0x2403e432781fa 0xd7c56a40098216 0xdc3b5407d8b4a 0x161453943778eda))) (q (q (w 0x36401b8aea86fb 0xca41158aa1071f 0x5b21d6c10b0cd2 0x1224097891705d2) (w 0x9342ee801685d3 0x249a126c4890262 0xeb4126848905d2 0x4c434743ad8012)) (q (w 0xed40978a14879b 0x20321e6c489079a 0x1cda1ecc819006e 0x8861108799118e) (w 0x8821f0c2891655 0x15c00683e1058e 0x45421c812900ba 0x4a6124834080bb)))))) (q (q (q (q (q (w 0x21d416082510036 0xb1c33482210512 0x49406f80db001a 0x17608a805d076a) (w 0x17e42d2822d0005 0x13241a583110ba6 0xb0400d812902fe 0x19a412884390652)) (q (w 0x205c0de88b68007 0x47433682bf0f32 0x9e411081b7053e 0xc12982890506) (w 0xb0400d832907b2 0xe148805d058e 0xf3400182c90019 0xe0858009075a))) (q (q (w 0x19a41158aa11069 0x19a419484e3163a 0xdc3fc810b02fe 0xab2004c0030fee) (w 0x1fdc02ec30b0b3e 0x243b488e504da 0xe16480030fee 0x2022004cb9710ed)) (q (w 0xbcc42240db8002 0x4963048a4a81bf 0xab2094c4350a25 0x1400d4221824a) (w 0x8b64b687c6800b 0x4a0adc4a702b5 0x25f2124c4c9098e 0x21da13cc76b021e)))) (q (q (q (w 0x4cc04942898a9a 0x158453683a48127 0x240c004429f8746 0x4ae095818c8013) (w 0x289a179c5d5153d 0x49c513412b8256 0x24b449c412b8256 0xeb64548a4a8683)) (q (w 0xf36124826106b1 0x7ba1f0c9311439 0xe8a0f7c4ab0a42 0xa7a1c4c389125a) (w 0x1e3a031c05700c6 0x5c080429f8a8a 0x132413084c70203 0x40600c810084c3))) (q (q (w 0x2eea094c17d0251 0x1c5c09e43e5886a 0x1026216810087cf 0x236c156845d0c99) (w 0x17a41e488668837 0xd7c5a9441d8bca 0x14440bc84ca88af 0x11ae1de83b30a12)) (q (w 0xb862d382e10835 0x4a220dc44715b5 0x159c53841298992 0x17e431888c288eb) (w 0xa643a2448f8cb2 0x1e84160801b0592 0x10b43ca44918f2e 0x199c1158ac3009a))))) (q (q (q (q (w 0x10b6248879b0652 0x1e6424bc0370f2d 0x12443cd84e30937 0x164441f879c893b) (w 0x27dc2d285a70696 0x101c3cc88d90622 0xdc07e81c905e6 0x186c3cb84ab04c2)) (q (w 0x197432f850f0c26 0xb0400d842d093a 0x199c198832910ca 0x12443cd817f0bbe) (w 0xb0624487948393 0x1e6c33384e30a22 0x12443cd849b0922 0xabc115804c85e7))) (q (q (w 0xbcc333850307ae 0x12443cd80370f32 0xca446588f485e7 0x1e6c27185df0cce) (w 0x1d144ab84078922 0x138c179850d0916 0x1e6c33380370f32 0xbce3cb81c90922)) (q (w 0xdc4ab84070f31 0xbcc0c287450392 0xc3cb84910f36 0x2cd20e4c4910f36) (w 0x255c54384b90a5e 0xbce3a287a10ec2 0x2dea203c57f158d 0x26447c80c100b6)))) (q (q (q (w 0x3f459a40c182c2 0x1860998060885b 0x26aa060c2530181 0x15b43cb87f503f6) (w 0x12463cf87a10f22 0x106425d8a1304e1 0x1afc33b88770d82 0x135c268849101a6)) (q (w 0x1e7c4fe87a10f22 0xc6e2bf831a81a7 0x1e3a248c0370f31 0x139c52a449b8392) (w 0x12bc27943bd877a 0x292c10782e2893b 0x83e17e8219067e 0x86610f8667055d))) (q (q (w 0x6a157c3170035 0xadc00d41b18362 0x43e087801a856f 0x6a171c6290035) (w 0xb1400d42c38586 0xa7614e801a858b 0x6a0d6c1ad0035 0x6d400d41b38366)) (q (w 0xb4e15182d2836b 0x6e20dbc2a3036d 0xa8c46a41b98546 0xcd619a801a862f) (w 0x6a251c9b10035 0xa8c2d744a594d6 0xfee15183fa894f 0xee2256c6950035)))))))) (q (q (q (q (q (q (q (w 0xa8c41f43b98546 0x2fe05f801a896b 0x572008c0110035 0x9e400d415d8546) (w 0xd8c4488a048037 0x118c30788e884f3 0xef2011c0230042 0xb0c1b842a38916)) (q (w 0x23740c28753030e 0xd8e0bf8377100e 0xae081802b0561 0xa1b8c2c90ea5) (w 0x94c0cc81e70aee 0xca4163834b0f32 0xac17883630cce 0xdc440381030046))) (q (q (w 0x17a41f888a4897b 0x190c1a582530bca 0x118423182f10962 0x17fc30082ad1612) (w 0x15dc07e8b930c06 0x45e08b88c888c7 0x197c0d483c50236 0x2712267c7dd1036)) (q (w 0x1d4216841f0962 0x7940278116883f 0x1f7440d84ed083e 0x16fc2f285e70b52) (w 0xca43338807099e 0x45e1b483e8809f 0x105439b87f90136 0x17942f385a5081e)))) (q (q (q (w 0x1fe42bd84b4882b 0x17a440c861b0b4a 0xfc42e088ed0cb6 0x36413084150b7e) (w 0xca4129804f07d6 0x15dc2ef86670456 0x1e6407e8b93102e 0x201c46e8377058e)) (q (w 0x1b1c0e88818809f 0xa4c30687c1057e 0xbc418882ad0462 0x15dc231804f0696) (w 0x4541b187dd1036 0xca433380fd097a 0x23741bb82c70f32 0x2d6c027c003100e))) (q (q (w 0xac41bd819500e2 0x201c07e87dd055a 0x12fc321826481b3 0x181c0cb422b8962) (w 0x1184233844b110a 0x77437b867284cb 0x1d4132822b04c6 0x13c5ad813b00e2)) (q (w 0x2e4c06c82f90612 0x1f7440d84ed0aee 0x1e62027c80701fa 0x9b41b8804f058e) (w 0x199c5bf404f8006 0x158206cc4e50652 0x175430d8621133a 0x4ee1c584e91642))))) (q (q (q (q (w 0x21da115c4230811 0xb9412083f1134e 0x11d2132c5a716ca 0x9042e4887706c2) (w 0x8ac17781048483 0x416271851114fa 0x19821b1c5ff0b25 0x12142ea8b13057a)) (q (w 0xaf61c2847f0c3a 0xe2e26f84c70221 0x23f21f8c0ef0e41 0x1f4a204c0f50616) (w 0x2aac30a44158216 0x138c499893b06ea 0x51a20fc6630912 0x139c32c41478426))) (q (q (w 0x4400242138c6e 0xe142c1888a885b 0xb54187811888c7 0x24cc34e830f822a) (w 0xe1424482ef057a 0xc9225ac4e30f86 0x56c0b1432589c6 0x120c27e848682b7)) (q (w 0x87c1eb8856897b 0x161429a43d789c6 0x16c2267c3690b66 0x192452584dd87a6) (w 0x27f443344e185fe 0xbfc1ed8afa89d7 0x137227dc4b711a2 0x7cc39e8b970336)))) (q (q (q (w 0x137616487c683e7 0x1d4c55b80fd100d 0x13fe139876c89fb 0x13fa280c665167e) (w 0x140439b44ff8622 0x9b43a984ff09fa 0x13f640a87990652 0x133440a89d5100d)) (q (w 0x199402784fd1512 0x1f1c26e8329103e 0x24a27ec7c7058e 0xa7c3b084f309a6) (w 0x2ce2049c7990f36 0x134e30d8637099e 0x196a032c0651545 0xbd432d44ff911a))) (q (q (w 0x14cc56484a28a03 0xf8c5ae89528a07 0x44e226811287c7 0x24e3c787910125) (w 0xada286c6631541 0xada0d8c2af0362 0x14c0e2450f8366 0x7164ea879680a7)) (q (w 0x138c51082c10535 0xa7c0aa429b8766 0x2a2c3ca41558ec2 0x1504271829b053f) (w 0x5560aa87968537 0x1e5214fc4e3053d 0xa7c0e7804d048a 0x132122c5410536)))))) (q (q (q (q (q (w 0x1aac0c183bd051e 0x2d8c147c4e30916 0x1cac0aa848b0306 0x138c3c78761081a) (w 0x12940da84a28537 0x1e54512829f8e02 0x226c45d82f11682 0x1e3c1f2872b14c2)) (q (w 0x21dc35989f087cb 0x138c16083e4881b 0x91433187a50536 0x15040e481c50f36) (w 0x14dc18e86d48583 0x94c10e8223066e 0x30c0658851160a 0x574281421d8f1e))) (q (q (w 0xd4018853b0a72 0x12f201ac09111ce 0x15c02d86410c42 0x11da01ac035001e) (w 0x3242df82070786 0x15041ba81610a92 0x16c16a84bc80b7 0x14e430d86210a2a)) (q (w 0x2cc04a874b06fe 0x12242c88035043a 0x5f409a84e30a16 0xa6c3c7889b0e56) (w 0x198c3d2815f0c56 0x13201ac541048a 0x141c21d842b077a 0x1e3c44d872b006a)))) (q (q (q (w 0x9142a086630f4a 0x9345a0829e806b 0xbc417f87950912 0xa6c271878f006a) (w 0x150412286630f4a 0x8ac24c84ea806b 0x52202dc7a50f22 0x1c04310884d0072)) (q (w 0x2c7c1c6884714ce 0x16a402d82a30882 0x216c2f485a50b56 0xa3c2858a61081e) (w 0x1d1424583df02f2 0x57c14d82c1006a 0x150412286630f4a 0x1e6c27181c90f1e))) (q (q (w 0x21243a24039838a 0x122449d811514ae 0x185c27187970f2a 0x3f422b8b7680b7) (w 0x16c17140b385fe 0x12440e2879b0072 0xe63cb81c50f36 0xdc02dc1c50f35)) (q (w 0xba20a4c7970f32 0xd041ce870106d2 0x1224033822b07c2 0xe142bd851b05de) (w 0xcc0e0844280cf 0xe8c4568401084a 0xd020aec36d143a 0x574380838914da))))) (q (q (q (q (w 0x62c2bd851b122e 0x16a0aec067070a 0x1e7c3ca814900ce 0x2dbc43540398072) (w 0x12343a280110392 0x13343cb845108fe 0xe1428d854108d2 0x4202dc0670f36)) (q (w 0x1d1425b81c9062e 0x1e6c02d815d091a 0x16e3cb803900ce 0x295a033c4fb0021) (w 0x7d419341498916 0x16c3ca415d81fa 0xe9c1ea816c80b7 0x185c29d80330746))) (q (q (w 0x57e1b684510c42 0x298442d893d0679 0x5863d2840f115a 0x288433583e50535) (w 0x16143d2838102da 0x1874228861702be 0xe4266805b0392 0x21c09e87448383)) (q (w 0x12141cf811500d6 0x57c2c281610382 0x1e3c01c84cd06da 0x1e7c228861d0392) (w 0x28941ad408780b6 0xe42668453010e 0xd4069879a810f 0x274395833f147a)))) (q (q (q (w 0x128c020823d05e2 0x3f403582e3036a 0x4e409e876101ce 0x7243c780391502) (w 0x16c3cf87970e8a 0xdb423f8375022a 0x2ab42408b410e02 0x295c01c84cd010e)) (q (w 0xd601c84cd010e 0x1d8417984b90451 0x26ac3cb40418f2e 0x21e01a84890f36) (w 0x1244e3856d0a9d 0x4f4305804b00da 0x33c452887308be 0xec43788b3501f6))) (q (q (w 0x13bc2a680498c56 0x1e443d084d1010e 0x12243cd80390a3a 0xd43cb848d0e8a) (w 0x1e6a02dc05b0f3e 0xe401a848909ae 0x1344034403580b6 0xd601a879480b7)) (q (w 0x1e6401c80370385 0xada01ac797006a 0x4bc2434039836a 0x176c341408788a6) (w 0xcd415786490c62 0x1c040da84a305e2 0x1d1418b82e31682 0x2763cb80350956))))))) (q (q (w 0x1a626884d700d1 0x1e441f782ff00c1 0xd425584f709e6 0x1344024874480c3) (w 0x14743c887a1058a 0xfbc3cb80350956 0xada024c0110f3e 0x1fd402440cf919e)) (q (w 0x12ac27984f700c2 0x12624d8797006a 0x18602484970f35 0x55413084a50139) (w 0x72451280350b0a 0x1843cc848909c6 0x2763ca80490f36 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,15101075568),(2,8412152194057900466201),(4,20273019115432268041168146584536784942),(5,160630559239966440440132097873712752279571),(6,1013427577392660504),(8,15504023604),(9,119860593524869),(10,69521425950599287018160275),(11,119860593524871),(12,119860593524883),(13,671110017394835484),(15,1677901829),(17,3136185197056112009221),(18,104465551245351),(21,46733271146501),(22,515045322516465967765447049350),(23,68010120926460533521105029),(26,125908846706728),(27,15100207189),(28,73752924452052735045443636),(29,66498963705999737574629509),(30,1080969473349263401),(31,468412297619251205),(32,6198808653877673189416),(34,4501537032622733172755),(36,125905356464168),(38,981897982156013608),(39,123709421002838),(40,61578758774869),(41,32039153918680209994088487),(44,126455716831369),(45,152464114761150225514730733402938300448833),(46,46732801187860),(47,13825794191),(48,125905356382248),(49,574474001738252496559116836999),(50,109414159106183),(51,8560329707615746170945),(52,18611342133929470888028653979716567105),(59,594281345004011761899538546821),(62,1044961014946766885),(63,15101288641),(65,29319845731931171890667580),(67,122060220711059),(70,6510272597),(73,67707741969666279373242408),(78,8597214155032496603176),(79,72845898136035275568423069),(80,67103315993873461336522897),(81,17614360282423148789742580149585592324),(82,247613700556247612757293187076),(83,46733270949913),(87,4353900032386247565359),(88,207993875794555023565875363844),(89,8560320621249506484249),(90,4295393304),(91,80273342496881),(92,14499438108649850052614),(93,30225949706237499448532996),(94,117661166796885),(95,1080950232232017972),(96,569512871704839009955736592433),(98,8892371097102147199126),(103,604171565252566992884712636468),(107,77380144799411770624311449),(108,1013428677307277472),(109,123152282419287),(110,2150190460839210870385625769623570),(111,382841706414252057),(112,105563585937469),(113,71939646596775861007605961),(114,77380144799411771899355281),(118,9261337509272361509036),(119,7969961797884849471620),(121,14942159953224739758086),(127,69521647351997886754103337),(128,131956026753228),(130,9445746394417134641312),(132,534855084150575985353580265617),(133,16107708528),(134,1013422626637553797),(135,86321663090740),(136,8892344075504718160017),(137,35667222852299280850976793),(139,71335072956955161272066188),(140,68010047270111171421732997),(144,727944410248868926824579923974),(145,1013398437112578076),(146,59377990410291),(148,9445746394416463192209),(149,72544072572557683256926340),(153,6376087612),(155,51682885550105),(157,127558852731087),(160,262468980437430407245248929817),(161,548888),(162,986394433817002141),(163,468429893160804397),(164,1013431976379170969),(165,557140121105158536195325821085),(166,9224453027224081776827),(167,4564091872093495685051750840246422),(168,67102393305367561158582342),(170,864783497902096424),(171,35667148993257142550298631),(172,454914143926263849),(173,56826376431345253139759244),(174,490939092184629273),(178,140753663410348),(179,85766202359836),(180,72846340934460285912645768),(182,981902929958609095),(183,51681207427091),(185,468396903785209861),(187,131951663906880),(197,1071983720276877513),(198,131951194325124),(199,968387732090044559),(200,8560194582591138570249),(203,8187912261),(206,132503634845841),(207,454899300049461268),(208,2150185501824687082370019671310342),(209,4353900032388328071215),(210,10773348923201055662084),(211,10773348927599370608644),(212,1013432526067826774),(214,125905424130100),(216,73751042816591677388529716),(217,125905692565556),(218,125905155432500),(219,774711505958502453),(220,1026913085091250229),(221,140752388317374),(223,34156176199688194714189870),(227,727940178934465571109608914953),(228,12953387048),(229,3837377668281373466665),(231,1153053461439013079),(236,436895897126084633),(237,4353895527688920752169),(244,574474001627545014367587459225),(245,123709420994624),(247,557139818430878128198046449689),(249,13429734139950069620777),(251,53332153114644),(252,7121222419309793493125),(253,18611342099260499994968268333807779889),(254,876630),(255,1436706559140151340),(258,436896998315434009),(260,7248502869),(261,901254202544546668358113001492),(263,4362510381),(264,1315893708569132548068715563213403113769811972),(265,140753462059223),(268,8302007728900203356313),(269,797212457570738214),(271,1013428127618572441),(272,486424497910882324),(274,1153054010859249836),(275,4132561619850535206916),(277,1080987620258488521),(278,64684615408069254316466217),(283,2150098844208105591414070947553286),(288,153826075036891210272161813774804982382636),(289,29140413816857),(292,1013431426018943109),(295,16040190086),(296,9445818459157327061168),(301,67103352950386161726840915),(304,1080987620459790493),(305,14610330271413866733609),(306,153825244228829025491736873224252082716713),(310,1581108),(313,53329870954521),(314,1040457422434017446),(315,106115355779217),(316,454910295165534213),(317,83018832584729),(318,1080949679992774709),(324,2150158272886810824055760099852332),(325,58280626544665),(328,1085494517548261569),(331,255041944664605417660546752534),(332,477434892519907353),(334,1466420),(343,103915459944500),(345,1013429776952729684),(346,1040455223410811033),(347,9002857882567748780084),(348,968378385436033159),(349,1103503968993730758),(350,8523395679932774998217),(353,1384500),(354,1253428),(358,9445746393866841956508),(359,8276203598841108847657971733774353),(361,105564391800885),(362,131955824976004),(364,20273120537384713750988959751904575532),(365,59379802447925),(366,508942496181952553),(367,508966138500735024),(368,4169432590550647144501),(369,16443547700),(370,4169450606598088564777),(371,9445804941212290506950),(373,468430991934496847),(374,217709476847662),(375,1040455223679312073),(378,12953575596),(381,6174498845),(384,132506655170726),(387,140754267390145),(390,62128581353501),(391,4868335443184006605361153274208281),(392,106115557081245),(393,4353895527688987418631),(395,58034637861888865314603033),(396,62871743399174749788635270),(397,1085494518890438832),(402,9445746394417134690464),(403,414377898519330841),(405,8892371100945806835844),(410,103915527053364),(413,6936696433976968110220),(417,77380144830927622167339181),(418,9445746397715736666272),(420,132506655138011),(422,80273342496835),(427,108311694327940),(428,109411205955716),(429,116008275722372),(430,124804368744580),(433,554003234286264358),(434,9224412491528900444350),(435,1459221259950268420),(439,66800826302577616448790664),(440,117660696887320),(441,70126110248360382553465030),(443,123709420699676),(445,247613699965983328697571246086),(446,77380144848955216427032752),(453,1085491219952541841),(455,1013429777288773836),(456,8523395679382079217814),(457,1035941177416278150),(458,72846304058932653953048658),(461,70126147069782688925884552),(469,4362444817),(470,3984965149812209393700),(472,15053020595190753755202),(474,112709740839044),(475,8892375605649107067056),(476,8855121764102300934165),(477,113809252466820),(478,1035948325315731656),(479,1085495068847775951),(480,120406322233476),(485,122407650382626227061620802),(486,8302030241950000717958),(488,119687567288493311418531906),(491,8302007728900069138585),(492,126458938441830),(493,70126146529278156947759125),(495,123709487784083),(496,70125999554385140944257157),(497,15089828501749435277337),(499,8191322758108934250504),(504,7969961794035753451544),(505,60480052568102),(508,1085494517279801510),(509,702645110458195989),(511,4362444841),(514,123314603042287727034343490),(515,8892402627247341117606),(516,50581091885081),(517,15053052129185513529410),(518,2150145891370613264440178894028844),(522,16107044928),(524,6510190609),(525,53332153114692),(526,18777536198221792527885992874081648684),(527,4888617852484910064303763817816162),(528,12396716474023572766736),(534,8522832658500157775897),(550,64877293658137),(554,262470492258846274375257702404),(561,1071983719337238697),(565,77379554490087314971811993),(567,51682885550102),(570,62129320009796),(573,262468980437430415491586138137),(583,77380144857958566250020956),(584,1013427575177519144),(585,35738289086512),(589,11274813480),(590,6510329947),(591,29139474292761),(595,8264825944947502260245),(596,120410953269398),(598,5608481308422950846488),(601,508966138500735047),(602,72544072586067930838990873),(608,468400752277233669),(610,2150173130585465956269840052797468),(615,9003096601389707141321),(617,621519653088619481380817543264),(620,50581561843748),(622,117658012532800),(624,110016751094943378238251052),(637,8560320627847918526517),(638,117655261069376),(639,140754267521196),(640,1153058959533809836),(642,58337533705856942135672968),(646,132506252337342),(647,73752924452052736723288116),(652,132506654875825),(655,14905478176593689428021),(656,8302030241949530955840),(657,4021845122213212553269),(664,4362461201),(668,1062977070777794724),(671,1071984270166614182),(673,8449622213886123122823),(674,756690503667785768),(678,5704917069),(696,1080989267780247616),(715,414377898989232148),(716,130300315705397),(720,14647097636781151133702),(739,1648379043718479918),(750,1013428127551529110),(778,140753462083795),(822,1085493418036633764),(823,53332622876701),(824,1769950938648330244),(825,1787965337157812228),(826,414377898519330836),(827,1751958533056086060),(828,6174416941),(829,1823994134176776196),(830,1842008532686258180),(832,8412399899736201928725),(833,137454927200428),(834,3252489),(836,508942495577907241),(839,1013428127148458119),(840,3318031),(843,4362584123),(844,3318037),(847,3318043),(848,13745371881479),(850,3219749),(851,3252517),(853,8302034753246343667857),(854,3350821),(856,3252519),(857,262471398990104467996261335084),(858,1769972931565568044),(859,32038858743756181790359570),(860,1783483730447679532),(862,1819512527466643500),(863,1842030525603495980),(869,8892375605650248040624),(870,14499618272979467206722),(871,14942340130748496445506),(874,130857119236286),(875,47832312815641),(876,10773348927599370608649),(877,80273342496875),(878,77378373754336014845083793),(879,72846562322414616415027369),(880,3252549),(882,277331515939669825596911108140),(886,262463238002884740209696759812),(888,14610298737421724516418),(889,4169455102501000355844),(892,2271892348216903025082114740076560),(893,468429892288651341),(894,3318097),(896,756685010740740136),(897,1026900988382969956),(898,109960961769604),(899,80273342496852),(900,864771401797632064),(908,963850593599782998),(911,1035908187637710950),(912,684627416702812184),(913,1008886589873487968),(926,3959857188),(929,77380144799410671112683673),(955,1026943871617933408),(960,77380144799411771630887057),(961,8301940153461960220805),(962,5704802357),(964,131956697530473),(992,2150098844208105591415719610859524),(1000,3689691127350883926025),(1003,2150098844208105591415721020260358),(1005,72846230253995843654844549),(1009,77380144857964065217847501),(1011,1080989269927731296),(1013,7248289851),(1014,968378385436033177),(1015,633893310382813301942974087313),(1018,6510256205),(1024,13429734148748914237484),(1025,68010268698602296885616785),(1038,1080956279747059736),(1048,131956832239721),(1053,7674566190327676338225),(1054,463924093772251215),(1056,4353900032388126875727),(1058,382838957635182617),(1060,46732801155094),(1065,132506722296001),(1068,119307280056404),(1071,1153058959735447742),(1075,279808000370424893023302664236),(1076,8892362091551219982469),(1080,292763115857453076),(1081,1787965337627713540),(1083,262470492037476332793191841836),(1084,968384434159108228),(1086,1085491219684073617),(1092,1080989265095893016),(1093,1071984270166769833),(1094,1564844),(1098,62129185718332),(1100,53198639728292136364343429),(1101,62126769537041),(1103,1751958533525987372),(1104,72846230253987597116801177),(1105,2150190453584585897409895756611588),(1106,32040223973969267557703684),(1107,6174507067),(1111,3837377660034230853670),(1112,6510329885),(1113,9445818464106941382829),(1114,62126769553449),(1116,16845750444),(1117,4362510384),(1118,30226281806164425760096260),(1123,22541666271249),(1128,50581897388052),(1129,414377899324776473),(1132,59379802611732),(1134,5704687645),(1136,50583239688252),(1137,382843355278901268),(1144,14966071388),(1146,9445813951710079991958),(1147,29139809804293),(1148,62870636653085369849487502),(1150,50581561843732),(1154,35738154770449),(1155,864776894657568821),(1156,554007631661555782),(1157,12684107824),(1158,4362469405),(1159,14942340133497879494722),(1160,9445818464106941358256),(1161,140753462083777),(1164,137454054727873),(1165,900803498021822473),(1172,126457259827241),(1177,1013428677844189334),(1178,131956697014313),(1181,1013428677844287638),(1183,1080943079768596521),(1184,59380540940324),(1187,508967237810782249),(1190,1153054010657718444),(1194,62126769553425),(1195,6198808653876867432469),(1198,131956697792617),(1199,131956697014356),(1202,15089945617330784911409),(1203,132506655146153),(1204,4169432557562009690129),(1206,508962287592579113),(1208,486445941139406884),(1209,126459139391593),(1211,62128917282893),(1212,382843355748802580),(1213,123314603042287727034376258),(1215,22541934731269),(1216,6510313563),(1217,62126769537065),(1222,5704458259),(1223,6510305365),(1225,62128917225549),(1226,46731995848709),(1227,1085494518689226953),(1231,62871559003799854209179781),(1232,1787975785739788313),(1233,7583834157),(1234,14832058428),(1236,126459138875433),(1237,6510256208),(1239,1035953268822188056),(1241,4169432590551452655652),(1242,6510215247),(1243,123314603042287727034359874),(1245,1085495069048881318),(1246,132506655170758),(1247,126459139653737),(1248,277330607695589446404865884176),(1249,8892199942722308931744),(1252,257522056647699677509469937670),(1253,2271899778577775274351287710793772),(1254,124809201172684),(1256,4353900032386247581734),(1257,131956832010345),(1258,6510329941),(1259,14966071381),(1260,35738154827823),(1262,4353900032388127006799),(1263,104464745938995),(1264,6174548027),(1268,1085494518689046718),(1270,1085494518957662409),(1271,463926291520200745),(1273,14905446628855839596585),(1276,53332622827535),(1278,532539),(1279,104466155356310),(1283,32989308690452),(1284,508963939276161072),(1285,35737685041172),(1286,262470492037476332790977060868),(1287,4169432590551452655684),(1292,4362469421),(1297,7969916788280344584325),(1298,999917878962102407),(1300,3837386660635610390535),(1301,46734747344921),(1303,753731),(1304,10404369013426366930965),(1305,807172572984498698003656917070),(1312,10469777501),(1313,120411020517574),(1314,1085494518957547718),(1316,67102393219790921095675942),(1317,67077457584181),(1325,6510313559),(1326,62128917282833),(1327,1260136400224025753728053108804600303205023781),(1328,756683909819277361),(1329,8892344075504718184593),(1330,53332488675408),(1332,6510272592),(1335,414377900465627161),(1343,531472589483352083),(1344,46731190542358),(1345,6510256195),(1346,29139004497942),(1349,77380144799411771899830473),(1352,122601385541654),(1353,9445818464106941382847),(1354,1044962122311262409),(1356,1153058959735447774),(1358,1777731),(1362,1810499),(1363,77380144857964063606808745),(1364,35738288988177),(1369,68010268680581851062206621),(1371,22541666254865),(1373,9445746396616225120464),(1374,1080990364607520792),(1375,1324083581899038729),(1376,1080990367291875392),(1377,140751515803838),(1378,65289669010057028514816133),(1382,4169459613797343305769),(1383,35737685082148),(1384,2089338278454304056201834943021062),(1385,62126769479721),(1387,1049465172316979241),(1390,120411020517526),(1391,531476438914899987),(1393,97868078956694),(1394,4362584117),(1395,1783483730917580844),(1396,1013428127752855750),(1399,8523413693780588830886),(1400,1013428127752904905),(1401,67076719550524),(1405,53332018757692),(1408,1013431976379072665),(1410,131957436235919),(1411,1044958823038181577),(1412,67075914219597),(1413,1085494519158989001),(1415,4362584093),(1418,123709488152729),(1421,1013428127752831126),(1422,77380144799411770892746909),(1424,1044962122311327951),(1425,118210721669252),(1427,5838675976),(1428,6510329933),(1435,19948751844240868136501252),(1436,1008926177124515936),(1437,999917878962077875),(1438,657599221734318173),(1439,77380144655278989489971345),(1440,122060287959187),(1443,5838675988),(1445,64987179116064012466552977),(1448,117660629925952),(1449,8560320682272401825812),(1450,53332018872340),(1451,2150158270771006118244577152737324),(1453,382835107062530056),(1454,47831507476487),(1455,508942496182009897),(1458,508967237810921513),(1459,6107603004),(1460,4169432557562143907857),(1461,50583239294995),(1463,436895897461628953),(1464,7248535643),(1467,382843355748802585),(1472,15089914069593136472110),(1473,70125630574459423940616337),(1474,2150190453584401461496005454520324),(1476,12819243073),(1478,59380138156052),(1480,1013428123457339524),(1481,508962286787174420),(1488,262470492295739762522475274265),(1492,999917328870744217),(1493,8892371100950370828488),(1497,71334740861516989435453573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080858 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9242d2895711b1 0x6d404e8b070a72 0x28945a0870106da 0xd4255879709c6) (w 0x1e5403087990912 0x13204ec0490f36 0x1e6c01a84c9098e 0x72418b40d38092)) (q (w 0x1d1401a84ab0f2e 0x2374162409d813a 0x4be3cb8761013a 0x49c380836d1589) (w 0x34c0b684230bba 0x150c09784c9098e 0x1843cc8489013a 0xd43ca80490f36))) (q (q (w 0x268c16d8a5e806b 0x169c25b8a0f1366 0x273421781e88093 0xfe44f684e90c42) (w 0xe1424689971486 0x148c57d40618afe 0x27625b82ff05b6 0x1b9c38a85c71465)) (q (w 0x104c298898f0d9a 0x145c31584f70df6 0x1e84030879f12e6 0xd43ce87970f22) (w 0x122069c5df08d2 0x210437c40498f12 0x25cc31584f70df6 0x145c3cb87910f42)))) (q (q (q (w 0x49e01a879d0f3e 0x1e3c2ef80d300c2 0x106403440d38392 0x265c3cf812712e6) (w 0xd425b89d5099a 0x1e5c0e4878f0bbe 0xb9a093c7a10f22 0x134097c16d0ba2)) (q (w 0x198c28484c9098e 0x1e6c244843909c6 0x16341b9404d824e 0x131c130816d057a) (w 0x122402680350992 0x9042f2412789c6 0xcf41d5820905be 0x29842d3878913fa))) (q (q (w 0x1e8409388030e56 0xd43ce87970f22 0x7243c7804d0f4a 0x2822093c4e30912) (w 0x2984177879f0ace 0x49c207843b0456 0x1343d280350f3a 0xada093c1c90f1e)) (q (w 0x1243cd415f81ce 0x1e840e4878f024e 0x1e5c01a879d0f22 0x9e2024c04d0f4a) (w 0x1243ca404d8206 0x49e32184668093 0x5863cb80490921 0x1e640b0808d0f35))))) (q (q (q (q (w 0x24a024c7970092 0x130c2348331006e 0x126c02487610f2e 0x12409681548127) (w 0x18ac20f80930f32 0x265c3cf89730a2e 0xd43ce81c909c6 0x5563ca80930f32)) (q (w 0x1e6433780d30081 0x1d843cb84b90126 0x5543cd87950092 0x1e742a288948083) (w 0x1043d28049006a 0x1243b087970986 0x10616880358936 0x2222024c0010ea1))) (q (q (w 0x38a049cabd0022 0xbfc17040d38afe 0xb0c45a803481c7 0xca43a4875701c6) (w 0x420aac751063a 0x1d2418e815515ca 0x97402941558652 0x2d942f2854b0a92)) (q (w 0x1d44104836110ce 0x145c2d384750fd6 0x18ac3ad81430eae 0x122440140538e92) (w 0x9843a784e302c3 0x21dc4bd83eb0eaa 0x9bc12e87250d7e 0x50c43385e50bc6)))) (q (q (q (w 0xd20b6c5df0eb6 0xb6c17281c18586 0x8240b684bf078e 0x16243a741c38fd6) (w 0x2b3401a81ab0a72 0x83443385a506be 0xcf43a441c58286 0x281a0e4c31d0652)) (q (w 0x7a617b89e108ba 0xbc40e283af0819 0x26411782af03d2 0x178401a87250356) (w 0x94c135826f04ba 0x70c2d285a90392 0x1d4c3a4875b0286 0x5543ac80530092))) (q (q (w 0x6ae194888d041a 0x190c433844908c9 0xd45af8acd05ee 0xcd415b82c301ce) (w 0x2b9414e82e30366 0x16a43a8820d0286 0xcd432180ce8387 0xcdc14e82e30366)) (q (w 0x1d240e185e10926 0x8340aa875900a6 0xc74194832f111a 0x1192067c7510356) (w 0xa7417181b302be 0x193416d860705e2 0x8240b684bf0c8a 0x1d440d580cf0fd6)))))) (q (q (q (q (q (w 0x14c02487530e92 0x223410681550eb2 0x2c3c3a040498652 0xca43a4831d0092) (w 0x3427d87548093 0x7343a78aef0ea2 0x24c55e881d0a36 0x177c02485651112)) (q (w 0x123a006c3290e92 0x58c27280498956 0x15425680ad049e 0x5f433188f90196) (w 0x14e3a08099087e 0x1d443fa84b70841 0xcf43aa89f30dfa 0x2aa4392819d00a6))) (q (q (w 0xb0c17882f7006a 0xc743ad8b0f0672 0xcb419783290e92 0x2b94006875f111a) (w 0x361948749063a 0x14e3a088dd0ea1 0x2d4a049c38515d1 0x6b401a40cf81ce)) (q (w 0x1c1c2ba800082ab 0x15dc06d415f8e06 0x5b626a880882c7 0x20cec5770001) (w 0x15b400041ab8ade 0x32c20180ac835b 0x604100828103f2 0x16d42fc40818102)))) (q (q (q (w 0x14641fe85fa815b 0x19944de85cb1756 0xca44f441818af2 0xa443fd41b389d2) (w 0x199410981b31672 0x2a5426941b38b96 0x184c0d985790302 0x172c194865b0c36)) (q (w 0x2b0c59c41818cca 0x18dc28c8911076e 0x19942e583290cb6 0x6043bb80da8387) (w 0x70c2c081b3102a 0x194c553888c8303 0x118c27386df1672 0x4ee2c0813b0b96))) (q (q (w 0xc7419c82ff0585 0x172c09d81c38daa 0x4ee0c087c912ce 0x6043e485cb0385) (w 0x4dc3aa41c392ce 0x20540e184cd0596 0x160444583750276 0x101c3fd413b8b96)) (q (w 0xdd42668137102a 0x24420e1c5cb0ac2 0x20220e2c65b1712 0xcf419f821508f6) (w 0x7263f0882503c2 0x7a635c89a11011 0x27f40e4825504be 0x1f2401a87e1104a))))) (q (q (q (q (w 0x146c09d87770302 0x70e3aa81c3037a 0xbdc19e825503d1 0x1b54106831d0672) (w 0x209430d81c30d06 0x4ec01a85cb0fc2 0x4ee3aa81810f92 0x20220e1c19b0759)) (q (w 0x122c10c41c9894e 0x71e0e381e683d3 0x79e3fc81ad0ffd 0xabc04c833b02b5) (w 0xdc39a415b8406 0x45401241f58e6e 0x7e64db8876804b 0x7e2101c2fd1702))) (q (q (w 0x263c43b41f98d7e 0xce42088417063e 0x81e133825d09ee 0x1272109c6631575) (w 0x123407742158266 0x8762c580348433 0x6a2111c4390455 0x13a415e41a989c6)) (q (w 0x41624481048453 0x52115c48b07ad 0x198c112401588a6 0x8be2ca86e4844b) (w 0x272a007c00f0101 0xd3c22a40818b2a 0x4262468108847b 0x6ea110c2ff0441)))) (q (q (q (w 0x17fc0a841bb85ea 0x8e07d802282a3 0xc4a07dc62f0225 0x9fc01a41138a2e) (w 0x91614380348483 0xd2126c5870069 0x162401a42678afa 0x9e62c0803484df)) (q (w 0xd213fc5830069 0x23c01a4287858e 0xa3e1658034811f 0xd20e6c1cd0069) (w 0x22401a41af835e 0x7b60f680348113 0x75201ac1f10069 0x75c0db41d583ae))) (q (q (w 0x6e60eb81b8836f 0x2420f8c1d70519 0x75c169409183ae 0x275458d872283af) (w 0x1c12146c35b06b2 0x2602148c18d0b0a 0x88c1ce429b895e 0x55429d429f8912)) (q (w 0x26f438f42a385c6 0x11e41468706857b 0x3bc0968487099a 0x1c22077c35b06b2) (w 0x1fd44ea856f00d2 0x1c7c14c82a304da 0x1c1c59c84b7137a 0xd3436d8705053e))))))) (q (q (q (q (q (q (w 0x6341ab80b706ba 0xeec1e083b506b2 0x157a05bc7210522 0x3bc05b428d839a) (w 0x123404783a2816f 0x1c841ad83e681df 0x1c140c6821d01de 0x2754266835706b2)) (q (w 0x103c1d0806b0e0e 0xf0414f8b3909ee 0x63410e83b50776 0x2cf41ab83590e0a) (w 0x1c1410e829f1672 0xed41ac818d06ae 0x1c8a077c3bb0782 0xe84450840f1356))) (q (q (w 0x15a43818705011e 0x6341ac83570aca 0x49456742918e0e 0x3bc0008718824b) (w 0x6e638181b90ad2 0x1c64000856f0521 0x6e638381b9016e 0x2dc0aa81ab0e31)) (q (w 0x12344eb847e82ab 0x15a40d5c0010e32 0x1c1c0dc81550e06 0xd64522871f06b6) (w 0x6aa0aac18d06ba 0x1c0a0d5c35906b6 0x15942b4856f0546 0x291438f83570356)))) (q (q (q (w 0x6ae0c6835d06b2 0x16d42f785ed0a01 0x14e41d087090c26 0x1c0c04784fb0a76) (w 0xd5c2b285690ade 0xd741ac8a450e3e 0x5560d58155031a 0x55400082190e31)) (q (w 0xa8a0aac7050e0e 0x55439141ab849a 0x554077838e82ab 0x6e61dd83c1076a) (w 0x1c6409a848b07e1 0x5540dc851d02be 0x42b782bc82ab 0x55438180b70e32))) (q (q (w 0x1c1c0c683590372 0x66c0ae894082ab 0x1c0a0dcc1550e42 0x1c120dcc1b9016e) (w 0x1c7c1ae818d13da 0xd642ad41b98372 0x8661ae818d0b96 0x574294812716ed)) (q (w 0x6e4077412781fa 0x63413c82188373 0xa460dc87068433 0xaac4e4860f02ad) (w 0x27cc0f982ec82af 0x1f5c075867b0ce6 0xf8c5ae88f70e26 0x12ec16741f385fe))))) (q (q (q (q (w 0x19f436182ed04e2 0x3e407580b90ce6 0x8d417f82150342 0x81439140b995ca) (w 0x1c640aa8721006e 0x20a0d0c7070522 0x4ce27b83ef0266 0x11a407780b70009)) (q (w 0x1c845c887230342 0x4cc27940b782aa 0x15bc195871e8267 0xd741ab818d0356) (w 0x2dc38c80010342 0x15a410c871e82ab 0x40aa870302be 0x1c1c05bc0b70e32))) (q (q (w 0x29630780a482ab 0xd9433085591601 0x6ae15782b682bf 0x187c309810f0361) (w 0x116422d8674821f 0xb6a0d8c19b13de 0xdb403b4219896e 0x8741d24077835e)) (q (w 0x243c35e41af811e 0x32c02a80c68523 0x9e01381a480ab 0xbe414a873d055a) (w 0x22ba14ac6a50d6a 0x9544ec429f8aea 0x1f2416282ff051e 0x251c11f88ae8547)))) (q (q (q (w 0x25c007423f84b2 0x58e0b18828801f 0xaf615182598302 0xb06411856f01b5) (w 0xa8e1518041057a 0x11c215ec2f9140d 0x102161c47307ea 0x10602082c104b2)) (q (w 0x157212cc9d10555 0xa9c16c42ab839a 0x22e434142a7832a 0x1cf411781d1041a) (w 0x746411863d054e 0x4943f581950521 0x12fc23684cd03a2 0xc044de88e106ea))) (q (q (w 0x208441183db0b96 0x111c2b285750ade 0x1f8417f88090002 0xa3c2ef82a3104a) (w 0x74602087c90c5a 0x15bc41080111045 0x36c14782918aea 0x8ba0e8c1d101b7)) (q (w 0x23f415e819b07a6 0xbfc15888710442 0x177c14781d101b6 0x58c02087c90546) (w 0x36e30286468083 0x1f02020c041051d 0x208a003c00701d6 0x58e41487c90366)))))) (q (q (q (q (q (w 0x20220d9c11513bd 0xfdc35941d184f6 0x6542a7854b0462 0x1dbc14381bd0622) (w 0xa4c30684c3057e 0x211415685970562 0xbc441287e101fa 0x60441188090652)) (q (w 0x604411862b03a2 0x74613682c90eaa 0x231c3b78b3f0e71 0x72409f427b950a) (w 0x2cfc39c81c980ea 0x8da151c7550527 0x46c151876f0616 0x1f840ea823104f6))) (q (q (w 0x8c63aa8181104a 0x6ce54281b30485 0x1d540d982930edd 0xb2413682870462) (w 0x72414341b38652 0x726164875504da 0x127c0cd80a51011 0x29647b80f50486)) (q (w 0x1dbc59f81c90e71 0xa1c0d98043014a 0xca4164875504da 0xe5c25440a583a2) (w 0xe4c25440f595ba 0x139c2288ba9025a 0x16d412085fc8367 0x150c0aa41c9849a)))) (q (q (q (w 0x6cc26541d190d2 0xe1c43c816906d6 0x122410e81af011e 0x23e0bc83df0872) (w 0x3b20b4c5790fc5 0x172c36580ed9166 0x73c1158100835f 0x110400781ba8367)) (q (w 0x87c115812b0202 0x3e27181e90916 0x4c00c80170341 0x6ee0bf8b1c8343) (w 0x143432e86370341 0x2b456b41a189c6 0x2b621485d10bf6 0x6400b801302a9))) (q (q (w 0xedc48884290027 0x172c1a48279048a 0x10cc2db85f8802f 0x1d041fd805c8033) (w 0x87e0328b1a80bb 0x36603f80d90201 0x8ae3e288490e91 0xbfc25b8207067d)) (q (w 0x2f43fb4207900a 0x10440a40bd93a6 0x1fdc3c282068083 0x11a40fe87fb0f86) (w 0x25941d840bd817a 0x2f605e81c0840f 0x8c617f84b70265 0x13ea034c0690ffd))))) (q (q (q (q (w 0x1e1411842378aca 0x7f42ef80688487 0x12dc27987f50002 0x26fa034c0bd1506) (w 0x1a603481c1046e 0x1f6452080e10265 0x1f0c03487f6817b 0x2e3403e846680d3)) (q (w 0x1f625b80fd064e 0xcfa034c0690ff5 0x7fc1914133840e 0x219c1bc854883ff) (w 0x85c379860d06f6 0x88415682b1097e 0x3f406f88d316ee 0x1f54015828f0e9e))) (q (q (w 0xbfc5b3880501c6 0x1f0c3ff862b13a6 0x89a103c7f70382 0x2ddc0158221024e) (w 0xa3c106874f01fa 0x1a410385df044a 0x18dc1c7420785fe 0x8de331850d0cba)) (q (w 0x1a401b82070ff1 0x1a63e187f70382 0x1a2103c4b714b9 0x177c0014069850e) (w 0x93620889b4848b 0xc8418f82030265 0x264c12686cf0a3e 0x1af2099c98f0f0a)))) (q (q (q (w 0x8c33d8b370a62 0x263409f8a0b0236 0x1d7c1dc80df1092 0x11a40fe87850266) (w 0x1bc401188728407 0x263c1268993027e 0x1d2407e87850456 0x7f410187d30457)) (q (w 0x2cda101c28f08d2 0x8c02386ed12aa 0x4fc09c8a0b131a 0x20a425387550f0a) (w 0x11a40fe82030f92 0x14c435c4047851e 0x263408d8873166e 0x1f2a011c0230407))) (q (q (w 0x12dc46c807d024e 0x874121874901fa 0x49c10b822684f7 0x8840158b770562) (w 0x1f243aa84a705fe 0x1a402385df04f6 0x1e14011427b851e 0x4e407e8a0b01be)) (q (w 0x33a011c0fd027e 0x9bc044807706da 0x28945a0875701de 0x8a03bc75f01c6) (w 0x2ea044c46903fa 0x25e425f82170a52 0x234c110802b0562 0x1da05dc0fd05fe)))))))) (q (q (q (q (q (q (q (w 0x1de24484e30112 0x23741f882490e81 0x12245128b41160e 0x198c545821d0176) (w 0x2d4a03bc07709c6 0x28945a080ef06da 0x20c42b2848909c6 0x2260348abd01fa)) (q (w 0x234c4d781c90449 0x198c54584ab0872 0xa3c03b808909c6 0x2bc203bc06904f6) (w 0x12ac2908461088a 0x1abc09088bc8113 0x2d04077801d0ce2 0x111431587bf144a))) (q (q (w 0x454499893b06ea 0x4fc09c898d00da 0x1d9404488030e5e 0x12242718ac111ba) (w 0x1b63e6874901fa 0x12ac04489070b2d 0x3f403686631516 0x1a403b828f0e92)) (q (w 0x23a036c27b09c6 0x122421c851108d6 0x1de27186631516 0x4e4010811b00f1) (w 0x96203cc13f0562 0x4f40d28abf0096 0x3e433d88730146 0x1a9c358807901d6)))) (q (q (q (w 0xc7c57386bd0d0a 0x226c03cc2350c56 0xbfc57288bb041e 0xa3c3a887d9101e) (w 0x1f1440688130ada 0x84439408f80da 0xaf415881390d72 0x1a843394021827e)) (q (w 0x1e657380790dda 0x8d401080eb01f2 0xbfc57288bb041e 0xa3c3a8880f0fb2) (w 0x8bc11040218f8a 0x69409240cf857a 0x27f4573822f0d4e 0x106406780f9041e))) (q (q (w 0x8d414a86c304e2 0xbfc107833f0672 0x2024407828f0ea2 0x23c01085690bbe) (w 0x86036880d0f8a 0x1dac18e84c90341 0x12ac33184090672 0x1dc109875105fe)) (q (w 0x84244808f0872 0x86034806d0f8a 0x205440f881b0265 0x2ec3aa406d8002) (w 0x8412180778082 0xa3c0118752811f 0x23c01b80239036 0x1534532408f8042))))) (q (q (q (q (w 0x7dc41e8029114a 0x111c3e780510836 0x1f242b68569096e 0x1f340f58b510f8e) (w 0x1f12014c021011e 0xbac5ab4051817a 0x22ec24e89fd0672 0x5b45348b29041e)) (q (w 0xbfc40487d9101e 0x3ea047c807101a 0x1d445348a5b0792 0xce407580788177) (w 0x2d1c10788bb003e 0x1f6440782ff023a 0xa3c3a8880d100e 0x1e601080290f8a))) (q (q (w 0x8d420986c104e1 0x27f419c81fb113e 0x2ca424e820f1176 0x1f64407816d14d2) (w 0x1f1440382ff1012 0x9440f6866c817b 0x59428684df071e 0x10e433181c9111a)) (q (w 0x15a4409880b017a 0xa440680790ada 0x29a010c0690042 0x840e04029860a) (w 0xfbc2a6805a8043 0x1fcc25b84f709e6 0x16e00081fd1052 0x1a625886430839)))) (q (q (q (w 0x82416f82890bd1 0x29e19a82b680f3 0xbec186819710cd 0x119c303844904b6) (w 0x2f607b8a2b0986 0x4a077c2c50ebd 0x122426484c7025e 0x3e627186631516)) (q (w 0x21dc041c4bb0105 0x48619f8215028e 0x2c4227800b15bd 0x44c08e8b47003e) (w 0x81c392400b8c56 0x22e405581008227 0xaa45c640ab8c6e 0x1d5c17085a71366))) (q (q (w 0x208c0d68814825f 0x861438020828f 0x25da027c037009d 0x2ca407d41a18976) (w 0x1d44404880f02da 0x106020875481f7 0xa3c0d2c1330ebd 0x20820d6c46903fa)) (q (w 0xa3c3aa40e381c6 0x4ca0d6c7c3035a 0x99c05941c983fa 0x7220f6c0210167) (w 0x20a20e4c80508d2 0x7b44ae81c901c6 0x692071c1ad0f86 0x696020828f0eb6)))))) (q (q (q (q (q (w 0x1f0c0d28b6f0ff5 0xa3c3a740e381c6 0x1d5a059c0210166 0x1d7c17f82e1051e) (w 0x4e20d2c95d051e 0x1340cf813f0406 0x69407e80df0ffa 0xdc0fe80b30f0a)) (q (w 0x12d43a4404d81c6 0x38c147804d0167 0x38c01b87f90042 0x8413f84fa809b) (w 0x37e023804d00ee 0x11c3a980011112 0x2dbc3f340e3851e 0x11c07180df00da))) (q (q (w 0x1f4147874880db 0x1b43e48b510ae2 0x84026827f008e 0x114c031835a808f) (w 0xe14049893307c2 0x8c031c48905de 0xdc010804d04fe 0x11c03181eb008e)) (q (w 0x8e010804d04fe 0x14fc36a847d057d 0xa3c00689bb0aba 0x8c13c85cb039a) (w 0x4ec15540478042 0x172c023813516de 0x1f0c010802304f2 0x172c0e68406808f)))) (q (q (q (w 0x11e0108023008e 0x1a02026c27909f5 0x134468828f013a 0x8c0108077096e) (w 0x8143a4404d808e 0x1343e487c7051e 0x10cc0094047808e 0x2a6430d81af1642)) (q (w 0x1361a4866309c6 0x13fc0d482410031 0x7342ae861b0cb2 0xdc33182790b96) (w 0xa1c0108023008e 0x8e13f80628033 0x702023c0290ee9 0x93409040198032))) (q (q (w 0x145419c831f0642 0x9d4146880b12be 0x7343fb827f070a 0x204c3ec880f0042) (w 0x1f1440482ff0032 0x169c01340638032 0x1afc3f5873d057a 0x102c107825d0d5a)) (q (w 0x18c40382ff067e 0x20243ec880f0f8a 0x9e14380191026 0x172c0e684070fed) (w 0x18e00c8021004e 0x2e436a811f1521 0xbfc19c820f063a 0x1d4440583751176))))) (q (q (q (q (w 0x1f1418089bb0aba 0x203c42981cd051e 0x172c2ef88090fb2 0x201c010802704f2) (w 0x1fda013c01900c6 0x6401080270046 0x64c3078ace8047 0x9fc025803508e6)) (q (w 0x1fdc0358b3704a6 0x2c9c00f80eb067e 0x226c3ec811d168e 0x734409862d05fe) (w 0x1d4401188070042 0x1f12011c019051e 0x8e00c8023050e 0xefc30d81c5071d))) (q (q (w 0x172c0e683010aba 0x1f1413c804d0692 0x9c0118663002e 0x5e0e080190042) (w 0x8c200cc8710281 0x166c09980218fe6 0x8e25b82ff0c92 0x5c0118ad31051)) (q (w 0x39c2228b548047 0x12340848b4b0906 0x297439781750f86 0x23743b2822b025a) (w 0x7f401187c7096e 0x1d3a013c017033a 0x7f414c80358592 0x12e0138017033a)))) (q (q (q (w 0x322031c2c9004d 0x2b7407a84a90732 0xb54042889880d7 0x198413b8b0500d6) (w 0x5ec1948637029a 0x1b61a380ca80d7 0x6e404383991681 0x23d203bc08500f6)) (q (w 0x10c418c806d0262 0xca403580130136 0xd1c064406b82f6 0x5ec19488f5031e) (w 0x2ac341406d884e 0x267c0618281160a 0x109c03682d5012a 0x5ec03b806b0766))) (q (q (w 0x17c4ff827680d7 0x31a036c0c30196 0xa8415f805f00b2 0x1b4042807b0372) (w 0x11e451140598652 0x16602c82d508fa 0x13c4009840f0136 0x1ac26684e909ce)) (q (w 0x2974029872502f6 0x12c03184b70532 0x9c00b819d03fa 0x67414c83708097) (w 0x6740fe804b002e 0x2daa013c027002e 0xa643af404b81e2 0x9c011841480c7))))))) (q (q (q (q (q (q (w 0x1b616487c8804f 0x16203dc023004e 0x139c009809b0862 0x1ce40bd806b09d2) (w 0x1d543e487fb156e 0x1ec46e876f094e 0x5c0118829028e 0x92c0ea4023804e)) (q (w 0x9e0328661057e 0x48c3b2814b0f85 0x1144013831d05ba 0x524096861d0c4a) (w 0x237401184e3162a 0x199c0d94059802e 0x166011805903d2 0x1f0c24480891005))) (q (q (w 0x23743b28ab70e5e 0x138c569874901fa 0x19602c8023002e 0x1ae48d8b5b0e9d) (w 0xbe0c38277005d 0x5fc2558a6f00b9 0x414111825b0a12 0x2c14017806b0912)) (q (w 0x197c08a82d50b7e 0x2464194863911ea 0x199c0e7856f09c6 0x5c02c80650046) (w 0xcdc060873e80b3 0x5e417f8aa90296 0x1dd43e9831d111a 0x114446e8919004e)))) (q (q (q (w 0x524096861d0c4a 0x152a02ec4e3162a 0x18345c280cf0b8a 0xab425f81270102) (w 0x234c110802b16ce 0x1e142b7887105fe 0xee43af88390c56 0x5c02c805d082a)) (q (w 0xc7416e40598046 0x189448c80270f9a 0x2c540a4812d0c3a 0x20da02ec83709c6) (w 0x19602c801715a6 0x2c14463802f0e75 0x197c31c811505aa 0x246403f832911ea))) (q (q (w 0x138c03287cd0cce 0x5c011805d0eb2 0x1aac3fc405980b2 0x1e40df83eb04c2) (w 0x2414190831f03ea 0x9ac2b7881b0fba 0xdc40f804f0f8e 0x17600b83d916ce)) (q (w 0x16941f4836903cd 0x7d403c84350136 0x9844828321063e 0xddc02e84e50352) (w 0xbfc34482dd102e 0x206c3ee822d11ba 0x1f1c13583d90ade 0x8c01b881f009e))))) (q (q (q (q (w 0x50202ec01700b2 0x3f4438881b0fba 0x1f1c135805d0ea6 0x8c01b881f009e) (w 0x6fa011c01700b2 0x12ac13082db07d6 0xc7c48281f50d56 0x16616e82ff0642)) (q (w 0xb74335831d11e9 0xb243e1405d8662 0x176096839100ba 0x1b2032c5a10f81) (w 0x1742668ad313aa 0x2bca02ec0170046 0x1412036c2f90c6a 0x6e40808095028a))) (q (q (w 0x5ec03b80870736 0xd2c10d839a80ef 0x1dc273864f0026 0x6f40e9805f0622) (w 0x9d42bd85d50bae 0x4bc0bd83850316 0x8ac3a0874f001a 0x8c09982990226)) (q (w 0x237423481fd0aee 0x6203dc05d002e 0x2da439c401984d6 0x6f40e9805f00ee) (w 0x9d42bd85d50bae 0x1d543fd83850316 0x7940c885e680ef 0x1f44d0826280fb)))) (q (q (q (w 0x15ec1b485bf037a 0x1fec1c2818b04ea 0x1dc27484e70026 0x1e1401180190f92) (w 0x15dc15e846903fa 0x2e4c41088dd0ede 0x5c02e84a70eaa 0x84414405d80f6)) (q (w 0x18c02e817700ba 0x8602e88391052 0x199c0c28105001d 0x1760af87ec801f) (w 0xc740a4861d0c4a 0x18e00b84e305ba 0x4c46e810d0ec9 0x18c15a812d15ba))) (q (q (w 0x122c095800f0916 0x3e01084e30046 0x1aa031cad3002d 0xb54098824f005e) (w 0x23d432f8093022a 0x1fc194861d0c72 0x8c05986671232 0x3c00b802109c6)) (q (w 0x43413e400f80c6 0xad40968add0026 0x3c271848b0256 0x89a010c0230042) (w 0xac15889790336 0x105417f822110e2 0x5c00780210772 0x13ec2bd87f8801f)))))) (q (q (q (q (q (w 0x205426e896d102e 0x3c0118017033a 0x8414c87528043 0x5c0ce881b102a) (w 0x26c18c4021801e 0x10ec02c808b0352 0x1941f580430ff2 0x2b9c0fa8079037e)) (q (w 0x24145b38321063e 0x1a241bb81790926 0x1f742bb88dd0056 0x1f1c17f826b1036) (w 0x5c0ce8021009e 0x3f400c4023801e 0x13c3e380230ea6 0x6743ee881b0042))) (q (q (w 0x105200cc00f002e 0x20a42b2893509f6 0x6440f80370002 0x2e82007c017001e) (w 0x664c9824d131e 0x19144c78321037d 0x13341f7865d0c62 0xcf427984f7063a)) (q (w 0x12dc4f08a8304d6 0x8600b83310cd6 0x62011c00f0589 0x9b43df87490f9e) (w 0x5c00780210046 0x8618181408033 0x1f84021c26b1306 0x1f2202cc755104a)))) (q (q (q (w 0x3c162805904da 0xc6200cc019002e 0x91c0f840598122 0xcf41818ae680c7) (w 0x7f4021874e80cb 0xabc287406b88d2 0x1ac3e1407785c6 0x8c2448a9d00f7)) (q (w 0x3c1368019002e 0xd14192801280fb 0xef403587c30cce 0x8c27180170faa) (w 0x2ba2035c07d0032 0x138c30e86370296 0x138c56e814e8103 0x16a41b3845e810f))) (q (q (w 0x1e45b2825b0dc2 0x1a419085bf15ce 0x27f4330801d0606 0x3416a8983067a) (w 0x11a40fe81430eb2 0x200a00ec57704d6 0x10c4638731154a 0x11a40fe84e3003a)) (q (w 0x18c061401d822a 0x56c04280950f06 0x2fc463872f0876 0x743a48a2505aa) (w 0x199c0408087022a 0x3c03e806b020a 0x8c00c84e3002e 0xc0c190807880c7))))) (q (q (q (q (w 0x260c19e89fd0b4e 0x9ac02180110eae 0x1a413680b280d3 0x8c00b85770faa) (w 0x18c034c46903fa 0x40203cc00f0032 0x122455982ef0452 0x64271806300f2)) (q (w 0x1d04135890c80c7 0x1d9c02140798e92 0x2f43e6407d8052 0x1f4040c7650f7e) (w 0x1224082866700f2 0x138c00b857700d6 0x11a40fe80230032 0x64034806380c6))) (q (q (w 0x242c15b4069801e 0x15c1ad80330062 0x142c13583dd073e 0x114c11180130166) (w 0x199c59d89330576 0xe1404982ef0452 0x18c0348489020a 0x642718017001e)) (q (w 0x1f5403d40318046 0x59a02bc0170046 0x246c3a7813f01ee 0x15c198817f030e) (w 0x8c00b8019001e 0x187401340578062 0x9e271893b1266 0xadc57882610075)))) (q (q (q (w 0x184c30e86370c72 0xcfc1788027003a 0x2fc006829d04d6 0x12245a08a25031a) (w 0xcc053401d89c6 0x4c33081190bae 0xbbc11482bb0c3a 0x63400e83850126)) (q (w 0x28940068b41017e 0x138c00b800f053a 0x6402b84890046 0x7403c8016803b) (w 0x184200ec0230e92 0xd543f481510c56 0xc8435b835106a6 0x260c181898d0086))) (q (q (w 0x8e19e831d0aee 0x24ec57186170355 0x4540c980bf037a 0x25a414e8a2503ca) (w 0x8c3978075118e 0x1224271817d007a 0x8e23481fd0aee 0x20423481fd00f9)) (q (w 0xc4271800f0046 0x15dc00e80570912 0x4a011c0170032 0xbbc1148485061e) (w 0x12242718023070a 0x7600c801d00ae 0x7600e800f04d9 0x20dc2b7805b0fa5))))))))) (q (q (q (q (q (q (q (q (w 0x3ba011c01d002e 0x11a40078023085a 0x42c00b801d1052 0x19419f4023803a) (w 0x94c3c1893e8063 0x28945a0818d0062 0x1fcc4d088050912 0xb143af84e31072)) (q (w 0x5c162875f008e 0x8e00e800f0046 0x3c011826d0fa5 0x10c3a9401d803a) (w 0x1f1c40d87dd058a 0x3c00b819d009e 0x78200cc01d0032 0x20da011c1e50db2))) (q (q (w 0x42b789350022 0x3c00e8019103e 0x1c4339400f802e 0xb5400d80388033) (w 0x6e171829d0262 0x6c15f81bd0045 0x227c00286a30a3a 0xb1419e8751063a)) (q (w 0xbc417f8303053a 0x203c028898302a6 0x9ac19884690aee 0x202400b800f1026) (w 0x1014378401d801e 0x1c407586730cfa 0x93447b813d0272 0x93414d8a0d0536)))) (q (q (q (w 0x203c011c1a111ee 0x202416487510fb2 0x9b400b800f1026 0x76007801d0f8a) (w 0xb7418e805d004d 0x5243e2861d0c4a 0x122c162812d0592 0x204a013c4e31026)) (q (w 0xce007801715a6 0x1cd449983cd1005 0x1d4244868f0bba 0xafc0de81e50fee) (w 0x12ac250403989c6 0x1cd406880d502c2 0x227c34988c7020e 0x18cc5b8876b101e))) (q (q (w 0x202c2d382650fee 0x45400d801f0272 0xc0c17b831d0072 0xa744c1833d05e2) (w 0x9ac486876b0066 0x1d4427187d9101e 0x204c00e8577004e 0x1cd200dc00f002e)) (q (w 0xb5412788c7005e 0x197c31c81150262 0x246403f832911ea 0x1d4400d87c50cce) (w 0x138c00b800f004e 0x12cc004401b803a 0x1f12004c23f0b4e 0x204c569801d8592))))) (q (q (q (q (w 0x1d42013c00f002e 0x1f6440780270046 0x3c00b88091026 0xc8414d81f88047) (w 0xcf40d0830305ee 0x20243ec880f1306 0x8c13687c504d6 0x8e00b800f1026)) (q (w 0x3c3a888bb0039 0x199c09480d8805f 0x18c44d2403382fe 0x199c00d83070fde) (w 0xbc436e40398046 0x199c18380390c72 0x191201cc3290046 0x202a01dc4b3098a))) (q (q (w 0xec00485a5022e 0xe3c30383c50136 0x139427c847108de 0xcc24a8039099a) (w 0x1dac39a817f0566 0x47422686d7118e 0x13b42bb87d9101e 0x204c00d88070c5a)) (q (w 0x1fc09a8017001e 0x22ec004c7c50046 0x22011c02f001e 0x5c409802304d6) (w 0x2600780270ea2 0x6fc2f24023858a 0x3c0118750804f 0x136c2a380268047)))) (q (q (q (w 0x2b7c53f81e1038e 0x1a9c3588673034e 0xc4190801f04ca 0x2d742bb811d089a) (w 0xbdc181826b067a 0x1f64407862d1306 0x5c409801b100e 0x6e004800f0046)) (q (w 0x3c00d826d0f89 0xfc47140098012 0x2082007c1990206 0xf2a00dc7fb1616) (w 0x2a0c3fa89d50536 0x7f419f83030d7a 0x12dc18f832114b6 0x9e26780128047))) (q (q (w 0xb1419f80210ea9 0x22ec01188250fc2 0xb243ac4021802e 0x65411340238f9a) (w 0xac57d864d09b2 0x89c233402b896e 0x664154802f971a 0xbe40ff823b03c2)) (q (w 0xc625b802b0612 0x1cf411d830903fd 0xc40cd88af02b2 0x2c2c3e14031896e) (w 0x8a019c8530f96 0x15d401980398532 0x5c01885650ade 0x11a40fe80090bbe)))))) (q (q (q (q (q (w 0x1fd414d83d08063 0xee54189a113aa 0x11a40fe8017016a 0xc60108031007b) (w 0x177c018808d09f9 0x292018c0210012 0x60433288230ade 0x5c01080310f92)) (q (w 0xf3c11740218012 0x2bec400864c8063 0x82c5c64043896e 0x13042334047896e) (w 0x12dc017403f807e 0x13e33280a4805f 0x122c54e89a10e9d 0x15e25585091516))) (q (q (w 0xc84573822f0c8a 0x10cc1e285df063e 0x18c401b81fd002e 0x138c32e86370026) (w 0x8418e850d0cc6 0x1145b5405b8012 0x145c1f988a30896 0x5243ac40458c56)) (q (w 0x17401f804480bb 0x2b9c02b8a2f1342 0xcfc17b803703fa 0x172c009805b0866) (w 0x187431886370b7e 0x198c271865d0cbe 0x24010850d002e 0x26843a94045863a)))) (q (q (q (w 0x2b9c19f82ff058a 0x5c01080370fba 0x8401b81fd008a 0xc6c2bf80ec808b) (w 0x10e433185cb10be 0x9b40dd805280af 0x14e00486630e92 0xc3e584cf0f85)) (q (w 0x18dc009861b0c26 0x198c271850d0cba 0x242ef84fd063a 0x16e0108045006e) (w 0x2b5c2fe82830f85 0x16dc21984ab1516 0xfcc13687cc80bb 0xb5c0ff823b053e))) (q (q (w 0x16c28e805d0c92 0x18c42df81fd002e 0x143432e86370026 0x138c4a6865f0b96) (w 0x177c27e831d0cc6 0x8402280370012 0x186c31b8026808b 0x19744d489290c26)) (q (w 0x198c00b84e3009a 0x9e2b280090a1a 0x9c1ec80570ff1 0x9e00480170ade) (w 0x15e33184e31299 0x15c2ef8a1909f9 0xdc0138045041a 0x86004831d0042))))) (q (q (q (q (w 0x1f442a74045867a 0x119c303860b032e 0x79452482a908c2 0x1b4451829f03c2) (w 0x18ac25b804b001e 0x7f400b803d00b7 0x1f0a02ec7bf0002 0x1f342e586d513da)) (q (w 0x11400487c900ba 0x1e1402d803880bb 0x27a400081fd002e 0x1994052803d0012) (w 0x16e022800900ba 0x78401582a9005d 0x3c03688a3053e 0x1f22007c4b70096))) (q (q (w 0x16c266804513aa 0xa640078022805f 0x5c3c280090bbe 0x19944eb80a4801f) (w 0xbe004805b005e 0x1f0a027c04f0f91 0x34096800f018a 0x40fe80090532)) (q (w 0xb14006400f8652 0x40fe80170076 0x13c25b88f1001e 0xbc0108009067a) (w 0x3c19e84fc801f 0x401080090bbe 0x12dc18484d8801f 0x22010c017032a)))) (q (q (q (w 0x8401e402f809e 0x242ef84fd005e 0x3e00780450002 0x143432e86370025) (w 0x1f0a010c4e30cc6 0xee3b2802f81f2 0x242ef88dd0006 0x2dc591821e80b7)) (q (w 0x14840878015013e 0x172c02b850d01f2 0x187401084330cbe 0x198c271865d0c3e) (w 0x2dac3058210802b 0x28ac17d80f7007e 0x18ac00a87650986 0x8340fe87bf0f9a))) (q (q (w 0xb1402985bf00ae 0x197c2e5802100b6 0x177c27e84e30cc6 0x11400b80090002) (w 0x13f402d826d001e 0x3c00085df008a 0xca401d40158012 0x3a010c8dd0012)) (q (w 0x242ef84fd005e 0x1f0a017c0450002 0x2a043058115083e 0x18ac01787651456) (w 0x8416287cd0e92 0x242ef84fd002a 0xca400780450002 0x34c3e14021802a))))))) (q (q (q (q (q (q (w 0x8419484e30b96 0x242ef804509fa 0x3e00a800f0002 0xcc3e6803904d9) (w 0x177c234816303fa 0x15d42b785650012 0x8140114015802e 0x15bc41187cd04da)) (q (w 0x177c00a84fd002e 0xe543e540218012 0x15d42b288530f92 0x13f4223862d002e) (w 0x8400485df002a 0xbe0078045002b 0x2dc0c480850fb5 0xc5128b4103a2))) (q (q (w 0x138c07c8489020a 0x177c1ec89a91252 0x2433180170ade 0x2a4a01cc02f001e) (w 0x1341a487f90446 0x198c2b280390b96 0x3c01b80270012 0x4245c1400f805e)) (q (w 0x27840184027825a 0xbfc25b821915f6 0x234c25f80ce805f 0x10f40138755094e) (w 0x1ce43b787fb0b0a 0x14742ef88dd005e 0x2412f825504d2 0x5c2013c017001e)))) (q (q (q (w 0x1082017c4d713f2 0x278435e86fd0fea 0x268435c4031896e 0xb143aa803993fa) (w 0x97c01887e10077 0x9a400485df04aa 0x7f4013800f002e 0xbe445340278002)) (q (w 0x228c03781e2807f 0x40c15485a10046 0x1c2c023804301fa 0x177c35c86771382) (w 0x19e402587850012 0x12dc00b803f001e 0x19241b18022807f 0x78a021c4b703b2))) (q (q (w 0x2c2422f82a90fa2 0xd8c057860b16aa 0x12dc025862b0a96 0x270a022c2390466) (w 0x1cec3b987cd02f6 0x95c02182f1008a 0x2401f82330472 0x40fe800f04a6)) (q (w 0xaa021c01711ba 0xca401f87cd008a 0x242ef80170086 0xae00081fd001e) (w 0x13c013851d007a 0xc2013c009004e 0x954134800103fa 0x1174158403f84be))))) (q (q (q (q (w 0x3fc0cd81590087 0xea022c82105fe 0x5c3f0825f04aa 0x5c01f8045001e) (w 0x7f400780090bbe 0x1842013c0270002 0x8c31585170362 0x19d4193863f054a)) (q (w 0xac0cd897109b2 0x13c01e84b7002e 0xc2011c009004e 0x9e134825504be) (w 0x7f401184fd102a 0x242ef80170002 0x20cc0134023801e 0x8c2b780211046))) (q (q (w 0x3c00485df002e 0xfc01984fc8043 0x42ef8017001e 0x2401085790a3a) (w 0xca447889e88047 0x1d22015c4b70f96 0xd2018c7c300c2 0xc433285f50afe)) (q (w 0x66c4b883270b4a 0x842e582530056 0x3c01f84fd096e 0x400485df002e) (w 0xfc27e803d0046 0x3c00485df002e 0x147400d40238002 0x56402181ca8057)))) (q (q (q (w 0x4ea018c2ff0336 0x1fec2bf89ed058a 0x58c01588210062 0x842a080090bbe) (w 0x5c0008023102a 0x159403380208003 0x20b401340238002 0x15d400485df0046)) (q (w 0x5400b800f0002 0x57409240158002 0x6c3e480410522 0x15d40ef80150302) (w 0x2400b80210002 0x39c03b4001801e 0x1541248058802b 0x10fc0be80e50132))) (q (q (w 0x1ccc056876910fa 0x198c0078253002e 0x6e00084e30012 0x237400b800f04d2) (w 0x8e2da837c8043 0x89401080f90ee2 0x198c007825311ba 0x1c92010c0010012)) (q (w 0x1d3a013c7270052 0x5c134801b0052 0x16d41be801b801e 0x416282250cc6) (w 0x84004800f04a6 0xae01c87568053 0x8416280290fca 0x5c007825f04aa)))))) (q (q (q (q (q (w 0x86000803703fa 0x2dc04b80850059 0x289416680271682 0x6c07c84390912) (w 0xc411282c50402 0x9a4004866304a6 0x4271800f002e 0x524015401b8042)) (q (w 0x138c33185cb0c2a 0xb1401c800c8043 0x9543ea80210062 0xdc0fe801704be) (w 0x197c00782530636 0x15e433184e30b96 0x6c0048001009a 0x20ac0118224801b))) (q (q (w 0x15bc2ba804d0ffe 0x94c00b800d0aca 0x240008663001e 0x22c1b781a8801b) (w 0x60c3fc874301ae 0x10fc331803704a6 0x3c00b826903ea 0x6e000800d0012)) (q (w 0x95400d80390ea5 0x1f7440d800f04be 0x5c000800d006e 0x265422580a2801b) (w 0x12ac0f787cb05f6 0x2a2c0118765059a 0x1efc3e687c301f2 0x2d41128003041a)))) (q (q (q (w 0x3c12981fd00b6 0x3427e84e30cc6 0x401b80090bbe 0x172c4894003802e) (w 0xc6c3e1866309c6 0x177c27e800f04a6 0x340048001006e 0x241439a40018006)) (q (w 0x1fdc16280a105fe 0x5c4048051025a 0x4f2001c3310002 0x363768ae70032) (w 0xcc40eb400f81d6 0x13043764019802e 0x4e403986ec8037 0x6f415c4021827e))) (q (q (w 0x6d406681e102aa 0x130415b8107034e 0xa74171833f05e2 0x2772013c0e70a3a) (w 0xa643b822f01b6 0xccc01483a90105 0x1a4c3518021004e 0x1428e862b113e)) (q (w 0xc8414d831f08d2 0x1f6440785df004f 0xffc198805102a6 0xae00b80090002) (w 0x4fc09c807310e5 0x5ac26b80a8805b 0x41c439816f01a2 0x5cc012801e8063))))) (q (q (q (q (w 0xadc0c98a290062 0x14171802d01ce 0x1a4434c829d08d2 0x9544f982f10d72) (w 0xcf455483390d2e 0x1f6440780190056 0xffc198805102a6 0x6600b80010ea2)) (q (w 0xa7435c80150059 0x2b9434b8255000a 0x6418e888d067a 0x144001875107fe) (w 0x202419887d9101e 0x5c0008469101a 0xbfc0ed80288007 0xa6c19082c510ee))) (q (q (w 0xce417f82c4800b 0x203c00485df000a 0xffc4fe80010fb2 0x3a002c0170c56) (w 0xc74013802111ee 0x28c4016400f87fe 0x21dc35c869f005e 0x3c19e825513e6)) (q (w 0x27f41ff80050ea2 0x133459488b10536 0x203c00485df0006 0x203440480170fb2) (w 0x9540f940038002 0x163a8833f07fe 0x3e0008003011d 0x203c00782c50175)))) (q (q (q (w 0xc4048807101a 0x27b43fb40038002 0x172c19c831d0daa 0x4004800305fe) (w 0x561628750801f 0x201c0078019885a 0x400b88090006 0x960cd8156801f)) (q (w 0x292c18f8b29045e 0xc741b2863102da 0x83c45d833904aa 0x3c31683310bbe) (w 0x2024004800305fe 0x52013c001002e 0x202400ac80f0516 0x3e00780270002))) (q (q (w 0x202c2fb85a50385 0x94c3fb8b0b0afe 0x139c009833f086e 0x2400185cb09d2) (w 0x5c17f89050e6a 0x242427040278002 0x21dc012870b07da 0x2ca427a89fd113e)) (q (w 0xcfc12a82ff042a 0x242ef820f0672 0xbfc26687d9101e 0x201c3168001002e) (w 0x40078809004e 0x5c0008018801f 0x3c0008809002a 0x1c00640038006)))))))) (q (q (q (q (q (w 0x22ec19c88f704aa 0x241439a887d0ea2 0x43ec880f0012 0x83417f80170006) (w 0x1e0048003044a 0x198c27688590f01 0x241439a80090006 0x22ea007c001002e)) (q (w 0x474593829703ba 0x944405401585fe 0x22ec12987f7004a 0xe3c1e282ff0c56) (w 0x1d4400784e509be 0xc33187d9002a 0x201c17f80170012 0x440680070002))) (q (q (w 0x2adc00d88c6800f 0x4a00ac2691552 0x5f41c58b1d015a 0x66142866301f2) (w 0x25fc00680e90041 0x1cd400c876b161e 0x203c1628751002a 0x400383ff0fb2)) (q (w 0xc3318165002e 0x2c7411b40198012 0x38418e875102f2 0x203c4828aa9002a) (w 0x198c19880010fb2 0x5600b80090006 0x131c0568b1d071d 0x3c53180d701c2)))) (q (q (q (w 0x198c19880170306 0x2414280010006 0x113c161800a801f 0x1ae435e867301e6) (w 0x7c011880b0346 0x4745a38b5d0fee 0x1cd4142800f0ea2 0x1f6440789fd002a)) (q (w 0xffc00480030cc6 0x201c00b880d0c56 0x198c0b280190002 0x2e0048003000e) (w 0x113456f80dd026d 0xf141628751023a 0x138c26f8807071e 0x1c00584cd09ca))) (q (q (w 0x4407880d0c56 0x16642fc40078006 0x59454c82850c62 0x94405400b8b96) (w 0x201c1e281690c5a 0x2c27284e30026 0xbfc4828735087e 0xd242e580170cc6)) (q (w 0x40048003000e 0x10fc02481108017 0xcf439a80e104a6 0x197c18e8aa90672) (w 0x172c00b86630662 0x40048003000e 0x3458780b0800f 0x2d1c5ae8adf003e))))) (q (q (w 0xffc1628751023a 0x133427188070c5a 0x1f64407800b000e 0xe00b80030002) (w 0x5d402f883b1175 0x26f41c183010116 0x1cd421e833100a2 0x202c00882ff120a)) (q (w 0x242b7880d0aea 0x400b80030fee 0x177c00882ff000a 0x2c2c40387d9101e) (w 0x1fdc00485751016 0x5c001856f101a 0x58002 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,85),(1,852033),(2,794689),(4,240),(9,14631420108),(11,40),(14,10268344384),(125,1008889886327627860),(178,140753663410348),(180,77380144857963515462033613),(219,774709854475821097),(237,4353895527688920752169),(286,32039855012066195602448388),(290,16175079617),(296,9445818459157327061168),(310,1581108),(313,53329870954521),(333,794715),(417,77380144830927622167339181),(420,132506655138011),(822,1085493418036633764),(1065,132506722296001),(1123,22541666271249),(1147,29139809804293),(1246,132506655170758),(1271,463926291520200745),(1384,2089338278454304056201834943021062),(1428,6510329933),(1439,77380144655278989489971345),(1497,71334740861516989435453573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080858 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x198c1a481690025 0x1440440078b96 0x202c4de8383000e 0x15bc2ba880d0fee) (w 0x400480170006 0x16000801d0007 0x1d4405811b15a1 0x1cd41e28251118e)) (q (w 0x174431b8b3f0026 0x197c32e8283062a 0x5c004866502ca 0x1fdc00187c50652) (w 0x2ecc0db40078002 0x161433685b30686 0x27bc0ed823c8017 0x12ac207800b1016))) (q (q (w 0x2ca427984f50026 0x1c26684e909ce 0x1dac14d88f70fee 0x24332880f04e6) (w 0xc3e2862b1012 0x1d4413680170002 0xc3e2880d000a 0x1407d40078002)) (q (w 0x44068007100e 0x214c2bf87f6800b 0x1400080030f8a 0x91400440058012) (w 0x400180050f8a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h15 h16 h28 h36 h44 h60 h62 h64 h81 h91 h92 h106 h126 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4108 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R u101 Z1987 101),(R u57 Z2921 57)⟩,⟨Z178,Z1222,(R Z2219 u123 123),Z3351⟩,⟨Z478,Z1514,Z2471,Z3756⟩,⟨Z820,Z1796,Z2680,Z3997⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),(R Z2034 u36 36),(R u121 Z2942 121)⟩,⟨Z300,(R u121 (R u91 Z1277 91) 121),(R Z2299 u173 173),Z3449⟩,⟨(R u15 Z525 15),(R u15 Z1561 15),Z2548,Z3866⟩,⟨Z903,Z1867,(R u101 (R u85 Z2745 85) 101),Z4028⟩⟩,⟨⟨Z87,(R u21 Z1144 21),Z2060,(R u62 Z3168 62)⟩,⟨Z400,(R u92 (R u91 Z1421 91) 92),Z2347,Z3545⟩,⟨(R u92 Z607 92),(R u92 Z1643 92),Z2594,Z3918⟩,⟨Z943,(R u101 Z1898 101),Z2812,Z4066⟩⟩,⟨⟨(R u65 Z127 65),Z1194,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u65 Z447 65),(R u21 Z1462 21),Z2413,Z3635⟩,⟨Z722,Z1729,(R Z2645 u123 123),Z3943⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1938 101),Z2875,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4115 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1068 85),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨Z183,Z1228,Z2254,Z3378⟩,⟨Z486,(R u62 Z1518 62),Z2482,Z3774⟩,⟨(R Z824 u79 79),Z1801,Z2689,Z4006⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4137,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2045,(R u121 Z2981 121)⟩,⟨(R Z323 u5 5),Z1305,(R u101 Z2320 101),Z3493⟩,⟨(R u91 Z546 91),(R u127 (R u91 Z1586 91) 127),Z2560,Z3898⟩,⟨Z921,(R u37 Z1873 37),(R u62 Z2767 62),Z4036⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),(R u57 Z2070 57),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z404,(R u92 (R u91 Z1426 91) 92),Z2370,Z3553⟩,⟨Z618,(R u92 Z1651 92),(R Z2615 u179 179),Z3925⟩,⟨Z969,(R u37 Z1907 37),(R Z2832 u63 63),Z4070⟩⟩,⟨⟨Z139,Z1199,Z2170,Z3310⟩,⟨Z460,(R u85 Z1481 85),(R u127 Z2425 127),Z3645⟩,⟨(R u15 Z743 15),Z1750,(R u60 Z2649 60),(R Z3949 u36 36)⟩,⟨Z1021,Z1957,(R (R Z2885 u64 64) u184 184),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4119 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),Z2019,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z191,Z1234,(R (R Z2270 u106 106) u124 124),Z3388⟩,⟨(R Z509 u106 106),Z1529,Z2486,Z3816⟩,⟨(R u21 (R u1 Z849 1) 21),Z1813,(R Z2698 u124 124),Z4020⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4144,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2050,Z3105⟩,⟨Z369,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u62 Z2335 62),Z3501⟩,⟨(R u91 Z558 91),Z1606,(R (R Z2567 u58 58) u178 178),Z3904⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),Z2776,Z4040⟩⟩,⟨⟨(R u1 Z103 1),Z1180,(R u121 Z2102 121),(R u127 Z3246 127)⟩,⟨(R u1 Z411 1),(R u92 Z1437 92),(R u15 Z2386 15),Z3598⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1672 1) 37),(R Z2619 u179 179),(R Z3929 u106 106)⟩,⟨(R u91 Z980 91),(R u37 Z1912 37),(R u127 Z2840 127),Z4074⟩⟩,⟨⟨Z149,Z1205,(R (R Z2193 u44 44) u171 171),Z3319⟩,⟨Z469,Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R Z1760 u106 106),(R u60 Z2658 60),Z3953⟩,⟨Z1038,(R u37 Z1961 37),Z2903,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),Z2026,(R u121 Z2934 121)⟩,⟨Z287,(R u57 Z1254 57),Z2276,Z3418⟩,⟨Z516,(R Z1548 u126 126),Z2511,Z3823⟩,⟨Z897,Z1853,(R u37 (R u21 Z2719 21) 37),Z4024⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4154,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),Z2054,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R (R Z378 u16 16) u136 136),(R u92 (R u91 Z1372 91) 92),Z2342,Z3521⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2590,Z3909⟩,⟨(R Z933 u81 81),(R u101 Z1892 101),Z2798,Z4044⟩⟩,⟨⟨(R u65 Z117 65),Z1189,Z2122,(R u127 (R Z3258 u123 123) 127)⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),(R u15 Z2395 15),Z3610⟩,⟨Z689,(R u101 (R u65 Z1698 65) 101),Z2639,Z3933⟩,⟨Z990,(R u101 Z1934 101),Z2851,(R Z4081 u106 106)⟩⟩,⟨⟨(R Z164 u36 36),Z1217,Z2203,Z3324⟩,⟨Z473,(R u62 Z1507 62),Z2462,Z3690⟩,⟨Z816,Z1784,Z2674,Z3983⟩,⟨(R u21 Z1050 21),(R u37 Z1971 37),Z2909,(R Z4104 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4109 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R u57 Z2922 57)⟩,⟨Z179,Z1223,(R Z2220 u123 123),Z3352⟩,⟨Z479,(R u62 Z1515 62),Z2472,Z3765⟩,⟨Z821,Z1797,Z2683,Z3999⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),Z2042,(R u121 Z2943 121)⟩,⟨(R u15 Z305 15),Z1288,(R u101 Z2304 101),Z3488⟩,⟨(R u15 Z530 15),(R (R Z1575 u27 27) u63 63),Z2551,Z3868⟩,⟨Z904,Z1868,(R u101 (R u85 Z2746 85) 101),Z4029⟩⟩,⟨⟨Z88,(R u85 Z1156 85),Z2061,(R u62 Z3178 62)⟩,⟨Z401,(R u92 (R u91 Z1422 91) 92),(R u62 Z2348 62),Z3546⟩,⟨(R u92 Z608 92),(R u92 Z1644 92),Z2606,Z3920⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),Z2813,(R Z4067 u36 36)⟩⟩,⟨⟨(R u65 Z128 65),Z1195,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 Z3298 127)⟩,⟨(R u65 Z450 65),(R u21 Z1467 21),(R u127 Z2414 127),Z3639⟩,⟨Z723,Z1732,(R Z2646 u123 123),Z3944⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1939 101),(R (R Z2880 u64 64) u184 184),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4116 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨Z185,Z1229,Z2256,Z3382⟩,⟨Z491,(R u62 Z1519 62),Z2483,Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,Z2692,Z4009⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),Z2046,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z336,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2329,Z3495⟩,⟨Z547,(R u127 Z1588 127),(R (R Z2562 u58 58) u178 178),Z3900⟩,⟨Z922,(R u37 Z1875 37),(R u62 Z2768 62),Z4037⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),(R u57 Z2074 57),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z405,(R u92 (R u91 Z1428 91) 92),(R (R Z2380 u106 106) u126 126),Z3557⟩,⟨(R Z643 u5 5),Z1656,(R Z2616 u179 179),Z3926⟩,⟨(R u91 Z970 91),(R u37 Z1908 37),(R u127 Z2837 127),Z4071⟩⟩,⟨⟨Z141,Z1200,Z2188,(R (R Z3316 u124 124) u126 126)⟩,⟨Z462,(R u85 Z1482 85),(R Z2430 u79 79),Z3651⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1751,Z2651,(R Z3950 u106 106)⟩,⟨(R u92 Z1023 92),Z1958,Z2886,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),Z2020,(R u121 Z2931 121)⟩,⟨(R Z272 u5 5),Z1235,(R (R Z2272 u106 106) u124 124),Z3412⟩,⟨(R Z510 u106 106),Z1532,Z2487,Z3817⟩,⟨Z883,Z1814,Z2700,Z4021⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4148,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2051,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R Z374 u16 16) u136 136),(R u92 Z1325 92),Z2336,Z3506⟩,⟨(R Z560 u79 79),Z1608,Z2574,(R Z3906 u36 36)⟩,⟨Z927,(R u101 Z1889 101),Z2791,Z4041⟩⟩,⟨⟨(R u1 Z104 1),Z1182,(R u121 Z2106 121),(R u127 Z3247 127)⟩,⟨(R u1 Z414 1),(R (R u92 Z1446 92) u124 124),Z2387,Z3602⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),Z2626,Z3930⟩,⟨(R u91 Z982 91),(R u37 Z1913 37),(R u127 Z2841 127),Z4075⟩⟩,⟨⟨Z155,Z1206,(R (R Z2194 u44 44) u171 171),Z3321⟩,⟨Z470,Z1501,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3668⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R Z1763 u106 106),Z2660,Z3954⟩,⟨(R u21 Z1046 21),(R u37 Z1962 37),Z2906,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4127,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1102 u150 150),Z2027,(R u121 Z2939 121)⟩,⟨Z288,(R Z1256 u27 27),(R u37 Z2278 37),Z3445⟩,⟨(R u15 Z517 15),(R Z1550 u126 126),(R u121 Z2516 121),Z3824⟩,⟨Z898,Z1857,(R u37 (R u21 Z2720 21) 37),Z4025⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4155,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),Z2055,(R u121 Z3150 121)⟩,⟨(R (R Z379 u16 16) u136 136),(R u92 (R u91 Z1373 91) 92),(R u62 Z2343 62),Z3522⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1630 u16 16) u64 64) u160 160),Z2591,Z3911⟩,⟨(R Z934 u81 81),(R u101 Z1894 101),(R Z2803 u126 126),Z4045⟩⟩,⟨⟨(R u65 Z118 65),Z1190,Z2126,(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u65 Z434 65),(R u21 Z1455 21),(R u15 Z2400 15),Z3613⟩,⟨Z718,(R u101 (R u65 Z1703 65) 101),(R Z2641 u123 123),Z3934⟩,⟨Z992,(R u101 Z1935 101),(R u127 Z2852 127),(R Z4082 u106 106)⟩⟩,⟨⟨Z174,Z1218,Z2211,Z3325⟩,⟨Z474,(R u62 Z1510 62),Z2464,Z3691⟩,⟨Z817,Z1785,Z2676,Z3987⟩,⟨(R u21 Z1052 21),(R u37 Z1972 37),Z2910,(R Z4105 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4110 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨Z180,Z1224,(R Z2221 u123 123),Z3353⟩,⟨Z480,(R u62 Z1516 62),Z2475,Z3769⟩,⟨Z822,Z1799,Z2685,Z4001⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4135,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1107 85),Z2043,(R u121 Z2944 121)⟩,⟨(R u15 Z308 15),Z1294,(R u101 Z2310 101),Z3489⟩,⟨(R u91 Z541 91),(R u91 Z1580 91),Z2553,Z3895⟩,⟨Z906,Z1869,Z2753,Z4030⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1157 85),Z2064,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z402,(R u92 (R u91 Z1423 91) 92),Z2351,Z3547⟩,⟨(R u92 Z610 92),(R u92 Z1645 92),Z2610,Z3922⟩,⟨(R Z957 u27 27),Z1905,Z2825,(R Z4068 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),Z1196,(R (R Z2142 u58 58) u170 170),(R u127 Z3299 127)⟩,⟨Z455,(R Z1470 u157 157),(R u127 Z2416 127),Z3641⟩,⟨(R u15 Z735 15),(R Z1734 u36 36),Z2647,Z3946⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1940 101),(R (R Z2881 u64 64) u184 184),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4117 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨Z186,Z1230,Z2258,Z3385⟩,⟨Z496,(R u62 Z1520 62),Z2484,Z3811⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,(R Z2695 u124 124),Z4017⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4142,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1112 85),Z2048,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2330,Z3496⟩,⟨(R u91 Z548 91),(R u127 (R u91 Z1592 91) 127),(R (R Z2563 u58 58) u178 178),Z3901⟩,⟨Z924,(R u37 Z1876 37),(R u62 Z2770 62),(R Z4038 u36 36)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1170 85),(R u57 Z2076 57),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z406,(R u92 Z1432 92),Z2382,Z3559⟩,⟨Z654,Z1659,(R Z2617 u179 179),Z3927⟩,⟨(R u91 Z971 91),(R u37 Z1910 37),Z2838,Z4072⟩⟩,⟨⟨Z146,Z1201,(R (R Z2191 u44 44) u171 171),Z3317⟩,⟨Z463,(R u85 Z1488 85),Z2435,Z3661⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1754,(R u60 Z2652 60),Z3951⟩,⟨(R u92 Z1026 92),(R u37 Z1959 37),Z2888,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),Z2021,(R u121 Z2932 121)⟩,⟨Z284,(R u57 Z1242 57),(R (R Z2273 u106 106) u124 124),Z3415⟩,⟨Z512,Z1540,Z2488,Z3820⟩,⟨Z894,Z1817,(R u37 (R u21 Z2710 21) 37),(R Z4022 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4149,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2052,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R Z375 u16 16) u136 136),(R u92 Z1326 92),Z2340,Z3517⟩,⟨Z565,(R (R (R Z1627 u16 16) u28 28) u160 160),Z2588,(R Z3907 u106 106)⟩,⟨Z929,(R u101 Z1890 101),Z2792,Z4042⟩⟩,⟨⟨(R u65 Z115 65),Z1187,(R u121 Z2109 121),(R u127 Z3252 127)⟩,⟨(R u1 Z415 1),Z1447,(R u15 Z2389 15),Z3604⟩,⟨Z677,(R u37 (R u1 Z1678 1) 37),Z2627,Z3931⟩,⟨(R Z985 u81 81),(R u101 Z1932 101),(R u127 Z2849 127),(R Z4079 u36 36)⟩⟩,⟨⟨Z158,Z1215,(R (R Z2195 u44 44) u171 171),Z3322⟩,⟨Z471,Z1503,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3670⟩,⟨Z814,Z1765,(R u60 Z2662 60),Z3957⟩,⟨(R u21 Z1048 21),(R u37 Z1969 37),Z2907,Z4096⟩⟩⟩,⟨⟨⟨⟨Z35,Z4128,Z35,Z35⟩,(R u85 Z1103 85),Z2031,(R u121 Z2940 121)⟩,⟨Z291,(R u121 (R u91 Z1265 91) 121),(R u37 Z2287 37),Z3446⟩,⟨(R u15 Z519 15),Z1553,Z2541,Z3825⟩,⟨Z899,Z1865,(R u101 (R u85 Z2736 85) 101),Z4026⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1141 21),Z2056,(R u62 Z3166 62)⟩,⟨Z384,(R u91 Z1384 91),(R u62 Z2345 62),Z3524⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2592,Z3913⟩,⟨Z936,(R u101 Z1895 101),(R Z2804 u126 126),Z4046⟩⟩,⟨⟨(R u65 Z125 65),Z1191,Z2135,(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u65 Z441 65),(R u21 Z1456 21),Z2409,Z3632⟩,⟨Z719,(R u101 (R u65 Z1704 65) 101),(R Z2642 u123 123),Z3935⟩,⟨Z1001,(R u101 Z1936 101),Z2855,Z4083⟩⟩,⟨⟨Z176,Z1220,Z2214,Z3327⟩,⟨Z475,Z1511,Z2467,Z3694⟩,⟨Z818,(R Z1787 u36 36),Z2677,(R Z3993 u36 36)⟩,⟨(R u21 Z1057 21),(R u101 Z1985 101),Z2911,(R Z4106 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4114 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨Z182,Z1226,(R Z2222 u123 123),Z3375⟩,⟨Z484,Z1517,Z2478,Z3773⟩,⟨Z823,Z1800,Z2686,Z4003⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2044,(R (R u121 Z2945 121) u123 123)⟩,⟨(R u15 Z309 15),Z1296,(R u101 Z2311 101),Z3491⟩,⟨Z542,(R u127 Z1583 127),Z2557,Z3896⟩,⟨Z908,Z1870,(R u62 Z2764 62),Z4035⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1158 85),(R u57 Z2067 57),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z403,(R u92 (R u91 Z1425 91) 92),Z2359,Z3550⟩,⟨Z613,(R u92 Z1650 92),Z2613,Z3923⟩,⟨(R Z962 u27 27),(R u37 Z1906 37),(R Z2830 u63 63),Z4069⟩⟩,⟨⟨(R u65 Z130 65),Z1197,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 Z3300 127)⟩,⟨Z459,(R u85 Z1475 85),(R u127 Z2420 127),Z3644⟩,⟨(R u15 Z741 15),(R Z1735 u36 36),Z2648,Z3947⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1941 101),(R (R Z2884 u64 64) u184 184),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4118 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),Z2011,(R u57 Z2928 57)⟩,⟨Z187,Z1233,Z2267,Z3386⟩,⟨Z502,Z1521,Z2485,Z3813⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R Z2697 u124 124),Z4019⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4143,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,Z2049,(R u57 Z3013 57)⟩,⟨Z359,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2332 62),Z3500⟩,⟨(R u91 Z554 91),(R u127 (R u91 Z1597 91) 127),(R (R Z2565 u58 58) u178 178),Z3903⟩,⟨Z925,(R u37 Z1879 37),(R u62 Z2771 62),(R Z4039 u106 106)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),(R u57 Z2080 57),(R u127 Z3245 127)⟩,⟨(R u1 Z408 1),(R u92 Z1434 92),Z2383,Z3560⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 (R u1 Z1666 1) 37),(R Z2618 u179 179),(R Z3928 u36 36)⟩,⟨Z972,(R u37 Z1911 37),Z2839,Z4073⟩⟩,⟨⟨Z147,Z1202,(R (R Z2192 u44 44) u171 171),Z3318⟩,⟨Z466,Z1496,Z2437,Z3663⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1757,(R u60 Z2656 60),Z3952⟩,⟨(R u92 Z1033 92),(R u37 Z1960 37),Z2899,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),Z2025,(R u121 Z2933 121)⟩,⟨Z285,(R u57 Z1245 57),(R (R Z2275 u106 106) u124 124),Z3417⟩,⟨(R u15 Z513 15),Z1543,(R u57 Z2490 57),Z3821⟩,⟨Z896,Z1849,(R u37 (R u21 Z2716 21) 37),(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4150,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1132 21),Z2053,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R (R Z377 u16 16) u136 136),Z1339,(R u62 Z2341 62),Z3519⟩,⟨Z567,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2589,Z3908⟩,⟨(R Z930 u81 81),(R u101 Z1891 101),Z2795,Z4043⟩⟩,⟨⟨(R u65 Z116 65),Z1188,(R Z2112 u106 106),(R u127 Z3257 127)⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),(R u15 Z2391 15),Z3609⟩,⟨Z678,(R u101 (R u65 Z1692 65) 101),Z2630,Z3932⟩,⟨Z989,(R u101 Z1933 101),(R u127 Z2850 127),(R Z4080 u36 36)⟩⟩,⟨⟨(R Z163 u36 36),Z1216,Z2201,Z3323⟩,⟨Z472,(R u62 Z1504 62),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3689⟩,⟨Z815,Z1782,(R u60 Z2665 60),Z3981⟩,⟨(R u21 Z1049 21),(R u37 Z1970 37),Z2908,(R (R Z4103 u36 36) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4129,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R Z2033 u36 36),(R u121 Z2941 121)⟩,⟨Z293,(R u121 (R u91 Z1274 91) 121),(R u37 Z2290 37),Z3447⟩,⟨Z521,(R u15 Z1556 15),Z2547,Z3854⟩,⟨Z901,Z1866,(R u101 (R u85 Z2742 85) 101),Z4027⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),Z2057,(R u62 Z3167 62)⟩,⟨Z396,(R (R u91 Z1393 91) u123 123),(R u62 Z2346 62),Z3525⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2593,Z3914⟩,⟨Z942,(R u101 Z1896 101),Z2806,Z4065⟩⟩,⟨⟨(R u65 Z126 65),Z1193,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u65 Z443 65),(R u21 Z1458 21),(R u127 Z2411 127),Z3633⟩,⟨Z721,Z1712,(R Z2644 u123 123),Z3936⟩,⟨Z1002,(R u101 Z1937 101),Z2859,Z4084⟩⟩,⟨⟨Z177,Z1221,(R Z2217 u123 123),Z3328⟩,⟨Z477,(R u62 Z1513 62),Z2469,Z3742⟩,⟨Z819,(R Z1788 u36 36),Z2679,(R Z3995 u106 106)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R u57 Z2919 57),(R Z4107 u36 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
