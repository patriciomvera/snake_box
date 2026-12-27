import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2610774 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532079) (lf 14027432081) (lf 69827176546366)) (node (lf 92919001325701) (lf 1482805) (lf 16846135515) (lf 3326259)) (node (lf 117108257235077) (lf 8523341871) (lf 1892455) (lf 9664552976)) (node (lf 29140078370853) (lf 15638077577) (lf 131407143362735) (lf 15772057652))) (node (node (lf 1089541) (lf 11611185293) (lf 1744981) (lf 3187075)) (node (lf 96216999387271) (lf 12416606375) (lf 16980353237) (lf 3162443)) (node (lf 17593863946260) (lf 4161142816) (lf 1071983720075411622) (lf 15771828248)) (node (lf 1368103) (lf 1679555) (lf 679987) (lf 1597552))) (node (node (lf 7231862348606289805445) (lf 16040468655) (lf 51682885648406) (lf 3277077)) (node (lf 936845489248256136) (lf 1116994424494424216) (lf 1827035) (lf 3211615)) (node (lf 1532059) (lf 13758931077) (lf 1925227) (lf 14362632278)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 8389615675) (lf 14362173526))) (node (node (lf 1122313) (lf 7583703081) (lf 1777877) (lf 3211559)) (node (lf 46732801122323) (lf 8389107771) (lf 17248788697) (lf 3211631)) (node (lf 14899724442) (lf 14430036103) (lf 13429788191944845393964) (lf 13087604776)) (node (lf 101716168319113) (lf 14027448519) (lf 563017030879117372) (lf 16912449643)))) (node (node (node (lf 548871) (lf 1417261) (lf 5839167571) (lf 140204578824383)) (node (lf 10268844169) (lf 32988906012708) (lf 1810525) (lf 3350935)) (node (lf 14295670933) (lf 17114325179) (lf 61029808136231) (lf 138548129792016)) (node (lf 10773132750418740527108) (lf 1044949476048404616) (lf 62129856946281) (lf 139650057355316))) (node (node (lf 4630618117) (lf 15906218125) (lf 46734747664404) (lf 3252619)) (node (lf 13892706439) (lf 12349489318) (lf 2072797) (lf 3293515)) (node (lf 101715094446217) (lf 581699) (lf 66527500754985) (lf 139648178307096)) (node (lf 10847144904496058220550) (lf 1794255) (lf 2056371) (lf 16913031292))) (node (node (lf 4764803079) (lf 12819226767) (lf 999917878962176198) (lf 3293463)) (node (lf 3422724115) (lf 4094124059) (lf 17114587343) (lf 3318163)) (node (lf 10403094669) (lf 14295867589) (lf 1007723) (lf 1335403)) (node (lf 468400752277372964) (lf 13758931085) (lf 16980599003) (lf 138552827412566))) (node (node (lf 13745036271621) (lf 97318390276241) (lf 14564368537) (lf 3326247)) (node (lf 46732801122309) (lf 8389107757) (lf 140752388325584) (lf 3187075)) (node (lf 2214797329) (lf 127008023044231) (lf 139104127393965) (lf 11275165736)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 141304224653501) (lf 16643981424)))) (node (node (node (lf 1335429) (lf 4094009381) (lf 5839151123) (lf 1153061709118423230)) (node (lf 9731940485) (lf 103916265447589) (lf 1567320846287716428) (lf 3260741)) (node (lf 47830433718279) (lf 17114325167) (lf 495453140528185382) (lf 92369177608216)) (node (lf 99517145063557) (lf 647245) (lf 508967238281003056) (lf 14362894422))) (node (node (lf 9463472261) (lf 7449485359) (lf 990910679573217428) (lf 3326211)) (node (lf 44532435656713) (lf 12416622745) (lf 16980353229) (lf 3244369)) (node (lf 118759605084308) (lf 1630403) (lf 15638257833) (lf 12080930868)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 137454121795762) (lf 126458065109076))) (node (node (lf 4765048839) (lf 3288719401) (lf 122060220809414) (lf 3326241)) (node (lf 3025491222364862709779) (lf 12819341499) (lf 14967070935) (lf 3309923)) (node (lf 103364428988556) (lf 56630687948871) (lf 2056427) (lf 16643981347)) (node (lf 97318121824421) (lf 1695823) (lf 16846119099) (lf 15435956326))) (node (node (lf 9740061023700435124228) (lf 3557187603) (lf 16711884953) (lf 3260715)) (node (lf 117108257235091) (lf 16980091067) (lf 13060772241828601151522) (lf 10939924496)) (node (lf 319523) (lf 14564335815) (lf 62129856897071) (lf 138549740404776)) (node (lf 876589) (lf 8781650092566125265038) (lf 1139548160517701820) (lf 139654620758136)))) (node (node (node (lf 1597575) (lf 11879686309) (lf 14698602707) (lf 17249067257)) (node (lf 13758472325) (lf 846777897163571348) (lf 139103053766869) (lf 3227975)) (node (lf 18143619768341) (lf 4094042145) (lf 1071984270166999238) (lf 116558433779736)) (node (lf 12148121765) (lf 745551) (lf 1007699) (lf 1925187))) (node (node (lf 13221601413) (lf 7449600047) (lf 1761367) (lf 3326217)) (node (lf 792713258540826760) (lf 16711622809) (lf 1576312102422495310) (lf 3244381)) (node (lf 155035032051730) (lf 46734412128261) (lf 2040041) (lf 1597603)) (node (lf 11745419399) (lf 7315529805) (lf 136904768684216) (lf 136353669906516))) (node (node (lf 11208351879) (lf 62125695672361) (lf 16711885015) (lf 3260709)) (node (lf 945853788618653843) (lf 16845856923) (lf 17114587343) (lf 3244397)) (node (lf 120958896734348) (lf 14430101703) (lf 62129722466349) (lf 17046683683)) (node (lf 101716168335497) (lf 6375989319) (lf 68726792364093) (lf 917611))) (node (node (lf 11342520455) (lf 12148170899) (lf 8255152219) (lf 3195187)) (node (lf 10268876933) (lf 16980091053) (lf 129757943185572) (lf 13087408144)) (node (lf 1368227) (lf 15638077637) (lf 69826438291503) (lf 116560312827956)) (node (lf 1433773) (lf 1712335) (lf 69827243663423) (lf 1433773))))) (node (node (node (node (lf 155653) (lf 1925295) (lf 14027432081) (lf 69827176415294)) (node (lf 10268778629) (lf 33538661834773) (lf 16846151899) (lf 3162431)) (node (lf 117110136316053) (lf 1432213954964701230) (lf 61029808365639) (lf 15771762704)) (node (lf 29139809902597) (lf 15638143113) (lf 1144045712696983758) (lf 12080513076))) (node (node (lf 1409359877) (lf 15906218149) (lf 51132995510293) (lf 3195139)) (node (lf 11745239183) (lf 12819308711) (lf 1810645) (lf 3195211)) (node (lf 13745371906056) (lf 4026925088) (lf 1908841) (lf 10201464856)) (node (lf 56628003282983) (lf 1794253) (lf 67076786634802) (lf 16643981379))) (node (node (lf 1105927) (lf 12819226791) (lf 47834259308566) (lf 3211543)) (node (lf 936845489248239752) (lf 1531963) (lf 14967038159) (lf 3244383)) (node (lf 1794203) (lf 1745093) (lf 893035) (lf 15435874339)) (node (lf 1384489) (lf 14832771277) (lf 8523833435) (lf 15772336214))) (node (node (lf 13745036271623) (lf 62125695639569) (lf 16711885013) (lf 3227943)) (node (lf 29138736029701) (lf 68723570860085) (lf 1153043565163249872) (lf 3244399)) (node (lf 122058542629006) (lf 15503777927) (lf 16980484301) (lf 116559507521576)) (node (lf 8560118009301034123428) (lf 14966989007) (lf 68726725247036) (lf 16913358972)))) (node (node (node (lf 548883) (lf 3288703013) (lf 6107603027) (lf 140203773386943)) (node (lf 11342585993) (lf 32988906012692) (lf 68725718605909) (lf 3178821)) (node (lf 117110136283269) (lf 1564847) (lf 495453140528414790) (lf 139647641436176)) (node (lf 99517413531813) (lf 1044953874094915720) (lf 62129856946257) (lf 14227767363))) (node (node (lf 2483200005) (lf 1433647) (lf 50583239688212) (lf 3260675)) (node (lf 13892968591) (lf 12752191654) (lf 139103053717709) (lf 3342667)) (node (lf 119309428007061) (lf 680003) (lf 66528037642281) (lf 11274616867)) (node (lf 10847144907794593103878) (lf 1925327) (lf 1859795) (lf 17046683715))) (node (node (lf 1543626759) (lf 16040583343) (lf 122060287959250) (lf 3162395)) (node (lf 1812127763) (lf 4228341811) (lf 1827023) (lf 3342687)) (node (lf 12684845205) (lf 13758931077) (lf 1941739) (lf 1925283)) (node (lf 468396903785332744) (lf 15906611405) (lf 16980598971) (lf 139652339056726))) (node (node (lf 22541666164741) (lf 97318457409704) (lf 136903762026649) (lf 3162411)) (node (lf 10182836929063844724740) (lf 68723570810925) (lf 140752388292816) (lf 3219847)) (node (lf 158331889188880) (lf 8486466157489704943750) (lf 1135037413930401964) (lf 15771959336)) (node (lf 8560118009301034107016) (lf 13893165199) (lf 139104127525053) (lf 16912449648)))) (node (node (node (lf 1597573) (lf 7315234853) (lf 14430150867) (lf 1153061708313116862)) (node (lf 11611021453) (lf 101716973625493) (lf 14832853205) (lf 3293509)) (node (lf 1252013892092182534) (lf 4228358193) (lf 495452590436827174) (lf 98966247473176)) (node (lf 12148088997) (lf 630851) (lf 508967238012370992) (lf 15435874371))) (node (node (lf 11074084997) (lf 4228243495) (lf 972894631594852500) (lf 3350935)) (node (lf 44533509398537) (lf 16711622837) (lf 1826911) (lf 3293521)) (node (lf 972878684850651272) (lf 1728707) (lf 16712016103) (lf 548899)) (node (lf 11342766215) (lf 1679437) (lf 2039929) (lf 14227955796))) (node (node (lf 9597689991) (lf 62125695688745) (lf 14564384981) (lf 3178789)) (node (lf 10403094675) (lf 12685107355) (lf 17114587355) (lf 3342691)) (node (lf 120956615032972) (lf 56630687883271) (lf 1941613) (lf 16644333688)) (node (lf 101716168335525) (lf 5436465223) (lf 9372081034554964132026) (lf 136354877866086))) (node (node (lf 9731907719) (lf 11289668610479358230546) (lf 16711884953) (lf 3309867)) (node (lf 12147925139) (lf 12685058221) (lf 1892579) (lf 92368640737296)) (node (lf 417827) (lf 15638077639) (lf 69826572574799) (lf 139649252048936)) (node (lf 876591) (lf 1712209) (lf 1153060608667254972) (lf 139654889193596)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 14430134419) (lf 17249050873)) (node (lf 13758734477) (lf 828761849185206420) (lf 14832853205) (lf 3260743)) (node (lf 13745439023113) (lf 34088887386144) (lf 1071984270166999206) (lf 117657945423896)) (node (lf 11611185285) (lf 745539) (lf 1007667) (lf 1597547))) (node (node (lf 11074183301) (lf 4058562945784431820814) (lf 52232641470535) (lf 3178765)) (node (lf 936828446616682632) (lf 101716973658265) (lf 1576329145188302926) (lf 3277149)) (node (lf 155037179535378) (lf 1459208065340948484) (lf 16712016041) (lf 14227767331)) (node (lf 15503581351) (lf 6241755205) (lf 2056315) (lf 138552693194836))) (node (node (lf 13355835527) (lf 3288702993) (lf 14564384921) (lf 3309861)) (node (lf 1220629) (lf 9224227824150620029082) (lf 17248805085) (lf 3260781)) (node (lf 14966546575) (lf 15503843527) (lf 13429788193594314408012) (lf 17046986878)) (node (lf 128105521160359) (lf 7449731143) (lf 68727664902236) (lf 1925232))) (node (node (lf 84122371432581) (lf 1532083) (lf 6376087635) (lf 3227955)) (node (lf 12147957909) (lf 1135011022429913260) (lf 127558517031076) (lf 116557896908816)) (node (lf 1466531) (lf 14027366537) (lf 110620845065368920025317422) (lf 117659824472116)) (node (lf 1417379) (lf 14027448465) (lf 69827243532351) (lf 1417379))))) (node (node (node (node (lf 548869) (lf 1925307) (lf 1712273) (lf 69826371108926)) (node (lf 11342520453) (lf 29140480991253) (lf 14698569883) (lf 3211583)) (node (lf 12147925125) (lf 1564859) (lf 61029808365607) (lf 9664593936)) (node (lf 29140078338053) (lf 1044953874766020804) (lf 1076488969238724782) (lf 136351522422836))) (node (node (lf 2483101701) (lf 12684992653) (lf 50583239802948) (lf 3219847)) (node (lf 13892722831) (lf 104465954128038) (lf 16980353229) (lf 3244363)) (node (lf 17593863946248) (lf 1597507) (lf 66528037642343) (lf 136349643374616)) (node (lf 56627600613383) (lf 1925325) (lf 2056419) (lf 16644595832))) (node (node (lf 1543577607) (lf 11745419407) (lf 51682885550102) (lf 3227927)) (node (lf 1204243) (lf 4228358203) (lf 17114587351) (lf 3277151)) (node (lf 12550627475) (lf 14295801989) (lf 909419) (lf 15436374118)) (node (lf 26940786647049) (lf 15906513101) (lf 8523833403) (lf 14362214486))) (node (node (lf 22541129293831) (lf 7583703057) (lf 14564368537) (lf 3260711)) (node (lf 46730922074117) (lf 4094074925) (lf 122060556402896) (lf 3285391)) (node (lf 14899724430) (lf 118211393151111) (lf 16980484269) (lf 117659019165736)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 141304224768237) (lf 17046683755)))) (node (node (node (lf 9518817198302440767492) (lf 4094042157) (lf 5704933395) (lf 1153061709118554334)) (node (lf 11342651529) (lf 29140413874196) (lf 68725718556749) (lf 3195205)) (node (lf 7822230218758660702340) (lf 17114325167) (lf 495453140528414758) (lf 10200834072)) (node (lf 95119098552453) (lf 1044953874766020744) (lf 62129856946225) (lf 14228676692))) (node (node (lf 4630683653) (lf 3288719399) (lf 117112149942421) (lf 3293443)) (node (lf 927837190414786694) (lf 12752142502) (lf 14832804045) (lf 3178833)) (node (lf 101165338624136) (lf 811075) (lf 16712016103) (lf 11275624488)) (node (lf 11745435815) (lf 1794243) (lf 1859763) (lf 17047249022))) (node (node (lf 2617434119) (lf 16040452239) (lf 118761685926086) (lf 3244315)) (node (lf 3422740499) (lf 8254906427) (lf 2089183) (lf 3162467)) (node (lf 14832328845) (lf 14295801989) (lf 1958123) (lf 917539)) (node (lf 468400752277372936) (lf 15906480269) (lf 17114816731) (lf 15435915366))) (node (node (lf 22541666230281) (lf 1466419) (lf 2040025) (lf 3195179)) (node (lf 10268876947) (lf 12685107381) (lf 140752254075088) (lf 83572547584016)) (node (lf 1335331) (lf 14027382981) (lf 1957999) (lf 11275206696)) (node (lf 385069) (lf 16040845519) (lf 1153060609606910172) (lf 17046683760)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 14698586323) (lf 1148555359906676926)) (node (lf 13758505101) (lf 103915996881045) (lf 16980353243) (lf 3342661)) (node (lf 1252047976952643590) (lf 4228358177) (lf 131407277777063) (lf 10201096216)) (node (lf 11342749829) (lf 745549) (lf 508966138500743216) (lf 15436636262))) (node (node (lf 13221568645) (lf 7449468967) (lf 990909030104334484) (lf 3178761)) (node (lf 1771031555610981269512) (lf 12416524441) (lf 69825364451415) (lf 3178845)) (node (lf 118759605084296) (lf 1859779) (lf 136904835915945) (lf 1597475)) (node (lf 15503532199) (lf 5436448837) (lf 140754200363224) (lf 15772319828))) (node (node (lf 11208302727) (lf 7583703087) (lf 14564384981) (lf 3195173)) (node (lf 14161191059) (lf 16845889723) (lf 14967038159) (lf 3178861)) (node (lf 120958896783508) (lf 12027664488512300269574) (lf 68727060930637) (lf 16912449571)) (node (lf 101716705222823) (lf 6376005711) (lf 2072701) (lf 138553901154406))) (node (node (lf 92919001325703) (lf 1482931) (lf 1794139) (lf 3326251)) (node (lf 14295408787) (lf 139100905971885) (lf 15906660517) (lf 98965710602256)) (node (lf 811043) (lf 14564253833) (lf 69826572574767) (lf 12080144436)) (node (lf 876603) (lf 62127843418129) (lf 2089087) (lf 876603)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 14698569875) (lf 141304291885304)) (node (lf 918828891648401540) (lf 846776247694688404) (lf 16980353243) (lf 3293511)) (node (lf 18143619768329) (lf 4161241136) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 12148056197) (lf 12175328519692063703106) (lf 811091) (lf 1925315))) (node (node (lf 13221666949) (lf 11879702695) (lf 52232641372183) (lf 3293453)) (node (lf 7674638247921714299016) (lf 136901614280873) (lf 14967070935) (lf 3293533)) (node (lf 155037179789339) (lf 14295867589) (lf 1908905) (lf 14228414548)) (node (lf 127005338427527) (lf 7315497029) (lf 8523849851) (lf 139652204838996))) (node (node (lf 13356032135) (lf 7583703085) (lf 16711885015) (lf 3326245)) (node (lf 29138736029715) (lf 1548349) (lf 17248805081) (lf 3309933)) (node (lf 12751945870) (lf 13893165191) (lf 13429788193594314407980) (lf 98967321215016)) (node (lf 101716705222821) (lf 7449862223) (lf 68727664902204) (lf 16643981419))) (node (node (lf 92918464454789) (lf 1466515) (lf 8255168603) (lf 3277107)) (node (lf 14295441557) (lf 1564735) (lf 129757540286628) (lf 117657408552976)) (node (lf 1859747) (lf 15638143173) (lf 140203773452495) (lf 126455917625396)) (node (lf 1532077) (lf 14027448465) (lf 69826438225983) (lf 1532077))))) (node (node (node (node (lf 155655) (lf 1053944579064430754) (lf 1728595) (lf 141304358985967)) (node (lf 92919001391241) (lf 33538661720085) (lf 9224371956933029675162) (lf 3277119)) (node (lf 14295408773) (lf 17114325179) (lf 56631493189671) (lf 136349106503696)) (node (lf 10773096719422698307588) (lf 972891882010476680) (lf 1144045712696787118) (lf 138550545711156))) (node (node (lf 4630585349) (lf 15906349229) (lf 50583239802900) (lf 3227907)) (node (lf 11745222791) (lf 12752191666) (lf 1810637) (lf 3260747)) (node (lf 17593863929864) (lf 565315) (lf 62129454243881) (lf 138548666662936)) (node (lf 10846892702916925472774) (lf 1695939) (lf 2056403) (lf 16912449603))) (node (node (lf 2617319431) (lf 16040452263) (lf 119311441748167) (lf 3277079)) (node (lf 1543675923) (lf 4094124083) (lf 1827031) (lf 3293535)) (node (lf 14698111123) (lf 1613957) (lf 876643) (lf 1925155)) (node (lf 216195324652584968) (lf 15906480325) (lf 17114833147) (lf 136353804124246))) (node (node (lf 22541666164743) (lf 97318524493969) (lf 16711885013) (lf 3309863)) (node (lf 46732801155093) (lf 8389107765) (lf 140752388325592) (lf 3252619)) (node (lf 122058542629006) (lf 127007486173319) (lf 15906480301) (lf 126455112319016)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 141304224653533) (lf 17047576702)))) (node (node (node (lf 1106053) (lf 7315267629) (lf 6107619411) (lf 1153061709118554302)) (node (lf 1207006484530044932) (lf 32988905898004) (lf 1567303803656110156) (lf 3227973)) (node (lf 47830433718291) (lf 2089151) (lf 468430992672604198) (lf 10939990040)) (node (lf 11611218085) (lf 1044953874766004360) (lf 508967238281003088) (lf 14362001475))) (node (node (lf 4630814725) (lf 4228259887) (lf 990910679573217476) (lf 3318163)) (node (lf 1187857) (lf 12416622761) (lf 16980353237) (lf 3211601)) (node (lf 118757524668552) (lf 1614019) (lf 1908967) (lf 12080021539)) (node (lf 96218610196615) (lf 1925339) (lf 1728691) (lf 117661971955796))) (node (node (lf 4764917767) (lf 1450033) (lf 122060287959238) (lf 3293473)) (node (lf 5570224147) (lf 4501284810151336230938) (lf 140202699612375) (lf 3228003)) (node (lf 12684796045) (lf 1630279) (lf 1925347) (lf 1335408)) (node (lf 468400752277356552) (lf 8707854109071898083468) (lf 17114816699) (lf 15772467302))) (node (node (lf 9739988966106397196292) (lf 3959857203) (lf 1777817) (lf 3244331)) (node (lf 99516071190675) (lf 139100906021045) (lf 1859683) (lf 9663963152)) (node (lf 303139) (lf 13356277897) (lf 69826572574823) (lf 136350717116456)) (node (lf 483373) (lf 16040714383) (lf 1153060609606779068) (lf 138555109113976)))) (node (node (node (lf 1335431) (lf 3984766962290204639244) (lf 14295916691) (lf 17249067261)) (node (lf 11610988677) (lf 846777897163571364) (lf 1810651) (lf 3162439)) (node (lf 1253401) (lf 4228259873) (lf 131407143297191) (lf 13087473688)) (node (lf 99517413499013) (lf 647235) (lf 1007715) (lf 876611))) (node (node (lf 11074117765) (lf 4228243471) (lf 990910679573102740) (lf 3293449)) (node (lf 2951695242168969052168) (lf 16711622825) (lf 69825364418639) (lf 3195229)) (node (lf 972878684850651272) (lf 1613893) (lf 15638257833) (lf 1335363)) (node (lf 127004935774343) (lf 6241787981) (lf 140754200363192) (lf 14227996756))) (node (node (lf 13355786375) (lf 3288703017) (lf 1777879) (lf 3227941)) (node (lf 14161240211) (lf 12550824091) (lf 17114587351) (lf 3195245)) (node (lf 120958896783500) (lf 12027736546106338197510) (lf 68727060930605) (lf 16912769148)) (node (lf 128104984289447) (lf 7449747535) (lf 68727731888189) (lf 139653412798566))) (node (node (lf 10268778631) (lf 12550840499) (lf 6376104027) (lf 3162419)) (node (lf 117110136283283) (lf 16980091061) (lf 129757943185604) (lf 9664225296)) (node (lf 1351843) (lf 15637995657) (lf 69826438291535) (lf 13087703092)) (node (lf 10994736881380318609442) (lf 1513254010252525584) (lf 69827243663455) (lf 10994736881380318609442)))) (node (node (node (lf 873787397950718084) (lf 12684992677) (lf 8043744303020015894674) (lf 3162371)) (node (lf 9731956871) (lf 846777897163456660) (lf 14832804045) (lf 3342663)) (node (lf 18143619751945) (lf 4161241120) (lf 1071984270166769830) (lf 10201423896)) (node (lf 6641602578041397330052) (lf 1695949) (lf 811059) (lf 917571))) (node (node (lf 13221798021) (lf 12819243183) (lf 51682885648454) (lf 3178773)) (node (lf 936845489248256140) (lf 136901614182553) (lf 17114587355) (lf 3342685)) (node (lf 1269907) (lf 1679557) (lf 16712016041) (lf 14362001443)) (node (lf 15503515783) (lf 7315628109) (lf 8389615707) (lf 126458199326806))) (node (node (lf 891803995215036551) (lf 3288670225) (lf 14564384921) (lf 3162407)) (node (lf 46730922074131) (lf 4094124085) (lf 17248805073) (lf 3342701)) (node (lf 14899429518) (lf 15503909063) (lf 13429734148749316948012) (lf 11274838056)) (node (lf 97318121808009) (lf 6375989263) (lf 68727664771132) (lf 16644923512))) (node (node (lf 9731907717) (lf 12550824083) (lf 4501428942933745877018) (lf 3309875)) (node (lf 99516071190661) (lf 8523341883) (lf 129757942939812) (lf 126453501706256)) (node (lf 1351717) (lf 14564237449) (lf 140203773452463) (lf 12080472116)) (node (lf 1925293) (lf 1712333) (lf 69827176546398) (lf 1925293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a3fac4af0be1 0x16f430147f784ea 0x1fee20484408ff3 0x1ff62ed85990849) (w 0x2723ffc5990c05 0x39c14543c98792 0x200e12680ac9003 0x1802402c5ad0a35)) (q (w 0x13041d848078ade 0x168422048098996 0x20362e385ec9017 0xa62407c409084d) (w 0x113a408c29d03c2 0x10ca409c4c306b2 0x1b943324815868a 0x11cc23487b88ccb))) (q (q (w 0x11bc2368724902f 0x206e37586a29033 0x17ba36dc6e50db5 0x14942c9481d8b8e) (w 0x208618782aa903f 0x1472411c30f054d 0xd7c226482586be 0x20a6263844a904f)) (q (w 0x10ba415c5990bfd 0x9d4411482d867a 0x20c61b0844e905f 0x44a419c6171039) (w 0xcf421b48358c86 0x9bc2ff8302906f 0x14fc2dc48398b36 0x18be31786489077)))) (q (q (q (w 0x1ef2324c223040d 0x1aa241ec7890206 0x7dc1ce86730d92 0x7dc3198674907f) (w 0x210620984308ceb 0x17ba421c1b30555 0x1b9c322484585ee 0x3ec07e8778908f)) (q (w 0x212e25784309093 0x213615882b50eb9 0x213e1c583c10719 0x191632286e70d85) (w 0x7a428c219040d 0x10a23d2c7530f4a 0xbdc14c48538812 0x215e0d682aa90ab))) (q (q (w 0x10d2183c307040d 0x64c1a1829d0b5e 0x216e2d7844c90b3 0x21760bb817903cd) (w 0x113a42fc4bd1061 0x16bc1544861898e 0x21962d0842890c7 0x2112339c67303ed)) (q (w 0xc3c0b248678952 0x5e40bd82a890d3 0x215613a885490d7 0x16c2436c03b09f5) (w 0x12b441b44818902 0x21be1a18432906f 0xc82438c089025d 0x154c27c487384c2))))) (q (q (q (q (w 0x21de2de85de90eb 0x13ea43cc0f9026d 0x12ac416487b8686 0xe7440d86e090fb) (w 0x171c306487f8af6 0x220e37386269103 0x15aa442c00d0cde 0x221e27b84fb0446)) (q (w 0x222617782f5040d 0xe7400688830d49 0x188c31288349107 0xd344434625801a) (w 0x223613a829a9117 0x121a447c143090d 0x13da448c143093a 0x172c2d848938ac6))) (q (q (w 0x25405d427f84fe 0xbc417c8206912b 0x225e01e83ce85e3 0x18c244cc19309f1) (w 0x9e406c46318c66 0x21d643a85da8c67 0xa64182821f040d 0x226e13a87f70536)) (q (w 0xcea44ec27b0b61 0x1a8444fc6210d16 0x9ec10348a1873a 0x22962de85da9147) (w 0xa32453c5c90b61 0x16d2454c0e70b42 0xb9c19148ab88ce 0x81a457c261115b)))) (q (q (q (w 0x155c2ee45cf8b9e 0x18a4313800c9163 0x18a60a081608c4f 0x176a459c2e70bbd) (w 0x228c15348b5877a 0xa5a451c1790376 0x6c410348b784ea 0x221644281f69173)) (q (w 0xa2a45dc199116d 0xb9c07388bd8b36 0x19bc0fb48bf9166 0x1a96352839c8cdf) (w 0xbb617982ed040d 0x230621285990bbd 0x230e2e684d3111d 0xa6213fc41b04fd))) (q (q (w 0x39c14648c5843e 0x23262b285f0918f 0x13e2465c2b30fed 0xcdc21448cd8aca) (w 0x23462cd8602919f 0x1886310861f0019 0x187e006889f0c3d 0x203a44fc8cf09f5)) (q (w 0xcdc21248d381ce 0x173e2a885ce91ab 0x235e0b78173118d 0x110a46cc1430761) (w 0x171c30748db8812 0x237e1a684fa91bb 0xc8a470c30f0c29 0x38c09348e384c2)))))) (q (q (q (q (q (w 0xa2c2cd85de91cb 0x192e374864a91cf 0xa9a0e8c1d109f1 0xd3421b48e984da) (w 0x23b61a1842e91d7 0x23be20b827d0b61 0x3d4478c13f01b1 0x16e2479c41704fa)) (q (w 0x50c0aa446b88d6 0x23de209844a91eb 0x16c2235c2b908d5 0x177216bc2d905ae) (w 0x1b0216cc55705d6 0xbea40dc39d1036 0x91405642d385a6 0x23ee046813691f3))) (q (q (w 0xc8a15fc473057e 0xae42dc48fd84be 0x240623685b491ff 0x5940b083eb11b1) (w 0x139246cc3311012 0xf1c27c4903898e 0xf84272490589f6 0x24262a98590920f)) (q (w 0xe3a485c2b30b71 0x5140b3490d8066 0x14e42dc4145860a 0x1674285490f88da) (w 0x28c060459d8886 0x244e2b785fe9223 0x14b448ac4f30a39 0x24662bf8206922f)))) (q (q (q (w 0x246e20c84bd0891 0x184248ec41b0899 0x1bac346491f899a 0x248602e82a88d1b) (w 0x146a491c3e90b0d 0x90c0e0492589e6 0x249e2d78863054e 0x13b2494c5970a15)) (q (w 0x24b6252892b87fe 0x2022497c5bd0bfd 0x13f2404c7770f02 0x125c2734295852a) (w 0x20c43c4931897a 0x24ce244843690f3 0xa9249ac52d0b71 0x50416d49378376))) (q (q (w 0x23de22988f69273 0x13f249dc14102a9 0x15bc3d8493d8aa6 0x8fc428493f8f6e) (w 0x250602b851c90a3 0xa6a4a1c5ad052d 0x18c400649458b5a 0x251e262844e8c63)) (q (w 0x3024a4c0a302c9 0xc34183494b813e 0x1fdc12182a8860f 0xd8c1c6424384ea) (w 0x2316462829a929b 0xaaa4a7c4c50895 0x16424a8c1a105fa 0xa542f849538ade))))) (q (q (q (q (w 0x255618387f6852b 0x255e2a985bb0be1 0xfc244dc2431135 0x3542d84959814a) (w 0x25762de860092b7 0x13f24afc5551141 0xfbc40149618b4a 0xe601c83c89007)) (q (w 0x174a1e4c05911f1 0x15342c145d38aa2 0xdae198836a8b07 0x107a2c2c54d0b09) (w 0x115c409441f8666 0x7060bc81c09027 0x15aa2c3c54d0b0d 0x5dc0cf456b8a96))) (q (q (w 0x23e6158882e833f 0x248a428c17710a1 0x150c2ad49238a9a 0x15862a185608ab7) (w 0x15722afc5430abd 0x5c40d4455d8a86 0x69e0b881a68353 0x9ca0d5c1710355)) (q (w 0xc9c19d427382e6 0xd5619483548677 0x15ea1abc32906ad 0x151c278457b8a8a) (w 0x61e0b7818689e3 0x20ea0c4c16f0311 0x150c4af4963856e 0x18b6316800c92bf)))) (q (q (q (w 0x32311c6230019 0x19ac0fb400d8c56 0x19ae33681f68c57 0x9ca0fbc67103ed) (w 0x19f4139466d8cf6 0x19e633c82728ce3 0x9ca33dc67f04e5 0x1a0413946778cee)) (q (w 0x19f6350839c84e7 0xe7233fc6a30739 0x1aa41ce46818d4e 0xe76355839c8d43) (w 0x13c2351c6cf09e1 0x1b4427846a78da6 0x13c636684f08d53 0x197a341c6e90d05))) (q (q (w 0x1ba434b465f8dd2 0x18ae374862a8d2f 0x19f233bc6e90ced 0x1ba4278467d8dd2) (w 0x1956375865489e3 0x1b5a355c6eb0d6d 0x1bac31146b78dd6 0x19ae375866a8c47)) (q (w 0x19fa33cc6eb0cf1 0x1b9c32b467f8dd6 0x198e37386628caf 0x1a62347c6e70d1d) (w 0x1b9c33646998dce 0x1a8e37386a28cdb 0x1a4232cc6e50cb1 0x1b9434d46918dca))))))) (q (q (q (q (q (q (w 0x36372800c8d37 0x1a020fbc6e503ed 0x1b2431b46818dca 0x18f6364863c8c6f) (w 0x1a4a327c6c90c9d 0x1b2434e46938d92 0x1ace36486b28d3b 0x1b1a35ec6c90d79)) (q (w 0x1b2431646c78d92 0x1a8636486a08c5b 0x19a232ec6890cb9 0x1a2431c46698d12) (w 0x194634486508c73 0x7a139c68904e5 0xe9c00f46898f3a 0xcce199801e874f))) (q (q (w 0x7a197c32f003d 0x1e6c00f46c98e6a 0xc96192801e8d9b 0x7a198c331003d) (w 0xe8400f4335866a 0xeb61d6801e8743 0x7a367c761003d 0x1ea400f46d18f1a)) (q (w 0x1b5e3d6801e8da7 0x7a372c7a1003d 0x1e5400f46e78f22 0x1bae38b801e8dd3) (w 0x7a38bc777003d 0x741d8401f8df2 0x1be639c83b0803b 0xec2009c0130761)))) (q (q (q (w 0x1d2c37c40198032 0x1a263a586888763 0x1b32364c16d0d91 0x1cdc19246cd8e92) (w 0xcd60be8334864b 0x1aa2353c1750d4d 0x5d427846a982ea 0x1a8e0ba86a289e3)) (q (w 0x1b42367c72d0d9d 0x1d5c36946d18e7a 0x1b5e3ad86d68da7 0x1b9a372c74f0dc9) (w 0x1d1437446e78e82 0x1bae38786ea8dd3 0x7a37cc7310e2d 0x228c155401f8de2))) (q (q (w 0x1c5e193895e8de3 0x178a39ac59f0519 0x10cc24485ab127a 0xd141994739886e) (w 0x12842188437082e 0x9c413788848ec3 0xa3c14581830eef 0x6400e87a48f1b)) (q (w 0x14723c8c7df0026 0x132400c4795836a 0x89c2f7479b897e 0x64c13c829a8f3b) (w 0x1ea618382a68f43 0x1eb607881010d9d 0x228e3c1856f0ef9 0xa6a49ec2650641))))) (q (q (q (q (w 0x6d428d41918322 0x98c03681ce92bf 0x2196432828a84c7 0x16424b2c5c70c21) (w 0x7224b3c5530ada 0x1b424b4c17f0342 0x32c09d496b81e6 0x25b62d3844c8197)) (q (w 0x16424b7c2771271 0x7224b8c5430a8a 0x22424b9c17102de 0x22462e484d10832) (w 0x4fc13c841b01b1 0x34323497581e6 0x1b742b04977822a 0x36c21449798d42))) (q (q (w 0x25f603081ce92f7 0xe224bfc5cb0bdd 0x12cc30149818a2a 0x261604880c29307) (w 0x1f9c00980190dad 0x24403f80c2930f 0x252e039894a9313 0x142a4c5c489084d)) (q (w 0xfec061498d8ade 0x263e048807f0026 0x26462a185450b1d 0x1f824c9c56f0b1d) (w 0x26562a185490bba 0x10c24cbc5490bb5 0x113a4ccc10908aa 0x17042ef499b89aa)))) (q (q (q (w 0x26244a587a4933b 0x15c40d1850c9297 0x8bc11886008ae3 0xcac1938424845f) (w 0x15242a28600933f 0x268e13a829c9343 0x1122356c67d0d59 0xc3c4b249a586be)) (q (w 0x26a6336866e934f 0x150c4cb49ab8596 0x5c40b781ca932f 0x26be10685e2935b) (w 0x143a4d8c2e11339 0x39409349b3809e 0x1344d949b580d6 0x15242a285fe9367))) (q (q (w 0xbfc2e28602936f 0x26ee1af85189373 0x26624dec2ff063d 0xfc19749998826) (w 0x27060dd82ac937f 0x209a4d7c20f135d 0x180a4e1c41308aa 0x5dc4df49c585fa)) (q (w 0x271e2d7844a937f 0xcc24e4c5c50c01 0xee43fe49cb803a 0xba444247fd876a) (w 0x26f617089bc910b 0x273612882570ce5 0x1b9a4e7c3010641 0x1f0c00e80130032)))))) (q (q (q (q (q (w 0x274e343830293a3 0x81a205c40b0849 0x172c2f849d5860a 0x115420989a493af) (w 0x27661a7844e934b 0x261a4edc5a50a35 0x14724c3c7e7003a 0x272a4eec4510b56)) (q (w 0x1b924e5c35906c2 0x277e3ed801d0032 0x27861ac84d50891 0xcc40bd88a70761) (w 0xd41c248a7866a 0x3dc21949e3871a 0xd04200838693cb 0xc2c49b49e780fe))) (q (q (w 0x27a61f28586926f 0x18524f5c99f0f15 0x1441aa49ed89ae 0xcec34986dc93df) (w 0x96c19149f18abe 0x27ce17385dc84b7 0x27d631586d50abd 0x132c4fbc3f909d5)) (q (w 0x57c12480ac93f3 0x2b61d484c102c2 0xdaa4fdc56f125d 0xd7c48e43e787ce) (w 0x27fe250843693fb 0x2502414c45b1051 0x145c0e0494180aa 0x113228bc05d048e)))) (q (q (q (w 0x15c3674a0190c6 0x281603b83329407 0x13ea503c56f0c09 0x200c30a4945928a) (w 0x13cc27b4a098b52 0x3cc3674a0b8a5a 0x283e1a18436941b 0x6fc48b4a1188ce)) (q (w 0x285607384269427 0x10ba50bc5730bfd 0x11742dc4a198826 0x11844764a1b8a72) (w 0x28762308a0e91db 0x22ea229c4531081 0x414506484185e6 0xba44d783229177))) (q (q (w 0x123419c842a935f 0x109a19cc67f0c46 0x10a223dc47708f6 0x2836193832b01ce) (w 0x168a50fc4f30b61 0x14e42da4a218b7a 0x289612681649447 0x10d2475c10711d5)) (q (w 0x67414e4a278686 0x15f41ad85189453 0x28b605581649457 0x4ba14fc193053d) (w 0x9843cf4a2f88d2 0x28ce22f812e9463 0x1392483c4c3120d 0x13cc4dd4a3587f2))))) (q (q (q (q (w 0xcac1948442946f 0x7400983249473 0x28f6244899e9477 0x28f651e84a30f15) (w 0x67a51fc41310dd 0xd0c39c4a418446 0x290e2658a2c8e73 0xe2a522c4cd0c25)) (q (w 0x195c0c34a4786be 0x292e2e388669493 0x17c2526c34309fd 0xc40974a4f8ac6) (w 0x16d2018c0f902b2 0x21c0964a5188ba 0x294e12f8320810f 0x16d252ac43f0f1d))) (q (q (w 0xfb42c34a578a5a 0x296e1a184f694b3 0xc9c195897b025d 0x297623784e692f7) (w 0xd8c27981b70a39 0x298603b812e94bf 0x20c2531c0db10dd 0x1e2a532c4c708ae)) (q (w 0x128c50e4a6781fa 0x36c2148a6694d3 0x29ae1ff84e494cf 0x29b61ff833f070d) (w 0x283a537c56f12b9 0x217c00c4a718206 0x105c218485f9026 0x1e6400c8a3a94e7)))) (q (q (q (w 0xd84536885e9477 0x8a42b5485f80ee 0x29d620b886e94db 0x139253bc4f309f5) (w 0xbdc0aa4a798996 0xcb41958a2094f7 0x10bc2d385ec9443 0x22c253ec3c1078a)) (q (w 0x129c27248b185d2 0x2a06113856a94ff 0x164a541c497090d 0xb9c1444a8584c2) (w 0x29c62348a70950f 0x232644488c9040d 0x112a50cc3431431 0xab2544c41909a2))) (q (q (w 0x6840e64a8b85fa 0x2a3e20c844a951b 0x104c548c0fd0865 0x13ec52084f69527) (w 0x23c454ac5ab1483 0x20c03b832504fa 0x23c615882b50252 0x23c44bd8a910f15)) (q (w 0x2a54080812e952f 0x23c44bd878b152e 0x4c2478c2b1056a 0x23c4195832714ce) (w 0x299e0da81e691e3 0x4d2078c0f114e9 0x24741924a9780ee 0x25ec041837710be)))))))) (q (q (q (q (q (q (q (w 0x154c2ca485f8f32 0x2a4c3c5497b8be2 0xab242fc8f110be 0x2a442d78a93861e) (w 0x142c0d0856f0f56 0x14bc3cf87930a1e 0x23c4291832d0652 0x4bc1c084e49523)) (q (w 0x10fc24480db0966 0x2a443c589eb0852 0xcac194885f0f1e 0x44a1c0c8f1064e) (w 0x241cb84bb0c8a 0x110c21f839b0016 0xe0623783808c8b 0x168c42fc26d0559))) (q (q (w 0xcb419582fd0bf2 0x23c6250842e8bf3 0x28024f5c1b50551 0x1392500c05500ae) (w 0xd0c1c04a918966 0x28ec2678a549533 0x17b425983ed078e 0xcac19489650c1e)) (q (w 0x23fa267c5c70702 0x4b2307c4730a72 0x36c1c0813106fe 0x1e2c193832b0852) (w 0x1314306437f9532 0xcb4194898c91ff 0x168c166831c931b 0x60414282870c56)))) (q (q (q (w 0x1e5c39981ab0392 0xad43af832d0012 0xac43ba83270852 0xcac54c878b06fe) (w 0x15842c842cd8cbe 0x263416681ed0aea 0xad43af82610726 0xbe418342cd86fe)) (q (w 0x1eac30b8833099e 0x1aec36d879f059a 0x1cdc3d384910d6a 0x12241cd83930f32) (w 0x1e2c1958327084a 0xf0451d42cd9532 0x253c48384e50832 0xe0422d8947098a))) (q (q (w 0xe04322878e8703 0x122408b83290f56 0x1e2c1958327084a 0x198c0d543819532) (w 0x22c433781c90783 0xc0417f898d050a 0xc741c08a210b7a 0x243cb873304c2)) (q (w 0xc9c21482b50ebe 0xb9c1958a990f16 0xdfc1588775059a 0xb3442f8a20899f) (w 0x28c40e4464585fa 0xad43af86450342 0x10a41668a21050a 0xdfc1588775064e))))) (q (q (q (q (w 0x19161958a990f16 0xc74128825713e9 0x16f413785dd0c8a 0xe4c3cb87331442) (w 0xb3417382b50ebe 0x133c1bf82b10eea 0x8840cf42cd8702 0xb34295879e8703)) (q (w 0xae415a87a30ebe 0x11843c542cd86fe 0xb3438a8a0d06ff 0x17dc47087aa8727) (w 0x133e2b684b30b76 0x26ac18f82c71351 0x17de00587970e66 0x95c19085f90605))) (q (q (w 0x19e43328685034e 0x242fb81ef0ce2 0x2611a81a10016 0x464005c42906fd) (w 0x143c26785a30012 0xc9c19583290a16 0x261668715065a 0x64c44680db0015)) (q (w 0x24294875f055e 0xcac1948443087e 0xe4c3ba878f064e 0x56404986f68013) (w 0xc8451e82f304be 0x1e2c42980db0232 0xc143af820708c2 0xab415782fd0616)))) (q (q (q (w 0xc9c3cc87370552 0x9d43c782cd0e2a 0x81a005c3930eea 0x4fc0a08325012e) (w 0x28f4176815502b2 0x1cdc3c5885301b6 0x11843c783270f32 0x1dd400581bb037e)) (q (w 0x110c00487930726 0x263c7832b0652 0x2e15781931119 0x2204bca8b0641) (w 0x74368400988ae 0xc963da80190026 0x1b42195c30912dd 0x161a1bfc0ed01f2))) (q (q (w 0x9dc14b43938482 0x11dc1ce42778326 0xfc0cf44cf877e 0x143c11a81a68bef) (w 0x13cc3ca42358a16 0x19161fd89588bf3 0x19e610382f113ad 0x1b6e07080e90c61)) (q (w 0x4c00c801d0dd5 0xb9c2b046f78e42 0xc2c18288c88e67 0x169c30b891e8e6f) (w 0xfe41ff80188f2f 0x16ac2d3829490bf 0x232618388dc852b 0x89c46ec2d1040d)))))) (q (q (q (q (q (w 0x277a483c5ef0bda 0xa2a48fc7db0026 0xbac2ef47778eee 0x234234813692b3) (w 0x9c40178624826f 0x1896211828b051e 0x17e24b7c45b089d 0x127c41645f98a62)) (q (w 0xefc10989f4905b 0x178a4d4c5df0bba 0xfbc2c249d78426 0x275c1444585849a) (w 0x5cc54349d785d6 0xae409849df82de 0x1cba4fac47301b6 0x6644ea49df93be))) (q (q (w 0x2886159890e93ab 0x28c63a3816d05d9 0x275251ec2b30486 0x28f414b874702da) (w 0x232c159824304ea 0x5c42b7850c8487 0x122443b48cb82ea 0x25cc130874c93ab)) (q (w 0x25ca52ac523147b 0x14f4395497384c2 0x28c414b4a5594aa 0x78a14bc2af04ea) (w 0x6b41558a31847e 0x64c1578a55052e 0x24960dd8924852f 0x28f452ac52b0e99)))) (q (q (q (w 0x90c543c751147b 0x1cea121c2970e56 0x20ac2204297947e 0x25ce29589729057) (w 0x4c00c801d0d91 0x2a6629d85b6947f 0x21ba54dc1991199 0x114254ec41308aa)) (q (w 0x177254fc6150b4e 0x115c2254aa18abe 0x2a961f680189547 0x21be07e846910dd) (w 0x277a553c0750259 0x126c51f49df8486 0xe3a51fc747095a 0xadc2dc4aa9878a))) (q (q (w 0x90c46b872e9557 0x235624488d4955b 0xad4557c46f11f5 0x18452a81ca9563) (w 0x1cac096816f02e2 0x1caa0b8c751155e 0x1c340b882b5150e 0x5cc1464171955a)) (q (w 0x2956121872f02de 0x2a620b8c17101b6 0x27d43864a87856e 0x5bc0b988d7051a) (w 0x5c60b882430e5e 0x5c439d861b1155 0x27d629c89df0eaa 0x244254cc2dd0511))))) (q (q (q (q (w 0xf8c276491184ce 0x5c409b873a87c7 0x1c3415a8a5501b6 0x4dc51e872a826f) (w 0x212a09bc9f50ea2 0x1cec51ec40708c2 0x2ace4ef875502e2 0x17e43a185251195)) (q (w 0xd3c3a689730e56 0x295406d8ab3087e 0x1bba465c9f50ea2 0x81c132830b1292) (w 0x1fd419082290e9a 0x1d1c0b685bb0bf6 0x12bc0aa814102b2 0xa2416e8a5501b6))) (q (q (w 0x5cc0b782430e5e 0x28f42d1474d8966 0x5c439d81750e9a 0x5cc06d89df0eaa) (w 0x5920bac8cb14aa 0x81c050874d8616 0x1bbc04880930d92 0x232c259817502d2)) (q (w 0x5640aa813f0282 0x36c257828905ba 0x1d1c0b6817314aa 0x1cec4ef875502de) (w 0x4dc121872f02e2 0x128454c88328143 0x5c439d816f02e6 0x90c39789df0eaa)))) (q (q (q (w 0x24e2050c0a10eb2 0x278451f413784f6 0x20c1c5416d8862 0x10645524171868e) (w 0x2504413844f109e 0x14640b889fd0d92 0x1cfc3a384f306be 0x12c42f641718142)) (q (w 0x1b2646b873a82eb 0x17e2229c4af08a5 0x1b2438646ef86be 0x28439f845f08aa) (w 0x23ea364c2430e5e 0x5b23a3c6c9056a 0x2ab439d84130d92 0x1d1c38680a10e7e))) (q (q (w 0x26220b6ca5501b6 0x5c43a14747880a 0x27d43a885230a52 0x5c60b6872b0d92) (w 0x26b403086c9025d 0x5b4395828d01b6 0x5bc121872f02e6 0x1c34556829682db)) (q (w 0x5cc14680db02da 0x1b24050873f02de 0x298a0b6c2430e5e 0x2ab439d8a550826) (w 0x1b240b681710e1a 0x1c52050c0a10e7e 0xcb4354416d859a 0x5c619686a282df))))))) (q (q (q (q (q (q (w 0x13c20b9c32d0d4d 0xf345364243865a 0xb36506816c852f 0x3c2196c4551431) (w 0xf0c53e40f188d2 0x133e2a184ce879b 0x1d82278c2b5154d 0x150c4bc46a388c2)) (q (w 0x1aa60b48a528d4f 0x1ff2364c2110e65 0x1cc379470d891a 0x1e43d247159176) (w 0x28430f472b8ede 0x1cbe30b88808c3f 0x21122dbc2b70b6d 0x13b2399c5c9093a))) (q (q (w 0x23e43f9473b880a 0x79a39fc7870e4e 0x220a3a1c0750366 0x1fec21f810f06a2) (w 0x1b0425d47518142 0x122c21247558cfe 0x18c430f8759873a 0x22d421247618142)) (q (w 0xb444247fd891a 0x28421384250bbe 0x188431f80ea904f 0x82c0c4484f8142) (w 0x220e2bf86149103 0x139a442c54d1231 0x12a42f843e387c6 0x232e2cc8a16916b)))) (q (q (q (w 0x235e1fc84c909d1 0x195c3138067030d 0xba42ef48fb8142 0x96e0b4825a9233) (w 0x554124822511b9 0x8960b0815f02a6 0x17fa124c35f1235 0xd5a46ec5c3096a)) (q (w 0x262c27249738d3e 0x12d425b883e92f3 0x9bc400498b8142 0x100c1fe80129003) (w 0x269e30b89a6935b 0x21a628c880310d1 0x1e324efc5ab0869 0x284310478d8142))) (q (q (w 0x36050800c8c43 0x18c2311c0a10c45 0x28431346318142 0x18b6050862c8c4f) (w 0x19d2339c0a10ce5 0x28433746758142 0x18ae050862a8cdf 0x7da335c0a10cd5)) (q (w 0x2844bb41f78142 0x20fe050883e92ef 0x27324d5c0a11355 0x28419c49cd8142) (w 0x189605086248673 0x26a23bbc0a10eed 0x28436d49a98142 0x1b6e00c86ce8143))))) (q (q (q (q (w 0x278603a81b303d1 0x1e924fac68f0675 0x1c9a4fec0ed01f2 0x1a0435d4a0d856a) (w 0x28662978a36942f 0x146a51ec62d0ce5 0x28fe27981b50a62 0x18d603886210c69)) (q (w 0x294e0c3862d0cb5 0x29563378663034d 0x1432531c4b70c09 0x106c2254a6d8b3e) (w 0x2a662d485ec94fb 0x2a96114822702b1 0x123a45cc1791171 0x294a553c67d0d6a))) (q (q (w 0x2ab6144828b0056 0x15cc2ff83d50b1d 0x20d631188349567 0x444012820b0eed) (w 0x2ad60908127051e 0x22da4e9c1f713a5 0xda428e48b7855e 0x31c4274ab7836e)) (q (w 0x2aee118857a9573 0x40455ec469086d 0x6d42904101868a 0x2afe2978a5a868b) (w 0x1ed4560c54f0a96 0x2b1629587da9587 0x2b1e352869906ad 0x296a564c56f0b25)))) (q (q (q (w 0x48a52dc54f0a96 0x1ab41fb4acb81ce 0x27664ec85108d5b 0x2282566c54d1489) (w 0x203c46e8425005a 0x15bc3cc85410812 0x2b3c22b89d0959f 0xf5427584e90912)) (q (w 0x17fc2aa83f30966 0x15bc2de89530b26 0xeac1d28acd0fce 0x1dac3ed8527075e) (w 0xd0c27e43ab8f6a 0x13aa1d7c54f0a96 0x12cc1f98acd88c2 0x2b462ab883e959f))) (q (q (w 0x296e3da853d14b5 0x1f8a4b9c63112e5 0x153c4af47f58fea 0x17dc27b495f8a9a) (w 0x152c0ff8ad389f2 0x10442d14ad58a9e 0x2b5e07c812c8823 0x2b6607780ff0d11)) (q (w 0x59256dc05b02c9 0x7fc1354add80b2 0x152c44c4adf8406 0x218c22548998a9e) (w 0x2b8e2a68a3e95c3 0xd162a7854d0689 0x234572c46f0269 0x2ba644c878095cf)))))) (q (q (q (q (q (w 0x1fd2575c2b50555 0x152c2a882dd05ce 0x13dc46a85f08feb 0x1fd43f187b50812) (w 0x152c2a882dd05ce 0x9b415248d58a9e 0x13e40bf81dd0512 0x2354576c31d05fa)) (q (w 0x2356127854f0a96 0x93c2a7854b15d9 0x1c8422f813295db 0x122421580db01ce) (w 0x17c40ee81df066e 0x1f8c3da84f909ee 0x2bb416e82e70fea 0x152c2a888d50f86))) (q (q (w 0x15444f641338a9e 0x9d415241dd8a9a 0x4ce0998ae883bf 0x1fd62a6855111fd) (w 0x235607d82b10261 0x17a47fc4c714f9 0xc8a4f6c073013e 0x4cc1354ae98422)) (q (w 0x9aa099c20303fe 0x80e10181ff0386 0x4cc101853d0ed5 0x80e07686888267) (w 0x2912135c4cd0c29 0x20d2522c54d05fa 0x75c0e84aed81c2 0x4ce099854f0a96)))) (q (q (q (w 0x1f6a0e8c343070d 0x4cc56f41d78a4a 0x2b7e0bf82888267 0x177256ac2b715a9) (w 0xacc56a4aef8b7a 0x16e623685b895ab 0x5fc1474ad595aa 0x2bce17e8a6e95e3)) (q (w 0x80a56ac53915a9 0x13f2101c13110f2 0xec0cf4af582fe 0x2be6245840a95ef) (w 0x72a57dc62b0da9 0x12dc1ce4afd8a12 0x2c06073886495ff 0x13f41d783370f6a))) (q (q (w 0xb7417b8781033e 0x152c2a881ff116a 0x27221d7c7210a9e 0x26241d74b0385fe) (w 0x5a438184050266 0x115c48143af8e42 0xf4c465843e9207 0x154417b88b49197)) (q (w 0x154445a49898a96 0x2c1619182dd0a96 0x1f6c3b58261075e 0xe742458ac2875f) (w 0x19d42ef85dd077e 0x17fc18083150ae6 0x1e642a089b90ff2 0x2b0e3ed85bd1162))))) (q (q (q (q (w 0xb844c58a190f85 0x15542ba85fd063a 0x15042a685950b26 0x16f445882610f32) (w 0x2b543ef87db0a56 0x162e2c5895c960f 0x122443b85db062a 0x12cc58383f309d2)) (q (w 0x2b0e3ed85bd1586 0xfcc17e8acd0755 0x244c40f8a6f0966 0x1f7c56187cf0ade) (w 0x1f6c3b5826115aa 0x3240904ac38b7a 0x2b362a089ab019a 0x5cc2d184070b61))) (q (q (w 0xeaa0b9c54f0aa2 0x15bc489881f159e 0x19d413a8acd02e6 0xb9c17e83010f02) (w 0x2b0c1918321137a 0x1f8c30e85bd1162 0x17d42a08261075e 0x1f7c3ed876b0e42)) (q (w 0x1b41fb417395aa 0xf542b985928757 0x101e20284e4875f 0xc724dec9890f01) (w 0xc3c1354ac384c2 0x1f9c566c54d0aa2 0x9aa0b9c173159f 0x1f9c17e854d0aa2)))) (q (q (q (w 0x16fc23b85da84d7 0x1fec08c880e960f 0x43c08886309613 0x170417185dc9617) (w 0x2b8e57187ce961b 0x5cc3ed85930ade 0x1f3c1a78344961f 0x103c4898b11887e)) (q (w 0x2c4e0b987db0b86 0x1ab63cc85410d59 0x2b8e1dc895315c5 0x5a458788cb0d5a) (w 0x1c8458981730fb6 0x2c5651f87ce8d5b 0x20fa58bc2e51379 0x2c3c4658b1715c6))) (q (q (w 0x150458986ad0646 0xc040b987db0f32 0x257c3e746ad85fe 0x2b8e291852512bf) (w 0x1f6c56a87df0d5a 0x185c52246ad82e6 0x1ab635687e7148b 0x18143ff856f1621)) (q (w 0x1ab456781730fb6 0x15bc58a46ad8fc6 0x30c1f985931627 0x27c344807d0122) (w 0x5840b28703027e 0x1f6c099854d02d2 0x7743f384c702e6 0xee42b041338e42))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c0998b049633 0x2b8c3ef413385fa 0x2b8e0b987db15aa 0xb7445a41338266) (w 0x154458dc31d160b 0x1ab43e181330a96 0x295428646ad8fc6 0x244c41585970222)) (q (w 0xbfc58a8b1d8ade 0x70c3ed85410a9a 0x2c7e571872102e6 0x2c42590ca450fce) (w 0x15044dc87ff163a 0x5cc57181c30fb6 0x9545908acf0e42 0x2b8e3f187db04ba))) (q (q (w 0x23ea588c2af0fed 0xa2c147802704e2 0x1e640738b01024e 0x1e0447b87b50e42) (w 0xbfc33784c71622 0xc5c1898a450fce 0x9740b9854105fa 0x181247dc7db04aa)) (q (w 0x1f6c0b9854d1626 0x1fd630b87f4948b 0x1fd43f388fb1489 0x2916106883e91f7) (w 0x1ab457188fb0f85 0x22c458f46ad8fc6 0x9ac3ed85bd0602 0x1fe4567426b8d5a)))) (q (q (q (w 0x9ae356826b11f7 0x5cc2a689131629 0x7743f385bd0fb6 0x1ab413587c305fa) (w 0x77447d86ac83bb 0x9ae0c984fc83bb 0x1ab6174825d0639 0x148c29289bb0f9d)) (q (w 0x2b543ef854f0a9a 0x26ee19b885291f7 0x26f252dca5b02e5 0x1aec2484ae381ce) (w 0x2c7625b8b138d02 0x2c7e0ee87990a82 0x15342a886170c19 0x203c1dd8b1e8c1b))) (q (q (w 0x12d43908ae310a6 0x12cc3f1860d0fce 0xedc2c94b1f83ba 0x1e642a08317154e) (w 0xefc2c74b218fb6 0xc8c12e898b076e 0x17f418082ff1642 0x12dc3ed87990a82)) (q (w 0x1392590c1dd096a 0x164c1f98b2388c2 0x77425987db062e 0x10c3514b258942) (w 0x38c06e8627164f 0x15043a58ab501b6 0x152c2f882dd0f32 0x19bc4de85510942))))) (q (q (q (q (w 0xbfc592832304ba 0x1f6c2a085fd0602 0x12cc30687e70e42 0x152c2f882dd03ba) (w 0x2c9a4dec5510942 0x9bc167474b8e96 0x1934337813b0b8a 0x38c06e874b0c4e)) (q (w 0x12d43cc854101b6 0x152c2f882dd03ba 0x26243c085510942 0x201c58a413b8e42) (w 0x1e0409d828b0b36 0xc7412e82551312 0x12842f882dd137a 0x18343f38b1f0f6a))) (q (q (w 0x1f6c2a5854d0aa2 0x1f8c0ee84b302e6 0x18361dd8b128277 0x2c023a5c3170265) (w 0xefc1dd85950632 0x95433949bd876e 0x15cc1d789c904ba 0x124435a86bd0cfa)) (q (w 0x1f6c3cc8541137a 0x1e0457181dd08f6 0xebe3f187211312 0x15cc58783b5107d) (w 0x2c5c18c82df0aea 0x16842cc828b0c02 0x1e041d784270856 0x1f6c3cc85411312)))) (q (q (q (w 0x1d2c57181dd08f6 0x1c843f187f50fce 0xa3c0178776875f 0xc4c12e878110ca) (w 0xbf409983011622 0x5cc3ed87990a82 0x1f8c57187f50fce 0x2c1418f41338e42)) (q (w 0x1142a585510266 0x1f8c5718121024e 0x4ec3e183af0e42 0x4cc47b87b48267) (w 0x774259813b0f86 0x153c2a584fc8267 0x39c42987c28277 0x1e0447d87b5066e))) (q (q (w 0x1f3c44c8ac109ee 0x4cc1d7c5230a4a 0x2b543ef854f0a96 0x4ce0b987db0e42) (w 0xd3c1a983450f9d 0x37c07288db0c62 0x5cc39087990232 0x10ae20284e8868b)) (q (w 0xe741a2880f0912 0x16f425b84b50ffa 0x1c0c56687e70c3a 0x12cc3cc854102d2) (w 0x4cc39085d503ba 0xd163e1840915aa 0x5cc2ccc0db0015 0x102c19b826a8e07)))))) (q (q (q (q (q (w 0x5cc2a7854b08ee 0x1c0c3c0426b83ba 0x2b3425b87e68e07 0x44401386270d4a) (w 0x484093848d021e 0xd143818853101e 0x7743cc854104d6 0x1e0409987210f86)) (q (w 0x1c0e1db859484d7 0x2a9a135c26b14b5 0x12d443b85dd0aaa 0x2b343f385bd096e) (w 0x7743cc8541068a 0x4cc17387db0f86 0xedc2c7434584d6 0x21da3a5c5550bb6))) (q (q (w 0x1f9a3bbc1331642 0xbf407387770c2a 0xc8c18f8255156a 0x15042a6855105ce) (w 0x1f0c0ee84b30f32 0x9ac3ed81330e42 0x2bcc3e7426b868a 0x2b344f58b110fce)) (q (w 0x5cc3ed82af04ea 0x115c27343458266 0x187443b84890eef 0x17540ee84b305ce) (w 0x17d41a2878104d6 0x4ce5678ad50266 0x77618082ff0ce5 0x153c2a583af0265)))) (q (q (q (w 0x1f7c3ed81730e42 0x2b64098413395aa 0x4cc158846f152e 0x9ae494880682e7) (w 0x4c21a2c4090ff9 0x11bc09943af88de 0x1844ad812e8e43 0x154415681a1039a)) (q (w 0x9f413081330a9e 0xec01e813a8fcf 0xcc01a813a8feb 0x4ee34487f5025e) (w 0xad43b587210fce 0x52c45a47e78266 0x16c02b815d025e 0x15342a881bf0a42))) (q (q (w 0x1536099854f0a96 0x12cc24888cb142d 0x1ed4204880f12f2 0x36c1f987990a82) (w 0xee4530813301fa 0x15bc4a988dd0b26 0x1f9c390854d0f9e 0x1f8c3ed826105fa)) (q (w 0x2c6c09982b50ed6 0xad43b587db04c2 0x1f8c099854b0aa2 0x4cc39082028a9b) (w 0x80c3908a968407 0x23fa101c54d0266 0x4ea2a6c13308b6 0x25ba09dc13308b6))))) (q (q (q (q (w 0x4cc17e84c715b6 0x9842a6813b1636 0x152c2a882b50ed6 0x354414413b8266) (w 0x21e40988a010d12 0x4cc22d813b026a 0x1f8c10187c30fb6 0x2bc04e81588277)) (q (w 0x5ac23280fd0062 0x15cc1ce848b0f6a 0x262c33a864f0bfe 0xc7418082ff03ba) (w 0x15041d281ff0646 0x12242de81170f32 0xbfc4c542038266 0x9542c685ff0c02))) (q (q (w 0x1e642a088b10406 0x16f42ee8877077e 0xbec3c082e70fb6 0x5cc0ff82050baa) (w 0x187427341ff8276 0x7fc3e1845b098e 0x12242ea85f50266 0x5cc3c082e710ee)) (q (w 0xe72099c13b15aa 0xdbc27f413b87b6 0x4cc567417386ee 0x2b5456287de8267) (w 0x75c3ef41ff8266 0x1dac4af813315aa 0x4ce099852303fe 0x244c0ebc5970a19)))) (q (q (q (w 0x20456b41ff8ade 0x816524866e8407 0xbee11982390a19 0x48a1bbc3db0ec1) (w 0x7321d2c0670222 0xd5c024854180a2 0xf741ea85928a97 0x153e0b4893c8a9b)) (q (w 0x10fc2a8c04f1571 0x1a260b684090ff6 0x4fc2e8830505b5 0x1b3c1768207003a) (w 0x9d404f80a3014a 0x269a2e8c1330e5a 0xf642214721899a 0x25923c0c7fb0ed7))) (q (q (w 0x84433947998c2e 0x73c3168233058a 0x4441908323039a 0x6223dac1190236) (w 0x7340e4811f15d2 0x1f3e30f84248f87 0x207c2c883b9099e 0x18c432d87c30a12)) (q (w 0x110c2a683530c5a 0x39420487b50ff6 0x1f6e130897101be 0x2c2c31883530885) (w 0x1c342aa85948fbf 0xcec23b840a8e1b 0x236a205c695073a 0x6941a981cd008a))))))) (q (q (q (q (q (q (w 0x16412281c0834b 0x2a4c18787e382ca 0x1fd60ee8a628fcf 0x19ec16582c70639) (w 0x7d433885a28ffb 0x4643c048998a92 0x122c16586a5063e 0x17044d882e10b46)) (q (w 0x102431686270ce6 0x1d623c0c0df01ca 0x1f9a3acc6950676 0xf6c49747e7899a) (w 0x23fe25b843f11f7 0x12424adc16900e1 0x10fc585847b0d7e 0x10a41dd83270886))) (q (q (w 0x12424afc409084e 0x19c2a0496f8732 0x150658586310886 0x22624bccabb1391) (w 0x25e433748998a8e 0x16fc2ef46e38dc6 0x129c0ac49798916 0x50c36780910026)) (q (w 0x5940b080a5027e 0x1dcc05a84cd0de6 0x23c0ee81bf046e 0xb1417482ad0ce6) (w 0xc8419182fd05ba 0x19ea11bc1330ed2 0x8b40d542cb8596 0x19f24c4c1cb039e)))) (q (q (q (w 0x12444af86b507b2 0x109c21483bb08f6 0x1440e5495f8812 0x4440338443134f) (w 0x280635a8490937b 0x285e0c481ef0cf5 0x444524c10f0c3d 0xeec21f8a5b8652)) (q (w 0x17c42dd85fe94c7 0x9d454987ec956b 0x98418b86051577 0x72c0e781a10a12) (w 0x187c013802f136a 0x25bc1ab4ac18652 0x198433386ab0d3a 0x298c013802f1312))) (q (q (w 0x102421f85d51582 0x2b061dd8111021e 0x1b54550c5c11541 0x2b16245867d107e) (w 0x2b363f982751525 0xc5c3028995158a 0x68c284826104ae 0x72c0e783190342)) (q (w 0x187c013802f136a 0x2b3e1dd832906a2 0x124456ac5c10bb9 0x157c1ab866b0732) (w 0x1aac35b869d1132 0x199c332826104ae 0x73c18c822d0cc2 0xbc4da81cb1312))))) (q (q (q (q (w 0x2b045678a63004e 0xa0421384290776 0x4440878409087e 0x7b40d546ab8ff6) (w 0x26244408189039a 0x26e44e687b49583 0x2b3e08781110c5a 0x7b410883030635)) (q (w 0xc6e440818903de 0xc6c0e581a11575 0x226456087db159e 0x3433086850cb6) (w 0x46408d86230c5a 0x43c14086ab01ca 0x10fc19487fb0222 0xc9c30f431b8812))) (q (q (w 0x268433e46ab821e 0x98418b8abb096e 0x26862ea84910d6a 0xb1c4e485050b45) (w 0x19f45628a008a0b 0x18ac06582ce9403 0x17742af86d50c96 0x142c566859f0b2e)) (q (w 0x265450083dd096e 0xc641308257062e 0x8b40d0843d1342 0xbc0e781cb064e) (w 0xeec35589b5004e 0x109c214847b074a 0x2aea065c31b0812 0x226433f84b704c2)))) (q (q (q (w 0x32c4c486610cca 0x72c0d0810f064e 0x1aac013802f039e 0x11ec1d284270776) (w 0x102421482810636 0xfdc2c787d88197 0x150c2a2868f0d62 0x1ac03688a10676)) (q (w 0x32c221812307b2 0x10a423d83270776 0x32e18d8409084e 0x95c167c2e11541) (w 0x12443ed87b5139a 0x226431086b50dba 0x196c5608409001a 0x37c31186610c5a))) (q (q (w 0x11dc140811101ca 0x141418f46b18236 0x27340e582ff0b8a 0x141625d87b51102) (w 0xc6c23b86b10722 0x3444c86c10232 0x18b432d8ac10812 0x46c06f86230cc2)) (q (w 0xa0408880cb01ca 0x268608886aa8d63 0x226436081190a09 0x18b432d8ac1001a) (w 0x44408d86230cc2 0x26841c883950502 0xc6c20486b1084a 0x141606580df01ca)))))) (q (q (q (q (q (w 0x28ec30e814314f5 0x139c27283ff07f2 0x262d985f50012 0x140432a86651581) (w 0x12ec3f386c10d8a 0x12cc14080090f56 0x122413a839b072e 0x44408d8505133e)) (q (w 0x32c07280db0636 0x18c444089bc8013 0x26f21cbc65d0a82 0x226432c800d0312) (w 0x142430041f183e2 0xc5c0e5839b8b8a 0x141632d8881139a 0x168c10885fb0639))) (q (q (w 0x73c3fe85070312 0x25cc32d8505039a 0x1b8a282c3d90c5a 0x220418b82610cae) (w 0x26f42a5820b04a2 0xf64092850506a6 0x7c41cb869f0886 0x140c16385a28a0b)) (q (w 0x7742e289c9063e 0x168a2a0c257139a 0x1f0c3fe85fb0a0e 0x25cc32d85410642) (w 0x1414033811f0c5a 0x12ec1ca840a8a83 0x110c1ec85408bf7 0x39406f8a3903e2)))) (q (q (q (w 0xf640f885fb0812 0x28e41cb86cb0886 0x7c620480e501be 0xa0406580090636) (w 0x72c44081cc8013 0xc6e1dd861e8197 0x622a0c111021e 0x22ec38a809f112a)) (q (w 0x1b6a2fdc1330de6 0x5540ac813f012a 0x101426084cb0bf6 0x2ea2fdc1330de6) (w 0x1c5404f815f0292 0x1d320a4c6f31176 0x50404a82070ba2 0xa740aa81590332))) (q (q (w 0x10142fd81490d63 0x9c09381690de6 0x1dc417b85410042 0x9d4244872d0ebe) (w 0x140c2bd45418266 0x1b8413988b10b46 0x8e419c839d107e 0x122c49787f907b6)) (q (w 0xa044dc85410b7a 0x10a41dd87690ebe 0x43c204843f084e 0xce600487fb0222) (w 0x22ec1768a290d9d 0x5840df81bb027e 0xc3c54984cd0fce 0x9d439683390ee6))))) (q (q (q (q (w 0x187a19cc1330012 0x1d7c30f4541804e 0x102421384290776 0x15ee0048111021e) (w 0x4cc13a872d0d61 0xbb418589488bf7 0x1bcc20281490bf6 0x84013812702d2)) (q (w 0x1224214872d0af6 0xce42598409084e 0x22820a4c1330012 0x110c09183d9004e) (w 0x1ac601381268af7 0xce423d81490af5 0x10a41dd87690ebe 0x5260048409084e))) (q (q (w 0xeec3fd847b0af5 0xce620484270852 0x1b6e3b989930ed9 0xef44b985010fce) (w 0x1d7c19d8391076a 0x102421f869504ea 0x1db448989728dc3 0x1d7c248839908f2)) (q (w 0x1b8c1bb892e8dc7 0xdde3b4875f0812 0x1b8e12787470d9d 0x14bc11b813f10d2) (w 0x6fc0b0877109e6 0x2a4c26687210fce 0x18b41bb8773061e 0x1d7c310863b04ea)))) (q (q (q (w 0xdde204843f069e 0x25cc3b887210db5 0xe4424683b7077e 0x102421f875f06ee) (w 0x36c20486e1084a 0x17ec04e43778d7e 0xa740ac819d0332 0x1dc425485fb85ee)) (q (w 0xecc1de84bb114a 0x12cc13a8391072a 0x36c211861f0db7 0xf22370c75f0d96) (w 0x6fc11b813f0dc6 0x2a4c3f3816102ca 0xf4425b8773061e 0x1da43af840b0922))) (q (q (w 0x8de23b84b30d7e 0xecc24685fb0ee1 0x1b842128489046e 0x36c20483770966) (w 0x188431d82750c5a 0x46408d8b0b0ebe 0x37c072875f0222 0x192208dc0090292)) (q (w 0x13dc27d82c30376 0x13cc29782730a3a 0x11f412187670b46 0x102c450868b06a6) (w 0x1d7c204833b0c3e 0xf641a7872d0ed2 0x8de1408133066e 0x81c2e881450d9d)))))))) (q (q (q (q (q (q (q (w 0x1bcc0dd8223033a 0x5a428e84f709f6 0x1d9c09284f30a5e 0x188c3ef80430092) (w 0x1d7c36d86c10d96 0x110c1a784b30e5a 0x8dc09983b3066e 0x108c20484430ff6)) (q (w 0x52406f80e501b6 0x13a20a2c0090236 0x1bcc11bc4050c3a 0x49425d81690bea) (w 0x18c424880490baa 0x1a041ce86b50d8a 0x1da43af85b30cfa 0x122422183d90966))) (q (q (w 0xff41f8427388ee 0x81c2b680a70032 0x50404e858f0d9e 0x5643b68143027e) (w 0x268c0ce819902aa 0xedc1df877105ee 0x122413983b3091a 0x36c3968145084a)) (q (w 0x12cc0a480df01ca 0x46c221834f0ff6 0x2609980090812 0x27ca053c8230f11) (w 0x1fea08dc5430a92 0x1024213842914c6 0x1e1c3908788828b 0xc6414787828293)))) (q (q (q (w 0xbc4da81cf04c2 0x10242148145004e 0x9ce1308782828b 0x3943bf82c38f6a) (w 0x1fec087814501ce 0x24204843f0652 0x26dc1ed883e828b 0x20fa1bbc329125e)) (q (w 0x1aac2bd45d186a2 0x15ee19383a50efe 0x15242a382710b45 0x17ee09183390a82) (w 0x704202807f1301 0x1641e485170df2 0x9f430a8165048e 0x29c18788210b52))) (q (q (w 0xe741e884b70f12 0x145e3bf84b31616 0x17ec19383a51491 0xc9c23d83a50af6) (w 0x102421384290776 0x2c2c57f81488af7 0x242bd45fb8efe 0x18b433d457b828a)) (q (w 0x1dfc3ba82c28c77 0xd5c3ed87828587 0x1a7c0a4850500ce 0x110c1ec8775072e) (w 0x102407380df0586 0x16f41a2839c8587 0x1ed2282c4b5096e 0x24642af81f104c2))))) (q (q (q (q (w 0xe5423b847d160e 0x37c07383970dbe 0xd1c19741f18812 0x145c0bd827d00b2) (w 0x110c053882102ca 0x7c425d839107b2 0xb0436584b3061e 0xe5c16185050f12)) (q (w 0x1dd43bf840901be 0x242d98117028a 0x28020f8c57b01ce 0x98418c8789096e) (w 0x45c160882104ae 0x26d423d80050efe 0x68421383bb028a 0xbc0e581cf045a))) (q (q (w 0x2420480e50852 0x160f8806b0b66 0x73c0028319051d 0x1ac4da8429005e) (w 0x1620481f101ca 0x180c30284790275 0xb9c145413b83ba 0x1c84411877104da)) (q (w 0x4ee316813a828b 0x23420f8c3bb14b5 0xbc463828f062a 0x1dcc2a0812703e2) (w 0xeec3af82c1028a 0x1d7407384270852 0x4440878409087e 0x16cc08b80090ff6)))) (q (q (q (w 0x8e41bb41f1800a 0x256a161c92f0ff2 0x110c09181210092 0x12421bbc6391616) (w 0x1ad4017828f05ce 0x12dc1ce867d1616 0xb0419c81450ee6 0x10a41dd87690ebe)) (q (w 0x7c423d8409084e 0x24002875d01ce 0x292a004c5b3022e 0x1c4c39487270c2e) (w 0x7c623788d4828b 0x23741ab85030b45 0x12441cbc39908f2 0x1a3c34b86b90a2f))) (q (q (w 0x187c19d80cd0d16 0x10fc02783bb02da 0x1c8a2bdc7fb0812 0x9c01781cf04c2) (w 0x6aa340c57b0c93 0x84c33481c90a12 0xba41ed85dd073a 0x24bc2de81ed04ae)) (q (w 0x26e4340848b0586 0x10fc02783bb02da 0x14260a287fb0812 0xf4c1ed8a850e45) (w 0x122c324816d1142 0x10a41dd843f0a12 0x2b1a284c409084e 0x2284013802f15fa)))))) (q (q (q (q (q (w 0x1926245892f07b6 0x19a607d82b110a9 0x19b40d583970ba1 0x1a7433586610cde) (w 0x8b44dc8257139a 0x9c01781cf0396 0xeec0b6857b0006 0x1fec204843f009e)) (q (w 0x13c1dd816d0c92 0x15ee3fd8409087e 0xaa20f8c1f10291 0x18bc08945d18562) (w 0x168c34e816e8c93 0x19b61cc847906ae 0x7220f8c57b03e1 0xc0c0f682330312))) (q (q (w 0x17042eb89cd063a 0x1a0c121865d0b46 0x33434586950d26 0x228430f833b06a2) (w 0x2802340c04f0776 0x1a0e245883f05c2 0xb3e35b82cf0cd5 0x1a0c1a889890cc2)) (q (w 0x72c116825704c2 0xeec013802f039e 0x13c20486810d2f 0x11bc43846818916) (w 0x15ec34081f08d57 0x10fc213842902da 0x2428487fb0812 0x1426349833a83e3)))) (q (q (q (w 0x9844b8457b8cb6 0xb7415882988d03 0x1f6235cc0fb0d6f 0x7c60f886db8d02) (w 0x20fa09dc6310275 0x19ba370c3510346 0x19a43f043c18782 0x281a371c71f0efe)) (q (w 0x147238ac1ff12a2 0x2714153474d837e 0xac0e747b58b76 0xac439347c38046) (w 0x192632489cc8fb7 0x20d402780c70f86 0x240b689b71372 0x10fc02781f1018e))) (q (q (w 0x17423f3c7fb0812 0x19a40a245d184ea 0x6842e88722828b 0xac3e181cb04c2) (w 0x168a2e8c6890046 0x20d2344c5490a8e 0x1fec204843f009e 0xb42a847fd82da)) (q (w 0x10243fd8425087e 0xb94147455182da 0xc4c46848698302 0xbc146828f039e) (w 0x3a45764871804e 0x4ea46ac16d112b 0x10a443483bb10e2 0x21c610781ce8277))))) (q (q (q (q (w 0x13c4adc16d1069 0x15bc46e88a092e3 0xf6c589498186a2 0x268630186050b86) (w 0x26f64d0850903b9 0x20d24e2c5750c09 0x1ff24e4c04f01d2 0x10fa500c0e101d2)) (q (w 0x109c21483bb137a 0xb0a4dec9b70812 0xa2c4de848b05c6 0x60c0c087fd04e2) (w 0x10a41dd843f02da 0x4ea161c409084e 0x26dc161828d04e2 0x1fec21f804f02da))) (q (q (w 0x5b444a8409084e 0x1fec204843f009e 0x1a8209dc0090fce 0x23442ff82cb07b6) (w 0x180a161c9b70b36 0x20d22e2c5c5058a 0x1f9e027816d0306 0x25c40138649039d)) (q (w 0x13c3f3828d04de 0x109c18d84288c93 0x10fc32484288637 0x1fb2324c7fb0812) (w 0x19b428185911066 0xcdc24484fd0aa6 0x102423c85a309de 0x1fac36485908fcf)))) (q (q (q (w 0xcec28186930dba 0x11e42d187e70cda 0xb740bf83bb0812 0xcea23cc25105ce) (w 0xeec24886bb0d22 0x1a464fa866e8cdb 0xb7c173866d08f2 0xa3414581810776)) (q (w 0x10a4324800304e2 0x102421f804f084e 0x240f886db0ff6 0x94c337413b8276) (w 0x122c35241f184b2 0xe444b74259891a 0x192606389c888f3 0x2802336c43f02da))) (q (q (w 0x256a35dc13b0012 0x10fc02786c9818e 0x1bd236dc7fb0812 0x97c2e887130d56) (w 0x36c00486db0f86 0x1f3a09dc6bb0276 0x18c435f839108f2 0x1aae1de85e28ba3)) (q (w 0x1d3c2b2830712c9 0x1aee09985c70bda 0x15fc48f82f1149d 0x18540a183ef0b0a) (w 0x1d3c187816102ca 0x70236dc1330b8e 0xb7457847cf80b2 0x5941f786148fcf))))))) (q (q (q (q (q (q (w 0x1274258830f123e 0x1fac25985c70db6 0x269a24ec7ed0276 0x1140e546db8092) (w 0x1b6e36d8443009a 0x10a41dd87d91625 0x3a445047fd884e 0xc7c12f816a912b)) (q (w 0x60414381dd063a 0x247c2378a3492b7 0x1f6444a83b38766 0x10941d98b1292df) (w 0x12a4112814312de 0x12cc3ec87230e9e 0x12d425b87fd01b6 0x240b6849d0276))) (q (q (w 0xece3f581330812 0x12763f586bb0fd9 0x109c214847b0c19 0x1aee130854d0d02) (w 0x1ff61da83bd0b29 0xefc381496f9142 0x1c8439447039626 0x269e2548a5d12e3)) (q (w 0x13f44dec0370701 0x4bc04186d69393 0x4fc30f846f0086 0x185c394875b044a) (w 0x38407480db02da 0xe544d384a90266 0x1ff433f49a78966 0x5b44d384bb0d82)))) (q (q (q (w 0x1c0a3fec2610a9a 0x13da381c54d08ee 0x164415685530a2a 0x15b42c285a50b52) (w 0x1392309c6130c22 0x16544d3c3f308de 0x13f44b482ac93eb 0x2a12500c5a50b52)) (q (w 0x280430a856d134e 0xcdc13089f50aa6 0xab24d3c727061e 0x1b4c0d0807b1412) (w 0x4bc0308053039a 0x4fc30989a709c2 0x1c9c187816502c2 0x109419b87fd0fe6))) (q (q (w 0x12cc0b684090e06 0xc72029c0db04c2 0x17f41de86a705ca 0x9842a68a850b2a) (w 0x2844ad86da80f7 0xed41ce86a10ca2 0x14c21284b500f6 0x1a042a686bb0e06)) (q (w 0x240b6840904c2 0x2282029c3b30276 0x157a03dc4b7096a 0x1b541d9c39d0a9a) (w 0x1e34310863104a2 0x9c4147818310d2 0x94431544e18516 0x1342af81cd0daa))))) (q (q (q (q (w 0xf742218a85008a 0x138445083d907aa 0x60c2cd826f0bba 0x21a4147828b132a) (w 0x5ba270c5d505ce 0x1382309c33b0d26 0x109c214847b091a 0x187a270c40902da)) (q (w 0x166c21185e1077a 0x102414286db0506 0x17860b680e101d2 0x189c12c88350ed5) (w 0x38407484090db6 0x10944ca86bb82da 0x175414282830bc2 0xeca141c4e10812))) (q (q (w 0x25e44eb85e3077a 0x1a2417389b1139a 0x28431686df0812 0xa0c07080e902da) (w 0x178a142c4e10846 0x168c2e081f10abe 0x1a4c34782430dba 0x734288833b0d16)) (q (w 0xf742218045009a 0x3a40b6875507b2 0xa1c0c084230d12 0x25e435584090db6) (w 0xa1436d828710ee 0x138420482830846 0x7c6004813b00a6 0xa161ec81130885)))) (q (q (q (w 0x284006839d0c8e 0x384074816d0812 0x9441308ac4801b 0x77425d40a1891a) (w 0x19fc36080a1063a 0x28624684770d42 0x1a1c0b58303063d 0x7de33981f70c9e)) (q (w 0xece2af81710db1 0x7dc2e08ad50b46 0x734288825f04a2 0x110c5428045009a) (w 0xf641ea83dd096e 0x1024344816d0142 0xecc2ee40a1891a 0x28400643b38b46))) (q (q (w 0x123435d8181050e 0x1a240f8842508ee 0x4ec00484e10506 0x110a006c40900a6) (w 0x190c08984bb0736 0x199c4c4867f0d82 0xb2c0e5816d0d42 0xc01780270cf6)) (q (w 0x1a8433e868b0676 0x10a41dd847b02da 0x2622029c409084e 0x191c01780270cca) (w 0x142c0668113106a 0x14c1ec83dd0886 0x1024214859f02da 0x142432d8a1680a7)))))) (q (q (q (q (w 0x14c00380010db6 0x102421384290776 0x14e006813b0012 0x14c00680090dc5) (w 0x2861dd875480a7 0x2a1424e86170fd9 0x2841ea83dd0e7e 0x2c7424484b302da)) (q (w 0x1a24006800902da 0xeec09d847b00a6 0x14e20484270852 0x114026857b0195) (w 0x28600083d90886 0x25520f8c0011142 0x9d444688c502ee 0x4cc3c387f30fb6))) (q (q (w 0xa0c0a281488507 0x5b44b7414581b6 0x1c0c21242838f86 0x1e0c141c2610506) (w 0x12d40b684090efe 0x22821cdc145096e 0x1b6a24ec02d02da 0x32431d888d02fe)) (q (w 0x7d438f86890562 0x1c8a0fac0db02da 0xa0a1cdc39b0cd2 0x5b4204839b0d02) (w 0x5160a284b7096a 0xa0e39387db075d 0x2406d81450f0e 0x14e029800d0276)))) (q (q (w 0x67a0a2c57f0e5d 0x9842ca439b8aca 0x1426297851c89c3 0x222a103c133040d) (w 0x4cc37845e18266 0x19a6099889a8c8f 0xbb2178c13305e1 0x4cc44342ed8266)) (q (w 0x1a1e09988d88cf7 0xc1a347c13310a1 0x4cc44443078266 0x1aee09987a88d57) (w 0x62009c1330025 0x4cc00e40198266 0x1b66099879a803b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,50779349004302458756079641),(4,6198651001501764984857),(5,12148088980),(6,50779349004302458756177961),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,990910677895028869),(28,108313439240333),(41,50779459761337440662102057),(61,314468810017979606455976214532),(67,828755250437587089),(75,97867675336736),(80,17281890989542605986325909657476210695),(83,828761299429081140),(86,120406859186310),(101,88255421988844984502124548),(120,14295441555),(128,120960574496901),(141,8389484597),(153,235),(155,137451705696443),(157,50779349004306307181355049),(162,1148557008704356527),(164,98964503232564),(182,548888),(183,27112816739),(184,26643054691),(185,129755728085129),(186,1153060609606910157),(195,1315075283132653572),(196,1315079681447600132),(200,6789217068525546537093),(207,810742502202318980),(210,31435871731119442756968455),(211,1324083581899038726),(212,1324114368224616454),(213,1324114368627269638),(224,1035923583082487942),(232,972894631460651144),(235,554003234286264358),(238,1819524075560099884),(239,104465954152614),(248,1182081068773170219138751092532070464880975879),(250,30075953879979137686619950268886982660),(251,311992928648006139862963126288),(255,4685981958661636603942),(257,101166412406917),(258,32038674249289998237212676),(259,102266259734690),(274,8634076146570498359444),(279,69827176046639),(282,88859885128367218314510342),(283,9372081032904891400337),(289,26106183779),(292,127008291619031),(300,119688268305299409180672066),(301,32988368936977),(305,4169432557562009690129),(309,38387564232378275183771710),(313,98959536562217),(315,846779546632364201),(319,1139534964968611987),(321,1135006621832806424),(322,688323377040990087714038759430),(330,76473265944736015861588117),(331,16913375373),(335,846777897163497620),(351,136900540309652),(353,2576098779594782961553203148513298),(357,1819488887564034066),(358,5704802357),(359,118781573967617181285204012),(361,1135011022027194523),(363,124258908332187),(364,563017031214342189),(374,103915996954786),(376,139100905914530),(381,468430992672546863),(387,140200551743650),(397,25692699230087530059710468),(402,981901280825409620),(405,1148555356550946997),(406,14765711573),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(412,32039744336098752479805460),(413,178125984538628),(418,563017029469773901),(426,1468220762757849094),(427,1468229558850871302),(437,1035945575865442438),(443,1012661249297580970707716833284),(447,954847243642388564),(448,810740302977540228),(457,139654017433777),(459,6612379995671306050116424070217734),(461,9335119953376042066052),(462,15053020595190753755202),(464,923326993851793540),(466,391835709247488007),(467,932334193106534532),(469,101552757571491346751102985),(470,986377388634980484),(471,12349284500),(472,119860593524899),(473,2535603291679730890118090350542892),(480,32040297616812779986280454),(484,113260906021007),(486,9445872495206566863053),(497,140752254075087),(499,1035950524204638342),(515,122060556402833),(517,1010191112096354314850010677252),(520,549493036447842323),(527,981902380739747986),(533,140752388325521),(553,139102651064468),(565,136904768659609),(572,191323345494095),(573,52232909922324),(576,1017935026519163058),(590,32039854985043497856466965),(615,15053034108739421585474),(624,508966138500743209),(632,92919001415815),(642,1010197460063806521014512951362),(644,127008761233574),(651,473727223370947633367078610678113095794694),(672,2804215883863232159750),(677,98531291680769657035685929),(678,508963938873499696),(679,62126567923729),(680,28413151353713248478363669),(685,1639378441600868428),(686,1639378441600868396),(687,1639371844329504812),(688,1639378441399271468),(693,138554371571884),(696,4169432591651031081001),(701,161083554308100),(705,139654017630414),(706,16040902799),(707,139654017433774),(709,4686036006805369921598),(716,12148088853),(718,4058752127208035762198),(731,140754200363177),(732,16712007864),(738,69825297096763),(743,1148555905367113890),(744,307034822442062967788965773316),(745,1144052860663316666),(752,9298203972522273767557),(763,887308094182588581),(764,15503769769),(765,245023909144062127740580564068330960510980),(774,37480611536681379444596802),(775,2039961),(777,459421592918204420),(783,2804215883863232135172),(784,1751936540138848260),(785,1769950938648330244),(786,1886474563802689492889026456379398),(787,1787965337157812228),(788,14899724475),(789,1751958533056086060),(790,1823994134176776196),(791,3318039),(792,1842008532686258180),(793,945855437886095507),(794,19948751844240868136501252),(795,3318025),(796,3350793),(797,19949416080169151068422148),(798,3318029),(802,1071978770998018193),(803,127006345199788),(804,25692293401736050794225685),(805,3186971),(807,3318049),(808,3350817),(810,3219749),(811,3252517),(812,3285285),(814,3350821),(815,3186983),(817,3252519),(818,3285287),(820,101167217787028),(821,1769972931565568044),(822,232759024658543926704322306069),(823,1783483730447679532),(824,1801471740275482642),(825,1819512527466643500),(826,1842030525603495980),(827,1751932144374407186),(828,76473266007791356970631330),(829,1135034664614461636),(830,14352044320389790793794),(831,14499618272979467206722),(832,62129588469801),(833,20771459326486318491313940903380762668),(835,13691838654),(836,7181320242),(838,3219781),(839,105015844151461),(840,32039338435667140194697220),(841,3318085),(843,1393940871913588848978795945044414371949756421),(844,3252551),(845,3285319),(846,3318087),(848,14942340130748496445506),(849,1139527814585942150),(850,14610298737421724516418),(851,37480722203628425615786028),(852,34087612129297),(853,1139514621721690274),(854,68727060545581),(856,310765968152494085),(857,3318097),(859,815249399357800509),(860,99517748944957),(861,1148519071996018850),(862,3318109),(867,3318111),(868,108099036849946628),(870,80273342496875),(871,756685010740740136),(872,954843394345042004),(873,1134987379439861884),(875,1143994578694602878),(876,140202699489415),(877,3837314625581896466439),(880,144296839210555928168030771995941166981159),(882,80273342496880),(883,963850593599782998),(884,1035908187637710950),(885,684627416702812184),(887,15503909033),(891,981897982155882520),(892,810728206269186100),(897,307043285808356591669883715632),(902,4612194982365590298672),(906,6788973838407178182750),(907,37783101318059662709923844),(912,2089213),(917,9150242661430939549736),(919,140204713033950),(921,140754468692149),(922,54429382639636),(923,76473782516625421979000994),(924,7969952796733042827324),(925,140752254075025),(929,8560118005452407775367),(931,11812348037),(933,4612235519711716900941),(934,1044962122311188615),(936,1182079707477549035912689670677829907248103428),(938,38085074455495893286748226),(940,8275532635339373413657462557917188),(944,20771337580031890127038055711911231492),(949,427889798859579414),(955,140752388325591),(960,1393940870916546152728006705537325753765634054),(966,2150098844208105591415721020260358),(968,1117012568181407864),(970,1044962122311188649),(971,140204712812734),(972,140204712902846),(974,9445872513899875238061),(976,828761848581095571),(978,1116972980930379896),(982,7859069664260307075112),(986,1130504673486168158),(993,468400752277233669),(999,1035923583082487951),(1005,1135008823070654488),(1007,1012666085185398941849200246788),(1009,1035949972837957799),(1011,103914922221588),(1018,122106193749526507837579308),(1019,12752191669),(1020,69827377741886),(1021,51682885672982),(1023,69825297276990),(1024,382838957635182617),(1025,131401304367238),(1026,1071984270166614182),(1027,572024230469492798),(1028,122609238179892),(1029,51682885394454),(1030,1153061709319864540),(1031,50583374045204),(1032,6936791021115222950025),(1033,1761487),(1034,972894631594459269),(1035,119307280253012),(1036,14563606552),(1037,12950091770787864870978),(1038,1153061709319733436),(1039,4464621033075656753200),(1040,17114267814),(1041,17114267826),(1042,1044962122311327910),(1043,170161456337568176345753891790966115942406),(1044,14430126233),(1045,572017632124526614),(1046,118761551708365),(1047,17114267829),(1048,122060287959175),(1049,140204712886460),(1050,2435078316766309433348),(1051,118761551667348),(1052,96113661366432238636785710),(1053,136903694680233),(1054,9371635122109512581172),(1055,262470492037476332793191841836),(1056,12349513901),(1057,104465954054279),(1058,1153060609606779061),(1059,3252503),(1060,84122639433780),(1061,1139529467276443796),(1062,101715093651496),(1063,19949194593122984313012228),(1065,47834460618772),(1066,139100570427540),(1067,104465954103465),(1068,8117526762519073726612),(1069,118761685827763),(1070,1044936279962443912),(1071,128657491894407),(1072,14497276102),(1073,14161477798),(1074,382843355748802580),(1075,140754468946101),(1076,29140078370836),(1077,1507491),(1078,1044959371518451845),(1079,14295908505),(1080,4021858607171692167176),(1081,62126568054816),(1082,8560307153885360767068),(1083,69827377725500),(1084,118759605084293),(1085,127558517170340),(1086,1139529467276443853),(1087,2271904730338006202848682145497134),(1088,1315079681783144452),(1089,9408965504507206680751),(1090,9408915964908889538722),(1094,101167217803412),(1095,1126021967399051474),(1096,16980336855),(1097,1139538264241840324),(1098,2150158272886700134585768392171541),(1099,71334740861516985945653381),(1100,1801498680323637266),(1102,137454121795771),(1103,8560307153882676084756),(1104,32039854985043497856811012),(1105,1035926878865449012),(1106,69827377856604),(1107,626461136084909589234153734276),(1108,382851601616109593),(1109,140754200363221),(1110,68723033899040),(1111,563012079385387040),(1112,68727664943149),(1113,68727664771125),(1114,139105000063164),(1115,103366241099940),(1116,8634116660276118233255),(1117,815243901531111464),(1118,67623992074260),(1119,563000536660877337),(1120,563000536661000252),(1121,140202498285778),(1123,382835108740366361),(1124,77380661434355422365843618),(1125,4685981953163004616783),(1126,1139538264241578148),(1127,108307600261140),(1128,69825297104947),(1129,414379000178581529),(1130,3136185196506557620230),(1131,140754602918095),(1133,47834460635158),(1134,69826371084375),(1135,1044959372659425413),(1136,140204511707358),(1137,62126433837088),(1138,238708374114467845),(1139,563000534983155732),(1140,12752191539),(1141,120960776315013),(1142,14765695186),(1143,137454121820307),(1144,1139529467276443844),(1145,1745043),(1146,120960977436820),(1147,14899929301),(1148,17114243225),(1149,572025878461669447),(1150,32988100558865),(1151,572025877991931983),(1152,17181909224),(1153,14765711568),(1154,127558517104804),(1155,633901773896631326170330546338),(1156,1067415241476603952),(1157,136904768684213),(1158,8560262142083107954821),(1159,2039992),(1160,936844941103079560),(1161,572024230469492830),(1162,127558852591782),(1163,136904701427878),(1164,68727664771117),(1165,120411020517574),(1166,118761685827731),(1167,119860593524848),(1168,109413756452999),(1169,139654017376430),(1170,130857454854319),(1171,8486452634594114289798),(1172,554003234286264390),(1173,140752254075085),(1174,140754468667597),(1175,69827377872990),(1176,140752186966231),(1177,972894630654935133),(1178,136904701575352),(1179,127005942497455),(1180,1126004373065261234),(1181,120958897053844),(1182,62126567981073),(1183,1035944471051493460),(1184,1044962122310688903),(1185,1022420481855627428),(1186,8560172056895414370452),(1187,140202229817542),(1188,122058542801041),(1189,9150521906049252991096),(1190,8560329700476370092167),(1191,140202229817554),(1192,12348547111),(1193,4685981960860727042096),(1195,1139531664621265005),(1196,563017029805056045),(1198,69827377872958),(1199,2515281262856333965346260023148548),(1200,138004548583588),(1201,16711876777),(1202,1153061709319749822),(1203,1076490610653593648),(1204,752191854459879465),(1205,7822234720708013883476),(1206,138003206561990),(1208,139098422493208),(1209,30830486412040401280090116),(1210,14429888659),(1211,3173137230899041058820),(1212,68725584339004),(1213,626473225859542464713911304240),(1214,617050326775963684),(1215,1153060607593251003),(1216,21103786607845173499537319535644786692),(1217,122604070322238),(1218,936845489248206981),(1219,1144034165945630846),(1220,88859885123832280323784710),(1221,2576128491667288936085707345477676),(1222,572019282063188035),(1223,8634058123376835305605),(1224,62129588469840),(1225,4685981960860727042128),(1226,16912310332),(1227,8389484636),(1228,120960709206197),(1229,118761685901510),(1230,68725651243067),(1231,6174711875),(1232,2576173060833507544699557974130750),(1233,103366241058964),(1234,127008492937429),(1236,309521886191391401975291953189),(1237,32038858743756181790359570),(1238,1053962173599064197),(1239,68725651120160),(1240,8389361723),(1241,468430992672219143),(1242,382828510462550021),(1243,8523702366),(1244,8523595835),(1245,108307734503444),(1246,98967322140813),(1247,108312969494662),(1248,127006345150639),(1249,15503909077),(1250,572019281391763503),(1251,122060287959219),(1252,8707881124070914588813),(1253,70730204196258027511496836),(1254,1819512527466668073),(1255,69822209974304),(1256,981902380337037398),(1257,4649056922773817245740),(1258,121504558719036),(1259,563000534513369133),(1260,67103352950386161726840870),(1261,1130534363924848806),(1262,8560329703775375245478),(1263,1022438075987951764),(1264,8560118009301034016903),(1265,1044953874766020741),(1266,7969952822025031950483),(1267,972890232742617221),(1268,139654017458350),(1269,127005942497449),(1270,108862792409223),(1271,1468220762757849127),(1272,4132561606656395673604),(1273,68727664902197),(1275,140752388292815),(1276,17181638863),(1277,572025879736934494),(1278,1116976830227726456),(1279,1139529467276329108),(1281,7342560826347343609896),(1282,7785255666367503343748),(1283,572019281996005438),(1284,77077212210583682084364422),(1285,136905037242564),(1286,1135008822265348120),(1287,120960776315028),(1288,136903963353236),(1289,136904701427847),(1290,414377900465627161),(1292,15973802199),(1293,16711868600),(1294,14765695124),(1295,137454457340082),(1296,2039989),(1297,17181909208),(1298,131406539243695),(1299,120960574963860),(1301,1148545463832297679),(1302,122059683774639),(1303,117108257226888),(1304,70124745022643199228035236),(1305,118207768854664),(1307,130857454854359),(1310,262463237744553761983627837444),(1311,15973802153),(1312,8560307171481238175876),(1313,13893091503),(1314,2150158270771006118243477641109550),(1315,8560329700476840345736),(1318,129757943079076),(1320,140754200363223),(1321,19948899517284195091136516),(1322,32038674249289998237229062),(1323,140754200355032),(1324,139654017573038),(1327,127558852354183),(1328,118757524668551),(1330,1761415),(1331,8560329682881567031432),(1332,1745044),(1333,122060556402893),(1334,495453140528029734),(1335,572025879736934462),(1336,120960574726297),(1337,990910679572709523),(1338,118761551200403),(1339,127558852575396),(1340,120960776274127),(1342,122060287959187),(1343,122060287901901),(1344,138554371571901),(1345,1126021967331868826),(1346,508967238012370985),(1347,17181909161),(1348,14698610903),(1349,11946737727),(1350,752158315597078536),(1351,122060489294039),(1352,120960776274015),(1353,17114218662),(1354,8560239617486827618436),(1355,118759605084295),(1356,1153060608667254963),(1357,1139538264241643693),(1358,14430150804),(1359,9408911456363406213310),(1361,14899929298),(1362,130306893258900),(1363,32039965719555534293139522),(1364,8744801644812892143752),(1365,136904768684201),(1366,163426221028544491710826299398),(1367,101166412406932),(1368,11342651540),(1369,4686022496006420889679),(1370,76473265944723366846775390),(1371,8560329705974398263431),(1372,19949194593124084025966596),(1374,990909029164458132),(1375,129757876076757),(1377,62126568210473),(1379,262474119257666047147430658054),(1380,4685981958661636489264),(1381,382835107062530056),(1384,20771479616327491572077834781940203566),(1385,8707908162161353261224),(1390,122058542735495),(1391,90713736257586),(1392,999917878961963174),(1394,12349284488),(1395,12349415577),(1397,104464947396761),(1399,69827377856572),(1401,860257356205662311),(1402,129757540286501),(1403,810742502202318997),(1404,68725584339012),(1405,1643872141999194156),(1408,382843355748802585),(1409,8523726907),(1411,68726725271643),(1412,3468402264857574121497),(1413,15089828501747556081668),(1414,68726724976693),(1416,12752167081),(1417,37480611536681379444654146),(1420,1639378441399312428),(1425,122060556378320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610774,get4 s2610774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272a371c133131d 0x4cc39b46f18266 0x1cfe09989068e6f 0x217a3cdc1331191) (w 0x4cc33c47a98266 0x1ff609989ac8cf3 0x22e2112c1330449 0x175402941338266)) (q (w 0x84c0c448518386 0x168c163867090bf 0x217c32986590486 0x127423e8b0712f2) (w 0x108c0298005132e 0x28436d8007005a 0x10240e1813b001a 0x1a2c12185a2858f))) (q (q (w 0x11f43b0833b0192 0x5b409d8409093a 0xb40e18053000a 0x7d43bf4243858e) (w 0x90c364876a83eb 0xb40fa813b058e 0x10240e18005001a 0x13402280ca8487)) (q (w 0x22042a582c78886 0xd5c221454b8db6 0x195434d854b0d92 0x229425d86c10d8a) (w 0x90c1c88395077a 0x3409d80050812 0xb421181c300a6 0x19641ec82c68487)))) (q (q (q (w 0x7d431f86410cfa 0x5b4003800101d6 0x110c1ec8ac6800f 0xa12163c16d0d92) (w 0x1984333867f0c5e 0xc011802b1312 0x8e003816d058e 0x1b6c0d286591101)) (q (w 0x1024075884f0c82 0x70c002816d001a 0x28436484428057 0x1be2050c39107b2) (w 0xd1441f40eb8026 0x7220d2c9b11232 0xba433581890346 0xef432a89cd0bc6))) (q (q (w 0x12ec3aa86c10d8e 0x5b4006813b0486 0x109401689b1000a 0x722142c4090386) (w 0x197433a885f04a2 0x110c2d1840b0a0e 0x2c1c06380c91232 0xa14015839508fa)) (q (w 0x5b4006813b0486 0x109401689b1000a 0xb405084090386 0x4ec0028409084a) (w 0x1d52050c1c3001a 0x102455c844307b2 0x11dc002816d001a 0x90e24681c30276))))) (q (q (q (q (w 0xa1608982cf0c85 0x98434183d90886 0xc3e1825104ae 0x11dc24680070486) (w 0x3409d84090142 0x2860e1800502da 0x1a244ca826d0d6d 0x1024050871f0efe)) (q (w 0x70c428800d000a 0x26a40e440a181b6 0x77412f82e91162 0x2574037830105fe) (w 0x168c28385030196 0xac55c80c90886 0x8c25b86a1000e 0x3425a85bd068a))) (q (q (w 0x141431c865d0812 0x4ec002816d0142 0x98434140078386 0x1c3e1825104ae) (w 0x5b4204849d084a 0x4ec25b84b5000a 0x70c05085bd068a 0x257418987c2800f)) (q (w 0x1c2a281f5132a 0x214400680050812 0x168a003c0a10386 0x1a42011c5d70c26) (w 0x33401185110346 0xf641ee8443106a 0xb840b681f10eaa 0x97c0fb402385d2)))) (q (q (q (w 0x15ec0c4402b84a2 0x8cc1e0406f8392 0x1704015831d00de 0x27c42ee402b8766) (w 0xae015850b0b2e 0xc0c342868d0675 0x7bc0f68257063a 0x2a1441a80cd0056)) (q (w 0xf641ea83dd0886 0x8c0b681f10eaa 0x11ec2148005001a 0x1c213848d0276) (w 0xa12011c1c30812 0x110c128825704c2 0xbc0138697039e 0x123421481f10006))) (q (q (w 0x34003847b084e 0x70c002816d0276 0x12dc450402b8812 0x140b6802b0046) (w 0x123409d847b0852 0x70c2048007084e 0x265413686b8800f 0x1c38f877f0d12)) (q (w 0x214400680050812 0x160e180530386 0x4c003c01d0da5 0x361ff83f90f52) (w 0x8e1ff83f9130d 0x4c00e80190dd1 0x1400487108057 0x1e2450a872880a7)))))) (q (q (q (q (q (w 0x28600c80ea80df 0x28240b240c9803a 0x13c41878823010e 0xe441ca84ba810f) (w 0x4c00e86ce8197 0x36c17b829e81d7 0x7c61e285ec8277 0x1c4c3be80df0fbd)) (q (w 0xabc02941f58812 0x166c56f84fe83ef 0x178a121c5df0aa6 0x14f44a2425785ce) (w 0x166c14442858326 0x7de15881f6853f 0xb1e39388b30e25 0xb3e14e85ad09f5))) (q (q (w 0x29da181c08b0711 0x6400343b38a62 0xb9433940078026 0x66435d43c185be) (w 0x143968773111a 0x7dc13a880f01b6 0xf1640780db0016 0x142c27f85310e39)) (q (w 0xa241ec83dd02fe 0x95c17387550aa6 0xb1c389859b0b2e 0x10242128337133e) (w 0x187a205c053078a 0x1d541ec84430222 0xb44cf840b01be 0x102e4078409084a)))) (q (q (q (w 0x7d4065c6cb0195 0x32a24ec34f0bf2 0x1c4c24e84431616 0x267c20583bd04ae) (w 0x203c2048425005a 0x1d62065c053078a 0x10241a785f903ea 0x110c58587588817)) (q (w 0x11f416380e70816 0x14c0658399072a 0x1024212802d133e 0x177a065c3c5101e) (w 0x14bc3b3429f853e 0xf740bf850b09fe 0x165c3aa828907b2 0xef42ef89790b36))) (q (q (w 0x1d7412b82e70aa6 0x10941e28337133e 0x1e22163c0050812 0x36c1e284b3010e) (w 0x32c16382b5101e 0xb1e2bd81868197 0x177c2cd89d70512 0x32c12b82e7077a)) (q (w 0x10244078425005a 0x283404340cb800a 0x109c06d80e70e4e 0x1dc43f983c50f0e) (w 0x12cc00284090196 0x1cfc25286f68197 0x1cbc4b2857f0afa 0xf1630b85c70e1e))))) (q (q (q (q (w 0x64c17b853d059d 0x109419b842701b6 0xb3e02980cb0812 0xa6e0bd81770535) (w 0x1dca0d7c1af03cd 0xc2c575440b91f2 0xa6c355840b035a 0x1440780db0532)) (q (w 0x32c16781f704ea 0x1c8c0738782859f 0x11f618888828817 0x1db224ec2f11039) (w 0xad404344bb9562 0x32e39080ca8a0f 0x1bc21380db1561 0x102416780cb0ee6))) (q (q (w 0x64c45b406f800a 0x20ba167c2f70197 0x14f427f454b83ee 0x170604186ce8af7) (w 0x11bc272812f0f52 0x89409f81430baf 0x184e558875c8bc7 0x127205cc0a30171)) (q (w 0x11dc3aa449d8c2e 0x18fe03181248c73 0x261231cc63900dd 0x27c37c807d0ffa) (w 0x5840b2813f0286 0x93c132830f0dea 0x12cc3c186390a9a 0x1234002875d0eea)))) (q (q (q (w 0x1272320c54b00de 0x18462e38611061a 0x1cc432087870c2e 0x1bc24484b30a96) (w 0x283404387708a97 0x81a043c1170ee2 0x5640aa80930282 0x3e4369464185e2)) (q (w 0x208c043884304fa 0x45c3b88a0d061e 0x1f43fe80c2810f 0x81c37586f70136) (w 0x4fc0a1809f0146 0x58412786ed0282 0xc3c2a6826502ca 0xf44259870f0e46))) (q (q (w 0x84c329818680fb 0x166c01785dd0c42 0x43c580828b051e 0x190e00280e70222) (w 0xf6417388db00fa 0x14c2a584770eaa 0x152c166806f091a 0x19564b8872680fb)) (q (w 0x197c31581a90475 0x142c18c831505ca 0xf7c1ee86b504de 0xa3439a828f07b2) (w 0x45898491024e 0x257c1dd8027005e 0x195407382cd0852 0x11dc002840900fa))))))) (q (q (q (q (q (q (w 0x175a03ec54b00de 0x6a624484b301b6 0x10c36780f90bad 0x50c0d484290c4a) (w 0x12cc1878161027e 0x6a608b816d0912 0x8ee25980db0a0d 0x8ec145826d1045)) (q (w 0xf6422181a9056a 0x11dc00284090eaa 0x123403e811702da 0x6a62a582e700de) (w 0x21a11dc46f080d 0x12cc00281a90e42 0x1c843b8407d80fa 0xc141034087800a))) (q (q (w 0xaac42081a98616 0x27ac3eb85110342 0x9d43ad83d907ba 0x1e240fb863907bf) (w 0x12343d580050ee6 0x1f5a283c07d00de 0x190c3b5454b8bf2 0x12343d584090c72)) (q (w 0x141c03e82e700de 0x175e15a8ae68a0f 0x143b985070e52 0xeec214450780fa) (w 0x21541ef80db1626 0x1dcc03784770812 0x141c3f987ab000a 0x1fb21efc1f700fa)))) (q (q (q (w 0x49c14783190e06 0x141c4af8027005e 0x10a403e806f0f56 0xf7c3c4840901ce) (w 0x1dcc2eb807d0e52 0x1c9a037c07d000a 0x14f41c2407d859e 0x141e29e838a87bf)) (q (w 0x45c2048551084d 0x18e6017831a8aa3 0x22da32cc1430449 0x2a942f8465f8316) (w 0x19c604f86f48ccf 0x89233ec21f0be5 0x9543c04683827e 0x163c2c9816f0aae))) (q (q (w 0x1d441ce83d307b6 0xca40728b0b0c5a 0x43c204843f009e 0x414375416f8ff6) (w 0x165c1a243d381e6 0x841a8850d0ec2 0x185437c877d0ada 0xc3c0d081b3036a)) (q (w 0x16a413e84cd1042 0x43c0a480a7087e 0x1dd438987fb0222 0x14c0378409105e) (w 0x11fe2df847e814f 0x19bc12a870d02dd 0x4e423f8b09135e 0x13c07286270c9a))))) (q (q (q (q (w 0x109c4d8843f0652 0x4e620487fb021e 0x1e0a23fc4050605 0x5a433841398272) (w 0x150401081270df2 0x1e0c0b784290636 0x122c0b28161027e 0x13341878139091a)) (q (w 0x7dc389810f0292 0x1fec21f8329009e 0x29e0378409014e 0x178a09cc0fb075d) (w 0xaec39680fb099a 0x154424480050272 0x5be13e86f88273 0x20403a813f0df1))) (q (q (w 0x896398812d044a 0x3e437c807515c9 0x184a03ac22501da 0xcdc2834225800a) (w 0x36c094812b0852 0x1d742668075044a 0xd3c2a884890272 0x29c0028409087e)) (q (w 0xb9c321407580de 0x4a608b88d4814f 0xa3c21482710c71 0x4a4095c4090516) (w 0x18e4146412985ce 0x235409541398852 0x13c16682e7014e 0x13c07388d48257)))) (q (q (q (w 0x1bc3fd8409087e 0x4ac32a450780ea 0x102403787fb087e 0x7641c4455180ea) (w 0x344118a9303b6 0xcdc166813904da 0xc3c0b081430852 0x1c84204834f099a)) (q (w 0x10fc095804f00a6 0x15443fd810f0812 0x4ae03780750a0e 0x4a20ecc27d13d5) (w 0x4a6027811702da 0x3aa283c639051d 0x4a404340eb8032 0x1bc3fd8409087e))) (q (q (w 0x4ac2eb80750256 0xbc1728a5280eb 0x1dcc2cc8788810f 0x22c05180ba8257) (w 0x1c2c0a782ed080a 0x49c0b4800b0196 0xeec2458751004e 0x1d6c0958429084e)) (q (w 0x9d44f587d70222 0x143b9878903ee 0x1bc3d587fb0812 0xb3c3f9412b80ea) (w 0x143b987890256 0xc0c385412b80ea 0x9c09381690a7a 0x11d4011831b066e)))))) (q (q (q (q (q (w 0x10a41dd834f1626 0x43c07380050ee6 0x1eac053843f06a2 0x4440958409142a) (w 0x1bc03a87290ff6 0x102421f834f0a96 0x1d4002877300de 0x29e13a89ea80df)) (q (w 0x4ae178893b040d 0x1bc00285d70ee5 0x14dc3ca406f80ea 0x2c2c28240758dd2) (w 0x6b418582aa829f 0xebc02942cf8d56 0x2982181c05301f6 0x12a434143af88de))) (q (q (w 0xebc09780830d9e 0x2134181447588de 0x642181c053000a 0x394318419184ea) (w 0xcd403a454b81be 0x1546005830280eb 0xb742ee85530af5 0xcdc2de81930196)) (q (w 0x1bc20480db0852 0x15ee19388a08aaf 0x203c1dd85571625 0x10a419384b7096a) (w 0x1544037840901b6 0x15d430045578606 0x22940ee855f0b7f 0x1b742118919034a)))) (q (q (q (w 0x6962de83450d42 0x1d143ea86ab0195 0x22dc0c581a88c27 0x964413418b8d56) (w 0x1fe40898301108e 0x13c19489b90b7a 0x1bc3fd8409087e 0xc0c15d8aae8227)) (q (w 0x394585463981f6 0xd14089848b073a 0x109421f83290b7a 0x1fec2048429018e) (w 0x7dc053411380de 0xf6c08946438e3a 0x1bc204843f125e 0x154606d85508227))) (q (q (w 0x209a326c4090852 0xb0a32ac0c70846 0x2b1c28185a3019a 0xf6c32a880f0916) (w 0x1fe449783450602 0x13c19489b90b7a 0x1bc3fd8409087e 0x184c39b8856819b)) (q (w 0xb0e05387d50e8a 0x26ac36a855b042d 0x244c28185a30cee 0xc5418b85c311ba) (w 0x49c4d08b130602 0xa4161835100fa 0x26e42048027005e 0x1ed41dd84890652))))) (q (q (q (q (w 0x1afc28b402984ea 0x26e4318863b0d3e 0x102421f804f0652 0x10fc014830280fb) (w 0xeec03e86390812 0x1fec0668551101e 0xa6326806f0aae 0xd4448985c31625)) (q (w 0xa60fb8028842f 0x43c32189810e45 0xca418180290006 0x18e43fd8409087e) (w 0x154440783bb0aae 0x2aba014c64d00de 0xb2c4ae42c3909a 0x147c277856d0b46))) (q (q (w 0x6d429b834f0f2a 0x53c35081f50886 0x10242de83450a0a 0x37c25b84b50eea) (w 0x228a0a7c71301ca 0x7d62c7856d147e 0x2c4c1df83b70f06 0x109406d82c3029e)) (q (w 0x1d743ba84090852 0x1bc25b84b5000a 0x248c51f414f8052 0x213457342c38bf2) (w 0xb2e01480050eba 0x49c0b482370de9 0x203c1bb8489004e 0x10242ea8505034a)))) (q (q (q (w 0x12cc3ba85f50b66 0x12dc0a782cb0e26 0xa40378005096a 0x8de23f86f4834b) (w 0xed41de88a30b1d 0x1dd41a788a10bf2 0x143ae84b5096e 0x7d2181c06f0052)) (q (w 0x110c2fd83b5077a 0x102401687830606 0x12d4002875d0eea 0xb2c389814f00de) (w 0x203a0fac029034a 0x53c0d281f50c1a 0x1dd403784b5096e 0x36c112414f8052))) (q (q (w 0x69601484090852 0xedc0fac9930f05 0x25cc1cb8751077e 0x18ec34f86bf08f2) (w 0x69438980e50a96 0x10a42128113018e 0x13c4dc80290eea 0x53c3fd8409087e)) (q (w 0x36c55740c780de 0x5a429e82368227 0xd3c03e8027024e 0x1d74204843f066e) (w 0x1f61dd8423021e 0x25cc1da83bd03e9 0x152c34a85d10676 0x43c03e8427005a)))))))) (q (q (q (q (q (q (q (w 0x31c06682cb0e26 0x53c3fd843f009e 0xa43ba806f0812 0x36c0964029800a) (w 0xad4204808d0852 0x31e109828880fb 0x774300858d0639 0x16f417385dd05b2)) (q (w 0x12dc3508723019b 0xa407382cd096a 0x1024246842900de 0x39c391414f80fa) (w 0x15bc51f871c834b 0x6940fac58f0ada 0x39c58983bf076e 0xa420482cd0852))) (q (q (w 0x53c03784b7096a 0x1f6204842500fa 0x109406d84890bc5 0x1f439680530852) (w 0x1f625980050812 0x53e0d48629040d 0x1832112c22f0639 0x1bc19384b7096a)) (q (w 0x84c0178186846f 0xb2e17385dd051e 0xb2a181c5750b21 0x141432e83178846) (w 0xa403e85bd064e 0x1c8a1bbc00500de 0x203c45280e90e2e 0x12dc25a8377142a)))) (q (q (q (w 0xa403785d700fa 0x8dc03e43778812 0xc9c03d437786ee 0xddc40780e900fa) (w 0x7d203dc02900de 0x69403d83b5077a 0x2854037807d101e 0x175c204802906ee)) (q (w 0x6a4178866680f7 0x16942d682ad0616 0x248c1858a24834b 0x109a0fac7950a36) (w 0x141432e8317112a 0xa420485bd068a 0x1f419384b7096a 0x11d218bc00500de))) (q (q (w 0x1dc411b842701b6 0x1ec3968053062e 0x1420484b300fa 0x3a4313825880f7) (w 0x1f6214842501c2 0x108c12c86570595 0x24bc1ed807d0b7a 0x1024166843f009e)) (q (w 0x3840748a3c80fb 0x21dc21389590b8a 0x24bc027823900fa 0x1fe416687fb087e) (w 0x1bc00284090b7a 0x1d1203ec07b0052 0x192211bc17b13d6 0x1fec214843f01ce))))) (q (q (q (q (w 0x1ec0148409059a 0xbc18a828e8597 0x43c2a0831b024e 0xeec21183270812) (w 0x26843918317809e 0xd5a1bbc3bb064e 0x1af40ff839788f2 0xb940ee8a550d3a)) (q (w 0xddc18083170c4a 0x1bc00289b91342 0x13c1dd83270052 0x1ec3fd8409087e) (w 0x1f62eb82cb00fa 0x1d0c4f083050d1d 0x19b43fd42cb9086 0x10242138a1500f6))) (q (q (w 0x10a203ec02900fa 0x1af41cb430591aa 0x1db40ee82170d3a 0xeec4d0862505ca) (w 0xa40378129060a 0x13c029875f0012 0x1ec3fd8409087e 0x109a029c07d000a)) (q (w 0x24014805311aa 0x1fec204843f009e 0x61a004c07b00fa 0x1bda014c28b0422) (w 0x29c3e640538982 0x226433281a70a1a 0x1da42a3854503e6 0x4140c8406f8efe)))) (q (q (q (w 0x1f3203dc0c50d9a 0x110c1a783530bf2 0x1ec3b4806f0222 0xbf44218ae70e3e) (w 0x15142a484090c02 0x1dfc0fb80050ed2 0x14343e6406f8012 0x151c2a281a1036a)) (q (w 0x1ec18782a480f7 0x1bc3f280050ed2 0x243bf81f704ea 0x1f607d8aae80df) (w 0x1c843f28a8b0c01 0x1f8403d826d0a8a 0x151c20485a313e6 0x152403780050ed2))) (q (q (w 0x16e2002c0090a86 0x248c28d40098a7e 0x29e14b804080df 0x197a062c0090f09) (w 0xaac18581a905da 0x1e940d980050ea6 0x1400580f3020a 0x16140b140098012)) (q (w 0x1400480c48253 0x165c27788748013 0x1fbc16780ca818b 0x63c46641918ea6) (w 0xadc157878483e7 0x1e42004c0050012 0x173c19541f7892e 0x15fc4ed4211840e)))))) (q (q (q (q (q (w 0x6c60d8853708fa 0x2b2167c4cb0f21 0xcdc46040ad828e 0xc162b78928828f) (w 0x81a18bc565040d 0x1aac13b8943119a 0x21740f381eb047a 0x1e40d741eb8326)) (q (w 0x8f61a88444835f 0x7213bc55515a1 0x1e42193c497094e 0xf5c2c8432b8286) (w 0x18642da43778b2a 0x12a4125849c872f 0xede25484e6876b 0x1e921dec3530a21))) (q (q (w 0x129c0fb43d781de 0x125c19380a083ef 0x125425280c88143 0x896180822487b7) (w 0xb9c23ac8bd13e5 0xc0a23ec0e708f3 0xd3c21f430384aa 0xe3c1f0836a88ff)) (q (w 0x12dc11e45038716 0x36c25d840a847b 0x5942c286148817 0x6541a384fe8977) (w 0xcfc1c445058a7a 0x1cac02d80a90032 0x6c40a7405b8f4a 0x1a1c1f5856706d6)))) (q (q (q (w 0x2141a385050712 0x1d4c0e1805b001e 0x4fc0a181650a7a 0x16e266830f02c2) (w 0xfe40d8c3ff0f21 0x13340b0814300b6 0x1421c861d061e 0xd1c053850480b7)) (q (w 0xbc43240a7832a 0x14ec2368aaa8a2f 0x244c21e850a8a77 0x14fe2b7828b0b3e) (w 0xcc202dc53b00b5 0x14c453345419242 0x29e04280a68a97 0x1546246848b107d))) (q (q (w 0x1c922abcafb0abd 0x18a22adc0050bae 0x154c4f943098612 0x171618582ac8b73) (w 0x189a2e8c1b50586 0xab412c81a1077a 0x1f4c2b78af3047a 0x145c13682710ba2)) (q (w 0xb9c3d1828f0516 0x1fc400488bf01ce 0x1e9211ec0050fd2 0xd8c13e889f032a) (w 0x14f42fc84f30ba2 0x96429f87d284b3 0x16f407382e7047a 0x1fa400487f10812))))) (q (q (q (q (w 0x994191423d800a 0x1014383825982d2 0x22fc24484cd09d2 0xb9c02d823d0fd2) (w 0x24002855b0fde 0x8f402d8a86847b 0x8f626684e680b7 0x80c07682cb0f49)) (q (w 0x22144024203955e 0x297a165c2a504f6 0x192c32943bd8a7a 0xb940c3413d827a) (w 0x1e4229fc28b051a 0x183421345e38cb2 0x175420485fb8852 0x242ad80e70f46))) (q (q (w 0x185c3f884b5096e 0x231a309c00500b6 0x21e073828b010e 0x12442b986bd0fe9) (w 0x21c21444918c1a 0x2407381c30812 0x156c088810f0f46 0x244c3e94009800a)) (q (w 0x24136859b0ba2 0x185c3f887e90ff6 0x26002861300b6 0x24b2043c819076d) (w 0x13043c8455b9032 0xf441ce460d93f2 0x1276254849c8c27 0x2064043855b0c19)))) (q (q (q (w 0x17e456487d2810f 0x1c1c1f9837104ca 0x12a41db842b09d2 0xdc639087f10fd2) (w 0xbc40d481ad0559 0x158c2f98a9905f2 0xdc426584c10f22 0x16c25480090ea6)) (q (w 0x141c4324009800a 0xdc60d0850c80b7 0x141e08883530b39 0xf140a284950e7d) (w 0x51638785c712ca 0x24021e2c9b50635 0x11b4511455b8a66 0x189649c82068c1b))) (q (q (w 0x562314c21f033d 0x13ec27b80370bce 0x13ea318c34701f2 0x1e921cdc4f70736) (w 0x67427d463980ee 0x14ac391463b868e 0x14ac3e846438e22 0x14ac3a746498ece)) (q (w 0x23442e464b8e5a 0x19562bf851a8c9b 0x19663c1852b0eb9 0x19761a381950765) (w 0xcdc2f885a50735 0x3e421384290912 0x1bc28e465f81b6 0xab40dd862480df))))))) (q (q (q (q (q (q (w 0x19962cb89128c4b 0xc6e16682710635 0x187e42986b10c3d 0x195610381330ca9) (w 0x1892333c33f1125 0x20c31c46258352 0x4de09b82068c73 0xe02336c4a91065)) (q (w 0x2ea1c0c1590062 0x15fc3cd43fb87f6 0x19de0d486468ce3 0x34c0a186e30219) (w 0x15a410e822902ae 0x2a5c07686e881a7 0xae4239813110f2 0x1b40b4812688e7))) (q (q (w 0xc5e2e583168d07 0x4da344c60f0e51 0x4de2f885650352 0x5d2345c61b0c19) (w 0x60414441758ac6 0x1a4608787fa8d1b 0x1a5625b84b50bf5 0xab234bc353087d)) (q (w 0xee4353437186e2 0x1a8603381248d37 0xf6c273892d1011 0x8542c843db93f2) (w 0x17bc18b85f28d63 0x6ec2e2431785e2 0x159433e88cc8b8b 0x1ad62fe85928cfb)))) (q (q (q (w 0xc5a35bc2550781 0x15fc49243178952 0x17a417c8ad28aff 0x1aee18784ba8d73) (w 0x12c42008095079d 0x1fc2258c563067e 0x19e2360c68b0e42 0x43233cc1a91382)) (q (w 0x5640ab86c5827e 0x66e466819b0442 0x6ec4f48a790b0d 0x4ba364c5190a3a) (w 0xdbe1b1836f13fa 0x19dc0cdc2f90335 0x1d4c21082c10952 0x1b6e345852f09e6))) (q (q (w 0x13dc27d85e90701 0x1b241b1836f13fa 0xdbe254852f09e6 0x20c1a3886d025d) (w 0x7426084e48dc7 0xe6c3d2833f06da 0x1b241b1835b0dc6 0x21a376c52f09e6)) (q (w 0x1b6c08b846f06de 0xdbe34586c10bea 0x1b6e2ea84090d29 0x13bc09b830b06e1) (w 0xdc625485a50b5a 0x109c1dd8217087d 0x175420486db0852 0x1e8c3ee836f0fa6))))) (q (q (q (q (w 0x85e34587e90d82 0xe0404488cd0071 0x4ba01cc159025e 0x39c39280db12fa) (w 0xffc1fc85e28113 0x1bb21b7c4b309ca 0x12a440c86c10bea 0x1e1410b80e70e4a)) (q (w 0x77450343818d16 0x6041b786970c5a 0xe043e985270112 0x3a407088190952) (w 0x1b0410b80db01ce 0x1d4c3d187dd0812 0x1dbc3f482610f0a 0x121420f40898d16))) (q (q (w 0x227416d80d781ae 0x3f41bf40e184f6 0x92622b8248842f 0x1a0216dc2b50e85) (w 0xaec03e436f8a56 0xdfe292895280fb 0x2b2108c2ed0421 0xa6c3344015802a)) (q (w 0x6461578190815b 0x1b8213bc54304ed 0xf54465429b8652 0x51630b81448653) (w 0x69209bc2f1026d 0x186c2ad41a582fa 0x121634d85928703 0x16942e581f3040d)))) (q (q (q (w 0x24b402944ef826e 0x14e25483b707c6 0x1b120fac1b503e9 0x8a40f28157010a) (w 0x22d4312821d0446 0x7d42d285ad034a 0x17120d2c4a9036a 0x6940fa82f10b5a)) (q (w 0x8a62d482ac834b 0xcaa167c4c1059d 0xb3c0b281610156 0xc2c11488b50ac6) (w 0xb7425484ef035a 0x1a44088805b0ea6 0x148c3d184090ff6 0x1a5434587dd0012))) (q (q (w 0x1e8c20485d50fe2 0x224390868b0fba 0x2ae34587850e4a 0x1f7400485230405) (w 0x2ac04482b50d16 0x81c2e580e08157 0x2a6c101c6ab0352 0xcae13a84f30b8a)) (q (w 0x43c1e243b78a5e 0x6a44a4814e878b 0x2a6c1be84fc89df 0xdc427781990aca) (w 0xedc3e9856f0a4e 0xb3c27282f70ea6 0xdc625484050962 0xf121bec1690e0e)))))) (q (q (q (q (q (w 0x149c2b785070812 0xedc3e943c58242 0x6443b7837d078a 0x1e8c21085d50872) (w 0x1fa43f880ab0ea6 0xf5a0c8c68b0e4a 0xac40988879152e 0x64434580ab08de)) (q (w 0xffc1fc80128157 0x2ae39080aa8323 0xdf626c857d0c89 0xfea1e2c14302c1) (w 0xff427443d7814a 0x6a41678a2c87f7 0x1ccc2f985630f22 0xc5c3c281f905ee))) (q (q (w 0x2ac39280e70952 0x21a2adc68b0ea6 0x21e2ad81170d16 0x8a404e85631169) (w 0x1d4c0d481b906e2 0x5043d2820705ee 0x10e40aa8159027e 0x67417b84a90ea6)) (q (w 0x108417b89a30332 0x185c3f880ab01b6 0x1a2c04387e90ede 0x11b41ed40878112) (w 0x22630d80ab01ce 0x22430d846d00a5 0x36c15f808680a7 0x2aa029c0530156)))) (q (q (q (w 0x21c02982bd0276 0xd1c03c832e80a7 0x22614287a103d6 0x39c39282b5010d) (w 0x27602980ab0f0a 0x27407381130e49 0x14c04380ab0f0a 0x2741578086813b)) (q (w 0x1d4c05580db0112 0x1f7404380090a46 0x1db2029c09d00a6 0x1922043c5250a52) (w 0x10e41608087076e 0x1432585b30842 0xc5445e408980a6 0x12cc23f851c813b))) (q (q (w 0x102418b84e70376 0x13cc02980050a46 0x36c01c40ab8952 0x18c41cd833710a6) (w 0x13cc05584a90a46 0x192404482b108de 0x14c002864b010e 0xac423780ab0d72)) (q (w 0x13cc044864b0a46 0x14c00280870c92 0x2261fc8a788073 0x148c492824b0c8d) (w 0xc5c33e80ab800a 0x12a401c864b0a46 0x14043864909e6 0x2ac09b411380a6))))) (q (q (q (q (w 0xe432585650bca 0x21c32481130952 0x562089c053000a 0x87c110819b0cbe) (w 0x108408984f915a6 0x13cc25485230812 0x14c00280870c92 0x10e405582028227)) (q (w 0x2a6c01c864b0842 0x21c32484f30226 0xe602980050a46 0x44e355897f040d) (w 0x234209dc5a50bdd 0x19520cdc491096a 0xa94101c5ad04f6 0xb0a110c1b5060e))) (q (q (w 0x14943be42858496 0x8dc11042bd8f06 0x1429180ab0586 0x148c27981f30a02) (w 0xe415a8053000a 0x7bc16f8aac8157 0x20cc14282ac846f 0xa3c14682dd04da)) (q (w 0xcdc24483b302fe 0x28fc2048853084e 0x69215fc039036a 0xafc073870f028a) (w 0x12cc00285230842 0x17e41a780ab087e 0x2ae02984090072 0xd8c2fa816f0ba1)))) (q (q (q (w 0x17e405581490cba 0x2342055c0390baa 0x16c3f683150d2a 0x43c39081390c3e) (w 0xb342ea83390222 0x214c20484270776 0x175c39141458fb2 0x2ac15e8039028a)) (q (w 0x66a0a2c053000a 0x16c3eb831505ca 0x43c39081390c3e 0xb342ea83390222) (w 0x214c20484270776 0x14c00285250f9a 0x16c2eb871c80b7 0xaf401c81450a4a))) (q (q (w 0x16e02980050156 0x102c2928ab10e39 0xaf402d80db01ce 0x70c02980050156) (w 0x28c4152405b8072 0x17a42f58113035a 0x64c27d84ff02fa 0x32c17a82af04ea)) (q (w 0xe42918409119e 0x1664029800500b6 0x110201cc03900b6 0xe043dc40538222) (w 0x2ae02381aa80b7 0xe6c2f3803b1421 0xd0c43d88ab09ee 0xe429684f300b6))))))))) (q (q (q (q (q (q (q (q (w 0xe6c01d89fe80b7 0x14bc1a1887b08c2 0xff4272411389e6 0xe408987b8828b) (w 0x105c425416f80b6 0xd8c4f6419b81ea 0xec21b41a5837e 0x6ae1a688df0077)) (q (w 0xa3a15fc0390f6d 0x20320e2c323038a 0x4da18bc5c70f3a 0x6fc19cc2a90b52) (w 0x94612889ce86e3 0x71439083c10f7a 0x44c3c587b30c5a 0x444087806b0072))) (q (q (w 0x1adc19041c5824e 0x1d8a1c0c1dd063e 0x71601c81c50226 0x18b40ee82730641) (w 0x19dc104812700d6 0x1d743bf87750292 0x43c088886b038a 0x5bc2d982c10baa)) (q (w 0x68419c41c58242 0x9842548273839a 0x19dc3db81f90a56 0xdc4372433990d6) (w 0x1c140498159020e 0x23cc435867703f2 0x14ac1308272876f 0x21ac33b81f9076e)))) (q (q (q (w 0x5a4250867705f2 0xce42d982c110d6 0xb040e2811d0072 0x1cea08ec16f0b66) (w 0x225c192427388c2 0x4fc06980a5021a 0x55c0ac80bb0286 0x19da069c2f90126)) (q (w 0x101425480d310d6 0xb0408980390df6 0x474091806d00c2 0x1b3a086c16f0b66) (w 0x24c0ac810706e2 0x19dc47981f905f2 0x5a437984a10e5a 0xb0401c810d0ec6))) (q (q (w 0x4360e2816f0b66 0x132c08ec0a502c9 0x13cc297887a82af 0x158c1a484fc82df) (w 0xe40898718838b 0x14d42db410d821a 0xdc61c981e48673 0xce211fc23f040d)) (q (w 0x171449143398c36 0x4ec2d4851b0f2a 0x148209dc1b50bde 0x7721c9c9e907c2) (w 0x65446f43b784ba 0xfa41b843db89e6 0x2014146879502fe 0xdc60da826d0b5a))))) (q (q (q (q (w 0x1e544a080850661 0x5ec2d6827d06e2 0xcc43ca43718ba2 0xa1451f440b866a) (w 0xdc63908370850b 0x5741e3814b0869 0x2a643ca824d0d0e 0x17142d685af100a)) (q (w 0x6d417c82f10352 0x1284398813b0942 0x1c842e8413b8e42 0x20241e388f0886b) (w 0x16bc2f881f509ba 0x128421a85a90b5a 0x52c42544358e42 0x7d412684dd02ba))) (q (q (w 0x19e42d685af100a 0x17a417c82f10352 0x128439881b5086a 0xdc43bc813b0e42) (w 0xc5c338413b8072 0x12840a5c617093a 0x4ee09d810c82bb 0x7d618f83b70645)) (q (w 0x43608685310275 0xe040fa81ed0781 0x25ea0fac62d0277 0xa2a17cc2dd0632) (w 0x16b4152431784de 0xd3c2b682fd0a42 0x1104222882b0ffe 0xdc607a86f88633)))) (q (q (q (w 0xc8a1c0c0f50f49 0x82e172828f0416 0x43406d84a11439 0x6400e832e876f) (w 0xd261a683490762 0x38c08f806703e9 0x4640fa443581ba 0x7d606e80e30222)) (q (w 0x212c1b185ab0f29 0x11fe23085370d46 0x101406989110255 0x18b403186fb01a7) (w 0x36c030811f0276 0x1e2c25480dd01c6 0x34a248c73d0f66 0x4940b486fb0116))) (q (q (w 0x1cf425480db0922 0x1edc3d9878b03ea 0x1642069c10d0072 0x17f44c58a850772) (w 0xc7418c830105fe 0x73414381810342 0x9842958435039e 0x7d406982c10ec6)) (q (w 0x1e2c3d987b90f6e 0x34e0868039076e 0x2440fac13f0da1 0x11fa18cc15502b2) (w 0x44c01c87790e62 0x34c3bc810d01b6 0x44435040d38072 0x44e0df8862821b)))))) (q (q (q (q (q (w 0x12bc2e48415111d 0xce619c80d2886b 0xce406985b300b5 0xc7c17f89cc80b7) (w 0x12a40a540d38646 0xe41db873d0f7a 0x5ec549405b80b6 0xce62d586668297)) (q (w 0x11fe25a840f0881 0xe402d83b70e31 0x154c1f984e080b7 0x16a1dbc5ed09da) (w 0xfb4272449181fa 0x98413286f2893b 0x76615a81d889bb 0x124423784af141d))) (q (q (w 0x27c05d449180b6 0xd8c29786c88a03 0xe4254821709e6 0x5541d781f48a6b) (w 0x11bc29a80318062 0x7d601c84a905ba 0x13c409680810da1 0x27ac136828b01b6)) (q (w 0x16a096c2b503b2 0x10c3c644f188de 0x5b406d821710d2 0xd427e4217822e) (w 0x9f41db86d10bd2 0x17140bf8229075e 0x18417881cf0376 0x1ecc10b812f0062)))) (q (q (q (w 0x1d8c13084f30e7a 0x12a42788039025a 0xc7417e83010a56 0x7d4096876304c2) (w 0x1ef43dc87790f6e 0xc601c805b0922 0x295a096c65102d5 0x16c01884710c36)) (q (w 0x7d6297838a8063 0x85e24c8415085d 0x16c205ec0610179 0x5ec0be83b1082a) (w 0x171c188873e875f 0x11c6234887c8623 0x16040de83670a41 0x12661d88332837b))) (q (q (w 0x23ac2d381750032 0x12841a488f10336 0xd2605483f082eb 0x10ba055c0ab0391) (w 0x164a278c34308d2 0x14d62b7837f1632 0x19a22adc23913a5 0x23922bec1030562)) (q (w 0xdbc3ec406b80d6 0x160607e843686df 0x12bc2c0459988d2 0x13f22c0c34308d2) (w 0xd0c55e45b78b56 0x2b615880ac8baf 0x11a4046853d071d 0xbdc42c45e38686))))) (q (q (q (q (w 0xe222f2c4af0212 0x7aa1c4c53d0686 0x1b920f5c08b0a7a 0x4da2f3c079010a) (w 0x14f443d45e99222 0x1c7429287228bd7 0x6419c84708bdf 0x85c1c583e106d6)) (q (w 0xd0c234808d0bc6 0xf8600983328673 0xfdc19180b1039d 0x1a9c35782150426) (w 0x2a141dc83290cfe 0x15bc13088dd06fe 0x185c188879688e3 0x17c43f3875c8623))) (q (q (w 0x16ac2d3829509fa 0x22407545e381b6 0x287410b85e30ac6 0x1284230834311da) (w 0xbee2cf82fa8bc7 0x84c35783ab039d 0xee419486a70cfe 0x15bc46e837f0b26)) (q (w 0x17f620a88c28757 0x158c1db83e3123d 0xd0c10b80870bda 0x128447685a708c2) (w 0x166439143b78bc6 0x160439445998686 0x17c410f8af68c3f 0x187c1bf855309fa)))) (q (q (q (w 0x187e13083430502 0x17c2312c83d0e51 0x642b181c50c52 0x1dc3d4838706ba) (w 0x85c0808a710df2 0x16ac2d384610686 0x40625088ed082e 0x1894080871f08e1)) (q (w 0x17540b685990c3e 0x169c50e80870072 0x40625088ed0b56 0x71618581b90559) (w 0x1d3c47581370dca 0x1b5c0dc886288e3 0x169c3ad88eb026e 0x26341d54599882e))) (q (q (w 0xa0416085988757 0xd2230fc1170b66 0xd262b6835d0996 0x158c36b85910032) (w 0x1e2414a810b0aa6 0x9841d580230c3e 0x185c080836f08e2 0x169c2d78417076e)) (q (w 0xd0c4768a1d042e 0x21c2f184a108c2 0xc2c15341018baa 0x16cc14082c1026e) (w 0x23b42d785a70e8a 0xeae08085810942 0x164401587a90691 0x42c2a985630666))))))) (q (q (q (q (q (q (w 0x9841d5877d052a 0x23b450e8217082e 0x1f4425084610686 0x40432487670e8a) (w 0xa5612e837e8203 0xd2606e80e30c59 0xeae08883530889 0x1e0a1dbc98d0f3d)) (q (w 0x14f419c44458bca 0xdfa19cc1010872 0x198412e867f0ab2 0x1bda2c0c1a714aa) (w 0x85c2d586670112 0x11841a1853d11da 0xce608083390942 0x178e47685ab0bd5))) (q (q (w 0x9bc11b45e58326 0x85c46b8174846f 0x128430b84610686 0x8c0f0838e82eb) (w 0x23b42f182170b32 0x5d423083430a7a 0x11c2011c1010942 0x23b40cd85a70b5e)) (q (w 0x14d20bac4a108c2 0x18ac55686d50626 0x31c1bf41e1846e 0x784063c25d05ca) (w 0x14342cf8597100e 0x7862b782370b02 0xa2c29f82c90279 0xc13880dd01a2)))) (q (q (q (w 0x954242830281a3 0xd0c1ef413d83da 0x7844c883f308c2 0xd4421d80d1027a) (w 0x70c2ce882b069e 0x3462b788dd0a0e 0x10f409e89b703c1 0x7862b788dd06a2)) (q (w 0x12dc0f6c3010b01 0x165c2a38665100e 0x8dc0f085110a16 0x141c46e80d1021e) (w 0x8c1db81750ade 0xce408081c30baa 0x17542f281488047 0x10141c440d18942))) (q (q (w 0x1840b481090dea 0x16740918121069e 0x26e42c0414981b6 0x10f409e81ff136e) (w 0x4f62b788dd06a2 0x201c25b82ff03d9 0x142c2cb85470cca 0x28740a4813d0a22)) (q (w 0x11142b7850711ba 0x175401180d1076e 0xce408084a10386 0x1b943d4838e8047) (w 0x85c20b81950bce 0x11841a188ed0bc6 0x128401185230a4a 0x199c00c40238202))))) (q (q (q (q (w 0x66c10b85ab0666 0x14f4476808911d6 0x1d1408084610686 0xab2011c0230942) (w 0xabc0ef40d1837e 0x12440114101836a 0x1ea41b18384827b 0x23b410b80f70666)) (q (w 0x6742508461143a 0xd0c2978177027a 0x1da2011c02302de 0x14dc28e40f78dde) (w 0x14b41cb413d86be 0x5263e087e508ba 0x5243ee836f01ed 0x208a07bc7c10f9a))) (q (q (w 0x115c4a781498b5e 0x77e29287d882eb 0x5d63e081750fc9 0x64009801d0d99) (w 0x6400986cc83c3 0x29f4547873f094a 0x13144b285c70e92 0x185c4b283e9061a)) (q (w 0x7b64a384c50e5e 0x1f743b485290a15 0x151c2a282b3055e 0x85c4f9877e842f) (w 0x251c1a781ed0fc2 0x5d42a4854308ae 0x3de07b87e50f82 0x2b8417e84b30c09)))) (q (q (q (w 0x204c3e041758556 0x85e296851883db 0x684289835f0f99 0x112c1a785af055a) (w 0xbf42a38545089e 0x115c3f0854512ba 0x78211bc7c101ee 0x2a8a137c495094a)) (q (w 0x1f32164c7c10b5e 0xab40da807b03be 0xbf41b787690592 0x3dc2a285490c02) (w 0x10640f881e080f7 0xdcc22440f78b4e 0x186c27185b501ee 0x9bc03d87dd08b2))) (q (q (w 0x131c3e081ed046e 0x149c2c8407b8f82 0xd7c3be40f784c2 0x516265814483bf) (w 0x163a0f0c49509cd 0x17b43de8553127e 0xfcc02d87b70622 0x50c27487af090e)) (q (w 0x1254422873d1122 0x14943db41ed8b92 0x16c22b87ae83e3 0x7840f681f10f62) (w 0x10d42e48495108a 0x16c20f6c1e108de 0x1dea11bc17b02fa 0x1b42137c7790072)))))) (q (q (q (q (q (w 0x7b2164c0230072 0xd6422441ed8982 0xc460eb8600861b 0xc3626184570619) (w 0x20c453e89e30665 0x115c1fc8359061a 0x130c4fb430d8986 0xe4192433988ae)) (q (w 0x126c2fe435193a2 0xba4170898a86df 0xe26305858686e7 0x7921efc4c50f31) (w 0xd60ca84fb006a 0x1a3210bc4f3042d 0x260c225443585d6 0x36221dc5a70b76))) (q (q (w 0x62a06cc41b04fa 0x4041578275126e 0x19d436f85608203 0xb7442482988317) (w 0x14b427d443d8502 0x1126173831c888b 0x133a238c16911f9 0x13fa242c877096e)) (q (w 0xa2c0bf859b0b72 0x102a243c2e7051e 0x6d40f382db0102 0xa3a040c1d9056a) (w 0x13c406d85ab15ea 0x177424485530bae 0x14720ecc3430bbe 0xd7c16dc17902fa)))) (q (q (q (w 0x8c137440b8e82 0x183c3a9426f8ef6 0xac443544918e1e 0x129615a886a892b) (w 0xa72278c40314fd 0xb7417387311092 0x2a9a289c17702f6 0x206c25c4535877e)) (q (w 0x151e262872e8a8b 0x102c002816f0da1 0x5c008801b0a5e 0x5ec545454982ee) (w 0x112437c456182f2 0x19340f282bb049e 0x4400d864b011a 0x148c0bc8177002e))) (q (q (w 0x1932127c7450a92 0x158412742bb856a 0xb24297840a849f 0x4400d824f0eae) (w 0x762127c745002e 0x40c37c828b0b36 0x5c008801b01b6 0x1b4428984690e72)) (q (w 0x1d5c0bb8523000a 0x5c008801b0592 0x5f40bb887a83b3 0xaec396440b83b2) (w 0x102c39e80050a52 0x1c3c24881d9049e 0x6c1ac88a683b3 0x1cc2127c0170022))))) (q (q (q (q (w 0x1b9215dc70f092a 0xbf4173831d04c2 0x1b3c0bd8179055a 0x6c00b8011094a) (w 0xcfc2b184fc8817 0xec2248c17d02ee 0x12441ac824f0832 0x106426a83b0849f)) (q (w 0x1244127844d089e 0x1b9c22f840b0eae 0x93e00b801b0022 0x2a7a1d8c4a714d5) (w 0x102e0b283eb07de 0x1c3c0ec824f0575 0x93e206842683b3 0x241215dc49f1255))) (q (q (w 0x13e42b5817d02ee 0x12460be817703f6 0x125628689ef0a15 0x1b9a252c5390921) (w 0x21ec39e803914a2 0x5dc00b80110036 0xeba289c53902fa 0x128c21b43af8b4e)) (q (w 0x146c1cb89228a93 0x139a2ccc52d122e 0x186c289459d8946 0x148c24844a5894a) (w 0x144e24984e68923 0x1dda0a5c1790295 0x187443b8489098e 0x13f22dac5d50eb6)))) (q (q (q (w 0x13942b58489028e 0x7c22b84050762 0x7ec2da84c504b2 0x175439e817d02ee) (w 0x5c00d8011094a 0x19d436584b8828f 0x1fe42df847b0a9a 0xc540a5875b0b7a)) (q (w 0xba417084390e92 0x22dc3678261012e 0x5dc0bd829d01b6 0x6c008873d02f2) (w 0x25e0a382dd002e 0x15b43a284470a41 0xfcc2c8837f09ca 0x17c411b82f90aa6))) (q (q (w 0x12943d2817d02f2 0x51e00b801b0022 0x131c0a384570875 0x1584130831d0642) (w 0x19b43ad88b70d9e 0x25c3ab82f70952 0x5c00d801102ee 0x1d1409e872c812f)) (q (w 0x5f40bc85250a56 0x6c00884a50f4a 0x128c4cc4147802e 0x25e0ec8147012e) (w 0x10c4044833d075d 0x4242518461086e 0xb2424880050da2 0x12943d280970e82)))))))) (q (q (q (q (q (q (w 0x25e00b80110036 0x18b420784b500a5 0x38c07380dd091e 0x187413940538d7a) (w 0x21dc12c801f0912 0x764173814b0eb6 0x25c37c82c90eae 0x6c00884a50f4a)) (q (w 0x16244974147802e 0x1cf421580050966 0x21dc2ee8489028e 0x52c3ad861d0b7a) (w 0x7641738259003e 0xb243ab80970df2 0x6c00884a50f4a 0x11c0914147802e))) (q (q (w 0x5de251832c808f 0xb041428a6f0dd1 0x5ec43582ad0ac2 0x52c3ad811702f2) (w 0x4425281d9012e 0x240a04bc0170036 0x7c0a5c4050952 0x7640a386e70a9e)) (q (w 0x1d5c00b801b0022 0x240a008c561012e 0x116c4304017880a 0xcc42638450803f) (w 0x176a04bc0110666 0x61c14441478aaa 0x37c072862c82f3 0x5ee251842e81bf)))) (q (q (q (w 0x161a0bec2770bb5 0x61e28e8519048e 0x19ea0fdc0db1265 0x128c47642378a72) (w 0x1e9429580050da2 0xccc1978335046e 0xe841d3809713a2 0xbe62ea8011075a)) (q (w 0xd4447884630f21 0xcbc17c86d30592 0xe9c04b89d10666 0xbe600883ad0742) (w 0x19ec23382c90f49 0xcbc19a853d085e 0xeb404b89d10666 0x1b3c00883a1074e))) (q (q (w 0x1d2164c4a305f2 0x8dc3d280090a4a 0xcc419786cd066a 0x274436882f90d9e) (w 0xeb404b82c906a2 0x2600883a70742 0x10ba03ac2e704b1 0x118c0bd42c988ce)) (q (w 0xbe6232854882f7 0x24ba196c61703c1 0x188a19ac54d0ae6 0x186411e433d81ba) (w 0xeb60098008847b 0x1ea400e83af923e 0x1cc280442b87fe 0x10ee2cb85de886f))))) (q (q (q (q (w 0x111e1fe8403130d 0x12461a18a9511d9 0x112201dc03f0075 0xfb4227403f84c2) (w 0x124c00944a587d2 0x161a01dc03b093e 0x83c191424d849a 0x133c2ee420f842a)) (q (w 0x110c3ef83d9053e 0x1684138880b01c6 0x856144828f0b36 0x28ba14fc41713c9) (w 0xb4c0ac44cf81fa 0x122421d42d382a6 0x148c19b84868877 0x111227ec00510a6))) (q (q (w 0x3f417c444589e6 0x15862518b2285f3 0xd6637883590025 0x4f437c827f0265) (w 0x13cc32e8ab703e6 0x4ce2918659057a 0x4f620183fd0191 0xab20f9c0f9025d)) (q (w 0x142c0d0834f10b6 0x1a2c3c3427f8a1a 0x13cc186818687fb 0x1be2201c35f0a66) (w 0x1cc4201458993c6 0x113c1d886868807 0x11641fe8a6f05fa 0x275427445b58efa)))) (q (q (q (w 0x17260a180c88b73 0x73a0a8c14102a1 0xfe405045d782fe 0x92406440a18786) (w 0x4a430a43c387f2 0x178e25187788253 0x1de420a80a111d9 0x9ae2b7826a8bcb)) (q (w 0x32626884d50191 0xff43c2813304dd 0xb42bd41338baa 0x15b450c88a2805b) (w 0x1e1422b826e89a3 0x1e2226ac5d507fa 0x9bc2b684d10a8e 0x13462ea83fd0f0a))) (q (q (w 0x1cc42a383b507bd 0x17541fe878504de 0x14bc123851c876b 0x160c2c3835f09e6) (w 0x9fc0ef844e848f 0x17fc17e8597098e 0x271c15641df8c0a 0x9ac28882fd0342)) (q (w 0xd3c1af877d07bf 0x1e240ef84b3089e 0x1e0c26a84d1076a 0x17541fe878504de) (w 0x20c50241338266 0xd0404c83ce83bf 0x13cc2988ab68133 0x13ac05084e68683)))))) (q (q (q (q (q (w 0xed61b4844c8143 0x134620b80f5144d 0xd84227882d0191 0x23aa064c41308aa) (w 0x41c1b844138946 0x1402064ca9d0192 0x2942e4405780ae 0x1e1a1b8c16502c2)) (q (w 0x92c2c344558266 0x2d41fa808e89ab 0x38c19e408f816e 0xb4410d823e816b) (w 0x22c42cd8434816f 0x8fe20084368437 0x157219ec9c9079d 0x9ca200c62b0daa))) (q (q (w 0x8c3c542738946 0xd8c3a645478f4e 0x120620e84808abb 0xa8c18384d50a35) (w 0x160e13a80e10532 0x6ec492824b0559 0xfa416885828b93 0x9d4279851d055a)) (q (w 0x105c2d381fd0036 0xa622c1c0d50836 0xa6613a82d10546 0x13ec27c83c70ad5) (w 0x1fdc177829105a3 0x169c0fe84f301c2 0x146a070c41b082e 0x35407082990b06)))) (q (q (q (w 0xa4c16840e189e6 0x172c16a86330fee 0x7f407085b105ae 0xa72070c27509e6) (w 0x66427c822701e6 0x9d427981bb040e 0x1352148c0e10036 0x35415685b10c12)) (q (w 0x146c28e83e904ea 0xa7206ac4f30522 0x89e0cc84f9044e 0x35411385c9040d) (w 0x9d4279801b01c2 0x356279855c8037 0x26fa008c0110e9d 0x15ac33d84f90aba))) (q (q (w 0x173c2d8841f0746 0xcac00d827509e6 0xf42ae832e81c3 0x13cc0cc822709f6) (w 0x61a148c01b04ea 0x13cc06a8331074e 0x18ec14880e10036 0x4413a85c909e6)) (q (w 0x13ec46f832e81ab 0x6fc198819d01c3 0x6c279851b0a32 0x1b92149c0d50022) (w 0x3840ce82998012 0x89c21684fa81c3 0x182418385b10332 0x14742e482ad1246))))) (q (q (q (w 0x9d427980e1037e 0xa4c06a80110036 0x89e1b4874c81ab 0xa7427c82ef0ad5) (w 0xcbc01e89bf0696 0x25c372403d89e6 0x81c01e84fb033a 0x147416d81bb0522)) (q (w 0x354113801b04ea 0x14bc06a835f09e6 0x50c260815e8037 0x66417a829c807b) (w 0x174c1d48586812f 0xa4625585f081ab 0x3ce07981050531 0xa4e38c80390e35))) (q (q (w 0xb463b180390ec9 0xa640df84f30a11 0x1e14002877a85ab 0xe43e342d78ef2) (w 0x8042e942db8f72 0x11dc43f42019246 0x1804118858d07ba 0x17544ca831d0c06)) (w 0x21dc2de89f3077e 0x2ef85ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,1135026966690889852),(4,80273342496881),(5,12148088980),(6,138553096544380),(8,163),(9,119860593524869),(10,14698045584),(11,14765711505),(12,119860593524871),(13,1892533),(14,119860593524883),(15,14430027929),(17,139102516093015),(20,88253540411941717050294276),(21,1035947774888738918),(22,3911115110478942609429),(24,1144053409076641879),(26,8560307160485383684229),(28,16979255381),(29,972894631326163077),(30,1794190),(31,563012079989465129),(35,175654130839355399),(41,8214690354359640390107274043138069),(43,936858133631959175),(45,1139537711398584407),(53,238713322386694149),(55,9371990951566763212966),(58,563012079385255953),(61,876630),(62,12148088985),(64,8560329674634894262425),(67,92367097765991),(68,14765719759),(71,5435965562736259462538561948024836),(75,1139510223473844372),(76,1062970472298815621),(78,553977392339886100),(80,1153043564894519348),(83,138549807710341),(85,727940178934465571109608914953),(86,12147957908),(90,14499438108649850052614),(91,105016045478050),(92,792729751416569992),(94,7674638247921714298889),(98,1044925281892851804),(99,38387859393793700307288109),(100,118211795648564),(101,12617949353),(102,14905541237437054664757),(104,127006345150599),(105,14905541226988136898592),(106,9372081034555299414190),(107,117661972979867),(108,118207835963539),(111,14942245541958624911366),(112,70126036425336046155350150),(117,981897982156013608),(120,14295441555),(121,12147925126),(123,508967238280994857),(128,1139537711465832610),(134,391835709717291015),(137,127007754485895),(141,8389484597),(142,122059683774609),(148,9408965503957450866842),(149,9335043388884110295188),(150,224852342669328),(153,16980017204),(155,1139548159443583138),(156,210474592093025682629977063430),(157,14905541230839514701856),(158,981899629812654132),(162,120960776265873),(163,563017031214661709),(164,17114489016),(165,16980304017),(167,122057469034658),(168,103366643581068),(171,13893091473),(174,1148557008704282786),(182,548888),(183,15503892644),(184,26643054691),(185,129755728085129),(186,7969961814928621822062),(187,1761493),(188,88253798679875045894193156),(189,136903493566660),(190,2535603291981593446170170386497582),(195,9371990951566763475142),(196,1315079681447600132),(197,37480722275684918933962796),(200,14631444613),(205,139102718173331),(207,810742502202318980),(210,15503335559),(211,1324083581899038726),(212,12819202210),(213,8560307184677793996933),(215,8560118008751278293127),(216,1117012568382750840),(222,1040455772629491847),(224,1035923583082487942),(226,11946811527),(232,972894631460651144),(235,554003234286264358),(236,1335320),(238,1819524075560099884),(239,950348592085876873),(240,1153060607727722712),(245,1139511872942579857),(246,1153060607525593172),(248,954829648503300180),(249,118757524570245),(250,1040450274467545224),(251,136354274590840),(253,972894630654484501),(255,4685981958661636603942),(256,9372081034555299676359),(257,77077581330112742876848290),(258,32038674249289998237212676),(259,102266259734690),(261,29140078297108),(263,7315234848),(264,1148517422460141730),(266,2535556242401123408411066957504534),(267,136905171460294),(269,563012079385419817),(272,77077581330115491655917730),(274,69827176136751),(275,1044962122311327879),(276,16845881510),(279,69827176046639),(282,88859885128367218314510342),(283,1135044010463297732),(285,122060555886737),(286,140204444451032),(287,112709673779335),(289,70124929224335269256724533),(291,139654017507534),(292,15503941847),(294,139654017433743),(295,50583239294995),(296,69822142816288),(299,68726725247029),(300,62126433706001),(301,32988368936977),(305,4169432557562009690129),(309,4685981958661636407358),(311,1139528365549494324),(313,17181614225),(315,309519165997544756919495245870),(319,65289927214886079861416034),(321,1135006621832806424),(322,139653480439977),(328,9335178530960543686844),(329,1139528367697231896),(330,4686017992406793510957),(331,16913375373),(332,9798992004),(333,17614360255194815450199064448174727207),(335,972894630655205523),(349,140751985615053),(350,1035926878462746676),(351,139102448910423),(353,139653480300713),(355,2804215871770080878596),(356,1121517267790217412),(357,631419546256333135840313393314),(358,5704802357),(359,136354408792184),(360,1139528367697362984),(361,9298149904035225960588),(362,127006881759364),(363,9150548947440507879476),(364,563017031214342189),(365,1139547059529613432),(374,103915996954786),(375,4686036000755170132021),(376,139100905914530),(380,14295793817),(381,468430990323638319),(385,572019282331631663),(386,4686026999605779816518),(387,140200551743650),(388,17114579131),(390,127557778923682),(392,4685968447862754230310),(395,32989308690452),(396,66498742345049960996716628),(397,25692699171557777468342276),(402,981901280825409620),(403,14832746643),(404,572019280922157135),(406,1148557008100352216),(408,896305396087570564),(409,950348591616016516),(410,4686036006805034360880),(412,17181630671),(413,178125984538628),(414,584376010969011970168549965992),(416,127008022798471),(418,563017029469773901),(420,14942159966418879291398),(424,9335034403677772824780),(426,1468220762757849094),(427,1468229558850871302),(428,981902929958592674),(437,1035945575865442438),(439,17114554581),(440,8191273207516709920820),(441,2576175536713622981926657091674158),(443,508966138500735024),(446,1148544912465641617),(447,4686017992406793510960),(448,9150544409203177455736),(452,1076482920314036398),(457,76775312959219435050483878),(459,140204444549336),(461,76473118397796776538341508),(462,15053020595190753755202),(464,923326993851793540),(466,391835709247488007),(467,932334193106534532),(469,463922444504342535),(470,8043708269820587851889),(471,981897982155833478),(472,14899937485),(473,127006747730084),(474,1040450275608510599),(475,69825968529475),(478,15503532167),(480,1819512527668027438),(481,8523364150886354288692),(482,14899962046),(484,113260906021007),(486,9445872495206566863053),(489,815235105438089240),(491,113809185407112),(493,1044962121438535813),(495,4503229787092090904643324586287174),(496,65894242622850079749456006),(497,140752254075087),(499,1035950524204638342),(509,1153043565163176081),(510,136901278269492),(512,37480832969676652747800620),(513,9372067512759690362932),(515,122060556402833),(517,1148539965200261310),(520,549493036447842323),(521,14497259653),(533,14631444686),(538,562979093835259945),(539,114358941220999),(541,121504424288316),(542,6789217068524472270909),(546,136904701411492),(547,1144034166146474110),(548,68723637919792),(553,139102651064468),(554,12080611380),(565,136904768659609),(568,32988100501521),(569,136904633950310),(570,563009331076177940),(572,68726724927508),(573,52232909922324),(574,563009332753899545),(575,69825095983126),(576,1017935026518900883),(578,1010197460063820031813394907196),(579,1044942874078519316),(584,8560280159229322788996),(586,98531513050719486512644174),(588,65894242622850078675615876),(590,1076481271717822671),(594,131406136795343),(600,16980222097),(605,1148555359369806014),(615,14295441544),(616,14765695123),(622,92368641335345),(624,508966138500743209),(631,122057334734993),(632,122060287877265),(638,4612231001816760229908),(640,936828446482432135),(641,70126184012817578937352326),(642,15839076485),(643,4058752127208035393543),(649,1153043565096141013),(651,3136216737647807332357),(666,32947139713126520442175554),(669,2039977),(671,10773137257317103992836),(672,7342632901535245418628),(674,32040039506532928642973762),(675,558512880086581315),(676,118761551593620),(677,1040432680335081608),(678,508963938873499696),(679,62126567923729),(680,2535563671855448907461402672087084),(683,33853944816841031409844268),(685,4649079464411789738028),(686,127558852821127),(687,1639371844329504812),(688,14899912912),(693,138554371571884),(696,4169432591651031081001),(701,3911115110478942609412),(702,117110136389785),(703,140203303690415),(704,11602018595223797224461188851084425750215154524166),(706,16040902799),(707,139654017433774),(708,574469467897412983883866095668),(709,4686036006805369921598),(716,9187519004480590168230),(718,140752388292821),(730,616563660990069959688805294132),(731,129756533653668),(732,9445732879214299815996),(735,572024230469156911),(736,6198795139782940868648),(738,15503605935),(740,127558852427951),(743,1148555905367113890),(744,139653480333481),(747,743151116342337544),(752,9298203972522273767557),(753,121508115152948),(754,986403229439524916),(756,626473225859632567496677138568),(757,124259109511332),(759,1035911485299957784),(763,887308094182588581),(764,15503769769),(765,307041169597790880169370075156),(774,2097401),(775,2039961),(776,9445881522747390787746),(777,15053475467550016503874),(784,1751936540138848260),(787,1787965337157812228),(789,1751958533056086060),(790,1823994134176776196),(791,3318039),(794,19948751844240868136501252),(795,3318025),(796,1116976830026424440),(797,127558516908165),(798,3318029),(799,144128933447737351),(800,9335043388883439091857),(801,756688308402987032),(804,1035920281392980070),(807,3318049),(811,3252517),(812,810740300024455220),(814,15503532165),(817,3252519),(819,139103792021709),(821,1769972931565568044),(823,1783483730447679532),(825,1819512527466643500),(826,1842030525603495980),(829,1135034664614461636),(833,22541666254865),(835,13691838654),(836,139654687866904),(837,2072825),(839,105015844151461),(841,3318085),(844,3252551),(846,3318087),(850,14610298737421724516418),(852,34087612129297),(854,68727060545581),(856,4169459613796068098093),(857,3318097),(858,38387564205351728073662512),(861,140204511641822),(862,3318109),(867,3318111),(871,756685010740740136),(873,1134987379439861884),(876,140202699489415),(881,1044959372860661893),(883,963850593599782998),(885,684627416702812184),(892,810728206269186100),(906,6788973838407178182750),(912,2089213),(917,9150242661430939549736),(919,140204713033950),(931,11812348037),(933,4612235519711716900941),(966,2150098844208105591415721020260358),(968,1117012568181407864),(978,1116972980930379896),(980,14631444615),(982,7859069664260307075112),(993,468400752277233669),(999,1035923583082487951),(1005,1135008823070654488),(1009,1035949972837957799),(1011,103914922221588),(1019,12752191669),(1020,69827377741886),(1023,69825297276990),(1024,382838957635182617),(1025,131401304367238),(1027,572024230469492798),(1032,6936791021115222950025),(1033,1761487),(1034,972894631594459269),(1035,119307280253012),(1039,4464621033075656753200),(1040,17114267814),(1041,17114267826),(1042,1044962122311327910),(1044,14430126233),(1046,118761551708365),(1051,118761551667348),(1052,96113661366432238636785710),(1053,136903694680233),(1056,12349513901),(1057,104465954054279),(1061,1139529467276443796),(1065,47834460618772),(1073,14161477798),(1074,382843355748802580),(1075,140754468946101),(1076,29140078370836),(1077,1507491),(1079,14295908505),(1080,4021858607171692167176),(1081,62126568054816),(1083,69827377725500),(1085,127558517170340),(1094,101167217803412),(1096,16980336855),(1102,137454121795771),(1105,1035926878865449012),(1106,69827377856604),(1108,382851601616109593),(1110,68723033899040),(1111,563012079385387040),(1112,68727664943149),(1114,139105000063164),(1117,815243901531111464),(1119,563000536660877337),(1123,382835108740366361),(1126,1139538264241578148),(1127,108307600261140),(1129,414379000178581529),(1134,69826371084375),(1135,1044959372659425413),(1136,140204511707358),(1137,62126433837088),(1139,563000534983155732),(1140,12752191539),(1141,120960776315013),(1142,14765695186),(1143,137454121820307),(1145,1745043),(1146,120960977436820),(1147,14899929301),(1149,572025878461669447),(1151,572025877991931983),(1153,14765711568),(1156,1067415241476603952),(1157,136904768684213),(1158,8560262142083107954821),(1159,2039992),(1161,572024230469492830),(1162,127558852591782),(1165,120411020517574),(1166,118761685827731),(1167,119860593524848),(1169,139654017376430),(1171,8486452634594114289798),(1174,140754468667597),(1175,69827377872990),(1176,140752186966231),(1178,136904701575352),(1180,1126004373065261234),(1182,62126567981073),(1183,1035944471051493460),(1184,1044962122310688903),(1187,140202229817542),(1189,9150521906049252991096),(1190,8560329700476370092167),(1192,12348547111),(1193,4685981960860727042096),(1195,1139531664621265005),(1198,69827377872958),(1200,138004548583588),(1201,16711876777),(1202,1153061709319749822),(1203,1076490610653593648),(1204,752191854459879465),(1205,7822234720708013883476),(1206,138003206561990),(1210,14429888659),(1211,3173137230899041058820),(1221,2576128491667288936085707345477676),(1222,572019282063188035),(1227,8389484636),(1229,118761685901510),(1230,68725651243067),(1233,103366241058964),(1234,127008492937429),(1241,468430992672219143),(1242,382828510462550021),(1244,8523595835),(1245,108307734503444),(1246,98967322140813),(1247,108312969494662),(1249,15503909077),(1250,572019281391763503),(1256,981902380337037398),(1257,4649056922773817245740),(1260,67103352950386161726840870),(1262,8560329703775375245478),(1263,1022438075987951764),(1265,1044953874766020741),(1267,972890232742617221),(1268,139654017458350),(1269,127005942497449),(1273,68727664902197),(1276,17181638863),(1277,572025879736934494),(1281,7342560826347343609896),(1283,572019281996005438),(1285,136905037242564),(1287,120960776315028),(1289,136904701427847),(1292,15973802199),(1293,16711868600),(1294,14765695124),(1295,137454457340082),(1296,2039989),(1299,120960574963860),(1301,1148545463832297679),(1305,118207768854664),(1307,130857454854359),(1311,15973802153),(1312,8560307171481238175876),(1313,13893091503),(1314,2150158270771006118243477641109550),(1315,8560329700476840345736),(1318,129757943079076),(1322,32038674249289998237229062),(1323,140754200355032),(1324,139654017573038),(1330,1761415),(1332,1745044),(1334,495453140528029734),(1335,572025879736934462),(1337,990910679572709523),(1338,118761551200403),(1342,122060287959187),(1343,122060287901901),(1344,138554371571901),(1345,1126021967331868826),(1346,508967238012370985),(1348,14698610903),(1350,752158315597078536),(1352,120960776274015),(1353,17114218662),(1354,8560239617486827618436),(1355,118759605084295),(1361,14899929298),(1362,130306893258900),(1364,8744801644812892143752),(1366,163426221028544491710826299398),(1368,11342651540),(1369,4686022496006420889679),(1370,76473265944723366846775390),(1375,129757876076757),(1377,62126568210473),(1381,382835107062530056),(1385,8707908162161353261224),(1390,122058542735495),(1399,69827377856572),(1404,68725584339012),(1409,8523726907),(1411,68726725271643),(1413,15089828501747556081668),(1414,68726724976693),(1416,12752167081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd6249849f01d5 0x11a409788f30b81 0xd0c0fa432b8f5a 0xcac1b1807708d2) (w 0x1a3a0fac7110ec6 0x27ac15581e904f6 0x14dc04082b5011a 0x88c371819e8103)) (q (w 0x14bc0b7834309ee 0x15f40e1846909e6 0x20213dc11703b2 0x108413d81f5036a) (w 0x1e42040c11703b2 0x58a0fac493093e 0x21c32441418282 0x9ee29883da810f))) (q (q (w 0xcb2195c24b0711 0x11bc4fc432d897e 0xd2e230882c865f 0x62a1b4c4d90815) (w 0xffc1e1418b8a86 0xe8e2a184008713 0x1faa1e1c4f30b31 0x1f521edc7710a56)) (q (w 0x39c3c343e98a4a 0x26ec24344018e4e 0x102e002852301ce 0x102c20fc01b0cb1) (w 0x14043803907b6 0x1420f8086885b 0x108c1218256883f 0x562121c2e7066e)))) (q (q (q (w 0x87e4de82d3043e 0x95e14b8aa505a5 0xa62169c37b025d 0x28ac36c84bf003a) (w 0xb4c27684e50c3a 0x95c27f833f068e 0x90c2128489043e 0x107c14084fd01b6)) (q (w 0x13cc216864308de 0x148c204808707b6 0x21e2d98039000a 0xfa43f5421f9562) (w 0xd8c15e84fd0487 0x214c14c83370716 0x87c06d80ed01f2 0xe4002852300fa))) (q (q (w 0x1f6043808d08de 0x1401c801b0485 0x95e54985d0843f 0x444087813904da) (w 0x17e40da834f0886 0x90c10f87870802 0x102400287270f4e 0x2a4c16141398072)) (q (w 0x1574375827d0b92 0x39c05384f3036a 0x1429184fd01b6 0xe4043807d0272) (w 0x29c20585ee814f 0x21c03e8139000a 0xbb40d780f280fb 0x64c06582af0016))))) (q (q (q (q (w 0x29e0088523057a 0xa6209cc1b504ad 0x4e40d7c27d0cba 0x148c05384f30aba) (w 0x1f603e8087000a 0x109421389970059 0x125c26084e8805b 0x29e0088306810f)) (q (w 0xeba016c3450059 0x113209cc143027e 0x56210fc3310666 0x13ea0acc4a905ee) (w 0x2092121c52f068e 0x8fa12bc4f30a5e 0x118c11e423f812a 0x18741f142d38946))) (q (q (w 0x3d607a8a728667 0xd1601c80230f61 0x5621bdc18b0b1d 0x25d414c80f30122) (w 0x139c260802a8717 0x186c23184a907c6 0xe43d883450fa6 0x118c30d83cd0f7e)) (q (w 0xe43d883450fa6 0x12a430d84ed0f7e 0x1ec41a287d308c6 0xaa1d7c7bf0072) (w 0x12a444884e507f2 0x12f401543cd875e 0xae1d783cd0986 0xac1d884c7075d)))) (q (q (q (w 0xac22b83ae8057 0xebe1ec88fa8057 0xf363b880230ec5 0xf6e01187210f79) (w 0x144a1f4c4d30789 0x1864306440b8982 0x108e29d8770883f 0x7ca1e5c3cb1415)) (q (w 0x16a441140838106 0x1096293895283e7 0x128c0bd88eb1529 0xa0421181c30686) (w 0xdaa0bdc46d0a72 0xe3c1c28033088a 0x14e4236839f07fe 0x1a0c3844427801e))) (q (q (w 0x8dc279850300fe 0x14e4211800f084e 0x8de307872708da 0xdaa213c56f01ed) (w 0xe3c1c283eb00e6 0x1a0c3848405017e 0x13fc4de819f0432 0x13cc3ea84270aa6)) (q (w 0xa043f584230386 0x11b429c83970fe6 0x290411b860f0e4e 0xa0421181c3046e) (w 0x1f2420488cf0a72 0xff205fc17b0f76 0x3da05fc0bf1442 0x1c19f84ff0aa6)))))) (q (q (q (q (q (w 0x3de29c87eb0846 0x3dc369833f1219 0x2a2453e800d000e 0x15bc2368361098e) (w 0xc343f5841f0fe6 0xe1207bc7570a72 0x246c0068007067e 0x1d5c29c830d01ee)) (q (w 0x1132003c0bf08da 0xd7c18681870b56 0x107c23687570a66 0x3400387d4801b) (w 0x29a43dd4007817e 0x36c3078a210802 0xec41ac4007800e 0x2fe0a18a82801b))) (q (q (w 0x3de20a849311d9 0x5ee003807d0fdd 0x3be07f80ef0da5 0x3fe2e681430251) (w 0x45c3ed81030261 0x117c54b410388d2 0x40c3dd817b0f92 0xa0a081c1170fb6)) (q (w 0x3be08b810301de 0x13cc0b789690a35 0x23ac24841038a5e 0x1e144b184610946) (w 0x179409e412988c2 0x108423184a309ca 0x4f60dc82068263 0xff416987f90f11)))) (q (q (q (w 0x21cc3ae42378966 0x1bd2141c46312c6 0x8dc14181690262 0x15cc2a881468263) (w 0x18043fc82e106e6 0x16f4356831d0b7e 0x1a1c4018216828f 0x11b41d8816506e2)) (q (w 0x107c0a38788846f 0xff43ba877f04c2 0x183c38981310ef2 0x4c429d875c8263) (w 0x4a62d981288263 0x12dc25a82770b21 0xc0417f88a313f6 0x98409883fd0eea))) (q (q (w 0x14ec3ae877d0a4e 0x186426680a0828f 0x51e23681470f12 0x137c26d833f0679) (w 0x176c11b86870aa6 0x15b42b982170aa2 0x13cc2ae87750efe 0xff42de88b10a5a)) (q (w 0x12dc2a8817c842f 0x22c410b88dd125e 0x16f452b87750efe 0x4a43bc82ff0602) (w 0xff423683970f12 0x14ec0a3852d05fa 0x16d2094c7830262 0x1e24094877b098e))))) (q (q (q (q (w 0x100c3c1860d0c32 0x183430c81290ef6 0xd2c01d8a948253 0xd0c297867b073e) (w 0xee23084f302de 0x157410088ef0df1 0x28fc13d85f901ee 0x1de401d853709e6)) (q (w 0x4a43c2805b00fa 0xd437c403b822e 0xd042e8824104fa 0x13cc51f82c30a62) (w 0xd601d877b036a 0x72c10c80bd0de9 0x5fc4de85f704c6 0x94c2a840bd8eba))) (q (q (w 0x176c2c88209058a 0xe7c2a9856b15de 0x4c62de85d507a2 0x1e0c33d80bd09f1) (w 0x4c409487850cb2 0x1dd43bf85d512ba 0x1de432c87830eba 0xe7c09487850192)) (q (w 0x161c4f483ef08aa 0x13cc0d081bb0a2a 0xec3bd80350ada 0xec3bd82570f12) (w 0xd601d877b1432 0x115c1c4891d0b11 0x131c30e80a08077 0xd4389812908b6)))) (q (q (q (w 0x2043bc40a18266 0x1c4c094878500fa 0xd6050877b006a 0x5ca040c3010c55) (w 0x63c0f1854b043a 0x6d42fc85310442 0xd413e8a928143 0x87428240bd836a)) (q (w 0x1be40c6808503ca 0x14dc0da80bd077a 0x14dc10182ac817b 0x1cc405e8307036a) (w 0x173c44e40bd806a 0x19643c24131840e 0x13da099c0bd0252 0x14bc1a1810312ce))) (q (q (w 0x4cc16b878304c2 0x13cc09480bd0eba 0xd7c297803a817b 0x36201dc0bd001e) (w 0x106c16a40d9827e 0xd426b835f08a2 0xf7a01ac0bd0076 0xd3c35d87891146)) (q (w 0x20a4263801f0b4e 0x4a43c2852508b6 0x149416b80350efa 0xd43be81290f0a) (w 0x31200fc7830842 0x144428683af0aa2 0x68416081db03a6 0xbf418082ad054e))))))) (q (q (q (q (q (q (w 0x16f45378b031162 0x1df43ba877f1146 0xd415e8783003e 0x16bc22a81290f0a) (w 0xc3c26b84ba803f 0x169c00f87890077 0xd415e842105ae 0x2a8a00fc1290f0a)) (q (w 0x12cc55140bd89ae 0x7c05e878913f6 0x1e0c15e82d708aa 0x1e1401a877d0842) (w 0x12cc2b0401f8252 0x1e1413787870ff2 0x104a05ec0c90252 0x7c2f140c588c2))) (q (q (w 0x32600f877911da 0x1cc4081c1df099d 0x7c3bc80c9082e 0x21416089268267) (w 0xb04431400f801e 0x3c37c807900aa 0x105c01a81290e62 0x4cc00f87790192)) (q (w 0xb042a081d0801f 0x4a409985af0e62 0x1be43d4800f08c2 0x1de40648415082e) (w 0xc3c3c4400f803e 0x6cc15682fd017a 0x16bc37c87a9001e 0x1de40648415082e)))) (q (q (q (w 0x1de42308413003e 0x13342b0400f803e 0xd622b800c803f 0x2f625f84c913a1) (w 0xa12064c49b11e9 0x2860da82a50142 0xa62094c01b001d 0xc144894133876a)) (q (w 0x1f240bd87ba828f 0x5f6083881482e7 0x2fa0c6c287038d 0x8c15f40bf8982) (w 0x71e171899c8377 0xe1a0e5c2710821 0x1eea02ec05d00aa 0x1c6a0e8c7271596))) (q (q (w 0x1ef20e9c71900fa 0xc920edc7cb00fa 0xd620efc9d100fa 0x79622b891d1512) (w 0x115c54488130031 0x80e23088368403 0x85e3df807d0f61 0x1c9a110c213051d)) (q (w 0xd143df40ef81de 0x90616f8800846f 0x34e12883c101a5 0xf2a129c60f0e31) (w 0x13cc0d585e1069a 0x374556426f8a5a 0x9bc14c427b8516 0x2b4a137c4f311de))))) (q (q (q (q (w 0x117452342838ad6 0x9f420d8a1e850b 0x14b42798227137e 0x67c0198284844f) (w 0x6c50584450446 0x14b451b427d8a5a 0x25b43038922850b 0x13e4569822703f2)) (q (w 0x295c00d852d09e6 0x61c0fc8922844f 0xf1c30d83970506 0x117452b84a5044e) (w 0x14b4279827d050a 0x35c0b341878036 0xfb41f7826f0b62 0x35450982a10546))) (q (q (w 0x7f449183c30b0e 0x186c14180d583f2 0x6c296893509e6 0x2b4a06bc3c714ae) (w 0x13cc30d80d701aa 0x6c296893514ae 0x19ea06aca570c32 0xcc29684f31552)) (q (w 0x6c5058223033e 0x120c272401b888a 0x7420e8481143e 0xd1c1ad836d0662) (w 0xa8400884f3067e 0x35428d8519037e 0x295c49a861b0036 0x61c236852d09e6)))) (q (q (q (w 0x2842ae81ae8037 0x14b400d82b70022 0x3d4004401b89e6 0x12a42f940a191d6) (w 0x4cc089800881ab 0x35e082896a8013 0x2532082c35b06f9 0x641d641139282)) (q (w 0x6444f14133923e 0xfe43d483e082cf 0x4c24c418787fe 0xc9c24b81328027) (w 0x740994191894e 0x4ce2e18544803b 0x1d92009c0190025 0x186c0f0401988ba))) (q (q (w 0x78625180f4835f 0xe3c0c3c417030d 0x7f61a180f711da 0xb2113c3970ee5) (w 0x136408e402d8812 0x9be03e8762823b 0x1184476818709c9 0xbd450e418781ee)) (q (w 0xa0e1f6832a84fb 0xe141c781ab1405 0xd0c21784170b56 0x1184137876e8357) (w 0x13cc55f426f88da 0x42400742858aa6 0x3a143c2e70213 0xb9c47340fb81f6)))))) (q (q (q (q (q (w 0x3ac1ac899a8543 0x3a151c72d1512 0x22b4007427984f2 0xc8215ec90f0566) (w 0x8c3d942bf8d6a 0x2d414542c38fc2 0x69c00782e50cc2 0x166c18082af14aa)) (q (w 0x244c0ff8a070e2a 0x26e40e183ab0a4a 0x406080805a816b 0x151c16180b5046e) (w 0xa4c01c873d0baa 0x2a0d3c4390046 0xabc17e884301ae 0x153c0f586fa8017))) (q (q (w 0x2c15780390046 0x17a2005c0230072 0x1bec25484050116 0x1cf4403854f0b76) (w 0xdfa0f5c0230072 0xc5415f82d38772 0x31c13d898b0626 0xc042c0850d0b3e)) (q (w 0x2c581800f03d6 0x69c28384b7096a 0x151c161856f0a4a 0x4043d881c30baa) (w 0x8c01c873d022e 0x2954536827a8017 0x4041a4878c8203 0xdfc3db41018a0e)))) (q (q (q (w 0x1e2c0f881010626 0x1ecc18082ff03ba 0xb9c242892e834f 0x404189881e83d7) (w 0x14940ee898b0772 0xbfc33a81eb0746 0x2d416041018602 0xe8c29281010e2a)) (q (w 0x16cc33a81a703d6 0xbfc1808281022e 0x1a9205ac7b30f16 0x189c3db88dd0ab2) (w 0x7441ec835307b6 0x47c2208443042a 0x168413880e30232 0x83c1098289051e))) (q (q (w 0xb943d9878b022e 0x40414a87b68203 0xca4096839c8203 0x207c46e81010ab2) (w 0xc8c3d8893f052a 0x17d43d9878b0062 0x1edc12e82e50502 0x12a400b80af0f5e)) (q (w 0x2a14169829a8203 0x1434005876304c2 0x2c0c237859703a6 0x24fc292826b100e) (w 0xa0408080310f62 0x1ef43d787b70f66 0x24c21b80f28017 0x1cf418581a90c82))))) (q (q (q (q (w 0x3cc18c412d8952 0x55c01e801c834f 0x27c202823f025a 0x12a400782f7034e) (w 0x237405a800a807b 0x1ebc01887b1127e 0x40422b846f03a6 0x185c30d87bd0f72)) (q (w 0xf414084a909d2 0x12c400e400b880a 0x2c26584c10063 0x12a40a280308017) (w 0x2c203800b0982 0xbcc007400b8952 0xf60cb800e8063 0x3a05ac7f7001d))) (q (q (w 0xa7400741018566 0x42e085800e825b 0x3a0cbc811001d 0xac400741a7855e) (w 0x7ae13a800e83a3 0x3a0c9c193001d 0x67400741998332 0x7c614082c0833b)) (q (w 0x3a0cfc281033d 0xbb4007420f85ee 0x9764ba800e842b 0x3a135c9a3001d) (w 0x22ec007427590ce 0xa26420800e84f7 0x3a14ac88d001d 0xf4c007429b9622)))) (q (q (q (w 0x846108800e853b 0xe6a065c0cb001d 0x18ec00742af8502 0xace21e800e8563) (w 0x3a02dc28100b5 0x384007429f853e 0xa06140833c81c3 0x3a04bc097001d)) (q (w 0x56400740f381e6 0xafe1c5800e82b3 0x3a160c90b001d 0x2b400740ef81de) (w 0x3e06b800e815b 0x9c01288a90851 0x1ee400d87b0804f 0xabc279824281af))) (q (q (w 0x90e1d984f30a5e 0x18043fc83dd0a89 0x145c14742af8b7a 0xcfc1e740e981d2) (w 0x12b400e42d3812a 0x8bc52242d58936 0x2acc2c88b07058a 0x1d2c497895d15de)) (q (w 0x127429042d78b7a 0x6f40df83670726 0xe43df41bd8b56 0xfe421540d781ae) (w 0xbce03f80ba85db 0x1e4404f813f0741 0x3fc08e816502c2 0x13b217bc011061e)))))))) (q (q (q (q (q (q (q (w 0x115c0fb89310362 0xa5c2db41b18672 0x67408580410866 0xe02020c29f0f4a) (w 0x74405a410b91d6 0xa5e09f829883ef 0xa7e3dd81770f91 0x2fa0bdc03902f5)) (q (w 0x60443840bf8832 0x1de03b8a328303 0x13fa182c3bf0abd 0x1f22183c53d0326) (w 0x35616e82e701aa 0x2c3218cc60f0f8d 0x1fa20f7c1ef060a 0x40a182c76f11c6))) (q (q (w 0x3c643780f10022 0x4e20b84150025 0x7c00e84b10c39 0x128c1768273028a) (w 0x5a4383846101ee 0xa62081c0f10e4a 0x7c4154414591e6 0x1fba139c07900aa)) (q (w 0x10bc39584af115e 0x16ac23081e102fa 0x5f608187e90686 0x10bc05085af04e5) (w 0x3c43f483430946 0x12b4257867a84e7 0x67c0e1872b09a2 0x21ec27b80330446)))) (q (q (q (w 0xd0c0be82730706 0xc1c54081968067 0x2a04135417d8686 0x175c27f419789ea) (w 0x1dbc1308527032e 0x5f627987d302fa 0x9e425684af0cf6 0x1843f4834309a2)) (q (w 0x65e1c180330212 0x12bc33d85ad02f9 0x1843f48343095a 0x5f61c180330212) (w 0x1c1c3e9852704c5 0x1540bf872b0a3a 0x38443d82b100e6 0xdd40cb817d13be))) (q (q (w 0x1fa41a180110706 0xcc08480f10e4a 0xd0c01981090a92 0x7d41ae80408067) (w 0x3dc17683870942 0x10623080330686 0x6a415689390279 0x4b40ce81990f4a)) (q (w 0x289c2d784170b4e 0x1ce00880410212 0x40c03982dd11c5 0x17aa039c76f0fd2) (w 0x4244ef80730326 0x2872020c0410686 0xb9c18240738212 0x38614085630fde))))) (q (q (q (q (w 0x384009835d0215 0x40c4768a1d0b56 0xe3c29e83870082 0xcc07b82ed08c2) (w 0x61a019c4a30686 0x10625184cd0e5a 0xcca070c17b0799 0xa1c50741038bea)) (q (w 0x42e070871104b2 0x132409ec2ed09c9 0x16cc25181030ee6 0xea40bb87650046) (w 0x12cc4fd87668207 0x187457784e3050a 0x8c2d980410ee6 0x1db413e828705ea))) (q (q (w 0x5dc3b280e10206 0x1bcc07e810a8083 0xbd413e8041080a 0x5dc3b2876d0206) (w 0x664096404188c2 0x40e25b891281c3 0x118c456840709b9 0x42e25180410ede)) (q (w 0x42c0b484070de5 0x1dbc23184a30582 0x1dba085c7110082 0x42e085804108d6) (w 0x42c02085390edd 0xbb4271410b8eda 0x1c30d84a1035e 0x1043b784630216)))) (q (q (q (w 0x104306876e8217 0x118c29c81aa82fb 0x1dbc0be84db09be 0x7aa020c10b0082) (w 0x1441568a55018e 0x684119859b05fa 0x26e44898605028e 0x15bc3b4852503fe)) (q (w 0x1dbc00c827e818f 0xbf44898597018e 0x5ec3b2856f0c0a 0x295200cc0410ec6) (w 0x183c3b7405180a2 0x51e16f83168217 0x17c200cc9fb0031 0xcfc2d284ff0fce))) (q (q (w 0x39c15186670ac6 0x31c3b7845d0582 0x27ec0bd87650ee2 0x6429180410ec6) (w 0x6415c87108033 0x1d94063876f1436 0x1043b189fb02f6 0x117c15140198eda)) (q (w 0x185c2628610818f 0x5f6020872d05a2 0x1b3c13d819d04d5 0x131422b83b0832f) (w 0x13920cec0190ee6 0x101426281ab88ae 0x6be3b682590de6 0x65a0d5c4050355)))))) (q (q (q (q (q (w 0xb9c22b820114fa 0x1dc426281af05ba 0x31c388417d82fa 0x643b9819d02fa) (w 0x1f420f876e818f 0x643b980c70eca 0x2fa00cc0410ec6 0xc044e240bf8b9a)) (q (w 0x5f603e8764818f 0x1043b1801b0ede 0x1b3c19f81e4832f 0xbb40b38113070a) (w 0x13cc396824908ae 0x1d9c0cb835f0a5e 0x8b40eb40198032 0x1cb40064167845e))) (q (q (w 0x113c00c84b30832 0x12cc22580190966 0x5f4006c4570032 0x42c0bec0410ec6) (w 0x9940b482bc8217 0x11b4203876d0de6 0x5ec259810b0e22 0x1040be876f0ec6)) (q (w 0x3600c800d0eca 0x2b200cc2890351 0x244c3b340ad81f6 0x14e411385bd0036) (w 0x5ec03e876f04de 0x5ea07dc0410ec6 0x16f40068489005a 0x3ec25b84b502f6)))) (q (q (q (w 0x1dbc1378539044e 0x1db4020876300fa 0x129c24b80ea805b 0xb43b28813001a) (w 0x2c40598322801b 0x10626583fa805b 0x34a058c00b0df5 0x17ba035c06b0c5a)) (q (w 0xc044c540b38252 0x29bc4fd874b1606 0x3ae2de88b10ade 0x3ac07dc1290e39) (w 0x1ca438f816d0166 0xa4a085c7270e46 0x42e21c810b0046 0x1640bf829d0259))) (q (q (w 0x131c0d081650392 0x5f60f582fd055a 0x1c742128957100d 0x2cc130817d0252) (w 0x32059c4a9041e 0xbbc07d417d947e 0x5b4391895d0ade 0x32c00640fb85fa)) (q (w 0x3ec18787288197 0x1ef401c87ca81f7 0x1bec01c86fc832f 0x64e0c9800c833b) (w 0x6be08a800300e1 0x120ebc83b0019 0x14a400241e58a56 0x7fe292800483eb))))) (q (q (q (q (w 0x4ca0f3c1e70019 0xee40c541338772 0x2ae05581ce8403 0xc3c14d87e30559) (w 0x1f3a0e7c1eb099a 0x4a40e742278146 0x1c1c03e86fa839f 0x42c38d422d8dfa)) (q (w 0x1ce25180728217 0x6643580190169 0x2d6156822702c9 0x8540a7803d0259) (w 0x164122829d0dd6 0xab412e84c702ca 0x42c0ec80fb03d6 0x2b400c81010e4a))) (q (q (w 0x2cc391403d839e 0x1ca4085803d01de 0x40405681cf0e4a 0xf600c81a7001a) (w 0x15b4054836507e1 0x164400e80f307e6 0x154c2b48aa509c2 0xaa054c89104c2)) (q (w 0x16ec17e88070252 0xafc04980568167 0x2cc448870b088e 0xf40b485a708a2) (w 0x22d202bc1cf098e 0x3429580570152 0x64254820f034e 0x6ac3834057898e)))) (q (q (q (w 0x5a408084c700ae 0x15e00c84a9007a 0x1c1c16d81090c81 0x2ce08480968153) (w 0x4a42dd88070f7d 0x65c005807d026e 0x40402b80a9045a 0x12a401e81690032)) (q (w 0x7ac0e780b303f2 0x5c382405785fa 0x15c3f481bb0f8a 0xf40b480190202) (w 0x131c05a40578952 0x1fa40dd87c50e0a 0x131c56e82ac8153 0x8b40498436816b))) (q (q (w 0x3cc46680b506f2 0x159404b89610b4a 0x2cc02b81370332 0x6408081eb03f2) (w 0x15e254803d02d2 0x1f44e885631569 0x2c2b784b30982 0xb6c0cb815709de)) (q (w 0x2e0d484a9045a 0x7411485630521 0x3240958a430372 0x12a4107800b0212) (w 0x7ac0d480d10056 0x6a40f580d10152 0x55401b82968017 0x83c079815904d6))))))) (q (q (q (q (q (q (w 0x7140a740378952 0x7ac01b800b098e 0x4040d381cf00ae 0x4401e81690032) (w 0xde09486fe8017 0x2ec21b807f074d 0x1040af813f029a 0x10620284cb014a)) (q (w 0x4fc0ad82f30741 0x25411f80f302a6 0x1040c8801d09d2 0x18740088405010e) (w 0x73c00580190202 0x7408482028083 0x15e26384c1045a 0x139c22b84610459))) (q (q (w 0x2c30e819100ae 0xf40b48041039e 0x229202bc0190202 0x16e424483150b16) (w 0xda043c3f309d2 0x132c0438a850ade 0x1c2c384852b00ae 0x187402087070e0a)) (q (w 0x3408081cf0016 0xf40b48019034e 0x660bd85468017 0x3a01bc17b0585) (w 0x131405e400f8212 0x10611b80d6807b 0x15c202bc4610575 0x440c340878a4e)))) (q (q (q (w 0x2a62a18556812f 0xaca059c01b08e5 0x440fe40b585ce 0x3261188166817b) (w 0x892068c4d301fd 0x39401340d78b7a 0x396134800c804f 0x32077c5310019)) (q (w 0xadc00640fb8a7a 0x426133800c81ff 0x32085c1d50019 0x234006408b8116) (w 0x1e603c800c811b 0x32095c2b50019 0x6b4006412d834e 0x5360db800c826f))) (q (q (w 0x320a7c1b50019 0x6540064153831e 0x216042800c82ab 0x320acc1b30019) (w 0x7a4006415b83c6 0x57e0e181c0801b 0x7c20b3c1c3033d 0x60457741878386)) (q (w 0x88c0b3418f85d6 0x14720b3c4fb09ee 0x4340354195829e 0x48c012828c821b) (w 0x168418d402581c6 0x10a41dd833a8333 0x4ac04681e6833f 0x6ae138853e834f))))) (q (q (q (q (w 0x37e06f824f0c59 0x1eba0b1c0a302c5 0x27c0af41ad898e 0x5660ac82aa813f) (w 0x6ce3e48aef0f95 0x6d639380230e31 0x10e402d80230081 0x44c4f182988083)) (q (w 0x14bc279824707ca 0x48a089c35f1432 0x147a024c049009e 0x237a027c363029a) (w 0x53607784f302aa 0x27620aac4b313f5 0x1c540ba84b30342 0x3fc0eb41758ade))) (q (q (w 0x6de2d5816681ff 0xc5a0dcc1930529 0x2d447141c185c6 0x2d600581d103d6) (w 0x2de15280b702b5 0x56e180857912b9 0xb220e1c46701fd 0x6de29c8343036e)) (q (w 0x7204fc0a3013d 0x16720e2c40b0996 0x54c27c41cf88c2 0xcec57c41538aca) (w 0xda41f4801c83a3 0x2dc09b821483ab 0x4ac09a40b78196 0x2de0c980b6826b)))) (q (q (q (w 0x1aea015c02b0fa9 0x4de09584cd03e6 0x5cc30b85c704e9 0x4d604681348327) (w 0x131418783b103a9 0x84c16341d588ae 0x3a41478865091a 0x39c17388bf08f2)) (q (w 0x2fc176890283af 0x2a423c40bf8912 0x11bc09a41d98382 0x75c3908172826b) (w 0x75403e81350e36 0xfa408e801c83af 0x7b417684e8823b 0x78e30b84a9099a))) (q (q (w 0x70414582fb13a5 0x25405281de83cf 0x50204ac0c30182 0x173c10388e10b0a) (w 0x34404a80e50212 0x96437d84050116 0xc3c26682e70022 0x1c643db81e30f76)) (q (w 0x2560ea81d7026e 0x101c1c684970069 0x115c00884050116 0x7ac07d80b6806b) (w 0x25604a8011025a 0xab2052c8e90515 0x54c05381310b5e 0x53c077857f09e6)))))) (q (q (q (q (q (w 0x3060a78256816f 0x3410c80a70595 0x3bc046812b034e 0x360088095029e) (w 0x30a046c011016d 0x252053c09301ca 0x4a404a408d811a 0x13ba05bc1d7012b)) (q (w 0x1334202808b014e 0x4417382590df6 0x1c6404687bb0f6e 0x3604a80b7001a) (w 0x594114809f0791 0x1314187803b06d2 0x352046c00d0077 0xbf42c88ac30aa6))) (q (q (w 0x98439789650ada 0x9140af40958c2e 0x1aec114816515ba 0x133400682fd013f) (w 0x1f143908173007e 0x236006808d00fa 0x2341af845f128d 0xd7c0a48450814f)) (q (w 0x29c0c3808d09ae 0x199a053c5b3001a 0x238205bc4f30a5e 0x28ac0ef40c38a2a) (w 0xf14237852f0762 0xc3c266808d09e6 0x30c15240d5814e 0x9b40bf848712c2)))) (q (q (q (w 0xa3c2a982fd066e 0x11e422488650516 0x133404a817305ce 0x35438d818701ce) (w 0x16cc29581e504c2 0x236053808d001a 0x29c046807d0f89 0x2561bb83f6811b)) (q (w 0xea018c03101c1 0xee046800d0252 0x19c0c480df0cb5 0x16440e681c90bb2) (w 0xba44e982390466 0x26d40c982c504c2 0xc8417e81f70e36 0x1e3c29585f511c6))) (q (q (w 0x79400582610f82 0x19e01d808d001a 0x24b4176803d09d5 0x1f4201ec617065a) (w 0x1f1400285290252 0x34046803b00ce 0xec39087ba8077 0x14bc2ae829880cf)) (q (w 0x236279846f0106 0x13340b0813f013e 0x1edc01f82fd0e32 0x29e00680670076) (w 0x45c0c382e70149 0x29601f82fd0b66 0x47c0e681a11041 0x45c0c3852b014a))))) (q (q (q (q (w 0x1edc03388ad0b66 0x98401d80a7001a 0x29601d800d0f6e 0x1edc05280b500cd) (w 0xec38c800d0076 0x24c280800e814f 0x1b41f986fb0062 0x8440e68a8500c2)) (q (w 0x274c11582330472 0x238c19082e905c2 0x442fa82610016 0x1edc033852b0f66) (w 0xec0f580a7001a 0x1f0c3c6400d814a 0x2c471400f8002 0x2a2018c21b05d2))) (q (q (w 0xee2ef85dd091a 0x19e26b88f70019 0x24e2ff809d0c09 0x276542855b007d) (w 0x15ea052c4350151 0xbe432828f005e 0x4f2053c0b30e39 0x131c22c80b39512)) (q (w 0x4f2061c489016b 0x44a06ac4c71122 0x352070c35f123a 0x6c2072c4570912) (w 0x30c07285f50c3a 0x39405f87f081cb 0x131c05940bf8186 0x2e608480b88167)))) (q (q (q (w 0x115c4098a890f21 0x204c544801c8187 0x4410340e588ae 0x44e00885ce8213) (w 0x852095c01105e1 0x440d441318022 0x4f6008815c826f 0x87a0a0c0110619)) (q (w 0x22fc3dc40118022 0x1fbc39280bf02ee 0x12a422b80d4817f 0x30a05fc0bf01ab) (w 0x2fc22d84c70762 0x4ac0a88108817f 0xc3c08e40b98172 0x5040c880b48187))) (q (q (w 0xb6a05ac0bf0a72 0x2fe05a87ef0066 0x4762b984b7125d 0xbe07382e7005d) (w 0xcc3dc848d0916 0x47405f87250fba 0x1f1c3f887e9017e 0x234c3dc40bf816a)) (q (w 0x2d43e387250066 0x159c1e740bf817e 0xbb400f409b8136 0x4761878160803f) (w 0x264470821d0225 0x2ec3c885850146 0x1d1c03f809107ae 0x34438382ed05ee))))))))) (q (q (q (q (q (q (q (q (w 0x39c090830f02d2 0x5ec45f84cd0912 0x5ea03fc0b50f8e 0x4e40b0409988fa) (w 0x122404c855305a6 0x694082830f117e 0x39c09081690e0e 0x101405a87c702f6)) (q (w 0x1fc09081690e0e 0x184a03fc4cd01ce 0x252c01083c91616 0x1640af810b0532) (w 0x16a411482a7048a 0x4fc3ee87a30976 0x861878165023a 0xa643c883470135))) (q (q (w 0x15fc2ae8a2b0212 0xbb4010852f09e6 0x474184813f0286 0x123405f84cd00fe) (w 0x1c9445f84890916 0x1f1c01987b902f6 0x14d42ee4021816a 0x18b2019c5bd10ee)) (q (w 0x3140a2405980d2 0xc7c12d81dc80ff 0x14741b188028133 0x13cc51583c90a36) (w 0x18e4097409b8a5e 0x1ee440b88f301fa 0x2ee09a80208147 0x139c27683ff059d)))) (q (q (q (w 0xe430e832f0322 0x2d43e3846f0146 0x26c04f40398042 0x2ec266830f02ca) (w 0x13c4061409b8072 0x8401c846f099a 0xc6438d40218136 0x26e23680fe8073)) (q (w 0x6da04fc1c30041 0x1a2c00340a391d6 0x1e414c40078042 0x28c04f4079810a) (w 0x216251802108c6 0x16f4246898b1225 0x16f4081802e813f 0xbe45f848b091a))) (q (q (w 0x1ef204dc09b0041 0x96437e40a3883e 0x2ee1738155080e 0x22bc0b481570df9) (w 0x29bc17e80bb0322 0x11b404d80b50f7e 0x2ee010801b000e 0xcfc11f83e70709)) (q (w 0x101420384c1003a 0x1a0c04486ff017f 0x22fc07385390912 0x21400d80b50f62) (w 0x1c04d802108da 0x3460aa84068187 0x1bec06881570321 0x29bc17e846d00ea))))) (q (q (q (q (w 0xbc068870080eb 0x22fc07384890d06 0x21405d80c300ea 0x8423680070136) (w 0x14e405f870a805f 0x11b400d823d0112 0x22fc07384890d06 0x21405a802f0146)) (q (w 0xbe01080070136 0x27a03ac01b014d 0xc042de816d1162 0x21dc08d8a6f05fe) (w 0x1d6173825300ea 0xe403a841f0d11 0x1c01080b5005e 0x14e405f402f810a))) (q (q (w 0x1a0c382846d0112 0x6c47384890136 0x2143db82e701ce 0x84003802f016a) (w 0x1c3078722800f 0x1e32003c021005e 0x834358401b81ae 0xbe11b87d48043)) (q (w 0xe60e081fb038d 0xfa03ac2cd0f15 0x814147408593a6 0x144286409b9002) (w 0x9542c680518a16 0x28e2cf81e70892 0x7bc1df80530db9 0xefc02940a7961a)))) (q (q (q (w 0x21dc0c78aef03ba 0xaaa05ac2e705de 0x19c3df40bb837e 0x19c3e440bf8fae) (w 0x2c414f40c38fe6 0x1f0403387e481a3 0x40e01180b081ff 0x416175822108e9)) (q (w 0x2560c580950b29 0x92084c17d0055 0x114093410b822a 0x114c3de41138242) (w 0x44c0d7411d8f96 0x422095c121024e 0x53c28f413f8ada 0x1fa0a0c0ef06be))) (q (q (w 0x1ebc0a1c6fd034a 0x1a40d541418282 0x18bc31b812b022a 0x195c08981270242) (w 0x344250809680d3 0xf541bd4145853e 0x51423d84b90722 0x26940a141458966)) (q (w 0x514049414381a2 0x1b2c09f806902d2 0x51c33a86730cde 0x494025808e80d3) (w 0x2ad2025c26500c6 0x181416e83131212 0x1814250883902f2 0xa7c0a180d10966)))))) (q (q (q (q (q (w 0x195c02580638ada 0x12c0b480628097 0x18f431686850cae 0x2c0c339866b0cde) (w 0x38c06e81090ada 0x12e015806901ce 0x18dc4e9893d0255 0x18e0a386730c5e)) (q (w 0x14fc02180030215 0xab4477826d0532 0x53c279814d0452 0x5040a180d10506) (w 0x3540cb404382d2 0x10c034c42103ae 0x19bc317865700c6 0x30c05f81470ce6))) (q (q (w 0xa62021c0070096 0x32031c14d09a2 0x39c08e808f827a 0x2fc061804301b6) (w 0x16fa021c0070096 0xc042c9854d0266 0x9541818575018e 0x16442a988b48097)) (q (w 0xb7417e82390452 0x53c12a83230642 0xfb409e8586818f 0x1a40a0814301a2) (w 0x30c11580c702d2 0x10c02580bf000e 0x171452c4043800e 0x147428f89dd0b5a)))) (q (q (q (w 0x1f14077835f029e 0x31e02185f50fa2 0x4263e280670fd9 0x10e0218007018e) (w 0x10a063c1770f6d 0x270c3c5404380f6 0x42e3c9878f059a 0xc82060c0c10055)) (q (w 0x14fc13286530102 0x11401380710332 0x4ec09081270c6e 0x18a022c24101ce) (w 0x2f2031c4f30aba 0x148c23088f300f2 0x4e40b140718952 0x5a404986fd0966))) (q (q (w 0xd6c2b680450496 0x5f42ae87c500de 0x1f0427980b7122a 0x1ebc0a780e70bea) (w 0x10c3df852300e2 0x11606087c90216 0x13cc05b8a2b0039 0x1f2c006852306de)) (q (w 0x1efc3e48045000e 0x7608580430182 0xd8c027824d00bd 0x23cc03f808900f2) (w 0x17d4230814f0946 0x10e401780ef02e6 0x28ac16a4043800e 0x11607784f300c6))))) (q (q (q (q (w 0x7a027c43902e6 0x13c3f9401f86de 0x10e4020802f0086 0x2c200ec007003a) (w 0x4dc156404182d2 0x8240a781950b5a 0x74015835f01de 0x24408380b8809f)) (q (w 0x90a02fc8f30532 0x2194147833702fe 0x69402f87af01ce 0x82412d86fd0116) (w 0xbc00e805b05ca 0x1fca00ec007009e 0x1f240b98043008a 0x1c027802f003a))) (q (q (w 0x10e026818c803b 0x392022c43901a1 0x44a004c00913ce 0x1ffc1458627062a) (w 0x12e42fd85a1081a 0x2540c18391072a 0x1acc36386630156 0x98402586730cde)) (q (w 0x51c341807b0a56 0x52c382404b800e 0x1a0c022804b009b 0x13e4e180750872) (w 0x11c4092804300d5 0x114036816904be 0x1d402780e701ba 0x1ec00e802b1386)))) (q (q (q (w 0x243f640438872 0x1a0c3858457123a 0x61c4e187bd01ce 0x16cc02180bf06be) (w 0x10e40038067003a 0x96c07380448013 0xac17288691386 0x1faa004c009003a)) (q (w 0x1eec07388690096 0x1e9c3ea80c31386 0x7400384390012 0x1a0c0d286fc8013) (w 0x12a423080f50532 0x6f4009402b818a 0xac06d884b0406 0x118406280f50532))) (q (q (w 0x1f12015c4a90bea 0x1ebc07388690096 0x16c3c7801d0056 0xae0038009005e) (w 0x1c02d808f0f95 0x1c004802f0056 0x1c2417e86a88057 0x61c03f81a50176)) (q (w 0x5cc017801d0b66 0x2600380090056 0x26200ec03700f5 0xdc3e0402b8782) (w 0xde0068196805f 0x39c0cc8029118d 0x37c067819e8053 0x194c32d86210d26))))))) (q (q (q (q (q (q (w 0x44c01380e70052 0x9e0738121024e 0x15e40d183010621 0x15dc1aa40298a52) (w 0x942cf8051046a 0x18bc0018001022a 0x19ac33086730d3a 0x143a000c07b028e)) (q (w 0xe02489b3008e 0x14fc2cf82710c5a 0x19cc31586530002 0x48a000c14700f6) (w 0x61400189770c6a 0xa2c147859f04e2 0x410582e502d2 0xe22b80b28003))) (q (q (w 0x125425c86990d85 0x165c2e1850b07b2 0x15e418086010c0a 0x118407d80bc804b) (w 0x12a4230819b00f2 0x43c02c40438f5e 0x11609081270226 0x37431681110c7d)) (q (w 0x104015804501c6 0xbc02180230162 0x8c020402b800e 0x32418080250642) (w 0x2015c0070056 0x1f4000c0e7004a 0x2400380d50056 0x9429280c6804b)))) (q (q (q (w 0x132015c009000e 0x1494015802702d2 0xae0048007004a 0x149401581bb0f89) (w 0x960048007004a 0xb343c781770f15 0x25200cc0070032 0x15bc212881f0772)) (q (w 0x1f12015c52904c2 0xc82017c02b0206 0x5a412f81cd12a2 0x19cc359802f00da) (w 0xa400e8869028e 0xbe003852901aa 0x28743d780410219 0x12a401780db01ba))) (q (q (w 0x1c06a8019003a 0x1acc01587c4805f 0x90443486830ce6 0x354017807d01ce) (w 0x940c38029003a 0x1c00480190b66 0x19c0bb87bc8033 0x118401e87ca803b)) (q (w 0x1c00e80370046 0x740348006803b 0x12a400b870a8047 0x8c00681970d06) (w 0x6400e842101ce 0x15c0e24017800e 0x6630e8461039e 0x1c2fa801d8b66))))) (q (q (q (q (w 0xd2011c0170f76 0x9c0b48709098e 0x5ec3d380010a46 0x392000c42102e6) (w 0x1c2420284c714fe 0x5cc22b80010d06 0x24011842101ce 0x7c0064001802e)) (q (w 0x1c00b80010fe6 0x2600687bc8003 0x5fc2a980fb1499 0x10fc0888356802f) (w 0xe6425a840f08fe 0x39c074809a8047 0x1a7435e8023091e 0x2bbc06682d90aaa))) (q (q (w 0xb9c2de80d710ee 0x5c14740258236 0xb9c53480db08f2 0x94003807d0012) (w 0x46c1db80ea802f 0x29a2012c0070a4a 0x28c145402781b6 0xb9c23c8147020a)) (q (w 0x9c00385250236 0x5c0ff80250012 0x122450e4017800e 0xae06d82e710ee) (w 0x5c003807d0f6e 0x1afc011848e805f 0x51c08286750d3e 0x35c08d807d005e)))) (q (q (q (w 0xb9c43b8aef077e 0x7c3f64023800e 0xd6003807d0012 0x8e00080170046) (w 0x56c0a381050151 0xb9c43b8aef077e 0x22017c017005e 0xbc01a403d804e)) (q (w 0x5e00080170046 0x115c011c3b101c9 0x9c017c7af035a 0x26a013c01701ce) (w 0x3a4082807b01ae 0x64017404185ce 0x1c2fa85d50b66 0x401380170082))) (q (q (w 0x5dc00f87ca8033 0xa842448002803f 0x6400f800d0f96 0x40038017004e) (w 0x17d42ea801c8007 0xcd200bc001000e 0x7642a8852b04c2 0x41403d814701ae)) (q (w 0x39c16682a1091a 0x6601782e7000e 0x7622b84c70045 0x400180170031) (w 0x66173801a802f 0xac00dc10503b1 0x21dc4f980d7077e 0x6200fc5bd05ce)))))) (q (q (q (q (q (w 0x8e2de82d9074a 0x59a00fc01f0056 0x5bc279852f121a 0x14ac4c68793004f) (w 0xd0c07b879f05da 0x46c00f8461000e 0xe940828018803f 0x11fc47f80328033)) (q (w 0x34c05281190b42 0xefc00c8053014e 0xb9c43b89f301ae 0x1f43d980750b7a) (w 0x47c05a4019800e 0x14ac173802511c6 0x1ecc03a8023000e 0x1c00f801900fa))) (q (q (w 0x5e0008003002e 0x1c00b80e70079 0x1c00b81088033 0x1f2c0b7800c803f) (w 0x5fc2868903017e 0x8cc1f984890b3e 0xa2c14780850472 0xb9c561809d11ce)) (q (w 0x14ac0e0810501fe 0x5c0008019000e 0xd4000c003003e 0x61c1544019802e) (w 0x23b405085af00ba 0xd0c07b82ed0946 0x2400184610b66 0x1c00b800100fa)))) (q (q (q (w 0xe39180018032 0x5e000801d0e35 0x36c1c78a7500f1 0xd0c07b848705da) (w 0x6d421c81d308c2 0x1c00b800100fa 0x5ec0da401781f6 0x3840ba871c8033)) (q (w 0x16cc001852b030e 0x19c3948457002e 0x9a001c0070002 0x118407b82ed0686) (w 0x1c00181d3002e 0x5b4075401f8002 0x64391852b0e3e 0x1c00180170e36))) (q (q (w 0x8e000801f0e3a 0x1334043843b012d 0xe410d871f13a6 0x7c38e84610686) (w 0xb9c01f80230e52 0x74c00b80190e46 0x1c00080030e36 0x2001c0f10003)) (q (w 0x3640084017826a 0x422d808300ee 0x3e453282988023 0x46000801101da) (w 0xc3d740198f8a 0x2a4455a401f8022 0x1094542855307e6 0x12a400b82610ade))))) (q (q (q (q (w 0x2dc00a83508047 0x11bc0448011011a 0x62a00ac4a90002 0xb741fa802d0302) (w 0x10940118b03150a 0x5410b80290ade 0x4401b800108de 0x2bc00b8261000e)) (q (w 0x2242608350802b 0x44237823b0962 0x67421084a90002 0x7c2108019002a) (w 0x187200cc0110f92 0x133c1f180551526 0x7842d780130dce 0x119441b834d0862))) (q (q (w 0x16cc07e82f90946 0x400c85d5000e 0x11bc09740138022 0x6c0c780db00c2) (w 0xabc17f85bd0076 0x21dc245848d01ae 0x45c0b687af05ce 0x43e08019002e)) (q (w 0x1c009800d03b6 0xcd413b401b8022 0xabc17f801b04c2 0x21dc245848d01ae) (w 0x343d781db0366 0x45c0b682e70026 0x1f0400380170002 0x4e00c85d50022)))) (q (q (q (w 0x4c00280030f6d 0x543dd4019800e 0x1c00980050006 0xc3dd81030032) (w 0x560038013000a 0x18b415680651519 0x5c42d181cb04da 0xcc0b5866f081e)) (q (w 0x3c32782fd05fe 0x86c01f88e3066a 0x6413080cd004a 0x542de82e701ae) (w 0x5c000811702da 0xc3d9800d0f7a 0x60038013000a 0x5c000852b0f89))) (q (q (w 0x1eda002c011000e 0xc295800500fa 0x60008017000e 0x2b438d400380e6) (w 0x40f540058002 0x3e0008130800f 0x402008c0010251 0x407940138002)) (q (w 0x2e000800a802b 0x32a00bc0010259 0x40dc40198002 0x2600487b88003) (w 0x363e3800d0f95 0x176c2aa898b125d 0x7e00187b68037 0x3c00a830b02b1)))))))) (q (q (q (w 0x600c80170002 0x207c21280210401 0x2c47182511606 0x15bc000852704c2) (w 0x4456e815e801f 0x7d43f840158002 0x2400080110fae 0x4c48740178006)) (q (w 0x6600e87c48027 0x7c00c807d0fd1 0x26d40e840198026 0xcd4349855504ee) (w 0xb8418081dd05ae 0xc842b7800f0062 0x1f1c00685270646 0x1ebc03d878f0f7e))) (q (q (w 0x2c0088003000a 0x400c8261003a 0x149c075800e800b 0x1ee400480010032) (w 0xc3d9878b0f62 0x6a001c0050022 0xc0417f88b1013e 0x2c2b785bd0642)) (q (w 0x1f743d1817b04c2 0x1400181e50fa6 0x600080190022 0xab40b282450029) (w 0x5c266830f000e 0x980050002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h75 h78 h79 h91 h96 h100 h112 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610774 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1066 85),(R u100 Z2050 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z181,Z1288,(R u101 Z2310 101),Z3561⟩,⟨Z500,(R u32 Z1562 32),Z2594,Z3912⟩,⟨Z894,(R u100 Z1863 100),Z2851,Z4045⟩⟩,⟨⟨Z35,(R u85 Z1108 85),Z2117,Z3318⟩,⟨Z332,(R u91 Z1369 91),(R u112 Z2367 112),Z3661⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2646 u123 123),Z3935⟩,⟨Z936,(R u101 Z1890 101),(R u57 Z2928 57),(R Z4096 u120 120)⟩⟩,⟨⟨Z87,(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3417⟩,⟨(R Z404 u80 80),(R Z1446 u96 96),(R u112 (R u79 Z2412 79) 112),Z3752⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1751 100),Z2700,Z3998⟩,⟨Z985,(R u101 Z1932 101),(R u57 Z3112 57),Z4127⟩⟩,⟨⟨Z141,(R u32 Z1200 32),(R u112 (R u100 Z2260 100) 112),Z3500⟩,⟨Z469,(R u32 Z1504 32),(R u112 Z2473 112),Z3820⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u100 Z1800 100),(R Z2778 u50 50),Z4021⟩,⟨Z1029,(R u101 Z1985 101),(R (R Z3183 u58 58) u190 190),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1076,(R u57 Z2067 57),Z3252⟩,⟨(R u100 Z185 100),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2329,Z3613⟩,⟨(R u78 Z504 78),(R u79 Z1595 79),Z2613,Z3916⟩,⟨(R Z908 u50 50),(R u100 Z1867 100),Z2860,Z4049⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1112 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u79 Z344 79),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R u112 (R u78 Z2371 78) 112),Z3668⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),Z2656,Z3939⟩,⟨(R Z960 u27 27),(R u101 Z1895 101),(R u121 Z2941 121),Z4100⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1169 85),(R Z2217 u123 123),Z3428⟩,⟨(R u1 Z414 1),(R u21 Z1455 21),(R u112 Z2416 112),Z3756⟩,⟨(R u78 Z702 78),(R u114 Z1755 114),(R u37 (R u21 Z2720 21) 37),Z4007⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1938 101),(R u121 Z3137 121),Z4131⟩⟩,⟨⟨Z152,Z1220,(R u100 Z2264 100),Z3506⟩,⟨Z479,(R u32 Z1515 32),(R u112 (R Z2485 u80 80) 112),Z3866⟩,⟨(R u32 Z794 32),Z1811,Z2799,Z4028⟩,⟨Z1040,(R u101 Z1996 101),Z3199,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1081 21),(R u57 Z2080 57),(R Z3260 u123 123)⟩,⟨(R u78 Z284 78),Z1325,(R (R Z2353 u14 14) u48 48),Z3637⟩,⟨Z521,(R u79 Z1599 79),(R (R Z2619 u59 59) u179 179),Z3922⟩,⟨Z923,(R u37 Z1873 37),(R (R Z2881 u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1133 21),(R Z2166 u122 122),Z3327⟩,⟨Z371,(R u91 Z1423 91),(R u78 Z2375 78),Z3691⟩,⟨(R (R Z614 u75 75) u80 80),(R u101 (R u65 Z1698 65) 101),(R u114 Z2677 114),Z3984⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4117⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1187 32),(R (R Z2222 u75 75) u123 123),Z3475⟩,⟨(R Z429 u137 137),(R u85 Z1475 85),(R u79 Z2421 79),Z3773⟩,⟨(R (R u78 Z718 78) u80 80),Z1782,(R u101 (R u85 Z2746 85) 101),Z4011⟩,⟨Z1016,Z1958,(R u121 Z3150 121),(R Z4150 u120 120)⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1245 57),(R u112 Z2268 112),Z3522⟩,⟨Z489,(R u78 Z1536 78),(R Z2511 u50 50),Z3899⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1849 100),Z2813,Z4032⟩,⟨(R u21 Z1048 21),Z2009,(R Z3209 u122 122),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1103 85),(R u121 Z2102 121),(R u112 Z3296 112)⟩,⟨(R u78 Z291 78),(R Z1337 u122 122),Z2361,Z3645⟩,⟨Z566,(R u32 Z1620 32),(R Z2641 u123 123),Z3929⟩,⟨(R u114 Z927 114),(R u37 Z1879 37),(R u57 Z2924 57),Z4092⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1144 21),Z2170,Z3359⟩,⟨(R Z400 u80 80),(R u91 Z1430 91),(R (R Z2404 u15 15) u48 48),Z3745⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1730,(R u114 (R u100 Z2687 100) 114),Z3992⟩,⟨(R u91 Z979 91),(R u37 Z1908 37),(R (R Z3102 u122 122) u123 123),Z4121⟩⟩,⟨⟨(R u65 Z126 65),Z1195,(R u112 Z2255 112),Z3493⟩,⟨(R Z455 u75 75),(R u85 Z1493 85),(R u79 Z2428 79),Z3813⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1796 100),Z2769,Z4015⟩,⟨Z1023,(R u37 Z1969 37),Z3178,(R Z4154 u120 120)⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1271 121),(R u37 Z2284 37),Z3555⟩,⟨(R u78 Z496 78),(R u78 Z1546 78),(R (R u114 Z2589 114) u122 122),Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1856 100),Z2824,Z4039⟩,⟨(R u85 Z1060 85),(R u112 (R u100 Z2042 100) 112),Z3226,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1068 85),(R u112 Z2052 112),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u100 Z182 100),Z1294,(R u101 Z2316 101),Z3606⟩,⟨Z501,(R (R Z1579 u15 15) u27 27),Z2606,Z3913⟩,⟨Z897,(R u100 Z1864 100),(R Z2853 u120 120),(R Z4046 u120 120)⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1109 85),Z2135,Z3319⟩,⟨(R u79 Z334 79),(R u91 Z1372 91),(R u112 (R u78 Z2368 78) 112),Z3663⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2647,(R Z3936 u120 120)⟩,⟨Z943,(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4097⟩⟩,⟨⟨Z88,(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3424⟩,⟨(R Z405 u80 80),Z1447,(R u112 Z2413 112),Z3753⟩,⟨(R u79 (R u78 Z648 78) 79),(R u114 (R u100 Z1752 100) 114),(R u37 (R u21 Z2710 21) 37),Z4003⟩,⟨Z989,(R u101 Z1933 101),(R u57 Z3117 57),Z4128⟩⟩,⟨⟨Z146,Z1201,(R u112 Z2261 112),Z3501⟩,⟨Z473,Z1507,(R u112 Z2482 112),Z3821⟩,⟨(R (R u79 Z774 79) u80 80),(R u100 Z1801 100),(R u114 Z2796 114),Z4023⟩,⟨Z1037,(R u101 Z1986 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1077 21),(R u57 Z2070 57),Z3257⟩,⟨(R u100 Z186 100),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2335,Z3632⟩,⟨Z505,(R u91 (R u79 Z1596 79) 91),(R (R Z2615 u59 59) u179 179),Z3917⟩,⟨Z920,(R u100 Z1868 100),Z2862,Z4081⟩⟩,⟨⟨(R u1 Z43 1),Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u79 Z346 79),(R (R u91 (R Z1392 u75 75) 91) u123 123),Z2372,Z3670⟩,⟨Z607,(R u37 (R u1 Z1677 1) 37),Z2665,Z3981⟩,⟨(R Z962 u27 27),(R u101 Z1896 101),(R u121 Z2942 121),Z4101⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1170 85),(R (R Z2219 u75 75) u123 123),Z3441⟩,⟨(R u1 Z417 1),(R u21 Z1458 21),(R u112 (R u79 Z2417 79) 112),Z3757⟩,⟨(R u78 Z703 78),(R u114 Z1757 114),(R u101 (R u85 Z2736 85) 101),Z4008⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1939 101),(R u121 Z3138 121),Z4132⟩⟩,⟨⟨Z155,(R (R Z1230 u96 96) u120 120),Z2265,Z3517⟩,⟨(R Z480 u14 14),Z1518,(R u112 (R Z2486 u80 80) 112),Z3868⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),Z1817,(R Z2803 u120 120),Z4029⟩,⟨Z1041,(R u101 Z1997 101),Z3204,(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1083 21),(R u121 Z2093 121),(R Z3262 u123 123)⟩,⟨(R u78 Z287 78),Z1328,(R u112 Z2356 112),Z3639⟩,⟨(R (R Z533 u15 15) u27 27),(R u32 Z1608 32),(R (R Z2620 u59 59) u179 179),Z3923⟩,⟨(R u114 Z924 114),(R u37 Z1874 37),(R (R Z2884 u64 64) u184 184),Z4089⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1140 21),(R Z2167 u122 122),Z3328⟩,⟨Z372,(R u91 Z1424 91),Z2382,Z3694⟩,⟨(R Z615 u75 75),(R u101 (R u65 Z1703 65) 101),(R u100 Z2681 100),Z3989⟩,⟨(R u91 Z970 91),Z1905,Z3052,Z4118⟩⟩,⟨⟨(R u65 Z115 65),Z1189,(R u112 Z2250 112),Z3488⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),(R u79 Z2424 79),Z3774⟩,⟨(R (R u78 Z719 78) u80 80),Z1785,Z2753,Z4012⟩,⟨Z1017,(R u37 Z1959 37),Z3155,Z4151⟩⟩,⟨⟨(R u100 Z174 100),(R Z1256 u27 27),(R u100 Z2269 100),Z3524⟩,⟨(R u78 Z491 78),(R u78 Z1543 78),(R u121 (R u114 Z2516 114) 121),Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1850 100),Z2814,Z4033⟩,⟨(R u21 Z1052 21),Z2011,(R Z3210 u122 122),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1104 85),(R u121 Z2106 121),(R u112 Z3302 112)⟩,⟨(R u78 Z293 78),(R Z1338 u122 122),(R u78 Z2362 78),Z3647⟩,⟨Z567,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2642 u123 123),Z3930⟩,⟨(R u114 Z928 114),(R u37 Z1882 37),(R u57 Z2925 57),Z4093⟩⟩,⟨⟨(R u65 Z69 65),(R Z1154 u151 151),Z2181,Z3372⟩,⟨(R Z401 u80 80),Z1434,(R (R Z2406 u15 15) u48 48),Z3746⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1735 u36 36) u50 50),(R u114 Z2688 114),Z3995⟩,⟨(R u91 Z980 91),(R u37 Z1910 37),Z3105,Z4122⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1196 32),(R u112 Z2256 112),Z3495⟩,⟨Z459,Z1496,(R u112 Z2464 112),Z3814⟩,⟨(R u79 Z765 79),(R u100 Z1797 100),(R Z2774 u50 50),Z4016⟩,⟨Z1024,(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4155 u120 120)⟩⟩,⟨⟨Z178,(R u121 (R u91 Z1274 91) 121),(R u37 Z2287 37),Z3557⟩,⟨(R u78 Z497 78),(R Z1548 u96 96),(R (R u114 Z2591 114) u122 122),Z3907⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1857 100),Z2829,Z4040⟩,⟨(R u85 Z1061 85),(R u100 Z2044 100),Z3227,(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1073 85),(R u112 (R u100 Z2055 100) 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u100 Z183 100),Z1296,(R u101 Z2320 101),Z3608⟩,⟨(R u78 Z502 78),(R u91 (R u79 Z1591 79) 91),Z2607,(R Z3914 u120 120)⟩,⟨Z900,(R u100 Z1865 100),(R Z2855 u120 120),Z4047⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1110 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3320⟩,⟨(R u79 Z335 79),(R (R u91 Z1389 91) u123 123),(R u112 Z2369 112),Z3665⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1659,Z2652,Z3937⟩,⟨Z946,(R u101 Z1892 101),(R u121 Z2939 121),Z4098⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1167 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3425⟩,⟨Z406,(R u21 Z1449 21),(R u112 Z2414 112),Z3754⟩,⟨(R u79 Z656 79),(R u100 Z1753 100),(R u37 (R u21 Z2716 21) 37),Z4004⟩,⟨Z1001,(R u101 Z1934 101),(R u57 Z3118 57),(R Z4129 u120 120)⟩⟩,⟨⟨Z147,(R u32 Z1202 32),(R u112 Z2262 112),Z3503⟩,⟨Z474,(R u32 Z1511 32),(R u112 (R Z2483 u80 80) 112),Z3823⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1809,(R u114 Z2797 114),Z4024⟩,⟨Z1038,(R u101 Z1987 101),Z3186,Z4160⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1078 21),(R u57 Z2074 57),(R Z3258 u123 123)⟩,⟨(R u100 Z187 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2346,Z3633⟩,⟨Z509,(R u91 Z1597 91),(R (R Z2616 u59 59) u179 179),Z3920⟩,⟨Z921,(R u100 Z1869 100),Z2863,Z4082⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1130 21),Z2152,Z3325⟩,⟨(R Z349 u69 69),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u78 Z2373 78),Z3689⟩,⟨(R (R Z612 u75 75) u80 80),(R u37 (R u1 Z1678 1) 37),(R u114 Z2675 114),Z3982⟩,⟨(R u91 Z967 91),(R u101 Z1898 101),(R u121 Z2943 121),Z4102⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),(R (R Z2220 u75 75) u123 123),Z3445⟩,⟨(R u1 Z420 1),(R u21 Z1462 21),(R u112 (R u79 Z2418 79) 112),Z3765⟩,⟨(R u78 Z706 78),(R u114 Z1758 114),(R u101 (R u85 Z2742 85) 101),(R Z4009 u120 120)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1941 101),(R u121 Z3143 121),Z4148⟩⟩,⟨⟨Z158,Z1235,(R u112 (R u100 Z2266 100) 112),Z3519⟩,⟨(R u78 Z486 78),(R u78 Z1532 78),(R u112 (R Z2487 u80 80) 112),Z3895⟩,⟨Z830,(R u100 Z1845 100),Z2806,(R Z4030 u120 120)⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),(R Z3205 u122 122),(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1085 21),(R u121 Z2096 121),(R Z3263 u123 123)⟩,⟨(R u78 Z288 78),Z1331,(R u112 Z2358 112),Z3641⟩,⟨(R (R Z538 u15 15) u27 27),(R u32 Z1609 32),Z2627,Z3926⟩,⟨(R u114 Z925 114),(R u37 Z1875 37),(R (R Z2885 u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1142 21),(R Z2168 u122 122),Z3351⟩,⟨(R Z374 u136 136),(R u91 Z1428 91),Z2394,Z3742⟩,⟨(R (R Z616 u75 75) u80 80),(R u101 (R u65 Z1704 65) 101),Z2682,Z3990⟩,⟨(R u91 Z971 91),(R u37 Z1906 37),(R (R Z3099 u122 122) u123 123),Z4119⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1191 32),(R u100 Z2251 100),Z3489⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),(R u79 Z2426 79),Z3810⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1787 u36 36),Z2767,Z4013⟩,⟨Z1020,(R u37 Z1960 37),Z3158,Z4152⟩⟩,⟨⟨Z175,(R u121 (R u91 Z1265 91) 121),Z2276,Z3525⟩,⟨(R u78 Z492 78),Z1544,(R u114 Z2574 114),Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1853 100),Z2815,Z4036⟩,⟨(R u21 Z1057 21),Z2027,Z3211,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1106 85),(R u121 Z2109 121),(R (R Z3312 u96 96) u120 120)⟩,⟨(R Z296 u69 69),(R Z1339 u122 122),(R u78 Z2365 78),Z3649⟩,⟨Z570,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2644 u123 123),Z3933⟩,⟨(R u114 Z929 114),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4094⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),Z2188,Z3378⟩,⟨Z402,Z1435,(R u112 Z2409 112),Z3747⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1749 100),(R u114 (R u100 Z2689 100) 114),Z3996⟩,⟨Z981,(R u37 Z1911 37),(R u57 Z3106 57),Z4123⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1197 32),(R u100 Z2257 100),Z3496⟩,⟨Z462,Z1500,(R u112 Z2467 112),Z3816⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u100 Z1798 100),(R Z2775 u50 50),Z4017⟩,⟨Z1026,(R u37 Z1972 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4156⟩⟩,⟨⟨Z179,(R u121 (R u91 Z1277 91) 121),(R u37 Z2290 37),Z3559⟩,⟨(R u78 Z498 78),Z1553,(R (R u114 Z2592 114) u122 122),Z3908⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1858 100),Z2849,Z4043⟩,⟨(R u85 Z1062 85),(R u112 Z2046 112),Z3231,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R Z1075 u69 69) 85),Z2064,Z3239⟩,⟨Z184,Z1305,Z2325,Z3610⟩,⟨(R u78 Z503 78),(R u91 Z1592 91),Z2610,Z3915⟩,⟨(R Z906 u50 50),(R u100 Z1866 100),(R Z2856 u120 120),Z4048⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1111 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u79 Z343 79),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R u112 (R u78 Z2370 78) 112),Z3666⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2654,Z3938⟩,⟨(R Z957 u27 27),(R u101 Z1894 101),(R u121 Z2940 121),Z4099⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1168 85),Z2198,Z3427⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),(R u112 (R u79 Z2415 79) 112),Z3755⟩,⟨(R u79 Z657 79),(R u114 (R u100 Z1754 100) 114),(R u37 (R u21 Z2719 21) 37),Z4006⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1937 101),(R u121 Z3132 121),Z4130⟩⟩,⟨⟨Z149,Z1214,(R u100 Z2263 100),Z3505⟩,⟨Z475,(R u32 Z1513 32),(R u112 (R Z2484 u80 80) 112),Z3854⟩,⟨(R u79 (R Z776 u75 75) 79),Z1810,(R u114 Z2798 114),Z4027⟩,⟨Z1039,(R u101 Z1995 101),Z3198,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1080 21),(R u57 Z2076 57),(R Z3259 u123 123)⟩,⟨(R (R Z272 u5 5) u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2351 u14 14) u48 48),Z3635⟩,⟨Z516,(R u91 (R u79 Z1598 79) 91),(R (R Z2618 u59 59) u179 179),Z3921⟩,⟨(R u114 Z922 114),(R u100 Z1870 100),(R (R Z2880 u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1131 21),(R Z2164 u122 122),Z3326⟩,⟨Z353,(R u91 Z1422 91),(R u78 Z2374 78),Z3690⟩,⟨(R (R Z613 u75 75) u80 80),(R u101 (R u65 Z1692 65) 101),(R u114 (R u100 Z2676 100) 114),Z3983⟩,⟨Z968,(R u101 Z1901 101),(R u121 Z2944 121),Z4114⟩⟩,⟨⟨(R u1 Z103 1),Z1182,(R (R Z2221 u75 75) u123 123),Z3473⟩,⟨(R u1 Z421 1),(R Z1470 u157 157),Z2420,Z3769⟩,⟨(R u78 Z714 78),Z1765,(R u101 (R u85 Z2745 85) 101),(R Z4010 u120 120)⟩,⟨(R (R Z1015 u28 28) u148 148),Z1957,(R u121 Z3144 121),Z4149⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1242 57),(R u112 (R u100 Z2267 100) 112),Z3521⟩,⟨Z488,Z1533,Z2488,Z3898⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1848 100),Z2811,Z4031⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),(R Z3207 u122 122),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1102 u150 150),(R u121 Z2100 121),(R u112 Z3293 112)⟩,⟨(R u78 Z290 78),(R Z1336 u122 122),(R u112 (R u78 Z2359 78) 112),Z3642⟩,⟨Z565,(R u32 Z1614 32),Z2639,Z3927⟩,⟨Z926,(R u37 Z1878 37),(R u57 Z2923 57),Z4091⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1143 21),(R Z2169 u122 122),Z3357⟩,⟨(R Z378 u136 136),(R u91 Z1429 91),Z2399,Z3743⟩,⟨(R Z617 u80 80),Z1712,(R u100 Z2683 100),Z3991⟩,⟨Z972,(R u37 Z1907 37),(R (R Z3100 u122 122) u123 123),(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1193 32),(R u112 (R u100 Z2254 100) 112),Z3491⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),(R u79 Z2427 79),Z3811⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1788 u36 36),Z2768,Z4014⟩,⟨Z1022,(R u37 Z1961 37),Z3168,Z4153⟩⟩,⟨⟨(R u100 Z176 100),(R u121 Z1268 121),(R u37 Z2278 37),Z3553⟩,⟨Z495,(R u78 Z1545 78),(R (R u114 Z2588 114) u122 122),Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1854 100),Z2823,Z4037⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2033 u36 36) u48 48),Z3225,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1107 85),Z2112,Z3317⟩,⟨(R u79 Z331 79),(R Z1340 u122 122),(R u112 Z2366 112),Z3651⟩,⟨Z576,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2645 u123 123),Z3934⟩,⟨Z930,(R u101 Z1889 101),(R u57 Z2927 57),(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3412⟩,⟨(R Z403 u80 80),Z1440,(R u112 Z2411 112),Z3749⟩,⟨(R u79 (R u78 Z645 78) 79),(R u114 (R u100 Z1750 100) 114),(R u100 Z2693 100),Z3997⟩,⟨(R u91 Z982 91),(R u37 Z1913 37),(R u57 Z3111 57),Z4126⟩⟩,⟨⟨(R Z139 u75 75),(R u32 Z1199 32),(R u100 Z2258 100),Z3498⟩,⟨Z463,(R u32 Z1501 32),(R u112 Z2469 112),Z3817⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u100 Z1799 100),(R Z2776 u50 50),Z4020⟩,⟨Z1027,(R u37 Z1973 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4157⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1280 121),(R Z2299 u173 173),Z3560⟩,⟨Z499,(R u32 Z1557 32),(R (R u114 Z2593 114) u122 122),Z3911⟩,⟨Z883,(R u100 Z1859 100),Z2850,Z4044⟩,⟨(R u85 Z1064 85),(R u112 (R u100 Z2048 100) 112),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1064 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
