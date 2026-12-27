import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2695792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354743648356) (lf 57349) (lf 57349)) (lf 62125695639569) (lf 15101305051) (lf 3309863)) (node (lf 3422724115) (lf 12685107381) (lf 1612349146651181126) (lf 3211615)) (node (lf 990895282450497676) (lf 647245) (lf 132507192058063) (lf 3539327)) (node (lf 26940786663461) (lf 1080987069898670284) (lf 8389615707) (lf 13087703092))) (node (node (lf 4630585349) (lf 12148170899) (lf 53332690001999) (lf 3391797)) (node (lf 117110136283283) (lf 175926021685296) (lf 136905372803303) (lf 3506533)) (node (lf 15100813457) (lf 7315497029) (lf 141303419363537) (lf 1294371)) (node (lf 483373) (lf 1531270608053633044) (lf 1711436585126035516) (lf 15436529766))) (node (node (lf 4765048839) (lf 846776247694688404) (lf 1585320401457348640) (lf 3227975)) (node (lf 1761439) (lf 6778626117) (lf 2056427) (lf 3408241)) (node (lf 55528894275589) (lf 7449731143) (lf 2023651) (lf 16912728188)) (node (lf 11879686309) (lf 14430134471) (lf 210014103650366) (lf 16643981379))) (node (node (lf 9731940485) (lf 4228358203) (lf 55531981545509) (lf 3375445)) (node (lf 1777801) (lf 6912925767) (lf 139104396091565) (lf 3539321)) (node (lf 56628003282983) (lf 7583965263) (lf 3080313) (lf 16912449571)) (node (lf 12819243183) (lf 14967087323) (lf 3416479) (lf 14362173526)))) (node (node (node (node (lf 1106053) (lf 136354877866086) (lf 1106053) (lf 1106053)) (lf 132503030849681) (lf 123709890928845) (lf 3424553)) (node (lf 12013756563) (lf 139100905971885) (lf 128108608413863) (lf 3440993)) (node (lf 8191210140627843104910) (lf 1679555) (lf 1080995317913600174) (lf 98965710602256)) (node (lf 1333091880732508168) (lf 5704933395) (lf 16980599003) (lf 125356405981236))) (node (node (lf 11074084997) (lf 33538661834773) (lf 6376054863) (lf 3522869)) (node (lf 12147925125) (lf 175925887369248) (lf 132506789388457) (lf 3457383)) (node (lf 811043) (lf 15906513101) (lf 9445818464107210014896) (lf 1491102)) (node (lf 1433773) (lf 119311307415701) (lf 139105067180221) (lf 16644489336))) (node (node (lf 1630343) (lf 9076653869361651925158) (lf 9445746397716005191888) (lf 3457353)) (node (lf 12282224787) (lf 55531042086981) (lf 62129722662957) (lf 3506545)) (node (lf 125905692598437) (lf 100949364644900102929432590) (lf 2056403) (lf 1491107)) (node (lf 11611185293) (lf 136903762043093) (lf 141303956250849) (lf 117661971955796))) (node (node (lf 11610988677) (lf 12819325107) (lf 1603336999258325028) (lf 3490133)) (node (lf 14564139145) (lf 98531217821735768159698950) (lf 8855504637150434525356) (lf 3391869)) (node (lf 100617059377319) (lf 62128917192781) (lf 3080313) (lf 11274838056)) (node (lf 11745419407) (lf 53332555817045) (lf 3547567) (lf 138552827412566)))) (node (node (node (node (lf 1204359) (lf 16643981419) (lf 1204359) (lf 1204359)) (lf 1080961229026328720) (lf 16980386013) (lf 3162411)) (node (lf 46732801122309) (lf 1564735) (lf 9076870068535266394278) (lf 3539297)) (node (lf 1319071) (lf 1925327) (lf 62129722499121) (lf 117657408552976)) (node (lf 128105521160359) (lf 14698586323) (lf 2072701) (lf 136351522422836))) (node (node (lf 13221601413) (lf 1387141674136125460) (lf 123710025162959) (lf 3440961)) (node (lf 14295408773) (lf 680003) (lf 1117020816129425576) (lf 3260781)) (node (lf 1859747) (lf 15906611405) (lf 1007715) (lf 14362591318)) (node (lf 1532067) (lf 990909030104334484) (lf 1153060609606779068) (lf 15033172035))) (node (node (lf 2751537157) (lf 12416639145) (lf 9445746397715736690848) (lf 3195211)) (node (lf 14429708423) (lf 125907840311429) (lf 68726792429613) (lf 3506547)) (node (lf 99517413499013) (lf 14966972615) (lf 1728691) (lf 14362632278)) (node (lf 1433647) (lf 136904298930389) (lf 3162371) (lf 14227955796))) (node (node (lf 113810124972175) (lf 1548349) (lf 130307497435301) (lf 3424599)) (node (lf 14698143899) (lf 5436399685) (lf 7584211047) (lf 3506557)) (node (lf 127005875314855) (lf 62128917192721) (lf 141303956054201) (lf 123156577386536)) (node (lf 8781505959783715618958) (lf 68725987057749) (lf 3227925) (lf 15772418144)))) (node (node (node (node (lf 1597587) (lf 138554572243056) (lf 1597587) (lf 1597587)) (lf 3959840787) (lf 9298167940976811344076) (lf 3326251)) (node (lf 12147925139) (lf 105015642808479) (lf 9076870067985174806694) (lf 3375461)) (node (lf 15100813471) (lf 5436448837) (lf 1657386792527724592) (lf 15771762704)) (node (lf 8560118005452542083208) (lf 1744981) (lf 1711436586065690684) (lf 14228570196))) (node (node (lf 7231862348606289805445) (lf 103915996995749) (lf 53332690051153) (lf 3547567)) (node (lf 1499283) (lf 1728707) (lf 876643) (lf 3285391)) (node (lf 29139809902597) (lf 5436465223) (lf 811059) (lf 1294443)) (node (lf 7315267629) (lf 188022797295698) (lf 7449862207) (lf 15435874371))) (node (node (lf 11342520455) (lf 136901614280873) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 1777813) (lf 1026932878448541828) (lf 139104396091621) (lf 3424633)) (node (lf 6641602578041397330052) (lf 16040714383) (lf 16712130743) (lf 1335403)) (node (lf 4228243495) (lf 1117015867454570708) (lf 3252619) (lf 138552693194836))) (node (node (lf 7674638256168252850316) (lf 4094074925) (lf 1062975421309026468) (lf 3178845)) (node (lf 846764701211852940) (lf 180325276237892) (lf 7584210991) (lf 3408255)) (node (lf 127005875298439) (lf 132505178595473) (lf 1121531562716496056) (lf 131952670539816)) (node (lf 3288703017) (lf 12839492374438441861196) (lf 3309861) (lf 126459138850916))))) (node (node (node (node (node (lf 155653) (lf 138553766936676) (lf 155653) (lf 155653)) (lf 7583703057) (lf 139103053766869) (lf 3326247)) (node (lf 1220755) (lf 139100906021045) (lf 1612349146651181094) (lf 3318163)) (node (lf 990895282853150860) (lf 745551) (lf 132507192058031) (lf 10604380176)) (node (lf 22542605918217) (lf 1728595) (lf 8389615675) (lf 116560312827956))) (node (node (lf 2483200005) (lf 12550856883) (lf 6510338135) (lf 3424565)) (node (lf 1220741) (lf 175926021685280) (lf 132506789404841) (lf 3359079)) (node (lf 303139) (lf 7315628109) (lf 132507057856721) (lf 1335454)) (node (lf 876591) (lf 1531274456545656852) (lf 141304224768237) (lf 1491051))) (node (node (lf 1122439) (lf 846777897163456660) (lf 1585320401457250336) (lf 3375433)) (node (lf 1499271) (lf 6778691653) (lf 1941613) (lf 3441009)) (node (lf 88255274378863047984037892) (lf 5302181903) (lf 2023635) (lf 11275624488)) (node (lf 12685025453) (lf 14967038151) (lf 141304224751857) (lf 16644595832))) (node (node (lf 11611021453) (lf 4228341811) (lf 59930162274341) (lf 3391829)) (node (lf 1777849) (lf 5839052807) (lf 139104127590605) (lf 3187075)) (node (lf 56627600613383) (lf 62128917192783) (lf 3080313) (lf 16912769148)) (node (lf 11879702671) (lf 16846135515) (lf 3449251) (lf 15772336214)))) (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 132503030833321) (lf 139103322218709) (lf 3457321)) (node (lf 14161240211) (lf 16980091061) (lf 127008828350631) (lf 3473761)) (node (lf 1318945) (lf 1794253) (lf 1974385) (lf 12214992912)) (node (lf 1333091880732491784) (lf 6107619411) (lf 16980598971) (lf 126455917625396))) (node (node (lf 13221568645) (lf 29140480991253) (lf 12913153249393756520526) (lf 3350935)) (node (lf 14295408773) (lf 1597507) (lf 136904835899561) (lf 3539303)) (node (lf 1351843) (lf 14832738501) (lf 8892402629997261095088) (lf 1294403)) (node (lf 1532077) (lf 990910679573217476) (lf 141304224522429) (lf 16912924796))) (node (node (lf 13356032135) (lf 101717107974313) (lf 8302034753247350751392) (lf 3490121)) (node (lf 14429708435) (lf 55531042021381) (lf 68727060930637) (lf 3539313)) (node (lf 99517145063557) (lf 14027448519) (lf 2056371) (lf 1335363)) (node (lf 15906218149) (lf 14564384981) (lf 141304157634800) (lf 123159530176596))) (node (node (lf 918828891648401540) (lf 16845889723) (lf 1603340847750348836) (lf 3539285)) (node (lf 972878685320413320) (lf 127008023109831) (lf 9298240007368015970476) (lf 3416479)) (node (lf 96218610196615) (lf 7584096337) (lf 3080313) (lf 13087604776)) (node (lf 16040452263) (lf 68725987057755) (lf 3383707) (lf 125359358771296)))) (node (node (node (node (lf 1335431) (lf 16644923512) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 14832804045) (lf 3195179)) (node (lf 1243022085866012676) (lf 516155) (lf 8781695141208057757862) (lf 3228003)) (node (lf 10805829777) (lf 1794243) (lf 1657386792662171728) (lf 123154966773776)) (node (lf 128104447385737) (lf 14295916691) (lf 68727732019293) (lf 138550545711156))) (node (node (lf 11074183301) (lf 1387137825643986964) (lf 123710025097375) (lf 3473729)) (node (lf 14295670933) (lf 811075) (lf 1117024664621465768) (lf 3309933)) (node (lf 1351717) (lf 15906480269) (lf 1007699) (lf 15033679968)) (node (lf 1053944579064430754) (lf 990910679573102740) (lf 1139548160517701820) (lf 15033983072))) (node (node (lf 2751602697) (lf 136901614297257) (lf 9445746396616225063072) (lf 3244363)) (node (lf 963870386419810438) (lf 125908377182341) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 125906229502117) (lf 16040714439) (lf 1126035161941164210) (lf 15033720928)) (node (lf 3288719399) (lf 15101272277) (lf 3187075) (lf 15772319828))) (node (node (lf 6493974569610265067656) (lf 4094124085) (lf 1062977070778040516) (lf 3473751)) (node (lf 981886983952621714) (lf 4765294601) (lf 62129856897103) (lf 3539325)) (node (lf 127004935774343) (lf 101553901350691461298487312) (lf 1153058410315186392) (lf 125355600674856)) (node (lf 1450033) (lf 68725987057741) (lf 3326229) (lf 131956428636256)))) (node (node (node (lf 873787397950718084) (lf 11289668610479358230546) (lf 1826911) (lf 3227955)) (node (lf 14295408787) (lf 105015844126878) (lf 132506789404901) (lf 3391845)) (node (lf 123705863954577) (lf 6241787981) (lf 141303419363565) (lf 131951059927056)) (node (lf 8560118009301034123400) (lf 51132995510293) (lf 1711436586065559612) (lf 14362787926))) (node (node (lf 1105927) (lf 846777897163571364) (lf 53332690051105) (lf 3178821)) (node (lf 1761427) (lf 1859779) (lf 1007723) (lf 3309935)) (node (lf 55528894308389) (lf 6376005711) (lf 679987) (lf 1925278)) (node (lf 4094009381) (lf 188022327492678) (lf 210014909087838) (lf 15436636262))) (node (node (lf 9731907717) (lf 16711622837) (lf 15504023779) (lf 3359055)) (node (lf 1515681) (lf 1630279) (lf 132507057823949) (lf 3449251)) (node (lf 8412490009117514285188) (lf 8781650092566125265038) (lf 16577781975) (lf 1925283)) (node (lf 7449468967) (lf 6376104027) (lf 3293443) (lf 123159664394326))) (node (node (lf 7674638256168252850312) (lf 8389107765) (lf 1062977070777794724) (lf 3277149)) (node (lf 990879889287708812) (lf 180324605132808) (lf 7449927759) (lf 3441023)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 1153058409375531192) (lf 136350717116456)) (node (lf 62125695672361) (lf 12839492372788973043788) (lf 3326245) (lf 15301697636))))) (node (node (node (node (node (lf 155655) (lf 15435915366) (lf 155655) (lf 155655)) (lf 97318524493969) (lf 14832853205) (lf 3375401)) (node (lf 1466515) (lf 16980091067) (lf 1612345298024710182) (lf 3375457)) (node (lf 122606352326811) (lf 12175328519692063703106) (lf 132507191861423) (lf 10939924496)) (node (lf 1333091880732508196) (lf 5839167571) (lf 1007707) (lf 117659824472116))) (node (node (lf 4630683653) (lf 6863008549520194945170) (lf 6510338127) (lf 3473717)) (node (lf 1482901) (lf 1441185969645944864) (lf 136904835915945) (lf 3408231)) (node (lf 319523) (lf 14027432133) (lf 141303419347121) (lf 11275583528)) (node (lf 876603) (lf 119311307530437) (lf 141304224768221) (lf 1925302))) (node (node (lf 11208302727) (lf 12416639143) (lf 1585320401323032608) (lf 3408201)) (node (lf 1761415) (lf 5704818693) (lf 68727060930661) (lf 3457393)) (node (lf 88255274414894044026257412) (lf 7449862223) (lf 2023603) (lf 12080930868)) (node (lf 15906250925) (lf 9076798002144061571270) (lf 141304224751841) (lf 16912449603))) (node (node (lf 13758505101) (lf 12685107355) (lf 1603340847750594628) (lf 3424597)) (node (lf 12416458901) (lf 56630687948871) (lf 139104127590573) (lf 3219847)) (node (lf 10846892702916925472774) (lf 6510223437) (lf 3080313) (lf 98967321215016)) (node (lf 16040468655) (lf 14698569883) (lf 3482023) (lf 131955757547606)))) (node (node (node (node (lf 1335429) (lf 16107044971) (lf 1335429) (lf 1335429)) (lf 132503030800529) (lf 15101305045) (lf 3506473)) (node (lf 1220629) (lf 16980091053) (lf 131407143297191) (lf 3490145)) (node (lf 6509830161) (lf 1695939) (lf 62129856946257) (lf 13087408144)) (node (lf 101716168335525) (lf 5839151123) (lf 16846119099) (lf 12080472116))) (node (node (lf 10000375941) (lf 33538661720085) (lf 123710025195735) (lf 3375425)) (node (lf 14295670933) (lf 565315) (lf 136905372803241) (lf 3178861)) (node (lf 1368227) (lf 15906480325) (lf 9445818464107209818288) (lf 1597598)) (node (lf 1532079) (lf 990910679573217428) (lf 1153060609606910172) (lf 14228676692))) (node (node (lf 1122313) (lf 12416639157) (lf 9445746397716005191840) (lf 3539273)) (node (lf 14429905043) (lf 97926681115943859833552900) (lf 68727060930605) (lf 3359091)) (node (lf 125906229469349) (lf 14966989007) (lf 1859795) (lf 1597603)) (node (lf 15906349229) (lf 15101272279) (lf 141304157569248) (lf 125358553464916))) (node (node (lf 113809185431687) (lf 12550824091) (lf 130307766132933) (lf 3359063)) (node (lf 10671579283) (lf 127008023044231) (lf 9298226494919463764140) (lf 3441021)) (node (lf 127005338443943) (lf 6510223377) (lf 136905775325369) (lf 116559507521576)) (node (lf 16040583343) (lf 68725718605909) (lf 3211529) (lf 126458870415456)))) (node (node (node (node (lf 1597575) (lf 16912449643) (lf 1597575) (lf 1597575)) (lf 3959857203) (lf 16980353237) (lf 3244331)) (node (lf 1243039678052057092) (lf 516143) (lf 9076843046387410583718) (lf 3309923)) (node (lf 15100813471) (lf 1053962173398220994) (lf 1657386792662171696) (lf 125353990062096)) (node (lf 6789194545579406164104) (lf 14698602707) (lf 68726792364093) (lf 1491011))) (node (node (lf 13221666949) (lf 11363464594523139899412) (lf 1004422578034032798) (lf 3506497)) (node (lf 117110136283269) (lf 1614019) (lf 893035) (lf 3211631)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 1007667) (lf 15302115428)) (node (lf 1417261) (lf 1761367) (lf 1153060608667254972) (lf 15301640259))) (node (node (lf 9740061023700435124228) (lf 16711622839) (lf 1859683) (lf 3260747)) (node (lf 1319061) (lf 1026937276964839618) (lf 110016824881924623630434348) (lf 3375481)) (node (lf 125905692565637) (lf 13893165199) (lf 16712130791) (lf 15302156388)) (node (lf 4228259887) (lf 16711885013) (lf 3195139) (lf 131955623329876))) (node (node (lf 7674566190327676371080) (lf 8389107771) (lf 1062977070778040484) (lf 3490135)) (node (lf 14832607393) (lf 5436399625) (lf 62129856897071) (lf 3359103)) (node (lf 127005875364007) (lf 132506252353743) (lf 1153058410315186360) (lf 126455112319016)) (node (lf 3288719401) (lf 68725718556749) (lf 3178785) (lf 136354475212896)))) (node (node (node (lf 1089541) (lf 12282405043) (lf 53332690034775) (lf 3309875)) (node (lf 12147925139) (lf 4228358193) (lf 136904835916005) (lf 3424613)) (node (lf 1319057) (lf 7315529805) (lf 132507192107217) (lf 136349106503696)) (node (lf 8560118009301034107016) (lf 1531274456545771588) (lf 14020088513050138345532) (lf 15033876576))) (node (node (lf 2617319431) (lf 846777897163571348) (lf 53332689952801) (lf 3227973)) (node (lf 1302663) (lf 1613893) (lf 1941739) (lf 3342703)) (node (lf 55528088969221) (lf 7449747535) (lf 1666398938913718322) (lf 16107421808)) (node (lf 7315234853) (lf 188022797295686) (lf 210014909087806) (lf 1597547))) (node (node (lf 11342520453) (lf 16711622825) (lf 1876069) (lf 3211601)) (node (lf 1777825) (lf 5839118407) (lf 132507057823917) (lf 3473785)) (node (lf 1368103) (lf 1712209) (lf 16577781943) (lf 16107462768)) (node (lf 7449600047) (lf 8255152219) (lf 3326211) (lf 125358687682646))) (node (node (lf 7674638256168252833928) (lf 8389107757) (lf 1892455) (lf 3293533)) (node (lf 990895282853200020) (lf 180325276237832) (lf 7449927727) (lf 3473791)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 2056315) (lf 138549740404776)) (node (lf 3288670225) (lf 123709890978005) (lf 3211559) (lf 15772450916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131956831289446) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030849705) (lf 16980353243) (lf 3408169)) (node (lf 1728659) (lf 12685058221) (lf 1612349146650951718) (lf 3408225)) (node (lf 10671579279) (lf 1695949) (lf 131407143362735) (lf 92368640737296)) (node (lf 1333088032240467976) (lf 6107603027) (lf 1007675) (lf 123157382692916))) (node (node (lf 4630814725) (lf 1482805) (lf 6376087639) (lf 3506485)) (node (lf 1745045) (lf 175926021586976) (lf 136905372803301) (lf 3424615)) (node (lf 417827) (lf 14832771277) (lf 9445818464107210014928) (lf 12080889908)) (node (lf 10994736881380318609442) (lf 117112149942421) (lf 141304224768189) (lf 16107618416))) (node (node (lf 1368199) (lf 12282388647) (lf 141302345474209) (lf 3424585)) (node (lf 1761463) (lf 6778560517) (lf 62129722662989) (lf 3482023)) (node (lf 99517413531813) (lf 7449731087) (lf 2056419) (lf 1490979)) (node (lf 12684992677) (lf 123709622509781) (lf 141304224686305) (lf 16913031292))) (node (node (lf 112711552868493) (lf 16845873339) (lf 1603340847750594596) (lf 3473749)) (node (lf 14564139169) (lf 56630687883271) (lf 130307497500845) (lf 3375485)) (node (lf 10847144907794593103878) (lf 7583965261) (lf 3080313) (lf 12215189544)) (node (lf 12819226791) (lf 1810525) (lf 3514795) (lf 136353804124246)))) (node (node (node (node (lf 1597573) (lf 16108052592) (lf 1597573) (lf 1597573)) (lf 1080961229026328744) (lf 15101305037) (lf 3522857)) (node (lf 46732801122323) (lf 1135011022429913260) (lf 9076870068535266394310) (lf 3514795)) (node (lf 158336117121040) (lf 1794255) (lf 62129856946225) (lf 116557896908816)) (node (lf 101716705222823) (lf 14430150867) (lf 1135045110511911098) (lf 131953475846196))) (node (node (lf 11074117765) (lf 1387141674136125476) (lf 123710025195679) (lf 3408193)) (node (lf 12147925125) (lf 581699) (lf 1080992019110461608) (lf 3195245)) (node (lf 1466531) (lf 13758931085) (lf 9445818464106941382832) (lf 14228373588)) (node (lf 1925295) (lf 972894631594852500) (lf 1153060609606910140) (lf 14362894422))) (node (node (lf 2751537159) (lf 136901614297269) (lf 9445746397716005126304) (lf 3162443)) (node (lf 12282224775) (lf 125908377247941) (lf 68726792429645) (lf 3391859)) (node (lf 125905424130181) (lf 16040730831) (lf 1859763) (lf 14228414548)) (node (lf 15906218125) (lf 16711885015) (lf 141303889133792) (lf 126458065109076))) (node (node (lf 96217938927759) (lf 16845856923) (lf 128108474179749) (lf 3408215)) (node (lf 12550660251) (lf 963883583311200390) (lf 1957999) (lf 3473789)) (node (lf 100616656707719) (lf 7583965201) (lf 141303956185273) (lf 117659019165736)) (node (lf 16040452239) (lf 53332555767885) (lf 3178773) (lf 15033262176)))) (node (node (node (node (lf 1335443) (lf 136355548954736) (lf 1335443) (lf 1335443)) (lf 3557187603) (lf 16980353229) (lf 3309867)) (node (lf 1220755) (lf 105015911309471) (lf 9076870068535266164902) (lf 3342691)) (node (lf 10805829777) (lf 1679437) (lf 1657386792661942320) (lf 126453501706256)) (node (lf 8560118009301034123428) (lf 8043744303020015894674) (lf 1711436586065690716) (lf 1597622))) (node (node (lf 13221798021) (lf 1387141674136010772) (lf 1843297) (lf 3522881)) (node (lf 1302675) (lf 1630403) (lf 909419) (lf 3244399)) (node (lf 55528357437477) (lf 1695823) (lf 811091) (lf 15436333158)) (node (lf 3288703013) (lf 1540282755446358086) (lf 8255299679) (lf 15302418532))) (node (node (lf 9731907719) (lf 12416622761) (lf 6913040483) (lf 3293515)) (node (lf 1515669) (lf 954875284410613892) (lf 110016824868412175078228012) (lf 3408249)) (node (lf 125906229436549) (lf 16040845519) (lf 16712130775) (lf 15436374118)) (node (lf 7449485359) (lf 16711950553) (lf 3227907) (lf 136353669906516))) (node (node (lf 7674638247921714299016) (lf 68723570860085) (lf 1044961022799544484) (lf 3539287)) (node (lf 14832607373) (lf 5436383241) (lf 7584211023) (lf 3383707)) (node (lf 127005338427527) (lf 123709085573265) (lf 1153058410315055288) (lf 11275165736)) (node (lf 7583703087) (lf 12839366271999406669900) (lf 3326241) (lf 138553498501216)))) (node (node (node (lf 1409359877) (lf 12550840499) (lf 6510338139) (lf 3375413)) (node (lf 14295408787) (lf 4228358177) (lf 128108608659625) (lf 3457381)) (node (lf 1843361) (lf 6241755205) (lf 132507192107185) (lf 138548129792016)) (node (lf 385069) (lf 1531274456545771540) (lf 14020088513050138345532) (lf 15302312036))) (node (node (lf 4764803079) (lf 828761849185206420) (lf 1585320401457348688) (lf 3293509)) (node (lf 1499295) (lf 5704884293) (lf 1958123) (lf 3375473)) (node (lf 55528894341157) (lf 6375989319) (lf 2056439) (lf 16644292728)) (node (lf 7315365933) (lf 14564384967) (lf 210014908956734) (lf 16107724912))) (node (node (lf 11342585993) (lf 1116994424628740264) (lf 59930162520101) (lf 3342673)) (node (lf 1515657) (lf 6912860231) (lf 139104396091597) (lf 3506553)) (node (lf 25841275035655) (lf 6510223439) (lf 2039929) (lf 16644333688)) (node (lf 11879702695) (lf 6376087635) (lf 3350935) (lf 126458199326806))) (node (node (lf 1204243) (lf 68723570810925) (lf 61029808136231) (lf 3342685)) (node (lf 990895282853200012) (lf 180325276221448) (lf 110620845065368920025317422) (lf 3506559)) (node (lf 1384489) (lf 132506252353681) (lf 1024123) (lf 12215287860)) (node (lf 7583703081) (lf 139103322218715) (lf 3227943) (lf 131956697071716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ca40dc2e1076d 0x207e138881d882a 0x90a410c6db0d11 0x16fa411c0af0296) (w 0xe141dc48258afe 0x71c0e480f8904f 0x165c299839c81f3 0x179437686671053)) (q (w 0x11ac34e869f0bc6 0x16fa2f2c4c50586 0x1241ad482b8a66 0x6b40f280f30866) (w 0x20b6375869a86b7 0x190c417c6f70cd9 0xb8417d83bd1063 0x20d637586e89067))) (q (q (w 0x20e62cb88378d0e 0x13c42de483b8882 0x136401a82d8907b 0x16242d683ab075a) (w 0x994079483f8722 0xee2420c0fb0206 0x27c00d48438a76 0x21161d583ad006a)) (q (w 0x16b4423c5490759 0x212e1c2839e9093 0x213604c80a90035 0x1b9c427c6f70de9) (w 0x2dc05e801a90a3 0x1b0242ac06110a7 0x14fc2d64857906a 0x1bd437b86d490b3)))) (q (q (q (w 0x2b41d6485b8aca 0x178c36c856690bb 0x1982430c68910bf 0x18ba431c66d0dee) (w 0x1b9432848658dd6 0x1ac635c86b090cf 0x1bd4434c6f70d09 0x21b643183a090d7)) (q (w 0x1b362f586cd0a79 0x21be12b825b0ef5 0x18b42f586f50b7d 0x21ce36d862290e3) (w 0x21d635486c70ce5 0x16ea43bc53708d1 0x198a43cc5eb0dea 0x21f6343887b8dd6))) (q (q (w 0x19b243fc4d908e5 0x22061db886990d2 0x18d4346c68f0d19 0x220e43286208c6b) (w 0x1992442c57f0b75 0x189c11948878db6 0x16ea444c6690bce 0x22361db888b8a66)) (q (w 0x159a447c5e70dfd 0x224633185e10dae 0x1e42449c57f0b79 0x21be437876504ba) (w 0x18c244ac6f70c59 0x225e153885f90be 0x16ca44cc5450479 0x1bdc35f489b8666))))) (q (q (q (q (w 0x1e6244fc6a3113b 0x1f5a450c77f015a 0x16d2451c791015a 0x218422148a589b2) (w 0x185c3418656914f 0x15da454c1a7060a 0x88411e48ab8ab2 0xd0c1a3888c915b)) (q (w 0xd1e13885b08687 0x18660d385df0c31 0x11a2446c38f0759 0xa2c2d848af8a72) (w 0x22ce08887249163 0x1e0a45ac1110e51 0xeb245bc0a5014e 0x104c18a48b9882a))) (q (q (w 0x9443bf48bb880a 0x9343b348bd8eca 0x188245ec8bd04ae 0x1f0c00d48bf8dd6) (w 0x9743d447c38ebe 0x137c2da48c184a2 0x1a3c31348c3882e 0x22241d048c58cd2)) (q (w 0x1a7c36386669113 0x232623483a1118f 0x232e0b8855d092d 0x233610e828b0479) (w 0xaa244ac8950de9 0x1a3c33448cf9106 0x234e12c857491a3 0x235608f81110e65)))) (q (q (q (w 0x235e095812d0331 0x1b6246cc4c30b69 0x1b5a318c6310db6 0x1bdc35148db90f6) (w 0x23762c285be8d47 0x6a46fc5350b7d 0xf9c2d848e1812e 0x239629d83a091c7)) (q (w 0x1bd230bc617034d 0x239e28b889d913a 0x104445845c18b82 0x16fc29a823291d3) (w 0x17ac2f086f50c42 0x1c8c396801a8c43 0x30406280bb0e5b 0x30c05c801a91d7))) (q (q (w 0x21ce43986ec91db 0x1bb2422c8bb1089 0x21cc2cd48bb8db6 0x7fc467823690e7) (w 0x28c47048cf8276 0x23be2bf859a91c3 0x1662478c57f0b31 0xe3c42248f390a2)) (q (w 0x95412d877e908b 0x23de12a879891eb 0xeb411285a50aa5 0x23e61c780d70176) (w 0x3aa432c8650dd1 0x16342a948fb8146 0x21ce439822e91fb 0x19b447fc423076d)))))) (q (q (q (q (q (w 0x219c35a49018bd6 0x240e27f86b5860a 0x1bec482c6db0ce1 0x1b6c3234907876e) (w 0xbf4344c6891213 0x1b4c2eb490b8886 0x243e0038615121b 0x11cc23b81cb09d5)) (q (w 0x7140e5819c9223 0x163c2a941c589d6 0x245614481b29227 0x245e36186db0c11) (w 0x130c0998519030a 0x245248cc47308ee 0x246e11e89158506 0xc14003890d0ca5))) (q (q (w 0x24762618598921b 0x20e61f98839087d 0x247e2f086e90b35 0x1114490c8370b35) (w 0x249629884669247 0x1982493c21d047d 0x1bac32249299202 0x138c23a492b8cc6)) (q (w 0xa1414681b2925b 0x24c609d8468925f 0x1772435c86b0b7d 0x10dc2e645dd8bbe) (w 0x24ce29b84648bbf 0x1784331869b073a 0x24d611185528d37 0x1b9a49bc68d087d)))) (q (q (q (w 0x1a3c33a4939905e 0x22b604e88ac9277 0x209249ec13b0309 0x1bec220859b053e) (w 0x17ac2f186850dce 0xe141db866d0ce2 0x165a2f5c3f10afe 0x4ec235493f8afe)) (q (w 0x20de41b84449283 0x1e9a440c8810881 0x11024a1c79f098a 0x63c0bd49459242) (w 0x21942cc418f83be 0x622432c27b0552 0x192c2f3860d03fe 0x16624a3c36b05fa))) (q (q (w 0x252e13d8949899a 0x1834325c68f0c95 0x25361b585188c1b 0x15d21b8c3710885) (w 0xb0c1ce494f8aaa 0x254e44386ec92a3 0x19a42cd8533073d 0x189c2f185e70dda)) (q (w 0x175c00345e78c46 0x19941cf45d98bb2 0x8c4376853b0bc6 0xe7a2f1c5e70b36) (w 0x178a311c3851252 0xd74293492984f6 0x255613d859a8a4f 0x1cc2494c57f1251))))) (q (q (q (q (w 0xe5447e49578846 0x256601b815891fb 0x1af24adc2c30f11 0xb0c3cf495d8c32) (w 0x2586190859692bf 0x18224b1c21d0475 0x9ac2a946099042 0x183e2f4860e9043)) (q (w 0x8f441182210035 0x259e0b681b292cb 0xbf24b4c2910b79 0x17a4314496b86d6) (w 0x18a648781a68bd3 0x8c2487c24f124d 0x69a4b6c5350bce 0x14c423246158c2a))) (q (q (w 0x25c6329830492df 0x6ca2efc5910bbd 0x166a4b9c2870502 0x198c374839d0a66) (w 0x1b1c36245e18bc2 0x1464345c68b0d8b 0xb0c17c4975888a 0x22c42a5824092ef)) (q (w 0x19124bdc28b12f3 0x7fc49e497d905a 0x260632582f892ff 0x8f24c1c0330479) (w 0x1b1c3244985838e 0x2260448224930f 0x11d24c4c24f12c5 0xaf41d0498b89ca)))) (q (q (q (w 0x1744003498d88ee 0x1b1c30545d18ba6 0x19d444785ba8ba7 0x4ec23b8802911f) (w 0xe1447f498f8266 0x17ae21185ea9323 0xaf41ce499385b6 0x108c440499588e6)) (q (w 0x63e096818e9103 0x25724cbc2b705dd 0x16fc0ee84ff0526 0x168c49a49998b76) (w 0x24544b249358366 0x2456096816d04b2 0x4b40bd821d1235 0x211617588449237))) (q (q (w 0x17324cdc2d308ed 0x6c0ab84ed0a56 0x15d411e82430442 0x267e09d8186933b) (w 0x166a4d0c06300f1 0x21a422149a38a6a 0x269616983b290d3 0x14ac2c781ab09d9)) (q (w 0x15fc2ce49a78982 0xf5447a85788b3b 0xe024d4c4890aaa 0x474039807b00ca) (w 0x18d631a84449357 0x1e2417c82bd1231 0x190c3b2897703fe 0x19b43bf86f702e2))))))) (q (q (q (q (q (q (w 0xe143c788ff06d6 0x1e0c3c987850b86 0x26a424582db02ba 0x155447a8579079e) (w 0x42c22147938912 0x1bdc385868500f6 0x251c336804d00a6 0x1e9c3b3899106d6)) (q (w 0x1ea48cc4230f32 0x14c38889ad823a 0x1dbc3f28947009a 0x5d42e183cf1232) (w 0x57448a891b03be 0xd541a5831105b6 0x15542bc83cf05de 0x12c096884d0912))) (q (q (w 0x2e41cb4915856e 0x71c0d982670aa6 0x8740ba890f047a 0x1e4c42689150f56) (w 0xf3c1778311061e 0x155409688f50af2 0x122c244804b056e 0x23d42ba47939352)) (q (w 0x1e4e24485550f26 0x1e9c4c8836b10d1 0x3f2434c4230f32 0x162c133826f0832) (w 0x1a842354419886e 0xf3c2bc49158d1e 0x95424485551233 0x1b1c33989909237)))) (q (q (q (w 0xb0c324c2f90c92 0x154c06e84189353 0x88c0058033072e 0x11dc26e81b302b2) (w 0x192415e891108e6 0xb6c09689a91006 0x1e4c113848b056e 0x12242aa857902ea)) (q (w 0x19260b887e904aa 0xaf417b898f030d 0x1ec02d8158931f 0x11cc23b852509ba) (w 0x26a602d80748a4b 0x200c29282d70062 0x175c003804f133e 0x24418286530da6))) (q (q (w 0xe741d083e9011e 0x1814330811d131e 0x20644c8866d0dee 0xdb41b2836b0e3e) (w 0x1fa43be83850c92 0x4b43b087c5102a 0xd2c1878307044e 0xadc177833706aa)) (q (w 0x1224245891b0096 0x1e4c0ae82db02e2 0x262c1cb89348a4b 0xb5c01b800b08ea) (w 0xe5c2a942d585aa 0x564111800b0baf 0x11dc2d184e50366 0x14c4a3422388e6))))) (q (q (q (q (w 0x15e22d1c7e50e22 0x1554244825501ba 0x168e2d1876e8c93 0x154c20c80690365) (w 0xb6096802d048e 0x40c2d282470aa5 0xadc096892f11c2 0xe5c324802d0096)) (q (w 0xc3c29283070016 0x5d448d804b05de 0xb62aa82b70916 0x91e4bb860d12fd) (w 0xadc096802d11d9 0x1b1c33983bc805b 0x108c3e6893d0c16 0xb543ea822303fe))) (q (q (w 0x1f643e4876d0b86 0xbbc183830f005a 0xb6c096815d1236 0x5d4113804b056e) (w 0x1224245879302e2 0x12242aa85750aaa 0xf542bc402d84aa 0xc4448c82ee8447)) (q (w 0x155412a8223005a 0xb6244804b056e 0x11ca123c36b048d 0xb56271892d12b2) (w 0x2c0ac82d708ed 0xc542c48553044a 0xe5418a441985aa 0x89216ac2d50832)))) (q (q (q (w 0x16241ca8553010a 0x16942d380fc8833 0x2ec07982250aa6 0x89c20c80d70182) (w 0x91c39e40f3825a 0x6b41e080f2848f 0x15cc025812d02f6 0x3ce1e7857904ba)) (q (w 0x3cc3cf8111048d 0xb542e182db02ba 0x6b40d7857311f2 0x974025817b0352) (w 0xadc11383cf0af2 0x15cc47c88f7025a 0x974025817b035a 0x4b411383cf0af2))) (q (q (w 0xbac2bc825d0ece 0x122c2448555079e 0x1d2079c02d0f26 0x1ca4385805f10aa) (w 0x4b4434810b021a 0xd2c3cd82b705b6 0x12c15b82ef06aa 0x9742ba85c30446)) (q (w 0x3cc01684890aaa 0x14c4d6870a835f 0xb6c3d38947009a 0x14ba123c3550696) (w 0x1d9c0ef82470b86 0x4b40ae81af02f6 0xd2c016848d0912 0x12c15b80f305de)))))) (q (q (q (q (q (w 0x6be07880fc81e7 0xb601680f30f55 0xbba079c4c50b2d 0x4a44ae424786a2) (w 0xcf40ee853d09fe 0x6fc28682770452 0x10fc2dd8825096a 0x1bec36885970b36)) (q (w 0x1b6c34786e70d0a 0x19b433886750dee 0x15fc1c289910c46 0x97411142d587e2) (w 0xf06112891286a3 0x106639780bf0f31 0x1b9c1d983e70b2d 0x19b442986f705a6))) (q (q (w 0x4b421183bd0e52 0x1e6c2bf82b705b6 0xd2c29584c309da 0x164415b82ef060e) (w 0x211406b804b031e 0x9740bd85cd0352 0x4b41ea822304aa 0x122402582b70aaa)) (q (w 0xb42c88437091a 0x3c42c785d6831f 0x30405b8109044a 0x6b40f481e70e52) (w 0x95412e80db02f6 0x36e1138591025a 0x79e137826d0aa5 0x79c08482691041)))) (q (q (q (w 0x42605b83970782 0x422112c42305a9 0xd541128731017e 0xf3c06e82ef061e) (w 0x63c20c80db0af2 0xb6c2aa847d025a 0x122c244804b056e 0x36e113802d0b22)) (q (w 0x12c15b83c3048d 0x1cec06082ee8213 0xadc08480db0622 0x219c34040db8096) (w 0x1844d44109860a 0x896132828e831f 0x15e2123c1fd0551 0x304393426584b6))) (q (q (w 0x12242aa83cf04ca 0x36c47a426981b6 0xb5637880f284df 0x88c3c189930059) (w 0x1e142aa848904de 0x1e6206dc0db04d2 0xc44096897302ea 0x9a402582b705de)) (q (w 0x122406d826f0446 0x77c4ce43c18aaa 0x87400d817b02a2 0x2594121823d0442) (w 0xe143cd4151825a 0xaf436d8665073a 0x13b42d084770dda 0x8e42e6852b0986))))) (q (q (q (q (w 0x1f7211cc2710b22 0xeea1e1c7e50bca 0x1bac33783c3070a 0x15f44d3859b0dd2) (w 0x6c1cb855302ae 0x4cc1f882230b22 0x154a1e1c84d047e 0x8e41e1858f010e)) (q (w 0x6a40d681df02ea 0x9c4187848b05b6 0xd2c0a883c107e2 0x9a41778311060e) (w 0x9bc06d812d109a 0x122424684370b22 0xb42aa82b70096 0xc1c1a5815112e6))) (q (q (w 0x36c42682ef0622 0x1554096826904de 0x1234244804b056e 0x36e0168591086e) (w 0x4b40bd825d0ae9 0x36c244804b0aaa 0x16ec44e851482a3 0x9a605f872e8473)) (q (w 0x1554137c2550ae9 0x15ca188c0db0912 0xf0e3cc83c187aa 0x3a403d85eb0b45) (w 0x14bc2ba83cf01ce 0x15541e782ef0696 0x5742b982b705b6 0x5b402583c303d2)))) (q (q (q (w 0x36c188815103be 0xb42aa8489091a 0x36e1278574805b 0x54623b832d08e9) (w 0xe720f4c2bd0765 0xb0c177c5a112a6 0xf0e37b86988623 0x8cc244c53908cd)) (q (w 0x13b64a9859a8917 0xeec286c5370901 0x13b6276839e8a4b 0x16ea295c06f00f5) (w 0xf0c37a452f89e2 0x169647385ba8b47 0x15da2d3c6db0df5 0x6ac14d45d787a2))) (q (q (w 0x116c24a429b8352 0xbfa305c555093a 0x22ec34e46499256 0x11ac332c5990ca7) (w 0x8744c189888ce3 0x1a0627884868ceb 0x6ac10f815b0475 0x1a3e37586a48357)) (q (w 0x40a368c3530a11 0x13f445446e98392 0x14dc24246f589f6 0x1d8641882fa8e3f) (w 0x1b0a3c1c45b0921 0x1afc28b47858db6 0x3ac014823e8f27 0x13c424047d98152)))))))) (q (q (q (q (q (q (q (w 0x211627885149043 0x119a34ec6db0d39 0x134409b859f0ca6 0x214e4638464909b) (w 0x1a9a42ac4c30b5d 0x106c22845a78b4e 0x15fc2d2486786ba 0x1aa636386a88b4b)) (q (w 0x1142331c68f0cc5 0x1662218c3750862 0x1314338468f898a 0x245433446718586) (w 0x11ac329859e8cd3 0x194e363869e8b3f 0x1a7e2aa849d0af1 0x191a363c0a50485))) (q (q (w 0xbfc28c86478f0a 0x7c23c2c05306de 0x152c11e486980de 0xf9c04685b111c3) (w 0x11aa473c39d0742 0x8f4099854b10aa 0x5d412448558486 0x166c45d86d891db)) (q (w 0x22ee2bf86d98ac2 0xef447cc82f0da9 0xee2489c2e10ac2 0xe1447cc56111f2) (w 0x246620885b0922b 0x11a248dc85b1049 0x236c1cf492b857a 0x16ba46dc3850ac2)))) (q (q (q (w 0xb843f2493589b2 0x11a41e1866c928f 0x115c17082c30776 0x19b605683ae8787) (w 0x25662cb88570a31 0xbfa4aec54f0475 0x153c11f496586de 0x26261c7866c9307)) (q (w 0x1a4c7c32908a5 0x14c17f45dd8bba 0x1cee05f873a9323 0x8fa4c9c0bf0e81) (w 0x191c17e499d82ae 0x267e1b784f10a2e 0x15824d3c4570905 0x261411f49ad8daa))) (q (q (w 0x2c00480d2930b 0x26c61338552935f 0x18da4d9c44701d5 0xdbc28c46378c72) (w 0x26d601781028c73 0x26de17084570909 0x1cfa4dcc57d0b65 0x11c12449bb817e)) (q (w 0x1a9e36d86a6937b 0xeba36dc40b0759 0x15fc33849bf8056 0x23ce47988249383) (w 0x11e2334c6690739 0x200a4e1c5ad0a8e 0x88406949c58586 0x7240ad49c7843a))))) (q (q (q (q (w 0x163a4e4c12b005e 0xae41cb44c18982 0xb5e15a82d6872f 0x5ea16cc2b505b1) (w 0x4b40be417b825a 0x142625f850882fb 0x13aa274c4bd09d1 0x4ac0ad44eb897a)) (q (w 0x566095815882b7 0x36a044c26d0111 0xf2c4c440db8ab2 0x12fe25f86d084db) (w 0x135226bc4b509ad 0x12d426944d5896a 0x596092816489a7 0x86a092c12502cd))) (q (q (w 0xab41664127824e 0x86e15782e882cf 0x1162166c4b709fd 0x48c0a142e98972) (w 0x48e09181448287 0x63a0a2c24f0ce9 0x12f40e2418f823a 0x6ae0d881aa838b)) (q (w 0xd0a0d8c313107d 0x8043c243438852 0x12f625b86f488b3 0x1a0f1c1e306b5) (w 0x1754003435b8bb6 0x13fe30881a6800f 0x49a0d3c613034d 0x1874093458f8c36)))) (q (q (q (w 0x17563278304824f 0xc122edc6510609 0x195c18246118caa 0xc1632c83048c27) (w 0xba21a4c65b0691 0x1a5c174461b8d26 0xba634a82e88c3b 0xd2229ec6cf0a79)) (q (w 0x1bac29e43498dee 0x13fe37184fe8a7b 0x1aba2eac6e30ba9 0x1b94003464f8dca) (w 0x69e37281a6800f 0x17c22edc6e50bb5 0x1b4c2ff45f18da6 0x18f6369863c8bff))) (q (q (w 0x163a320c6d30c81 0x1b4c30d458f8da6 0x184635c86108c37 0x19f231fc6830c7d) (w 0x1a0c1ad46518d06 0x184e341861286b7 0x180a2fdc62b0bf5 0x18ac2f946038c56)) (q (w 0x17de31585f68be7 0x6a186c30d0035 0xad400d42b98572 0x18ae3de801a856b) (w 0x6a155c2ab0035 0xaec00d42b7856e 0xc26184801a8577 0x6a189c3130035)))))) (q (q (q (q (q (w 0x1edc00d46558ed6 0x19663d6801a8caf 0x6a32dc7c70035 0x1ebc00d46758f7e) (w 0x1a0e3cb801a8cfb 0x6a349c7bb0035 0x1e0400d46958f66 0x6e386801a8d2f)) (q (w 0xc5200cc0190629 0x3c18a46af8e9a 0x5600a8314801f 0x22218ac75b0d5d) (w 0x1d643154089825e 0xaae3a582aa8c57 0x187215dc1310575 0x4a4174461d8252))) (q (q (w 0x4a6094861a85d3 0x195a30dc7430ca9 0x1d3c32c46558eaa 0x19663b1865a8caf) (w 0x19f232dc75d0ce9 0x1d2434146758ea2 0x1a0e3ab86928cfb 0x1a5a349c7530d29)) (q (w 0x1c1400d46958e8a 0x6c618581b08037 0x8ca0f1c01103c5 0x4ec24546978a72) (w 0x1abe26184788917 0x8ba35cc85f0551 0x18a2367c13b115e 0x4e4368c217042a)))) (q (q (q (w 0x1b3a369c2370462 0x1f0a367c8bf105a 0x204c00780150032 0x30c05c82b48dc7) (w 0x30c05c87c28dcb 0x1226244822e8dd7 0x1bcc37685e90d3a 0x1bd609d84c50b32)) (q (w 0x5c437bc55d0929 0x13a40e685b08e0b 0xecc19685490e1b 0x102c3a1c849075a) (w 0x7860f082108e97 0x84604d80ab0c35 0x18e610184c50c71 0xef41c682e30bb1))) (q (q (w 0x52c11f474d8772 0x1c3638685ac8e9f 0x21743a8c3930569 0x2e430d47598766) (w 0x194c233475b8186 0x1bd411785310c4a 0xec23b5c4c50276 0x14d43b54781857a)) (q (w 0xcc11d46f58dea 0x40a0d5c1ab043e 0x24323b5c2431392 0xbfa3c2c389070e) (w 0x183c0c5479786d6 0x90c09984688f5b 0xe8c1ce808d0a6e 0x1ece0e584e88f5f))))) (q (q (q (q (w 0x1ebe43d882d0f5d 0x22fc43d88e50461 0x178e4b685e28f6f 0x18a60b081630c51) (w 0x6ae10f81ab0479 0xc123ddc41f11b9 0xaa21b1c36306d2 0x12dc28a436983fe)) (q (w 0xfa418247bd896a 0x184c35984d68f7f 0x1f1e2e986dc89af 0x19e41fd456b8ad6) (w 0xdc16c48138baa 0x217e20a885c907f 0x2082323c64705fd 0x118c28c482188ae))) (q (q (w 0x130c28948af8316 0x1f14262846491bb 0x1f1615682b30f6a 0x12d425d85991029) (w 0x24362bf868e91cb 0xb624b6c08d0759 0x40c1d8832f0062 0x160c2cd49898166)) (q (w 0x9042a889889397 0x24fa4e4c1031392 0x75c2de493f906a 0x1ab426a41d583aa) (w 0x6e44e6c4b50baa 0x21a614c8868939f 0x1a6a4e8c4b908cd 0x269a4e9c4cf0592)))) (q (q (q (w 0x1b724eac1d703a6 0x159c23389d78ca6 0x115c23249d988ae 0xc7c191846a93b7) (w 0x12ec25b85ba93bb 0xa4c2c385be93bf 0x278e29c846493c3 0x16ea4f2c4c30b59)) (q (w 0x279e2128443067a 0x1b324e8c4b513a1 0x166222fc59308be 0xdc15a49e992de) (w 0x6400a865493d7 0x15ac0c449ed801e 0x15a43e3818a8ad7 0x27be1af84428f8f))) (q (q (w 0x27aa4f8c0b30761 0x9c445d49eb8256 0xc6418e869a93e7 0x1ade35b82cc8d37) (w 0x27d625a84b908c9 0x25a24fbc5870b79 0x1acc269496989de 0x1af416649f98c26)) (q (w 0x7d40fc861693f7 0x140c0ba849093fb 0x3c00a867493ff 0xbfa3f1c7e30032) (w 0x22a2344c4430d12 0xe1c1ce4a0193c2 0x2816089873e9407 0x6aa503c4ef0b75))))))) (q (q (q (q (q (q (w 0xcac16c41ab84ce 0x284504c3ad075e 0x13442cf4a0b8016 0x6222cfc13704fa) (w 0x15fc4a2415f82be 0x283e00782d8941b 0x2846212841f12e1 0x1eaa509c34b0701)) (q (w 0x9c42f04a1587e2 0x5432d47af8f5e 0x165a50bc80f0032 0x7ac0bd4a198b02) (w 0xeba50dc495091e 0x60428a4a1d8142 0x269e3628467134e 0x1e250fc0650205))) (q (q (w 0x23b203cc20900de 0x25cc11e48ed8532 0xd3c2844a218166 0x17961f885e49447) (w 0x28963b9824b0f3d 0x289e16084cf08c9 0xbe2514c32d05b1 0x23441ce421b8436)) (q (w 0xce42404a2b8d42 0x5a41244a2d867a 0x1b6629986d8945f 0xada518c27b0b31) (w 0x10241fe8083001e 0x28ce02483ab075e 0x15da135c26b0981 0x8f251ac557079e)))) (q (q (q (w 0x15fc11c4a37814a 0x17142bb423989e2 0x28ee1eb85591473 0x16b251ec40b0765) (w 0x1b1428b4a3f89b2 0xdbc32386389483 0x267e170899e8c8f 0x242a521c02b0c35)) (q (w 0x20bc1dc490b85c2 0x291e2208685148b 0x247e2bf891f0df1 0x12c0f5848d02f9) (w 0x229e1b588a6891b 0x1d6a524c05b01d5 0x1a2c2224a4b80b6 0xf9c5234a4d8a2e))) (q (q (w 0xdc237815a949f 0x10e02180ea94a3 0x1682529c98308ed 0x26140ad4837906e) (w 0xec252bc23f14ab 0x1c7c40d4a598722 0x155425085748e3f 0x19a6161866894b7)) (q (w 0xb6247802d0921 0x297640d886312a1 0x15d252fc45b08e9 0x116c2394a61894e) (w 0x15644de4a63893a 0x170c53049bd843a 0x5f6023817c94c3 0xb2435c86b0881))))) (q (q (q (q (w 0x29962aa849d08b6 0x299e2aa849d0ae9 0xb741a1c3430691 0xd26427882f09ee) (w 0x2982534c8750901 0x144a42cc4d910b2 0xb0c4644a6b913a 0xf1c4464a6d88ae)) (q (w 0x20bc3518524878f 0x29be42983a08a4b 0x119a499c9330741 0x216c2de4a7188ae) (w 0xf7c1cf485b8afe 0x22441ce43df87b6 0x29ce22d85529123 0xeb237ac27b0de9))) (q (q (w 0xe7253ac3ab006a 0x17447d4a7790f6 0x8f411089ea91f7 0x113253cc3b10486) (w 0xf4c42e4a7b823e 0x158c4eb846494fb 0x113a4ebc2b3055a 0x90a1bfc5c706fe)) (q (w 0x1ca53fc257029a 0x13417d4a818412 0x2a162bf86cc9507 0xec2480c9010c85) (w 0x18dc1544a8788e2 0x23a62e288e89513 0x8f2545c10b0205 0x15542b94a8d84b6)))) (q (q (q (w 0x2a461e886da951f 0x2a4e1d6832b075d 0x2a562aa84a10ae5 0xeca54bc49d151d) (w 0x1241e24a998812 0x2a7602384949537 0x24b454fc2d708ed 0x139e2738158925b)) (q (w 0x28f42a1846d0ae5 0xabc47f4aa19092 0x29c45c42b18562 0x2a961c783cb1547) (w 0xeb2553c11f08a5 0x73c2754aa98726 0x2ab622d84769557 0xeac557c5490b59))) (q (q (w 0x112a558c3250652 0x46421a4ab3823e 0x252613e8948956b 0x2ade101836f0a2d) (w 0x2a6a55cc1cd09d5 0x12942bc4a9b872a 0x2af60ff85169577 0x15e255fc27b045d)) (q (w 0x155c25283cf04ba 0x2b0e14588a49583 0x14a2562c4150755 0xf2c44645058a0a) (w 0x9542bc488d815a 0x2b2605383ae958f 0x1cae3ca80bf0e55 0x15da565c5c71149)))))) (q (q (q (q (q (w 0xf9c4f24acd87aa 0x8ac29e4acf88ca 0x2b4e2e1857495a3 0x8fa56ac40b0755) (w 0x9541114ad7815a 0x12845694ad98ab2 0x53404c823e95b7 0x2b7e05f884095bb)) (q (w 0x562570c5ff0249 0x92c11e4ae38392 0x92c0a6892695cb 0x3c00c865695cf) (w 0x195a3e9c7d3002a 0x8ea574c0970146 0x14a211dc14d043e 0x16d44978503040e))) (q (q (w 0x5b4103819a8a53 0x2bb62ae824895d7 0x26dc170818305f5 0xc8c1ed830495df) (w 0x2bce1e8857295e3 0x20ee1f8857f1075 0x71c57ac03702b1 0x2be623a8af788e6)) (q (w 0x136445285ad0a8e 0x116c3824afb8b86 0x2bfe086870295fb 0x2c0604780910bb9) (w 0x285a2f0c3f10bc1 0x8c2407c80f001e 0x127c57e46d18da2 0x6a40d6828e942f)))) (q (q (q (w 0x1c8405f8746851f 0xf0e1c283c28e43 0x244a3a3c3d50cd9 0xf9c45d4afd8846) (w 0x8f413883b11607 0x24ac1d84b05815a 0x1e0e0ba87829257 0x2232583c88b0771)) (q (w 0x154411f4b098816 0x2c360a9898a9617 0x28d2587c10b0889 0xcb416b4b1184b6) (w 0x2c5621185ba9627 0x134c2cc4b178afe 0x212e1f8884a9633 0x265a58dc36d0889))) (q (q (w 0x88a58ec49106a6 0x15ea58fc5550942 0x94c2bc4b2187ae 0x9c446c4b238ab2) (w 0xccc0e784e891b3 0x2c9e211843e964b 0x28ea137c55904dd 0x10542d84a3b84aa)) (q (w 0x15241d84b2984e2 0x7a604681e89657 0x14aa563c559158d 0xd34229452b840a) (w 0xce429988fe869b 0x15743c14b2d93ce 0xc8c18d85188f07 0x2cc61ae8442965f))))) (q (q (q (q (w 0x2cce262827b11e1 0x105c59ac03705ad 0x151c2da847508e6 0x13042a94b37926a) (w 0x2260f3808901e2 0x4a20f3c2b305d1 0xacc30e41298566 0xba61998aaa8567)) (q (w 0xb2199c24f1379 0x1574476402d8aaa 0xc9e1938ab08c3b 0x2baa42cc5c310b1) (w 0x12d457848ed8946 0x2aae12b8adc937b 0x274a0d8c4030361 0xc3c0f1440387ea))) (q (q (w 0x1d66056875883c7 0xd2226bc4b509ad 0x128c29443498852 0x124c2a084968a53) (w 0x125e1108aaa8927 0x1a6a4e9c3931415 0x129c57d469b8636 0xd261b083489417)) (q (w 0x1e1458087bf0739 0xbec1b2835f009e 0x1e16390809105f2 0x1efe1f483ef0609) (w 0x2b0a555c4571261 0x15245434ab18822 0x10542d885b512f2 0x28a2543c0b30516)))) (q (q (q (w 0x16d42a483b1006e 0x2cc14588b112f2 0x2b441d048b1882a 0x16d4592810292f3) (w 0x1926324839c9587 0x2b762ac82530ae9 0x2b4a462c8c5046d 0x136459b4aeb895a)) (q (w 0x198c4db4af18b86 0x2bee57784688cc7 0x199c35189870ca6 0x115c1c289510cc2) (w 0x22ae12788aa964b 0x2cd623a832b1669 0x216626c885908e6 0x25441d08b010f7d))) (q (q (w 0x12b456e4b378e42 0xdc23782d89673 0x1206170848088df 0xe0c3c04b3b88ae) (w 0x1b5441783b705f2 0x27b259ec6df0c96 0xf40b247fd8ffa 0x27b612b8a3682cb)) (q (w 0x5be02c816f0331 0x119259fc2e10775 0x131e29b82c1098e 0x21ec1fa89610739) (w 0x17bc0494b41906a 0x48a5a1c7210ba2 0x2a452441b7836e 0x2b452a8ad69493))))))))) (q (q (q (q (q (q (q (q (w 0x3c00c801a94ab 0x113200dc719002a 0x76c28b434d869a 0x6e426b471983a6) (w 0x2b925a2c5130a2e 0x17345664ae5843a 0x161421385ba968f 0x109c21488a89693)) (q (w 0x260436f4b4b8e42 0x18dc15049818aca 0xc6c2204b4d8de6 0x1c844cc4b4f8886) (w 0x12f639084bc9333 0x18a2369c7210da5 0x1c842e846298e42 0x1e39080068ba3))) (q (q (w 0x17622eec7210bb9 0x1c841ad45d98e42 0x185e390861686b7 0x185230cc7210c31) (w 0x1c8427f46158e42 0x69e39081a689ff 0x28023a6c7210e99 0x1c844544a018e42)) (q (w 0x27f639089fc9153 0x2c02368c7210da1 0x9ec47747218e42 0xf541e587e69603) (w 0x13dc27d88068fcf 0x2d4e1ea87d496a3 0x185a5aac5c31671 0x1c841824b5786b6)))) (q (q (q (w 0x2d6e1b585c096b3 0x1a4a5aec36b0a2d 0x1fc400c800f002a 0x2d7e2ee83048fe3) (w 0x2d861af82dd05f1 0x40608081050205 0x65a082c4cf1151 0x40a5b1c19b0052)) (q (w 0x259a0e7c1cf039a 0x19e41fb4967825a 0xcec2894b658baa 0x1b5442784f70b76) (w 0xeda5b3c6dd0d8a 0x25c25b4c42905ba 0xb325b5c421083a 0x9344ce4b6d83ae))) (q (q (w 0xca4225499d8152 0xafc5af4b6f8662 0x179609d85e496e3 0x209248bc9170315) (w 0x158436a884f0846 0x2dd604180ea96e7 0x23ba5bbc57f1079 0x13344544b7987ce)) (q (w 0x5f60be824896f7 0xbe25bec0ab01d5 0xb6c1de4b7f85c2 0x2e0e2ae84991703) (w 0x2bd623a8af508e5 0x265a5c2c0c3132d 0x93411f4b878092 0x93452a4b89843a))))) (q (q (q (q (w 0xb842924b8b843a 0x1cec3d24b8d89e2 0x6ec0df84668e77 0x1e9613886c68377) (w 0x20bc427882b1035 0x220e44182a0971f 0x2e4610a82170c51 0xef25c9c27d1151)) (q (w 0xb8438f4b9585c2 0x28de1388a368e3f 0x1b545cbc82f167d 0x16e44894b998ad2) (w 0x20bc351871e9737 0x2c061f88b008e3f 0x12f24cac87b1329 0x4cc11b4b9d87d6))) (q (q (w 0x108c1b58936973f 0x29c40c08482926f 0x269a0c0c82d0d4e 0x1bb437786a30d3a) (w 0x27024d3c4570dce 0xb844104ba184e2 0x206c29b84809747 0x2c5c37d89050d4e)) (q (w 0xdac5934ba58846 0x145414e883c964f 0x20d435f86fd0d1e 0x131435286a30d52) (w 0x120241ec57f09e2 0x25f417c489f913e 0x254c4a8497d88ca 0x14ba5d3c59712a7)))) (q (q (q (w 0x1a9c2404907920e 0x241c37d85370d4f 0x2ea617084f10a5e 0xa825d5c13b045d) (w 0xe8244acb77112a 0x8541174bad8586 0x109427d85ba975f 0x280e1f68a029763)) (q (w 0x109c1db4bb38586 0x1ab25dac2e10716 0x18a42424bb789fe 0x4f41658468890b) (w 0x2ee614989f68c53 0x2eee19d84f70a2d 0x14624a6c1ff1299 0x9dc2cc4bbd83fe))) (q (q (w 0x15fc2974bbf8b06 0x184433d83f89783 0x17f25e1c4290c23 0xc6c2894bc5834e) (w 0x1b5c41a84cb0b2e 0x185a5e3c6dd0d8a 0x2d025e4c2950526 0xac0754b41870a)) (q (w 0x62c09a8bc89797 0x2f360fe80530542 0x21da4d2c0b11349 0x22ea43bc9510586) (w 0xd6c5e44bcf87e2 0x171c208897a97a3 0x2f4e1a0888492f7 0xfe25eac429076e)))))) (q (q (q (q (q (w 0xcfc5e94bd78606 0x2f661c28bac97a7 0x2f242148b6d13ed 0xc125edc61513ef) (w 0x16625eec5dd1766 0xb8c5ee4bdf89a2 0x2f8e164839c97c3 0x492131c263024d)) (q (w 0x2f960c3818b03a6 0xfe2020c041030d 0x6840934be78cf2 0x160c58c4be98246) (w 0x175445486ad1633 0x160c2cc4beb87da 0x2fbe1708be497db 0x48c0c4819f0249))) (q (q (w 0x2f9a091cbe5036e 0x2c620cfc5d517d6 0x11fc2de41b784ea 0x28c223fc1870b0e) (w 0x49a58cc4b50976 0x2d041824be786b6 0x2fae21384290afe 0x8da5f8c84f13bd)) (q (w 0x2f7a5f9c279027e 0x9344664bdf84fa 0x9d40cf4bf5814a 0x69a0cfc3ed1152) (w 0x2f942fe864f036e 0x7e40ff819f05ca 0x9c0c5818703a6 0x2d7a0c3c31f0042)))) (q (q (q (w 0x1ef20cfc2c505ba 0x58445441b783fe 0x2b8430a41d385ca 0x2b860bc84948c9f) (w 0x2fde00f80230315 0x12ee25d84b90d99 0x2fe608c81210e05 0x144e19c83410a25)) (q (w 0x2fee09a8279046d 0x62a5fec5850609 0x6fc26a4bff8372 0x300609d848b046e) (w 0xaca5f7c2f317dd 0x16fa159c5dd17ba 0x79a5eec58704c2 0x300e16e82e10c26))) (q (q (w 0x30161fa83ed12e1 0x2f5a5d7c277175d 0x180c0924bd78602 0x301e16e82e1060a) (w 0x2b0c2038417101d 0x9c45cf89c2880f 0x136456585c7082f 0x136420b88a49387)) (q (w 0x2b2e20887ee882f 0x67e15f82e3033d 0x1acc210865117ad 0x2fec4ee84d5139a) (w 0xe141cf848b07be 0xfc02044d58276 0x270c40a403f8776 0x18443f787fb101a))))) (q (q (q (q (w 0xe841f382bd063e 0x2f341b94041873e 0x13c01f82fd045a 0x176c390865d033e) (w 0x23c1c283050c26 0xa8c0fe810e8cbb 0x4d41168bc90542 0x1e8c05f87389387)) (q (w 0x197615f865c973f 0x162400d4bcd8e56 0x113c38a8375147e 0x26442e38bf906fe) (w 0x1b7c32589150836 0x1b5c43d839d07ce 0x1cca5fcc3850ace 0x302e3ce8c09817e))) (q (q (w 0x184418b831b17f2 0x183c5cf8bcd073a 0x1b7c32586d5105e 0x108c21384290082) (w 0x17a436b887b122a 0x1cac2b386e10c6e 0x2fc39e4b9f870a 0x2e7c5fcc7a7179b)) (q (w 0x197640a865c973f 0x6140fa81f917b5 0x126c24a89c302ba 0x17d435e845b0aba) (w 0x17742ec835b1016 0x13c16d82e10ba2 0x108c39582ff05f2 0x184418d8819102a)))) (q (q (q (w 0x200c3d5865d073a 0x2440478b9f102a 0x18dc39583850082 0x21ec37085e90c1e) (w 0x1b54427882f0dae 0x108c2b386df0c96 0x10648a8429084e 0x177418289dd17c5)) (q (w 0x274401f8091011e 0x10a4020813b09aa 0x24543958385084e 0x21ec37085e90c1e) (w 0x1b5441786d7105a 0x10e430840418ace 0x2fec18f84d70a32 0x6dc1cf83a107be))) (q (q (w 0x146226ac1ff1776 0x2cbc30845f58642 0x2b8e0178ae28cbb 0x19765dd83db0cb9) (w 0x17d61b185f50609 0x10f428c832109ad 0xfc09a822d0d72 0x20bc30785f50e42)) (q (w 0x7fc5dd81b70daa 0x21ec36e86c509aa 0x159c37085e90dae 0xfa21ec41d070a) (w 0x10ec39086b9045a 0x183c21e839d0f7e 0x2eec0db86d5105e 0x1b7436284d503fe))))))) (q (q (q (q (q (q (w 0x1b842f486d710f6 0xa8221ec3850ace 0xc8426b85f584f2 0x2eec55e85190b72) (w 0x270c01f4b2f83fe 0xc1430985f70e42 0xe742138b2f0632 0x2eec26a843d0cba)) (q (w 0x1cac1c281ff036e 0x17a43078637122a 0x20bc36b887b0dc2 0x159c36e86c50daa) (w 0x13c17e40418082 0x26f410b85dc887b 0xe8424582330596 0xeea26ac13b073e))) (q (q (w 0xe1426a89c3867e 0x2dac1fc44d58e56 0xb0c1ce89dd07b6 0x23c39085d90cfe) (w 0x274401f84d50122 0x1cac1c280410276 0x1b842f4860f122a 0x20bc36b882d10f6)) (q (w 0x134a020c5670daa 0x7d435683051776 0x2fec36985d10bba 0x8c410b82370272) (w 0x13c4fe815e87f3 0xfe44e186131152 0x239429a82150b32 0x164413d8bfb0462)))) (q (q (q (w 0x1cac1cf83df07ea 0x20d437085e90c1e 0x1b7436286d5105e 0xe142b386d710f6) (w 0x17f45f783ba82bf 0xe14115803f000e 0xfe6395808f0122 0xfc2ec89c31809)) (q (w 0x1cac0478091070a 0xfe41ce88e5165f 0x1b84307822b0452 0x164436a882f106a) (w 0xe142b386d710f6 0x1c845f543f982be 0xfe425d86d70e56 0x57c1c285670daa))) (q (q (w 0xfc11688ba973f 0x2e7c370860f105e 0xe142b386d50736 0x2e7e48a804102be) (w 0xe1439089c30609 0x13c17d4bdb8e56 0xb9c3404be385c6 0x166409484d302c6)) (q (w 0x184c359857f0d9a 0x1b5c41a872b180a 0x159c36a84bb0d46 0x10a41fa83db070a) (w 0x2cbc09a822d17b6 0x2e7c1ce83db07ea 0x24540af83f90976 0x1b5441786e10c1e))))) (q (q (q (q (w 0x159c36b887b0082 0x2cbc4a84129870a 0x4ec4e8803f09aa 0x183c48a83850252) (w 0x20b443d86e10bd2 0x159c36a882f0dae 0xbcc09140418082 0x2f92091c3bb167e)) (q (w 0x1cac309860108fe 0x98c427882f0776 0xc0138021024e 0x184c2fc86010246) (w 0x1b84307882f0e56 0xe7c1d0831f07be 0xe142b386d710f6 0xe1c2882f1386))) (q (q (w 0x10f2013c5f917d1 0x9c309833f0676 0xc0028001007e 0xe7c1d083df063e) (w 0x1b7c307887b0c96 0xe142b386e10dae 0x2452001c82f0e56 0xc48a40278846)) (q (w 0x2fd43d140038082 0x49e020878d102a 0xe09380031359 0x49e3c385c70f1d) (w 0x1b5425d872b1785 0xc7c48a83df0006 0x1b5c43d839f0742 0xeea001c3850ace)))) (q (q (q (w 0x108c001412985c6 0x18040914003922a 0xafc09486130bf2 0x57e3958385004a) (w 0xd74116c9910e11 0xe741f3844f06fe 0xe143c7812702be 0x1c9c08c878d0836)) (q (w 0x19741ce41278f0e 0x49c0afc1ff02be 0x183c39583850f1a 0x20bc36b887b0dc2) (w 0x1b1436f864b0daa 0x10a421385670dba 0x249c099803e824f 0x12ec126808117ce))) (q (q (w 0x20bc046872b034a 0x98e2a38472834b 0xb9e3ce85c70f4d 0x1e7c3ce8ab10f4d) (w 0x2fd417342f397ea 0x57a093c12705e6 0x1cac1c28127036e 0x1b5c43d86e10c1e)) (q (w 0x1b7436286d5105e 0x49e21484270ace 0x49c0afc9930f55 0x108c0018041122a) (w 0x126c2394003922a 0x1cec0d9412788b6 0xbce39d892e8367 0x244219fc73b12e5)))))) (q (q (q (q (q (w 0x1cec00743df8e76 0x5639d8014801f 0x283a00cc73b0031 0x1cec51043f98e76) (w 0x11fe39d8a32887b 0x259a26ac73b0a51 0xc6c17c45298e76 0x1a062c880028bf3)) (q (w 0x6963c681a50f45 0x6942f789c30ba9 0x1cac00280010126 0x300c542473b905e) (w 0x1cac5a183bb0102 0x270c2ed4911905e 0x7c0118be50bfa 0x1cec417872b1222))) (q (q (w 0x1cee05b86588bb7 0x176a493c3f111b5 0x183c2bf8b41172e 0x10421386d50dc2) (w 0x159c36b8915070a 0x216c14e8bf68bb7 0x176c25b81a511ca 0x1b543408041070a)) (q (w 0x1b5c41a86e10c1e 0x61c1dd41a58ace 0xe840948927106a 0x1b5c43d81a5073e) (w 0x1b8430786d5105e 0x61e1c2872b0ace 0x48a2edc053021d 0x61c5f585fb0c06)))) (q (q (q (w 0x183c39580410252 0xe8436a882f0dc2 0x21ec1c281a5122a 0x28da091c5670dae) (w 0x1e8c4728213049a 0xe14091878d0976 0x20d436a86810082 0xe00185670dae)) (q (w 0x48e0e989d50309 0x158436b887b12a1 0x216a0c3c003070a 0x6140d2c1db03b2) (w 0x2f920e9c57f03aa 0x7c011862908ae 0x185a000c0930002 0x134436682190246))) (q (q (w 0x115c35184670b26 0xe141f889508047 0x159c00186d710f6 0x8c22f84648247) (w 0x764603402388ae 0x210cc1850542 0xa000c5f10bfe 0x27dc10c45f18586)) (q (w 0x134426285951696 0x184c35d846b03a6 0x225a0e9c3db0852 0x27f40ed81890bb6) (w 0x27a42de82751152 0x74c09b845f1792 0xe8404083bb0046 0x18dc1c280050be2))))) (q (q (q (q (w 0x20b443d86e10c1e 0x1b54427882f106a 0x10a4309857f0246 0x61c1ed80030806) (w 0x24543958beb0bee 0x163a002c5670dae 0x118c29e859904ea 0xb2c2ec803f08c2)) (q (w 0x25c400280010742 0x61c1ed84290afe 0x1cac0208915070a 0x20b443d86e10c1e) (w 0xc36b8403106a 0x62b386d5105e 0x239412681330f49 0x43c687a313a2))) (q (q (w 0x159c36b882d106a 0x62c880030082 0x22d2002c2c313e9 0x6433e402397ea) (w 0x140c4344123801e 0x1e720e9c1750412 0x40af41db97ea 0x2e244bd87a68433)) (q (w 0x4cc1d08bbd011a 0x2774164869b0646 0x76c416887b0c22 0x4001872b070a) (w 0x159c36e86c50dae 0x10a40c383db004e 0x8b20edc219122a 0xc8c5de878f06fe)))) (q (q (q (w 0xf9c30882c90d36 0x1e1c39381190f0e 0xf6c214821903b6 0x106c3958041030e) (w 0x1b5c0008003122a 0x1b7436286df0c96 0x1a0a000c0270ace 0x9e0078019002a)) (q (w 0x159c36b882d0009 0xeea000c0030002 0x218c59f400385b6 0x5342548a528083) (w 0x52426e8474830f 0x4ac11f41db8952 0x1b1428a412f825e 0x8b603080388433))) (q (q (w 0x8ba164c27b0b41 0x127c55642cb8a6a 0x9cc13c861686ff 0xb2e165859a88bf) (w 0x11863ff828b14fd 0x13a2231c45708d1 0x40c2d9806300ca 0x5c006867c89d3)) (q (w 0x6cc034867c8b1f 0x40c07e80ef01da 0x47438140698b1e 0x1314235458f8222) (w 0xdfe0a6837e8b2b 0x41c179820500e5 0x168603080fb0206 0x176e103820b0365)))))))) (q (q (q (q (q (q (q (w 0x1a63a482f300d1 0x3f403180ef0365 0x1972077c2f30206 0xa5c0d945f18406) (w 0x53427442978532 0xa2c11e82430a96 0x1d9c5fa87648533 0x1e9c0c3895e8c07)) (q (w 0x127c23b4617857a 0x1a064a887348c53 0xb844c186291015 0x18a615e89c5029a) (w 0x1a6e13c813f045d 0x226a091c0150245 0xa640a3806b0a96 0x208c1218103047a))) (q (q (w 0x11d4138891c8533 0x1e361458ae48d77 0x1e9605f80b90e59 0x218e39280bf0ecd) (w 0xb145b848978002 0x1d3e10e874e9137 0x32606480cf0d25 0x104414c85c711cd)) (q (w 0x233440142998516 0x90c4c186ba916b 0x233627c85bc8d77 0x11742cc88ed1285) (w 0x208c4888271067e 0x2dc33e801d00ba 0x1d2439487a1017a 0x1d3c341482384ae)))) (q (q (q (w 0x9244b484988e9f 0x11543a7855d02e2 0x87403f80810a7a 0x24c00e87a480ff) (w 0xb8c41180c300fe 0x20d41dd82db167e 0x15fc12b884f105e 0x225c36a8385084e)) (q (w 0x2fac2f9857f1682 0x1fe2b086d70e56 0x2b9c22ac0bf0e69 0x53424f86ba8be7) (w 0x2cfc2f9895f0f42 0xe8412b83850586 0x21ec1c2857f00fe 0x1b5441786d7106a))) (q (q (w 0x264a03fc8970ac2 0xa643d545f397ea 0x13407583d90be6 0xe141da839905fe) (w 0x192c36b887b0abe 0xc6c12b85610dbe 0xa6639588d50c22 0x4a636a882f0251)) (q (w 0x109c211839b0531 0xa6603f88970852 0x118430b81871169 0x18a417885b7168a) (w 0x24c04083bb0d9a 0x175459f81e70bde 0x20bc15f82c30c26 0x109c36e86c50daa))))) (q (q (q (q (w 0x1cac44b82570852 0xe7401282bd00fe 0x158436b887b0532 0x1e344e24093870a) (w 0x2cfc3d0418795ce 0x5344c18477093e 0x95c1c2818712be 0x1fc04983a1057a)) (q (w 0x20bc36b887b070a 0x29444b85610daa 0x2fc3bf407f922a 0x1fe03f80938e4e) (w 0x128c0f9865d0e79 0x27740998199032a 0x1cdc0b88a170e6a 0xbfc16d804d017e))) (q (q (w 0x2fac18d83bb167e 0x1b141d0872117b6 0x21ec416882f0c96 0x1b5436f86dd0252) (w 0x1fc1c285610dae 0x1cac12884270846 0x5b40b98068830f 0x135428e849282e7)) (q (w 0xb9c3d3844f0946 0x5cc2f8879d0e92 0x17b416d87a100aa 0xeec59f87ab05fe) (w 0x2441fa831b000e 0xe845ed808d011e 0x21ec417864b0d8a 0x1b5436f86dd0252)))) (q (q (q (w 0x41c285610dae 0xf9c213841b00fe 0x108c3ce81190e56 0xe1444881870e52) (w 0x16f428782a0800f 0x9ec2cc894b1792 0x2db415040558afe 0x2fc39241298b7a)) (q (w 0x40038862830f 0x16640de8142800f 0x17a441a827b046e 0x15fc2b086e10dae) (w 0xb141cd807f0002 0x17ec21186110586 0x10a4213831f060a 0xa820a1c007055a))) (q (q (w 0x67c1dd419583aa 0x1c1568427070a 0x158436a882f011e 0x1e0a188db00fe) (w 0x2d5a03fc4f90a29 0x24520a1c08f0122 0x1d841db4007800e 0x136413141e785c2)) (q (w 0x8da131ca3f0952 0xb0c2324299853e 0x12044028a170ff6 0x1ddc25c84b7096a) (w 0x20b40018001000e 0xe1436b87a3105e 0x158400386d50d46 0x1d14487875e8003)))))) (q (q (q (q (q (w 0xa5c51740038256 0x156411e8985067e 0x21d44db4007843a 0x2c7424a42e7967e) (w 0x1242230c4a507b3 0x1a2c28b44d5897e 0x16de05f87268a3b 0x1cb22f6c0011375)) (q (w 0x1c0a580b90186 0x17b40528003121e 0x169c24340038002 0x16da003c4f116ee) (w 0x171448c40038006 0x169e252894e890f 0x1e422dbc1491315 0x400182530496))) (q (q (w 0x92e42b868e8007 0x2c6a2f6c5030921 0x1044a845f1821a 0x43d44041870a) (w 0xa2c36345f38006 0x185e2e38a3e8bf7 0x18a626c84a908e9 0x6ca272c4e50365)) (q (w 0xa2c11d895d1316 0x8ee0cc819d03be 0x197605e80b70cf9 0x1972345c9530b35) (w 0xf5c08c86bb91f6 0x8fc02189c68d8f 0xf5c05286c7023e 0xb0c323865a8d8f)))) (q (q (q (w 0x1964189801b095a 0x17c186830904ca 0x10c2a28221009a 0x23ec097823f01d6) (w 0x4be1eb811f014a 0x12b4366c5c90af5 0xf0c4e088068e4b 0xf0c405474f8aaa)) (q (w 0x155444c82710e9e 0x29407581930af2 0x4cc1eb8725023e 0x412097c5f3025e) (w 0x7442c0858309a2 0x9c419f868b0622 0x3ca082c0a50486 0x11743d3894312de))) (q (q (w 0x1344211899881e7 0x11a4235853108ae 0x1d243ca81050266 0x1ebc3228b610df2) (w 0x234437880f30a16 0xe144a886670ca6 0x257c3ce800307e2 0x4bc22e80030f56)) (q (w 0x17402c865881e7 0x4be4178826820b 0xcfc0d9821f13d9 0xaf426182ee8d17) (w 0x1e7423b847507e2 0x29fc363898304e2 0xed43cf84ab029a 0x1cd2177c0a5070a))))) (q (q (q (q (w 0x1cd2363c655016e 0xc177474f817a 0x11d2177c0f30be6 0x2f436347619626) (w 0xcfc121478d8e6a 0x6640ef87af814a 0x53424b8105033a 0xbbc3b188030956)) (q (w 0x28e2079c5f301e6 0x2ad4224410587ae 0xc1c185832908a6 0x66a0efc70d0b5a) (w 0x124423081e500b2 0x1a2c4f6816d0a9e 0x2f439b42ef8516 0x215446388e68d17))) (q (q (w 0x88434586828ec7 0xf0c0a5828b13da 0x11a2345c13301e6 0x1a2c2fd48239456) (w 0x4ac177468b81e6 0x2542177c4a5028e 0x21f4593485590fa 0x1a2a43ec95110eb)) (q (w 0x3cc2fd83b505de 0xa2c44c42ef8be6 0x29407982ef0d17 0x8843a7865485df) (w 0x1d3e0a5828b13da 0x1d3a345c0a50d15 0xbbe07985fb05de 0x8ee0a688d70475)))) (q (q (q (w 0x17402c82bb1259 0x12ac0a684970476 0x3cc2f9839905de 0x8ee0ae819881e7) (w 0x2cec17c84ef0a4d 0x75403f42ef85c2 0x149e1458762892f 0x23822f9c5551575)) (q (w 0x1d3e04688e90516 0x11dc23a80351625 0x22462658b7a8ec7 0x3cc001c0030efd) (w 0xb9c099823a81e7 0x6211dc3850786 0xe72173c401081e 0x14c416a440190a6))) (q (q (w 0x13141ce840111a2 0xd243218b6085ab 0x298c27788dc881f 0x2b3c1ce485394ca) (w 0x40bf886e912f 0xb5c1ef40f381e6 0x22d615f861090df 0x15643f983d70aed)) (q (w 0xf5c39248c79672 0xbbc26184008e4b 0x198435182c308ae 0xe144a88667130e) (w 0x1006052852685df 0x200c4e28a830475 0x2cfc339898705c2 0x14a42f6423b870a))))))) (q (q (q (q (q (q (w 0x21ec4bc45278366 0xe1459f83c30cde 0x11a2401c4570586 0x20b429e83a10456) (w 0x200c079422b90f6 0x1cfc05f87a88a7b 0x65246dc00111af 0x23c1594195852a)) (q (w 0xe84232851305c6 0x221c34e86c50776 0x1b9c37686ef105e 0x19c434788030282) (w 0x131418883f50586 0x144c5f042b3870a 0x20bc46886c10776 0x24434c86a1105a))) (q (q (w 0x14c45378465011e 0xb0c18883f50566 0x196a159c4c5070a 0xc461eb8043016e) (w 0xc4404b80bd0cb5 0x10dc39e88d511f6 0xacc079409787ae 0xace079827b0e56)) (q (w 0x25a03fc1f700fd 0x9742e480978566 0x1d0405e873a8567 0xc461eb811f11f6) (w 0xc42289c4ef0925 0x236c12e88db0566 0x47c47d878c8567 0xacc12e831187ae)))) (q (q (q (w 0x5c423042b391b6 0x19c62ac845b08c3 0x1a3e25583d71645 0x45446083d70d75) (w 0x1a3e000868f0e52 0xaca353c6a70df5 0x1962159c8db0d1e 0xf5c05e80b711f6)) (q (w 0x1a3e3a0811504ba 0x1aee4778939104d 0xed439983f112ae 0xfc421186ba8e77) (w 0x1e363ce86bb84f6 0x3cc13d873b017e 0x97411d42b38566 0x1cee02482b68477))) (q (q (w 0x264a460c38514b9 0xace15987ab0566 0x2dac5b08831104d 0x24439085d90f7e) (w 0x206a418c3ef011e 0x23761c282c310da 0x2fc06186710e6d 0xaf453b86f891c3)) (q (w 0x23a627b88a891cf 0x23b61fa83ed1151 0x134a16ac2c305a9 0x14c45344911976e) (w 0x24665d482e11036 0x114a48ec4f10846 0x1564230492786f6 0x1c9612e872488c3))))) (q (q (q (q (w 0x12ac56e492d91b6 0x94c04b8310925f 0xacc46d892f125a 0x12ac04b879e8623) (w 0xacc12e83d70af6 0x1a3c496831111b6 0x3c407d409791b6 0x1a3e12985a68623)) (q (w 0x15fc35d853d0fd9 0x236c159868f01e6 0x14f435d87ea8a7b 0xacc46d892f01e6) (w 0x1aee41e8ba28a7b 0x3ca29ec0970a79 0x14f629e80970f1a 0x247440c84ad0475))) (q (q (w 0x24bc04b87f7070a 0xacc46d868f1016 0x25e29e87ab0a7a 0x8ee25684a5100d) (w 0xe7a159c2db0a25 0x173a289c3a1116a 0x2a24365453d8a16 0x236c2e28c088f1b)) (q (w 0x236c2e2879d012e 0x24b621188b5812e 0x16821b8c10d06e1 0x24e632e8b2707ce) (w 0x25c46d85c317f1 0x25dc171883092a7 0xe14340836b0586 0x238439a468188ba)))) (q (q (q (w 0x2fc340891d1063 0x3cc3958385076a 0x19cc4c3866f10f6 0x22d4496882712a6) (w 0x17c49c468191b6 0x1d24394870b0222 0xdc404680970d02 0x209c4a9882f0d0a)) (q (w 0xbe2340c8b5125a 0xb0c41848e185c6 0x2fc1c283b5123a 0x197405185a09063) (w 0x1e822d0c05f0e92 0x257c48e836b10a6 0x22d446d89531062 0xe8415e86730d8a))) (q (q (w 0x24b4413866f10f6 0x1e9a340c681070a 0x231a418c79d0e4a 0x20c6340883104a6) (w 0x1fb2429c8db0846 0x184245ac7a11476 0x190c17c839d06ce 0xf5c22846118cc2)) (q (w 0xafc5a2835d1816 0x1afc3548ba30c22 0xe1459f85250ce6 0x10a420d872b0b22) (w 0x214c27888d5084e 0x9742d388b505c2 0x25c46d84230d02 0x1846101899e88a3)))))) (q (q (q (q (q (w 0x2462418c83111b5 0x169c45a485389e2 0x25c1c2885304ba 0x20c4228868111b6) (w 0x8ec56e87a0918f 0x1a4295870a8477 0x1341f3835d06da 0xb840f3839d05f2)) (q (w 0x19cc4c3866f10f6 0x257a034c3851036 0x2f403482bd10fe 0x2bac39485410222) (w 0x9745fc84ad16aa 0x236c12e85a70476 0x11440468681012e 0x238459b4069918e))) (q (q (w 0x19bc339887b130e 0x103c41382c3070a 0x24bc3fc88278586 0x1144079872b0f42) (w 0x236c340825d0b4e 0x1146463891d06d6 0x1ffa034c38500d2 0x8ea43fcb55125e)) (q (w 0x1a3e347887f11ba 0x188c3cf83e7147d 0x8ec29f82e111ba 0x12b421185a70aea) (w 0x1a04347825d0f4e 0x108c04b88db00d2 0x1a61c284511062 0x15f443d882d112d)))) (q (q (q (w 0xe1459f88030cde 0x225a04bc4570586 0x21ec416822b0afa 0x1d72115c4570586) (w 0x263211dc12b0c52 0xb0c44444518266 0x299c3f546298276 0x18240c546818fda)) (q (w 0x16d426189408c13 0x10fa347c3e70736 0x14c4b2480390aa 0xe1443a839e9063) (w 0x128425387f890ab 0x1e7c25387a690eb 0x21f61c2887c90ff 0x20b44c386a915f5))) (q (q (w 0x23fc22b866f0ce6 0x1d943c3878912b6 0x3002444c2e1070a 0x232244bc8bf105a) (w 0x4ec16186290a72 0xab6156889a8c53 0x122e11b88d90915 0x29ba463c3e710f9)) (q (w 0x135424a48c98586 0x140418a81b291b3 0x16242c5802d0a06 0x237626f84e10a8e) (w 0x1fb2470c4e10365 0x2cd45314487890e 0x24d248cc4a708b6 0x136429f854115f2))))) (q (q (q (q (w 0x11d2496c4a70b86 0x19820e0caf50382 0x121243cc4ef10f2 0x121629c8217042a) (w 0x16fc2dd82930979 0x161c25e8480925f 0x1bfc5fd892f0a62 0xfbc1f485e90d52)) (q (w 0x188c33b86731276 0x1ed443a82e11036 0x120621183850c52 0x1cda2c3c13b0cd1) (w 0x8ac22a4669817e 0xe14334881b0cde 0x170c13784230942 0x8ac444878a8457))) (q (q (w 0x10dc2e1826f0942 0x237447185868457 0x2cda334c5c30986 0x23445b08be30f46) (w 0x11ac36786a10c8a 0x1e541c2813b0586 0x208c29c822e90eb 0x177433587bf0bd2)) (q (w 0x19145b08be3166e 0xb0c43a86cf096a 0x2443ca83850276 0x21e401645dd811e) (w 0xf9c2a3857d12a2 0x170c33485b50b5e 0x206c5b089988b5f 0x213c25d864b0afa)))) (q (q (q (w 0x1a6435085b1105e 0xe142c3846b07ce 0x12ee161813b0846 0xf9c2c3c8c10f41) (w 0x12ee25d84c30b6a 0x177411482790b5e 0x170c28583850c52 0x12ea2d7c79f0846)) (q (w 0x108c2ee822904f2 0x16bc250848110fe 0x18a2114c5c30a16 0x9c43cf83850bba) (w 0x8a6115877f0452 0x22d2115c5c304dd 0x170c11584a1012e 0x8ac51d87ea8457))) (q (q (w 0x14c18d83728457 0x2c9417d82f917ae 0xf9c177431b85c2 0x15cc29f85b1090e) (w 0x1e742e183d7151e 0x16d42918aa685df 0x1e7417783d70822 0x1e82177c22b0b86)) (q (w 0xdce1eb8a8f012e 0xdcc250831b0f41 0x1c8432f867f0f3a 0x9c4367864517c6) (w 0xe1431482c305de 0x1e542e1850b0b22 0x8ac3cf82290456 0x28ec3c3422b8452)))))))))) (q (q (q (w 0x8a6114822b0efe 0x2a02115c4a715e1 0xbcc07b870b00de 0x22043948749021a) (w 0x3a407387a105c2 0x15cc1f3838504de 0x8ac2e184a70aea 0x129c13740e98732)) (q (w 0xf5c3ce422b8b86 0x2464074822b05df 0x129c2b984d91416 0x8a41cc85c3125a) (w 0x128404b877481d3 0x1d943b385c304de 0x298407185728453 0x8a43b984a7125a))) (q (w 0x2cda074c5c301d2 0x192c4688b6117c6 0x1eda114c2c3070a 0x261c337887b0f0a) (w 0x22b8ce6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,810740847498403892),(2,195720251220053),(3,4612194981814827728934),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155816976),(17,16980025505),(19,1035947774888738918),(22,9187550532977523703905),(31,103374078441400680801665031),(32,463926293131092053),(33,972878685320413319),(42,1000371018179327175831755505717),(52,92915846799445),(60,72845455265533977341075596),(63,202317723697199),(68,623996137076612135549507199131),(73,1474612),(75,77380586971763857009844277),(100,1008906932516323424),(109,1153058409375260853),(116,76473745654640480174661717),(119,626464157218677832465725423761),(121,761166616981053492),(124,779213455983067284),(128,8228238752157246062732),(130,1139547611433017528),(132,12950091770787864870978),(145,119860593524918),(146,1324114368627269638),(147,1085497268072390852),(148,7748786737422262079492633850789948),(151,227055460081749),(161,2150145887743171664255145149112326),(162,1121499673590669445),(168,1044961022799618212),(172,810742502202318980),(173,1026915284316102788),(175,2064508),(178,1324083581899038729),(179,11953940565911115702276),(183,8560118013149324804231),(185,5132021624519657917793249841635476),(189,819750800968704134),(190,609136019573626447386241253544),(192,8539926918379562255679575762018345),(195,12282298408),(199,114358941237381),(202,1720550987703746607),(207,262470492369558261266127536146),(210,68727597293607),(211,1769972931565568044),(213,9261292448533922095272),(215,8117553784115428581524),(216,9445872508950864920789),(217,102266259734690),(219,202317723689001),(221,1603336999258267693),(224,71335183677961894102442152),(226,623994324093810174514053849224),(231,1067474069577007252),(233,8892371075658985758865),(234,210014908588079),(237,1085493419445690537),(239,5192923331761425220963724154306774),(240,1080968925809049744),(241,68009752131199995640766599),(243,3800452665383399751688),(244,990910679572062229),(264,959359089606967336),(268,1914091971422289968),(269,812187196989031197201966596102),(273,1121531562716471480),(274,1135011022027194523),(276,8701416193783851117971236985413673),(277,56992800494882315005696701700457799721),(278,7231862348606625349765),(284,4612194984565821653040),(285,9335083949867857633392),(291,1441184868859117585),(293,13614260143428863828028),(305,77380587593330983257538729),(306,1121531562716496053),(308,14228578388),(309,138555311210687),(310,118211795779765),(327,138551150149807),(331,860288145685758111),(332,11363478105321082462228),(333,12819210398),(341,80273342496835),(342,32039855016569794759639046),(344,188022998622275),(345,1044962118283944007),(346,887298196832829572),(347,896305396087570564),(348,950348591616016516),(349,124804368744580),(356,1711436585126035509),(357,114859316620739711664037924),(358,13503521126143398363182),(362,4612194980716792684626),(363,116561924366468),(364,125358017388676),(371,123709890871443),(372,138554573168781),(375,136903761772640),(377,139100905914530),(386,15053020595190753755202),(388,923326993851793540),(390,932334193106534532),(392,8117553768722198593676),(393,986377388634980484),(394,119860593524899),(403,9445872495206566863053),(409,1121500773102297223),(415,103915996954786),(417,8377581055865370199753447348756550),(419,1153060609606778941),(420,227056735150159),(422,9445746396616225054880),(424,1121531562716471465),(429,1823994134176776196),(433,123314603042287727034376258),(436,1441214007192395808),(440,1585329197751713809),(447,1040457421158785193),(459,981902380739747986),(480,1153058410315186389),(481,463926292795531300),(483,1013430876867567764),(492,74357498236005668575559814),(495,76171182117838041390874820),(508,1026940575633998021),(512,633901771461422352232362950724),(513,1878069770868924493),(515,5192923328738667850969845393948784),(519,508960090045931588),(523,6247616059698279057990599152410644),(524,1736788),(536,77380144799408473029337248),(542,7859141737249454276770),(552,841869352861222881433045213204),(554,15302320228),(556,508966136084504593),(559,1819512527668027438),(560,75264155684703895750516870),(561,1603338098971279396),(567,128106796458149),(575,557138307531939158265110757538),(578,59485103001829779119350833546369769476),(580,107605761626495690752827428),(581,59156893428488453847937601113900220436),(582,131404995559591),(585,1071984270166769830),(587,14094969864054763257903),(606,33551491928950896100589612),(607,131957435981998),(608,138555311210682),(611,1603343596529541197),(617,13429734148748914294828),(618,609139043437913678974176051366),(619,307042076661112988414421516332),(626,9335119980315284979874),(627,71637304344289428509073540),(628,5132068672287477190466749028532369),(629,1135039063399170220),(630,37783433282889047305846804),(639,1751958533056086060),(642,77380144848956864486310063),(644,131957436039342),(646,1612349146651058246),(649,56494705102122083274512523221138948116),(654,1589832798251384880),(658,1860047126156468294),(659,4990069519723467428909853051265186),(660,1040433780048076967),(661,62870599741582824055120008),(663,1720442135448969310),(670,141303889002609),(693,544961945942671368),(707,69519949697599253408047189),(711,1318928),(714,13134644792563807584292),(718,1711436585126035516),(719,37783433323425291303231529),(720,76472675477765779155574929),(721,3137893),(722,4612194985664729186352),(723,1153058409308160169),(731,9335097462319832473769),(736,4169459608299785142320),(744,1751936540138848260),(745,3481897),(746,14352044320389790793794),(747,9445854497301537136824),(748,1787965337157812228),(749,1085469776657326242),(751,141303351320673),(752,15385147560759206117436),(753,4612100396326377136148),(754,37783101282034714451288105),(755,11400650838089163833364),(756,3547445),(757,563003285574426694),(758,74357830281905344559308966),(760,193520556802065),(761,1121523315305283753),(762,1441185969176182829),(763,3350817),(764,1477231810236170308),(765,139100570427556),(767,3252519),(769,139099495628840),(772,1589797059492610056),(773,1121523316177813670),(774,2695465),(775,3547433),(776,508963388580306952),(777,14942340130748496445506),(778,1783483730447679532),(779,9335178533710396661980),(780,1842030525603495980),(781,756685010740740136),(782,8523224525002509770911),(784,126045754128802428943106068),(785,3579082729299831734292),(788,3726625153941189763092),(789,80273342496875),(792,3088705),(794,1445708812874547232),(795,3547457),(796,1657393389933207569),(798,3252549),(799,3318085),(800,3252551),(803,4612194980715181514760),(804,3394583760616229994504),(805,3514697),(807,32040297616812779986280454),(808,3318109),(809,3481957),(810,1026900988382969956),(811,954843394345042004),(812,1134987379439861884),(813,1080944183911415920),(814,12215115908),(817,1535784104560877606),(818,1607853794636169276),(822,972894631594852533),(824,75264155698214694632628358),(826,963850593599782998),(830,100065357119620),(832,77380439942792452984569952),(833,1035908187637710950),(836,3579091732649654616072),(837,139104798310581),(838,3514721),(839,59155838735741774290433435736448770069),(841,1008886589873487968),(842,810728206269186100),(843,1387163114612752404),(845,1387164214124494893),(846,3449189),(847,1121523316177961144),(849,3383655),(851,1724939137335443543),(852,3481959),(855,1031448572636463213),(856,3285357),(858,13540387581146570522690),(859,14610325770565971460142),(860,66524480405536),(861,563012082741321815),(866,3481969),(867,125353319235684),(870,9187564043776003080376),(871,15385039458423552778281),(872,51177427936563469212387987540404125700),(873,51177427936563469212387987541813526534),(876,563016480049487932),(877,9335065929974743187604),(881,1117012568181407864),(882,108314177585284),(884,8117414164280978440340),(885,136351723847800),(890,563012082606710825),(891,8560329705973257527462),(898,8560329705973257527465),(902,77380587633869427754893516),(908,1657386790648406055),(911,1860043277261791270),(912,15089819494550180372486),(914,136905372737705),(917,67),(918,86871217586308),(925,109412279795844),(929,633901773527669423100053332116),(931,1121513419298078901),(933,633901773527669425848832401556),(934,14648255077280830210052),(935,9335174021311656009749),(936,7859263343234412232836),(940,66498890031610684440100996),(941,100616589312040),(944,70126147164364328347664516),(945,8560320698774942154901),(949,564567155771016743521914978452),(960,990909030103941189),(961,8781695141208258961583),(966,202863922249760),(969,1855545176266244144),(971,1477242806694608904),(978,12282019972),(982,1950085029682249736),(983,828761848916770978),(985,1080994217999302821),(989,210013231210558),(990,202317723689008),(991,123314344747336099095494722),(993,1116972980930379896),(994,1603420021110743107),(995,544961945942654984),(1001,981901280825409620),(1004,7969822201691711471749),(1009,981902380337037398),(1011,119311306784854),(1016,1008926177124515936),(1022,1026940575633997924),(1025,30528956037008634526974032),(1031,1080983771162443888),(1033,307041169708493863709275947074),(1037,1540287703718486098),(1038,1139548160517644476),(1039,1139548160517644349),(1040,1612350795918647366),(1042,210015110283326),(1043,18777495625973131636983429181796270133),(1044,114860497212369227316109380),(1045,210013029818430),(1046,3416421),(1047,3383639),(1048,1477242804748230673),(1049,463922444504694792),(1050,3416445),(1051,37782916796576829731733536),(1052,37783433354953239219011661),(1053,4612172460519766794272),(1054,1616860993286889573),(1055,125358017388709),(1056,66498963579883553704525964),(1057,188022797295667),(1058,1657386792527913008),(1059,1130524467246309524),(1060,77380587570808037050065044),(1061,12544348973408069525524),(1062,309521885785527021148983107625),(1063,3383679),(1064,3137917),(1065,508963389050642514),(1066,4169401060405587648532),(1067,3121521),(1068,626472924403049034315885871288),(1069,68727597809726),(1070,990910679573217461),(1071,1139529467276443829),(1072,2891897),(1073,1376296),(1074,4612235516959112167456),(1075,9445746394413442785361),(1076,71937838568131166416920721),(1077,4501442454832206561312),(1078,1544781406935744532),(1079,623994323909329235074583462020),(1080,176479804309566),(1081,37783433282875301464260644),(1083,13135613059886018633764),(1085,3416405),(1086,4169419077553211760725),(1087,1121524412534620260),(1089,169878707732528),(1090,210015110414430),(1091,3449173),(1093,210014103650387),(1094,120960709206197),(1095,188574432346206),(1096,2535581007852476998544656895000622),(1097,210015110414398),(1098,4612194981814290841648),(1099,8458666062552179257257493067538452),(1100,1112492474403037332),(1101,262470492295739758674184388614),(1102,3137905),(1103,1661888742552256599),(1104,100065558036532),(1105,1116974629257904180),(1106,9445872508951536042172),(1107,544997683829129248),(1108,262470492037476332793191841836),(1109,1153058408301519029),(1110,103366442524819),(1111,7464659628802952667877398832029704),(1112,1153060608130326709),(1113,11275608104),(1114,1139547610358268000),(1115,9999908916),(1116,1139529467276443796),(1117,68727597662268),(1118,12415565864),(1119,3416373),(1121,1153060609002676412),(1122,1535760461839237140),(1123,8153969842869362155605),(1124,3984951637365402255380),(1125,8781695141206178586793),(1126,1720442135448633391),(1127,34155880916661280966967316),(1128,3514709),(1129,9445854497302006636713),(1130,1319008),(1131,2031736),(1132,74357793388417197140197542),(1133,16643711061),(1135,210013029646387),(1136,9335137999111840972962),(1138,208924121587772),(1139,1724986965352947794),(1140,2292187139941215088357867306467372),(1141,1761412),(1142,2535563671855448907461402672087084),(1143,208915598639164),(1144,208915598770236),(1145,4612235516961863745596),(1146,16711622708),(1147,136903426252884),(1148,66526762426450),(1149,972878685924491397),(1150,9076816018191838306482),(1151,1540284404713799750),(1152,1481737609557983302),(1153,2271904730338006202848682145497134),(1154,3449175),(1155,36876406926329292692013126),(1156,3449161),(1157,31133418946813199999303688),(1158,1711436585461653564),(1159,1121496924677243028),(1160,277331515939669825596911108140),(1161,66527366463575),(1162,66526762426453),(1163,1661854653530537992),(1165,68727597678654),(1166,508963389251969106),(1167,210564866080828),(1168,1589839396126556220),(1169,37783433305410893599178784),(1170,1603349094557589540),(1171,77380144799410672119685280),(1172,563000536660877332),(1173,881479806750528373025441333284),(1175,945823066051981443245023969324),(1176,13134536697924198768681),(1177,107606942218116409841975316),(1179,1932106369059225687),(1181,3514711),(1182,10920927384338698674214),(1183,229256563884124),(1184,13134568224770857803817),(1185,1080989267109322861),(1186,37783433305411993916112928),(1187,1080981565830127687),(1188,1711436586065731629),(1189,14020088513050473570349),(1190,1657386792527863849),(1191,1153058409375654072),(1192,1531279404817883218),(1194,1711436586065559605),(1195,117658348167263),(1196,37783433377477284535599152),(1199,125356540076101),(1200,14020088513049064480837),(1201,846777897297813668),(1205,1477242806694625288),(1206,990910679573217301),(1208,14610298737421724516418),(1210,34156139337732942207516704),(1214,3984951637365066612804),(1215,10920981453922841731110),(1216,66525822763076),(1217,1022418282630906004),(1218,828761849185280148),(1219,3481929),(1220,68916889244808477129744544),(1223,77379997225458082443272352),(1224,1477224662806372369),(1226,1032513327947685111154065711186),(1227,117661570228358),(1228,945823066384076886365602168876),(1229,8560320698775009263749),(1230,1031424932129947781),(1232,7674638263316085088398),(1233,1711436584052031539),(1234,1031445275444158597),(1235,115154353777909426801123369),(1236,7674566190327676371077),(1237,72543814246061062355009672),(1238,3375225),(1239,117659959279749),(1240,9076816013242291151026),(1241,77681785940487371027021960),(1242,8117414159882596286597),(1243,1612345298226176038),(1244,1139540462862303355),(1245,16644497528),(1246,15053034108739421585474),(1247,7969952822021810364549),(1248,4612194980716322717732),(1252,564567156693371961605902041236),(1253,1711436584052031547),(1254,307042983687519092713074475052),(1255,307042983687519092713074475057),(1256,195720251220004),(1257,1026939476591943827),(1259,66527702065219),(1260,544994935452770340),(1261,1603340847884836932),(1262,1603336998922854436),(1263,25636462686),(1264,25636356155),(1265,1603340847750348851),(1266,1153060609606778989),(1267,14094897806459651350560),(1269,108312969494662),(1271,1585320401457242144),(1272,990909030104334517),(1273,103912238424156),(1276,2271899778577775274351287710793772),(1277,15053047628335000698926),(1278,1819512527466668073),(1279,74357830281905344559374511),(1280,7748142940296344128765738736795692),(1281,1531292598890307652),(1282,136350247559288),(1283,210022760923230),(1284,8412688192243149996164),(1286,4612122919274463854624),(1288,14610298741271156064322),(1289,1080987069898653895),(1290,1135007168165814357),(1291,1040457421293019305),(1292,1711436585126035547),(1293,609136625549358428175966994566),(1294,7969952822025031950483),(1295,8117490733720645304465),(1297,131957436063918),(1298,1026922432013565992),(1299,1603350193599430733),(1300,130307430326404),(1302,1612345298024800335),(1304,1711436586065690677),(1306,140754200223928),(1308,9335174032859279851704),(1309,139104932864183),(1310,9335065929974743072916),(1311,9445872513900143747292),(1312,1914091971422060592),(1313,7268773850052505419816),(1314,227055460081746),(1315,3579091739247999860768),(1316,7969822201690503389317),(1317,824251100517441576),(1318,34156213124709237045723168),(1319,8153897781426362400800),(1320,1049447026616762533),(1322,68916630859771112412479620),(1323,68915560935102388437680260),(1324,990912328840544404),(1325,1153058409979633848),(1327,1062977070912282788),(1328,9335174032860353700024),(1329,1121526065091354820),(1330,1121527164602982497),(1331,1153058409308528824),(1333,1724940787072729168),(1334,3800484189481279455252),(1336,1603340847884836900),(1337,9224480049372071608498),(1338,990910679573217413),(1340,544758000333941088814342766726),(1341,1153045214564942040),(1342,1013430876733325493),(1347,1153060608197435573),(1349,990895282047778849),(1350,1121499673456427156),(1352,9335174021313602404500),(1353,972894631594926228),(1354,1153058409979633880),(1355,1153058409308528856),(1356,8302007727800557535380),(1357,9076798003793396162695),(1358,9076843046387410583687),(1359,70126147164364328817426564),(1360,42540427931310390674857142852433633428),(1361,139102718173394),(1362,16980304085),(1363,1153045214430691536),(1364,990910679572709523),(1365,13134545706772720951337),(1367,1153060608667254995),(1369,1013431976714764496),(1371,202317723713553),(1372,1135039063399170237),(1374,1657386792661942313),(1375,1387177408264028196),(1376,136904701567145),(1377,633901773527669423098173849748),(1378,1139529467276443844),(1379,136904768684215),(1380,118761551708356),(1381,139103052849248),(1382,1153058410315030712),(1384,126035018141776923609833493),(1385,9335174032860353724600),(1386,9335065929974743187652),(1387,959367887847833764),(1388,136904768659639),(1389,9335174032860353716408),(1390,1153058409375260841),(1391,66498963683467444645675148),(1392,74357498236005667501957255),(1393,98967322140813),(1396,116558232862804),(1398,8523251547150365376678),(1399,886464203846024866999950450725),(1401,9445854497302006997205),(1402,71335183677961894102401192),(1403,584377824689863841435209760933),(1406,66527366488151),(1407,86871083065377),(1408,1711436584387780661),(1409,121504424468540),(1410,527425932573054203882028114041),(1411,1720563081526624343),(1412,1139534415213011125),(1413,950360688592978068),(1414,9335097462319832539309),(1415,1585355586030764112),(1416,140754200223925),(1418,1720442135247593559),(1419,1720443784515035223),(1420,208915598762037),(1423,1121528813870293176),(1424,1153058409375604920),(1425,1121523865061089449),(1427,1585329197751697495),(1428,1153060609606721597),(1429,1130524467044843668),(1430,945892588104166460805685567520),(1432,1585381974309847072),(1433,1711436585461653557),(1437,1612349146651205719),(1438,933473288400235091706553958470),(1439,188023401275474),(1443,76171514222287810125799608),(1444,210014103625815),(1445,262472003526792244406432153644),(1446,209461126332464),(1447,1585320401457225760),(1448,131956831281231),(1449,1121528263174127700),(1450,1139547611097129129),(1452,2150158272886700134584118252052486),(1453,4169459609949992108080),(1454,1657386792662081584),(1455,262470492037476332790507159556),(1456,1477234009930588228),(1457,8560118009301034123397),(1458,262472305979671137239970709570),(1459,1697924137312157775),(1460,188022327492687),(1461,119687567288493311217205314),(1463,8744770122914773704864),(1465,563016480385065022),(1466,972878685320405128),(1467,1720443784716410942),(1468,208922041360444),(1470,7969952807728964501637),(1471,1477237308465479748),(1472,188029843783767),(1473,846822926480880854652949348439),(1474,117661570228407),(1475,14362984647),(1477,8412674664949647474820),(1478,227056735281239),(1479,1860043277261791294),(1480,2150190453584401461496005454520324),(1481,2535563670948496279326199804018734),(1482,188023401332823),(1484,66527366406226),(1485,544996584720097343),(1486,2535576054278599099717986134999084),(1488,6973432271944817483812),(1489,1612350795918647383),(1490,563010433473847383),(1491,37783433354955438108090450),(1492,549501283859152983),(1493,11363649245956354228265),(1494,1531279404348096532),(1495,1387177408666705956),(1496,1720442134777831503),(1497,1531292599561445461),(1498,188023401308247),(1500,25636487227),(1501,1657386791655301168),(1502,1657386792527724585),(1503,1711436585125765173),(1504,1720443784716410974),(1506,1328620168083259436),(1507,13909408048608216727629),(1508,222108462866476),(1509,7969880750134926672005),(1510,16107626608),(1511,563016480385048636),(1512,32038969473756369778688004),(1513,210015110160455),(1514,14094852772111974023247),(1516,1531279404482338836),(1518,210013029638203),(1519,1711436586065633325),(1521,1477228511097069575),(1526,1711436585125773371),(1528,27716837470),(1529,1387164214124453908),(1530,16980041909),(1531,1333091880732368901),(1532,1966192),(1533,1387137825308483604),(1534,15053097165180512075842),(1535,10920963408737201324040),(1538,119688268305299409180672066),(1539,2150158273491089234897139394732038),(1540,15033884768),(1541,1835104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695792,get4 s2695792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fec1f783e91401 0x235a137c4230c46 0x14d45d840e981d2 0x297a137c26f0462) (w 0x9542bb431b8936 0x20bc01f43738ab2 0x1c32240c7210c1e 0x2742243c5ad131e)) (q (w 0x19ca25dc9df0b46 0xd8c1dc84f71482 0x1cac1c287210f7e 0xfa1b1c3e90846) (w 0xfa291c6070cde 0x1c0437d860f120a 0x16ec27c88e88ae7 0x9e413985310ae6))) (q (q (w 0x148c41686cf08d2 0xe6c1f783e906c6 0x4ec25d81ff070a 0x13921b1c72b0846) (w 0x151c57a44bb8b16 0x13c410c44e58b5a 0x15ce14a86d28433 0x2af428a831d09ad)) (q (w 0x168e194870c8aeb 0x104408f8a97090d 0xf5c553448787ae 0x16c425d85b48b5f) (w 0xb1424244bb85e6 0x12162d185ac858b 0x168e39a80bf0f3d 0x253a2eec3850c52)))) (q (q (q (w 0x197e54b849d01c6 0x214c3ff46698bba 0x15f41a3467f8ff2 0x2fec0e8892f04de) (w 0xfa42f486ff0976 0x19dc49d83e707de 0x201c170881b0c46 0x108c1c2875d101a)) (q (w 0xd245fd88a884df 0x2fc3d043478bd2 0x2474369c7370c47 0x108c33f872b04de) (w 0x9be33483850c52 0x11f454b80e30d01 0x2fec2ba46698fd6 0x19ac33385e90d8a))) (q (q (w 0x10a4213851303fe 0x15d63f684f110a6 0x1fcc3d887ef0cd2 0xe14314859104de) (w 0x28ec54b879e84df 0x9bc1c2862907ae 0x1ef444f88048cd3 0x22d233fc4b70972)) (q (w 0x113420d87a710a6 0x10441eb8a3b023e 0x19a4340c437070a 0xcdc203426f84de) (w 0x8bc34d82711332 0x1a8423485390a62 0xb0c11486ff0c4e 0x1cf43ff81110276))))) (q (q (q (q (w 0x20343f984230cbe 0x8a623e872b011a 0x1a1219bc36310f9 0xd8e2118b27025e) (w 0x1c84171890117c5 0xfbc1f4840f060a 0xcdc3fd83630736 0x1982203c72b070a)) (q (w 0x9c4347412f825e 0x302a334c82d0d9e 0x9bc32f8229080e 0xb8c11588fe8453) (w 0x184c0e8872108be 0xfa425d840f060a 0x1d5c1f3839b07de 0xe14203891d06c6))) (q (q (w 0x302c0ff867f0e56 0x8a6137822917f2 0xbd430087190249 0x25fc0c583b706b6) (w 0x181c33786c10a46 0xe1409789510cd2 0x7fc395808f0122 0x2642097c2c30276)) (q (w 0xdf4367871b0c8a 0x2b0c1ae880f04e2 0x47c16185af069a 0x121c3ff85890822) (w 0x8ae1eb8a97011a 0x113420d812f0f3d 0x2a5c1158411023e 0x9bc23e83d71476)))) (q (q (q (w 0x4be11486810452 0x8a61b58423104d 0x1dc4114865f0ee5 0x8a63bc87690eee) (w 0x8a4115ca3b0ecd 0x8ac3b84229825e 0xe141148775123a 0x2d62097c12f0ef2)) (q (w 0xfbc1f48be316c2 0x13c4b542298736 0x108420e889b033e 0x1a34114839d087e) (w 0x1b0c364887b1212 0x23c1b583850d82 0xa4c14a8346833f 0x2d742e086cb0d7e))) (q (q (w 0x8ae1b5842303fe 0x2d741158bf10d7d 0x1772115c42303fe 0xfa411584ef14ca) (w 0x1b4c395885507de 0x144a115c385123a 0x21ec42783491692 0x9be1c286c10d7e)) (q (w 0xe8402687ad0cd5 0x18c15e813300fa 0x11d457a81c1023a 0xd74261871314c6) (w 0x9bc55e8515156e 0x1ec40ff8591070a 0x1fac22d849d0fde 0x18e1c286290456)))))) (q (q (q (q (q (w 0x183c43d84510309 0x5741dd86770cde 0x13bc247849105b6 0x155424e845b00c6) (w 0x171411587eb03fe 0x1fbc2ba83850c52 0xe14314822b0f62 0x1202031c5c50b22)) (q (w 0xc143268643026a 0xfa411484f709ae 0xd8c55e851907de 0x7fc2c88385033e) (w 0x1f619b836b0e56 0x1f44ef889d0f79 0x302c03ec1ff0846 0xd2427b8792833f))) (q (q (w 0x67c031422986c2 0x218c09785c517f2 0x2fdc306879680c7 0x18c049401f803e) (w 0x4d4117406381d2 0x67e4418236825f 0x22e04583e5072d 0x18c3d480631375)) (q (w 0x22fc46f82308457 0xa84316862f109e 0xcde0538ae884df 0x19721a3c21d1339) (w 0x9440b74363817e 0x8ee098823a82df 0x22421f2c55d13fd 0x129c42c43e9896a)))) (q (q (q (w 0x101e1718c0687df 0x16820b9c17102e5 0x277c4cc440f8226 0x29e40048a288823) (w 0x16cc2a883b108e2 0x90c20a823d0a96 0xb62228c28b0166 0xcb42bd846d14ea)) (q (w 0x16b41e885430756 0x17142eb853f0816 0x120654388b088db 0x103a157c2af080d) (w 0x155456d4407817e 0x29842a083ee881f 0xe143318bac87df 0x144e0ae871e890f))) (q (q (w 0xe145368183090d 0x257c3d0842303ce 0x103c5fa879d0f3e 0x60e1c2839907de) (w 0x79e3cf88c70ed5 0x17ec0f381570cb9 0x1e741458023014a 0x2fd40f3c7290f4e)) (q (w 0x60e11388f50306 0x60c082c68b0209 0x2d7a0c1c22711ea 0x180a207c36700a2) (w 0x60e0318183044e 0x16c42da858b11c1 0x1e8c03442f385e6 0x15060618670890f))))) (q (q (q (q (w 0x1fbc2a0891d1009 0x2d5451d87fb101a 0x12d425c87a31192 0x60c1c283b500d2) (w 0x150612e8b208307 0x152e2c483ff03bd 0x2e1a0c1c18311b5 0x103c17d457586a6)) (q (w 0x1884302440f85f2 0x18a2d0c13b0c0e 0x257c20045af97ea 0x170c1f783850f3e) (w 0x79a1f7c25b0732 0x18c2d783ef04b6 0x3a403e881683cf 0x1f63bd81830f22))) (q (q (w 0x1f4074cbf50f51 0x113a03ec1e70fea 0x96c08241e786ee 0x8ac074806300fa) (w 0x1f62e18a9480c7 0x2012082cadd090d 0x12ac03485a3012e 0x18c12e85a7020a)) (q (w 0xdac53589de812f 0x12dc3f7880d0846 0x18c115c069096a 0x18c00180970b86) (w 0x1a456581de8007 0x150451c84ab0a7e 0x10dc2e2872507ae 0x18c12e83b50006)))) (q (q (q (w 0x4142e1822a8007 0xb0c4be409780c6 0x20143fd836b05c2 0x12d425c87ef101a) (w 0x129425584ad00d2 0x60a04bc063012e 0x25c00182590e9e 0xe00088db00c6)) (q (w 0x18e22d8af70635 0xbca04bc4231489 0x122a082c41503a6 0x60e09d88bf105a) (w 0x2fcc11b81410da1 0x168445f82988283 0x2bca115c18b0c0e 0x233422f42598b8a))) (q (q (w 0xf4092429986b6 0x69e0d385fd024b 0x168427c864f12fd 0x9cc13c829f16b6) (w 0x13245e243ef83fe 0x1b144bf8bbd024a 0x189414982950ba6 0x13c1f78237033e)) (q (w 0x8ac1b581ff0276 0x67e0ff813b0846 0x9cc13c81d9034d 0x69e0ff88cf054e) (w 0x22e20ecc51d0885 0xeca115c09f0726 0x60c40042738066 0x1006596844287df))))))) (q (q (q (q (q (q (w 0x113e03080b10205 0x7c222fc1750975 0x12438241f182ea 0xeda230c4a508c2) (w 0x108c4534487911e 0x13bc5c084928917 0x108c04b85330b76 0x1c1204bc84f105e)) (q (w 0x25c228ec2bb056e 0xee43a6838b098e 0x150619282d8898f 0xa7c29a82170531) (w 0x8c2119c2370466 0x153c5764299842a 0xb6c27782910932 0xee41de8b071056))) (q (q (w 0xa7e2ae882f109e 0x176226ac4d50c15 0x141c24c45a180a2 0x16be20a87428b4f) (w 0x151c2be8a071705 0x12222e0c82f109e 0x6415a44898276 0xb4c1678315002a)) (q (w 0x6415c83b08bbb 0xc5400a800f07f2 0x17f60ba82f287f3 0x17f2301c171012d) (w 0x128c30145fd825a 0x183616c8b2a8c0b 0x2c1c3a683410d6d 0x18ec0b34621877a)))) (q (q (q (w 0xee40ee882a8c53 0x1d2a31dc621160e 0x19362e283d1152e 0x18ee417884f0c75) (w 0x19361e8807d0c99 0x113c27480650c19 0x123a227c4150206 0xec20c8c4990322)) (q (w 0x13a61928329155e 0x109c306c38b0771 0x1cac213863a8cbb 0x17442f780948cbf) (w 0xe341dc45d18e56 0x19a608980ee8cc7 0x1742335c2e30779 0x9400f46638cc6))) (q (q (w 0x20bc3358662803f 0x7e0ff801f0846 0x9be5fd857304dd 0x15ce06180bf0e59) (w 0x47c2b9803115bd 0xecc1d683930722 0x1c1a338c40b07a6 0x3022101c1ff0406)) (q (w 0x782338c0a70ce2 0x64412f41e18536 0xac00780eb069e 0xb6c22583250cfa) (w 0x20bc1dc83bb0836 0x15943d441918daa 0xed406981190322 0xe0c2a18a3d0816))))) (q (q (q (q (w 0x1b6c1c883930a9a 0x52069c3d3014e 0x2aca0c8c325069e 0x1b5441783b90836) (w 0x12640c8873f0aca 0x34c05e8049008e 0x150c1c1854d0722 0x19c405386db147a)) (q (w 0xec2023c3d30816 0x11c3ce40d38726 0xad456a40478ce2 0x3c00c83150572) (w 0xd340d8837b002a 0x171c1e9840b08a6 0x122214dc11f0323 0x28fc2d687eb0986))) (q (q (w 0x1b3c0468780864b 0xfc5af434f8306 0x94160865f16d2 0x1b3c11b853b042e) (w 0x1b5c395813b1756 0x20bc37085e90c1e 0x8da01fc5650daa 0x27ea0f4c6cf03d2)) (q (w 0xb6456a44998c32 0x77c19385490cbf 0x2ac072849d08a6 0x11b412c840b0b8a) (w 0xf5403e85550c9a 0x17ce12e85f281cb 0xed402380e51815 0x1e640018269008f)))) (q (q (q (w 0x2b0a326c003008e 0x117a338c0a7082a 0x10542d885c1025a 0x94414f445f8846) (w 0xa140c386818a52 0x151c2d34187851a 0x121450989ab0a7e 0x14ac102806f09d2)) (q (w 0x1d24294805f0cd2 0x61c3b387290e16 0x10543388285051a 0x10dc2e78371014e) (w 0x159436a86df0d1a 0x1a043d345298846 0x1b543388285051a 0x108c29487790aca))) (q (q (w 0x117a142c4370b9e 0x61e36a8423030e 0xe0450985070925 0x17c334852b09d2) (w 0x1c2c3a4849f02e6 0x10540c387670e52 0x1a3421b8371014e 0x5ce21185650dbe)) (q (w 0x1de424f86030f4d 0x10dc2e7828502e6 0x18a0b9c5650daa 0x61e26c80638936) (w 0xa162a185510491 0xee4118838312d9 0xdb438b43819086 0xe0c29b892a88bf)))))) (q (q (q (q (q (w 0x29d451483aa8927 0x14ec47f44e98b5a 0x150c2b684e88a53 0x16242ee44e98a7e) (w 0xc92131ca3f04c6 0x1b842f4834f0a92 0x2502192c6d7105a 0x152426183b1057a)) (q (w 0xc9413885b10b6a 0x1b5c4168183011a 0xec40468416864b 0x28f401b8ad6882f) (w 0xf4c10e824d1716 0xb1c234452b815a 0x14140d9413d827a 0x151c2c585b70bb6))) (q (q (w 0xfe2282c4a909b2 0x6c60d8884909be 0xfe62058a750cbd 0xdca131c50504c5) (w 0x15241fc44df87aa 0xc9e2058485064e 0xf442058aa11521 0xc5618a82b8890b)) (q (w 0x276416081bb1399 0x115c09d8aab1756 0x2cec29d838b09f6 0x2da420845059036) (w 0x29c2d884930afa 0xfc1388279082a 0x277c36b882d0a16 0x20bc09d884f0846)))) (q (q (q (w 0x2bf443185650daa 0x1dc420a8324807f 0xfe2d18565007e 0xa9a192c4810f0d) (w 0x206c20841f583ea 0x24a29fc38b0b0a 0xfe01f85478902 0x60c2d6808d1655)) (q (w 0x15b65fb86628307 0x14b20fac29503e9 0x110c35c835d03e6 0x169e1b187028b0b) (w 0x8242d345ad86f2 0x1d2405f87228b4f 0x14b42d384bb0b63 0x13bc2c2810d0b5a))) (q (q (w 0xb4c2ee84230b76 0x17a4427868d082e 0x159437086d50dbe 0x16242be854909b2) (w 0x16164528271147e 0x7cc3468b310a59 0x7ce2b486b90dbe 0x12ec104851310d1)) (q (w 0x13bc0f9810d0e12 0x1dfc42785bb0e4e 0x61c3c585690daa 0x28fc2be84d90e8a) (w 0x161421188a504e2 0x7ce01f84150902 0x1ec0e182090365 0x14c3898071022e))))) (q (q (q (q (w 0xbe417d835d009a 0xaf42ee873305c2 0x1b7c2f4864b082e 0x61c3f685630dc2) (w 0x7cc3b88753044e 0x28fc2c4858b0a92 0x10540f98325007e 0x1c420a88a480e3)) (q (w 0x4940c2403f807e 0x16d4261894c80e3 0x10542b486dd0d8a 0x14bc2998a44824b) (w 0x2ea42998852830f 0x2cb429f86128387 0xa8c2218b4f1792 0x18dc417884f0d1a))) (q (q (w 0x1b8436a86df03f2 0x7ce21185650d72 0x1ae2151c03f17f1 0x122c151432583fe) (w 0x5cc0e18774882f 0x9ba0b9c55f0846 0x7fc395866b003e 0x17a40018423105e)) (q (w 0x1b5436e86c50f7a 0x5cc0ff85690dc2 0xa8c01f84170216 0x9be240809304e2) (w 0x494245810b02e5 0x49601f826f0546 0x211426184b309c9 0x27920b9c55f08fa)))) (q (q (q (w 0x20b41a784890a92 0x11c0b987ec84df 0x17a4362826f0fd6 0x158c37086d70dba) (w 0x9c4240828d0f0e 0x1dc401f87f303fe 0x11c3f64173824a 0x5ce20a8172851b)) (q (w 0x7fc26188450519 0x1b1411387710fe6 0xfc09285630dba 0x105424085b50f0e) (w 0x1e5a01fc173024a 0x1002092c051058e 0x1a3436a884f105e 0xf42b641738dbe))) (q (q (w 0x4ec44b893d0316 0xa2c20a89c8851b 0xa3445b80930547 0x1ab408589e113fa) (w 0x204c2ea86130882 0x1b5c43180030b22 0x213c41786e10c1e 0x159436f868d0daa)) (q (w 0x20bc306850b0e56 0x1042163c5650daa 0x4de09b853108ae 0xc8c4ee831f08ca) (w 0x119409b846a869f 0xd3c21f831d0632 0x1b5c4168863058e 0x277c28586df0d1a)))))))) (q (q (q (q (q (q (q (w 0x4de2b286d5109e 0xb7459e828d116d 0x20bc370860f0dae 0x27f418085650daa) (w 0xfec33d86510d62 0xc2c8843f07ce 0x142c36f868d10c6 0x2784181830113be)) (q (w 0x159409b86d5109e 0xcf444588fe851b 0x20bc09b828d0672 0x4de2b286d5109e) (w 0x173a146c1b71019 0x10dc01f855f026e 0x2bf420841378846 0x2fd43c481f304f2))) (q (q (w 0x110440983dd0f3e 0x218c001859102e6 0x108c28587b50ff6 0x1a3436a884f026e) (w 0x7c43cf41738dbe 0x2d243fc829109de 0x2cf440982e10f76 0x108c3da87fb087e)) (q (w 0x1b7c34686d5109e 0xb64069865483e3 0x63c03d806500ae 0x1bc10480a700f2) (w 0x2cf416e81f080cb 0x824037806506ba 0x43439a871501de 0x16442b481730216)))) (q (q (q (w 0x105421187550006 0x2d3a03cc137014e 0x18416c40d390c2 0xe4407883b101f6) (w 0x3bc03283790ffa 0x43439a8715014e 0x34c20a87550216 0x4dc2118079062e)) (q (w 0x10dc01f855f0b9e 0x16ec0ee82cc80cb 0x34e05383b280f3 0x2cf402882e10c41) (w 0x1b7c325882f05fe 0x20ac29985bb03ba 0xec415e86d5109e 0x20bc1dc80a70706))) (q (q (w 0x15a436a88630e56 0x19a40e882ae81df 0xc6c3ab845f0e6e 0x27f40c4818b0266) (w 0x183c17082f513c2 0x213c4ef84d90dc2 0x29c1b285690daa 0x2f8c2d082fa81e3)) (q (w 0xe0c1c683b1057a 0x25c405380f1076e 0x3bc1af83650c26 0x1cac36f864b105e) (w 0x213c4ef806510c6 0x1832032c5690daa 0x1942b486d5105e 0xfc2af85cf082a))))) (q (q (q (q (w 0xfc2af853d086e 0x2e52032c423086e 0x181439b40ef905e 0x7431d40f18e52) (w 0x142c39580f106c6 0x1b544178065172a 0x183440940f18ad2 0x229c1af880d0e56)) (q (w 0x20bc0018591026f 0x110c5a780f10daa 0x15a436f868d0882 0x7600e84c682e7) (w 0x18405b80bd0619 0x1bc10289ab00e6 0x29c38d805f0cd2 0x1d7439e810d082a))) (q (q (w 0x1cb2030c10b086e 0x1cd406180b9003a 0x20b439587390e52 0x7636a882f0dae) (w 0x7420380bf0e15 0x1a341b5843f07ce 0x2cf416e810d0dbe 0xdac21f83e700ca)) (q (w 0x18405386df0d1a 0x5cc078856900ca 0x1862038716803b 0x110c2208b4f026d) (w 0x1c6c20a840680df 0x101c38540738e7a 0x18439b41378e52 0xb6c1708137142e)))) (q (q (q (w 0x10fc1f380a7167a 0x1bc086807306d6 0x194001859101e2 0x1b7c34686d5105e) (w 0x59a00ec01d0ad2 0x18617e82f90042 0x186030863d16d5 0x61a00ec4230039)) (q (w 0x1e72032c9ad109e 0x3022037c01d0536 0x1be14d806f003a 0x157c03785cf007d) (w 0x1de44108772807f 0x273c2fa89cc80e7 0xb045a884270b72 0x2aac59d850514e2))) (q (q (w 0x3c63c787ff0276 0x4641ae83d30895 0x70c39a8abd0836 0x1cac07884f11746) (w 0x17a431b840b0b22 0x20bc36b882d0dc2 0x1b7436286d50d46 0x1a8c17080730ac6)) (q (w 0xfc03785630daa 0x2e8c295879e80e7 0x15a436a86a317f2 0x1ce039803f00de) (w 0x1de4078c4f10a49 0x43c154413785c2 0xc1426b85f7037e 0x2adc5a48abd063a)))))) (q (q (q (q (q (w 0x7fc1a484f1108a 0x4dc146872b17f2 0x1b7431b884f0d8a 0x16442b486e10daa) (w 0x1bc039845d003a 0x9c4046844e80e7 0x20b449886cf0d2e 0x69a09bc7f90276)) (q (w 0xaf451e808d0466 0x1440278717026e 0x4ec46a818b00a6 0x7fc40287b9127a) (w 0x17a430786370dae 0x1fe436a884f0dc2 0xf4c00e88070ad2 0x1e2c29587a0826f))) (q (q (w 0xfc0398775026e 0x16e41c0413780de 0x29c1d641738542 0x9c42d98549030f) (w 0x2ef455e84c302e6 0x7fc1e9882f0bd2 0x1b74362840b0daa 0x5ce2b486e10c6e)) (q (w 0x19c23d802f02b1 0x9c2ee84e3066a 0x112c38b8433085e 0x1cdc0b9835d06de) (w 0x12cc00e878b11aa 0x201c09b840b0abe 0x1cc1e9806f0eea 0x78c07e4027807e)))) (q (q (q (w 0xddc03d820f0516 0x1c5c03680570242 0x2c342ee88310eb2 0x15341c882bd05a6) (w 0x9c0568a7d147a 0x102c2af84b307a6 0x192c40387570eea 0xfc03985690dbe)) (q (w 0x2cea013c13700de 0x2e8c3d3403f9736 0x19e00e8c0a80af 0xfa036cba30e79) (w 0x1cd42b086d50d46 0xdd406a81b0807f 0x102c5c7841b0892 0x1b540c883d30b8e))) (q (q (w 0x64408c803f0ac2 0x2fc02b403f80ce 0x158436a86a300da 0x2f4201fc03f0b46) (w 0xee4421838d0d36 0x102c131861680af 0x1b62e3850b0476 0x1be17080f10f4d)) (q (w 0xb8403780f11799 0x19c03685630daa 0x1a0a01fc027007e 0x30c08f822b11f6) (w 0x9c3d0825107a6 0x193401f801d0fda 0x23541514027803a 0x7600e8027015a))))) (q (q (q (q (w 0x74013825708a1 0x16cc3d98240803b 0x1b62388240807f 0x15242a8828b0b66) (w 0xf4c0568a7d147a 0x7403380270816 0x60c33783bc803b 0x20bc1de402785c2)) (q (w 0x108c170869900cf 0x85c0b185d080df 0x1aa45d58237136e 0x19dc339881f0bd2) (w 0x124c1d888ff0a92 0xaf42618415014e 0x1bc234813d14e2 0x1e4422b813b05c2))) (q (q (w 0x1fd4400877b1012 0x9a039c01d0006 0x9e15e84c3082a 0x1e9c2348a710b86) (w 0x4ec21181c300de 0x1dfc3b3879f08ae 0x1cc56c879d0f42 0x2aac0138a7080e7)) (q (w 0x1d9c09d842300de 0x21fc3ce87a10efe 0x170c1ea83730a16 0x9e03984b1095e) (w 0x10d2037c4230385 0x152408c83f9060e 0x152c0ef844908a6 0x1ce1e9840b064e)))) (q (q (q (w 0x62c55582f71579 0x1a8c307882d0d7e 0x7fc5d186ab0d4a 0x1dec40b813b09e2) (w 0xed403985c51002 0x1ce013829b003a 0x13a412c829b095d 0x202403dc5c508da)) (q (w 0x9c205801d00e6 0x1cc03d879080e7 0x9e00e80270816 0x170c07440738902) (w 0x1ee00e8073004e 0x35603d85cf00e5 0x150c44c85ab0759 0x2b41ea825b04ca))) (q (q (w 0x1cc03d84af01aa 0x9c44dc4027804e 0x184c5e482a10b7a 0xd9c1b084c30992) (w 0x1bf455e85151692 0x1a8c35486370d7e 0x7fc2788ba30d56 0x20043bd8809102e)) (q (w 0x17142e387c11022 0x74013840b00e6 0x14c3048442804f 0x1ee2f4826e80e7) (w 0x19ba06ac6910d0e 0x2ca203dc67700f6 0x35634280d50b82 0x1c7410488690e7d))))))) (q (q (q (q (q (q (w 0x140c06a844306da 0x1d7c20a85fd05e6 0x20043c887a90846 0x41439f40d5803a) (w 0x1ea406a810d0e3a 0x743bd80270ebe 0x7c1f740d58902 0xc22186870d0a)) (q (w 0x1e4420a842306d6 0x67a074c01d0902 0x3c623e801f803e 0x190c150812500ad) (w 0x19ac078862d0c3e 0x42c561827100f6 0x1204053879101d2 0x1f040018423082a))) (q (q (w 0x205c0ff88011022 0x35400e877b003a 0x173c00e87f5004e 0x1ee0e9866880af) (w 0x4340fe836d00e5 0x1054053807a80e7 0x1cc38e875f0e7e 0x7440084230276)) (q (w 0x743bd80270f52 0xaf407383b280e7 0x1c741b680530d12 0xa2c4e4810b140a) (w 0x1dec20a80b308a2 0x1cc3c88423003a 0x15e00e87f500ae 0x9c25085550781)))) (q (q (q (w 0x1e5a039c0570b86 0x174c1b581ff115e 0x16ba03dc6c5130e 0x2bb206ac3d5014e) (w 0x1cc06a40e78522 0x2a4c41f40d580ae 0x90c54685510cda 0x2b5a074c0ad07aa)) (q (w 0x21741d9855114a2 0x2b407482890b56 0x1554111804707aa 0x3a602b80d5004e) (w 0x15c07482550f39 0x2074196803e81d3 0x217c1d985490aa2 0x2cc228828b0ae2))) (q (q (w 0x163c075403f882a 0x261c03d8831009a 0x1ee21183b90ce6 0x1afc47a87a3003d) (w 0xb42778abd03b2 0x11f403d856f04aa 0xe0c2d1836b0846 0xc5fc82bd0a9a)) (q (w 0x29c20a83b31546 0x7fc5fc401f87aa 0x10c521401f803e 0x9543b3407b81d6) (w 0x8ac1d988b300f6 0x9c00f8415014e 0x35403980e907aa 0xed4072401f80ae))))) (q (q (q (q (w 0x1ea202bc01f004e 0x7c00e80570a56 0x9c00f8437008e 0x9e1e78ac6803f) (w 0x28c2023c0c70f45 0x11c3f0405790a2 0x176460285d0808f 0x2e4411740738e56)) (q (w 0xefc5c3407b830a 0x35624884950a02 0x1244247804b02f5 0x3961ff8a7a8097) (w 0x276a074c82d13b5 0x72457a40f18586 0xc3e9410588ea 0x10b407241258fc6))) (q (q (w 0x221415983b681cb 0x9f413a8b4a826f 0x1be40c086fa827b 0x115c5e084f10472) (w 0x9fc0974163898a 0x55c4c1899a825f 0x5ee05983c682e7 0x60615b82b90789)) (q (w 0x1e620c1c5c91529 0x22aa0c5c79b0006 0x8f20c7c3d70b92 0x6461138271116e) (w 0xdca0cfc49d08ed 0xfa20d3c3d70b92 0xa820d8c5830b02 0x7fc44a41bf84f6)))) (q (q (q (w 0x2d8c10582968393 0x71601581c483a3 0x6640b7805d0a39 0x5be05c825102e2) (w 0x66609681310929 0x13520e9c0c70cf9 0x4c1ec41d9893a 0xeaa009c131025a)) (q (w 0xc7c2fc41df881a 0x7c61918b6483c7 0x23c2084c1090855 0x7ce2b086d7106a) (w 0x7f651682df05f1 0x2f3a102ca9305b1 0x9c4581420984f6 0x4c40958150841f))) (q (q (w 0x54603786828263 0x88e15f84cb1051 0x2862115c0010f85 0x24fc36b423387d6) (w 0x10341d942398ad2 0x7662aa81d88477 0x13c42bf824b0a29 0xff4226424b898a)) (q (w 0x5ee206817a84af 0x88a12cc3ed0b35 0x7ac284422387ea 0xeba0f5c495091e) (w 0x12940f542638792 0xaec285826f8aaa 0x5442d8830d056e 0xc2418688eb0fc6)))))) (q (q (q (q (q (w 0x19b20a8c5b10626 0x195c0a887f107a2 0xae415a862b01e6 0xc2418688eb0fc6) (w 0x9e611385b10626 0x9ac26081ad02f9 0xad415c874682fb 0x9e40be41ad8b62)) (q (w 0xc4c47581ad024a 0x154c127830d0612 0x16c415c8559043a 0x12740d5417d8576) (w 0x154c0be81eb0982 0x142c2ac824f043a 0x9e415c82b70576 0xc4c47581ad024a))) (q (q (w 0x19f42d8830d0612 0x564275847882fb 0x6b60e386e88357 0xdca135c1cf08f2) (w 0x1a430d427987ae 0xc32c862b0dea 0xc2418688eb0fc6 0x8c2144c5b10626)) (q (w 0xb22146c3a1058a 0x1ec1f381330d5e 0xa34046809104d6 0x9ec0ff82a90216) (w 0x17a443d88350d52 0x19bc33986370c1e 0xb8459f81b50cee 0x12ac341861b0356)))) (q (q (q (w 0xaec28583df093a 0xe1415a82ab0c56 0xc32c817d0d2a 0xc2418688eb0fc6) (w 0x195203dc5b10626 0x5f434a807b0512 0x6ae137868280f7 0x9ae3f883d115a9)) (q (w 0x1fc40efc3d103bd 0xae415a84f1174a 0xc2418688eb0fc6 0x1ec32b85b10626) (w 0xaec28581ab0cb2 0x6ae2d8830d056e 0xc4c0d5815104d5 0xae4184830d056a))) (q (q (w 0x54603d86570b62 0x16c415c82b503bd 0x19620d5c07b0cae 0x127432a801f0dea) (w 0x1bc341855503d6 0x1a5415b82bb0a16 0x186c03d865702fa 0x1fc447587e302a2)) (q (w 0xc4c184830d0356 0xf54564407b8b62 0xdac20e843e82a3 0x158449b86de8357) (w 0xc2418688eb0fc6 0x1ec3e185b10626 0xf9c19b83b083bf 0x195c15c82b503be))))) (q (q (q (q (w 0xc3447587e30002 0x1f0c2d883130612 0xf4c06941df80f6 0x432b81df0fe2) (w 0x23ac3f1807b0f86 0xad41898309061a 0x77c3f8840d0b62 0x23ac3f180010cae)) (q (w 0x16c41898309061a 0x8ea03dc07b0f86 0x13dc44240d387a6 0x30c33a41df9776) (w 0x2b411e423b8172 0x2a4c23783ae84d7 0x14d429d84ec84df 0x2eaa11ac5e7046a))) (q (q (w 0xa2645f88351346 0xb2a123c10d048d 0x1d2a146c8bf106a 0x1d1a14bc3d1090a) (w 0x9ca102c3d5040a 0x18d41234273806e 0x26cc139429b86da 0x6fa151c0ab0052)) (q (w 0xcc13141bf83fe 0xf12131c38f006e 0xaa62ad848f06ae 0x249a157ca9d1435) (w 0x116c37b42b38812 0xb061c98a1c857f 0x3ee07d82250205 0x8962e484a70af5)))) (q (q (q (w 0x9920cfc45b033d 0x10141d642c5879e 0x8b6169822c858f 0xeb2069c0a701a5) (w 0x562050c3930142 0x111c5e540f981f2 0x1d42164ca75075e 0x10c07583ad0056)) (q (w 0xae08f840d01a6 0xad4042826f15ad 0xeb433684470086 0x294422383b28597) (w 0xae44c28ad70086 0xb2e16585510726 0xb2c1518b0b0591 0xb262118a0c8547))) (q (q (w 0x602165c2cf1531 0x165a0c0c0d10196 0x712166c3e907ee 0x53c23a8477065a) (w 0xb3e490843e838b 0x2220fdc1fb0a31 0x2142a940898116 0xe3c04183ad07c6)) (q (w 0x49a042c45b0ab6 0x1e42df408b89b6 0x16ec1a082f880f3 0x26fa093c42506be) (w 0x3a436040ab8156 0x7745ee8b9281d3 0xb662bf85bf110a 0x142216fc4050621))))))))) (q (q (q (q (q (q (q (q (w 0x3a428a42f383da 0xcbc16b40e989e2 0x131449940318062 0xbee416887b0586) (w 0x10a45e483230c25 0x22142de85990b36 0x17a442786f31692 0x195a17fc57f0c3e)) (q (w 0x103a180c0c30172 0x4ba181c38b071a 0x1b842f489490a6a 0x8f2188c6d7106a) (w 0x265a18bc21d048a 0x1bdc2488353019a 0x157422d8011019b 0xc6404183168633))) (q (q (w 0x1574043855304ce 0x902041c21d08b6 0x54c23a81cd013a 0x87422d81750366) (w 0x90200bc083002e 0x20e0a98475039a 0x157400880170199 0xe5c4d8401188b6)) (q (w 0x137418782410366 0x55c23a89970ec6 0xa0c0d940178012 0xb44041824109d6) (w 0x5c23b84750ec6 0x4b40bc82b702ae 0x1574248848f0f06 0x5e008821d08b6)))) (q (q (q (w 0x116c0a987630105 0x12437b4083843a 0x33622d808782f2 0x11cc28d80db0455) (w 0x195c33a82b503d6 0x157406682b7061a 0xd1c00b801108b6 0x14045c340178b62)) (q (w 0x11dc4cd82b4819b 0x1254122843c81b7 0x116c1f2821d019a 0x3362ae80170026) (w 0x5e415b815701b5 0x4422d8491091e 0x4b62ae80170026 0x55c0bcc07b0cb5))) (q (q (w 0x4422d808701b6 0x3342ae80170026 0x27ac1364013825a 0x116c009801101b6) (w 0xbb457040178b62 0x140427540878aba 0x90423a800f0506 0xad401a89eb05a2)) (q (w 0x55c475403588b6 0x6cc47e803508ee 0x123c0cc81750106 0x4410e855d092a) (w 0x116c0098087002e 0x17b42d484ea806b 0xe540d9855302ea 0xb44120800f11fa))))) (q (q (q (q (w 0x55c23b84750ec6 0x8742ae8083056e 0x116c04380170022 0x46009803505d6) (w 0x340958131153d 0x4c04380170022 0x2bc01c400d88b6 0x30c1a381788023)) (q (w 0x3605c800d0936 0x4e3b680030edd 0x67a00bc5dd08e5 0x116c2ee801709ce) (w 0xf6c4814035893a 0x16f40eb850f068a 0x1b8431b82a10b7e 0x164447286d5109e))) (q (q (w 0x23bc2bf8a310646 0xe636b883504f6 0x166409483230d69 0x166c1ed857f1176) (w 0x20d437086370afe 0x158c36a884f0dae 0x20e42d891b068a 0x55c11e822100f5)) (q (w 0x2d2c1de40878486 0x77444240cd905e 0x23141d040db904a 0x4ae2ab82c48253) (w 0x5ca096c0c70475 0x171414b4131816a 0x2c6058822c82e7 0x6020bac2eb0551)))) (q (q (q (w 0x12dc24c41818ab6 0x73622d81d88333 0x3520ebc0ad0409 0x43414d40d58aba) (w 0x7764ef82d883b3 0x2b8c07d81c70205 0xba40e780fa8207 0xdfc0a68760838f)) (q (w 0x109c03c41cf88b6 0x1e65fe86bd060a 0x175433c857f0599 0x27e04f8aa8840b) (w 0x8ae001801d0f9d 0x8b619e833b1109 0x15da0ccc2610331 0x10bc12b423b84b6))) (q (q (w 0xe144368b3e848b 0x98605e8a1a84af 0x27ba06ac17101a9 0x2443742678846) (w 0x116c0f58a1b060e 0xa0e037880a83d7 0x3ea14bc24f0af1 0x298c23a80310292)) (q (w 0x295207dc45b038e 0x52634f81d70aa2 0x75e1c883fd14f9 0x2c2a07ac0f504e5) (w 0xa6e05680ab0052 0x19e170842300cd 0xe7c1c383890559 0x14dc4a842a18746)))))) (q (q (q (q (q (w 0x23c2154ca2707ea 0x20d441684d10376 0xade21180da8377 0x9d41498b4d17d9) (w 0xb3617883b6858b 0x58627a81610905 0xb4626783f5174d 0x2d1a16cc5cd152d)) (q (w 0x23ba178c555163e 0x165a187c13d16ca 0xc5e1f9843f063a 0x149a0fdc4cd03f5) (w 0x76e22d858d03b6 0x1f3218cc31f12c1 0x10140d7431b8002 0xa6e070829a835f))) (q (q (w 0xc7610e824d15ad 0x5e218fc0b702f1 0x23ca193ca570132 0x147c0e0432f8afe) (w 0xe142118a468383 0x4397433587e2 0x43e943378e62 0x6f411b43398fc6)) (q (w 0xae20dec27f11e2 0x2861d680a104e6 0x1cba19dc0c90e65 0x8ac3ef433d8006) (w 0xd061f98b9c8457 0x12940cf83a90ec5 0x1e621a7c69f08b6 0x1be415e83a90bc2)))) (q (q (q (w 0x13bc28d8b1508e6 0x17243ce857f005a 0xd5e533869f08b6 0x1e6411a83f105dd) (w 0xd76049869f011a 0xd5c1ae83d10b99 0x1e6c25287ab04f6 0x24c0998a670d3e)) (q (w 0x62a1a7c34f029a 0x1a7c1a7835d87aa 0xd8658b879a869f 0x5a1b7c25d0d3d) (w 0x91c47b858f05be 0xa3431b808d07e2 0x1c0437c82ff046e 0x2c5c0da81330e52))) (q (q (w 0x14040828af508ea 0x13bc13d82d90a36 0x127422d879d005a 0x1a7c54b87a30f2a) (w 0x24c3cd836f0ece 0x40c23a41058f56 0x47c20680a7038e 0x12c25f81ea836b)) (q (w 0x172424e845b0aaa 0x22407f428d952e 0xc2c1988b6f086a 0x2bd417484eb060e) (w 0x6d414681a9051e 0x155408285c9023e 0xdbc54b849d08b6 0x22411388f48113))))) (q (q (q (q (w 0xbb415740898d3e 0x1774160803481ff 0x5d433e80850246 0x12741b7838f01fe) (w 0x266a01ac55508b6 0x127422d803504c6 0x146c016879c806b 0x21624e845b0b92)) (q (w 0x13ac0d485090095 0x67c23a832d010a 0x2450d82eb152e 0xdbc2aa845b093a) (w 0x2140e640ff8112 0x3fc0ab815515ea 0x2450d848d152e 0xdbc2aa845b093a))) (q (q (w 0x14c48b85148013 0x7bc03b870b0402 0x4cc277800903ca 0x1e9c261802f0052) (w 0x21427583290ece 0xdbc0aa8af5152e 0x3fc0ab845b093a 0x7fc54588648013)) (q (w 0x24025857f051e 0x2143d384eb0662 0xbc0498af50986 0x3fc0ab81550066) (w 0x2a5c24e845b0aaa 0x263d5836f0ece 0x19f4019c0cb0e51 0x1554025849102ee)))) (q (q (q (w 0xdbc044849d08b6 0xb9c0e3404b8012 0x19f40d48af5023e 0x173417582ed097e) (w 0x127422d855503d6 0x35c0258009152e 0x1a7c1b78089006a 0xbb4019817c80ef)) (q (w 0x12742aa81eb00ee 0x2242858009006a 0x4040c0403386de 0x89c06b80630e52) (w 0xc416b832b11ea 0xcc3d3851b08e6 0x22401a80090096 0x2a5c3a4849d08b6))) (q (q (w 0x62a004c36f0d3e 0x2439483990182 0x15542ba82608063 0xdbc394845b005a) (w 0x1e740188799006a 0x12740048a970b8a 0x62a018c3d50013 0xc60048031079e)) (q (w 0x299a019c2ef0011 0x1be41b0403584ba 0x24c13d85e11582 0x11cc23a82bd029a) (w 0x13bc01887ab0a36 0x127422d8033005a 0x2c3c07d404b806a 0xb5c2f0832b0d0e))))))) (q (q (q (q (q (q (w 0x12740e783f1057a 0x20dc08580fa80c7 0x298c1ef84c30662 0xdac049827b00c6) (w 0xfc4560834f039e 0x15c40e280330f56 0x116c0188009006a 0x1e6402587a7093a)) (q (w 0x24c1098abe806b 0x4cc0a681db14e6 0x11d400b85e9074a 0x140428d870108e6) (w 0x1d242aa85cd162e 0x13bc21b80310f56 0x127422d8033005a 0x2401a83c90f36))) (q (q (w 0x15fc02b8b168097 0x15e04987ab0986 0x17a44828529045d 0xb6c58b87010df6) (w 0x11d4099818d0c16 0x234c049827b00ae 0xf243cd804b14ce 0x1eac0048555006a)) (q (w 0xcc01684ef0062 0x40a01ac49d08b6 0x11d41f3870b0226 0xd5c2cd82470e52) (w 0x10dc2e6827b0a36 0x18dc2bf80350ece 0x2c5c37c88350e02 0x127422d802d09de)))) (q (q (q (w 0xcc01887ab0126 0x1e62025c0090ae2 0x9ec1e0859b07e2 0x2c5c37c88350096) (w 0x116c01684ef0aaa 0x15fc0198093093a 0x1e6a025c0310f56 0x240258057879e)) (q (w 0x18e1e780088097 0x21458b88e708e5 0x116c019802d09de 0xe1401887ab093a) (w 0x2654360407794ce 0xdac4ac8b5d0986 0x96c03b87a703fe 0x116c019802d09de))) (q (q (w 0x12c01a8767093a 0x1e641c280310f56 0x241ea80630f36 0xd601887ab0afe) (w 0xd41f883d50f31 0xcc01887ab0012 0x116c24e80d48013 0xce1ea82688063)) (q (w 0xb4277891f162d 0x24c13d845b093a 0x3e201ac3f1001a 0x26843988037020e) (w 0x163c239847515ea 0x76428d85210e22 0x9541e78a670ede 0xfc42f1808d006a))))) (q (q (q (q (w 0xb401881c10066 0x57c13d845b093a 0x1274563800d0126 0x9542e68a66801b) (w 0x1182006c00d086e 0x2fc398402d877e 0x9a4019c0030063 0x127456383cf006b)) (q (w 0x127456c8009001a 0x14d4518400d8012 0x2b1c1eb8c088097 0x260068009093a) (w 0x9242a7802d0e09 0x2c8c0b882530aaa 0xbc4d4400d894a 0x30c0cd851d03c2))) (q (q (w 0x2e405f80dd01c2 0xbcc511835902de 0x5c412985b103da 0xb600684a51646) (w 0x66c017807503c1 0x2fc06e80e10e76 0x5c42d8816f0172 0x1cd44e0872e80c7)) (q (w 0x94c03140758e7a 0x265c1aa834b001a 0x1242528b23077e 0xb6252802d1196) (w 0xf3c3cc80690f35 0x1554024c7a306a2 0xb52016c02d094a 0x17ca031c3f1070a)))) (q (q (q (w 0x7c3d5402d805a 0xb43b387a70dea 0x1eaa034c0090f3e 0x1e7c3b386f5154a) (w 0x23d4034879b0012 0x1ca2034c02d0f4e 0x2163cd80778182 0xc0af86f511e9)) (q (w 0x1e7c0348799010a 0xb43b387a70012 0xc031815e80d3 0x24a044c0090f3e) (w 0x1e7c001815f0dea 0x88452b40d58012 0x47c52480430cfa 0x3544af84590e16))) (q (q (w 0xc0af84c5011a 0x1e741eb80090f3e 0xb43b380690112 0x2f7c47640898f4e) (w 0x1fc5ea86f1058a 0x1b0437c88d103fe 0x2f642bf82d50cde 0xe143d1879505f6)) (q (w 0x1e7c001815f098a 0xb43b380890012 0x1732044c0850f4e 0x1a42aa8acd154a) (w 0x1c2a06ac0890f32 0x26bc22c80eb022e 0xebc50482bd0156 0x35e05387988157)))))) (q (q (q (q (q (w 0x2b5c13580f50fb1 0x154437a80930292 0x1eac26280d70156 0xf5406a879b003e) (w 0xb43b380090f3e 0x1a404487990f4e 0x24c45082a28157 0x175c2bc87ab0dea)) (q (w 0x1e6405583d108da 0x1e9c3b380690112 0x16c400485550f3e 0x2b41514069805a) (w 0x93c45585550af2 0x226034802d0b62 0x2ae12a8a4b01d5 0x234108803b0281))) (q (q (w 0x1fc38381210156 0x1bbc2f486c50c72 0x9ec3bb890d0de6 0x1a404480930dea) (w 0x1fe262872b005a 0x17a434e89e30461 0x243416186f30dda 0x191a044c27b098a)) (q (w 0x13402d87070586 0x23408f80eb0eb6 0xb437a82550112 0x226034807f04d2) (w 0x243c11e81331741 0x2ae049821d04d2 0x1ea056c0a90259 0x2ac05480990186)))) (q (q (q (w 0x1fc044809311ea 0x1a4004845500d2 0x12c118407f87ae 0x1fc51d815e8097) (w 0x30439e407f80d2 0x4ec45f81e88113 0x2ae20681868133 0x26604c83e70511)) (q (w 0x51445680cf02f1 0x93c2d8861d067e 0x1fc5e640d5843a 0x2f34034407f80d2) (w 0x194c1f8887681af 0x3d631388d10c4a 0x1a207cc0c700d1 0x7c13440fb84aa))) (q (q (w 0x7c01840ff8006 0x3ec07c82f104d2 0x9a4004802d00fe 0x16c03d410180d2) (w 0x47407580430172 0x57a03dc0a707aa 0x40422a85e50066 0x2403480d701f2)) (q (w 0x40e377890c8203 0x4e3b7801f0025 0x80c086878d0c71 0x1a413d807b0e0e) (w 0x3ec07c80130efa 0x24080877301ae 0x18c3b6407b805a 0x1dbc009877d00f6))))) (q (q (q (q (w 0xb400481010ee6 0xbc2009c0f901ae 0x16ac0504063803e 0xc7413584df05e2) (w 0x157c3f380ad0186 0x18e2d88063043a 0x243c09980bf00e9 0x57c0a280a904e2)) (q (w 0x87406180ff064e 0x4c04980630062 0xb400480fb01f2 0x1cca009c07f00d2) (w 0x1bd43b8406381aa 0x1d603180930fd6 0x1fdc00180c70fb5 0x1bd40af407580ea))) (q (q (w 0x1dc407c87db003e 0x1f2c3f580630126 0xb403480d700ea 0x4e009807f0012) (w 0x1f2a013c4a1004d 0x9c3ce402d95b2 0xb4403c40638026 0x2f8c390857f17aa)) (q (w 0x1b3c322866f0df2 0xe14161827b0252 0x142c23e800302be 0xb409d87ef0f62) (w 0x4c25080630fb6 0xb600487eb0f3a 0x3439981d10191 0x94c0b887530942)))) (q (q (q (w 0x4c3ce802d0ee2 0xb619d879c801b 0x51419f861d0e65 0x93c10e8753005a) (w 0x363ce800d0126 0x3400983d70305 0xe142118802801b 0x261c320821a805b)) (q (w 0x199c2128a11009e 0xb441ce88030c92 0xfc4016857f0586 0x1a6095879a80c7) (w 0x4ec13d80f5045d 0x14ec1c280690126 0x108c20840758f3e 0x166c13d809300d2))) (q (q (w 0x23441af884f0de2 0x1d41ce80630cc2 0x142c23e857f0b3e 0x1e8c3ca80130942) (w 0x1e64161800d07e2 0x24f2031c0090f3e 0x4dc208815d03f2 0x181c33786f917aa)) (q (w 0x108c1ea827b0132 0x1284285847d0afe 0x243cf800d0026 0x2c7a034c08500c6) (w 0x4c034807591ea 0x1d4009406980c6 0x2de4249407580c6 0x17a405386530de6)))))))) (q (q (q (q (q (q (w 0x4ec13d8bab0c4a 0x18c034853b00ea 0x3aa031c0090f3e 0x45c1c2808d00ae) (w 0x1c2c4a883a300be 0x1a1c37685f1110e 0x9ec2f0859b0e52 0x1a616183f10afe)) (q (w 0x1a4049804904c9 0x155412e83510f32 0x1e7c00680130942 0x12603187670012) (w 0x4c03e83b506b9 0x1f402b80490f56 0x12600980490f56 0x4c024825514b5))) (q (q (w 0x104416e80cc80af 0x36c0cc859a80c7 0x213c3788825162e 0x2544268866111a2) (w 0xb41c2835f174e 0xb61f8857f0846 0x9e02480270025 0x9e01380310091)) (q (w 0x4c02b85c302bd 0x4c2508ad880af 0x24431d40698092 0xfc42cd85e30dce) (w 0x11f4395806904d2 0x108c02480130a16 0x9ec006857f004e 0xb422a406980ae)))) (q (q (q (w 0x2423e8b1f04d2 0x15c00680270a16 0x1a40498049049e 0x212c0af40098026) (w 0x1604167400d8006 0x2ebc0a1401387d6 0xb61c882c6804f 0x45c05e8a49063d)) (q (w 0x15e05280928093 0x23aa034c9251461 0x24c1e7825b1492 0x3c18a4075823a) (w 0x15441d3806c80f3 0x1ee1a2810880db 0xfa203cc01500f1 0x1bcc034407d89ee))) (q (q (w 0x8bc31285e90ca6 0x1754314407f84f6 0x2f04428890c8143 0x2a6206809e814b) (w 0x24a056c0b30125 0x88404940b382f6 0x13e40ea85168193 0x8141b581fa81ab)) (q (w 0xc0c1dd40d79152 0x68c06a82f505ee 0xd24427882f0afe 0x1b1436f864b0daa) (w 0x1cac02785610dba 0x1b7436281b681ab 0x35c1b38bbc81b7 0x20d406a83e901b6))))) (q (q (q (q (w 0x1b1436a83490dae 0x197439585610dba 0x3562b086d5105e 0x24a06bc2870125) (w 0x8fc04940db828e 0x3e611e809281eb 0x24a07dc2410125 0x2bc04940ff8486)) (q (w 0x27604e8092815f 0x24a05ac0b50125 0x93404941018296 0x41e10e8092820b) (w 0x24a084c21f0125 0x53404941218502 0x4a60a980928247 0x97a09bc1570125))) (q (q (w 0x89c0ac4141844e 0x51614580928287 0x24a0a3c9630125 0x9b40494149921e) (w 0x5364c280928297 0x24a0a9c7d90125 0x1d6404941559306 0x5664c4809282af)) (q (w 0x24a0aec9d30125 0xccc049416f887a 0x5de512809282eb 0x24a0bdca7d0125) (w 0x2c24049417d9622 0x60e58280928303 0x24a0c3c88d0125 0xd1c049418d9492)))) (q (q (q (w 0x67e5fa80928333 0x24a011c0230125 0x17ec04941a38f5e 0x6d622880928353) (w 0x24a0e0c2270c99 0x4c404941918322 0x63e0c780928263 0x24a01fc03f0125)) (q (w 0x9ac049412b8256 0x7364f88092838b 0x24a008c0110125 0x89c0e34087810e) (w 0x73e0eb8092838f 0x24a0e8cb0b0125 0xa5c04941d7863a 0x76e14d809283b3))) (q (q (w 0x24a0f0c23b0125 0x1b404940498092 0x1f5c00487ce80db 0x16f403d88248127) (w 0x213c0ef407b8afe 0x77e36e86c50daa 0x3ea0f2c01d0679 0xaa090c1090242)) (q (w 0x20d4025402b87a6 0x6e4478404b917e 0x61609a827f030a 0x5f2001c00302bd) (w 0x151407a417d8b92 0x7a609a8bfe8373 0x1e6a0f5c32309a5 0x6e40f041ed8062)))))) (q (q (q (q (q (w 0x150c13741ef91ea 0x4cc11a41ef83de 0x51402b80f88403 0x4dc02d80b08407) (w 0x2c602b80ea80b7 0x2ebc5df813b03d5 0x20d437085e90342 0xe4403c41eb8dae)) (q (w 0xc5c0ee40798726 0x1a8c28683b683bb 0x108427982e5105e 0x4a609480fa840b) (w 0x84620f83eb0881 0x762109c413143d 0x59417e41d98ab2 0xee01d82a082cb))) (q (q (w 0x86e5e9822d1301 0x1fea0f3c43303cd 0x1b941d94005800a 0x8760eb80ad04e6) (w 0x2f1c5dc82951695 0x213c2788b771782 0x1b5c41a89490daa 0x10a41a1421f8afe)) (q (w 0x213c417822d09f6 0x89e2c082588443 0x1e6a118ca150f31 0x218a11ac7990002) (w 0x48c431419d833a 0x27406480f48247 0x2ec06287c28477 0x3ac0148178847b)))) (q (q (q (w 0x1bc04940298086 0x10a41168b3c8127 0x218a116c6d5109e 0x1bc3d0405980b2) (w 0xae053802a847f 0x1f1a034c13b00d1 0x34c180407180e2 0x54c0bc42418dca)) (q (w 0x54e0828107031e 0x63e09680010481 0x1cfc0c781db066d 0x30c05c80e102a6) (w 0x16c4082810b018e 0x2fc19b40e1817e 0x38407583d3018e 0x1cfc08280570216))) (q (q (w 0x2fc07080eb07ae 0x386082810b00ae 0x9a409983c30e69 0xf540a481990e6e) (w 0x36439f872d0012 0x7b405c80c3017e 0x2bfc39940d9818e 0x75c4f581828293)) (q (w 0x447c872f0706 0x1cc44ab81e502be 0x5240c680d90e66 0x2fc06180b90e5a) (w 0x4140858107018e 0x27407e40d981c2 0xb7411640e181da 0x1e6c00e818a81db))))) (q (q (q (w 0xb4c203801e81fb 0xf5404f83b30cfa 0x62c07e80a70f52 0x7e06080bd0f36) (w 0x280204fc5b10569 0x1962085c9e70422 0xf545624153954a 0x54c33a801d0dc6)) (q (w 0xc4c18682b9013e 0x54e32c85b10612 0x76a0c1c5eb0005 0x46c0f340df81be) (w 0xfe01f85468237 0x235a0c5c4b51221 0x9ec0c841db8012 0x79e25b89028323))) (q (q (w 0x1f2108c4b513f1 0x9ec025407d89f2 0x6562bf81948097 0x218a110c2e50441) (w 0x164c568422d84ba 0x3cc22b804101e2 0x1aa44c38aef10c6 0x95c22e80050ce6)) (w 0x2cfc337882d08c6 0x161618003070a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,8322211925),(2,56631627538517),(3,4612194981814827728934),(4,2040039),(6,1531277205459083284),(7,119860593524869),(8,7231862344207974834228),(9,4612122919274396909628),(10,119860593524871),(11,71335183677961896652873934),(12,119860593524883),(13,981897982155816976),(14,139102516093015),(15,1139531664218906769),(17,16979861556),(19,419248647384176214040378803629365930401798),(20,72543518999070644892762258),(21,123709353820322),(22,120411020501140),(24,14362796118),(25,139102583709781),(26,139102583947447),(28,13909408037609945940021),(29,102763675765575525170003988),(31,9335174029560946270260),(33,972878685320413319),(35,876630),(36,8855410034065838055476),(37,1878069771338424340),(42,1000371018179327175831755505717),(43,1220660),(44,9195020328),(45,1031441422388076596),(48,446468079699696563647250194224706793029698),(49,37729270622013257324699593227084712244421794840620),(50,544997684231782487),(51,227056064143447),(52,114861087508179586625478697),(54,71637304380335269904613428),(55,62129319977047),(56,732949363769258257375692136484),(57,309517049787010546424902369284),(58,136903627251764),(59,1761462),(60,117112150016204),(61,7748189985644835847037650700091454),(62,37783101327077308130410554),(63,4612172462716038299684),(65,309521583959936521408279461948),(66,1491030),(67,69217939977452939333476404),(68,16107888752),(69,1085494519158907076),(73,7821959981337051586644),(75,15238055567002373464151),(76,1032507282617142320124358205481),(78,10000425012),(79,108311694327940),(80,2150183033198864486649485104529412),(82,4612194981816908365884),(84,123709555384467),(85,123709555384530),(86,14295408692),(87,10000310324),(88,972878685320314932),(89,123709488275508),(90,117107988668468),(100,12013690932),(102,8376897635893409182714143489507372),(105,15101239492),(106,309521583996744431266636832777),(107,12684992564),(108,12281348129),(109,95119098552372),(111,117107183362100),(112,8117414157133750100020),(114,9445872500154771898583),(115,8523224525002509697087),(116,4169450606049742061616),(118,113949376025419324798459983),(119,227056064118871),(122,828760198978109492),(124,846777896961998900),(125,846774597487591476),(126,139102583701625),(127,846777896022474804),(128,92919806599220),(129,1909594969065955388),(130,12416639028),(131,12282388532),(132,12550823988),(133,4259921471263635851973442887393276610969174048),(141,9445746396615620681873),(144,102815344263220),(145,125905154768936),(146,9335034403677772824780),(147,14094789720068594458692),(148,8449455560357066211380),(149,136904768675892),(150,12282003542),(151,11363757328498919055401),(152,8560320691626237272116),(155,125905155432500),(158,309517049860838085356178350126),(160,1116994424628641845),(161,774711505958502453),(162,16980090932),(163,846777897297674292),(164,123155906691105),(165,118211795779636),(166,828760199582089268),(168,136903493566660),(169,959346993972412540),(170,1022418281489924148),(171,66498890031600237200572468),(172,68916889244808477129572404),(173,1026915284316102788),(174,1026939476591665204),(175,2064508),(176,13208377720165357707305),(177,4612194981816908365865),(178,99142764254241389726203943),(179,11953940565911115702276),(183,7859141735599918301236),(185,9335174029560744943764),(186,1121500773101920308),(187,1026922426577354792),(188,131951194325124),(189,1013430876733325364),(190,1121528813467656244),(192,1139534415213010996),(193,53332153114694),(194,114858873898860501151326246),(195,120960709206068),(197,33853944789819433645621292),(198,7969822190144624566324),(199,1013410532345020537),(200,828760196360339517),(202,1720550987905073199),(204,125906363392052),(206,8560118009300698333224),(207,16980041780),(209,828757999954968628),(210,68727597293607),(211,136905372737719),(212,139100570288180),(213,12987016787981905911895),(214,990887036851585172),(215,8080633274370245255316),(216,37783470270965980770877486),(217,102266259734690),(218,139102516609076),(219,202317723689001),(220,1112490274037334068),(221,1878069770869030957),(222,14020912673427523215380),(223,11806479219254102499369),(224,1139537705760907317),(225,62129319952471),(226,959370087072415796),(227,76171182140351087295758389),(228,4612194981814290841641),(230,990909030104334388),(231,123709756710964),(232,950360687451996212),(233,118207298977924),(234,210014908588079),(235,117110270623796),(236,1121523865061089332),(237,1892472),(238,520014602124711458047025255273600089866301),(239,1697925786579361840),(240,1153058410315055156),(241,180326148710470),(242,139098825105495),(243,277332120254960645426268094510),(244,10920963413135516311560),(245,933516806482952131245741875241),(246,1753174),(247,633900564860126741301724086324),(248,269902968640626434002379194434),(249,68727597793340),(250,175925014896672),(253,13577366650331427348521),(254,13209345994085242626116),(256,49872802159499779833765908),(257,139100570402868),(258,15237519568273341603919),(260,563016480385048629),(263,121508719468665),(264,277331515718263861816842534956),(265,7859236316688711581841),(268,1914091971288031280),(269,1720443785253085252),(270,8117540287061985345588),(271,113945870693662266026025026),(272,1860055372493676623),(273,14021056788619625930829),(274,9187564042126735638712),(275,1711436583985127484),(276,62128246087728),(277,1139537163924217958),(278,16711622696),(280,1135023666544517213),(281,1711436585126076507),(282,117661972742265),(284,68727597793372),(285,101166076813364),(286,136353871331448),(287,1035927977437438039),(290,77379554476576516424859807),(293,4612194981816908087344),(307,1585320400987480096),(308,14228578388),(311,8597155632980245651604),(316,140754200305847),(321,9298194909241214246999),(322,950363987329343654),(324,126035128835757662777286697),(332,1387141674538803220),(335,124830114099735463992213591),(340,13135613073080762146893),(341,80273342496835),(342,32039855016569794759639046),(344,188022998622275),(345,77380144799408472895103136),(347,1720443783642538031),(348,950348591616016516),(349,124804368744580),(351,8560329707622524969126),(356,4612122918174616682528),(357,8449622214436684669076),(358,12617996332616565530693),(386,15053020595190753755202),(388,923326993851793540),(390,932334193106534532),(391,4237311746518497156831415540718442522559922222),(392,13909408043656387338281),(393,986377388634980484),(395,114860939934234693262360653),(396,1711436586065436741),(397,1026937271394009175),(402,544997681345667104),(407,563009333357953084),(410,563003285574426656),(412,8043744303019680432249),(416,309518561313305554164122075180),(420,227056735150159),(422,9445746396616225054880),(429,1823994134176776196),(433,1302660),(436,1441214007192395808),(440,1585329197751713809),(500,309519165997544756919495245870),(513,1878069770868924493),(520,115456917283210310982418476),(524,1736788),(536,77380144799408473029337248),(554,15302320228),(566,1139547610023633080),(575,557138307531939158265110757538),(579,4501501001627026997318),(587,14094969864054763257903),(606,33551491928950896100589612),(623,140754200207543),(639,1751958533056086060),(657,15348082927576656674823),(672,125358352932996),(675,140754468642868),(693,544961945942671368),(697,12282118276),(707,69519949697599253408047189),(714,13134644792563807584292),(718,1711436585126035516),(721,1867876),(722,4612194985664729186352),(728,163),(744,378313914779222020),(748,1787965337157812228),(750,1031444175731146949),(751,141303351320673),(756,3547445),(760,193520556802065),(763,3350817),(767,3252519),(775,3547433),(776,508963388580306952),(777,14942340130748496445506),(778,1783483730447679532),(780,1842030525603495980),(782,8523224525002509770911),(785,15436341350),(789,80273342496875),(792,3088705),(795,3547457),(796,1657393389933207569),(799,3318085),(805,3514697),(807,32040297616812779986280454),(809,3481957),(810,1026900988382969956),(811,954843394345042004),(812,1134987379439861884),(818,1607853794636169276),(826,963850593599782998),(830,100065357119620),(831,1035890043883544624),(833,1035908187637710950),(838,3514721),(841,1008886589873487968),(849,3383655),(851,1724939137335443543),(860,66524480405536),(861,563012082741321815),(866,3481969),(867,125353319235684),(870,9187564043776003080376),(871,15385039458423552778281),(873,1884262),(876,563016480049487932),(877,9335065929974743187604),(882,108314177585284),(885,136351723847800),(890,563012082606710825),(917,67),(918,86871217586308),(978,12282019972),(993,1116972980930379896),(994,1603420021110743107),(1037,1540287703718486098),(1038,1139548160517644476),(1042,210015110283326),(1046,3416421),(1047,3383639),(1049,463922444504694792),(1050,3416445),(1052,37783433354953239219011661),(1053,4612172460519766794272),(1054,1616860993286889573),(1056,66498963579883553704525964),(1057,188022797295667),(1059,1130524467246309524),(1062,309521885785527021148983107625),(1063,3383679),(1067,3121521),(1073,1376296),(1075,9445746394413442785361),(1077,4501442454832206561312),(1080,176479804309566),(1081,37783433282875301464260644),(1085,3416405),(1091,3449173),(1097,210015110414398),(1105,1116974629257904180),(1108,262470492037476332793191841836),(1117,68727597662268),(1118,12415565864),(1121,1153060609002676412),(1130,1319008),(1131,2031736),(1132,74357793388417197140197542),(1143,208915598639164),(1144,208915598770236),(1146,16711622708),(1151,1540284404713799750),(1155,36876406926329292692013126),(1156,3449161),(1157,31133418946813199999303688),(1158,1711436585461653564),(1161,66527366463575),(1162,66526762426453),(1165,68727597678654),(1169,37783433305410893599178784),(1172,563000536660877332),(1175,945823066051981443245023969324),(1181,3514711),(1185,1080989267109322861),(1186,37783433305411993916112928),(1187,1080981565830127687),(1189,14020088513050473570349),(1194,1711436586065559605),(1195,117658348167263),(1199,125356540076101),(1208,14610298737421724516418),(1210,34156139337732942207516704),(1229,8560320698775009263749),(1234,1031445275444158597),(1235,115154353777909426801123369),(1238,3375225),(1242,8117414159882596286597),(1245,16644497528),(1246,15053034108739421585474),(1253,1711436584052031547),(1256,195720251220004),(1259,66527702065219),(1261,1603340847884836932),(1262,1603336998922854436),(1263,25636462686),(1264,25636356155),(1269,108312969494662),(1273,103912238424156),(1280,7748142940296344128765738736795692),(1281,1531292598890307652),(1284,8412688192243149996164),(1304,1711436586065690677),(1306,140754200223928),(1310,9335065929974743072916),(1315,3579091739247999860768),(1318,34156213124709237045723168),(1319,8153897781426362400800),(1324,990912328840544404),(1338,990910679573217413),(1353,972894631594926228),(1357,9076798003793396162695),(1361,139102718173394),(1371,202317723713553),(1372,1135039063399170237),(1379,136904768684215),(1380,118761551708356),(1385,9335174032860353724600),(1388,136904768659639),(1406,66527366488151),(1408,1711436584387780661),(1409,121504424468540),(1419,1720443784515035223),(1420,208915598762037),(1433,1711436585461653557),(1437,1612349146651205719),(1445,262472003526792244406432153644),(1449,1121528263174127700),(1459,1697924137312157775),(1465,563016480385065022),(1466,972878685320405128),(1470,7969952807728964501637),(1471,1477237308465479748),(1474,117661570228407),(1478,227056735281239),(1484,66527366406226),(1490,563010433473847383),(1493,11363649245956354228265),(1495,1387177408666705956),(1497,1531292599561445461),(1498,188023401308247),(1503,1711436585125765173),(1508,222108462866476),(1519,1711436586065633325),(1531,1333091880732368901),(1532,1966192),(1533,1387137825308483604),(1538,119688268305299409180672066),(1541,1835104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x218a020c4ad10c5 0x36c43140f18416 0x3ce255886281b7 0x218a105c4a910c5) (w 0x128c4314241893e 0x83610688628487 0x218a103c20710c5 0x174431405f80be)) (q (w 0x406080886280bb 0x218a123c25110c5 0x5ac431416982d2 0x5b60b6886282d7) (w 0x218a0b8c17110c5 0x64c431414f829e 0x65e0cb88628327 0x56a0cdc19b10c5))) (q (q (w 0x5fc0a1415b82fe 0x9260bf84ae8287 0x4920a0c17f0281 0xc24186831303a6) (w 0x49632c81530b62 0x54e13f81e911e1 0x11cc23b81cb0285 0xf3c116857882ff)) (q (w 0x27c1d841cb8aae 0x93605385b10572 0x20d412683e712a9 0x4942bf85630dae) (w 0x159c04c86d6849b 0x41c08281c48133 0x27cc126867d038b 0xae409281cd07ce)))) (q (q (q (w 0x93604f824d0b62 0xc2412681d30671 0x9362d8830d0626 0x8b402083d70d99) (w 0x6740468200849f 0x83402f811701d6 0x1bc434685f10036 0x6e1f8827b11de)) (q (w 0x6c08bc1d90cf9 0x8b4020830d0e5a 0xae418481510cae 0x1a4c2d88313013e) (w 0x5e412687c3049e 0xb840c1401b824a 0x6c1e786750403 0x93c34981510cae))) (q (q (w 0xae4341809f02f2 0x9343e180090b62 0x1a4c10086568037 0xf3c1eb83d50cea) (w 0x9343e180090d06 0x1f0c12a867c841b 0x9c0064251849a 0x221c0ca83850a46)) (q (w 0x1be433a884d0bd2 0x115c37986ed0c5e 0x23bc14481d30276 0xaac0bf827b0caa) (w 0x15fc00d82bb0c56 0x54432b83f10d06 0x242d8809f0572 0x9442bd85c90d26))))) (q (q (q (q (w 0x9343e18179041a 0x9343e18117024a 0x54432b400d841a 0x27c0e98675000a) (w 0x242d882b90d06 0x5e400684a70caa 0x3c006c24d0f86 0x1fa2007c019002a)) (q (w 0x2dd42b9401583e6 0x6e0b8829e8033 0x7c45184027935a 0x1ce42bf827b1176) (w 0x109c4ab81e50e82 0x1cac1da8247004e 0x1b541a486d7106a 0xb8c32740278ac2))) (q (q (w 0x132c06680d50312 0x654188829303fe 0x15fc13d80391462 0x18dc0f287410e72) (w 0x1b5c41a86e10c1e 0x9c2b086d5109e 0x1cdc00087290e56 0x1ce410f8560804f)) (q (w 0x9c39581e50e82 0xeb404d800c804f 0x9ec04c409b94ea 0x27e07981ca8133) (w 0x75a066c3930ae5 0x53c4cd40d58202 0x52a079c24108b6 0x2df400c411785a6)))) (q (q (q (w 0x2b40f7857a8033 0x9ba092c8f503c2 0x76405681d7019a 0x32409180f4829f) (w 0x53a064c8bd02ba 0x3c40ce414f8332 0x54606187a481e3 0x33606689a50491)) (q (w 0x320bcc2770531 0x16402e81930476 0x5c412082be82ff 0x41c0c883688313) (w 0x40a0c9c0d9020a 0x10456941038ca6 0xa5427e88928397 0x134409f846683a7))) (q (q (w 0x4fe13f84d10cca 0x1140d980db0339 0x3a022c19702d6 0x10cc007416b8862) (w 0x1740064197848a 0x205202cc05903b3 0x7640ce41e19632 0x68c0908207008a)) (q (w 0x22f411d820b00ae 0x62c02540458246 0x36c078404b82f2 0x25c4265859c81b7) (w 0x2c2078cc05044e 0x2dc02c40b1823e 0x5b40cd40b781d6 0x2ae2075c243040e)))))) (q (q (q (q (q (w 0x26d407d4121865a 0x35c094416d815e 0x9f406c836881af 0x4a637086370622) (w 0x5e60df80d9054d 0x166c2cc83f50315 0x67602782ac8337 0x8da0d1c2771395)) (q (w 0x4ec14486cf0736 0x9ec43941bf84f6 0x7e413e86b883b3 0x6841088bbe83cb) (w 0xf2c0568a9283df 0x31c03b4207871e 0x1eac00f870a8417 0xbe40ce82fc803f))) (q (q (w 0x4bc5d5818a833b 0x18fc0b38126825f 0x2eac35981390422 0x2efc13b81eb175e) (w 0x1b842f481a1042a 0x1b5442786d7106a 0xfcc2bf86df0c96 0x30439f412787d6)) (q (w 0x4e612084748183 0x241248ad90f3d 0xddc1be800e82cf 0x28e051800c8343) (w 0x6ca0f5c05d0479 0x16c437241b38b62 0x8f62d8830c841b 0x11fa0b7c5b102dd)))) (q (q (q (w 0x16c40ab424d8b62 0xae2d8802a82af 0x8720c7c5b1031d 0x16c4022421d8b62) (w 0x346068823c808b 0x3211ec0c50479 0x2439b403b8076 0xb94214890684a3)) (q (w 0x4e622d813884a7 0x116c0b882410921 0x23bc0f8859884af 0x215c0fd41f18afe) (w 0xc5c09741fb9296 0x1b9c30f86850b32 0x96e123801a84b3 0x15fc0ff887102f1))) (q (q (w 0x22a403e883882f3 0x4c27c81790526 0x9ec2bf81fb0b4a 0x242a009c1ff06d6) (w 0x14e086805306da 0x47c00c80b900b1 0x89c309401987a6 0x199c37e80550446)) (q (w 0x15613d86330dde 0x243f482831031 0x2e626f826880b3 0x109c1f4821900a9) (w 0x72414a82930452 0x1560ff827b0386 0x1b4a05bc111016d 0x72646b81798012))))) (q (q (q (q (w 0x82c60581ed00de 0x8b405b873c83f7 0x3345634219814e 0x2a8c10c87a70012) (w 0x20643ea841516a6 0x235c0f6800303f6 0x29c0b940cd8416 0xc066841902be)) (q (w 0x33646b820b03da 0x2de053822d016d 0x2fe2037c06f03d9 0x8b4015417383f6) (w 0x50a10cc17311ae 0xd342b78475035a 0x153401689a50bba 0x71c1e8840d075a))) (q (q (w 0x47c069802b02ce 0x86437a840d014e 0x5cc46b80cd0b22 0xac12a87a6814f) (w 0x29e05388d702e6 0x2440389470305 0x235c10587e50faa 0x50e0fd80a70fe6)) (q (w 0x10620b3c20b03d9 0x14440b24173814e 0x2f2400382a503ee 0x2c6407885ff0c26) (w 0x2adc4de85f7021e 0x23bc518894b03c6 0x18b437386430d7e 0x70c1298427171a)))) (q (q (q (w 0x1cac13d843705c2 0x5e4278857f070a 0x3340a1816702e6 0x19fc02a400791ae) (w 0x29c0e4841903fe 0x235c0048007019a 0x1e10581ed0e56 0x2fe202ac2790e51)) (q (w 0xacc0cb4007800e 0x29e1e8840d089a 0x12dc25c86a713bd 0x7a4149818a819b) (w 0x28c418c8195104a 0x18dc30788350dfe 0xef433b866f1276 0x15fc13d82e11066))) (q (q (w 0x13ec172848681e3 0xf5405b410f8852 0x1ca205bc41911ae 0x235c003804115b2) (w 0x2de05b872f016e 0x187c1f5884f1401 0x1fc5d581d9099e 0x82c0f684230e56)) (q (w 0x1fe09d857f04f6 0x23fc1a082890cdd 0x4fc03f853b042a 0x82c0f6872b08ae) (w 0x13ec27e857f04f6 0x9640408bfa80ff 0x25c40f782110bb2 0x166c2cc831707d6))))))) (q (q (q (q (q (q (w 0x20bc2f488350d0a 0x13c02886770cde 0x1c28580f1077a 0x15fc13d84230e56) (w 0x2e9403f84fb09fa 0x14610581ed05c2 0x1fe46b80090c45 0x14c3d58415003d)) (q (w 0x2fc10581ed0846 0x2dc03f80cd00a2 0x7e10581ed0846 0x1ca203fc25111ad) (w 0x235c00385c30172 0x20402887408103 0x106400f807f019a 0x82c0f680b70846))) (q (q (w 0x14621c8060803f 0x1ca42e48119014d 0x235c00385c90172 0x7e20c801f1816) (w 0x82c0f682010391 0x93c6054061803e 0x1fe00388d700c2 0xdec007842f00a9)) (q (w 0x23542268453069a 0xf5c00385c907ce 0x1560308c0b11ae 0x672040c2790f45) (w 0x24245da881b10ce 0x1b9c376808f105e 0x43c477892911aa 0x1c2e483850afe)))) (q (q (q (w 0xf5c00f800304f6 0xb840308c0b11ae 0x1fc0e4820b03da 0x1c2e4808100aa) (w 0x1e46b80611816 0x7e27b84250b75 0x4a02ac55d04ad 0x1cac13d88ef0876)) (q (w 0x15fc00f86d7106a 0x1c2b386d5109e 0x7e115880a8027 0x25a030c3eb0355) (w 0x1344478407f82e2 0x6942b5408184fe 0x1b54427857f03aa 0x1fba04bc0070aca))) (q (q (w 0x1ec2053c4b7162e 0x3f43d540b78562 0x213c5a580628173 0x78c02840638afe) (w 0xb844898b990db2 0x158436f864b0002 0xc842ce4051800e 0x3361b283f305f2)) (q (w 0x41108bb503e1 0x1b5441786d7106a 0x3c613d80070ac2 0x13c2f7809709fd) (w 0x85c01285d1012a 0x1b5c11782370d9e 0x1b842f4813b175e 0x68a012c0070ac6))))) (q (q (q (q (w 0x158c36b8835024e 0xc8c0314095800e 0x23c445d81950526 0x1e62041c84f0106) (w 0x6f204bc7cd0312 0x1b5c41a86e10bd2 0xc6426789da81fb 0x1b5c07e804a821f)) (q (w 0x32025c6e10bd2 0x17a40df40cf819e 0x1c2b186e10dae 0x49e1a98b8481fb) (w 0x62446c85071709 0x9042ae817100aa 0x30c04d413b88b6 0x26e1238171050a))) (q (q (w 0x26c3cf80810105 0xe445d829107ce 0x1b541e9872b04f6 0x20d40f086e10c6e) (w 0x7460585630dae 0x740af800702ce 0x8d201cc00702ce 0xed401c809b84d2)) (q (w 0xe600381670002 0x250a09fc1c102bd 0x9ec0f984c508aa 0x740af80070a16) (w 0x50e01c800702ce 0x1b5c41a8b33027d 0x1f3400381670ac6 0x59c00080390286)))) (q (q (q (w 0x1e41264039800e 0x62410685010116 0x1e61e980f300aa 0x1e4045c3630e51) (w 0x1e601c80f31816 0x464122834d002d 0x7cc01383e70986 0x2e43d3827b1176)) (q (w 0x742e583d3076a 0x1e409d80070abe 0xe422d8241076a 0x15200bc1671816) (w 0x117411a8097024e 0x401c8017000e 0x1b4c0b383b5000e 0x90403f808a802f))) (q (q (w 0x5c2b286d501e6 0x9e003816708fa 0x9ec0408b330105 0x108c12d879f0172) (w 0x1b541da872b004e 0x20d40f086e10c6e 0x11f400b85650dae 0x9e0038167003a)) (q (w 0x20d412d8b010f31 0x108c01386d70daa 0x1c2b2847d002e 0xd405c403983da) (w 0x1c013803902be 0x108c48a8006804f 0x9e10580268073 0x1cac02840558da6)))))) (q (q (q (q (q (w 0x13445da88a880a3 0x28c44f080510442 0xadc18b827b00aa 0x20bc427868d03c2) (w 0x1b5c36a86df106a 0x7439584230aca 0x3c2028c57f000e 0x1cac02880170f46)) (q (w 0x1a028c0070172 0x91c00c407995fa 0x14402a80791816 0x1c11a801983da) (w 0x2bf401c87ce80a3 0x9e00c8007004e 0x43e8872b01e1 0x640038027002e))) (q (q (w 0x57c01a8050802f 0x82c0f68019002e 0x1cc400e8740802f 0x2e200cc20b000e) (w 0x4ba013c0070416 0xa4c1f5807d1086 0x108c45d81f3062e 0xadc2bf8b73162e)) (q (w 0x17a400380170e56 0x20bc36b88350dc2 0x1b7c34686d5109e 0x158c3cd803584f6) (w 0x9e00380270416 0x9c01cc02b1815 0x1c00b855f0282 0x82c11a8006804f)))) (q (q (q (w 0x2fc00c4027804e 0x82c3e48019804e 0x9c105803280a3 0xce10587e900a2) (w 0x85c5fb804f0ba1 0x62c09781f902a6 0x7cc04a83f30096 0x5c39581951176)) (q (w 0x183c31b827b000e 0x1b5c41a86e10bd2 0xe6422e86d5109e 0x13e01980070ad2) (w 0x1f7403484d10049 0x1b5c4168835009e 0x1c00b83990ad2 0xcc13d820b0fc2))) (q (q (w 0x9410487c8804b 0x302c019820b000e 0x9ec0098324804b 0x1f840138007002e) (w 0x941058c0b0066 0x34c169812c8027 0x1c04c8016804b 0x13c01287dc809f)) (q (w 0x9c009803307a6 0x7f403840258416 0xf41ad80730c02 0x23c048839b0a72) (w 0x4d40fc8153030a 0x540cd804b025e 0x183c2bf80fd0b22 0x1a8c36b88350bd2))))) (q (q (q (q (w 0x1ec14986df0c96 0xfd43708637032a 0x1f2413d88bb07da 0x158c36a884f0e56) (w 0x10dc3f08033002e 0x82c00380250026 0x7fc0ef83e8807b 0x65403d8293007a)) (q (w 0x1b8436a8637109e 0x22ec2b183ed07ea 0x9ec01287c9002a 0x5c3958013086e) (w 0x164410587e1000e 0x84c00740138066 0xb42ee4015835e 0x158c01a8c0a804b))) (q (q (w 0xb600c80070026 0x34c00382d3031d 0xf4c04c802708aa 0x5c00c8007005a) (w 0x2cec5da84bc802f 0x5c13480268033 0x1e00380130002 0x1c0af8415030d)) (q (w 0x2b4064823c8027 0x5e00381170796 0x4c0af801d03d9 0x10dc2e78546804f) (w 0x1c0a2881c805b 0xcc0a2806c8067 0xf540924035800e 0x1ea201ec0070b86)))) (q (q (q (w 0xf6003803d033e 0x53a016c007005a 0x1e9a025c00707aa 0xb4004804b047e) (w 0xd2016c1ed007a 0x102c51e86db108e 0x2b40168c0b07a6 0x57c0098027000e)) (q (w 0x9e00385468027 0x3c00683e11535 0x61c08b81b90476 0x2b445e80170796) (w 0x1c10380070246 0x5e0038044801f 0xb600388bd0055 0x11da01ac0ed03cd))) (q (q (w 0x164412081390242 0xf600381230026 0xadc1f580ef03cd 0x2c5c18b844104ce) (w 0x213c36b88350846 0x15fc36f868d0daa 0x33401080a0808b 0x18417082fd16fe)) (q (w 0x1e9c3d0836b040a 0x9c400b87a3007a 0x75c07f81551816 0x117405688bd005a) (w 0x1b5409180130732 0x1a3432586d7106a 0x7b439580070dbe 0x342007c565001e)))))))) (q (q (q (q (q (q (q (w 0xf2c39480250196 0x7b4056814b022e 0x5e0f680c7000e 0x1c2a010c00700b5) (w 0x269401083e70be2 0x1b7c346836301c6 0x8660587290aca 0x3fc0e880f70399)) (q (w 0x4dc06f82d30022 0x2b4394802106c6 0x6842254011800e 0xee4420841b00d6) (w 0x15441c180d7017a 0x2a4169817b02ae 0xb2c08f80d3081a 0x1c0e783d3015a))) (q (q (w 0x159436a882f0022 0x83c10e4011802e 0xfac0c980348043 0x19c45d831707ce) (w 0x15fc58b82b70846 0x20d437086370732 0x1a3436a884f0dae 0x9c405685650dbe)) (q (w 0x302c0098007038a 0x5c008800f0e56 0x7141e98020801f 0x4c008800f000e) (w 0x1c059879a801f 0x1ea40cc86ea8023 0x4aa007c007001e 0x4c40454017800e)))) (q (q (q (w 0x1c00788f5094e 0x4942ef80128043 0x1c010800f07aa 0x1c00788f50072) (w 0x4c025800e8027 0x4e00388bc801f 0x234057809d0075 0x3c11a4021800e)) (q (w 0x1e62012c085076a 0x943d440358002 0xe60078418804b 0x7b401c82010f41) (w 0x9425380090256 0x6340064039800e 0x1c02b811d0086 0xe601c87a6801b))) (q (q (w 0x6a402b81110051 0x1d40a4403b800e 0x2ec01d8007086e 0x142c01288f5079e) (w 0x28d201dc0070072 0x23d428584370b9a 0x15c014403d800e 0x142c01180070352)) (q (w 0x9405d83cf11ea 0x21a011c0070072 0x844918271018a 0x13d427981b110f6) (w 0x111452689750d0e 0x1e54011815f0462 0x3c47a87a30f32 0x7fc00487a106d6))))) (q (q (q (q (w 0x1c01c8025013e 0x8401d803c8043 0x1e840378039004a 0x8601c80250012) (w 0x892011c00303d9 0x1c07a402587ae 0xe600380f88053 0x2b201dc00701f5)) (q (w 0x1c04e403d800e 0x13e00380b48097 0x422028c007020d 0x1c0a24055800e) (w 0x18600388a280b7 0x23d2033c007028d 0x1c0a64069800e 0x1b6003815880d7))) (q (q (w 0x5ba037c00702b9 0x1c0ba4073800e 0x1e6003817680eb 0x67a03ec0070331) (w 0x1c01f407f800e 0x20600381d0807f 0x6d2042c00703ad 0x1c0c04087800e)) (q (w 0x23600381048117 0x15a024c0070091 0x1c1014057800e 0x246003817c811f) (w 0x38204ac0070201 0x1c06c4097800e 0x276003821c8133 0x5fa04fc0070249)))) (q (q (q (w 0x1c05840a1800e 0x2b600381928153 0x352057c00701b5 0x1c0b640b1800e) (w 0x24604880c0800f 0x8d43d480690049 0x1e743d3800f00ee 0x1540d940258042)) (q (w 0xf340f580a880ab 0x184438540b38026 0x142c0548049009a 0x1e6c012806907ae) (w 0x8d43d480090f42 0x843ce800f00ee 0x1f40a8400f8e52 0x1054036400f801e))) (q (q (w 0xa2010c00f00b6 0x57a012c04f012a 0x100c03d4027804e 0x57a014c87b1766) (w 0x12c051404980fe 0x13600787348097 0x9c403a804b0071 0x15fc43589450522)) (q (w 0xf4504404b80a2 0x241248016809f 0x2bc02a807280db 0x2e202ac24301d6) (w 0x1d60af83b500fe 0x57c03a807f0f51 0xc5c00c407782ce 0x6ec41786a30d1a)))))) (q (q (q (q (q (w 0x1b5436f8293106a 0x115c2b0891b0dae 0x1e9200cc57f0846 0x158203dc0c30162) (w 0x1c2c0868045808a 0x4c3d0805500be 0x11604c804480ab 0x1ec3d3405580aa)) (q (w 0x11401a405580aa 0xd63958afd00aa 0x1f5c1c283f1148d 0x1ea404c842300f6) (w 0xd60b38077006a 0xd4116808702bd 0x72c2a2808e808b 0x8b4022815f0faa))) (q (q (w 0x59c1da80350046 0x3c012804e808b 0x8b42bc85430a8a 0x27a012c3d50082) (w 0xd40128b530b9a 0x961cc80450b22 0x1e7a020c0990095 0x104025c00f0b0e)) (q (w 0x10641f880090846 0x940b3822d0083 0x56a012c035008a 0xcc01d800709c2) (w 0x105401085490aa2 0x1cfc088800f00b6 0x740018061102e 0xe0c527401d82ce)))) (q (q (q (w 0x57a010c3b31592 0x1f5a00ec025003a 0x59c001801d00ea 0xadc0f2810a803b) (w 0x1a3418b86d5109e 0x1b5c41a857f0dbe 0x18a019c4230aca 0x2643cf801917be)) (q (w 0xadc4f083170066 0x20d4427868d014e 0x159436b86d50dbe 0x1cac2bf81670846) (w 0x3744204019801e 0xf9c1d98a59017e 0xb240058037005e 0x214035819102b6))) (q (q (w 0x1ea40288099011a 0xe640b3801900c2 0x2e00e8025001e 0x213c05b80a70065) (w 0x59c2b286d5105e 0x6404c82348033 0x2c46b8167076a 0x1c2a005c025003a)) (q (w 0x363d0800d00a6 0x21406189eb0041 0xf4037800d0132 0x1a4007800907aa) (w 0x2c01281670846 0xed40118418801b 0x12c04c83348033 0x108c00c841907e2))))) (q (q (q (q (w 0x34005800902ce 0x3605c87a88017 0x2c28585cf004d 0x19400d801e8033) (w 0x33a00dc3b5048e 0x1cbc0898097000e 0xf9c00d832504e2 0x1a341b884410e1e)) (q (w 0x2642b486d50dbe 0x3402880190fae 0x59c21183b50006 0x8cc0ee400d8016) (w 0x20d4427868d121a 0x1b5c36a86df16ce 0x1cac2bf84230ad2 0x18743fc4019898a))) (q (q (w 0x144032873500e6 0x108c400879f00f2 0x39c404401b801e 0xe413880a5065e) (w 0x91c039803d02d2 0x131400c87a900a2 0x2c0b384230036 0x18c4056401b801a)) (q (w 0x3c400879f0ac2 0x640ed8808803b 0xe64211801d02c6 0x3400581670036) (w 0x3c18d88008037 0x1ea404c883a803b 0x7426280190fae 0x59c211800d0036)))) (q (q (q (w 0xfc02c400d8016 0x2c2858167076a 0x27a00cc00f001a 0x16442e6800d07aa) (w 0x66005850b0032 0x342af80230125 0x640b383b50016 0x2c03480408017)) (q (w 0x302c0b3800d0032 0x168a006c02d0017 0x22c0f64019801e 0x644581401b82be) (w 0x1441e9808d013a 0x2c1cc801b0022 0x171c072816a8023 0xf3402d811f1186))) (q (q (w 0x57c00580890b8e 0x10dc014401b83da 0xc411a401d8016 0x11c00e86d6803f) (w 0x762b186d5109e 0xaa410d8a030609 0xa54149861912be 0x20b443d8799003a)) (q (w 0x15fc36b883517be 0x158c36a884f008e 0x4439580c7001e 0x4400f80190036) (w 0x6e059800a8023 0x6c00b80a10151 0x5e0058013079a 0x205a00dc0910015))))))) (q (q (q (q (q (w 0x3c00b801b00da 0x2a008c01103da 0xc3c49740178056 0x10dc08781d3176a) (w 0x2f7c008800b0002 0x4200dc0190afe 0x1c2a0401d80ea 0x20c20d82710896)) (q (w 0x3b42a8801b0822 0x18dc069840d0156 0x213c417882d0dc2 0x20d42bf8bdf0daa) (w 0xf4c00c85630dae 0x3c008803d0016 0x2c39487a30232 0x5c395801d011a))) (q (q (w 0x4400083b50136 0x1c4dd87a9000f 0x1cbc0028736800f 0x17241e8809e802f) (w 0x1e8200dc00b000e 0x6400d8419000a 0x1600380090022 0x1400381a70015)) (q (w 0x3c3cf400597f2 0x4603a8166800f 0x59c000800d0f99 0x46c00a4001801e) (w 0x1ca408a86390e16 0xf9c13886c5007a 0x158c11c81f30dba 0x2c3cf8943046a)))) (q (q (q (w 0x142c2e58167076a 0x157c0088591000a 0xb3428c400d801e 0x14dc09e8825053a) (w 0x16544e8846713ba 0x44262857f092e 0x19a00ac00502ce 0x213c36280150266)) (q (w 0x1b74138882d105e 0x158c0f986d70daa 0x4262823913ae 0x340088005048e) (w 0x4cc04680668003 0x87c30a85ff00e2 0x9d40fa87c5036e 0x183c41686c504e2))) (q (q (w 0x1b7409486b90c6e 0x159c0ff86e10dae 0x1400680990002 0x3c008859102ce) (w 0x59c35d80048003 0x9c40818594801b 0x20415e80390266 0xf405583b30aa2)) (q (w 0x2c1e88005081a 0x5600087a88023 0x1a4236801102bd 0x46003800b002a) (w 0x269c0b083190279 0x20f407481630496 0x1e8c3d084f108ae 0x10c02e86c68033))))) (q (q (w 0xf5c02b811f0152 0x3e00780130016 0x2a402e8363002d 0x4c0b3800b07ae) (w 0x54008800f0012 0x7fc3ca80188017 0x1e6400184c50afe 0x1c00281670022)) (q (w 0xe00a80090016 0x446b4005817e 0x3402480028003 0x4004804d0e6e) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h75 h76 h78 h96 h100 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4145,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1201,(R u78 Z2359 78),Z3505⟩,⟨(R u1 Z414 1),(R u78 Z1532 78),(R (R Z2615 u52 52) u59 59),Z3752⟩,⟨(R u78 Z722 78),(R u37 Z1873 37),Z2838,Z3886⟩,⟨Z990,(R Z2058 u100 100),(R u57 Z3111 57),Z4037⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2387,Z3564⟩,⟨Z495,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2678,Z3782⟩,⟨(R u76 Z821 76),(R u37 Z1911 37),Z2893,(R Z3961 u15 15)⟩,⟨(R u21 Z1046 21),(R (R Z2141 u44 44) u58 58),(R (R Z3184 u58 58) u64 64),(R Z4058 u27 27)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1339 u122 122),(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨(R u76 (R u75 Z545 75) 76),(R u36 Z1724 36),(R u101 (R u85 Z2746 85) 101),Z3827⟩,⟨Z903,(R u37 Z1970 37),(R u121 Z2936 121),(R Z3979 u15 15)⟩,⟨(R u85 Z1103 85),(R u75 Z2211 75),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4097⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1449 21),Z2551,Z3707⟩,⟨(R u76 (R u75 Z600 75) 76),(R u36 Z1773 36),Z2794,Z3864⟩,⟨Z943,(R u36 Z2017 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4013⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3331,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4151,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1218,Z2366,Z3510⟩,⟨(R u65 Z449 65),Z1544,Z2630,Z3760⟩,⟨Z774,(R u101 Z1890 101),(R Z2856 u127 127),Z3901⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2074 57),(R u121 Z3137 121),Z4042⟩⟩,⟨⟨(R u65 Z64 65),Z1294,(R u63 Z2399 63),Z3570⟩,⟨(R u76 Z499 76),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2686,Z3789⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),Z2907,(R (R Z3965 u15 15) u27 27)⟩,⟨(R u85 Z1060 85),Z2158,Z3193,(R Z4062 u27 27)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1389,Z2482,Z3656⟩,⟨(R u75 Z550 75),Z1729,Z2766,Z3831⟩,⟨Z922,Z1983,(R u121 Z2940 121),(R Z3986 u27 27)⟩,⟨(R u85 Z1108 85),Z2252,Z3307,Z4114⟩⟩,⟨⟨(R u78 Z290 78),(R u85 Z1484 85),(R (R Z2565 u52 52) u58 58),Z3713⟩,⟨(R u76 Z611 76),Z1791,Z2802,Z3874⟩,⟨Z967,Z2025,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4020⟩,⟨(R u85 Z1167 85),Z2330,Z3339,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1232 u96 96),(R u78 Z2371 78),Z3517⟩,⟨Z479,Z1553,Z2642,Z3764⟩,⟨(R u78 (R u76 Z804 76) 78),(R u101 Z1896 101),Z2875,Z3908⟩,⟨Z1024,(R u121 Z2096 121),Z3158,Z4047⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1311 u28 28) u58 58),Z2413,Z3616⟩,⟨(R u78 Z503 78),(R u37 (R u1 Z1677 1) 37),(R Z2697 u100 100),Z3814⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R u57 Z2923 57),(R Z3971 u15 15)⟩,⟨(R u85 Z1069 85),(R Z2168 u122 122),(R Z3207 u122 122),Z4085⟩⟩,⟨⟨(R u36 Z157 36),(R u76 Z1428 76),Z2486,Z3663⟩,⟨(R u75 Z556 75),Z1757,Z2771,Z3840⟩,⟨Z926,(R u101 Z1995 101),(R u121 Z2944 121),Z3998⟩,⟨Z1129,Z2261,Z3317,Z4118⟩⟩,⟨⟨Z335,Z1500,Z2586,Z3719⟩,⟨(R u78 Z648 78),(R u36 Z1819 36),(R u63 Z2811 63),Z3878⟩,⟨Z971,Z2031,Z3097,Z4025⟩,⟨Z1180,Z2341,Z3415,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4163,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1254 57),Z2376,Z3525⟩,⟨(R u76 Z488 76),Z1596,Z2646,Z3775⟩,⟨(R u76 Z810 76),(R u37 Z1906 37),(R (R Z2885 u52 52) u64 64),Z3913⟩,⟨Z1039,Z2117,(R (R Z3180 u58 58) u64 64),(R Z4054 u27 27)⟩⟩,⟨⟨Z87,Z1319,Z2437,Z3620⟩,⟨(R u76 (R u75 Z541 75) 76),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z3823⟩,⟨Z897,(R u37 Z1959 37),(R u57 Z2927 57),(R Z3975 u15 15)⟩,⟨(R u21 Z1080 21),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u63 Z3231 63),Z4089⟩⟩,⟨⟨(R u76 Z175 76),Z1435,Z2511,Z3670⟩,⟨(R u76 (R u75 Z595 75) 76),(R Z1761 u100 100),Z2790,Z3860⟩,⟨Z930,(R u101 Z2000 101),(R u121 Z3029 121),Z4007⟩,⟨(R u21 Z1140 21),(R Z2270 u100 100),Z3322,Z4122⟩⟩,⟨⟨Z403,(R u32 Z1511 32),(R Z2592 u122 122),Z3742⟩,⟨(R u78 Z718 78),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u63 Z2815 63),Z3882⟩,⟨Z982,Z2047,(R Z3102 u122 122),Z4030⟩,⟨(R u32 Z1193 32),(R Z2353 u14 14),Z3495,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4146,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z1202 32),Z2361,Z3506⟩,⟨(R u75 (R u65 Z434 65) 75),Z1533,(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨(R u78 Z723 78),(R u37 Z1879 37),Z2839,(R Z3897 u15 15)⟩,⟨Z992,Z2064,(R u57 Z3112 57),Z4039⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1274 121),(R u63 Z2388 63),Z3566⟩,⟨(R u78 (R u76 Z496 76) 78),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2680,Z3784⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),Z2897,(R Z3962 u15 15)⟩,⟨(R u21 Z1052 21),(R (R Z2143 u44 44) u58 58),Z3186,(R Z4059 u27 27)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R Z1340 u122 122),(R (R Z2460 u44 44) u64 64),Z3652⟩,⟨(R u76 (R u75 Z546 75) 76),(R u36 Z1726 36),Z2753,Z3828⟩,⟨Z906,(R u37 Z1971 37),(R u121 Z2937 121),Z3982⟩,⟨(R u85 Z1104 85),(R u75 Z2214 75),Z3301,Z4098⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1458 21),Z2560,Z3708⟩,⟨(R u76 (R u75 Z601 75) 76),(R u36 Z1774 36),Z2796,Z3866⟩,⟨Z946,Z2019,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4014⟩,⟨(R u85 Z1158 85),(R u101 Z2310 101),Z3333,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1221,Z2367,Z3512⟩,⟨(R u65 Z450 65),(R u78 Z1545 78),Z2636,Z3761⟩,⟨Z777,(R u101 Z1891 101),Z2859,(R Z3902 u27 27)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2076 57),(R u121 Z3138 121),Z4043⟩⟩,⟨⟨(R u65 Z65 65),Z1296,(R Z2404 u15 15),Z3613⟩,⟨(R u76 Z500 76),Z1659,Z2688,Z3792⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),Z2908,(R Z3967 u15 15)⟩,⟨(R u85 Z1062 85),(R Z2164 u122 122),Z3200,(R Z4063 u27 27)⟩⟩,⟨⟨(R u65 Z130 65),Z1422,Z2483,Z3658⟩,⟨(R u75 Z551 75),Z1732,Z2767,Z3832⟩,⟨Z923,(R u101 Z1985 101),(R u121 Z2941 121),Z3991⟩,⟨(R u85 Z1109 85),(R u76 Z2253 76),(R (R Z3312 u96 96) u127 127),Z4115⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1488 85),(R (R Z2567 u52 52) u58 58),Z3715⟩,⟨(R u76 Z617 76),Z1808,Z2803,Z3875⟩,⟨Z968,(R u36 Z2028 36),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4021⟩,⟨(R u85 Z1168 85),Z2332,Z3341,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1235,(R u78 Z2373 78),Z3519⟩,⟨(R (R Z480 u12 12) u14 14),(R u63 (R u32 Z1557 32) 63),Z2643,Z3769⟩,⟨(R u78 Z805 78),(R u101 Z1898 101),(R (R Z2880 u52 52) u64 64),Z3909⟩,⟨Z1031,(R u121 Z2100 121),Z3166,Z4048⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1312 u28 28) u58 58),Z2417,Z3617⟩,⟨(R u78 Z504 78),(R u37 (R u1 Z1678 1) 37),(R Z2698 u100 100),Z3816⟩,⟨Z883,(R u101 Z1941 101),(R u57 Z2924 57),(R Z3972 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2169 u122 122),(R Z3209 u122 122),Z4086⟩⟩,⟨⟨(R u36 Z160 36),Z1429,Z2487,Z3665⟩,⟨(R u75 Z564 75),Z1758,Z2776,Z3854⟩,⟨Z927,(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122),Z4000⟩,⟨(R u21 Z1130 21),(R u76 Z2262 76),Z3318,Z4119⟩⟩,⟨⟨Z400,(R u32 Z1501 32),(R Z2588 u122 122),Z3721⟩,⟨(R Z670 u69 69),(R u36 Z1822 36),Z2812,Z3879⟩,⟨Z972,Z2035,(R Z3099 u122 122),Z4026⟩,⟨Z1182,Z2343,Z3420,Z4137⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1256 u27 27),Z2382,Z3557⟩,⟨(R u76 Z489 76),(R (R Z1603 u96 96) u127 127),Z2674,Z3776⟩,⟨Z812,(R u37 Z1907 37),Z2887,Z3914⟩,⟨Z1040,Z2135,(R (R Z3181 u58 58) u64 64),(R Z4055 u27 27)⟩⟩,⟨⟨Z88,(R Z1336 u122 122),Z2439,Z3632⟩,⟨(R u76 (R u75 Z542 75) 76),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z3824⟩,⟨Z898,(R u37 Z1960 37),(R u57 Z2928 57),(R Z3976 u15 15)⟩,⟨(R u21 Z1081 21),(R (R (R Z2194 u11 11) u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4090⟩⟩,⟨⟨(R u76 Z178 76),(R u76 Z1436 76),(R u121 Z2516 121),Z3680⟩,⟨(R u76 (R u75 Z597 75) 76),Z1765,Z2791,Z3861⟩,⟨Z932,Z2009,(R u121 Z3039 121),Z4008⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3325,Z4124⟩⟩,⟨⟨Z404,(R u32 Z1513 32),(R Z2593 u122 122),Z3746⟩,⟨(R u78 Z719 78),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u63 Z2823 63),Z3883⟩,⟨Z983,Z2051,(R Z3104 u122 122),Z4031⟩,⟨Z1195,(R Z2354 u14 14),Z3496,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1214,(R u78 Z2362 78),Z3508⟩,⟨(R u75 (R u65 Z446 65) 75),(R u78 Z1536 78),(R (R Z2618 u52 52) u59 59),Z3758⟩,⟨Z754,(R u37 (R Z1888 u5 5) 37),Z2842,Z3899⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2067 57),(R u63 (R u57 Z3117 57) 63),Z4040⟩⟩,⟨⟨(R u1 Z44 1),Z1282,(R u63 Z2390 63),Z3568⟩,⟨(R u78 (R u76 Z497 76) 78),(R (R u32 Z1630 32) u64 64),Z2682,Z3786⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z2900,(R Z3963 u15 15)⟩,⟨(R u21 Z1057 21),Z2145,Z3187,(R Z4060 u27 27)⟩⟩,⟨⟨(R u65 Z117 65),(R u75 Z1375 75),(R (R Z2461 u44 44) u64 64),Z3653⟩,⟨(R u76 (R u75 Z547 75) 76),(R u36 Z1727 36),Z2764,Z3829⟩,⟨Z908,(R u37 Z1972 37),(R u121 Z2938 121),Z3984⟩,⟨(R u85 Z1106 85),Z2217,Z3302,Z4099⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1481 85),(R (R Z2562 u52 52) u58 58),Z3710⟩,⟨(R u76 Z603 76),Z1782,Z2797,Z3868⟩,⟨(R Z957 u27 27),(R u36 Z2022 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4017⟩,⟨(R u85 Z1159 85),(R u101 Z2320 101),Z3335,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1227,(R u78 Z2368 78),Z3514⟩,⟨Z459,(R u78 Z1546 78),Z2639,Z3762⟩,⟨(R u32 Z797 32),(R u101 Z1894 101),Z2862,Z3905⟩,⟨Z1017,(R u57 Z2080 57),(R u121 Z3150 121),Z4044⟩⟩,⟨⟨(R u65 Z66 65),Z1305,Z2409,Z3614⟩,⟨(R u76 Z501 76),(R u37 (R u1 Z1666 1) 37),Z2691,Z3810⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),Z2909,(R Z3968 u15 15)⟩,⟨(R u85 Z1066 85),(R Z2166 u122 122),(R Z3205 u122 122),Z4082⟩⟩,⟨⟨Z141,(R u76 Z1423 76),Z2484,Z3660⟩,⟨(R u75 Z554 75),Z1737,Z2768,Z3833⟩,⟨Z924,(R u101 Z1986 101),(R u121 Z2942 121),Z3992⟩,⟨(R u85 Z1111 85),(R u76 Z2256 76),(R (R Z3314 u96 96) u127 127),Z4116⟩⟩,⟨⟨Z333,(R u85 Z1490 85),Z2579,Z3716⟩,⟨(R u78 Z645 78),Z1811,Z2804,Z3876⟩,⟨Z969,(R u36 Z2029 36),Z3088,Z4023⟩,⟨(R u85 Z1170 85),Z2335,Z3352,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1242 57),(R u78 Z2374 78),Z3521⟩,⟨(R (R Z481 u12 12) u14 14),(R u63 (R u32 Z1562 32) 63),Z2644,Z3773⟩,⟨(R u78 Z807 78),(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u52 52) u64 64),Z3910⟩,⟨Z1036,(R u121 Z2102 121),Z3178,(R Z4051 u27 27)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1313 u58 58),(R Z2434 u127 127),Z3618⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨Z894,Z1957,(R u57 Z2925 57),(R Z3973 u15 15)⟩,⟨Z1076,Z2170,(R Z3210 u122 122),Z4087⟩⟩,⟨⟨(R Z162 u12 12),(R u76 Z1430 76),Z2488,Z3666⟩,⟨(R u76 (R u75 Z592 75) 76),(R Z1759 u100 100),Z2777,Z3858⟩,⟨Z928,(R u101 Z1997 101),(R u121 Z3027 121),Z4002⟩,⟨(R u21 Z1131 21),(R u76 Z2265 76),Z3319,Z4120⟩⟩,⟨⟨Z401,(R u32 Z1504 32),(R Z2589 u122 122),Z3722⟩,⟨(R u78 Z713 78),(R u36 Z1825 36),Z2813,Z3880⟩,⟨Z980,Z2045,(R Z3100 u122 122),Z4027⟩,⟨(R u32 Z1187 32),Z2346,Z3469,Z4138⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1265 121),Z2383,Z3560⟩,⟨(R u78 Z491 78),(R u32 Z1608 32),Z2675,Z3778⟩,⟨(R u78 (R u76 Z814 76) 78),(R u37 Z1908 37),Z2888,Z3915⟩,⟨Z1041,(R (R Z2138 u44 44) u58 58),(R Z3182 u64 64),(R Z4056 u27 27)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1337 u122 122),Z2444,Z3635⟩,⟨(R u76 (R u75 Z543 75) 76),Z1712,(R u101 (R u85 Z2736 85) 101),Z3825⟩,⟨Z899,(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3977 u15 15)⟩,⟨(R u21 Z1083 21),(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4093⟩⟩,⟨⟨(R u76 Z181 76),(R u76 Z1440 76),Z2541,Z3690⟩,⟨(R u76 (R u75 Z598 75) 76),(R u36 Z1770 36),Z2792,Z3862⟩,⟨Z936,Z2011,(R u121 Z3040 121),Z4010⟩,⟨(R u21 Z1144 21),(R u37 Z2284 37),Z3327,Z4125⟩⟩,⟨⟨Z405,(R u32 Z1515 32),Z2594,Z3747⟩,⟨(R u78 Z720 78),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u63 Z2824 63),Z3884⟩,⟨Z985,Z2052,Z3105,Z4032⟩,⟨(R u32 Z1199 32),Z2356,Z3500,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4150,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1215,(R u78 Z2365 78),Z3509⟩,⟨(R u75 (R u65 Z447 65) 75),(R u78 Z1543 78),(R (R Z2619 u52 52) u59 59),Z3759⟩,⟨(R u75 Z761 75),(R u101 Z1889 101),Z2851,Z3900⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2070 57),(R u63 (R u57 Z3118 57) 63),Z4041⟩⟩,⟨⟨(R u1 Z45 1),Z1288,(R u63 Z2394 63),Z3569⟩,⟨(R u78 (R u76 Z498 76) 78),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2684,Z3787⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z2906,(R Z3964 u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2152,Z3188,(R Z4061 u27 27)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u75 Z1381 75),Z2477,Z3654⟩,⟨(R u76 (R u75 Z548 75) 76),(R u36 Z1728 36),Z2765,Z3830⟩,⟨Z920,(R u37 Z1974 37),(R u121 Z2939 121),(R Z3985 u27 27)⟩,⟨(R u85 Z1107 85),Z2250,Z3304,Z4100⟩⟩,⟨⟨Z289,(R u85 Z1482 85),(R (R Z2563 u52 52) u58 58),Z3712⟩,⟨(R u76 Z610 76),Z1785,Z2798,Z3873⟩,⟨(R Z962 u27 27),(R u36 Z2023 36),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4018 u27 27)⟩,⟨(R u85 Z1166 85),Z2329,Z3337,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4155,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1230 u96 96),(R u78 Z2370 78),Z3515⟩,⟨Z469,(R Z1548 u96 96),Z2641,Z3763⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 Z1895 101),Z2863,Z3907⟩,⟨Z1020,(R u121 Z2093 121),(R Z3155 u127 127),Z4046⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1310 u28 28) u58 58),Z2412,Z3615⟩,⟨(R u78 Z502 78),(R u37 (R u1 Z1672 1) 37),(R Z2696 u100 100),Z3811⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),Z2910,(R Z3970 u15 15)⟩,⟨(R u85 Z1068 85),(R Z2167 u122 122),(R Z3206 u122 122),Z4084⟩⟩,⟨⟨(R u36 Z151 36),Z1424,Z2485,Z3661⟩,⟨(R u75 Z555 75),Z1755,Z2770,Z3835⟩,⟨Z925,(R u101 Z1987 101),(R u121 Z2943 121),Z3996⟩,⟨(R u85 Z1112 85),(R u76 Z2259 76),(R (R Z3315 u96 96) u127 127),Z4117⟩⟩,⟨⟨Z334,(R u85 Z1493 85),Z2583,Z3718⟩,⟨(R u78 Z647 78),(R Z1813 u100 100),Z2806,Z3877⟩,⟨Z970,(R u36 Z2030 36),Z3096,Z4024⟩,⟨(R u85 Z1171 85),Z2340,Z3412,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1245 57),(R u78 Z2375 78),Z3524⟩,⟨(R u78 (R u76 Z486 76) 78),Z1591,Z2645,Z3774⟩,⟨(R u76 Z808 76),Z1905,(R (R Z2884 u52 52) u64 64),Z3911⟩,⟨Z1037,Z2112,(R (R Z3179 u58 58) u64 64),(R Z4052 u27 27)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1314 u28 28) u58 58),Z2435,Z3619⟩,⟨(R u76 (R u75 Z539 75) 76),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3821⟩,⟨Z896,Z1958,(R u57 Z2926 57),(R Z3974 u15 15)⟩,⟨(R u21 Z1077 21),(R (R Z2191 u44 44) u59 59),(R u63 Z3225 63),Z4088⟩⟩,⟨⟨(R u76 Z172 76),(R u76 Z1434 76),(R u57 Z2490 57),Z3668⟩,⟨(R u76 (R u75 Z594 75) 76),(R Z1760 u100 100),Z2778,Z3859⟩,⟨Z929,(R u101 Z1998 101),(R u121 Z3028 121),Z4004⟩,⟨(R u21 Z1133 21),(R u76 Z2268 76),Z3321,Z4121⟩⟩,⟨⟨Z402,Z1507,(R Z2591 u122 122),Z3724⟩,⟨(R u78 Z717 78),(R u36 Z1831 36),(R u63 Z2814 63),Z3881⟩,⟨Z981,Z2046,(R Z3101 u122 122),Z4028⟩,⟨(R u32 Z1191 32),(R Z2351 u14 14),Z3475,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1268 121),(R u63 Z2385 63),Z3563⟩,⟨(R u78 Z492 78),(R u32 Z1609 32),Z2677,Z3780⟩,⟨(R u78 (R u76 Z816 76) 78),(R u37 Z1910 37),Z2889,Z3916⟩,⟨(R u21 Z1044 21),(R (R Z2140 u44 44) u58 58),(R Z3183 u58 58),(R Z4057 u27 27)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1338 u122 122),(R (R Z2456 u44 44) u64 64),Z3639⟩,⟨(R u76 (R u75 Z544 75) 76),(R u36 Z1723 36),(R u101 (R u85 Z2742 85) 101),Z3826⟩,⟨Z901,(R u37 Z1969 37),(R u121 Z2935 121),(R Z3978 u15 15)⟩,⟨(R u21 Z1085 21),(R u75 Z2205 75),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4096⟩⟩,⟨⟨(R u76 Z184 76),(R Z1442 u96 96),Z2548,Z3696⟩,⟨(R u76 (R u75 Z599 75) 76),(R u36 Z1771 36),Z2793,Z3863⟩,⟨Z942,(R u36 Z2016 36),Z3052,Z4012⟩,⟨(R u85 Z1156 85),(R u37 Z2287 37),Z3328,Z4126⟩⟩,⟨⟨Z406,Z1518,Z2613,Z3749⟩,⟨(R u78 Z721 78),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2829,Z3885⟩,⟨Z989,Z2057,(R u63 (R u57 Z3106 57) 63),(R Z4034 u27 27)⟩,⟨(R u32 Z1200 32),Z2358,Z3501,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
