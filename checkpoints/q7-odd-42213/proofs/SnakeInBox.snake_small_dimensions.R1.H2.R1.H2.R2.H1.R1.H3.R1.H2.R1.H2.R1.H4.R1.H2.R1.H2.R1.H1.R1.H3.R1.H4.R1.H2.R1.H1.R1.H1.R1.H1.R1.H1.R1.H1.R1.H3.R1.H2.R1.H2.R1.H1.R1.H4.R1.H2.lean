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
private def s2692197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (lf 7449485359) (lf 6241869907) (lf 1153060609606910140)) (node (node (lf 113809185431687) (lf 136354877866086) (lf 113809185431687) (lf 113809185431687)) (lf 16711622837) (lf 141302345474209) (lf 3473717)) (node (lf 12684894363) (lf 963883583311200390) (lf 1958123) (lf 3391845)) (node (lf 56627600613383) (lf 6510223437) (lf 1007667) (lf 125353990062096))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (lf 3288703017) (lf 12839492374438441861196) (lf 141304157569248)) (node (lf 10403094675) (lf 139100906021045) (lf 1603336999258325028) (lf 3506497)) (node (lf 1318945) (lf 1695949) (lf 132507057823917) (lf 3244399)) (node (lf 10920688686960707141640) (lf 1080987069898670284) (lf 16712130791) (lf 15436333158))) (node (node (node (lf 2617319431) (lf 123159530176596) (lf 2617319431) (lf 2617319431)) (lf 1080961229026328720) (lf 16980353229) (lf 3178761)) (node (lf 117110136283283) (lf 811075) (lf 1612349146650951718) (lf 3342667)) (node (lf 811043) (lf 14027432133) (lf 7449731119) (lf 3408249)) (node (lf 385069) (lf 46734814781461) (lf 141303956054201) (lf 14362001443))) (node (node (node (lf 11342520455) (lf 125359358771296) (lf 11342520455) (lf 11342520455)) (lf 1387137825643986964) (lf 122610245099679) (lf 3326247)) (node (lf 117658348568710) (lf 117111747289221) (lf 136904835915945) (lf 3277149)) (node (lf 99517413531813) (lf 7449862223) (lf 141303419363565) (lf 3383707)) (node (lf 3288703013) (lf 188022797295686) (lf 2072701) (lf 16912449571)))) (node (node (node (node (lf 1204357) (lf 125356405981236) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 14832853147) (lf 8255299679)) (node (node (lf 113810124955783) (lf 16643981419) (lf 113810124955783) (lf 113810124955783)) (lf 12685107355) (lf 9445746397716005126304) (lf 3408183)) (node (lf 12684894357) (lf 4765294601) (lf 68727060930661) (lf 3539301)) (node (lf 6912532487) (lf 7584096337) (lf 1666398938913718322) (lf 136349106503696))) (node (node (node (lf 9463472261) (lf 15436636262) (lf 9463472261) (lf 9463472261)) (lf 7583703081) (lf 139103053766869) (lf 3195139)) (node (lf 12013756563) (lf 16980091061) (lf 128108474179749) (lf 3342663)) (node (lf 10805829777) (lf 1695939) (lf 139104127590573) (lf 3375473)) (node (lf 1333091880732491784) (lf 5839167571) (lf 3080313) (lf 16644292728))) (node (node (node (lf 11208302727) (lf 15772319828) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 6510338139) (lf 3326229)) (node (lf 12147925125) (lf 1859779) (lf 131407143297191) (lf 3391829)) (node (lf 1859747) (lf 15906480325) (lf 132507191861423) (lf 3506553)) (node (lf 483363) (lf 1531270608053633044) (lf 1121531562716496056) (lf 15301640227))) (node (node (node (lf 11342585993) (lf 131956428636256) (lf 11342585993) (lf 11342585993)) (lf 846777897163571364) (lf 1004422578034032798) (lf 3457321)) (node (lf 1515657) (lf 1026932878448541828) (lf 136905372803241) (lf 3375457)) (node (lf 125905424130181) (lf 14966989007) (lf 141303419347153) (lf 3506559)) (node (lf 7315234853) (lf 123709622509781) (lf 1711436586065690684) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 53332555817045) (lf 25636487262)) (node (node (lf 7674566190327676371080) (lf 136355548954736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548349) (lf 6913040483) (lf 3522871)) (node (lf 990879889287708812) (lf 1477224662940811272) (lf 68727060930605) (lf 3457383)) (node (lf 127004935774343) (lf 101553901350691461298487312) (lf 2023603) (lf 11275583528))) (node (node (node (lf 10000375941) (lf 1925315) (lf 10000375941) (lf 10000375941)) (lf 132503030849705) (lf 139103322218709) (lf 3326211)) (node (lf 46732801122309) (lf 21475328048) (lf 1044961022799544484) (lf 3457353)) (node (lf 1319057) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 3482023)) (node (lf 128104984289445) (lf 5839151123) (lf 3080313) (lf 12080021539))) (node (node (node (lf 1630343) (lf 123159664394326) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 6376087639) (lf 3277089)) (node (lf 14295408773) (lf 5167947781) (lf 9076843046387410583718) (lf 3539285)) (node (lf 29139809902597) (lf 15906480269) (lf 62129856946225) (lf 3375485)) (node (lf 1532077) (lf 990910679573217428) (lf 8389615707) (lf 876579))) (node (node (node (lf 13758505101) (lf 15301697636) (lf 13758505101) (lf 13758505101)) (lf 846777897163456660) (lf 53332689952801) (lf 3195179)) (node (lf 14563844233) (lf 6912925767) (lf 1117024664621465768) (lf 3490145)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 9445818464107210014928) (lf 10939924496)) (node (lf 15906250925) (lf 15101272279) (lf 141304224768221) (lf 125355600674856)))) (node (node (node (node (lf 873787397950718084) (lf 14228676692) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 68725987057749) (lf 141304224686305)) (node (lf 7674638256168252833928) (lf 8389107765) (lf 59930162520101) (lf 3375425)) (node (lf 10805829787) (lf 180325276221448) (lf 110016824881924623630434348) (lf 3309933)) (node (lf 1384489) (lf 132506252353741) (lf 1859795) (lf 14228373588))) (node (node (node (lf 13221666949) (lf 16644595832) (lf 13221666949) (lf 13221666949)) (lf 132503030833297) (lf 16980386013) (lf 3482023)) (node (lf 12147925139) (lf 1597507) (lf 61029808136231) (lf 3195211)) (node (lf 1335331) (lf 7315529805) (lf 7584211023) (lf 3391859)) (node (lf 8560118009301034123428) (lf 14698602707) (lf 136905775456473) (lf 1335363))) (node (node (node (lf 2751537157) (lf 15772336214) (lf 2751537157) (lf 2751537157)) (lf 29140480991253) (lf 123710025195679) (lf 3309861)) (node (lf 1761427) (lf 55531042086981) (lf 136904835916005) (lf 3473751)) (node (lf 55528894275589) (lf 6376005711) (lf 13577312605488510795824) (lf 3473789)) (node (lf 1925295) (lf 1761367) (lf 16980599003) (lf 16107044899))) (node (node (node (lf 13758734477) (lf 138553766936676) (lf 13758734477) (lf 13758734477)) (lf 2539558) (lf 1585320401457250336) (lf 3457327)) (node (lf 10671579283) (lf 98531217821735768159698950) (lf 909419) (lf 3228003)) (node (lf 3154452519) (lf 1712209) (lf 9445818464106941382832) (lf 13087408144)) (node (lf 15906349229) (lf 16711885013) (lf 141304224653533) (lf 131952670539816))))) (node (node (node (node (node (lf 548871) (lf 116560312827956) (lf 548871) (lf 548871)) (lf 7449468967) (lf 6376087635) (lf 1153060609606779068)) (node (node (lf 96217938927759) (lf 138553901154406) (lf 96217938927759) (lf 96217938927759)) (lf 16711622825) (lf 9445746397716005191888) (lf 3506485)) (node (lf 14832378011) (lf 1035941177349128326) (lf 1925347) (lf 3424613)) (node (lf 3154436103) (lf 7583965261) (lf 811091) (lf 126453501706256))) (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 62125695672361) (lf 123709890978005) (lf 141303889133792)) (node (lf 1269907) (lf 16980091067) (lf 1603340847750348836) (lf 3522881)) (node (lf 6509830161) (lf 1679555) (lf 139104396091597) (lf 3285391)) (node (lf 1333091880732508196) (lf 1008921229322190992) (lf 16712130775) (lf 1294443))) (node (node (node (lf 4764803079) (lf 125358553464916) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 9298167940976811344076) (lf 3211529)) (node (lf 1220741) (lf 1614019) (lf 13208364209366475784230) (lf 3359055)) (node (lf 1351843) (lf 14832771277) (lf 110620845065368920025317422) (lf 3424633)) (node (lf 368675) (lf 51132995510293) (lf 1153058410315186392) (lf 14362632278))) (node (node (node (lf 9731907717) (lf 126458870415456) (lf 9731907717) (lf 9731907717)) (lf 11363464594523139899412) (lf 1008928926708973726) (lf 3375401)) (node (lf 1515669) (lf 125907840311429) (lf 136905372803301) (lf 3342685)) (node (lf 125905692598437) (lf 7449731087) (lf 132507192107185) (lf 3408255)) (node (lf 4094042157) (lf 1540282755446358086) (lf 68727732019293) (lf 16912769148)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 11879702671) (lf 14698569883) (lf 210014909087838)) (node (node (lf 113811198828687) (lf 16644923512) (lf 113811198828687) (lf 113811198828687)) (lf 16845873339) (lf 9445746397715736690848) (lf 3424567)) (node (lf 14832607393) (lf 5436399625) (lf 62129722662989) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 2056439) (lf 138548129792016))) (node (node (node (lf 10000343173) (lf 876611) (lf 10000343173) (lf 10000343173)) (lf 62125695639569) (lf 14832853205) (lf 3227907)) (node (lf 14161240211) (lf 16980091053) (lf 130307497435301) (lf 3375433)) (node (lf 15100813471) (lf 1794255) (lf 130307497500845) (lf 3408241)) (node (lf 97318121824421) (lf 6107603027) (lf 3080313) (lf 16912728188))) (node (node (node (lf 13355786375) (lf 131955623329876) (lf 13355786375) (lf 13355786375)) (lf 483379) (lf 53332690001999) (lf 3178785)) (node (lf 14295408773) (lf 1613893) (lf 9076870068535266394310) (lf 3424597)) (node (lf 1351717) (lf 13758931085) (lf 1080995317913600174) (lf 3539321)) (node (lf 10994736881380318609442) (lf 1531274456545656852) (lf 1153058409375531192) (lf 15302156388))) (node (node (node (lf 756683911430455428) (lf 136354475212896) (lf 756683911430455428) (lf 756683911430455428)) (lf 846777897163571348) (lf 1843297) (lf 3506473)) (node (lf 1777801) (lf 1630279) (lf 1117024664621465828) (lf 3408225)) (node (lf 99517413499013) (lf 16040730831) (lf 141303419347121) (lf 3539327)) (node (lf 7315365933) (lf 136903762043093) (lf 1711436586065559612) (lf 116559507521576)))) (node (node (node (node (lf 1597575) (lf 136351522422836) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 68725987057755) (lf 210014909087838)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094124085) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 990895282853200020) (lf 1477224662940811272) (lf 68726792429645) (lf 3506535)) (node (lf 127005338427527) (lf 132506252353743) (lf 2056419) (lf 12080889908))) (node (node (node (lf 11074117765) (lf 16107044931) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 15101305045) (lf 3350935)) (node (lf 1243022085866012676) (lf 21475328032) (lf 1062975421309026468) (lf 3490121)) (node (lf 1843361) (lf 1679437) (lf 1957999) (lf 3506545)) (node (lf 128104447385737) (lf 14430150867) (lf 3080313) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 125358687682646) (lf 13356032135) (lf 13356032135)) (lf 837768498751226002) (lf 6376054863) (lf 3293473)) (node (lf 14295670933) (lf 6778691653) (lf 9076870068535266164902) (lf 3359063)) (node (lf 55528894308389) (lf 8707854109071898083468) (lf 62129856716849) (lf 3391869)) (node (lf 1925293) (lf 972894631594852500) (lf 8389615675) (lf 1925155))) (node (node (node (lf 112711552868493) (lf 15772450916) (lf 112711552868493) (lf 112711552868493)) (lf 20804157478) (lf 53332555735073) (lf 3244331)) (node (lf 14564139169) (lf 5839052807) (lf 1117024664621449384) (lf 3514795)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 9445818464107210014896) (lf 92368640737296)) (node (lf 12684992677) (lf 16711885015) (lf 141304224768189) (lf 126455112319016)))) (node (node (node (node (lf 1089541) (lf 14362001475) (lf 1089541) (lf 1089541)) (lf 3288719401) (lf 68725987057741) (lf 141303956250849)) (node (lf 1204243) (lf 8389107757) (lf 59930162274341) (lf 3408193)) (node (lf 10671579279) (lf 647245) (lf 110016824868412175078228012) (lf 3342701)) (node (lf 26940786663461) (lf 123709085556881) (lf 1859763) (lf 14362591318))) (node (node (node (lf 13221798021) (lf 16912449603) (lf 13221798021) (lf 13221798021)) (lf 132503030800529) (lf 139103053717709) (lf 3514795)) (node (lf 14295408787) (lf 565315) (lf 1612349146651181126) (lf 3244363)) (node (lf 303139) (lf 6241755205) (lf 7584210991) (lf 3473779)) (node (lf 8560118005452542083208) (lf 14698569875) (lf 136905775325369) (lf 1597603))) (node (node (node (lf 2751602697) (lf 131955757547606) (lf 2751602697) (lf 2751602697)) (lf 33538661720085) (lf 123710025162959) (lf 3211559)) (node (lf 1302663) (lf 46734412128261) (lf 128108608659625) (lf 3490135)) (node (lf 88253503491431971867082756) (lf 6375989319) (lf 13577312605488510795824) (lf 3506557)) (node (lf 1925307) (lf 1540282755446358086) (lf 16980598971) (lf 16107462768))) (node (node (node (lf 918828891648401540) (lf 15435915366) (lf 918828891648401540) (lf 918828891648401540)) (lf 20804157478) (lf 1585320401323032608) (lf 3375413)) (node (lf 12550660251) (lf 127008023109831) (lf 876643) (lf 3309923)) (node (lf 56628003282983) (lf 6510223439) (lf 9445818463007429755056) (lf 116557896908816)) (node (lf 15906218125) (lf 16711950553) (lf 141304224653501) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11142328842871013425166) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 113810124972175) (lf 16107044971) (lf 113810124972175) (lf 113810124972175)) (lf 1531963) (lf 8302034753247350751392) (lf 3522869)) (node (lf 12684845197) (lf 1035945575395639430) (lf 2056427) (lf 3457381)) (node (lf 6912598055) (lf 62128917192781) (lf 811059) (lf 15771762704))) (node (node (node (lf 4630683653) (lf 15302418532) (lf 4630683653) (lf 4630683653)) (lf 7583703085) (lf 139103322218715) (lf 3162371)) (node (lf 1466515) (lf 12685058221) (lf 130307766132933) (lf 3547567)) (node (lf 158336117121040) (lf 1794253) (lf 139104396091565) (lf 3309935)) (node (lf 1333088032240467976) (lf 1080978823360118928) (lf 16577781975) (lf 1925278))) (node (node (node (lf 4765048839) (lf 126458065109076) (lf 4765048839) (lf 4765048839)) (lf 434227) (lf 1826911) (lf 3244303)) (node (lf 1482901) (lf 1630403) (lf 128108608413863) (lf 3342673)) (node (lf 1368227) (lf 15906513101) (lf 132507192058063) (lf 3449251)) (node (lf 483375) (lf 1531274456545771588) (lf 1153058410315186360) (lf 15033172003))) (node (node (node (lf 92918464454789) (lf 15033262176) (lf 92918464454789) (lf 92918464454789)) (lf 1387141674136010772) (lf 1008928926708908190) (lf 3408169)) (node (lf 1777813) (lf 125908377182341) (lf 132506789388457) (lf 3211615)) (node (lf 99517145063557) (lf 100949364644900102929432590) (lf 141303419363537) (lf 3441023)) (node (lf 7315267629) (lf 14430134471) (lf 68726792364093) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 12080472116) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 9224371956933029675162) (lf 25636585582)) (node (node (lf 18143082831881) (lf 16912449643) (lf 18143082831881) (lf 18143082831881)) (lf 12550824091) (lf 9445746396616225063072) (lf 3473719)) (node (lf 14832607373) (lf 5436383241) (lf 62129722662957) (lf 3408231)) (node (lf 96218610196615) (lf 7583965201) (lf 2023651) (lf 1294371))) (node (node (node (lf 11074084997) (lf 1925187) (lf 11074084997) (lf 11074084997)) (lf 7583703057) (lf 16980353243) (lf 3252619)) (node (lf 1220629) (lf 1135011022429913260) (lf 1062977070778040516) (lf 3408201)) (node (lf 10805829777) (lf 1925327) (lf 8855504637150434525356) (lf 3441009)) (node (lf 101716705222823) (lf 5704933395) (lf 3080313) (lf 11274616867))) (node (node (node (lf 11208351879) (lf 136353669906516) (lf 11208351879) (lf 11208351879)) (lf 417811) (lf 6510338135) (lf 3211553)) (node (lf 14295670933) (lf 5704884293) (lf 9076870068535266394278) (lf 3473749)) (node (lf 29140078370853) (lf 15906611405) (lf 1974385) (lf 3187075)) (node (lf 1433773) (lf 117112149942421) (lf 2056315) (lf 15435874339))) (node (node (node (lf 9731940485) (lf 138553498501216) (lf 9731940485) (lf 9731940485)) (lf 828761849185206420) (lf 53332690051153) (lf 3522857)) (node (lf 1777849) (lf 5839118407) (lf 1080992019110461608) (lf 3440993)) (node (lf 125906229502117) (lf 14027448463) (lf 141303419314353) (lf 10604380176)) (node (lf 11879686309) (lf 14564384981) (lf 14020088513050138345532) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (lf 12819226767) (lf 68725718605909) (lf 141304224751857)) (node (node (lf 7674638256168252850316) (lf 138555109113976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8389107771) (lf 15504023779) (lf 3309885)) (node (lf 990895282450497676) (lf 180324605132808) (lf 68726792429613) (lf 3539303)) (node (lf 783718705347707014) (lf 123709085573265) (lf 2056403) (lf 1294403))) (node (node (node (lf 13221601413) (lf 16107724912) (lf 13221601413) (lf 13221601413)) (lf 97318390276241) (lf 139103322218701) (lf 3416479)) (node (lf 1243039678052057092) (lf 21475229728) (lf 1062977070777794724) (lf 3539273)) (node (lf 15100813457) (lf 5436448837) (lf 7584211047) (lf 3539313)) (node (lf 128105521225897) (lf 14698586323) (lf 141303956300009) (lf 548899))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 12913153249393756520526) (lf 3178789)) (node (lf 117110136283269) (lf 5704818693) (lf 9076870067985174806694) (lf 3408215)) (node (lf 55528088969221) (lf 1695823) (lf 1657386792662171728) (lf 3416479)) (node (lf 1433763) (lf 990909030104334484) (lf 1007707) (lf 1335403))) (node (node (node (lf 11610988677) (lf 131956697071716) (lf 11610988677) (lf 11610988677)) (lf 2539570) (lf 1585320401457348688) (lf 3309867)) (node (lf 14564139145) (lf 6912794631) (lf 1925227) (lf 3539297)) (node (lf 8412526040113556504708) (lf 14966972559) (lf 8892402629997261095088) (lf 98965710602256)) (node (lf 11611185293) (lf 136904298930389) (lf 139105067180253) (lf 11275165736)))) (node (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 68725718556749) (lf 141304157634800)) (node (lf 5570207763) (lf 11658900734477227950124) (lf 1603340847750594628) (lf 3440961)) (node (lf 14966579355) (lf 745551) (lf 139104396091621) (lf 3162479)) (node (lf 22542605918217) (lf 132505178579089) (lf 1728691) (lf 15033679968))) (node (node (node (lf 7231862348606289805445) (lf 16913031292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 797232803100295312) (lf 14832804045) (lf 3547567)) (node (lf 12147925139) (lf 581699) (lf 1612349146651181094) (lf 3260747)) (node (lf 319523) (lf 7315497029) (lf 7449927759) (lf 3252619)) (node (lf 8560118009301034123400) (lf 8043744303020015894674) (lf 141303956185305) (lf 14227767331))) (node (node (node (lf 9740061023700435124228) (lf 136353804124246) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1387141674136125476) (lf 123710025162911) (lf 3227943)) (node (lf 1761439) (lf 55531042021381) (lf 136905372803303) (lf 3539287)) (node (lf 88255274378863047984037892) (lf 7449731143) (lf 1657386792661942320) (lf 3539325)) (node (lf 1053944579064430754) (lf 188022797295698) (lf 16846119099) (lf 16643981347))) (node (node (node (lf 1216014781417381894) (lf 15772467302) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12416622761) (lf 141302345490641) (lf 3391797)) (node (lf 14698143899) (lf 127007486173319) (lf 1007723) (lf 3342691)) (node (lf 2751782919) (lf 7583965263) (lf 1007715) (lf 117657408552976)) (node (lf 1433647) (lf 1794139) (lf 141304224522429) (lf 138549740404776))))) (node (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 16846135515) (lf 1153060608667254972)) (node (node (lf 113811198713999) (lf 16108052592) (lf 113811198713999) (lf 113811198713999)) (lf 4094124083) (lf 9445746397716005191840) (lf 3359031)) (node (lf 14832607387) (lf 5436399685) (lf 1941613) (lf 3506533)) (node (lf 56628003266567) (lf 53331750395921) (lf 679987) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 3288670225) (lf 15101305051) (lf 3187075)) (node (lf 1728659) (lf 139100905971885) (lf 130307766132901) (lf 3211591)) (node (lf 1319071) (lf 1925325) (lf 139104127590605) (lf 3342703)) (node (lf 1333091880732508168) (lf 1728595) (lf 2039929) (lf 16107421808))) (node (node (node (lf 1122439) (lf 14227955796) (lf 1122439) (lf 1122439)) (lf 3959857203) (lf 53332690034775) (lf 3178773)) (node (lf 1745045) (lf 1728707) (lf 127008828350631) (lf 3375445)) (node (lf 1466531) (lf 14832738501) (lf 132507192058031) (lf 3473785)) (node (lf 876591) (lf 1531274456545771540) (lf 1153058410315055288) (lf 15033720928))) (node (node (node (lf 11342520453) (lf 15772418144) (lf 11342520453) (lf 11342520453)) (lf 103916265447589) (lf 1008928926440472734) (lf 3424553)) (node (lf 1515681) (lf 954875284410613892) (lf 136904835899561) (lf 3318163)) (node (lf 125906229469349) (lf 14027448519) (lf 132507057856721) (lf 3473791)) (node (lf 4094009381) (lf 9076798002144061571270) (lf 1711436586065690716) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 15772057652) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 1810525) (lf 25636585566)) (node (node (lf 6493974569610265067656) (lf 16913358972) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845856923) (lf 1859683) (lf 3506487)) (node (lf 846764701211852940) (lf 180325276237892) (lf 68727060930637) (lf 3424615)) (node (lf 127005338443943) (lf 62128917192721) (lf 2023635) (lf 1335454))) (node (node (node (lf 13221568645) (lf 1597547) (lf 13221568645) (lf 13221568645)) (lf 97318524493969) (lf 123709890928845) (lf 3293443)) (node (lf 46732801122323) (lf 4094042145) (lf 1062977070778040484) (lf 3424585)) (node (lf 15100813471) (lf 1794243) (lf 9298240007368015970476) (lf 3457393)) (node (lf 97318121808009) (lf 6107619411) (lf 3080313) (lf 11275624488))) (node (node (node (lf 1368199) (lf 138552693194836) (lf 1368199) (lf 1368199)) (lf 12550840499) (lf 6510338127) (lf 3244321)) (node (lf 12147925125) (lf 6778626117) (lf 8781695141208057757862) (lf 3490133)) (node (lf 55528357437477) (lf 14832738445) (lf 62129856946257) (lf 3219847)) (node (lf 1417379) (lf 990910679573217476) (lf 1024123) (lf 15436374118))) (node (node (node (lf 11611021453) (lf 126459138850916) (lf 11611021453) (lf 11611021453)) (lf 846776247694688404) (lf 53332690051105) (lf 3162411)) (node (lf 12416458901) (lf 6912860231) (lf 1117020816129425576) (lf 3473761)) (node (lf 125906229436549) (lf 16040714439) (lf 132506789224625) (lf 9663963152)) (node (lf 12685025453) (lf 136904298930391) (lf 1711436585126035516) (lf 123156577386536)))) (node (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 53332555767885) (lf 141304224751841)) (node (lf 7674638256168252850312) (lf 4094074925) (lf 1876069) (lf 3350935)) (node (lf 990895282853150860) (lf 180325276237832) (lf 110016382146554406048989228) (lf 3178861)) (node (lf 1035923583015338118) (lf 132505178595473) (lf 2056371) (lf 1597598))) (node (node (node (lf 11074183301) (lf 16643981379) (lf 11074183301) (lf 11074183301)) (lf 132503030833321) (lf 15101305037) (lf 3449251)) (node (lf 1220755) (lf 175925887369248) (lf 1892455) (lf 3162443)) (node (lf 15100813457) (lf 6241787981) (lf 62129856897071) (lf 3359091)) (node (lf 6789194545579406164104) (lf 14295916691) (lf 141303956299993) (lf 1597475))) (node (node (node (lf 2751537159) (lf 14362173526) (lf 2751537159) (lf 2751537159)) (lf 33538661834773) (lf 123710025195735) (lf 3227941)) (node (lf 1302675) (lf 6778560517) (lf 132506789404901) (lf 3424599)) (node (lf 55528894341157) (lf 5436465223) (lf 1657386792662171696) (lf 3441021)) (node (lf 1532079) (lf 990910679573102740) (lf 1007675) (lf 1925283))) (node (node (node (lf 13758472325) (lf 136354743648356) (lf 13758472325) (lf 13758472325)) (lf 20804157478) (lf 1585320401457348640) (lf 3326251)) (node (lf 972878685320413320) (lf 56630687883271) (lf 893035) (lf 3195235)) (node (lf 1368103) (lf 8781650092566125265038) (lf 9445818464107209818288) (lf 9664225296)) (node (lf 15906218149) (lf 15101272277) (lf 139105067049149) (lf 15771959336)))) (node (node (node (node (lf 2483101701) (lf 15033172035) (lf 2483101701) (lf 2483101701)) (lf 7583703087) (lf 12839366271999406669900) (lf 141304157634784)) (node (lf 1220755) (lf 12685107381) (lf 1603340847750594596) (lf 3473729)) (node (lf 8191210140627843104910) (lf 12175328519692063703106) (lf 132507057823949) (lf 3211631)) (node (lf 26940786663433) (lf 132506252353681) (lf 1126035161941164210) (lf 15302115428))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 1080961229026328744) (lf 16980353237) (lf 3383707)) (node (lf 14295408787) (lf 680003) (lf 1612345298024710182) (lf 3293515)) (node (lf 417827) (lf 7315628109) (lf 7449927727) (lf 3375481)) (node (lf 8560118009301034107016) (lf 1744981) (lf 141303956185273) (lf 14228414548))) (node (node (node (lf 9731907719) (lf 138552827412566) (lf 9731907719) (lf 9731907719)) (lf 1387141674136125460) (lf 123710025097375) (lf 3309863)) (node (lf 1761415) (lf 125908377247941) (lf 132506789404841) (lf 3178845)) (node (lf 88255274414894044026257412) (lf 5302181903) (lf 1657386792527724592) (lf 3359103)) (node (lf 1417261) (lf 188022327492678) (lf 1135045110511911098) (lf 16644333688))) (node (node (node (lf 87420906365063) (lf 131956831289446) (lf 87420906365063) (lf 87420906365063)) (lf 136901614280873) (lf 123710025113761) (lf 3424565)) (node (lf 981886983952621714) (lf 127008023044231) (lf 1941739) (lf 3375461)) (node (lf 6912548903) (lf 62128917192783) (lf 1007699) (lf 123154966773776)) (node (lf 3288719399) (lf 6376104027) (lf 1153060609606910172) (lf 12080144436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x181244bc2f107b5 0x1d143764899887e 0x33c0b282709137 0x227e2e7860e913b) (w 0x43a450c3a907b9 0xf12451c1f303ea 0x1b34452c5e70afe 0x1c1431b86390eae)) (q (w 0x142416984a30e06 0x229e2bf860e8c73 0x3fc22f805106ed 0x1c02454c1d7041a) (w 0x22b639588ab8eaa 0x1aac457c7610da5 0x22ce2c282769163 0x1d4a45ac7610d0d))) (q (q (w 0x22e637588b78eaa 0x5740e5817904e5 0x189c31686550ce6 0x22ee00286250c56) (w 0x22f62c8859b0999 0xba245fc5350c19 0xf3c1e8851d0072 0x23061da85d90bfe)) (q (w 0x44408b828901fd 0x23162c082749187 0x1d9434788c78c1e 0x1b5c36d86370c76) (w 0x117c22c83309193 0x23362c383dc9197 0xf4401c80bf0031 0x16541e848cf879e)))) (q (q (q (w 0x9d2469c5ff11a3 0xea41e348d5848a 0x2e4064801891af 0x236e3b0875e91b3) (w 0x36c00c48dd8ea2 0x238603688df81ae 0x179c471c8b70e55 0x147440448e58aaa)) (q (w 0x210a473c811102a 0x23a6425884f0a3a 0x12ea475c58b0bfd 0x1d8439f48ed8922) (w 0xf42477c5ad0ebe 0x1d0c2d748f1819a 0x23d637688f38c6e 0x23de36987610d8d))) (q (q (w 0x1ae247cc7550d35 0xfdc3f748fb8e9e 0x1d8437448fd8fd6 0x240623c88ff8ebe) (w 0x1622481c8f70791 0x1fea39bc63f0e6e 0x1ea2482c27d0502 0x1cc436c4907825e)) (q (w 0x22d433d49098e22 0x24362c184a09217 0x1bac487c7550d91 0x1bc637986f09223) (w 0x245623c89138d42 0x98248bc8f90cf9 0x182a48cc6350cfa 0x1d14365491b8b9e))))) (q (q (q (q (w 0x18ec3418260923b 0x15fc305491f8d9e 0x1bac23d492187b6 0x16ba491c6c90c6a) (w 0x249e31a89258e82 0x1832494c3c90d92 0xa0c409492b8b9e 0x772482c9050fca)) (q (w 0x50c0b0816710e6 0x24be3b08698925b 0x24c615a88f30d39 0x1d7c31f86990569) (w 0x24d645a86989267 0x9aa49bc2b504e6 0x249c33e49398b22 0x1812493c24504c2))) (q (q (w 0x1a1c139493b86a2 0x24fe3b08728927b 0x33442649418e16 0x147430349439026) (w 0x251e2cb8600928b 0x1afa4a4c9350569 0x72c18f86750dce 0x25362d185c69297)) (q (w 0x24824a7c25104d5 0x19da1afc35f06c6 0xf421b1c1cb0c66 0x229c1ed46778766) (w 0x25462c284a09243 0x20124a9c2a90c05 0x200a4aac7ed04fa 0x18424abc0c5018e)))) (q (q (q (w 0x10fc1e849598a6a 0x10ac21e833092b7 0x257e3aa867c92bb 0x20e63ef88390031) (w 0x258622085230c0d 0x258e36786f30d05 0x91448fc91f0791 0x1c1439886cc92cb)) (q (w 0x25a625083c912cf 0x18424b5c92f0ebd 0x248c1e5496d9266 0x25be37986ce9247) (w 0x1e724b8c27f0b89 0x6ea4b9c133024e 0x181a4bac143028a 0x1d143a149778a0e))) (q (q (w 0x1d8438549798d3a 0x183a4bec6ff12f7 0x1604307497f8baa 0x260e2c383c89303) (w 0x1d7a33ac6750395 0x18442ae893f927e 0x261e49f860c930b 0x12ea4c4c43912a5)) (q (w 0x124429a863f0e16 0x24ce49988be9317 0x624c6c8a707b9 0x3643c7c78f0f2e) (w 0x1e6a3cbc0dd01be 0x1e5c3e1881d11be 0x1efc46f8798931f 0x24d415948df9032)))))) (q (q (q (q (q (w 0x233e4ae88ce9323 0xaca4aec7450ead 0x19f633e86350d36 0x2656122899384be) (w 0x185442d8229126d 0x265e036808e926f 0x3da4ccc5cf0bd5 0x3a404b499b80aa)) (q (w 0x267609081230efa 0x1d424cfc5cf0bd1 0x173c2f58273116a 0x200a4d1c2991343) (w 0xecc46749a58502 0x94c2f8859e919f 0xecc07180d907a2 0x24f631f893c934f))) (q (q (w 0xaca4d4c25d0cf6 0x264413949ab8d32 0x23e647c87529323 0x3da4d1c2451345) (w 0x1d1434e49ad8186 0xd2429749af8cce 0x17762ee859e9363 0x1b4c4d9c44d07b5)) (q (w 0x23ec38f463f8c7e 0x26de2a189b5863e 0x24824dcc14b0345 0x18dc31d87650db6) (w 0x1134139868b0d1e 0x26ee3a286d69243 0x26fe1ed89bd8eca 0x24842c085870c1e)))) (q (q (q (w 0x1d1435749c1889a 0x1a2a376c6ed1387 0x9cc345c7650e8a 0x1cf431549c58c1e) (w 0x27260028673138f 0x12b425881f70a5d 0x27360fb81be9397 0x7724e7c52f03e2)) (q (w 0x1d1433349d1854e 0x157c0d1872d13a7 0x12b425885070296 0x274615089d093ab) (w 0xc7c00289c70d75 0x11ec45c85ea938f 0x275e122825c9173 0x1ab24ecc57d093d))) (q (q (w 0x10324edc6c90eaa 0x24f435549dd885a 0x277607e89dc93bf 0x9ca4f0c527095d) (w 0xaa413849e3848a 0xa8c15581dc93cb 0x12824f4c11713cf 0x23fc30749eb82a6)) (q (w 0x18c6319863093db 0x12c40f8856b1361 0x9fc0b384af037e 0x18ce09189228ad7) (w 0xf144d8c5830939 0x1c0631a86c90e02 0x1d424f7c6f108e9 0x1bcc36d49f1915e))))) (q (q (q (q (w 0x253a4fac68f13e7 0x54c0d1494f817a 0x18dc3b2889e93ef 0x27ee1ed89f98dae) (w 0x173c2f349fd8752 0x28062ec859e93ff 0x17aa501c1530945 0x244c1594a058ea2)) (q (w 0xea41ed4a0788ee 0x282e1f585c29413 0x283610381ad0329 0x264247cc8f90bd1) (w 0x8a40d34a0f8532 0x1acc31d866b1423 0x9da509c389062e 0x14442f44a1593ea))) (q (q (w 0x1ace37986b2942f 0x15442f44a198cd6 0x28761c4855e9437 0xf2a50fc5a10b89) (w 0xb4c1e24a2185a6 0x289648e87569447 0x1b3c2f5857f078d 0x1a0c31b863b0eae)) (q (w 0x18ac002463b8cfe 0x1b2c1e3462b8c5a 0x97c3ab85870c6e 0x15c2316c63b0bd6) (w 0xa6431643a38746 0x1b2e1bc85708cff 0x19fa367c2990bd5 0xd14298467f8b9e)))) (q (q (q (w 0x1e6a513c5730af2 0xee42ee4a29889a 0x28ae01d81708bbb 0x179a516c2d31011) (w 0x226c3334a2f867a 0x19b631e866c8ccf 0x9cc348c63d0d21 0x11ec37683109137)) (q (w 0x227412880188623 0x63c0ee4a3184d6 0x28d61c483169467 0x72a342c63d0d09) (w 0x1bb423d49c99392 0xc461c58310946f 0x28e62c0863b04bd 0x72a51dc389061d))) (q (q (w 0x15f424e46738ce6 0x1aee35d831e947b 0x28fe152829f03b9 0x1d4c1e2857f0bd5) (w 0x1cba520c6350d92 0x157c377872f8e62 0xb4c18746ef88f6 0x29162cb826e9487)) (q (w 0x22ac3564a4792a6 0x292e11489f69493 0x1cd2526c8ab0cc9 0x18f6351855f0c7a) (w 0x7cc1354a4f871e 0x90c148826894a3 0x1ac639886b094a7 0x277a054c0a904a5))))))) (q (q (q (q (q (q (w 0x277e1c48a43048a 0x45a52ac9db0791 0x14a42574a5780da 0x12c416583c894b3) (w 0x29764c0827294b7 0x1252fc4170789 0x19a2312c6270c4a 0xea44d946278e62)) (q (w 0x298650a83de8cd3 0x11344fe4a63848a 0x2662532c2eb13fb 0xacc34d86350ea6) (w 0x26e64dc84b08c6b 0xc02506c1451419 0x24bc3694a67858a 0x29a61c4885a925f))) (q (q (w 0x63c13f89d11461 0x5140ca49d1828a 0x18dc3b2860e94d7 0x27043f646378dae) (w 0x233e17d88ce94db 0x1882537c2e50961 0x640b785310aea 0x1714135827104a2)) (q (w 0x29ce0298a6694e3 0x29a253ac0f90225 0xb941eb4a6985f6 0x177c0e8853094ef) (w 0x1fb20e8c5050aea 0x173c2f64a79889a 0x25c03883a08bdb 0x11ea53dc131011e)))) (q (q (q (w 0x29ec3ba49139226 0xbec509805500b6 0x84440889c1100a 0x283440a81950c2a) (w 0x5dc1408283120a 0x14c17585a7028a 0x27044024a7b88d6 0xfcc175817714fb)) (q (w 0x13142d08a7b0b92 0x1df4098809694ff 0x216c509805500b6 0x18541f989c10fda) (w 0x5dc4e88a6b040e 0xdc41b3832d05d6 0x16842e483f30602 0x14c0a288d9098a))) (q (q (w 0x5dc4e049d1858a 0x274442f8a8185d6 0x29ec2e483f314fe 0x29f24e8c4c50b42) (w 0x17141f98a7b8502 0x16840bb89d10b86 0x290a4e8c4c505d6 0xfcc2e44a7d8d56)) (q (w 0x2a0e031809094ff 0x2a165218a191495 0x1eaa543c3f90b91 0x9144e24a89824e) (w 0x2a161c48a849517 0x149c4f08a2b0959 0x5c417384b09457 0x17642cf82530012))))) (q (q (q (q (w 0xcc2546ca2b0662 0x28ae5158a8d0772 0xee42cf80a504a5 0x17cc0894a8d8bb2) (w 0x3fc129859f0be2 0x2a3407180dd01b2 0x1e9a2f8c14504aa 0xf942f845f3950a)) (q (w 0x14c0a2819503ae 0xfcc2e482830b86 0x17c609385f287cb 0x21d44f182291291) (w 0x5dc1f281210be2 0x269c515861505d6 0x7340eb81d90b86 0x17241418053032a))) (q (q (w 0x514162825507e6 0x17c63b0866287cb 0x278c52585f38d0e 0xf94421884b1293) (w 0x269c515861502ee 0x7340eb81d90b86 0x17241418053032a 0x514162825507e6)) (q (w 0x1fe44ef87f087cb 0x269c51583e50fd6 0x6540e681d703b2 0x17242e182830c2a) (w 0x5140bb83f305f6 0x14c16282eb0b42 0x274412a84c7098a 0x269e4e0885a87cb)))) (q (q (q (w 0x1df403488e10121 0x25a470c1230f36 0x864116877d00d2 0x1df2470c8e1056a) (w 0x48415a822d0262 0x1a1c3b0869911c2 0xd9c0a28a8113c6 0x14c162830106e2)) (q (w 0x18540bb82eb134e 0x13142d082830b8a 0x24da343c3e513a2 0xfe454385c3133a) (w 0x275401a82e691c3 0x2a143be88530126 0x238441f805500b6 0x27045348a13048a))) (q (q (w 0xbac2d089a70452 0xdc41b38321058a 0x238430a857891c3 0x1a1c0ca8a6d040e) (w 0x1314175814502ee 0xd9c4e884c9098e 0x14c16283e50602 0x1a1e07e811287cb)) (q (w 0x217c470c0dd0f55 0x5dc17589c1126f 0xa0c2e543e587ca 0x19f633e825c934f) (w 0x2a1a4e8c5090bcd 0x91449049d58506 0x5dc3cc80dd107e 0x1134545492185d6)))))) (q (q (q (q (q (w 0x283a4efc5cf02ee 0x277c4ce8a0f848a 0xb140bb830106ce 0x8444678053141a) (w 0xfe45438283032a 0x14c16285a1028a 0x268a108c3e5098a 0xa342cf48cf82ee)) (q (w 0x1064467428f851e 0x8461f282111242 0xcb43d280dd0601 0x84602982c50422) (w 0x1b9618f88fb0dc9 0xab2467c06d1505 0x89c15b42ad8512 0x24864fa83de91f7))) (q (q (w 0x1e4a4cec2810b91 0xfcc4ce89a381ba 0x277e10884c50b42 0x844175817714f5) (w 0x1d6c4e849f593be 0x200c53283e4941b 0x168426289f5150e 0x84610889df100a)) (q (w 0x2a1c4ef8a81107d 0x28ae2d084c513ea 0x6540b5820714e1 0x9c413582510032) (w 0x26820b5c1451462 0x214a0cac2910486 0xf7a518c85b0c72 0x1d5436a8a310752)))) (q (q (q (w 0x17340e885eb0ea6 0x641de859f02de 0x52c20c8a870bc2 0x167a0e8c8d904da) (w 0x6540e885df014e 0xbac0bb81d7040e 0x1064148832b098e 0xc841b3816b1456)) (q (w 0x23644ef8301065a 0x17844fa8211028a 0x14c26284c908d6 0x28fc1f285a1058a) (w 0xcb4190836702d6 0x27d410888d90602 0xb142d0814513be 0x11ac26484c500a6))) (q (q (w 0x1712053c3e50bc2 0x24fc2ab416b8506 0x113444f41958c16 0x1d1436b83e083a3) (w 0xfe42e142118eca 0xf961f985c28603 0x131615a893504f1 0xf12263c3fb1339)) (q (w 0xb4c2f784c9944a 0x1b5e1d983d28bbf 0x127a3a9c7610dfd 0x277e13088d98b0a) (w 0x17224faca250bd5 0x261c2ab4a2b87d6 0xf7c2c184ba930f 0x180425382689463))))) (q (q (q (q (w 0x172c2e3858b0b22 0x25361f7894c94cb 0x18042cb81ed04d1 0x27d41e341f183e2) (w 0x29a6041809693eb 0x1d7a536c5350c15 0x1d143b2475f8ea6 0x29ee1fa85c694e3)) (q (w 0x168426e861b0b89 0x136424a84d09503 0x276c18c4a858b42 0x17a44ae87029517) (w 0x115c1f34a8d8946 0x15f42f34a8f8772 0x24241ef4a91893a 0x1c3254ac4c11527))) (q (q (w 0x52c1384a978eaa 0x2a6e1b7854a9533 0x252a54ec1f5022d 0xc5254fc53d0a7e) (w 0x1d143964aa19162 0x2a9638785571547 0x1c3c3a287650c19 0x173c0bf84c1154f)) (q (w 0x1ca42ae4aa98a6a 0x142455284bc9557 0x9b2552c4910a6a 0x2ab606480f7005a) (w 0x155a557c97d093d 0x1c4c25f4ab1915a 0x1b6e36d85850de6 0x155a379c5350975)))) (q (q (q (w 0x15f425d4ab38a6a 0xf7c36d8a60956b 0x1c0e3a287028db7 0x180255bc9670939) (w 0x29c43874ab98a0e 0x2aee36c83da94e3 0x200440788cb0f25 0x1c4639887109197)) (q (w 0x122a364ca970d91 0x116c2454a978726 0x10dc2464abd8726 0x115c2138486957f) (w 0x17c62f8870a9583 0x1352385c5090bd1 0x2a32561c53305d6 0x1c12546c2d30a12))) (q (q (w 0x13642e447058e62 0x3141384ac58b42 0x1abe55186ae958f 0x16c1c683190abe) (w 0x2b262cb826a9547 0xf2420780ad0c06 0x2ae42514acb878a 0x9c4135814b0b2e)) (q (w 0x17ac4ae87429573 0x1cfa3a1c5cf0b52 0x16a41f0895d915e 0x25741ee4acd85e2) (w 0x180a567c3a90b52 0x23bc44f4ad18872 0xac016827095a7 0x2a660568a9895ab)))))))) (q (q (q (q (q (q (q (w 0x180256bc0fb0225 0x14d44224ad98a3a 0xbc442d4adb9096 0x12843a986d295bb) (w 0x124417882d307be 0x1d4e02584d08da7 0xf4a56fc95d0b51 0x238c2af4ae1819a)) (q (w 0x166c1344ae38bce 0x2b9e1c6831895cb 0x2b82574c59b04d9 0xd142464aeb8766) (w 0x18c6318800495db 0xe34577c5cf15c5 0x2bce02d831895e3 0x9b257ac2f10db5))) (q (q (w 0x1abc18b4af782de 0x2be61c685350aba 0x16a257dc4910979 0x29441364afd8e7e) (w 0x2400380e094a3 0x295652a831495ff 0x2c0611482270f0d 0x1a8a581c48101ed)) (q (w 0xe342af46a38d4a 0x2c1601981168d4b 0x2c1e1788491097d 0x2a52584c5cd0c09) (w 0x184254ac53505e2 0x1d143874b0b94e2 0x1d1621883d08e1f 0x132a586c445090d)))) (q (q (q (w 0xbc1e94b0f892a 0x2c4e2e78a8c9623 0x17fc58ac5930965 0x2c661698878962f) (w 0x50c01981f502e5 0x94e0a382529637 0xef2181c2c50605 0xb0c17343bd858e)) (q (w 0xba616182e885cf 0xc120cbc145032d 0x14042a54305858a 0x14b627f852c8a97) (w 0x14c2297c4ff0a5d 0x50c0b9453189fe 0x5c60a1817082e7 0x282a0bac14302e9))) (q (q (w 0xa340544a0b8b46 0x28ae2d18a2a8153 0x2a6a575c3ed15d5 0x13dc28d4a9b8a02) (w 0x146627b85188a37 0x62a28bc4f70a2d 0xaf417c418b827a 0x56e09d815a85f3)) (q (w 0x124a2a1c4f90a85 0x4ec0ae449389f6 0x57e09d815e82bb 0x7c2467c131119d) (w 0x13fc4e741f1854e 0x230619788c0939f 0x2a8a1afc45306bd 0x13e454f4aa38456))))) (q (q (q (q (w 0x22a610588a8953f 0x1245dc13b1175 0x18a4002462f8c5e 0x18a633781ca800b) (w 0x8120e5c6710395 0x1adc18f42058cf2 0x19c635c831e8cdf 0xc7a33cc6bd063d)) (q (w 0x1b0418f46b78d7e 0xd963618364863f 0x124a35cc6f90925 0x1bdc24946bd8dfa) (w 0x124e37d84928d7f 0x1622360c7390b11 0x1d841b245898e76 0x1b063aa86c086cb))) (q (q (w 0x1c72102c7310409 0x1d3431446c38e9a 0x19be3a6866e8c53 0x72a002c74f0009) (w 0x1d3c33841cb8e9e 0x1afe3a786be8ce3 0x197232bc73d0cad 0x1cf435c465d8e7a)) (q (w 0x19e639186788d73 0x18ba329c6e70ca5 0x1b9c35b462f8dce 0x198634b86608d6f) (w 0x62324c6970c91 0xca400c46979062 0xb1e16380188653 0x62161c2c30031)))) (q (q (q (w 0x20bc00c46e78f6e 0xae615c80188def 0x62162c2c50031 0xc8c00c42c98592) (w 0xcbe19780188647 0x6237cc7e90031 0x206400c46fb904a 0x1c7641e80188dfb)) (q (w 0x62391c8350031 0x20a400c4731903a 0x1cee41080188e73 0x6239ec8010031) (w 0x5c19840198ef2 0x1d363dd8330802f 0xcc2006c00d0661 0x1f5c3a640138026))) (q (q (w 0x1a5e3eb86968663 0x1b9a054c1470151 0x1f5437b41398272 0xae63dc82b88dcf) (w 0x1af2164c1490591 0x50424946bd8282 0x1afe0a086be8927 0x1be235cc1410d71)) (q (w 0x1f2c37d46f78f5e 0x1bee3df86fc8df3 0x1c8a37ec7e30e39 0x1f0c398471d8fb6) (w 0x1cc63e787388e47 0x1cf239cc7c70e75 0x1dc400c473b8f66 0x1cf619288c08033)))))) (q (q (q (q (q (w 0x15aa3a6c00f1151 0x1614130456b89ce 0x1d560a989de8e9f 0x9723b0c5070965) (w 0x27223b8c15312a2 0x97c0a88249048e 0xb40b9477984ca 0x1dc23dbc26d14a2)) (q (w 0x20e23b8c95f1156 0x222c0068013002e 0x1f5e455849e8f77 0x1c0c3f4c8d904b9) (w 0x17a43ae87570d0a 0x9d2400c1530a12 0x20763b588198d22 0x208629681f90c05))) (q (q (w 0xf441eb83490b2a 0x20a6218882591a6 0x20be2d689790565 0x1a9611685090d49) (w 0x202a418c2f11015 0x9b241ac8110a6a 0x20842ff483d82ca 0x22a61db82c29043)) (q (w 0x2282460c3d711e2 0x1c1424f48d99192 0x200412e857d0d02 0xf524a8c50902a6) (w 0x16044a849df8596 0x14cc30648019002 0x25462c985cd09aa 0x8261048215011d)))) (q (q (q (w 0x45a10ac03704d1 0x271a58ec2711636 0xc624e3c3ad0756 0x28dc18c4b1f8712) (w 0x2c8633681a8946f 0x160c138814b0941 0x2c8e1e583c5015a 0x2c8a592c1f70a59)) (q (w 0x2c92591c90f1156 0x18043018269069a 0x97a593c58b0b22 0x2ca64af890f1306) (w 0x171a316ca390c59 0x272251cc5a307d6 0x5ca0bdc17b0302 0x9a4135803703ee))) (q (q (w 0x60630386030b2e 0x124429a817f0979 0x25fe224897e9393 0xdfe1bf8385063d) (w 0x1842595c5970c09 0x5fc57d45538aa6 0x18a4349829c965b 0x13dc27c85568d27)) (q (w 0x4f409d81a2965f 0x11841dc89dc9663 0x104418f44618bb2 0x1adc38c851a93bb) (w 0x25fc47f84769667 0x9d259ac4110892 0x189c3a34b37849a 0xf122d9c5b31673))))) (q (q (q (q (w 0x103c4bb4b3b8822 0x2cfe1a6852c967b 0x180a5a0c58704e9 0xec1744b438bb6) (w 0x2d1e1a4826f168b 0x23c25a4c17f097d 0x1abc18c4b4b887e 0x2d3606a83d08d5f)) (q (w 0x157a379c4910de5 0x9ca5a7c1a90936 0x5f413b4b518b02 0x2d56283855496a7) (w 0x4ec0a0849f0f91 0x231e46d88c696af 0x2d6637a86e90d22 0x208c41d85090939))) (q (q (w 0x22325adc2bb0582 0x2d7627b84fd0bd2 0xf425afc5cf0e15 0xd41744b61815a) (w 0x45c1ea834b16c7 0x13f42f34b6581a6 0x2da62e985ea96cf 0x2c6c137859d16c9)) (q (w 0x22dc4ff4b6b822e 0x2dbe28489fe96db 0xf125b8c2010c19 0x18425b9c2bf0576) (w 0x13e43064b758402 0x1c5c28c4b7789fa 0x128a5bcc4f70cde 0x79428c4b7b804a)))) (q (q (q (w 0x2dfe27d849e96fb 0x6925b3c4f716cd 0x17ba5c0c13d0276 0xb643804b8383c6) (w 0xa545b44b858a26 0x144c19a8a9096d3 0xf2c16c89c69523 0x12725c3cb73078e)) (q (w 0x5545bd4b898922 0xcec19f84a296f7 0x2df41b1871a9717 0x13e43054b7d89ee) (w 0x175c3074b8d89fa 0x2e4619f849c971f 0x2dfa5c9c5070bfd 0x28f42f44b7f89ee))) (q (q (w 0x2e5601d82c2947b 0x1be25cbc0230349 0x2e6600680170026 0x69a5c1c1e51705) (w 0x2ce40d445b38b66 0x1acc3a44b398b62 0x2e525cdc5b10632 0xce43804b958286)) (q (w 0x113c3074b9d866a 0x13dc27d849c973f 0x2e8e2eb860c9743 0x25604283970129) (w 0xcd619a83391149 0x2e9635b87190a2d 0xaca5d3c7270a85 0x88433a4ba9852a))))))) (q (q (q (q (q (q (w 0x4c3914bab8436 0x2eb642c8017001a 0xc625d7c0d316d5 0x69a376c4790dda) (w 0x252a4d7c2b5135e 0xeac1e24bb1971e 0x110421687ba9767 0x2ede09487a8976b)) (q (w 0x231a5dcc5db0c09 0x17c40d348c7916a 0x2ef616b83149777 0xba25dfc5d90f75) (w 0x2f061e883d3068e 0x1802060c0090182 0x151c2694bc38bb6 0x243648683c4978b))) (q (q (w 0x1c525e3c00d05d1 0x2f2e1398bc98d22 0x1ada47cc8f90565 0x2cea5e6c44f0892) (w 0x24f43314b3b8756 0x297646d8a5c927b 0x2f3e1d983eb07a1 0x12fa5e8c76b0c21)) (q (w 0x2f4e248817f1776 0x9a21c3c38708f5 0x29025eac1470286 0x1c025ebcb230522) (w 0x12725ecc4190a12 0x4c38e4bdb9156 0x9d25eec887002e 0x2f8634c8bdf916a)))) (q (q (q (w 0x1344265821314d5 0x85610a826a97c7 0x45a499c5cf1265 0x28fc1354be580e2) (w 0x23fc44f4be781a6 0x2fae20c863897d3 0xdec187835b08f1 0xb3c289849c97db)) (q (w 0x2fbe5b98816859f 0x2fc6339865d0315 0x9ca5f9c34905d1 0xaec1874bf5830a) (w 0xd043dd4bf7857a 0x2fee14c85e897f3 0x171a5fec0a301fd 0x1d225ffc5a307e6))) (q (q (w 0xe2c23c4c018de2 0x3016062826a9807 0x301e29a85cf11c9 0x652604c6c10ec5) (w 0x171a0cac5350b9e 0x173c4c34c0b8c2e 0x36c37b49878a12 0xf5a607c0d7181b)) (q (w 0x14742ff4c118862 0x30563b486109827 0x24961698bd71249 0x15725ebc7b701ed) (w 0x1abc3524c178e5e 0xbc457c46af871a 0x306603183a495f3 0x12d23a9c0490ea5))))) (q (q (q (q (w 0x141c24e4c1b8a3e 0x307e03180f6983b 0x1bbe116838f0ddd 0x308601d84a902e5) (w 0x5ca611c04701ed 0x309e1368c2594a2 0x12ba614c3b507a9 0x1332290c52102da)) (q (w 0x3052053c4cb014e 0x305644b853513e6 0x27f2615c495095d 0x30be3f98c2d85e2) (w 0x19261bd8649063d 0x12b2618c4e30b89 0x141c619c4d9092a 0x20c103808e986b))) (q (q (w 0x18546184c3794d6 0x27b64f684769863 0x168426c8495014d 0x168426c85c49873) (w 0xbb41af83649877 0xd7e46d88af0a72 0xd9628e88eb1861 0x29b461ec93f0aa9)) (q (w 0x29446104c3f8a6a 0x124416989689883 0x31161f486769887 0x28c6457897b1461) (w 0xf22623c4310c0d 0xea454a4c49956e 0x31360678af69897 0xf22627c1ef011d)))) (q (q (q (w 0x124424f49b19362 0x314e477860c98a3 0x100c1e34c558b9e 0x4fc1394c5787fe) (w 0x1cfa62dc13d18b3 0x9d462ec5ad116a 0x167a630c24518bf 0x91412f4c63892a)) (q (w 0x319e07e879498cb 0x1e52400c2991001 0xe41e84c6981ba 0x1c4425f4c6b879e) (w 0x19c4d64c6d8d1a 0x2dce20c8b72935b 0x9c413582511729 0xae2638c3d518df))) (q (q (w 0x11344644c738142 0x209c5a487e698eb 0xe2441984dd09d2 0xb0415d82bd061e) (w 0x121a63bc7110d62 0x286c3064c798266 0x1d8c3a88a1b8562 0xa6436087370d36)) (q (w 0x173c16082bf048a 0x121460c80f698f7 0x31ec3ff82810266 0x186c30b88331076) (w 0x31f62998c389833 0x209c52186111046 0x31fe60a86b10ed2 0x121a60ccc19090d)))))) (q (q (q (q (q (w 0x185c1fd8c81825e 0x32164d9881a9907 0xae2639c0cb18e5 0xfdc4784c878192) (w 0xaec15e8a3a9913 0x323612586929917 0x26aa647c37917ed 0x121409085cf0e6e)) (q (w 0xa6412282c1057e 0x1b404189e89923 0x9c24f4c82d0f72 0x32649c27d02ce) (w 0x23c04c8085073a 0x20cc3bb806300da 0x8644168229044e 0x8cc0474c95824e))) (q (q (w 0x3266634881a992f 0x91414c87371409 0x230a502c2c1057e 0x2b44944c9b80ee) (w 0x327609787949253 0x327e15f82bd07bd 0x31a66348ca19036 0x31a2651c0f90571)) (q (w 0x6ac2664c6995be 0x5c00682b8994b 0x1aaa654c393194f 0x3e43ca4cab8c7e) (w 0x2b7e56f83de995b 0x32be16082bb13d5 0x32c616082bd1691 0x321a654c3991951)))) (q (q (q (w 0x94415c40a18142 0x321e138826b02de 0x1b72659c4ab07a9 0x1a1412f4cb59032) (w 0xf7c3b886d4996f 0xa0c14887ff0fce 0xaf407b81170502 0x1e5265cc2bb057e)) (q (w 0x208c65c8cbb824e 0x206c172802f006a 0x32c21f8bcf07ae 0x85265ec2b907f2) (w 0x32fe15482158502 0xf14660c8190da1 0x330e12282bb057e 0x206c36388af0cd1))) (q (q (w 0xafc15e83f3078a 0x330c3ff4cc58576 0x173439b4cc3997e 0x11e2663c2c1057e) (w 0x1ba43b482b50aa6 0x1b7445789f30d46 0xaf464c8669089a 0x31a441b86151066)) (q (w 0x45c03687768aa7 0x206a664c1210246 0x1f9c334828317fe 0xad43608c950daa) (w 0x176c66380ff0d32 0x33242a986030b9a 0x319c16082bf057a 0x31a441b80c3048a))))) (q (q (q (q (w 0x24bc15945538572 0xaf406e881b0cd2 0x231c34c4669902e 0x27a404782190562) (w 0x48c237877700c6 0x41408080ff0cd2 0x30c2a982910512 0x330c2078cbf0ffe)) (q (w 0x20dc65e88170572 0x32080cc6718d2 0x320c246845f068a 0x320a082c61707f6) (w 0xa2407f8439023a 0x3fc0958104823b 0x10e430386030bb6 0x207c08e8617105a))) (q (q (w 0x31a441b8c670202 0x185c4c441018572 0x2b5466280f6820b 0x10fc08188170502) (w 0x207c06782a9081e 0x2c7208ec597020a 0xa040938c87113a 0x3fc15480cf023a)) (q (w 0x319c08080a9051a 0x2a615c8c69106e 0x9aa080c6850e11 0x1d7c24e411d8502) (w 0x154e36086888513 0x1d12334c5a10b85 0x32b4054492f87ea 0xf441a383d28153)))) (q (q (q (w 0x46608c80f693d3 0x15403183110eed 0x2812188c2bb057a 0x48c3bb4c838b9e) (w 0x1ffa188c0630622 0x32ec07b82811906 0x31cc054883b0622 0x31a441b83f90572)) (q (w 0xd465c88228623 0x103c1eb82e5005e 0xecc40d8cbb0622 0x20dc1fc82b918e6) (w 0x40412e431198d2 0x91414c815313d6 0xa0c14087e70ffe 0xb94017882301ee))) (q (q (w 0xc441e883d30206 0x20ec16082bb07f2 0x31cc63488370152 0x1d744cc41038572) (w 0x32b4081881e8623 0x31ce12287fe8207 0x1ffc65182910429 0x1cdc2f58243048a)) (q (w 0x20ec16082bf0b9e 0x10644b7875b0d8e 0x205c41d881f16e6 0x89c15a42158f2a) (w 0x31a410a8836990f 0x32a2081c0a90206 0x27ec40d4215905a 0xaf4222879508ba))))))))) (q (q (q (q (q (q (q (q (w 0x85464849fb857e 0x31ec5028833081e 0xfec14087ff140b 0x173c5024c918b9e) (w 0x206c5508c9e940b 0xaf408c80dd00aa 0x2ab2050c0a10576 0x28c5fe82b9051a)) (q (w 0x28143ff80a10266 0x20ec4fd83fb1922 0x4663598bf68143 0x27ee25d828d8e26) (w 0x28162e78c09113d 0x14d445f8a710975 0x2d6a5fec2c1057a 0x173c5fe8827158a))) (q (q (w 0x319c0504c919076 0x40c0548c69106e 0x2a612286c08143 0x170a081ccaf0fcd) (w 0x19a2633c5a109ba 0x103c2424c9589b2 0x157c2f3812106f2 0x1a8c3958759056a)) (q (w 0x2d6c38488ab0e0a 0x328e41d88230a12 0xf9a654c42f07ad 0x168c1f24cad80a2) (w 0xecc1f58cac87cb 0x2c2c25d4caf8b46 0xaf430a88330a6a 0x186c2e14cb98582)))) (q (q (q (w 0x134265dc5a307de 0x168c17f8cbd809e 0x330e28e84ae997f 0x33164f082e70961) (w 0x22b624e88ad0aa9 0x2aea664c52b02e1 0x2aee15f82bd18ee 0xa0c41181030ffd)) (q (w 0x18442998c39133a 0x1b544f988ab0ed2 0x113455d85a10b92 0x1c145ad41039366) (w 0xc3c23683c49997 0x22bc359896f1412 0xaf44f586ff0e0e 0x333616082bb057e))) (q (q (w 0x20ec41985cf17f9 0x334630b861b199f 0x170a669c267095d 0x234c608858f094a) (w 0x147429182e891a7 0x130c2c08bca8a47 0xb0415e853517fa 0x5fc4e044c382fe)) (q (w 0x20cc11d857897fb 0xe2c1c485330eee 0xaf418784bb06f2 0x7422bcc2c10576) (w 0x185441d89b3137a 0x97a4dec2bf057a 0x160462f4cd5815a 0x3366063895a99af))))) (q (q (q (q (w 0xf4266dc3b307da 0x11d266ec40b0812 0x23bc3074cdf86f2 0x28406d879491df) (w 0x338657686068143 0x206c2d6895d193d 0x327e06f8ca092bb 0x2572650c53518a9)) (q (w 0x19ec12e495d87e2 0x12bc2ff814b198e 0x9144a2851d0522 0x1864569883a998f) (w 0x338e242848d088a 0x123210ac0130429 0xedc1e84ce58266 0x329e0098ca699cf))) (q (q (w 0x8525e1c51d1785 0x1e5210ac393105a 0x20b46534ce988be 0x33ae0fd852e994f) (w 0x12c23cac4590f29 0xafc4944ced892a 0x338a494c8170576 0x2fbc2078133191e)) (q (w 0x1d043a4890f0d66 0x329a671c95d0b5a 0xf6c40d845708b6 0xaf46478485088a) (w 0x8b41584c8f857e 0xa4464780710eee 0x103c09981110226 0x243c45786b317de)))) (q (q (q (w 0x1d0439f87490d46 0x24a405085ad0e96 0x24a6671883312ba 0xf5c088834b191d) (w 0x22bc21980a1018e 0x16b43a486b30e7e 0x24a664e895d1252 0xd141e785950bfd)) (q (w 0x22ac648495d8682 0x32460998484991f 0x4bc2344ce3886e 0xc84246894d19df) (w 0x1d8a678c281064a 0x111441d889f191e 0x10dc678861b1066 0x33c430b828119c6))) (q (q (w 0x20ca647c43719c6 0x185c30d883b18f6 0x323c3ff8ce519c7 0x8a45f84c8f886e) (w 0xc41587b5044a 0x285e14d8a168007 0x2fc64948c8f106d 0x323e26e8cb1104d)) (q (w 0x33c6116838d0ab9 0x33a63ca8ce9194d 0x2fc46748c9d0915 0x33d60fc852e99e7) (w 0x13843f382291945 0x109c2064cf789b2 0x33de67b84c699f3 0x33a466788270b42)))))) (q (q (q (q (q (w 0x20ec41987ff0b9e 0x33cc30b861b19c6 0x2fc6494883717e2 0x327a674c3b91959) (w 0x1aac5fb4c9f915e 0x327e5f88379193e 0x31ac1e880bb0571 0x209a679c423076a)) (q (w 0x334441987ff19ee 0x4cc243861b19c6 0x1784050840d0b9a 0x306267bc929106e) (w 0x243c1e48c9d015a 0xeec1978bf70d5a 0x33cc40b842719ee 0xaec15f87b9193e))) (q (q (w 0x2fc41bc8929106e 0x135441343bb8656 0x25ec0d38cb102ee 0xc4c35a86ab0cda) (w 0x20cc3bb822b00b6 0x8541ca836b06ce 0xaec15e83bb194e 0x2d6a1ddcbf106f2)) (q (w 0x32c40bb8827150a 0x19b4455897b034e 0xc4c35a86ad0d56 0x20cc3bb822b00b6) (w 0x329c10a839506ce 0x17841bc82bb057a 0x164c2cc8cf89833 0x2fc460c80a10776)))) (q (q (q (w 0x33e21ddc929106e 0xeec050858b0b1e 0x2fc449488371832 0x2a1451188228777) (w 0x69c6588177104e 0x1aac336890f12f6 0x16c18986b50d5a 0xd9c41987770456)) (q (w 0x205c6538215072a 0xaf42078431084a 0x30661bc82bb057e 0x2a1426a85931041) (w 0x69c6588177104e 0x1ad4355866d12f6 0x1ddc115805b0626 0xe541b583671066))) (q (q (w 0xaec15e8ca7042a 0xe9264ec61706f2 0x17642ff8567026e 0x30642438c9d0656) (w 0x20ec30b8bf10b86 0x306649488370776 0x14d465889410ab1 0xe5441987770456)) (q (w 0x10342838ca7042a 0x185c1bc80a10bfe 0x2eea206c929106e 0x1ddc1158cb100b6) (w 0x329c10a83951066 0x209c0bf840d084a 0x30642c5858f0b42 0x24a441b83bb1076))))) (q (q (q (q (w 0x1e5465343bb97e2 0x2fc41dd840d86d2 0x186c27485c28777 0x20822acc929106e) (w 0x20cc63d883b084a 0x176466585888f2b 0x170c27387950b9a 0xafc13f87ff048a)) (q (w 0x20dc2ac88330582 0x171c1dd87e71252 0x17222c4c929106e 0x9fc413879589c2) (w 0x185c67187ff199e 0x20dc2ac85891777 0x15661dd87e71252 0x171a2c4c98b0d55))) (q (q (w 0x156410a8bbb0506 0x1f9c5f88929106e 0xaf44fd43bb8776 0x209c2acc5350582) (w 0x2fc41bc898b8b42 0x27ee49488370776 0x27ec4198cf90429 0x163c2c58bf10142)) (q (w 0x2865f8840d0776 0x856141898b0b8d 0x20cc1bc8929106e 0xeee5f880a10732) (w 0x16c18988c70d55 0xaf422283bb0fce 0xe6c3bb83790576 0x1a721ddcbf10142)))) (q (q (q (w 0xadc189840d9386 0xa0c3f3822900b6 0x181c2c582911816 0x48415d82bd0bfe) (w 0x30cc413498b890e 0x22ac4bd8b5b1962 0x16c18986ad0d56 0x20ca4fdc2bb057a)) (q (w 0x27ec3f34215842a 0x20dc1dd898b042a 0xd041a183791252 0x1ddc1cc8833068a) (w 0x8565f880a10736 0x33444138c331945 0x11f441d85cf045a 0x20cc3bb82150c2e))) (q (q (w 0xd041cc83450736 0x24a441b8bf10142 0x286494883707f6 0x1ac40508c8b103d) (w 0x171c1f98c84842b 0xaf427682810b42 0x85436c854d057e 0x8560cc80a1103e)) (q (w 0x1364413828d1961 0x28440f8389042a 0x27ac08c8706842b 0x130c41384d91046) (w 0xb0415d82150ffe 0x466050881f0712 0x2fda10ac28317fd 0x207c1c482bd0b12))))))) (q (q (q (q (q (q (w 0x209c27388230142 0x46608c87e709c2 0xaf41c48cab17ed 0xa36050881f057e) (w 0x206a1ddc2290ab9 0x46608c828d07ca 0x11342d08cb9104d 0x28440f854d0c42)) (q (w 0x40c413428d8232 0x172414187e70986 0x28440f82bf057a 0xe2463f4103851a) (w 0xf6c40b86d913e6 0x113415f82bd07f2 0xa3455d8102851b 0x40e050881f089a))) (q (q (w 0x972146c29904b9 0x18821f2c14b12be 0x46423ec54d0bc2 0x1a445e841198142) (w 0x87c00182728987 0x18345d1855d0b02 0xaec2a8849c8007 0xa0c2e445898582)) (q (w 0x168c27083f30eef 0x9d464682b09253 0xaec41587b513d6 0x31cc13a482b8582) (w 0x13841f985c904fe 0x157c286882b0fce 0x14ec61c88230b12 0x236c39980030a66)))) (q (q (q (w 0x1acc35186911156 0x2fdc35a86ad0d56 0x209c081881b0b46 0x28440f83890ab2) (w 0x240430840038232 0xafc2268a048207 0x914050881f0582 0x270440d41199036)) (q (w 0x28440f82bd17fe 0xa0426e882702fe 0x1c3445589eb0ffe 0x13a43f382c1191e) (w 0xc41984e31046 0x74464c45598576 0x1d9c2ac86151076 0x13a43f38c8f0e22))) (q (q (w 0xc41980a1103e 0x16260638bce8ab3 0x320c2078419102e 0x207c2d1899d0ffe) (w 0x185441d85590142 0x206a415c0031066 0x28440f882b137a 0x170c415c0031066)) (q (w 0x2ff4413498b8ab2 0x207c15e898b0b42 0x172c14187e70142 0x170a4c5c5591056) (w 0x20ac4c5881b0b46 0xfcc08c45598ab2 0x46614087ff0ab2 0x206c15f82bd0c7d))))) (q (q (q (q (w 0x1564050881f07e6 0x17fc2c98cc68c7f 0x18fc3638bef081e 0x208c08c883b0a3a) (w 0x171414087ff199a 0x206c4de83f9102e 0x207c001883307e6 0x2fda08cc5590142)) (q (w 0x225c51186b308da 0x208c36686d90e26 0x138c63b8c8f104e 0x207c15f811909ba) (w 0x205c00188330142 0x15641f9881b07f2 0x1f9c274816a8233 0xfcc40d89bd0232))) (q (q (w 0x28440f80031066 0x15e43f341198ab2 0x1b6435887111962 0x16842dc88271366) (w 0xfcc40d89bd0232 0x207c15f82bd0ab2 0xe00188330142 0x2861ce80710131)) (q (w 0xf3a08cc2a91289 0x15242b9416b887e 0xc6348836857b 0x156618183e68007) (w 0x19da2bcca6b0999 0x69a2dcc0cd07da 0x31c1e9463f82ee 0x1814283855e8cef)))) (q (q (q (w 0x11141bc8488902f 0x20ae30c8944904f 0x2e4a4c5c3f90b8d 0x1b024dec49d081e) (w 0x18542e249fb84b2 0x2aee21883ce940b 0xac25adc0cd04d9 0x13745024bbb8432)) (q (w 0x59c05c826c97a3 0x2fc60fa817097df 0x4c00680170df5 0x30c37d4bf79092) (w 0x11bc4e24c19816e 0x31a62e789911342 0x31ce0b3824f04d1 0x31de0c782310379))) (q (q (w 0x299a56fc3a915bd 0x31ee26684cf0b4a 0x2c1c178819d0629 0xcfc1ff831e98ff) (w 0x32161fa85c29907 0x7cc645c03b02e1 0x323e2578c8d895a 0x14744a285ff0b26)) (q (w 0x48c3b64c998c2a 0x7744f38bb8993b 0x2bc0588630993f 0x329e20c8a409947) (w 0x2f76443800d17b9 0x8a413985f31661 0x11344c645f38fb2 0x1a444f9876b1963)))))) (q (q (q (q (q (w 0x11344504cb98d1e 0x12fc2f88b30998f 0x1f343ec82f10452 0x50409e84d909c6) (w 0x332e17889c08be3 0x4f42d08ccd8f9a 0x333c1fd87c4999f 0x4ec09f828c99a3)) (q (w 0x338e06e878c851b 0x8a43b780690f59 0x1a641584cf3845a 0x9cc67dc8b519ef) (w 0x68267ec13f027a 0x19c34687ad0c4e 0x4f406b813904ee 0x11c02a813b027e))) (q (q (w 0x11344e240478f1a 0x1f142e78ce30f82 0x1f6430a861b0fc2 0x4fc09e804719e6) (w 0x4f465c8276808f 0xa043d84cb9827e 0x4bc3f080f7051a 0x32e43e283fb0c2e)) (q (w 0x1f0413b868912be 0x11c09f813d01ba 0x1b4a023c0ad0f1a 0x24241f046d38752) (w 0x1f343c6c2f1160e 0x1f3265cc13d09c2 0x2a4c25f4ce38a6a 0x4f417884be9527)))) (q (q (q (w 0x29345ab4cf38282 0x1f2411485091662 0x293627084d90f5a 0x1ef467fc3f915c1) (w 0x12841d382cb05a6 0x4ec09f88ab0d82 0x11345664d018282 0x341616984a09a07)) (q (w 0x341241ec0d51079 0x1f72683c1410276 0x4dc04b4d098b62 0x33cc3e64d0b873e) (w 0x317662e82729a1b 0x2ffa687c13f027a 0x343c3ee8d118c2e 0x343e68787dc9a27))) (q (q (w 0x2cc2689cd130502 0x10c42dc4d158452 0x1f345e58cf29a2f 0x4fc09e8c0b0b42) (w 0x9b2689cd130f82 0x344c6874d198b3a 0x4f430c85f29a27 0x4f449e4d1b827e)) (q (w 0x5c09c4d1d827e 0xd3c202800d0026 0x264245848d06ea 0x1dbc09b839f1a16) (w 0x1f6402a8219044e 0x347468a8b811662 0x9f43d68d1b0fa6 0xfec68741399a26))))) (q (q (q (q (w 0x33443e041398272 0xd3e4a685cb0b8a 0x16843e6844d0f19 0x113465c476f827a) (w 0xf723b7c76f0b8a 0x1dbc3e4478d942a 0x1f0409c87c509ce 0x33ca3b7c27f17fe)) (q (w 0xbc450486d90e22 0xfe43e687bd089a 0x25c42e585a10fa7 0x9fc5ff87c10ede) (w 0x1f023b7c1390f8a 0x17142d185a10fa6 0x4e43e282810b96 0x2e060b68a588fa7))) (q (q (w 0x343265cc12108f5 0x2cc411487d909ba 0x1eb434686270e22 0x1dbe62d87d30ede) (w 0xa043b78bff0f81 0x34543d6476f9a1e 0x1f7430a827f0fb2 0x22d4313873f0b62)) (q (w 0x4fc139876f0d1a 0x18543ec47d3827a 0x12f42d885350fba 0x1a3445a87110e7e) (w 0x50409f813d04e6 0x2cc619e830e8fbb 0x29fa685c68d18b5 0x157411487ad09c2)))) (q (q (q (w 0x184422687c10712 0x1cbc13986910ed6 0x1f1409f813d1a16 0x18543ec85a10272) (w 0x1a5414e4d0b8ede 0x1a443b5897f0d6e 0x4fc09e827319fa 0x1f443da81c90386)) (q (w 0x4e43e285e104aa 0x14e45ab85510a16 0x1f243b786150fb2 0x1f1468585331872) (w 0x1a4462d41398272 0x343c09c87090387 0x1dbc3e987dd0f9a 0x4f430a85f28273))) (q (q (w 0x2c2c25e41c9827e 0x17ce1408bfe853b 0x1a5626e8a4d0fb1 0x9cc3b7c68b0c19) (w 0x1f8409f813d0b9e 0xd2417347b58272 0x138c68087c88fa3 0x168c2e385c90c42)) (q (w 0x4e43f085cf0502 0x9cc34483f308d6 0x1f623e9c13d027e 0x172430d869519c6) (w 0x1f4c3e283ef129a 0x168c09c87e10f6a 0x1a5468647b58502 0x1f342d084c68d2b)))))))) (q (q (q (q (q (q (q (w 0xd3c30d87d90a6a 0x1dac34a85cf0c1a 0x316c34686910e22 0x1ed43e081390fc2) (w 0x4fc1d486c0869f 0xa041a746958282 0x14243eb8664869f 0x1f840a0813b1a2a)) (q (w 0x137466647d38272 0x17c43e487d30fb2 0x1f041a787c5027a 0x2abc67947d38f6a) (w 0x1f643e487cd0a12 0x1eb427484e709c2 0x1f840a0813b0fa6 0x1f4e3da87c10272))) (q (q (w 0x1f5e543859116b5 0x1f762e7844d0c15 0x113434a87630c1d 0x1f143da87c10b9e) (w 0x4e609c87e1069e 0x4e43de8ccf150d 0xd3c3e287d30502 0x4e668787b50f82)) (q (w 0x11ea1a7c41911ad 0x63c5e246958716 0x1f4e1b78a668f6b 0x257c146494d899a) (w 0x3162526c1390f62 0x293609e8a4d0d12 0x2abe2d084dd150d 0x172a585c97d1a0d)))) (q (q (q (w 0xa444bb4bc587f6 0xd440fd852c92ef 0x3336226847498b3 0x1f2456c8d150fb1) (w 0xa44301840f1446 0x257c487862704ba 0x4fc62d86890d1a 0x316e09c87b10276)) (q (w 0x1734360868913c5 0x1ec40a0813f027a 0x1f841d48c5b0272 0x22d44f14c5b949a) (w 0x3454671c663199f 0xa0c62d87ac99fb 0x2c2c6794d019a1e 0x138427387cd0f92))) (q (q (w 0x171466885ca9617 0x340462d87ad1616 0x11c1304b0b9a1e 0x4e43d8813b027e) (w 0x11c667867a808f 0x316e09c87b1027a 0x180a585cd0f1616 0x974667c291087e)) (q (w 0x162c139868912be 0x1ec409d813f027a 0x1f8458587bd0272 0x2c2c3de8301149a) (w 0x33ce2ca83d499a3 0xa44056843f1132 0x1a22680c2cb0a0e 0x246609e82731232))))) (q (q (q (q (w 0x1c52668cc5b19a1 0x17c46684d0b8d0a 0x2d5c68084a08be3 0x1a14455826104ba) (w 0x1f3458387150e1a 0x4f427384e10f92 0x1ec40a0813b027e 0x1f8458587bd0272)) (q (w 0x26a25abccd1149a 0x4f42ca86010522 0x2d5c3d681c9027e 0x127c2838a4d0fc2) (w 0x4ec0a081c30e12 0x24620e4c1390f62 0xb2c0e483d3015a 0xfe40e187090942))) (q (q (w 0x1ef40a0813b027e 0x72609c87b11616 0x1eb40e485f10f91 0x183a0e4cd0f16ae) (w 0xda424645f1889a 0x22bc46d8cb09233 0x29362d6873f1353 0xcfc585c3370abd)) (q (w 0x334634889e296af 0x138c3e48d070e12 0x168c09e83f30b86 0x4e43d881c90f82) (w 0xa6420c83109a03 0x11c3f087c50d0a 0x1ec468086150c36 0x103c2c440478272)))) (q (q (q (w 0x1a143ae89990f8b 0x18543f08299051a 0x7243e080470f7a 0x12fa680c1390f62) (w 0x1c140d284a10612 0x19ec340897b0c4e 0x5060a0813b027a 0x9843f080ad12b5)) (q (w 0x1f243e68141051a 0x340450584e309ba 0x4e43d8813b027e 0x11c3de83eb0766) (w 0x28aa09dc1c90f82 0x4ec3d684e90506 0x7243e080470f7a 0x4ee1d98cd8808f))) (q (q (w 0x33f43d6413f87d6 0x4e43d8813d042a 0x11c3ec81c90f82 0x2cf2023cd0918b6) (w 0x1d2c02341398522 0xec17340478386 0x12bc2568441027b 0x50656c85930c0e)) (q (w 0x122a0e1c43519c1 0x29b20e4c137073e 0xb04249421594e2 0x124e16086b8851b) (w 0x1afa35cc2c10d79 0xd4467542c18582 0x29e2d080a68d7b 0x318a35fc34312b9)))))) (q (q (q (q (q (w 0x18541b247ad8b42 0x1ec626f8c7686cb 0x2fba3dec4f71905 0xa043eb47c184fa) (w 0x1ed626f87b48f93 0x2e1239ec4290e79 0xcac3a647cd883a 0x1f5e06688c08e9b)) (q (w 0x25423ecc4f71665 0x114c1af47e18b16 0x118c195846686bf 0x133c2c684d288c7) (w 0x133e12887c088cf 0x2e72060c3b70181 0x138c64c44d3866e 0x230619b8a908f83))) (q (q (w 0x305219ac41d0669 0xdf41af4951889a 0x249e0a9892686bf 0x271c65189dd0789) (w 0xc541c0837b00ae 0x257602380b1061e 0x27762088417063d 0x462505c49113d5)) (q (w 0x165465941198872 0x10fc3018607148e 0x2fca538c0d30552 0x181c2ca83d50076) (w 0x34c1548953148e 0x27ec1e44a91887e 0x288c09c8a029667 0x1d0448788ab0ee2)))) (q (q (q (w 0x316408b41398b5e 0x33425c2c607167b 0x24f40d14b9d82fe 0x31660bf8ce297df) (w 0x2e7438483090941 0x12fc62c8309834a 0x31660a9849102fe 0x12440bf8309097d)) (q (w 0x316e0ac82608613 0xb4c545ca8b0789 0x5fc13b4c638752 0x2409580fe98ef) (w 0x2c6c0b98115022e 0x17642168952822b 0x32662748a049907 0x50630a851d0281))) (q (q (w 0x1ac43828c7f0941 0x288c36386cd12f6 0x2d6a659c4910752 0x163c2c88ae11882) (w 0xfe414080cd0b8e 0x33861a3813c9883 0xd942568ce3895e 0x328c4ee4ceb8a3a)) (q (w 0x33f60238a230792 0x40613081010941 0x12f2680c28704e5 0x12a417448b39166) (w 0xbc425d4d078076 0x2e62686c4911a13 0xa9c3034b9990e6 0x9f46024d0f8a4a))))) (q (q (q (q (w 0x16a4600847a980b 0x344e17883de9803 0xf1268ac24d04ed 0x22dc487841d145e) (w 0x189432380b29a37 0x32460f4d1d808e 0x3346128b5a983f 0x347e4ec870a984b)) (q (w 0x348606d80d70e71 0x128424e81e90a31 0xa646344d238b06 0x5c00c4d25848a) (w 0x349e3c28013001a 0x181248cc919090d 0x10dc2444d298872 0xfa455d4d2b8732))) (q (q (w 0x15740f287d89a5b 0x24045364d2f8aaa 0x34c614d85ea9203 0x34ce1228be10561) (w 0x252a69ac6211315 0x128424f833d0a1a 0x11443054d37808e 0x335c3064d398baa)) (q (w 0x1144229894a99af 0x1a8c1584d3b808e 0x3269fc75d1a7b 0x170a6a0c39b072a) (w 0x2a7a6a1c5a30c2a 0x11c3bc4a9f808e 0x5ee023817a8ef3 0x12312c0470c49)))) (q (q (q (w 0x11c4e34005808e 0x18c60238630938f 0x18ba315c0470c55 0x11c33a462f808e) (w 0xd8e02383628ceb 0x18a2339c0470ce5 0x11c0e54629808e 0x2e1e0238b868397)) (q (w 0x252a5d8c0471761 0x11c5d5494b808e 0x1a4e02386929757 0x328a5bec04716f9) (w 0xfb442e4047808e 0x139c4374ca387f2 0xfcc41f4d4589c2 0x213c30a884a9a8f))) (q (q (w 0x14e429e887e9a93 0x35361fc884a9a97 0x197e317865f0315 0x1c826a7c62f0ce9) (w 0xbcc390c5430c56 0x354644b89b306ba 0x351e2d38ca31a8d 0x13a42708add10fd)) (q (w 0x214c0a987ec95bb 0x3556023831e9aa7 0x57432cc62f0cb1 0x355e1f78c0a82bb) (w 0x15726acc3891309 0x11343084d5b8712 0x3400987389abb 0xc7a6afc867002e))))))) (q (q (q (q (q (q (w 0xbb41874d618c62 0x1dbc4f14d6386f6 0x9823b7c1850a7e 0xb40dc426182a6) (w 0x7e408b4d65837a 0x51451941f983f6 0x107a519c46703f7 0x5726b3c66f0dbe)) (q (w 0x57612e825f0046 0x35a622982ed07b5 0xbc417980470d71 0x35b610085429ad7) (w 0x3da6b7c2cd1ac1 0x35c6173802f0072 0x18340d189d30ec9 0x274e2e7853502fe))) (q (q (w 0x18026b9c4390c0d 0x12ba6bac4ff0a0a 0x13fc19384ad027a 0x5dc26a413d8a06) (w 0x35e646d81d09aef 0x299a6bdc5a90e7e 0x1674570404b8096 0x334611826b18de)) (q (w 0x14040d88ca49afb 0x14c2654ca58a06 0x140c2808d7f899a 0x360e2d7888a9b03) (w 0x3da6c2cd75111d 0x5fc4f14d87813e 0x362e29a8d5a9b13 0x236c6c6c5cf117d)))) (q (q (q (w 0x364629a89869b1f 0x364e25b85a709e1 0x3341e682530b3d 0x16d407b8d871ae2) (w 0x12cc6c9888b0b7a 0x69c0a58055095e 0xc9c0ed85050346 0x364e3fb850309fe)) (q (w 0x168c65783b30ab1 0x32be288894a8ab3 0x9b26cac5851a11 0x3743d24d97818a) (w 0x198c4bd8c589b33 0x32ce1698cb298b3 0xc3a6cdcc590345 0x22644474d9d85e2))) (q (q (w 0x36860a584ae9b3f 0x368e27f85050bfd 0x322e2578c8b0959 0x369628184ff03a6) (w 0x369e158829104dd 0x219c30d839f0ae1 0x13fc28080a71b53 0xf645334dab8a06)) (q (w 0x36045354dad865a 0x14042818daf899a 0x2b7c4244db183b2 0x111409084850866) (w 0x169442c889f1262 0x236c10c82eb1b62 0x186444785ad0e7e 0x140427f839f0ae2))))) (q (q (q (q (w 0x8f411f8dab1116 0x29aa56fc1d903a6 0x14042338dab809e 0x1445334db183b2) (w 0x36d619685a51b67 0x36046d683f110b1 0x2b7e6d88adf1b6a 0x5dc63dc05118f5)) (q (w 0x140c19685011382 0x36c41758adf10ce 0x169417f85789383 0x76428089c110b2) (w 0x36122bccdb10a06 0x34724e0c2910532 0xa644474adf905a 0x2b7c09cc7710272))) (q (q (w 0x1a441d483c9166e 0x16ac3a0890f0e96 0x2b7e02c805705a6 0x21642d28dab09a9) (w 0x15b4281850115be 0x135c43984dd1116 0x7640e9823f0af2 0x2b46d34adf8fee)) (q (w 0x203c4e385910792 0x54c1ab84d309aa 0x5dc0be814b02aa 0x69c0d483150632) (w 0x140c27a850115be 0x19b43518219105a 0x1acc3a0890f0e96 0x137444585ab0e92)))) (q (q (q (w 0x135c43982d30fee 0x7640e9823f0af2 0xf2459b8d1c95bf 0x1643a58691105a) (w 0x1acc169831500ae 0x16ac3a0890f0e92 0x222c56f82eb0fee 0x8fc26b887309ba)) (q (w 0x36162bc81d903a6 0x12840cec19d04e5 0x369e16985870b06 0xc546d381391b09) (w 0x15b41698adf05d6 0x1d04455874b0d22 0x222c2d587490d66 0x15e426b887309ba))) (q (q (w 0x1fdc0ec81d3047e 0x1d2c3518bba8273 0x36164458adf8b56 0x74c11f857909ba) (w 0x37442c4da783b2 0x10cc2444dab889a 0x36ae6d587a49b5b 0x4846d68db190ce)) (q (w 0x223c44f82b5088a 0x21246d382911aea 0x1cfc35188db0272 0x15bc44585ab0e96) (w 0x8fc2bc84dd0ada 0x4e610c81d903a6 0x223a2b7c4e11b05 0x157c20785090bfe)))))) (q (q (q (q (q (w 0x1d1c378872f08ea 0xe2431185a90e92 0x137c4458873110e 0x13fc28284e109b6) (w 0x36c443381390432 0x21cc49684ae8af3 0x140c27f81db03b2 0x24b663d846683b7)) (q (w 0x140c2808579065a 0x1cfc3488a5c98f7 0x360e2d68a5d8e96 0x222c6d88c7b02ee) (w 0x219c2808579014e 0x294c13945798a06 0x5dc0d681ab0562 0x1a4435181390432))) (q (q (w 0xcb4280892d0e96 0x34a444741ab8a06 0xac4148892d8532 0x1a8c10c84ff0a0a) (w 0x16b40d5874b101e 0x2b1c40741ab8af2 0x1a440da8ca511aa 0x1d2c35182b10522)) (q (w 0x86409c81ab0ade 0x9a4496880e94a7 0xa4452981b10b22 0x15bc3a586a30562) (w 0x13fc28281ab036a 0x6ae2bc81390432 0x6b42e483ef14cd 0x13842668d810996)))) (q (q (q (w 0x14040d5888b0b42 0x15e409c8503065a 0x6ae1d98d2c8273 0x6b621883b318d5) (w 0x6c629a82f11461 0x30122b7c13910fa 0xa646cf45798522 0x24b627f85050522)) (q (w 0x1d2c3518bbb027a 0x96c1e54a538b5a 0x14dc0c38afa98f7 0x13d44a589c716f2) (w 0x221a0c3c3ab105a 0x2e7c4338619117e 0x103c19f8607030e 0x5641e483cb0afe))) (q (q (w 0x13fc250849d04b6 0x25ec3a088ab121e 0x12442d6873f11b6 0xa5c148813910fa) (w 0x212414c888f0526 0x24b442482d3125a 0x8641588a5310e6 0x61e2d6874b0d46)) (q (w 0x294e2d48d3d0e95 0x15e412188190e95 0x61c4078adf0b52 0x79c0f5849e830f) (w 0x61c1fd888a8af3 0x8ec30a83a29033 0x25444fe8887111e 0xfcc42c83a905e2))))) (q (q (q (q (w 0x13fc19683270a02 0x2124433813910fa 0xa4c14b83628747 0x61c1d1888a95bf) (w 0x229c44b43a39032 0xe8a40cc8af11b6 0xe8e0c3888b07f2 0x9aa48bc9170561)) (q (w 0x23c40d780f70216 0x16442c787c9019a 0x34ca3e4c283150e 0x8643e4880f125a) (w 0x361c01b86968f93 0x1e9409680db01ee 0x185412080690376 0xa0c2e581d903a6))) (q (q (w 0x24b61d181871116 0x62429e80470f79 0x183c12f85e91332 0x257c45b89e30c1a) (w 0x1a6434d88b511b6 0xa642e782450562 0x864416892d111e 0x1f24424813910fa)) (q (w 0x1f260c3888b0746 0x314496c12701ed 0x203c3d28d97035e 0xa0c2e485910f92) (w 0x61e0c3888b0746 0x6be0bf81531b35 0x168c4338ccb10b1 0x21f42e585c90c36)))) (q (q (q (w 0x203c1d1c2810272 0x8fc10c8873035e 0x21f40bf81d903a6 0x36923e4c7f70272) (w 0x21f40bf87c90746 0x74c11f87f70272 0x9240bd43a383b2 0x61c1d147c9848e)) (q (w 0x15c42078cde8747 0x223c37486151b46 0xbc444b89fd115e 0x212442c844d0752) (w 0x13fc28083f907e6 0x8fc1d1813910fa 0x36a40ec81d3030e 0x8fc11e84ff0a02))) (q (q (w 0x8f60ec81d3030e 0x2164689858718ed 0x22bc3a586911b32 0x4e443e85ab0e7e) (w 0x61c3fb823d1116 0x8f61698a0a830f 0xe8e12e815310e5 0x1a5a1f0c2f107c1)) (q (w 0x2de66c380db135a 0x179a32bc6570ce5 0x9e2652c5d1082a 0x2c1c38a8ccb8d22) (w 0x138c43987f702fe 0x61c0ec81d3047e 0x2ff266fc13910fa 0x34f643e8d2d85e2)))))))))) (q (q (q (w 0x8640d785f3101d 0x15b43fb813910fa 0x74c11f84e310e6 0x337c42c818703b2) (w 0x219c6d58d5883a7 0x8646c8888f1aae 0x14d42738873036a 0x61c0e984e9110e)) (q (w 0x6d62d1813910fa 0x10c442483a91445 0x185c6d1840f19bf 0x155c4338509111e) (w 0x25ec48787291ab6 0x124410c8d090e1a 0x221c29a84e710e6 0x21f40c381d309d2))) (w 0x1d38272 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1769950938648330244),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(35,15089819494550180372486),(37,117661570228361),(74,72845418376549429549342860),(80,8892253978219376681096),(83,9187550532977523703905),(84,1878068121400131637),(96,1026939476591943827),(128,30528992813381748808515604),(129,495449291633590304),(130,1139548161390158005),(138,37887561966790434683153743409923268756),(140,9445872508951536083125),(142,1121499673456427156),(156,15772475569),(157,139102718189781),(158,129208187396308),(159,139104932782293),(160,76473745654669071571648700),(173,10773132750418941878276),(174,51177306242105847302383458256748167174),(175,10773348927599370608644),(181,1139529467276443844),(184,810742502202318980),(185,1026915284316102788),(186,1026919682631049348),(189,2150190453584585897409895756611588),(192,633901773084911518939671339176),(195,129208186970278),(197,10847144907794660253702),(202,4612194984565821653040),(203,126455515504774),(206,1396143375027314697),(213,1139534415213011140),(214,9335065929974877429893),(215,463926290513526825),(216,227056735281239),(218,1121525514261373094),(225,77380587521266241387331744),(228,9445818456959444779153),(229,1769972931565568044),(232,210015110307927),(233,1121525511711146071),(237,1058473467928977508),(248,9445872477612233072813),(252,1067474069577007252),(253,8634116660276118233255),(258,15680227885003563122702),(260,7047444454062500708488),(264,210562785665094),(266,1616859344019447902),(286,13134545706773861802025),(297,102266662445202),(304,11363649242107862130708),(324,1724938037689598020),(326,222108194734179),(327,1108009767241474203),(334,495452590437023782),(342,1135011022027194523),(348,80273342496835),(350,77380144848956864486310063),(352,216060880781411),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(359,1603350193599430733),(371,116561924366468),(372,125358017388676),(380,12027736550504854511622),(384,1153058410315186389),(385,126457663250566),(386,126458200121478),(388,108209781791927237704228900),(392,237502900961340),(399,15053020595190753755202),(401,923326993851793540),(404,932334193106534532),(407,986377388634980484),(408,119860593524899),(410,14021056788617746849869),(423,12544348973408069525524),(431,227056735150159),(433,1842030525603495980),(434,9335174030110769250488),(447,123314603042287727034376258),(451,12986944727638081798161),(465,93095959106894793888120873),(477,1657386792661942313),(478,981902380739747986),(496,188023401332823),(498,1878091758349754418),(518,2695489),(560,139102919516319),(561,123160269340830),(563,1071984270166769830),(574,141302277578865),(585,218259904036963),(609,20871757918),(610,3221536800),(611,1121531562716569781),(612,1715922041267961924),(615,125906229469331),(617,1878056575655616589),(651,13429734148748914294828),(652,13429788193594314162220),(653,13429788191944442740780),(656,8892375604550803300525),(657,1139543212782297220),(662,1080994217999302828),(663,1135039063399170220),(664,1135037413527748780),(673,13503521126143398363182),(677,131957436039342),(681,1400686560898859058),(684,75264118773202451481403598),(693,5213203265182545509298726564601992),(695,1860115850599473239),(700,1603336999258267693),(708,136903963369685),(729,544961945942671368),(732,120960709206197),(750,9076816018191838306482),(751,37782916814591228576940092),(758,1711436585126035516),(760,210014908981335),(761,140754200223925),(786,1751936540138848260),(787,3481897),(788,1751958533056086060),(789,1787965337157812228),(790,4612100396326377136148),(791,1823994134176776196),(792,1842008532686258180),(793,29319845709414273399291921),(794,68725651243040),(795,23019339870),(796,4612194980716792684580),(797,11400650838089163833364),(798,1445717610041311280),(799,1333157302144147464),(804,83722024154955344087973954),(809,3318049),(811,1319612968828518444),(812,1319590975911280644),(814,3252519),(815,252559716987521837668862312452),(816,3350823),(819,2892073),(820,1153058409375654104),(822,3547433),(823,14352044320389790793794),(824,14499618272979467206722),(825,1783483730447679532),(826,1819512527466643500),(827,118761551708356),(828,14794766178158820032578),(830,270245118056103968),(831,563000536660877332),(834,3547445),(835,8117553784115428581524),(837,3137847),(840,3547447),(841,37480611392548597437677612),(842,1585320401322639377),(843,129202415255684),(849,3547457),(850,1657393389933207569),(855,4612194980715181514760),(856,3481929),(857,3514697),(859,14942340130748496445506),(860,224307217989731),(861,14610298737421724516418),(862,138554573168781),(863,9445872495206566863053),(864,1878068121400131634),(865,3187055),(868,2941269),(869,9445818464107210014801),(871,1711436586065559605),(873,463926292795531300),(875,972895731307806868),(877,463918595878469670),(882,12950091770787864870978),(883,80273342496875),(886,3579091732649654616072),(887,4169450602750602903569),(888,3514721),(889,1612350795918647366),(891,756685010740740136),(892,1026900988382969956),(893,954843394345042004),(894,1134987379439861884),(896,15385071001765033975876),(897,3449189),(898,3481957),(901,14020088513050473963580),(903,3449191),(904,3481959),(910,1080944183911415920),(912,2271904729128194831414527776571396),(913,963850593599782998),(919,3481969),(920,1035908187637710950),(923,1860053722890649650),(924,1008886589873487968),(925,810728206269186100),(926,9445872508950864920789),(929,68727597662268),(930,9335065929974743187604),(934,68009752131199995640766599),(935,1387163114612752404),(937,9076843046387410083975),(938,107605761626495690282967060),(943,3137893),(944,1031448572636463213),(951,67077121941551),(952,15385039458423552778281),(955,1121531562716496041),(956,51177427936563469212387987541813526534),(966,423386199231971366),(967,86871217586308),(970,9187586561223779877033),(971,1761412),(982,9224493560170953719986),(984,8892371076208741654664),(986,9076883578782177681577),(987,68915560935102388437680265),(989,1117012568181407864),(990,15053034108739421585474),(992,76473745654667421699965096),(994,136903627808861),(996,2150190453584401461496005454520324),(998,1878069770868924493),(1000,130306356584580),(1001,131406002446470),(1003,66498890031610684440100996),(1004,307042076661112988414421516332),(1006,1720443784515035223),(1008,1720513061868585126),(1012,107605761626495690752827428),(1024,563012082606710825),(1035,911200342696493439755529879600),(1036,227056064118871),(1038,3137586),(1040,77380587633869427754893516),(1042,633901773527669423100053332116),(1043,9445746396612466040913),(1044,633901773527669425848832401556),(1045,9335137994716412084412),(1047,8120664096),(1048,1035926876180766772),(1050,1080990366486618164),(1052,1116972980930379896),(1054,7859141737249454235781),(1099,1540287703718486098),(1100,1139548160517644476),(1101,29058547750),(1102,846777897163497605),(1103,25636610142),(1104,188022797295701),(1105,779213455983067284),(1106,114860497212369227316109380),(1107,25636356179),(1108,7859263343234412232836),(1109,3416421),(1110,34156213174253781957345348),(1111,3383639),(1112,2810185),(1113,1612459098283761702),(1114,3383607),(1115,3416445),(1116,37783433305410893599178784),(1117,421967749281312230811522458248172875595780),(1118,1071984270166614182),(1119,210014909112423),(1120,14021128846212858519629),(1121,66498963579883553704525964),(1122,2539643),(1123,3383390),(1124,2809950),(1125,1013432525396541492),(1126,188022797295667),(1127,114358941237381),(1128,1130524467246309524),(1129,42540427931310390674857142852433633428),(1130,2539573),(1131,1531274456680013844),(1132,6308946005),(1133,3383679),(1134,3137917),(1135,14228160596),(1136,16913195132),(1137,3121521),(1138,37783433377478385121067088),(1139,8744567407048492089396),(1140,8744711522236567945300),(1141,1153060609405583580),(1142,1612349146651205702),(1143,8188272734),(1144,990910679573217461),(1145,3448953),(1146,2891897),(1147,2810197),(1148,563017030878855200),(1149,1441184868859117585),(1150,977373484559269928),(1151,3137889),(1152,36876406926330942429200416),(1153,1544781406935744532),(1154,101712879058984),(1155,136354542657656),(1156,2941271),(1157,2548021),(1158,107606942186586264648056868),(1159,3416405),(1160,2892117),(1161,1445708812874547232),(1162,1445708813008764960),(1163,20737130544),(1164,9445746396616225054880),(1165,210015110414430),(1166,3449173),(1167,25692699239112873404039188),(1168,170979897262150),(1169,29319845709414273399390228),(1170,55617265986644105547710549),(1171,544991083806138388),(1172,136904701567145),(1173,25636610158),(1174,972878685253304456),(1175,9335174021313602404500),(1176,8120565792),(1177,563012082740887584),(1178,2629943),(1179,16912449622),(1180,1112492474403037332),(1181,9335178522163913654413),(1182,19931742246),(1183,3137905),(1184,3023207),(1185,1116974629257904180),(1186,9445872508951536042172),(1187,1153060608666992819),(1188,508962286787174438),(1189,262470492037476332793191841836),(1190,609136625549358436973200851078),(1191,103366442524819),(1192,508963389251969106),(1193,1153060609606779061),(1194,963872030854643752),(1195,9999908916),(1196,210014305050718),(1197,1139529467276443796),(1198,462838519510479095907933468170666729873429),(1199,3416373),(1200,1153060609002676412),(1201,2793781),(1202,3136315825087020564500),(1203,2924885),(1204,30528992889958886600376340),(1205,3137857),(1206,60479448154144),(1207,3514709),(1208,9445854497302006636713),(1209,1319008),(1210,1044936279962443912),(1211,1153060607592603709),(1212,3088705),(1213,3383655),(1214,2941285),(1215,25636380763),(1216,25636356147),(1217,1531270607113969684),(1218,508967237341282352),(1219,563012083211083824),(1220,1153060609606820021),(1221,1153058410315030712),(1222,210029672906839),(1223,1081430),(1224,32988704587808),(1225,270245118056071188),(1226,32988905865236),(1227,6493974569610265034885),(1228,208915598639164),(1229,972878685320413193),(1230,1121531562716496053),(1231,208915598770236),(1232,563000534983131174),(1233,14429880372),(1234,1121512867863625780),(1235,1153058409375531177),(1236,27716755543),(1237,27649343520),(1238,972878685924491397),(1239,216195324652552200),(1240,107606942218116409841975316),(1241,1540284404713799750),(1242,13540387581146570522690),(1243,2271904730338006202848682145497134),(1244,732930629404109478262535954470),(1245,3449175),(1246,881490688558824548731148017732),(1247,1724930340168548422),(1248,140753259438133),(1249,3449161),(1250,67076517937190),(1251,262468981064678267941168398340),(1252,1612350795918647337),(1253,623994323983129723818510745796),(1254,71637414930176079903924360),(1255,623994324093810174514053849224),(1256,14020088513050473963612),(1257,4612194981813351161892),(1258,1121531562716471465),(1259,169328817643556),(1260,1603349094557589540),(1261,2793801),(1262,123314344747336099095494722),(1263,990909030103941189),(1264,9335097462319832735908),(1265,20804182054),(1266,1139511872942538900),(1267,1139539361270186146),(1268,972894631594926228),(1269,13134536697924198768681),(1270,549492487162134560),(1271,1932097572764876880),(1272,3121495),(1273,3514711),(1274,37783433282889047305846804),(1275,10920927384338698674214),(1276,23019364446),(1277,126035018141776923609833493),(1278,563003285574426694),(1279,208915598770268),(1280,9335160511064878760114),(1281,13134568224770857803817),(1282,9335174032860353724600),(1283,436900847075950624),(1284,1540282755446382662),(1285,13134545706772720951337),(1286,15790975944126590918748),(1287,68723033817120),(1288,1333127614860410888),(1289,4169401048307872350216),(1290,23018749990),(1291,1711436586065731629),(1292,2695465),(1293,115466436739913713867169852),(1294,1657386792527863856),(1295,1153058409375654072),(1296,1531279404817883156),(1297,1531279404817883218),(1298,3121493),(1299,5192920853161189796119410466226348),(1300,117658348167263),(1301,1121523864994226360),(1302,1026919676791791668),(1303,14020088513049064480837),(1304,1860047126156468294),(1305,589330189420618157237992784041),(1306,1477242806694625288),(1307,3579082725450399875080),(1308,1153058408234655928),(1309,1477242806694625348),(1310,114861087508179586625601596),(1311,1053946228801650850),(1312,15385147558010427047996),(1313,1477236208819634246),(1314,1130506872711053460),(1315,77380587498732848476881044),(1316,2924873),(1317,10920981453922841731110),(1318,8120967255),(1319,11843318661459562856465),(1320,828761849185280148),(1321,8120664112),(1322,3136315826187538694152),(1323,8117414157133011886213),(1324,9335097462319832473764),(1325,841869352861222924863956205588),(1326,25300811814),(1327,12544222866021097775172),(1328,391858252256002086),(1329,391858252256026662),(1330,633901773859715317825550090421),(1331,117661570228358),(1332,62870636662092569238446216),(1333,95668787273862),(1334,1720442135448969310),(1335,8560320698775009263749),(1336,1153060608197435573),(1337,117661570228391),(1338,8117414157133750108307),(1339,8449599696438547349637),(1340,963862685744357416),(1341,9445854497301537136824),(1342,1855538577518755910),(1343,1121531562716487864),(1344,1121528813870391480),(1345,7674566190327676371077),(1346,1121523316177813670),(1347,1121531562716471480),(1348,16912752764),(1349,3394583760616229994504),(1350,37783433377473435774976036),(1351,9076811514592278274246),(1352,1153060608130326709),(1353,3800470679781909250086),(1354,508963388580839462),(1355,77380144799411771631329440),(1356,846777897162416149),(1357,131957435981998),(1358,8117414164280978440340),(1359,33551491928950896100589612),(1360,188570942341128),(1361,508966136084504593),(1362,4612194981816907989030),(1363,24093081710),(1364,563012082741067817),(1365,1855545176266244144),(1366,7969822201691711471749),(1367,1121528813870293176),(1368,1607847196761096240),(1369,1657386792527913008),(1370,1612356293946564678),(1371,1535786853340037188),(1372,7221171720671603680784827072421956),(1373,9335065929974743187652),(1374,77380144799408473029337248),(1375,9445746394416664912032),(1376,9445746396066469306528),(1377,9076838540034976899143),(1378,1121523316177961144),(1379,103366442524836),(1380,1130506872912519316),(1381,6896653167013176954001666823831620),(1382,66527366463575),(1383,66526762426453),(1384,1153060609606820028),(1385,8389599326),(1386,846777897163235461),(1387,8117414171977224282260),(1388,9445872513900143747260),(1389,1080990368634101844),(1390,9187528005079620517959),(1391,1842030525804879918),(1392,972894631594852533),(1393,37783433377477284535599152),(1394,1022420481855627428),(1395,1477242804748034056),(1396,1022418282630906004),(1397,118211795779765),(1398,77379997225458082443272352),(1399,4612194984565083340848),(1400,4612194984565083078673),(1401,1477224662806372369),(1402,56630687973414),(1403,8449437547608159715461),(1404,4169428079251954999304),(1405,1612349146651205670),(1406,3375225),(1407,14362591365),(1408,131951059410985),(1409,77681785940487371027021960),(1410,8117414159882596286597),(1411,1612345298226176038),(1412,1139540462862303355),(1413,13577312604387992510512),(1414,9445746396616224669791),(1415,9076870068535266418886),(1416,7969952822021810364549),(1417,4612194980716322717732),(1418,1130533264211607716),(1419,77380587570812985120686244),(1420,1135032458745126981),(1421,125355601207437),(1422,564567155771016743521914978452),(1423,1477242806694608904),(1424,1950085029682249736),(1425,1032498819066746063026261762116),(1426,1080994217999302821),(1427,633901773785977887723682726069),(1428,15384967400829514850324),(1429,1139540462862303411),(1430,1612349146651205673),(1431,202317723689008),(1432,1477240606530576454),(1433,8458606640825314068308624958464037),(1434,53332421550112),(1435,2539539),(1436,544961945942654984),(1437,1531277205727518788),(1438,72544293960510362747142292),(1439,1080994217999442092),(1440,2539603),(1441,1153060607593251003),(1442,125358017388709),(1443,71637267414776882990039188),(1444,1612345298024710185),(1445,1139529467276443829),(1446,8117540287063797440645),(1447,7464659628802952667877398832029704),(1448,20804755494),(1449,170427658084359),(1450,1657454962584436816),(1451,1657386791521067056),(1452,2891870),(1453,959367887847833764),(1454,208924121587772),(1455,1711436585461653564),(1456,990910679573217301),(1457,125358017388685),(1458,68916889244808477129744544),(1459,208915598762076),(1460,208915598639163),(1461,564567156693371961605902041236),(1462,229256563884124),(1463,1711436585461653596),(1464,210014908588079),(1465,1531292599292960835),(1466,210013029539887),(1467,3129451),(1468,71032361724554557447725192),(1469,13134568224769045602309),(1470,307042983687456031321362907180),(1471,195720251220004),(1472,9335097462319832539309),(1473,1711436584051941421),(1474,633901773527669423098173849748),(1475,6896281739058667973788143892611076),(1476,1603340847884836932),(1477,1603336998922854436),(1478,25636462686),(1479,25636356155),(1480,13134536697925876686916),(1481,1153060609606778989),(1482,108312969494662),(1483,10920657160112907026437),(1484,1026940575633997924),(1485,66525822746632),(1486,238051180060713),(1487,210014908981327),(1488,195720251220036),(1489,25636487227),(1490,2271899778577775274351287710793772),(1491,15053047628335000698926),(1492,175930249535520),(1493,1819512527466668073),(1494,981902380337037398),(1495,68916889244796382031970464),(1496,7748142940296344128765738736795692),(1497,1531274456948449348),(1498,1139547059999326328),(1499,136350247559288),(1500,1139540462862303419),(1501,21476286524),(1502,1477236207812411397),(1503,9335183041156771053688),(1504,8412688192243149996164),(1505,9445872508951535780027),(1506,1153058409375604920),(1507,8634103167071704154309),(1508,2941239),(1509,24092491814),(1510,14942340134597927993410),(1511,1121517267924459668),(1512,9335174032860353716408),(1513,3800484181232660586504),(1514,103366442524835),(1515,564565946697609663854914306196),(1516,126035128889805808591347780),(1517,1878060425020194884),(1518,1080983771162443888),(1519,3383346),(1520,2629682),(1521,74357498236005667501834374),(1522,8117490733720645304465),(1523,70730019589193056174588066),(1524,23690453086),(1525,4612194980717128228900),(1526,12987985061900917964832),(1527,225206372399366180),(1528,810740302977540228),(1529,130307430326404),(1530,170431214927919),(1531,981901280825409620),(1532,9150566960191495512184),(1533,1711436586065690677),(1534,463924093772152873),(1535,140754200223928),(1536,544988887400448032),(1537,1585320401456857105),(1538,103366241173673),(1539,4612194984565821636688),(1540,1724945734069534770),(1541,9335174032859279851704),(1542,756692158371627048),(1543,92369648123944),(1544,9335065929974743072916),(1545,9445872513900143747292),(1546,508963389050642514),(1547,1914091971422060592),(1548,116558232862804),(1549,8892375604549394137252),(1550,1603411766250586180),(1551,7969822201690503389317),(1552,1049447026616762533),(1553,972878685320413319),(1554,68916630859771112412479620),(1555,68915560935102388437680260),(1556,990912328840544404),(1557,1062977070912282788),(1558,563006584780415061),(1559,69519433296853229529374760),(1560,9335174032860353700024),(1561,1121526065091354820),(1562,1121523316177797229),(1563,415998331756530938785947517062),(1564,1121527164602982497),(1565,1153058409308528824),(1566,1724940787072729168),(1567,4501514520123564343376),(1568,9445854490153905987752),(1569,3800484189481279455252),(1570,1013430876867567764),(1571,9445872506202488479932),(1572,32644723813297375276466196),(1573,508963388580864038),(1574,1031425481885761669),(1575,57128128270896396512624776),(1576,1603340847884836900),(1577,8188272750),(1578,8389599342),(1579,1531276106215890964),(1580,1337625720956297257),(1581,11363649242107861958661),(1582,8120582182),(1583,991282),(1584,991285),(1585,3726656681889508229128),(1586,169328817643540),(1587,1153058409979633880),(1588,563003283762200614),(1589,990910679573217413),(1590,1400676115538296870),(1591,7268863942938726662278),(1592,544758000333941088814342766726),(1593,8449455565305607004329),(1594,23019135063),(1595,170431214927913),(1596,1153045214564942040),(1597,102762089250996398223433765),(1598,1121523316177100897),(1599,886464203846024866999950450725),(1600,9445746397716005191839),(1601,140754468692149),(1602,9445854497302006997205),(1603,175924612169745),(1604,1013430876733325493),(1605,71335183677961894102401192),(1606,584377824689863841435209760933),(1607,71335183677961894706446504),(1608,1013431976714764496),(1609,1031427680908943508),(1610,1153058409308528856),(1611,72844237712862870622011528),(1612,9335174032860353331369),(1613,544759511306622051278283489413),(1614,86871083065377),(1615,76473266007791356970631330),(1616,68727597834343),(1617,119311306784854),(1618,1711436585126027349),(1619,15385147560759206117436),(1620,8302007727800557535380),(1621,1481737609557983302),(1622,9076798002144061571207),(1623,20771479616327491572077834781940203566),(1624,210029672931415),(1625,3800484193329906098217),(1626,2809906),(1627,1950091627557437460),(1628,1585355586030764112),(1629,1121528813937500375),(1630,9076843046387410583687),(1631,9187523510829668032647),(1632,2793522),(1633,9335137996365948010660),(1634,76473118411324070242320516),(1635,188022998622293),(1636,71637304344289428509073540),(1637,3547174),(1638,1585320401323090000),(1639,1153060609606721597),(1640,29058572326),(1641,71335183677961894706487477),(1642,1387190602873348146),(1643,25636577390),(1644,139102718173394),(1645,16980304085),(1646,986407079945396372),(1647,841875699943132358289165877335),(1648,121510263562405),(1649,71335183677961896854192325),(1650,1153045214430691536),(1651,990910679572709523),(1652,9076798003793396162695),(1653,626472924403049034315885871288),(1654,1044962122512498852),(1655,8302039255747332260001),(1656,202317723713553),(1657,1130524467044843668),(1658,1135039063399170237),(1659,27649343536),(1660,9224385468831423414426),(1661,20871348272),(1662,462801633332184016474644802299873380966406),(1663,1121513419298078901),(1664,170428396429350),(1665,66527366488151),(1666,1603336999258464292),(1667,128106796458149),(1668,1612349146651181143),(1669,2941237),(1670,1612349146651205719),(1671,9445872508950931742893),(1672,1139547610023649464),(1673,188023401275474),(1674,20804059155),(1675,1139534415213011125),(1676,950360688592978068),(1677,15385147574503101579341),(1678,2435204416456364179460),(1679,940942028867029695485570416676),(1680,123155973701728),(1681,901327947572999531092253442116),(1682,68725986730022),(1683,981897982155816976),(1684,1139548160517742780),(1685,9445818456959444689056),(1686,56631359103017),(1687,61147003104704680988997221355635703874),(1688,1711436586065559597),(1689,4026966064),(1690,76171514222287810125799608),(1691,484580867991042345405566264820243863289892),(1692,210014103625815),(1693,262472003526792244406432153644),(1694,1058472362779533353),(1695,25568968752),(1696,8634089656273022886021),(1697,9335174030110970544343),(1698,1121524411662123108),(1699,136903760986196),(1700,9482747966750479745108),(1701,131956831281231),(1702,1121528263174127700),(1703,262463237744553761983627837444),(1704,465524889391372461626040760841045643771908),(1705,8412679160296561352741),(1706,2150158272886700134584118252052486),(1708,508967237542723632),(1709,1657386792662081584),(1710,210014103674967),(1711,1008926177124515936),(1712,262470492037476332790507159556),(1713,1477234009930588228),(1714,8560118009301034123397),(1715,262472305979671137239970709570),(1716,188022327492687),(1717,247617931981227830882779701269),(1718,13503521126143398363185),(1719,2150158272886700103058918511525892),(1720,7969948315126936830112),(1721,1153060608667295932),(1722,140754468823228),(1723,9076870067985174806567),(1724,227057540538455),(1725,68727597703255),(1726,7969952809929598738592),(1727,9076870068535266394247),(1729,8120942630),(1730,136355213877308),(1731,972878685320405128),(1732,170431214952489),(1733,1657386792192319536),(1734,210015110439015),(1735,227057540669543),(1737,402937028752115937075709931926918573457446),(1738,1612349146651090995),(1739,101167217918116),(1740,1925335),(1742,1477237308465479748),(1744,1062977070778040357),(1746,1058473471150293160),(1751,609138439085688842452064387240),(1753,14362984647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692197,get4 s2692197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d60e981b510b1 0x221a0e9c2910561 0x332c3a5456f8ade 0x36062d88d5782fe) (w 0x222c09c887d0fee 0x6d46c24d91836a 0xb3c69d889e9b0b 0x15e4300888f052a)) (q (w 0x343429f8d850522 0x15b427288730922 0x20b427f84f50a0a 0x366442c813910fa) (w 0x25ec3a088ab1b22 0x61c2d8873f11b6 0x1cfc2b781b51116 0x21640da888b0b62))) (q (q (w 0xd8c39341879b32 0x15be6cc8858836b 0x61c09c81d9032d 0x12ba09cc187009e) (w 0x36ba0c3c50309fe 0x29c4334d858b42 0x203c6c4843910fa 0x140414182810fee)) (q (w 0x8a467b4d918a06 0xa0c6c887f7116a 0x223c6ba85ff0522 0x4e42b988870a0a) (w 0x361267bc4ff0a02 0x361628181d90a02 0x274c439814b030d 0x8a443e817f154a)))) (q (q (q (w 0x33dc14187f71b0a 0x140409c8573110e 0x254443e418789fe 0x212442c80a70752) (w 0xfec1fc83f310ce 0x4e42b988870a06 0x61c2e584ff0a02 0x2a9621c85fe830f)) (q (w 0x336253fc5a314fd 0xfe45438cf78b1e 0x21cc4588a429b0b 0x4f41c482f1112e) (w 0x29c43e88490752 0x185444385030a02 0x219c53f8859089a 0x4f66c281870c2e))) (q (q (w 0x203c11481af10e5 0xa0c14087f71b4a 0x21f430a8887027a 0x61c30b8867014e) (w 0x342209ec5030a02 0x2404374857d12f6 0x113429a838908f2 0x240611487f69163)) (q (w 0xf443b4840f13dd 0x2a1c066858f113e 0x15d41bc888f07f2 0x61c235813d0c42) (w 0x113427f85010272 0x21226c2ca7f10b2 0x21f44478d85185a 0x140409e8503014e))))) (q (q (q (q (w 0x6e2616ca7f10b2 0x1a143fb825d0296 0x34943b5817702fe 0xa6409c889f048a) (w 0x223c53f8859089a 0x1404053887d027a 0x29fe616880f0a06 0x203c616c17f1a49)) (q (w 0x29fc14182810fee 0x140c28080a710fa 0x235253fc13d111e 0x36343b58d858d22) (w 0xac40ed89009b23 0x31408e41db8e16 0x364440785910522 0x186c44385a110fa))) (q (q (w 0x4f44478a7f10ce 0x364440781db030e 0x1dac3b186a3116e 0x221c2d0887d1b1a) (w 0x29fc43385cf0c36 0x76e09e888f030e 0x1404266817713c5 0x363443e49018a06)) (q (w 0x236c3ae86911202 0xa642e7870b0ea2 0xfec0ed899d101e 0x29fc433861b110e) (w 0x4f60c3813d111e 0x4f443987771b49 0x219c1fd81db133a 0x52c132413d94fe)))) (q (q (q (w 0x11341c489ee830f 0x1dde17886f283b7 0x3422480cd8f0dfd 0x26ec38788970b06) (w 0x1f7622687dd0eca 0x219a4f7c3891999 0x243c37889ef19be 0x103c686870d0e26)) (q (w 0x2ffc42c47138a6a 0x13fc28285ff0e26 0x139c43984e110fa 0x1c4e09e84e9110e) (w 0x173c3888767117d 0x3634169828894ff 0x343442c8a391092 0x223c284853514fe))) (q (q (w 0x124427488870e26 0x138443e84e710e6 0x25046844289827a 0x1274524830e8e27) (w 0x1e940348b789283 0x28e609081230f0a 0x16f451c88b10add 0x221c144861710ce)) (q (w 0x1fdc270887d09d2 0xc1c2aa4289827a 0x1d9c455872f093a 0x29fc3798d8d0ec6) (w 0x14d4144888f0a12 0x21f443988870922 0x1fdc27084e709d2 0xbc45fe8289827a)))))) (q (q (q (q (q (w 0x137443e88590b7b 0x2f4a458c13d110e 0xe7c3c2805b044e 0x216417888b110ce) (w 0x21cc26e887d0512 0x14042bb813d09c6 0x2ffc09c84ff110e 0x13742de887c8f0b)) (q (w 0x221c3c2861b10ce 0x37423245bd827a 0x16f62de856e88cb 0x1e16286850b1295) (w 0x36c5338a6b09a9 0x140c19681d90a02 0x16843d282890332 0xa240cc813d09da))) (q (q (w 0x7666cc85bd0a9a 0x4f40ec84d91a79 0x14066cc88590512 0x16f4114853512d9) (w 0x2072458c87d0512 0x232644f88c9119a 0x179c466ca251445 0x26fe4df8a6c9473)) (q (w 0x1d942c1870f1a11 0xbc429a8a6d137e 0x21f41788aa8937f 0x6640bf8d929493) (w 0x29b4090876b0cda 0x16f4114854d1162 0x4f426c887d0512 0x223c2e781d90b8e)))) (q (q (q (w 0x140443383fb1816 0x4846b884b29163 0xc9c4e989330296 0x1564114850309fe) (w 0x16f419688b1088a 0x76426c887d0512 0xfec605888f027a 0x2162193c50110ce)) (q (w 0x302c44783271492 0x219c1fd82890b7a 0x4f40ec84d90a02 0x1a8c0e98d74864f) (w 0x13045548715111e 0x168c42c817f05e2 0x21f429a83270b6a 0x8a409e81d909b2))) (q (q (w 0x9720ecc2890b7a 0x54c12e42899216 0x21f426c83a2864f 0x1a6c45a895f1b12) (w 0x34fc385432d8d32 0x14064b582b08747 0x54c14445039b1a 0x138c43e88731b12)) (q (w 0x270414187f709ba 0x203c122813d0b7e 0xac2144c1d90502 0xa244438229065a) (w 0x1fdc40789c1048a 0x7642df82830502 0xb4c1e4413d827a 0xa2620c892483b3))))) (q (q (q (q (w 0xcb6227853d0c15 0x156616984151765 0x12fa2dac6290e2d 0xb74250417b82f6) (w 0xaa469445bd82aa 0x315227fc4ff0a0a 0x14e42ae45058a9e 0xe2423a485986b2)) (q (w 0x19cc0be862a90e7 0x21f61148a1c8ce7 0xac2443c2290abd 0x89415848b18452) (w 0x1b8421049258536 0x270622986e18cf2 0x17fa4e9c41708f5 0x72c32d4a1d887e))) (q (q (w 0x2de60c5824b1493 0xd661ac835b061d 0x22fa1adca490315 0x2ad629a8a49956a) (w 0x223a5d9c8c715f9 0x2c2c2f344ff89fe 0xac414a8d3b0a1e 0x1d2c351882d09ea)) (q (w 0x22dc50b87470e5e 0x173c306853b0e82 0x222c2d5873f11b6 0xfdc424488f827a) (w 0x103c69d8487083a 0x15442f485e7052a 0x285c29d861d111e 0x178441684f50a9a)))) (q (q (q (w 0x173c3068741116e 0x222c2d5873f11b6 0x9e227ac445027a 0xea468d48498406) (w 0x5f400d8720911f 0x9e434b824d02f2 0x355c06b80db04ea 0xd843a58691105a)) (q (w 0x4bc27a85cf0c1a 0x1cfc46d889f0f4a 0x13fc09e888b0b56 0x19c0b281b689eb) (w 0x36c13c869702ee 0x13d43fb827d01ae 0x1d2c34881390f4a 0x15bc09e888b0b56))) (q (q (w 0x13d601780f68273 0x203a27fcd850e95 0x222c433813918c2 0x196c0c54139827a) (w 0x9940a687788d2f 0x1de601783d68e43 0x9e23d2c0d114ed 0xde454547f782ee)) (q (w 0x222c5268138901f 0x15f425e4139827a 0xe1e20d8386827b 0xac44f1819b04b9) (w 0x66e35186910d0a 0xf2a416c17d0c5d 0x7ac2af486785aa 0x29de1698b229117))))))) (q (q (q (q (q (q (w 0x15ba585c123190d 0x2c431541398272 0x2f4e0a786748adf 0x18644c44c878d6e) (w 0x34a4253826e999b 0x2e441e244a78552 0xd7448d4b9185b2 0x108266fc45307b6)) (q (w 0xea40ec431d863a 0x114c6b68ba29a7b 0x30025d5cbab0452 0x156418f4d7189a6) (w 0x14542f44d758c62 0x364e1798d748a2b 0x182a6ccc0450349 0x4626cdc6050b9a))) (q (q (w 0x174c2f441198c32 0x367e2aa88848ba7 0x114c2e7888f063d 0xa6c28a4da388a2) (w 0x369612586748a2b 0x35826d3c2950ba5 0x2cba6d4c2d505da 0x18c44ee4dab8452)) (q (w 0x2e5e00e8b969b5b 0x36be00e80230351 0xd5e1ab835d0aa9 0x36c627b89ff1119) (w 0x36d60a6829704c9 0x18426dbc5d5063d 0x53445d4db98a76 0x1ae245dc153048a)))) (q (q (q (w 0x19ba6bac6311aea 0xcec21086df05da 0xbc435b828c9b77 0xcfc28d428d85da) (w 0x107420a86ba9b7b 0x370621c88609b7f 0x1eaa18dc31b0639 0x16042f3431d8872)) (q (w 0xa440c38b169b87 0x14744158619030f 0x14740c389449b8b 0x371e21c8864830f) (w 0x36a616682f31b51 0x36661ef80431b31 0x2fc25abcb570dc1 0xffc5ab4bf18066))) (q (q (w 0xa5c1584b5790b2 0x36ee6dd83de9b93 0x10865c583ff0841 0x372e17980570629) (w 0x278a6e6c17f0981 0xbcc1ef4dcf82f2 0x374e26b84ac9ba3 0x9c0108bab0351)) (q (w 0x1adc18f87250c62 0x2cdc5bb84531ba2 0x1d2c33686911aae 0x315c39f88db115e) (w 0xea41e383c90676 0xc2d78741121e 0x8a46d78d1c8e4b 0x14a40b84bab8006))))) (q (q (q (q (w 0x36bc11081ca9bab 0x2eac2a18d1d0e3e 0x92c0be817909f2 0xc13a827919ae) (w 0x1a442298b371aae 0x1cfc46d874b0cda 0x2b3c63087250b5e 0x1c9624a8dd28e3f)) (q (w 0x15aa0eec13903b9 0x4e4513456b8272 0x279e09c89e6944f 0x272a51fc139147d) (w 0x4e400649cb8272 0x4e09c8012801b 0x2f1a00bc139002d 0x4e45f34bab8272))) (q (q (w 0x2f9e09c8c9e978f 0x28ca64fc1391a81 0x4e40fd4a338272 0x7ee19b830e8273) (w 0x1bf268ec0031a39 0x3439d4d4181ae 0x375e1698ba09ba7 0x1bf26ecc5350775)) (q (w 0x18bc5e94ddb802e 0x5c009873097a7 0xbac1ef4ddd801a 0x378647b8d129bbf) (w 0x5c6e9c0131ba5 0x51c0a1826c9bc7 0x3400b86f69bcb 0x37a6036803c9bcf)))) (q (q (q (w 0x33b22f7c2990bdd 0x4c6ed4ced89b6 0x7841584ddb801a 0x19d20aec25d02ba) (w 0x12820f0c293052e 0x1c42964deb8922 0x14b608b860500de 0x37b609381310ed9)) (q (w 0x1e3a6f7c06901ed 0x128a6f8c0150016 0x59c6764df38a12 0x279c117808e99db) (w 0x1b408881170236 0x2dc06187389beb 0x8c411b81dc9bef 0x1bc07d81dc9bf3))) (q (q (w 0x37ee4f381170226 0x9c42cb81670a59 0x1ea6fec2a904d6 0x3334296860506a2) (w 0x45c138859702c2 0x31444e8c051926 0x972666c27d0552 0x4920abc29702ae)) (q (w 0x4c6f34dff99e2 0x279c56b81dc9bcf 0x1ec2cb893a95af 0x45c1358dfd02c2) (w 0x128a49dc89d04e2 0x8945ab4dfd8a0e 0x368c16d8543078a 0x19c400281cb0e4e)))))) (q (q (q (q (q (w 0x1140c5865b0cc2 0x9e425c82030496 0xea41ef8cd704ea 0xb6e16a8d6e808b) (w 0x11232dc6610315 0x22bc3a0890f0e3e 0x1d1c397873f11b6 0xc2298451089a)) (q (w 0x16a43a58691166e 0x198629d860c808b 0x22ac48784911721 0x116422f8de28e3f) (w 0x1160228ace9adf 0x2b3e3068d6d0561 0x368e30c83930911 0x36fa700cb710561))) (q (q (w 0xf1405780b10c56 0x2c46a74e038792 0x13f46294d4f815e 0x2c1a022c04509f2) (w 0x1342629cd131212 0x13324a6c4e1129a 0x24246894a9b9536 0x202c41888ed1213)) (q (w 0x21e458c84a09c0b 0x288c51289d09c0f 0x2b4630b8ad0944b 0x202a704c4e1143d) (w 0x29b6536860b18fa 0x1c2a705c16314b1 0x224435288e391c6 0x383611782310f12)))) (q (q (q (w 0x5dc0c78c531101 0xa4451f8e0d036e 0x20e40b2889d00ce 0xea43ef80d701b6) (w 0x383602287a90b9e 0x20e2707c24b1a75 0x2282708c0d701b6 0x384e22689f993f2)) (q (w 0x1eea70ac5470999 0x48c34a4e17884e 0x386611881be8d2b 0x1b8270dc45f0f75) (w 0x117c6d14e1d85b2 0xaa444e8e109c3f 0x31d44504e21808a 0x388444a4e23889a))) (q (q (w 0x8b43c44e21808a 0xea46f08a229c4b 0x389e02287a89bc3 0x196c4ee4e219c42) (w 0x256429c853b04f6 0x388232dc6111302 0x2bd44404e0d9c1a 0x8c40dc81770272)) (q (w 0x1f7c51f829f054a 0x6e40248838854b 0x22746fc80bd037e 0x13941528c7304e2) (w 0x9ea152c1670fbe 0x62c3608e218d12 0x37441ef8d13051a 0x1da46c684928317))))) (q (q (q (q (w 0x62c36a89f30d82 0x27e20c5c5cf0cba 0x62c6df828d88a6 0x62e20a841d0752) (w 0x9b451f824303fa 0x1f7c0cc80c504e2 0xa94448887702ce 0x11443b80030752)) (q (w 0x344c1608696854b 0x22bc39b827b1ba2 0x26643ae87510d22 0x7f4121827b8b9e) (w 0xea40628a3f04da 0x21dc0b387df0332 0x314649465d8522 0x11415288770cba))) (q (q (w 0xaa456342a59c1a 0x1a5e30c8c128cbb 0x11443b81670cb9 0x12ba4fcc045112a) (w 0x772563c51d09ca 0x29640ee4e298a52 0x38b61a382e69c57 0xa9670682a513f1)) (q (w 0xaa46398ae51c55 0x27e60dd81bf040e 0x1c72466c8cd0bd5 0x349c27482d30d5e) (w 0xc8c4ce86fd065e 0x94402a80690652 0x9b407b8c230b22 0x4cc06289ad1bca)))) (q (q (q (w 0x186c2e546af87f6 0x21fa706c4e918e7 0x2c4e2d086d31626 0xa4458986d31105) (w 0x6cc2e485a11272 0x383409980c501ee 0xa94357814b07f6 0x2c4e2748e188d5f)) (q (w 0x13844578d1310c5 0x188438589710ea2 0x1ce40338b1310d2 0x233420c879d01b6) (w 0x9c451f82910752 0x9b412885911bca 0x1e7270cc5cf018a 0x38640b28e131a42))) (q (q (w 0x1bf270cc2a50d5e 0x220a715c06700c2 0x224c4b8895109c2 0x9447158b130c42) (w 0x9c41368a3f0b22 0x2c4e062886d0fc6 0x183c3b289bb1141 0x22bc4504e2f889a)) (q (w 0x15f470386ff1c63 0x52c22684971c5e 0x2c4e43683a91626 0x28fc0ee824f1809) (w 0x1abc70c8b129c0f 0x62c13d46af854a 0x90c12881fd0e3a 0x9c41368291147e)))))))) (q (q (q (q (q (q (q (w 0x1e7a0c5cde50752 0x62a13dc6f901ae 0x3140cc827b02ce 0x4cc7068c23135a) (w 0x17120c5c0c507f6 0x1ce42c880670ad6 0x133c06d8ae904da 0x21843ce84e702ce)) (q (w 0x14ba589ce13018a 0x386625884af0692 0x2c4a717c0db0f3d 0x1abc15280030316) (w 0x2c4e6c787508317 0x9ea6c7c7d1095d 0x38d63cf8e3381b6 0x38de0628a3f04e1))) (q (q (w 0x38ac0df81bb040e 0x21e42738167099e 0xa94357818b0fc6 0x1abe1fd8c0a8317) (w 0xd142468cef0905 0x20842ff8321064a 0x38ae351873499df 0x253410680610379)) (q (w 0x30140c7859b099a 0x1e82703c2a91c0e 0x259c5654e3981b6 0x38e439849679572) (w 0x5941548c0504a2 0x19740a5818b0da6 0x50c7034ab98316 0x1332565c4e102c2)))) (q (q (q (w 0x6f2703c60d0a66 0x24444f7420d841a 0x2ae271cca231223 0x62c32e83d91596) (w 0xaa449c4ab9854a 0x3140c58ab91c77 0x94471786f89573 0x38be0b282a9180a)) (q (w 0x38ba71dc0c51c75 0x2ae60c5865d1572 0x9c457485fb095d 0x59c4ba89f89c5f) (w 0x1841648cc492eb 0x59c267897500ce 0xa941df8ab909ce 0x8bc0dc418b8316))) (q (q (w 0x5dc0dd42a5831e 0xc3c29986ca93f3 0x9d2365c2f11a1a 0x18542e54ab98d12) (w 0x16843ca4cc589d2 0x4141548ac88f2b 0xe43e84105815a 0x9b401cc4b1095e)) (q (w 0x1b6a3e8c58d0b22 0x2e8a36dc2f70312 0x2b262eb824b1812 0x9c4127816103b9) (w 0x38f651f8d0d84d6 0x12f629b81850979 0x1cea657c50f195d 0x26b471fc0db01ae))))) (q (q (q (q (w 0x201c3c9897307f6 0x62c70980451026 0x20c45508d129c83 0x52c4fc4e439016) (w 0x109c21b801693f3 0x62c72088149c8b 0x2ade55b83c49c83 0x2adc4b7857d1419)) (q (w 0xad2506c509078a 0x1b241e24e2b9c56 0x202451686f3081e 0x162c273881119de) (w 0xfec35785cb198a 0x20c440583a907b2 0x2042364c6171c12 0x1542a781bb09d2))) (q (q (w 0xc3c24e814b02ee 0x1b4c7028c531c86 0xea44048a2d0922 0x20c440580451026) (w 0x204c3648e409c0b 0x196a364c0450316 0x20441c48a4305e6 0x288c70285a11932)) (q (w 0x243c45586b10ed2 0x1b5436c89f30d22 0x6641d488a10dba 0x1144098e410006) (w 0x1b24403844d1012 0x1aac6b1465b8316 0x5a47164e0586be 0x30c42c68ac7095a)))) (q (q (q (w 0x178440888e706ca 0x34ba473c4e7092e 0x105c2088c390a66 0x1ba418789ef1062) (w 0x1b6445786b10e5e 0xe2424b80451026 0x20d46844ac79c0a 0x14cc5aa4e2d9016)) (q (w 0x15f47168c391866 0x1cbc3b482cb14da 0x1b644f98ac70e22 0x1784001844d198e) (w 0x204c47383890a9a 0x390432d83bf008a 0x196e0c586c9100e 0x2412364c9bd0789))) (q (q (w 0x196e32d80450332 0x3742473c0fd0f75 0x23de1d48a2311ee 0x26f66e882f31541) (w 0x1b82536c2e71395 0x10e46404aa1859a 0x2d561fd8e0c958f 0x139c0b387d112e1)) (q (w 0x1b2c2838ab6998f 0x1b1c4bd82d30922 0xea451186cd0d62 0x383621b8e168d97) (w 0x2ada663c27f198d 0x39146e94ab785a6 0x4e470a4dd3884e 0x4e62c985db03ba)))))) (q (q (q (q (q (w 0x1a443888d9504e9 0x365668986dd0db2 0x1b4c36a890f1665 0x124416983a91a26) (w 0xf2412c84a08da7 0x96648788ab0d82 0x243c4f98dd11c05 0x2364344868f08a6)) (q (w 0x2cce1d4824504ea 0x196c02282d3106e 0x35d2701c04510ee 0x12741ab82f3015e) (w 0x1c0c39783df0792 0x1d5c3ac88af123a 0x1c2c36981590ea2 0x177c20e82d3151a))) (q (q (w 0x364a6bac3a90a12 0x25bc39583df06ae 0x1bfc38388ab115e 0x312424e80af0162) (w 0x177c20e8d750afa 0xd5e28483a905a6 0x177e0228e031129 0xfec61180d70e39)) (q (w 0x2dc06d871c9aeb 0x1e9c4b989ad1aea 0x35d61fd80b788d6 0xa6400183570cb5) (w 0x186c1abcd750cb6 0x36c6a04d758506 0x26b46c9c7ab1a83 0x119a701c3fb0266)))) (q (q (q (w 0x35d47014e158a66 0x35d62ef82830bbe 0xfec09989ad1c69 0x385e2a88bfa9c07) (w 0x177c6ba82831c05 0x1aec68984928bbf 0x114c22886c113e6 0x2364344868f059a)) (q (w 0x9141d482751666 0x1a140ae44938b9e 0x125c2494b338d46 0x2254022865b106e) (w 0x124a6bac5df008a 0x125c701c65b0006 0x26b437e45df8bbe 0xa0c1fd80db01ae))) (q (q (w 0x177c716c7ab0256 0x187e30f85df9aea 0x27c64cc89f11141 0xf643ce84191452) (w 0x1a241f281be9aeb 0x19c69982750432 0x27c21f2c739048a 0xf9414c8419089a)) (q (w 0x13a46ba80db01ae 0x1884141865b0532 0x17a21f2c61f0bbe 0x22dc360825d0932) (w 0x173c24ccab912be 0xa641d48861048a 0x1bbe09186ee8c3f 0x21b24f8caa715f5))))) (q (q (q (q (w 0xf942ef8d759c46 0x26f40208a6087cb 0x81c0cb45df85e6 0x26f60df81bb032f) (w 0x252a71ac5391295 0x2832720c41d082a 0x16d428b4a0d85a6 0x30d61658c348b6b)) (q (w 0xa641d484990925 0x20dc249c2450b9e 0x1266022865b112a 0x742721c3930f75) (w 0x123246ec99911ba 0xa0c5aa4e458732 0x3512723c49916ab 0x139c1ab88751b22))) (q (q (w 0x196c14183fb0b96 0x38b4723849907ca 0x3f408843578932 0x125c30f865a87cb) (w 0x12661ab8e031c26 0xd5e24c83571ae9 0x253224cc4191419 0xbac70a461f8b42)) (q (w 0x2d5c6fa8e24929b 0x243c3978a231a8b 0x236413a86890d1a 0xea470880e501d6) (w 0x1f7c41b83570bc2 0x196c3d4812f048a 0xad2701c04510d6 0x87c29d864b1bfe)))) (q (q (q (w 0x2cdc6e8865f0c4a 0x1a44457872f13c6 0x1b4436386cd0d46 0xea44b283c902b2) (w 0x380c4d6465f85a6 0x18644488e110872 0x21ac1ab87a9025e 0x9024b2ce23008a)) (q (w 0x6ec0df8a59031e 0x22046fa849509b6 0x5a434789f31a26 0x384407280eb04ea) (w 0x90612287df0752 0xea452cc5351b29 0x10e412089ac9b2b 0x18643d4812f1c22))) (q (q (w 0x196c022887706ae 0x380e711886a9bff 0x259602289651bfe 0xad2020c041062d) (w 0x35126ffc123045a 0x243c3978a23081e 0x9d446c86890d1a 0xea407180e91c22)) (q (w 0x1f7c41b83570bc2 0x1ea4097865b048a 0xac2074c04510d6 0x3a4448463d8c7a) (w 0x21ac1ab89650c32 0x18242aa40e9808a 0xa5c3608dbd066e 0x35ac38d831f078a))))))) (q (q (q (q (q (q (w 0xf7c0238da902ba 0x1cbc4f986991ba2 0x9d4346868f116a 0xd5c2f081990752) (w 0x257c2288453048a 0x182632d80af121e 0x25961e48aa1078d 0x17841d4890f0c12)) (q (w 0x2ae4228845306ae 0x2364304c65b048a 0x21ac30c8891106e 0x388c1ab804501d2) (w 0x2984358804081d3 0x1066e882f30db2 0x243c1e48e1d078d 0xf246dd83c69543))) (q (q (w 0x1a24347890f13e6 0x351612283a904ea 0x8d611a822f03b9 0x37fa65accb51141) (w 0x24561c78123122a 0x34ca6b5c90f12c9 0x96c02e8acf045a 0x2e4421083190afa)) (q (w 0x1ac434c876b1446 0x1a4448788ab0e3e 0x9d4344868d116a 0x19042298451063e) (w 0x11c31286e30e4e 0xde416982450082 0x2c421c81330912 0x196c0cc83a9015e)))) (q (q (q (w 0x3a441b83570bc2 0x1c7e022886b088a 0x114c2288aa11571 0x196c38f82450752) (w 0x11441b83570bc2 0x109421a87ba8e3f 0x62417b8a609543 0x1c7e226871e9573)) (q (w 0x2e464508d850db9 0x277238fc71f0cb6 0x2efc34b4dbb808e 0xc7c12083331c3e) (w 0x20dc22984510f52 0x111421c848701da 0xde402080470266 0x111409984390912))) (q (q (w 0x21dc41b83a9048a 0x196c1ab80e90e3e 0x106022886b008a 0x1784074c4511a89) (w 0xd5c32d8041106e 0xe645df4041808a 0x2e42120ce1f0d2e 0x106711865b0082)) (q (w 0xcdc116805d0631 0xc7c3208a2316ae 0x189448786b10e5e 0x177c344868d008e) (w 0x17840cc83a911aa 0x914228845306ae 0x182416980b1015e 0x21a440f83338cb6))))) (q (q (q (q (w 0x1041ab86170c2a 0x10430b881f01d2 0x236432d83570bc2 0xbcc18745df889a) (w 0x196c2ef8b908c13 0x172c1fd88628bbf 0x344c56e82831c12 0x235434789f307be)) (q (w 0x11342ef83a907b2 0x1b822efc0410cb6 0xc3c1e286418706 0x122a34bc6c70d56) (w 0xc19946e187f6 0x91465a85df089a 0x182467e43338cb6 0x1b5436c890f0d62))) (q (q (w 0x22842efc2d30752 0x196a304c2d31c0a 0xccc1ab85e101d2 0x91465a80e98006) (w 0x111456343338cb6 0xcce711833286af 0x173448788ab0d91 0xea468986d30daa)) (q (w 0x1b22369c49105a6 0x243c45582590b9a 0x296a12cc49105a6 0x25ec18446c98296) (w 0x22ee0a888ba8e3f 0x1aba52dc8b51b11 0x2b763f987ef0b42 0x2e460a982d3123d)))) (q (q (q (w 0x2efe4318c3b10c1 0x280a333c6670351 0x103c1e186070a0e 0x5f41798a609a8b) (w 0x277437589ee9c2b 0xbcc67e8047121e 0xe2470285df1366 0x2b9a2efc2d30752)) (q (w 0xe2c5794ae780b6 0xea448883c69c3b 0x1374271886e9223 0x1bfc336871e9c4b) (w 0x12440a9849f0e12 0x38b61d48e388e3f 0x202c4b3c2d312cd 0x2f8a71cc4dd1c4a))) (q (q (w 0x16144b44e478fa6 0x54c1698b911c93 0xaee15d82da9723 0x1d5613289770ea9) (w 0x31224bbcb1b1489 0x31264388a4585a6 0x239a725c5d90c05 0x239e08987a91c3e)) (q (w 0x252a3c6c17d0f19 0x37542584e4d8a76 0x1bac23a4dd5895a 0x189c38883089c9f) (w 0x772728c1530d1a 0x8cc5344e538a4a 0x3f403c87ba94d3 0x362203cc113022e)))))) (q (q (q (q (q (w 0x2b444314e519ca2 0x242e4858d8895a3 0x138c24a8ce31865 0x16346478ad899c7) (w 0x138c30a851d0b16 0x322c0f684ae991f 0x25360bb894c83db 0x1614124824702f5)) (q (w 0x9262e6860e82f7 0x314e405817f18a5 0x185450f80ed0cd1 0x3956728886309ba) (w 0x180c568840f0d95 0xfec33485c30b16 0x3392365ce550c2a 0xfec21c86070ace))) (q (q (w 0x159e30a8e550d96 0x1dc4365c68911a9 0x388c16985670522 0xf6c6e08b0c8acf) (w 0xbc46c4868f13e6 0x18541d48e2515a3 0x2b444374e2590c2 0xfec0978e250cd2)) (q (w 0xea42b388610f3e 0x19a22b3ce230c2a 0x314c568c4dd07f6 0x388c2b38809100e) (w 0x5022b3c6150752 0x20c64b414189c6 0x113450381230f06 0x1f3c3d089e7021a)))) (q (q (q (w 0x972503c291081e 0x123c0a584bf1a16 0x281a25fc4ad096a 0x170c07a80f31a5a) (w 0x50430a84e30b8a 0x296c36345c5877e 0x5fc25f82cb078a 0xfec43182f1048a)) (q (w 0x338c20783a90b8a 0x138c2e1851d0f82 0x5041488615191e 0x34b440344bf877e) (w 0x12fc40583fb0b8b 0x1f046478ce30b86 0xefc2b3851d09c6 0x111437044bf8c2a))) (q (q (w 0xc3c1ed812f06f2 0x96435686d50f22 0x1fbc56887f305e2 0x18541d482d31c46) (w 0x3b42e142598fca 0x1fc42718c8f1862 0x96630a84bf04b2 0x25bc6b18dcb19f9)) (q (w 0x12fe16983a90d66 0x1c1c4f5857d0be1 0x20dc44484bf0ed2 0x150c309456785a6) (w 0x1c9c2be84210636 0x11c4f58a230dc6 0x1a0c6e5870512de 0x7f435687630d02))))) (q (q (q (q (w 0xa444f3877104ba 0x54c3ef88370bc2 0x12dc1d48b9105a6 0x25844734421848a) (w 0x1864056854d0842 0x159c43581330872 0xc3a210c3a91722 0x22bc35983db104e)) (q (w 0xbc411e86ff0e0e 0x10e409984211102 0xb4c2b3886b0c32 0x2574594423d8752) (w 0x1b6435886d5121e 0xbcc1768dac8843 0xf144d980b1015e 0x1d9448789bb0792))) (q (q (w 0x15d42998d9b0ec6 0xec17383410882 0x12bc0f682ab0596 0x135c24a8c8b095a) (w 0x113428e83a9077e 0x184e69688808acf 0x1fec11e88770ace 0x21ac44488371026)) (q (w 0x10e44a2456784b2 0x1c9e30c823d10ee 0xf6c46b8c571381 0x19ec34188af12de) (w 0xea416582cd1b8a 0x1c82341c46b0bc2 0x295436880570d0a 0x1a0e1d486830792)))) (q (q (q (w 0x90470f83530f75 0x5c400480331186 0x304c2ec851d162e 0xe42120c6190872) (w 0xcdc36286e30636 0xc54187804700b6 0x243c35883c51b96 0xb2c68986d50db2)) (q (w 0x1a0c05681330482 0x322c26b888105e2 0x279c60981fd0b26 0x17841d484390556) (w 0x1f7c41b88890a9a 0x11ac11e88770a3a 0x159c39382910c32 0x8f612c88130ff6))) (q (q (w 0x3662120c4d71855 0x966023866d115e 0xc6e2ff8aed1041 0x120a1c8cab118a1) (w 0x82c11f456788be 0x2dfa105c0990122 0x2522341cb8d0ebe 0x38c433d46c582f2)) (q (w 0x1e3431781e104ba 0x1b1412281530752 0x14e460b86d88dc7 0x11c4ee837f07ba) (w 0x104422680030752 0x199436a8d9886ff 0x19b44dd8d988e43 0x38d2393c76b0eca))))))))) (q (q (q (q (q (q (q (q (w 0x15f4393860b0a76 0x1dc425082970526 0x10441bf87211156 0x8a41d483c3082e) (w 0xc22681530d06 0x1dc434d82b086ff 0xc7c0f082d90c17 0x2bc05880470c5e)) (q (w 0x5f44a447278006 0x1c9e11486c50e4e 0x38a23afc1fd1295 0x11042ff48278bb6) (w 0x164c64548c38a4e 0x9143c648d78bfe 0x155c19c87d88f1b 0x23415a48e78776))) (q (q (w 0x81434c81a100fa 0x278c34688b50c4e 0x784322853b02f2 0x1f6114862f0c56) (w 0xc6a046c3451041 0xfec21c8133192a 0x8161fd8ce48343 0x279c30188270c0d)) (q (w 0x5ee16a817a8637 0x17fa322c2db0d2d 0x3b450f408d811a 0x2efa413cc9509b2) (w 0x218425b8c9501da 0x1cbc6da88e69293 0x8a436886cd0d0a 0x239e229845112ca)))) (q (q (q (w 0x25764318535182a 0x21a440f88651292 0xea45c885e11c46 0x27061738dd49293) (w 0x121c503c44511b1 0x252421c83fb0266 0x287e00489c09293 0x13ec597871310f5)) (q (w 0x5fc50a471389f2 0x225e43f8897048a 0x1c1c250857d0c1d 0x54c16984bf0ed2) (w 0x21a4226882710ea 0x38b225fc003110a 0x38c4374437f86fe 0x372a50ac44d13de))) (q (q (w 0xc7c02382f31956 0xf0c20b84111c0a 0xea41bf8871142a 0x38c43634ab18006) (w 0xdf41af8a7c95a3 0xa446a242ed85da 0x228253ec8ab0ee2 0x2b445118a7d0daa)) (q (w 0x2ac443082d30752 0x1c9e22887269143 0x219443082ed1142 0x252441384bf1562) (w 0x21a42268896897f 0x10844d948a18752 0x7f402381e105e6 0xc6c702831f0d6e))))) (q (q (q (q (w 0x103c1e184170822 0x2ac44a88a150f9e 0x8a438980030752 0x296c55c864485e7) (w 0x114c2288421848a 0xbcc43182f1182a 0x12fc45082290e26 0xc05785e10752)) (q (w 0x2c437142f39292 0x2bca25fc003015e 0xe6c3b887870d5a 0x2e141bc8bdd0522) (w 0x4cc16982051232 0x68443a85d90872 0x6861fd8c95015a 0x19160a98683097d))) (q (q (w 0x111414885010c1d 0x33bc2438b850b9a 0x2b41ec84390266 0xfec64a81a10452) (w 0x2c320d0c2f31292 0x140644b84390266 0x141c39b85cd0bfd 0x784158863d0d32)) (q (w 0xc6c12286b903fa 0x1f3c43780470c5e 0x111460a878d0c8a 0x4cc102848706f2) (w 0x2bc05883a90872 0x8a438983fb0006 0xbcc0d083fb0a02 0x18220d0c3a91292)))) (q (q (q (w 0x1fc2179c389089a 0x1fbc1798501904e 0xbce3fc87e70fea 0xfec64a865f0fe1) (w 0x1f9c25b82f308d6 0x1fca179c1a10ff2 0x6843fc82f31b2a 0x1fbc2ef850085e7)) (q (w 0x14063fc87e70fea 0x121c12284451969 0x14041fd84390266 0xfec21c8c788a03) (w 0x254460a87ef088a 0x1fe417985010fe6 0x35520d0c3a90342 0x105c2088dcb1ac6))) (q (q (w 0x15c51a42f38786 0x112c22382db1b52 0x1bc417983c508ea 0x1cb4399890f1386) (w 0x2bc1c483a90e56 0x112e7118868888f 0x2592280c1a10c2e 0x243c46d835f1a72)) (q (w 0x177e1d4872b0e52 0xf2402a8b210da1 0x1bc165814b0132 0x12bc64581ed0262) (w 0xde4283877f1866 0x177c1dd855719e2 0x207c11485e10752 0x218424a84d910ca)))))) (q (q (q (q (q (w 0x177e1d48b911c46 0x19b448786c90345 0x5dc1ef86dd0daa 0x14cc26584cd05d6) (w 0x168426c84950bbe 0x185c71188610452 0x21944ae83a91722 0xea45c88e23103e)) (q (w 0x9622efc6170bc2 0xc7c35a86ab029a 0x104417985390fb2 0x28541dd855f082e) (w 0x8a42f083a9088e 0x5361bf83890006 0x5345c6893f165d 0x12fa0a6c229089a))) (q (q (w 0xbb4393814d10ca 0x96630b814d10ca 0xdf41af85391555 0x1f640ef8c8a85e7) (w 0xeec2ab83830a0e 0x38c4394437f8452 0xbcc00185e106fe 0x15c16d44478452)) (q (w 0x22bc3368697034e 0xbac0bb83db0dba 0x111c29984cb099a 0xc05785e10752) (w 0x125411482f3029a 0xc2c31f8a8485b7 0x1cbc1ed83bb05d6 0x1d943b3866d1376)))) (q (q (q (w 0x111e1148d390ed6 0x5dc1ed8cd10db9 0x14cc26584cd05d6 0x136424a82db088e) (w 0xea460a88630b42 0xb6e0a6886110ca 0x12541bf8d850e69 0x218400185e109b2)) (q (w 0xb6c228822905e6 0x14042ef814d04b2 0x10821bfc1a10c2e 0x2bc2f083a905e2) (w 0x298a1edc8650006 0x132c26682eb02ee 0x136424a837f0a66 0x11441ed88630b42))) (q (q (w 0x96443082f305b6 0x140411485df029a 0x5360d086170752 0x78212cce230fdd) (w 0x185c12c42db843e 0x2c7a0a6c14d0342 0x746d781a19432 0xc6e21c831a86ff)) (q (w 0x123437084351add 0xf6e09783fb0c2e 0xfec3c9835711b1 0x53471188070c2e) (w 0x30c52b414d847a 0x17841d488e686af 0x10447268d588843 0xbcc2268911082e))))) (q (q (q (q (w 0xef2223c293052e 0x492055c0ab0816 0xb341c182b515e6 0x34ec35186b10ca6) (w 0x14ec36886cd03c2 0x1784228842112ca 0x111c149829705e6 0x236411483a91722)) (q (w 0x204c3fd823d1122 0x102e0a68889106e 0x236c4af898104bd 0x108615886990d36) (w 0x97a223c057034d 0x102c25fc245122e 0x22443fd82291026 0x1f2205c23d029a))) (q (q (w 0x8a417983a91c2a 0x20dc444825704b6 0x2c411e88910ff6 0x534409840b015e) (w 0x8f444882291a66 0x1f60a688130ff6 0x6b211ec0c71831 0xafc4e341ad87d2)) (q (w 0x96e0f28b7c84af 0x38f215fc1331999 0x2f5468645019bca 0x182627b8cae8bbf) (w 0x33aa31fc4f70f09 0xaa449d464589c6 0xc260a983088ca7 0x2d5a32fc27f13c9)))) (q (q (q (w 0x2c6fa4683965e 0x1b265bf8d368d2f 0x2fca371c2a9129d 0xf542558c71000e) (w 0x9ac2cb86050b3a 0xaa40698271087e 0x129463582e88e4f 0x163c1e783490b96)) (q (w 0x162c21885ff07ea 0x2a423c2c61714f6 0x10e415f478d94e2 0x1a5e0948696857f) (w 0x1912413c5a117a1 0x32ca322cc310b1a 0x10e40c04897881e 0x48458641818552))) (q (q (w 0x239e6b586889143 0xa743b585851135 0x1aba14ec53512b2 0x34b443049119c76) (w 0x38ec5028e3912ce 0x9541d482a9018a 0xefc14086450c2a 0x218466081d89277)) (q (w 0x31408e82431c46 0x35824a4c3a90552 0x35624aec38300b2 0x1ce24b2c44d18fa) (w 0x8a44b2879d01b6 0x1974371816f0896 0x24ec4a4844b8502 0x21a4696887e9293))))))) (q (q (q (q (q (q (w 0x218c0bf8a9492cb 0x24ec4a489651c46 0x5e45e949498752 0x175c13985bd12d2) (w 0x6722dec5810afa 0xce452284a30b0a 0xc3c02c8631063e 0x1b4434882d314aa)) (q (w 0x76436687050d62 0x185c1408180833b 0xa0432241819292 0x131a2ebc3bf0302) (w 0x6044a485a109b2 0x271e389888492cf 0x37444e382bb0791 0x22d4457890f166e))) (q (q (w 0xea415886990d36 0x271e46c845108a6 0x21fc4f2c17f15e9 0x299414889c70452) (w 0x6044b3828107f6 0xea44a486170bae 0x2b7212cc2590303 0x12dc12c846b0502)) (q (w 0x19640ad42598302 0x291434881e9166e 0x124452a86d1003e 0xbc416981d91886) (w 0x1fe20f4c3a90db6 0x7a43f8864514b2 0x1f9c12c87f30502 0xefc0a682550302)))) (q (q (q (w 0x176c72941818752 0x7a64f386030c0e 0x196a12cc8650665 0x13ec62445d7901a) (w 0xcca32cc33309ee 0x76436687051742 0x196236dc3a905a6 0x2e3232cc3a909ce)) (q (w 0x2194054844d0ec6 0xccc27e84fb101a 0x2f12054c1810752 0x2a430b89498506) (w 0x1722054c1810cb2 0x331c3e88e2f01e2 0x3c613f897502ce 0x3c436d88710665))) (q (q (w 0x6040548659077e 0x17642128cee8153 0x25ec313830881e3 0x196622c8e1a8303) (w 0x2a444480410815 0x1b6e1b78db28817 0x183a4b3c0410ff5 0x1a4446d87050b7a)) (q (w 0x76436886c70d9a 0x2a470149c785a6 0xaa4062826e942b 0x90c2c284a10296) (w 0xb4c0ec86cd0e0a 0x1b44348840b04ea 0x21da50cc3a903b2 0x28542058a190232))))) (q (q (q (q (w 0x119a50cc0a91122 0x67429982eb0fee 0x16f444084510c1a 0x2cdc6e889c9138e) (w 0x22bc4bd88db0e0a 0x1b343fd84f30d22 0x76432d86d10d8e 0xea424b82d305da)) (q (w 0x153412a88371112 0xbb606284a6833b 0x129e1c180591515 0x14cc23387e105d9) (w 0x236c1ef860d05d6 0xaec1e486c7115e 0x90c2c0817702fa 0x239c59b827504f2))) (q (q (w 0x178444088d908a2 0x21dc41b88890752 0x102c50a846b033a 0x2a450c822905e6) (w 0xc520cec3a913ca 0x259a176c30f12ba 0x2a60548889033a 0x21820cec5d51295)) (q (w 0x20b40f042f39ca2 0xa72205c6c51496 0x36bc68e45bd82fe 0x2c8c3448665166e) (w 0x25cc58e840f11ee 0xb4c12a80ad0552 0x2fba3f0c7ef10c2 0x52c431824302fe)))) (q (q (q (w 0xaa432e844b023a 0x1f8443482290502 0x1fbc49d88690452 0x2b40a682811c46) (w 0xd2c08b444b8152 0x112e2258e028fc3 0x37fa0d0c1a10351 0xe3e091838f1226)) (q (w 0x291c2ed81f70229 0x244208acc830c0e 0x5360a6844b0502 0xaa421c811512a5) (w 0x45c4bb8d28822b 0x18641548439167a 0x2b44838115822a 0x1f40a6844b0152))) (q (q (w 0x2a8432c8a968fef 0xe6432c482d886a 0x20b446cc48d090e 0x18fc24e482d825e) (w 0x4ac32c848891cf 0x23dc1ca87ba91ef 0x45c0b7852700f6 0x320c0e68a470c0e)) (q (w 0x1f7c21c831b0552 0x2a4056812f00fa 0x1ea43fb814d0896 0x1cbc346407b829a) (w 0xe342838275110e 0x9bc3c484b30486 0x2b40b7806d006a 0x45c3fb84951c22)))))) (q (q (q (q (q (w 0x10e405682a90266 0x1864448807d0f52 0x112c03d80a90ff6 0x2794440407b829a) (w 0x5343fd83a900f6 0x1f609e88be80f7 0x53629f84c317e9 0x2cca18dc61518cd)) (q (w 0x26cc0a686dd03c2 0x2184438814d889a 0x21a2225c2451572 0x91455c8885029a) (w 0x305443280e8829b 0x112c322814d12a2 0xbc455c862f0da6 0xa0c0cc83a9077e))) (q (q (w 0x2c4057800300f6 0xcca074c2450152 0xa0c70480e910f6 0x30f45c640e980f6) (w 0x2194442844d0712 0x1ec19984f709f2 0x1832074c0e90c2a 0x13f427c84fb1812)) (q (w 0x3a42eb414d8666 0x371c67740e980f6 0x302c273858b0666 0x185c5aa83fb1292) (w 0xa0c1ec80e908d6 0x38ec50240e980f6 0x2b2c32f444b84fe 0x2b40c5887b0b42)))) (q (q (q (w 0x3a413f83d90152 0x221432d418b80f6 0x9541d4818b12a2 0x62e03d80e90896) (w 0x9540c588650cb5 0x25020c5c07b01d2 0x21c41c482f105a6 0x13ec432888510f6)) (q (w 0x139c274833309ee 0x62e03d818b09c2 0x3a413f81050151 0xd8a054c07b0316) (w 0x177a074c225043e 0x10403d41058552 0x1842020c0a91112 0x11344d98a5d129a))) (q (q (w 0x1ee39f88db115e 0x121a054c34105cd 0x1020c5c42508b2 0x32341204041808a) (w 0x314280444b892a 0xaa45a181dc8987 0x1ec40258a3289f7 0x9d2025c1d70a8e)) (q (w 0xa4c12d44fd8486 0x257c45587548baf 0x185c642465f82a6 0x1d560e18b988da7) (w 0x379a3d8c5d91041 0x256a3fbc4290876 0xf5a47bc0bf076e 0xb6c15a4907806e))))) (q (q (q (q (w 0x34408b42db8566 0x327c04840d180da 0x2fda488c0fd0236 0x5d249dc425086a) (w 0x5d60dc8d6503ee 0x1a5a4a0c3830aa9 0x5a4537406580ca 0x4ac4884697892a)) (q (w 0x142c4a0491180da 0x4924a0cd39063e 0x205a328c6790ca2 0x29d233cc291055e) (w 0xe545fb4817817e 0x254654d8a84929b 0x254e48c86bf1bc5 0x256e14b8225097d))) (q (q (w 0x1cfc46d88a700f5 0x327c174407b889a 0x25761a08367074a 0x162c2c985cd1c0d) (w 0x209621f882492cf 0x25de15b8b010f21 0xb0a3f4c1530fd1 0xb7c1988013002e)) (q (w 0xb1c1ea49c785ca 0x4c0068bab002e 0xba467949c98662 0xfd464a8828942b) (w 0x1a2c4c64a198c2e 0x1a2e22688d518ea 0x28661fa831b1431 0x34429680711429)))) (q (q (q (w 0xf72296c43f022e 0x2d250ac451075e 0x2d600186250c8e 0x189605a802304b9) (w 0x37ea323c3b107b9 0x191c05a4a338252 0x96012837e816b 0x272454183750909)) (q (w 0xb8401a82e5193e 0xfdc1e883b507ae 0x8a4116877286ff 0x28d602b862e9393) (w 0xad203fc07f0121 0x8b41c68d330cf2 0x22d43c4872f0d32 0x20e446a837f0d1a))) (q (q (w 0x4bc27f85ad1122 0x165421883d901c2 0xfdc0638745076e 0xd041b580128123) (w 0xf742228c9081c3 0x1ea42d6873f115e 0x14402784d501c2 0x16641da809101b6)) (q (w 0x1d14608858f074e 0x2461fb8431018e 0x1cbc49886790561 0x1d1c116838d0d46) (w 0x16b42ca87750e96 0x1cec0658c6b06fe 0x1e4c09780d701b6 0x204c40883f70862)))))))) (q (q (q (q (q (q (w 0x318443540918122 0x246048880701c3 0xcc416382c31575 0xe64009800d002e) (w 0x10c424689190e7a 0x4cc26ac61907ee 0x1fa233cc09109ff 0x304c2ff88610a0e)) (q (w 0x1dc405689de948b 0xd8c5d349df8cbe 0x1a143128c64948f 0x189612285ad0e96) (w 0x201a070c67901c1 0x24604880e109fe 0x1654070c2e91575 0x13642468cef0d7e))) (q (q (w 0x10c430b80cb01de 0x168450c87850da6 0x2a12077c3f90636 0x357c59e82fd009e) (w 0xd41a588990e72 0x23dc1eb8cdd0b2a 0x10fc089811719b2 0xfe418d8291018e)) (q (w 0x19e61418794809f 0x34ca47bc8b511a9 0x19e43f78229009e 0x25cc1fc831b10d2) (w 0xf6404880ef100e 0x213463088028123 0x2fda50cc0410122 0xa440e184391232)))) (q (q (q (w 0x245e48b832694ab 0x245c52bc13314a9 0x91442180f10452 0xc6c64a87eb1096) (w 0x28641fd86170cf2 0xf6404888031082 0x9141934a198082 0x296e62085ca94b3)) (q (w 0x112e28e84d70895 0xf3a531c2831315 0x29962ff8c6b17e6 0x29c61fc82831989) (w 0x162c2c785bb14c9 0x9dc2c18c6c94cb 0x17645ee4a6194c2 0xfe41408a5a94eb))) (q (q (w 0x277c2ca8a4494b7 0x1d04455874b0d0a 0xf541658a02948b 0x180c30385950a0e) (w 0x197c0568a450522 0x61a522c7411156 0x13520c3c3d5015a 0x5fc5834a7b826e)) (q (w 0xfdc41687a894fb 0x55416b84a0905b 0x10a421d8d5e85af 0x37e415e81dc8853) (w 0x14742c985db1c16 0x20f417442bd89ca 0x33413e8c110b3a 0x10ee21883f71912))))) (q (q (q (q (w 0x3862188c6b01c1 0x334a410ca751041 0xd944a287c10b26 0xd96271851d1826) (w 0x3824d3c3f9134d 0x165455d4a758b2a 0x159e1c985669507 0x10c404686bf14e9)) (q (w 0x2a2e2c586d294eb 0x2a4621884e31826 0xfd421888d3125d 0x180c2528a8291a7) (w 0xb1a252c431188e 0x129454543318662 0x12961fa84310c06 0x6f227dcd0f09f5))) (q (q (w 0x333c193492f8476 0x29e456643278fe6 0x1d2c5ce87ef07b2 0x80c5234a838b5a) (w 0x229c30889b306ba 0x11345c689e3171e 0x1a441228a8302ae 0x236c457874b0d0a)) (q (w 0xd762a685ad0e7e 0xd743f7843f1489 0xa5c0da435d8b5a 0x18443128d690a86) (w 0x373c3238b53114e 0x22bc3a58691048a 0x16b439f88db171e 0x21c43f8844d1a06)))) (q (q (q (w 0x1534020835d10c2 0xd763c68806836b 0x15f410182d71aa1 0x191c453861114ba) (w 0x22ac3f2844d0c1e 0x1cfc46d88af0e82 0x189610d82b48a87 0x16b42a6878d0a85)) (q (w 0x6d41ae81b50006 0x150c3c688088a87 0x2e3c45d41b5836a 0x914323825d16a6) (w 0x236c2f84543971a 0x304c2e685ad0e7e 0x7722f8c1b5087e 0x25c0f786478466))) (q (q (w 0x16c3bf8085025a 0xc3c18a837900aa 0xb2c4e3879d05e2 0x1d2434286b3030e) (w 0x112c43185ab0e96 0x17c43f787c704aa 0x304c2ec85db0b2a 0x10fc2f8835d036a)) (q (w 0x61c21f8944830f 0x31843f24187836a 0x15fc60a41b58f1a 0x236c2a1435d937e) (w 0x1cfc3488685115e 0x1e3440885ad0e96 0x61c41987f9089a 0xd743f9444b8522)))))) (q (q (q (q (q (w 0x6d41148a528a87 0x180a0dac44b0522 0x1cfc46d843f0492 0x6d60da844d0b62) (w 0x2acc28384f111ad 0x2e4a124c5a7096e 0x22ac4ef87e90b2a 0x24412488628897)) (q (w 0x1a14397844b10c2 0x16ac3a587410e8e 0xa443c682ab100e 0x1fbc0c388690452) (w 0x2444314249836a 0x92621f82488897 0x8a42838ab30895 0x1cbc12a87ef10d2))) (q (q (w 0x61c0da85ab0e8e 0x10fc3c68607100e 0x26320c3c249036a 0x16b439f88db115e) (w 0x22620dac3d914f2 0x2daa124c43f167a 0x2212225c2a9087e 0x4c412445db9b56)) (q (w 0x31c1eb45f1818e 0x12d424a84f08c0f 0xb2c283814b0966 0x16c579855f0352) (w 0x13e46cf47e98456 0xd0425648bb89ee 0x201a1a2c3a1068a 0x13fc43187ef173a)))) (q (q (q (w 0xe8652685ab0e96 0x29344318d810fdd 0x235c30c878c91af 0x48441743a18742) (w 0xe84311818691af 0x14d451849458b4e 0x1cfc6ab82f10ff2 0x14b24c6c3a10b62)) (q (w 0x1dc43a78291015a 0x21bc0a988ab13d6 0x304405689268a5b 0x16c3c1852d0596) (w 0x8a40a989730352 0x1d2c342866d0e82 0x293443f85b110de 0x2d1c302452d87ee))) (q (q (w 0x16542ce82b10522 0x202c0668c891822 0x8a421883f70a5a 0x21fc2d8874b0d46) (w 0xe844a2898d0fe6 0x1d3e06383d08a5b 0xac414886050b2a 0x8a41fb88870a0e)) (q (w 0x1a8c3a3872f0862 0x5c2493c5b10e96 0xd4c03984b50066 0x11646ee89c70a4e) (w 0xe34242878308be 0x25cc3d0892706f2 0x10c42d384f1149a 0xe843f9887f0a5a))))) (q (q (q (q (w 0xce4a2898d07ee 0x8fc154874d0225 0x17c09b8395012e 0x2b9c3eb87830102) (w 0xb2c1728b81138e 0x32246088599076a 0x13c41fb8033019a 0x1f3c3f984310b4e)) (q (w 0x16c43a486b310fe 0x14b41d08945131a 0x1ce5a08d128067 0x1a4439f8081915e) (w 0x218a11fc5a90e96 0xd4e11f8a4d09fe 0x6341488bbb0379 0xb84191826b00c2))) (q (q (w 0x30460881050b3a 0x334644827d0876 0xd4c2758c611016 0x169c2d4874b0d46) (w 0xfdc21887cf0066 0x41611f8a4d10c6 0x322413e859d16b5 0x414630880b02ce)) (q (w 0x8fc43184310066 0x29cc2664033949a 0x15e434941058996 0x293450c803286a7) (w 0x3344b9844a8743 0x1c9a21dca4d0742 0x10ee21d83a104fa 0x112e3028b2504dd)))) (q (q (w 0x235a124c5950491 0x12ac13744b58522 0x1ce2275c6050957 0x5bc4b388170326) (w 0x22643ce897315ae 0x135c28e8b81095e 0xcc21d87c7092a 0x169c3118a4d0552)) (w 0xe842d8873f11b6 0xe84069843f030e 0x30f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(18,4169401036213244305413),(25,1139537163857109079),(28,8560320698774942154901),(32,16979255381),(34,8120885333),(35,15089819494550180372486),(37,4888635188481643205669913334481065),(39,626472924034078115244152717373),(50,76472675419213485636198533),(57,188037292941399),(60,5030582337589516297595698359206008),(61,1697984618370441303),(62,14094924823110485860390),(63,62870046294216368882516103),(64,227069955727447),(70,77380587633869427754893521),(72,9335092949921024442455),(74,72845418376549429549342860),(80,8892253978219376681096),(83,9187550532977523703905),(84,116562259910788),(85,117661972979867),(90,103366625956796000312016900),(91,75264487721594722473812080),(96,1026939476591943827),(104,8117526762517664243845),(112,76472970819351584565772492),(116,1842034377115516977),(119,9335174024612942627029),(120,633901773527669425849033752790),(128,30528992813381748808515604),(129,495449291633590304),(130,74357719601440902302318798),(138,76472970819332340091977876),(140,1139543212245655733),(142,1121499673456427156),(156,5132071149981424160061994871103650),(157,139102718189781),(158,1612356293946564646),(159,139104932782293),(160,9335174030110769184956),(166,761156171486347314),(171,1387164214124494893),(173,10773132750418941878276),(174,53175367061162516977590561641689399302),(175,10773348927599370608644),(181,1139529467276443844),(184,810742502202318980),(185,1026915284316102788),(186,586853704731351957705168593062),(189,487301963791026689956416772804038889930793),(192,15681592505930850148393),(195,9335061424722827747415),(197,77380587521267891392741535),(202,4612194984565821653040),(203,126455716831366),(205,1950091627557437481),(206,304565289076457720656460890156),(208,34155733378734739530481672),(213,1139534415213011140),(214,1139534415213011077),(215,463926290513526825),(216,227056735281239),(218,756671264361996328),(225,77380587521266241387331744),(228,9445818456959444779153),(229,1769972931565568044),(232,210015110307927),(233,21476384816),(236,1531279404348096532),(237,1932106369059225687),(238,102266259734690),(240,1819512527668027438),(244,9445872508950931685538),(246,71335183677961894102442152),(248,9445872477612233072813),(252,1067474069577007252),(253,1477231810236170308),(258,1153058408905801936),(260,7047444454062500708488),(261,594274089346039146732810502280),(262,72241877839982844467003528),(264,210562785665094),(266,1616859344019447902),(282,837766848812695697),(286,10000318548),(287,8121016407),(288,1085497268072390820),(292,626470203840253977192719188116),(297,102266662445202),(299,32039670540121858879045636),(300,1008899231706701909),(301,37480832969660160073408558),(304,11363649242107862130708),(317,125353319235684),(324,55617265986644105547751509),(326,68725315903567),(327,1108009767241474203),(334,62129319952422),(338,70126220762169095992148113),(342,1135011022027194523),(348,80273342496835),(349,32039855016569794759639046),(350,633901773933556344464017268898),(351,139103321890985),(352,216060880781411),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(359,1603350193599430733),(363,1603336999258103813),(365,14906410425567597207584),(371,116561924366468),(372,125358017388676),(374,446469242895869996771437017549746372493318),(377,8412724160559378243625),(380,12027736550504854511622),(384,1153058410315186389),(385,126457663250566),(386,126458200121478),(388,13209201878897367883817),(392,237502900961340),(397,1139547611097522392),(398,123709890478204),(399,15053020595190753755202),(401,923326993851793540),(403,419270416474529973559419443055368629297202),(404,932334193106534532),(406,1720442134777831503),(407,986377388634980484),(408,65894242622850078675615876),(409,92915846799445),(410,14021056788617746849869),(418,72544109497576526230200526),(423,12544348973408069525524),(425,7220844860069998348710261379465262),(427,990895282853126277),(428,180326282944580),(429,262474118076930293647676858374),(430,62129319952471),(431,227056735150159),(433,1842030525603495980),(434,77380587629366377950445736),(447,68010194880070014773371013),(451,12987070831176427241489),(455,62128917282833),(456,34156213174254881670037540),(464,1139527815793680471),(465,4612235519711112560688),(477,1657386792661942313),(478,981902380739747986),(493,76473745582598280105418804),(496,188023401332823),(498,8117553768722198593676),(517,49183728018800916076889621381783896068),(518,2695489),(528,423371353878822932),(532,9335061429123894853728),(541,1139536064345481303),(547,1333091880732508167),(549,42041906563379013144375681031152746644),(560,139102919516319),(561,123160269340830),(562,1008928926708981966),(563,1071984270166769830),(574,141302277578865),(585,4612163447822349778997),(588,4612194980717128228946),(594,77380587629359780612186300),(595,279802257308662908634049880069),(597,71637304308265030409142420),(602,12684894329),(606,1612350795918622767),(607,32988905996308),(609,101167217885353),(610,3221536800),(611,1121531562716569781),(612,1715922041267961924),(615,125906229469331),(617,1878056575655616589),(618,1139543211977121952),(629,5132068668962635935038549425275028),(634,7969880750134926672005),(637,77380587593326032837787810),(638,2539699),(639,139104395993301),(640,828761848916811924),(641,563012082740985904),(642,563016481458987089),(650,1711436586065633325),(651,13429734148748914294828),(652,13429788193594314162220),(653,13429788191944442740780),(656,8892375604550803300525),(657,1139543212782297220),(663,1135039063399170220),(664,1135037413527748780),(673,8486258940772507901992),(677,131957436039342),(681,1400686560898859058),(684,1531292599561445461),(691,77380144799410672119701663),(693,636377351706831180215142916232),(695,119989023840511190087385094),(708,136903963369685),(729,544961945942671368),(730,277331515939669825596911108140),(732,120960709206197),(734,62129319952425),(738,8264952049585493540905),(745,1711436585125773371),(747,307042983687456032970898808878),(749,202326246514729),(750,9076816018191838306482),(751,6936804533563708219540),(758,1711436585126035516),(759,1711436585126035509),(760,76473782543651419266187409),(761,140754200223925),(771,120960776315076),(772,309519165997544756919495245870),(773,3726548580652896616489),(777,9150620954451440754729),(783,75264155684703894810968198),(786,175925014896672),(787,3481897),(788,1751958533056086060),(789,1787965337157812228),(790,4612100396326377136148),(791,1823994134176776196),(792,1842008532686258180),(793,29319845709414273399291921),(794,68725651243040),(795,23019339870),(796,4612194980716792684580),(797,11400650838089163833364),(798,508966136889966640),(799,279807395833728110513388732462),(800,2515298597341762042045660530327618),(802,9335174030110769184952),(803,8892168410377017901201),(804,83722024154955344087973954),(808,262472305868936625203332784144),(809,626470203544975451130223132820),(811,1319612968828518444),(812,9150598493085333971064),(813,761166616981053492),(814,139100570427556),(815,1032519373351505834276999733268),(816,210014909112367),(819,1589797059492610056),(820,1153058409375654104),(822,3547433),(823,14352044320389790793794),(824,14499618272979467206722),(825,2150098843603384418182525842767876),(826,1819512527466643500),(827,118761551708356),(828,136904701575337),(830,270245118056103968),(831,563000536660877332),(833,911161349783844494285801537584),(834,3547445),(835,8117553784115428581524),(837,6510272565),(840,3547447),(841,37480611392548597437677612),(842,193520556802065),(843,8560329707623531487365),(849,3547457),(850,1657393389933207569),(855,1139547611433017528),(856,3481929),(857,3514697),(859,14942340130748496445506),(860,224307217989731),(861,14610298737421724516418),(862,138554573168781),(863,9445872495206566863053),(864,1878068121400131634),(865,3187055),(866,508962286787223593),(868,59152937974807478921969944492704645156),(869,3407925),(871,1711436586065559605),(873,9335174032859749687509),(875,972895731307806868),(877,16040771783),(880,9445854485756463677600),(881,139100570427539),(882,12950091770787864870978),(883,80273342496875),(886,3579091732649654616072),(887,508966138031079441),(888,3514721),(889,1612350795918647366),(891,756685010740740136),(892,1026900988382969956),(893,954843394345042004),(894,1134987379439861884),(896,15385071001765033975876),(897,3449189),(898,3481957),(901,14020088513050473963580),(903,3449191),(904,3481959),(905,1035890043883544624),(910,1080944183911415920),(911,486445391383273513),(912,15348082927576656674823),(913,963850593599782998),(914,1085497268072390852),(915,139102516609205),(919,3481969),(920,1035908187637710950),(923,1860053722890649650),(924,1008886589873487968),(925,810728206269186100),(926,9445872508950864920789),(929,68727597662268),(930,9335065929974743187604),(934,68009752131199995640766599),(935,120960776315090),(937,9076843046387410083975),(938,42540427879315699840779119747816226916),(943,433311053604868139712348897324),(944,1031448572636463213),(951,67077121941551),(952,15385039458423552778281),(955,1612350795918647383),(956,8117540287059636330629),(962,1139547610023633080),(966,140754468642997),(967,86871217586308),(970,1121523315305283753),(971,1761412),(978,1031445275444158597),(982,9224493560170953719986),(984,77380587588826833874542796),(986,9076883578782177681577),(987,68915560935102388437680265),(989,1117012568181407864),(990,15053034108739421585474),(992,76473745654667421699965096),(994,136903627808861),(996,2150190453584401461496005454520324),(998,1878069770868924493),(1000,74659729681894428019957924),(1001,131406002446470),(1003,66498890031610684440100996),(1004,307042076661112988414421516332),(1006,563010433473847383),(1008,8117490738670326775956),(1012,500950148459655933253255014664145278935057),(1019,9335047913926496157736),(1024,563012082606710825),(1031,7711153400711058325512),(1035,8117526762517664358547),(1036,227056064118871),(1038,3137586),(1040,633901773527669423099382169712),(1042,77380587588826833606058132),(1043,1139547611097522360),(1044,633901773527669425848832401556),(1045,9335137994716412084412),(1046,77380587624862778054582392),(1047,8120664096),(1048,1035926876180766772),(1050,1080990366486618164),(1052,1116972980930379896),(1054,7859141737249454235781),(1060,20804657199),(1068,1657386791655301168),(1075,1531274456545263621),(1081,1585329197751713884),(1086,1657386792527863849),(1091,1657386792527724585),(1093,13577312588992682000429),(1095,15385147574503235821645),(1099,8153924806872417345577),(1100,1139548160517644476),(1101,29058547750),(1102,846777897163497605),(1103,25636610142),(1104,9445746396616224137249),(1105,779213455983067284),(1106,114860497212369227316109380),(1107,25636356179),(1108,7859263343234412232836),(1109,3416421),(1110,34156213174253781957345348),(1111,3383639),(1112,175929444237353),(1113,1612459098283761702),(1114,3383607),(1115,3416445),(1116,37783433305410893599178784),(1117,202326246514768),(1118,1071984270166614182),(1119,210014909112423),(1120,14021128846212858519629),(1121,1153060609606852813),(1122,2539643),(1123,3383390),(1124,8389378135),(1125,1013432525396541492),(1126,37783433323425292444385340),(1127,114358941237381),(1128,1130524467246309524),(1129,77380587629359780612186260),(1130,2539573),(1132,5192910949640395834672099385139320),(1133,3383679),(1134,563003285909987388),(1135,14228160596),(1136,16913195132),(1137,13614260143428863828028),(1138,37783433377478385121067088),(1139,59152937974807478921969945592753242158),(1140,8744711522236567945300),(1141,1153060609405583580),(1142,1612349146651205702),(1143,8188272734),(1144,990910679573217461),(1145,3448953),(1146,2891897),(1147,3383349),(1148,563017030878855200),(1149,1441184868859117585),(1150,977373484559269928),(1151,3137889),(1152,196271215091815),(1153,1544781406935744532),(1154,101712879058984),(1155,8117540287062857785477),(1156,197369250111570),(1157,169881459138601),(1158,107606942186586264648056868),(1159,3416405),(1160,8301750990731933188229),(1161,1445708812874547232),(1162,62128917299217),(1163,3726512548007385628713),(1164,9445746396616225054880),(1165,210015110414430),(1166,3449173),(1167,25692699239112873404039188),(1168,170979897262150),(1169,29319845709414273399390228),(1170,175930249977901),(1172,136904701567145),(1173,25636610158),(1174,972878685253304456),(1175,72846340749786860317974664),(1176,8120565792),(1177,563012082740887584),(1178,2629943),(1179,16912449622),(1180,1112492474403037332),(1181,9335065932723455115348),(1182,19931742246),(1183,3137905),(1184,67798376576657329583401236832008650818),(1185,1116974629257904180),(1187,1153060608666992819),(1188,1153058409375604905),(1189,262470492037476332793191841836),(1190,68010121088617062100770900),(1191,103366442524819),(1192,5050929130352703849243490825650342),(1193,348491185126494604884314715436263392149556),(1194,963872030854643752),(1195,9999908916),(1196,210014305050718),(1197,62125964107796),(1198,72543961905605138991079621),(1199,3416373),(1200,1153060609002676412),(1201,2793781),(1202,8855473106447699206185),(1204,30528992889958886600376340),(1205,3137857),(1206,60479448154144),(1207,3514709),(1208,9445854497302006636713),(1209,1319008),(1210,76473118411300978417803400),(1211,96722920763017323042275360),(1212,3088705),(1213,3383655),(1214,2941285),(1215,25636380763),(1216,25636356147),(1217,1531270607113969684),(1218,508967237341282352),(1219,563012083211083824),(1220,1153060609606820021),(1221,1153058410315030712),(1223,1081430),(1224,32988704587808),(1225,270245118056071188),(1226,32988905865236),(1227,6493974569610265034885),(1228,208915598639164),(1229,972878685320413193),(1230,1121531562716496053),(1231,208915598770236),(1232,563000534983131174),(1233,14429880372),(1234,1121512867863625780),(1235,1153058409375506601),(1236,27716755543),(1237,27649343520),(1238,972878685924491397),(1239,216195324652552200),(1240,107606942218116409841975316),(1241,1540284404713799750),(1242,13540387581146570522690),(1243,2271904730338006202848682145497134),(1244,732930629404109478262535954470),(1245,3449175),(1246,70126183868677649702387846),(1248,5132024103121443089840328007811204),(1249,3449161),(1250,67076517937190),(1251,1031444175731146949),(1252,92368641335345),(1253,76171182117838041390874820),(1254,71637414930176079903924360),(1255,623994324093810174514053849224),(1256,14020088513050473963612),(1257,12986944723789992796192),(1258,1121531562716471465),(1259,169328817643556),(1260,1603349094557589540),(1261,2793801),(1262,123314344747336099095494722),(1264,9335097462319832735908),(1265,20804182054),(1266,56630687973417),(1267,139100905914530),(1268,972894631594926228),(1270,549492487162134560),(1271,1585329197751697495),(1272,549499634591768614),(1273,3514711),(1274,37783433282889047305846804),(1275,10920927384338698674214),(1276,8560118005450527793189),(1277,126035018141776923609833493),(1278,563003285574426694),(1279,208915598770268),(1280,9335160511064878760114),(1281,13134568224770857803817),(1282,9335174032860353724600),(1283,14965989461),(1284,1540282755446382662),(1285,13134545706772720951337),(1286,4612194980716792684626),(1287,68723033817120),(1288,1333127614860410888),(1289,4169401048307872350216),(1290,22951977047),(1291,1711436586065731629),(1292,1139537711398125655),(1293,115466436739913713867169852),(1294,1153060609606910165),(1295,5132024103121443089840328007811219),(1296,1531279404817883156),(1297,1531279404817883218),(1298,37783433377473436244942930),(1299,633901471333153050184327233708),(1300,117658348167263),(1301,1121523864994226360),(1302,1026919676791791668),(1303,14020088513049064480837),(1305,76472675441733133778714769),(1306,14942159959821339664388),(1307,3579082725450399875080),(1308,37783433354955438108090450),(1309,1477242806694625348),(1310,114861087508179586625601596),(1311,103915996954786),(1312,15385147558010427047996),(1313,1477236208819634246),(1315,277332120402588641210264829996),(1316,14094924823110485860422),(1317,10920981453922841731110),(1318,8120967255),(1319,11843318661459562856465),(1320,828761849185280148),(1322,5192923324204827137582702210482237),(1323,633901772974222062693200330813),(1324,1387164214594281513),(1325,1153058408100176040),(1326,25300811814),(1327,12544222866021097775172),(1328,463918595072999462),(1329,1153058410315030697),(1330,633901773859796389218060247225),(1331,117661570228358),(1332,72845455265533977341075592),(1333,95668787273862),(1334,623994323909329235074583462020),(1335,8560320698775009263749),(1336,1139547611097374889),(1338,633901773527669425848832401617),(1339,126037453499358650271760469),(1340,963862685744357416),(1341,1139543211977121937),(1342,1612345298226176041),(1343,197370726719591),(1344,1121528813870391480),(1346,1121523316177813670),(1347,1121531562716471480),(1348,16912752764),(1350,37783433377473435774976036),(1351,9076811514592278274246),(1352,77380587629366377950486741),(1353,3800470679781909250086),(1356,846777897162416149),(1358,8117414164280978440340),(1359,33551491928950896100589612),(1361,508966136084504593),(1362,1153060609606910177),(1363,24093081710),(1364,563012082741067817),(1366,7969822201691711471749),(1367,1121528813870293176),(1370,1720571877821046854),(1371,3984951637365872042066),(1373,9335065929974743187652),(1374,77380144799408473029337248),(1375,9445746394416664912032),(1376,9445746396066469306528),(1377,9076838540034976899143),(1378,1121523316177961144),(1379,9445872500154973225119),(1380,60479716868155),(1383,945896818532990976500565655612),(1385,8389599326),(1386,846777897163235461),(1388,9445872513900143747260),(1389,1080990368634101844),(1391,1842030525804879918),(1392,972894631594852533),(1393,37783433377477284535599152),(1394,1022420481855627428),(1395,1477242804748230673),(1396,1022418282630906004),(1397,118211795779765),(1399,4612194984565083340848),(1400,4612194984565083078673),(1403,8449437547608159715461),(1404,4169428079251954999304),(1405,1612349146651205670),(1406,3375225),(1407,14362591365),(1408,131951059410985),(1409,77681785940487371027021960),(1410,8117414159882596286597),(1411,1612345298226176038),(1412,1139540462862303355),(1413,175928370339857),(1415,9076870068535266418886),(1416,7969952822021810364549),(1417,209465354625127),(1418,1130533264211607716),(1420,1135032458745126981),(1421,125355601207437),(1422,564567155771016743521914978452),(1423,1477242806694608904),(1425,1032498819066746063026261762116),(1427,633901773785977887723682726069),(1428,15384967400829514850324),(1429,1139540462862303411),(1430,1612349146651205673),(1432,1477240606530576454),(1434,53332421550112),(1435,2539539),(1436,544961945942654984),(1437,1531277205727518788),(1439,1080994217999442092),(1440,2539603),(1442,125358017388709),(1444,1612345298024710185),(1445,1139529467276443829),(1446,8117540287063797440645),(1447,7464659628802952667877398832029704),(1448,20804755494),(1449,170427658084359),(1450,136905372737705),(1452,2891870),(1453,959367887847833764),(1454,208924121587772),(1455,1711436585461653564),(1456,990910679573217301),(1457,125358017388685),(1458,68916889244808477129744544),(1459,208915598762076),(1460,208915598639163),(1461,564567156693371961605902041236),(1462,229256563884124),(1463,1711436585461653596),(1464,210014908588079),(1465,1531292599292960835),(1466,210013029539887),(1467,3129451),(1468,262474117818675876615743135750),(1469,13134568224769045602309),(1473,1711436584051941421),(1475,6896281739058667973788143892611076),(1476,1603340847884836932),(1477,1603336998922854436),(1479,25636356155),(1482,108312969494662),(1483,1333088032240345093),(1484,1026940575633997924),(1485,66525822746632),(1487,210014908981327),(1489,25636487227),(1490,2271899778577775274351287710793772),(1492,175930249535520),(1494,981902380337037398),(1495,68916889244796382031970464),(1496,7748142940296344128765738736795692),(1497,991326),(1498,1139547059999326328),(1499,136350247559288),(1500,1139540462862303419),(1502,1477236207812411397),(1503,77380439942792452984569952),(1504,8412688192243149996164),(1505,9445872508951535780027),(1507,7859141737249454276770),(1508,2941239),(1509,24092491814),(1510,14942340134597927993410),(1511,1121517267924459668),(1515,564565946697609663854914306196),(1516,126035128889805808591347780),(1517,1878060425020194884),(1518,1080983771162443888),(1519,3383346),(1520,2629682),(1521,74357498236005667501834374),(1522,8117490733720645304465),(1523,9335115471767049961634),(1524,23690453086),(1525,4612194980717128228900),(1526,12987985061900917964832),(1528,98967322140813),(1529,130307430326404),(1530,170431214927919),(1531,981901280825409620),(1532,9150566960191495512184),(1533,1711436586065690677),(1534,463924093772152873),(1535,140754200223928),(1536,544988887400448032),(1537,1585320401456857105),(1538,103366241173673),(1539,4612194984565821636688),(1541,9335174032859279851704),(1542,756692158371627048),(1543,92369648123944),(1544,9335065929974743072916),(1545,9445872513900143747292),(1549,8892375604549394137252),(1550,1603411766250586180),(1551,7969822201690503389317),(1552,1049447026616762533),(1553,972878685320413319),(1554,68916630859771112412479620),(1555,68915560935102388437680260),(1556,990912328840544404),(1558,563006584780136489),(1559,69519433296853229529374760),(1561,1121526065091354820),(1562,1121523316177084485),(1563,415998331756530938785947517062),(1564,1121527164602982497),(1565,1153058409308528824),(1567,4501514520123564343376),(1570,1013430876867567764),(1571,9445872506202488479932),(1573,508963388580864038),(1574,1031425481885761669),(1575,57128128270896396512624776),(1578,8389599342),(1580,1337625720956297257),(1581,11363649242107861958661),(1582,8120582182),(1583,991282),(1584,991285),(1585,3726656681889508229128),(1587,1153058409979633880),(1588,563003283762200614),(1589,990910679573217413),(1591,7268863942938726662278),(1593,9187564043776003080376),(1595,170431214927913),(1596,1153045214564942040),(1597,102762089250996398223433765),(1599,886464203846024866999950450725),(1600,9445746397716005191839),(1603,17614319690372888063741565640026431525),(1604,1013430876733325493),(1605,71335183677961894102401192),(1607,76473745681695617137934504),(1609,1031427680908943508),(1610,1153058409308528856),(1612,9335174032860353331369),(1613,544759511306622051278283489413),(1614,86871083065377),(1615,1013429776952729733),(1616,68727597834343),(1617,119311306784854),(1618,1711436585126027349),(1619,15385147560759206117436),(1620,8302007727800557535380),(1622,9076798002144061571207),(1624,210029672931415),(1625,3800484193329906098217),(1627,1950091627557437460),(1628,1585355586030764112),(1629,1121528813937500375),(1630,9076843046387410583687),(1631,9187523510829668032647),(1633,9335137996365948010660),(1634,9335174030109896540329),(1635,9445854487954815623337),(1636,71637304344289428509073540),(1637,3547174),(1640,29058572326),(1642,1387190602873348146),(1643,25636577390),(1644,139102718173394),(1645,16980304085),(1647,14094852772111974023247),(1648,121510263562405),(1651,990910679572709523),(1652,9076798003793396162695),(1654,1040457421158785193),(1655,5192923331761425220963724154306774),(1656,202317723713553),(1658,1135039063399170237),(1659,139104798572757),(1660,9224385468831423414426),(1661,20871348272),(1663,1121513419298078901),(1664,170428396429350),(1666,1603336999258464292),(1667,128106796458149),(1668,1612349146651181143),(1672,1139547610023649464),(1673,188023401275474),(1674,20804059155),(1675,1139534415213011125),(1676,950360688592978068),(1677,15385147574503101579341),(1678,234198726703366148),(1679,940942028867029695485570416676),(1680,123155973701728),(1681,901327947572999531092253442116),(1682,68725986730022),(1683,981897982155816976),(1685,9445818456959444689056),(1686,56631359103017),(1687,61147003104704680988997221355635703874),(1688,1711436586065559597),(1689,4026966064),(1690,76171514222287810125799608),(1693,262472003526792244406432153644),(1694,1531279404482338836),(1695,25568968752),(1696,138549136490620),(1697,9335174030110970544343),(1699,136903760986196),(1700,9482747966750479745108),(1701,131956831281231),(1702,1121528263174127700),(1703,2150145887743171664255145149112326),(1705,8412679160296561352741),(1707,25300885545),(1708,508967237542723632),(1709,1657386792662081584),(1710,210014103674967),(1711,1008926177124515936),(1713,1477234009930588228),(1715,262472305979671137239970709570),(1718,13503521126143398363185),(1719,8302039248048468779060),(1720,1032478566496729694434828591136),(1721,1153060608667295932),(1722,1135030259721887829),(1723,9076870067985174806567),(1724,227057540538455),(1725,68727597703255),(1726,7969952809929598738592),(1727,9076870068535266394247),(1728,8121016361),(1729,8120942630),(1730,3547189),(1731,972878685320405128),(1732,170431214952489),(1733,1657386792192319536),(1734,210015110439015),(1735,70126147164364328347664516),(1736,68727060881461),(1737,16912515196),(1739,101167217918116),(1742,1477237308465479748),(1744,1062977070778040357),(1745,76473450434700800018735264),(1746,1819512526996881452),(1747,208915598770235),(1749,202317723689001),(1751,1333091880732368901),(1752,208924121587804),(1754,1387137825308483604),(1755,15053097165180512075842),(1756,210014304976943),(1757,2150175606465360032561456377667590),(1758,13429788191944442880044),(1759,119688268305299409180672066),(1760,1139536064882180192),(1761,1711436585126035507),(1764,175925417607213),(1766,1612349146650951721),(1767,170427859460137),(1768,188022327492615),(1769,8302030241950336450612),(1771,195720251220053),(1772,1657386792192180265),(1773,1135026966690889852),(1774,1035947774888738918),(1775,188029843726418),(1776,463926293131092053),(1777,981897982156111924),(1779,981897982156013608),(1780,7231862348606625349765),(1781,1603338098971279396),(1782,1318928),(1783,7969822195093433647249),(1784,10940039302),(1785,13134644792563807584292),(1787,123155302629472),(1788,1085469776657326242),(1790,1603411766250340388),(1791,175929444540433),(1792,1720550987703746607),(1796,1153058409308160169),(1797,9335097462319832473769),(1798,1117016417478754424),(1799,262472003526792244405962391596),(1800,136350113235064),(1801,68725987008597),(1802,391858250913751047),(1803,114852565098909483380678705),(1804,76171182117838041390612644),(1806,1477234008655208465),(1807,76473450434699699634307231),(1808,27917697062),(1809,6510272597),(1811,136350045757525),(1813,24763564064),(1817,125354996957284),(1819,828761848916770978),(1821,139104798310581),(1823,98966717890612),(1824,2535563671855448907461402672087084),(1825,74962293160180313788874872),(1826,77380144799410672119685280),(1827,609138741206458775317888958598),(1828,30528513261094473547677716),(1829,1153060607593504956),(1831,1873550777609060432),(1832,56631627259945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c4ba80610e71 0x136c34b83a104fa 0xcc21d8a4d030e 0x61e17284b28067) (w 0x16542ce82a909d5 0xfdc0668c891822 0x5bc0c344eb8862 0xcc27583a0830f)) (q (w 0x33dc18040338876 0x184c3fd43a187f2 0xe84019843b90d6 0x13ae1ae87f88743) (w 0xf643f787f314f2 0x218462c8a4a89e3 0x14b60bf8d2d12ca 0x14b6296868b10c5))) (q (q (w 0x13c429685c51015 0xcc1d0843b0c2a 0x10ee34587ee8743 0x236c38289d90c1d) (w 0x2d82278c67b0d02 0xc9c13085950bea 0x54c122850709e2 0x28742ca8cd8864f)) (q (w 0x34b4437844d064e 0x29f45e489e2864f 0x218c43084f182fe 0x2ff2193c43b064e) (w 0x202c40387e51062 0x13b430a83f9064e 0xd72193c3a109de 0xc8423443a1889a)))) (q (q (q (w 0x12342ca812f01c2 0x29d40788cef0906 0xeea070c3f70862 0x1ca40d48a0b061a) (w 0x1c344bd866d1156 0x14d411487770e2a 0x21dc3fd889102a6 0xcc1ec80e10c2e)) (q (w 0x13b2078c32709fe 0x1e1453286d309fe 0x3c4440843b8c2e 0x3c619384310066) (w 0x10c4078843b1025 0x1e34078c033064e 0x21ac5fe87fa864f 0xcc19382f10c2a))) (q (q (w 0x10ec31183268877 0x24e42fe83d088d3 0xfe4140899d0b1e 0x13b423484ef819a) (w 0x10ee07883270876 0xc9c30a84ed09dd 0x3c4019843b1102 0x18341488b0881e3)) (q (w 0x1d9c2ab85070562 0x25ec38886a30e52 0x8a429a87770e2a 0x21dc3fd88811122) (w 0x10c419386170c32 0x11e2078c03301e2 0x89c1c5805b0cce 0x17545d843278246))))) (q (q (q (q (w 0x3cc1eb443b8c1e 0xe2c02d86ed0596 0x2dac0908bb70f12 0x10fc06987270552) (w 0x204c22680330ff6 0x3ce019886b0d16 0x3c426e85a10601 0x2c7a234c0f30c2a)) (q (w 0x189c1c48229169e 0x209227fc72f0d62 0x3cc23483f9018e 0x2b844f48b448a5b) (w 0xfe4138811d0b3a 0x30845ad4579819a 0x17f447883d70b3a 0xfe40668579054e))) (q (q (w 0x16845438091054f 0x15e6079852d01e2 0x91448b8973009d 0x3c42bc8281100e) (w 0x11a4434822910c2 0x112a027c0f30fde 0x16542ce88990692 0xaa42e08b4b07ae)) (q (w 0x112e21f80d30e4e 0x2b9c02a8ded01ed 0xf7436c86b109fe 0x14cc4c243dd889a) (w 0x11341ee85bf014e 0x1a2c40443dd8712 0xb2c2cc83a707ba 0x17c4148860a874f)))) (q (q (q (w 0x20440a983270f0e 0x165422583a710ea 0x10fc1eb82cb19b2 0xc9e22683f9018e) (w 0xe044f1819f0631 0x1ab43b18d630876 0x17c414887710d12 0x2c0444288751022)) (q (w 0xc9c114821b0442 0x16542258003089a 0x10fc1eb82cb19b2 0x13ba193c3f9018e) (w 0x1f92153c281054e 0xa9c07883270d16 0x3cc2968469009e 0x3c41ec80ee809f))) (q (q (w 0xf6407040ef809e 0xcc41640e1809e 0x386070804f01de 0x3ce06681210229) (w 0x2f8c222895d0909 0x1ea409780db118e 0xed407982b50d32 0x23c4608858f0b32)) (q (w 0x13cc21880f1019a 0x38430c88910452 0xfdc01980ef0ff6 0x13c2358091009e) (w 0xb4c5ec404f81e2 0x38620484428123 0x3c644283891175 0xb4c080858712d1)))))) (q (q (q (q (q (w 0xfa41f340f382a6 0x151458742a78766 0xe9e0bc8672864f 0xf76436861b1125) (w 0x236c3ae8e170c19 0x97c25f867b0d0a 0x1212204c5cf048a 0x145a21dc4590846)) (q (w 0x1f2412e433d867a 0x6144f844698346 0x132c0298a6a897f 0xb5448f4053899a) (w 0x109463c415182a2 0x21144c48a1885ab 0x1a4439f846b0102 0xfc441f85b10e96))) (q (q (w 0x2062ec82d507ee 0x13be40180411009 0x13ce01980410df5 0x13fe3e180410f7d) (w 0x2e22296c8ab1711 0x1045fb457985a6 0x115c16a45c1975a 0x17c622e8ac68b8b)) (q (w 0x17d622785390c21 0x182e14d82951a75 0x252a09cc4df0271 0x157c0d1833703ce) (w 0x34c62246138452 0x16442ce83e68ccf 0xb1416383e68ce7 0x1b4e2298d668d2f)))) (q (q (q (w 0x11456981d108a2 0x1f2630d8c668ddb 0x1fa21d1c5cf0745 0x116404047e9871a) (w 0xd8c38d851a8103 0x209626c84b08a37 0x273a416c94f0df5 0xcc42048bb805e)) (q (w 0x14c42ba48d78082 0x3cc2c181d88a63 0x201401984ee924f 0x1e1468884fe928b) (w 0x50c0a38d9689ff 0x1f2c26c8e1892bb 0x50c0e785e11002 0x37c20e7c7db0292))) (q (q (w 0x275a4b2c0dd0022 0x2572485c1531216 0x1a2c3e3495d8502 0x13c43d78b550f8f) (w 0x257439d89650f86 0x259e00a800b0022 0x25a6266854514cd 0x1f3c2d084dd09a2)) (q (w 0x25940a4814512ce 0x2a124b3c0110fbe 0x51400885a112d2 0x5724b4c14909c6) (w 0x278c59b8d890312 0x1d7435186910d0a 0x1cc42e782450bd2 0x14743f1829912d2))))) (q (q (q (q (w 0x1f2c27184af0a0e 0x1ee40a4814312ce 0x1f7c4ae873b12ca 0x57600a800b0022) (w 0x1f0c14184ff0f8d 0x1cec6c887e312ca 0x2c00887df12ba 0x13fe0ae87db002a)) (q (w 0x1a44388876b00f9 0x1bdc0bf8d890d1a 0x257439d853509fe 0x1f6c00a800b0022) (w 0x187a27fc7df02ba 0x187e0a481450022 0x1bec07784d912a1 0x1bdc0e787e30082))) (q (q (w 0x13fc3e785a10c3e 0x1f0c4ae873b02ba 0x5240a287df12ca 0x44005801503aa) (w 0x51628e824081df 0x9ba0a4c433079d 0xa4414c87b312ae 0x7ea0a1c143028e)) (q (w 0xcfc37641478676 0x50c2e787430bd2 0x1d0439f88b711b6 0x13cc02287e30b52) (w 0x2c3ea87b90f86 0x1152005c0150022 0x259400540118dca 0xf5c20785ec8017)))) (q (q (q (w 0x1d0445b899e802b 0x2c07741438b52 0xb2c24d80148017 0x3be4f482e8802b) (w 0x356a0aec0af0add 0xe8439841cf9c56 0x10640488e4e83ab 0x143c45240918712)) (q (w 0x2db43a041fb859a 0x60434042e98b62 0x10cc1eb41818cf6 0xd0e1a1848688ab) (w 0x115c279c423090d 0x15be219866689ff 0x1e3a30fc5cf1435 0x10542f5466781ba))) (q (q (w 0xc1e183849c8d03 0x152a0fdc41d03f5 0x84e26884cb0426 0x84a268c41908e9) (w 0x1534372c5a109c2 0x2c19482c50592 0xca43cb8bad03aa 0x756005832f0646)) (q (w 0x7546af83f515c1 0xb0c373865b0df6 0xca43cb8bad058e 0x954005832f0646) (w 0xb0c1638cfe8ddb 0x30cc5cc47b98016 0x9d23e3c5070a12 0x1a44382849d0b0a))))))) (q (q (q (q (q (q (w 0x1b3616986d10d9a 0x22d414084fd184d 0xa0458e44fd815a 0x13f43a8870b0522) (w 0x4d436683c9015a 0x28e420784191abe 0xb4c55180190752 0x16845f184d90df2)) (q (w 0x1bb437b82c50592 0xb0c2e086fd0f8e 0x1e5c5d687b90df6 0x2c19783230652) (w 0x25bc27e83c88033 0x15f424e86ff0e0e 0x136437c82d30032 0xb242d087c717c6))) (q (q (w 0xea437682c50586 0x1e5c2e086fd175a 0x2c1948323065e 0x312a00cc7b90df6) (w 0x1bb437b813582fe 0x1ee437d80190e62 0xca41918797175a 0x12ca00cc00b065e)) (q (w 0x2a7227ec1710a5e 0x7e425986cd83e6 0x200419986f68ddb 0x2eb402086fd0dce) (w 0xcbc19183290f2e 0x5ec12f47078016 0x1d842f7417b8792 0x1bb4234840f0296)))) (q (q (q (w 0x4840bd80ad0162 0x1c4414c8229056e 0x19b4342890f116e 0x1b7436a86d90d46) (w 0x13f41788d1303be 0x136427387310dee 0x1b9c164854d1396 0x1cec1d482c30572)) (q (w 0x2eb402086fd0032 0xcbc19183290f2e 0x1c1c37c417b8016 0x5ee00c873b02f6) (w 0x27520efc6e50e61 0x2aea1e4c5a109c2 0x522234cd5f07ea 0x1f746af814987ea))) (q (q (w 0x2eb416382c30a6a 0xcbc19183290f2e 0x1bf40bd86fb0016 0xb14164854d03be) (w 0x11a20efc00b0652 0xb0c19781df03aa 0x2c16383230652 0x5220eac17b0df6)) (q (w 0x1bec00582c70586 0x200437e414982f6 0x84c26c86f9009e 0x15341d087310b42) (w 0x6439d82c50592 0x75437b817b0df6 0x5246af8797175a 0x2c19783230652))))) (q (q (q (q (w 0x5ee1fc86768293 0x1d220eac5351a11 0x1e5c5d685a903b6 0x2c19783230652) (w 0xf520edc1491072 0xb0c0ed840f047a 0x2eb402286fb058e 0xcbc19183290f2e)) (q (w 0x76e0a488390016 0x76c6af83f70c0d 0x52441c80450df6 0xc8c1948797175a) (w 0x10cc00582c3065e 0x11437d81db1abe 0xc8c1948797175a 0x52441c800b065e))) (q (q (w 0x76e1fb84548293 0x32b20efc45b1959 0x276c6ce423d88ae 0x246a162c3a9078a) (w 0x2ada22ac8590a72 0x11a62f3857f0afa 0x2e605c80c90e45 0x1c8a27ec0cd04d5)) (q (w 0x1c8a2f7c06300be 0x95a303c06100ce 0xc6418a84d305ea 0x341c1e944d385a6) (w 0x1b76138867793d2 0x98c2c0858713e9 0x48c47d42638c76 0xfd446988288c77)))) (q (q (q (w 0x243c455890c8dcb 0x118e23183768e0f 0x3be1fc80ef19fd 0xc9a3b0c5611865) (w 0xec48347b985f6 0x2641b6808e8f8f 0x1f3e11481a286db 0x73a33ec2990cf9)) (q (w 0x244c31d47d58452 0xbc4530463b8716 0x2c0c3e347db82fe 0x152a3efc0cb005a) (w 0x32f45f14829839a 0x10f4215800c91a7 0x241e2178e4491f7 0x243604f80a3021d))) (q (q (w 0xab608882ad022d 0x244e30d84e30b95 0x120a320c37d0c81 0x2092241c3930c36) (w 0xfcc4ce4825892a 0x254621583d09237 0x5c20edc0c703b5 0x120427a48a39146)) (q (w 0x22a227acc6b07a6 0x308c07b83d1005e 0x22a6099843303b6 0x1e141fd87e3018e) (w 0x29433b8b5a92bb 0x2b842408c230586 0x12041eb496587a2 0x29445ad8c231842)))))) (q (q (q (q (q (w 0x25942ce83b7058e 0x1f7c68c84f48903 0xcd460044818902 0x16b440944f58832) (w 0x103c4ab83d08fbf 0xb7c6544965877e 0xf6c0c5895292cf 0x4bc1fc86170862)) (q (w 0x12341cc88ca87b7 0xe4c6e94953890e 0xfec09789530732 0x1b8421b88ca92d3) (w 0xfec4a989691197 0x4d44054953825e 0x203432d87e51022 0x13645128808826b))) (q (q (w 0x254c40885cf026a 0x20541fd85cb0752 0x4d65ff88050082 0x173c4048b1313a1) (w 0x20c455487e492d3 0x1684405896909ce 0x4d4401898b12ba 0xfec2e58bff100a)) (q (w 0x121a09ac9531022 0x31c21989671ade 0x8124b4c12f07f6 0x142457783790866) (w 0xf6c40a89691012 0x24144a988110452 0x1dd24b4c5a7026a 0x1b841ca8a2d1546)))) (q (q (q (w 0x10dc2138d6f1bc6 0x24144a98811025e 0x25a440185a7026a 0x8141bc8aee92d3) (w 0x8a4404850912d2 0x254c40885a7120a 0x195c0af4135826a 0x7c0f38bf5052a)) (q (w 0x69c0d18dc30bda 0x1cac348866d116e 0x5fc11488870e6a 0x12f42c28bf48caf) (w 0x7c0af86550c52 0x19b44bd81a70346 0x8a439a87290d22 0x203414a8dd902fe))) (q (q (w 0x14442818379092e 0x125c40683790cae 0x7e64a880b0452 0xfec00f88cb0409) (w 0x139c4a4401f8266 0x12f64a9879282bf 0x1114243840f003d 0x8a4499829d0242)) (q (w 0x202c0af87e502fe 0x138c40883fb192a 0x2ffc4ae84ee803f 0x255c372429d902a) (w 0x205440284ef0082 0x246200fc4e3003e 0x268c00f465781ce 0x3634665876a803f))))) (q (q (q (q (w 0x1f940bf84bd1022 0xfec64a880b02be 0x13bc1ed879282bf 0x170c2d1815f102a) (w 0x22ca00fc3fb003e 0x34ea0afc53502fe 0x155c14283e30672 0x6f410c82350aba)) (q (w 0x5dc0c28069142e 0x75426087750b06 0x1ffc3d9883119e2 0x14d425b85cf101a) (w 0x1cbc4dd8763116e 0x17242d188050ece 0x139c1fd85a7120a 0x1d94387815f0fca))) (q (q (w 0x20546c6876b0d22 0x7c30d88110c2e 0x72c326812482bf 0xb8c37682ac83ab) (w 0x10dc64d428580ee 0x33d408b43db864a 0x109c5ca8035095e 0x1e5c1ed8de31396)) (q (w 0xbec06e80d901c6 0x168430d8cbf17c6 0x4cc26c84950cf2 0xfec0af880b158a) (w 0x14a1f1c01f0c2e 0x12bc1b7852f039a 0x1444e58b9514ce 0x1306004849511a6)))) (q (q (q (w 0x125426084370509 0x1af467a890c850b 0x228c41284af0692 0x144142873b0146) (w 0x168430d88d301c6 0x4cc26c84950cf2 0xfec0af880b158a 0x7e1f1801f0c2e)) (q (w 0x184a051caf10ee9 0x1dac4e8889f07fe 0x1a4445b86270e5e 0x173c13c86890d1a) (w 0x14ec1d182950a12 0x57e11489870a72 0xeb4200833b1acd 0x22dc360849d13a2))) (q (q (w 0x123c13a86891156 0x5dc1d384cd049a 0xa6c299853902be 0x261c2e78509052a) (w 0x185c11488150746 0x19e433488110fca 0x11ac40687ff0f92 0x6c00f880907f6)) (q (w 0x4dc07b415f8b42 0x8b40df8775006e 0x12f201bc0670432 0xf8e40882858c36) (w 0x20d2200caa71659 0x169c4828401050a 0x57c405801f1012 0x29fc59642858b9e)))))))) (q (q (q (q (q (q (q (w 0xfec2e5861b1022 0xe4225ec01f1012 0x19c01b81bb0296 0x2bec0bb84bd0fca) (w 0x204441a850914fe 0xfec14285cb0c36 0x57c405801f1012 0x13bc2188c6a806f)) (q (w 0x185c2e1858f0b46 0xde1fd8037102a 0x268c402804f09dd 0x7c30b829d0506) (w 0x4d43c9415f902a 0x57c00f80370b7e 0xc404c4135881e 0x18c1cf803181ee))) (q (q (w 0x1f941138775026e 0xa1610c83fb16aa 0x1f943ba81371359 0xa144088229045a) (w 0x18c051428587f6 0x4d414283fb01ee 0x103c40485090186 0xf8c099801f02be)) (q (w 0xa44471855e8147 0x1dd408b822b071a 0x30c28480630052 0x1dc1d240298b9e) (w 0x24641488357022e 0x16fc11483a3091a 0x20241fd802901ee 0x28c0af8037003e)))) (q (q (q (w 0xa606181330a9a 0x1c0c24e85831471 0x15e203bc9d10eae 0x168c15388031202) (w 0x1bcc3bb82eb100a 0x7c404850914fe 0xdc270880b02be 0xc2051c0290fca)) (q (w 0xe3410c8775026e 0x111461f819506f2 0x19c40585cf0146 0xa43f2890509c2) (w 0x20241fd85a70a12 0x7e0af8037003e 0xf8a014c3990409 0xa6c720401f803e))) (q (q (w 0x261c1d18539052a 0x38fc3c940318452 0x16c51b401f803e 0x234c3e980a6806f) (w 0x1cac2be8bda8147 0x29e284855511ca 0x93468a83b10aa5 0x57e1fc8c94826b)) (q (w 0x1a440bf8b510801 0x24120cacb2d0e2a 0xa160cc822b8b4e 0x202c1d08a711021) (w 0x20541ec84ef0792 0x168426c8a86853b 0x1f940278d2d1016 0x20541ec84ef053a))))) (q (q (q (q (w 0x185421f8364853b 0x13bc02783a11022 0x3562153c81507b2 0x14cc30a88110452) (w 0xa9c4058c3902be 0x13bc22687e5009e 0xa74142881507b2 0x57c06e880482bf)) (q (w 0x15c17c415f8f26 0xa161c48a43163e 0xa76348870f1165 0x243c4558d2303b1) (w 0x57c00f8806854f 0x182420f85e682bf 0x1c0c18388ec8723 0x12443a8875712f6))) (q (q (w 0x12c41a488ba860f 0xa3a1d2c169095e 0x92c1d3428f8156 0x1dac14e876487c7) (w 0xb5c12b429d8c1a 0x88e111855e8803 0xf4420380a50b3d 0x12542d283b3013e)) (q (w 0x2962d287b8813f 0xf9a203c51f0e49 0x16941f3c3b307da 0x12f62848886883f) (w 0x14d44bd88db1491 0x13be462860c8983 0x2922a9c2cd14bd 0x17c03f40a589ae)))) (q (q (q (w 0x113c1bd847480bf 0x11d60658b1080ff 0x1caa2cfc0cb0ef1 0x1a94284852d8a5a) (w 0xf9621583e48c27 0x28f2334c1e30569 0x155a360c8ab116e 0xf6a296c5350a5a)) (q (w 0x2609980090186 0xf6e24a84db1c15 0x1bb601a834b05cd 0x243c16985091361) (w 0xa0c3fe47039156 0xebc1d882ec8e1f 0xc841b3853085db 0x12e11887b50096))) (q (q (w 0x846178844d0421 0xebe0348283125d 0x217a1d8c68d11a9 0x1c72298c84f008a) (w 0xee4500471d8292 0x5bc17184b28e77 0x1de611487908eeb 0x1e4e3f68a1110b5)) (q (w 0x1ece05e80cf0e39 0x1ed63f580410fd9 0x24e04283950125 0x21723dcc9c70959) (w 0x20923e9c84d0082 0x12544e387b91992 0xd2c61947b989b2 0x18dc504434b86a2)))))) (q (q (q (q (q (w 0xd841ff89b686a3 0x183c30682010aa2 0x236c3a586a30562 0xcfc2f08b5d0e7e) (w 0xa644cc85cf17f6 0x379a2a8c741116e 0x182a31bc423085e 0x12f4385853b1182)) (q (w 0x33840a244bd8b9e 0x31723f2c51d0e4a 0x67c5bc48038b02 0x51c021827904ea) (w 0x1acc3a586911736 0xcdc19d85ab0e92 0x13340c78a3e833f 0x59c01c87d11926))) (q (q (w 0xcde26f827d092a 0x17a4567833f1369 0x17ac1ff85cf0e86 0x22dc3a586a30b9e) (w 0x16ac39f88db0e82 0x202662a8ad306c2 0x9f444e80db1059 0x9ac12881489017)) (q (w 0x37420a4c27102de 0x67c2af48118b0e 0x182c304838313fe 0x14ec50b861f052a) (w 0x173c307836108a2 0xa6c4248a46833f 0x20340cf8809052a 0x1d2c34886a30ffe)))) (q (q (q (w 0x1d1c3978741116e 0x236c2e7860f06c2 0x205440285a90e7e 0x7942f4419f928a) (w 0x2cc23ffc29b0562 0x22dc0a389ff0672 0x16a43a486b30e82 0xce64908278828f)) (q (w 0x10a2406c4311275 0x168c48d44298862 0xd5e0988356905b 0xc9a252c6170949) (w 0xee411e432789ae 0xee630b86e4847b 0xaf21d7c4e9075d 0x13dc28d42bd8016))) (q (q (w 0x4e62c581388a37 0x291a32bc3f10cad 0x33407746e589f2 0x1c1e169870681df) (w 0x18ea0a8c0b102a1 0x6643f4463b8246 0xab40f981168fd3 0x7e415641f397e2)) (q (w 0x187424641f98d7a 0x20c628387248d7b 0x15d4266820700a5 0x15d61c98376840f) (w 0x363a41ac00d0e39 0x212624a8ced02ce 0x228e18f84510c1d 0x12bc0178563037d))))) (q (q (q (q (w 0x33b40b38849066e 0x228a19bc27d092a 0x173c1c845639b6e 0x210a1c8c66f0dbe) (w 0x274a337c8530082 0xaa408b43818702 0x37c39c46df8872 0xa1c13a48a381b2)) (q (w 0x109e2138c78850f 0x308c07b802d0031 0x311a459c13304e2 0xe4c30e48bb8c32) (w 0x339a460c919090a 0x2a410340bf817e 0x12542d2816f02ce 0x2a626b87250482))) (q (q (w 0x1e52103c4e31975 0xc45b7427f84fe 0x10401988448f2b 0x377422c87a0918b) (w 0xfd421c8919090e 0x211446288810c2e 0x1292465c8550082 0xe4c53a83b90212)) (q (w 0x232c23f82d51bba 0x22041fa86170d7e 0x21540208845118a 0x123409587a08213) (w 0xfd421c86170212 0x10442288c51102 0x3743d0410990aa 0x213a084c10905ab)))) (q (q (q (w 0xfc4298447f8666 0xa042e344a587ee 0x13ca35fc15f0a63 0x240c68944f388b2) (w 0x257423f48cb8752 0x11fe42f87fd111a 0x11fa471c1371bdd 0x76a23fc70f11c2)) (q (w 0x10bc14880c70fc2 0x224c11489168e1f 0x11fc27888830f92 0xb7c0ed47e1848a) (w 0x205438787e110f2 0x281c427895d0502 0x4bc22c845f1bb6 0xe9a16fc3fb0f56))) (q (q (w 0x69c3418b8f02aa 0x236c3998b370352 0x1acc28686910cda 0xc6455186b50d56) (w 0x2b1443c8b1918c6 0x22341c68af91106 0x69e113805b1076 0x121c441889710f1)) (q (w 0x224c1ee8a811226 0x11ac3d5812f034e 0x213c1fd82df08fe 0x307c6c941a792ba) (w 0xa040d3878b026e 0x13c444141a787f6 0xdac25784cb10f2 0x16fc6ed81f906ce))))))) (q (q (q (q (q (q (w 0x163c2cc83b50c36 0x7cc24284870682 0x31c21981db07a2 0x66414088150266) (w 0xb7e42782df08fe 0x13641b3c0db17c5 0x220c17585a1092a 0xea40cc89e507be)) (q (w 0x21e446a868f13e6 0x69c40a87ab08fe 0x102c5c5851886d7 0x1c1c31381571406) (w 0x1a344af88ab0ee2 0x91441d888d0d12 0x1f821eec2d302a6 0x1c6c1ee8dcf03c2))) (q (q (w 0x247c05780470c5e 0x5441b5815305a6 0x69c40a82451c2a 0x11fc41d888d0752) (w 0x213c16f895c82a3 0x238442f83fb02a2 0x65629a819482a3 0x33e20d3ce49123d)) (q (w 0x18fc2aa40fd81fa 0xdae3518b0a85bf 0xf762d589791615 0x102e06e8cb110bd) (w 0x11fe0a880451129 0x2f8a286c6c503c1 0x36ec493451994ce 0x11fc6ba46839446)))) (q (q (q (w 0xbde17b8a9288ff 0x220a387c227135d 0x58c15647338742 0x7e461984af0dda) (w 0x167455647e1892a 0x36437e483b88ea 0x1674612489781be 0x122a472cac501de)) (q (w 0x2eba476c45f0c3a 0x9f421987a503a6 0x4bc1408895094a 0x1a8c6a087fd044e) (w 0xa0444a85b10e96 0x161c6ef41d384fa 0x117c13a85330aea 0x10bc6ed8cd7010a))) (q (q (w 0x1e2c1cf837f0876 0x1a4445788db03a6 0x217c2d8874b0e7e 0x12940668d4101ba) (w 0x74e0978281112a 0x2b9c3f4849b10f1 0x157c33686b30352 0x16c4396874b0e92)) (q (w 0x225402d838d11e6 0x327c476443b9126 0xdfc21784231bb6 0x8a46a0843b0f16) (w 0x1ff409781d31126 0x225425280cd04fa 0x108c64441d38502 0x1f8c454437f876a))))) (q (q (q (q (w 0x1eaa211c3f7019a 0x74e436842303a6 0x33407b883b1b25 0x236c457840a8847) (w 0x22540e985af0e7e 0x2a243d584230502 0x11d40168d188817 0x26a40e94423819a)) (q (w 0x2bf420583ed10be 0x74e20583f9112a 0x74c427847f126d 0xeac1d682ba83a7) (w 0x341215dc3cb078e 0x18842f9440b829e 0x11d6095879a8877 0x10062c182cf0801))) (q (q (w 0x214c1c582d3006d 0x34fc2e940378246 0x107451c44a5852a 0x35dc0d245d38a26) (w 0x69616b8155091e 0x191a16bc2e107ad 0x4ac55f42398472 0x123e2e789ec85c3)) (q (w 0x110a1b5c36b0ed5 0x2322221c3210656 0x20140af8647889a 0x7e00f88071346) (w 0x16142c389091691 0x188464a415f8fb6 0xdae1b581d08e5b 0x1f6e2d08aaf1a69)))) (q (q (q (w 0xe02108c21103a1 0x32923f1c7cd0dd6 0x1c6e38d831f0a2e 0x2ef23efc01f0fbd) (w 0xbac0d2480780b2 0x300a0d2c80700b2 0x161c13b48078246 0x840138b3891db)) (q (w 0x9e28882228043 0x67a111c57f0aa5 0x1cfc46d860d047e 0x251440a85cf0fbe) (w 0x7c40989a3100a 0x1b940fe8052803f 0x14460bf8278833f 0x226a3ebc83b0fad))) (q (q (w 0xcec51747df82f2 0x5fc401829c8677 0xad4527877c9007 0x21f2402c1210262) (w 0x25fa409c3b10e5e 0x356c29c863f103a 0x1b1412289170526 0x206c1d8872f0452)) (q (w 0xb4c14243b19026 0x21741408727107e 0x2f7c355873f0b56 0x1a9c284885f10a2) (w 0x65440d88570ce2 0x21441d8801f0a16 0x214440e897f0bea 0xac43308352850b)))))) (q (q (q (q (q (w 0x1cfc35188ab11b6 0x21742d5874b0e82 0x16042c2824b023a 0x31415482850486) (w 0x142442f83b1003e 0xa16428822910ae 0x77e11e81df0025 0xd4e24a84d70a41)) (q (w 0x2d4a27fc3e909fd 0x11442145219022 0x48c15946718066 0xa046bd88768d4f) (w 0x7bc02782ad10f2 0x46c430808f046a 0x34408880fb1222 0x37413d885300da))) (q (q (w 0x31c3e580f701b6 0x35ec4304111824e 0xfdc43b867110f2 0x4441f6885307f2) (w 0xe543a680968223 0x1a1e2158686872b 0x1d364a5821f1749 0x157202fc12900bd)) (q (w 0xb5a3e5c30f1586 0x3ac211442f885e 0xf8e12683e29023 0x213a409c0d70e39) (w 0x3f240ac85f08fe 0x10442540fd88b2 0x8c05a481d8066 0x278a011c9d704be)))) (q (q (q (w 0x31bc36b40b58306 0x21f640e88929077 0x226e5d6804517ed 0x23ce42a80451089) (w 0x1e62480c50705d1 0x2152481c79b0082 0x235c4284909918a 0x19c6338885291af)) (q (w 0x234a486c6ed022d 0x1b6c1b342ff85fe 0x73464543678b42 0x1f9460949118a96) (w 0x322a09cc3db0272 0x14bc17384af02de 0x64c53383211396 0x14c26684cb039a))) (q (q (w 0x32e43f04053892a 0xb9c65383470dd6 0x136442484190596 0xf6e26c88488327) (w 0x30ea1a6c34d1865 0xfbc2e244cb8c42 0xb8c006452f8c2e 0x247e0a8886c9237)) (q (w 0x2832490c04110a1 0x1e5a497c4190752 0x1202499c0f70186 0xa6c1b14481819a) (w 0x4cc0628bd6926f 0x251606e87a69277 0x212a4a4c4330e9d 0x37b24a9c041009e))))) (q (q (q (q (w 0x49c3cd496980b6 0x91c149891692df 0x25e6400885e92eb 0x3ce0798583034d) (w 0x347a4c4c7071c9d 0x262e28488ab116e 0x1c8466f80470ac5 0x1dc42e986d50ec6)) (q (w 0x173c0a982d3034e 0x15c20041a78752 0xb4c35887050632 0xb4c0a980f28803) (w 0x1041a7847e81e7 0x386070810e869f 0x158e1568085189d 0xfe41408d1907a1))) (q (q (w 0xecc1f583ce8e0b 0x3447d82d6879f 0x12541d283da85af 0x275442543db89c2) (w 0x8b4471877a8e43 0x188420483a3015a 0x2b1442185e10e42 0x1684141829913aa)) (q (w 0x24a441f477189c2 0x23ee27085a113aa 0xebc35186a70ef5 0x34940e881770ed6) (w 0x1a9e14c861b1082 0x1a9c31083fb0ee1 0x16844ea85e111f6 0x5dc69246a789c2)))) (q (q (q (w 0xa0c3538e088ee3 0x131c23e89708d4f 0x11f627085a1003e 0x14040e685470095) (w 0xa0c23e872112ae 0x9fc6a383d90bc2 0x13842d086a7003e 0x12c19b83da8097)) (q (w 0x13842f0800b0506 0x16844ea86a7003e 0xaa4405404b89c2 0x9fc345801e84ff) (w 0x19e44208d470f32 0x12c1e4884f0d5e 0x384c025c2830b42 0xfec54080b684ff))) (q (q (w 0x96442840b78506 0x12a05bc04b016e 0x96642888650666 0x91402583a90299) (w 0x238c3be414d803e 0xe8c204822d015a 0x53414c828307f6 0x53600f80b704b2)) (q (w 0x2b144d68c2304f5 0xfec05682830266 0x53400f82990812 0x168426380b704b2) (w 0x19e205bc25909c2 0x247c020885107f6 0x237205bc04b016e 0x9fc05b414d8532))))))))) (q (q (q (q (q (q (q (q (w 0xa64091863484b3 0x214c24a83a484ff 0xcce2f0854d141a 0xd321d2c771075d) (w 0x125453687e10326 0x1384506833310a6 0x18b405685e1077e 0xe2420c801f0532)) (q (w 0x27e44eb419390b6 0x1d74344868504ee 0x15fc1e085eb194e 0x64c20c862d048a) (w 0x1df403483a50262 0x138400f829904fe 0x38da0c9c4190506 0x1bbc0a5877d054a))) (q (q (w 0xf6c429850917d6 0x178414183bf10b6 0x263a13bc4e10832 0x1a411d81bf02ca) (w 0x177a13fc28309c2 0xa54056844f0ebe 0x2cd44f682910536 0xe2c45c87e31246)) (q (w 0xb4c13f877d0246 0x9dc19b88530b9e 0x106412c88570326 0x12c1df84e10006) (w 0x64e14180b70016 0x96602086e30c0d 0x30140c7820d1179 0x83612c82a90986)))) (q (q (q (w 0x4c4087806d131d 0xaec01f872284b3 0x1fc12c80ad0186 0x3ec6c286d10dea) (w 0x215c0de82350546 0xfe020879b00d2 0x3ec08d8235011d 0x1c8c061806d04b2)) (q (w 0xfc0c7819113ce 0x1a4098879b01ae 0x7c42d838f0efa 0x209c270800b041a) (w 0x205405b80410506 0xfe02583bf0326 0x394032c065131d 0x2f846ff411b8f36))) (q (q (w 0x91442d811b0efa 0x138433c820d003e 0x20540208283104e 0xfc20783bf0326) (w 0x1d7201fc0b70096 0xa644cc804b9b0a 0xfe494803e816f 0x1c7208dc0dd0f39)) (q (w 0x2484420419181be 0x290461a85ec8327 0x7045d2420d916e 0x18342f48415136e) (w 0x22dc106888f19be 0x1a6434d88af11b6 0xea424b8003096e 0x2dec68e420d8b9e))))) (q (q (q (q (w 0x288c69e8dd10bca 0x243c45589bb166e 0x1dac3b187650d22 0x14ec3ca42358752) (w 0x9661148003130e 0xc13a83e304f1 0x14ec29c88e684ef 0x18445c7857d0baa)) (q (w 0x1a6446d80030c1e 0x1b8213fc69b1156 0x1e62152c3fb0686 0x2102199c041009e) (w 0x1b0219bc04f0082 0xc21a1c50905a6 0x52c31c82350cc2 0x9c45df88511082))) (q (q (w 0xa042f98a5b018a 0x12dc1488299003e 0xfc3f788650006 0x17842a686210b9e) (w 0x183429980528063 0x325446d830107e6 0x22c4430869909b2 0x8a431080310746)) (q (w 0xfc3f785a10a9a 0x35b2018c5cf0bc2 0x1b0c28c8ac906aa 0x192c06d82c10396) (w 0x219425b81250c9a 0x86c43084950f3a 0xac415982270442 0x21942d08861041a)))) (q (q (q (w 0x21a426e803f0fde 0xfcc42883a90062 0x3472029c3f91082 0x2cdc0ec8dd1034a) (w 0x243c45589bb1386 0x1d8c3b286910cda 0xa344db860d0ed6 0x2c7451f81fd0a8e)) (q (w 0x7c4b98281018a 0x69c2e9840f082a 0xea40298497119a 0xfcc1fc88511082) (w 0x2c00185a1096e 0x173c01f87ef10ca 0x66a029c03110d2 0x245c28b419b848a))) (q (q (w 0x26dc38c81c10436 0xffc19f83610d6e 0x6962f4889f0c1a 0x66c3ae876b1332) (w 0x14c4ce801f048a 0x219400185a1096e 0x13742e7803f0fde 0x67a029c03110d2)) (q (w 0xd8a0cfc4b70a66 0x223c38d827302f2 0x1d8c11a8691116e 0x166c0cf860d0ed6) (w 0x474420828d0486 0x20b406287db10a2 0xa6c14a801f0502 0x137402982910532)))))) (q (q (q (q (q (w 0x17842e7803110d2 0x1fbc43280030b42 0x28644284031807e 0xc6c50283f30502) (w 0x7a029c5a109ba 0xfe44ce819f91aa 0x69e2d080411082 0x13a0cfc82d033d)) (q (w 0x14446941d989b2 0x48408b8035058e 0x69c45a8699056a 0x2fc66c83d70b32) (w 0xfe40ec80c7087e 0xa442d080411082 0x69e17c8312817f 0x8a405f811b10a1))) (q (q (w 0x2fe3f7805310d2 0x1b14130817d1a9d 0x914149829713ee 0x67a0ecc2290006) (w 0x267450c419f89b2 0x1684020884107f2 0x67c428420d89b2 0xac434c88b5041a)) (q (w 0x2fc02988690452 0x2a1c0c9419f8fde 0x1b72106c281105a 0x16e41d980cd0bfa) (w 0x8d62f983f30502 0x6c2c2840b07c5 0xc451827904ea 0x214411a884110ca)))) (q (q (q (w 0x296400f820d066e 0x257c455819f10c2 0xac434c869b116a 0x21a411485a1017e) (w 0xc448f87ef00a6 0x121a018c00b007e 0x70a029c0e70872 0x2c0205fc2910266)) (q (w 0x2fc24689170736 0x246441040bf886a 0x216c22d8052833f 0x10c45ee884b0082) (w 0x91405f819f084a 0x14e3fc813310ea 0x2fe2188a750919 0x9fc14889c90561))) (q (q (w 0x379c22281c30736 0x10e41028919090e 0x1fac3da82d30a5e 0x67e30b83fb0fe2) (w 0x66c14881d90ea9 0x183c3b5866d0d0a 0x26142e685d909f2 0x12342228379011a)) (q (w 0x10e41148919090e 0x70c21c87b0811b 0x210c48b829114aa 0x2fc0cf8229011a) (w 0xc6c35780530266 0x185c35f8245192a 0x14e1fd85e10b42 0x1dac4cc8b5d0349))))) (q (q (q (q (w 0xc2e7819b0eba 0x12dc046c299048a 0xc4029891f017f 0x11643c8419f807e) (w 0x67c3e487f8834b 0x67e01f803107f6 0x2b5413a829119f5 0x307c07b82431602)) (q (w 0x36c38e80c9155a 0x4cc3d380c981ae 0x7c14087c90ff2 0xfc01883fb033e) (w 0xe3409282b4833f 0x19343ae8ae30d46 0x14e40e582591c82 0x129414d84f90a76))) (q (q (w 0xc28483a3130e 0x1e7a0e5c2290b9e 0xfec0e581330192 0x255c45941cb8a9a) (w 0x210c1d18291129e 0x9541fd82290396 0x272414883a28397 0x94400c806315aa)) (q (w 0x31449d8c2301ee 0x72c3f883fb0266 0x168426385310902 0x2c029891f033e) (w 0xc41fd8ac5007e 0x173c025870a8033 0x8a469941cb8532 0xa640e587f1041b)))) (q (q (q (w 0xfec5628019003e 0xc4029891f033e 0xa641064019807e 0x12bc09981f28397) (w 0x103c3f8849509b2 0x2fec2f58b5f0a0e 0xa0400f82990b9e 0x2b40e5804b123e)) (q (w 0xa0400f82990812 0x14c48f819f0032 0x1da00cc03f0062 0xc62e782d30a12) (w 0x31ac05d80df0585 0x12e1d98bcf079e 0x642029c83b003d 0x14ac0f6407781b2))) (q (q (w 0x1d6205dc20b0132 0x29c23483610802 0x142416980910932 0x214c048c3890832) (w 0x29e3f6885710b6 0x25420c8c00d1381 0x544c5419f876a 0x5645b85090d82)) (q (w 0x18820f6ce131085 0x12bc17383010ac2 0x125423585a1104a 0x7ce00c8c3909b2) (w 0xa6412e8d790cf5 0x640b6801f048a 0x1d84536416d8296 0xa0461d8a8705ce))))))) (q (q (q (q (q (q (w 0x16840f9816d02e2 0x136424a85e1007e 0xd9a0b6c0191872 0x30e426c8495007e) (w 0x47400f420b8032 0xfc1b587f0841b 0x18c71942358032 0x307c47241118222)) (q (w 0x6212cc3f90502 0x66c37a425d93de 0xa6401f87f104ba 0x4442078259003e) (w 0x8d43c0812d007e 0x7a088c01903da 0x384c046884304b2 0x8d43c0812d0222))) (q (q (w 0x6401f84b70fe2 0x25da088c20b0bc2 0x52c4eb41ed8d46 0x141c34d84af12be) (w 0x27241c4855b056e 0x32740f687350f4e 0x7b409880ba83db 0x14cc01f801f0532)) (q (w 0xc841a2834b1872 0x125426c801908d6 0x2ec14084ca8177 0x391c003875302da) (w 0x1784235803f0b42 0x6461c84d9092a 0x2b41a789568177 0xef43d6828b023a)))) (q (q (q (w 0x3c003816d064a 0x2a1c0ee8e47049e 0x168412a828106a6 0x151c26c800b007e) (w 0x7443b1890f1872 0x1e420b6c019092a 0x15340b6801f011a 0x178401f84b70176)) (q (w 0x263a05dc1110f3e 0x16847238111800e 0x30e426c8495007e 0x2ee00c80bb10a6) (w 0xfc3f685e1017d 0x168405140bf8a9a 0x85a051c019007e 0x151c11980830412))) (q (q (w 0x47458d8c37147e 0x28c2cd8ae90f6e 0x1df409680c501b6 0x26746a38419006e) (w 0x137405f801f0502 0x125c00c800b0b42 0x1e6c01f87ed0176 0x334211892c806f)) (q (w 0x24441f8d4711ca 0x216c400801f0502 0x1fb442b879b006e 0xde05d8019007e) (w 0x4b406d8c1f1025 0x24606387ea8107 0x62051c0c5003d 0x1e5a01bc0370c8e))))) (q (q (q (q (w 0x2ee1f98281183e 0x7c400872d0f3d 0x1e4464e83f30176 0x1784235803f0f4e) (w 0x2fe00c8121006e 0xda066c5090fe1 0x23205fc0bf01ba 0x12dc00f811d8bc2)) (q (w 0x10ea0b6c03f0ff2 0xdc2f0801908d6 0x72c06688f883db 0xa6431085cf192a) (w 0x11ac0f6801f02da 0xfcc00c85e1007e 0x10ec00f40cd806e 0x2fe05f80cc82db))) (q (q (w 0x10645918291194d 0x13744168036819b 0x3743c841ed817e 0x178425b808d0413) (w 0x7b400f854d006e 0x210a01bc03f017e 0x236c277408d809e 0x1cd439480bf8d22)) (q (w 0x14cc00c82291ab6 0x168424a88d283db 0xfc3f884d906de 0x136446941ed83da) (w 0xdbc0f68875092a 0x7b601f85a10a8a 0x1e7a046c0410119 0x234429820b81ba)))) (q (q (q (w 0x7b461c8879042f 0x7b600c8037007e 0xdc43c803f042d 0x271c1d9817a842f) (w 0x8d618d89108467 0x8cc5fb884f0a4e 0xdc01f83f3105a 0x30e426c849503da)) (q (w 0x1dea119c019042e 0x1e64351805f1616 0x3574619876b0682 0x205441f87b50a4e) (w 0x6461c8533006e 0xfc24a84d90a32 0x9661a585a103da 0x9641fc899d0f71))) (q (q (w 0x8cc28c80070026 0x12540f6803f0b42 0x8d2119c21709b2 0x136424a85a1133a) (w 0x322c3e08828846b 0x209c028821284b3 0x30cc1a382590502 0x146440a85c10a4e)) (q (w 0x7b401b803f0b42 0x85c61c84d9092a 0x14611983bf0032 0x225a12cc5270469) (w 0x964310840705c6 0x30e401b846b007e 0x9661f98c950032 0x20b412c81911bb5)))))) (q (q (q (q (q (w 0x136411983bf00a2 0xfc0f68217092a 0x94c3d64051806e 0x27042a583b503ae) (w 0xc94195831b0bb2 0x1e2a0c8c4d9092a 0x1a8c3d58b0b00be 0x35742b28bf10ed6)) (q (w 0x217c3fe862103e6 0x11ac64a899d0322 0x30e42998325006e 0x1464003800f0032) (w 0xcac10b849509b2 0x3e2d0803f00a2 0x30cc28e86db0425 0x3c1fc881505ce))) (q (q (w 0xfc2d08519000e 0x144192832b006e 0x85c61c84d9092a 0x287c129400f8032) (w 0x152c2fc81d70096 0x168418d82350e76 0x144192832b0016 0xfc00c8c39092a)) (q (w 0xfcc64a84d9105a 0xb9a025c217001e 0x30cc01d8b95013e 0x12c3108561095e) (w 0x3c1f98c9505fe 0x85c24a84d91872 0xfc2d08051064a 0x2382007c01908d6)))) (q (q (q (w 0x3614384404b806e 0x12c345885e80a3 0xdc0e9801f0032 0x2c451a850c8097) (w 0x3cc48b81a1015e 0x17e001824502a6 0xb40d0896901ed 0xa0432e87970296)) (q (w 0x7a04fc04b0032 0x1e8c3cc809f00be 0x3c01f80190f22 0x7a04fc03f0ef2) (w 0x1e6205dc1310176 0x27e007809f05a6 0x64614082a91639 0x12c18d809f0f4d))) (q (q (w 0xb4c02f409f81ba 0x12c09d809e80bf 0x127c1c28c86813f 0x2e3c31f857d0abe) (w 0x22ac397897f0c1e 0x13e429d853911b6 0x25b434c869b0d3e 0x4ee1148003056a)) (q (w 0xc6c04f80c300ed 0x3cc41f409f8096 0x3cc02088de81e7 0x2b406280c3003e) (w 0xfc04f80c70f6a 0x620ebc04b001e 0xb446f41ed8d16 0x7c4d2865d01ee))))) (q (q (q (q (w 0x104199812703da 0x12c0eb800f092e 0x20144cd41f3807e 0x19740a582850342) (w 0x3c235801f0502 0xc6c42d82290032 0x20fc11482d300be 0x1ed40f9885710b6)) (q (w 0xc6c007803f0032 0x17e0eb809f0096 0xa0436e859d09f9 0x18f400f8291133a) (w 0xe2411483b1050a 0x17c02787ed10b6 0x12c18d809f03ae 0xfc00c846b0b42))) (q (q (w 0x29da025c00f092e 0x37b40628b1d081e 0x2a8c14082a90e56 0xa141c4801f110e) (w 0x1ed424b846b0762 0x2e7c341405f85a6 0x341402b857d0b06 0x1b44384876b0632)) (q (w 0xb4c0018d850d6a 0x1c24501409f82a6 0x8642bd8d850a0e 0xe9c49e89f682a7) (w 0x54c4ba8917052e 0x2bc058809f06f2 0xa0400f824501e6 0x216c26e88270c2a)))) (q (q (q (w 0x351c42b82d300be 0x20543da800f0006 0xdc02583f307f2 0x27ba02fc019007e) (w 0x255c0c8840f16b2 0x209c4a9813b0242 0x11340f6801f134a 0x125c00c805f0082)) (q (w 0xfe440a87b5001e 0xfc01b804b07e6 0x660068330801f 0xde2ce83cd0955) (w 0x2d3406a87c71a31 0x5c0098834807f 0x17e29c81028097 0x2742008c3610021))) (q (q (w 0x27e20e82d90992 0x1c0c6f982911531 0x3ce16988ab0686 0x15142a3880d09f5) (w 0x54e0bc86e48277 0x620c8ca3f003d 0x14e430440198026 0x75e1ad82728343)) (q (w 0x12e21684410095 0x36820f6c2931325 0xa6447c867d0a0e 0x84e30b85c283e7) (w 0x85e45b8e4116dd 0x2a3a119c17f0f9d 0x69421342358b46 0x1b841c98de6834b)))))))) (q (q (q (q (q (q (w 0xd443fc8445054a 0xfec0d285cf1b22 0xbc42358041123e 0x696099800f0fe6) (w 0x69430d8d910ff1 0x10448f800f0fe6 0x22fc3fc41a588d6 0x173c00787f30c36)) (q (w 0x94e2358041123e 0x17a43fc854f0c19 0x24ec14883171226 0x94c29885911272) (w 0x27cc45b86b10ed2 0x173c1ef86d50db2 0x241406280f700aa 0x169c09981a5003e))) (q (q (w 0x10448f83a907f6 0x3c3f982f108d6 0x94e1438692834b 0x9663b587151569) (w 0x7a12ec4331231 0x35f400f426194b6 0xb740ac810084ff 0x3c1d087f28203)) (q (w 0x1143f641598ff2 0x34440b86f6850b 0x2b4c19f86d281a3 0x22dc14c8bfb1332) (w 0xdfc3a085cf003e 0xe646f385ab07fa 0x23f43fa87e7090a 0x13543fe8637077e)))) (q (q (q (w 0x2b4a145c7ef025e 0x13543fe828b088a 0x1cfa145c7ef025e 0x7a05fc74b017e) (w 0x15bc00f40d381a6 0xade22d8482854b 0x1e4406382d7181d 0xb06192832107f2)) (q (w 0x8243f6800f185d 0xb063fe82c10fd6 0x7a01ec16f0079 0x1ff420c80c50cfe) (w 0x7a048c091015a 0x1f5c07b40c584a2 0x48448283f91846 0x94600f85a70f5e))) (q (q (w 0x16742e484a9184d 0xfc47883d70b1e 0x24141fc803f8e0a 0x26aa16bc01f0b4e) (w 0xfe40cf42d99032 0x1fcc53c82d885c7 0xb6610487ed001e 0x24416c829905ad)) (q (w 0x1ff420c87eb081e 0x167c01a856285b3 0x67c37b80d11bce 0xfe406b80db07ae) (w 0x48c128877304aa 0x10643f582d90242 0x2443c882c1081e 0x1fb40a680d18ffa))))) (q (q (q (q (w 0x303a0a6c7fd0412 0x53400f8905183e 0x4843c885a707f2 0x1e420a6c1230ee6) (w 0xf43f84251981a 0xab4162892f0596 0xde41cb81ef0ff2 0x1b41ab88cf011e)) (q (w 0x110c06b825100c6 0x1fcc042814d0fd6 0x1fb43c8846b001e 0x3443fe80910412) (w 0xf609187730242 0xb8c3f58e130fd9 0xb043fe803d1bce 0x123a01ec2090122))) (q (q (w 0x824068803d14f2 0x32c217403d8ffa 0x2dc42ae406387ee 0xcc423406d8a76) (w 0x12e44d9408f911a 0x2532048cd5d114e 0xe2401340d18736 0xc620a6c94b0722)) (q (w 0xf7a0f7c33b0706 0x1b4185830d05da 0x236c45785cf038e 0x1d24359873f06be) (w 0x15c2d487470e5e 0x1cbc6d541c78006 0xe0c44342518e8e 0x71c3048251029a)))) (q (q (q (w 0x1cfc1af8741116e 0xc2d487470e5e 0x16a439f88af142a 0x71e21988c0829b) (w 0x7a0b0c161003d 0x9a400f42518502 0x9b6136801e84d3 0x7a135c26b003d)) (q (w 0x9c400f426f84de 0xa0644e801e84e3 0x7a067c0cf003d 0x35400f40bd817a) (w 0x9f613e801e81ab 0x7a0b2c165003d 0xa7c00f424f849e 0xa86150801e853f))) (q (q (w 0x7a0b3c167003d 0x9540b8416f82de 0x99e133801e82e3 0x7a154c2a9003d) (w 0x131c00f42ad8ad6 0xb16575801e8583 0x7a0f8c1f1003d 0x2b9400f42d995ee)) (q (w 0xbb65a5801e85c7 0x7a17ccb27003d 0x2d9400f42ff9646 0x306060801e8617) (w 0x7a189cbc7003d 0x322400f4317963a 0xc86626801e8637 0x7a192c5f3003d)))))) (q (q (q (q (q (w 0x20f400f43319a2e 0xcde2dc801e8667 0x7a1a1c4cf003d 0x307c00f41198232) (w 0xd2e3c6801e868b 0x7a144c289003d 0x253c00f434d99da 0xafe15f801e869f)) (q (w 0x7a1a8c653003d 0x38dc00f435b9272 0xdae3e8801e86cf 0x7a1b7c65d003d) (w 0x1c9c00f4385998e 0x45608a801e871b 0x7a1c7ce3b003d 0x954647439b8dc6))) (q (q (w 0xec612a8a18874b 0x7a0bac25502e9 0x112c00f4187830e 0xf06416801e877b) (w 0x7a077c0ef003d 0x33fc00f43c98dba 0xf3e3ba801e879b 0x7a1edc849003d)) (q (w 0x52400f43df8f66 0x7e612a81f88293 0x7a12ac37f003d 0x1b7c00f40a98152) (w 0x74e0e9801e86ff 0x7a1f1c423003d 0x130c00f40b98172 0x1006408801e87fb)))) (q (q (q (w 0x7a1a9c353003d 0x14c400f44079276 0x326064801e8813 0x7a041c083003d) (w 0xdc00f40cd819a 0x3ce079801e806f 0x7a09dc13b003d 0x260c62d401f807e)) (q (w 0xe7404c403f85ba 0x213400788448133 0x1834008889e85bb 0x236c22a40118b9e) (w 0xe763a3872f0e7e 0x19b42a685a70fd1 0x1cbc3a486b30e96 0x23aa205c5a90e8e))) (q (q (w 0x1ef20bac5bb02ea 0x40c159847b15be 0x263c0428996882b 0x1e6c66a80650096) (w 0x1a410c8121055e 0x40c22784148097 0x1df410f87ed0096 0x37fc6ad83bb0aaa)) (q (w 0x1a6433d86e90e52 0xe242a6881b10ae 0x5fc5e58b2c8097 0xb74020885480cb) (w 0x93c14f826e8207 0x108e1fb88a8882b 0x18ba212c295126d 0x34aa1d3c3a7088e))))) (q (q (q (q (w 0x1ffc69d44278256 0x1faa217c5cf113e 0x10d64268b5509e2 0x84e1d284e30425) (w 0x20fc2e28a571215 0x18641098843086a 0x21345aa87eb07f6 0x1024128838e886b)) (q (w 0x186442683fb086a 0x9cc2c28b48886b 0x1d2c39f869112f6 0x10ee0bf82f10b62) (w 0x110e067827d04e1 0x22ec0d685230355 0x6b6020847e8357 0xd12223c61b0649))) (q (q (w 0x16441364137826e 0x169c3f4885a8897 0x1d24359874b0cda 0x216a22ac7470e5e) (w 0x11a630b861b12f2 0x362a23ecc2d0fd9 0x15442d7447f8452 0x11f442a800f10ba)) (q (w 0x112c204447d9036 0x5441f448184a2 0x1a94309872b05a6 0x217a00ac8e30efa) (w 0x296414882991ae6 0x11a438f81810a0e 0x214c00788550fda 0x2d546c8885a8303)))) (q (w 0x2a92234c00f10aa 0x1442bc44838a0e 0x302c41f858b0906 0x11a442f895d0c2e) (w 0x214c1fd81810506 0x14642e800f10aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,1769950938648330244),(4,123708816736389),(5,163),(6,119860593524869),(7,2040039),(8,945823972857035625859088220226),(9,119860593524871),(10,2509127874360296063337240314847862886169755708),(11,119860593524883),(12,981900731069595794),(15,616560638454150989233874174004),(16,544973491284549637),(17,6937346683926037951987266473050118),(18,4169401036213244305413),(19,13577366650331427348521),(20,9445854494552758124749),(24,563012082607030357),(25,139102516093015),(27,71637304380335269904613428),(28,8560320698774942154901),(30,1135044006570106920),(31,102770058316503180099354629),(32,16979255381),(34,8120885333),(35,15089819494550180372486),(37,8356979219046067426077976788639794),(39,1139536064345866327),(40,8412728725183511838773),(41,534855084593248318369779728436),(47,4169401061504629465120),(49,123709353992325),(50,495452590637989929),(54,14094969864054763028527),(57,188037292941399),(59,16107888772),(60,5030582337589516297595698359206008),(61,1697984618370441303),(62,14094924823110485860390),(63,193520556802127),(64,77380587521267887567216724),(65,8855410034065838055476),(70,1139536061325410391),(71,558512881428783188),(72,115465033810067597759799335),(73,68009715098090362155139208),(74,72845418376549429549342860),(76,72845344589573133771571336),(79,37783433377473435775156301),(80,8892253978219376681096),(81,1220660),(82,1085494519158989007),(83,594280135524663702825611214933),(84,596759038729724023150615363636),(85,117661972979867),(90,170427859460103),(91,8389361717),(92,963852242866847796),(93,136903627251764),(94,10000425012),(95,3088494),(96,1026939476591665204),(98,12013690932),(100,72543518999067896045797417),(102,1032497607963850357529677168692),(103,10000310324),(104,8302016734450324480084),(105,14295408692),(106,117107988668468),(112,5111721884058794669231065699352716),(116,1842034377115516977),(119,9187505486534479478836),(120,202326246514785),(121,126037305659656299185086516),(126,1126023616599310495),(128,30528992889942942473682949),(129,9335088446873300566118),(130,74357719601440902302318798),(132,139103657795686),(136,1106006),(138,76472970819325192729428020),(140,1139543212245655604),(141,15034146912),(142,563011532918005801),(154,549493036447744019),(155,8302007711853611884596),(156,633901773564576426993888075938),(157,5192923329041305246853456080830516),(158,1612356293946564646),(159,139104932782293),(160,9335174030110769184956),(161,68727597793340),(162,1139543212379906212),(163,68727597539398),(164,69217939977452939333476404),(166,309521583996744431266636832777),(168,138555177050236),(169,277332120254906591233475682343),(171,1387164214124494893),(172,9187559504983412629544),(173,10773132750418941878276),(174,14647097636781151133702),(175,56630687875113),(176,95119098552372),(178,92919806599220),(179,125905424130100),(181,1139529467276443844),(182,9298280541413258747956),(183,125905155432500),(184,774711505958502453),(185,1026915284316102788),(186,2854839792544475450292300498406672680348860469),(189,136903493566660),(195,8707894651364685422644),(197,77380587521267891392741535),(200,103915527094324),(201,1139533865390080096),(202,62129320009769),(203,126455716831366),(205,238048294379561),(206,304565289076457720656460890156),(207,120411020501140),(208,309519166071417308204323258414),(210,9187491950988330967080),(211,6653437517734143567478510355283974),(213,9335137992516717682876),(214,8322211925),(215,463926290513526825),(216,227056735281239),(218,756671264361996328),(225,77380587521266241387331744),(227,623996741502682516606116552864),(228,9445818456959444779153),(229,68727060471849),(231,508967237542346784),(232,210015110307927),(233,16912449588),(234,32040076255883895471611920),(235,6287809451250094779732793865076742),(236,6247715052584037004465689990701097),(237,15101239492),(238,102266259734690),(239,74357239914028594649202823),(240,1819512527668027438),(244,9445872508950931685538),(246,265741518428700692),(247,114860054490519156277485576),(248,9445872477611964604468),(249,574473397570080723417350684704),(252,76171182140351087295758389),(253,14021056788619625930829),(258,1153058408905801936),(259,1121528813736173783),(260,14429782056),(261,15302582372),(262,1121499673254854708),(264,68726389743703),(265,626472924403035521317309055029),(266,1616859344019447902),(267,567611759503734255396903468784800263159852),(273,1531291499781333069),(277,136901613223976),(281,1333127619021185060),(282,9187491979034535583942),(284,1085469776657268881),(286,9076811514592278274183),(287,8121016407),(288,1085497268072390820),(292,626470203840253977192719188116),(295,12550823988),(296,16711622708),(297,93696326290079140104486956),(298,123709756710964),(299,32039670540121858879045636),(300,237502095745094),(301,37480832969660160073408558),(302,9445746394417000472736),(304,1153058408100069428),(305,37782326446705681499455508),(307,103916265316404),(308,846777896962129972),(309,846777896961998900),(310,828760198978109492),(311,846774597487591476),(312,846777896022474804),(315,1396174161554251780),(317,125353319235684),(318,12416524340),(319,7969952809929598566452),(320,846777896357896244),(322,963862687354888232),(323,20804247611),(324,55615199933282456183676980),(325,4888588139202666676469431142113320),(326,68725315903567),(327,9076816015442857910427),(334,67077592113190),(335,12685107252),(336,139100906020916),(338,123709488275508),(339,8458666062552179257262442413588500),(340,16980090932),(342,636377351706831180214337339444),(347,75264524615085071064031439),(348,80273342496835),(349,102762605791365006471888902),(350,77380587638373577205080233),(351,139103321792564),(352,1121531562716569652),(353,887298196832829572),(354,118211795779636),(355,950348591616016516),(356,124804368744580),(359,1603350193599430733),(362,15436800102),(363,75263749797762187867357224),(364,8449437545956878884916),(365,14906410425567597207584),(366,116556286443604),(367,61146779990768680132836224800051904558),(368,9445746394416664912031),(369,1022420481855488052),(371,116561924366468),(372,68727597793372),(374,1139529467276443700),(377,8412724160559378243625),(379,3800470679781908987911),(380,633901773785977887723682725940),(383,1032498819066385770107799896116),(384,1153058410315186389),(385,126457663250566),(386,126458200121478),(387,14056914439506230026321),(388,13209201878897367883817),(389,68916889244808477129572404),(392,237502900961340),(393,7859141735599918301236),(395,564567155771016736374552428596),(397,1013430876733325364),(398,123709890478204),(399,15053020595190753755202),(400,1031425481684066356),(401,923326993851793540),(402,140754200223796),(403,9076883578784258318534),(404,932334193106534532),(406,1720442134777831503),(407,986377388634980484),(408,1139534415213010996),(409,7859141735599582519348),(410,14021056788617746849869),(411,120960709206068),(412,47834259308582),(413,1711436586065436741),(414,13429734148748914237484),(417,125905423982644),(418,7969822190144624566324),(421,140754468642868),(422,1040457421158686772),(423,103366442246196),(424,626470203544975444532549287988),(425,1085494519158644788),(427,120958896709765),(428,180326282944580),(429,1112492474402766900),(430,62129319952471),(431,227056735150159),(433,1842030525603495980),(434,77380587629366377950445736),(435,828757999954968628),(437,74659729681894428019818548),(438,7637744768020833730696),(439,139100570288180),(447,9335065899184054960180),(448,1585320400853245984),(450,9445854487954815524916),(451,12987070831176427241489),(454,139102516609076),(455,139104798310452),(456,4237311747681774479715133414076786582412017710),(458,4564054720894298257203219592708231),(461,139100570148916),(462,1697925786579361840),(464,62129319977047),(465,563012082606768176),(466,76473745681695617137836085),(467,67298171142317284704763489997499285508),(471,1121528809709158545),(472,1139537705760907317),(476,9335174029560744943764),(477,1657386792661942313),(478,77682819084269485421142068),(480,136904768675892),(484,576945348160505232766885068852),(486,1121513419298078772),(487,8707894651364148551732),(493,70126220964851420188672052),(494,66526963376145),(495,131951395651636),(496,188023401332823),(497,7969952807727420973108),(498,8080633258977015267468),(499,1108007568553976006),(510,101166748082228),(512,959367884894674996),(515,68917073725745718785015860),(516,1153058410315055156),(517,1031390842704961553),(518,2695489),(522,102815344263220),(527,1040453574143418566),(528,423371353878822932),(529,1013427026496077972),(530,1842040974185308206),(531,9445818456959444689055),(532,1139532216055480416),(535,63478344906698528551525818760901902382),(538,76473450434695295748857940),(541,66527366406185),(545,846769649685143604),(547,1121528813467656244),(549,1112490274037334068),(554,933479333619926227629879140369),(560,139102919516319),(561,589327166441882756168690155662),(562,1008928926708981966),(563,1071984270166769830),(570,123709420740694),(574,7895963137011073335349),(575,1657386792192319529),(576,9445854480804768546868),(585,4612163447822349778997),(594,68726724976688),(595,279802257308662908634049880069),(602,12684894329),(606,4237642542518107411747217843402643346060492841),(607,549499634591768623),(608,227056735281222),(610,3221536800),(616,12987070831177568526416),(617,69292662173113159517990847188020822020),(618,1139543211977121952),(629,8855193816749140795432),(632,463926292795269161),(633,77379554476576516424859807),(634,940937193163787259717503000608),(639,9445746396066402181280),(641,563012082740985904),(642,563016481458987089),(648,20804591657),(650,1711436586065633325),(653,37480722248663321169739820),(656,1540401502701821959),(662,4169450606049742061616),(663,1139547610023682263),(673,8486258940772507901992),(680,1697925785841057845),(681,1531277205324841037),(684,1531292599561445461),(691,77380144799410672119701663),(698,72846562295392469364818062),(700,1603340847884836949),(708,136903963369685),(729,544961945942671368),(730,277331515939669825596911108140),(734,62129319952425),(736,9335034403677772824780),(738,9445872500154771898583),(745,4612235513112969232461),(747,307042983687456032970898808878),(749,202326246514729),(750,9076816018191838306482),(758,1711436585126035516),(759,963850594338021462),(760,9445872500154570563743),(762,210014305001551),(771,963863238788849750),(772,309519165997544756919495245870),(773,309517049860838085356178350126),(783,14095024016102748201020),(786,175925014896672),(787,3481897),(788,1751958533056086060),(789,1787965337157812228),(791,1823994134176776196),(792,1842008532686258180),(793,29319845709414273399291921),(794,68725651243040),(795,8302030245798761267240),(797,436899745416683537),(800,307043285808320561773151920194),(802,9335174030110769184952),(803,8389402711),(804,83722024154955344087973954),(808,262472305868936625203332784144),(811,9445746396616157946041),(812,9150598493085333971064),(813,761166616981053492),(815,1032519373351505834276999733268),(816,210014909112367),(819,118207298977924),(820,175925954453536),(822,3547433),(823,1139536064413335652),(824,1139536064412590180),(825,999917878962077875),(826,1819512527466643500),(827,8597155632980245651604),(832,14020088513048997437500),(834,3547445),(835,8080633274370245255316),(837,6510272565),(840,3547447),(841,37480611392548597437677612),(842,193520556802065),(843,609133602681357510002217107588),(849,3547457),(850,1657393389933207569),(856,3481929),(857,3514697),(859,14942340130748496445506),(860,224307217989731),(861,14610298737421724516418),(862,623996742056098351815509803168),(868,59152937974807478921969944492704645156),(869,3407925),(870,990887036851585172),(871,1711436586065559605),(875,972895731307806868),(880,9445854485756463677600),(882,33854018585804027250196524),(883,80273342496875),(886,14228693133),(888,3514721),(889,1612350795918647366),(892,1026900988382969956),(893,954843394345042004),(894,1134987379439861884),(896,15385071001765033975876),(899,1878056576125411364),(903,184668477590741000),(904,3481959),(905,1035890043883544624),(909,555403963680349886941672969790262272868396),(910,131951194325124),(911,486445391383273513),(913,963850593599782998),(914,1085497268072390852),(919,3481969),(920,1035908187637710950),(921,9298194909241214246999),(923,1860053722890649650),(924,1008886589873487968),(926,9445872508950864920789),(929,68727597662268),(930,9335065929974743187604),(934,18112881625602677411431079099358388268),(935,120960776315090),(951,67077121941551),(955,1612350795918647383),(962,1139547610023633080),(967,86871217586308),(969,89469366052500624518725640),(971,1761412),(978,1031445275444158597),(986,1139528367697362984),(989,1117012568181407864),(994,136903627808861),(995,990910679572848773),(997,61151141045592451034640000539163131952),(998,1878069770868924493),(1001,1139547059529613432),(1002,508967237542289440),(1004,307042076661112988414421516332),(1006,563010433473847383),(1007,238047623241769),(1010,9335137995816192155860),(1012,7464738912279247243005853398540305),(1019,9335047913926496157736),(1023,1711543788650840109),(1024,563012082606710825),(1025,66527836299305),(1027,193520556818449),(1028,37783396479484438648471612),(1030,1139534415615606868),(1031,7711153400711058325512),(1034,138552828133500),(1038,1139542655241158743),(1045,9335137994716412084412),(1047,8120664096),(1048,1085494519158833261),(1052,1116972980930379896),(1068,1657386791655301168),(1075,1531274456545263621),(1081,1585329197751713884),(1086,1080932088410931287),(1091,1657386792527724585),(1093,13577312588992682000429),(1100,1139548160517644476),(1101,8043744303019680432249),(1103,25636610142),(1104,9445746396616224137249),(1106,114860497212369227316109380),(1107,25636356179),(1108,8302007727799147970708),(1109,3416421),(1110,34156213174253781957345348),(1111,3383639),(1112,175929444237353),(1114,3383607),(1115,3416445),(1119,210014909112423),(1120,623996741502682518805341135008),(1121,1153060609606852813),(1122,1139537157682937943),(1123,3383390),(1124,8389378135),(1125,463918596079779860),(1127,114358941237381),(1128,1130524467246309524),(1130,2539573),(1131,1139533865389334624),(1132,5192910949640395834672099385139320),(1133,3383679),(1136,16913195132),(1140,8744711522236567945300),(1142,20804427814),(1143,8188272734),(1145,1035945576267456614),(1146,2891897),(1147,3383349),(1151,3137889),(1152,130300517490780),(1153,139102583947422),(1155,77380144799408472895103136),(1156,1139537163924217958),(1157,463926290983329833),(1158,8117522263867718369428),(1159,3416405),(1161,9187564042126735638712),(1162,62128917299217),(1164,9445746396616225054880),(1165,1031444175261311109),(1166,3449173),(1167,138555176222816),(1170,175930249977901),(1171,12544240880417660805140),(1173,25636610158),(1176,8120565792),(1177,972895729361354888),(1178,2629943),(1182,19931742246),(1183,3137905),(1184,67798376576657329583401236832008650818),(1185,1116974629257904180),(1186,16107888752),(1187,1153060608666992819),(1188,123709555384530),(1189,262470492037476332793191841836),(1194,963872030854643752),(1195,9999908916),(1196,210014305050718),(1197,62125964107796),(1198,1121520016569073788),(1199,3416373),(1200,1153060609002676412),(1201,2793781),(1202,972894631594008628),(1203,8449622214436684669076),(1205,3137857),(1206,60479448154144),(1207,14362615894),(1209,1319008),(1213,3383655),(1214,2941285),(1215,25636380763),(1216,25636356147),(1219,563012083211083824),(1220,30528956037008634526957604),(1223,1081430),(1224,32988704587808),(1226,32988905865236),(1228,208915598639164),(1232,563000534983131174),(1234,1121512867863625780),(1235,1153058409375506601),(1238,972878685924491397),(1243,2271904730338006202848682145497134),(1244,732930629404109478262535954470),(1245,3449175),(1246,70126183868677649702387846),(1249,3449161),(1250,67076517937190),(1251,1031444175731146949),(1254,71637414930176079903924360),(1258,1121531562716471465),(1262,123314344747336099095494722),(1264,9335097462319832735908),(1265,20804182054),(1268,972894631594926228),(1277,126035018141776923609833493),(1278,563003285574426694),(1279,208915598770268),(1281,13134568224770857803817),(1282,9335174032860353724600),(1287,68723033817120),(1289,4169401048307872350216),(1290,22951977047),(1291,1711436586065731629),(1296,1531279404817883156),(1297,1531279404817883218),(1299,633901471333153050184327233708),(1300,117658348167263),(1301,1121523864994226360),(1305,76472675441733133778714769),(1309,1477242806694625348),(1312,15385147558010427047996),(1324,1387164214594281513),(1326,25300811814),(1329,1153058410315030697),(1332,72845455265533977341075592),(1333,95668787273862),(1335,8560320698775009263749),(1336,1139547611097374889),(1341,1139543211977121937),(1342,1612345298226176041),(1350,37783433377473435774976036),(1352,77380587629366377950486741),(1359,33551491928950896100589612),(1374,77380144799408473029337248),(1376,9445746396066469306528),(1385,8389599326),(1388,9445872513900143747260),(1389,1080990368634101844),(1391,1842030525804879918),(1407,14362591365),(1410,8117414159882596286597),(1411,1612345298226176038),(1412,1139540462862303355),(1413,175928370339857),(1418,1130533264211607716),(1423,1477242806694608904),(1428,15384967400829514850324),(1429,1139540462862303411),(1435,2539539),(1437,1531277205727518788),(1439,1080994217999442092),(1440,2539603),(1444,1612345298024710185),(1448,20804755494),(1450,136905372737705),(1452,2891870),(1457,125358017388685),(1459,208915598762076),(1460,208915598639163),(1463,1711436585461653596),(1464,210014908588079),(1465,1531292599292960835),(1466,210013029539887),(1467,3129451),(1473,1711436584051941421),(1475,6896281739058667973788143892611076),(1477,1603336998922854436),(1479,25636356155),(1482,108312969494662),(1483,1333088032240345093),(1487,210014908981327),(1489,25636487227),(1490,2271899778577775274351287710793772),(1492,175930249535520),(1494,981902380337037398),(1497,991326),(1498,1139547059999326328),(1500,1139540462862303419),(1504,8412688192243149996164),(1505,9445872508951535780027),(1508,2941239),(1509,24092491814),(1510,14942340134597927993410),(1511,1121517267924459668),(1522,8117490733720645304465),(1523,9335115471767049961634),(1524,23690453086),(1526,12987985061900917964832),(1529,130307430326404),(1530,170431214927919),(1532,9150566960191495512184),(1539,4612194984565821636688),(1541,9335174032859279851704),(1544,9335065929974743072916),(1545,9445872513900143747292),(1549,8892375604549394137252),(1550,1603411766250586180),(1553,972878685320413319),(1556,990912328840544404),(1558,563006584780136489),(1578,8389599342),(1583,991282),(1584,991285),(1588,563003283762200614),(1593,9187564043776003080376),(1595,170431214927913),(1597,102762089250996398223433765),(1599,886464203846024866999950450725),(1600,9445746397716005191839),(1612,9335174032860353331369),(1614,86871083065377),(1616,68727597834343),(1617,119311306784854),(1619,15385147560759206117436),(1625,3800484193329906098217),(1627,1950091627557437460),(1633,9335137996365948010660),(1634,9335174030109896540329),(1637,3547174),(1640,29058572326),(1645,16980304085),(1652,9076798003793396162695),(1656,202317723713553),(1658,1135039063399170237),(1664,170428396429350),(1666,1603336999258464292),(1672,1139547610023649464),(1673,188023401275474),(1677,15385147574503101579341),(1678,234198726703366148),(1680,123155973701728),(1682,68725986730022),(1683,981897982155816976),(1686,56631359103017),(1687,61147003104704680988997221355635703874),(1688,1711436586065559597),(1693,262472003526792244406432153644),(1694,1531279404482338836),(1697,9335174030110970544343),(1699,136903760986196),(1700,9482747966750479745108),(1701,131956831281231),(1702,1121528263174127700),(1705,8412679160296561352741),(1707,25300885545),(1708,508967237542723632),(1709,1657386792662081584),(1711,1008926177124515936),(1720,1032478566496729694434828591136),(1725,68727597703255),(1727,9076870068535266394247),(1728,8121016361),(1729,8120942630),(1730,3547189),(1731,972878685320405128),(1732,170431214952489),(1736,68727060881461),(1745,76473450434700800018735264),(1746,1819512526996881452),(1747,208915598770235),(1751,1333091880732368901),(1752,208924121587804),(1754,1387137825308483604),(1756,210014304976943),(1758,13429788191944442880044),(1759,119688268305299409180672066),(1760,1139536064882180192),(1764,175925417607213),(1766,1612349146650951721),(1771,195720251220053),(1774,1035947774888738918),(1776,463926293131092053),(1780,7231862348606625349765),(1781,1603338098971279396),(1782,1318928),(1787,123155302629472),(1788,1085469776657326242),(1790,1603411766250340388),(1792,1720550987703746607),(1798,1117016417478754424),(1799,262472003526792244405962391596),(1800,136350113235064),(1806,1477234008655208465),(1807,76473450434699699634307231),(1808,27917697062),(1809,6510272597),(1811,136350045757525),(1824,2535563671855448907461402672087084),(1825,74962293160180313788874872),(1829,1153060607593504956),(1832,56631627259945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236c45f8ba30339 0x87c112837d0706 0x15e429688ad0dfe 0x60629a849105a6) (w 0xfec3e180d31151 0xbe4605419d84a2 0x604284885f0c2e 0x215c148819d107e)) (q (w 0xfec00788551036 0x2d5442d825110a6 0x142415f885e833b 0x215440d88570302) (w 0x2d5442d8853001e 0x2574069801485f3 0x216c0ce82f9107e 0xfec007885516aa))) (q (q (w 0x216a00ac25110a6 0x1024032861b0a6a 0x3c42a85910486 0x543f6840707f6) (w 0x144128885307f6 0x2f2c09e401590ba 0x14d414e80518b02 0x5fc1fd891310b6)) (q (w 0x4f2032c00f10aa 0x1a3414e813d8e22 0xbe64f18535033b 0x1fb40bf821310b6) (w 0x2282109c00f10aa 0x26844c889c5081e 0x84c42f82990b9e 0x5fc0328251048a)))) (q (q (q (w 0x1fb41fd800f10aa 0x84e0bf829c80cb 0x216c2e7837d8a6a 0x19430b861b10be) (w 0x5400788550fda 0x181c156406590ba 0x217c6c882ad8686 0x172c2e486170b1a)) (q (w 0x2d5414184e710b6 0x21541fd801500ca 0x1df200ac85d001e 0x7cc0bb8123075e) (w 0x5442882451a4a 0xab442e84e90b9e 0x9b2032c5e110ba 0x106405b816701ca))) (q (q (w 0x16342cd85c91a8e 0x54428828300ca 0x2da032c85d09d2 0x5944c740e58832) (w 0x1df4034823b037e 0xb4c06686eb0d2a 0x275441f841901ca 0x13a400a88510506)) (q (w 0x5944de41f390ba 0x3c141898f01b6 0x178400a862109d2 0xe2c31942ad90ba) (w 0xab4034877d05a6 0x1884032885310a2 0xff2156c5e1002a 0x4b407b43438462))))) (q (q (q (q (w 0xab43be80ad00d2 0x334375879b0d2a 0x214c0f985b705a6 0xa0c2f0862100ca) (w 0xab600a885110ba 0xab441f833301dd 0x7cc2c8858f0506 0x54310806510a6)) (q (w 0x20fa077c85d0bc2 0x214407789650832 0x214c0f985b70b1e 0x178400a862100ca) (w 0x26b45e040ef90ba 0x1e6c41f8127018e 0x163c2db80ef01ca 0x1884032885303e6))) (q (q (w 0x2174141801510a2 0x13a44d340658bc2 0x3644072885b107e 0x214442e800f10aa) (w 0x163c33b40e5802a 0x298c4d380ef8902 0x289a0f9cca301a6 0x14cc0348573139a)) (q (w 0x1d8c34a860d0efa 0x33427483430dd6 0x214c01882d310b6 0x7cc41f83850832) (w 0xa0c2e7806501ca 0x5442885e110ba 0x52c02a89bc8063 0x1fc25080db09a6)))) (q (q (q (w 0x1bd438486891446 0x361446a86b50da2 0x124414188570162 0xb4c42e800f10aa) (w 0x19600a88510f36 0x19412f89631441 0x5dc6684065848a 0x37e42bc81750e12)) (q (w 0x180c2ff82a30a0e 0x13a430a87c3081e 0x3c42a88530b16 0x141c38086ca819b) (w 0x33403282910c02 0x32642c584e90c2a 0xefc322885305a6 0xe3c42e8283198a))) (q (q (w 0x19642e82831932 0x214c4c480db1451 0xa04391814b02ce 0xe241cd836f0552) (w 0x19442d885d0506 0xd42066c01510a2 0x33420780a312de 0x336032885d0506)) (q (w 0x91429a88f70095 0x3c42a801510a2 0x334032885b10ba 0x1c8a025c03110be) (w 0x36c6c380f70196 0x73a032c069025a 0x1e6a066c22d0246 0x2144066877d00ca)))))) (q (q (q (q (q (w 0x216c1418535002a 0x3c42a885f14e2 0x12c6a3883f10ba 0x98a018c85d0062) (w 0x328c2e5404b8296 0x19630a84e30c8a 0x1e6c10c80951759 0xac4461842d021a)) (q (w 0xc040a082910bee 0x214c2718365074a 0x1854585877d0612 0x216c31387110d32) (w 0x278c17c868d116a 0x2174007885502fe 0x25bc3f6801510a2 0x11f442f40e58062))) (q (q (w 0xc400a885101ca 0x5d61218e2081cb 0x8340bf840f0e0e 0xdbc05183170296) (w 0x394128896f0552 0x3c42a80310fda 0x20fc032885310ba 0x217c30a803104c2)) (q (w 0x2174072825110b6 0x20fc6a3801e80cb 0x2144207841912ae 0x21741288031002a) (w 0x21c2a4846283e7 0x2eb411c8095072e 0x434200806b060a 0x308c14f8191087a)))) (q (q (q (w 0x9fc0cf801f01ee 0x3c3e1883f1a8e 0x9444b78031002a 0x31da00fc0a310ba) (w 0x252a035c7ed0486 0x161c12582210aa6 0x31a44bf832d0346 0x19b446d891d02fe)) (q (w 0x7f43ae87510eae 0x52c14881911332 0x1f0c42b826d041a 0xc43f682511036) (w 0x3940f985cf0146 0x214442e800f10aa 0xabc0d14095802a 0x189c378814b0702))) (q (q (w 0x1a343478271153e 0xa4414d82950892 0x31a44e2829d04e6 0x173c04a824302fe) (w 0x94440d80a3003e 0x2144032885b01ca 0x215401887ed002a 0x263a00fc85d001e)) (q (w 0x9444b780c915fe 0x1fb400f854d01ca 0x17ba032c03110ba 0x14dc33a862f0136) (w 0x356c01380250efa 0x1cd415d8b690d2a 0xbbc48788b70de2 0x1994335866d05ea))))) (q (q (q (q (w 0x215c02a87931426 0xe24114854d1036 0x7cc00a8851003e 0x21543f6817f01ca) (w 0x1946a38031001e 0xb2c6f4402590ba 0x1a2431d8a410efa 0x5bc0a4806b0522)) (q (w 0x944c7800705b2 0x1946a380a70146 0x2174128800f10aa 0x7c01887ed0a9a) (w 0x3940f9801510a2 0xaa4051826a800f 0x90c49e8232804b 0x9441b780250296))) (q (q (w 0x1c42f801f01ca 0x3c42a87ed02fe 0x1a32003c03110ba 0x6746c4401f827a) (w 0x5bc4c7402782fe 0x19605180f680ab 0x2e4136824318bd 0x15602a80070222)) (q (w 0x1d2c34885110dc9 0x25621888d680d7 0x661db83b50031 0x1e4422f812b1181) (w 0x1fb401985a70866 0x11ac145409b8412 0x1e4404d82090fda 0xd0400c83d0814f)))) (q (q (q (w 0x26c31b80c707ae 0x169c09986bc8033 0x29c04d86370066 0xfdc00c82090fda) (w 0x26e10186e48033 0x1fba053c0430c61 0x11da00cc019036a 0x1fb205cc4490826)) (q (w 0x2f9200cc0190412 0x34c16b40c9887a 0x22dc2f5840f01cb 0x173c6c8860d0ec6) (w 0x1fec00787f30a6a 0xfd4640410d8032 0x10cc00c87fb0c36 0x392086c10d0ff2))) (q (q (w 0x1fec08682990866 0x10c464040e58032 0xfd407281510c2e 0x3963c880190ff6) (w 0x10fc30a8365009d 0x3943f7803d02b2 0x643fd82090fda 0x1fec007854281cb)) (q (w 0x1fb407284450032 0xdcc2b8410d8412 0x14741b287f706d2 0x1fe430a80e509c6) (w 0x13c00c87fb021a 0x8a086c2090fda 0x1d940c486851376 0x173c44f89c50ed6))))))) (q (q (q (q (q (q (w 0x111410487ed077e 0xa6400787f301ca 0x4343fe80190ff6 0x643fd8261048a) (w 0x8c30d84ea8047 0x1114086803d0fde 0x1fcc10487ed01ca 0x6600c87fb001e)) (q (w 0x8942ab81eb0561 0x39630c84888047 0xc0a086c38909a1 0x168c1f78235047a) (w 0x4f6334882e8223 0x2e942da83611745 0x1fac104828482b3 0x6943f5419d8032))) (q (q (w 0x6743fd803d0fde 0x8243f680190f6a 0x3c19581108033 0x1bb41a380e0807b) (w 0x4461f98d4281c3 0x19020a0c2a90281 0x201c02e419d8712 0x1435d864306b2)) (q (w 0xfa002c0af02ba 0x10c002403f8162 0x2cec58f8417061e 0x307430240058712) (w 0x1c1a02ec5cd0afa 0xc920aec90f18f6 0x3c6ee41a58c2a 0x10d416e41b58f76)))) (q (q (q (w 0x115c3dd41eb8082 0x8266eb887083e7 0x19d2106c16f05cd 0x1e12119c003074e) (w 0x2b7c4a042358506 0x1a6439487670566 0x6c422981850e22 0xd7417c87770a6a)) (q (w 0x222400183b11102 0x8e643b846b1122 0xb8211ec12f09a9 0x1ea42b387bb0732) (w 0x97e21886190e7a 0x1d9c1bc8ba305bd 0x6143888729090a 0x6c4222845308a2))) (q (q (w 0xd7417c87770a6a 0x8e409083b11102 0x11ac001825f1122 0x8d41fb88770862) (w 0x1dea11ac2bf0062 0x62c3708cf101a2 0x240c2228729025e 0xfec56d835d0362)) (q (w 0x185c01880411096 0x2d543e9800f0206 0x922018c2350fa6 0xfdc06383d109aa) (w 0xafa068c1330872 0x212a018c03118c2 0x7ac04682dd032a 0x6400a8041009e))))) (q (q (q (q (w 0x4cc08a40158062 0xec4018804f8146 0x25ec2358a7d1212 0x19c400c85af0e7e) (w 0x8ca046c0150062 0x7641498b8b04b6 0xfc50187df015e 0x249c0ab8a5902ba)) (q (w 0x19b400c82451aa6 0x215c455890f0d0a 0x23441f804f05a6 0x17842d7874b0e82) (w 0xfe00a80310ce2 0x89c42d8a7b0ef9 0xa44068404f8452 0x1d2c351804f0562))) (q (q (w 0x6401f80330b56 0x242200ac0150062 0x18641cf85770276 0x8a440e88e90876) (w 0xcc3df85e10432 0x38c13740318082 0x9d4148824304d2 0xc40d4814b0562)) (q (w 0x4643f4884a8063 0xc43bd403f8082 0x5424b8c61007e 0x19b434886a30b4e) (w 0x1cbc3a486b30e96 0xcc02085af0e8e 0x24241788dcc8063 0x15dc2bd853309ae)))) (q (q (q (w 0x23a43bd8619073e 0x8641148227103a 0xcc00a84970bc2 0x1042d7873f12f6) (w 0x18ac3278124807f 0xc402d805900ae 0x1a4401f8b37056a 0xc2d7874b0d46)) (q (w 0x110c1ed403188d6 0xac414883b102ce 0x1a8c019846b09b6 0x203201fc5b10e96) (w 0x18644158ad9057a 0x13c260884a809f 0xbc435182b10522 0xc400c803f1212))) (q (q (w 0x16c43a5873f002a 0x170201fc0330082 0x1bb401780810126 0xd341ed890313c2) (w 0x8b43bd83b102ce 0x125426d81391096 0x10401987bf08d6 0x1cc484404f8432)) (q (w 0xfc39f88af009e 0x642d8874b0d22 0x6fa027c0150062 0x59c1a6802f04fa) (w 0x242426d83b107b6 0x13c30c884b0362 0xcc235803f0432 0xc400c85b10e7e)))))) (q (q (q (q (q (w 0x1bca018c041002a 0x2cfc301403f842a 0x236c03e404f8c02 0x1b5a02bc53512f6) (w 0x1744340402b8056 0x1f602d870e80e7 0xc64187801d014d 0x740218d1c8103)) (q (w 0x45a00ec319061e 0x22dc452404381c2 0x246c60d408d921e 0xd744404093801a) (w 0x169c00340a790ba 0x38611e879a81a3 0x23ba071ce1f0f35 0x2eb41cc80e5088a))) (q (q (w 0x304c2e685d901c6 0x34442e86190872 0x39600a80e388ea 0x20bc2128b710569) (w 0x48c1c380b9063e 0x236c3a586a30b9e 0x16b43a486f10e7e 0x4560df80188173)) (q (w 0x62092c59b04d5 0x314136413982ce 0x1a445a0413b817a 0x1e620abc5ad0e96) (w 0x2f245a4415d81ba 0x36406f883882cf 0x6fe2cb826a8317 0x308c07b802d0e39)))) (q (q (q (w 0x7661d082dc805b 0x7ae56d87dd05b9 0x108a030c0610031 0x6ec00c4215818e) (w 0x189456f82b28377 0x8b61b086e48433 0x16044c082358c1a 0x1e24022877a8473)) (q (w 0x32743ce42498efa 0x3e405e811284b7 0x103c28289fe817b 0x3e609083790912) (w 0x1bf212fc00b0585 0xfe40b5426199b6 0x98439180330f76 0xcbc19482c704be))) (q (q (w 0x5ae37e800b0646 0x40a047c1ad011d 0x27f40d641039212 0x98e1de834a84c3) (w 0xbda135c53f097d 0x13e44db427f8312 0xa1627b8ba48503 0x6b2043c0870729)) (q (w 0x2c4080428b851a 0x68629d81a08203 0x1d32146c5cf1c01 0xa0c00c41e583ca) (w 0x27ea14fc5cb0507 0x12446f085790bc6 0x1ac463f80190cb6 0x125c10486d90e22))))) (q (q (q (q (w 0x1b544558deb1196 0xb4c0d683a91a26 0xa8e27480188413 0x6211bc2370031) (w 0x139c00c416182c2 0xaee2728018855b 0x6215ec4db0031 0x8ec00c42bf89be)) (q (w 0x8c611880188477 0x62117c22f0031 0x19c00c406980d2 0x5960b2801880cf) (w 0x620c6c18d0031 0x58c00c418f831e 0x5a60b4801882c7 0x620d9c1b30031))) (q (q (w 0x6e400c427d84fa 0x6de0db80188373 0x29aa00cc1bd0031 0x6640b941bd8332) (w 0x5c60cc817082e7 0x1fa20ccc19909d9 0x199c2e042c38a9a 0x2c1918329065e)) (q (w 0x1aa0b5c6fd02d6 0x4e425842d78496 0x12c40fb817085b3 0xa0c2e441f7895a) (w 0x341216fc5a307e6 0xb862488b0712fa 0x2c163825f07a9 0x103c36742f5818e)))) (q (q (q (w 0x16ac3a088b705ea 0x1ce217ac16b0b9e 0x1cfc46d83f703a2 0xf4c16287230b5a) (w 0x97c069800b058e 0x226a0e8c16b05ea 0xcbc19181d10cce 0x720e8c00b0652)) (q (w 0x55404e80b30c92 0x1c1c2ac8a211446 0x1f34487841905a6 0xa8c1fd8c72813b) (w 0x2b402540b38506 0x1a409680f7022a 0x1bc434a8d270476 0x106414c89990eb6))) (q (q (w 0xf0471187228097 0xca43c7804b05eb 0x5ec37d82830546 0xcbc12f82c70646) (w 0x20e405987390016 0x12e0b5871d03a2 0x1c8c130c2f104c1 0x5ec37d804b07e6)) (q (w 0x97c38e80b30e72 0x3c00582c70e62 0x1bea025c1d11072 0xfe4391873904c2) (w 0x3c39883f307f6 0x1be2130c1d11072 0x9440fb82991216 0x1cc4164825f02d6)))))))) (q (q (q (q (q (q (q (w 0x12c0e88839001e 0x1cc4616804a83ef 0x172c30d8739001e 0x20e438e826103ee) (w 0x1bec17a816b03a2 0x172c30d873902f6 0xb1c12f871d03ee 0x9840e888390016)) (q (w 0x168c232869682f7 0xca4197871d088e 0x9840e888390016 0x36fc0aa862a83ef) (w 0x32cc170813504fe 0x14f40fb87230752 0x1b9c15c85cf0426 0x138c37c849102d6))) (q (q (w 0xf3437d871d02f6 0x5fc00582c704be 0x20e400787310096 0x242c398413583a2) (w 0x5ec27186f9001e 0x4d40b582990e3a 0x12e0e888390096 0x9e412582030471)) (q (w 0x173c306851504ea 0xf6401888d6826b 0x26611d809882ab 0x5ae444800f10f5) (w 0x11ec23c844f13b9 0x11b4036894a82f7 0x1b62e7841b089e 0x12a0e8c45b03e5)))) (q (q (q (w 0x3600b8013001a 0x217a009c3ef056d 0x35c02540178286 0x66414141f381b6) (w 0x7de00785c70b86 0x29ba101c2ad05bd 0x84e15e849502d2 0x362211cc2e50dad)) (q (w 0xb94162416782ce 0x9fe13e827084c3 0x1a4445b88db0269 0x4d63a587410e7e) (w 0x102406980ef0b95 0x59413840ef84a2 0xbc01542b7819e 0x31409c826c8057))) (q (q (w 0x3da060c27d0182 0x36c6908df700ce 0xae614189730f3a 0x5a408a81970375) (w 0xab43ce80db1a42 0x218c075820910c2 0xfe44208283001e 0x8dc08a40eb8572)) (q (w 0x65e24981ac82d3 0x218c178815f01d5 0xe0c3ec40eb801e 0x3ac11f886a846f) (w 0x16b440f85508573 0x21ac1ec88d710da 0x97a163c2b901d6 0xb6409d844b1afe))))) (q (q (q (q (w 0xaf4109827d0272 0x2022109c0d3092a 0x54c2d9425f8c3e 0x19b402d82270586) (w 0x1cbc3a486b30e96 0x10ba0a9c5ad0e8e 0x173c29d814d03de 0x1d0445b874b0d46)) (q (w 0x1d24359873f11b6 0x233c69042278b5a 0x2141138869072e 0x54c3bf80c91abe) (w 0xa4414a89730d0e 0x114c299821304be 0x34c307860d0ffe 0x219440f8841058e))) (q (q (w 0x1e7415c88630b9e 0x1d0445b874b0d46 0x21b42d6873f11b6 0x3ac43583d911ae) (w 0x54e075886b008a 0x173c2898d3b0c1d 0x187c28982808427 0x18340e282951b4e)) (q (w 0xa3437241c58b9e 0x173c3ff860d0c3e 0x12f40a5827e844f 0x1b94109833b0946) (w 0x114c2e787ff085e 0x84c29d81348427 0x71411382910146 0x183c306845108a6)))) (q (q (q (w 0x1cbc0a98861058e 0x1a8c45588b711b6 0x1d2c3a0873f0e8e 0x207c2e782b90b5a) (w 0xf6446b886d10ca 0x12a075c0eb10d6 0x18403381b30276 0x6ce14a81d482a7)) (q (w 0x24aa0e2c2a31409 0x5fc17c41d58a7e 0x7740b081148427 0x5c2024c18d0092) (w 0x1474054403b8076 0x12602481b8844f 0x320dcc9070019 0x13fc0dc427f957a))) (q (q (w 0x12ba0dcc3e9157a 0x12a0b1c52902c6 0xae6030828d80ce 0xc7a163c0eb10a1) (w 0xf0c00240e981d2 0x2bc1e18080800b 0x2be0f1888a8103 0xf2c14880ad0085)) (q (w 0x243c16586ed194e 0xa3408a40438832 0xd9c20a82310092 0x9f409d82bb0146) (w 0x42444140498272 0xaee13e805483c7 0x5a2164c0850019 0x4cc032416982c2)))))) (q (q (q (q (q (w 0xb661cc800c80cb 0x3dc16fc0d70571 0xd2467a827085c3 0x4e425784b10072) (w 0x9a2172c495057a 0xb2c0464269849e 0x63c00c408d8a0e 0x2f9200cc2bf0462)) (q (w 0x2c1413742318262 0xb8c01c40cf819e 0xbd61ef814885c7 0x219a17bc24f0bb9) (w 0xcf42f643019b5e 0xc0e20c88b7194e 0x13d423d837b0e35 0xd8c38b8303055e))) (q (q (w 0x2dcc20c8b690c52 0x86c47a88b7121e 0xc0e45b84191706 0x1d243598003013a) (w 0x1d0445b85e11b62 0x66a04ec4190b5a 0x1c404c43058532 0x2661aa800c80e3)) (q (w 0x27a2187c1310141 0xc5e1d983ed01a6 0x4a418782c9012d 0xb261cb800c812f) (w 0x25e11d80a1012e 0x36d2050c16317cd 0x8644ee41638102 0x277210cc44f08de)))) (q (q (q (w 0x104429e8a9f02c6 0x8746ad4163882e 0x91c0f6421d8a76 0x17e227805e83db) (w 0x2ca4132849b0a35 0xabc112821f0aaa 0x1d9c6ac86850e5e 0x17d429c876b0ec6)) (q (w 0x14ec56f421f8712 0x27740748d590842 0x11bc20b8411043e 0x163788004843f) (w 0x1a74350890f1386 0x73a112c0b10d36 0x3a6074894b0a76 0x3c6078893f16ed))) (q (q (w 0x8940f6895b01d1 0x104402f86b705b6 0x1daa02fc389082e 0x87c5c78293196e) (w 0x12074c46f048a 0x1a34347890f0d62 0x3a446a80b10d12 0x1784078800300be)) (q (w 0x2644a54005928a 0x17e148829712c2 0x17a04cc129012d 0x24d446a405f9c96) (w 0xa4c02f40b18566 0x2c0f481fd0522 0x442074c0b100bf 0x7fc66840f18546))))) (q (q (q (q (w 0x1504308896d0ed6 0x2d640bd4111889e 0x7844a58bcd06f6 0xa5c0f6812995be) (w 0x7c3b7417b932a 0x91454f8bf5030a 0x147424a80a0803f 0x1a22050c00b057e)) (q (w 0x17841698275054e 0x21da0e7c2450a9a 0x7c44081cf0142 0x7f408886b70e32) (w 0x26540f6829702f6 0x1407888371112 0x7e2078411082e 0x28614982970251))) (q (q (w 0x1dac040846d16e9 0x1a3434884c50d62 0x277402380b50306 0x7c05880a10222) (w 0x1407888371112 0x25a00fc411082e 0x1e243d4806908c2 0x3c400f81210246)) (q (w 0x8043724005800a 0x336c002815c803f 0x11e1518d42800b 0xecc1ec8ca30e9d) (w 0x1064426840f0103 0x1ea204bc005112a 0xaf425740a181ba 0x206040884c8163)))) (q (q (q (w 0x212c05acd9105b9 0x238404b87c50832 0xa0c51540f1800a 0x3c404b815d0546) (w 0x1600288e10832 0x2042c48c2d05b9 0x206002840f0832 0xb5204bc2ab02e1)) (q (w 0x44605080f1801e 0x164c661803b0959 0x4a628e803b9826 0x213a0bdc2131095) (w 0x5ec2078cdb0b12 0x4440508081000a 0x2a7c1108dc882f7 0x1dac10c8b8f0c22))) (q (q (w 0x278c45a86910d32 0x84c442818382fe 0x5ec00184170822 0x175a0bdc111000a) (w 0x1c7c0d7890b067e 0x15346a481e903fa 0x103c0568bcf109e 0x138c01d41af8016)) (q (w 0x7340d7884311d2 0x2f3c4278d4903d2 0x2c2a6840f015a 0x197c3448d888077) (w 0x15342c4884f1a92 0x4440bd803b081e 0xee00280810142 0x213c42184e31a85))))))) (q (q (q (q (q (q (w 0x103c01d83f30b12 0xee0bd80a10102 0x2b630a84e30251 0x1dac5c7895f02c5) (w 0x11cc23786890d6a 0x9c02f89e30336 0x103c438817f01d2 0x138c72884170822)) (q (w 0xc1f986151a86 0x105c2088182804f 0xec013888d0006 0x204050811102f6) (w 0x4244314005800a 0x81401e82d8804f 0xbca01dc0130c36 0x9c1f98047015a))) (q (q (w 0x18540f481cd001e 0xa4006403d8016 0x185401e80130a5e 0xa6002811a8027) (w 0xd040e180971629 0x7dc00485271186 0x4cc1028657001a 0x17c42978d110b46)) (q (w 0x344414183ef0c2e 0x1420780130052 0x1e9c11485028027 0x3c06e87a10532) (w 0x4c48f840f0076 0x12a002c029000a 0xae407b80df0186 0x14099828301b2)))) (q (q (q (w 0x12a002c02907de 0x368c006401381be 0x186422e812b084e 0xf603480708053) (w 0x212a002c0050141 0x62a023c8930832 0x10ac006405f80ce 0xb341424071887a)) (q (w 0xf1c1e585e70756 0x772040c90f116e 0x2c0c840978016 0x30e0058328815b) (w 0x2f9a074c00b0625 0x2c51941098016 0x4a600582148223 0x8e2005c00b0091))) (q (q (w 0x23fc03f40498196 0x2fa4086407f865a 0x43600780268197 0x14245b78307180d) (w 0x37b4499412b8a6a 0xfcc0788535019a 0x28406c82b90506 0xbbc01f40cd928a)) (q (w 0x288c12b857f06b2 0x1aac36381890a16 0x23dc17c81010302 0x21041698491048a) (w 0x2184095886d027e 0x334432886310d2 0x80c001800f000a 0x2dc48f403f8142))))) (q (q (q (q (w 0x168c1418c0b08d6 0x284002803f07e6 0x2de06f80c2807f 0xc42061c21301e1) (w 0xfa066c299060a 0xfe4a280a10186 0x168c14182a30b91 0x15f44e240c387e6)) (q (w 0x47444140f182ce 0x40461687aa8203 0x1c44184879e823b 0x1e846c4868d0c4e) (w 0xfcc0078d4309c6 0x472095c0dd0186 0x374061854d001e 0x2cc08d411d8256))) (q (q (w 0x10e401d412b823a 0x189c388830910c2 0x350c2718d890d1a 0x247a01dc10d07e6) (w 0x4ac08e803b019a 0x1600280a1007e 0x3c201dc4950161 0xfe12282f102fe)) (q (w 0x1a2c42e40b1889a 0x1a404c40cd800a 0x123448c8bf88133 0x1e9470840f189e6) (w 0x14078861d002a 0x76c21983f70266 0x3c63d480cd10d6 0x3c4086c1971099)))) (q (q (q (w 0x1442e8889106e 0xf94721848481e3 0xfdc03180350cb2 0x31c0ed84330266) (w 0x33443580639c22 0x20dc08680f10f52 0x336002885d1112 0x3c6158896b1255)) (q (w 0x3c42f87331125 0x47609382e0821b 0x344002868b058d 0x1e9a095c005019a) (w 0xee209fc283023a 0x520b1c151018e 0xfec30b829f055a 0x58c425821302cf))) (q (q (w 0x4ac2358151004e 0x3c00280d1035a 0xa0c08e4027819a 0x3c06387a107f2) (w 0xb1c00380cd0742 0x72c013411d800a 0x353409f411d823a 0x47406680c7077e)) (q (w 0x1c007887f0162 0x33408e8005058e 0x33414181288163 0x1b340b8411d8162) (w 0x271c48c85bf095e 0xf442cc819f0f4a 0x21ba095c3f50866 0x4a40fc812b0426)))))) (q (q (q (q (q (w 0x1784063813303b6 0x47400788010866 0x4fe05880cd004e 0x7e409584f110e9) (w 0x31c09981db0252 0x10cc01385e1023a 0x334007887f0162 0x2c6002813f10b6)) (q (w 0x2d2063c005000d 0x65a05ac0270162 0x3644007887b0006 0x33401380c7016a) (w 0x22144198196804f 0x1442d80b11096 0x1a2c0034027804e 0x34b442240b1800a))) (q (q (w 0x3c08040b5801e 0x31e013854d019a 0x1416380b3004d 0x186c5484101819a) (w 0x334013891f002a 0x283a08ec005058e 0x268401f840f1142 0xfe0bf8299048a)) (q (w 0x1400380c7818e 0x3341fa80270c36 0xb1c080811d0bc2 0xfa080c0050162) (w 0x1c00788450c36 0x33405983fb000a 0x211421a891f004e 0x3c05882c70202)))) (q (q (q (w 0xfe0028027019a 0x1405880b3058d 0x31a080c027019a 0x6b4013861b0082) (w 0xfc08083fb000e 0x1405882c7019a 0x9e4848882800b 0xa2002cc610009)) (q (w 0x78c431402988c2 0x1066bf804a807f 0xba2058c1df0095 0x227c4bf81a100da) (w 0x1cbc39f88db1256 0x217a036c5ad0e8e 0x242063c2c701ca 0x1cfc52e88af11b6))) (q (q (w 0x31e063885a8123 0x32634380c90019 0x140e9843f066d 0x34c06080b6819b) (w 0x2de002826107da 0x263a060c0050349 0x36040138495030e 0x74c01982bb0a3a)) (q (w 0xd2a013c005019a 0x14080c46b0c46 0x141548898823b 0x4762d3811c8257) (w 0x1409582a9006d 0xfdc46883d7006f 0x47416380950636 0x3340e980d3004e))))) (q (q (q (q (w 0x4e41b74027800a 0x2e5204ac00504fa 0x2f42c585471afe 0x10fc1548109024e) (w 0x51439280050256 0x1ea426b849506a6 0x254696851d1102 0xfe407740bd800a)) (q (w 0x2f4084c0050c2a 0x4060028101017b 0x1e8448a80830f05 0x142268d2d10fe) (w 0x3c1fc82510107 0x1404a80bd0202 0x234401b4095800e 0xfdc2188c110e8a))) (q (q (w 0x140698095058e 0x140e980cd004e 0xde00282f6804f 0x16c404ac535017d) (w 0xbb42ce826e817b 0x33600280d30552 0x40621f88d10255 0x1f5208ec0050695)) (q (w 0x34c080413f8a6a 0xa845e14101800a 0x10146744163800a 0x112c09d800d0096) (w 0x2dc1f6833704c2 0xaea05bc0d304fa 0x4e405b4171800a 0x5c40028317000a)))) (q (q (q (w 0x5ee002800a816f 0x2dc0c1c647004d 0x1413e8128830f 0xf640c382c70313) (w 0x9843cb40b7816e 0x233c4c74187800a 0xa440648085072e 0xc2a68d811012)) (q (w 0x141ee8ded01a6 0x1b414a88b0810b 0x22dc3ff808510b6 0x1d2c3a0877d0d46) (w 0x215c2d783dd0f36 0x173c0018187000e 0x71a064c027016e 0x3456984450266))) (q (q (w 0x21441fb825512ce 0x9c2f08187000e 0x32600280c901a6 0x68c121814b04dd) (w 0x7c372817904e6 0x20243ff8291052a 0x1a8c348866d116e 0x13e43a587411aae)) (q (w 0x173c0018c550b56 0xd542a68187800a 0x34c4b38255001a 0x646002802707ee) (w 0x3e414a86090abd 0x22dc39782b50562 0x1d043a382290d46 0x1114228853b0e96))))))))) (q (q (q (q (q (q (q (q (w 0x2b4c62a85ab030e 0xc2f081910c3a 0x259c12a800d06aa 0x60c07583f701a6) (w 0x1ea20c8c005004e 0x4cc21984850cb2 0x954006839307ee 0x34c4b38191000a)) (q (w 0x140c180eb07ee 0xfdc099825c8323 0x9c2f081910c3a 0x34c4b38255001a) (w 0x140c180eb07ee 0x9d205bc0b70192 0xc1c880c98496 0x5320c8c451116e))) (q (q (w 0x143c0f78143050e 0x1a442e78ad30322 0x1acc3a088b70e96 0x16bc39f835f0e92) (w 0x36920a6cc550a76 0x64613c827502f2 0x18945d48235113d 0x1adc0c841978b9e)) (q (w 0x285413b82d10006 0x66e30488868323 0x138c0d2c0050781 0x18820e1c0b7035f) (w 0x102406c83170162 0x12401385e10386 0x1405b85a30766 0x169c1df8d47000e)))) (q (q (q (w 0x9440944027816e 0xf6405b8183058e 0x57a013c005004e 0x1413e404985e2) (w 0xaa413480968163 0x4540dd81f1031a 0xada030c00500c2 0x4ec030804b0552)) (q (w 0x88c6974061800a 0xe242fa8535117e 0x4e41b781d2816f 0x11a08ac0050162) (w 0x57e2f087430c3e 0x9c05182710522 0x1d0445b874b0d46 0x142d4873f11b6))) (q (q (w 0x2da40f28d5a8307 0x1d9c22488b70e5e 0x14d445f80cb0ec6 0xe24603850f00fe) (w 0x224444084190b9e 0xb940c1884d1112 0x9c24b81150bc2 0x5ec05881390006)) (q (w 0x3604422407f800a 0x34c4196806a8197 0x236c2e7880303aa 0x1d0445b8b690e7e) (w 0x15340e980cb0832 0x1ae00280270b5a 0x97c180829b04ed 0x106404e8b6700d6))))) (q (q (q (q (w 0x1a8c0e9854d0196 0x243c3a5866d0d22 0x1cfc46d8741116e 0x1ae00280270b5a) (w 0x65c054846f1201 0x227c30687ff0a66 0x12dc2a680270b9e 0x74c001806b000a)) (q (w 0x1d0445b874b0d46 0x142d6873f11b6 0x1832035c07f0142 0x2cac137409d9612) (w 0x1420780a30552 0x8c41648a688197 0xaa4051812d0222 0x360416a4111800a))) (q (q (w 0x14cc133809c8307 0x60c3f28227028a 0x16b439f88db0a3a 0x25a04ec005004e) (w 0xd4c2a382671772 0x9c3f28227028a 0xdb20a2c0050a3a 0x387401787890262)) (q (w 0xb2c37682e70d62 0x15b42208bb50d1a 0x2cac1398cc30966 0x9bc121859b128e) (w 0x9c28e80a30552 0x1f2017c17f000a 0x5bc0c5407d8246 0x140a28881005e)))) (q (q (q (w 0xbe03f806b013a 0x4a04ec00506dd 0x141b7839b02de 0x27fa009c02f00d6) (w 0x74c02184191062 0x1445b846b004e 0xaa44868724805f 0x28c017851d0fca)) (q (w 0x1df40968d8110aa 0x1d043cd86a31616 0x217441f85ad0e96 0x1403f80270026) (w 0x31545b481a08027 0x9da017c41913fe 0x212c02383030602 0x57c3ff829500da))) (q (q (w 0x1a4435184970b9e 0x22dc487874b0cda 0x176c39f88db0e82 0xc0e987470e5e) (w 0x10e00280270b62 0x1f2a023c02702b9 0x16941668d0102ee 0x1e843ec8693092a)) (q (w 0x22c42fa8887015e 0xe2410e80b70452 0x144bf84970f4e 0x874057825280d7) (w 0x2de00285e10712 0x37403541459162 0x1acc3a0890f0d22 0x1cbc2ed85e10e92)))))) (q (q (q (q (q (w 0x236c3a586a30e8e 0x10c02385b10e7e 0x11e001807f0026 0x10c023814510b5) (w 0x1a8c348872f0bb6 0x1fc2d8874b0e8e 0x5fc02840138026 0x2172021c53506fa)) (q (w 0x2312009c0130142 0x135c2d88d5700f6 0x35ec40a8d2d118a 0x4c0bd83d9004e) (w 0x9c1b78814808f 0x1413e813907b2 0x2bc34940519af6 0x1cbc1588b8f0712))) (q (q (w 0x1d1c0bc86a311b6 0x16c46c1874b0e7e 0x2054047881d0452 0x11341ec80271af6) (w 0x4c0238051000a 0x11c711884c808f 0x12ba009c013004e 0xaea023c4b1011a)) (q (w 0x191442583c1035a 0x74c013822b055a 0x26943224051800a 0x140e980271096) (w 0x14013814080d7 0x28c098802c80ff 0x1f43c3800506de 0x94406c83f302fe)))) (q (q (q (w 0x74c007807f10fe 0x1ac0d6800700a2 0x14600280130b4e 0x15401380b50015) (w 0x1412884e30782 0x138c1e080551c46 0x156002801304a2 0x14023817504dd)) (q (w 0x12a035c0270072 0x28c0988c23068a 0x5b4003407f800a 0x154425808d9c46) (w 0x11ac01380510bc2 0x14600280130b4e 0x80a02ac2e304e1 0xb741d0883f027e))) (q (q (w 0x522047c5a7004e 0x255c3cc82a901b6 0x1401389a503a6 0x4c047805081b7) (w 0x2ec0f58006811f 0x36c04781230ef6 0x4c2d3800f004e 0x23e00280510a9a)) (q (w 0x156002802700a9 0x4e411582ad0552 0x15a06dc00503a6 0x49c016412382fe) (w 0x141c065802d8146 0xe2423d88870f42 0x94406c83f30246 0x1a7c350872f0de2))))) (q (q (q (q (w 0x36c11482b50d32 0x74c028854d001e 0x169c04781ad000e 0xdba065c0050026) (w 0x232016c005005a 0x142a685a708d6 0x23c06585e1011b 0x96a065c01300a2)) (q (w 0xb4002846b0176 0x4c12883f301b2 0x1c00280510a9a 0x4c2d381d3035a) (w 0xb600280cb011e 0x1784028808d0025 0x342009c08f005a 0x3604005402d835a))) (q (q (w 0xfec489400b800a 0x1401389a500a3 0x89c01880e4811b 0x18640b180970a8e) (w 0x141a9802703a6 0x5e437689b8811f 0x7c37281170cda 0xa4414a829b0e96)) (q (w 0x202456985ab06c2 0x1254423800318aa 0x4cc425884509ae 0x28c01380131082) (w 0x834392401f800a 0x10dc17485070482 0x4c420801f081e 0x14013884b108a)))) (q (q (q (w 0x2c422817b011e 0x212c420808d109a 0x9b2005c013004e 0x14137401f800a) (w 0x2ee0028270811b 0x352065c00501a5 0x1406240d3800a 0x356002815a818b)) (q (w 0x5ba06dc005049d 0x1415440e5800a 0x4fe00289428263 0x2b20a0c00512a9) (w 0x1416040ad800a 0x52600282c4828b 0xc2a0adc00505fd 0x14349415f800a))) (q (q (w 0x3a600280e882db 0xc920b7c0050641 0x1419b4175800a 0x46600281188307) (w 0xa220c6c0051a39 0x141a741bb800a 0x71e002835a8387 0xe6a0e5c00506d5)) (q (w 0x1415241cd800a 0x7560028262839f 0xf3a0edc0050791 0x1405441dd800a) (w 0x77e002837e8153 0x14a0f0c00507c5 0x140e94053800a 0x78e002835283a7))))))) (q (q (q (q (q (q (w 0xcc20f2c0050719 0x1412841e9800a 0x28e00280a283d7 0x3ca0f6c00507bd) (w 0x1409b40f3800a 0x7be0028414826f 0x111a012c0050049 0x1409c41f1800a)) (q (w 0x76002801c8273 0x6fa092c0050249 0x140b241bf800a 0x586002816082cb) (w 0x4ea077c00501dd 0x140a9413b800a 0x7de002822682a7 0x1920fcc005056d))) (q (q (w 0x140b44065800a 0x7fe00282e482d3 0x33a100c00505e9 0x36044354005800a) (w 0x9c08c81930182 0x30608a81d30026 0x2244067c1eb1a21 0x304434885b1b02)) (q (w 0x6b40e98013022a 0x6bc43540c18016 0x5ec00982c71b02 0x4660f880a0822b) (w 0x1ffc16b41939b02 0x1a8c34888b704e6 0x1d2c3a0853f0a7a 0x5fc2d585cf1006)))) (q (q (q (w 0x6bc0248006835f 0x3040bd81150326 0x1460f58050822b 0x10940a1807302b1) (w 0x236c3a088b70e36 0x23b20acc5ab0e7e 0x5640a38d1b0972 0x22dc29f8d4b0ffe)) (q (w 0x2b4c62a86a30d22 0x16ac2e7874b0e82 0xc24b82031122 0x5120a3c885096e) (w 0x9c15681458396 0x5c20c9c0b10272 0x64c4488045028e 0x4c43480c10016))) (q (q (w 0x12442d40c1822a 0x30608a80c1128a 0x14cc30681311611 0x9c28e81f70fca) (w 0xdc0fe8096822b 0x147c6d3800d0dca 0x14cc1b080a90a0e 0x173c62a889f0ffe)) (q (w 0x22dc46d811503a6 0x1d2c3a0873f0d46 0x2942d2886b0b5a 0xb1c007849503c6) (w 0x4c013886310d2 0x23c01f400d8182 0x2a42a38096806f 0x2202047c02703c6))))) (q (q (q (q (w 0x58c103808f006e 0x6b428e861901c6 0x8b201bc01303a6 0x2b4c62a82950536) (w 0x5e4665408f9012 0x16ac054c08f0e96 0x6f208ac87b01c7 0x13346bf808f03fa)) (q (w 0xc62a853309f2 0x125426b85a5028f 0xdc0bd8003022a 0x45600580c1001a) (w 0x19b40d1814b0119 0x1d2c10d81790522 0x28c2d5808f1012 0x125426b81470b22))) (q (q (w 0x4540b8885510ae 0x3401b8003008a 0x121208ac00b0182 0x24c0e88ac10ad2) (w 0xfc407280090482 0x383409980dd09ae 0x22040c58207014a 0x7747084009840e)) (q (w 0x220424a81b50a3e 0x16c18a409380a2 0x11c12482cb0d5a 0x384407288cf0962) (w 0x125401382eb06e2 0x13404581bc808f 0x103c023846706ee 0xe4c2a2845f090a)))) (q (q (q (w 0x162c2c780fd0126 0x4cc028888109ae 0x11642b28484808f 0x3834049810511b2) (w 0x14444084d7092a 0x394035404d8266 0x83c08f81f3020e 0xdc40bb81bd081e)) (q (w 0xc9c2668d7f090a 0x1341c9854508be 0x220426b84950012 0x15d2026c13300a2) (w 0x117c2a2808905fa 0x389c023804c80d7 0x11e028800902f6 0x164470880ed02dd))) (q (q (w 0xa3c089404d80a2 0x4142a38097015a 0x78c24a80271c1a 0x5dc19c408989ae) (w 0x151419384cd05d6 0x389c023804d0112 0x12541d481330146 0x24028888109ae)) (q (w 0x2c01b8009000e 0x2608a800d0182 0xaf403085fb00a9 0x3609c80b10076) (w 0x216a01bc35700ed 0x22440058045128a 0x24060887f001e 0x9c05881fe8013)))))) (q (q (q (q (q (w 0x17541ff860e8017 0x2041d6801c8077 0x107468d833b066a 0x2b4c3ff853d02b2) (w 0x173c45b890f18aa 0x8c42c8236808f 0x1ca41dd85570baa 0x14d42de837d0d32)) (q (w 0x46a026c2290246 0x14600982c70026 0x213400480bd1089 0x74c00680270406) (w 0x15546de83c480ab 0x18a41c182cd0e2e 0x175417781851296 0x22fc26080570afe))) (q (q (w 0x243c3a586a30046 0x2e8c3a3872f0e82 0x16ac39f88db0a6a 0x236c5bb8003092e) (w 0x15400485ab0e7e 0x232011c013007e 0x9cc09880558486 0x1a4429984cd02ee)) (q (w 0xe42d5874b017e 0x8c24a85a5057a 0x8e0e98139004e 0x19cc06f816f0095) (w 0x11142be84bb05d6 0x236c29a89590c1a 0x4dc0c5403992f6 0xe43948cf10f12)))) (q (q (q (w 0xfc405882030276 0x15e00485350272 0x2202030c2831a21 0x8c006806100ae) (w 0x2ea006c05103a6 0x236c30f82910146 0x1d0439f86a3116e 0x4e400485ab0e96)) (q (w 0x1e22011c00d0162 0xe43948cf100fe 0x80c09d88810a6a 0x8c09c83f10162) (w 0x178400580510012 0x36004854d001a 0x25a011c0c91295 0x48c01f403981b6))) (q (q (w 0x2400985ab0e7e 0x33c440403f801a 0xc24b804c80af 0x74c02b800d0012) (w 0x225201fc03f00a2 0x90c0024057923e 0x36406f82750096 0xec0ce40618872)) (q (w 0xe0c1868257078a 0x14ec29c816d015e 0xa4418e80368077 0x1d2c3b686a31162) (w 0x14406e85af0816 0xde00680090a9a 0x22d40bc8b510cc1 0xdc050407791b6))))) (q (q (q (q (w 0x69a01bc03f001e 0x8cc00080590042 0x6842018737049a 0x3e435486b9110e) (w 0x249415a8295084a 0x22dc359872f1162 0x14ec22286a30cda 0x1d243a3839d09f2)) (q (w 0x2b4c3a587410e7e 0x169c2d78c550c3a 0xf642a68003092e 0xdf411485e100a2) (w 0x2401b85cf001a 0x173c1be82d48043 0x360068009006e 0x84006800f0141))) (q (q (w 0x328400588f2801b 0x4c0138155102a 0x340b880090a9a 0x24940fd80228043) (w 0x1d4436381850d22 0x114414e82590d32 0xa2c29a82f10362 0x2c2e78881014e)) (q (w 0x1f4c4268889102a 0xc01381710042 0x2e00680090a9a 0x2c15682830289) (w 0x2e02880270272 0x16412681e70465 0x16cc13981a31a02 0x16bc3a5866d0d22)))) (q (q (q (w 0x6a402c803a8043 0x170407e8902806f 0x3142f7804b010e 0x7bc04680970b2e) (w 0x77c037823106ae 0x2ac2a684550efa 0xa4440a84390226 0x16bc3a586a31162)) (q (w 0x8a449881210146 0x34028800b0012 0xa1c01b403b804e 0xc01d814b017e) (w 0x5f446d866d0d22 0x1cfc03b88b10042 0x1d0448787470e5e 0x8a42d7874b0d46))) (q (q (w 0x20fc42b800b0012 0x6ca010c027001a 0x1dc4588021124a 0x1cfc22a89310d46) (w 0x21742d782290e96 0x342a6801310ae 0x2052010c0090016 0x1140aa8847029a)) (q (w 0x2c0068013004e 0x1cc01140378012 0x22d445b8d1b142e 0x3c434c869b0a76) (w 0xee11485cf1162 0xad40fd82c30ca1 0x198c35586c70e52 0x4c00186990ea2)))))))) (q (q (q (q (q (q (w 0x182a01fc0090452 0x9dc0c88e41094e 0xfc45a88af00ee 0xa5414d88c908a2) (w 0x20541d4828b0076 0xdc3e9884d1112 0x3400180270042 0x1f4a010c0090016)) (q (w 0x13408140318062 0x3c0018497102a 0x24006800b0042 0xdf416e4037804e) (w 0x308c100403f8b4e 0xec4b982910146 0xa2c38981eb07f6 0x153400980030452))) (q (q (w 0x3406883a9001e 0x842e7803f00a2 0xdc01380090016 0xfc402f80648013) (w 0x8bc0db400b8162 0x1f1c5f9400d80d2 0x32c066810107ae 0x1ea2009c009087e)) (q (w 0x18d2010c7a11b02 0x3fc087829104b6 0xdd41b481ef119e 0xf9c5ca803501ce) (w 0x37c3cb82fb01b2 0x1c40e980210b4a 0x524065843f033e 0x60c20780b107da)))) (q (q (q (w 0x9e08580f68043 0xecc5e081e103f2 0x240c183ed0196 0x14c0f08026806b) (w 0xfb406580df0f2e 0x1e643cd80210306 0x1a1c07a81108043 0x74c0988013087e)) (q (w 0x2c2c3be812d010a 0x5042d5874b0d46 0x32c003885710b6 0xf945b18c288027) (w 0x1df404c803d0856 0x217c2e78b9f0172 0x1cfc46d81e5024e 0x2406588570b56))) (q (q (w 0x794042885e806f 0x1d2c3518b0b0efa 0x215c00980370b56 0x374003883f10b6) (w 0x57a009c0210006 0xde0048131087e 0x8400980dd10a1 0x34c0b2801e8027)) (q (w 0x860588034803f 0x14244928da700d9 0x111420f87a0806b 0x21cc23f80dd05d6) (w 0x1acc378872f1476 0xb2c2d787490e8e 0x60c0a48021081e 0x860ae80a10026))))) (q (q (q (q (w 0xd401dc11d03a5 0x1a8c3a088b710ae 0x2442985ab0e96 0x188c010883f10ba) (w 0x8600980030a9a 0xbec4638445083d 0x2dbc43181d30852 0x21840c1840f012a)) (q (w 0x243a088b70e7e 0x210443588510b5a 0x2caa009c0130042 0x94207814b1bfa) (w 0x4c4169815b013a 0x16b43a080219156 0xd600480b10f3e 0x2c401a81bb03a5))) (q (q (w 0x2e8a01ac0090f3e 0x18940b6803d8502 0x20bc09e838117da 0x11bc02e860e807f) (w 0x236c3a088ab081e 0x11c400e404d8e7e 0x288c51083ad114e 0x74c098803f009a)) (q (w 0x1d04487874b0d46 0x1bc4359873f11b6 0x243cf82d30e92 0x10640ab8a22803b) (w 0x25fc01a8d81003a 0x2ddc3a0890f0f3e 0xc2d6873f11b6 0x7600980dd0012)))) (q (q (q (w 0x1cfc46d8b770151 0x4201acd810b5a 0x4648785590f9a 0x74a00ec01d0235) (w 0x22dc3cf802f0042 0x1cfc46d897f0e82 0x37400480b10b5a 0xbc05b81d28043)) (q (w 0x22dc34880211162 0xc3a3872f0e82 0x1d2c351801d16ee 0x16b439f88db12fe) (w 0x35c200ec11b0026 0x103470e4021882e 0x584027402f9616 0x28c058809d037e))) (q (q (w 0x28201fc0090262 0x7e44c7401d803a 0x2052026c0b10262 0x214c1df804d0376) (w 0x13642880090162 0x13e00e8bb310b9 0x8a40b68d810079 0x24c4312813d0042)) (q (w 0x1d0442b881b105e 0x236c4bf874b0d46 0x2442985ad0e7e 0x5f40c68b868043) (w 0x9d413c801b049a 0x113c010846f03e6 0x1d044878691009e 0x16b43a5804d10a6)))))) (q (w 0x217400988510f36 0x6e004801d10ae 0x22dc20c8b6f0069 0x13400d85ad0e82) (w 0x217400988531036 0x4e004801d10a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,67),(2,990895284061208709),(3,14362280022),(4,229),(5,1117016417075396648),(6,6789190040330376978472),(7,2040039),(8,8458710628695603624933159546298434),(9,16644833366),(10,139103523578070),(11,9298122849997573242940),(12,8892371076208741384232),(15,959367887646138408),(17,767554864211920813935112339500),(18,16980050098),(19,8154433762015331909768),(20,9335137992517053243551),(21,972895731307323525),(22,136903559970901),(23,53330877685777),(24,9335169517714042159191),(25,139102516093015),(27,139102516822176),(28,12013912236),(29,17181614204),(31,140754468864040),(32,74357719601440902301761668),(33,7584145449),(34,8120885333),(35,4650151877530690628486695923472315183325003822),(36,6912925737),(37,9798992004),(42,103365100077107),(43,138546787582048),(48,11438120860115134808224),(49,9150670551779487506552),(50,123709555146888),(51,9195003944),(52,9731907624),(53,8892371098750877425799),(60,5030582337589516297595698359206008),(61,1697984618370441303),(62,53329065721873),(63,118759605026961),(65,72544035652030337968169001),(70,103366039732372),(71,37783396479484438648471598),(72,1697913690877837399),(75,12483674284),(77,33854018585804027250180135),(79,37783433377473435775156301),(80,16644759672),(81,149),(86,1548462),(88,1515560),(89,136905372737576),(90,9187433365160512356393),(93,103366442385556),(97,136905372655656),(99,963838497495187542),(101,1745045),(104,16711860310),(106,1315075283132653572),(112,9335137992516650573910),(113,37783396479484438648471593),(116,117110337847470),(117,15033172055),(119,140754200232149),(121,15385413288532263084117),(124,7707949542698017146508803417186337),(132,139104932995285),(134,9298280541412586913889),(140,132506252402808),(141,15034146912),(146,124807187726484),(148,15101239480),(149,139105000063189),(152,2072765),(154,1697925786512441445),(159,136349442048084),(161,68727597793340),(168,138555177050236),(169,128105453789224),(178,11074052136),(179,1139547610023641128),(180,8892375579808234537000),(181,8053940326),(182,4575269945379467411500),(185,1026915284114505769),(186,17181909207),(192,34156139378271387577393218),(195,5460799262299418902569),(196,15101239336),(198,11546080100356),(199,127005338427432),(202,62129320009769),(203,945882908691790178020606943264),(204,1080992019110461481),(205,61147023387108239273645758315179130921),(210,16712007895),(213,9335137992516717682876),(214,8322211925),(215,563016481391829033),(220,9445818456958974992544),(225,12617973907),(226,9335174032860353331240),(227,135802304004244),(228,9445818456959444779153),(230,16980050067),(231,15101255893),(233,2064508),(234,1139547611030388949),(235,6287809451250094779732793865076742),(236,7821959981337051586644),(237,70427898945374173921738900),(242,16980287672),(244,139103322169557),(245,2039993),(246,16107348102),(248,136905372737751),(249,1302660),(252,103366442131496),(260,56631627538517),(261,15302582372),(264,68726389743703),(267,567611759503734255396903468784800263159852),(286,1139543211977121951),(287,8121016407),(292,1117010369560313872),(309,67077122334767),(317,125353319235684),(319,633898146196763218805878522016),(320,277332120254960645426268094510),(321,16711622696),(325,5839167567),(326,80273543839784),(337,136905372803112),(351,132506789404712),(359,1603350193599430733),(366,116556286443604),(367,10671431720),(372,68727597793372),(413,1711436586065436741),(462,1697925786579361840),(465,563012082606768176),(496,188023401332823),(594,68726724976688),(602,12684894329),(650,1711436586065633325),(656,1540401502701821959),(684,1531292599561445461),(738,9445872500154771898583),(745,4612235513112969232461),(762,210014305001551),(788,1751958533056086060),(803,8389402711),(822,3547433),(823,1139536064413335652),(824,1139536064412590180),(840,3547447),(849,3547457),(850,1657393389933207569),(857,3514697),(868,59152937974807478921969944492704645156),(888,3514721),(904,3481959),(919,3481969),(935,120960776315090),(962,1139547610023633080),(1001,1139547059529613432),(1023,1711543788650840109),(1027,193520556818449),(1028,37783396479484438648471612),(1031,7711153400711058325512),(1034,138552828133500),(1038,1139542655241158743),(1086,1080932088410931287),(1091,1657386792527724585),(1103,25636610142),(1109,3416421),(1112,175929444237353),(1114,3383607),(1115,3416445),(1124,8389378135),(1133,3383679),(1145,1035945576267456614),(1159,3416405),(1173,25636610158),(1186,16107888752),(1188,123709555384530),(1200,1153060609002676412),(1209,1319008),(1215,25636380763),(1219,563012083211083824),(1245,3449175),(1297,1531279404817883218),(1301,1121523864994226360),(1342,1612345298226176041),(1350,37783433377473435774976036),(1385,8389599326),(1435,2539539),(1477,1603336998922854436),(1479,25636356155),(1483,1333088032240345093),(1497,991326),(1504,8412688192243149996164),(1553,972878685320413319),(1578,8389599342),(1616,68727597834343),(1693,262472003526792244406432153644),(1694,1531279404482338836),(1702,1121528263174127700),(1725,68727597703255),(1728,8121016361),(1756,210014304976943),(1760,1139536064882180192),(1799,262472003526792244405962391596),(1800,136350113235064),(1809,6510272597),(1811,136350045757525),(1824,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7b402581650175 0x7606180128037 0x7600e80d10025 0x74310817501a1) (w 0x236c008401d8026 0x71406f801a8023 0xa0c09881cd0b46 0x6e009801d01a2)) (q (w 0xfac00ec0cb1781 0x4a010c0090766 0x9c0ed403583d6 0x8401580351456) (w 0xfac1d980cb0e9e 0x3743b640218026 0x36403f817f00fa 0xb4c017402787e6))) (q (q (w 0x9c43788450f06 0xfcc06c807f001e 0xd4009801b0012 0x69200dc11b0042) (w 0x342010c00f0332 0x792009c0130036 0x2442d6401b8162 0x6c009844d109a)) (q (w 0x9e00981d3035a 0x9e01382110025 0x21142d682bf00f5 0x9c00d8013109a) (w 0x6e00981ad03a6 0x74c00d881d1121 0xe4074401b8026 0xae15f801902d2)))) (q (q (q (w 0xac03488070f11 0x220444f87690de2 0xae009844d1af6 0xb72017cd7b0025) (w 0x4c015802f1c46 0xac6bd88908057 0x9c00980b10036 0xa0c0f281d28037)) (q (w 0x164401240278036 0x9c40a884b038a 0xf6400d802d0506 0x7c00e40258026) (w 0x17242c785910012 0x761fc82a30506 0x746a6862101dd 0xefc01285e10036))) (q (q (w 0x388c1f082dc803b 0x113444f87651376 0x6c00e80130b4e 0x14940b9401b804a) (w 0x1674095808d000a 0x4c421f80370b2a 0x22443d481270012 0x4c01981ad027e)) (q (w 0x213200ec01b03a6 0x11340d6801d1766 0x191c009401d8026 0x20a00ec01d003f) (w 0x3c0f5810907f2 0x7400d801303a6 0x388c05a4025803e 0x9400e801b0026))))) (q (q (q (q (w 0x7643e88908037 0x6c2a686230075 0x53c0b688b0804b 0x25fc2be86c9007e) (w 0x36e42fa8b8f0c1e 0x1cfc35188ab11b6 0x211c2d6874b0e82 0x9442688151086)) (q (w 0x188c22683d90006 0x4c0d6801b0a9a 0x19c443c40258012 0x92013c00910ee) (w 0x754086401f803e 0x6c2a6801307b2 0x3ba012c009003e 0x1784310801f07f2))) (q (q (w 0x9600d854d004a 0x169c0098e2303b1 0x6e00d8025003e 0x4e00d80eb0025) (w 0x242358dc10051 0x21d442980130f3e 0x6e00488790012 0x9c33781eb0f09)) (q (w 0x4c43c801b07b2 0x11c421401b8012 0x1d2435186b3039e 0x16ac29f874b0e82) (w 0x6c438882318aa 0x214c43a81f110ee 0xa3200fc0090026 0x28c03280d91846)))) (q (q (q (w 0x4c1f880b10266 0x21dc00f80e3004b 0x21c4411801303e2 0x24429801b10ea) (w 0x9e0c48012803f 0xa60c3845315a5 0x11442180270196 0x6e004801b003e)) (q (w 0x21bc00980490165 0x6c43b8009001e 0x6e0048875003e 0x3840d584b50371) (w 0x7a442d401f8c32 0x32c02a401f803e 0x5e40d182730296 0x202404782af0522))) (q (q (w 0x236c28a81af032e 0x1a8c348866d116e 0x1d2c3a0873f09f2 0x173c01385ab18aa) (w 0xc009801f03a6 0x171413f401f8036 0x4c409989610c32 0x4c4a2861907e2)) (q (w 0x4c23580c703a6 0x1d04008873e8057 0x6c009846b0b56 0xc012883f10ae) (w 0x4d2008c02b003e 0x16ac015801f9b02 0x4a008c0110036 0x54c032400b8016)))))) (q (q (q (q (q (w 0xfc400581a50057 0x4a005c0130162 0x84448402d8232 0x1c004800b005a) (w 0x70c020400b8022 0xa440fc81c7024a 0x14cc4798809057e 0xc40e9892b047e)) (q (w 0x1cfc46d800307b2 0x4a442380a30b56 0x2c00980450162 0x2c104801a8023) (w 0x2c40fc8e108043 0x2c416f8018805b 0x6410488808033 0x1ea400d802d015a))) (q (q (w 0x440058027109a 0x24ac125809a8023 0x22d446d827504f2 0xbe1ec80148033) (w 0xc6004801303a6 0xa400540338016 0x6c00f85aa8053 0x5ca00fc0110066)) (q (w 0x45c002808d03ea 0x1ea2002c0090196 0xf6400987d3047a 0x1ea403180128067) (w 0x1ac0254035803e 0x3ec04b807500f2 0x4bc06b8113022e 0x1b1a01bc0ad0146)))) (q (q (q (w 0xdc2078a230032 0x114414081fd0382 0x1ea4009860f0c1a 0xea42e785d30516) (w 0x213402488810036 0x4401981d3006a 0x6600f88370016 0x8c0c68179172d)) (q (w 0x2cdc69e85590a42 0x243c45b89bb0ffe 0x1d9435186910cda 0x174c00c876b0ec6) (w 0x173c41b88890516 0xea401981d30036 0x4400f8035109a 0x167400240118016))) (q (q (w 0x440598012800b 0x1e6410487a08033 0x186c1fa80ee803f 0x52011c0130022) (w 0x383c44f40158012 0x1d9c3ff8273059e 0x1a8c34888ab116e 0x9ac38a870d0e22)) (q (w 0x211c2488a7d02fe 0x6c2e7800b05ba 0x16c207880e8067 0x4bc3c184870916) (w 0x1243d083fb0392 0xea416988c9088a 0x186c007800b0066 0x6400885a70026))))) (q (q (q (q (w 0x8c00a81510036 0x4400583d90026 0xa40c440118006 0x11442580cb003a) (w 0x4400580131122 0x2c0f581288017 0x8443f40198026 0x64425800b001e)) (q (w 0x46021800b8022 0x11ac4b9813100c1 0x1d2c34880130f36 0x660e987a90b56) (w 0x74c00980dd0029 0x142410540158032 0x8a415a80f9110e 0x1a8c45b872f004a))) (q (q (w 0x1d2c3a08747088a 0x4c00585ab15a6 0x178430e80a10012 0x121a00cc00b0a9a) (w 0x3904099883f07ee 0x111414a829b081e 0x5c174853b0a72 0x1c2848c5515a6)) (q (w 0x4c00c885310ae 0x542f0861d0006 0x56004800b0a9a 0x5e004801110dd) (w 0x7ac0d281990055 0xfbc007800b0a9a 0x4c00a85a7000e 0x4416e40078012)))) (q (q (q (w 0x360a5800c8023 0x56314865501a9 0x210a00cc031000d 0x240038045004e) (w 0x161400081d68037 0xcec5c5849d002a 0x34ec34888ab116e 0x1d2c3a084f90a76)) (q (w 0x315456982950536 0x142417481430b56 0x2c65085cf000e 0x66a000c01b0032) (w 0x22c415a829501f2 0x114435188b70e5e 0x1d1c1ce853b088a 0x3154569874b0e82))) (q (q (w 0x4c00085af0452 0x2c2a6861d000e 0xc2d380190bc2 0x21dc00780168003) (w 0x9c00ac0090002 0x4c0178006802f 0x144a440198012 0xe8c14884330266)) (q (w 0x11ac00c83f700ae 0x8a400980170002 0x2132002c00b004e 0x11ac0d6805702ce) (w 0x400383d90026 0x63c0068248802f 0xa4405686a5151a 0x3cc01688810e56))))))) (q (q (q (w 0x1c1ec8e270302 0x22242e780b10006 0x443b8509109a 0x2400280170016) (w 0x308c033827a801b 0xfec051813300ca 0x2600480b10026 0x19403381f3003d)) (q (w 0x2c4003801307f6 0x340028009001e 0x227c04f8d3a8013 0x14ec29c82170ec6) (w 0xe8c4c3816b0536 0x173c28484a5032a 0x5400881ad0752 0x2c00280090452))) (w 0x18001000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h75 h76 h78 h96 h100 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4037,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),(R u37 Z2281 37),(R Z3206 u122 122)⟩,⟨⟨Z333,Z4151,Z333,Z333⟩,(R u76 Z1436 76),Z2477,Z3568⟩,⟨(R u78 Z700 78),(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨Z946,(R u36 Z2022 36),(R u57 Z2925 57),Z3910⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1193 32),(R Z2353 u14 14),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u65 Z437 65),Z1533,(R (R Z2565 u52 52) u58 58),Z3618⟩,⟨Z777,(R u101 Z1889 101),Z2792,Z3821⟩,⟨(R Z1010 u28 28),(R Z2058 u100 100),(R u121 Z3027 121),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4115,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1232 u96 96),(R u78 Z2375 78),Z3351⟩,⟨Z495,(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u52 52) u59 59),Z3670⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),(R u63 Z2826 63),Z3859⟩,⟨(R u21 Z1044 21),Z2126,Z3097,Z3997⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4133,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1312 u28 28) u58 58),Z2421,Z3506⟩,⟨(R (R u75 Z564 75) u91 91),Z1756,Z2682,Z3746⟩,⟨Z920,(R u37 Z1972 37),Z2887,Z3881⟩,⟨(R u21 Z1077 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3158,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),(R u101 Z2311 101),(R u63 Z3225 63)⟩,⟨⟨Z344,Z4156,Z344,Z344⟩,(R u85 Z1481 85),Z2485,Z3574⟩,⟨(R u78 Z709 78),(R u36 Z1822 36),Z2764,Z3783⟩,⟨(R u27 Z956 27),(R u36 Z2028 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3915⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4090,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1200 32),Z2361,Z3319⟩,⟨(R u65 Z449 65),(R u78 Z1545 78),Z2583,Z3651⟩,⟨(R u78 Z805 78),(R u101 Z1894 101),Z2797,Z3826⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2067 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),(R u63 Z2385 63),Z3420⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1704 65) 101),Z2639,Z3708⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),Z2842,Z3863⟩,⟨(R u21 Z1053 21),(R (R Z2141 u44 44) u58 58),(R Z3102 u122 122),Z4001⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4137,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1336 u122 122),(R Z2434 u127 127),Z3512⟩,⟨(R u76 (R u75 Z599 75) 76),(R Z1761 u100 100),Z2691,Z3758⟩,⟨Z925,(R u101 Z1986 101),Z2899,Z3885⟩,⟨(R u21 Z1083 21),Z2250,(R (R Z3180 u58 58) u64 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1167 85),Z2330,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z401,Z4162,Z401,Z401⟩,Z1500,(R u57 Z2490 57),Z3579⟩,⟨(R u78 Z719 78),(R (R u36 Z1840 36) u44 44),Z2768,Z3789⟩,⟨Z972,Z2035,(R u121 Z2938 121),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4094,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1215,Z2367,Z3327⟩,⟨Z479,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2591 u122 122),Z3656⟩,⟨(R u78 (R u76 Z814 76) 78),(R u101 (R Z1904 u69 69) 101),Z2804,Z3830⟩,⟨Z1028,(R u57 Z2080 57),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4124,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u121 Z1271 121),(R u63 Z2394 63),Z3472⟩,⟨(R u78 Z503 78),(R u36 Z1725 36),Z2644,Z3715⟩,⟨Z897,(R u101 Z1941 101),Z2863,Z3873⟩,⟨(R u85 Z1062 85),(R Z2166 u122 122),(R u57 Z3111 57),Z4005⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4142,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1340 u122 122),Z2444,Z3519⟩,⟨(R u76 Z606 76),(R u36 Z1773 36),(R Z2698 u100 100),Z3762⟩,⟨Z930,(R u101 Z1997 101),Z2906,Z3899⟩,⟨(R u85 Z1106 85),(R u76 Z2256 76),Z3187,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4082,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1182,Z2341,Z3304⟩,⟨Z405,(R u32 Z1513 32),Z2548,Z3614⟩,⟨(R u75 Z751 75),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2777,Z3816⟩,⟨Z989,Z2051,(R u121 Z2942 121),(R Z3970 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4098,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1224,(R u78 Z2371 78),Z3335⟩,⟨(R u76 Z488 76),Z1659,Z2613,Z3663⟩,⟨Z830,(R u37 Z1908 37),(R u63 Z2814 63),Z3835⟩,⟨Z1037,(R u121 Z2102 121),Z3086,Z3991⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4128,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1296,Z2412,Z3495⟩,⟨(R u76 (R u75 Z542 75) 76),Z1729,Z2675,Z3721⟩,⟨Z903,(R u37 Z1960 37),(R Z2882 u52 52),Z3877⟩,⟨(R u85 Z1068 85),Z2170,(R u121 Z3137 121),Z4009⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4146,(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),(R (R Z2460 u44 44) u64 64),Z3540⟩,⟨(R u78 Z645 78),Z1791,(R u37 (R u21 Z2716 21) 37),Z3769⟩,⟨(R u27 Z941 27),Z2011,Z2910,Z3905⟩,⟨(R u85 Z1111 85),(R u76 Z2265 76),Z3198,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4039,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1142 21),(R u37 Z2287 37),(R Z3207 u122 122)⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,(R u76 Z1440 76),Z2482,Z3569⟩,⟨(R u78 Z701 78),(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101),Z3778⟩,⟨(R u27 Z953 27),(R u36 Z2023 36),(R u57 Z2926 57),Z3911⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4087,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1195,Z2356,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u75 (R u65 Z443 65) 75),(R u78 Z1536 78),(R (R Z2567 u52 52) u58 58),Z3619⟩,⟨(R u32 Z797 32),(R u101 Z1890 101),Z2793,Z3823⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2059 u100 100),(R u121 Z3028 121),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2376,Z3352⟩,⟨(R u78 (R u76 Z496 76) 78),(R u101 (R u65 Z1692 65) 101),(R Z2620 u59 59),Z3680⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),Z2829,Z3860⟩,⟨(R u21 Z1045 21),Z2135,(R Z3099 u122 122),Z3998⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4134,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1313 u58 58),(R Z2431 u127 127),Z3508⟩,⟨(R u76 (R u75 Z594 75) 76),Z1757,Z2684,Z3749⟩,⟨Z922,(R u37 Z1974 37),Z2889,Z3882⟩,⟨(R u21 Z1078 21),(R (R Z2196 u11 11) u59 59),Z3166,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1158 85),(R u101 Z2320 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z346,Z4157,Z346,Z346⟩,(R u85 Z1482 85),Z2486,Z3575⟩,⟨(R u78 Z713 78),(R u36 Z1825 36),Z2765,Z3784⟩,⟨Z959,(R u36 Z2029 36),(R u121 Z2935 121),Z3916⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4091,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1201,(R u78 Z2362 78),Z3321⟩,⟨(R u65 Z450 65),(R u78 Z1546 78),Z2586,Z3652⟩,⟨(R u78 Z807 78),(R u101 Z1895 101),Z2798,Z3827⟩,⟨Z1016,(R u57 Z2070 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4120,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2387,Z3469⟩,⟨(R u76 Z500 76),Z1712,Z2641,Z3710⟩,⟨Z883,(R u101 Z1938 101),(R Z2856 u127 127),Z3864⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2143 u44 44) u58 58),(R Z3104 u122 122),Z4002⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4138,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1337 u122 122),Z2435,Z3514⟩,⟨(R u76 (R u75 Z600 75) 76),Z1765,(R Z2694 u100 100),Z3759⟩,⟨Z926,(R u101 Z1987 101),Z2900,Z3886⟩,⟨(R u21 Z1085 21),Z2252,(R (R Z3181 u58 58) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),Z2332,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,(R u32 Z1501 32),Z2511,Z3598⟩,⟨(R u78 Z720 78),(R (R u36 Z1841 36) u52 52),Z2770,Z3791⟩,⟨Z981,Z2045,(R u121 Z2939 121),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4095,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,(R u78 Z2368 78),Z3328⟩,⟨(R (R Z480 u12 12) u14 14),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z2592 u122 122),Z3658⟩,⟨(R u78 (R u76 Z816 76) 78),Z1905,Z2806,Z3831⟩,⟨Z1031,(R u121 Z2093 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1282 u91 91),(R u63 Z2399 63),Z3473⟩,⟨(R u78 Z504 78),(R u36 Z1726 36),Z2645,Z3716⟩,⟨Z898,Z1957,Z2869,Z3874⟩,⟨(R u85 Z1064 85),(R Z2167 u122 122),(R u57 Z3112 57),Z4006⟩⟩,⟨⟨⟨Z289,Z4143,Z289,Z289⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2450,Z3521⟩,⟨(R u76 Z610 76),(R u36 Z1774 36),(R Z2699 u100 100),Z3763⟩,⟨Z932,(R u101 Z1998 101),Z2907,Z3900⟩,⟨(R u85 Z1107 85),(R u76 Z2259 76),Z3188,Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4083,Z35,Z35⟩,(R u32 Z1187 32),Z2343,Z3307⟩,⟨Z406,(R u32 Z1515 32),Z2560,Z3615⟩,⟨(R u75 Z761 75),(R u37 Z1873 37),Z2778,Z3817⟩,⟨Z990,Z2052,(R u121 Z2943 121),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1227,Z2372,Z3337⟩,⟨(R u76 Z489 76),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u52 52) u59 59),Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),(R u63 Z2815 63),Z3839⟩,⟨Z1039,(R u121 Z2109 121),Z3088,Z3992⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4129,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1305,Z2413,Z3500⟩,⟨(R u76 (R u75 Z543 75) 76),Z1730,Z2677,Z3722⟩,⟨Z904,(R u37 Z1969 37),(R Z2883 u64 64),Z3878⟩,⟨(R u85 Z1073 85),(R (R Z2191 u44 44) u59 59),(R u121 Z3138 121),Z4010⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),(R (R Z2461 u44 44) u64 64),Z3563⟩,⟨(R u78 Z647 78),Z1808,(R u37 (R u21 Z2719 21) 37),Z3773⟩,⟨Z943,(R u36 Z2016 36),Z2911,Z3907⟩,⟨(R u85 Z1112 85),(R u76 Z2268 76),Z3199,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4040,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1154 u31 31),(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨⟨Z335,Z4154,Z335,Z335⟩,Z1447,Z2483,Z3570⟩,⟨(R u78 Z705 78),(R Z1815 u100 100),(R u101 (R u85 Z2746 85) 101),Z3780⟩,⟨(R u27 Z954 27),Z2025,(R u57 Z2927 57),Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1197 32),Z2358,Z3317⟩,⟨(R u75 (R u65 Z446 65) 75),(R u78 Z1543 78),Z2579,Z3620⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 Z1891 101),Z2794,Z3824⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2060 u100 100),(R u121 Z3039 121),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4117,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2382,Z3385⟩,⟨(R u78 (R u76 Z497 76) 78),(R u101 (R u65 Z1698 65) 101),Z2630,Z3696⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),Z2838,Z3861⟩,⟨(R u21 Z1050 21),(R (R Z2138 u44 44) u58 58),(R Z3100 u122 122),Z3999⟩⟩,⟨⟨⟨Z179,Z4135,Z179,Z179⟩,(R (R Z1314 u28 28) u58 58),(R Z2432 u127 127),Z3509⟩,⟨(R u76 (R u75 Z595 75) 76),Z1758,Z2686,Z3752⟩,⟨Z923,Z1983,Z2893,Z3883⟩,⟨(R u21 Z1080 21),(R u75 Z2211 75),Z3178,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),Z2325,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z358,Z4158,Z358,Z358⟩,(R u85 Z1490 85),Z2487,Z3577⟩,⟨(R u78 Z717 78),(R u36 Z1831 36),Z2766,Z3786⟩,⟨Z968,(R u36 Z2030 36),(R u121 Z2936 121),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1202 32),(R u78 Z2365 78),Z3322⟩,⟨Z459,(R Z1548 u96 96),(R Z2588 u122 122),Z3653⟩,⟨(R u76 Z808 76),(R u101 Z1896 101),Z2802,Z3828⟩,⟨Z1020,(R u57 Z2074 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u63 Z2388 63),Z3470⟩,⟨(R u76 Z501 76),(R u36 Z1723 36),Z2642,Z3712⟩,⟨Z894,(R u101 Z1939 101),Z2859,Z3866⟩,⟨(R u85 Z1060 85),Z2152,Z3105,Z4003⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4139,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1338 u122 122),Z2437,Z3515⟩,⟨(R u76 (R u75 Z601 75) 76),(R u36 Z1770 36),(R Z2696 u100 100),Z3760⟩,⟨Z927,(R u101 Z1988 101),Z2903,(R Z3897 u15 15)⟩,⟨(R u85 Z1103 85),(R u76 Z2253 76),(R Z3182 u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1169 85),Z2335,Z3301⟩,⟨⟨Z403,Z4165,Z403,Z403⟩,(R u32 Z1504 32),(R u121 Z2516 121),Z3603⟩,⟨(R u78 Z722 78),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2771,Z3792⟩,⟨(R Z983 u91 91),Z2046,(R u121 Z2940 121),(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4096,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1220,Z2369,Z3331⟩,⟨(R (R Z481 u12 12) u14 14),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z2593 u122 122),Z3660⟩,⟨(R u78 Z818 78),(R u37 Z1906 37),(R u63 Z2811 63),Z3832⟩,⟨Z1033,(R u121 Z2096 121),Z3083,Z3989⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,Z1288,(R Z2404 u15 15),Z3488⟩,⟨Z505,(R u36 Z1727 36),Z2646,Z3718⟩,⟨Z899,Z1958,(R (R Z2880 u52 52) u64 64),Z3875⟩,⟨(R u85 Z1065 85),(R Z2168 u122 122),(R u63 (R u57 Z3117 57) 63),Z4007⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4144,(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨(R u76 Z611 76),(R u36 Z1775 36),Z2700,Z3764⟩,⟨Z934,(R u101 Z1999 101),Z2908,Z3901⟩,⟨(R u85 Z1108 85),Z2261,Z3192,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1189,Z2346,(R (R Z3312 u96 96) u127 127)⟩,⟨(R u1 Z415 1),(R Z1525 u14 14),(R (R Z2562 u52 52) u58 58),Z3616⟩,⟨(R u75 Z763 75),(R u37 Z1879 37),Z2790,Z3818⟩,⟨Z992,Z2053,(R u121 Z2944 121),(R Z3972 u15 15)⟩⟩,⟨⟨⟨Z87,Z4100,Z87,Z87⟩,(R Z1229 u96 96),(R u78 Z2373 78),Z3339⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u52 52) u59 59),Z3666⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),(R u63 Z2823 63),Z3854⟩,⟨Z1040,Z2112,Z3095,Z3995⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4130,(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R Z1310 u28 28) u58 58),Z2415,Z3501⟩,⟨(R u76 (R u75 Z545 75) 76),Z1732,Z2678,Z3724⟩,⟨Z906,(R u37 Z1970 37),(R (R Z2884 u52 52) u64 64),Z3879⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u121 Z3150 121),Z4011⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),Z4149,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u76 Z1434 76),Z2469,Z3564⟩,⟨(R u78 Z648 78),Z1810,(R u37 (R u21 Z2720 21) 37),Z3774⟩,⟨(R u27 Z944 27),(R u36 Z2017 36),(R u57 Z2923 57),Z3908⟩,⟨Z1129,Z2276,Z3200,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),(R u101 Z2310 101),(R Z3210 u122 122)⟩,⟨⟨Z336,Z4155,Z336,Z336⟩,(R u21 Z1452 21),Z2484,Z3572⟩,⟨(R u78 Z707 78),(R u36 Z1819 36),Z2753,Z3782⟩,⟨Z955,Z2026,(R u57 Z2928 57),Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1199 32),(R u78 Z2359 78),Z3318⟩,⟨(R u75 (R u65 Z447 65) 75),Z1544,Z2580,Z3644⟩,⟨(R u78 (R u76 Z804 76) 78),(R u101 Z1892 101),Z2796,Z3825⟩,⟨(R (R Z1014 u28 28) u52 52),Z2064,Z3052,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4118,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u57 Z1242 57),Z2383,Z3412⟩,⟨(R u78 (R u76 Z498 76) 78),(R u101 (R u65 Z1703 65) 101),Z2636,Z3707⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),Z2839,Z3862⟩,⟨(R u21 Z1052 21),(R (R Z2140 u44 44) u58 58),(R Z3101 u122 122),Z4000⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4136,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1325,(R Z2433 u127 127),Z3510⟩,⟨(R u76 (R u75 Z597 75) 76),(R Z1760 u100 100),Z2688,Z3756⟩,⟨Z924,(R u101 Z1985 101),Z2897,Z3884⟩,⟨(R u21 Z1081 21),Z2217,(R (R Z3179 u58 58) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),Z2329,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z400,Z4159,Z400,Z400⟩,(R u85 Z1493 85),Z2488,Z3578⟩,⟨(R u78 Z718 78),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2767,Z3787⟩,⟨Z969,Z2031,(R u121 Z2937 121),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4093,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1214,Z2366,Z3325⟩,⟨Z469,(R u32 Z1620 32),(R Z2589 u122 122),Z3654⟩,⟨(R u76 Z810 76),(R u101 Z1898 101),Z2803,Z3829⟩,⟨Z1027,(R u57 Z2076 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3982⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4122,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u121 Z1268 121),(R u63 Z2390 63),Z3471⟩,⟨(R u78 Z502 78),(R u36 Z1724 36),Z2643,Z3713⟩,⟨Z896,(R u101 Z1940 101),Z2862,Z3868⟩,⟨(R u85 Z1061 85),(R Z2164 u122 122),(R u63 (R u57 Z3106 57) 63),Z4004⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4141,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1339 u122 122),Z2439,Z3517⟩,⟨(R u76 Z603 76),(R u36 Z1771 36),(R Z2697 u100 100),Z3761⟩,⟨Z929,(R u101 Z1996 101),Z2904,Z3898⟩,⟨(R u85 Z1104 85),Z2255,(R (R Z3184 u58 58) u64 64),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,Z2340,Z3302⟩,⟨Z404,(R u32 Z1511 32),Z2541,Z3613⟩,⟨(R u78 Z723 78),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2776,Z3810⟩,⟨(R Z988 u91 91),Z2047,(R u121 Z2941 121),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4097,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1221,(R u78 Z2370 78),Z3333⟩,⟨(R u78 (R u76 Z486 76) 78),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2594,Z3661⟩,⟨(R u76 Z821 76),(R u37 Z1907 37),Z2813,Z3833⟩,⟨Z1036,(R u121 Z2100 121),Z3084,Z3990⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4127,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1294,Z2409,Z3491⟩,⟨(R u76 (R u75 Z539 75) 76),(R u36 Z1728 36),Z2674,Z3719⟩,⟨Z901,(R u37 Z1959 37),(R (R Z2881 u52 52) u64 64),Z3876⟩,⟨(R u85 Z1066 85),(R Z2169 u122 122),(R u63 (R u57 Z3118 57) 63),Z4008⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4145,(R u78 Z291 78),(R u78 Z291 78)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3525⟩,⟨(R u76 Z617 76),Z1785,(R u37 (R u21 Z2710 21) 37),Z3767⟩,⟨Z936,Z2009,Z2909,Z3904⟩,⟨(R u85 Z1109 85),(R u76 Z2262 76),Z3194,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4085,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1191 32),(R Z2351 u14 14),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u75 (R u65 Z434 65) 75),(R u78 Z1532 78),(R (R Z2563 u52 52) u58 58),Z3617⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),Z2791,Z3820⟩,⟨Z995,Z2057,(R (R u121 Z2945 121) u122 122),(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R Z1230 u96 96),(R u78 Z2374 78),Z3341⟩,⟨(R u78 Z492 78),(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u52 52) u59 59),Z3668⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),(R u63 Z2824 63),Z3858⟩,⟨Z1041,Z2117,Z3096,Z3996⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4131,(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R Z1311 u28 28) u58 58),Z2417,Z3505⟩,⟨(R u76 (R u75 Z547 75) 76),Z1755,Z2680,Z3742⟩,⟨Z908,(R u37 Z1971 37),(R (R Z2885 u52 52) u64 64),Z3880⟩,⟨Z1076,(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z3155 u127 127),Z4012⟩⟩,⟨⟨⟨Z331,Z4150,Z331,Z331⟩,Z1435,Z2470,Z3566⟩,⟨(R Z670 u69 69),Z1811,(R u101 (R u85 Z2736 85) 101),Z3775⟩,⟨(R u27 Z945 27),Z2019,(R u57 Z2924 57),Z3909⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),(R Z3205 u122 122),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
