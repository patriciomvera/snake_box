import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2672323 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115691372719) (lf 130307766132901) (lf 13087703092)) (node (lf 14899429518) (lf 127007486189767) (lf 16040911023) (lf 15772319828)) (node (lf 483375) (lf 16040714383) (lf 17249018081) (lf 483375)) (node (lf 3557187603) (lf 14698569883) (lf 3309923) (lf 3557187603))) (node (node (lf 1368199) (lf 141300197744817) (lf 131407277777095) (lf 123157516910646)) (node (lf 1466531) (lf 13490512069) (lf 679987) (lf 15772450916)) (node (lf 7315267629) (lf 14027432137) (lf 3326231) (lf 7315267629)) (node (lf 30239992635415) (lf 139103322218701) (lf 98965710602256) (lf 30239992635415))) (node (node (lf 13892722831) (lf 1613893) (lf 128108608430249) (lf 16913006656)) (node (lf 125906229502117) (lf 1925339) (lf 16577781943) (lf 125906229502117)) (node (lf 4228243495) (lf 14430134419) (lf 3309867) (lf 4228243495)) (node (lf 12819341499) (lf 123710025162959) (lf 12215148598) (lf 12819341499))) (node (node (lf 14295670931) (lf 954875284611965122) (lf 2056427) (lf 1925315)) (node (lf 100616656707719) (lf 8707854109071898083468) (lf 1153060609606779068) (lf 100616656707719)) (node (lf 11215841098488869093392) (lf 135804653068487) (lf 3211591) (lf 11215841098488869093392)) (node (lf 106115557138605) (lf 123710025212113) (lf 100066832859176) (lf 106115557138605)))) (node (node (node (lf 1204359) (lf 12819292335) (lf 1062975421309026468) (lf 123157382692916)) (node (lf 4362346513) (lf 127008023109831) (lf 17248886961) (lf 126458199326806)) (node (lf 1433773) (lf 53331750395977) (lf 3162371) (lf 1433773)) (node (lf 12282405043) (lf 53332555817045) (lf 3309933) (lf 12282405043))) (node (node (lf 13356032135) (lf 1153027620231151792) (lf 9076870068535266394310) (lf 15772074038)) (node (lf 55528357437477) (lf 745551) (lf 2023635) (lf 16913317990)) (node (lf 7315365933) (lf 14027399313) (lf 3227941) (lf 7315365933)) (node (lf 30239925518358) (lf 1135028616763703500) (lf 109960827043856) (lf 30239925518358))) (node (node (lf 13892968591) (lf 55531042054213) (lf 16712016073) (lf 14228676692)) (node (lf 30239724216359) (lf 6241787981) (lf 16712122600) (lf 30239724216359)) (node (lf 12819243183) (lf 5704925252) (lf 3326257) (lf 12819243183)) (node (lf 1548349) (lf 14967038159) (lf 1335363) (lf 1548349))) (node (node (lf 47832446984199) (lf 47834058006599) (lf 15906676941) (lf 117661166649416)) (node (lf 6715398561535624495238) (lf 7449747535) (lf 8255168575) (lf 6715398561535624495238)) (node (lf 11879702673) (lf 135254360342726) (lf 3162443) (lf 11879702673)) (node (lf 864795044787683500) (lf 1153045214564942032) (lf 109962437656616) (lf 864795044787683500)))) (node (node (node (lf 1597587) (lf 35738356260897) (lf 61029808365607) (lf 15772057652)) (node (lf 1297089473536073744) (lf 8486430125394151096454) (lf 1153052362329948336) (lf 16913186902)) (node (lf 1532079) (lf 12396576851988690042896) (lf 3252619) (lf 1532079)) (node (lf 1482805) (lf 6510321749) (lf 3285391) (lf 1482805))) (node (node (lf 1384593) (lf 565315) (lf 9076870068535266164902) (lf 109964048269376)) (node (lf 29140078338053) (lf 1695949) (lf 2056371) (lf 29140078338053)) (node (lf 11611185293) (lf 6107603027) (lf 3211559) (lf 11611185293)) (node (lf 135252682399922) (lf 53332690001999) (lf 125353990062096) (lf 135252682399922))) (node (node (lf 1204243) (lf 46734412128261) (lf 1925227) (lf 15033983072)) (node (lf 56628540153895) (lf 7315628109) (lf 1007675) (lf 56628540153895)) (node (lf 16040583343) (lf 1761367) (lf 3277117) (lf 16040583343)) (node (lf 35738221977645) (lf 53332690051105) (lf 14362632278) (lf 35738221977645))) (node (node (lf 14698111123) (lf 47833655336967) (lf 139104127590605) (lf 13422649416)) (node (lf 26391030841380) (lf 14027448519) (lf 8188051518) (lf 26391030841380)) (node (lf 11879686289) (lf 6376104027) (lf 3293515) (lf 11879686289)) (node (lf 35738356211759) (lf 6913040483) (lf 125355600674856) (lf 35738356211759)))) (node (node (node (lf 1105927) (lf 35738289143840) (lf 60480052543526) (lf 13087719478)) (node (lf 417827) (lf 4899520580) (lf 1007699) (lf 15772418144)) (node (lf 1053944579064430754) (lf 15101206735) (lf 3350935) (lf 1053944579064430754)) (node (lf 4026966052) (lf 139103322218715) (lf 3187075) (lf 4026966052))) (node (node (lf 109962438246534) (lf 1614019) (lf 128108608659625) (lf 125357211287616)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 1126035161941164210) (lf 88255274414894044026257412)) (node (lf 1433647) (lf 14430150867) (lf 3326247) (lf 1433647)) (node (lf 4228358203) (lf 6376054863) (lf 11274616867) (lf 4228358203))) (node (node (lf 1728659) (lf 117111747322053) (lf 1007723) (lf 15436636262)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 139105067180221) (lf 88858040197222780681601030)) (node (lf 35737416605737) (lf 51682885648406) (lf 3227973) (lf 35737416605737)) (node (lf 11658630518499585720364) (lf 436900847076114464) (lf 1335403) (lf 11658630518499585720364))) (node (node (lf 6241624097) (lf 98530627489893313900199942) (lf 7449927727) (lf 123159530176596)) (node (lf 11879653543) (lf 14966972615) (lf 141304224751809) (lf 11879653543)) (node (lf 7084346957107568115856) (lf 4501428942933745877018) (lf 3211615) (lf 7084346957107568115856)) (node (lf 4228309039) (lf 59380406698052) (lf 16912810024) (lf 4228309039))))) (node (node (node (node (lf 155653) (lf 12953575607) (lf 1062977070778040516) (lf 109963242962996)) (node (lf 14899724442) (lf 127008023060679) (lf 16040714415) (lf 16913170516)) (node (lf 876591) (lf 1712209) (lf 17249018049) (lf 876591)) (node (lf 3959873587) (lf 16846119067) (lf 3342691) (lf 3959873587))) (node (node (lf 1630343) (lf 106115624304816) (lf 128108608413863) (lf 125356540198966)) (node (lf 1859747) (lf 15638012103) (lf 67076786634802) (lf 16913301604)) (node (lf 4094009381) (lf 15101206733) (lf 3277083) (lf 4094009381)) (node (lf 34638307581975) (lf 139103053717709) (lf 100065222246416) (lf 34638307581975))) (node (node (lf 113811198713999) (lf 46734412161093) (lf 16712016101) (lf 13422362691)) (node (lf 810742502202319010) (lf 1053962173398220994) (lf 16577650871) (lf 810742502202319010)) (node (lf 7449468967) (lf 1744981) (lf 3326251) (lf 7449468967)) (node (lf 12685107355) (lf 15101321431) (lf 12886237248) (lf 12685107355))) (node (node (lf 1745077) (lf 1026932878649893058) (lf 1941613) (lf 2064451)) (node (lf 127005875314855) (lf 1695823) (lf 1139548160517701820) (lf 127005875314855)) (node (lf 106114751783081) (lf 1108007568553951430) (lf 3227975) (lf 106114751783081)) (node (lf 139101174472885) (lf 1153045214564942032) (lf 105564391079976) (lf 139101174472885)))) (node (node (node (lf 1335431) (lf 864796144299327662) (lf 1062977070777794724) (lf 125356405981236)) (node (lf 6509830161) (lf 118211393151111) (lf 1153052362330144976) (lf 14362173526)) (node (lf 1532077) (lf 44535388905489) (lf 3187075) (lf 1532077)) (node (lf 12550840499) (lf 6510321755) (lf 3342701) (lf 12550840499))) (node (node (lf 1187975) (lf 140750441922736) (lf 9076870068535266394278) (lf 16912924726)) (node (lf 29139809902597) (lf 876623) (lf 2023603) (lf 2064491)) (node (lf 11879686309) (lf 15101206673) (lf 3309861) (lf 11879686309)) (node (lf 34088551759894) (lf 1826911) (lf 116557896908816) (lf 34088551759894))) (node (node (lf 927837190414786694) (lf 46734143692805) (lf 16712016041) (lf 14362001475)) (node (lf 25841275035655) (lf 7315529805) (lf 17181909224) (lf 25841275035655)) (node (lf 12819226791) (lf 6174711876) (lf 3227955) (lf 12819226791)) (node (lf 35738222026805) (lf 1008928926708973774) (lf 1597603) (lf 35738222026805))) (node (node (lf 1252030384766599174) (lf 56630151028807) (lf 15906676909) (lf 123158724870216)) (node (lf 8486285992611741450374) (lf 6375989319) (lf 7449862207) (lf 8486285992611741450374)) (node (lf 106114751766697) (lf 135254830145734) (lf 3195211) (lf 106114751766697)) (node (lf 1564735) (lf 140752589668560) (lf 116559507521576) (lf 1564735)))) (node (node (node (lf 106663500726406) (lf 35738356162593) (lf 56631493189671) (lf 16912908340)) (node (lf 1335331) (lf 1646665) (lf 1153052362061512880) (lf 125359358771296)) (node (lf 1925295) (lf 12396644407632502292496) (lf 3260675) (lf 1925295)) (node (lf 32988906012708) (lf 6510321741) (lf 3309935) (lf 32988906012708))) (node (node (lf 1646737) (lf 581699) (lf 9076870067985174806694) (lf 116561118134336)) (node (lf 55528894341157) (lf 1679555) (lf 1859795) (lf 55528894341157)) (node (lf 15906218149) (lf 5704933395) (lf 3227943) (lf 15906218149)) (node (lf 135252212596902) (lf 6510338135) (lf 126453501706256) (lf 135252212596902))) (node (node (lf 3422740499) (lf 55531042021381) (lf 893035) (lf 15301640259)) (node (lf 56627600613383) (lf 14027432133) (lf 16980599003) (lf 56627600613383)) (node (lf 1450033) (lf 52232641470487) (lf 3211583) (lf 1450033)) (node (lf 4362575925) (lf 53332689952801) (lf 15033720928) (lf 4362575925))) (node (node (lf 119859250946194) (lf 56629748359175) (lf 139104127590573) (lf 15772221512)) (node (lf 2751774756) (lf 14966989007) (lf 7382745150) (lf 2751774756)) (node (lf 12953460905) (lf 8255152219) (lf 3342667) (lf 12953460905)) (node (lf 4362592311) (lf 106993846205060452603936802) (lf 126455112319016) (lf 4362592311)))) (node (node (node (lf 2617434119) (lf 35738289045536) (lf 56631426072614) (lf 109963377180726)) (node (lf 811043) (lf 5369307206) (lf 1007667) (lf 16913268832)) (node (lf 1417261) (lf 123709085573265) (lf 3211543) (lf 1417261)) (node (lf 12685058213) (lf 139103053766869) (lf 3219847) (lf 12685058213))) (node (node (lf 13691617421) (lf 1630403) (lf 16712016103) (lf 126456722931776)) (node (lf 99517413531813) (lf 1794255) (lf 16712130791) (lf 99517413531813)) (node (lf 3288719399) (lf 14698586323) (lf 3162411) (lf 3288719399)) (node (lf 4094124083) (lf 12913153249393756520526) (lf 11275624488) (lf 4094124083))) (node (node (lf 14161240211) (lf 125907840344261) (lf 1941739) (lf 876611)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 141304224653533) (lf 88859811084653856798556166)) (node (lf 26941055115281) (lf 47834259308566) (lf 3293509) (lf 26941055115281)) (node (lf 106115557187765) (lf 53332622934048) (lf 1925283) (lf 106115557187765))) (node (node (lf 32987496529932) (lf 98531217785703672605851654) (lf 7449731119) (lf 125358553464916)) (node (lf 1044931881915957412) (lf 16040714439) (lf 17249050849) (lf 1044931881915957412)) (node (lf 1466419) (lf 14967087323) (lf 3318163) (lf 1466419)) (node (lf 11732417495893935570990) (lf 59380406698020) (lf 100067638165556) (lf 11732417495893935570990))))) (node (node (node (node (lf 155655) (lf 12953575599) (lf 1062977070778040484) (lf 116560312827956)) (node (lf 14899724430) (lf 118210990497927) (lf 1076488969238724782) (lf 123159664394326)) (node (lf 876603) (lf 53331750412361) (lf 141303956119745) (lf 876603)) (node (lf 3691405331) (lf 9224371956933029675162) (lf 3178861) (lf 3691405331))) (node (node (lf 11208351879) (lf 1153027620231151792) (lf 131407143526567) (lf 126456051843126)) (node (lf 1351717) (lf 1044949476249747652) (lf 2056439) (lf 15435915366)) (node (lf 3020201997) (lf 14027432081) (lf 3211553) (lf 3020201997)) (node (lf 34088551858214) (lf 1008927827197329612) (lf 105562780467216) (lf 34088551858214))) (node (node (lf 11745222791) (lf 55530505183301) (lf 15638241481) (lf 13423370312)) (node (lf 1026915284316102818) (lf 1679437) (lf 2039929) (lf 1026915284316102818)) (node (lf 7449600047) (lf 50583239802948) (lf 3178801) (lf 7449600047)) (node (lf 12819325083) (lf 15101321423) (lf 548899) (lf 12819325083))) (node (node (lf 14228553874) (lf 1026937276696404162) (lf 1639370194860736556) (lf 2064579)) (node (lf 127005875364007) (lf 5436465223) (lf 1153060608667254972) (lf 127005875364007)) (node (lf 11879702697) (lf 122060220809414) (lf 3293511) (lf 11879702697)) (node (lf 139101174472877) (lf 123709958095056) (lf 11274838056) (lf 139101174472877)))) (node (node (node (lf 1597575) (lf 1581121) (lf 1892455) (lf 126455917625396)) (node (lf 6510092321) (lf 127008023044231) (lf 1153052362330144944) (lf 15772336214)) (node (lf 1925293) (lf 53331750395921) (lf 3195139) (lf 1925293)) (node (lf 12550856883) (lf 6241869909) (lf 3211631) (lf 12550856883))) (node (node (lf 1384583) (lf 140750441906352) (lf 8781695141208057757862) (lf 12885450816)) (node (lf 55528894308389) (lf 876635) (lf 2056419) (lf 2064619)) (node (lf 15906250925) (lf 1728595) (lf 3326245) (lf 15906250925)) (node (lf 104465887019174) (lf 53332690034775) (lf 117657408552976) (lf 104465887019174))) (node (node (lf 14026940559) (lf 55530236715013) (lf 15638012073) (lf 14362894422)) (node (lf 56628003282983) (lf 6241755205) (lf 2056315) (lf 56628003282983)) (node (lf 11745419407) (lf 14832804037) (lf 3277107) (lf 11745419407)) (node (lf 4362575931) (lf 1843297) (lf 13423108168) (lf 4362575931))) (node (node (lf 1252047976952643590) (lf 43435608825863) (lf 16980484301) (lf 125357748158536)) (node (lf 1384489) (lf 7449731143) (lf 8188182622) (lf 1384489)) (node (lf 11879686313) (lf 1108007568553951430) (lf 3244363) (lf 11879686313)) (node (lf 35738356244535) (lf 140752589652176) (lf 117659019165736) (lf 35738356244535)))) (node (node (node (lf 4630618117) (lf 35738221944865) (lf 61029808136231) (lf 105565330604086)) (node (lf 303139) (lf 44535120453701) (lf 1153051262549885104) (lf 126458870415456)) (node (lf 1532067) (lf 123709085573321) (lf 3293443) (lf 1532067)) (node (lf 4026966066) (lf 6241820749) (lf 3342703) (lf 4026966066))) (node (node (lf 13490266257) (lf 680003) (lf 15638257893) (lf 117660629778496)) (node (lf 55528894275589) (lf 1794253) (lf 1859763) (lf 55528894275589)) (node (lf 12684992653) (lf 6107619411) (lf 3260711) (lf 12684992653)) (node (lf 135252682399910) (lf 6510338127) (lf 15771762704) (lf 135252682399910))) (node (node (lf 369322658980085779) (lf 97926681079912863791333380) (lf 909419) (lf 15302418532)) (node (lf 56628540203047) (lf 14832771277) (lf 16980598971) (lf 56628540203047)) (node (lf 35737416622121) (lf 52232641372183) (lf 3350935) (lf 35737416622121)) (node (lf 4362575917) (lf 53332555735073) (lf 15302156388) (lf 4362575917))) (node (node (lf 4093911067) (lf 56630687948871) (lf 1957999) (lf 16913072200)) (node (lf 3221561382) (lf 16040730831) (lf 17249050873) (lf 3221561382)) (node (lf 11879653521) (lf 6376087635) (lf 3178833) (lf 11879653521)) (node (lf 4362592303) (lf 15504023779) (lf 11275165736) (lf 4362592303)))) (node (node (node (lf 4764917767) (lf 35738154827808) (lf 60480052314150) (lf 116560447045686)) (node (lf 1351843) (lf 5369307204) (lf 811091) (lf 126459138850916)) (node (lf 3288703013) (lf 14027448465) (lf 3227927) (lf 3288703013)) (node (lf 103366241173668) (lf 123709890928845) (lf 10939924496) (lf 103366241173668))) (node (node (lf 9731956871) (lf 1728707) (lf 15638257865) (lf 12885778496)) (node (lf 125905692598437) (lf 1925327) (lf 16712130743) (lf 125905692598437)) (node (lf 4228259887) (lf 14295916691) (lf 3195179) (lf 4228259887)) (node (lf 4228341811) (lf 123710025195735) (lf 12080021539) (lf 4228341811))) (node (node (lf 1482899) (lf 125908377215173) (lf 1958123) (lf 1925187)) (node (lf 88859811120685952352403462) (lf 13758931085) (lf 1153060609606910172) (lf 88859811120685952352403462)) (node (lf 35737416605713) (lf 51682885550102) (lf 3342661) (lf 35737416605713)) (node (lf 139101174472891) (lf 53332622835744) (lf 2064547) (lf 139101174472891))) (node (node (lf 50581561671706) (lf 98531217821735768159698950) (lf 13503516619794991923246) (lf 126458065109076)) (node (lf 385069) (lf 13893165199) (lf 17249050817) (lf 385069)) (node (lf 3691421747) (lf 14832853147) (lf 3162467) (lf 3691421747)) (node (lf 106115691405495) (lf 55531914428452) (lf 105565196386356) (lf 106115691405495))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819325111) (lf 1044961022799544484) (lf 117659824472116)) (node (lf 122058542629006) (lf 127007083520135) (lf 16040960209) (lf 125358687682646)) (node (lf 10994736881380318609442) (lf 44535523123217) (lf 17248821441) (lf 10994736881380318609442)) (node (lf 92484965266054652776169490) (lf 1810525) (lf 3244397) (lf 92484965266054652776169490))) (node (node (lf 13355835527) (lf 140750441922748) (lf 131407143297191) (lf 12214689846)) (node (lf 29140078370853) (lf 647245) (lf 2023651) (lf 15772467302)) (node (lf 7315234853) (lf 15101206729) (lf 3178789) (lf 7315234853)) (node (lf 34088551858198) (lf 1135030266232520908) (lf 13087408144) (lf 34088551858198))) (node (node (lf 13892706439) (lf 42336097181701) (lf 15638241449) (lf 14227767363)) (node (lf 1368103) (lf 5436448837) (lf 17181909238) (lf 1368103)) (node (lf 11879702695) (lf 6174711890) (lf 3211569) (lf 11879702695)) (node (lf 16845889723) (lf 14967070935) (lf 1597475) (lf 16845889723))) (node (node (lf 47832446984211) (lf 1630279) (lf 16980484325) (lf 116561655005256)) (node (lf 127005875298439) (lf 6376005711) (lf 8255299679) (lf 127005875298439)) (node (lf 12953460911) (lf 135254830145746) (lf 3342663) (lf 12953460911)) (node (lf 139100905971885) (lf 140752589668572) (lf 13087604776) (lf 139100905971885)))) (node (node (node (lf 1335443) (lf 35738356260913) (lf 61029808365639) (lf 12080472116)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 1071986469257216176) (lf 136353804124246)) (node (lf 1433763) (lf 53331750363153) (lf 3227907) (lf 1433763)) (node (lf 12282388627) (lf 53332555767885) (lf 3244399) (lf 12282388627))) (node (node (lf 1646727) (lf 1597507) (lf 9076843046387410583718) (lf 13087801408)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 2056403) (lf 55528088969221)) (node (lf 12684992677) (lf 5839167571) (lf 3162407) (lf 12684992677)) (node (lf 1107989974220161190) (lf 6510338139) (lf 123154966773776) (lf 1107989974220161190))) (node (node (lf 936845489248256140) (lf 55531042086981) (lf 9150634525732254580904) (lf 15033172035)) (node (lf 30239321546759) (lf 7315497029) (lf 1007707) (lf 30239321546759)) (node (lf 16040452263) (lf 120960574963908) (lf 3309875) (lf 16040452263)) (node (lf 4094124085) (lf 53332690051153) (lf 14228414548) (lf 4094124085))) (node (node (lf 1270064576834265106) (lf 56630687899719) (lf 16980484269) (lf 126457259802696)) (node (lf 26940786663461) (lf 7449862223) (lf 8188182590) (lf 26940786663461)) (node (lf 12953460909) (lf 1794139) (lf 3260747) (lf 12953460909)) (node (lf 4362592315) (lf 1859683) (lf 123156577386536) (lf 4362592315)))) (node (node (node (lf 4630814725) (lf 35738289143856) (lf 60480052543558) (lf 12214362166)) (node (lf 319523) (lf 43985364631620) (lf 1007715) (lf 15033262176)) (node (lf 1925307) (lf 14027448521) (lf 3326211) (lf 1925307)) (node (lf 3557179428) (lf 123709890978005) (lf 3252619) (lf 3557179428))) (node (node (lf 1646761) (lf 811075) (lf 128108608659657) (lf 123158187999296)) (node (lf 88255274378863047984037892) (lf 1925325) (lf 1728691) (lf 88255274378863047984037892)) (node (lf 15906349229) (lf 5839151123) (lf 3309863) (lf 15906349229)) (node (lf 1107989974220161190) (lf 6376087639) (lf 16912613392) (lf 1107989974220161190))) (node (node (lf 1269907) (lf 97926681115943859833552900) (lf 876643) (lf 15435874371)) (node (lf 56628540137479) (lf 15906513101) (lf 16846119099) (lf 56628540137479)) (node (lf 35737416622097) (lf 51682885648454) (lf 3178821) (lf 35737416622097)) (node (lf 4094074925) (lf 53332622934096) (lf 15436374118) (lf 4094074925))) (node (node (lf 6241624091) (lf 56630687883271) (lf 7449927759) (lf 117661971955796)) (node (lf 3221561380) (lf 14027448463) (lf 141304224751841) (lf 3221561380)) (node (lf 12953460881) (lf 8255135771) (lf 3211601) (lf 12953460881)) (node (lf 4228341815) (lf 1876069) (lf 15771959336) (lf 4228341815)))) (node (node (node (lf 4765048839) (lf 106115691421873) (lf 135805726957799) (lf 117659958689846)) (node (lf 1368227) (lf 114912455614661) (lf 811059) (lf 15301697636)) (node (lf 4094042157) (lf 123709085556937) (lf 3277079) (lf 4094042157)) (node (lf 1499191) (lf 139103322218709) (lf 92368640737296) (lf 1499191))) (node (node (lf 11745239183) (lf 1859779) (lf 15638257833) (lf 15772155968)) (node (lf 125906229469349) (lf 1794243) (lf 16577781975) (lf 125906229469349)) (node (lf 7449485359) (lf 14698602707) (lf 3244331) (lf 7449485359)) (node (lf 8254873627) (lf 15101321435) (lf 12080930868) (lf 8254873627))) (node (node (lf 1745043) (lf 125908377247941) (lf 1925347) (lf 1597547)) (node (lf 100617059377319) (lf 15906611405) (lf 1153060609606910140) (lf 100617059377319)) (node (lf 35737416572945) (lf 122609976631495) (lf 3162439) (lf 35737416572945)) (node (lf 139100906021045) (lf 53332488618016) (lf 98967321215016) (lf 139100906021045))) (node (node (lf 12751945870) (lf 118211393167559) (lf 16040911055) (lf 14227955796)) (node (lf 483373) (lf 16040845519) (lf 141304224555201) (lf 483373)) (node (lf 3959857203) (lf 14967070875) (lf 3195235) (lf 3959857203)) (node (lf 12953575611) (lf 59380406452260) (lf 12080144436) (lf 12953575611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd5a357c26f06ad 0x6d2358c2750762 0x6c20d6c1ad0956 0xcbc1ac41b58312) (w 0x1ad624c84f08d67 0x1ade20d849f0351 0x41c0fc80c90349 0x1444293853f016e)) (q (w 0x1c284850f0a16 0x12ac25a842a8d73 0xd3c23382628d77 0x1af619d84d309ba) (w 0x69a35fc49b034d 0xcbc1a346c182fa 0xd94254836a8d87 0xdae1e0827f06cb))) (q (q (w 0x1b160c7818d00e5 0x182a29ac5910a69 0x19ea363c61308ce 0x1372364c68308ce) (w 0x81408c46cb894a 0xfc420b41ff83fe 0x1b3e19783568d9b 0xff2368c59b0ad5)) (q (w 0x119c20146d3893a 0x12fc071842e8dab 0xa0c21746d78506 0xddc0df806e8db3) (w 0xdde26181b0837f 0xd9a36dc28306d1 0x126427646dd8786 0x9641a746df86ae)))) (q (q (q (w 0x1b86197834884b3 0x13c2371c28506c9 0x146c03546e583e6 0x112622484ca8dcf) (w 0x462374c51b00d9 0x5f40cb46eb82d6 0x1bbe0b9822c8ddb 0x13b2378c32707d9)) (q (w 0x18c2ef46f38936 0x180a37bc5eb0deb 0x1bee33386f980c6 0x1bf62fd80630c39) (w 0x15c237fc46709c9 0x41c15785410af6 0x8960b982248e03 0x1382381c1eb0361))) (q (q (w 0x14642a1470583c6 0x1ad41ab4543820e 0x1c2607081ac8e0f 0x127c1fe470b8406) (w 0x14762cb851c8e1b 0x462290c5190a41 0xa141b4470f8256 0x1c4e0c780128e23)) (q (w 0xd9238ac46309c9 0x133c27847178786 0x1c6e233848a8e33 0x1c7625484b70365) (w 0xe1238fc49b09e1 0x15c03f472189a6 0x1c961d083e28e47 0x41a393c4a10691))))) (q (q (q (q (w 0xbec24245418a82 0xa1c38981b28e53 0xb0a389c0e30982 0xfb417c837b05b2) (w 0x11d4279472b87d6 0x1cbe35a83588e5b 0x1704398c4c30365 0x662399c09f0142)) (q (w 0x7cc10c4735815a 0x1ce60be81948e6f 0x5f439dc1f30349 0x1cfe05681928e7b) (w 0xd5a3a0c25d080d 0x12840ca47438766 0x1d1e24d86e48e8b 0x1d2e1d987498e76))) (q (q (w 0x143a3a6c1d30439 0x1d3e003853f0b2e 0x1d460ef81e70231 0x64a3a9c01701e5) (w 0x165c2b6475582fa 0x1d661c883de8eaf 0x6923adc4710805 0x5f40d2475d893e)) (q (w 0x1d86046821a8ebf 0x145a3b1c0ad07f9 0x12741fc45178a32 0x4bc08c4519868a) (w 0x135c0c684b88ecb 0x90420144d7867e 0x2341ed4767868a 0x3c23b5c3b30ed3)))) (q (q (q (w 0x63408c476d815a 0x1dc626984b88edf 0x18c23b9c391068d 0xd123bac6390492) (w 0x143c00347778492 0x12841a3450f8a22 0x92414c4511832e 0x180c124860a8ef3)) (q (w 0x1df62a185948ef7 0x1dfe31182490c35 0x27c072876f0361 0x1e060c4819c8edf) (w 0x41a3c1c1890c21 0x14fc083474f8e9e 0x15b62b682ae8a7f 0xa5a0edc1db0231))) (q (q (w 0xe441eb47858492 0x1e2623984048f0f 0xf6a3c5c1d30e69 0xe3c1a2478d8722) (w 0x142c28480068f1f 0x142e1c886c28a13 0x1df23c8c3b307b5 0x13c40a2847d03de)) (q (w 0x15c039477d89da 0x1e5605680f28f27 0x17b23cbc3ab06cd 0x63c25c47998766) (w 0xe443b5433d867a 0x1e7602b80808f37 0x15e23cfc33906cd 0x12a2bcc2af0da2)))))) (q (q (q (q (q (w 0x57c10e404b829a 0x76e0f081da8da3 0xf920f0c49d0e85 0xb6c20247a18786) (w 0x127c1fd47a3880e 0x6723d3c1970f4b 0x129425584df0802 0x672200c4cb098e)) (q (w 0x4b426f84b10256 0x1ea61e08362825b 0x1eae19f83bd06c5 0x1eb6261834106d1) (w 0x76e0f186ad03b5 0x6723d7c7750691 0x62e085818b018a 0x1c023d8c0290365))) (q (q (w 0x106a3d9c47708f2 0xfd421547b5893a 0x1ee60a580ea8f6f 0x1eee25b871d0362) (w 0x6cc0d887b10f71 0x125c20b47b986d2 0xe8418f83ec8f7b 0x8b40b781fe863f)) (q (w 0xf0c1f547bf844e 0x1ee639987b88f83 0x1f0e18c83c107d5 0x108e1b484230365) (w 0x7f4100816f0231 0x6ba3e2c227045a 0x9bc1ae47c781ca 0x1f2e23384de8f93)))) (q (q (q (w 0xd6a3e6c4df0d59 0x52438747cf84de 0x1f46011842e8e1f 0x10ca3e9c4b50339) (w 0xb5c1f647d5897e 0x145e28b80068faf 0x12423ecc3bd06c9 0x1f6e0b3822b02a2)) (q (w 0xfd421a84bf085d 0x6d40a581b28fbb 0x135408c814b8312 0xfc420c47df894a) (w 0x1f8e26087c68fc3 0x6b23f2c4c10369 0x9bc31d47e783d6 0x6b40a680848fd3))) (q (q (w 0x51c0d647eb8412 0x1fbe1f8841a8fdb 0x133427147f184de 0x1fd6137841c8fe7) (w 0x1cca3fbc1ff0455 0x77408c47f9833e 0x1fb411547fb83ca 0x80c0d647ed8402)) (q (w 0xabc3ab85588ffb 0x12b4204475784aa 0x1a8a400c4dd0fff 0x12a401c6750492) (w 0x1174242404b804a 0xa4611d8290890b 0x982147c23b051d 0x8e413142618472))))) (q (q (q (q (w 0x99611c826484c7 0x3aa074c09f01d1 0x27406240eb813e 0x30e04e80c2818b) (w 0x1c3a394c45d0e51 0x1404224470f813a 0x119622984648893 0x37206cc09701b1)) (q (w 0x25c06d40dd812e 0x61e04c818681b7 0x95212bc23104ad 0x8cc13c42558462) (w 0x9f6119827c84f3 0x11f213dc23304f5 0x115c1f9447d88aa 0x2de04a80b687e7))) (q (q (w 0x4b205cc0950171 0x8e4395412d83ce 0x1dbe260876e8e57 0x1eea0c5c1150315) (w 0xafc35e47bb8952 0x1c4e11d87128d7b 0x1ee23d9c4550f65 0x25435c47b9833e)) (q (w 0x145628a80068d73 0x1a286c50d000d 0x14ec08340078a26 0x41e29e81068a27) (w 0x61a29dc54b030d 0x153c0c3453d8a9a 0x152e2b482ae830f 0xaba2a6c56b055d)))) (q (q (q (w 0x15c4157454f8ade 0xabe2b982ae8ad3 0xfca2b5c58307e5 0x16041f9456f8afe) (w 0xfce2be83f28ae3 0x157a297c5990a5d 0x1664289455f8b32 0x152e2cc854a8a27)) (q (w 0x14321f9c59907e5 0x166c083450d8b36 0x15362cd854c820f 0x14a22b7c59b0add) (w 0x165c29945298b2e 0x15662cb85588a67 0x14ea2b1c5970ac5 0x1644003453b8b2e))) (q (q (w 0x153e2c8854e800f 0x15922adc57b0ab5 0x15ec28a45658af6 0x15a62bd85688a2b) (w 0x14e2296c5550a59 0x15542a445398aaa 0x155633080128a93 0x4a15cc2b90025)) (q (w 0x8e4009423d847a 0x15ce2e380128473 0x4a2bdc65f0025 0x8ec009422f845e) (w 0x8fe11f80128477 0x4a159c2b30025 0x179c00942bf857e 0x15fe32a80128afb))))))) (q (q (q (q (q (q (w 0x4a2c0c6450025 0x18bc00945838c92 0x165e33280128b23 0x4a2ccc64d0025) (w 0x1964009459b8c32 0x179e32880128b8f 0x4a300c6010025 0x4416140138b4e)) (q (w 0x169e2e582c28023 0x169a006c00d0585 0x176c2aa42c38bb6 0x24e04985728aab) (w 0x8ba2b9c5d90af5 0x28c11f422f8b92 0x15ae04d856a847f 0xfca2b8c09b0ae1))) (q (q (w 0x26c2b743f38136 0x15be2dd857c8137 0x16022bdc5d50afd 0x173c2c1457d8b9a) (w 0x16062e185908aff 0x16622c1c5dd0b2d 0x17042cd45918ba2 0x16662eb85c68b2f)) (q (w 0x18022cdc5d30bcd 0x167400945a78b7e 0x16763b781ac8027 0x1ee215ac2b50d79) (w 0x2b43d345c78986 0x2b438681928b97 0x6040bf874e8bb7 0x179e0cc81950156)))) (q (q (q (w 0x38c300c4c1085d 0x13540b681e88c33 0x119c27284dd092a 0x17c2b7462f888e) (w 0x180c137860c8c8b 0x193618c83e28c93 0x8aa328c0e30855 0x840d946558402)) (q (w 0x11d427746598986 0x12b426684330cbf 0x5240c581188cc3 0x5261168227025a) (w 0x1d3a0c5c7270329 0x522332c0cd01a6 0x4cc062414983c6 0x139427084b1033a))) (q (q (w 0x29406380f08d7b 0x1d3e1d787188e4f 0x1f823b7c4af06d1 0x6140d347a781a2) (w 0x62410181b08f73 0xd12403c4c3100b 0xebc1ed48098712 0x69a406c3891017)) (q (w 0x1354270480f8942 0x204e020804e9023 0x312405c38b1015 0xb7401d48158256) (w 0x13341d584f085bb 0x34420d481786ce 0x96240dc3f11033 0x442c0481d8746))))) (q (q (q (q (w 0x126c0d2481f801a 0x208e06781a89043 0x88a412c387068d 0xf241b248278406) (w 0x4f409f84ee9053 0x8d411883449057 0x4f409f84f2905b 0x116422a84ee905f)) (q (w 0x152c2c284649063 0x20d6090883388a6 0x4f409d88211055 0x151628985449043) (w 0xc442bac54b0ae9 0x20de09084648623 0x106a41cc47d09dd 0x254079483b893e))) (q (q (w 0x7420d4097812e 0x20fe1f883fa907b 0x210617582ef082d 0xfe241ec01b1079) (w 0xc142b6484387e2 0x211e0f18780908b 0x212631584fd0c29 0x212e16682d107fd)) (q (w 0x18b633184fd0c59 0x20d2426c46f03fd 0x150c2c5483585a2 0x13b22c5c453106e) (w 0x13c241bc45908aa 0x21460f7884f89a2 0x20f2168c2d107f1 0xba4276485387e2)))) (q (q (q (w 0x215e1da83dd10ab 0x15ea42cc46f0189 0xd1242dc011001a 0xce436d485d858e) (w 0x218626181b490bf 0x76e0f185dd03b5 0x8e2431c1eb09e1 0xeac1b24865813a)) (q (w 0x207e31f881e90cf 0x21a616382cb0a31 0x168a435c26710cd 0x5c4248486d82ee) (w 0x114c22b83f890df 0x21ce26884ee90e3 0x6da437c47510dd 0x4411d4875818e))) (q (q (w 0x16562ca847c90ef 0x2136114884d0929 0x21e60aa81590a81 0x21ee24080e50855) (w 0x1a34008800d0b21 0x21fe261836690fb 0x1c02388c4c30e21 0x1354271488190a2)) (q (w 0x1d1e3a381a69107 0x8a2442c3f107f9 0xca4426488782ee 0xfea426c4fd02ee) (w 0x135426f48898242 0x1d4423784de9117 0x34432488d8232 0x22460068596911f)))))) (q (q (q (q (q (w 0x224e1da83af0ad1 0x22561da83af0ad9 0x207a404c3311011 0x46244bc3c70792) (w 0x67244cc16f02ce 0x21da44dc0a1013a 0xd9243bc27f050a 0x7cc3a3489d8506)) (q (w 0x10a40a780e88e8f 0x1ccc3dd414f885e 0xd0411e47bb833e 0x5a401f804e913f) (w 0x1f1e10487c69143 0x12ac26f88590339 0x20b432344ab894a 0x228e29980da90b3))) (q (q (w 0xf72452c2db04c5 0x7c13c48419082 0x15162a28160914f 0x105a454c0d70351) (w 0x2104455c2e905ca 0x8c414b86429083 0xbec14848ad8466 0x147c03544218842)) (q (w 0x1a406d48af800e 0xee01d804e9163 0xfaa459c08d0f19 0x131a18ac3c5062a) (w 0xbc2b744f789ee 0x13ec26e48b580ba 0x13de25e84f6916f 0xe245cc46709b9)))) (q (q (q (w 0x89a01cc0650012 0x22ee10187ed0ff6 0x12523e8c0210fa1 0x13f445d48bd88d2) (w 0x22fe27c84c69177 0xda2460c4f5098d 0xbc11e48c38e3a 0xd9c17c8290918b)) (q (w 0x23261a088c786d2 0x1426284855704a9 0x5360a684c101d5 0x138a465c2ed04f5) (w 0x1ed435748cd88e6 0x11ac06084048f6b 0x23461fa8404919f 0x20ca469c33906d1))) (q (q (w 0x14a42b648d5824e 0x236619c834e91af 0x21a46dc24907f9 0x9741a7408780e6) (w 0x1e040fe870e91bb 0x23861cf84e491bf 0xfaa471c2490695 0x9441a548e5864e)) (q (w 0xdc41ba834691cf 0x23a60f981a686eb 0x23ae11882330531 0x191c11882350691) (w 0x23be19383e291db 0x2166323839110b1 0x74c478c08d0e6d 0x138c0e4873691e7))))) (q (q (q (q (w 0x13ec19583e88e6f 0xa06140842891eb 0x1d0a47bc0490109 0xd6a47cc2350466) (w 0xa5a47dc2350466 0xe1c41648fd8606 0x191c1cf8662905b 0xbdc042482d905a)) (q (w 0x12fc1b448ff87d6 0x8dc11887629203 0x241609980c29207 0x206236dc4bf0db5) (w 0x23da483c2370466 0x79426f48f7878a 0x8d426684a29213 0xc6c1f5490b846e))) (q (q (w 0xd9c17c8368921b 0x1e461c3879085f3 0x17922a3c54702c1 0x86a32bc657120e) (w 0x5f4251490782be 0x24461c88776921f 0x22b2145c28b06c9 0x119c20248ad8606)) (q (w 0x245613084069227 0x1d2a221c4430995 0x74c0ca491781a2 0x246e19c881c9233) (w 0xe0e26a838300e5 0x243e11b8235121d 0xf9a48ec0890435 0x12bc1b3491f89fe)))) (q (q (q (w 0x1f5c2724921894a 0x248e0e987388faf 0x1252492c0890431 0x13ec331492782e6) (w 0xc9c456492987da 0x23ac32148ad9252 0x10d422386569253 0x20b641688ac8caf)) (q (w 0xfaa445c4671115 0xfd420348ad878a 0x24b627f87049257 0x10c2497c1f3042d) (w 0x23a2498c4bf0506 0x7ac04148e982fa 0x24d61a086da9267 0x151632d85c50a89))) (q (q (w 0xc5c222825d0549 0x29420545c584fe 0x18c2ff86ed0cae 0x120c24646578c2e) (w 0x119c1a686568cb7 0x17fc02e822e8caf 0xbc01b85e51206 0x195c32988eb0c86)) (q (w 0x23ae04682188caf 0x191a32bc6570cc5 0x8d41c38657068a 0x3a421546578462) (w 0x8dc11883f8926f 0x4742a2493988c6 0x24ee0e487388a8b 0x242c32b84e30c2e)))))))) (q (q (q (q (q (q (q (w 0x24e430b866302fa 0x17fc03188589273 0x20b432786531272 0x23b603188ec90b3) (w 0x85c09d80ef0a89 0x1cdc0f9873d011e 0x13440e4862d0326 0x243c48584e309ba)) (q (w 0x193c47685ff02fa 0x119c32b8617105a 0x23622a2c66310b2 0xf1c1b3461784ba) (w 0x7ac0db4657867e 0x20b619f83668e6f 0x100a42cc18f0365 0x23662598407120a))) (q (q (w 0x17c117802f1251 0x8c411a83490c8e 0x241627d86fe91db 0x6b2485c4c3036d) (w 0xe7c1a7490f90c6 0x24e607181b29253 0x130c01080231185 0x24f6261879e9187)) (q (w 0x1a0400680110afd 0x250602e857e927f 0xd941b3828d113d 0x58c375489f897e) (w 0x1bae26081ae82c7 0xa3a4a1c32f06b5 0x2516215842d097e 0x1c0242fc4bf10bd)))) (q (q (q (w 0x3624a3c1f703f2 0x252620b841b0286 0x4624a5c3f50c31 0x8241038751119a) (w 0x7160e28072919b 0x2024a6c04b0359 0x5c45741c5838a 0x6540cc817d0302)) (q (w 0x252e21c894a915f 0x2da12cc39d04b1 0x145429480691046 0xd6a4a7c5410a7e) (w 0x254603481a9003e 0x1cbe0f983b30e5d 0x24e24a9c4c311a5 0x25c2dc49398982))) (q (q (w 0x16e626087c6812f 0x24e02e802d0125 0x1eda3e3c2090359 0x158c2c747b781ca) (w 0x24e049809692ab 0x98204bc1c909c5 0xcc4251495785b6 0x10ac17d828e92b3)) (q (w 0x12ec21d84c892b7 0x12ee0e487148877 0x16f404a8099032d 0xbcc1f640938126) (w 0xb9424c8742812b 0x13043db409990ae 0x16f618183dc8993 0x1b5a3dbc1d30331))))) (q (q (q (q (w 0xc8c24a46d787ea 0xe843eb495d88da 0x257e19583ea8faf 0x15c24b0c1c90459) (w 0x8dc2b54571846e 0xfce11b83f28ad7 0x250204dc2370135 0x10e436b423780c6)) (q (w 0xad61cd82b48daf 0x108a330c4a50cc1 0x129c21844238982 0xb24434442d885a) (w 0x21a605686ec8863 0x25061c4838f055d 0x223a3b1c3f10ec5 0x344079488f8022))) (q (q (w 0x25962b584a292c7 0x14224b3c0b5032d 0x5c424a45098126 0xb6c272496988de) (w 0x25b616c826092d7 0x6ee0dc81bb0349 0x4fc09e875d0831 0x25be13784168ebb)) (q (w 0x1a8442d497187e2 0x11bc0f384e490b7 0x19c0c281a892e7 0x25de08e80b892eb) (w 0xff41fc812708c9 0x2541f34979893a 0x69400d806c812b 0xa41b2497b834e)))) (q (q (q (w 0x25fe011836492fb 0x1eaa4c0c3c106cd 0x13b24c1c4bf0506 0x13ba4c2c4cf076e) (w 0x159c13d49878d7e 0x209641283e49313 0x24c1db83b90e01 0xf7416483da9317)) (q (w 0x1df6049877c931b 0x179a3d9c0930f65 0x24c33245e78126 0x1e04980068ccb) (w 0x145a286c0930a19 0x24c28745178126 0x145604985148a1f 0x150a2a0c0930a81))) (q (q (w 0x24c29f45438126 0x144e04985128a7f 0x2202083c093020d 0x24c38048818126) (w 0x21e604988788e03 0x251a2c5c0930b15 0x24c45749478126 0x24e049894e915f)) (q (w 0x9c423e850f0b1d 0x163e357874305da 0x253e188815d0e01 0x10aa4c7c6bb0365) (w 0x26461fa80e30872 0x264e34380ad0bd9 0x265633a830f0b6d 0x265e099812b091d)))))) (q (q (q (q (q (w 0x266629f853301b1 0x13ca4cdc3b909e5 0x342cd499d8766 0xaba4cfc6990022) (w 0x7b443c49a18a2e 0x21fa4d1c219043a 0xb644b543418682 0x25ae056819685b3)) (q (w 0x1ca4d2c4b109b9 0x6c202dc05b0702 0xd921c0c4b70952 0xd22254c89f0522) (w 0x9a41ab49a78492 0x143437349a98772 0x42408881e88dcf 0x26b605981929357))) (q (q (w 0xf924d7c13f08f9 0x268216bc2df05ae 0x12f446042df8486 0x23060718432897b) (w 0x137a4d8c0e90865 0x1ab44d9c45b08c2 0x87e10f8221136b 0xa3a110c4c11321)) (q (w 0x130432849918046 0x26de05680f68ca3 0x26e621580290851 0x117407387b10865) (w 0x158c13d49bb88be 0x3443f849bd8ada 0x5f406881a4937f 0x270e03489a09383)))) (q (q (q (w 0x3444e2c1ad0c51 0x87c0a980f5018e 0x13f4356421f8bee 0x272602f8554938f) (w 0x87a4e5c0d101e9 0x145c4c4421f82e6 0x44c0ed89b29313 0x26dc42d49cd8d5a)) (q (w 0xb0415e82b7086a 0x2b420286a0936f 0x117c22d80f7014a 0x27460618404939f) (w 0x274e22f845b021a 0x54c0b989cf0bed 0x1a9c0a989b6939f 0x13a4251421f843e))) (q (q (w 0x273c10f85f693ab 0x273e0338358843f 0x155210fc173043d 0x9c04349d780ba) (w 0x9404349d98012 0xea41f349db8012 0x87c03186108753 0x277e1d284e293bb)) (q (w 0x118435689cd09fe 0x278622d82c1056e 0x76c10f861113ba 0x87e10f86110226) (w 0x117c230832d0971 0x122c27d86ac93bb 0x117422d848b8656 0x44c086821f02f2))))) (q (q (q (q (w 0x3a41e589da93c7 0x10b426084bf0416 0xaf408b845d0852 0x44c4f1845f0582) (w 0xb044ec49db843e 0x276608981170416 0x25124f2c0570475 0xf2c06389d90066)) (q (w 0xaf422e83510e96 0x278c34c845f0582 0x276c31f810d02f2 0x1d2e10f81130c52) (w 0x1a3425f828d126d 0x117c089845d0e96 0x54c07a474b93b6 0x130421580c70bee))) (q (q (w 0x1d2e22e845f0e96 0x26d249bc1c90439 0x18c34049458392 0xa6405682490c22) (w 0x99c35085f701ee 0x1a024dac67302a6 0x6244ee8063134e 0x31c07880ad0c22)) (q (w 0x117426089b50866 0x19cc2fb815308be 0x1d2c21a86a1087a 0x27660a9892e936b) (w 0x87c4da86290c7e 0x1d2e3a58489128a 0x251622d846109b9 0x194622f845d0ca1)))) (q (q (q (w 0x20a4dac71f0349 0x45c089820b0f26 0x1e4e10f819f0582 0x18424edc1d3042d) (w 0xce449449dd83a6 0x1c7638e836693c7 0x1e4c31484c101c6 0x276c30849e78e96)) (q (w 0x276e0d6818903d6 0x10f44f3828f1376 0x130407186510866 0xaf422e87930c52) (w 0x87c31f815308be 0xeac48747938e96 0x1b94314490f8f26 0x18fc1ab8499121e))) (q (q (w 0x1e4c13383ab043e 0x243e146868d0052 0x1c1e31481f30e0d 0x18fa4ddc43f0e95) (w 0x1e4c1d5821f0e92 0x117422f842b018e 0x108a4f3c9bb097e 0x18a4071865113b6)) (q (w 0x243c147835f13ce 0x87c31f8153057a 0x23021afc7930e96 0x108e22f845d0982) (w 0x230622e89bb0859 0x18a446080c70e91 0x1d2c10f863f0846 0x1a323a4c7930756))))))) (q (q (q (q (q (q (w 0x10f414186510e0e 0xeac3a4826706be 0x87c31f874b0f26 0x19460ba85b486bf) (w 0x86c0ba80890b69 0x87c31f815303e6 0x18fc0a9891c8e0f 0x18a43f38651043e)) (q (w 0x24bc4e246518e0e 0x6aa383c21703d6 0x6240d9474986aa 0x48c09483fa8e97) (w 0x230635a86ae8f27 0x27123b6c0d10ed9 0x20ec39d490f83d6 0x122c34c483b81a2))) (q (q (w 0x4340bc845b08ba 0x122e10f86510226 0x5e23cdc79b0d01 0x1944089810d0066) (w 0x1e0c485410d843e 0x5e610d81eb0e9a 0x5e23c1c18913b9 0x5e610f863f02a6)) (q (w 0x274c0c980ad0d41 0x242c0bd81890c22 0x24762fb81eb0422 0x6cc10f87830c7d) (w 0x130c0bc891d042e 0x87c31f865102a6 0x1ba628686e882f3 0x17dc0bc89cb0c51)))) (q (q (q (w 0x54c328835f0d4e 0x1e0e05580f682f3 0x1abc41d890f0d69 0x5e434683b304de) (w 0x18fc245810d0ce6 0x17dc1af86a7043e 0x9bc3da410d8ca2 0x122e294853e82f3)) (q (w 0x20ea294c7e70d69 0x5ec0ce465184ce 0x21ac4da47b5814a 0x1c76261871c90d7) (w 0x26d23e6c1c90f99 0x3440f9883b0e92 0x18fc0a987068e93 0x118424487cd043e))) (q (q (w 0x3aa086c10d08b6 0xda207cc02101f2 0x3e4086421f8052 0xa4207cc35f0226) (w 0x1974419410d8052 0x122627186ac86bf 0x662265c4f50995 0xac2aa4707814a)) (q (w 0x72410b47cd80ba 0x1fd606887f4921f 0x13b248ec0270521 0xd5a4ddc3b508ee) (w 0x27161378335076e 0x106a289c5130b09 0x56407b45858cca 0x15d418949d38152))))) (q (q (q (q (w 0x2bc12983fc8aeb 0x34c13b87ee815f 0x276e0f7887281a7 0x277629f80cf0a1d) (w 0x108e35382670845 0x6b24a2c39f1289 0xb1c38049e781c6 0x27ae1c783de93d3)) (q (w 0x8624f6c1070a61 0xbac14b49ef83d6 0x27b406d49f185ce 0x7d40f7854093db) (w 0x27d6101822a93e7 0xcac1f0804b0109 0x6b427d88b70922 0xaf422e846103d6))) (q (q (w 0x16d2025c0f908b6 0x26cc19581c9124a 0x116c22e84fb0922 0x18fc02589f781f2) (w 0x1ab427f89cc8097 0x18a40f989f693f3 0x27e431f86ad0096 0x27de03980808097)) (q (w 0x3d24a1c8531285 0x163423e89af0286 0x27e632e84510a9a 0x26dc14d826f0d4d) (w 0xcac33985b502be 0x12342488303064e 0x3e422d845d09f6 0x1fc420a8298936f)))) (q (q (q (w 0x1a9c1f8824912de 0x1a0421f86a10ce6 0x25142fb8447064e 0x13ec4db848d0922) (w 0x184407c845b08ba 0x1a6431f86ad0096 0x155402c86dc928b 0x18a22aac4c31186)) (q (w 0x251434685551246 0x1a6402586110c7e 0x66405385e68aab 0x26de17682ae928b) (w 0x27ee27f80f913e9 0x12c4fec7390c21 0x12c0e484de8097 0x118427f89fb0c52))) (q (q (w 0x1a642aa86ad08b6 0x36629c80d88097 0x64a2aac0c70839 0x23c2da4699823a) (w 0x12c181832907ba 0x12c031879a93f7 0x1ab427e89cc8f37 0x123a3cdc79b0c7e)) (q (w 0x8440cc49cd93f6 0x8740ac858a8423 0x21440fa821103a6 0x1d8c056883f059e) (w 0x10f435384450d42 0x3e41d989fb091e 0x846025845b08ba 0x1ac40c981d106bd)))))) (q (q (q (q (q (w 0x84435a871f0e9e 0x2b43b1883f059e 0x10f422286a70d42 0x116c22e89fb091e) (w 0x84602583b301f2 0x1df21afc08d0095 0x1c0426783350d5e 0xc140e9821d02b2)) (q (w 0x7d41af83dd131a 0xecc428865d08a2 0x17dc10886730096 0x1a82358c79b0c22) (w 0x10cc21a80c70f2a 0x99c35384c10852 0x117435a87430d5e 0x1ac402583b308be))) (q (q (w 0x1e6c30882110ce6 0x57c3a644338bee 0xc24123829c88bf 0xbb433989f90b1e) (w 0x13cc3a787430422 0x7cc03380c90d6a 0x18a43a487470e7a 0xecc32e85f70866)) (q (w 0x8463cd86110096 0x2732123c4970831 0x3e422d845d089a 0x31c0bc86a68867) (w 0x108a226c1ad13ce 0x7ac35a87430d5e 0xecc2198673089a 0x2c40c944238096)))) (q (q (q (w 0x14c4083850d03a2 0x1d0c0a1841501b6 0x19c03486b509e6 0x5f43a3873d03e6) (w 0xecc428865d08a2 0x108c31440b18096 0x184410880ed0162 0x1b140d840b18f36)) (q (w 0x6b401280eb0982 0x44c10180850106 0x2ac04942118582 0x7244e382288847) (w 0x184407c81eb0e72 0x10ce058863f0f36 0x2ac350884b07ad 0x27e42c784350612))) (q (q (w 0xbb4216843d0ce6 0x1d0c353806704ce 0x27040d380c70192 0x1d7c35a84f30e9e) (w 0x844314817d0866 0xf341e5865d08ba 0xecc1a882c1057a 0x18fc3cd86110096)) (q (w 0x8aa1e5c5f70162 0x271c2484433938e 0x3e40f58432889b 0x1a9c21f848c8867) (w 0x1ad435686af09fa 0x117401b86730866 0x12c1d980f908b6 0x2c6058863f0796))))) (q (q (q (q (w 0x7ac1e5c35f0431 0x2c434684c3036a 0x11460bd81948867 0x2c434684c30362) (w 0x18fc0f584330c22 0xf2a219c63f0796 0x18fc219862903e6 0x3be07781928797)) (q (w 0x1842219c2170ebe 0x130c43081b108a2 0x12a228c0b10d1a 0xc0c226458f8116) (w 0x116c22e858f07ba 0x88a226c04b01f2 0x27f407c811303b6 0xf2c0f584510c52))) (q (q (w 0x11343e685b481f3 0x1c7c0ca43cb8796 0xf2c30880f9089b 0x1a041af878c81f3) (w 0xd7e308804b00c6 0x27021e5c3870ed1 0x74c07c445183e6 0x12221afc63f06be)) (q (w 0xb0415b8461074a 0x72402583cd08b6 0x163e222874088bb 0x72435684fd1365) (w 0x275a07cc35f01f2 0xeac058868d12fa 0x130c0c481b301f2 0x1b4a1afc0b10d1a)))) (q (q (q (w 0x11844ef45b58492 0xf3422d82c1056e 0x17de356804b0686 0x12c32ec1c911d5) (w 0xd7c31485f703e6 0x241a1afc63f0c22 0x12843b945f7811e 0x18fc1af86739232)) (q (w 0xd0c4f0435f8096 0x44e1af811303b6 0x652108c3ab0421 0x844314817d08ba) (w 0xd0c1af81130c22 0x9c040421181f2 0xd9402f89c900e6 0xb0408b82110d02))) (q (q (w 0x3e41d580b10d1a 0x38c01b8290822f 0xcb410181ad06da 0x1a3415e84c30ee6) (w 0x12c07c83ab0162 0x1222058c11706be 0x11840be81950392 0xd0c15b83a508b6)) (q (w 0x184402583cd0582 0x1c2c058404b8226 0x45c1af804b0c52 0x1a0401689c88097) (w 0x1bb2025c1170096 0x1e410b40b1814a 0x7544f940f98436 0xb441a24113843a))))))))) (q (q (q (q (q (q (q (q (w 0x14f42514117849e 0x250a082c459020a 0x44c10d421184ee 0xee44d788728227) (w 0xf7a13bc87913e6 0x11544d042b78862 0xaf606887a712ea 0x20120dec1bd030d)) (q (w 0x4ec06e42c18982 0x3ca168c0f301ee 0x13fc35e435f803e 0x3fc0c343a583c6) (w 0x1334276445b8172 0x3f406e445d89c6 0xb444bb80b901ea 0x3f60f188268173))) (q (q (w 0x128a230c7fd0c55 0x105427744118822 0x13ba244c0f309a2 0x14ac05c453d83e6) (w 0x184628685150a62 0x33c15782431311 0x1d244c381ab08aa 0xbac47d83b703e6)) (q (w 0x3ca314c32f06b6 0x18fe06889cb12ee 0x1a06079897701e9 0x2144346c8790225) (w 0x1a9e20a84f28d43 0x9da356c2750e01 0x2cc0cc427782b2 0xdcc4db46b183a2)))) (q (q (q (w 0x14544f984f109e6 0x85c4e989f28d8b 0x15a443c86a100f2 0x1602350c85111da) (w 0x266a369c051005e 0x185426081b503d6 0xd5c13a863b05da 0x22240784769865e)) (q (w 0x68c0fc85410152 0x13b44cd849709a2 0x145c15782ed0ed2 0x23b431886d30a2a) (w 0x94c1978357003a 0xbc2cc47698492 0x6240d884c10cde 0x1e5627d86f08efb))) (q (q (w 0xfdc3be877f0c56 0x1f9434a477d8492 0x1b9c028877d0c42 0x9d44cd81eb03e6) (w 0x23b43b486a105da 0xd5c00e82cd070e 0x1a8612986b3065e 0x1dec3b4c7950c25)) (q (w 0xe34350877d8c12 0xd241fb8347070e 0xc9c15246a1865e 0xbc2c1479b887a) (w 0x1e9e1d2880300ba 0x1a6c0f184fd0d79 0xfdc3be83f70f4e 0xd241a383870d42))))) (q (q (q (q (w 0xaf44c446a1865e 0x128c0298007020a 0x116415582ad08ae 0x23b412982490d42) (w 0x741a38349059a 0x1e359832f06ae 0x261413d840f0945 0x2e2082c2a906e6)) (q (w 0x14b4082875704ea 0x155c2ae852f0abe 0x23b4284825500a6 0xaae1ab801d059a) (w 0x15b429385330171 0x111424a42ad8a96 0x19c05c440f88ce 0xabc29685390a2e))) (q (q (w 0x1a86134826f0abf 0x1b4e28486d30c61 0x1df625181a10d01 0x9a4137838d0abd) (w 0x157e00e82cd0da6 0x15ac29385390171 0x9bc25183f387e6 0x1b9437382ab00a6)) (q (w 0x149e1ab801d11da 0x23b428480670555 0x1a841ab801d059a 0xb34476852706e6) (w 0x23b42af8357003a 0xaae19783570d66 0x7ac26086a70c75 0x31c0c481ad0366)))) (q (q (q (w 0x10dc396842c8a4f 0x18540d180d10c76 0x17f431c86310a4e 0x31c197835704ce) (w 0x37408286ac8a4f 0x41c298853f0a76 0x1d2446584f281bb 0x21e42b280dd03e6)) (q (w 0x4ec293885102b2 0x92c00b80f701e6 0xb3447682ab0006 0x1acc1978357003a) (w 0x128c1b982ac81bb 0x416308805307e6 0x15ac29583730ef9 0x128c2b285708557))) (q (q (w 0xaa6154837304f6 0x9bc06887530a11 0x92c13489a0855b 0xd1c06e834887e7) (w 0x1a0206ec007065e 0x1574251852d0826 0x1d5c12a805306e6 0xdce00e82cd0a12)) (q (w 0x78c0ed87ed0c55 0x1bfa0edc507045a 0x1a4c34d81e309fa 0x1da430141db83b6) (w 0x3dc0a981db0c12 0xe1c1b981db802e 0xd5c13a826f0d66 0x14b405c4373865e)))))) (q (q (q (q (q (w 0x9542ab855d0a5e 0x9a408241db83b6 0xe1c19781db0496 0xd5c1b9801d059a) (w 0x266a082c6b3065e 0x68415489bd05da 0x142400b80f30346 0xb3400e8067055a)) (q (w 0x145c28a82aa83b7 0xab4197824b07e6 0x76c166801d00ce 0x1acc1978357020a) (w 0x78c27f822c820b 0x374476810483b7 0x1c19783470692 0x89c26a870e800f))) (q (q (w 0x20dc00340dd833a 0x41628b86c4800f 0x9d613a80cd0e01 0xcbc1a38391000d) (w 0xaa602587de800f 0x6c2155c0e7085d 0xab625284cd10c6 0x7f4100809f0231)) (q (w 0x80602581b10366 0xdce22c84570945 0x149e1ab801d0dcd 0x14be1fb87950ee9) (w 0x23b4359832f0a4d 0x29c0e881988a4f 0x3dc107871e8a77 0x83e00b81970332)))) (q (q (q (w 0x83c08281811231 0x15761a482cd0a76 0x14ec166820f0209 0x47c0cc41058692) (w 0x133c157420f814e 0x157e27984f105da 0x18e2308c8ed0dcd 0x2b40e48919120a)) (q (w 0x149c0c08197032a 0x1a861978347070e 0x1ae41f981f70e31 0x1bb405680a70a12) (w 0xd5c00e817d00ce 0xd1c1a482cd0d66 0x157431b46a7865e 0x7447686a70d42))) (q (q (w 0xd1c41b86b306ae 0x724482455d865e 0x4140cc86370c72 0x157400180ab04a6) (w 0x23b41a38349070e 0x1acc1978357003a 0x11922aec007106e 0x2b42e581990252)) (q (w 0x1a8605586a68253 0x17543e246a78dda 0x13fc482804b0c46 0x1b1610182268d5b) (w 0x2b4356c1c90d59 0x149c0c08197032a 0x1b4e1978347070e 0x2ac12986ad0331))))) (q (q (q (q (w 0xd1c1c383490da6 0xdcc35046ad865e 0xcbc356817d0dda 0x175445d46a191da) (w 0x213a356c04b0c46 0x29c35c46d383ee 0x1a842ae46b982fa 0x174c45d46a1800e)) (q (w 0x23b4353804b0c42 0x2b435c470f8d2e 0x1c350870e8d73 0x2464320455d8aba) (w 0x1a8605585270302 0x65c0c081050c81 0x7447688370d42 0xcbc1a386b306ae))) (q (q (w 0x54c06380f4820b 0x18ac1018223035a 0x4140c081950392 0xb441c68274820b) (w 0x4ec107853f0a66 0x65c07980f702fe 0x1acc1ab801d0156 0xcbc1a38349059a)) (q (w 0x83c0828526841f 0x1aac35386ab11da 0x1e476855d000e 0x41626881b909e1) (w 0x102a003c50b000d 0x1bb2107c467088a 0x1ab431c42758156 0x15760bf88788a4f)))) (q (q (q (w 0x1a860e487071001 0x1a9e233890509f6 0x1a8623386a10dfd 0xfce121827107e5) (w 0xd7c1ad801b01e5 0x24642ae821686bf 0x15762b489f303a6 0x1a5c34f86a70d55)) (q (w 0xe1c12082cd0aba 0xcbc1a383490a76 0xee41db83b311da 0x149a2aec78b000e) (w 0x13f431b45278d42 0x149e29386a789f6 0xcac18c894d0109 0x1a6c28383e90406))) (q (q (w 0x90429386410c56 0xecc1a38349070e 0x161a293c3ab065e 0x94c0c081290a1e) (w 0xd1c1a481971096 0x149c056835f015a 0x1c476832f0aba 0x28404f81ae8a4f)) (q (w 0x25e04b8194835f 0x157605381d70331 0x1522c3c1810a2d 0x73c03b86b900ce) (w 0x6544a8837304ea 0x1bb4197834702fa 0x344274896480ab 0x149a03bc1a9034e))))))) (q (q (q (q (q (q (w 0xd6a02ac8ed00aa 0x34420e452780d6 0x14c3e780b88e1f 0xb4205cc2550a2e) (w 0x23b42b485370912 0x23b42a6851b0a4e 0xc00b8187037a 0x14ac29b85570172)) (q (w 0x23b42b4854b055e 0xd1c1a482cd06ea 0x14d416840b9865e 0x1ac373851f002e) (w 0xbbc1ad841700a6 0x127c47680b905d6 0x116a029c32f0692 0xb9c14d40b98a56))) (q (q (w 0x156c2b4825505d6 0x14000835f0172 0xd241ba82cd00a6 0x14e476832f068e) (w 0x188431b88470c11 0xecc00340b98d36 0x1540298006830f 0x79c15484dc80a7)) (q (w 0x1764482846709f6 0xd1c1c383910d2e 0x1a7c3558627065e 0x14e02980550c1e) (w 0x26ac26a809d0ec9 0x1b1c27284dd1002 0x8720dec04b0c16 0x16c422dc15f0112)))) (q (q (q (w 0x1a4c35e88f50392 0x200404e82a88913 0x90423389731172 0x2242293c3870a3f) (w 0x134c1f483230632 0x12c1c385271172 0x149c28f86208a4f 0x9041c381bd0912)) (q (w 0x13ec30441bd841a 0x57c04481128913 0x145c02881bc8227 0x6f647682cd055e) (w 0x21e420a89f310e5 0x3dc079835b02b2 0xc00b806b05a2 0xac2cd40038a6e))) (q (q (w 0xeac0de84fb0b5e 0x145c028811300aa 0x15a42a6851b0006 0x1c1dc82af065e) (w 0x160a035c2cd11da 0x1ac2db81bd8056 0x44c001851700a2 0x15a42a682af0a36)) (q (w 0x14c1b988ed0772 0xd24166800706ea 0x14aa001c32f068e 0xa6c34082550ab6) (w 0xbac173835b0036 0x6c1ad406b8002 0x1d5c29582710d02 0x1ae000806b0ad2))))) (q (q (q (q (w 0x80c4d284a50361 0x1b1c2fe8489116e 0x18e2168c6090bf6 0x237c116451f8a3e) (w 0x12c28f81e3044e 0x18540f189048a3f 0x147a293c6230c42 0xe1c16885270d4e)) (q (w 0xb461978349068e 0x6d4012c0250299 0x1904101808508c2 0xeac16886130c56) (w 0xd1c166806b0006 0x14c1b9834906ea 0xcbc476800700aa 0x100a001c0070766))) (q (q (w 0x13ec3104053895a 0x44c47a85a0829b 0xeac1dc81b58ad2 0xdd43078609070e) (w 0xcbc1a38349059a 0xb4448f85fc85a3 0xe1c1d588ed0c12 0x100a168c32f068e)) (q (w 0x19c3dc4461886a 0x5c13b80f68a3f 0x15a415785930a2e 0x20c413bc3b900d6) (w 0x149e0f987490a3e 0x14d60c289d50a3d 0x1c1426e84670c71 0x9ec0d0835a8d03)))) (q (q (q (w 0x145c00b824b01e6 0xcbc2b885350946 0x1d4c28b46bd8772 0x1a9c34046c792ea) (w 0x1b1c06886bd099a 0x15a42a682af0ac2 0xee4476832f00d6 0x24b406e81da8d03)) (q (w 0x18f40bd84ff03c6 0x149c34083730d2e 0xb341c3837505a2 0x23b419783470692) (w 0x24403d40dd8096 0x5407b811f02b6 0x9dc28b898b002e 0x1af429a84d1037e))) (q (q (w 0x1b1c06480d10ae2 0xabc29285610a46 0xee42b4854d0a9e 0xb3406e86ab00d6) (w 0xcbc1a3834906ea 0x11cc061401591da 0x6ac067851680d7 0x2460f9851f0c52)) (q (w 0x1182001c0150005 0x12c08c401587ea 0x376025872a819f 0x167208cc04b03fd) (w 0x12c3df415b8096 0x7fe02587f6837f 0x1d4213bc04b0ff5 0x12c0a442d18096)))))) (q (q (q (q (q (w 0x36025800c8293 0x2132008c04b0021 0x12c44643738096 0x1186025889886eb) (w 0x21da268c04b1175 0x12c46645258096 0x58e02581628a4f 0x61a025c04b111d)) (q (w 0x9ec1ad418781da 0x6c401280848a6b 0x960c48203035a 0x15400383b30005) (w 0xaf429a400381da 0x522002c00500ce 0x1a6a15ec1e31136 0x205407e45358f4e))) (q (q (w 0x14d41d286210172 0x182448f86128173 0x160205cc0b901fb 0x17f43ba802f00ba) (w 0xecc1a483f70172 0x1c1d58055065e 0x1b0c1c3800301da 0x1a6c3d383488173)) (q (w 0x1b0c1c383f7065e 0xe9607681870006 0xd7e4a887b506bd 0x94c12480050a1d) (w 0x15b42b1835f0692 0xdc4476832f072a 0xee400180b90d86 0xe940f180ed000e)))) (q (q (q (w 0xe1c1d5805501fa 0x3b400381870d86 0x1b0c1c3852e800b 0x1431b86410006) (w 0x161978349030e 0xd2205cc0110b2d 0x44c2db80331006 0x23b419783950ad2)) (q (w 0x1b0c1b8800307ee 0x1407680070772 0x33c23784e281fb 0x824103838305a2) (w 0x166c01e80850102 0x15a4089805d0b5e 0xe1c31085d3072a 0x23d43ca85a8807b))) (q (q (w 0x15a408983490492 0x23b4197803d072a 0xe1c0c380030756 0x1c1dc86c306e2) (w 0xf607e800501da 0xf430483950369 0xe1c1b883b901fa 0xeac47680550d86)) (q (w 0x61c0768005000e 0x1560088582807b 0x3f6008800d0b31 0x94c12789c30121) (w 0xee41db800311da 0x140f9851f000e 0xcbc1a4803d01da 0x9243ca8670800b))))) (q (q (q (q (w 0x1a5c1a38871070e 0xc00286ab0766 0xe19780ed000e 0x2542002c17313e9) (w 0x342d3400782fa 0x11ac202403d8022 0x102a048c447017a 0x44e22380bd08d6)) (q (w 0x1bba0c3c0110add 0x7f40b141b583c6 0x19520fec22d044e 0x7f40ee827702c6) (w 0x11c0e2808483fb 0x71641e8948808f 0x152129c4391255 0x104c06d4055801a))) (q (q (w 0x72c0e8854086bf 0x111c233840a8707 0x1a4138835a874b 0x1dd405f82528873) (w 0x252c32442538482 0x5b4067446b84ce 0xdc318452f82ca 0xd7e1af84a28a6b)) (q (w 0x15c61048207019d 0x1b322cec20905a1 0x94c3f4462988ea 0xcbc1f983488cab) (w 0x7444d64681871a 0x200c4a586a88d7b 0x61e00681868d8f 0x2e2373c0370ce9)))) (q (q (q (w 0x1b1c31540b9801a 0x24e425a86188d8f 0x22d42ef44418882 0x36a382c0030ddf) (w 0x1f3c4ba851f0282 0x178421c851700ce 0x15a415780250a6e 0x962f283ab076e)) (q (w 0xb0613782c10be5 0xb042f080670d01 0x92c01286b306ae 0x26a41a48347059a) (w 0x178c2ef87050bd2 0x96001832f0bca 0x6d2160c0e30dd5 0x37c06741b589fe))) (q (q (w 0x37e06f87c68873 0x1604375c0570105 0x1e0405d85710e12 0x7e41af47058b86) (w 0xd7e0d381a909d2 0x166a0fec4ff03f9 0x1741d98719805a 0x1cb601685828e57)) (q (w 0x1cac02e8751836a 0x1674384472b804a 0x1742c085c30e0a 0x18ec03387ce8b3b) (w 0xd2412582530a2e 0xcbc3618395055e 0x185414983b9076e 0x160400c85350b3a)))))))) (q (q (q (q (q (q (q (w 0x94395864100ba 0x462129c3ab11da 0x1676113822d02d6 0x7940ee816303fd) (w 0x1c1627f81638b3a 0x16fc30485fd0c26 0x94e01283b304a6 0x1743a8850b0e31)) (q (w 0xa4c32a4719804a 0xcbc29a834906ae 0x94e12980250e32 0x1c14129850b0c11) (w 0x94c2df85fd0c26 0x50c06d4025804a 0x3042b887e484a7 0x9243e785f10be6))) (q (q (w 0x16ec197802f0bd2 0x6ac20a82528a17 0x1e02129c1f3130e 0x17843f5850b05a2) (w 0x16ec197835b04a6 0x17c2129c0190756 0xb442f48249120a 0x16ec2f087eb005e)) (q (w 0xbc2f4450b8756 0x142c03385170496 0xabc2fc853704a6 0xe1c1ca80190ad2) (w 0x17436183490ade 0xee41db85e5065e 0x94e00183b30bde 0x94413d86810689)))) (q (q (q (w 0x14dc2a6850d0aca 0x50c00f80db0a62 0xd6c4c381ab082a 0x92c1a44251865e) (w 0xb7e12582de8a17 0x94c01246558692 0x36c29c859484a7 0xbb420a81430d03)) (q (w 0xc0f984f3136a 0x1acc1978357003a 0x17c429387e48e33 0x17a413782490be6) (w 0xe1c2fc85bb005e 0xab436183490ade 0x1c642f0818900ba 0xc197825306ae))) (q (q (w 0xc1284253804a 0x147c47683b9076e 0x15c40d6425183e6 0x1e0405d8570855b) (w 0x15ec293c2d10e12 0xe92395c05d0baa 0x1cb439583a5817e 0x18aa06fc0df00ba)) (q (w 0x92406f877f074a 0xcbc1a482410526 0xe96005852681bf 0xe92293c0370af9) (w 0x1b9c29387090412 0x1cae01b861a874b 0x94c02e80df074a 0x147c197865481bf))))) (q (q (q (q (w 0xe96034802503e6 0xe9402e802d0a4d 0xee447680df04a2 0x94e1298025076e) (w 0x37a08bc3f1022d 0x37e01282530e32 0xa6c181848907d1 0x184c23580df0c12)) (q (w 0x180c3bd86c3070e 0x17ec00185df006e 0x1b8406f83b30756 0xdc235877a84a7) (w 0x177c2fd832f06ae 0x37c12986e10006 0x180c193882484a7 0xee41288609074a))) (q (q (w 0x1c641d583b3076e 0x9406f85ff04a6 0x175c0fe4025865e 0x1a6a06fc63b0d52) (w 0x94631b85d309a2 0x1862129c7050c29 0xe9649c84b5087e 0x11ae133826f01be)) (q (w 0x7f4293c09f0ff9 0x13ec32646198a6a 0x224189829a8cab 0xfcc037812500f6) (w 0x6640c0817f016e 0x9400181d31232 0x148c2a685770766 0xb34157852d0a9e)))) (q (q (q (w 0x92c11883b9076e 0x13ec320407b8492 0xc0c14d41258a0e 0xfa6235812507d2) (w 0x99c137894b01bd 0x1ec1d583e881bf 0x19ba1f4c6e1070e 0x24e43ab850f0422)) (q (w 0x6640bd8181002e 0x15b401281d31232 0x1b9c30c8231059a 0x1b841dc803707d2) (w 0x20ac10b43e9876e 0xfce35889f31316 0x1921f4c3e90d85 0x1ec31b82030dd6))) (q (q (w 0xeac01281910686 0x84434a446b8766 0x5c49c85170eae 0x24640cc817b0302) (w 0x94411882af03a6 0xedc166846b004a 0xfa436183b30772 0x1ec39541818dc2)) (q (w 0x94a108c6e10302 0x84436142538b82 0x604310862b04a6 0xfcc12a41818766) (w 0x66424d817f002e 0x9403d81d31232 0xb342a585570ad2 0x1ee11883b70772)))))) (q (q (q (q (q (w 0x80c27f8277044d 0x17842dd85e30fd6 0x84403d83468423 0x1b840c085ef0bf2) (w 0xc19783ab0766 0x28449c85d680f7 0x8461c886208303 0x7411881d3115d)) (q (w 0xfce197835707d3 0xa4c19780df0f5d 0x9bc363818103fa 0x1b9a06fc2670526) (w 0xd5c1f980df0c32 0x1ec012832f0d66 0x119c02940df8dc2 0x1aca029c8b9088e))) (q (q (w 0x606012807b07e6 0x1102002c1250009 0x1dcc12841fd8e26 0x1acc1ab83e9065e) (w 0x1b8403d8025065e 0x604129407b81be 0x84403d862b0dc2 0xd2203dc6c300f6)) (q (w 0x17e206fc32f0302 0x16ec06f85e309a2 0x1ee001807b0bc2 0x13a425189a70ad5) (w 0x9bc1af81a70a72 0x37e0be832f06aa 0xb7c15782c9052d 0xd6c28580670a2e)))) (q (q (q (w 0xcbc003800301be 0x9403d819f0a8a 0x9ea06fc3b9076e 0x13a42b284a30826) (w 0xd7c0d481a70a6e 0x26820c0c3b906aa 0xd240cb82cd002e 0x37c0c0835b00ce)) (q (w 0x5f400183b70772 0x67c2a2832f000e 0x157a06fc07b004a 0x145c287853f03f2) (w 0x65c08280170246 0x19c1a482cd115e 0x5f406f86cf0d66 0x67c2a2832f000e))) (q (q (w 0xcbc1a3807b004a 0x962308228800f 0x13bc35281eb0581 0x115c22a845912de) (w 0x1c2fa818900f7 0x6d435540df8006 0xecc0f986970c7a 0x115422c84ed09de)) (q (w 0x60600180070bea 0x19c400180370be9 0x60431380df0423 0x1ea06fc0070c1e) (w 0x128c0be862702f6 0x37c22b832f08b2 0x84400380030bea 0x256c2174003800e))))) (q (q (q (q (w 0x1ee05e8788800f 0x2f627d832b07d9 0x124206fc3c50ca9 0x13ec45c41818906) (w 0x119c22384048423 0x101c4ab840484a3 0xb0622584ca84a7 0xb2627784750855)) (q (w 0x8fa197c14309dd 0x2fc02e8251005a 0x11a412d840a86b7 0xe641d0803c86bf) (w 0x1aec17d899087d3 0xe960718939074a 0x26821f9c4750859 0x5c0c5427184e2))) (q (q (w 0x104e3d8823a8817 0x1c02220c32307d9 0x27c07d444b8166 0x99c1f9446b813a) (w 0x122e24580b687e7 0x58a128c09d04a1 0x174c0b144cb8bae 0x142e05586b889d3)) (q (w 0xa72287c0ad12c5 0x2b41fd4517861e 0x1004255454b87e2 0x4b408c4401917e) (w 0x155e0ed8227025b 0xb7a2afc399030d 0x12ec2e542df8462 0x6d420044bb8332)))) (q (q (q (w 0x30a200c1e309f2 0x4b411644f9825e 0x22c1ed412d844e 0x1ac20345658722) (w 0xc5c24a406b8806 0x134c230825b0096 0x222c25684050806 0x1d9a025c4670f96)) (q (w 0x12a26dc38709b6 0xc9c207404b888a 0x15ae08c8024881f 0x23fa30cc3870d41) (w 0x120413b4655878a 0x222c230448d891a 0x1ac612d875a8d4b 0x33a359c46d0929))) (q (q (w 0x21ec27286b988de 0x1b0e27084ad09aa 0xa02363c4c1131d 0x4ac202428188fe) (w 0x31c1f946cf93a2 0x157e18f855e87e7 0x56a370c43511a1 0x14541c146e78ae2)) (q (w 0x137425689d08dd7 0x1c6628581928e27 0x1c023a8c49b10ad 0x7040f4475382fe) (w 0xd7e222835e8383 0x9423abc4fb12b9 0x13ec20742518146 0x1d6e260887a881f))))))) (q (q (q (q (q (q (w 0x162a140c43d0501 0x8c428441218242 0x14261e1889e8463 0x11a2c5c2331379) (w 0x83400240478012 0x35606a875c800b 0x11a1d2c43f0749 0xcc2d940478576)) (q (w 0x139426a86b88ebb 0x120c24946b989c2 0x12c40db4765862e 0x111436a4767894a) (w 0x1df64aa847c8ed3 0xfe2387c4750e1d 0x114c22b869f0492 0x26d41f984f288a7))) (q (q (w 0x9821f9c3b30e86 0xf9a14fc29f05a6 0x6c222bc399077e 0x27423c4c4a7096a) (w 0x4be1fa86e1025e 0x11d40db81eb09e5 0x99c217842d096a 0x10b61d984c10e86)) (q (w 0x1e9e1688811019d 0x12ea3d7c4ad09c1 0x134c26e44bb815a 0x119c09789048f6b) (w 0xe8c0c347b9886a 0x11b416147bf8736 0x130421e86c30502 0x138426984e50f5e)))) (q (q (q (w 0x1b0e0b382288503 0x1ebe050809f0365 0x1b9a3e2c09907b9 0x212373c4c10f5e) (w 0xe8449f47af8082 0x97c20447c78732 0x1aec0db47cd88e2 0x1ad427681eb08ea)) (q (w 0x13041d9842d0932 0x7340ea8540885b 0xcd426783788d77 0x75c2a04379876e) (w 0x93438647df839e 0x98a05ac0b512ce 0x5fc0ca42d385a6 0x66408e821c8e1b))) (q (q (w 0x1ad41f947e983a2 0x7c1ae43f38766 0x1cf23f5c0690352 0xb223fbc8e91162) (w 0xb2625284ad099a 0x88413384750dbd 0x4411c42219296 0x97e12f82c3001a)) (q (w 0x1b7e21f80e30859 0xa7414d824504e1 0x8cc11a835684e3 0x8d616382988467) (w 0x5f405680a70125 0xf2049c19f0a8a 0x1fda3fdc39b0746 0x273a3fbc53f0a66))))) (q (q (q (q (w 0x202c4224805866e 0x1d7a408c98d07ba 0x1c0240ac1f90192 0x17c2cd48258726) (w 0x20c64918596904f 0x13c438f84cd012d 0x145628a87de812f 0x201403b81410a85)) (q (w 0xcdc03389750a3e 0x48c0be88690a16 0x208a03bc6ed0e72 0x5f403b851f80d2) (w 0x8f411c892880ef 0xc8c00680110586 0x1bc41f68095056a 0xe92411c4fb073e))) (q (q (w 0x16e406741fd83fa 0x139425884d508de 0x1cd434945b989c2 0x1c1c37048458bde) (w 0x7f40e9884508ce 0x1652383c5d306a2 0x134431b45438a86 0x18822cac5d30e0e)) (q (w 0x21162ca87079246 0x139426a846f0ad5 0x73c03b456b89c2 0x119c37040778d2e) (w 0x1cfc0528693108f 0x58c2f780770326 0x5f442286a70c6e 0x174c47685950c42)))) (q (q (q (w 0x18222cac82300ef 0x16aa2cac5951046 0x103c13048458112 0x1ee420186cf0742) (w 0x1b2433d83f5086a 0x7f42f581d30e6a 0x181433c85cf06a2 0x18720fec0030b2a)) (q (w 0x165430281fd1246 0x173c38241fd8006 0x1b8433d42618006 0x1bb443480a50d92) (w 0x9842f584d10c3a 0x19e42e781fd0c66 0x7f600185950c0a 0x1cfa130c17d0e7d))) (q (q (w 0xcec1a745958392 0xdfc039484b8736 0x8e4022808500fe 0x4ba022c34f00be) (w 0x9c2097c467086a 0xf6412682690716 0x9a618785170536 0x116022805b00fd)) (q (w 0xbcc17880471361 0x137c24884a5095a 0x8a408c820508de 0x102202dc47f09a2) (w 0xd360608271869a 0x22e402984d304bd 0x1a4c2a5869480a7 0x6fa1bfc6090bde)))))) (q (q (q (q (q (w 0x7940ff43d98ba6 0x7fe2e981dd08c2 0x174c0ff86a50459 0x152e061840883ff) (w 0x77413b84610301 0x7762e981488303 0x57c248831d0b5d 0x9dc35c484d82a6)) (q (w 0xe6c1d1899e8d73 0x14bc32d80ce90af 0x119c25684d500f6 0x78c0ce465b888e) (w 0x14a430c09d0142 0x1e4c41940538cb6 0x1d8c39f883f048a 0x22b239fc3f1015a))) (q (q (w 0x25cc3d347938632 0x1394236893e90e7 0x21ee0b3827690ef 0x1f2435781a30d69) (w 0x17a43cc888982f2 0x143c2f7888d86a2 0x224643485f2911f 0x16c04581770b3d)) (q (w 0x15ac1c387bf07b6 0x1e642dd87390392 0x224443483510bc6 0x22440fe86949123) (w 0x1cfa448c191111e 0x25c4250833508ee 0x13442f148998d5e 0x22b62dd889f8bc2)))) (q (q (q (w 0x22be30d84d10c61 0x22c648183b31132 0x22c42e683b31131 0x1892458c8ad1206) (w 0x21b402d48b589a2 0xe8c1eb80b9061e 0x7242b583870736 0x227c45a84d10e6a)) (q (w 0xde441940b98766 0xc1403a81d70b96 0xe1c1eb83db0612 0x185439a81c90b72) (w 0x227c48180b90c76 0x2e645888af0766 0x27c2e187fd0b81 0x161c39f40b98172))) (q (q (w 0xb3c12683b7055e 0xdfc3b180d31132 0x215c0fe82e30d2a 0x1a5c2f7866b0976) (w 0x64444880b90c9e 0x4140eb84228173 0x205440287390dda 0xecc329869f02fa)) (q (w 0x1abc063852881a7 0x9361d9810582f2 0x18e406984d10c45 0x2e434985d50be2) (w 0xbb40a185428173 0x214435a84f30e86 0xecc41b81f30e7a 0x34e0be888f0d7a))))) (q (q (q (q (w 0x214c25086bd1331 0x25c43e486af08f2 0x214441b85e90fe2 0x1bca167c3b30f16) (w 0x1c042c686bd08fa 0x202c41783050a9a 0x2343a683dd131a 0xecc2f48851106e)) (q (w 0x15a443c442391f2 0x1e2c2114529860a 0x34e05c80d3059e 0x2e4069878b0bdd) (w 0x2634405852881a7 0x2144046874d07ba 0x194c33685f10766 0x2e406986930d3e))) (q (q (w 0x34e4df86f88173 0x124401f846d0075 0xf7413483030b42 0xfc02242698212) (w 0x814134808b0b42 0x1ae408881670902 0x16fc1d98837100a 0x16c0f2803a808b)) (q (w 0xc3c2d081770082 0xe8c1eb803d0606 0x183402283870736 0x1161d985bf0bfa) (w 0x424134c1690075 0x23b40318044859f 0x1be405c86f501a6 0x13442fe40458172)))) (q (q (q (w 0x11403185fb0b7e 0x77431b40458172 0x11602280b90c12 0x204435781431145) (w 0x1a435a84f3136a 0x1e643a381f3011a 0x268a069c3510bea 0xe4c1ef44238d76)) (q (w 0x86a294c3090727 0x108c0f8858782aa 0x202c2b4868c83e3 0xf744c683050847) (w 0xecc428860f0b73 0x1a362ef808d0bfe 0xffc1fd829503c1 0x1aec10e8121023a))) (q (q (w 0x25cc3d381390e02 0xf6c18283870ad2 0x234405852907ba 0x16ec2fa879910a2) (w 0x16e20f0c3510bca 0x214404683b311da 0x1a340f083b3106e 0x108a0f0c0b9008a)) (q (w 0x263414ac3dd0132 0xecc428808d07f7 0x190c33885e907ff 0x1822022c04503c2) (w 0x2e402281e180c6 0x182c2ea8148808b 0x4e435d821c8847 0xe1c2b4887310f2)))))))))) (q (q (q (w 0xf741ed880b060a 0x18e40468851131a 0x17c430583b30846 0x1a7c2ea86530cda) (w 0x11605c80450d26 0x167a05cc93b0ad5 0xe1c1ed808b0066 0x22b41d985bb0172)) (q (w 0x178c0a485e30bbe 0xe1c25d41498b76 0xcc2d1456b87b6 0xecc2b584d10116) (w 0x5dc020803a8b73 0x149c2e046438026 0xcc2d245278b72 0x21a429385b98116))) (q (q (w 0x8aa293c3b30ad6 0x16fc35c8167040a 0xecc1ed838700c6 0x22c01985a0840b) (w 0x17f2102c20500c6 0x149c102856b80c6 0x2e20a4c0450292 0xecc1ed83870baa)) (w 0xb98d5a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,123708011634857),(3,609136625549358436973267959942),(6,119860593524871),(8,119860593524883),(9,80274013601808),(10,129757876101316),(18,9445602264933595562146),(28,954873084246294672),(29,7674764365755724210318),(30,981897982156111924),(34,633901773084929547083149803607),(35,14899863687),(37,77380587539272392754299042),(41,633901773933502296321089151138),(42,138553096519884),(45,5192923326017809935039039867781282),(53,76473118411324069168709800),(59,9335092955962701176885),(61,9335097462319832473769),(67,8191336257911895769230),(72,125909249401001),(73,17614035657403322253988199937570127876),(74,140752589652175),(75,9335115471761680351285),(76,436896998047211552),(77,216060880781411),(87,454917444138770437),(88,11073413173),(90,55530236583941),(91,10773348923201055662084),(92,5192923325110598642609205021155360),(94,139103322210449),(97,98967590600869),(98,125355869667493),(103,102266259734690),(105,415977172861075695010098634792),(106,56628540219439),(108,15089679871965743341574),(109,10847144907794660253702),(110,1153045213625245893),(111,139103322210511),(116,819750800968704134),(117,1035923583082487942),(119,2213848007116476194855),(124,51131653275696),(126,1035947774888738918),(130,824215362966577225),(131,1769972931565568044),(134,1035941177416278183),(137,125907236135081),(139,463926292661289037),(140,106115691282594),(144,490934144717955118),(146,17248821312),(148,1639365794800771113),(150,9445872482560505192610),(151,9335092958717722132648),(164,42540427879315397424640544840845287488),(165,135252212621487),(166,1157564204669730870),(167,609136625549358428175966994566),(173,127006345191596),(177,1153060605781156002),(188,463922444504735782),(192,633901773380005391369460228258),(195,981897982156013608),(197,46733808074805),(214,12752183462),(215,135252682399907),(218,1139534413736353961),(221,33539064520742),(222,16912629905),(223,140750441906338),(224,864796144500637868),(226,88859848212345678522023959),(237,1139534413736353968),(238,633901773084929536086758457440),(240,123159597285428),(248,14905446628855638204448),(254,1139537711398125655),(255,9445872502354130509920),(256,1107991623487602860),(263,1139536613296603300),(264,1139548160047980764),(271,1108003719927357575),(272,8523427186985136799831),(274,1153027620231151785),(279,9798991939),(280,30225949719762040749342724),(281,6308945987),(282,44535388905542),(283,12147802196),(284,108312768168070),(285,109412279795846),(286,116009349562502),(287,15234908294),(291,67627347927078),(294,824215363167903817),(296,139103590228131),(297,8560320698774942449828),(298,11953940561512800755716),(299,11953940565911115702276),(300,1013427028241260745),(303,1031444175731146949),(304,454896551404675113),(305,125358017413317),(306,125358554284229),(308,7674764365205968396430),(312,8707894651365222949028),(314,30240126869509),(315,1139516821281816738),(316,12027664488512367419398),(317,12027736546106405347334),(318,12027736550504854511622),(320,77380587548290037906374839),(325,122060220784775),(327,963883583378350214),(328,1035941177416278150),(330,17614238570640713854437048814953373728),(335,116562259927237),(340,9335183005420965167266),(341,74357498236005667501957255),(342,100616858026146),(343,15053020595190753755202),(345,112710814679174),(346,1153060607526346952),(347,3726679202636424126496),(348,113810326306950),(350,9445872501802294223016),(351,120407396073606),(352,16980582569),(353,119860593524899),(356,1130531065322324030),(359,936860884424335502),(360,1139514621721690274),(361,125358352957637),(363,130307229204685),(364,1153060606586691772),(366,13221855373),(367,262470492295739760873408970758),(380,135254360342735),(392,262470492148165809933201719312),(394,140752589545673),(399,1153060607928934601),(407,67074370428967),(414,9224480046622218576019),(416,122060220588179),(422,71335072983983906398576813),(429,139103590326441),(431,125907840344228),(434,14899929286),(437,123709488226505),(441,76473118285205137123459217),(442,77380587633839737786450082),(443,118210252169394),(444,50583642497050),(447,69521647352044072953806944),(448,14161526967),(449,14905446628856040955950),(457,53331683287072),(466,1040449175090028713),(468,77380550627781393375723724),(485,121502545199169),(492,1153044662862708832),(500,9335065932723052249140),(505,8560329635047307460663),(509,2150175606767665220397663560998944),(511,3911146640623465406505),(512,1139547610023469237),(517,382838957232398341),(519,1139536614907257008),(520,4501505510174120886311),(521,9076694401208206770322),(528,1076488417469587590),(529,77380587534764393401974836),(534,8560329682331609342039),(536,55531042119757),(537,19647332235249081842548777),(540,6863013048721104756898),(541,2040039),(544,140752589652173),(545,17181909221),(548,16711950537),(549,17614319690372888063741565640496234533),(550,51681207746613),(552,463906499438485545),(553,125351506911305),(555,140754468741339),(557,35738154770449),(558,9335115471767988977758),(559,292763115588943889),(560,106115355779234),(562,200118431744044),(565,127555161366691),(574,1648378493358686254),(578,131407076245678),(580,1157564204535513140),(581,262473513614020486333089488900),(582,5192923327529889717900547305373858),(596,8191322755910046335110),(597,77380587620352029118341288),(605,9445872497398072647721),(606,16980582583),(612,8781695141208258961583),(613,9445872502901805752422),(616,139101174423714),(619,9076816018191838306487),(621,636377653311096785368995504210),(628,9445872499603270869088),(635,139104932864183),(636,103915929796773),(644,127008694263970),(645,2150098843603716500108249126813702),(646,1769950938648330244),(647,463926290647785513),(648,50583239565348),(649,1643872141999194156),(650,262463237855265752722788368388),(651,53331213451281),(652,486444291267928132),(654,3252503),(655,391843407506776071),(656,3350807),(658,8043748802220925706402),(660,53331481927712),(662,3350821),(663,102266461036706),(665,3252519),(666,105564458254400),(668,3350823),(669,35737685041193),(670,67077591801911),(671,1783483730447679532),(672,1819512527466643500),(673,33551602663459632861003820),(674,1491011),(675,14462468055461750177808),(676,3350833),(677,71335072983970160288563368),(678,14499618272979467206722),(679,14794766178158820032578),(682,91816603738182),(683,77380587521253595862704290),(684,3252549),(685,3318085),(686,3557138473),(687,633901772974235567993786794024),(689,3252551),(690,53332622876689),(692,14942340130748496445506),(693,117110873784372),(694,14610298737421724516418),(695,92368775725096),(696,105015642783906),(697,9798991979),(698,262472305868950137102397882384),(700,12950091770787864870978),(701,125354124558436),(702,109960961769544),(703,116558031536212),(704,105562915258432),(705,16912629894),(706,17614360274996717775038350706438455300),(707,292768063793995808),(709,262474119257666047147497807878),(711,1031448573777617060),(712,117657543163990),(714,851235858467405865),(715,100065357119542),(716,126453636186214),(717,123155101302880),(718,1153027620096778402),(723,98965845491764),(730,454910297179234340),(732,905329084727820321),(734,114905475432480),(738,1031442526463713481),(739,8486470663287281696936),(741,59380406329385),(749,454900949786730537),(755,262463237818372264577114382342),(763,436884902143926289),(768,8560329705973257527462),(776,243207025469734916),(779,1031445275377049801),(780,9445872502352250642485),(788,131398552559686),(790,17247526976),(791,633901773121805018082743582889),(799,88255385311537316717993988),(801,515045625781024122787205267472),(802,117109263745064),(804,8486403092793753395252),(806,1153045214564942031),(808,896272955058085929),(810,140752589545662),(811,16510574807),(812,118209782366343),(813,77380587638366978658607266),(814,103910358917182),(815,16040017982),(816,1130530513351917630),(818,2150190453584585897409895756611588),(825,53332018733109),(832,33551454981403058733637638),(844,270245118056210477),(848,9445872502353862098997),(850,77380587539267994372153506),(851,141304223498304),(855,463922444504809545),(856,9335097462319832735945),(857,9445872504002324308144),(858,6308913214),(859,463909248217432086),(860,9445872497404247654562),(861,1819512527936528430),(862,454899300049502253),(863,67624126308374),(864,34088551882774),(865,1153027620231151791),(866,140750441906359),(867,1071984270166646950),(868,130306355789908),(869,1153060609405583580),(870,60480052568134),(871,71335183677961894102442152),(872,292766963879641105),(873,6308716599),(874,1139538264443338948),(875,8523427204579471057065),(876,74357498236005668642955430),(877,127008023134409),(878,135255031472338),(879,1040432130578718807),(880,129757876101284),(881,122060220735623),(882,67076518060087),(883,15503646892),(884,3173137230899041058820),(885,2150098845719558045365482201071620),(886,3691421732),(887,110512193306664),(888,140752589652169),(889,7382745139),(890,117109263073320),(891,92364614303784),(893,109956800512052),(894,100061195714612),(895,1153060608197492924),(896,262470492037476332793191841836),(897,135252212596799),(898,1139534413736255650),(899,1008906378532102197),(900,104465886945415),(901,106115154387079),(902,4027015221),(903,1076416940488450089),(904,968389382095954055),(905,5192923327529889708908190853595304),(906,1153060607593250925),(907,15101255878),(908,17613609731754312494234035557071208454),(909,9445872507302470000848),(910,122060220588198),(911,6308741171),(912,9335052421375286984858),(913,12751888526),(914,9445872500154973159629),(915,91820294275113),(916,131407076188334),(917,100066900115510),(918,16912818322),(919,436896996973273110),(920,118209782366374),(921,14429741110),(922,55529364168745),(923,1107986125593821247),(924,4026982453),(925,35737819299878),(926,35737819324454),(928,8560320698775009566884),(929,53332153090118),(930,5570527285),(931,51681409032214),(932,463918594737496105),(933,135252212621478),(934,35737685065760),(935,6510305342),(936,53331615965216),(937,2150158270771006118239079124811820),(938,32989040255012),(939,1139538264174731440),(940,53332018855968),(941,1044962122311065775),(942,126457326911504),(943,34088551882790),(944,53330676531248),(945,463926291520200745),(946,9445777914665784180911),(947,138001461469350),(948,1139536614974365892),(949,53332488675393),(950,3800484172986658979881),(951,138005219827910),(952,9335160511064878760114),(953,6510256210),(954,8412616123095850721344),(955,454914145604223049),(956,55531042054214),(957,8412616116498780954676),(958,1472738107891236910),(959,8412616117598292582454),(960,103366375415972),(961,29140279697413),(962,454910296977907782),(963,53332622876752),(964,15235268791),(965,55529699713065),(966,53332622876704),(967,436895898602676292),(968,121502545141792),(969,17181712591),(970,139103322210505),(971,135254360342623),(973,1040455222471213252),(974,14899372174),(975,135254830145749),(976,123709823836368),(977,1044961022799618212),(978,59380406312996),(980,9076811512392852299974),(981,1108009218089869510),(982,118210789040275),(983,122059683774609),(984,1107994922022486151),(985,33551491928950896100589612),(986,1153060608667255003),(987,4362510372),(988,76473081517835373604405416),(989,8486470663837037428870),(990,67627347927110),(991,9335047913926496157736),(992,140752589611216),(993,140752589611215),(994,436900846740561952),(995,9335065932723455115348),(996,463922444504735766),(997,1153060609606852796),(998,9335083949870810767524),(999,463918595878494230),(1000,1108013067185963143),(1001,124807187701924),(1002,8781690634858913120422),(1003,1153060607928934588),(1004,123709756727494),(1005,1153051260939149487),(1006,1040457422433992870),(1007,1819512527668027438),(1008,60480052568102),(1009,1040435979809603759),(1010,127006345191605),(1011,12282282047),(1012,35737685041184),(1013,423386197420032007),(1014,140750441865391),(1015,56631627399206),(1016,463926292795432998),(1017,1139540462862303355),(1018,4058747614811375722537),(1019,17614339965350921806653631394841198632),(1020,14429905059),(1021,9335047913926496256052),(1022,12953510054),(1023,1130533264211607716),(1024,77380587570812985120686244),(1025,1135032463845400645),(1026,51682885427219),(1027,118210453495989),(1028,53332421550148),(1029,6510305312),(1030,53332421550112),(1031,45633893752854),(1032,119687567288492760521785376),(1033,936862533758886028),(1034,30240126918697),(1035,1130538760830337086),(1036,463924642386993193),(1037,463926291654434857),(1038,1139527817807634633),(1039,981897982156210240),(1040,3691388975),(1041,16980386005),(1042,2150175606465544500002193808932908),(1043,123159597596768),(1044,14430101702),(1045,8187682863),(1046,135254830178519),(1048,819735405523378229),(1049,4021795574921199894572),(1050,4021809092317285990449),(1051,876638),(1052,13503566157190258999342),(1053,463909248888660009),(1054,56631425687559),(1055,59380540940324),(1056,463924644199129120),(1057,59380540940356),(1058,954842291477422113),(1059,139103724937380),(1060,141299458506806),(1061,139102919499972),(1062,5192886189328415900447395285442601),(1063,6308741179),(1064,6308765755),(1066,67076518191183),(1067,9335061429123894853728),(1068,135252212498579),(1069,1026940575633997924),(1070,414377900465856589),(1071,127008023158985),(1072,139101174407331),(1073,12818792542),(1074,108312969494662),(1075,14430027871),(1076,55529028624425),(1077,968312956708642854),(1079,9445795929612170174575),(1080,7181475908),(1081,9445872497403442348194),(1082,1107989974220161063),(1083,633901772789754619756679757908),(1085,1139516821281841314),(1086,981902380337037398),(1087,122060220809399),(1088,2150168177918171692144604718940204),(1089,1139540462862303419),(1090,56631627382820),(1091,1153027620231151761),(1092,463922444504735799),(1093,1153060608197230779),(1094,60452489550664318916681768),(1097,14942340134597927993410),(1098,14610298741271156064322),(1099,1004420928095387712),(1101,12617949347),(1102,127008492937417),(1104,114360954527884),(1106,130307430351045),(1107,12027664488512367419431),(1108,463901001544548359),(1109,56631426162767),(1113,53332622876737),(1115,1139548160517742812),(1116,1153060609606852828),(1118,9445777926760882086064),(1120,463922444504735806),(1121,14429905031),(1122,116011966939282),(1123,9076834030390989095046),(1124,9076834030390317572230),(1127,1044961022799421613),(1129,135254360367302),(1130,4021795574921199894565),(1131,10810269458237556883522),(1132,8560320690527531335848),(1133,454917444139032612),(1134,1031445275242807497),(1136,9445872506202488479932),(1137,55531511914569),(1138,140752589668553),(1139,50583239761925),(1141,53330676531260),(1142,67),(1143,1153045214564942025),(1144,53330676514871),(1145,53330676473909),(1147,123708951216303),(1148,6510272579),(1150,114903864623172),(1152,127008023134406),(1154,1139536614907412668),(1155,292768063391268881),(1156,9445872513899807908013),(1157,968378385771675814),(1158,1153045214564835473),(1159,103908211408944),(1160,454916894383292489),(1161,1139538264443338916),(1162,70126147164364328817721508),(1163,3800466176181140906025),(1164,4362510386),(1165,1139528917520589001),(1166,1035941177416278159),(1168,16846143703),(1169,4362526773),(1170,35738289143825),(1171,9445795942808658911401),(1175,35738154885168),(1176,8781695141207319584934),(1177,14899429439),(1178,127008023060627),(1179,103908211294240),(1180,127005875388585),(1181,12684025909),(1182,122060220833975),(1183,981901280825409620),(1184,123314344747336099095494722),(1186,32038969460250520578236422),(1187,262470492037476332793527459884),(1190,927845989125062799),(1191,144294679032498808326202026140991415001134),(1193,118211795796151),(1196,549493036716564530),(1199,140752589668497),(1200,140750441807933),(1204,9445872504002324045969),(1205,55528894382121),(1206,121510263587013),(1207,495452590436966473),(1208,495452590638293065),(1209,1153060607593193645),(1212,1639365795270721604),(1213,10256777048639016419346),(1215,14899929223),(1216,1108009217821393103),(1217,1040455223679312073),(1218,7382720599),(1222,53332622811168),(1225,8412679160296561352741),(1226,1135017066924613713),(1227,1071984268623061157),(1228,262460819745340580137078677510),(1230,60479649800254),(1231,1008926177124515936),(1234,1153060608667254963),(1235,55531042127945),(1236,47834259382345),(1239,1648378493358686257),(1242,51681207705638),(1244,9076870068535266394247),(1245,67077122302031),(1247,3800484190580187258921),(1248,463904850171043881),(1250,56630956449865),(1253,56628540211241),(1260,97311141625911),(1261,7382507579),(1262,17613609726801645310645872814238875652),(1265,1139534415213011140),(1266,109412279869574),(1268,2150158271677774283444292021501996),(1269,436895898468458528),(1270,262474118076930293647676858374),(1271,105007723020320),(1272,52232104517700),(1273,1819512527936544812),(1275,999918976527122574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2672323,get4 s2672323 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2672323 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e404580330b61 0x52431c84230c72 0x6041ec40b9808a 0x215c1bf831708c6) (w 0x1140c884bb00ee 0x18dc34985ef0ba6 0x77430440778172 0x1de05c863700ee)) (q (w 0x50c176877d04f5 0x1c7c0d28743082a 0x7cc03486b509e6 0x112a05cc3b30e5e) (w 0x5261f8883f1082 0x1364212833d0add 0x10b424a849301ce 0x77621e84c10502))) (q (q (w 0x4840ee81490be5 0x86410e81f502a6 0x20dc47c81d31016 0xa4c05c85e110a2) (w 0xecc1ee8303131a 0x1e2c1d983cb011a 0x20dc47c83fa8293 0x52437a83b310a2)) (q (w 0x52603b8045011a 0x202c10e815f0621 0xf744c6809903a6 0x17c4329869f0526) (w 0x182a0eec3b3011a 0x1140a481dd00c6 0x7d42c3404580ee 0x17bc3c581e08293)))) (q (q (q (w 0x11602280770d26 0x17a40c0826f11f9 0x17cc120825d04be 0x7940f1812f0a96) (w 0x22e437f84ad09a6 0x17ca03bc5bb08ce 0x604019805b111a 0x13440bb831d0bc2)) (q (w 0x1efc1ed808b0b3e 0x178c1d98077070e 0x16e02284670b76 0x147c40281f70e31) (w 0x6bc2e0407782fa 0xbcc04241af8302 0x6be0d781dd85ee 0x18ec318887502f1))) (q (q (w 0x97c03b81af0c2a 0x644350812f04ba 0x119c4d2883711f2 0x1bfc0e484d3094a) (w 0x22e426684f103d6 0x192447e41af8766 0x111412084910c06 0x16fc389854b08c2)) (q (w 0x119c0f181e5025e 0x22e426a84ad0dfe 0x13b423a81af0ad6 0x6be1d988b9099a) (w 0x64c28f884f0a15 0x20dc0be880500ee 0x8163ed827680ef 0x2c161808b0c85))))) (q (q (q (q (w 0xe6c0f28205001e 0x22c00942058746 0x5dc352800f0016 0x133427684750922) (w 0xecc23382050f96 0x13c09a803a840b 0x7040e1807e809f 0x4d6027817103d2)) (q (w 0x21bc27641c18322 0x1f2c44584cd019e 0x169402082cf0382 0x8142e1881f0116) (w 0xe8c1cd83b308ce 0x16fc0c0803c8383 0x27413841c383c6 0x13b423a84910d4a))) (q (q (w 0x70c3e584ad099a 0x70e1d1839b08ce 0x222c256834d019d 0x10416782d10f96) (w 0x17f440f808b0b4a 0xc0c0e081c30b86 0xe6c1d183db07ae 0xecc23381af070e)) (q (w 0x200202dc04500b6 0x16f4248419b8336 0x11d4046821d02a6 0x22e4266846709da) (w 0x6be1d986ff0392 0x16c0d783870ed5 0x7fc022405b808a 0x5a406741af80b6)))) (q (q (q (w 0x70e13782988383 0x1a84120825d0cd6 0x16c0c8812f0d2a 0x22842d741e9808a) (w 0x85c04481eb03ba 0x97c241884d043a 0x25cc168819b05ba 0x22e426981e90c12)) (q (w 0x17bc2e9804508ce 0x72402d81af0c6e 0xbd4180804e8337 0x54c0af884d0b5e) (w 0x10409a404f8e9a 0x13c04485af063a 0x18dc2f784670c12 0x16bc18e82ce809f))) (q (q (w 0x2134024821d0112 0x215c02782d10906 0x119c0e4819b0746 0x18dc2f785d3008a) (w 0x3ba027c05b035e 0x9bc4b7841d093e 0x1a5424a84450cd6 0x213423a847f05ea)) (q (w 0x27a2077c21d02a6 0xa6c14c81ef03ea 0x11d413784ef130a 0x10d4248866b0d2a) (w 0x46c4b48171088a 0xc7402082cf019e 0x74c07780890b5e 0x174c34b864f08ce)))))) (q (q (q (q (q (w 0x6dc310404185c6 0x9a2077c1eb03e6 0x86c04485af063a 0x3c4063804901de) (w 0x3040678483109a 0x1043048271014a 0x12c426683a310ae 0x222c37f84a5095a)) (q (w 0x6bc31b804f0f96 0x119c02d85d30bde 0x204c2d24041808a 0xf6c1eb808b0606) (w 0x12644d85be808b 0x104027c4fd0bc5 0x1e9435e405b879a 0x4f409089f30166))) (q (q (w 0x2ce0e9874d0432 0xf7404c85690dee 0xecc4058851131a 0x17c42fa85e50006) (w 0x15aa077c05b011a 0x13f431c80ef0e6a 0x15aa090c3cd0082 0x15a42c480ef0252)) (q (w 0x18f440583dd0132 0x18e41d9898d0c5a 0x2661e6804109fa 0x126c16588551065) (w 0x15ac0eb896b0b96 0x1e403a83d706f2 0xecc31680990242 0x10427e863901de)))) (q (q (q (w 0x1e40cc4075879a 0x48642882948133 0x8cc046898d106e 0xfe01f82ce8253) (w 0x1d407783b30251 0x2341d9812080eb 0x7540ac821c81df 0x6c3ef89448243)) (q (w 0x4a60bc87c9019a 0x1b3c22e8475091d 0x119c21a83f5025e 0x111446c834e826b) (w 0x18ec094863104ba 0x18b403a85fd026a 0x1041d984fd0c7a 0x1f9c4244129879a))) (q (q (w 0x1abc06380d10d6a 0x4a20bcc3b302f2 0x16c405856900c6 0x1f1427e863d0c5a) (w 0xf7418183db070e 0x4a61e680410766 0x66e276814508f9 0x162a0d7c4990d6a)) (q (w 0x7761ab8359003a 0x4a609483b31319 0x15a42c98179035d 0xf3427e804082f3) (w 0x15a42c981ae83d3 0x1e40ca856a835f 0x5e20ffc4a107ae 0xcd40ff8309060a))))) (q (q (q (q (w 0xfca0bcc63d11da 0x31c21686150346 0x10d437080a501e6 0x5e435783590c76) (w 0x1d41e6804108ce 0xecc0f4805b0252 0x4c4022881e80b7 0x30c40e80990256)) (q (w 0x29403184b30bfa 0x83c233884b0806 0x13f4318825d088a 0x1d41e680410766) (w 0xd72022c05b0252 0x1abc137849d038a 0x17cc031813480b7 0x3bc47680d300b6))) (q (q (w 0xc1441b85690a6e 0xf6c1ee838b0606 0x14a4476804500ea 0xf6a04cc7910766) (w 0x3ba069c3ad0716 0x17a41d98671131a 0x26602288ed0132 0x2374031844511b1)) (q (w 0xecc12e83db070e 0x11404680750132 0xfcc0f5822a808b 0x13f444484cb087e) (w 0x58a03ac04502e6 0xdc2e6409989fa 0x11427e807502c6 0x1e603c873880eb)))) (q (q (q (w 0x1b7c34e40ef87ae 0x7ac22641298c46 0x8b411581c90257 0x4d6022817309fa) (w 0x13f409a85bf02c5 0x14d209ac04500c6 0x145439c41798172 0x1fac41b8805016a)) (q (w 0x10fc1f981f902fa 0x222402286390c76 0x13cc0a187f6816b 0x1ce439e81f303a2) (w 0x222405a883710a2 0x4d4476804501da 0x1abc4d48680816b 0x13cc35a80690286))) (q (q (w 0x15ac0f98747136a 0x4d402280ed016a 0x2d609a804502f2 0x185436f81050c75) (w 0x2cc02d8128820b 0x202c40885690a66 0x1f14428883701da 0x26ec2b640b3931a)) (q (w 0x16c24c83350a66 0x2ca094c8370d5e 0x2ce08288ed011a 0x1bf436f80630c19) (w 0x3b4476898d0252 0xc0598105011a 0x2ce05a8135008a 0x1d3410c813d129d))))))) (q (q (q (q (q (q (w 0x14d4428880b03a6 0xf743e2883711da 0xdc30140b5931a 0x4d405980b500c6) (w 0x23429a40b5808a 0x4d402280b3016a 0x2d627e89268167 0x1ce404b81f90fbd)) (q (w 0x20dc2b480b50bfa 0x23b4223846706b6 0xf741828303131a 0x1141ed838b070e) (w 0xc42d040978166 0xc3c04b835b1246 0x25e059804507ba 0x13cc4c281d7128d))) (q (q (w 0xc1424784750e72 0x1e41eb83030612 0x18f42d285fd02ea 0x111c233835b00ea) (w 0x23405988ed008a 0x18ea04bc0970116 0x1832094c8490442 0x1a6209ac5fb074a)) (q (w 0x4f44d781610de6 0x4d40e9874d0432 0x15242c6805b0252 0x20dc157854d0a72) (w 0xe1c1c580b50c5e 0x26341818305061e 0x3b41a883dd07b6 0x119c223829311da)))) (q (q (q (w 0x264082405b86b6 0x114128805b011a 0x14d202dc0970166 0x25e2238467016a) (w 0x2cc1ee830300b6 0x2d602d80b9008a 0x1d418180ef0bf9 0x2cc022835b012e)) (q (w 0x1d605a808d00b6 0x1c2204bc303012d 0x1bec2be81d313de 0x186c04b800300be) (w 0x16c1ee8075006e 0x4a04bc0450166 0x1c2c02f80b38062 0x234045872b0a6a))) (q (q (w 0x11402d8075012e 0x3c00580b2808b 0x41c186854680b7 0xecc0224075929e) (w 0x25e1868392808b 0x1a542f787490c41 0x11402086a7008a 0x90414c40b39046)) (q (w 0x64c0558610816b 0x128424e8337107a 0x1e0a05cc6af0f92 0x1564189825702be) (w 0xb1c2a6856d0aee 0x193c00181c30536 0xee4137878b0d2e 0x1a9c33580b9076e))))) (q (q (q (q (w 0x17bc0cf81d3008a 0x11402086a70c12 0x83c05287b68173 0x1e2c34980b904ba) (w 0x10435385ef0c12 0x11434a8063008a 0x13a2020c8230166 0x10402286370d4e)) (q (w 0x16fa05cc8230167 0xd4c25140ef90c2 0xfc44b888c109ce 0x4a640787ce820b) (w 0x1fc409481a10209 0x4a601b866a820b 0x41602281f3020a 0x210c14b82cb1065))) (q (q (w 0x1ecc1c1870c826b 0xedc09a82450ad2 0xab40f5811b1182 0x50c23b80c7035a) (w 0x1a5c13789710fe2 0x41409486210ba6 0x1140f080450d26 0x208c02080b911da)) (q (w 0xe7c02982108173 0x2e4353805384a2 0x2ce05980450082 0x44a082c709104d) (w 0x18840828571016a 0x11413785d31246 0x10402280370cd6 0x14a059c0b30172)))) (q (q (q (w 0x2e4059805389f6 0xd6c30440b38082 0x11402080b90166 0x14e02080b900a6) (w 0x10402f802d0b31 0x18c02281fd00a6 0x7bc0e682188083 0x2ce0fa8216808b)) (q (w 0xf7205ac1ef0e01 0x178205cc30f0116 0x2b446d410583e6 0x6c425b87968227) (w 0x13ba094c8370986 0x115422c812903d6 0xd1a094c68b0c4e 0x12144cb41358e8a))) (q (q (w 0x50e08482b10642 0xf920b0c0c913b9 0x3a20bcc3bf072e 0x3a621584290052) (w 0x18d20c9c39907cd 0x117a0d0c6330082 0x28c25c41a38112 0xef40c941c38142)) (q (w 0x11bc0f284e48327 0x18140018606838b 0x7a6001857e83c3 0x2c2e881ef8082) (w 0xc2e741ff801e 0x92442142058ba2 0x88612384ee841f 0x32e065882b01e9)))))) (q (q (q (q (q (w 0x1e6a116c1d7016d 0x4407e82390a4a 0x1fe42e840fd801a 0x91626183688467) (w 0x9a643e8003127d 0x81626887f90409 0x81426880410465 0xbc40068290840b)) (q (w 0xfb4191893e84e3 0x13fc1f383bd012a 0x13fc1e183e684f7 0x3416184a88503) (w 0xe641d0831b07c2 0xab627f87c0852b 0xa041a182950071 0x243401c4281855a))) (q (q (w 0x13fc1cf87c70782 0x208c13d40398502 0x1a9201cc2810072 0x76c15e81e30092) (w 0xe627f80390322 0xe427f810f02c5 0x170439c85be83b7 0x8143eb81c904ee)) (q (w 0x58a0dac1b509fe 0x64c0ed81b50586 0xd9201cc03909fe 0x1f0c01c41b585e2) (w 0xf0c472403989fe 0x1dba01cc4ff0072 0x15c40d841db894a 0xcc301427b8986)))) (q (q (q (w 0x79408c42818b42 0xa56101837683cb 0xab625284af102d 0xd8a0abc1570621) (w 0x187215ec23b047a 0x18d2165c61f0006 0xb760d082cf8006 0x3940ad81510d8d)) (q (w 0x10433c41098212 0x12744d341518006 0x10ba089c11302b7 0xa0c176c09f0146) (w 0x8e2178c5d1097e 0x12fc49a82a5043e 0x1040f0421f8506 0x11aa17bc60705eb))) (q (q (w 0x27c3ea430d82e6 0x1de42e743118146 0x7cc16481c30672 0x27c25f842f04ce) (w 0x211c2bd87330146 0x3c04e81ef0b22 0xce40e142c98016 0x1774164857c8387)) (q (w 0x165a164c00b001e 0xc4e0f581b703e6 0xc5e00580a1001e 0x1a18dc25f04c5) (w 0x1e051809f0016 0x2c2eb82c90b01 0x7bc2ee42c9801e 0x2c19ac5d1063b))))) (q (q (q (q (w 0xab40e14337801e 0xc4c005800f0afe 0x3c2c0809f0142 0x28418942ad8016) (w 0x175c25f8581013e 0x286007800b066e 0xa7c3c284090ba9 0x47c44043138606)) (q (w 0xf3c10c821b0292 0x15bc4bc877707aa 0x10c42b4843f0b12 0x15ec1248297060a) (w 0x2c007874f086a 0xf9219ec5d90b92 0xb0c1d082d70626 0xcf42e983c3105a))) (q (q (w 0x12fc051809d0bba 0xb5e1a1828904ce 0x1602189c5790775 0x12fc18882ad05ae) (w 0x15f416483370bae 0x286050800f0016 0xb0c2b082c50a99 0x21c00e830104fa)) (q (w 0x43c2cb820b0d7e 0x3c2ec85c9022a 0xdb419f87f90016 0x70c1da85cf067a) (w 0x198427784f30e9e 0x1c5c2e98351013e 0x10842be85d7083e 0x160405084750592)))) (q (q (q (w 0xc5a043c00b001e 0xeac043410f813e 0x160423a810f09e6 0x28416485d7083e) (w 0x3c19a800f0016 0xbfc1b240878016 0x43e21e82f08143 0x2c00785dd03de)) (q (w 0xc72043c0870bae 0xa5a0e1c00f0016 0x20a2105c8ab04d6 0xf2416142ad84fe) (w 0xb5e47885d28593 0x16041e1865106c9 0x3c00580870b2e 0x2c2cb858105ae))) (q (q (w 0x20ea043c1c9001e 0xb5e06881f310d6 0x2c2c880870091 0x22402d4087801e) (w 0x1240e481f30432 0x165c2c080870b76 0x1fe40e1800f0016 0x2c00781c30b22)) (q (w 0x27423384088093 0x74c0c5405b8146 0x3c0058830810f 0x70c02482330b02) (w 0x1072024c00f0016 0xd1a0c5c0d704e6 0x64403241c38666 0x8ce1a1800f00cb)))))))) (q (q (q (q (q (q (q (w 0xa4415d82fd13ed 0x454005800f06c2 0x9ce1e382c8822b 0xd9c08a82a30e81) (w 0x17743e6827306ca 0x9ce19c80a3013a 0xaee051809d0b1d 0x174a139c40d04e5)) (q (w 0x4c1d583c30172 0x231c08a803106ca 0x143c2dd80370afa 0x103419c82730af6) (w 0x8cc2bf800b001e 0x456005800f0b22 0x45420680530bb9 0x173c001811480a7))) (q (q (w 0x1fe419a405380a6 0x2c00780530b2e 0x14c07785dc80a7 0x2743d140538092) (w 0x14c2cc41158146 0x106445384168467 0x3c005823284e7 0xb2616a83e68467)) (q (w 0xfe2178c39707cd 0xbfe24e83870e2a 0x11a15ec3ab0579 0x72c3864047878a) (w 0xc0602e85908397 0x1b42188c02d0b21 0x16d41a24317811e 0xcd62348402863b)))) (q (q (q (w 0x806100818d019d 0x1ea2050c2fb0141 0x110217dc4bf0512 0xb1c12b4337873a) (w 0xcf6280844284af 0xd241a382410c31 0xd4e1de882c869b 0x12a21abc3c704bd)) (q (w 0xb5401e43598786 0x1b72179c37b05e6 0x14941b4435d896e 0xce448d879f078e) (w 0x184c1a882f486c3 0xc9619286b285eb 0x1f0c1f484410079 0xbdc30943638326))) (q (q (w 0x181c01c861286ef 0xa344a942f585ea 0xc8619088bc86f3 0x59e0b382770d49) (w 0xda21bdc4690029 0xdfe25f85a7051a 0xdb21c1c65d09c5 0xbcc0da43938986)) (q (w 0x13404041b585ee 0xc0c1ef808b0b42 0xf41be82f3070e 0x6d41f4860905aa) (w 0x3444da404d8c26 0x119423d85128103 0xfe41fe81271066 0x18144f18608836b))))) (q (q (q (q (w 0xb34163824f07ae 0xb36120861305ee 0xbce309836305ed 0x12a1bec83d1151) (w 0xf21d2c4fd04ee 0x86a1d6c3c70792 0x23e2fd81f3011e 0x14bc0b6818d04f5)) (q (w 0xdac1f4416d8b7e 0x182213dc2f70422 0x17f40b6827b011e 0x14bc0b985a109aa) (w 0x54c17b85bf02ea 0x242c0f58760811f 0x106c06380d10bf6 0xda413d82670c12))) (q (q (w 0x59a0b6c5df05ee 0x17143fd416789fa 0x18320bac2f70c2e 0x12cc1f783f502da) (w 0x1b3c25384ad096a 0x54c2228467011e 0x23e2df81670bfa 0x5b6233893709c5)) (q (w 0x9ee24e83ef09b5 0x9cc00f80d90acd 0x13ac13d84170832 0xf7c1ed849505ce) (w 0xa4c1a88387009a 0x103c304844508ce 0x3b40ba8605011e 0x17ec17b86d70c1a)))) (q (q (q (w 0x1d9c03d843881b3 0x36427184ad09aa 0x7ac22284670b7e 0x1c9c202407b8bf6) (w 0xd2a06cc4ad0ece 0x1e241c384030482 0x1ec2ef80d902da 0x7ac0f981f50bf6)) (q (w 0x119c10e821b0392 0x1ee0ba8605088a 0x23c207808d0c11 0x127442e894e81b3) (w 0x11d439484170272 0x99c141848f0c1a 0xf7c1da88670606 0x17fc1c880450f1a))) (q (q (w 0xbdc40682930c1e 0x103c30480d900f6 0x11140ba8605011e 0x1343da407b88ce) (w 0xc8424a8765007a 0x1ec2fe84fd074a 0x16fc2338445011e 0xbdc1d6836480f7)) (q (w 0x23e15882f704fe 0x183c2ff80971125 0xfa41f140978112 0x3663048489064e) (w 0x183c10c80970d75 0x9fc1d580d90116 0xa0c306847909d6 0x2794390409785ee)))))) (q (q (q (q (q (w 0x181419c891b0a4a 0x5b617b82850b7e 0x58c2fd80d10bbd 0x106c27e85bf09a2) (w 0x1ec30583f104ce 0x5d617b82830c1a 0x182c36680970bfa 0xa0c306826700f6)) (q (w 0xe1c0b6409785ee 0x364045878d07b6 0x181206cc2f704fe 0xf0c48d86090aca) (w 0xbdc04b80d9075a 0x20b429240978b42 0xbdc26185bf08da 0x81c0c681b681b3))) (q (q (w 0x16fc0b48171019e 0x3642fd416d8986 0x5d42fe85df1076 0xbdc141860d04ce) (w 0x364151848e81b3 0x177c41d85fb02da 0x106c06380970652 0x182c366847507e2)) (q (w 0xa0c306826700f6 0xd40ba85fd05ee 0xd404b40d9812e 0x3440b685fa806b) (w 0x99c0b480eb0836 0xa0c30683f1050a 0x25c03d860b05ee 0x124a0b4c0350bbe)))) (q (q (q (w 0x99c03d860b0c52 0xca417b82830c1a 0x1eca0b6c169012e 0x149405482cd06de) (w 0x118c236883f1086 0x105c4288475091e 0x5a40b684fd0bfa 0xfc413385bf0bfe)) (q (w 0x182c17b82830c1a 0xeac04b832900f6 0xa8c01a85df01b2 0x182424482f2806b) (w 0x25e1e3836480f7 0x18143c6808b0501 0xbdc04b803d1236 0x219c03d80350526))) (q (q (w 0xd6047803505ee 0x236c107811711a9 0x23e121878e807b 0x20cc1da83050f0d) (w 0x25e01a86030bfe 0x49c04b838f0695 0x180c40488db07f2 0x66c2784097806a)) (q (w 0x25c24e891081b3 0xd4301860b0ef6 0x22c01585a0812f 0xff409388331016) (w 0x18341f888430416 0x98c1bf85a7058a 0x1fec1a7805f0482 0x17fc04b86050672))))) (q (q (q (q (w 0xbdc30580350c06 0xc141eb407b80f6 0x1341f34117876a 0xa34480416987d6) (w 0x5d6261885882db 0x184a0cdc02f0c05 0x17c2d34207806a 0xb5c17a85fc8417)) (q (w 0x177c4a9860d0bf6 0x82c016802302da 0x66c10542738672 0x168443380b88337) (w 0x17c2d3802b0046 0x2e613986090336 0xe120cdc507066d 0x47c10d420b93ca))) (q (q (w 0x9ce0f985f6823f 0x6da13dc3b30f89 0xd9425b82670aaa 0x104323427f86ce) (w 0xa1c15542818cc6 0x4dc3c042878982 0x10dc1fa80c1080a 0x4de1fa80c104a6)) (q (w 0x16425c81c70fc9 0x1660c483f50982 0x3940678061026d 0x13043a58059001e) (w 0x177404e884680b3 0x39c3d8860080c3 0x3960c483f50982 0x3942bf80030b21)))) (q (q (q (w 0xaec00340e580b2 0x97c19a800c800f 0x6dc0e384b90676 0x33c0c48427051e) (w 0x1c1fa875b119e 0x4de23f84c101ca 0x160a0dbc239080d 0x4dc21780e708ce)) (q (w 0x100c26083f500b2 0x10bc07381b710ca 0x1c02c83f5026e 0x8ea09bc4c101ca) (w 0xfd4215842901ce 0x1304072800700b2 0x100c24382a4836f 0x4dc143825d0476))) (q (q (w 0x13040728007036e 0xaaa003c05907ea 0x13b2072c4c1051a 0x8f425c84cd057a) (w 0x130421482ed08ea 0x1c07280590312 0x16411d413787ea 0x1c09b83f501ca)) (q (w 0x27408a891480b3 0x18c09b828300b2 0x1dc2003c3f5000e 0xe8c2714059867e) (w 0x1e21a800681cb 0x17ac08ac0030bd9 0x6de1248518826f 0x155a0e3c05f0571))))))) (q (q (q (q (q (q (w 0x52129c1e309fe 0x1c02143c46712da 0x1cea022c0450a52 0x1114202428f8936) (w 0x28c04e82a388ce 0x28e1448716813b 0x215a155c39f0f8d 0xf0c49e42cd873e)) (q (w 0x12e27e804a85cf 0x1ae2128c2510cb5 0x11542a142ed89fa 0x60627e818085e7) (w 0x87a07ec2c301f9 0x92418e421f813e 0x253c08181568587 0x55e12d837a8207))) (q (q (w 0x3a20eec83703b9 0x3a6247842b028e 0x8f40a3c2450b2d 0xc6442d42458476) (w 0xc33d42f58646 0x27aa190c687063b 0xb3c31943298612 0xfd421b86d8859f)) (q (w 0x1ffc3e54335897e 0x238219dc4fd08ce 0xa7c074433f89f6 0xfd425f8429017e) (w 0xdbe21a80150dc2 0x1f021bdc089120d 0xd62164c3c30592 0x19f21acc7170046)))) (q (q (q (w 0x33a1bfc0030082 0xe9625a818d0122 0xeb62fc80410bd5 0x95e14d82570531) (w 0xbc214cc0030d05 0x1742c142f1877e 0xeee06886b6876f 0xf2e0c4805d0825)) (q (w 0xb7e198833305bd 0xd1a1eac05d0e59 0x45c16fc34b05be 0x1a0c33a80190d56) (w 0xf0c4bf43d980c6 0xc34883d90d36 0x1aa21ecc0630d06 0x1cc21f0c26b0fba))) (q (q (w 0x18fc13e43e38312 0x25042b6852d0ac6 0x200c124824b07c2 0xe3c4ca85170536) (w 0x1a4433186ab0712 0x92e2db86750006 0x18ac12587170d35 0x6f4011802107c6)) (q (w 0x17e40c8802f07b2 0x1a4400c800907aa 0x6f603186830006 0xed40a481210089) (w 0xeda022c8b3011a 0x14844bd41bd837a 0xcc419982af128e 0x8d414d424b8942))))) (q (q (q (q (w 0x184c05c82f6846b 0xe262df850884fb 0xd920b8c1710381 0x1ee403d41c18782) (w 0x3b417b80a307d2 0x202a03dc6090c26 0x180c022c045011a 0x17fc3078613006a)) (q (w 0x1ee03d83b78c0a 0x17f41eac4d10c25 0x1ee13e85bf00f6 0x10fc04b81090749) (w 0x24e405c86050b7e 0x184c03d85df05ee 0x1ec1c4860880f7 0xc141ee407b86ee))) (q (q (w 0x183c02285de8213 0x11610386030bfe 0x15c43f780910c15 0x11438e81b1018e) (w 0xd9425b84b304ce 0x78426185bf10fe 0x182403d860d0686 0x5a427d8612808b)) (q (w 0x22cc3044045808a 0x78402283ab0786 0x9f430240458686 0x4fc20e4045808a) (w 0x13f4012407b8276 0x17f42df83d4804b 0xe0443f4045808a 0xa74184824a8123)))) (q (q (q (w 0x2944008241068a 0x3444e580f3023a 0x177c2fd85ff0c1e 0x180c1a88605008a) (w 0x18341c889bb006a 0x1bfc45c812f099a 0x13f4302809708ce 0x18340c582de825f)) (q (w 0x45c248828708ea 0xe1c026846702ce 0x13f4301812f012e 0x17ec30785bf006a) (w 0x182430980450c0a 0xedc2ef403583c2 0xd630480350bfa 0x136250833312f5))) (q (q (w 0x181201ac27d0069 0x6c16f4097868e 0x25c25081a5034e 0x180c08b86050c1e) (w 0x17ec30480b9040e 0x16fc04c4097808a 0x17ec0f985fd006a 0xe4404b8613008a)) (q (w 0xddc30480b90c0a 0x1162ac8254806b 0xd417b84fb06c5 0xbf448e40358c26) (w 0x75c1748946812f 0xb1c39c86b509da 0x1dcc1a584990662 0xc0205cc39107ae)))))) (q (q (q (q (q (w 0xf6c04585ad0056 0x4b2097c6850722 0x5a62e881e309fa 0x21f20c5c4fb0e35) (w 0x137a0f0c31f08ae 0xe8443e41818302 0x78c01a42078732 0x34414784ee84ab)) (q (w 0x2604006427d83e6 0x10d4467428f86a6 0x10418e42c787ea 0xbde27d872485d3) (w 0x1db40a9896104c1 0xa6614c869084c3 0x6b2096c1e30259 0xc33e42fd8042))) (q (q (w 0x5bc111431d8d12 0xd218fc2030dce 0x6f401a435386ea 0xd8e32f8490837b) (w 0x1a121bac37f0d11 0x130c1b0437782a2 0xba6174868686c3 0x7ee083855303f5)) (q (w 0x10ca1c4c08d0eb1 0xdec2d743a582fa 0xf5613985aa876f 0xf662f482490bd5) (w 0x1c021f0c74f0e01 0x134c13443e5839a 0x1204155887287d3 0x15c11c43ef88fe)))) (q (q (q (w 0x251a1c2c34f070a 0xc33443fb8486 0xef40c343fd8cce 0x134c1cd820a881f) (w 0x66c3c981868417 0x157c2fc419b85e2 0x18e03180348827 0x17b4001819b0bd5)) (q (w 0x104c1f6419b8a0e 0x141c3e18507064e 0xab42f6419b8336 0x8142fc44138006) (w 0xeb42f644178bc2 0x24c2209c413055a 0x1ad43b94419887a 0x89a20ec19b0bde))) (q (q (w 0x13c113c22b10f6 0x7ac2fc820d0b76 0x239c286422b883a 0xccc026851b0a9a) (w 0xe442f080d7068e 0x17d42f285f9040a 0x17bc1d7847706a2 0x107611584eb0336)) (q (w 0x105e20b875f0ddd 0x8ae11584eb083a 0x13ac1eb8303043d 0x12cc0638391082e) (w 0xa0c25f84290832 0x11d411585f3087a 0x1b6a10fc19b0bde 0x17c2115c935118a))))) (q (q (q (q (w 0x178419d8947049e 0x90405281230392 0x65410289bb09de 0x1264198834b0a22) (w 0x1bbc3b985f90942 0x17d42f2822b0be6 0x17bc1c8821f0b76 0xe120cdc1150336)) (q (w 0x134c1e3821f8dc6 0x17b419c891b030e 0x16ec2fc83ad0f7e 0x8ae209819b0bd6) (w 0x23ac10d807b0d75 0x15342c680d880f7 0x1ea06cc305079e 0xc1d6407b89d6))) (q (q (w 0x61c1d08440870b 0xc8c17b43ad8f86 0xd9401487ba85ef 0x422014c87f0e3a) (w 0x149441443b18762 0x104e2dd8657030e 0x65220bc3c9030d 0x87409e87e90ea6)) (q (w 0x10433f44198432 0x94c0fe441d8d56 0x89a20fc35106ee 0x108e2e7842189fa) (w 0xbca212c0030082 0x26d435a80c91352 0x10341d9899d0da6 0x109408c811b03d6)))) (q (q (q (w 0x107c00180410b9e 0x32600180410b9e 0x3241c285cf0131 0x712064c0030082) (w 0x1dc1c2411b89fa 0xa043f681630c3a 0x173c13b81c90766 0x1040f180350006)) (q (w 0x6bc0ee407789fa 0x107413d898d1016 0x58e1d980030502 0xd4406484d10595) (w 0x58c00180410b9e 0xdcc2d54163881a 0x324333843d0116 0x173c0b184d10c3a))) (q (q (w 0x58e03b80030082 0x221c1c281eb0101 0x173c04585ab0b3a 0xc27e80770766) (w 0x6be00184228103 0xd540b3870f0921 0x6a417486c90606 0x34428783db07be)) (q (w 0x173c1a884fd0102 0x20601a817d0006 0xd44040816306e9 0x10d424a4081870e) (w 0x27040b7846f06ea 0x13f40d781eb0232 0xba415583190b9e 0xd4040837710d2))))))))) (q (q (q (q (q (q (q (q (w 0x4b41a880030bd6 0x1bc400185cf09fa 0x20627e835106ee 0x13f40408077037d) (w 0xfca03bc0030b9e 0xd443a48375087a 0xc54155416383e6 0x13ec19383ed02df)) (q (w 0x1dc167816306ee 0xdc00183510bd6 0x1ad420a874280ef 0x2ec01a4163933a) (w 0x6760ce80348177 0xd202ec05d0069 0x77c01a41898312 0x2fe05f8034835f))) (q (q (w 0x30a060c0c10069 0x79c01a40c38322 0x7763c08034838b 0xd20efc2d10069) (w 0x1f4c01a414b8296 0x79e403803483c7 0xd2140c4ab0069 0xaa401a4237846e)) (q (w 0xb461ad80348553 0x1aa181c4010069 0x6440fe406b8322 0xd56439803483fb) (w 0x13e21adc7e50069 0x94c01a41918322 0x1e003803484a7 0xd21b7c36f0069)))) (q (q (q (w 0xf2c01a437387c6 0x4be09780348797 0xd2096c12d0069 0xc0401a416982d2) (w 0xb1e16380348603 0x138201ac3ef0069 0x81a1f1c09507d2 0x19521f4c4ff062a)) (q (w 0x148427f804d03d6 0xd1c1218331055e 0xfa4334864b0696 0xb2c1c3820705c6) (w 0xabe10286770d16 0x13fc157809503c1 0x9543eb83e283c3 0xefc43e43e389fe))) (q (q (w 0xabc27f809507ce 0x9240ad83f8877f 0x784334867705d2 0xabc27f84e508c6) (w 0x13fc27283bf08e2 0xabc1f1893b055e 0xa640adc2050596 0xabe177831283c3)) (q (w 0x142a177c40b0331 0x814348431383ee 0x5860b080f4877f 0x9121f1c98d1101) (w 0x82c35443e98092 0x175c19c828f0f56 0x87a147c983077a 0xef42eb828f094a))))) (q (q (q (q (w 0x1aa210fc3391306 0x3f2147c63b0072 0xce412c836b043e 0x87e19c825881fb) (w 0xa141b587d90019 0x17c029834f0472 0x3f610f80fd0672 0xe741cb836b0021)) (q (w 0x25fc15c421f81fa 0x3f41cf86a884b3 0x96217dc33905f6 0x87c1e082fb00a6) (w 0xe7c1cb839d00aa 0xe84292405381fa 0x141c3e040558732 0x1abc33340fd864e))) (q (q (w 0x9662288632843f 0xbee0d2849f1031 0xef6068866704de 0x18cc06480770ccd) (w 0xdc040407783e6 0x19dc0648667079a 0x13f409640818cfa 0x54438281a08193)) (q (w 0x8140d0412d86a2 0x5461a880410596 0x6b4073805f0b05 0x6b401080eb0c56) (w 0x3ae0a886830c56 0x1a6c34882e70c55 0xb9c0d043ef8d06 0xc6a200c2050c66)))) (q (q (q (w 0x13fc0c9809505b2 0x278c029839f04ee 0x187430f85c10c2a 0xb6c22e40538802) (w 0xb344cf83ab069e 0x9dc17c865706ce 0x18842e983390986 0x14c34286370cf2)) (q (w 0x14075405387de 0x54431586410d36 0x1b7414c400580a6 0x1a6c31584c30702) (w 0x56a029c3430532 0x17ba04ac3430072 0x256001809501ea 0x130c100816b0445))) (q (q (w 0x174c342862104ee 0x170413b822481d7 0x254075820509fe 0x14e00280530006) (w 0x256067818d0361 0xb3c31b83c30121 0x141a180530c2a 0x7e409e8141028a)) (q (w 0x160f5813903ea 0xccc0d4837d0dd1 0x6242e340538942 0x3ae06882fa8123) (w 0x96c23484450805 0x5060b48690827b 0x13f411381e5037d 0x56e382869082a3)))))) (q (q (q (q (q (w 0x187a0b5c4f70d21 0x5ae347816b1246 0x63626e8047040d 0x12940c68463041d) (w 0x112433486910d0e 0x19dc1808501098e 0x5ac21d868900c6 0xc0c348416b8d1e)) (q (w 0x56c13085ec831b 0x10ec34485d1031a 0xefc30f85050d0e 0xcf4347816b0c6a) (w 0xb04347415b8d1e 0x27040b4416b8d22 0x5ac2f6843b0d12 0x13d422141698d1e))) (q (q (w 0x6a625e868e831b 0x1a240d484510c3d 0x5ac2f6868f0876 0x7cc32e41a98d22) (w 0x12f4263861f0502 0x1a4427a818d02d6 0x56c342868f0352 0x52409080b482b7)) (q (w 0x14a05ac08d11d6 0x7ac0b44053893a 0x1a4426882270c3e 0x56c31a85d10a06) (w 0x174188415b8d1e 0x5ae01985ac82d3 0x3da0c6c02b0b59 0x211c34441a9814a)))) (q (q (q (w 0x6a40ee861f1396 0x6320d4c6910392 0x63618081a902be 0x6360c681690bd9) (w 0x116c2d6802b0601 0x5a60c681690bda 0x5a40a0c1410c69 0x740c2806c82d3)) (q (w 0x344075873b0356 0x7cc29f82f30a3a 0x1b61c285ec803b 0x61602f82bb1189) (w 0x8ea0c6c38b1049 0x1aa0d4c2a5005e 0xafc11f83a7006e 0x6a416a8327005e))) (q (q (w 0x61403188dd088a 0x1ae12e82bb00be 0x1b41e1897f0c89 0x6161e3841680db) (w 0x202c48c87510831 0x17d403181d3011a 0x17a404685290bca 0x1fa036c06d0bde)) (q (w 0x9e1b480270232 0x129436588b91149 0x191402f8073004e 0x46c176834f0222) (w 0x13c15a83390b76 0xe142f6806d0bc6 0xa2c0e340278bf2 0x16ec01387bf0792))))) (q (q (q (q (w 0x9e2fc83850bda 0x20740c286e30c89 0x17b419c85f9004e 0x22cc2f54027870a) (w 0x12bc36e406d804e 0x17bc27d88b70d96 0x17e42f6846700da 0x1b601385eb0006)) (q (w 0xf9c3e18323081d 0x9c09b850707da 0x1782039c06d0bc6 0x1bfc26882550172) (w 0x17942dd85f5009e 0x17e42f180270bd6 0x1b603680730bde 0x53a039c11d0ea9))) (q (q (w 0x2625f80090f5a 0xfd400487d10add 0x2614184bf086e 0xd2a003c00706dd) (w 0xfd420182410722 0x17e423380270bd6 0xe439d85e280ff 0x11c40c3805902f6)) (q (w 0x17842fc84bf07ea 0x61a02cc0c70bde 0x11cc23880cf09ae 0x17e425f83f50b76) (w 0x10ac03f80590992 0x12fc1fa84290512 0xa7c1a080e880b3 0x164201840510ca)))) (q (q (q (w 0x10a4013806d0756 0x16625f83f51372 0xd94050828d0951 0x2403683ab0b76) (w 0x25642a6400980b2 0x6c06d85310136 0x2202cc1a5034e 0x130c13f4009886a)) (q (w 0x16ec17685f880ff 0x4ec487409b8272 0x1334123846709c6 0x178c0fa84ef0bf2) (w 0x242f984790136 0x13bc26683828137 0x1fe03f81048143 0x2862f980a103d6))) (q (q (w 0x36e1218309052d 0x1c04046811f0431 0x17d41b6826701b6 0x9c2f583ab0bca) (w 0x129427583b5075e 0x104439d40e9895e 0x1782026c183009a 0x3a40e5804d0796)) (q (w 0x99c06d88950a3a 0x17d425284af06da 0xd441d585e50b76 0x139c01385eb0be6) (w 0x284275838309d6 0x4d412a404d8756 0x13c37f83910392 0x17ac036804d0bc6))))))) (q (q (q (q (q (q (w 0x119c004809b004e 0x2464250834c809b 0x17bc49082108137 0x17e403683ab009a) (w 0x12b409e8412809b 0x17a423384e3094a 0x91a050c5f9009a 0x28206dc82b0276)) (q (w 0x13ec47740a18392 0x7ac275807e81d3 0x178c1d583d30432 0x17bc1c485e90456) (w 0x28411585e301d2 0x242f9806d0756 0x9c2f5804d0bd2 0x9c2f581150bf2))) (q (q (w 0xe643e181868013 0xc2f680090742 0x17e427d80270bd6 0xcc412188d6809b) (w 0x1b02036c017016e 0x1b200dc75f0036 0x48c3b9834b022e 0x17942fa8511026a)) (q (w 0x17bc004838707ee 0x9c2f585e9009a 0x6ec06b805880db 0x7642f081010372) (w 0x17942fa820d03ce 0x9c2f580030bda 0x1aec415821a80b3 0x1642f1808d13e6)))) (q (q (q (w 0x5442f140598bea 0x16ec02c81d500ff 0xb7c03685f907ee 0x15442b484990942) (w 0xcc41a582430a9e 0xe1c08b85f50ee6 0x17ac02685ef0012 0x1662f285e9004e)) (q (w 0x1bc03e808d00fd 0x23aa037c5bb01fe 0x17840f385e313e6 0x148c02c806f0496) (w 0xcc4121854f0ad2 0x17d43b9834b0666 0xc2f685f90bca 0x241c3811700da))) (q (q (w 0x17ac2f4804d0bde 0x208435d404d804e 0x208403a40598436 0x23c410d81d5039a) (w 0x17942fa85e1020a 0x17ac3c683b51016 0xa4036c08d004e 0xf7c1d583650506)) (q (w 0x23409b80298f1a 0x241c380270bd6 0x132037c04d0526 0x1be03785e30456) (w 0xe841cc836b030d 0x17b403785ef0012 0x262fc804d070a 0x125c1c780d90539))))) (q (q (q (q (w 0x202410783f9036e 0x1be0c983ac809b 0x1d614e82e50ef1 0xe142f6806f0bf1) (w 0xb0c40488d480df 0x6dc1ef83050612 0x17c42f285e907b2 0x9c2f583910012)) (q (w 0x244036407d811a 0xd1419686db07be 0x17ac1c883850bda 0x1f4149808d004e) (w 0x1b34449807a80db 0xd9413382830be6 0x17942fa88b30756 0xe142f680090be2))) (q (q (w 0x1f404680270bd6 0x1b4127806f0bde 0x9c2f580090be2 0x17bc339806f0bde) (w 0x1b601385eb00de 0x178c0cd88e30bd1 0x1bc2f7839100da 0x242f880270bd6)) (q (w 0x2402785f88013 0x2427d85f8809f 0xe1401485ec8013 0x1f4149808d0722) (w 0x9c2f580090bde 0xc0f04009809e 0x13fc37840278686 0xe401384ff02de)))) (q (q (q (w 0x8341e6812c8053 0xe401385cf03c2 0x1b62298670809f 0x19c03483130dd9) (w 0x9bc00480eb0776 0x20433f8667009e 0x151401c802703c2 0x9e4118029033e)) (q (w 0x9e01380ef04a5 0xac401d8043019d 0x67c2a281608053 0x10e00182368077) (w 0x115c02382ab10ed 0xd22021c0030086 0x13e124834b05fe 0xc8402780430ced))) (q (q (w 0x18d2021c4fb00c6 0x16b2033c02703e6 0x19c10c80890062 0x10c01381c90c6a) (w 0xc01682368087 0x7c3bc40438086 0xb744918042803f 0x13ec4af4043804e)) (q (w 0xaac1bd85ab078a 0x19e001800900ee 0x19c1bd80bd0b55 0xdd403b802705ba) (w 0x10c00482e9137e 0x7b401d40678006 0x1d441a403b81f2 0x236c1fc80a90076)))))) (q (q (q (q (q (w 0x12741998331015e 0x19dc12489a70696 0x67c2a280670d16 0x10c00482dd05d2) (w 0xdd201dc823004e 0x13ec1958491006a 0x54c10986c9077a 0xc0d080410b9e)) (q (w 0x211c1ba4035804e 0x3dc4e58043814a 0xe9401a40678076 0xa4c03382150426) (w 0xc0d0803b07ee 0x6840208845004e 0xdd201ac0270006 0x125423a84350fea))) (q (q (w 0x16ac27d832b0922 0xfdc0a9815f0d92 0xc0d080410076 0x7cc0d04067804e) (w 0x86a034c0270006 0x6840338069006a 0xaaa01ac0270006 0x13ec48287cb04a2)) (q (w 0x2410b80678392 0xc0d0803b006a 0xc0d081f3004e 0x1ce4168406f804e) (w 0xd4004806f042a 0x9c00181a10076 0x1a4033821880df 0x68401a800900de)))) (q (q (q (w 0xd6001803b004e 0x19e0fc832f0ebd 0x1872034c5750535 0xc2d6406f8722) (w 0x13140ad40758b56 0x9c102861e80ef 0x136124804c80f7 0x134c06f844110f9)) (q (w 0x77a03ec4fb1172 0x54c248809b0906 0x17441038319043a 0x13ec233807b0c6a) (w 0x208c33b807d0392 0xfc09a81de80ff 0x81c18c80890b5a 0x19dc03e83870742))) (q (q (w 0x18d42e8807f1046 0x5a203ec1c900f6 0x13ec03d86350136 0x119c03e833f0cee) (w 0x192c01e866880fb 0xc54334403d87e2 0x133c01e407f89f6 0x26640fa84ef0932)) (q (w 0x3b44ed87e1003e 0x1254248844f08ea 0x83c46d8463024e 0x1a2c03f82930076) (w 0xfc418c82e309f6 0x18d403e868706ea 0x19a200fc07700f6 0x12844c98037134e))))) (q (q (q (q (w 0x1a1c0e989190332 0xf603e88230cee 0x210c10384630d95 0x1f8c1ba801f0296) (w 0x87410c815303d6 0x77c0e481890492 0x13ec01d861f009e 0x1f434388230cee)) (q (w 0x1b2a00fc5d10cd2 0xfc0a5820708da 0x16b419581710052 0x77c0e2801f0112) (w 0x19dc2e8804f035e 0x19a401d861f1046 0xf427d807d0d0e 0x7c1038794803f))) (q (q (w 0x7e27d801f062a 0x322014c0bf0011 0x199a01ec1bd01de 0xb4004403f8722) (w 0x13e0898008805b 0xce448d820b0a49 0x11bc4844077850a 0x206046859a80ff)) (q (w 0xac031808900e9 0x834024802f06b2 0xc1804091808e 0x67c02e823707d2) (w 0x202048c20d0122 0x2242d7805d0056 0x62a048c08d0122 0x1f5a04dc327088a)))) (q (q (q (w 0x10416540a189f6 0x6c16f40a98c3e 0x2de22386d4815f 0x164405686ed0489) (w 0x13e027857c817b 0x242bd81ef0179 0x2fe11d8716817b 0x160405f82730b35)) (q (w 0x4c00480bd007a 0x43c11940c98066 0x3661a880d78472 0x10ac06e84870dc1) (w 0x8cc28384bf0fba 0x27c432823f0092 0x9c2cb409f8472 0x10d411940dd840a))) (q (q (w 0xfb204fc239013e 0x8e4024839d0a0e 0x27c169826504c6 0x1042c1409f81b2) (w 0x7a404f859101b3 0x99204fc09f0b22 0x2206bc1e901ae 0x72412a843f0bb6)) (q (w 0x13f40bb82d9064a 0x10fc18640df8482 0x160a074c2330092 0x98c28b801301be) (w 0x124119810f0afa 0x27c2cd82390482 0x4e06b80d90af6 0x1cda030c0610465)))))))) (q (q (q (q (q (q (w 0x18411c409f8986 0x1bb42cb40138026 0x18c05681ff0ff2 0x24009805b0af6) (w 0x1862c180e90b9e 0x8cc074810f009d 0x4c02d857b007a 0x160c02480610006)) (q (w 0x5cc4b081948093 0x160c27e8049017a 0x1022027c03d02fa 0x91402784670162) (w 0x8fc01e80410b22 0x13e2c180490026 0x12402dc9230489 0x1642027c04f0b02))) (q (q (w 0x18c2c1804f0082 0xdc0648244809f 0xacc15f804f04d2 0x160c3b480490572) (w 0x218a030c23f0026 0x12942668025057a 0x13c13484fd00fe 0xae41598583057e)) (q (w 0x1602012c10b0092 0x64406180250ce6 0x8fc05b84670812 0x160c027857f0026) (w 0x12405e8582804b 0x19cc2bf4025804a 0x2642c0407f809e 0x94024858300fe)))) (q (q (q (w 0x37402d8580804b 0x13c13480250b36 0xae41598583057e 0xc20e40258092) (w 0x3e007804880b7 0x36a024c09d0095 0x13f40c0404b827e 0x24e055809280ff)) (q (w 0x2204cc0bb0011 0x10fc004409d888e 0x2de0b280088163 0x22018c0310011) (w 0x38c0044037806e 0x2f607080088177 0x312004c0fb0011 0x3b406140c581da))) (q (q (w 0x32643881b48187 0xae415f80bf04d1 0x2fe027800f0566 0x9a426182bd1165) (w 0x3c15982b9057e 0x15fc012803d0b02 0x23c06440d7809e 0x1ad442884f3092e)) (q (w 0x23e0f982490dca 0x49c41980810651 0xaf425f8599110a 0x165c026808f13e2) (w 0x2fc4cf880901ae 0x1842c0857d0492 0x941178573007a 0xacc15c82bf04d2))))) (q (q (q (q (w 0x13c2bf857b001e 0x96012803c809b 0x26d417581830039 0x20ec13e81f30e76) (w 0x344078815901aa 0x102405280030ae6 0x166404e80250b02 0x100c027857f002a)) (q (w 0x160c11f801308ce 0x8f411d8147009a 0x13c15c82bf04d2 0x30a009c00f0566) (w 0x5620384030266 0x18e4318806b0c65 0xd4401a8376804b 0x440068012809b))) (q (q (w 0x1e2c022853e801b 0x4c406140118a76 0x4a022c40905c2 0xb4009404f85fa) (w 0x18aa030c05f005b 0xdd435440818152 0x2a60208666811f 0x4a05fc0bd0359)) (q (w 0x25c04240c980be 0x50c061408586ca 0x3561bb869a8187 0x3a00bc0170dd9) (w 0xe44288400b8016 0xa9c13c400f815a 0x199411885610836 0xd2c0e1850d093a)))) (q (q (q (w 0x73c28880ab0ee6 0xa1a06bc13503ae 0x119c24686ff0092 0x32024c167086a) (w 0x193206cc3a10732 0x81430d40db8782 0x81430e40dd804e 0x1a06fc633004e)) (q (w 0xbc009400788ce 0x26010800881c3 0xf9c18c83970019 0x32071c3eb066e) (w 0xf1400640e98f86 0x3ae071833705e2 0x772076c18f0059 0xea04cc1c50132))) (q (q (w 0xc9c3d040ef80fa 0x34e04680d281e3 0x3de1fa84370d61 0x39207cc03d0c29) (w 0xd3c16d87390392 0xe6c00640e58746 0x3fe05d87fc81f7 0xb205fc203017d)) (q (w 0xe4a080c0bb02ea 0x8b409a41058522 0xb7c00088e30a22 0x15a42958759079e) (w 0xebc1da832911da 0x7ac21086aa8217 0x4a429e84ef0c7a 0xd44085845908aa)))))) (q (q (q (q (q (w 0x1062085c78d0016 0x19fc32383b503a6 0x542087c5291016 0x43c31941118016) (w 0x16aa087c6830222 0x43c1ee830f0062 0x444318410b8216 0x19d43b984a11232)) (q (w 0x4a2085c10b0cce 0x43e22c84550a7a 0x146c1a580170a19 0x5f4476801b12f6) (w 0x44431541158386 0x99c14d411d8c2a 0xeac1a3832d0726 0x2341e883d3023a))) (q (q (w 0x1ebc082411f8216 0x80c05f85a9065a 0x18c4045877301fe 0x2341d5811d023e) (w 0xc42d240ff8216 0x2fc0c78012820b 0xf5c1878105052a 0x23407f811d0722)) (q (w 0xc42d440bf8216 0x22e08580bf0116 0x22a05fc08d0215 0xfea03cc10b00f2) (w 0x2bc1a5833103ae 0x45c057c7730e72 0x67c2a286310c7a 0x416121824a81ff)))) (q (q (q (w 0xed40cf8545015d 0x2bc08886aa815f 0x2bc0888674815f 0x22c05f807901fe) (w 0x1e441b80b880f3 0x1e6045819f0a8a 0x23431981110d05 0x1c7a03cc10b00f2)) (q (w 0x1ef2045c17b013e 0x27e4dd847704d6 0x90405281c90675 0x73c0658700815f) (w 0x4d416f84990486 0xebc2ae87730696 0x13b40a281fa817f 0x4d424c86b5039e))) (q (q (w 0x45c05f855d0ee6 0xe4433983510252 0x18c205fc07911da 0x19b433a80cb815e) (w 0x19cc1a58511026a 0x1e405f803f001e 0xe9400d86ea817f 0x3fe087881503e6)) (q (w 0x15743b981050695 0x2bc1a54105822e 0x1aac31e87390dda 0x70c07f810500da) (w 0x9d447683510722 0x19b2036c079017e 0x1ce4376834b0196 0xfc33a800f1246))))) (q (q (q (q (w 0x1b603c80bf00da 0xce402f816d0025 0x2c2b88094815f 0x2fe1e48356812b) (w 0xbdc0c980db0019 0xe4431940cb89f6 0x3fe32b800c81b7 0x462067c00b019d)) (q (w 0x2c0ef41058016 0x46600583528217 0x142208ec00b0551 0x2c2b8411f8016) (w 0x4c600582ec825b 0x231209bc00b06a9 0x2c0b341398016 0x4f600583ca8277))) (q (q (w 0x1fa09fc00b06c1 0x2c02a407f8016 0x1de005807680ab 0x122a005c00b0091) (w 0x65c03381d7039e 0x1c7a024c17d0e72 0xea20a1c17b0e06 0xe41e182c90cae)) (q (w 0x1114061835e828b 0x24d409c86da8187 0x33402580f48273 0xf0c0f580848097) (w 0x1f041648270828f 0x82447b414f8e2e 0x4c408286c282a3 0x3b40d9411b8236)))) (q (q (q (w 0x13a076c4c10176 0x4c6101894d0e46 0x4a049c093032d 0x6c4f6415b8032) (w 0x1ee03d86348037 0x1a4206fc0df0d05 0x12644d3407b80f6 0x19e403c867682bf)) (q (w 0x596036867c82c3 0x19020b3c06d0d05 0x4242b4416d8342 0x426294880b1126) (w 0x48e39c81230dd9 0x24ba084c08d0211 0x862039c1d100e6 0x2340e9810913e6))) (w 0x3ee1d180fa82df 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,6442967087),(3,76473339781261803480842292),(4,1044931881580159016),(5,9445872503453977837761),(6,14631420108),(7,454916894383054889),(8,17613812585564234868748742979324551172),(9,1196166),(10,8560320698773867503657),(11,37936842579973),(13,17614339903451804111510816558892253223),(14,18445188589882958022511122521868566569),(15,1139534415144861761),(18,864746109674258496),(19,139103321989175),(20,125905154768936),(22,1196072),(24,1187880),(26,9335065928866774720567),(27,1646632),(28,139103322169537),(29,9335079445721493610551),(30,1581108),(31,954873078675644488),(32,16980287575),(33,1139536614168248357),(34,4787215711312213236697871264686121),(35,15101190279),(36,36876148658380019117391876),(37,6912598057),(38,1139463488121937975),(39,12752183442),(41,255041643134230378743746314244),(42,9335065932723656401095),(44,122105418783589237803900960),(45,876631),(46,1204276),(48,1744936),(49,1744948),(50,14228275253),(51,67073900716079),(52,2150173129678328833669552941842448),(53,15369674953),(54,7933054824773782773813),(55,954863183070994486),(57,35737819324461),(58,117661972430864),(59,9335052418626105188551),(60,7933054824773782511656),(61,123709420126272),(62,1139536614907363414),(63,9335178530960208158913),(64,14362787894),(66,1035949974515941566),(67,46733808115765),(69,968374536339439667),(71,15436791910),(72,100609676443681),(73,2150150837085366486084743296524306),(74,135252212564140),(75,126457260597391),(76,1139511322648936488),(77,1139541562978214089),(78,15638241320),(79,56631359037513),(80,139103322087612),(81,127008694264015),(84,1139520662726672456),(87,15503909077),(88,15638257704),(89,35738154827823),(90,2150175605558407404426254113800233),(91,11879702568),(92,32040113311523071429369909),(93,127005875298344),(94,100616522227752),(95,1031446924644491461),(96,125905692565556),(97,8486533710934492749865),(98,125355869642793),(100,1745030),(101,1139534415682830551),(103,12483674284),(105,53332421566529),(106,15034138720),(107,1182079708474612021998304872019809285129445382),(108,139103322218702),(109,954868680629133376),(110,1139534414206214216),(111,123709285892160),(112,1646738),(113,140752589668565),(114,76473782422044333184573493),(116,1153045214296465612),(117,17181712597),(118,15503646760),(119,9335065928866707611703),(120,123709823836361),(123,1139537714687353033),(124,100059853537332),(125,139103053717710),(126,123709488177345),(127,135254360309964),(128,127008022913064),(129,17614096561584327188257083269163991089),(130,12953575596),(131,1769972931565568044),(132,14942340134596451516481),(133,139100905914420),(134,1035941177416278183),(135,7181353025),(136,2072769),(137,454910296507981865),(138,3394588265863916740661),(139,53332488609865),(140,9445872513896452309044),(141,1153060607593291964),(142,1139548706716352564),(143,15503990999),(144,35737148137504),(145,3691421741),(146,17248821312),(148,7181353014),(149,105009669177397),(150,12819292332),(151,8265105167024954974260),(152,113262651170960),(154,50583239622709),(155,1153060607593136180),(156,15503909065),(157,139103590424753),(158,135253286379572),(159,1139528917520556215),(160,117653516058676),(161,135252211908659),(162,9445840974957111836865),(163,1035951623783383103),(164,35737282355232),(165,135252212572212),(166,1157564204669730870),(167,9445768917363275260104),(168,123708951158959),(171,127008962617545),(173,1196039),(175,67626743799881),(176,67707668218673696745103400),(177,3800466180030908055591),(178,69521167682665951664021557),(179,9298127403631153782837),(180,125908443381812),(181,117661233758224),(182,117660629762112),(183,32040113216937033827000364),(188,123709756711120),(196,12282388532),(198,262472608211071987804788867116),(201,1153060607929049303),(206,103366039732276),(209,35737685008401),(214,12752183462),(215,139100906020916),(219,486444291267928137),(222,2064436),(224,123709488226502),(226,139100905906228),(229,4362559541),(237,16846086342),(238,103366375276596),(241,124807187562548),(248,14905446628855638204448),(253,32038895686787773938122796),(254,1139537705760907317),(258,16980123831),(264,1139548160047980764),(271,64080447601127274584899666),(272,60480052248614),(282,5167980614),(283,8993275956),(291,67627347927078),(293,2150148369366570327995353840148524),(294,824215363167903817),(299,11953940565910914383876),(300,64080152453216595526197289),(303,1031444175731146949),(312,8486484173537817460935),(313,436884901674164241),(314,30240126869509),(317,53332153065504),(318,495452588222111785),(323,9335092958719869878472),(327,1035951623782580288),(330,118210453495986),(332,16913187028),(337,1139536614974365860),(341,1139534415615606868),(342,14430101705),(343,274854728797776962301364633666),(346,1153060607526346952),(347,3726679202636424126496),(353,454914145604149284),(355,127008962355252),(357,117661972742198),(359,117661972824128),(363,968330549096013865),(367,3911124121526622298118),(371,123709488275639),(372,139103523487844),(375,46733271146501),(378,1026944424730042468),(379,139103322226893),(380,135254360342735),(384,117656737464372),(394,140752589545673),(395,436884902009708561),(398,126458200227942),(399,127006546559159),(410,1040457422434017446),(416,122060220588179),(429,127006345191476),(430,135255031472307),(431,125907840344228),(433,9445795929612371312702),(434,14899929286),(439,589330793846625478553500041268),(441,118209782267956),(442,139103657705574),(443,139103255052384),(444,1040449725718257799),(445,35738288988177),(446,463924641380319239),(447,139103656788055),(472,436896997912944672),(475,8264789916149141192745),(490,64078381538763922316124201),(496,2150175601931556113567875984637996),(497,17614238570641620622588736080867328032),(498,2150158270771006118245676865667116),(503,1134959888427548726),(505,8560329635047307460663),(510,117661972889672),(511,3911146640623465406505),(524,2150158270771006118245676798615584),(534,8560329682331609342039),(536,55531042119757),(552,463906499438485545),(555,140754468741339),(647,463926290647785513),(660,53331481927712),(669,35737685041193),(670,67077591801911),(672,1819512527466643500),(674,1491011),(685,3318085),(686,3557138473),(692,14942340130748496445506),(706,17614360274996717775038350706438455300),(714,851235858467405865),(732,905329084727820321),(755,262463237818372264577114382342),(812,118209782366343),(825,53332018733109),(858,6308913214),(861,1819512527936528430),(866,140750441906359),(873,6308716599),(877,127008023134409),(880,129757876101284),(881,122060220735623),(886,3691421732),(896,262470492037476332793191841836),(899,1008906378532102197),(904,968389382095954055),(907,15101255878),(924,4026982453),(925,35737819299878),(926,35737819324454),(932,463918594737496105),(935,6510305342),(939,1139538264174731440),(942,126457326911504),(945,463926291520200745),(953,6510256210),(954,8412616123095850721344),(955,454914145604223049),(959,8412616117598292582454),(965,55529699713065),(966,53332622876704),(974,14899372174),(987,4362510372),(997,1153060609606852796),(1012,35737685041184),(1015,56631627399206),(1016,463926292795432998),(1017,1139540462862303355),(1026,51682885427219),(1029,6510305312),(1030,53332421550112),(1034,30240126918697),(1037,463926291654434857),(1038,1139527817807634633),(1043,123159597596768),(1044,14430101702),(1052,13503566157190258999342),(1059,139103724937380),(1061,139102919499972),(1064,6308765755),(1071,127008023158985),(1076,55529028624425),(1089,1139540462862303419),(1093,1153060608197230779),(1097,14942340134597927993410),(1099,1004420928095387712),(1102,127008492937417),(1109,56631426162767),(1113,53332622876737),(1121,14429905031),(1124,9076834030390317572230),(1129,135254360367302),(1137,55531511914569),(1138,140752589668553),(1141,53330676531260),(1142,67),(1144,53330676514871),(1145,53330676473909),(1161,1139538264443338916),(1163,3800466176181140906025),(1164,4362510386),(1165,1139528917520589001),(1169,4362526773),(1170,35738289143825),(1177,14899429439),(1178,127008023060627),(1181,12684025909),(1182,122060220833975),(1186,32038969460250520578236422),(1212,1639365795270721604),(1226,1135017066924613713),(1235,55531042127945),(1242,51681207705638),(1248,463904850171043881),(1250,56630956449865),(1260,97311141625911),(1273,1819512527936544812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2672323 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5c60bf81cf0329 0x19e203dc07b0d09 0x6c39e417381be 0x1b4333401b83e6) (w 0x16e02d868a82eb 0x37631880dd0cd5 0x1ec001804101bd 0x1411040df86ee)) (q (w 0x19a2002c479019a 0x91c27640a98152 0x1ea066c479019a 0x1ee06a8691003e) (w 0x2762075c50701d5 0x28605087570392 0x6c20bbc11f00f5 0x5ee26181eb06ba))) (q (q (w 0x16cc0bd81d31249 0x248c312417b8062 0x1ec0bb828f02f6 0x1a54080870682ef) (w 0x18dc088869a8203 0x40603d81770202 0x4041a881fd0531 0x4041a8808f00c2)) (q (w 0x5de02086408203 0x211c033815f0d0d 0x1bb40e580a50036 0x7cc03983f302c2) (w 0xa641fe805b059e 0x103408083cd0162 0x1e200dc03700c2 0x18400d8067806e)))) (q (q (q (w 0xa6200dc40d0202 0x18400d80738222 0x184206810100ce 0x6c07680808037) (w 0x3b627e800a8037 0x6a07fc2ad01fd 0x1034080806100ce 0x2343f4816e8037)) (q (w 0x58c4da406791da 0x20449182ce8203 0x1ce030807300c2 0x87410c815d13e5) (w 0xc1c2b481d30112 0xc414d80750616 0x9bc4e2805b11da 0x6c04780030cce))) (q (q (w 0xc601b8061059e 0x1cc01882050531 0x19cc33b403180c2 0xc403d80610062) (w 0xa6408882ce8063 0xb3a018c0610062 0x1dc1b24073840a 0x1de19c881d112e)) (q (w 0x18449186730c39 0x5c12780488113 0xed41a584990496 0x2e41c887730246) (w 0xc431e835111da 0x18404486330c2a 0xf0c0a688e4802f 0x53a024c0310c42))))) (q (q (q (q (w 0x124044c14d0326 0x6c491862b0c42 0x3c2024c031002e 0x32a02ac71700aa) (w 0x2140f58115070e 0x18dc32083c300aa 0x6c02486330c2a 0xc41a8801700c2)) (q (w 0xdc0308078802f 0x1e7401640498062 0x1a6c38b83c3012e 0xdc08880310036) (w 0xb200bc0170092 0x130c00d88c31192 0x5e01b8031002e 0x6e30e83d50c65))) (q (q (w 0xc630e88f30c65 0x23cc0e983170b45 0x1dc3204049802e 0xdf406b40498092) (w 0x18f430a84a1093a 0x1dcc1c8800f0c76 0x23b4024801b0ce6 0xcc149801706a2)) (q (w 0xbe0178013126a 0x1a5419a88690d25 0x18dc39e8451018e 0xbe00b802f0c42) (w 0x59403682590c39 0x4840b74049802e 0x43c491861b011a 0x15600b835111da)))) (q (q (q (w 0x76c32080e5112d 0x156c12b826706ca 0x7dc05380ab0a82 0x3444e0850f01e6) (w 0x18f430a86310096 0xd0c19c80550c76 0xbc05780170092 0x12403680308093)) (q (w 0x248c31b402f805e 0x322017c02f0c42 0x2462018c3390e22 0xbe4469810d0116) (w 0x24f41d584c30672 0xde406440318062 0xc601780310093 0x1fbc063808b032d))) (q (q (w 0x217c012863b015a 0xeac1a180170526 0x130c4698267127a 0x7ec1f04025805e) (w 0x225c162855d02e2 0x23b431d80cd013e 0x5c1a8819f0252 0x18c4017893d0756)) (q (w 0xbc0248031004a 0x1e2c061867a804b 0x130c07f8673002e 0xc609c8025005e) (w 0xcb431c86db0185 0x18cc07f8773001e 0x5c01784c30062 0x19c3194031804a)))))) (q (q (q (q (q (w 0x94018806d02ea 0xd44017819f0252 0xd0c09f83ee804b 0x1a52018c19f06a2) (w 0x1a4c00880f7000a 0x21c3c5869b05de 0xc433c81cb03a6 0x130c14980ff058a)) (q (w 0xd44017819f0252 0x160128637002e 0x4600b81550165 0xa6c42388ab0d29) (w 0x90c1c6870104da 0x19e404381350d36 0x2944a28019104e 0x1edc008849f0d26))) (q (q (w 0x14ec0e989190f16 0x18dc002866b0396 0x4a400b88ed004a 0x161a8802f033e) (w 0x14ec47680110bcd 0x68c00b4019802e 0x424f8584804b 0x14ec48c862500a2)) (q (w 0x248c00980190396 0x23b408f802303a6 0x43c002871704ce 0x192000c351002e) (w 0x400cc2e70682 0x24ca000c0050786 0x8c00989c100ae 0x430a811f0c76)))) (q (q (q (w 0x141e18717002e 0x600283c30032 0x5c354850f0d45 0x20c0388012800b) (w 0x7ac00683c70dc6 0x1aa400289c10186 0x200cc2ad002e 0x9d402940238222)) (q (w 0x344287867b0ee6 0x52017c01711da 0x129c1e383650542 0x30c22280ff001a) (w 0x6200ac2ad002e 0x246c00640198046 0x5c007861d1096 0x1d8c120862b055a))) (q (q (w 0x5400c86230c4a 0x143c3494019802e 0x5400c86210d2a 0x407e8139002e) (w 0x540198130802b 0x265200ac001055a 0xe1c06483d70056 0xf0c05f869b069e)) (q (w 0x27040f580850756 0x5400b86a9000a 0x24ec08d40058672 0x11bc03f401989fa) (w 0x9c404284a5020a 0x3ec41483c905f2 0x13f415a80190746 0x400a8339000a))))) (q (q (q (q (w 0x1a6c0a389c0800b 0x5400b81670d52 0xae49d82288033 0xd4401780318276) (w 0x27040f5800109fa 0xc4349402f802e 0x270428781eb005e 0x1400c84fd0072)) (q (w 0x1a52017c001002e 0x6401c802f02ca 0x1600a8001000a 0x1400cc0230c55) (w 0x19ea011c0af000b 0x5c27e800b10d2 0x540368001000a 0x8c03686830046))) (q (q (w 0x3b4349402f802a 0x83406e81130072 0x1400b80150002 0x51200ac02f0046) (w 0x12fc00a869b0a0e 0x8c0178173000a 0x1600c8001041a 0x80c14a818f009d)) (q (w 0x60028001002b 0x2041a1892302da 0x201404940058002 0x402d83b30da6) (w 0x6600b881502fa 0x163408b89c11071 0x41c1c381eb099a 0x73c08d82290f96)))) (q (q (q (w 0x5c40a81c903ae 0x19a439c813b09fa 0x16c43482e900d6 0x400b80190d22) (w 0x8e00280010102 0x8c00080eb01a9 0x10c3764005800a 0x8e000801708a2)) (q (w 0x23c4e081eb0055 0xb3c27e813b0016 0x414c80170046 0x2c00782e88017) (w 0xa6416580170cee 0xb2c00c80050002 0x2e000800501aa 0x7f4007c00100f5))) (q (q (w 0xa6406f845106ea 0x2c1e682cb002e 0x18d2002c001000a 0x19a4033800b840a) (w 0x1a44345800500d6 0x6600080d50cee 0xba4005878b002d 0x434880050032)) (q (w 0x3e1e6800e8017 0x19cc039400b8016 0xd0c348800501aa 0x2e00780010016) (w 0x10433a805f01c1 0xec420c400f8016 0x74c04686ab0a52 0x35402088ed01a6))))))) (q (q (q (q (q (q (w 0x66007800b0002 0x6600c81770015 0x406a83b30015 0x10b407380c88047) (w 0x14126808f086a 0x2c00080d5001e 0xc7c0a185948057 0xac04786a30982)) (q (w 0x10400b8023049a 0x64007800b01aa 0x112007c001000a 0xe74234834f0966) (w 0x6600b800d04be 0x5e400c80470191 0x10401285b70656 0x1a8a00cc00f0016))) (q (q (w 0x10400b80190f16 0x4ac02740198016 0xeac0e4805f000a 0x190409280e30d8a) (w 0x3c02080050032 0x6341ed400f8016 0x234008812104f6 0x214433f88ed03a6)) (q (w 0x5c00080d50766 0x460058003001e 0x2a4012803300e9 0x2c001800f0002) (w 0x87c2508918802f 0x2c001800f0526 0xee411a80688033 0x9bc4e280250032)))) (q (q (q (w 0x23b400b81fd063a 0x3c341867f0002 0x441e6800b0006 0x1a0c03980048023) (w 0xc00780110002 0x1aec05a40018016 0x2e0008062800b 0x60c00e815901e9)) (q (w 0x11dc06884790e76 0x6bc445400f84fa 0x40b440118002 0x6602e8012802f) (w 0x78c08580b70012 0x404e80291226 0x3fa004c001037a 0x6f200ec4bf02ae))) (q (q (w 0x129c07f40238002 0x3a012c2a306be 0x4240f8400f821e 0x3c3378029811a) (w 0x220c067402b821e 0x202c0a48004805f 0xc604681090a52 0x7416b82730eb9)) (q (w 0xeac37180188073 0xe430e808d0f1a 0xaa00cc0010016 0xba01cc4670dc2) (w 0xa1c00384810216 0x119c01c80c10056 0x6400585450046 0x45c018402b8002))))) (q (q (q (q (w 0xac313861b00de 0x242a2800b0032 0x187c139816a8033 0x19a2015c0190012) (w 0x187c345802b0052 0x6600485450032 0x36a014c0290ccd 0xae000800b007a)) (q (w 0x34401280a501e5 0x401e801d0c76 0x56c16f40258046 0xac08b800100ba) (w 0xf431986310c7a 0x2c00480f9004a 0x40a040258002 0xb200cc019004a))) (q (q (w 0xdfa012c00100ba 0x10d40f9874907e6 0x2c14c891706fe 0xd4400582cb06a2) (w 0xb3a015c019004a 0x40058351007a 0x660158019005b 0x199c02682d701dd)) (q (w 0x9f423a81bd0136 0x18cc00c8679004a 0xae000800b007a 0x26c00f803507f9) (w 0x440678481000e 0xb1c00581bd09f6 0xac33e801f8002 0x2c33c803d0c66)))) (q (q (q (w 0x672015c0010032 0x402e402f8002 0xd600081888063 0x71201cc0010181) (w 0x40ee40438002 0x11e000810a808b 0x462024c0010295 0x408e404b8002)) (q (w 0x13e0008136809b 0xdba028c00106b5 0x41b940538002 0x15e000813c80ab) (w 0xc0202dc001025d 0x4163405d8002 0x186000823680bf 0x24201ec0010079))) (q (q (w 0x400340638002 0x60008098800f 0x1ea032c03101c1 0x64015800305ae) (w 0x1940a74067804a 0x19c31b81250326 0x103400c803d00f6 0x19e01580030046)) (q (w 0x120427780470fe5 0x119c003828708ea 0x740f980230016 0x1a5406a803d0c6e) (w 0x53a003c0670032 0x13ec0c98065003e 0x1204067401d8046 0x7e005805f00a6)))))) (q (q (q (q (q (w 0x4400f801d0c75 0x119c01384fb00fa 0x19c01580230006 0xdc42784007800e) (w 0x194044401d899e 0x1c20680190c42 0x47c312401f8046 0x1c00c8621003e)) (q (w 0x1e003800b0596 0x11c02280390129 0x8c00384c30092 0x7e26683628033) (w 0xf8a015c019002d 0x14e1d9827b01a6 0x84402581510555 0x4627d8011000e))) (q (q (w 0x13401c80430089 0x48402986790022 0x19fc01580630292 0xa64003800b0012) (w 0xc47680190016 0x4601680098056 0xe402280470c81 0x130c00a8049012a)) (q (w 0x240038011002e 0x42402c88ea800f 0xa2004c1f3011a 0x19fc2a2801b0066) (w 0x2433340118c3a 0x19fc30e8011006e 0x19da008c5450016 0x2c31940158016)))) (q (q (q (w 0x2c33c40118022 0x196403040118022 0x4600a8011006a 0x1c00480370cd9) (w 0xed42188102802b 0x73445983df0436 0xd0c01f808d11e2 0x19400481f30e9e)) (q (w 0x15140878015002f 0x25e41a240158022 0x15a42c480370efe 0x22cc1ef83b50862) (w 0x188c037808d1016 0x15140878343002a 0x1a7200ac0070022 0x5c1d5866d113a))) (q (q (w 0x151400380091166 0x54008810f001e 0x10c41f280b48013 0x22cc0a483df076a) (w 0xe44046880b0242 0x151400a80090c46 0x260038011021e 0x126435a82af0a79)) (q (w 0x7cc1ca801d134e 0xdc007c66b11c6 0x5600386970d26 0x3c0f98033076d) (w 0x1a4c3108697002a 0x1c00885450012 0x3e1c782b68013 0xe4401b87750695))))) (q (q (q (q (w 0xf6a00ac0070c6e 0x18ea00cc3910b72 0xd9444e82671036 0x1c31c80190756) (w 0x92c218829c8033 0xb0c3bb8117024e 0x643188775036e 0x18e42a28391002a)) (q (w 0x2431b863d0c2a 0x4a004c0070022 0x2402a80310042 0x1a1c32580168013) (w 0x1a1400886350d16 0x172009c0070012 0x409681ad017a 0x224c00240018046))) (q (q (w 0x524007805b076a 0x1a2c343864b0002 0x1c3428063101a 0x2431a80130c3e) (w 0x402000c03d0022 0xecc1a882cf03e6 0x2002c00b0002 0x2c41f940098082)) (q (w 0xd44167867d03e6 0x8c00280090002 0x2a2002c0010006 0x204001824d006e) (w 0x13040d9400986a2 0xd4004808f0176 0x401183510102 0x1040114005800a)))) (q (q (q (w 0x191c1ff40098002 0xc00486330cfe 0xe01e8001000a 0x1600382e90d45) (w 0x41a8800301a9 0xb5c01b814e8003 0x18e420684fb0326 0x1a1c0038001004e)) (q (w 0xbd41f64003800e 0x13ec051819301b2 0x4001869d000e 0x362001c0070d0e) (w 0x12402780570382 0x188c261800109f6 0x1c35186870006 0xc1a880048007))) (q (q (w 0x16050800c8007 0xbdc27d819301d1 0x137a004c0010786 0x2e00084fb003e) (w 0xf34011800900f5 0x115c00240098002 0x23c1fe843d062a 0x1041a887490076)) (q (w 0x1c000802309f6 0x314099800a800b 0x54c03a802f0656 0x86410d837b0392) (w 0x1c02083510002 0x1e03283fc8003 0x1c02887f1011d 0x40f581ad018e)))))))) (q (w 0x14040803500c6 0xc1a880230082 0x22000c0250012 0x1005a) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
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
  intro h12 h14 h28 h44 h52 h58 h59 h62 h63 h64 h75 h76 h79 h80 h92 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R (R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92) u108 108)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2672323 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1584,Z2580,Z4037⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1797,(R u120 Z2839 120),Z4119⟩,⟨(R u21 Z1050 21),(R u101 Z2000 101),(R u120 Z3307 120),(R u21 Z1050 21)⟩,⟨(R u57 Z1245 57),(R u101 Z2320 101),Z3773,(R u57 Z1245 57)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1641,Z2626,Z4056⟩,⟨(R u85 (R u65 Z873 65) 85),(R u68 Z1848 68),(R u57 Z2928 57),Z4143⟩,⟨(R u21 Z1080 21),(R u120 Z2049 120),Z3430,(R u21 Z1080 21)⟩,⟨Z1355,Z2369,Z3901,Z1355⟩⟩,⟨⟨(R u79 Z335 79),Z1712,Z2683,(R Z4077 u62 62)⟩,⟨Z927,(R u101 Z1901 101),(R u121 Z3040 121),Z927⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),Z3524,(R u21 Z1140 21)⟩,⟨(R u85 Z1475 85),Z2413,Z3986,(R u85 Z1475 85)⟩⟩,⟨⟨(R u74 Z495 74),(R Z1760 u66 66),(R u101 (R u85 Z2746 85) 101),Z4094⟩,⟨Z970,Z1957,(R Z3207 u122 122),Z970⟩,⟨(R Z1205 u56 56),Z2213,Z3644,(R Z1205 u56 56)⟩,⟨Z1537,Z2463,Z4018,Z1537⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u79 Z1596 79),(R Z2592 u122 122),Z4041⟩,⟨(R u14 Z791 14),Z1808,(R u120 Z2903 120),Z4126⟩,⟨(R u85 Z1060 85),Z2022,Z3317,(R u85 Z1060 85)⟩,⟨(R u121 Z1265 121),Z2330,Z3816,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1656 u80 80),Z2641,Z4060⟩,⟨Z896,(R u37 Z1879 37),(R u121 Z2937 121),(R Z4152 u62 62)⟩,⟨(R u21 Z1085 21),(R u120 Z2056 120),Z3491,(R u21 Z1085 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2380 u78 78),Z3906,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z346 79),Z1726,(R u120 Z2690 120),Z4082⟩,⟨Z941,(R u37 Z1907 37),(R (R (R Z3102 u92 92) u108 108) u122 122),Z941⟩,⟨(R u85 Z1157 85),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3551,(R u85 Z1157 85)⟩,⟨Z1500,(R u79 Z2426 79),Z3991,Z1500⟩⟩,⟨⟨Z532,Z1770,(R u120 Z2791 120),Z4104⟩,⟨Z983,(R u37 Z1961 37),(R u63 Z3227 63),Z983⟩,⟨(R u120 Z1218 120),(R (R Z2220 u75 75) u108 108),Z3661,(R u120 Z1218 120)⟩,⟨(R Z1547 u78 78),(R Z2485 u80 80),Z4022,(R Z1547 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1609,Z2607,Z4045⟩,⟨(R (R Z802 u12 12) u15 15),Z1814,(R u120 Z2909 120),(R Z4131 u62 62)⟩,⟨(R u85 Z1066 85),(R Z2034 u56 56),Z3322,(R u85 Z1066 85)⟩,⟨Z1288,(R u14 Z2342 14),Z3823,Z1288⟩⟩,⟨⟨(R u76 (R u68 Z184 68) 76),(R u37 (R u1 Z1666 1) 37),Z2645,Z4067⟩,⟨Z900,(R u101 Z1889 101),(R u121 Z2941 121),Z900⟩,⟨(R u85 Z1108 85),(R u57 Z2070 57),Z3500,(R u85 Z1108 85)⟩,⟨(R (R Z1390 u75 75) u92 92),Z2387,Z3910,(R (R Z1390 u75 75) u92 92)⟩⟩,⟨⟨Z406,Z1730,Z2700,Z4086⟩,⟨Z945,(R u37 Z1913 37),(R u63 (R u57 Z3118 57) 63),Z945⟩,⟨(R u85 Z1170 85),Z2170,Z3602,(R u85 Z1170 85)⟩,⟨Z1511,Z2439,Z3998,Z1511⟩⟩,⟨⟨(R u79 Z657 79),Z1774,Z2796,Z4108⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1224 120),(R u37 Z2278 37),Z3668,(R u120 Z1224 120)⟩,⟨Z1558,(R u57 Z2490 57),Z4026,Z1558⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4052⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R Z1842 u4 4) u44 44) u52 52) u164 164),(R u57 Z2924 57),Z4136⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2045 120),Z3328,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2358,Z3866,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u68 (R Z190 u66 66) 68),(R u101 (R u65 Z1692 65) 101),Z2677,Z4071⟩,⟨Z908,(R u101 Z1894 101),(R (R u121 Z2945 121) u122 122),Z908⟩,⟨Z1129,(R u121 Z2093 121),Z3506,Z1129⟩,⟨(R u21 Z1449 21),(R u63 Z2399 63),Z3981,(R u21 Z1449 21)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z1749,(R u37 (R u21 Z2720 21) 37),Z4090⟩,⟨Z957,(R u101 Z1936 101),Z3193,Z957⟩,⟨Z1193,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3635,Z1193⟩,⟨(R Z1522 u62 62),(R (R Z2457 u44 44) u176 176),Z4007,(R Z1522 u62 62)⟩⟩,⟨⟨(R u14 Z687 14),Z1787,(R u63 Z2824 63),Z4115⟩,⟨(R u68 Z1021 68),(R u101 Z1995 101),Z3303,(R u68 Z1021 68)⟩,⟨Z1229,(R Z2299 u173 173),Z3752,Z1229⟩,⟨(R u63 Z1571 63),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4032 u62 62),(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u79 Z1585 79),(R Z2588 u122 122),Z4038⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1799,(R u120 Z2842 120),(R Z4122 u62 62)⟩,⟨(R u21 Z1052 21),Z2011,(R u120 Z3308 120),(R u21 Z1052 21)⟩,⟨(R u57 Z1248 57),(R u101 Z2322 101),Z3774,(R u57 Z1248 57)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z1653 u80 80) u92 92),Z2630,Z4057⟩,⟨(R u85 (R u65 Z875 65) 85),(R u68 Z1854 68),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4146 u62 62)⟩,⟨(R u21 Z1081 21),(R u120 Z2051 120),Z3446,(R u21 Z1081 21)⟩,⟨Z1358,Z2372,Z3902,Z1358⟩⟩,⟨⟨Z336,Z1723,(R u120 Z2684 120),Z4079⟩,⟨(R Z930 u66 66),(R u101 (R Z1904 u69 69) 101),(R u121 Z3041 121),(R Z930 u66 66)⟩,⟨(R u21 Z1142 21),Z2117,Z3525,(R u21 Z1142 21)⟩,⟨(R u85 Z1481 85),(R u79 Z2415 79),Z3988,(R u85 Z1481 85)⟩⟩,⟨⟨(R u76 (R u74 Z501 74) 76),(R Z1761 u66 66),Z2753,(R Z4099 u62 62)⟩,⟨Z971,Z1958,(R Z3209 u122 122),Z971⟩,⟨Z1213,(R Z2217 u108 108),Z3645,Z1213⟩,⟨Z1539,(R Z2482 u108 108),Z4019,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1601 u127 127),(R Z2593 u122 122),Z4042⟩,⟨(R u14 Z792 14),Z1809,(R u120 Z2906 120),Z4127⟩,⟨(R u85 Z1062 85),Z2024,Z3318,(R u85 Z1062 85)⟩,⟨(R u121 Z1268 121),(R u14 Z2333 14),Z3817,(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 (R u68 Z172 68) 76),(R (R Z1657 u80 80) u92 92),Z2642,(R Z4063 u62 62)⟩,⟨Z897,(R u37 Z1880 37),(R u121 Z2938 121),(R Z4158 u62 62)⟩,⟨(R u85 Z1103 85),(R u120 Z2057 120),Z3495,(R u85 Z1103 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2382,Z3907,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z349 u69 69),Z1727,(R u120 Z2691 120),Z4083⟩,⟨Z942,(R u37 Z1908 37),(R (R (R Z3104 u92 92) u108 108) u122 122),Z942⟩,⟨(R u85 Z1166 85),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3557,(R u85 Z1166 85)⟩,⟨Z1501,(R Z2429 u127 127),Z3992,Z1501⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z1771,(R u120 Z2792 120),Z4105⟩,⟨Z985,(R u37 Z1969 37),(R u63 Z3231 63),Z985⟩,⟨Z1219,(R (R Z2221 u75 75) u108 108),Z3663,Z1219⟩,⟨Z1553,(R (R Z2486 u80 80) u108 108),Z4023,Z1553⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1614,Z2610,(R Z4048 u62 62)⟩,⟨Z830,Z1818,(R u120 Z2910 120),Z4133⟩,⟨(R u85 Z1068 85),(R Z2035 u56 56),Z3323,(R u85 Z1068 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2344 14),Z3824,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 (R u68 Z185 68) 76),(R u37 (R u1 Z1672 1) 37),Z2646,Z4068⟩,⟨Z901,(R u101 Z1890 101),(R u121 Z2942 121),Z901⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),Z3501,(R u85 Z1109 85)⟩,⟨(R (R Z1391 u75 75) u92 92),(R u63 Z2388 63),Z3911,(R (R Z1391 u75 75) u92 92)⟩⟩,⟨⟨(R u1 Z420 1),Z1732,(R u37 (R u21 Z2710 21) 37),Z4087⟩,⟨Z946,(R u101 Z1932 101),(R u121 Z3137 121),Z946⟩,⟨Z1182,Z2183,Z3608,Z1182⟩,⟨(R u14 Z1512 14),Z2444,Z4000,(R u14 Z1512 14)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z1775,Z2797,Z4109⟩,⟨(R (R (R (R Z1013 u4 4) u28 28) u52 52) u148 148),(R u101 Z1986 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R (R (R Z1013 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1226 120),(R u37 Z2284 37),Z3670,(R u120 Z1226 120)⟩,⟨(R u63 Z1560 63),Z2511,Z4027,(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4053⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R Z1843 u4 4) u44 44) u52 52) u164 164),(R u57 Z2925 57),(R Z4139 u62 62)⟩,⟨Z1076,Z2046,Z3424,Z1076⟩,⟨(R u74 Z1331 74),Z2361,Z3868,(R u74 Z1331 74)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u101 (R u65 Z1698 65) 101),(R u120 Z2678 120),Z4072⟩,⟨Z920,(R u101 Z1895 101),(R u121 Z3027 121),Z920⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),Z3517,(R u21 Z1130 21)⟩,⟨(R u21 Z1452 21),(R Z2404 u15 15),Z3982,(R u21 Z1452 21)⟩⟩,⟨⟨(R u65 Z450 65),Z1750,(R u101 (R u85 Z2736 85) 101),Z4091⟩,⟨Z959,(R u101 Z1937 101),Z3198,Z959⟩,⟨Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3639,Z1194⟩,⟨Z1527,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4008,Z1527⟩⟩,⟨⟨(R (R u14 (R Z692 u10 10) 14) u142 142),Z1788,(R u63 Z2826 63),Z4116⟩,⟨(R Z1037 u92 92),(R u101 Z1996 101),(R u120 Z3304 120),(R Z1037 u92 92)⟩,⟨Z1235,(R u101 Z2304 101),Z3756,Z1235⟩,⟨(R Z1574 u15 15),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4034,(R Z1574 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u79 Z1587 79),(R Z2589 u122 122),Z4039⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1800,(R Z2858 u127 127),Z4124⟩,⟨(R u21 Z1057 21),Z2016,Z3309,(R u21 Z1057 21)⟩,⟨(R u57 Z1251 57),Z2325,Z3810,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1654 u92 92),Z2633,Z4058⟩,⟨Z883,(R Z1865 u108 108),(R u121 Z2935 121),Z4148⟩,⟨(R u21 Z1082 21),(R u120 Z2053 120),Z3470,(R u21 Z1082 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2377 u78 78),Z3903,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z343 79),Z1724,(R u120 Z2685 120),Z4080⟩,⟨(R Z932 u66 66),Z1905,Z3052,(R Z932 u66 66)⟩,⟨(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3545,(R u21 Z1144 21)⟩,⟨(R u85 Z1487 85),(R u79 Z2417 79),Z3989,(R u85 Z1487 85)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),(R Z1762 u66 66),(R (R Z2777 u56 56) u62 62),(R Z4100 u62 62)⟩,⟨Z980,(R u37 Z1959 37),(R Z3210 u122 122),Z980⟩,⟨(R u120 Z1215 120),(R (R Z2218 u75 75) u108 108),Z3649,(R u120 Z1215 120)⟩,⟨Z1541,(R (R Z2483 u80 80) u108 108),Z4020,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1606,Z2594,Z4043⟩,⟨(R u14 Z793 14),Z1811,(R u120 Z2907 120),Z4128⟩,⟨(R u85 Z1064 85),Z2026,Z3319,(R u85 Z1064 85)⟩,⟨(R u121 Z1274 121),(R u14 Z2336 14),Z3820,(R u121 Z1274 121)⟩⟩,⟨⟨(R u76 (R u68 Z175 68) 76),(R (R Z1658 u80 80) u92 92),Z2643,Z4065⟩,⟨Z898,(R u37 Z1885 37),(R u121 Z2939 121),(R Z4159 u62 62)⟩,⟨(R u85 Z1106 85),Z2064,Z3496,(R u85 Z1106 85)⟩,⟨(R (R Z1388 u75 75) u92 92),Z2383,Z3908,(R (R Z1388 u75 75) u92 92)⟩⟩,⟨⟨(R u68 Z386 68),Z1728,(R u120 Z2692 120),Z4084⟩,⟨Z943,(R u37 Z1910 37),Z3105,Z943⟩,⟨(R u85 Z1167 85),(R u74 Z2161 74),Z3559,(R u85 Z1167 85)⟩,⟨(R u14 Z1503 14),Z2435,Z3994,(R u14 Z1503 14)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z1772,(R u120 Z2793 120),Z4106⟩,⟨Z989,(R u37 Z1970 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z989⟩,⟨(R u120 Z1221 120),(R Z2222 u75 75),Z3665,(R u120 Z1221 120)⟩,⟨Z1554,(R (R Z2487 u80 80) u108 108),Z4024,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1620,Z2613,Z4050⟩,⟨(R u21 (R u1 Z836 1) 21),Z1819,(R u120 Z2911 120),Z4134⟩,⟨(R u85 Z1069 85),Z2042,Z3325,(R u85 Z1069 85)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u14 Z2347 14),Z3825,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u68 Z186 68),(R u37 (R u1 Z1677 1) 37),(R u120 Z2674 120),Z4069⟩,⟨Z903,(R u101 Z1891 101),(R u121 Z2943 121),Z903⟩,⟨(R u85 Z1110 85),(R u57 Z2076 57),Z3503,(R u85 Z1110 85)⟩,⟨(R (R Z1392 u75 75) u92 92),(R u63 Z2390 63),Z3913,(R (R Z1392 u75 75) u92 92)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z1735,(R u37 (R u21 Z2716 21) 37),Z4088⟩,⟨Z954,(R u101 Z1933 101),(R u121 Z3138 121),Z954⟩,⟨Z1187,Z2188,Z3613,Z1187⟩,⟨(R u14 Z1514 14),Z2450,Z4002,(R u14 Z1514 14)⟩⟩,⟨⟨(R u14 Z674 14),Z1782,Z2806,(R Z4112 u62 62)⟩,⟨(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148),(R u101 Z1987 101),(R u120 Z3301 120),(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1227 120),(R u37 Z2287 37),Z3689,(R u120 Z1227 120)⟩,⟨(R u63 Z1562 63),(R u121 Z2516 121),Z4028,(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4054⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R (R Z1844 u4 4) u44 44) u52 52) u164 164),(R u57 Z2926 57),Z4141⟩,⟨(R u21 Z1077 21),(R u120 Z2047 120),Z3425,(R u21 Z1077 21)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2366,Z3899,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 (R u65 Z1703 65) 101),(R u120 Z2679 120),Z4073⟩,⟨Z922,(R u101 Z1896 101),(R u121 Z3029 121),Z922⟩,⟨(R u21 Z1131 21),(R u121 Z2100 121),Z3519,(R u21 Z1131 21)⟩,⟨(R u21 Z1458 21),Z2409,Z3983,(R u21 Z1458 21)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z1752,(R u101 (R u85 Z2742 85) 101),Z4092⟩,⟨Z962,(R u101 Z1938 101),(R Z3205 u122 122),Z962⟩,⟨Z1196,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3641,Z1196⟩,⟨Z1530,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4014 u62 62),Z1530⟩⟩,⟨⟨(R (R u14 (R Z694 u10 10) 14) u142 142),Z1791,(R Z2829 u56 56),Z4117⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),(R u120 Z3305 120),(R u21 Z1044 21)⟩,⟨(R u57 Z1239 57),(R u101 Z2311 101),Z3765,(R u57 Z1239 57)⟩,⟨Z1580,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4035,Z1580⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u79 Z1591 79),(R Z2591 u122 122),Z4040⟩,⟨(R u79 (R Z776 u75 75) 79),Z1801,(R u120 Z2888 120),Z4125⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2018,(R u120 Z3310 120),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1256,Z2329,Z3813,Z1256⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1655 u80 80) u92 92),Z2639,Z4059⟩,⟨Z894,(R u37 Z1873 37),(R u121 Z2936 121),Z4149⟩,⟨(R u21 Z1083 21),(R u120 Z2054 120),Z3488,(R u21 Z1083 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2379 u78 78),Z3905,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z344 79),Z1725,(R u120 Z2686 120),Z4081⟩,⟨Z936,(R u37 Z1906 37),(R (R (R Z3101 u92 92) u108 108) u122 122),Z936⟩,⟨(R u85 Z1156 85),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3546,(R u85 Z1156 85)⟩,⟨(R u85 Z1488 85),(R u79 Z2421 79),Z3990,(R u85 Z1488 85)⟩⟩,⟨⟨Z528,Z1765,(R u120 Z2790 120),Z4103⟩,⟨Z982,(R u37 Z1960 37),(R u63 Z3225 63),Z982⟩,⟨(R u120 Z1217 120),(R (R Z2219 u75 75) u108 108),Z3651,(R u120 Z1217 120)⟩,⟨Z1544,(R (R Z2484 u80 80) u108 108),Z4021,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1608,Z2606,Z4044⟩,⟨Z797,Z1813,(R u120 Z2908 120),Z4130⟩,⟨(R u85 Z1065 85),Z2029,Z3321,(R u85 Z1065 85)⟩,⟨(R u121 Z1277 121),Z2340,Z3821,(R u121 Z1277 121)⟩⟩,⟨⟨(R u76 (R u68 Z176 68) 76),Z1659,Z2644,Z4066⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z899⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),Z3498,(R u85 Z1107 85)⟩,⟨(R Z1389 u92 92),(R u63 Z2385 63),Z3909,(R Z1389 u92 92)⟩⟩,⟨⟨(R Z403 u80 80),Z1729,Z2697,Z4085⟩,⟨Z944,(R u37 Z1911 37),(R u63 (R u57 Z3117 57) 63),Z944⟩,⟨(R u85 Z1168 85),(R (R Z2164 u108 108) u122 122),Z3560,(R u85 Z1168 85)⟩,⟨(R u14 Z1506 14),Z2437,Z3996,(R u14 Z1506 14)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z1773,(R u120 Z2794 120),Z4107⟩,⟨Z990,(R u37 Z1972 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z990⟩,⟨(R u120 Z1223 120),Z2276,Z3666,(R u120 Z1223 120)⟩,⟨(R u63 Z1557 63),Z2488,Z4025,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4051⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2923 57),Z4135⟩,⟨(R u85 Z1073 85),(R u120 Z2043 120),Z3327,(R u85 Z1073 85)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2356,Z3854,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 (R u68 Z187 68) 76),(R u37 (R u1 Z1678 1) 37),Z2676,Z4070⟩,⟨Z906,(R u101 Z1892 101),(R u121 Z2944 121),Z906⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),Z3505,(R u85 Z1111 85)⟩,⟨(R Z1393 u75 75),(R u63 Z2394 63),(R Z3916 u62 62),(R Z1393 u75 75)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z1737,(R u37 (R u21 Z2719 21) 37),Z4089⟩,⟨Z956,(R u101 Z1934 101),(R u121 Z3150 121),Z956⟩,⟨Z1190,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3632,Z1190⟩,⟨(R u14 Z1517 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4004,(R u14 Z1517 14)⟩⟩,⟨⟨(R u14 Z681 14),Z1785,(R u63 Z2823 63),Z4114⟩,⟨(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148),(R u101 Z1988 101),Z3302,(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1228 120),(R u37 Z2296 37),Z3690,(R u120 Z1228 120)⟩,⟨(R u63 Z1566 63),Z2541,Z4029,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1634,Z2625,Z4055⟩,⟨(R u85 (R u65 Z868 65) 85),Z1845,(R u57 Z2927 57),Z4142⟩,⟨(R u21 Z1078 21),Z2048,Z3427,(R u21 Z1078 21)⟩,⟨Z1341,Z2367,Z3900,Z1341⟩⟩,⟨⟨(R u79 Z334 79),(R u101 (R u65 Z1704 65) 101),(R u120 Z2680 120),Z4074⟩,⟨Z924,(R u101 Z1898 101),(R u121 Z3039 121),Z924⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),Z3521,(R u21 Z1133 21)⟩,⟨(R u21 Z1467 21),(R u79 Z2412 79),Z3984,(R u21 Z1467 21)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z1755,(R u101 (R u85 Z2745 85) 101),Z4093⟩,⟨Z967,(R u101 Z1939 101),(R Z3206 u122 122),Z967⟩,⟨Z1199,Z2207,Z3642,Z1199⟩,⟨Z1533,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4017,Z1533⟩⟩,⟨⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1796,(R u120 Z2838 120),Z4118⟩,⟨(R u21 Z1046 21),(R u101 Z1998 101),Z3306,(R u21 Z1046 21)⟩,⟨(R u57 Z1242 57),(R u101 Z2317 101),Z3767,(R u57 Z1242 57)⟩,⟨(R u79 Z1582 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4036,(R u79 Z1582 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
