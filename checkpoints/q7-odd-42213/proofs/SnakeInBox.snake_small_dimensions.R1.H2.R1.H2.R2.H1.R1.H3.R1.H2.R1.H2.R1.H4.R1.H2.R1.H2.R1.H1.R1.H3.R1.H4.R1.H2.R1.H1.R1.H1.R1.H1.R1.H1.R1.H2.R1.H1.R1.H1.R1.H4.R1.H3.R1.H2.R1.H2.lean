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
private def s2652808 : Store4 := (node (node (node (node (node (lf 57349) (lf 135252682399910) (lf 9076870068535266394310) (lf 125356405981236)) (node (lf 3556941843) (lf 125907571875973) (lf 811059) (lf 15772319828)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 3277077) (lf 8412526040113556504708)) (node (lf 11879686309) (lf 8255152219) (lf 12214255632) (lf 11879686309))) (node (node (lf 1335443) (lf 4094074925) (lf 136904835899561) (lf 136351656640566)) (node (lf 47832446984199) (lf 98531217785703672605851654) (lf 16712130743) (lf 126459138850916)) (node (lf 100616656707719) (lf 53331750412361) (lf 3309863) (lf 100616656707719)) (node (lf 16040452263) (lf 121510666338508) (lf 12214255651) (lf 16040452263))) (node (node (lf 2617319431) (lf 35738356260913) (lf 1639370194860933196) (lf 14227767363)) (node (lf 1827007) (lf 40136939708425) (lf 1135045110511911098) (lf 1827007)) (node (lf 97318121824421) (lf 14430150867) (lf 3293509) (lf 97318121824421)) (node (lf 3557187603) (lf 6510329936) (lf 15301640227) (lf 3557187603))) (node (node (lf 11342520455) (lf 1613893) (lf 13503516619794991923246) (lf 2064451)) (node (lf 55528088969221) (lf 1925325) (lf 7382745150) (lf 55528088969221)) (node (lf 1433773) (lf 120960574849172) (lf 3342691) (lf 1433773)) (node (lf 103366241173668) (lf 1062975421309026468) (lf 116559507521576) (lf 103366241173668)))) (node (node (node (lf 155655) (lf 8254890043) (lf 9076870068535266164902) (lf 16912908340)) (node (lf 5704425477) (lf 7822338331541218279556) (lf 2023651) (lf 125358687682646)) (node (lf 56628003282983) (lf 5436465223) (lf 3277079) (lf 56628003282983)) (node (lf 15906218149) (lf 16846151899) (lf 13422362640) (lf 15906218149))) (node (node (lf 2483101701) (lf 1564735) (lf 15638012073) (lf 13422362688)) (node (lf 1269787) (lf 113812943986823) (lf 2039929) (lf 16913301604)) (node (lf 127005875298439) (lf 53331750363153) (lf 3244331) (lf 127005875298439)) (node (lf 35737416622097) (lf 6510338139) (lf 548899) (lf 35737416622097))) (node (node (lf 4765048839) (lf 35738289143856) (lf 15906676941) (lf 786499)) (node (lf 319523) (lf 43985364615176) (lf 1153060609606910172) (lf 319523)) (node (lf 1044931881915957412) (lf 14430134419) (lf 3293511) (lf 1044931881915957412)) (node (lf 12282405043) (lf 106993846205060452603936802) (lf 1925155) (lf 12282405043))) (node (node (lf 13490266249) (lf 46734143692805) (lf 16040960209) (lf 13422559304)) (node (lf 55528894275589) (lf 1794243) (lf 3187075) (lf 55528894275589)) (node (lf 1532067) (lf 51682885648454) (lf 3342701) (lf 1532067)) (node (lf 103366241058964) (lf 61029808365607) (lf 126455112319016) (lf 103366241058964)))) (node (node (node (lf 9518817198302440767492) (lf 16845889723) (lf 128108608659625) (lf 109963377180726)) (node (lf 12147925139) (lf 47834058006599) (lf 2056403) (lf 136353804124246)) (node (lf 56628540203047) (lf 7449731143) (lf 3178789) (lf 56628540203047)) (node (lf 4228259887) (lf 6510321755) (lf 15435874320) (lf 4228259887))) (node (node (lf 4630814725) (lf 4362592311) (lf 909419) (lf 15301640256)) (node (lf 119859250946194) (lf 127008023109831) (lf 16712122600) (lf 16643981419)) (node (lf 8486322024707295297670) (lf 14027432137) (lf 3178801) (lf 8486322024707295297670)) (node (lf 11215841098488869093392) (lf 6376087639) (lf 13422362659) (lf 11215841098488869093392))) (node (node (lf 13356032135) (lf 565315) (lf 15906480301) (lf 15435874371)) (node (lf 1368227) (lf 1044945627757707400) (lf 1153060608667254972) (lf 1368227)) (node (lf 1044931881915941000) (lf 50583239802900) (lf 3244363) (lf 1044931881915941000)) (node (lf 12282388627) (lf 59380406698052) (lf 2064419) (lf 12282388627))) (node (node (lf 1543675923) (lf 55531042021381) (lf 1071986469257216176) (lf 15772221512)) (node (lf 99517413531813) (lf 5436448837) (lf 3260675) (lf 99517413531813)) (node (lf 3288703013) (lf 122609976631495) (lf 3309935) (lf 3288703013)) (node (lf 34088551858214) (lf 60480052543526) (lf 100067638165556) (lf 34088551858214)))) (node (node (node (lf 1597573) (lf 4094124085) (lf 128108608430249) (lf 125356540198966)) (node (lf 14295408773) (lf 56629748359175) (lf 1728691) (lf 876640)) (node (lf 88859811120685952352403462) (lf 14966972615) (lf 3326245) (lf 88859811120685952352403462)) (node (lf 7449600047) (lf 6510321741) (lf 11274616867) (lf 7449600047))) (node (node (lf 13221666949) (lf 11732417495893935570990) (lf 1958123) (lf 16643981376)) (node (lf 50579279872012) (lf 8486430125394151096454) (lf 1007675) (lf 16913465464)) (node (lf 26391030841380) (lf 6107603027) (lf 3211583) (lf 26391030841380)) (node (lf 97318457409704) (lf 14967038159) (lf 14362001443) (lf 97318457409704))) (node (node (lf 40134925950983) (lf 1614019) (lf 1957999) (lf 1597547)) (node (lf 29140078370853) (lf 630851) (lf 7449862207) (lf 29140078370853)) (node (lf 483375) (lf 120960574963908) (lf 3178833) (lf 483375)) (node (lf 32988906012692) (lf 128108474179749) (lf 11274813480) (lf 32988906012692))) (node (node (lf 12013707411) (lf 117111747322053) (lf 1007715) (lf 14227865684)) (node (lf 125906229502117) (lf 7315497029) (lf 3350935) (lf 125906229502117)) (node (lf 4094009381) (lf 135254360342726) (lf 3219847) (lf 4094009381)) (node (lf 104465887019174) (lf 131407277777095) (lf 109963242962996) (lf 104465887019174))))) (node (node (node (node (lf 155653) (lf 1107989974220161190) (lf 9076870068535266394278) (lf 126455917625396)) (node (lf 5704425491) (lf 125908377247941) (lf 679987) (lf 136353669906516)) (node (lf 1368103) (lf 14832738501) (lf 3162391) (lf 1368103)) (node (lf 12685025453) (lf 6376087635) (lf 524304) (lf 12685025453))) (node (node (lf 1597587) (lf 11658630518499585720364) (lf 128108474212521) (lf 16912924726)) (node (lf 1252030384766599174) (lf 98531217821735768159698950) (lf 16577781975) (lf 15301697636)) (node (lf 127005875314855) (lf 53331750412305) (lf 3326247) (lf 127005875314855)) (node (lf 16040583343) (lf 138553297944780) (lf 12215148598) (lf 16040583343))) (node (node (lf 4764803079) (lf 35738289143856) (lf 1639370194860933164) (lf 14228676692)) (node (lf 122058542629006) (lf 43985364631620) (lf 139105067180221) (lf 122058542629006)) (node (lf 97318121824393) (lf 14698586323) (lf 3342661) (lf 97318121824393)) (node (lf 3959873587) (lf 6510313552) (lf 15302156388) (lf 3959873587))) (node (node (lf 13490004103) (lf 46734412161093) (lf 16040911055) (lf 2064579)) (node (lf 29140078338053) (lf 1695939) (lf 17249050873) (lf 29140078338053)) (node (lf 1925293) (lf 1761367) (lf 3178861) (lf 1925293)) (node (lf 103366241173652) (lf 1062977070777794724) (lf 117659019165736) (lf 103366241173652)))) (node (node (node (lf 286727) (lf 4228341811) (lf 9076870067985174806694) (lf 12214337590)) (node (lf 5704687637) (lf 8412634141899923931268) (lf 2023635) (lf 126458199326806)) (node (lf 30239321546759) (lf 6376005711) (lf 3293463) (lf 30239321546759)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 14227767312) (lf 15906349229))) (node (node (lf 4630585349) (lf 35738356244535) (lf 136904835670185) (lf 14227767360)) (node (lf 1270064576834265106) (lf 127008023060679) (lf 140754200477928) (lf 15772467302)) (node (lf 6715398561535624495238) (lf 12396576851988690042896) (lf 3260715) (lf 6715398561535624495238)) (node (lf 35737416605737) (lf 53332690001999) (lf 1597475) (lf 35737416605737))) (node (node (lf 11208302727) (lf 4362584112) (lf 15906676909) (lf 1597536)) (node (lf 417827) (lf 114912455614661) (lf 1153060609606910140) (lf 417827)) (node (lf 8560081976655523119240) (lf 1744981) (lf 3342663) (lf 8560081976655523119240)) (node (lf 12550840499) (lf 15504023779) (lf 1335403) (lf 12550840499))) (node (node (lf 9887797121270329483268) (lf 55530236715013) (lf 17248886961) (lf 125357748158536)) (node (lf 88253503491431971867082756) (lf 1925339) (lf 3195139) (lf 88253503491431971867082756)) (node (lf 1925307) (lf 51682885648406) (lf 3211631) (lf 1925307)) (node (lf 1499191) (lf 56631493189671) (lf 11275165736) (lf 1499191)))) (node (node (node (lf 1106053) (lf 1548349) (lf 16712016103) (lf 116560447045686)) (node (lf 14295408787) (lf 56630151028807) (lf 2056371) (lf 16913186902)) (node (lf 56628540137479) (lf 7449862223) (lf 3195173) (lf 56628540137479)) (node (lf 7449485359) (lf 6241869909) (lf 1925136) (lf 7449485359))) (node (node (lf 11074084997) (lf 4362592303) (lf 876643) (lf 15435874368)) (node (lf 6241624085) (lf 118211393151111) (lf 17181909224) (lf 16644923512)) (node (lf 1384489) (lf 114912791199944) (lf 3211569) (lf 1384489)) (node (lf 11215908654132681342992) (lf 6376054863) (lf 13423108168) (lf 11215908654132681342992))) (node (node (lf 891803995215036551) (lf 581699) (lf 139104127590605) (lf 15436636262)) (node (lf 1466531) (lf 1044949476249747592) (lf 8255299679) (lf 1466531)) (node (lf 385069) (lf 46734747664404) (lf 3260747) (lf 385069)) (node (lf 1482805) (lf 59380406698020) (lf 2064547) (lf 1482805))) (node (node (lf 3422724115) (lf 97926090784102505085681668) (lf 1153052362329948336) (lf 136352864600136)) (node (lf 125905692598437) (lf 6241787981) (lf 3293443) (lf 125905692598437)) (node (lf 4094042157) (lf 1108007568553951430) (lf 3342703) (lf 4094042157)) (node (lf 34088551858198) (lf 56631426072614) (lf 12080119860) (lf 34088551858198)))) (node (node (node (lf 1204359) (lf 35738221977645) (lf 16712016101) (lf 126456051843126)) (node (lf 14295670933) (lf 56630687948871) (lf 1126035161941164210) (lf 1925216)) (node (lf 100617059377319) (lf 16040714439) (lf 3211559) (lf 100617059377319)) (node (lf 11879702695) (lf 6241820749) (lf 11275624488) (lf 11879702695))) (node (node (lf 13221798021) (lf 12819325111) (lf 1925347) (lf 2064448)) (node (lf 50581561622548) (lf 8486466157489704943750) (lf 16980599003) (lf 50581561622548)) (node (lf 22542538801160) (lf 5704933395) (lf 3350935) (lf 22542538801160)) (node (lf 1466419) (lf 53332690051153) (lf 14362632278) (lf 1466419))) (node (node (lf 40134925950981) (lf 1630403) (lf 7449927759) (lf 1925315)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 8188182622) (lf 55528357437477)) (node (lf 876591) (lf 120960574963860) (lf 3211601) (lf 876591)) (node (lf 29140413874196) (lf 1062977070778040516) (lf 11274838056) (lf 29140413874196))) (node (node (lf 14161191059) (lf 125907840344261) (lf 1007699) (lf 125358553464916)) (node (lf 125906229436549) (lf 7315628109) (lf 3178761) (lf 125906229436549)) (node (lf 3020201997) (lf 135254830145734) (lf 286736) (lf 3020201997)) (node (lf 1107989974220161190) (lf 128108608413863) (lf 116560312827956) (lf 1107989974220161190))))) (node (node (node (node (lf 286725) (lf 4228358203) (lf 8781695141208057757862) (lf 12080472116)) (node (lf 46732801122323) (lf 125907840311429) (lf 67076786634802) (lf 16913170516)) (node (lf 30239724216359) (lf 15906480325) (lf 3211543) (lf 30239724216359)) (node (lf 15906250925) (lf 14967087323) (lf 548880) (lf 15906250925))) (node (node (lf 873787397950718084) (lf 139100906021045) (lf 16712016073) (lf 548928)) (node (lf 1252047976952643590) (lf 118211393167559) (lf 16577781943) (lf 15772450916)) (node (lf 127004935774343) (lf 53331750395977) (lf 3162411) (lf 127004935774343)) (node (lf 1450033) (lf 1826911) (lf 524323) (lf 1450033))) (node (node (lf 2617434119) (lf 35738289143856) (lf 1639370194860736556) (lf 14362001475)) (node (lf 1335331) (lf 40136872591368) (lf 141304224653533) (lf 1335331)) (node (lf 128104984289447) (lf 14295916691) (lf 3211591) (lf 128104984289447)) (node (lf 3691405331) (lf 1859683) (lf 15435874339) (lf 3691405331))) (node (node (lf 11342520453) (lf 55530505183301) (lf 16040911023) (lf 116561655005256)) (node (lf 55528894341157) (lf 1794255) (lf 17249042680) (lf 55528894341157)) (node (lf 1433763) (lf 52232641470487) (lf 3195245) (lf 1433763)) (node (lf 99517749035156) (lf 1892455) (lf 11275075624) (lf 99517749035156)))) (node (node (node (lf 548871) (lf 12819341499) (lf 15638257893) (lf 12214362166)) (node (lf 46732801122309) (lf 8412670172895966150788) (lf 2023603) (lf 14362173526)) (node (lf 56628540153895) (lf 7449747535) (lf 3326231) (lf 56628540153895)) (node (lf 1433647) (lf 1810525) (lf 14362001424) (lf 1433647))) (node (node (lf 2483200005) (lf 4362592315) (lf 1925227) (lf 14362001472)) (node (lf 12550627475) (lf 118210990497927) (lf 140754200477928) (lf 136354877866086)) (node (lf 8486322024707362447522) (lf 12396644407632502292496) (lf 3309867) (lf 8486322024707362447522)) (node (lf 35737416605713) (lf 6510338135) (lf 1335363) (lf 35737416605713))) (node (node (lf 13355786375) (lf 4362567728) (lf 16980484301) (lf 15301640259)) (node (lf 811043) (lf 1044949476249747652) (lf 1153060609606779068) (lf 811043)) (node (lf 1044928033423917192) (lf 51132995510293) (lf 3162443) (lf 1044928033423917192)) (node (lf 12148170899) (lf 1876069) (lf 1925283) (lf 12148170899))) (node (node (lf 13892706439) (lf 55531042086981) (lf 1153052362330144976) (lf 126457259802696)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 3227907) (lf 88255274378863047984037892)) (node (lf 1053944579064430754) (lf 47834259308566) (lf 3244399) (lf 1053944579064430754)) (node (lf 30239992635415) (lf 61029808136231) (lf 15771959336) (lf 30239992635415)))) (node (node (node (lf 1204357) (lf 35738222026805) (lf 15638257865) (lf 117659958689846)) (node (lf 117110136283283) (lf 56630687899719) (lf 1859795) (lf 15301640288)) (node (lf 88858040197222780681601030) (lf 14027448519) (lf 3227941) (lf 88858040197222780681601030)) (node (lf 4228243495) (lf 53332555767885) (lf 16643981328) (lf 4228243495))) (node (node (lf 13221568645) (lf 4228341815) (lf 1007723) (lf 876608)) (node (lf 6241624077) (lf 127008023044231) (lf 2056315) (lf 2064491)) (node (lf 26940786663461) (lf 1728595) (lf 3309875) (lf 26940786663461)) (node (lf 11879702697) (lf 12913153249393756520526) (lf 14227767331) (lf 11879702697))) (node (node (lf 1122313) (lf 680003) (lf 139104127590573) (lf 876611)) (node (lf 1859747) (lf 1044949476249731208) (lf 8255299647) (lf 1859747)) (node (lf 368675) (lf 50583239688212) (lf 3293515) (lf 368675)) (node (lf 33538661720085) (lf 55531914428452) (lf 98967321215016) (lf 33538661720085))) (node (node (lf 3422740499) (lf 97926681079912863791333380) (lf 1153052362061512880) (lf 16913072200)) (node (lf 99517145063557) (lf 7315529805) (lf 3318163) (lf 99517145063557)) (node (lf 3288702989) (lf 122060220809414) (lf 3252619) (lf 3288702989)) (node (lf 30239925518358) (lf 60480052314150) (lf 12080144436) (lf 30239925518358)))) (node (node (node (lf 1335431) (lf 4362575925) (lf 15638241481) (lf 12214689846)) (node (lf 117110136283269) (lf 56630687883271) (lf 16712130791) (lf 16643981408)) (node (lf 96218610196615) (lf 16040714383) (lf 3227943) (lf 96218610196615)) (node (lf 12819243183) (lf 139103053766869) (lf 12080021539) (lf 12819243183))) (node (node (lf 1105927) (lf 12819292335) (lf 2056427) (lf 13422362691)) (node (lf 50581561622540) (lf 1646665) (lf 16980598971) (lf 50581561622540)) (node (lf 26391030841352) (lf 6107619411) (lf 3178821) (lf 26391030841352)) (node (lf 3691421747) (lf 53332622934096) (lf 786467) (lf 3691421747))) (node (node (lf 40134926016521) (lf 1728707) (lf 7449927727) (lf 16643981379)) (node (lf 29139809902597) (lf 1695949) (lf 8188182590) (lf 29139809902597)) (node (lf 876603) (lf 117112082825364) (lf 3211615) (lf 876603)) (node (lf 32988905898004) (lf 1062977070778040484) (lf 13087604776) (lf 32988905898004))) (node (node (lf 945853788618653843) (lf 125908377215173) (lf 1007667) (lf 126458065109076)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 3211529) (lf 6641602578041397330052)) (node (lf 7315234853) (lf 1108007568553951430) (lf 1335312) (lf 7315234853)) (node (lf 135252682399922) (lf 131407143526567) (lf 117659824472116) (lf 135252682399922))))) (node (node (node (node (lf 548869) (lf 4094124083) (lf 9076843046387410583718) (lf 15772057652)) (node (lf 3556941829) (lf 125908377182341) (lf 2056439) (lf 14362083414)) (node (lf 25841275035655) (lf 1695823) (lf 3227927) (lf 25841275035655)) (node (lf 12684992677) (lf 16846135515) (lf 1597456) (lf 12684992677))) (node (node (lf 1409359877) (lf 139100905971885) (lf 16712016041) (lf 1597504)) (node (lf 1212552) (lf 127007486189767) (lf 16577650871) (lf 136354743648356)) (node (lf 127005875364007) (lf 53331750395921) (lf 3195179) (lf 127005875364007)) (node (lf 35737416622121) (lf 53332690034775) (lf 1335360) (lf 35737416622121))) (node (node (lf 4764917767) (lf 4362584124) (lf 16980484325) (lf 14362894422)) (node (lf 303139) (lf 43985364631560) (lf 141304224522429) (lf 303139)) (node (lf 792726454291169416) (lf 14698602707) (lf 3227975) (lf 792726454291169416)) (node (lf 92484965266054652776169490) (lf 6913040483) (lf 15436374118) (lf 92484965266054652776169490))) (node (node (lf 13490004101) (lf 55531042054213) (lf 1076488969238724782) (lf 117661166649416)) (node (lf 55528357404677) (lf 1925327) (lf 3162371) (lf 55528357404677)) (node (lf 1925295) (lf 52232641372183) (lf 3309933) (lf 1925295)) (node (lf 846776247694688404) (lf 61029808365639) (lf 125355600674856) (lf 846776247694688404)))) (node (node (node (lf 548883) (lf 12819325083) (lf 128108608659657) (lf 13087719478)) (node (lf 10182981059645083369476) (lf 1630279) (lf 2056419) (lf 15772336214)) (node (lf 56627600613383) (lf 6375989319) (lf 3277083) (lf 56627600613383)) (node (lf 3288719399) (lf 53332555817045) (lf 786448) (lf 3288719399))) (node (node (lf 4630683653) (lf 35738356211759) (lf 893035) (lf 786496)) (node (lf 14698111123) (lf 127007083520135) (lf 17181909238) (lf 16913317990)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 3326251) (lf 8486285992611741450374)) (node (lf 35737416572945) (lf 6510338127) (lf 1597603) (lf 35737416572945))) (node (node (lf 13355835527) (lf 1597507) (lf 16980484269) (lf 15302418532)) (node (lf 1351843) (lf 8560226109437932765320) (lf 1139548160517701820) (lf 1351843)) (node (lf 1044931881915957384) (lf 50583239802948) (lf 3195211) (lf 1044931881915957384)) (node (lf 12550856883) (lf 59930162520101) (lf 16644333688) (lf 12550856883))) (node (node (lf 360314359609655304) (lf 46734412128261) (lf 1153052362330144944) (lf 13422649416)) (node (lf 88255274414894044026257412) (lf 1679437) (lf 3252619) (lf 88255274414894044026257412)) (node (lf 1417261) (lf 51682885550102) (lf 3285391) (lf 1417261)) (node (lf 34638307581975) (lf 60480052543558) (lf 16912810024) (lf 34638307581975)))) (node (node (node (lf 1335429) (lf 4362575931) (lf 15638257833) (lf 12214599734)) (node (lf 12147925125) (lf 47833655336967) (lf 1859763) (lf 15435874400)) (node (lf 88859811084653856798556166) (lf 16040730831) (lf 3309861) (lf 88859811084653856798556166)) (node (lf 7449468967) (lf 6510321749) (lf 2064400) (lf 7449468967))) (node (node (lf 11074183301) (lf 4228309039) (lf 1941739) (lf 1925184)) (node (lf 32987093827596) (lf 7896134315035445444742) (lf 1007707) (lf 2064619)) (node (lf 22542605918217) (lf 5839167571) (lf 3309885) (lf 22542605918217)) (node (lf 11879686313) (lf 14967070935) (lf 14228414548) (lf 11879686313))) (node (node (lf 22541129293831) (lf 811075) (lf 9298226494919463764140) (lf 1925187)) (node (lf 1351717) (lf 647245) (lf 8255168575) (lf 1351717)) (node (lf 483373) (lf 121510330671253) (lf 3342667) (lf 483373)) (node (lf 32988906012708) (lf 59380406452260) (lf 100066832859176) (lf 32988906012708))) (node (node (lf 10403094675) (lf 97926681115943859833552900) (lf 1153051262549885104) (lf 117661971955796)) (node (lf 125906229469349) (lf 6241755205) (lf 3326211) (lf 125906229469349)) (node (lf 7315267629) (lf 135254830145746) (lf 3187075) (lf 7315267629)) (node (lf 34088551759894) (lf 135805726957799) (lf 13087703092) (lf 34088551759894)))) (node (node (node (lf 1597575) (lf 4362575917) (lf 15638241449) (lf 15772074038)) (node (lf 47832446984211) (lf 98530627489893313900199942) (lf 16712130775) (lf 2064480)) (node (lf 127005338443943) (lf 1712209) (lf 3260711) (lf 127005338443943)) (node (lf 12819226791) (lf 139103053717709) (lf 12080930868) (lf 12819226791))) (node (node (lf 1543577607) (lf 105015844192430) (lf 1941613) (lf 13423370312)) (node (lf 1564827) (lf 44535120453701) (lf 16846119099) (lf 1564827)) (node (lf 26391030824968) (lf 5839151123) (lf 3227973) (lf 26391030824968)) (node (lf 3959857203) (lf 6510329948) (lf 1335392) (lf 3959857203))) (node (node (lf 9740205138888510980100) (lf 1859779) (lf 7449731119) (lf 16644595832)) (node (lf 55528894308389) (lf 1679555) (lf 8188051518) (lf 55528894308389)) (node (lf 10994736881380318609442) (lf 990909030104334484) (lf 3318163) (lf 10994736881380318609442)) (node (lf 103915996881045) (lf 1044961022799544484) (lf 109962437656616) (lf 103915996881045))) (node (node (lf 1220629) (lf 117111478853765) (lf 811091) (lf 14227955796)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 3293453) (lf 8412490009117514285188)) (node (lf 7315365933) (lf 6376104027) (lf 12080021520) (lf 7315365933)) (node (lf 135252212596902) (lf 131407143297191) (lf 12080382004) (lf 135252212596902))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80235dc29506d1 0x7f20fcc1f9091a 0xcdc1b542018392 0x1afe23d84de8d7b) (w 0x1b0624684970805 0xdaa361c47d03e5 0x12441ad46c58906 0x6f40f946c78992)) (q (w 0x1b2e19b83508d93 0xdd61ba848b06f5 0xdee04e827f06b9 0x180228fc56f0a3d) (w 0xfba366c609088e 0x26c1ad46cf878e 0x1b4e19b83688da3 0xf5236ac5790a9d))) (q (q (w 0x108c1ed46d788fe 0x128c09184068db3 0xaac20346db8556 0x1b7e15583788dbb) (w 0x136a370c02703b5 0x9e41ac46e388f6 0x1b9e19b83528dcb 0x3c407b86a502d9)) (q (w 0xab41ba46e9819e 0x1bb611884de8dd7 0x292377c5050145 0x6f40ed46f18a0a) (w 0x1bd6118824a8de7 0x175237bc47d09b5 0x17e237cc5e10136 0x12c237dc6650136)))) (q (q (q (w 0x111c26846fd8942 0x13d627a850a8dff 0xb6c296855f0aa9 0x127c257450b82be) (w 0x1c0e25084ae8e03 0xf02382c2ad0049 0x13e42974707875a 0xd041ad452f82be)) (q (w 0x1c2e35f83688e13 0xf52386c12103f1 0x15d4283470f8902 0xb4417e82d28a0f) (w 0x143627c850c8e23 0x92389c18102d9 0x7e22e7c5cf0cbe 0x96c382465f8236))) (q (q (w 0x33c068814c8e0b 0x1c5e21f84d08e2b 0x7fa38cc4b709bd 0x137a38dc48b0932) (w 0x12ec1c5471d88fa 0x1c8624183528e3f 0x119a296c52d02bd 0x1afc1b547238636)) (q (w 0x1c9e25381fe8e4b 0x1ca606880d30b46 0x91a395c0df03b9 0x6f40ec472d8462) (w 0x1cc611881f08e5f 0x37c0eb4733837a 0x1cde03f80a68e6b 0x126a39cc27d07bd))))) (q (q (q (q (w 0xeb41b444bf897e 0x1cf624181d88e77 0x1bb239fc0d70271 0x1d0e398874188fa) (w 0x8741264745875a 0x1d262ba84ec8e8f 0x5b23a5c0110a52 0x15423a6c225044e)) (q (w 0x1d2616d80110e92 0x15423a7c1bd03ad 0x7240f247518aea 0x1d561cb83c28ea7) (w 0x922229c45307b5 0x1d6626787578426 0x7c23adc48103e1 0x37c1ea475d837a))) (q (q (w 0x13de27c84f68ebf 0x13e61a7847f07a1 0x78c11d818702d9 0x1d860e4820103ca) (w 0x1d8e1a7826107b5 0x4e23b2c3ad077d 0x73c0b6476781be 0x1dae25d849a8ed3)) (q (w 0xe5c3b6c08b06a1 0x1dc606f83d68edf 0x1dce31882670c51 0x115c23a818508d9) (w 0x99c1a7418588da 0x13bc276801088af 0x76c241835089db 0x1dd613382c489df)))) (q (q (q (w 0x180225fc347097d 0x18423bbc5f904ce 0x7f23bcc61904ce 0x1da606881270ed2) (w 0x19aa3bdc1c903c1 0x57a3bec27104d2 0x14a40af474b8e96 0x15462a882da8a53)) (q (w 0x78a3bfc39706a9 0xe5c1de4781830e 0x1e160dd81e68f07 0x1caa3c3c45507b9) (w 0xe5c1df472b843a 0x1e2e1ca834e8f13 0x139e27484e70021 0xf7a274c39706a1))) (q (q (w 0xe941bb478d850e 0x1e461d685e28f1f 0x1e4e1a281d10935 0x1dfa3cac3970ec9) (w 0xd041bb477f80fe 0xb6c36a855c8f2f 0x1b560d7824c8abb 0xf723ccc47f0e75)) (q (w 0xd723cdc3df060a 0x12041e9479d8682 0x11ba3d0c1db0f3f 0xde2237c4750602) (w 0xd623d1c4a70692 0x1440ff47a58506 0x116c22e850a8f4f 0x1eae23f83f28f53)))))) (q (q (q (q (q (w 0x7f43d6c19f025d 0x1eb23d7c4990e36 0xde40ff81fd0f4e 0x1ec623c83ee8f5b) (w 0x132a3d9c4250ce1 0x1ca43d647b5887e 0x1ede147840a8f5b 0xfee1bc83fb03fd)) (q (w 0x7ea3dcc38d06c1 0x1eac1b641fb824e 0x1ef614a836e8f77 0x132a3dfc26107a9) (w 0xa541b647c1888e 0x6760ce87128f87 0xd72389c04d080d 0x125c0f047c58136))) (q (q (w 0x1f2624b81e48f8f 0x1f123e5c4a30815 0x13dc00847cd8682 0x1034251840689ef) (w 0x17416447cf8796 0x1f4e07d81e48fa3 0x724100819f03fd 0x1f561e383f0833f)) (q (w 0xb4a3ebc4a50401 0x1e040f247d9855e 0x1f6e11481f88f03 0xa543eec3c707e5) (w 0x1f8625a84ce8fbf 0x3fa3b0c19f0ec1 0x1f8e0f2835d04fa 0x10023f2c1eb0e51)))) (q (q (q (w 0x1d4429f47e78796 0x4b23a8c27505b6 0x10f4260412d81a2 0x119e21c84668983) (w 0xae215dc25b0575 0x96c15b42b984b6 0xa3612c828c856f 0xa2a144c2590511)) (q (w 0x344095428b84b2 0x4c606881308257 0x3fa097c0d1025d 0x33c07e40ff819e) (w 0x406067810081fb 0x12c2391c4390e45 0x33c0ce47e9893e 0x11062178440833b))) (q (q (w 0x110a222c42f0889 0x32408a4443885e 0x4660648118822b 0x71a08bc0c9022d) (w 0x94413b41c78196 0x9d6128827484ef 0xa8a14fc253053d 0x94c15042a384a6)) (q (w 0x3ae06380ea8543 0x1182139c25104e5 0x10cc1e444618862 0x3b606380ec8793) (w 0x1da2077c0c701dd 0x122c3d74769894a 0x1ea621887a88f5f 0x423d6c1eb0f59))))) (q (q (q (q (w 0x13ac00844f389e6 0x46278801089d7 0x57a278c52502bd 0x14ac0af45258a4e) (w 0x71e29a81c682bf 0xb6a293c54d05b5 0x154c16d452b8a9e 0x15362aa82da8a6b)) (q (w 0xf2216dc55705b5 0x15dc28143c98ac2 0x13c62bb84f08a07 0x144a293c5770a4d) (w 0x15e42b245138af2 0x13ae2bc84ea8a9f 0x14aa292c5790a49 0x15d428a452b8af2))) (q (q (w 0x14762ba851c8a2b 0x151a29fc5750a7d 0x15bc00845478aea 0x57e2b7815e8023) (w 0x13fa29ac56f0a69 0x157c2a044ff8abe 0x15262af85488a83 0x1532279c55f09e5)) (q (w 0x14ec28c454d8abe 0x148e29d85228a33 0x9229dc65b0049 0x97401242e385c6) (w 0x96612c802484bb 0x922a9c5ab0049 0x93c01245558cb2 0x96e12d8024849f)))) (q (q (q (w 0x9212fc25f0049 0xba401242df85be 0x155e2ee802485d3 0x922afc64f0049) (w 0x190c01245618c7e 0x15be31380248acb 0x922bac6630049 0x183c01245778c8e)) (q (w 0x16ae32980248af3 0x922eec64b0049 0x161c01245f78bee 0x8e01182ec804b) (w 0xbb22c3c5af05d9 0x7c17640198032 0xbb62e68586803f 0x154a29dc5cd0a75))) (q (q (w 0x172c2aa4553818a 0x93e2d6824e8aab 0xf2212fc0d504bd 0x166c2ab43c9819a) (w 0x157e2e1855e8aaf 0x15922b0c5b30ac1 0x169c2b745658b6e 0x15d62e985748adf)) (q (w 0x15e22bbc5bb0aed 0x171c2d545798b46 0x168e2df85dc8b0f 0x922d5c59f0bed) (w 0x1da40fc40258afa 0x16be25387ac8afb 0x75a2e6c0df0f41 0x1d2a2eec0df0e1e))))))) (q (q (q (q (q (q (w 0x76406e81c1037e 0x9f416a45f783ba 0xcc07f460f883a 0x173a019c1e50f02) (w 0x1acc00c801f0046 0x18fe3cf81d68c4f 0x48c321c4a5080d 0x192e04583528c8f)) (q (w 0x193e04980990aad 0x10bc0bb82f90a15 0x180a329c3d307aa 0x13b232cc5f9052a) (w 0xdac1b7833f052e 0x198e07a81e48cb7 0xd84368834504b1 0x1da609184028e1f))) (q (q (w 0x13723d0c26106bd 0x12d420587ad88b2 0xdc0f047eb891e 0xcec19c8748806f) (w 0x1c8639081d88e93 0x1fb6084810f0e95 0x1fbe06b81030271 0xde238cc3a90e31)) (q (w 0x4343ea47f18922 0x32406381388fe7 0x1fde0e281f28feb 0xefa3fcc38f069d) (w 0x1ff61c787fb8752 0x13323ffc48303e5 0xe443fd4801897a 0x12d41d284de8ff7)))) (q (q (q (w 0x4341f9480386ee 0x1b92403c3c7100b 0xedc31346e5873e 0x129c1bb88098772) (w 0x15ba405c3410dca 0x203600c801f0046 0x7d2407c47d03e1 0xf4c2e048118216)) (q (w 0x1212409c0c7019a 0xee41ba48158386 0x6440c984dc902f 0x954128834e9033) (w 0x6440c984e09037 0x10d421884dc903b 0x149c2b18444903f 0x10bc0bb82f51043))) (q (q (w 0x208621788209047 0x6440c7880f1031 0x209623084da901f 0x6ce0d984f10a61) (w 0xcae19585270ab1 0x150a298c1770889 0x944017827309ee 0x15660e481e28a87)) (q (w 0xf4a3c2c0d70f09 0xca431448278866 0x12e423084dc9053 0x20b624083f29057) (w 0x4ea417c19103e1 0xfca418c0c9018e 0x63c3ea4833808e 0xf1c1e948358326))))) (q (q (q (q (w 0xc3c18983ee906f 0x20ce02288329073 0xf42139c2f104e5 0xc842a8483b878e) (w 0x14c42978568907b 0x10c426d4531885e 0x12e426f4569886a 0xbec1e8483f845a)) (q (w 0x210e15584009083 0x136a422c3c71065 0x211e1d783c1061a 0x962413c42f104d) (w 0x113c07f48498076 0x2136178834e9097 0x137a427c3410dbd 0x33c42448518452))) (q (q (w 0x214e1d283749093 0x13e2406c6371019 0x214a42ac2f105ea 0x15b42304857851e) (w 0x10bc21983d090b3 0x217625c84dc90b7 0x2f242fc43509b9 0xc0c1d140bd8156)) (q (w 0x8c12d486186ba 0x15ce2b9846090c7 0x21960d381ab0a59 0x219e23281270805) (w 0x8c00c801f0aed 0x129c1bb48698d1e 0x2543c087e290d7 0x142a1bdc37b039a)))) (q (q (q (w 0x12f426747e3907e 0x21be404837490db 0xf523a0c74103e5 0xaac1694871878e) (w 0xcc43134873882a 0xc0c1454875865e 0xe8a43bc35b06ba 0x6414542e585ca)) (q (w 0x21e61ad835d0606 0x21ee1d783a90a99 0x21f61d783a90aa1 0x20323fcc3390ff1) (w 0x782406c3b70772 0x218a43fc0d3019e 0xdd2431c2a5055a 0xa3416848818556))) (q (q (w 0x1dac17648838e22 0x1dae12f825b01a6 0x4aa3a0c2310e81 0x68620384010342) (w 0x221616980350599 0x1eba146c28d0599 0x78a3d7c1eb0e52 0x84c3da4037806e)) (q (w 0xe1e1c384c08f6b 0x7ea260c34904b9 0xd5c0f341fb847a 0xdc42581e0910f) (w 0xde243848d0996 0xc84161830f0781 0x212e40d86408997 0xf02444c51d022d)))))) (q (q (q (q (q (w 0x12414f48399072 0x8bc08881f09117 0x223e08981f4911b 0x2246186830907dd) (w 0xb0c31e48399072 0x3aa449c25304a2 0xc6c15c489582fa 0x9f407f43f987f2)) (q (w 0x4428480a2912f 0x226e19483c09133 0x7e244ec0a1022d 0x111c264489f8206) (w 0x1c4e02587129143 0xde2451c4e3095d 0x1e441df48a58e36 0x22a6031825c914f))) (q (q (w 0x22ae1bb83190571 0xefa456c34906f2 0xf6407f48af871a 0x9fc44b43d98076) (w 0x139c29e8274912f 0x3fe3c080fe9163 0xf723d5c7ab0d75 0xf72459c44b01f2)) (q (w 0xd041bc48b58796 0x22e60be8820916f 0xd6245dc5150aa1 0x99c1ea48bd8682) (w 0x2c605880c2917f 0xd52061c27d06b1 0xe0c1a848c184ce 0x8c40f9438386fe)))) (q (q (q (w 0xd6401c835a9187 0x26403b824e918b 0x1b9a464c35b118f 0xe5c42546e78116) (w 0x87439648cb8c82 0x233e109872c919b 0xf4432648d1899e 0x95c128843f088e)) (q (w 0xa9e153840091a7 0x1cea46ac0f703d1 0x14a246bc25504a6 0x1b2410a80a50a0e) (w 0x3c00686550b52 0x19041a088c891b3 0x78a464c38d072e 0x6ec464884b118e))) (q (q (w 0x57c28480a503e6 0x3c00686550b52 0x23642fa82130c8a 0x91c1258173101e) (w 0x9541048814801b 0x91c006820984ae 0x235c31286490462 0xb12006c60d0c92)) (q (w 0x94c1b6481580aa 0x64127484b84aa 0x22c0ec48c78046 0x236625183789193) (w 0x236e12b82510ebd 0x29a46ec18901f9 0x128c36f48df80d2 0x95c12988048dbf))))) (q (q (q (q (w 0x238e13e835c91c3 0x1212146c8850519 0x239612b8255096a 0x239e1bb831906f1) (w 0xd72474c38d0ec9 0xd6a475c35b0606 0x14cc0d8486190c2 0x194447085da8363)) (q (w 0x19460d7824a8a67 0xdd2470c39708ad 0x127c3cb48ed8566 0x23c622383dc91df) (w 0x12ca479c28907bd 0x22c36548f58836 0x1d16086874491ef 0x78a2c2c3290b09))) (q (q (w 0x1f141b08499098e 0x8740ec48f98136 0xefc1d286ea91f7 0x23f61a0835b071a) (w 0x206a47fc3410dc9 0xca4035481b872e 0xe3431e83c30172 0x23c04d86d111fa)) (q (w 0x140427f821d0bea 0x8240b9815f0a5a 0x16a41258247101e 0xb6400780070caa) (w 0x19041a082310152 0x235c31286451036 0xb52003c60d001a 0x874397400d865e)))) (q (q (q (w 0x1922035c07f001f 0x9f41b04007800e 0x107c299408f8136 0xd2403e40a9881a) (w 0x231a05cc091039a 0x238a0afc657003e 0x8c41224209868a 0x13fe0de88c285b3)) (q (w 0x1b7a280c093049d 0x26428045a98692 0xce03480328a03 0xcbc20e827d0599) (w 0x35c1f14655854a 0x17d403f86f30152 0xd0430687cd06ba 0xdd41d283be9187))) (q (q (w 0x2a430648c78c92 0x18943a385f48153 0x93c23880b9034a 0x231c159831b062a) (w 0x111c46182870152 0xe740af838d000e 0x1bd431240a9873e 0xc544698471034a)) (q (w 0x224a159c60d0636 0x224e32482bd0b0a 0x17d444280b9049d 0x18c03485db11b6) (w 0x224c31e832f05a6 0x14ca003c0070566 0x18f2159c429082a 0x193400382b31126)))))))) (q (q (q (q (q (q (q (w 0xe740af860d0152 0x235c3244007873e 0x198400386450153 0x1c1a78640800f) (w 0x1e1288255071a 0x10fc12b825107a1 0x1dbc38486408567 0x954109872f00fe)) (q (w 0x1c05486450c92 0x239400384cf0c1a 0xacc3068661037a 0x14ce40d86488567) (w 0x232c40dc09b0e11 0x192432682b30bea 0xace0548645000e 0x1c40d85330c81))) (q (q (w 0x1892054c0a90c8a 0x17d40de88e511a2 0x111c003860d0152 0x22f2003c6610566) (w 0xedc1bb40a984fa 0x8a410142b3868e 0x18361a383768a67 0x7fa449c49507b5)) (q (w 0x23741ed48c383a2 0x822463c49507be 0x129c10142098126 0x214642881f891a3) (w 0x12b2469c10307e5 0x1e7432244ad89c6 0x3040fc48dd91ae 0xde446e850100a2)))) (q (q (q (w 0x1c253834106ee 0x140646588d70c8a 0x192246ec06905a9 0x48c0ff45018a02) (w 0x23f604d81e491cb 0xd601a8039014d 0x129c025804d1149 0x24062538796914b)) (q (w 0x9e41e085850c79 0xedc1d283b902be 0x1914253834106ee 0x1c12a82530e76) (w 0x57e46586490a02 0x140607b809103c9 0x29a0afc15f0c91 0x3dc3a940338066))) (q (q (w 0x6401185648b0b 0x1592465c681003e 0x1302481c091012e 0x128c1ba8377056a) (w 0x3dc0e581e08983 0x241619b836c83c3 0x241e17d837f05b5 0x142a427c4a3109d)) (q (w 0x3f2484c235046e 0x65c08a490b8076 0x191a486c3ef07e6 0xc444c490f8796) (w 0x7640ee81bd0382 0x10444874899869a 0x7d4024836c921f 0xc2415049118142))))) (q (q (q (q (w 0x8c41d687249227 0x245614a83f28e4b 0x245248bc43f1025 0x22da48ac0cd0192) (w 0x2743314919894e 0x33406388be813b 0x9843e685b88cc7 0x198c1ea89150b6a)) (q (w 0x105c2e085b10b8a 0x334063841f0852 0x239625288e49237 0x16e4253877f0ec1) (w 0x17141f989150582 0x31420e840d0b62 0x32409d80cd0b92 0x1dfe48d8599018e))) (q (q (w 0x17c222854f09f9 0x204c1ea866305f2 0x4ec0d7877f0b82 0x2c00280c90fea) (w 0x16640aa80cd018e 0x1d82002c5a51236 0xefc1c6835f0916 0xf643e685b9075a)) (q (w 0x16d404d88fd0f02 0x7242e480c5000a 0x7ea002c5bd1236 0x245c267400b894a) (w 0x3dc36585d1071a 0x484030814d03be 0x24404b85b50aa6 0x121c002807f0136)))) (q (q (q (w 0x16c2002c4a70b72 0x16e40e489150066 0x161425285c5094e 0x3143b04005800a) (w 0x154a062c0050b92 0x4840628091012e 0x160e4800503fe 0x7e2062c7bf06bd)) (q (w 0x151c2b640cd847a 0x16940d7857a82ab 0x1600285990fea 0x1cc20fdc6e306d5) (w 0x16842d280cb0192 0xd044714005800a 0x153e10984ce89fb 0xa222b6c3cb1085))) (q (q (w 0xca41e1457b860a 0xdee1a2837a8b63 0xc6e201831b056d 0x127624e84130961) (w 0x76a2dac2130e2d 0x142ce80c70196 0xd14056807c8b83 0x75c059876480fb)) (q (w 0x31c06585bd0b82 0x1cea056c0050b3a 0xd16423830908f6 0xae22dec31f0781) (w 0x1b6a2e2c3190246 0x15439b45c98796 0x16662cc883103b6 0x7fa2e8c03b0511)))))) (q (q (q (q (q (w 0x1e8c0e883770b8a 0x1a403285530692 0x168425380a7114a 0x16e406580c90e62) (w 0x170403f85a5015a 0x142ce80cb0b32 0x95c1e44005818e 0x31e04d8902815b)) (q (w 0x1722064c42f120d 0x841bd40cb8822 0xdee04d870e84af 0xfea1e4c4870fd5) (w 0xb7417243fb894a 0x1014244840885cb 0x10260e68500880b 0x220a280c2f310a9))) (q (q (w 0x1bca2a9c2d10072 0xe5416d459981be 0xf1c3af459d871e 0x1c4419874a8b43) (w 0x76c0eb8191040a 0x6f43ae81f50272 0x75a2d2c005021a 0x6f42d2813902e6)) (q (w 0x1c0de86e1021a 0xbe441045a583d6 0x1fcc21885a48b73 0x16961e3810d0276) (w 0x22c2074c0e903b5 0x4340fa45c1800a 0x172618185d08b8b 0x64c0c8875b07e1)))) (q (q (q (w 0xf1c14a83ee8cc7 0x113c11384d08db7 0x184090814c8dc3 0x1c3e0b880ee8dc7) (w 0x3fe04d80ff11f9 0xf541e8817d0889 0x114052471788fe 0xdd23a5c1f303e2)) (q (w 0x1341ba475b80a2 0x1d7e36184dc809b 0xefa3b2c54b0541 0x12b23bfc3c105e6) (w 0x143d447bf893e 0x17de00285f68f53 0x194a3f5c0050fd9 0x142734653800a))) (q (q (w 0x46002801089cf 0x1d22275c00509d5 0x1427b4749800a 0x13b600284ec89ef) (w 0x14b2279c00509e5 0x14297452d800a 0x14a600285288a5f 0x1492278c00509e1)) (q (w 0x1432d4525800a 0x1f8e00287e28cb7 0x2192285c0050a15 0x140d947ed800a) (w 0x150e00285428367 0x2422298c0050a61 0x1444c47f3800a 0x1fd624f88a2800b))))) (q (q (q (q (w 0x204e0308121029d 0x15b2418c0e50f51 0x6b4285456d881e 0xf043bf88438656) (w 0x2196223828a90ab 0x165a44cc6c103fd 0x11c2458c6750652 0x145a0c4c1890302)) (q (w 0x452481c0ed09e6 0x1382483c5290a3a 0xeb427049098766 0x6400f85a2922b) (w 0xb6a48bc69b0046 0x8ac3f6491b89ee 0x76a48ec247049a 0xae41ba491f81be))) (q (q (w 0xb448149218982 0xf5a481c1d703b2 0x756133835303aa 0x248e1d9829106d1) (w 0x75a377c4eb0ddd 0x64c230492581ca 0x232610e88c8924f 0x228a494c2631235)) (q (w 0x2641b0492b8942 0x48c205492d84fe 0xf6c2e883dc925f 0x174621d843705c2) (w 0x102a3b4c4a50ed1 0x10ec21c81290f4e 0x24ce08687de9263 0x24d60de810d03e1)))) (q (q (q (w 0x1d9249bc0930a75 0x242c1ed476589ee 0x10dc0b1890b87ba 0x5041ee49398876) (w 0x24f604f836a9277 0x24fe04880970a75 0x13e00d804f0161 0x96a1d0c3a1099d)) (q (w 0x6e203bc03900ee 0x9320dcc16702c6 0x72407f49418426 0xe4c1cd85509287) (w 0x1ba41ee494589da 0x10dc0b581670d4a 0x10e43b446e98876 0x1c740f847698876))) (q (q (w 0x18dc0d286f4928f 0x252e10e82449293 0x48c4a6c71b06ed 0x6e44a4861f094a) (w 0x8a44a58606929f 0x24c44a5c1f90392 0x102c20a894f056e 0x187c25281230ed2)) (q (w 0x10ec17384391292 0x102e0dc8637034a 0x214620583a510a1 0x11ec42886ed0c3d) (w 0xa3c1d2863706d2 0xad434780510816 0x187c118870a90a3 0x24c620b81b88e17))))))) (q (q (q (q (q (q (w 0x102c1d287430c6d 0x10e421d84030206 0xfea4a7c9310946 0x187c09187691296) (w 0x214415b8371129e 0x6e431b81a505ce 0x129449743718816 0x10121fdc43b0872)) (q (w 0x1d0a428c4391262 0xfec30f88510206 0x102c1d281b90c6e 0x214604c89368e87) (w 0xaac3b4870b0d1d 0x1d0c1478371082a 0x18dc0dc840b074a 0x102e0d2824a86e3))) (q (q (w 0x252430f87db0c6e 0x1d0e10e86368e17 0x7fa3b4c36703ed 0xb4075492f8392) (w 0x5e40bf83d29263 0x252e35f86ba926f 0x20b6086882d0e61 0x1bc24a7c7950d01)) (q (w 0x37409f46f189d6 0x1eae14a87aa92a3 0x1eee14e80a10f75 0x1afa4a9c5150a51) (w 0x215c4a349558fb6 0x2536253894c90af 0x8c44168769128d 0x50c0974769821a)))) (q (q (q (w 0x14448c41438096 0x24ea4abc12f025a 0x1c2c21d8437028a 0x35c3bd86069277) (w 0x91409c8213043a 0x24ec26c85ed025a 0xfd4352847f06d2 0x59c14a87df07e6)) (q (w 0x18dc3858103034a 0x25661b886ab0ce2 0x13941c684d90eb1 0xca423683c30782) (w 0x1a943ea85930666 0x10e421e81451276 0x69421b82e705c2 0x1a6c254870b0206))) (q (q (w 0xdc435586710c6e 0x59c4ac868f12ae 0x2082199c70b06e2 0xf040be837f05f6) (w 0xc7c1ea83d10786 0x195c16882d304c2 0xf1c19981670286 0x1f543ee828f08b6)) (q (w 0x1a943858103028a 0x6e41b886ab1276 0x14415c41b98d36 0x35c14483e085f7) (w 0x17b409781390026 0x10dc1708167028a 0x1c2c08181a50876 0x6e42e881b906e2))))) (q (q (q (q (w 0x17b439f83dc8027 0x69421d84370dd2 0x4be1e6870b0206 0x1074097893b1271) (w 0x1d0c12640138026 0x154a097c637034a 0xa3c0dc81670286 0x1aac00986a50fba)) (q (w 0x7a40a2810306e2 0x1c2c0a0812f0c0e 0xe3426786b68287 0x1fc0a186711182) (w 0x1a0421b843d03d2 0x181c00986a50372 0x25043858141025e 0xefa097c637034a))) (q (q (w 0x814297859d09b2 0x36c126824b0332 0x10b409785ed0272 0x6e434081a50cae) (w 0x1a6c3ee87d50622 0x1aac00986a50c6e 0x4e385810306e2 0x5144a486fd0c3d)) (q (w 0x4be00986b30e16 0x4c359846b0df9 0x1c2c0b3812f025a 0x4b425084af06e2) (w 0xdc43858167025e 0x78a009c0130d66 0x138c259412d8136 0x1a020a0c6b7025f)))) (q (q (q (w 0x109c2f641439036 0x1c0c30f41458282 0x5143478295100e 0x1a9420986ab0f66) (w 0x50638081410836 0x5060a084e30d6d 0x7a424c84c70da1 0x23e413f83d901fe)) (q (w 0x9843dc40ff8136 0x6e61338352828b 0xcce1ea889507a1 0xdc61d7845b09b5) (w 0x4fa1ecc4f10ac5 0x1f72209c0db0356 0x13b221dc10f053a 0xfea235c5290216))) (q (q (w 0x7e21fdc6ab051e 0xe541e144a18246 0x13c6292851a898f 0xb0a2e8c229048d) (w 0x45a352c30b061e 0x8b429644f189e2 0x211448246b38466 0x77406c85f68dd3)) (q (w 0x1c2e18882da8e03 0xfd239fc5230229 0x16f434d47438206 0x107407f894e8eb3) (w 0x10e40b1875908e2 0x1a6c1d68013086e 0xf04194859281ff 0xeb427280ff0ce2)))))) (q (q (q (q (q (w 0x11ca07fc1410d36 0x10e407f81418b7a 0x1a6c1d68013086e 0x58e3ac847081ff) (w 0xca423884290ce1 0x10e41e08593063e 0x1a6c1d68013086e 0x6bc3a340ff81fe)) (q (w 0x17b42c9c59308e7 0xfc22dec0ff0c0e 0x10a40b1475988f2 0x4e00984370872) (w 0x128408187ab0d55 0x1aec1fd416383f2 0x58c11486bf0e76 0x1a6c1d680130ce2))) (q (q (w 0x86c07181d68027 0x45c28d852509d6 0x138439d819707da 0x8c404f80a10d7e) (w 0x10b40de87410e66 0x1a6c1d6883f0cae 0x38c009861e81c7 0x3fc30385bd0266)) (q (w 0x38e08687aa8027 0x13b2009c0130c6d 0x44c3dd40ff8142 0x6540cc83f082c7) (w 0x129c2e8820087f7 0x29a216c0130d1e 0x76429d807f00ca 0x7e40dd81d10242)))) (q (q (q (w 0x264053443983fa 0x10b42c986068a77 0x129c21c86370bda 0x10b430380130d1e) (w 0x18dc12386370452 0x10b4396861e885b 0x4d40eb442d8c6e 0x142221cc2450eba)) (q (w 0x762008c74b0022 0x1e2434d45938e6e 0x16f41c681428b7b 0x1a6c009868f077e) (w 0x8c449a41438c0e 0x50c10e842c8b7b 0x107439c41438c6e 0x1a3c3ad893e885b))) (q (q (w 0x78c0a183a50026 0x7fc11482470426 0x1a3c25381c90402 0x99c36b46578026) (w 0xb8421e83a08ce3 0x1adc1a5843705d6 0xe86109824685c3 0x195c30f88cf05c1)) (q (w 0x1dba170c6370c0e 0xb8421bc8c90906 0x18da170c69b0c6e 0xe94480861f105a) (w 0x1aac14780130d1e 0xdd41bb84a30286 0x17b417086810682 0x50c1d280130d1e))))) (q (q (q (q (w 0x149c2b18716887b 0x214446f82b88bdb 0x8fc02742e785ce 0xdd41bb84a305ce) (w 0xb8434083411202 0xbac0b58167087a 0x50c1d280130d1e 0x13e04684ec8027)) (q (w 0x50e126821f0d65 0xd3a0b3c0a109ed 0x1ba20b5c26d1082 0x50c125429d853a) (w 0xecc493885c8287 0xb9e29482e18d66 0xf0a170c2e10fd9 0x82c0e342eb8a02))) (q (q (w 0x4fc0c781188417 0x12409d443d8276 0x3bc0ab81c68c0f 0x133c25a84da8c3f) (w 0x4f40a981188c6f 0x3be21e870f01de 0x137208cc3e90909 0xfa609d84b907da)) (q (w 0x91c1f382070909 0x1fb435984b910ba 0x8c426e42078356 0x146c28b80ee8caf) (w 0x1d92340c4eb09e6 0x10c408582db04c6 0x8c43b4875f03ee 0xdb4187884b0762)))) (q (q (q (w 0x1c3c09e468f866e 0x1fb40a1469b8276 0xb8235bc83f0d57 0x13cc0e342e18356) (w 0x13841c0870a8daf 0xe0627986b309be 0x1ade0af854d0d6d 0x8c430b87d70d2d)) (q (w 0xc4414d89090452 0xda417b862f0d6e 0xd441c985ff066e 0x15d235bc33706a6) (w 0xa4448d46e980c6 0x15a435b470b84d2 0xe0627b83808d6f 0x1d4428680030145))) (q (q (w 0xe3c17b815f0b3a 0xd441cb86b68e1f 0x4a420346b7866e 0x1ce604489448e6f) (w 0x1d6e013802d027d 0x8c427083110e71 0xda4023807102be 0x1ece2b486bd066e)) (q (w 0x1d6c3f684f50145 0x1ecc377804700e2 0x57c3178569107e 0xda402386b700e2) (w 0x121227ac6bd066e 0x13d23d9c4350866 0x11c37744f583a6 0x92a3dcc15f06d2))))))))) (q (q (q (q (q (q (q (q (w 0x15a441f82310fda 0x210613182da8f77 0x13cc3dc87bb0c5d 0x13d41a7802f00e2) (w 0xcdc1b4804702be 0x13d60e986b70d7a 0x1ade06c821b03b9 0x77409f82410e39)) (q (w 0x906015803103b6 0x9041c081c11191 0x9061a982f70d6e 0xb6a1c0c4f50bfd) (w 0x138426f8311096e 0x1ee60af86ee89eb 0x11c0af82410c5d 0xd442b486bd06d2))) (q (q (w 0x9061c0808b066e 0xe0601782670d01 0x17340ee817f0889 0x224377468181be) (w 0xda4023807102be 0x9023ddc6bd066e 0x81426f42418f12 0x10741f144b98972)) (q (w 0xb041c0484b888e 0x3743794381852a 0x21041a74851811a 0x21760df87ec9083) (w 0x1c2e13182970e15 0x4ea303c0430c0d 0x181c1b68045007e 0x232442e82448c0f)))) (q (q (q (w 0x1a642a686b3043a 0xd441a986b705ee 0xeb40af83370116 0x1ade12083b30762) (w 0x1adc42ec3ad0c5d 0x16416346b78482 0x153e2a781d8912b 0x241606c822103b9)) (q (w 0xdb2484c1c109ed 0x16416249398146 0xb04077493b852e 0x1d4077c36d0f86) (w 0x10f2160c27509ee 0x57c2a6852107d2 0x57c29585051272 0xc401581c70416))) (q (q (w 0x148429e82c10006 0x153429382db0a2e 0xd4c17b838302be 0x10f2001c33706a2) (w 0x1424018802b0a3e 0xfbc03a80a30dde 0xc187831306da 0xcdc1a9848102be)) (q (w 0x71e28b861e8007 0x9d4187830b1129 0x181c0e385410a9a 0xbdc00180090002) (w 0xcdc1a883530706 0xeb4120400382be 0x1adc00182408013 0xd441cb86988007))))) (q (q (q (q (w 0x50a001c003066e 0x15342c78143835e 0x904105c3b3038f 0xc3d982f702be) (w 0xd441a982410706 0x150428b4003866e 0x114163869b04ea 0xc3c185836d007e)) (q (w 0x1141b6403f8002 0x145c14b80590d36 0x401f854d0ea2 0xeb4001862e807f) (w 0x148407740038482 0xdb2077c0710a2e 0x57c19b86ef0702 0xfc2a680ef005e))) (q (q (w 0x57c19b802f04c6 0x1d4c06b860681df 0x5743d980730dae 0x4fa039c07f02be) (w 0xdb402f82a1040e 0x1bbc27d85450286 0x181c27384eb09e6 0x57c0f2808301ae)) (q (w 0x1cc0e483b300fe 0xbc03980ef066e 0x185c1d883b3066e 0x1ce041873880bf) (w 0xcdc0f280d70c0e 0x1a640af81c900fe 0xcdc02f834f0c2e 0x90431785ff0766)))) (q (q (q (w 0x9041d680030d6e 0x17e20683da8007 0x4fa077c09f0fed 0x13dc018802b05c2) (w 0xfc2a682db0ae2 0x1da4077881f0766 0xbdc1c1862f0462 0x57c19b835106a6)) (q (w 0xdb4021869a8057 0x144c27580a10216 0x50e22a80fc807f 0x1a3c0fb810b09ed) (w 0xb9a0aec23101de 0x69c0d5892710be 0x28427684f30496 0xbc01f856b02ba))) (q (q (w 0x3bc1d9815f066e 0x91a01fc7690462 0xfc1a7815d8166 0xc01583370462) (w 0x17a001c2410d6e 0x180c366802b8796 0x4c0b6403f8c02 0x5b6009857c80bf)) (q (w 0x612103c0130ec1 0x4c0ce41858026 0x9d6009874c833b 0x7a00cc0130031) (w 0x4c011401f8026 0xa5e00988788047 0x18ba009c01310c5 0xe12083ad0006)))))) (q (q (q (q (q (w 0xb060af80710ddd 0x14b2170c0190b55 0x217412042e7845e 0xe0e03983528703) (w 0xec41a7826d0415 0xc19b838102be 0x71a001c2410012 0xdfc004815f0736)) (q (w 0xe0412083b30006 0x261d686988007 0x2442001c2410006 0x7c17041c7837a) (w 0x112c1ee420b8046 0x792120c41f01e6 0xf8a170c0d3019e 0xe0620f80f30896))) (q (q (w 0xfa600c80230aad 0x91221ec8331219 0x112e0eb890302e2 0x14b222ac3eb022d) (w 0xf8a273c2150436 0x196227dc41f088e 0x17a284c28f121e 0x1212289c1b5036e)) (q (w 0x3dc3bd445588aa 0x8f411d805e8a3f 0x15f621482d08a7b 0x1a5230fc4590d9d) (w 0xe0a32cc5ff0b0a 0xe4c19b82910e16 0xe0e10d89248523 0x191a1c9c01f07d1)))) (q (q (q (w 0xfa620c88e5092e 0x332323c11b00bd 0x156413a80cd8236 0x135c11b84548d1f) (w 0x210222ac1f303ea 0x224041807309ee 0x21743c4862e8d37 0xa84148834e8d6f)) (q (w 0x14ac275854904de 0x12408b851b0a42 0x1d7c0fb83ed032e 0xb12137c33706da) (w 0x1b5e1348353004e 0xd4a377c2691251 0x15ca34dc6ef0d36 0xfb40cb81170a46))) (q (q (w 0x8c427089470622 0xcdc1b480470006 0x1e542f2470b8d7a 0xc13747398006) (w 0x3bc0af83b30762 0xb84347426f8462 0xeb434f86170e9b 0x14f40fc475f8e72)) (q (w 0x51c0c1853c8ec3 0x147c030870d0242 0x174c354857501ee 0x1dec078853c828f) (w 0x147e13a870d0307 0x25c04885c30abe 0x13ee07b84fa8f67 0x24404b81470f66))))) (q (q (q (q (w 0x10440a640cd819a 0x13ec3114147824a 0xaf413380cd0ef2 0xcdc03f835304c2) (w 0x60e13a8182819b 0x1c3411e801d0a3d 0x104630b869f0b46 0xeb43af8091012e)) (q (w 0xcdc34d451f8e72 0x28435b823101de 0x1d7e46f866a8d37 0x1ece3af83a111a9) (w 0xb6c039834f04da 0x57c19b808909ee 0x9c43d940738142 0xd4c17b82db09ee))) (q (q (w 0x1ce419b80730d96 0x1a6c050823101de 0x57c28f86b704de 0x1df2039c3b10766) (w 0x226130867509f6 0x53434b83c511a5 0x3dc211814707be 0x168c03080890d2a)) (q (w 0xb6c27b827104c2 0x25c365835305ee 0x1a6c039807f0122 0x9bc07783670142) (w 0xecc0af851f0462 0x1adc19b83ad0762 0x2263dd80738e72 0xafc1e086590c2d)))) (q (q (q (w 0xda4044835304ce 0x33439c8073066e 0x237c30840cd8e72 0x1de20a3c75f0b0a) (w 0x1d3434f426f91be 0x51e0a383cd04de 0x1ea442a89370491 0x9261e384e108ba)) (q (w 0x8cc26a81150fa9 0x1d41e384850492 0xe3c17b80a30e1e 0xd4c3ca81468147) (w 0x33439c83370112 0x25c3ca84108113 0x1c2c39c80890122 0x17fa039c6b700e6))) (q (q (w 0x3360398089875a 0x11c03985f50521 0xd4c038834f06d2 0x45606686bd066e) (w 0x175408a88df0bf1 0xcdc1a9807f0006 0x14243bb411580e6 0x175403f88de828f)) (q (w 0x20fc05142498006 0x16742868523008e 0x180c14d82bd0bfe 0x17d435e828f07d2) (w 0xda40a382490d96 0xc2ea85f1066e 0x1adc03980cd022a 0x28c044870a8147))))))) (q (q (q (q (q (q (w 0x1b9c039c6b700e6 0x2ac0bd80b68113 0x7740e081bf01da 0x1cc001821d1192) (w 0x146429a850f069a 0xecc1d882f705b6 0x18bc133826904a2 0xa7434b40a3875a)) (q (w 0xc447284f70ea2 0x23240ee81bb0382 0x18bc12882db043a 0xd3417b80a300e6) (w 0x23dc1d683b30762 0xeb430b808900e6 0x28e00183ad0bca 0x11c128821d0009))) (q (q (w 0xcdc3b7862e816f 0xcdc35e8369016e 0x23dc04480a300e6 0x754492408980e6) (w 0x14940648485015a 0x148c0ca84d7046a 0x11540fa81f30a36 0x6f419b8367052a)) (q (w 0x28e1d981eb000e 0x1bbc16d82f30585 0xdb436b809f09ee 0xcdc0e380030146) (w 0x1cc04481eb000e 0xa82051c3b30762 0x135c2a4848507d6 0x11540fa81f30a42)))) (q (q (q (w 0x2322056c3b306ce 0xc448d40b7837a 0x22c1a981db05ee 0x28c056836d013e) (w 0x6f400183b10766 0x7ac0038337038e 0x13d2001c08900e6 0x13dc2768529046e)) (q (w 0x76c25c803102f2 0x192c1a682f7000a 0xc36986bd013e 0x1c19b81c7037a) (w 0x1db4044807303d6 0x136a001c073066e 0x1621884350012 0xc6c20340038006))) (q (q (w 0x1ce07987868013 0xf72044c4650805 0x17a051c447083e 0x9d40f087c70f0e) (w 0x2b60a681510336 0x32607b80690846 0x3361ef857b07b9 0x100a08ac427025d)) (q (w 0x2b2097c4dd08b2 0x15ea056c0f70e2a 0x51e1ef83dd0072 0x5ee244848d03ca) (w 0x7a40e580f100bd 0x65c26e419583c6 0x10602084f2838f 0x28c032806104bd))))) (q (q (q (q (w 0x3dc204841f015a 0x112413d83e283ab 0x92622c840483c3 0x4c2134c7a704b5) (w 0x39428541318336 0x33c068814884df 0x926147824884e3 0xb9a148c95301d9)) (q (w 0x37c2d2429b8456 0x134421f8770853b 0xbce19487d085cf 0xf4a17bc41b0c31) (w 0xcde1e3831b81be 0x17321a6c2510ddd 0x11d21a9c1dd0b6a 0x50c1ef436788c6))) (q (q (w 0x3ec1ef414387b6 0x13143b1436d8502 0x9ec229438f871a 0xd9e197836687d3) (w 0x3262ec85a70191 0x7fc04881290add 0xfae25281c903c6 0x219c268844f00bd)) (q (w 0x1046266848f097a 0xa9a229c4a51131 0x6041ee42a788c6 0x40c12441819216) (w 0x115620688b48493 0x1aca262c4f309cd 0x11f442344d58a9a 0xb0602382c089af)))) (q (q (q (w 0x27227ac1bf0a15 0x128c2b6409d8392 0x78620e81e089f7 0xa9a284c4a510cd) (w 0x9543a442a7882a 0x147e0bb85308a33 0x1d92291c2510b81 0x21fc0ca453184a6)) (q (w 0x9461288750832b 0x198a2b6c2e1040d 0x124c10141118222 0x554230457b890e) (w 0x167604585f882ab 0x9d4289811b029d 0x6522d2c559044a 0x924270419584ea))) (q (q (w 0x9261d6873b128e 0xb2e16582fd0511 0x16d6244849703f9 0xf2c22a81871215) (w 0x80c11484e0830f 0x101c202849708b2 0xeb4252873b051e 0x9d4400805e880b)) (q (w 0x173624784cc8b83 0xe4a1a9c0df06a5 0xbb2325c39d073e 0x105420882a7089a) (w 0x12ec26885cd094a 0xd141e042a7899a 0xe741cf86268823 0x12ec3728626889b)))))) (q (q (q (q (q (w 0x1b0410145cd8922 0x1afc26d822908b2 0x12941d6840508f6 0x85c10f852c880b) (w 0x864110852c8cb3 0x1a6e0df81d88cc7 0x1afc22c87b706d1 0x5c412646b789c2)) (q (w 0x92235ec21b03ba 0xdba124c3ad0d7e 0x1b0605081f50092 0x121c24784b5025d) (w 0x18fe06f863e825f 0x962365c1af027d 0xa0c176801f0046 0x48c2024283850e))) (q (q (w 0xda236bc4170da7 0x2162129c25304aa 0xdbc0fd865b0622 0xdac0cc86be84ab) (w 0x82a12ac25503f6 0xda232dc39d073e 0xec419e82550582 0x4d408b425582be)) (q (w 0x87412581d7101e 0x6f40af84eb0a36 0x75a08bc7330462 0x10643694135805a) (w 0x1b4e19f893c8583 0x1dfc1e087fb1079 0x8dc082875c8dcf 0x1c2e27686e68ddf)))) (q (q (q (w 0x168a387c3990a15 0x15e238ac0930132 0x12d42a74739801e 0x7a2a7c4df0e3a) (w 0x204217ec2fd062e 0x84c2ee43178142 0x113c005805e8e93 0x13342688493097a)) (q (w 0x1a5421f863e8017 0x1e82227c8a10992 0x13261a985dd00fe 0x95449186071235) (w 0x120c0e0802f04ca 0x37c39a85dd03ba 0x14bc2b9425582be 0x6bc25085e48ae7))) (q (q (w 0x91c12682290b1e 0x45a250c62f043a 0x6f439781d7005a 0x13fc07780a1043a) (w 0x128430b83e50462 0x20404384f2822f 0x18fe22384548943 0x45e2ff81170c5d)) (q (w 0xc5c250c4a10cc5 0x1d360de8734862f 0x9f420e889311c5 0x21c0744751888e) (w 0x7740e0854281d3 0xe741a183588ebf 0x1d961c586268ec7 0x61e223840d030d))))) (q (q (q (q (w 0x3123b6c47f06d1 0xf82062c33508fe 0x874305477d910e 0xcdc3da87348f0f) (w 0xcdc34b4795837a 0xcde2ff85e50d2a 0x113e2648491089d 0x10fc1af82610ee1)) (q (w 0x84c26684d10922 0x113e1a9807f089e 0x6f437783170de5 0x13260d7858e862f) (w 0x13461ce839f122d 0x20823b8c2ed04b9 0x1cd441b8265126e 0x1e861e380df0b42))) (q (q (w 0x13ca3d4c6e10b81 0x70401787ed0c0e 0x17740ee8483037e 0x70606f88270e6a) (w 0x1ef435d81ef0d7d 0xd8c2ef87910f56 0x1c2a3d9c29d0bca 0x57c39781d7005a)) (q (w 0x1c2e0de86c10da6 0x1cd4413815f062d 0xc5e0de85d901be 0x120c19e845b0f41) (w 0x18a43dac6bb0db6 0x1ede2ec88db075a 0x95410988af0015 0x37c41386330c16)))) (q (q (q (w 0x1edc31483ad0bb2 0x24243d0400b8b4e 0x9ac12ac3b105b6 0x168421d87b505f2) (w 0x45c1838697066e 0x1794334844f09a2 0xc5c00586490d32 0x40c4aa400b83a6)) (q (w 0xc5e1d687ab0d76 0x15ca005c00b0c61 0x138439d8311032e 0x8c4399883f0d7e) (w 0x1ecc1c183ad0ad2 0xe0c4834337837a 0x1aec22e88450906 0x177c3ef86db0f7a))) (q (q (w 0x1d1a3d0c83f0ad2 0x1e843d9c21d0382 0x1bda3d0c3ad11ae 0x142c2b5838308c2) (w 0x1fec40e83210a56 0x15a43a383c10efe 0x235c1d685df107e 0xc842a687ec8def)) (q (w 0x235c3d986f68f6f 0xcde00583370f42 0x87426c81c10489 0x45c34b87b50db6) (w 0xcdc32485e50cd2 0x1eda0e0c00b03a6 0x1d1c1e0877f0ff6 0x179c19bc3ad107e)))))))) (q (q (q (q (q (q (q (w 0x1a54351864d0cd6 0x160a005c00b0382 0x1bde1e081c18652 0x18bc31487a1875a) (w 0x1aec0cb88888f6f 0x1afc27089470dce 0x1e443a082310142 0x2472373c3630bd6)) (q (w 0xe641e147bb8cb2 0x92a3e8c3250733 0x1eec11787d5834e 0x1fec2a686aa845f) (w 0xf043bf83210d57 0xeb441f86050f77 0x1e623fbc5d50bea 0x5c41eb83d3057e))) (q (q (w 0x142c32c824d0a3e 0x153437085c1031a 0xf041df8321071a 0x1e4441f87fb0fa2) (w 0xd8c2ed859b0bd6 0xeb40af87ba857f 0xafc1d68569107e 0xafe00587b70fee)) (q (w 0x17061e083450d55 0xeb441f86ab8efe 0x1e4633785df0dc3 0xafe3db82bf0c7a) (w 0x13ac292805b0825 0x248c0cb84610ad6 0x28435f84e1128e 0x24cc3a082310da6)))) (q (q (q (w 0x1743654413907e 0x23f42c780d70c7b 0x185c365c1c90bca 0x1a6432484130e83) (w 0x1e1409c44138bca 0x84c32c81050e62 0x4fa3c2c7ed05b2 0x16c1eb82c91046)) (q (w 0x99449d84f301c2 0x56441547998a9a 0x26c3cc85710f0a 0x1924499823101de) (w 0x1d041d883b30d32 0x179433485ff0826 0x56600587b7057e 0x63415fc6590499))) (q (q (w 0xe342a687a90fda 0xf041df87fb0642 0xeb4318883f0efe 0x193433585e70c02) (w 0x56434a86a30b86 0xe34173400b8016 0xc3bf83bf0a86 0x5642a1874882b3)) (q (w 0x3141b5860700e2 0xefc1c6835300fe 0xaf406f80030efe 0xf1c29840c5875a) (w 0xf5c1e8832301c2 0x98421f85830e76 0xd84363803d066a 0x24b404d837b0da2))))) (q (q (q (q (w 0xaf41e083bf071a 0x17cc2d383ad0da6 0x250a0acc5d9018a 0xefc1c682e7925a) (w 0x56430583ad06a7 0x2c2ec80c50be6 0xa82062c62f0c62 0xfb40cb831102aa)) (q (w 0x138438e81f10e76 0x1c9411880a10d7e 0x20e413740a1875a 0x155a0aac3c7106e) (w 0x4a426183fd0f26 0x101423b8475125a 0x56620a84a5054e 0x147c0ac81550bd1))) (q (q (w 0x91c1268233034a 0x15a446b821d0ff6 0xaf405085d7107e 0xeb41e0831f0efe) (w 0x235c3d983ad115e 0x175c1a985d482ab 0x235c3554159875a 0x9be1d6883f0ad2)) (q (w 0xaf4050815502b2 0xcaa0aac0c50016 0x8743fd824d035e 0xaf41e0877f068a) (w 0xeb42f3864d0d46 0x284173861882b3 0x22bc0ac8601057a 0x3140058155075a)))) (q (q (q (w 0x11bc25d891682ab 0x105423284cd06ce 0x92c34b8213034a 0x5661188769048e) (w 0x1ea40ac82e70c2d 0x16fc005844f0bfe 0x55406286950bca 0xa860e4803282b3)) (q (w 0x1a5c0d2841506cd 0xa9e11887690496 0x1f52150c09b0541 0xa8430b43538466) (w 0x13443d985ff054e 0x1794324800b02b2 0x2e0aa80c50d2a 0x1074062c8290b05))) (q (q (w 0x11641e0831f08da 0x111c45084b509b6 0x2c1d688af075a 0x9340d2814082ab) (w 0x12d422384db08b2 0xeb437f82131142 0x506005815511d2 0x93202ec05d0b1d)) (q (w 0x50431785e50992 0x13243a341558426 0x8c4101861682b3 0x4e4081824b0452) (w 0x17fc3be80d70992 0x121c247849302b2 0x18bc0aa87c10dfe 0x2c22381410bca)))))) (q (q (q (q (q (w 0x50604d83608017 0x81a0aac87f0b3d 0x1e7c1c142078136 0x64428f86b301ca) (w 0x39610e8747048e 0xa862ed86e70141 0xec1af848b040d 0x1be40e4894311fa)) (q (w 0x3942eb859b0baa 0xf041a2854d0542 0xeb43fd883f0efe 0x179c2f585db0006) (w 0xe3445340e58bb2 0x9ca072c36301ca 0x9ce34085dd010e 0x13dc48980e110e1))) (q (q (w 0xcd401e86d30e76 0x1b441bd860b04c2 0x9cc2f982e70282 0xc3d08629125a) (w 0xefc1c680e50b4e 0x14fc2a6856705b6 0xf041a285510a8e 0x1dfc31286350ff6)) (q (w 0x20920a0c631075a 0x5fc49b883708f2 0x1a04111815301b6 0x15c40a084b90166) (w 0xd142a685370ace 0x1fec3bf83bf0782 0x3941d686350c4a 0x1d7c2ee40b38c62)))) (q (q (q (w 0x59a06dc0df0e6a 0x1b020a0c2530da6 0x94c27b81410d8a 0x20fc2e041418da6) (w 0x59e252820682a7 0x2ce059826f01c9 0x932072c3ad02a5 0x1c020a9c21f0356)) (q (w 0xcfc33184ed026a 0x1ef408480450906 0x11c209ac7ab0d76 0x61c0c0863708b2) (w 0x61e223840d0796 0x107449688c706b1 0x18cc09a862904fa 0x189405985f3030e))) (q (q (w 0x182a09ac3ad0c6a 0x40c08686bf0fb6 0x88e1d687ab0d76 0x118409d81ef03f5) (w 0x9240a0823700b6 0x142413a405b875a 0x3ec02d860b07d6 0x10341e5845501ae)) (q (w 0x23c31482230c66 0xb6c2a6856b026a 0x17643fd852b0aa2 0x169c31280b3088e) (w 0xefc1c684110c6a 0x16e1d683c1063e 0x4d626d819908c1 0x16e02d83ad0efd))))) (q (q (q (q (w 0x11fc0f7c43d06dd 0x61a0fdc6bb052a 0x175c0fd85e902ce 0x3940af859b0dce) (w 0xc842b4854d0a42 0xefc1e08391063e 0x1f440af805b0166 0xefa072c8e9075a)) (q (w 0x1e420b3c3a70722 0x16e02d815f01ca 0x30c047841d118d 0x9f41df838d125a) (w 0x1af40d385f681cb 0x3920c3c21d0e8e 0x16e059805b075a 0x251c27081970cb1))) (q (q (w 0x15342c18231048e 0x15a40af83290ff6 0x2ce1e0877f0822 0xa3c1b4833d0bd9) (w 0x10a416a82d304c2 0x284318862900d2 0xf043bf831f0166 0x15a40af805b0822)) (q (w 0x14741b885508167 0x1aec0fd847b067a 0x1b5c2c840e58ad2 0x1dfc19480e50b02) (w 0x16c099815f0782 0x20c20fdc0b301cb 0xda436783d5067a 0x18cc1478261078e)))) (q (q (q (w 0x10a416082d305aa 0x18c4314860b00d2 0xf0418f877f02be 0x12e40df85928447) (w 0x88e314822300d2 0x1d1c12381911085 0x88c41f87fb043a 0xf04208856902be)) (q (w 0x26c2d242238efe 0x182c2f980690852 0x7ba129c5a70c52 0xb4c301828f078e) (w 0x17c403484290582 0x7be09986010bf2 0x6540c68843057d 0x14740f7809b05c2))) (q (q (w 0x57c3fd85510a9a 0xc7c3bf84110ad2 0x88c129883f0782 0x2ce02d80b303f6) (w 0x21c2a782370cc5 0xb6c0a085f30e16 0x111c0ea85690a9a 0xf04190877f02be)) (q (w 0x16c1df8391071a 0x21c39741ef8166 0xb6c0a0857f043a 0x7bc0af81d50ad2) (w 0x1dfc19083290722 0x2cc02d83c1077e 0x9f446e40e581ca 0xb520a0c41f0c52))))))) (q (q (q (q (q (q (w 0x7be13e80690846 0xf0418f80e50281 0x394050805b0166 0x50618f81408143) (w 0x158410e85d10e19 0x7ee04c80930df6 0x162419181ad09a9 0x17e43a3821d048e)) (q (w 0xc1c881fb0b0a 0x504337877f02be 0x28418f81ef0c22 0x2cc07283c1077e) (w 0x26c053405b80b6 0x27c07f40a180d2 0x2ce24a83e8813f 0x210c29283270361))) (q (q (w 0x16e1d6805a81cb 0x2b207fc3270731 0x2cc37240ad8846 0xb4418a82bb003e) (w 0x9f403481ef0ec6 0x1b8c0db81008167 0x16c31741019026 0x17943b486168283)) (q (w 0x6c60a0805b0d2e 0x1ed413583b304a9 0x10ec34c86490cd2 0x168406f883705f2) (w 0xaf410e80da83df 0x10ec41b82f903de 0x16c00180df0b42 0x75c06e87b883df)))) (q (q (q (w 0x11fc19f883303f7 0x88e35d87bd0906 0xcb413b81af12a1 0x14ac2a8855b0a7e) (w 0x17416282c705e2 0xc11183b30762 0xa540f786990c92 0x87402d862f0cd2)) (q (w 0x18bc2ff85e503d6 0x1fc3a8405d80b6 0x212c06b821d03ba 0x7bc34a805d04fa) (w 0x16c31785e50bfe 0x16c365862e80bb 0x7be02e805b0cd2 0x23f447c8781112d))) (q (q (w 0x1740f781c90136 0x6c402d86970016 0x17604c88c68017 0x252c26983650909) (w 0x1f0a0d8c3c70db6 0x7b40d841ef8ffe 0x1c520d8c7df03de 0x10a449680a70202)) (q (w 0x284334410180d2 0x8c446681b10bfe 0xbd441040a180b6 0x91a0d8c83b0586) (w 0x6c4132854d09ce 0x8a40b7894b0762 0x116c08181f90ec2 0xa5436d87df032e))))) (q (q (q (q (w 0x65e30b85bf0d32 0x29c26883570019 0x19a421480690202 0x28430b81d3032e) (w 0x1a3a006c05b0d2a 0x185c00685ff0136 0x16c34a85bf0142 0x36005814102be)) (q (w 0x14a4279809f111d 0x65204fc22b0536 0x1c342d1865f012a 0x6204ec5bf013a) (w 0x60a050c32f0662 0x2762df809d047a 0x1f2059c4230165 0xf6c02f8849039e))) (q (q (w 0x197c38a80a300e6 0x185c03ec70d0b6a 0x16c2df82290462 0x112a051c447083e) (w 0x6f40b180ef043a 0x28e05183cd0266 0x111c20f85bf00f9 0x98440a815080fb)) (q (w 0x14f4289838101e6 0x28c30b807d0476 0x16c14a85bf083e 0x16c1b180b30cd2) (w 0x5040af800d0016 0x1f40ea85fe80fb 0x2e02d800b001a 0x2e005805b0d2d)))) (q (q (q (w 0x92a006c05b022e 0x28e118807d8992 0x2ce02d85e50282 0x185c25282070019) (w 0x16c2df800b0166 0x8b410b82468167 0x1cc444e81f281df 0x78c29481bb0a3a)) (q (w 0x91c125821302e6 0x6540c6823101de 0x1a6400583e50136 0x2e099805b0b7e) (w 0x504005809d0c2d 0x2e006805b0166 0x1eaa006c2330489 0x8b4285405b913e))) (q (q (w 0x2ce11885d6813b 0x22fa079c31b0d45 0xbec0fc410181be 0x506033853a822f) (w 0x129c0fe84990f1d 0x8a426e41638ad2 0x1874218843502c6 0x60e23187e682c7)) (q (w 0xd420b1c1630d19 0x119c0c441958e7a 0x6260b082dd0662 0x11aa014c0290271) (w 0x1741ac4197820a 0xc2c3b6405d86c2 0xee415c41b19122 0x14409541d586f2)))))) (q (q (q (q (q (w 0x126a095c4030802 0x80a0f6c0d301aa 0xc2fe41ef80a2 0xc2b242078bf6) (w 0x99c41d42238016 0x41c40c813c8457 0x1be05a806e820f 0x16ea05ac22101d9)) (q (w 0x129c1bc423b8fca 0x21a400188ca847b 0x956045872e84a7 0x7f2135c4870fe1) (w 0x200a137c4a70a7a 0x23aa139c4870922 0x6a4195429b8932 0x96c12e83728353))) (q (q (w 0x185400186128543 0xae6001862c854f 0x114a15dc92b0d09 0x584093816d0346) (w 0xc005867882c3 0x40423f81b882db 0x34406a84068203 0x16ec25182ab0347)) (q (w 0x17f40058206857f 0x35406887ca8583 0x22fc09b877485c3 0x11e41a087310b6e) (w 0x4bc3d681ed08fa 0x101c14784030462 0x1ca406a80d10946 0x15dc31f855f0aae)))) (q (q (q (w 0x5c01080cf0446 0x102c138412f803a 0x7b61a081ec84e3 0x1f942bc823104e1) (w 0x88c2bb8561025e 0x7401080170ba6 0x80c1188578825f 0x34c01082718452)) (q (w 0x22173c01d002e 0x2606a80d1003a 0x5c2e3812f0add 0x174a097c021003a) (w 0xbe62dd82f58446 0xc6e010801d002e 0x5c2b2827303d9 0x34c138801d0042))) (q (q (w 0x5c010856f01a2 0x34c1384273803a 0x171c251856f01a2 0x8400e80170636) (w 0xd4c0b987e284e3 0x115c1dd82470496 0x105c2b385570e2e 0xb0c19085010a9a)) (q (w 0x1c64206855f04ce 0x16b400e80170042 0xa3c2df83238b96 0xcb62ae83b48657) (w 0xb84139832b0add 0x4bc18d85c70946 0x8400e80170ac2 0xbbc295427184e2))))) (q (q (q (q (w 0xc7415182ed0a8a 0x8fc36180b1008e 0x16b40b481650af2 0x7400b80210b96) (w 0xc8c1be83470fca 0x1c640f683af0b6e 0x3441e484dd09c2 0x171c1fb85bf06c6)) (q (w 0x116409783f90ac2 0x5c010856f04e2 0x34417340b1803a 0x13841d280b081a3) (w 0xfdc2b7845901a2 0x5c138812f0b8e 0x8417c8021003a 0xafa058c01d002e))) (q (q (w 0x174c11180d1882a 0x171c00e80170042 0x7417a40b18162 0x2402097c0170042) (w 0x5961a084a703aa 0x75644882930585 0xd0439c807f10ed 0x159415e8165079a)) (q (w 0xf9401080170aee 0x8400b856f003a 0x205a111c0b1003a 0xe74176823f854a) (w 0x742bb88ff0e12 0x15e2138c0170042 0x5c01084a70e5e 0xa943b54273803a)))) (q (w 0xafe00e80170042 0xafc1b983b905d9 0x1fc13981ed0976 0x174c47f821d04e2) (w 0xd042b782230b66 0x8400b85770aca 0x1ed803a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,876631),(3,1491011),(4,9076843046386605293731),(5,16980287575),(6,35738154827823),(7,35737819324436),(8,212945636320753039272520499204),(9,65894390187793823386845316),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,80273342496784),(20,216195324652363781),(21,129757876101316),(25,1026931228107227284),(26,1613957),(27,77380587620352029118341288),(31,882804489857040436),(32,14942159958721828036612),(38,122060220211335),(39,119989023840511190087385094),(45,7010586963372596191305),(46,70126147137343280272277672),(47,102266259734690),(53,81917978796085),(55,3431454719218492252168),(57,9335097462319832473769),(59,7342691439533838475398),(62,52780920717353),(68,9076843046387410395302),(71,1031445275242733749),(78,2150158270771006118245676999884844),(79,1182079706313987707294388824990926874981056516),(80,119860794826885),(81,52780920660009),(84,1031445275377049801),(86,9335083936124767641736),(88,1335398),(89,819747495520755752),(90,88255274455431388676268036),(91,46733606707253),(92,118209647952019),(94,85232664889097875078922252),(97,1031445275242807497),(98,109957673001024),(99,99515802632276),(100,9335083936124766781480),(101,8523427204579471057065),(102,70126147164364328548991108),(104,127007083225174),(109,250089278182088114108220383238),(113,3800452665382795665449),(114,9683530055974472675523178019271357606829696057384),(116,55528894382085),(117,10773132750418941878276),(118,10773348923201055662084),(119,532539),(121,8412201745201760739369),(126,810742502202318980),(127,6510190609),(128,3726625148993387438100),(131,549464995813982215),(136,56628540219439),(138,16980582569),(139,8486430125394151063735),(140,4501505510174120886311),(149,609138438975003871658447847592),(150,117110606307506),(151,1335383),(152,1035927981732978822),(154,13503566157191332872255),(160,14295834757),(161,626467786025566774630070681732),(162,117107921231941),(163,70126147164364328548991125),(169,4362444841),(170,12617801780),(172,52780920643625),(174,51131653275669),(175,67),(176,127558852468911),(177,7181353014),(178,8486470664937690030214),(179,6510305367),(181,454917444139106381),(182,16979329111),(189,74659729681894429093699748),(192,71335183677961894102442152),(193,9076843046387611984070),(194,77380550686333686760734924),(195,32038969482768518379372550),(196,8560325190828959309989),(202,414377898989232148),(203,2150098843603716459575852614696964),(206,105015844151461),(207,135252212621487),(208,609136625549358428175966994566),(209,1108013067185733795),(212,17614096561584327188257083269163917359),(216,463918595811434566),(217,32038895664264827462058000),(220,454910297112125460),(224,53331750363200),(227,67074370428967),(234,463924642991120452),(240,125907840344228),(246,734142270370644021),(247,9076694405056833142919),(252,12752183462),(253,148569127168390504817866457094),(256,135252682399925),(259,117661972725812),(260,125908377215123),(261,981897982156111924),(277,486445391383535689),(279,1819512527936479273),(285,12282257494),(286,118211594469559),(287,14430101705),(288,125909249401001),(292,8560329635047307460663),(295,80273342496835),(296,262473514794756239832910438404),(297,981902380739707084),(298,46733271162933),(299,959377233696587923),(300,887298196832829572),(301,896305396087570564),(302,950348591616016516),(303,124804368744580),(308,74356280534697629862477956),(309,16846086342),(311,968374537145385122),(314,1139514621721690274),(315,11953940565911115702276),(321,1031444175731146949),(324,954875284611965060),(325,1026932878649892996),(326,70126110207823587592184006),(328,262473513614020486333089488900),(331,68916815457832183499653268),(333,117111747141780),(334,463926290647785513),(335,12027664488512367419398),(336,74357129229031411410845828),(337,12027736550504854511622),(339,117661972742198),(345,16510574807),(347,963883583378350214),(348,14361993280),(349,136903426236500),(352,139102583685172),(357,954878033323925636),(364,35738154885168),(365,15053020595190753755202),(367,923326993851793540),(369,932334193106534532),(370,16913244367),(372,986377388634980484),(373,454916894853079117),(377,436889300593090577),(379,1121524412534521910),(381,1035941177416278183),(382,1076480171736342663),(395,824215363167903817),(406,262472306053458114634320543810),(409,88255311515560969450618884),(411,262472607989688540922607214633),(422,262470492295739760873408970758),(425,4362461225),(438,8560320698774204096645),(440,67077122302031),(442,14899929286),(449,454899300049502253),(451,138555311235258),(455,636377653311096785368995504210),(457,981897982156013608),(464,12684107838),(492,1643872141999194156),(500,9335097462319832735945),(509,56631426015279),(516,125906229469331),(517,11878801470),(520,53332622893135),(534,1031448573777617060),(539,53332018733109),(540,19647332235249081842548777),(542,88859848212345678522023959),(544,200118431940684),(545,200118431940652),(546,200118431744044),(550,9335169515514951745656),(554,129757876101284),(555,454914145604223049),(563,131407076245678),(569,35737685008401),(590,2040039),(592,32038969464754120205443078),(598,139104933036264),(607,9076816018191838306482),(608,1040453574143000708),(610,2150098845719558045365482201071620),(611,53332018856013),(613,53331616145476),(619,6510207027),(628,53332018872340),(629,1769950938648330244),(631,414377898519330836),(632,262474118076930293647676858374),(633,1823994134176776196),(634,2150158270771006118239079124811820),(635,1842008532686258180),(636,486444291267928132),(637,1071983720276877513),(638,1031442526463664276),(639,35737819324438),(640,55531042119757),(641,3186967),(643,3252503),(644,1044962122311065775),(645,262470492037476332793191841836),(646,3350807),(649,102266461036706),(650,3252517),(652,32039670540121858879045636),(654,3252519),(655,490934144717955118),(657,30225949719762040749342724),(658,1769972931565568044),(659,14352044320389790793794),(660,1783483730447679532),(661,14499618272979467206722),(662,1819512527466643500),(663,1842030525603495980),(665,1107986125593821247),(666,14794766178158820032578),(670,105015642783906),(671,3252549),(672,3318085),(676,3318087),(678,14942340130748496445506),(680,14610298737421724516418),(681,70126110207819738898407560),(682,80273342496875),(683,756685010740740136),(684,103366375415956),(687,1026900988382969956),(688,900800198816596040),(690,954843394345042004),(694,135252212621460),(695,80273342496832),(697,33551602663459632861003820),(698,138548264091780),(699,963850593599782998),(700,819735405523927094),(701,138001461469350),(702,905332389907341448),(707,1035908187637710950),(716,454893802491289620),(718,900818887225442325),(720,463926291520200745),(724,127008023060627),(725,810728206269186100),(727,8486470663287281696936),(728,53332488560657),(730,15235268791),(732,4021795574920730132524),(734,463906499438485545),(738,463901001544704022),(740,995412079304810661),(742,76473819473160116897390712),(743,1116972980930379896),(750,454900949786730537),(771,391858250309730311),(774,135254830178519),(775,1031441426616492168),(783,131398552559686),(787,1117012568181407864),(798,328798509677707281),(799,139103724937380),(801,8560329705973257527462),(803,6863013048721104756898),(805,9335047913926496157736),(807,959359089606967336),(808,35738288988177),(809,2048766033420227578026672261546020),(810,1031442526463713481),(811,67077591801911),(812,1819512527936528430),(813,9335047913926496256052),(824,454910297179234340),(845,32989308690452),(850,52232104517700),(857,1819512527936544812),(859,74357461319966529617059902),(862,35737685041172),(863,6308913214),(868,34088551882774),(870,130304208306228),(871,60480052568134),(874,35738154770449),(876,8707894651363880632489),(878,74357498236005668642955430),(879,127008023134409),(880,3911146640623465406505),(882,1139527817807634633),(884,1135017616814973060),(885,122060220735623),(886,67076518060087),(887,30240126918697),(888,3173137230899041058820),(889,30240126828564),(890,4362526768),(891,53332622778432),(894,16712007863),(897,17181909175),(898,7933005284632488460420),(899,6510272592),(900,120960709206164),(902,104465886945415),(903,2150175606465544500002193808932908),(904,1044947826982305928),(905,9076843046387410083975),(907,1639365795270721604),(908,6510305342),(909,14161469606),(910,6308741171),(911,9335052421375286984858),(912,382843355748802580),(913,131407076188334),(915,118209782366374),(917,454899300049428500),(918,4362567735),(919,32989040254996),(920,35737819299878),(921,35737819324454),(922,454896551270432809),(923,74357498236005667501957255),(924,55011511845290072835792916),(925,53332153090118),(927,15089679871965743341574),(929,91816603738182),(930,3800466176181140906025),(931,4362510384),(933,10256777048639016419346),(934,454896551404675113),(935,32989040255012),(937,100617461989524),(938,6510256208),(939,103908211408944),(940,67627347927078),(941,26391030702085),(942,34088551882790),(945,139102919499972),(946,5071216486275903656476699322957944),(947,454892702644117542),(948,463918594737496105),(951,53332018872373),(952,65894242622850078675615876),(953,1026930671908069440),(955,8412616116498780954676),(956,8412616117598292582454),(957,103366375415972),(959,6510329933),(961,53332622876752),(963,100059652210741),(964,6510329941),(965,436895898602676292),(966,8560320698775009263749),(970,633901773896041289189075361833),(971,135254830145749),(973,1044961022799618212),(974,118211795779732),(977,118210789040275),(978,1031445275242807501),(979,1107994922022486151),(981,463922444504735782),(983,8486470663837037428870),(984,67627347927110),(990,463922444504735766),(991,139104932921559),(992,1153060609606852796),(994,117112082825397),(995,124807187701924),(996,124806717800596),(998,118211795779765),(999,1040457422433992870),(1000,6510190665),(1001,1031423832416747653),(1003,127006345191605),(1004,8560329696077853819015),(1006,56631627399206),(1008,1139540462862303355),(1009,2150168177918171692144604718940204),(1010,14429905059),(1012,16712007895),(1013,2150190453584585897409895756611588),(1015,91820294275113),(1017,262470492037476332793527459884),(1018,16980582615),(1020,53332421550148),(1021,794715),(1022,6510305365),(1026,463924642386993193),(1027,463926291654434857),(1028,1117015317564457080),(1029,76473708644076886601162872),(1030,122609976574016),(1031,3691388975),(1035,14430101702),(1036,8187682863),(1037,120960709206197),(1040,4021795574921199894572),(1046,463909248888660009),(1047,247725470584791078),(1049,56631425687559),(1050,56631627227183),(1051,59380540940324),(1053,59380540940356),(1055,6308765755),(1057,144294679032498808326202026140991415001134),(1060,108312969494662),(1062,414377900465856589),(1063,127008023158985),(1064,382836208453361669),(1065,14430027871),(1067,968312956708642854),(1069,7181475908),(1072,1135026967160701076),(1074,9335119966572329345156),(1075,9076843046387410460847),(1077,122060220809399),(1078,1139540462862303419),(1079,1117010918779699320),(1080,56631627382820),(1081,1040449725382860936),(1082,1117012568382709880),(1083,8412674679794329354372),(1085,14942340134597927993410),(1086,14610298741271156064322),(1088,127008492937417),(1089,70126110207819738898301060),(1090,1044949476249747589),(1093,12027664488512367419431),(1094,463906499438460975),(1095,463901001544548359),(1101,53332622778385),(1105,16980582646),(1106,118209782030471),(1108,7785431311700773118084),(1109,74357424376962982667149446),(1110,9076834030390317572230),(1112,138551887667281),(1113,1044961022799421613),(1115,135254360367302),(1116,4021795574921199894565),(1117,10810269458237556883522),(1118,120960709206212),(1119,454917444139032612),(1120,454914145604149268),(1121,135252212498579),(1122,120960574963845),(1123,70126147096801536703266948),(1126,4362526773),(1127,12684107831),(1128,968378385771675814),(1130,1031427680908943508),(1132,127008023134406),(1135,13490266260),(1136,454916894383292489),(1137,1031441426750709908),(1138,127005875388585),(1139,135254360342735),(1141,117112082899092),(1142,122060220784775),(1143,136904097587413),(1144,1139538264443338916),(1145,574473397570472581674774593668),(1146,17181909221),(1149,35737685082132),(1150,117110136520868),(1151,1139528917520589001),(1152,122060220833975),(1154,29140078370836),(1155,262460819745340580137078677510),(1157,71335183677961894102401192),(1158,88859848212345678522023942),(1162,60479649800254),(1163,119860593524832),(1164,118211795796151),(1167,454892702778335252),(1168,67103316016415099577221252),(1173,16980582583),(1175,135252212621478),(1176,10773132750418941878293),(1178,463904850171043881),(1181,391853304319385607),(1184,12684107824),(1187,51681207705638),(1189,463922444504735806),(1190,122060220588198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652808,get4 s2652808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15940b288cd0af1 0x10b400e8021002e 0x35406781ed0b86 0x15dc2b280b107ca) (w 0x7400b80210ade 0x7b447e859e83db 0x8406780d30aca 0x15ba069c01d002e)) (q (w 0x7400b85790e5a 0x20b20f6c2130042 0x88e086823110ae 0x15dc3f281ed02a9) (w 0x740108017025e 0x214046801082ab 0x5c39c41ed837a 0x7b2138c021003a))) (q (q (w 0x16b411887330226 0x34c2b780b104e2 0x4bc0aa823b0af2 0x76010801d002e) (w 0xd42027c085009d 0x21604280b18676 0x34e06a80cf0859 0x35606a80cf0f35)) (q (w 0x4be1f8888b07dd 0xd720aac3a50541 0x234076423b8132 0x8540df81d703b2) (w 0x24404b8576811b 0x184032857684e3 0xfec41a824284e7 0x19c41a74243878e)))) (q (q (q (w 0x60e15881828543 0xa0a15fc44907b5 0x13041bc83850632 0x932170c4a30682) (w 0x9da173c17f02ee 0xedc14142ed85e2 0x8ee13f823a85eb 0x14b213fc4250f7d)) (q (w 0x6217cc35310f6 0xde4009c013054a 0xd0447f8797076e 0xc6e1608608854b) (w 0x126a18ec2b51231 0x1e603c83770712 0x1e41ad82e106b9 0x1e61e584a30682))) (q (q (w 0xaa0c1c4a30305 0xc8e14182e18892 0xde203cc01500f1 0xcae25185ab056a) (w 0x12ec19ec3a1099d 0x129c1be43458cb6 0xe3418f83c286af 0x127c306435d8bfe)) (q (w 0x111422f83d886bf 0xf441ea817d1042 0xd96419888e86c3 0xd9e1db83b90415) (w 0x9ba1b5c6f50be1 0x167c28981b7039e 0x69416085f306d6 0x2344114824a84df))))) (q (q (q (q (w 0xfcc081810d0be2 0x17541608379051e 0x2a432a865a86d7 0xdac30140a98582) (w 0x125c24a83c50796 0x111c13781810912 0x6062f981a5083a 0x9be2238941099d)) (q (w 0xdae23f83c5071d 0x4bc024873f0a95 0x13641b583ef07e2 0xf0c1df84770616) (w 0xaf41b1838d06ba 0x6042ff841d088e 0x180c09980a90bf6 0x32e2f882c10196))) (q (q (w 0x12f42bd80730c8d 0x167c06584cf091e 0x17c4114841d088e 0x15ec3f783dc80e7) (w 0x1d6c02040cb891e 0xd5409f81390a5a 0x98406b816f0676 0xf6c1ee890b071e)) (q (w 0xe342ea86050bea 0x32c13787c10b6a 0x8cc2f880730baa 0x84c11482050462) (w 0x1074223824d0496 0x210a020c0a90bf6 0xfbc0c6847f109a 0x11c430184590e46)))) (q (q (q (w 0x214c18f828f0556 0x3bc3c483c3075e 0xaf430285f5072e 0x17fc02082c10ffa) (w 0x107405485fb0302 0xdd2020c5f3088e 0x19c454407386ce 0x17d407f887a8153)) (q (w 0x181412386590c0a 0x180c22e84d90bfe 0x1c7a065c2c10556 0x23fc1ac801300ee) (w 0xab42cf85fb0682 0x32c2f940ff8582 0xa3c02086010d9e 0x10616082ab0c06))) (q (q (w 0x17ec1c680ff0e11 0xb042ff8789077e 0x17fc3c485fa8197 0x104065836711fe) (w 0x1e22020c57f0582 0x23fc2fd804110a6 0x1ca065c5ff0582 0x10606582c10082)) (q (w 0x60a039c2630f15 0xc843c140cb881a 0x17e42fa8821075e 0x2942e240ff8082) (w 0x14142f882a301d6 0x13ac1ab854b0a2e 0x10c14784f709e6 0xb24161802d074a)))))) (q (q (q (q (q (w 0xcd419d8355077a 0x5ac1ca85010906 0xf440be80ff05ae 0xb041b185f5117e) (w 0x3fe02085f90ff2 0xb0a097c13509bd 0xebc19084db0622 0x3fc23f88e0826b)) (q (w 0x1042fc86010eee 0x5f43fd882081ff 0xf1c41d81d507aa 0xa2c19582ef0c06) (w 0xd64462809304c2 0x17ec1a0865b06b6 0x1042fc85f501fe 0x4fe2ff82c10c02))) (q (q (w 0xb0c16480430545 0xebc19083bc82d7 0x60e15a88d88303 0x18220c6c4a71185) (w 0x1e9409f41d58082 0xee43048205873e 0x15fa137c34106ce 0xd6c1c685ff0b62)) (q (w 0xd12145c0410bf2 0x81409f820b088e 0x26404985ab11da 0x17cc11886090516) (w 0x4fe1a0826f0be2 0x18241a0820506cd 0x4fc253890111ce 0x128c1bb413f8682)))) (q (q (q (w 0xd6403b838a840b 0x5ce0b9824a80ef 0x6c2105c2310ca1 0xeb420841b18612) (w 0xa3c3a1820284df 0xa2e1bb83750932 0xdbc1b4847f0879 0x129415787368547)) (q (w 0xf740c5877a8613 0x33420783cb01f2 0x1562066c3cb01f2 0x1ee03d87d7041a) (w 0x1ec24d82110fad 0x1ee0e483cb094a 0x62c0f380950199 0x49c02f80f907ba))) (q (q (w 0x8400a81c90796 0x56252892f00f6 0x3e41ee818b03cd 0xdb40a387d28043) (w 0x33c31f407b81f6 0x51c1848258812b 0x3e401083df0072 0x8600a81c90796)) (q (w 0x129409487a70c85 0x15da066c1c90796 0x5406685650006 0x1ee0e483cb00f6) (w 0x7a004c0d30011 0x126c1a18283057e 0xffc15b82030422 0x1424459805f0392))))) (q (q (q (q (w 0x129403d80090796 0x1e3412c40cd88c6 0x111c2ba418b87be 0x101c094818b01f6) (w 0x241e58015019a 0x21241ed84a500f6 0x33420381290316 0x1ec00480150796)) (q (w 0x3ec0c540cd894a 0x100c200812904b6 0x1ec00480150796 0x11a41664129894a) (w 0xdb413e825b07b6 0x2409480cd0612 0x541e584a500f6 0x62c42487cc8013))) (q (q (w 0x1ee1e58009002a 0x5a404a83871035 0x241a0849b00f6 0x1ee25283cb0392) (w 0x25625282b50e6d 0x96414284630031 0x12d40aa84da819b 0xf7c07d825d0936)) (q (w 0x8402f84bf019a 0x10040d1812708b2 0x540e484a5080e 0xf2c004809500f6) (w 0x12fc433805e819b 0x3ec1ef82850032 0x724252802104b6 0xf2c04a807b002a)))) (q (q (q (w 0x5600480cd0562 0x5c06780d511e5 0x1ec06682ab002a 0x261e58009012a) (w 0x2200ac39f099d 0xc2f14009881a 0x13e2010c5e1002f 0x73c0ce407b84ce)) (q (w 0x96420a82d0812b 0xcc416a40cd84b6 0x18fa06ac279019f 0x49e223802b0b92) (w 0x3be07787d10a15 0xf72094c47d0e61 0xd7a0b4c447083a 0x10c42b9418b876e))) (q (q (w 0x68e13382a0833b 0x56e421815b0351 0x18b20d4c15f03d9 0xb820f3c61505b2) (w 0x66c09541ed84f6 0x15e2095c4710806 0x96c12e819b847a 0x836001867a8407)) (q (w 0x18aa108c325098d 0x20bc09c423d8572 0xf2c20786dc84f3 0xb2c09542858946) (w 0x128c20080fb01ee 0x103401584550796 0xc005867c8257 0xac6253861a8543))))))) (q (q (q (q (q (q (w 0x125c0e7824100bd 0x17bc00585e0856b 0xb1c17682c4856f 0xafe00186848573) (w 0x2482165c07f11f5 0xbc4128404d809a 0x27e446809e84a3 0x1c1a170c0670dd1)) (q (w 0xbb646f869f1162 0x6bc36a806f0785 0xbb42f785971162 0x1bca037c63b00aa) (w 0xdf2176c74f0942 0xc261a384a3076e 0x29c46f825705c1 0x29c03782578136))) (q (q (w 0x132037c69f0136 0x174c0538257006a 0x21841c282e50f9a 0x1a4c40d809b0682) (w 0x244134404d80de 0xef2037c1c9012e 0x1a7c1698397063e 0xdd41d280690852)) (q (w 0x25c0488575055a 0x13434280030d26 0x22c43aa425791be 0x1a7c026868504ae) (w 0xce419d834c84af 0x1c9a134c35506a2 0x54c07742e18392 0x3be3c483af06a6)))) (q (q (q (w 0x87c19382f90f11 0x6bc12683c3042e 0x1ad434f8597072e 0x13434285ef0cc2) (w 0x1d2a026c2570c76 0xcec16d87f30a1a 0xb0212bc4830672 0x3ba172c609027e)) (q (w 0x1042fc80ef8ff6 0x17ec2fa86050c12 0x182217cc5ff0083 0xbe42f9430b81fe) (w 0x58415a42f985ca 0x17ec2cf841701fe 0x175416088e5027e 0x3fe2ff860905f2))) (q (q (w 0x17520b0c3210781 0x17e42fa860501de 0x90430040ef83aa 0x7f4081853d0fba) (w 0x125414780ef129a 0x167c43583750932 0x180c1a58207094e 0x17fa077c5ff01fe)) (q (w 0x3be07783a50f12 0x3be07782e50bf5 0x3fe0c7819307e9 0x1752077c0ef0be5) (w 0x1062ff85f30082 0x81e241833b0e95 0x81a020c2e50081 0x90622185630a06))))) (q (q (q (q (w 0x5dc0bf82d90be5 0xc2c1e683630482 0x4fc2fd80ef0be2 0x158c22041778bfe) (w 0xf340bb80730a4e 0x17ec2fa86050616 0x1c640ea85f90302 0xd320bbc5ff027e)) (q (w 0xd32038c0711066 0x7dc0f98113038a 0xfc1ed83c500e2 0x18043668261083e) (w 0x181422b8351069e 0x17ec02080ef0be2 0xc940138518807f 0x180a020c2c3058a))) (q (q (w 0x40c14783ed0f9e 0x9a403d80410c02 0x7cc26e8045069a 0x120c23d833b03e2) (w 0x6042fd8605007e 0x4fc38c81d50bf2 0x5dc07785f10bfe 0x17c411885f2807f)) (q (w 0x17ec1cb803f01de 0xfe18d85ff027e 0x136c110830d0fe5 0xce4178872f0d7e) (w 0x22c3b7835508f6 0x1a1a020c397077a 0x41413c40718f12 0x43409484dc81df)))) (q (q (q (w 0x103445941058462 0x2c10641138796 0x4fe0e488fc8253 0x16820bbc2bf0d25) (w 0x13401f417f84c2 0x756150868a809b 0xa920b6c16d0d0d 0x14e411c41f3894e)) (q (w 0x12fc00c420d8a4a 0x17c07e8449039e 0x138c31d42399216 0x76c02281a88483) (w 0x6f411884ff0e66 0xa960de843884f3 0x162a15ac7130fb1 0x99c2f042bf8416))) (q (q (w 0x1c6428542c18bbe 0xbc610b850a85cb 0xabe157871305a1 0xbe600f80190ee1) (w 0xc2e33280030ccd 0x12ec1ce807706b5 0x92c07f865880ef 0x15ac09740ff848e)) (q (w 0x4be19083bb0a56 0xada186c4d901fd 0x9f402e42b78006 0x111c141802a80bb) (w 0xdd402887ae8507 0x582188c86b129a 0x4c40b431b8756 0xc9e2cd82b30726)))))) (q (q (q (q (q (w 0xfa195c3b90725 0x13d40ec41cd839a 0x91c12681910d7a 0x1afc1f6873a8323) (w 0x3c401f4345922a 0x7960f2803e81e3 0xfa100c201007d 0x26c01f41e383c6)) (q (w 0x7a60f4803e8137 0xfa048c091007d 0x3d401f4097812e 0x7260e4803e81eb) (w 0xfa0e5c1cb007d 0x3dc01f4225844a 0x3e607c803e81ef 0x3f207dc0fb007d))) (q (q (w 0x77c01f40fd83a6 0x89e113803e83bf 0xfa1a3c77b007d 0x1f1401f434d8ea6) (w 0xd5e3e6803e86a3 0xfa13ac275007d 0x67c01f435d8ada 0xd7e3e3803e833f)) (q (w 0xfa1b3c7c9007d 0x23c01f4037806e 0xda646a803e811f 0xfa05cc0b9007d) (w 0xcc01f40c7818e 0xdae0e988c68067 0xfa1b6c81b007d 0x5ec01f436f8812)))) (q (q (q (w 0x326064803e82f7 0x16720a1c1d30285 0x4b401f437383a6 0x2b6056803e825b) (w 0xfa004c009007d 0xb8401f412b8256 0x1be037803e85c3 0xfa09fc13f007d)) (q (w 0x74c11c427184e2 0xfe089803e8473 0x19f202ec1d300b9 0xcb2089c683093a) (w 0x1dfc3f141d38626 0xcb62de862a8627 0x7c60f884811009 0x7f21bcc8710cf5))) (q (q (w 0x7921bdc05f039e 0xd943784381891a 0x7d6241833b03ea 0x7c21c2c1c90b5d) (w 0x37c0d141f1821a 0x112420e83da870f 0x454348438984f6 0x138c47a41158d26)) (q (w 0xe3e49586908717 0x1a2c1c785bd0c29 0x4542f18691093a 0x233c01b438f8d26) (w 0x45449584af0c2a 0xe3c34984e30716 0x54c04e40378d22 0x18b204ec24706a6))))) (q (q (q (q (w 0x18f42c64037806e 0x35c24c88e30cce 0x18b404d81e903c6 0xe2e36a858c822b) (w 0x45608a82130c5a 0x178c1b78273014d 0x78a08ac09b022a 0x2b4349438f839a)) (q (w 0x7e2056c36f04e6 0x8c430a83470fde 0xe4e12582130452 0x6be1c981af0b19) (w 0x2b41af841f028d 0x6bc2f180f706d2 0x542056c1150426 0x79a08ac1a5083e))) (q (q (w 0x45412282290e1a 0x9cc07b80ad04e2 0x9cc08a41af86de 0x79a08ac0f706de) (w 0x3dc0d7834d015a 0xe2c2f14115822a 0x2b631680ad022a 0x7dc02381c50149)) (q (w 0x141c08681f10e62 0x11e1188529033a 0x82406980a90c1d 0x67617f83a2822b) (w 0x4520d7c3150031 0x1c3a0cec343033a 0x107402e41e78722 0xc5417c405d833a)))) (q (q (q (w 0x108c36c82d10602 0x2a41a1849504fa 0x67608a820901a6 0xb441b583e9035d) (w 0x9f402e841d092a 0xd0c06981150152 0xbe202ec19d0412 0x17404782ff065e)) (q (w 0x1761048343022a 0xb54166806304b5 0xe741e1869e811f 0xbfc18f838d003e) (w 0x1074047832f0186 0x17406982090476 0x1a40a1411584fa 0xba412f82d10746))) (q (q (w 0x23c17f811504b6 0xd44061823b083a 0x9f4069820900ba 0x23e0ad824c80bb) (w 0xcaa021c04309ed 0x3fc2f440c3876e 0x2404251828f0166 0x30c47388170a9a)) (q (w 0x984181864b0996 0x17bc1a0835706da 0x177c2f587fb0fa2 0xadc2f185db0bca) (w 0x23ec26b819081a7 0x30a07fc21d0ff6 0x3fc435807f11d6 0x34c10e82470166)))))))) (q (q (q (q (q (q (q (w 0x178c1a085db0bd6 0x17942ef87d1056e 0x8fc32540d38bb2 0xadc2f180d30bde) (w 0x30c375864e81ff 0x34c37280ff0e12 0xadc2f183410bde 0x12602489068187)) (q (w 0x1782069c2150d35 0x3fe2f280c30f12 0x68208ac1710e9d 0x6e251801b0f46) (w 0xad20a1c0a11109 0x50c2ab82af05fa 0x128c20783cb0036 0xc2200dc2ab09f6))) (q (q (w 0x6e00d81438556 0x9841f2836302d5 0xa24177852b0a8a 0x111c1ed863f0076) (w 0x30c2f585db0752 0x17bc1e5801b0bbe 0x8e20cec0ff075e 0x2cc359800902de)) (q (w 0xeec1a7847b09ba 0xa24177887b033a 0x18fc1ed803b04c2 0x17ac0658465088e) (w 0x128c07f85db0b36 0x11642ec80c30bc2 0x6e1e5801b0bde 0x22c004c0090255)))) (q (q (q (w 0xf6c130839706aa 0x30c2f0801b0796 0x6e2f285ef088e 0x6a01dc54502d5) (w 0x129c145401b881a 0x133c0c787568257 0x17bc25a8759088e 0x11742ec823309ba)) (q (w 0xcf20b7c01b0bd2 0x2ca0cec4dd096a 0x674114812b8256 0xc94161419d8bd2) (w 0x5cc12341a184c6 0xdf414781a10a16 0x17841d285db0bd6 0x13641d783a90186))) (q (q (w 0x1cc20b9c491090e 0x4660e182070232 0x4642eb806f06b9 0x141c0b98157011a) (w 0x68443d887d0a2e 0x121c248837d051e 0xe942ed859b0bd6 0x30c2f085e906c6)) (q (w 0x136419e84d909a6 0x652046c3a5033a 0x2342ec41198116 0x6c0b780ff079a) (w 0x2362f785e5088e 0x121c2478389064d 0x2342ef8447099e 0x63c3ac408d8bde))))) (q (q (q (q (w 0x84c046416f9032 0x8a426c812a811b 0x2342ec83a5048e 0x5c00d85e901fe) (w 0xdf200bc0c30bc2 0x22ea00dc4a70692 0xc4076833904c6 0x1d7402286c8811b)) (q (w 0x3b60278268808b 0x1dbc1aa81810119 0x22c277819502f2 0xe341e685db0bd6) (w 0x17842ef85e5002e 0x2064125408d8186 0x17ac2ec86b30cb2 0x3fc10f85d881ff))) (q (q (w 0xd54131854d08f6 0x6042f584e90672 0x17842f28017071a 0x3fe2ed85df0186) (w 0x2ae0ab80ab0175 0x176405dc6b3048d 0x153428780ff0156 0xcec19c82630a6a)) (q (w 0x176c2f584e906aa 0x179400b838d0302 0x2ae06185e10bbe 0x175c07fc4a706b9) (w 0x177c10885e48257 0x19620abc0c30bc2 0x21ec0b9c24b101e 0x17643c482310e5a)))) (q (q (q (w 0x2ac03f812b02ae 0xc2f185db0bd6 0x30c2f085e5011a 0x14e0368052811b) (w 0x87c10b880f01c9 0x175c059872d0496 0xebc3fd85db0bd6 0x1b606185e10f12)) (q (w 0xe941ba82ab0622 0x178401087890786 0xaf400b838d0186 0x5e2f285d9011a) (w 0x4d4097852b0075 0xf4403d8479072a 0x22e2010c7f90456 0xc8419281a30ff2))) (q (q (w 0x177c160807b0786 0xe5c00b85e70bb6 0x1b201dc0c30bc2 0xcd436f83c3070a) (w 0xe5c15b85e3069e 0xec15e80c30bc2 0x1b3c43d830c80db 0xdd414782ab0bd2)) (q (w 0x176c2f58789074a 0xadc2f180170bce 0x179401d80c30bc2 0x5c2f3806d04da) (w 0x10dc2f280c30bc2 0x176406185e10bca 0x8dc0e3875c802f 0x21ec0b082da8077)))))) (q (q (q (q (q (w 0x14b429787fb0fa2 0xb0c013804280db 0xe5c30940278592 0x2361cb81128087) (w 0x5a010c2670041 0x3dc00b40ab82a2 0x2440e681e48167 0x33606880cc8187)) (q (w 0xe3a068c3970cc9 0x18400b40e58122 0x3de243879480c3 0x44e30c805d0c21) (w 0x7a095c14d002d 0x332097c39f073a 0x15f2066c3630b52 0x4a09ac25904b6))) (q (q (w 0xab41a088ff00ee 0x185400582a680ef 0x4d60348134829b 0x9400b820b0add) (w 0x54600e8258804b 0x1e720abc4a70a65 0x740a8820300d6 0x2c2bb406b8ade)) (q (w 0x5441a8857500d6 0x80a035c01d04ba 0x1ac1298135004a 0x7417182df05d2) (w 0x4d62148016804b 0x5ba0c7c2dd0645 0x109c00b416f8326 0x6760db80168327)))) (q (q (q (w 0x5a078c0f1002d 0x10ac00b41a18842 0x6de20f8016835f 0x5a0e3c417002d) (w 0x6d400b41cd8832 0x1a60348016836b 0x5a032c065002d 0x46c00b40f581ea)) (q (w 0x47608e80168237 0x5a08fc11f002d 0x48c00b4125824a 0x48609080168247) (w 0x5a0a4c149002d 0x52c00b414f829e 0x3f609980fc802f 0x1e22099c85b06c1))) (q (q (w 0xba412984a702aa 0x159400e82df05c6 0x1cc099414b80d6 0x1afc41f84e108f2) (w 0x1ce11882670dda 0x21c40be82111041 0x1a940aa84a30b0e 0x52c2bc802100e6)) (q (w 0x158413389170ff2 0x93c2aa80250ade 0xb8c17482530006 0x15942af801d05be) (w 0x70c023402180d6 0x8c43988947061e 0x6ac088882d020a 0xc2aa810d0272))))) (q (q (q (q (w 0x6dc2b783e101ae 0x1ac2b2802b0b0e 0x97c0a8844707b6 0x96c0cd80210aea) (w 0xb8c174825304ba 0x8600e82df00d6 0x18aa012c06905a1 0xae318862900ba)) (q (w 0x7e2035c1c90259 0x120c30340738246 0x8206dc1d701b6 0x18a2088c065031a) (w 0x4b631d862d04fe 0x17a099c49d0c65 0xb4a09cc19d036a 0x820a8c069026a))) (q (q (w 0x66011801f0032 0x185430d87bd0c21 0x8a424b86b68047 0x129409181f903fe) (w 0x5360a6862282ab 0x19920cdc1d50d5d 0x239c08b41d58016 0x45e2538341116e)) (q (w 0x22da0d0c1a10fd1 0xa1c3ce41f19156 0x3f60c480fc8407 0x1c9c0a781cf0271) (w 0x6260dd88fa8273 0x33e13d841d019d 0x7a20e7c1930965 0x7c207ac09701ea)))) (q (q (q (w 0x48c08841f18682 0x2ac098812a8223 0x7fc04a814e8263 0x5b434f409583f2) (w 0x53a104c363040f 0x1bca0a7c123038e 0x12b2017c031005e 0x25409540318326)) (q (w 0x4ec02b81b2812b 0xbb404081970ece 0x247c07782210432 0x6f4074874d01be) (w 0x22c1cb84ee80af 0xb5c14f40ef81be 0x1fac291854507e6 0xd5405884eb08fe))) (q (q (w 0x86427780dd0ede 0x2c604581950442 0x12c02f80f10155 0x47c044404b823a) (w 0x111c0044089838e 0x46610e81188013 0x4760db80b307c5 0x82025c04b0291)) (q (w 0x74408fc06100ca 0x65e07883468293 0x65a0d9c12105c1 0xa3c30f4197844e) (w 0x2ae0da80aa83a3 0x20dc1bc82e70b71 0x144098421f8c82 0xa0406640518256))))))) (q (q (q (q (q (q (w 0xaac0e68069004a 0x792012c285024a 0x2240a3805f0396 0x741e5803f0166) (w 0xa409e403f838e 0x22606f80da8053 0xc1439782130029 0xe7c475835900fe)) (q (w 0x3361ce8018802b 0x45a06dc0990041 0x26c475407380e6 0x1a406a41258682) (w 0xa3c00d40d5826a 0x6e02a811f058e 0x48c09c818d023d 0x2d40ca412b838e))) (q (q (w 0x404588c109de 0x145c3aa83bb01da 0x8440af854d10fa 0x18d2000c3a9075e) (w 0x10d421881630cae 0x63c483630002 0x53c1e6821f0cf9 0x10c0b882770036)) (q (w 0x1acc0408087004e 0x91c0c8872d034a 0x21ec1d2821d0e8e 0xebc16d887d0a7e) (w 0x1f443fd867f0c82 0x5d405e401b8786 0xeec11686b30102 0x1d1c00d82470322)))) (q (q (q (w 0x14d4287862b043a 0x190433f887b075e 0x162a00dc7fb0fa2 0x400d83c10652) (w 0x120c47d86288003 0x199400dc3730ede 0x195c0b140018002 0x95a05ac4350862)) (q (w 0x55c38e40bd84c6 0xa4c3d840ed8376 0x142a0a3c37108b6 0x98c10c8059020e) (w 0xd540ca826908f6 0xea404589050ede 0x136c0cc820c80b3 0x65423d86bf0432))) (q (q (w 0x16404589050ede 0x10dc1b181630302 0x6c000815f072e 0xa9402284c48037) (w 0x16605a86ef0462 0x24143b780bd06a9 0x16431a81810116 0x57c1b18397010a)) (q (w 0x166000801b10a2 0x6c02c80b70c51 0x16600e812a8037 0x1cbc31080c100e5) (w 0x21ac397862080e7 0x1fc1a0821d00e6 0x2161a0835b00e7 0x23fc404807710dd))))) (q (q (q (q (w 0x216341801d010a 0xd0404981830041 0xe341cb8084816f 0x21424f8030810b) (w 0x14f41bd40318d72 0x64c3f44085803a 0x189a018c031017b 0xbd2083c0cb031e)) (q (w 0x16f4310412b8772 0x1a9c1a0812b10d6 0x2dc35682610b42 0xd041ad88c506b2) (w 0xe5c018838d0d06 0x177409586a0829f 0x23bc45e8261043a 0xc41c6808d093a))) (q (q (w 0x16f417b408d829e 0x55e27187bf0e06 0x55c354841b0fd1 0x1a140bf88bc82af) (w 0xc41c681570fea 0xc61cb808d029e 0x1a5c2d0812b0d29 0x22f405e8261093a)) (q (w 0x1a52046c67911de 0x1efc334841b0202 0x40634f808b04fe 0x6bc33482670e41) (w 0x4040d084b10d2a 0x23424f808b043a 0xc434e8031071a 0x2361cb862a8063)))) (q (q (q (w 0x18ea080c0310c71 0x404018814f8fea 0x40640586b88063 0x17a0abc2b30031) (w 0x7413a405f803a 0x4e00e801282e3 0x1e20bac01d0a79 0x740544079803a)) (q (w 0x1be00e806e8153 0x1c120bfc01d03e5 0x7403b418d803a 0x4e600e813880ef) (w 0xa4200ec01d0095 0x76c01d82210432 0x12e0de808b04aa 0x2da03cc0790041))) (q (q (w 0x80a05bc297118a 0x113405b418f8132 0x63c03c40b78682 0x1e61a08183020e) (w 0x6f404080870021 0x41e46686388023 0x1cc09585a10d4d 0x4bc1ad835904c2)) (q (w 0x239c35c83410c72 0x59448084a70682 0x1ce35681070c42 0x18e403981190d05) (w 0xc6405b40738062 0x240403c88b70566 0x18e401881190d06 0x41c31080730946)))))) (q (q (q (q (q (w 0x67423840738d72 0x46c042846708a2 0x8fc09a80690272 0x4040394079894e) (w 0x78403380fc816f 0x1a9a07ec41d019e 0x1a0c04580fd0e56 0x21d43138079016e)) (q (w 0x233431084a70566 0x2de31c8073047e 0x1b7c43a80a910e5 0x2dc2d484a30566) (w 0x5bc09e407380e6 0x30408b40a98212 0x2dc0078622816f 0x7c475807f1146))) (q (q (w 0xd0447781f111ce 0x62c0a7849f093a 0x1a841c3867c801f 0x2de11889350cda) (w 0x127405b81190c25 0x3c05e814f0836 0x1efc08c8684816f 0x2de007814f016e)) (q (w 0x3c05b81190575 0xd8c096400f829e 0x2de466800f057a 0x188a05ec4250df9) (w 0x3c13f80bd016e 0x14a007c03100e6 0x52404a40318552 0x12940e3812303fe)))) (q (q (q (w 0x1ce04980da80a7 0x2de33983ad1295 0x1ab405b822900b5 0x1a4433983ad00a6) (w 0x16e0838621001e 0x43c241833f03f5 0x1ac432e8336816f 0x16c00786910ce6)) (q (w 0x1b943b2405b8c72 0x1c6c2e680c1017e 0x484018844d03f2 0x29c04985cf0d72) (w 0x1a4400186830282 0x188402d8069001e 0x11cc2ca4031820e 0xc634e86390062))) (q (q (w 0x16e0eb84a103b5 0x2fe01888cd0265 0x91a06dc05d0d51 0x186a04fc081013e) (w 0x90401840fd919a 0x40601881930966 0x188a083c1cf0061 0x138c0c986fd119a)) (q (w 0x40608081070062 0xeb401880e30265 0x1c0a071c00f006e 0x38c083c60b0482) (w 0x3f2071c1010062 0x127407184e30e06 0xc424e86af0062 0x8c05b873a81fb))))) (q (q (q (q (w 0xc424e87870f56 0xeb43a28295057a 0x165a011c00f006e 0xc4011870309c6) (w 0x3c01b83ad1136 0x8e071810101fa 0x12aa05bc0db0ce9 0x18ec015842501ee)) (q (w 0xc431481330482 0x2fc2de810081c7 0x2fe011810101c6 0x1c0c071c4730b01) (w 0x2fc080810709c6 0x2f431140f78062 0xc405f80f70cea 0xc00782070046))) (q (q (w 0x13c2007c00f006e 0x9c2a54023808a 0x128c158402782d6 0xfbc02483f08063) (w 0x12623d81b8806f 0x2f633c80010ced 0x3ca05fc01b0cf9 0x1532079c42f0866)) (q (w 0x1f443fd887b02c2 0x1cbc0bc86f281ef 0x86c08a82d881fb 0x87407b80ba8203) (w 0x32e06582828177 0x762066c39f0199 0x19f2083c1bf0432 0x19b40cd86a109fa)))) (q (q (q (w 0x8c40118732822b 0x46600281628047 0xa7a002c0050d19 0x152401b890d08b6) (w 0xde292851b0a5a 0x136a095c1d50ccd 0x42622e81090eb2 0x4b61d581b10781)) (q (w 0xe740668013102d 0x4447d40138e12 0x8c402281bd02be 0x1a5c02c86170023) (w 0x16610482070c5e 0x185425281230129 0x25642781cd00d2 0x29a097c0530c29))) (q (q (w 0x226c2c041118222 0x4443088377074a 0x128c1a0818300e6 0xf9402c8095025e) (w 0xeb40aa814c812b 0x2541f2805906c6 0x4461a08204812b 0x18ea04ac8cd0129)) (q (w 0x4ce04a812f8016 0x1cc1ad88e70199 0x18b41a084a30306 0x25609980950c76) (w 0x18fc01d80490d11 0x9e406980d70046 0x92402280bd0352 0x1411e82310202))))))))) (q (q (q (q (q (q (q (w 0x1640e381770616 0x5a011c09507ca 0x19dc13c80d70816 0x8c439882490206) (w 0x8c03481cd047a 0x6f404a83e500b2 0xa340a180a0802f 0x9403488830e22)) (q (w 0x5c00081cd0556 0x5e1f28059012a 0x8e00b80530299 0x1c44012c23f02ad) (w 0x403481cd0556 0x25400b80230062 0x27a00bc3e500b2 0x57c10e88fb01d2))) (q (q (w 0x8e31d81bd0706 0x8c44a583ad040d 0x66c0a6863b0cea 0x8a018c00b002e) (w 0x2c0a680db000a 0x8e00b80310336 0x66c0118317040d 0x7440c24023802e)) (q (w 0xc7c09a80d502a2 0x12a41d683c109ca 0x36c02e80170336 0x3c00580230cea) (w 0x44316400f840e 0x6b42c64023801e 0x1a340af80bb0e8e 0x18b4103800f0cce)))) (q (q (q (w 0x24c0a54031801e 0x50405382070242 0x874123822903f2 0xc4011814d00d2) (w 0x251a007c00f0c5a 0x8c41d68023868a 0x66c0a6823d02da 0xc6007801702ee)) (q (w 0x9bc1e0877f011d 0x20fc18b87fb043a 0x66c018815f075a 0x3c11e8005002e) (w 0x16007817702da 0x3c00284370ced 0x16007823d040e 0x1e7413081c10585))) (q (q (w 0x1d8c43284ce801f 0x23b400f8213019a 0x1fc04c80730e5e 0x121c1478015001e) (w 0xaf41a0837706ea 0x3c1d286f6801f 0xdd2007c0050c76 0x7e372880d00ee)) (q (w 0x141a0800f0c52 0x44007c60b0c76 0x1602018c00506c6 0xf401b403b835a) (w 0x1b9400983c700e6 0xec05d86110226 0x91c1268233045a 0xc430d86230f0e))))) (q (q (q (q (w 0xd8c0af800f016a 0x3e0028341002e 0x14009c3630021 0xde31786170063) (w 0xd0400f400f801e 0xc421b8612803f 0x9b40254031801e 0xd5423d8257005e)) (q (w 0xe5c3b780fd075e 0xd8c0af808b0082 0x18ac30580050c6a 0x3e01b800f0062) (w 0x129c012833100f1 0xc6002800f002e 0xe94435833509d1 0x6240fe40378f12))) (q (q (w 0x240201dc2470452 0x5c00081170182 0xea000c005001e 0x3c25380a700fe) (w 0x22b408f403b800a 0x18bc10e803b114a 0x1400784a7002e 0xaa000c0310002)) (q (w 0x57c10e878700ae 0x37c08940058002 0x3cc002872f03ba 0xaf4000834b00ba) (w 0xafc315400580fe 0x2334315400f8c26 0xbc12840178c26 0xd541d786350c16)))) (q (q (q (w 0x1e2421b87fd0786 0x1400b80ef072e 0x4053807f057a 0xbe36a8580800b) (w 0xc600088cd01c5 0x7e018801f0c75 0x120c23f83650161 0x3bc31986350c16)) (q (w 0x22c21b84e9072e 0xd8c0af801f001e 0x842d482bd0002 0x16002806700c6) (w 0x19e4294804f0b31 0xa1442782150d2a 0x40c0858697054a 0x1ccc37785bd0462))) (q (q (w 0x185c31786990202 0x16000815f000a 0x40af80b5030d 0x18a4377806c803f) (w 0x41c00f86350c16 0x1fc039803d120a 0x7e000815f014e 0x2fc00d832d0c25)) (q (w 0x54c05d40318002 0x57c05a80130c22 0x2032009c00106c6 0xdd4135863b002a) (w 0x14b42a082b9051e 0x4ec11a80d901ba 0x2a40868935053a 0x18cc31a860b0c52)))))) (q (q (q (q (q (w 0xd0400f80550026 0x41b180310696 0xefc0a282c4802b 0x29c1d2828f00aa) (w 0x1cc2518111116e 0x4c31483410306 0x5a009c005002a 0x1600280130036)) (q (w 0xd8c30b80110c5d 0x1b542cb4005800a 0x46000817f043a 0x240414d80c103dd) (w 0xacc00c81f1116e 0x4e253834111ce 0x22dc17d80ed0596 0xe94253834111ce))) (q (q (w 0x62008c0111202 0xc7403982b311d6 0x129c1a088e70022 0x3b402d4011800a) (w 0x1f740848103021e 0x213c015863301be 0x7ac0b1815f057a 0xe941a5800106c6)) (q (w 0x129c45b828f1202 0x8341724015800a 0xbbc03f8905020e 0x4240a3880d0026) (w 0x7ac0b1815f0c66 0x24041d2800106c6 0x4400a8629000a 0x1cc475880c8027)))) (q (q (q (w 0x24040088013063a 0x162a008c0050682 0x4421b800108e6 0x18ac04580368027) (w 0x1600880050026 0x1431781590001 0x40d3800c800b 0x16342398000801b)) (q (w 0x46002862d000a 0xb5c24081bf0ca5 0x69c06f80890e6a 0x59c10e8747016e) (w 0x2c000800302be 0x4bc00840138022 0x141038013002b 0x1cd413b893a8027))) (q (q (w 0x21c04081bf09ee 0x15440c8850b0a7e 0x54c18d81a705b6 0x87435a87470fa2) (w 0x4001815f02ce 0x4400282070016 0xefa009c0150026 0x340a9826f03ce)) (q (w 0x20fc33f815f043a 0x40028207075a 0x600880030026 0x4c00080050479) (w 0x6dc1b388f08003 0x205a002c0010166 0x44c08a882d051e 0xdb4066809b0696))))) (q (q (q (q (w 0x272006c001009a 0x1fec07b80118cb2 0xf0c1928353016a 0xe341b1815f001a) (w 0x1341b680cd060e 0xbcc2c1400d8002 0x32c002800d0c52 0xe7402e809b079a)) (q (w 0xd5c130804d06da 0xe0447340058002 0x41a0809b0166 0x185c1118696801b) (w 0xe7406580050c5e 0x1341b680cd001a 0x404d80ff0002 0x6ac01484ea800b))) (q (q (w 0x1d405280470a0a 0x1cc40fb82990386 0x116c086882d08ba 0x36118815f020a) (w 0x14026800b0159 0x405640058002 0x129c04d835c8027 0x6d400e40158002)) (q (w 0x740488020802f 0x5c41128039036a 0x23c408e835f06ce 0x40db80b3088e) (w 0x8403281308037 0x400d804c803b 0x128c0f680248037 0xa6000804c803f)))) (q (q (q (w 0x5a40f084890049 0x294286854a8057 0xf9c0e28833053e 0x20b439881f708b6) (w 0x8c40868105001a 0x3dc117400d816a 0xc605a800d0cda 0x4201bc86d00bd)) (q (w 0x3dc3e887fb06a6 0x88c10585908073 0x84c017403b803e 0x1bac07d802101ca) (w 0x1e2402683a50056 0x4002803b0c26 0x111c22a8030805f 0x11940b880368077))) (q (q (w 0x3e401881270012 0x1c01484470076 0xc6000802f000a 0x184402181810071) (w 0x1401780310c3a 0x1632017c01b000e 0x6c30a80318416 0x4064402f805e)) (q (w 0x7201bc001009a 0x30c0b88225002e 0xfc01488f106be 0x2cc002803702f6) (w 0x23200bc001036e 0x2bc05c4037800a 0x6440686eb0042 0x3ec09d8055019e))))))) (q (q (q (q (q (q (w 0x43411f802b01ae 0xa4000801f0c66 0xdc06283c28033 0x5e00b860b0032) (w 0x661aa8083004d 0x5e01780170c59 0xd7c03080ab02e1 0x6dc31f88f1003a)) (q (w 0x13400080b30186 0x924150401d8002 0xa8420682310ed2 0xd8c00281770e8a) (w 0x741b18005054e 0xd8c11e4027802e 0x9c00b802b800a 0x9e00081e2802f))) (q (q (w 0x242017c00103d1 0x404b40378002 0xee00080ea8073 0x3e201ec0010391) (w 0x40ef403f8002 0x11600083468083 0x5c2023c00106ad 0x40cf40498002)) (q (w 0x13600080b88097 0xd72019c0010065 0x4199404f8002 0x156000809a80a7) (w 0x4fa02bc00100dd 0x413840598002 0x17600080c680b7 0x3c2030c00101c9)))) (q (q (q (w 0x400440638002 0x196000806a8013 0x65a033c00101e9 0x4498406b8002) (w 0x1be00081b280db 0x802039c0010249 0x88c10340018002 0x5c317801d002e)) (q (w 0x137402487e0803b 0x24093845908ca 0x8c40148005088e 0x1a5c103862f003e) (w 0x137a004c01d002e 0x185a00ec4b706fe 0x212004c009002e 0x12c0248045007e))) (q (q (w 0x4c0148009094e 0x9bc0b38312802f 0xd4c0a98679075a 0x1400d867f002e) (w 0x1600b800302be 0x12431d40178056 0x12c042803f008a 0x2400b8013094e)) (q (w 0x5cc1234005800a 0xca004c23101ee 0xd443b8025091a 0xd0402a804700e6) (w 0xab402e4013800a 0x1a409a80a70aa6 0x243324017800a 0x19fc309800f002e))))) (q (q (q (q (w 0x29a007c0070026 0x199a00bc05500d2 0xc434680170012 0x1c00786150cee) (w 0x18ac009862c801f 0x4c33c400f801e 0x1a12007c00f0d0e 0x19442c5401380d6)) (q (w 0x411481750026 0x4e0078015094e 0xf4c33382650a3d 0x934116801710e2) (w 0x1a2c1e382470486 0x154344804f094a 0x194109805901ae 0x194109838b000a))) (q (q (w 0x4e00780130cee 0x4c31580150c59 0x634441400f801e 0x14034806700c2) (w 0x84c3358013826a 0x56002872d0012 0x56a00bc3a10025 0xf0c12583af0a02)) (q (w 0x1cb400dc2170f12 0x8c438c834b01a2 0xd2c00a80170012 0x3c00380b50462) (w 0x1cb4004801a802b 0x5e1188719072e 0x544053804100a1 0x4d403480131102)))) (q (q (q (w 0x1de438b834e8027 0x14042a685670026 0xf0c1d283af063e 0x186402187fb0f12) (w 0x1c05a834b002a 0x1a82009c005001e 0x5c1d2866b1102 0x1c00280090f12)) (q (w 0x4c00780b5001a 0x1404178809c8013 0x1e241a983c3075e 0x18641cb87fb02a6) (w 0x2d400380130012 0x154a004c005001e 0x29c01b8039031a 0x36002813500d2))) (q (q (w 0x11ec35f81d30cad 0xe6c00e815d0372 0x140c28840138462 0xcec0be806d0e96) (w 0xd5427c81a30906 0x19a40098267069e 0x1a6434a834b001a 0x185c05180050462)) (q (w 0x2600780070012 0x632006c39505d5 0x29c1ba80370072 0x18bc0348789074a) (w 0xec07b85168027 0x13e4460802d02fa 0x4c31487730346 0x18bc1cb86350c62)))))) (q (q (q (q (w 0x201c3194013800a 0xe941ba8881051e 0x5600286310f12 0xb2400c813703e9) (w 0x3841e782570a02 0x68c22b818102fa 0x54314877300f6 0x18c400383970026)) (q (w 0x2431786350c16 0x17a003c005001e 0x134017820f00c6 0x260338021006e) (w 0x12c00480490051 0x26253806f0002 0x129c027805706e9 0x3c009c789074a))) (q (q (w 0x1f40044015800e 0x5425380010452 0x4c3174001800e 0x6003800f0002) (w 0x1a343448645002d 0x4343800f0c5a 0x16c0134007800a 0x7e408d81210092)) (q (w 0xf4014806b02ea 0xebc43d80108013 0x241a9800d00e2 0x1ff434686890c8a) (w 0x1c30a80050d0e 0x600780010c5a 0x8c401140078016 0x41d68363047a)))) (q (q (q (w 0x922004c029000e 0x8f433e8231038e 0x24003800106c6 0x2600080030052) (w 0x21c441d80e70889 0xa3c167826100a6 0x145428e85630546 0x1a42a88527063e)) (q (w 0x59c3bf83c1026a 0xf1c18b812d0256 0x4a408c8003075a 0x160028363029a) (w 0x66c09184a503fd 0xd8c0a6803d000a 0x24000802902be 0x1e0038028800b))) (q (w 0x18ac33f86410dc1 0x40028003000e 0x8363040e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2652808 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1392 u75 75) u92 92),Z2641,Z4042⟩,⟨(R u14 Z465 14),Z1754,(R u57 Z2927 57),Z4119⟩,⟨Z934,(R u101 Z1934 101),Z3417,Z934⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),(R Z3902 u72 72),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z31 65),(R u14 Z1517 14),Z2688,Z4062⟩,⟨Z532,Z1788,(R u121 Z3029 121),Z4141⟩,⟨Z970,Z2016,Z3505,Z970⟩,⟨(R u85 Z1168 85),(R (R Z2377 u78 78) u112 112),Z3985,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1608,(R (R Z2774 u56 56) u62 62),Z4081⟩,⟨(R u80 (R u79 Z760 79) 80),Z1822,(R Z3155 u127 127),(R u80 (R u79 Z760 79) 80)⟩,⟨Z1016,(R u121 Z2093 121),Z3639,Z1016⟩,⟨(R u57 Z1245 57),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4001,(R u57 Z1245 57)⟩⟩,⟨⟨(R u76 Z175 76),Z1712,(R Z2829 u56 56),(R Z4099 u62 62)⟩,⟨Z899,(R u101 Z1892 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z899⟩,⟨(R u85 Z1060 85),(R (R Z2169 u108 108) u122 122),Z3774,(R u85 Z1060 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2592 u122 122),Z4023,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u21 Z1456 21),Z2645,(R Z4048 u62 62)⟩,⟨(R u14 Z477 14),Z1760,(R u121 Z2936 121),Z4125⟩,⟨Z943,(R u37 Z1959 37),Z3427,Z943⟩,⟨(R u85 Z1109 85),(R u101 Z2316 101),(R Z3906 u72 72),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z38 1),Z1553,(R u120 Z2692 120),(R Z4067 u96 96)⟩,⟨Z618,Z1798,Z3052,(R Z4146 u62 62)⟩,⟨Z982,Z2029,Z3521,Z982⟩,⟨Z1190,(R u63 Z2385 63),Z3989,Z1190⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1630 u16 16) u64 64) u160 160),(R u120 Z2791 120),(R Z4085 u112 112)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z3205 u122 122),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1037 u92 92),(R u121 Z2106 121),Z3649,(R Z1037 u92 92)⟩,⟨(R u121 Z1265 121),Z2511,Z4006,(R u121 Z1265 121)⟩⟩,⟨⟨(R u76 Z187 76),Z1727,(R u120 Z2888 120),(R Z4105 u112 112)⟩,⟨Z903,(R u101 Z1898 101),Z3318,Z903⟩,⟨(R u85 Z1069 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3817,(R u85 Z1069 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2607,Z4027,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1488 85),Z2677,Z4053⟩,⟨(R u76 Z488 76),Z1770,(R u121 Z2940 121),Z4130⟩,⟨Z954,(R u37 Z1970 37),Z3488,Z954⟩,⟨(R u21 Z1131 21),(R u14 Z2333 14),(R Z3911 u72 72),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u63 Z1560 63),(R u37 (R u21 Z2716 21) 37),(R Z4071 u96 96)⟩,⟨(R (R Z669 u69 69) u78 78),Z1808,(R (R (R Z3102 u92 92) u108 108) u122 122),Z4156⟩,⟨Z988,(R u120 Z2049 120),Z3545,Z988⟩,⟨(R Z1205 u56 56),(R u63 Z2394 63),Z3993,(R Z1205 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1666 1) 37),(R u120 Z2795 120),Z4089⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1868 u108 108),(R Z3210 u122 122),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1041 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3665,(R Z1041 u92 92)⟩,⟨(R u121 Z1277 121),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4013 u62 62),(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z408 1),Z1732,(R u120 Z2908 120),Z4109⟩,⟨Z920,(R u37 Z1906 37),Z3323,Z920⟩,⟨(R u21 Z1077 21),Z2207,Z3824,(R u21 Z1077 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4034,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u14 Z1506 14),Z2683,Z4057⟩,⟨(R u76 Z500 76),Z1775,(R u121 Z2944 121),(R Z4135 u112 112)⟩,⟨Z962,(R u101 Z1995 101),Z3496,Z962⟩,⟨(R u21 Z1144 21),(R u14 Z2344 14),Z3981,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1574 u15 15),(R u101 (R u85 Z2742 85) 101),(R Z4076 u96 96)⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),Z1814,(R u63 (R u57 Z3118 57) 63),(R Z4165 u62 62)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u57 Z2070 57),Z3608,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1229 u72 72) u96 96),(R u79 Z2426 79),Z3997,(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨Z151,(R u101 (R u65 Z1692 65) 101),Z2806,Z4093⟩,⟨Z894,(R u37 Z1874 37),(R u63 Z3231 63),Z894⟩,⟨(R u21 Z1050 21),(R (R Z2164 u108 108) u122 122),Z3689,(R u21 Z1050 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2583,(R Z4019 u96 96),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z440 65),Z1749,(R u57 Z2923 57),(R Z4115 u112 112)⟩,⟨Z927,(R u37 Z1911 37),Z3328,Z927⟩,⟨(R u21 Z1081 21),(R (R Z2220 u75 75) u108 108),Z3868,(R u21 Z1081 21)⟩,⟨(R (R Z1388 u75 75) u92 92),Z2626,Z4038,(R (R Z1388 u75 75) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1393 u75 75),Z2642,Z4043⟩,⟨(R u14 Z466 14),Z1755,(R u57 Z2928 57),Z4121⟩,⟨Z936,(R u101 Z1936 101),Z3422,Z936⟩,⟨(R u85 Z1104 85),(R u37 Z2287 37),(R (R Z3903 u72 72) u96 96),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z32 65),(R Z1522 u62 62),Z2689,(R Z4063 u62 62)⟩,⟨(R (R Z533 u12 12) u15 15),Z1791,(R u121 Z3039 121),Z4142⟩,⟨Z971,Z2020,Z3506,Z971⟩,⟨(R u85 Z1170 85),(R (R Z2379 u78 78) u112 112),Z3986,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1627 u16 16) u28 28) u160 160),(R (R Z2775 u56 56) u62 62),Z4082⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3193,(R u79 (R Z776 u75 75) 79)⟩,⟨Z1021,(R u121 Z2096 121),Z3641,Z1021⟩,⟨(R u57 Z1248 57),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4002,(R u57 Z1248 57)⟩⟩,⟨⟨(R u76 Z176 76),Z1723,(R u120 Z2838 120),(R Z4100 u62 62)⟩,⟨Z900,(R u101 Z1894 101),(R u120 Z3301 120),Z900⟩,⟨(R u85 Z1064 85),Z2170,Z3810,(R u85 Z1064 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z2593 u122 122),Z4024,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1458 21),Z2646,(R Z4050 u96 96)⟩,⟨(R u14 Z478 14),Z1761,(R u121 Z2937 121),Z4126⟩,⟨Z944,(R u37 Z1960 37),Z3428,Z944⟩,⟨(R u85 Z1111 85),Z2325,(R Z3907 u72 72),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z39 1),Z1554,Z2693,(R Z4068 u96 96)⟩,⟨(R (R Z644 u5 5) u15 15),Z1799,(R (R Z3099 u108 108) u122 122),Z4149⟩,⟨Z983,(R Z2034 u56 56),Z3522,Z983⟩,⟨Z1193,Z2387,Z3990,Z1193⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u120 Z2792 120),(R Z4086 u112 112)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1845,(R Z3206 u122 122),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1038,Z2117,Z3651,Z1038⟩,⟨(R u121 Z1268 121),(R u121 Z2516 121),Z4007,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z270 u5 5),Z1728,(R u120 Z2903 120),Z4106⟩,⟨Z904,(R u101 Z1901 101),Z3319,Z904⟩,⟨(R u85 Z1073 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3820,(R u85 Z1073 85)⟩,⟨Z1341,Z2610,Z4028,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1500,(R u120 Z2678 120),Z4054⟩,⟨(R u76 Z489 76),Z1771,(R u121 Z2941 121),(R Z4131 u62 62)⟩,⟨Z956,(R u37 Z1972 37),Z3489,Z956⟩,⟨(R u21 Z1133 21),(R u14 Z2336 14),(R Z3913 u72 72),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u63 Z1562 63),(R u37 (R u21 Z2719 21) 37),(R Z4072 u96 96)⟩,⟨(R u14 Z690 14),Z1809,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4157⟩,⟨Z989,(R (R Z2059 u72 72) u112 112),Z3546,Z989⟩,⟨(R Z1206 u56 56),(R u63 Z2399 63),Z3994,(R Z1206 u56 56)⟩⟩,⟨⟨(R Z139 u75 75),(R u37 (R u1 Z1672 1) 37),Z2796,Z4090⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1869 u108 108),(R u63 Z3225 63),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1044 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3666,(R u21 Z1044 21)⟩,⟨Z1288,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4014 u62 62),Z1288⟩⟩,⟨⟨(R u1 Z414 1),Z1734,(R u120 Z2909 120),Z4111⟩,⟨Z922,(R u37 Z1907 37),Z3325,Z922⟩,⟨(R u21 Z1078 21),(R Z2217 u108 108),Z3825,(R u21 Z1078 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4035 u96 96),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1511,(R u120 Z2684 120),Z4058⟩,⟨(R u76 Z501 76),Z1782,(R (R u121 Z2945 121) u122 122),(R Z4136 u112 112)⟩,⟨Z967,(R u101 Z1996 101),Z3500,Z967⟩,⟨(R u85 Z1156 85),(R u14 Z2347 14),Z3982,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u79 Z1591 79),(R u101 (R u85 Z2745 85) 101),(R (R Z4077 u62 62) u96 96)⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),Z1817,(R u121 Z3137 121),(R (R (R u14 Z694 14) u16 16) u142 142)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2074 57),Z3613,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1235,Z2437,Z3998,Z1235⟩⟩,⟨⟨Z157,(R u101 (R u65 Z1698 65) 101),(R u63 Z2823 63),Z4094⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z896⟩,⟨(R u21 Z1052 21),(R (R Z2166 u108 108) u122 122),Z3690,(R u21 Z1052 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2588 u122 122),Z4020,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z441 65),Z1750,(R u57 Z2924 57),Z4116⟩,⟨Z929,(R u37 Z1913 37),Z3351,Z929⟩,⟨(R u21 Z1082 21),(R (R Z2221 u75 75) u108 108),(R Z3898 u72 72),(R u21 Z1082 21)⟩,⟨(R Z1389 u92 92),Z2630,Z4039,(R Z1389 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1449 21),Z2643,Z4044⟩,⟨Z469,Z1757,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4122 u62 62)⟩,⟨Z941,(R u101 Z1937 101),Z3424,Z941⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),(R Z3904 u72 72),(R u85 Z1106 85)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1533,(R u120 Z2690 120),(R Z4065 u96 96)⟩,⟨(R (R Z534 u12 12) u15 15),Z1796,(R u121 Z3040 121),Z4143⟩,⟨Z972,Z2022,Z3517,Z972⟩,⟨Z1182,Z2382,(R Z3987 u96 96),Z1182⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2777 u56 56) u62 62),Z4083⟩,⟨Z830,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3198,Z830⟩,⟨Z1022,(R u121 Z2100 121),Z3644,Z1022⟩,⟨(R u57 Z1251 57),Z2488,Z4003,(R u57 Z1251 57)⟩⟩,⟨⟨(R u76 Z181 76),Z1724,(R u120 Z2839 120),Z4103⟩,⟨Z901,(R u101 Z1895 101),(R (R (R Z3313 u96 96) u112 112) u127 127),Z901⟩,⟨(R u85 Z1065 85),Z2183,Z3811,(R u85 Z1065 85)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2594,(R Z4025 u112 112),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1475 85),(R u120 Z2674 120),Z4051⟩,⟨Z479,Z1763,(R u121 Z2938 121),Z4127⟩,⟨Z945,(R u37 Z1961 37),Z3430,Z945⟩,⟨Z1129,Z2329,(R Z3908 u72 72),Z1129⟩⟩,⟨⟨(R u1 Z43 1),(R u63 Z1557 63),Z2700,(R Z4069 u96 96)⟩,⟨(R u79 Z656 79),Z1800,(R (R Z3100 u92 92) u122 122),Z4151⟩,⟨Z984,(R Z2035 u56 56),Z3524,Z984⟩,⟨Z1196,(R u63 Z2388 63),Z3991,Z1196⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u120 Z2793 120),Z4087⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1865 u108 108),(R Z3207 u122 122),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1039 u92 92),Z2135,Z3661,(R Z1039 u92 92)⟩,⟨(R u121 Z1271 121),Z2541,Z4008,(R u121 Z1271 121)⟩⟩,⟨⟨(R u79 Z344 79),Z1729,(R u120 Z2906 120),Z4107⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),Z3321,Z906⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3821,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1355,Z2613,Z4029,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1501,(R u120 Z2679 120),Z4055⟩,⟨Z495,Z1773,(R u121 Z2942 121),(R Z4133 u112 112)⟩,⟨Z957,(R u101 Z1985 101),Z3491,Z957⟩,⟨(R u21 Z1140 21),Z2340,(R Z3915 u72 72),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u63 Z1566 63),(R u37 (R u21 Z2720 21) 37),(R Z4073 u96 96)⟩,⟨(R u14 Z691 14),Z1811,Z3105,(R Z4158 u62 62)⟩,⟨Z990,Z2064,Z3560,Z990⟩,⟨(R u120 Z1215 120),(R Z2404 u15 15),Z3995,(R u120 Z1215 120)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1677 1) 37),Z2797,Z4091⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1870 u108 108),(R u63 Z3226 63),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1045 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3668,(R u21 Z1045 21)⟩,⟨Z1305,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4017,Z1305⟩⟩,⟨⟨(R u1 Z420 1),Z1735,(R u120 Z2910 120),(R Z4112 u62 62)⟩,⟨Z923,(R u37 Z1908 37),Z3326,Z923⟩,⟨(R u21 Z1079 21),(R (R Z2218 u75 75) u108 108),Z3854,(R u21 Z1079 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4036,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u14 Z1512 14),(R u120 Z2685 120),Z4059⟩,⟨Z505,Z1785,(R u121 Z3027 121),(R Z4138 u112 112)⟩,⟨Z968,(R u101 Z2000 101),Z3501,Z968⟩,⟨(R u85 Z1157 85),Z2361,Z3983,(R u85 Z1157 85)⟩⟩,⟨⟨Z88,(R u79 Z1596 79),(R u101 (R u85 Z2746 85) 101),Z4079⟩,⟨(R (R (R u14 Z695 14) u16 16) u142 142),Z1818,(R u121 Z3138 121),(R (R (R u14 Z695 14) u16 16) u142 142)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2076 57),Z3632,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1239 57),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3999 u112 112),(R u57 Z1239 57)⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1703 65) 101),(R u63 Z2824 63),Z4097⟩,⟨Z897,(R u101 Z1889 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z897⟩,⟨(R u21 Z1057 21),(R (R Z2167 u108 108) u122 122),Z3752,(R u21 Z1057 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2589 u122 122),Z4021,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z455 u75 75),Z1752,(R u57 Z2925 57),Z4117⟩,⟨Z930,(R u101 Z1932 101),Z3352,Z930⟩,⟨(R u21 Z1083 21),(R Z2222 u75 75),(R Z3899 u72 72),(R u21 Z1083 21)⟩,⟨(R (R Z1390 u75 75) u92 92),Z2633,Z4040,(R (R Z1390 u75 75) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1452 21),Z2644,Z4045⟩,⟨(R u14 Z476 14),Z1758,(R u121 Z2935 121),(R Z4124 u112 112)⟩,⟨Z942,Z1958,Z3425,Z942⟩,⟨(R u85 Z1107 85),(R u101 Z2310 101),(R Z3905 u72 72),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z37 1),Z1544,(R u120 Z2691 120),(R Z4066 u96 96)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z1797,(R u121 Z3041 121),Z4145⟩,⟨Z980,Z2026,Z3519,Z980⟩,⟨Z1187,Z2383,(R Z3988 u96 96),Z1187⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u120 Z2790 120),Z4084⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3200,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1036 u92 92),(R u121 Z2102 121),Z3645,(R Z1036 u92 92)⟩,⟨Z1256,(R u57 Z2490 57),Z4004,Z1256⟩⟩,⟨⟨(R u76 Z182 76),Z1726,(R Z2858 u127 127),Z4104⟩,⟨Z902,(R u101 Z1896 101),Z3317,Z902⟩,⟨(R u85 Z1068 85),Z2188,Z3816,(R u85 Z1068 85)⟩,⟨(R Z1339 u122 122),Z2606,Z4026,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1487 85),Z2676,Z4052⟩,⟨(R Z483 u12 12),Z1765,(R u121 Z2939 121),Z4128⟩,⟨Z946,(R u37 Z1969 37),Z3446,Z946⟩,⟨(R u21 Z1130 21),Z2330,(R (R Z3909 u72 72) u112 112),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1558,(R u37 (R u21 Z2710 21) 37),(R (R Z4070 u96 96) u112 112)⟩,⟨(R u79 Z657 79),Z1801,(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z4152 u62 62)⟩,⟨Z985,(R u120 Z2043 120),Z3525,Z985⟩,⟨Z1199,(R u63 Z2390 63),Z3992,Z1199⟩⟩,⟨⟨(R u65 Z127 65),Z1659,(R u120 Z2794 120),Z4088⟩,⟨(R u85 (R u65 Z862 65) 85),Z1867,(R Z3209 u122 122),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1040 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3663,(R Z1040 u92 92)⟩,⟨(R u121 Z1274 121),Z2548,Z4012,(R u121 Z1274 121)⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z1730,(R u120 Z2907 120),Z4108⟩,⟨Z908,Z1905,Z3322,Z908⟩,⟨Z1076,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3823,Z1076⟩,⟨Z1358,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4032 u62 62),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u14 Z1503 14),(R u120 Z2680 120),(R Z4056 u112 112)⟩,⟨(R u76 Z499 76),Z1774,(R u121 Z2943 121),(R Z4134 u112 112)⟩,⟨Z959,(R u101 Z1987 101),Z3495,Z959⟩,⟨(R u21 Z1142 21),(R u14 Z2342 14),(R (R Z3916 u62 62) u72 72),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u63 Z1571 63),(R u101 (R u85 Z2736 85) 101),(R Z4074 u96 96)⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),Z1813,(R u63 (R u57 Z3117 57) 63),(R Z4159 u62 62)⟩,⟨Z992,(R u57 Z2067 57),Z3603,Z992⟩,⟨(R u120 Z1221 120),(R u79 Z2421 79),Z3996,(R u120 Z1221 120)⟩⟩,⟨⟨Z147,(R u37 (R u1 Z1678 1) 37),Z2804,Z4092⟩,⟨Z883,(R u37 Z1873 37),(R u63 Z3227 63),Z883⟩,⟨(R u21 Z1046 21),Z2161,Z3670,(R u21 Z1046 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4018,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z437 65),Z1737,(R u120 Z2911 120),Z4114⟩,⟨Z924,(R u37 Z1910 37),Z3327,Z924⟩,⟨(R u21 Z1080 21),(R (R Z2219 u75 75) u108 108),Z3866,(R u21 Z1080 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2625,Z4037,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u14 Z1514 14),(R u120 Z2686 120),Z4060⟩,⟨Z528,Z1787,(R u121 Z3028 121),(R (R Z4139 u62 62) u112 112)⟩,⟨Z969,Z2011,Z3503,Z969⟩,⟨(R u85 Z1166 85),Z2372,Z3984,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1601 u96 96) u127 127),Z2753,Z4080⟩,⟨(R u80 (R u79 Z753 79) 80),Z1819,(R u121 Z3150 121),(R u80 (R u79 Z753 79) 80)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 Z2080 57),Z3635,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R Z4000 u112 112),(R u57 Z1242 57)⟩⟩,⟨⟨(R Z163 u12 12),(R u101 (R u65 Z1704 65) 101),(R u63 Z2826 63),Z4098⟩,⟨Z898,(R u101 Z1890 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z898⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2168 u122 122),Z3756,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1331,(R Z2591 u122 122),Z4022,Z1331⟩⟩,⟨⟨Z459,Z1753,(R u57 Z2926 57),Z4118⟩,⟨Z932,(R u101 Z1933 101),Z3378,Z932⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),(R Z3901 u72 72),(R u21 Z1085 21)⟩,⟨(R (R Z1391 u75 75) u92 92),Z2639,(R Z4041 u112 112),(R (R Z1391 u75 75) u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
