import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s1885730 : Store4 := (node (node (node (node (node (lf 155655) (lf 6107619411) (lf 3227955) (lf 155655)) (node (lf 532513) (lf 139103322218709) (lf 138549740404776) (lf 532513)) (node (lf 32988906012708) (lf 57731273498665) (lf 32988906012708) (lf 32988906012708)) (node (lf 1459221259950268420) (lf 136905573990584) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 9740061023700435124228) (lf 9003002018649834406036) (lf 3260747) (lf 9740061023700435124228)) (node (lf 55528894275589) (lf 15101321435) (lf 139650862661696) (lf 55528894275589)) (node (lf 12953526441) (lf 1908905) (lf 12953526441) (lf 12953526441)) (node (lf 972891882010476680) (lf 68726725247036) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 434197) (lf 136903762043093) (lf 3285391) (lf 434197)) (node (lf 163831125229612) (lf 53332622835744) (lf 139653412798566) (lf 163831125229612)) (node (lf 4362575925) (lf 17114718415) (lf 4362575925) (lf 4362575925)) (node (lf 15906480325) (lf 3187075) (lf 15906480325) (lf 15906480325))) (node (node (lf 2147663892) (lf 53332555817045) (lf 1474612) (lf 2147663892)) (node (lf 26941189333009) (lf 468429893160960036) (lf 26941189333009) (lf 26941189333009)) (node (lf 17114341567) (lf 2007251) (lf 17114341567) (lf 17114341567)) (node (lf 1712209) (lf 3244315) (lf 1712209) (lf 1712209)))) (node (node (node (lf 4630814725) (lf 14698586323) (lf 3277119) (lf 4630814725)) (node (lf 4362346513) (lf 1826911) (lf 123157382692916) (lf 4362346513)) (node (lf 134153036562613) (lf 15638257893) (lf 134153036562613) (lf 134153036562613)) (node (lf 125358554316997) (lf 8389615707) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 9887797121270329483268) (lf 1761367) (lf 3244369) (lf 9887797121270329483268)) (node (lf 1384489) (lf 140202833862863) (lf 138552693194836) (lf 1384489)) (node (lf 136902151184565) (lf 68726792429613) (lf 136902151184565) (lf 136902151184565)) (node (lf 1044953874766004360) (lf 1139548160517701820) (lf 1044953874766004360) (lf 1044953874766004360))) (node (node (lf 5704687637) (lf 136904298930389) (lf 3187075) (lf 5704687637)) (node (lf 4094009381) (lf 1013431976714764448) (lf 4094009381) (lf 4094009381)) (node (lf 8389140541) (lf 130857723297968) (lf 8389140541) (lf 8389140541)) (node (lf 7449747535) (lf 3260675) (lf 7449747535) (lf 7449747535))) (node (node (lf 1270064576834265106) (lf 6241869909) (lf 1835104) (lf 1270064576834265106)) (node (lf 35737416572945) (lf 134155989721284) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738221944865) (lf 16712114405) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101206735) (lf 3260711) (lf 15101206735) (lf 15101206735)))) (node (node (node (lf 2617434119) (lf 51132995510293) (lf 3227973) (lf 2617434119)) (node (lf 15100813457) (lf 69825498701911) (lf 138550545711156) (lf 15100813457)) (node (lf 1556664) (lf 15638257833) (lf 1556664) (lf 1556664)) (node (lf 1468229558850871302) (lf 17114833147) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 7674638256168252850312) (lf 47834259308566) (lf 3293535) (lf 7674638256168252850312)) (node (lf 468400752277372964) (lf 17114587355) (lf 126458870415456) (lf 468400752277372964)) (node (lf 4094124083) (lf 16980484301) (lf 4094124083) (lf 4094124083)) (node (lf 5436448837) (lf 69827176546366) (lf 5436448837) (lf 5436448837))) (node (node (lf 1237015) (lf 6376104027) (lf 105562780467216) (lf 1237015)) (node (lf 3288719399) (lf 6913040483) (lf 3288719399) (lf 3288719399)) (node (lf 16913006781) (lf 1007715) (lf 16913006781) (lf 16913006781)) (node (lf 7449862223) (lf 3178761) (lf 7449862223) (lf 7449862223))) (node (node (lf 6241624085) (lf 68725987057741) (lf 2064508) (lf 6241624085)) (node (lf 11879653521) (lf 495453140528414790) (lf 11879653521) (lf 11879653521)) (node (lf 35738289045536) (lf 16980549845) (lf 35738289045536) (lf 35738289045536)) (node (lf 1843409) (lf 3244331) (lf 1843409) (lf 1843409)))) (node (node (node (lf 2751537159) (lf 50583239688212) (lf 3342663) (lf 2751537159)) (node (lf 55528357437477) (lf 12913288357932669026382) (lf 123158187999296) (lf 55528357437477)) (node (lf 1556630) (lf 16712016101) (lf 1556630) (lf 1556630)) (node (lf 126458200178887) (lf 68727731888189) (lf 126458200178887) (lf 126458200178887))) (node (node (lf 1220629) (lf 972895731106496662) (lf 3309933) (lf 1220629)) (node (lf 127555698294953) (lf 1843297) (lf 138553766936676) (lf 127555698294953)) (node (lf 4362575931) (lf 1648378493358686254) (lf 4362575931) (lf 4362575931)) (node (lf 6241755205) (lf 140204511707326) (lf 6241755205) (lf 6241755205))) (node (node (lf 1761431) (lf 6376087635) (lf 126453501706256) (lf 1761431)) (node (lf 7449468967) (lf 55531981545509) (lf 7449468967) (lf 7449468967)) (node (lf 1432179870104240174) (lf 811059) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 16040730831) (lf 3195149) (lf 16040730831) (lf 16040730831))) (node (node (lf 414364153214566412) (lf 8389369941) (lf 117659019165736) (lf 414364153214566412)) (node (lf 3557187603) (lf 15571148998) (lf 3557187603) (lf 3557187603)) (node (lf 1613893) (lf 16443416757) (lf 1613893) (lf 1613893)) (node (lf 1728595) (lf 3178801) (lf 1728595) (lf 1728595))))) (node (node (node (node (lf 141838207991812) (lf 5839151123) (lf 3277107) (lf 141838207991812)) (node (lf 794657) (lf 139103322218701) (lf 139649252048936) (lf 794657)) (node (lf 32988906012692) (lf 66527500754985) (lf 32988906012692) (lf 32988906012692)) (node (lf 14295867589) (lf 1121530463204868280) (lf 14295867589) (lf 14295867589))) (node (node (lf 11342585993) (lf 9002984002601856041108) (lf 3293515) (lf 11342585993)) (node (lf 56627600613383) (lf 123710025162959) (lf 117661971955796) (lf 56627600613383)) (node (lf 16711688377) (lf 16712016041) (lf 16711688377) (lf 16711688377)) (node (lf 1044949476048404616) (lf 1139548161054703836) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 696341) (lf 15101272279) (lf 3309935) (lf 696341)) (node (lf 3288703013) (lf 53332488618016) (lf 139654889193596) (lf 3288703013)) (node (lf 68723839311925) (lf 139654017630414) (lf 68723839311925) (lf 68723839311925)) (node (lf 1695823) (lf 3195139) (lf 1695823) (lf 1695823))) (node (node (lf 1476558856) (lf 68725987057755) (lf 1572928) (lf 1476558856)) (node (lf 35737416622097) (lf 486445941139210276) (lf 35737416622097) (lf 35737416622097)) (node (lf 2089151) (lf 2056403) (lf 2089151) (lf 2089151)) (node (lf 53331750412305) (lf 3293467) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 1543577607) (lf 14698602707) (lf 3350935) (lf 1543577607)) (node (lf 6509830161) (lf 53332690034775) (lf 125356405981236) (lf 6509830161)) (node (lf 1098981675520925844) (lf 16712016103) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1630279) (lf 8389615675) (lf 1630279) (lf 1630279))) (node (node (lf 26939175837705) (lf 52232641372183) (lf 3293521) (lf 26939175837705)) (node (lf 26940786663461) (lf 15101321423) (lf 139652204838996) (lf 26940786663461)) (node (lf 136902151184553) (lf 1639370194458083372) (lf 136902151184553) (lf 136902151184553)) (node (lf 181425459019852) (lf 1139544861982818492) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 5704687637) (lf 16711885013) (lf 3219847) (lf 5704687637)) (node (lf 3020201997) (lf 1013431976714698912) (lf 3020201997) (lf 3020201997)) (node (lf 8389107765) (lf 1071986469257216176) (lf 8389107765) (lf 8389107765)) (node (lf 6375989319) (lf 3293443) (lf 6375989319) (lf 6375989319))) (node (node (lf 6241624091) (lf 53332555767885) (lf 1867876) (lf 6241624091)) (node (lf 11215841098488869093392) (lf 134156258156740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 292768064666468384) (lf 16712114389) (lf 292768064666468384) (lf 292768064666468384)) (node (lf 15101206735) (lf 3326247) (lf 15101206735) (lf 15101206735)))) (node (node (node (lf 4764917767) (lf 50583239802948) (lf 3342661) (lf 4764917767)) (node (lf 15101075617) (lf 69825498701903) (lf 139650057355316) (lf 15101075617)) (node (lf 12752191638) (lf 16712016101) (lf 12752191638) (lf 12752191638)) (node (lf 14430101703) (lf 16980599003) (lf 14430101703) (lf 14430101703))) (node (node (lf 1543675923) (lf 51682885550102) (lf 3318163) (lf 1543675923)) (node (lf 468396903785332744) (lf 140202699579599) (lf 138553498501216) (lf 468396903785332744)) (node (lf 4228341811) (lf 138554371768524) (lf 4228341811) (lf 4228341811)) (node (lf 6241787981) (lf 69827176415294) (lf 6241787981) (lf 6241787981))) (node (node (lf 5838659603) (lf 6241869907) (lf 116557896908816) (lf 5838659603)) (node (lf 4228259887) (lf 1876069) (lf 4228259887) (lf 4228259887)) (node (lf 1564735) (lf 1007699) (lf 1564735) (lf 1564735)) (node (lf 7449731087) (lf 3211529) (lf 7449731087) (lf 7449731087))) (node (node (lf 6241624077) (lf 6510321741) (lf 2080894) (lf 6241624077)) (node (lf 12953460881) (lf 495453140528414758) (lf 12953460881) (lf 12953460881)) (node (lf 35738154827808) (lf 16980549813) (lf 35738154827808) (lf 35738154827808)) (node (lf 15101206673) (lf 3260715) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 1140924421) (lf 134705007206597) (lf 3162443) (lf 1140924421)) (node (lf 55528894308389) (lf 12913288357382577635406) (lf 125357211287616) (lf 55528894308389)) (node (lf 12953526453) (lf 15638241449) (lf 12953526453) (lf 12953526453)) (node (lf 14027382981) (lf 68727664902236) (lf 14027382981) (lf 14027382981))) (node (node (lf 172051) (lf 999917878962077846) (lf 3342701) (lf 172051)) (node (lf 127555161366664) (lf 53332690051153) (lf 139653278580836) (lf 127555161366664)) (node (lf 68723839311931) (lf 1648386740299874350) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315497029) (lf 140204511576254) (lf 7315497029) (lf 7315497029))) (node (node (lf 2214780949) (lf 6376087579) (lf 138548129792016) (lf 2214780949)) (node (lf 7449600047) (lf 59930162274341) (lf 7449600047) (lf 7449600047)) (node (lf 1432213954964701230) (lf 679987) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14966972615) (lf 3244301) (lf 14966972615) (lf 14966972615))) (node (node (lf 14966841487) (lf 123709890978005) (lf 123156577386536) (lf 14966841487)) (node (lf 3959840787) (lf 130857454854342) (lf 3959840787) (lf 3959840787)) (node (lf 55531042086981) (lf 2039929) (lf 55531042086981) (lf 55531042086981)) (node (lf 5839167571) (lf 3211569) (lf 5839167571) (lf 5839167571))))) (node (node (node (node (lf 4630585349) (lf 12470404365078758055954) (lf 3309875) (lf 4630585349)) (node (lf 4362346513) (lf 139103053717709) (lf 105565196386356) (lf 4362346513)) (node (lf 29140413874196) (lf 66527500738601) (lf 29140413874196) (lf 29140413874196)) (node (lf 15369609413) (lf 136904768684216) (lf 15369609413) (lf 15369609413))) (node (node (lf 11275468937) (lf 9003002017000365523092) (lf 3342667) (lf 11275468937)) (node (lf 1324083581899038726) (lf 140202833862871) (lf 125358553464916) (lf 1324083581899038726)) (node (lf 16711622825) (lf 1941613) (lf 16711622825) (lf 16711622825)) (node (lf 1044953874094915720) (lf 1139548161054703804) (lf 1044953874094915720) (lf 1044953874094915720))) (node (node (lf 3556941829) (lf 16711885015) (lf 3342703) (lf 3556941829)) (node (lf 4094042157) (lf 1013431976714764496) (lf 4094042157) (lf 4094042157)) (node (lf 4362575917) (lf 15906709681) (lf 4362575917) (lf 4362575917)) (node (lf 5436465223) (lf 3227907) (lf 5436465223) (lf 5436465223))) (node (node (lf 2147663880) (lf 6510321755) (lf 1736788) (lf 2147663880)) (node (lf 35737416605737) (lf 1099008067021611204) (lf 35737416605737) (lf 35737416605737)) (node (lf 1581121) (lf 16779215058) (lf 1581121) (lf 1581121)) (node (lf 53331750395921) (lf 3162407) (lf 53331750395921) (lf 53331750395921)))) (node (node (node (lf 4764803079) (lf 1744981) (lf 3178821) (lf 4764803079)) (node (lf 6510092321) (lf 69825498701915) (lf 126455917625396) (lf 6510092321)) (node (lf 134152768102548) (lf 1908967) (lf 134152768102548) (lf 134152768102548)) (node (lf 56630687948871) (lf 8523833435) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 2951623176328392572936) (lf 51682885648454) (lf 3162451) (lf 2951623176328392572936)) (node (lf 26940786663433) (lf 17114603743) (lf 125358687682646) (lf 26940786663433)) (node (lf 1116998273120764072) (lf 1639378441399271468) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1695949) (lf 2089087) (lf 1695949) (lf 1695949))) (node (node (lf 1474709) (lf 16711950553) (lf 1179664) (lf 1474709)) (node (lf 7315234853) (lf 1013431976446263456) (lf 7315234853) (lf 7315234853)) (node (lf 8389107757) (lf 130857454665904) (lf 8389107757) (lf 8389107757)) (node (lf 7449731143) (lf 3326211) (lf 7449731143) (lf 7449731143))) (node (node (lf 6241624097) (lf 68725987057749) (lf 1884262) (lf 6241624097)) (node (lf 11215908654132681342992) (lf 1892455) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 35738289143856) (lf 16712114357) (lf 35738289143856) (lf 35738289143856)) (node (lf 123709085573265) (lf 3162411) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 4765048839) (lf 50583239802900) (lf 3211591) (lf 4765048839)) (node (lf 123708011454609) (lf 69825364451415) (lf 116561118134336) (lf 123708011454609)) (node (lf 1507478) (lf 1908965) (lf 1507478) (lf 1507478)) (node (lf 15503843527) (lf 2072701) (lf 15503843527) (lf 15503843527))) (node (node (lf 5570207763) (lf 999917878962176198) (lf 3178861) (lf 5570207763)) (node (lf 468400752277372936) (lf 17114587351) (lf 139653010145376) (lf 468400752277372936)) (node (lf 4228341787) (lf 1957999) (lf 4228341787) (lf 4228341787)) (node (lf 7315529805) (lf 69826371108926) (lf 7315529805) (lf 7315529805))) (node (node (lf 5838659591) (lf 8255152219) (lf 123154966773776) (lf 5838659591)) (node (lf 7449485359) (lf 59930162520133) (lf 7449485359) (lf 7449485359)) (node (lf 69823350956091) (lf 1007667) (lf 69823350956091) (lf 69823350956091)) (node (lf 4058707078566841466894) (lf 3326217) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 270233571573268492) (lf 8389402717) (lf 105564391079976) (lf 270233571573268492)) (node (lf 105564995911824) (lf 468430992672604198) (lf 105564995911824) (lf 105564995911824)) (node (lf 106115557171377) (lf 16443547861) (lf 106115557171377) (lf 106115557171377)) (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)))) (node (node (node (lf 2751537157) (lf 9003002018649834406084) (lf 3195211) (lf 2751537157)) (node (lf 55528088969221) (lf 123710025195735) (lf 126456722931776) (lf 55528088969221)) (node (lf 12416622761) (lf 2040041) (lf 12416622761) (lf 12416622761)) (node (lf 15637995717) (lf 68727664902204) (lf 15637995717) (lf 15637995717))) (node (node (lf 5704425491) (lf 123709622509781) (lf 3162479) (lf 5704425491)) (node (lf 483373) (lf 53332690051105) (lf 136354877866086) (lf 483373)) (node (lf 8389107771) (lf 17114718439) (lf 8389107771) (lf 8389107771)) (node (lf 7315628109) (lf 140203706269886) (lf 7315628109) (lf 7315628109))) (node (node (lf 2214780937) (lf 14832853203) (lf 139647641436176) (lf 2214780937)) (node (lf 1450033) (lf 486445941139456068) (lf 1450033) (lf 1450033)) (node (lf 1581247) (lf 67076786634802) (lf 1581247) (lf 1581247)) (node (lf 16040714439) (lf 3277079) (lf 16040714439) (lf 16040714439))) (node (node (lf 1318945) (lf 139103322218715) (lf 126455112319016) (lf 1318945)) (node (lf 1378133375302656018) (lf 1908841) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 55531042021381) (lf 136905574121688) (lf 55531042021381) (lf 55531042021381)) (node (lf 6107603027) (lf 3326257) (lf 6107603027) (lf 6107603027))))) (node (node (node (node (lf 4630683653) (lf 14430150867) (lf 3211583) (lf 4630683653)) (node (lf 6510092321) (lf 1008927827197329612) (lf 116560312827956) (lf 6510092321)) (node (lf 32988905898004) (lf 15638257893) (lf 32988905898004) (lf 32988905898004)) (node (lf 15369674949) (lf 8523849851) (lf 15369674949) (lf 15369674949))) (node (node (lf 1140957189) (lf 9003002018649834291348) (lf 3211601) (lf 1140957189)) (node (lf 1324114368627269638) (lf 15101321431) (lf 136353669906516) (lf 1324114368627269638)) (node (lf 106115288703145) (lf 68726792429645) (lf 106115288703145) (lf 106115288703145)) (node (lf 1044953874766020744) (lf 1139548161054572732) (lf 1044953874766020744) (lf 1044953874766020744))) (node (node (lf 5704425477) (lf 15101272277) (lf 3252619) (lf 5704425477)) (node (lf 7315267629) (lf 8302034753247350751392) (lf 7315267629) (lf 7315267629)) (node (lf 68723839311917) (lf 130857723298000) (lf 68723839311917) (lf 68723839311917)) (node (lf 6376005711) (lf 3252619) (lf 6376005711) (lf 6376005711))) (node (node (lf 2147647496) (lf 68725718605909) (lf 1753174) (lf 2147647496)) (node (lf 35737416605713) (lf 134156258181349) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738356260897) (lf 16980582645) (lf 35738356260897) (lf 35738356260897)) (node (lf 1513254010252525584) (lf 3211559) (lf 1513254010252525584) (lf 1513254010252525584)))) (node (node (node (lf 1543626759) (lf 51132995624981) (lf 3195205) (lf 1543626759)) (node (lf 53330676293649) (lf 53332690001999) (lf 136351522422836) (lf 53330676293649)) (node (lf 134153036538004) (lf 16712016103) (lf 134153036538004) (lf 134153036538004)) (node (lf 56630687883271) (lf 8523833403) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 97317584773257) (lf 51682885648406) (lf 3211615) (lf 97317584773257)) (node (lf 26940786647049) (lf 140202699612375) (lf 125359358771296) (lf 26940786647049)) (node (lf 4228358203) (lf 16980484325) (lf 4228358203) (lf 4228358203)) (node (lf 14631420108) (lf 69827176546398) (lf 14631420108) (lf 14631420108))) (node (node (lf 1736853) (lf 1117015867454570708) (lf 98965710602256) (lf 1736853)) (node (lf 7315365933) (lf 1013430876934635680) (lf 7315365933) (lf 7315365933)) (node (lf 139101174472885) (lf 129757943038128) (lf 139101174472885) (lf 139101174472885)) (node (lf 5302181903) (lf 3350935) (lf 5302181903) (lf 5302181903))) (node (node (lf 6241296397) (lf 6510321749) (lf 2031736) (lf 6241296397)) (node (lf 12953460905) (lf 61029808136231) (lf 12953460905) (lf 12953460905)) (node (lf 35738289143840) (lf 16980549861) (lf 35738289143840) (lf 35738289143840)) (node (lf 15101206733) (lf 3195179) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 1122313) (lf 46734747664404) (lf 3227975) (lf 1122313)) (node (lf 29140078370853) (lf 69825364418639) (lf 117660629778496) (lf 29140078370853)) (node (lf 12752191638) (lf 15638241449) (lf 12752191638) (lf 12752191638)) (node (lf 15503909063) (lf 68727732019293) (lf 15503909063) (lf 15503909063))) (node (node (lf 1812127763) (lf 999917878962176150) (lf 3195245) (lf 1812127763)) (node (lf 468400752277356552) (lf 17114587343) (lf 136354743648356) (lf 468400752277356552)) (node (lf 1548349) (lf 69826438291535) (lf 1548349) (lf 1548349)) (node (lf 5436448781) (lf 140204511707358) (lf 5436448781) (lf 5436448781))) (node (node (lf 1252047976952643590) (lf 6241869851) (lf 125353990062096) (lf 1252047976952643590)) (node (lf 4228243495) (lf 59930162520101) (lf 4228243495) (lf 4228243495)) (node (lf 69823350956079) (lf 811091) (lf 69823350956079) (lf 69823350956079)) (node (lf 14966989007) (lf 3178765) (lf 14966989007) (lf 14966989007))) (node (node (lf 414348759649124364) (lf 6241820749) (lf 116559507521576) (lf 414348759649124364)) (node (lf 3959857203) (lf 15973810407) (lf 3959857203) (lf 3959857203)) (node (lf 869299194036617376) (lf 16443547829) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101206673) (lf 3326251) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 2751602697) (lf 8117540287063797563540) (lf 3244363) (lf 2751602697)) (node (lf 55528894341157) (lf 140202833862875) (lf 138551351017536) (lf 55528894341157)) (node (lf 16711622837) (lf 16712016041) (lf 16711622837) (lf 16711622837)) (node (lf 1044953874766020804) (lf 68727664771132) (lf 1044953874766020804) (lf 1044953874766020804))) (node (node (lf 172037) (lf 14564384981) (lf 3211631) (lf 172037)) (node (lf 483375) (lf 53332622934048) (lf 138553901154406) (lf 483375)) (node (lf 35738221977645) (lf 16040911055) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832738501) (lf 3162371) (lf 14832738501) (lf 14832738501))) (node (node (lf 17593662603272) (lf 1810525) (lf 1376296) (lf 17593662603272)) (node (lf 35737416622121) (lf 486445941139456036) (lf 35737416622121) (lf 35737416622121)) (node (lf 17114341567) (lf 2056437) (lf 17114341567) (lf 17114341567)) (node (lf 16040845519) (lf 3326231) (lf 16040845519) (lf 16040845519))) (node (node (lf 270353) (lf 123709890928845) (lf 136350717116456) (lf 270353)) (node (lf 1482805) (lf 66527500755045) (lf 1482805) (lf 1482805)) (node (lf 1459212463857246212) (lf 136905574121656) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 5704933395) (lf 3195187) (lf 5704933395) (lf 5704933395))))))
set_option maxRecDepth 65536 in
private def p1885730 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ba262c3870765 0xd4c1d944c783f6 0xddc1bc81888993 0xeac1af83a88997) (w 0xeae02481028753 0x6ba266c2b30469 0x8ba267c2ab0542 0xd8410f44d186b6)) (q (w 0xe441d1421f844e 0x7ec10a422786e2 0xa8c0c9823a89a7 0x135602081028477) (w 0xfa226bc35b0282 0xcbc25243e98882 0x24c24f44d98952 0xb4417844db8966))) (q (q (w 0x123c125848689bb 0x13861c883a689bf 0xb12271c44b0839 0xdac1be44e583e2) (w 0x13a60b083ba89cf 0xe12275c163022d 0xc6c24d44ed8646 0xcbc172431b88ea)) (q (w 0x13ac25044ef830e 0x8e60cb823889e3 0xeba1c0c3670701 0x13d611684f386a6) (w 0xe9227bc1830439 0xc741c243a58722 0xd9c1b884a6870b 0xfd4219842289f3)))) (q (q (q (w 0x123a27dc0c10356 0x13d227ec37306ce 0xe9a0e7c1cf03a6 0x1dc03a825f026e) (w 0x3041e783f683a7 0x13d61ac82e087ef 0xea21efc3cf07bd 0x7ec10b44ff864a)) (q (w 0x140e1c683b28a03 0xb321fac3f50181 0x7741a14505855a 0x14260a081028a0f) (w 0xe7a285c09b020d 0x61c174450d870e 0x143e1aa839e85d3 0x8b2288c11f0705))) (q (q (w 0x5040b945138522 0xede1c883b68a2b 0xfc428bc4470789 0x145c20f45198006) (w 0x107a28bc1ab0006 0x26c170451b888e 0xf361e783cc8a3b 0xf3e109835705b9)) (q (w 0x9bc28fc04b0429 0x148e0a1839e8a43 0xd1a292c08d057d 0x78416143338666) (w 0x14a61c3839a8a4f 0xf161e383c50005 0x192089c15d0225 0xfdc22243c7803e))))) (q (q (q (q (w 0x14b602880608a57 0x302297c1bb0735 0xd5408145198a32 0x148e29181430092) (w 0xb721f8c3f10181 0x1f4033453186a2 0x107e20f81aa8a67 0xb9a29ac01700cd)) (q (w 0x1240824537865e 0x14ee1b3837c8a73 0xeca29ec0430431 0xefc001453f86aa) (w 0x9bc26943bf8782 0xafa2a0c0430783 0x12426945438106 0x151e02882328a8b))) (q (q (w 0xee22a4c0430429 0x7ec118454b8722 0x153e09184968a9b 0x14aa2a8c12306fd) (w 0xecc06d833902aa 0x92c1c14553875e 0x155e02280668aab 0x120a2acc50f0205)) (q (w 0xdf223cc4790522 0x12c1e0455b8496 0x157e10382368abb 0x10ba2b0c0e902e5) (w 0x138e14d81ab09c6 0x158e1b6811f06fd 0x159604d8049020d 0x9341be45678286)))) (q (q (q (w 0x15ae15382c68ad3 0x15b60a4808102e5 0xb7a2b7c279073d 0x15521acc10506b2) (w 0x9e4269455586d6 0x15c22b9c04b0ae3 0xc4c1bf45758086 0x15e613c82148aef)) (q (w 0x103a2bdc30b06fd 0xe1c2b7440f8896 0x13c602884f08adf 0xe122bec1f10351) (w 0x7bc167457f849a 0xa8c16641ef8506 0x57c088458183d6 0x157e11e855e8b07))) (q (q (w 0xa2c2c17905c1 0xc1c17c43cd879a 0x162616882f28b0f 0xbd22c5c32f05d5) (w 0xa04110458d85a2 0x16461c383b08b1f 0x6040d5851b0821 0x8ee121823a8a37)) (q (w 0x73a174c37505d1 0xf2c00141cf852e 0xf0e1e1800286eb 0x302001c3c90005) (w 0xfbc06043c987da 0x3061f980c08797 0x3f21f6c40101f9 0xffc07e43ef8806)))))) (q (q (q (q (q (w 0x3f620280fc87e7 0x6aa1ffc41b0355 0x10840d54401883a 0x101621181aa8807) (w 0x8120d5c4250355 0x11241f24205885a 0x106e224843c87cb 0xffa1e4c4490791)) (q (w 0x112410243ff8892 0xf6622583d8840b 0xf0a20ec44b086d 0x112c1e543c38896) (w 0xfce22583f28797 0x1042200c44b0801 0x111c20b4411888e 0xfb622383ec882f))) (q (q (w 0x302001c4410005 0x110420140c18882 0xf8e21983e28807 0x10c2210c4330855) (w 0x10cc1ba44238866 0x1016219840486eb 0xf521f5c40b07d5 0x102c1fe43d58816)) (q (w 0xd6604d835887fb 0x402205c09b05c5 0x1462212c09b09ea 0x13ea215c0f901ee) (w 0xb7c17080c70376 0xaa40f582c4885b 0x10ce19e82f68863 0x5ca21bc23f0445)))) (q (q (q (w 0x7f428b443d826e 0x9bc29e444183fe 0x11260218066888f 0xeea225c0190881) (w 0xa3428144f58722 0x146601f80668a07 0xe02b800307b9 0x19c10a801d0895)) (q (w 0x4221eec26f0086 0x164089444b8236 0x1f429641138236 0x164e14682be8a7b) (w 0x97c27f459584c2 0x166612f82be8b2f 0x13d22cdc039021d 0x9942c9459d82c2))) (q (q (w 0xb7c04e817e8b27 0x16861a8859f85ba 0x13322d1c03b00ed 0xa1427b44cd8326) (w 0x169612f821489ef 0x5fa110c23f0441 0x169e05b82e3003a 0x4f41c5c38b073d)) (q (w 0x34c06a83b08b53 0x34c06a83b48b57 0x2cc00883be8b5b 0x11c01e82db00ca) (w 0x79c10a8213003e 0x10e41ff842103fa 0x6d40e3832d086a 0x31c04182c3057e))))) (q (q (q (q (w 0xb6e01c806683fb 0x19a2d7c401084d 0x44059459b8b36 0x79a2d8c01900ca) (w 0x58c27a45af8b5e 0xafc0e383dc8b67 0xf3c0bd80830586 0x10741fd41fd83fa)) (q (w 0x31c0da80ed065a 0xffc21a832c87bb 0x16d600e80b287ff 0xeba2dbc0c707fd) (w 0x10b41a882d10672 0x10fc07680bd0186 0xfe22dcc40107f6 0xcb22ddc0ed0792))) (q (q (w 0xf3420945bd818e 0x42a2dfc00702fe 0x8fc11b410b8236 0x14423285c1840e) (w 0x6d417180af00ca 0x17022e1c5af0362 0x19424a85c580a2 0xa342e1801f01d2)) (q (w 0x12aa2e1c1c70512 0x170602c85c10b66 0x1c03345c78512 0x44c2e185c6800f) (w 0x20c15f82c303fa 0x15c1ef81aa83fb 0xfb41f840578b62 0xce41d843df8266)))) (q (q (q (w 0x7f60fe847087db 0xb0c0e3813d09f5 0x143406285ab051a 0x4f61c3839b064e) (w 0x170e19c82d106b9 0xca42e3c0c50741 0xfd421081e68b93 0xe2e09d838a8b97)) (q (w 0x17362e485a90b75 0x79c21383f306b9 0x194059803305ae 0x168a1f9c0ff00ce) (w 0x109c1ec83c30052 0xfcc00e801903ce 0xe2412c825b0736 0x96e16181c709c6))) (q (q (w 0xc9c0d885310735 0x2fc068825a87b3 0xb0c1ec85c90b9a 0x71c2e540bf8106) (w 0x37c1c582c307b2 0x2fe04185c9017e 0x16c41f782d706b9 0x9641cd803f078a)) (q (w 0xfc4211829b0712 0x3fc2d483f50182 0x38403380650066 0x71c09e80bf003e) (w 0x7f42e480830586 0x4c17a40bf8a86 0x354068858881c3 0x74023806681ab))))))) (q (q (q (q (q (q (w 0x7f616882de827b 0x85410c817b0881 0xa6e08d811484b7 0x72c0e8c1d105e1) (w 0x1e00e800685af 0x19c03280330799 0x3821cdc0af013a 0xad41dd40118022)) (q (w 0x127c250839102c6 0x5fe0d8817e81c3 0xbe215ac2b50985 0x130418683bb832e) (w 0xfce16882dc87b3 0x10ec1df839b0b69 0xa6c231439b886a 0xdcc0a781088847))) (q (q (w 0x108a298c11b0883 0x2bc2d1c06500a2 0x6e40de82e28b53 0x107c01d83c48b6b) (w 0x2f40ac83b08b93 0x110c2d580ed0672 0x10141a8840907fa 0x7f416f84030356)) (q (w 0xaf42d485b50b6e 0xb205ec29304a2 0x274001800f00de 0x16d402b400f8066) (w 0x1940338033001e 0x94414980bd003e 0x812007c2bd0576 0xb61078253006a)))) (q (q (q (w 0x170a01ac0590231 0xecc1d783df0392 0xe3c019841b005a 0x16ec032806707f2) (w 0x3fc06180af01da 0x103c0bf402d8b5a 0xce42dc843f04c2 0xd4400383af0392)) (q (w 0xb40fe82df05c6 0xb040d985ad07ba 0x15e1038220805b 0x20c016801f0b45) (w 0xb72007c0bf001e 0x16da016c59f0422 0x9cc27d406f837a 0x43c09b816f02aa))) (q (q (w 0x23405780670072 0x9441b980e501be 0x10fc1f640bd8526 0xd4427d840102aa) (w 0x3b62da82df03fa 0x944149806f017a 0x3c07280df017e 0x16f41fb843a817b)) (q (w 0x8161a883ae82b3 0x99427d81c9005a 0x5540ac83f70826 0xe4087813702de) (w 0x39406f80af00ce 0x83e04682c10366 0x56403781550a05 0x7f41a885528443))))) (q (q (q (q (w 0xb7a110c22105be 0xebc0aa835102b2 0x6cc11081c9076a 0x2f4160820f0443) (w 0x37c04680bf06e6 0xb205ec00f01ca 0xe3c1d8833905a2 0x13ec21f841102aa)) (q (w 0x15a016c401083e 0xb413584a906f2 0x3b405780670072 0x97c128829300de) (w 0xb607280df011a 0x15e0aa838f0765 0x13ec16e81c90409 0x1654108805702b2))) (q (q (w 0x83c03383790952 0xb040d98221015e 0x23405f80bd005a 0x3e00780e501be) (w 0x16fa016c25109c5 0x44c070406f8422 0x3860de82dc817b 0xef2076c373021d)) (q (w 0x130c25f82b5067a 0x8161bc84a882b3 0x2f2037c03b00dd 0xb4400840bd801e) (w 0x130c0b181588023 0x83e0a9811882b3 0x3b4110c13702de 0x144001801102b2)))) (q (q (q (w 0x19c0198039013a 0x3c04680af00ca 0x16d401640ed817a 0x16f401d839a805b) (w 0x184056806f05c6 0x1be2da85b100ca 0xb8c0bf82610801 0x109c207841d0b7a)) (q (w 0x29a0bfc5b503ce 0xf9c2de825383fa 0xcc1e683c30876 0xb0215ac0b300ce) (w 0x68a016c02d02fe 0x1174186819703ea 0xe441ec417f8982 0x5ba15dc3730746))) (q (q (w 0x13d41d38153026e 0xb8c0bc817f0722 0x5641b982bb064a 0x97c14481cb0b1a) (w 0xe4411083a685bb 0xc94171817902fe 0x16340ac83730576 0xb416e82c1038a)) (q (w 0x97c15a8017015a 0x1bc02885b50b62 0xb604680e901be 0xb4421a83e5014d) (w 0x2cc17182e10b7a 0x16d4016801d000e 0x3c05f80ed0b62 0x1e05e80df011a)))))) (q (q (q (q (q (w 0xa4c16081c9075d 0xb60aa816e801f 0x1e05f8275000d 0x11aa037c0190b35) (w 0x31c2e34007800e 0x2c42d88252817b 0xf2c1f48099019e 0x3a05fc4070812)) (q (w 0x9cc202832d0b42 0xfd4206843504ca 0x4bc05f815b0792 0x104a05fc17102e6) (w 0x7f42d380a707d6 0x33c05885b50b62 0x2660b980bf0132 0x2fe04e801d016d))) (q (q (w 0x8e2076c39103a5 0x12ac2608207047e 0x14b4238837301da 0x1cc2c4807100d6) (w 0x5c406d815701ae 0x9bc13a809902e6 0xdcc102406b800e 0x112c0a7847080e3)) (q (w 0x1ac13a846300e2 0x182035c08304de 0xa2408780390b8a 0x5cc2314073857e) (w 0x6aa039c073026e 0xa3403b83f7036e 0xc2e0803702ae 0x1bc087803900c2)))) (q (q (q (w 0xb0c15f8289038e 0x5242548171017e 0x5cc09b81450272 0x1ac0038073092a) (w 0x12540a481728007 0x1c001837900e2 0x6d41e740038226 0x10a40f340078362)) (q (w 0x7fc00c801f078a 0x1c021821500ce 0x4f416182bf038e 0xe041800300d6) (w 0x11aa003c0510231 0xc1423540038006 0x4ec01640038006 0x37c07283f4805b))) (q (q (w 0x1ae0ab8170806f 0xe237800308cd 0xeba037c2d105c1 0x16641d44071866a) (w 0x1de0e382be80e7 0x26619f819505f5 0xdf205fc1e50585 0xe1c1d740ed863a)) (q (w 0x5661a08332821f 0x56e1988285044d 0xc0bfc31d0ac5 0x65618e85548007) (w 0xb020d8c0d502e1 0x1dc16141b785ae 0x7240e282f080ef 0x39c0b941b7836e))))) (q (q (q (q (w 0x5f4023821881cf 0xaac0f482cc83a7 0x76e0ed819883cb 0xe8a0f4c2890459) (w 0x10340c041ff865e 0xda42bb4181877e 0x73e0e781d4840b 0xdfa0eac36706fd)) (q (w 0x44c23c4219863a 0x51c05e81728443 0x90c0f882cc817b 0x94412c82148473) (w 0x966024821684a7 0x9ce0f882430589 0xef2142c1f70595 0x1422154c3410552))) (q (q (w 0xadc1de42b58096 0xdc42c742b78682 0xb5e0a584d48577 0xb3216ec30b06f9) (w 0x81c21b42e38122 0xd061b884f68667 0x5ba1a8c207047e 0x8e21cdc1490102)) (q (w 0x7c03343b1854a 0xe8e1b183a28797 0x148a171c2ad05c5 0x21c0b743cf84da) (w 0x82e105823687b3 0x7fe1b7839103fd 0x87614083710439 0x140211bc1630231)))) (q (q (q (w 0x7ac0ac43dd8086 0x7740cc4159835a 0x92427341dd833e 0xbd406c80a483d7) (w 0x10ac08140a585e2 0x926124838081b3 0x452178c08100c1 0x20429a438180b2)) (q (w 0x7d60fa81a887bf 0xe921f2c4f3045d 0xcf42a543e98662 0xe1c14883ae87d7) (w 0xfe613684d287db 0xe0a1fec24b01d9 0x4dc27f4383824a 0x75e0eb82ce8807))) (q (q (w 0xb3a203c2910a49 0x144a204c1f1048e 0x3e00781c506a6 0x10ca206c08d02e5) (w 0x7641a1440f8616 0xe920ecc349069e 0xbfc2c6434386ce 0x4617f80108693)) (q (w 0x14da208c2ff03f9 0x6aa189c31306d2 0x1472135c26104d6 0x106e17f841385a2) (w 0x10e21bfc12506fd 0x7cc167441d8842 0xc7e18f837e8843 0xd92165c1f10595)))))))) (q (q (q (q (q (q (q (w 0x91c162437f8722 0x14c117442783e2 0x10ae0c685168853 0x10de263822d00a6) (w 0xa66200842f0531 0x45a0ebc1d70591 0x872217c15d0242 0x1241ac421d847a)) (q (w 0x39e04480e68873 0xe361c68295075d 0x13ea20cc4190321 0xeaa21fc295052e) (w 0x6cc15f43ab81ee 0xc5417441b38582 0xc8e19183828887 0xe0e01083bf07a1))) (q (q (w 0xd3a18fc367063d 0x47408443d1865e 0xa3c145841e8897 0x9e4025855888f3) (w 0x130e18382f68953 0x105e20f84170321 0x151a20cc3cd0831 0x5c226ac1190316)) (q (w 0x81c10e44e3811a 0x139e12f8406843b 0xb7a112c5850449 0xe6a064c0c9019e) (w 0x54c003439b82a6 0x13de1c3839c89e7 0xda080c09b0201 0x8ac05244ff86ea)))) (q (q (q (w 0x18a052c2d10022 0xb8201ec053007a 0xd2204ec09d02fa 0x6aa051c0a3031e) (w 0x90c2b5422b852e 0x14c02a83cc8a07 0x5de09081768a13 0xfd228bc0e70041)) (q (w 0x5da0aac15702aa 0x7340d5417782ba 0x2fe13880be8a3b 0x9c606b80db05e5) (w 0xbce00c805500c5 0x148e0b9814502a9 0x8c2292c2ad0b65 0x14d628483cd031e))) (q (q (w 0x3f4099813102d9 0x5ec070821281fb 0x4c61f7835c81c3 0x16241a481cd0675) (w 0x11142de84110156 0x15a06ac0d50876 0xcdc1fa81ab052a 0x16f420880ab0b12)) (q (w 0x14d41ba843b01aa 0x35605180df01ca 0x4ce21b818d03a1 0x9a403085090356) (w 0x6e416880a30102 0x7ec10b817d042a 0x8b40e6810e82f7 0x1ec08c41d1852e))))) (q (q (q (q (w 0x11640488031050a 0x7c40408067003e 0x85412f817b0962 0x224010403183f6) (w 0xf0c1f380a480f7 0x1840088053086e 0xc423e808104d2 0x85c0be82150372)) (q (w 0x16dc208401183f6 0x8c405782530396 0x354029803d098e 0x85c0be82150372) (w 0x4cc20f403183f6 0xd72052c1fb078a 0x1044216839701f6 0x131c11880af0396))) (q (q (w 0x99c0528053007a 0x6e416880a30062 0x7ec10b817d042a 0x10f41d4403181be) (w 0x12fc00b8011068a 0x97c040857900ce 0x460bd81fb042a 0x62c04881e90509)) (q (w 0x5c00f81a308b2 0x97c0f8808100ce 0x7ec10a821702f2 0x460bd84b10022) (w 0x14c02a805709fd 0xa2415684c70982 0x11642588091050a 0x97c00880e90062)))) (q (q (q (w 0x7ec10b817d042a 0x68c0f8824e8023 0xcf41db4031834a 0x2440aa845d08b6) (w 0x5c40b981450596 0x93c0fa845481ab 0xdd4033801f01aa 0x14c02a82890102)) (q (w 0xc40c58231045a 0x97c114820d06f6 0x7ec10b8179042a 0x20403340d5861a) (w 0x3561ef80d481f7 0xd7406b839902d9 0xdd41f380fd014e 0x2dc02a82d90786))) (q (q (w 0x7ec01e8063016a 0x35c05840a782fa 0x51c1ae82d907ea 0x5cc07e812f0732) (w 0x14c02e837502e2 0x64018818b0462 0xc3406a80a7002e 0x854114820d06f6)) (q (w 0x7ec10b817d02f2 0xc202ec0ff05da 0x29e114818b07be 0x4e40b7813500e9) (w 0xefc1eb802907ea 0x14c02a808106ea 0x8341bd80a70462 0x5f410a81b902f2)))))) (q (q (q (q (q (w 0x39407481fb042e 0x4402e830d01be 0x4402882f08023 0xfaa008c45f0782) (w 0x98420f405d82c6 0x8b40d982bf038a 0x42058c1fb0582 0xca41ce40118086)) (q (w 0x126429284a0816b 0x108a06bc29b01ab 0x39626380510022 0x3a62b8829b093d) (w 0x3f622882850931 0x12ca099c25f0a62 0x4cc2bc845b050a 0x18400f807d057a))) (q (q (w 0x97c0528053007a 0xa24008821504a6 0x38404e80a301ca 0xf602181fb05a2) (w 0x18404ec50904d5 0x7ec10a82bd051e 0xf3400c8062814b 0x40c840e18a12)) (q (w 0x142407084150462 0x35a000c1ab0802 0x72c14b823100a2 0x6e41298001014a) (w 0x7ec10b817d042a 0x8c402880e881af 0x35c00081fb0396 0x85c12981b902fa)))) (q (q (q (w 0x2ca000c1fb042a 0x15400c8231002a 0xf40218000802b 0xa6a000c01101ca) (w 0x15c4240403d80a2 0x423a811b0882 0x602000c0430022 0x6e402a801180a6)) (q (w 0x62c2c3849c81af 0x39624d81fb045a 0x7cc074c31507a1 0x9bc03f849908a2) (w 0x2dc06e813d0936 0x14c0c080050012 0x85c10a81b900aa 0x127a099c4c703f6))) (q (q (w 0x8dc2508133021e 0x1400480b305de 0x14c02880e50302 0x6e411684c700aa) (w 0x3960fd8215042e 0x39406b80810279 0x131c0fd8215042e 0x131a072c0010086)) (q (w 0x3f2072c0e5007a 0x97c144808100fe 0x4409e82bd00fa 0x410b82f30372) (w 0xa6c07281fb042a 0x7428d40fd80a2 0x3f411880630396 0x85410b82530372))))) (q (q (q (q (w 0x396072800103f6 0x39207ec5b30941 0x140c040e58086 0x14c02a80fb0267) (w 0x85c0dc8001098e 0x146a09ac1fb042a 0x8c403181cb000a 0x5ee00280668273)) (q (w 0x85c10a80a5057a 0x8ac24140a583f6 0x120400285250a12 0x11ec040857900ce) (w 0x4d41298139014a 0x85410b81b90002 0x4e209ac0e503f6 0x85c0dc84c704a6))) (q (q (w 0xf40c8c1fb042a 0x394000813508ea 0x148c0b840018086 0x1494249403d806e) (w 0x41a072c4910912 0x41a09ac09b0282 0x33c196406d80da 0x10e404d81a5820e)) (q (w 0x131c284843b08c2 0x7ec10a82170372 0x85410b84c701ae 0x35e021857103f6) (w 0x4620f4c06d08c1 0x240f4411982ba 0x11c09e8215042e 0x35e00081fb01ae)))) (q (q (q (w 0x94c17980110271 0x7ec10a82170372 0x142411580e48023 0x1f4142844e8273) (w 0x4e40318061003e 0x97c12982890912 0x7ec10a82170372 0x38421d832c8273)) (q (w 0x14e408380f90192 0x4e421c809b05aa 0x7ec10a82170372 0x35c00085710022) (w 0x20424240118086 0x38600084608193 0x464096843f09e1 0x41c07b8169018a))) (q (q (w 0x2dc06880e10a72 0x6e400480510166 0x4f410a821700c6 0x35c0088047003a) (w 0x61bd800103f6 0x11c1e2805b0161 0x131c02980550782 0x62a080008023)) (q (w 0x27e09f809f020d 0xecc1da82550a39 0x1424058c37502aa 0x6e4024817d013e) (w 0x117a059c05500a6 0x3403d40b78002 0x1424118806300c2 0x144275407b87aa))))))) (q (q (q (q (q (q (w 0x3403f8020818b 0x1424118806300c2 0x6e414b81ab07aa 0x85c0be8253042a) (w 0x155a068c1fb0092 0x1424002800900da 0x1b60a380b4800b 0xc3405ac1f1033d)) (q (w 0xcf415683b681af 0x2c61e680b081c3 0x25e04b813f020d 0x4e604d81a506b1) (w 0x4be1c7812f0765 0x118a09ec36f0b15 0x6e40c0415f82be 0x6ba0b4c215042e))) (q (q (w 0x7fc24841a58562 0x12d20f4c4930916 0xa5411541f58b66 0x11b419e84c283ff) (w 0x2109c46b08e6 0x58c08840018152 0x8ae0fd854882c7 0x2da0bbc0ef02ed)) (q (w 0x58e0b1824f823a 0xa2413685b30921 0x392129c1630456 0x3960b182530aea) (w 0x29607280490149 0x294259828903e9 0x24c06a40a58aea 0x35616582b909b6)))) (q (q (q (w 0x36401480e30a29 0xf8403480750196 0x41c00483c507b6 0x3540a080810756) (w 0x72c118805500a6 0xa240fd82170532 0x29415c825104be 0x9dc13c80e50096)) (q (w 0x44014c4730456 0x5f421b849c8023 0x12e0fd831b0622 0x29601480c5098d) (w 0x296052824f08c1 0x292008c01108d1 0xab406a40c58ae6 0x7ec10a825f018a))) (q (q (w 0x4605280110092 0x5aa062c0490149 0xfd401080e3041e 0xf0c1ba809f07a6) (w 0x41c03380090266 0xad40a0808101ee 0x85410b81b900a6 0x4c0288001018a)) (q (w 0x4426381fb045a 0x462398029014a 0x6cc28481c50355 0x16c02382c10b2a) (w 0x14c423840218522 0x118423185750053 0x16e0618172808f 0x1ec04fc08102f5))))) (q (q (q (q (w 0x134c10b81b90356 0x11c00081fb0086 0x1ee0088297052a 0x3ea052c0db0671) (w 0x2c41e981450a2e 0x7ec11680130786 0x10c26981b9013e 0x44023807b098e)) (q (w 0x131c02983dd0002 0x7ec12c404780f6 0x16ac0b6407b808e 0x3440028190813f) (w 0x6ac10880470002 0x4414b82950372 0x7ec023851f00f6 0x240b38106800b))) (q (q (w 0x14c099816900ce 0x6e410881fb0166 0x4415a853f0026 0x131c0fd822d008e) (w 0x1fc2284009800a 0xc400b802300ce 0xdec114820d0096 0x7ec116818b02f2)) (q (w 0xae426d81768023 0x14421780108047 0x9a40fd822d0026 0x1400084c70012) (w 0x151403d81b90422 0x13b2000c0b7008e 0x841164005849a 0x134a004c1fb098e)))) (q (q (q (w 0xc5c173401184be 0xa42314021865e 0xc60ab809e8053 0x8a002c1250009) (w 0x63c215402382ca 0x8540be809c808f 0x147a025c1fb042e 0xc94205407b84be)) (q (w 0x4dc212407f8752 0xee40ef84f4813b 0x16941d3409f8722 0x2ce0bf84848163) (w 0xf1a05bc08b0795 0x48c10c408b8116 0xc3c2b440c386ce 0x32e12680ec818b))) (q (q (w 0xd62008c0490021 0x32a068c1070806 0x30c2ae849906ce 0x35618c85688197) (w 0x2ce06180cb0165 0x11ac065c36f0a6d 0x38e17e845f060a 0x39610a859706b1)) (q (w 0x160a059c0b308dd 0x7c407440f78236 0x405480e281d3 0x3bc09080b881f7) (w 0x3ec00082fd08be 0x14040bd818081f7 0x58c13b821482c7 0x18402a805303f6)))))) (q (q (q (q (q (w 0x4840ae811082cf 0x2ca0b4c45f0243 0x32c24d40b381f6 0x118a07dc2fd060a) (w 0xcfc0d740b38166 0x5ae198839305ee 0x2340b58599074d 0xa4404680730166)) (q (w 0x11bc06284690166 0xe9c008846080e7 0x1ec249401182d6 0x7ec00883430752) (w 0x46186807308de 0x11ac09b856508c1 0x5540b840118022 0x5042b24037806e))) (q (q (w 0xd9c25b84fd0166 0xc0407240118022 0x12ec260804900e7 0x9741b2407b83f6) (w 0xe441d383e9050e 0xae41b3820d00f6 0x5ae12684b480f7 0x1240b583910161)) (q (w 0x1ec1b381fb06fa 0x1ee2308011063a 0x12a058c4e70165 0x18402481af0386) (w 0x12e0598049011a 0x11aa0b5c30103f9 0xe9c19883930096 0x12e1b380b10752)))) (q (q (q (w 0x7ec25780730961 0xdf4025824d0092 0x124072404b86ce 0x4418e804a80e7) (w 0x11aa025c46100f6 0x12c09b80490a16 0x1ee09b850a8097 0xdf412685410911)) (q (w 0x12e025831d06ce 0x1ce18081fb00e5 0x1ca058c26107fd 0x12dc00884bd00f6) (w 0x123c024804b091e 0xc5406540118096 0x4622f80110097 0x12ba039c30705cd))) (q (q (w 0x224033407b8a42 0x6403240cb803e 0x39608e81148033 0x104a04cc30d0131) (w 0xda406a416d8602 0x5c613c850e81ab 0x12a2010c36f0041 0xd9c06241778296)) (q (w 0x47c18e81d4818b 0x46237831f0022 0x68a08fc17905c9 0x144072417b802e) (w 0xbf408f850082ff 0x2208fc0110002 0xa8416440098522 0x38c000418184fa))))) (q (q (q (q (w 0x157424941918022 0x68e02e84b500ba 0x3860d180e108e5 0x68e25d82ff0981) (w 0x403d82ff08d9 0x123203dc01103f6 0x38403d848b05fe 0x68a03dc0110002)) (q (w 0x4070807b0a4a 0x14240ff407b8022 0x5f4053854d045a 0x140410a81790372) (w 0xdec0fd820d0092 0xbe2053c00105fa 0x5f628980e18316 0x118400880a70165))) (q (q (w 0x47a03dc46b00f6 0x1ec197836f0092 0x47e0218166814f 0x5cc06e8527069d) (w 0xe9412f8137010e 0x29c24981e90912 0x417e80b3072a 0xcbc1b782d30022)) (q (w 0x6cc0b1416780f6 0x4c046800900a6 0x7ec148822f0a26 0x2cc0b382d30912) (w 0x47a004c07b014e 0x3a4078844f010a 0x1ec1698009014e 0x11aa004c1910166)))) (q (q (q (w 0x153203dc46d05fe 0x4400082fd01c2 0x64400480e500a2 0x26008800100f6) (w 0x22008c43308e5 0x12da004c1910042 0x216247847f026a 0x504252850b08ed)) (q (w 0x2141be84df0496 0x216004830d09f2 0x182053c09b01a1 0x15403040b380a6) (w 0x386189808481a3 0x129c27c830909dd 0xc2417440e58012 0x3c6197807281d3))) (q (q (w 0x39208fc1ed058d 0x1252042c08501c2 0xc3c004855b0aa2 0x216042800909f2) (w 0x3f2070c1230491 0x11ba072c2890522 0x1742554085810a 0x3f6186801080bb)) (q (w 0xda09ac25f080e 0x1741ba829100ae 0x2bc08340378012 0xcc40d7405d82e6) (w 0xe9c1c983a90132 0xdc402e8137015f 0x740298135006e 0xbcc0338061012e))))))))) (q (q (q (q (q (q (q (q (w 0xa242d9403788c2 0xde01b845e80bb 0x11ca04bc0e5057d 0xafc14482910b3a) (w 0xfac2394097812e 0x4e426c40e582ba 0x3cc21a834f01c6 0xc341ca8453077e)) (q (w 0xd341aa807081e7 0x2bc09b81750206 0x45c18680f306e2 0x1184148800902ba) (w 0xa440d982c103c2 0x74028805301ca 0x2dc179806700c2 0xdc04b825f08c6))) (q (q (w 0xde041845f010a 0x452038c0df00d5 0x2141bd812d00a2 0xc141ac409780c2) (w 0x37e0408494815f 0xa0405380f10935 0xdc4040849901f6 0x25c004803701be)) (q (w 0x21604b80c9010a 0x1062064c2470841 0x3e426882310396 0x20423a40df86b6) (w 0x1192042c097010a 0xdc23440978012 0x3960288118806f 0x26c06480e908ad)))) (q (q (q (w 0x7c00e80df020a 0xa0417680e500c6 0x24c22f846105e6 0x7e0428097006e) (w 0x20417884f302dd 0x118c23080378282 0xcd426a82fa810b 0xd4c26483af02a6)) (q (w 0x212064c29102fa 0xd0200fc01f0242 0x41a042c3310746 0x7a02dc13f00b6) (w 0x6200fc4610082 0x8042d7401980aa 0x22c11783e5039a 0x1ca045c2910466))) (q (q (w 0x8241bf407386de 0x41c07c85be81bf 0x38c010807a81cb 0xadc06f81ae8043) (w 0x37e0b0837102b6 0x38e0fc83570449 0xd92074c0f708c1 0x422078c1af0412)) (q (w 0x402079c14f024e 0xc941d2813701ca 0x28c0b682df0376 0x28e00482d10136) (w 0xf62c984050079 0xf201fc03f0a11 0xf60d982c1001e 0x6ac2d7801b0799))))) (q (q (q (q (w 0x10403380b301a2 0xa4416081b30b26 0x16fc12f807e8167 0x1fe00481b3057e) (w 0xfaa068c0df0939 0xdc405180d102be 0x16fc04e40a3860a 0x8bc00a803300fe)) (q (w 0x97c053803901c6 0xdc400481b3057e 0x11ca00ac09b060a 0x16cc23940338146) (w 0x3a4242407f8512 0xce22f803308e6 0x11cc07f80e908c5 0x20c00a40338066))) (q (q (w 0xfc05b40158522 0x164c0db85af0356 0x7c045848d05a2 0xc1414882c10366) (w 0x117c00a80830a62 0x11a4235803308c6 0xcd40d283bc802b 0x11b40b580ab0b12)) (q (w 0x5cc0a983eb056e 0x89c192830502de 0xe441b883a7026e 0xafa019c08d02b6) (w 0xcc12f808700ba 0xce00a845f08e6 0x16bc27d814501cd 0x15c01e403f801e)))) (q (q (q (w 0xcc046845f0522 0xfa00ac46b002a 0x15c16081b30b26 0x5423440338522) (w 0xdc40c382ea802b 0x37c231403d865e 0x1761488542807f 0x118200ac03d0029)) (q (w 0xae400a403d8212 0x55c2d684e2802b 0x7428440338066 0x7600e85188117) (w 0xa44007c00f0581 0x28e19a834a813b 0x105a052c0a5075d 0x4e116822f0026))) (q (q (w 0x29e1458265057d 0x19410180450705 0x8cc0c7822f00c2 0x80402285c88157) (w 0x1160d9822f00c2 0xfc239800f0165 0x27c078400f88c2 0x138409b83d902a6)) (q (w 0xfe1c8837102b6 0x8cc0f1800d0089 0x3616080ab00ca 0x19c2d7801b008d) (w 0x6e0c68041014e 0x3c15f825f007d 0x34029801a807f 0xb040d980150152)))))) (q (q (q (q (q (w 0x124a006c4d7045a 0x3c01f800d0066 0x130404e80b2801b 0x7c006848d007e) (w 0x34148807e801b 0x3e1ca8028801b 0x4dc1ec81530221 0xdc408e8109023a)) (q (w 0x20c00a800d001e 0x3e0208036801b 0x91c14083710109 0x6e0498408802b) (w 0x109a006c00d08d1 0x341408015099e 0x561018428801b 0xff2014c0f308c5))) (q (q (w 0xc7429d403386d6 0xd8411a4037848a 0x11602c855e807f 0x11e150827b058d) (w 0x139203fc2ab023d 0x91c251408584fa 0x34232409f810a 0x27e0428243013e)) (q (w 0x29e14e82430109 0x119c055c00d012d 0x27e150809e8167 0x11ba053c0a708cd) (w 0x129a04bc0970492 0x2404b8123048e 0x27c0498181014e 0x11ba04bc0a70012)))) (q (q (q (w 0x27e232800d01c2 0x81c11e804d0575 0x27c298846708ca 0x27c0048466813f) (w 0x117c1e5844c814f 0x1f404f81210086 0x90c2c04095812a 0x2540f781af013f)) (q (w 0x2560538243012e 0x8e2042c29d0109 0x8ea04bc2a70126 0x96a04fc09f0a7a) (w 0x74c03080670016 0x2260448560814f 0x26c020814b020d 0x37e1dd846681a3))) (q (q (w 0x1ca05cc0ef0171 0xdc41b24073865e 0x37a070c391040e 0xacc0d740e3861a) (w 0xdcc01e40e5855e 0xf2074c461029e 0x16411b403d82a2 0x1fe03f81ae80b3)) (q (w 0x3c613f827b035d 0x6c2079c1f30a05 0x6da07bc2d104e2 0x81207dc2d10602) (w 0x31c0b941018246 0xa7410540c7819e 0x35e0cb80d6820b 0x172084c575090d))))) (q (q (q (q (w 0x5e4223405d84ea 0x4560f982e28223 0xeca08bc3210175 0x36c29540a5814a) (w 0xe3426280a5025e 0x11c206dc387052a 0x13cc2a6407380e6 0x1cc0c581198b22)) (q (w 0x84c233846505f2 0xbb416982f7066a 0x1ce18383bb0886 0x13ea084c1090921) (w 0x5bc1d080d3036a 0x2f605e838b02e6 0x6600e80190789 0x81c16284cd01e1))) (q (q (w 0x7611f82a503e2 0x11a408fc14907b1 0x760708471003a 0x54c0b7807d0a09) (w 0x7c4123814908c6 0x2ac238811f08d2 0x118c0a9801d08ce 0x49e1cd8462803b)) (q (w 0x11c4004805908cd 0x7600e8465024e 0x112014c3730051 0x2440794045854e) (w 0x35e12180d680b3 0x11c2011c0950045 0xbe40c580090232 0x417e82f7066a)))) (q (q (q (w 0x8c24f409581fa 0x6e409940238012 0x85c033805300aa 0x10c04082f1042a) (w 0xc0c240802303f6 0x40048575097e 0x39a029c09505a6 0x5e40bd4095828e)) (q (w 0x417e850100c6 0x1202031c54d0316 0x8a073c4b9060a 0x39a011c1650aea) (w 0x401180e78aea 0x39a011c0530012 0x602980010012 0x3c084817f00c5))) (q (q (w 0x127c004820d0086 0x8c0f880090aea 0x9441cf40018002 0x71c087400f8712) (w 0xbfc1f940238392 0x184045806680a7 0x22e16d821e80c7 0xb0a063c0c709ed)) (q (w 0x9d40a480bd817a 0x6e42974087810e 0xa440e8801281cf 0xe14125804e8027) (w 0x11841b68129021a 0xc7409580b8809f 0x11942ae84668173 0x48c0ca8385048a))))))) (q (q (q (q (q (q (w 0x34423d40f3809e 0x4042bf84b3095e 0x3cc05c81230186 0x1dc053404f809e) (w 0x52c13a850e80ef 0x10423040a785ae 0x30e13f801a8173 0x346232800108cd)) (q (w 0x6bc049824703c9 0x9ec00d409381a2 0x6ba00dc0d10126 0x25c00d4093820a) (w 0x25c06180d08037 0x44c230401b8036 0x79c20e832a8187 0x14a416180b7036a))) (q (q (w 0x4dc0a6810b0072 0xc1cf82d306ee 0xa4414981210442 0xeb423080830a86) (w 0x11a42388275070e 0x160c23940b78036 0x3a4230811b016e 0x1da05bc4610236)) (q (w 0xd423340d184de 0x119201ac15d0156 0x51c1fb40ab8886 0xe001846081d3) (w 0x120a079c56308c1 0x11a2080c40f000a 0x5c423b41058afe 0x2e408181070136)))) (q (q (q (w 0x159205cc4610286 0x2e424a84750296 0x11c418581eb08c2 0x50c2b740b9818a) (w 0x1cc05c84a50936 0x11c4230830b03d6 0x159c25040b9818a 0x2e408084bb0956)) (q (w 0x1cc0628471081e 0x11a42b1846103d6 0x41409281230616 0x12ac1f684a28173) (w 0x1241fc8496818b 0x118402780c5079e 0xbdc19a840f0ac6 0xd9c1b584710172))) (q (q (w 0xc2c1dd40c58616 0x23406840c5818a 0x12b4251854f0092 0xcc1228471003e) (w 0x158c23080b900e6 0x3142bd82dd0616 0xf3c01984a2803f 0x3142bd80b90a9e)) (q (w 0xc2c2b18461003e 0x17406282dd048a 0x128202ec0b9003e 0x12aa039c30b0866) (w 0x158c23083cf0066 0x174039801f0616 0x2e4062857b0246 0xdb4288401f881e))))) (q (q (q (q (w 0xd7c1b1822280bb 0x2e6063815480e7 0x6740cd80a309b9 0x50c2ac40a38316) (w 0x31e13182be818b 0x346040804100b5 0x1182026c0ff0099 0xde423041018996)) (q (w 0x41e08e8460820b 0x118207fc0ff0259 0xa423041098896 0x17602e84608053) (w 0x17a074c13b01d1 0x9c01583c500aa 0x1e412b8068804f 0x3e41f1802700ea))) (q (q (w 0x25408183f507e2 0x10404081490ada 0x260048470804f 0xae166802f0699) (w 0x6600c803b00c5 0x31a01dc0b902dd 0xa9c1394055851a 0x18e2ba800880bf)) (q (w 0x8c19b8297039d 0x3a42d5806a8047 0x15420281ab0076 0xee1c3808f017e) (w 0x5bc06880d301b1 0x19c03081730016 0x14a005c0410282 0x6aa02ac32701ce)))) (q (q (q (w 0x6d414784790032 0xe7c1c483a1057e 0x9d4041845f0586 0x10c29981ee8033) (w 0x6ba034c35108ca 0xa035c29d0546 0x8ec049407582da 0x6fc02f40798486)) (q (w 0x14b202fc0450312 0xec403c807d0086 0xd1c283803e80f3 0x97c294832505ce) (w 0x1ac03c8473058a 0x12c0c2831508e2 0x90c0f8846500be 0xfe11480e3008a))) (q (q (w 0x11ba025c01d0551 0x6c237405f863e 0x11c03f406b809e 0x97c044844d0122) (w 0x118c0a4845f0a1a 0x60c12381f100d6 0x9c080810880f3 0x244016844d02a2)) (q (w 0x60c01f846700fa 0x9e0358463072a 0x91c02381d7035d 0x143412f8031004e) (w 0x5240f8838700f2 0x9e0c1806b08c6 0x3b4154801d08dd 0x91c035821b01e2)))))) (q (q (q (q (q (w 0x10c414f81ae803b 0x91c0c1801d084e 0xdc4076846e803b 0x11cc0138471001a) (w 0xfc2338247003a 0x406a846e803b 0xfc233801d08ca 0x3d401781a6804f)) (q (w 0x141a78199059e 0x6b40df81c1009e 0x6240f8824d063a 0x4237801f004e) (w 0xfc233801d08ca 0x140888468800b 0x234005401d88ca 0x1423480ef08c6))) (q (q (w 0x2c19081d88017 0x1bc0508053064a 0x2e235817908da 0x10d414680570791) (w 0xb0a013c32d07fe 0x6dc01381b5037a 0x2c014808d01ee 0x1bc03a80cd08be)) (q (w 0x5e423682d100a6 0x74070847308d6 0x11c4002846908ce 0x37c010400b81c6) (w 0x2e238800b05fa 0x8617e80df00f5 0xfec200800f018d 0x3dc0a4817301d6)))) (q (q (q (w 0x39411a4027811a 0x37401d80a308e6 0x5240db8173004e 0x8fc0908463011a) (w 0x117c19283270306 0x1bc03a83f3019a 0x84071846d05a2 0x1423481790016)) (q (w 0x74233820708d6 0xdac12083228017 0x8403a845e8043 0x11ac002846902f2) (w 0x11bc00e801f08da 0x36a005c4670016 0xd5c07e801303a2 0xb8423680cf064e))) (q (q (w 0x26c20d84250816 0x11bc0068471016e 0x11a42358179009e 0x4e00e800b000a) (w 0x3423881490031 0x11a400e80a90016 0x4e0098463000a 0x92c236816d00b9)) (q (w 0x4c237801f063a 0x4e00e846b02f2 0x5c08b401982d2 0x54c06e800700ca) (w 0x2340a4811f081a 0x34238801908c6 0x2c0028469003a 0xc8a003c01308be))))) (q (q (q (q (w 0x4c006c45f0496 0x1c237801d06d6 0x1ec019846e800f 0x32009c2fd0022) (w 0x7c1b5846d0602 0x3600e800708d6 0x3423780c900f5 0x2c00382fd0026)) (q (w 0x160028469003a 0x1600284430039 0xc01b80ff0701 0x117c114821d08d2) (w 0x11ba003c005027a 0x1c1b880b307fa 0x6bc1418058800f 0x1134121809f010a))) (q (q (w 0x2c2005c4630196 0x3ec057805b0376 0x234001807500ee 0x11b4237800b08d2) (w 0x10c23380e3006e 0x117c00384650012 0x11c4002813d08d6 0x83c271400388c6)) (q (w 0x14400b80bb01ba 0x1e046806100ce 0x10c23283710665 0x1a40d740098072) (w 0x2140cf80170326 0x11a412181f10afa 0x141908009000e 0x1e23884630006)))) (q (q (q (w 0xc00380b300bd 0x13c237400388e2 0xe2388003006a 0xf2003c32108bd) (w 0x7dc0154009820a 0x360c680228017 0x117a009c12508bd 0x2a40124019820e)) (q (w 0x860bb8002803b 0xafc147828b010d 0x11a40018275011a 0x9605380028047) (w 0x1040a5825f0ab1 0x8f4002804d043e 0x84232802508d2 0xab423940218006))) (q (q (w 0x97c001814b0a1a 0x9e002804d043e 0x97c28684e908e5 0x13410f80730296) (w 0x9e0028003004e 0x87c020825f0189 0x118c0028003009a 0x11a2013c247004e)) (q (w 0x15fa012c027004a 0x118c1e784690026 0x942328003009e 0x42ae84688027) (w 0x94232802108ce 0x67c0ed800a8003 0x7c412681a903ba 0xf3c0658469089a)))))))) (q (q (q (q (w 0x4c027831d08c6 0x124000846f003e 0xc010802508ca 0xc740798001800a) (w 0x1124232400b88de 0x15b42314013808a 0xb4417a80ad0036 0xbf4003831508d6)) (q (w 0x68423681a90316 0x1406b81f10486 0x4c00b80030016 0x25c0408462800f) (w 0x40614007800e 0x71c00780bc8027 0x9d415f81490586 0x11a4231808d0006))) (q (q (w 0x1e0098007001f 0x4e003806308cd 0x2200dc2470169 0xc1ca80b70032) (w 0x4c232800b0002 0x5640cc801a8013 0x1405b84630046 0x4c2328001072a)) (q (w 0x2c00384670006 0x662008c4730022 0x66003800b0096 0x640d081150039) (w 0x2dc007824703e2 0x142398011061a 0x2c00984650002 0x54098400f8012)))) (q (q (w 0x154202843f0402 0xfd41c382d1001a 0x3c4045400d8182 0x14123857d002e) (w 0x16186801308ca 0x11a4148809d0149 0x342368099000a 0xb403683f7088a)) (q (w 0x2dc231808100e2 0x2c00384670002 0x3c00183870012 0x4c055400188d6) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885730 : (runProg 5 (evenMask 217) (s1885730,get4 s1885730 0) p1885730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885730 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2076 57),Z3557,(R u1 Z9 1)⟩,⟨(R u14 (R u12 Z789 12) 14),Z2367,Z4032,(R u14 (R u12 Z789 12) 14)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2651,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1735 u33 33) u36 36),(R (R Z3101 u123 123) u128 128),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨(R Z164 u36 36),Z2166,Z3666,(R Z164 u36 36)⟩,⟨Z903,(R u79 Z2412 79),Z4078,Z903⟩,⟨(R u91 Z1425 91),(R u120 (R u100 Z2692 100) 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u100 Z1866 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z2252,Z3823,(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4153,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u14 Z1512 14),(R u120 Z2840 120),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u101 Z1937 101),Z3318,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2330,(R u81 Z3984 81),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1188,(R (R Z2565 u58 58) u178 178),Z1188,Z1188⟩,⟨(R u79 Z1589 79),(R u121 Z2933 121),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2011,Z3445,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z2096 121),Z3610,(R u1 Z45 1)⟩,⟨(R u12 Z794 12),Z2382,Z4041,(R u12 Z794 12)⟩,⟨(R (R Z1336 u82 82) u89 89),(R u100 Z2676 100),(R (R Z1336 u82 82) u89 89),(R (R Z1336 u82 82) u89 89)⟩,⟨(R (R Z1763 u66 66) u97 97),(R u57 Z3111 57),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨(R Z270 u5 5),Z2170,Z3691,(R Z270 u5 5)⟩,⟨Z989,Z2416,Z4122,Z989⟩,⟨Z1433,Z2771,Z1433,Z1433⟩,⟨(R u100 Z1870 100),(R Z3208 u128 128),(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩,⟨⟨(R u12 Z475 12),Z2261,Z3866,(R u12 Z475 12)⟩,⟨(R u21 Z1081 21),(R Z2484 u128 128),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u14 Z1516 14),(R (R u120 Z2907 120) u128 128),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u37 Z1961 37),Z3323,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R u14 Z2336 14),(R u81 Z4000 81),(R (R Z644 u5 5) u15 15)⟩,⟨Z1199,(R (R Z2591 u82 82) u113 113),Z1199,Z1199⟩,⟨Z1620,(R u121 Z2974 121),Z1620,Z1620⟩,⟨(R u100 Z2042 100),Z3503,(R u100 Z2042 100),(R u100 Z2042 100)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2135,Z3635,(R u1 Z102 1)⟩,⟨(R u79 Z812 79),Z2388,Z4048,(R u79 Z812 79)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R u100 Z2683 100),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u121 Z3132 121),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨Z404,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3755,Z404⟩,⟨(R (R Z1011 u28 28) u148 148),(R u79 Z2424 79),Z4134,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u21 Z1452 21),(R u120 Z2793 120),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1906 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z512,(R u37 Z2278 37),Z3903,Z512⟩,⟨(R u21 Z1130 21),(R u57 Z2490 57),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u93 93),(R u57 Z2923 57),(R (R (R Z1550 u78 78) u86 86) u93 93),(R (R (R Z1550 u78 78) u86 86) u93 93)⟩,⟨(R u37 Z1972 37),Z3351,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u14 Z690 14),Z2343,(R u81 Z4014 81),(R u14 Z690 14)⟩,⟨(R u120 Z1227 120),(R (R Z2615 u59 59) u179 179),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2978 121),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u120 (R u100 Z2054 100) 120),Z3521,(R u120 (R u100 Z2054 100) 120),(R u120 (R u100 Z2054 100) 120)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3651,(R u12 Z149 12)⟩,⟨Z896,(R Z2406 u15 15),Z4070,Z896⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R u100 Z2687 100),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3168,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z459,(R Z2220 u123 123),Z3816,Z459⟩,⟨(R (R Z1037 u82 82) u83 83),Z2435,Z4146,(R (R Z1037 u82 82) u83 83)⟩,⟨(R u14 Z1503 14),(R (R Z2829 u53 53) u56 56),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u37 Z1910 37),(R (R Z3259 u123 123) u128 128),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R u37 Z2287 37),Z3911,(R u91 (R u79 Z557 79) 91)⟩,⟨(R u21 Z1142 21),Z2551,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R Z1574 u15 15) u27 27),(R u57 Z2927 57),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩,⟨(R u101 Z1987 101),Z3373,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R (R u14 Z697 14) u142 142),(R u14 Z2348 14),Z4024,(R (R u14 Z697 14) u142 142)⟩,⟨(R u57 Z1245 57),(R (R (R Z2644 u83 83) u113 113) u123 123),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1712,(R u121 Z2982 121),Z1712,Z1712⟩,⟨Z2064,Z3545,Z2064,Z2064⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z2080 57),Z3559,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 (R u12 Z790 12) 14),Z2369,Z4033,(R u14 (R u12 Z790 12) 14)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2656,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1749 100),(R Z3102 u123 123),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u100 Z186 100),Z2167,Z3668,(R u100 Z186 100)⟩,⟨Z946,Z2413,Z4114,Z946⟩,⟨(R u91 Z1427 91),(R u100 Z2693 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u100 Z1867 100),(R Z3205 u128 128),(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u100 Z2254 100),Z3824,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u21 Z1077 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4167,(R u21 Z1077 21)⟩,⟨Z1513,(R (R Z2858 u87 87) u117 117),Z1513,Z1513⟩,⟨Z1958,Z3319,Z1958,Z1958⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2332,(R u81 Z3988 81),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1190,(R (R Z2567 u58 58) u178 178),Z1190,Z1190⟩,⟨(R u91 (R u79 Z1598 79) 91),(R u121 Z2940 121),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2020,Z3447,Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u121 Z2102 121),Z3613,(R u1 Z90 1)⟩,⟨(R u12 Z795 12),Z2383,Z4042,(R u12 Z795 12)⟩,⟨(R Z1337 u89 89),(R u120 Z2678 120),(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨Z1765,(R u57 Z3112 57),Z1765,Z1765⟩⟩,⟨⟨Z365,Z2188,Z3694,Z365⟩,⟨Z990,(R u79 Z2417 79),Z4123,Z990⟩,⟨Z1438,(R (R Z2776 u53 53) u56 56),Z1438,Z1438⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3210 u128 128),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u14 Z478 14),(R u100 Z2263 100),Z3868,(R u14 Z478 14)⟩,⟨(R u21 Z1082 21),(R Z2485 u128 128),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u14 Z1519 14),(R u120 Z2908 120),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u37 Z1969 37),Z3325,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u14 Z681 14),Z2340,(R u81 Z4002 81),(R u14 Z681 14)⟩,⟨(R Z1205 u56 56),(R (R Z2592 u82 82) u113 113),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z1627 u28 28) u160 160),(R u121 Z2975 121),(R (R Z1627 u28 28) u160 160),(R (R Z1627 u28 28) u160 160)⟩,⟨(R u120 Z2045 120),Z3506,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3641,(R u1 Z103 1)⟩,⟨(R u79 Z813 79),Z2390,Z4049,(R u79 Z813 79)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u120 Z2684 120),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u100 Z1796 100),(R u121 Z3137 121),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3756,(R u1 Z408 1)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2425,Z4139,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u21 Z1458 21),(R (R Z2804 u86 86) u117 117),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u37 Z1907 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u12 Z516 12),(R u37 Z2281 37),Z3907,(R u12 Z516 12)⟩,⟨(R u21 Z1131 21),Z2541,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1553,(R u57 Z2924 57),Z1553,Z1553⟩,⟨(R u37 Z1974 37),Z3352,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u14 Z691 14),(R u14 Z2344 14),(R u81 Z4016 81),(R u14 Z691 14)⟩,⟨(R u120 Z1228 120),(R (R Z2616 u59 59) u179 179),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2979 121),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨(R u100 Z2055 100),Z3522,(R u100 Z2055 100),(R u100 Z2055 100)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z2160,Z3661,(R u12 Z152 12)⟩,⟨Z898,(R Z2408 u15 15),Z4071,Z898⟩,⟨(R u91 Z1421 91),(R u100 Z2689 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u100 Z1845 100),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z2221 u123 123),Z3817,(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R Z1038 u82 82) u83 83),Z2437,Z4147,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1504,(R (R Z2830 u53 53) u56 56),Z1504,Z1504⟩,⟨(R u37 Z1911 37),(R (R Z3260 u123 123) u128 128),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u12 Z566 12),(R u37 Z2291 37),Z3916,(R u12 Z566 12)⟩,⟨(R u21 Z1144 21),Z2560,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R Z1579 u15 15) u27 27),(R u57 Z2928 57),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u101 Z1995 101),Z3375,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u79 Z770 79),Z2356,Z4025,(R u79 Z770 79)⟩,⟨(R u57 Z1254 57),(R (R Z2645 u83 83) u123 123),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1729,Z3052,Z1729,Z1729⟩,⟨(R u57 Z2067 57),Z3546,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z2086 u33 33),Z3560,(R u1 Z39 1)⟩,⟨(R u14 Z791 14),Z2372,Z4035,(R u14 Z791 14)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2662,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1750 100),(R (R Z3103 u123 123) u128 128),(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z2168,Z3670,(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨(R (R Z957 u17 17) u27 27),Z2414,Z4116,(R (R Z957 u17 17) u27 27)⟩,⟨(R u91 Z1429 91),Z2753,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u100 Z1868 100),(R Z3206 u128 128),(R u100 Z1868 100),(R u100 Z1868 100)⟩⟩,⟨⟨(R u12 Z473 12),(R u100 Z2257 100),Z3825,(R u12 Z473 12)⟩,⟨(R u21 Z1078 21),(R Z2482 u128 128),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u14 Z1514 14),(R u120 Z2898 120),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u37 Z1959 37),Z3321,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u14 Z2333 14),(R u81 Z3996 81),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1193,(R Z2588 u113 113),Z1193,Z1193⟩,⟨Z1606,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123),Z1606,Z1606⟩,⟨Z2026,Z3498,Z2026,Z2026⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2117,Z3632,(R u1 Z92 1)⟩,⟨(R u12 Z796 12),Z2385,Z4043,(R u12 Z796 12)⟩,⟨(R (R Z1338 u82 82) u89 89),(R u120 (R u100 Z2679 100) 120),(R (R Z1338 u82 82) u89 89),(R (R Z1338 u82 82) u89 89)⟩,⟨Z1782,(R u57 Z3117 57),Z1782,Z1782⟩⟩,⟨⟨(R Z375 u136 136),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3697,(R Z375 u136 136)⟩,⟨Z995,(R u79 Z2418 79),Z4125,Z995⟩,⟨(R Z1446 u76 76),(R (R Z2777 u53 53) u56 56),(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R u101 Z1889 101),Z3211,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R (R (R (R Z506 u66 66) u73 73) u76 76) u78 78),(R u100 Z2266 100),(R u81 Z3899 81),(R (R (R (R Z506 u66 66) u73 73) u76 76) u78 78)⟩,⟨(R u21 Z1083 21),(R Z2486 u128 128),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u14 Z1520 14),(R (R u120 Z2910 120) u128 128),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u37 Z1970 37),Z3327,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u14 Z687 14),Z2341,(R u81 Z4004 81),(R u14 Z687 14)⟩,⟨(R Z1206 u56 56),Z2594,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2976 121),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨Z2046,Z3517,Z2046,Z2046⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3644,(R u1 Z104 1)⟩,⟨Z823,Z2394,Z4068,Z823⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R u120 (R u100 Z2685 100) 120),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨(R u100 Z1797 100),Z3158,(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u1 Z415 1),(R Z2217 u123 123),Z3810,(R u1 Z415 1)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u79 Z2427 79),Z4140,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u21 Z1461 21),Z2806,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z1908 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u12 Z521 12),(R u37 Z2284 37),Z3909,(R u12 Z521 12)⟩,⟨(R u21 Z1133 21),Z2547,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1557,(R u57 Z2925 57),Z1557,Z1557⟩,⟨(R Z1983 u167 167),Z3359,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨(R (R u14 Z692 14) u142 142),(R u14 Z2345 14),Z4019,(R (R u14 Z692 14) u142 142)⟩,⟨(R (R Z1229 u86 86) u87 87),(R (R Z2618 u59 59) u179 179),(R (R Z1229 u86 86) u87 87),(R (R Z1229 u86 86) u87 87)⟩,⟨Z1643,(R u121 Z2980 121),Z1643,Z1643⟩,⟨(R u120 (R u100 Z2056 100) 120),Z3524,(R u120 (R u100 Z2056 100) 120),(R u120 (R u100 Z2056 100) 120)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z2164,Z3663,(R u12 Z155 12)⟩,⟨Z899,Z2409,Z4072,Z899⟩,⟨(R u91 Z1422 91),(R u120 (R u100 Z2690 100) 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u100 Z1847 100),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u100 Z1847 100),(R u100 Z1847 100)⟩⟩,⟨⟨(R u12 Z463 12),Z2250,Z3818,(R u12 Z463 12)⟩,⟨(R u21 Z1046 21),Z2439,Z4151,(R u21 Z1046 21)⟩,⟨(R u14 Z1510 14),(R u120 Z2837 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u37 Z1913 37),(R (R Z3262 u123 123) u128 128),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u12 Z570 12),(R u101 Z2307 101),Z3917,(R u12 Z570 12)⟩,⟨Z1182,(R (R Z2562 u58 58) u178 178),Z1182,Z1182⟩,⟨(R u91 (R u79 Z1585 79) 91),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩,⟨(R u101 Z1996 101),Z3427,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z777,Z2358,Z4027,Z777⟩,⟨(R (R Z1256 u17 17) u27 27),Z2647,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨Z1732,(R (R Z3099 u123 123) u128 128),Z1732,Z1732⟩,⟨(R u57 Z2070 57),Z3551,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u121 Z2093 121),Z3608,(R u1 Z44 1)⟩,⟨(R u14 Z793 14),(R Z2377 u78 78),Z4039,(R u14 Z793 14)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2674 120),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1752 100),(R u57 Z3106 57),(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u14 Z258 14),Z2169,Z3690,(R u14 Z258 14)⟩,⟨(R (R Z962 u17 17) u27 27),(R u79 Z2415 79),Z4121,(R (R Z962 u17 17) u27 27)⟩,⟨Z1431,Z2770,Z1431,Z1431⟩,⟨(R u100 Z1869 100),(R Z3207 u128 128),(R u100 Z1869 100),(R u100 Z1869 100)⟩⟩,⟨⟨(R u12 Z474 12),(R u100 Z2260 100),Z3854,(R u12 Z474 12)⟩,⟨(R u21 Z1080 21),Z2483,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1515,(R (R u120 Z2906 120) u128 128),Z1515,Z1515⟩,⟨(R u37 Z1960 37),Z3322,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2335,(R u81 Z3998 81),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1196,(R (R Z2589 u82 82) u113 113),Z1196,Z1196⟩,⟨Z1609,(R u121 Z2973 121),Z1609,Z1609⟩,⟨(R (R Z2034 u36 36) u56 56),Z3500,(R (R Z2034 u36 36) u56 56),(R (R Z2034 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2124,Z3633,(R u1 Z99 1)⟩,⟨Z797,Z2387,Z4047,Z797⟩,⟨(R (R Z1339 u82 82) u89 89),(R u100 Z2681 100),(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨Z1785,(R u57 Z3118 57),Z1785,Z1785⟩⟩,⟨⟨Z396,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3752,Z396⟩,⟨Z1001,Z2420,Z4133,Z1001⟩,⟨(R u21 Z1449 21),(R u120 Z2790 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R (R (R (R Z507 u66 66) u73 73) u76 76) u78 78),(R Z2272 u76 76),Z3901,(R (R (R (R Z507 u66 66) u73 73) u76 76) u78 78)⟩,⟨(R u21 Z1085 21),(R Z2487 u128 128),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1539,(R (R u120 Z2911 120) u128 128),Z1539,Z1539⟩,⟨(R u37 Z1971 37),Z3328,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u14 Z689 14),(R u14 Z2342 14),(R u81 Z4012 81),(R u14 Z689 14)⟩,⟨(R u120 Z1226 120),Z2613,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2977 121),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨(R u100 Z2048 100),Z3519,(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3645,Z141⟩,⟨Z894,Z2399,Z4069,Z894⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),(R u120 Z2686 120),(R (R u91 (R Z1392 u83 83) 91) u123 123),(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩,⟨(R u100 Z1799 100),Z3166,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u1 Z417 1),(R Z2219 u123 123),Z3811,(R u1 Z417 1)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u79 Z2428 79),Z4145,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1500,Z2823,Z1500,Z1500⟩,⟨(R u37 Z1909 37),(R (R Z3258 u123 123) u128 128),(R u37 Z1909 37),(R u37 Z1909 37)⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),(R u37 Z2285 37),Z3910,(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 Z1140 21),Z2548,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1562,(R u57 Z2926 57),Z1562,Z1562⟩,⟨(R u101 Z1986 101),Z3372,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R (R u14 Z693 14) u142 142),(R u14 Z2347 14),Z4023,(R (R u14 Z693 14) u142 142)⟩,⟨(R u57 Z1242 57),(R (R (R Z2642 u83 83) u113 113) u123 123),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1657 u128 128),(R u121 Z2981 121),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 Z2057 120),Z3525,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z2165,Z3665,(R u12 Z158 12)⟩,⟨Z901,Z2411,Z4077,Z901⟩,⟨(R u91 Z1424 91),(R u120 Z2691 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u100 Z1865 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u100 Z2251 100),Z3820,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u21 Z1050 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4152,(R u21 Z1050 21)⟩,⟨Z1511,(R u120 Z2838 120),Z1511,Z1511⟩,⟨(R u101 Z1936 101),Z3317,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z2329,(R u81 Z3982 81),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,⟨Z1187,(R (R Z2563 u58 58) u178 178),Z1187,Z1187⟩,⟨(R u91 Z1586 91),(R u121 Z2931 121),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z1998 101),Z3430,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u14 (R u12 Z788 12) 14),Z2366,Z4031,(R u14 (R u12 Z788 12) 14)⟩,⟨Z1288,Z2649,Z1288,Z1288⟩,⟨(R (R Z1734 u33 33) u36 36),(R (R Z3100 u123 123) u128 128),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u57 Z2074 57),Z3555,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885730 ok1885730)
