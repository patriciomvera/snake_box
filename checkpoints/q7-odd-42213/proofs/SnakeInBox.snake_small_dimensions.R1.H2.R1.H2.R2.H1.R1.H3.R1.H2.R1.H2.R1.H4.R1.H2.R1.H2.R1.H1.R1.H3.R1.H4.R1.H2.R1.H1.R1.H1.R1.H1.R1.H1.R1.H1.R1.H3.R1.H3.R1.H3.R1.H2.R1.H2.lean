import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2693846 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15772418144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 1531270608053633044) (lf 3277083)) (node (lf 11342585993) (lf 11879653521) (lf 1008928926708908190) (lf 3539287)) (node (lf 118208171548823) (lf 17248542897) (lf 9150666052579048063144) (lf 13087408144)) (node (lf 10805829777) (lf 1679437) (lf 2039989) (lf 16912769148))) (node (node (node (lf 4630683653) (lf 16108052592) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 122060220711062) (lf 3244331)) (node (lf 1187857) (lf 11363464594523139899412) (lf 1013431976714698912) (lf 3375461)) (node (lf 1261025489527685128) (lf 680003) (lf 110016382146554406048989228) (lf 116558433779736)) (node (lf 417827) (lf 1695823) (lf 2072701) (lf 116560312827956))) (node (node (lf 4765048839) (lf 4228259887) (lf 68725718556749) (lf 3473719)) (node (lf 46732801122323) (lf 1116994424494424216) (lf 1892455) (lf 3375473)) (node (lf 102815008776339) (lf 1630279) (lf 110620845065368920025317422) (lf 14362591318)) (node (lf 99517145063557) (lf 62128917192783) (lf 1720442135247568958) (lf 15301640259))) (node (node (lf 22541666230281) (lf 26941189333009) (lf 53332690034775) (lf 3162443)) (node (lf 12147925125) (lf 16980091067) (lf 15638257893) (lf 3391869)) (node (lf 7010483411371519295630) (lf 1044949476048404616) (lf 9445818464107210014928) (lf 14362001443)) (node (lf 127005338443943) (lf 16175079633) (lf 3326211) (lf 14227955796)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 1761367) (lf 3326241)) (node (lf 13758505101) (lf 8855234388183685070992) (lf 53332690051153) (lf 3342685)) (node (lf 711652314142883974) (lf 17248493745) (lf 876643) (lf 126453501706256)) (node (lf 1319065) (lf 6241755205) (lf 1876181) (lf 116559507521576))) (node (node (node (lf 13221568645) (lf 16913358972) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 6376087635) (lf 3178801)) (node (lf 7674638247921714299016) (lf 4228177943) (lf 1153045214430625952) (lf 3539301)) (node (lf 101715094446217) (lf 1613893) (lf 139104396091597) (lf 126454038577176)) (node (lf 1351717) (lf 6375989319) (lf 1711436586065559612) (lf 126455917625396))) (node (node (lf 13355786375) (lf 7449600047) (lf 15101305051) (lf 3309885)) (node (lf 46732801122309) (lf 8254890043) (lf 1612345298024710182) (lf 3482023)) (node (lf 14832607387) (lf 12027736546106338197510) (lf 1080995317913796814) (lf 16107421808)) (node (lf 8412526037914533249156) (lf 62128917192721) (lf 17249050849) (lf 1925187))) (node (node (lf 9731907719) (lf 62125695639569) (lf 6510338127) (lf 3342667)) (node (lf 1237015) (lf 1548461) (lf 16712016103) (lf 3506557)) (node (lf 8191210140627843072142) (lf 647245) (lf 9445818464106941382832) (lf 15301640227)) (node (lf 1384489) (lf 5839167571) (lf 3514795) (lf 138552693194836)))) (node (node (node (node (lf 1335443) (lf 16644866148) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 1540282755446358038) (lf 3309863)) (node (lf 87420906365063) (lf 483379) (lf 1585320401457348688) (lf 3440993)) (node (lf 963857191810515078) (lf 1153025970829459632) (lf 1941613) (lf 16644177936)) (node (lf 1843361) (lf 14832771277) (lf 16712016057) (lf 126455112319016))) (node (node (lf 11074183301) (lf 11611185293) (lf 122060556427418) (lf 3391797)) (node (lf 1204243) (lf 170428463366166) (lf 59930162520133) (lf 3457383)) (node (lf 828746454143238280) (lf 11953940561512599404548) (lf 9298226494919463764140) (lf 16644243480)) (node (lf 55528894308389) (lf 14027448463) (lf 16980484317) (lf 16644472884))) (node (node (lf 11208417415) (lf 12819226791) (lf 15101305045) (lf 3178821)) (node (lf 117108257235091) (lf 12819325083) (lf 131407143297191) (lf 3391859)) (node (lf 990895282853200020) (lf 14430036103) (lf 62129856946257) (lf 11275624488)) (node (lf 56628003282983) (lf 132506252353743) (lf 17248952545) (lf 2031683))) (node (node (lf 84122371432581) (lf 11879702673) (lf 123710025195679) (lf 3473749)) (node (lf 47830433718279) (lf 16980091053) (lf 16175145189) (lf 3408255)) (node (lf 158336117121040) (lf 1794253) (lf 1007667) (lf 1925155)) (node (lf 10920688686960707141640) (lf 5839151123) (lf 3178773) (lf 14362173526)))) (node (node (node (node (lf 1409359877) (lf 131956831289446) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 14899929286) (lf 3457321)) (node (lf 96217938911367) (lf 33538661834773) (lf 1585320401323032608) (lf 3539297)) (node (lf 18143619768329) (lf 1153024871049330848) (lf 68727060930637) (lf 10939990040)) (node (lf 15100813457) (lf 13758931085) (lf 8389615675) (lf 16644374568))) (node (node (lf 2617319431) (lf 15906218125) (lf 68725718605909) (lf 3522869)) (node (lf 84672462880915) (lf 12416524441) (lf 1603340847750594596) (lf 3309933)) (node (lf 10671579283) (lf 14295801989) (lf 7584211023) (lf 11275583528)) (node (lf 88255274378863047984037892) (lf 16040845519) (lf 7449862207) (lf 14362001475))) (node (node (lf 1122313) (lf 16040583343) (lf 14832804045) (lf 3211591)) (node (lf 12147957909) (lf 68723570810925) (lf 127558852591782) (lf 3449251)) (node (lf 105014032031895) (lf 14027366537) (lf 1657386792662171696) (lf 1335363)) (node (lf 6912598055) (lf 14027432081) (lf 3195139) (lf 117661971955796))) (node (node (lf 10268778629) (lf 97318390276241) (lf 122610245099679) (lf 3408215)) (node (lf 10256777027746147745798) (lf 12819325087) (lf 16712081641) (lf 3539327)) (node (lf 15100813471) (lf 1925327) (lf 1666398938913718322) (lf 16107462768)) (node (lf 1333091880732491784) (lf 46734814781461) (lf 3424537) (lf 138552827412566))))) (node (node (node (node (node (lf 1106053) (lf 131956428636256) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 1531274456545656852) (lf 3211553)) (node (lf 11342651529) (lf 16174686377) (lf 1008928926440472734) (lf 3440987)) (node (lf 118207768879239) (lf 12685090993) (lf 1925227) (lf 116557896908816)) (node (lf 123705863954577) (lf 5436448837) (lf 2072805) (lf 98967321215016))) (node (node (node (lf 4630814725) (lf 2031723) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 1794139) (lf 3260715)) (node (lf 97316511015049) (lf 1387141674136010772) (lf 1153045214564941984) (lf 3391845)) (node (lf 1261025489527668744) (lf 811075) (lf 110016824881924623630434348) (lf 117657945423896)) (node (lf 811043) (lf 5436465223) (lf 68726792364093) (lf 117659824472116))) (node (node (lf 9597689991) (lf 7449485359) (lf 12839366271999406669900) (lf 3506487)) (node (lf 29138736029701) (lf 1531963) (lf 61029808136231) (lf 3408241)) (node (lf 12684845205) (lf 56630687948871) (lf 132507192058063) (lf 15033679968)) (node (lf 99517413499013) (lf 62127843434513) (lf 210014103650366) (lf 15302418532))) (node (node (lf 9739988966106397196292) (lf 62125695688745) (lf 6510338139) (lf 3195211)) (node (lf 14295408773) (lf 16980091067) (lf 136905372803303) (lf 3416479)) (node (lf 8191075032088930599054) (lf 127556637982856) (lf 9445818464107210014896) (lf 14362632278)) (node (lf 127004935774343) (lf 15101206673) (lf 3350935) (lf 15772319828)))) (node (node (node (node (lf 1204359) (lf 15301697636) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 52232641470535) (lf 3178789)) (node (lf 13758472325) (lf 434227) (lf 53332690051105) (lf 3318163)) (node (lf 963857191877664914) (lf 17248493729) (lf 1007723) (lf 9664552976)) (node (lf 15100813465) (lf 7315497029) (lf 1876149) (lf 117659019165736))) (node (node (node (lf 10000375941) (lf 16644964464) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 104576584825608357357961242) (lf 3211569)) (node (lf 7674638256168252850316) (lf 170428463464486) (lf 6913040483) (lf 3359079)) (node (lf 6789122479188201341064) (lf 55531042086981) (lf 139104396091565) (lf 10201423896)) (node (lf 29140078370853) (lf 7449731143) (lf 14020088513050138345532) (lf 12080472116))) (node (node (lf 10134610055) (lf 11879702695) (lf 14832853205) (lf 3326269)) (node (lf 10182836929063844724740) (lf 4228341787) (lf 1612349146650951718) (lf 3506545)) (node (lf 14832607381) (lf 14430101703) (lf 1080995317913600174) (lf 2031774)) (node (lf 8412526040113556504708) (lf 15101206735) (lf 141303956250849) (lf 1597547))) (node (node (lf 92919001325703) (lf 11215841098488869093392) (lf 6376087639) (lf 3375445)) (node (lf 1677910035) (lf 16980091053) (lf 136904835915945) (lf 3539325)) (node (lf 1318945) (lf 12175328519692063703106) (lf 9445818463007429755056) (lf 15302156388)) (node (lf 26940786663461) (lf 6107603027) (lf 3547567) (lf 123159664394326)))) (node (node (node (node (lf 1597587) (lf 138553766936676) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 1540278906820018198) (lf 3375401)) (node (lf 113809185431687) (lf 417811) (lf 1585320401457348640) (lf 3473761)) (node (lf 1253401) (lf 1153025970829459616) (lf 68727060930661) (lf 138548129792016)) (node (lf 10805780625) (lf 15906513101) (lf 140754200363192) (lf 11275165736))) (node (node (lf 13221666949) (lf 15906218149) (lf 1810525) (lf 3424565)) (node (lf 1543675923) (lf 12416622761) (lf 55531981545509) (lf 3506535)) (node (lf 828750302635278472) (lf 14295867589) (lf 1957999) (lf 138548666662936)) (node (lf 55528088969221) (lf 14966972615) (lf 1153060608667254972) (lf 138550545711156))) (node (node (lf 13355901063) (lf 11745419407) (lf 139103322218701) (lf 3227973)) (node (lf 12147925139) (lf 104466222637210) (lf 130857454854342) (lf 3506547)) (node (lf 990895282853200012) (lf 15503777927) (lf 62129856946225) (lf 12080021539)) (node (lf 2751782919) (lf 123709085573265) (lf 1157563659344281824) (lf 2031811))) (node (node (lf 92918464454789) (lf 16174686383) (lf 123710025162959) (lf 3490133)) (node (lf 5838675991) (lf 1564735) (lf 16712016101) (lf 3441023)) (node (lf 10805829785) (lf 1925325) (lf 811091) (lf 1335403)) (node (lf 1333091880732508196) (lf 6107586579) (lf 3211543) (lf 15772336214)))) (node (node (node (node (lf 2483101701) (lf 16644882534) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 122060220711062) (lf 3522857)) (node (lf 113810124955783) (lf 1387141674136125476) (lf 141302345490653) (lf 3228003)) (node (lf 18143619751945) (lf 1597507) (lf 68727060930605) (lf 92369177608216)) (node (lf 1335331) (lf 15906611405) (lf 1007707) (lf 138549740404776))) (node (node (lf 4764803079) (lf 8707709976289488437388) (lf 53332555767885) (lf 3359031)) (node (lf 1220629) (lf 16711622825) (lf 1603336999258325028) (lf 3211631)) (node (lf 12550660251) (lf 15369543813) (lf 7584210991) (lf 12080889908)) (node (lf 99517413531813) (lf 14966972559) (lf 210014909087838) (lf 14362894422))) (node (node (lf 13745036271623) (lf 16040452239) (lf 16980353229) (lf 3227975)) (node (lf 14295441557) (lf 1423171021246464044) (lf 1071984270166769830) (lf 3187075)) (node (lf 122606218076311) (lf 15637979273) (lf 13577312605488510795824) (lf 1597603)) (node (lf 6912532487) (lf 132506252353741) (lf 3227907) (lf 123159530176596))) (node (node (lf 11342520453) (lf 132503030833321) (lf 122609976598687) (lf 3424599)) (node (lf 87421443301523) (lf 12819226783) (lf 136905372803241) (lf 9663963152)) (node (lf 88521357598865) (lf 1794243) (lf 2072825) (lf 2031651)) (node (lf 101716705222823) (lf 51132995510293) (lf 3473689) (lf 125359358771296))))) (node (node (node (node (node (lf 1204357) (lf 16644833376) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 121510330671253) (lf 3244321)) (node (lf 9731940485) (lf 132503030800529) (lf 1004422578034032798) (lf 3490139)) (node (lf 118208171532435) (lf 17248526521) (lf 893035) (lf 117657408552976)) (node (lf 15100813471) (lf 6241787981) (lf 2072789) (lf 11274838056))) (node (node (node (lf 10000343173) (lf 2031851) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 6376104027) (lf 3309867)) (node (lf 6493974569610265067656) (lf 846777897163456660) (lf 9445746397716005126304) (lf 3424613)) (node (lf 84122774184073) (lf 1614019) (lf 110016824868412175078228012) (lf 123155503644696)) (node (lf 1351843) (lf 6376005711) (lf 1711436586065690716) (lf 123157382692916))) (node (node (lf 10134560903) (lf 4228243495) (lf 123709890978005) (lf 3522871)) (node (lf 46730922074117) (lf 4228358203) (lf 1612349146651181126) (lf 3441009)) (node (lf 14832328853) (lf 56630687883271) (lf 132507192058031) (lf 15302115428)) (node (lf 6641602578041397330052) (lf 62128917192781) (lf 17249050873) (lf 15435874371))) (node (node (lf 84122371432583) (lf 26941055115281) (lf 53332690001999) (lf 3244363)) (node (lf 14295670933) (lf 12685058221) (lf 16175145191) (lf 3441021)) (node (lf 8191210140627843104918) (lf 127557309087880) (lf 8892402629997261095088) (lf 15033172003)) (node (lf 783718705347707014) (lf 16174948497) (lf 3416479) (lf 131955623329876)))) (node (node (node (node (lf 1335431) (lf 15772450916) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 52232641470487) (lf 3227941)) (node (lf 13758734477) (lf 3959857203) (lf 53332689952801) (lf 3375457)) (node (lf 963853893275631750) (lf 17248428193) (lf 1941739) (lf 15771762704)) (node (lf 1319057) (lf 7315628109) (lf 1745077) (lf 123156577386536))) (node (node (node (lf 11074117765) (lf 138554572243056) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 14967087323) (lf 3326257)) (node (lf 7674638256168252850312) (lf 170428463464470) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 720660063086346376) (lf 55531042021381) (lf 132507057627309) (lf 15771828248)) (node (lf 55528357437477) (lf 14966989007) (lf 14020088513050138345532) (lf 15772057652))) (node (node (lf 11208351879) (lf 12819243183) (lf 16980353243) (lf 3350935)) (node (lf 10268876947) (lf 8254906427) (lf 13208364209366475784230) (lf 3539313)) (node (lf 846764701211852940) (lf 15503843527) (lf 1076488969238724782) (lf 16912728188)) (node (lf 1368103) (lf 16174948559) (lf 17249018097) (lf 16107044931))) (node (node (lf 10268778631) (lf 11216124826914795126800) (lf 6376054863) (lf 3391829)) (node (lf 47830433718291) (lf 2072765) (lf 15638257833) (lf 3359103)) (node (lf 53328528744465) (lf 1695949) (lf 1007715) (lf 15435874339)) (node (lf 22542605918217) (lf 5704933395) (lf 3383707) (lf 125358687682646)))) (node (node (node (node (lf 873787397950718084) (lf 15435915366) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 1540282755446259734) (lf 3408169)) (node (lf 96217938927759) (lf 1482805) (lf 12986944728738600452128) (lf 3490145)) (node (lf 18143619768341) (lf 1153025970829394080) (lf 62129722662989) (lf 10604445720)) (node (lf 123705863905425) (lf 14832738501) (lf 1024123) (lf 15771959336))) (node (node (lf 13221798021) (lf 12684992653) (lf 53332555817045) (lf 3473717)) (node (lf 10134659219) (lf 12416622745) (lf 59930162274341) (lf 3539303)) (node (lf 828750302635262088) (lf 15369609413) (lf 7584211047) (lf 1294371)) (node (lf 55528894341157) (lf 16040714439) (lf 8255299679) (lf 14227767363))) (node (node (lf 13356032135) (lf 16040452263) (lf 15101305037) (lf 3293509)) (node (lf 14295408787) (lf 1548349) (lf 130857454854310) (lf 3539315)) (node (lf 990895282853150860) (lf 127008023109831) (lf 62129856716849) (lf 12080930868)) (node (lf 6912548903) (lf 15101206733) (lf 3162371) (lf 16912449603))) (node (node (lf 9731907717) (lf 132503030849681) (lf 123710025162911) (lf 3539285)) (node (lf 5838659603) (lf 516155) (lf 136904835899561) (lf 3473791)) (node (lf 10805829777) (lf 1695939) (lf 811059) (lf 1925283)) (node (lf 1333088032240467976) (lf 1744981) (lf 3375385) (lf 131955757547606)))) (node (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14899929238) (lf 3162411)) (node (lf 113811198828687) (lf 1387141674136125460) (lf 141302345490641) (lf 3309923)) (node (lf 1261025489527685140) (lf 565315) (lf 68726792429645) (lf 98966247473176)) (node (lf 303139) (lf 14832738445) (lf 1007675) (lf 12080144436))) (node (node (lf 2617434119) (lf 1433647) (lf 68725987057749) (lf 3408183)) (node (lf 29138736029715) (lf 16711622809) (lf 1603340847750348836) (lf 3285391)) (node (lf 14698143899) (lf 117111747289221) (lf 7449927759) (lf 1597598)) (node (lf 95119098552453) (lf 16040714383) (lf 210014909087806) (lf 15033172035))) (node (node (lf 22541666164743) (lf 8781505959783715618958) (lf 9298167940976811344076) (lf 3293511)) (node (lf 99516071190661) (lf 1423205656064114732) (lf 132506789404901) (lf 3219847)) (node (lf 105014032031887) (lf 127557309087940) (lf 1657386792661942320) (lf 14227767331)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 3252619) (lf 125358553464916))) (node (node (lf 92919001391241) (lf 11879686289) (lf 1008928926708973774) (lf 3473751)) (node (lf 118207768879251) (lf 12819308721) (lf 16175145129) (lf 10939924496)) (node (lf 10805829785) (lf 1925339) (lf 2040037) (lf 2031779)) (node (lf 97318121824393) (lf 1531274456545771588) (lf 3490073) (lf 126458870415456))))) (node (node (node (node (node (lf 1335429) (lf 138553498501216) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 120960574849172) (lf 3293473)) (node (lf 11611021453) (lf 16174686353) (lf 1843297) (lf 3178845)) (node (lf 118208171532423) (lf 17248526513) (lf 909419) (lf 125353990062096)) (node (lf 10805780625) (lf 7315529805) (lf 2072757) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 16912449643) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 6241869907) (lf 3326251)) (node (lf 7674566190327676371080) (lf 4228276263) (lf 1153045214564843680) (lf 3457381)) (node (lf 101715094462613) (lf 1630403) (lf 132507057823949) (lf 125354526933016)) (node (lf 1368227) (lf 7449747535) (lf 1711436586065690684) (lf 125356405981236))) (node (node (lf 11208302727) (lf 7449468967) (lf 139103322218715) (lf 3178813)) (node (lf 46732801155093) (lf 4094124083) (lf 1612349146651181094) (lf 3457393)) (node (lf 12684845197) (lf 12027664488512300269574) (lf 132507191861423) (lf 15436333158)) (node (lf 8412490009117514285188) (lf 53331750395921) (lf 17249050865) (lf 15436636262))) (node (node (lf 92918464454791) (lf 62125695672361) (lf 6510338135) (lf 3293515)) (node (lf 7822230218758660702340) (lf 1548469) (lf 132506789404841) (lf 3473789)) (node (lf 8191210140627843104910) (lf 127557309071496) (lf 9445818464107209818288) (lf 15033720928)) (node (lf 1035923583015338118) (lf 8855446076609906966672) (lf 3449251) (lf 16644735060)))) (node (node (node (node (lf 1597575) (lf 131956697071716) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 1540282755446358086) (lf 3211559)) (node (lf 918828891648401540) (lf 3557187603) (lf 53332555735073) (lf 3408225)) (node (lf 963857191877664902) (lf 855787295642878112) (lf 1958123) (lf 131951059927056)) (node (lf 15100813457) (lf 14027432133) (lf 17249018041) (lf 125355600674856))) (node (node (node (lf 13221601413) (lf 16913465468) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 14967070875) (lf 3375413)) (node (lf 7674638256168252833928) (lf 170427658059798) (lf 1876069) (lf 3424615)) (node (lf 828750302635278484) (lf 11953868503918561476612) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 29139809902597) (lf 16040730831) (lf 1711436585126035516) (lf 131953475846196))) (node (node (lf 13355835527) (lf 16040468655) (lf 123709890928845) (lf 3547567)) (node (lf 99516071190675) (lf 12819341499) (lf 128108608413863) (lf 3359091)) (node (lf 990879889287708812) (lf 15503909063) (lf 1974385) (lf 11274616867)) (node (lf 3154452519) (lf 14027448465) (lf 17249018081) (lf 16107724912))) (node (node (lf 11342520455) (lf 11879702697) (lf 123710025195735) (lf 3424597)) (node (lf 1677910023) (lf 12685058221) (lf 136905372803301) (lf 3383707)) (node (lf 158331889188880) (lf 1679555) (lf 1007699) (lf 15436374118)) (node (lf 26940786663433) (lf 6107619411) (lf 3178761) (lf 126458199326806)))) (node (node (node (node (lf 1089541) (lf 15772467302) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 122609976533143) (lf 3424553)) (node (lf 113810124972175) (lf 33538661834789) (lf 1585320401457250336) (lf 3514795)) (node (lf 13745439023113) (lf 1153025970560958624) (lf 62129722662957) (lf 10200834072)) (node (lf 15100813465) (lf 15906480325) (lf 8389615707) (lf 131952670539816))) (node (node (lf 1543577607) (lf 15906349229) (lf 68725987057755) (lf 3506485)) (node (lf 10403111059) (lf 16711622837) (lf 1603340847750594628) (lf 3178861)) (node (lf 155035032051730) (lf 15369674949) (lf 62129856897071) (lf 1335454)) (node (lf 55528894275589) (lf 13893165199) (lf 8255168575) (lf 14228676692))) (node (node (lf 7305658333200028598407) (lf 12819226767) (lf 16980386013) (lf 3342661)) (node (lf 10268876933) (lf 68723570860085) (lf 1071984270166769830) (lf 3252619)) (node (lf 88521357582479) (lf 127008023044231) (lf 1657386792662171728) (lf 1597475)) (node (lf 56627600613383) (lf 16174948557) (lf 3187075) (lf 16913031292))) (node (node (lf 92919001325701) (lf 11879686313) (lf 123710025097375) (lf 3359063)) (node (lf 5838659591) (lf 516143) (lf 15638241449) (lf 3506559)) (node (lf 1319071) (lf 1794255) (lf 679987) (lf 16107044899)) (node (lf 1333091880732508168) (lf 51132995625029) (lf 3408153) (lf 16644751446)))) (node (node (node (node (lf 2483200005) (lf 16107044971) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 14430027926) (lf 3195179)) (node (lf 927837190414786694) (lf 1387137825643986964) (lf 1153045214564942032) (lf 3342691)) (node (lf 1261021641035644936) (lf 581699) (lf 68726792429613) (lf 13087473688)) (node (lf 319523) (lf 15906480269) (lf 8255135803) (lf 13087703092))) (node (node (lf 4764917767) (lf 3288719399) (lf 68725987057741) (lf 3424567)) (node (lf 46730922074131) (lf 136901614182553) (lf 1062977070777794724) (lf 3342703)) (node (lf 14698111123) (lf 8412670172895966150788) (lf 7449927727) (lf 14228373588)) (node (lf 125905692598437) (lf 1712209) (lf 210014908956734) (lf 15033983072))) (node (node (lf 22541666164741) (lf 1450033) (lf 1826911) (lf 3342663)) (node (lf 117108257235077) (lf 1548475) (lf 136904835916005) (lf 3375485)) (node (lf 122606218076303) (lf 114362498449544) (lf 1657386792527724592) (lf 14228414548)) (node (lf 96218610196615) (lf 132505178579089) (lf 3293443) (lf 126458065109076))) (node (node (lf 10268844169) (lf 16174686381) (lf 1008928926708973726) (lf 3490135)) (node (lf 87421443301511) (lf 17248542905) (lf 16712016041) (lf 98965710602256)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 2040021) (lf 16912449571)) (node (lf 101716168335497) (lf 1531274456545771540) (lf 3522841) (lf 15033262176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11961a18465081d 0x17e62fc86d90d21 0x31c21e811d0926 0x3840e082a48d23) (w 0x20ce2ca85be9063 0x16fa41ac3e90821 0x1b8c35148378ade 0x23a41dc6c31073)) (q (w 0x31c14e43998732 0x1bbc33b483d8516 0x2106377863a907f 0xa2c08e82ad0bea) (w 0x1b82422c0c71087 0x212634788478dc6 0x2136249884b8b4a 0xaaa427c51d087e))) (q (q (w 0x6e410682f7039e 0x175c2ee860b0c42 0x214600085d50bb6 0x16f212dc25b013d) (w 0x20fc2fa48538a6a 0x16fc2b882ac90ab 0x179c2f486f30c86 0xdfa42bc67b0cfe)) (q (w 0x104242cc47708e2 0xa2c156485b8aee 0x217e1f483fe90bb 0x1b7c430c6ef0dd9) (w 0x4e4069814c90c7 0x3ec07f801490cb 0x11cc1a5841a90cf 0x21ae42386c290d3)))) (q (q (q (w 0x20ba436c5570b4a 0x21c62c0886f8b0e 0x21ce2e285cf100d 0x86a43ac17f0265) (w 0x4ca43bc2f905f6 0x1bbc335487982fa 0x6143a5487b8cee 0xaf42c9487d900a)) (q (w 0x220636e866290ff 0x220e15e82b90f31 0x22160cb817d0e85 0x1bb4443c6ef0d19) (w 0x802445c4971113 0x15e2446c2770376 0x18ca367c5ed0d9e 0x1b2433e488f8db2))) (q (q (w 0x13fc2c948918d62 0x2256371866c9127 0x221c33b48978d1e 0x1a5244cc40f110f) (w 0x18c414f46958d2e 0xd3c20f489b8bca 0x1c6c15d8730913b 0x16542dd489f9106)) (q (w 0x228e00c829e9143 0xa7a452c6d90cdd 0x229e33985e90c6e 0x16ea454c4750839) (w 0x16542de48ab8ade 0x22be1a8841a915b 0x582458c1890265 0x13e42c948b382e6))))) (q (q (q (q (w 0x5cc06c873a916b 0x3e62f980f8916f 0x101a2f9c2770435 0xa0c18c48b98666) (w 0x22f60b981629177 0xa7a45fc63b0555 0x1bbc36048c18516 0x1eca462c6ab1187)) (q (w 0x1f9a463c5810af6 0x1b0a464c57b0b0a 0x1a2c33348cb8dc6 0x2336106836b0c4a) (w 0x233e2c3857b0f61 0xa92468c3510029 0x178c31348d38376 0x15d425d4627841a))) (q (q (w 0x235e29a85c291ab 0x23661b1838f06c9 0x18c246dc22b0435 0x22dc09848dd8dc6) (w 0x1f4c00a48b78266 0x14a42d947d38efa 0x1a5c31b452988b6 0x229c20048df8ce6)) (q (w 0x1a9c364867091c3 0x107a471c4bb0802 0x35420348e586a2 0x21b2473c33308b2) (w 0x23a62ca85130a6a 0x1cca475c6970ce5 0xc9c46848ed887a 0x23be0cb87ea91a3)))) (q (q (q (w 0x23c60d281a7040d 0x1a84479c6ef0d55 0x23de2cd85be91eb 0x83247cc0cd0029) (w 0x33409646258c4a 0x1bb646186ec91f7 0x23f62e188c38aba 0x82247fc6ed0b79)) (q (w 0x10c2480c4ed03c6 0x36409a413f827e 0x1cf400a49038312 0x40c07e873d8e6e) (w 0x219c3a049058202 0x219e48287630f76 0x241e0c482ed0631 0x1b92447c88f0dc9))) (q (q (w 0x223c2d449098db2 0x243622c88b89217 0x4b247cc0d711f1 0x16542d4490f80fe) (w 0x173428987e49223 0x16a42d3843d0fba 0x944125830e9227 0x4d248ac2d50312)) (q (w 0x10bc23e491781ae 0x5a40b083b3085f 0x246e233840e9233 0x1aea48ec5ed0cee) (w 0x1aee2a0836b1102 0x1bcc440c6d90cf5 0x1b6431f491f881e 0x16fc155863f8de6)))))) (q (q (q (q (q (w 0x248e36b85da9243 0x185a492c0010c42 0x7cc30bc6c50db2 0x44918664924f) (w 0x212c248492386d6 0x179437085a89097 0x212642485a89253 0x1992495c28b0535)) (q (w 0x2474335492d8dae 0x24be2268430923b 0x10c245fc5ed117d 0x4f44974931827a) (w 0x24ce2ba82aa925f 0x86a49ac28b0555 0x12ea171c2e305e2 0x22242df42f18362))) (q (q (w 0x17862f185e0926f 0x1a8c1fe8573096d 0x12422f1c5e50cda 0x1b7a351c6f70d2a) (w 0x15442dd4939907e 0x1b7c37984910b4a 0x19ec2f685e70d1a 0x19fa49dc40f0cee)) (q (w 0x24fe321893d8d2e 0x1c8a4a0c1b103e5 0x16542d24943869e 0x251e0bb8714928b) (w 0xff414c84b10af1 0x16542d485a507fe 0x15f43998727087a 0x17b436f866b0af6)))) (q (q (q (w 0x19e42f286d10cee 0xfa41a08467081e 0x1c72258c57f0e42 0x12f2258c4b10b02) (w 0x12c44a149498362 0x226644c84928963 0x24d24a1c3e9081d 0x252e36f85ed0c76)) (q (w 0x15824a6c8490925 0x14c44a7c569045e 0x7ec0f249518ac2 0x24fc15741fb8496) (w 0x3cc1458415127f 0x17fa4a9c34108ce 0x158c3f245ff8bd6 0x1b942d385110a26))) (q (q (w 0xb5414d86330bce 0xa2c39f8177062a 0x69c0f282510496 0xaec3c481b10b2a) (w 0x15fc2be87a10fba 0x134426780550b02 0xc5c174887692ab 0xc4a4abc1770632)) (q (w 0x9dc10d887705be 0x78439f817712ae 0x1f624acc7e3034e 0x92c0f2495b869e) (w 0x257e02a81a712bb 0x1cfa4b0c3c9092d 0x257c3f181a712ae 0x25564aa857f12b2))))) (q (q (q (q (w 0x256615d84cf0b25 0x100c4afc8a50dc9 0x15bc1ff49638b4a 0x17a437286730b52) (w 0x259631986370bce 0x1884106834f0fe1 0x3bc00085db0bba 0x8c4a582af05ee)) (q (w 0xa7c16c82d7033a 0x15dc1f483ed053a 0x19bc20183ff063a 0x17b42f3863b0c66) (w 0x252e06386df0dca 0x176e2ee85db0001 0x15dc2f3866f07fd 0x25942d4829d0dca))) (q (q (w 0x69c4ae85628bbb 0x246c3f6495d80aa 0x144428981a9097e 0x1b9431b85a5053e) (w 0x17b42f385e90cee 0xffc335866f0ce6 0x1fb2337c595087a 0x25a628989678afa)) (q (w 0xa7c4b3c1b112cd 0x169437285e70c66 0x10f433783e912d2 0x24741ff466f8b2a) (w 0x19bc3fa491d87d2 0x100c288832912ba 0x17a437286730b4a 0xa7c31986370bce)))) (q (q (q (w 0x133c1a7828b12ce 0x16541a0891d09a2 0x15dc1ff45e7887a 0x31c4ac85e68c67) (w 0x1e2a2f3c9550962 0x31c48e85e7069e 0x25544ac843d0682 0xe4c29845e78962)) (q (w 0x7d2337c5630ad2 0x124c2d2811b096a 0x19ac34686df07fa 0x246c33b85ed0c26) (w 0x1e8c1f48467123a 0x1e0c3d3834f0b2a 0x7341a085810afa 0x1840904673887a))) (q (q (w 0x259e233874092bb 0x25544ac85e70ce5 0x189c35f45e78962 0x25561c585a48ce7) (w 0x191230dc5eb0c35 0x17343d746458bd6 0x16f24acc7a70a26 0x97c2a9830f05e6)) (q (w 0x25ae09d815292d3 0x18e2460c0c71181 0x249410645eb8bd6 0x15c44b2829c924b) (w 0x1886310820c92cb 0x25b62d2895f07fd 0x1b7c1ff856f0b49 0x19941b5496f8cd6))))))) (q (q (q (q (q (q (w 0x25c62b785a88ccb 0x179433686e107fa 0x19b636486c68bcb 0x1a4e24c855f0d26) (w 0x18c631886e30bed 0xa7a363c8390c29 0x2140aa4973818e 0x25de44a85f692eb)) (q (w 0x175400049798802 0x4e40b245d58bae 0x231c0d888128baf 0x20fc317497b8afa) (w 0x3cc460841312fb 0x1b2430c497f87d2 0x26061f4891a8c33 0xa2c4c1c93f0825))) (q (q (w 0x1fe41f488c701e6 0xd3c25881cd0682 0x10f4063891c930b 0x144c4a585a4930f) (w 0x1fb42e687f50b2a 0x160421e81cd0f46 0x25642d2494b8afa 0x1b7c32182af0ae2)) (q (w 0x19dc33f85ed0bd2 0xfa44c380f30826 0xd042c0857d1296 0x4722f4c43d039a) (w 0x25ca4a5c3ff12ee 0x179a4c3c19d0342 0x12c41a789850bd2 0x17a60bb87408bcf)))) (q (q (q (w 0xc3a4c2c0ef0241 0x119c44c49898302 0x7ee0d381fa9317 0xaba2f3c57b0bcd) (w 0x15dc157498d8516 0x15dc209498f8826 0x18ec33b898e9323 0x264e0618122931f)) (q (w 0x1e8425881cd12a5 0x7d2258c5e70b02 0x18ec15749538362 0x12c44ad45ed8bda) (w 0x2462258c57f0bce 0xaac15782f301d2 0x256e09c81508bcf 0x16a24cac0870155))) (q (q (w 0x16542d549978ae2 0x266603880a68b57 0x184a4cdc1730e99 0x5424cec63b0dde) (w 0x24643a6499f827a 0x94c128898301d2 0xd040d381cd03ca 0x26863fc828b00aa)) (q (w 0x133c4d082bf0b25 0xfa446384b1090e 0x15ec2bf87e90ff2 0xd3c2bd84b11336) (w 0x4bc07482ae9343 0x19fc34b864311f2 0xd3c3fc89811336 0x1fa414589a10b1e))))) (q (q (q (q (w 0x734463857b0afe 0x1541938341034e 0x5cc09749a18962 0x4ba4d2c8f91347) (w 0x24744c580bb02d6 0xd040e6898301d2 0x163c1f4843d0516 0x1bbc3098952934f)) (q (w 0xabc03b863b0f16 0x4d4074886700b2 0x1d0447c8173134a 0x69c0e689a70fda) (w 0x26842588055064e 0x18ee145858f0afa 0x94c43c808303c9 0x18f44c785e701d2))) (q (q (w 0x1b8436f86e30dde 0x1541a081a7039a 0x7f409a45e782fa 0x245418781e511f2) (w 0x5f42f3891305aa 0x734490873f05e6 0x121c02a8327034e 0x1654145858f0afa)) (q (w 0x18ec2bf87d908ce 0x26920fec9a10962 0xd3c0fe45e78202 0x18ee28985a483fb) (w 0x19ca47cc17302d1 0x9242bc85410346 0x154416b8299074e 0x16ec41985050452)))) (q (q (q (w 0x1b4c2d285a90922 0x1a5c36f868d0de6 0x19ec33f86ef0db2 0xfa44c0891d0cee) (w 0xa66233843d0b2a 0x19ce28d82d90b4d 0x27a33bc0851331 0x20c09a467b84a6)) (q (w 0x1cea369c2bf0cff 0xc9c0d3858f0bce 0x7f4258858100aa 0x1654233893a8bcf) (w 0x10f41f485cd0f5e 0x26841a087a30f42 0x16042bf85e703fa 0xb7c174821a83fb))) (q (q (w 0x16ec37685588bcf 0x245629d82631227 0x133c25881fd10fd 0x12c623a84a083fb) (w 0xff2267c329080d 0x186c0f9491d92be 0x254e288823a9277 0x12e24afc1730da5)) (q (w 0x266614f898f8aea 0x193c36c86390d4a 0xa7a31cc6eb0dca 0x12e425e857507f6) (w 0x1b7c31786a10b4a 0x1562327c5130362 0x15cc26248ff91fe 0x25405649a18826)))))) (q (q (q (q (q (w 0x269e29a85ba934b 0xd7c1b183e10a01 0x230e46185ba8a03 0x13624d4c6d90de5) (w 0x242435249ab89be 0xc5a4d6c5a71213 0x11bc20c49af8322 0x26ce2b685a49363)) (q (w 0x21ee41a887b07fd 0x152a4dac1910631 0x15cc26443b5876a 0x156436c86c4936f) (w 0x11ac46646c58d5e 0xe1c28d82f505ee 0x15642de85bb074a 0x1b6436086f30aba))) (q (q (w 0x132c35586af0dde 0x1aae29a859503aa 0x14d428986c5098d 0x20ec2ac46c58956) (w 0x26e629a84c48ddf 0x12a24ddc5350ab1 0x1a92229c45307aa 0x13e441046a58db2)) (q (w 0x26a64d486ae937b 0x1cea461c5951185 0x21663cf87ad10b2 0xc4c18c827f10ed) (w 0x1ac636486b0937f 0x129a4e0c475094d 0x12a24e1c3d108e6 0x112425149c588aa)))) (q (q (q (w 0x1e448b49c788de 0x272e28985a69393 0x4ba353c6c90d4d 0x164a364c133004a) (w 0x273e2e589cd89c6 0xc4c18c827d10ed 0x26de4db841293a3 0xb4a4e9c3410991)) (q (w 0x4ec0a849d58276 0x1f9429a87de93af 0x236e12688da93b3 0x157a4edc04909b1) (w 0x24eec5a510d6 0x16544ee45e18bc2 0xb54179831293bb 0x278604880ac93bf))) (q (q (w 0xd924f1c4ab098d 0xc08849e586a6 0x232c2ac4111800a 0x9a43f246e18dc2) (w 0x2c08548cb8e06 0x21dc18b400b821e 0x1b64357410b830a 0x1abe1f4887a821f)) (q (w 0xcc41b5892d0ca5 0xb9413f83188db3 0xb411881c685cb 0x96e1de825a8463) (w 0x19ea1ccc02f0731 0x694118404d809a 0x1536287854c8463 0xcfa2a4c50f0a91))))) (q (q (q (q (w 0x69c0f2433f864a 0x79e0d381e683cb 0x14ba2a5c50f0a95 0x1434298452f8a1a) (w 0x71e0d281c68a63 0x7220e2c1a50389 0x6940e541c9834a 0x19ee2bd897a8397)) (q (w 0xed243dc1a511b5 0x172c45a43b58a1e 0x14962828524916b 0x1482291c5050a45) (w 0x67c0ee45218a0a 0xcc618e833083bb 0xd221a3c31f068d 0xc741974349863e))) (q (q (w 0x15062838540865f 0x6e2256c5090959 0xad448141b9833a 0x2406037890091b7) (w 0x274233bc1870ced 0x67442849038302 0x177e2ef800090a3 0x832000c5d90001)) (q (w 0x187c10645d98c3a 0x836311820c8c3b 0xdaa30fc66106d5 0x199c1b546238cc6) (w 0xdae334836a8cc3 0x10aa331c6850855 0x1a6c256442b8d06 0x19a634f84ac8ccf)))) (q (q (q (w 0x15e2256c69d0959 0x1b542bc46838da2 0x1a0e37186828af3 0x198a2fec6970bf9) (w 0x1b6c2ec46638d2e 0x187e36d861e8bb3 0x1872000c6dd0001 0x1b74311461d8dba)) (q (w 0x183636b860c8c47 0x196a329c6d70ca5 0x1b5c333465b8dae 0x83635e820c8ccf) (w 0x1952303c68b0c0d 0x1a2c32e46558d16 0x177e34585de8cbb 0x192a330c68b0cc1))) (q (q (w 0x1934304464b8c9a 0x18b6326862c8c13 0x521bac3750029 0x1d5c00a4325864a) (w 0x1a163e580148c9b 0x5218dc31b0029 0xdbc00a4327864e 0xdee1bd801486df)) (q (w 0x52345c7870029 0x1edc00a46978f86 0x1a763eb80148d37 0x5234fc7cf0029) (w 0x1f1c00a46bd8f76 0x1b5638f80148da3 0x5236bc7bf0029 0x1c0400a46db8f3e)))))))) (q (q (q (q (q (q (q (w 0x4e009837e802b 0xdfa36ec75b06fd 0x3c1bf40098012 0xdfe3ba86dc801f) (w 0x1a12326c19b0c99 0x1d6418d46858ee6 0x19a60d186688637 0x199a256c1a30959)) (q (w 0x1d4434546678346 0x1a5e3b586968d17 0x1a7234dc75f0d35 0x1de434f469d8f02) (w 0x1af63b186bc8d3f 0x1b52368c76f0da1 0x1d9c36b46d58e32 0x1b6e3aa86da8daf))) (q (q (w 0x266200ac6fd0029 0x235414d46dd8362 0x1b8e46e88390362 0x2400780130fa5) (w 0x263c14d46fd904a 0x1bac37285eb0d4a 0x1c060d885130b4e 0x1be438fc6450559)) (q (w 0x81c11581ca8eaf 0x1d660f184ed1202 0x1d6e1f084fd06c9 0x1414111838b1199) (w 0x1ea23b9c4b90976 0x20d23bac7af0a6a 0x185c2af478790ae 0x1e7e35384b88c2f)))) (q (q (q (w 0xa6c2b687b78c6a 0x1eee28981b10e02 0xcba380c7010ae2 0x26cc25c47bf8ca2) (w 0x248a3e1c839108e 0x100a3e3c3ed07d6 0x25942ee47cb92ee 0x7440eb89248bbb)) (q (w 0x9f4138821a83a3 0x1f5e07585da8f9f 0x131a46ac2f3061d 0x248e255853503aa) (w 0xdaa47bc46311ed 0x47a496c3c1078a 0x155a4b2c1f70552 0x15542e1497b8a2a))) (q (q (w 0x7bc1584555891a 0x7544f1498f823e 0x26ce14889249333 0xf041e287c707fd) (w 0x17c02e811b091e 0x67c0ce81f28237 0x74c05f892493a3 0x7dc4b281ad0366)) (q (w 0x11e449749e783f2 0x4e408280b8925f 0x1c424f5c0d313d3 0x27b63be88250f9e) (w 0x27be3a281810e0d 0x24b416582cd0cc5 0x73c3e385e113ce 0x7dc06280bf03a6))))) (q (q (q (q (w 0xf041e2811b12ca 0xab208dc48f091a 0x20dc2b883ff022a 0xb2e247848d0b7e) (w 0xb3633086b90a49 0x31405f80ef0bc1 0x472246c1230242 0x1782292c0eb017e)) (q (w 0x1234331c05f00ba 0x11a41b5448d8a4a 0x24b424c84970876 0x279e444849292cb) (w 0x178414880eb0559 0x6b40e981cf0c4e 0x27c60fc81f70366 0x27ce07582930559))) (q (q (w 0x198e4f9866313e1 0x27c621a84630925 0x2254430883707fd 0x27d6249868f0d1a) (w 0x71a4b2c9f112c9 0x75426449f78456 0x11ec23c86fc93f3 0x26e625589b893f7)) (q (w 0x14e42ce843b1199 0x23dc2e185bf0922 0x27f60e982ae91ef 0xab406281d31365) (w 0x263e4f9898f0562 0x1d60428075015d 0x2ba4d9c06913c1 0x21c05249e1879e)))) (q (q (q (w 0xcac19687c693e7 0x27fe07783ff0806 0x1da2500c3c50931 0x280e0ce81a30972) (w 0x22ba3ebc0ef0fad 0x4544ff48af820e 0x23dc4c7848b08d2 0x15562aa826704c6)) (q (w 0x1f5447bc513096d 0x263e18e83230f82 0x272a4ffc43d0931 0x191c16d4a058b2a) (w 0x282616485d9140f 0x282e289843d0f85 0x28360ce87690efe 0x46e4e8811b0595))) (q (q (w 0x2822165c48d12c9 0x25962d785a50a16 0x2392504c50b0b49 0x11ec20d48e5820e) (w 0x28462cc85a8941f 0x12442ab85b90aa9 0x17fc32287d11046 0x229436f88610dd6)) (q (w 0x1a54373866d0dca 0x98c3bd89650dd2 0x204421e851304ce 0x155614a8587105e) (w 0x26ce03a89b30fa5 0x97c4d983bf0aa9 0x27ac0b582690e22 0x26ca2aac7f70e96)))))) (q (q (q (q (q (w 0xefc0c6874b13d6 0x9a4388825f0932 0x2592509c82f087a 0x1554509868f108e) (w 0x1fdc3bd8295087a 0x161c41788110a26 0x1f9a2aac26704c6 0x15562aa89658b1a)) (q (w 0x157a4a2c5131289 0x2184452866d0236 0x1ba432285ff0c36 0x1bac36f86e50dce) (w 0x144c3e88823128a 0x282c2fb848c8237 0x208c2cb892d0ef6 0x6b416d448d8fa2))) (q (q (w 0x16bc1648295091a 0x16942cb892d0c96 0x144c08d86931046 0xb2a164c82f0fa2) (w 0x1a543e888230ef6 0xb2437586e90bfe 0x1f4a08dc82f0236 0x2592164c105020e)) (q (w 0x15542c388110236 0xb2e21e89648237 0x46e2c3882f0236 0xb6e190831d07f9) (w 0x141430f86b70a45 0x9b42ec8628891b 0x155617a82aa84db 0x148a314c34f0831)))) (q (q (q (w 0xa442aa45238446 0xcbc2f086568aab 0xac2325c31d0042 0x28224b2c241047e) (w 0xcac2f14a098a0a 0xfc26445e38a3a 0x90c11f89e29427 0x17c06281228487)) (q (w 0x100c19587c6942b 0x284a50bc2db07fe 0xe0c1974a13807a 0x286e25584b69433) (w 0x16ea50ec52b10ed 0x16fa285c50b0a0e 0xfec3254a1f8b3a 0x288617382a48c97))) (q (q (w 0x134a1c6c38d096d 0xe9c2dd4a23869e 0x2612512c469092e 0x7c0fa498580ba) (w 0x4c0078696803f 0x17c0fc4a278012 0x17f408e4a298366 0x28b616282ac9457)) (q (w 0x16f2517c4690b7d 0x4c1934a318b3a 0x198435c85209467 0x28de35f8540946b) (w 0x28e62d285110ad5 0x287618a8a1d0ad5 0x4c004800f0d79 0x5d44d947f38fe6))))) (q (q (q (q (w 0x16fa51ec9eb1477 0x16742e04a3f8df2 0x116c22686fc8b83 0x28f61f28a3c9483) (w 0x290e16489fb0835 0x88425c856d0b59 0x211c41c8223043e 0x12ec36381f48b5b)) (q (w 0x189a363c4ab03aa 0x198c28f82f505ee 0x211c42086190b4a 0x16542fb85f50bf6) (w 0x169448484b68bf7 0xa1c51e46638706 0x291641580610e22 0x107251eca3d1055))) (q (q (w 0x17fc0908a4781d2 0xa441564a498d32 0x16b44b2862505ea 0x17dc2fa85fb1082) (w 0xdac3308a470242 0x16b63e888230ef6 0xf1c38882871479 0x20ac52484990b5a)) (q (w 0x147433145ad8596 0x16b62d687f68bf7 0x198e14381810629 0x11a422f85ad10e1) (w 0x28722d6c74b08c6 0x171c14383e50302 0x1d2c52285ac92cb 0x16b608d87f71022)))) (q (q (q (w 0x12ac4cc83ab0991 0xbdc3124a1d83aa 0x16fc2ef851f05ea 0x55c0544a3d8b4a) (w 0xb2c24940a9815e 0x149450a8a3c82af 0x17fc4238861130a 0x55c34c868f0d1a)) (q (w 0x208c3bd85950596 0x16343f388710fa2 0x1bf20abc5ad1022 0x1d2a165c3cd07ae) (w 0x23cc4e9452593f6 0xa1c1f289b28b5b 0x5b43a5871113d6 0x1fdc415815702d6))) (q (q (w 0x279c419411b8236 0x26ce2ca894c82af 0x19824e9c6450d69 0x19924f3c46908c6) (w 0x136a51ec46908c6 0x184a522c543069a 0x144c2af48bf917e 0x292621e8492948f)) (q (w 0x86a525c3c70931 0x1d12526c27f04e6 0x63418c4a4f82ee 0xd2c1a88a3294a3) (w 0x4c007869e9467 0x165c2d24a539042 0xd2c23d841894ab 0x236419f836294af))))))) (q (q (q (q (q (q (w 0x134c12a81e494b3 0x225c2014a5b89b2 0xd94014835c94bb 0x297e19f835c8053) (w 0xffa349c43d0d25 0x7ca530c493112e 0x1141af4a6383aa 0x278c0f5855894cb)) (q (w 0x16ea533c66d0972 0x292444c4931112 0x26740fa4a698122 0x29ae1d7854a933b) (w 0xd1a08dc5810235 0x195435c4a6d8082 0xaba35cc5210662 0x177c3eb8a6f83b6))) (q (q (w 0x1312538c6250c42 0x8221d3c3a70746 0x100a539c081039a 0x164a53ac32d018a) (w 0x29e627c8a778b9a 0x11dc53dc3cb094d 0x14d42ca886c94fb 0x2a0634186f094ff)) (q (w 0x244e29a85951225 0x23fe289859511fd 0x2a0e07d80ff0d15 0x276a454c1011151) (w 0x20fc20849db808e 0x1bc2542c4930d1a 0x1c409a4a879252 0x2540b0407181ae)))) (q (q (q (w 0x2a2e07f81329513 0x4d2546c06502f6 0xcc2547c12f008a 0x1352548c5d50ca2) (w 0x159a549c4d303fa 0x255a2b3c511077e 0x124a16fc2df0f9e 0x137c5494937926e)) (q (w 0x2a56079841089bf 0x16ea54bc0c707fd 0x22442624a998a72 0x12ac47b4a9b882a) (w 0x224644884c891ef 0x155a54ec34f06b9 0x14d44d386ed8dda 0xb7e16f8902953f))) (q (q (w 0x240e0c087cf061d 0x268641f88f31341 0x16f2550c3e10ad5 0x12ac25c4aa39352) (w 0x11841f78a84954b 0xf842534aa7886e 0x109421483fe9553 0x67c0d082aa8853)) (q (w 0x2ab607984129557 0x21ea45dc2b31175 0xb4618c831305a2 0x18da557c28b0539) (w 0x1a0a515c29d1456 0x173c2514ab18b2a 0x190435884c89567 0x1f2e3e5811c956b))))) (q (q (q (q (w 0x245a55bc1971565 0x10f416d4ab980ee 0x2ac61458ab085b7 0x137a55dc18b0945) (w 0xf8424f44df8a66 0x38c19c8406957b 0x2b062ca86ce957f 0xbc2561c0790259)) (q (w 0x27e2562c323063a 0xa92563c323063e 0x20fc55642d185a2 0x297e0148a5e9593) (w 0x1aa238fc71f0d01 0x15ec3e8493b9276 0x2b362f586a89597 0x2b3e20e83b3083d))) (q (q (w 0x243a568c197025d 0x18bc14e417b82f6 0x1a0c31e490f8d9e 0x2b562bf87d095a7) (w 0x1e7256bc28b0d9d 0x1e7256cc6830516 0x1654367828b0b02 0x19ac3ea83230642)) (q (w 0x1ed43ea87bd05b6 0xaf40c4812e85b7 0x2b5416d87d095b7 0x173c2c942db9596) (w 0x2b5c3504ad5857a 0x16042be898f0f3a 0x1a0a4c7c3230642 0xadc56c4ad78516)))) (q (q (q (w 0x165419183210d5a 0x2b1c15d878495b3 0x172c27c859315b2 0xaec5628784958f) (w 0x1f0414586cf0d42 0x273c2c0857d0f3a 0xc8c1908ac70f8a 0x263c3e647c58b2a)) (q (w 0x165416d87d10f8a 0x129216dcacb0faa 0x14c20e47c58322 0x1b4099498f8832) (w 0x2b16028841e939f 0x1362563c1070841 0x20ec2ab4acb958a 0x276c52c44b7896e))) (q (q (w 0x13a41a9857f0afa 0x5e4251483b8006 0x2b760b6896095b3 0xd8a56fc877061d) (w 0x26c0b44ae186a6 0x2b961ea84a095c7 0x1282573c3e10949 0xd3c26d4ae988ee)) (q (w 0x10c6224843089b7 0x296a575c66d0ab5 0x2b2e274834f1596 0x2ba445c88b0b85) (w 0x2bbe1ef8aed8112 0xd724bbc977023d 0x3640a84337866e 0xd4c2694af18312)))))) (q (q (q (q (q (w 0x12061b8848095e7 0xb4a57ac0830265 0xe5c19f41418282 0xaba169c35d0052) (w 0x4c34d439790b6 0x2bde3f1800f0012 0x2be606680d70d35 0x17ca57dc24f0a95)) (q (w 0x101419f45f384de 0xbdc46644058066 0x16544264afd85ea 0x1654444484d887a) (w 0x171c2d94aff887a 0x3242f04b0185da 0x10f42f24b038182 0x3c00986d48bcb))) (q (q (w 0x3a582c72d0012 0xab2583c3cb07aa 0x20fc42080f310b6 0x2c2e167821a9613) (w 0x294e410800914a5 0x4aa586c2d90b51 0x27f40dc4b0f80fe 0x18842ef860d01ee)) (q (w 0x89c2d74b118c4a 0x211c46e82d90536 0x2c4e1d183488b5f 0x190c49e84671069) (w 0x3343264b15855e 0x193258bc12f0d92 0x2a3458b80fb00e2 0x186413481f080e3)))) (q (q (q (w 0xabc03b86410e9e 0x1c407d86fb0c9a 0x3a402c80450e6a 0x67c0c4812f026a) (w 0x17343bb819d0342 0x1692038c0bb057a 0x1da42898a031212 0x193613489d083e3)) (q (w 0xc3a455c8ab0821 0x1840914909831a 0x2a3632282ae93a3 0x119c49fc93f0821) (w 0x2c660be8312962f 0x16f258dc5810ef5 0x117c4d34b1d8c7e 0x2c862bf875c963f))) (q (q (w 0x68c0d083e90d05 0x269c26f876c9647 0x119c2dd4b258b76 0x10f442f4b278b2a) (w 0x2c8e2ca8b229653 0x280e3b485131405 0xaba56fc17d15bd 0x4d40748059133a)) (q (w 0x6740d0819f025e 0x1d742bf877a933b 0x119c59281f09657 0x2cac21e86f10b2a) (w 0x2cac5918ad50eca 0x16a416a89be964b 0x1cd436f82bd0312 0x68421e85950d9e))))) (q (q (q (q (w 0xfa40d187710336 0x2c943bb85cd1656 0x66c56a87648337 0xaf40cb899c8337) (w 0x1aa42f5829f0176 0x13cc27f8a030e9e 0x13e43bb819d0342 0x1cd658d87530336)) (q (w 0x97c03882bd0621 0x250414f82d505e6 0x18543dd85eb1556 0x280c506874f0d52) (w 0x67c27984ff0ed2 0x1d4c2d0819d0342 0x1ddc39a87651636 0x1dec595819b09f2))) (q (q (w 0x66c591863c8337 0x18bc4c3419b9656 0x6845608b1b0ea6 0x66c38b83e90346) (w 0x624189419b9656 0xe7c11c852e8623 0x1dc6041812a8e6b 0x28023ddc25f061d)) (q (w 0x119c248499d8876 0x1dfc2bd877a9403 0x1c438b419b8336 0x6740d08987053e) (w 0x133a038cb1b0ea6 0x17ac35a44cf8176 0x2aae15c8b18941b 0x28941d1856f1235)))) (q (q (q (w 0x2b0646f83fe944b 0x173427d82bb0b25 0x1641a083629633 0x12ec0fa84c90652) (w 0x15f43b48acb0eda 0x18d447986190d4e 0xaf438b88c10c5e 0x68c0ce819f14ee)) (q (w 0x2c643a7819b0ec2 0x1d4a0cdcb1b0ea6 0x66a0d1cb1b130e 0x7c20cdcb2109f2) (w 0x10f42ee41f18b2a 0x15ec501877e8ec3 0x1a9c0cd87770afa 0x1c43ae47698c6a))) (q (q (w 0x1d72038c7690afe 0x1db63b4857f0346 0x97c37d81930631 0xa6c0f9864d05aa) (w 0x1aa430d84ff0e9e 0x15ec2be877f1406 0x6740d0819f057a 0x2c6c3a9819b0eee)) (q (w 0x1c5a038c0710ed2 0x15fc3ae80710346 0x10f40f840718ed2 0x2b543bf87650afa) (w 0x1ddc3b687170af6 0x1c42bf875d0336 0x15ac1d7854c80e3 0xbb429441938ac6))))))))) (q (q (q (q (q (q (q (q (w 0x67616a83188337 0x1dea0cfc9a9134d 0xc8c256407180e2 0x68e19186668343) (w 0x10120f8c3230cd1 0x171c0cd4323872a 0x10161738af08337 0x1d62256c4410bc5)) (q (w 0x141416645298006 0x178e1c285fa859b 0x11fe23f83770905 0x2962241c06f0a51) (w 0x1c42294c3630066 0x1f4a2fdc7990102 0xdaa326c79900de 0xbc2333c4350876))) (q (q (w 0x1cd40aa42f18956 0x284c49246698b66 0xa6c12082c50166 0x24d415781f3053e) (w 0xa2c322861b0bd6 0xa6a120c07103aa 0x17ac12081f30442 0x9060ea828b0c36)) (q (w 0x90c12488bf03e5 0x177a37dc99903aa 0xabc0108a130166 0x20e4420829f0976) (w 0xa2c30a861311ba 0x7540d884ab05b6 0x228c120471780e2 0x90616d828b0bd6)))) (q (q (q (w 0xcbc2cb83ed0af1 0xe2c2a985230bbe 0x12ec25c8773003a 0x7cc01d82410d52) (w 0x195435b871703ea 0x287416d86250bb2 0x1bec25581d50992 0x266428381b10516)) (q (w 0xfcc2bc452380e2 0x1f1c2bc43f38b3e 0x12343298599065e 0x1236038838b0cca) (w 0x15e42ea83eb0f7d 0x148c246859f07e6 0x12e41c585530446 0xb6c12086a90976))) (q (q (w 0x7cc4cc8507143a 0x75426481f50076 0x1b3a120c0710956 0x6dc14f41f183e2) (w 0x75c02e81f487e7 0x12360388a9083af 0xe5a2a9c0f30d5d 0x104a2bcc841107e)) (q (w 0x12ea2cfc3f101da 0x20d237dc29f159a 0xaaa38bc11d10aa 0x131a155c2c5058e) (w 0x203451347359266 0x1d4e4e982ae8e9f 0x12341b5843907f9 0xaba3acc0710bc2))))) (q (q (q (q (w 0x32a3aec0f50526 0x32e03885d50be2 0x17c607e80cf025d 0x236a3b2c4670fed) (w 0x4c00a47698106 0x1db6386800f0012 0x10f424888871069 0xf6c22a84a48ee7)) (q (w 0x1dee2b78a988eef 0xb323bfc8390db9 0xb362ab855d0446 0x54412b82351615) (w 0x8d60b288bd029e 0x12e41c585171199 0x26c212bc0710976 0x11ac2dd4855869e))) (q (q (w 0x197c1a448878b36 0x11ac23688cc9147 0xe1424948bd80e2 0x1c435548bf892e) (w 0x74603881d08d57 0x22eac0710ba9 0x1c43e3400180e2 0x178603885e08f8f)) (q (w 0x177a2edc0710bb5 0x1c431245df80e2 0x189e03886268c4b 0x1762310c0710c41) (w 0x1c430e45d980e2 0x836038820c8c3b 0x2332492c071142d 0x1c413648cd80e2)))) (q (q (q (w 0x192e038864a84db 0x29c23ebc0710fad 0x1c457e493380e2 0x26660388b02930f) (w 0x1f4a038c0711621 0x14f440c4a03819a 0x35c3e94a178a72 0x18440ee4a27819a)) (q (w 0x138451146118bbe 0x29de2ef862494e3 0x2a463f681b10f15 0x2a6627f80830415) (w 0x1592566c54d0ac9 0x17ba119c2330456 0x1f409945ef8baa 0x11b42e14af1830e))) (q (q (w 0x2c0e23385c295fb 0x1b5a585c0f30e2d 0x20040098009001e 0x2c6e2f0836a9623) (w 0x131a4dac5e71369 0x191447982af0aea 0xbdc58e89349643 0xa7a58ec1d90a7e)) (q (w 0x9c1014b238362 0x8dc0aa4b258412 0x1a1c2214b2b8472 0x8bc18a46878c3e) (w 0x2cc0654237846e 0xce406f84068167 0x101c012835e8197 0x3cc1564b2d8672)))))) (q (q (q (q (q (w 0x2cc63228b2f8516 0x2bca599c4e90b25 0x196c1a44af38a1e 0xd5c5634b358cca) (w 0x2cde066812e958f 0x2ce609980b50269 0x214a59dc1d51269 0x2cf643088538b2a)) (q (w 0x164a59fc53511fd 0x15f441244ef89de 0x17fc08f4b41901a 0x2d1628d88cc9687) (w 0x26e25a3c4f30b25 0x8a42914b498682 0xa2c59d829b05ea 0x184c479884111ba))) (q (q (w 0x6c430a88390972 0x2d043ca8b4b8956 0x2d0412f81b114c6 0x24ec25c4a638f2a) (w 0x160453187ac9277 0x15ec4144a63904a 0x7545a581f29683 0xaec4124b4d8362)) (q (w 0x15ec4124b4f94c6 0x224c4124b519052 0x219a5a9ca63169e 0x4cc1b384670066) (w 0x13fc04186d31186 0x173c58883e70792 0xdcc1be83790eda 0x97c41288210a6a)))) (q (q (q (w 0x2d3c53182830502 0x2d3e5a9830d16a2 0x15fc24c843d0fc5 0x5b42ae86cb0d2a) (w 0xdcc2e78b110792 0x209429a837d06f2 0x2d4c5a78b051042 0xa04141876d16a2)) (q (w 0xde41b9825f14c6 0x7ec2c9437386fa 0x143c41d84e909aa 0x20042e78373102e) (w 0x205c28784e91526 0x3cc2bc437386e6 0xdf6079841486f3 0x228a365c06103ed))) (q (q (w 0x144c2ac476d8bc2 0x79657981e49147 0x1a0a1b9c3731049 0x35c0954a6387e2) (w 0x2d3e07a841095e7 0x13525a8c0fb025d 0x33419341e583ca 0x2d4e0c3812d01ae)) (q (w 0xd925aac3f31265 0x407c4b5780fe 0x18e2f7806281f3 0x17be1a280f7136d) (w 0x16924dbc43d1681 0x2b122cbc5970872 0x23d42914ac580aa 0x79247ac1b1154a))))) (q (q (q (q (w 0x23d20f2c2190a1e 0x144c38082d905ae 0x205c2be880d0433 0xaec3d6879503ca) (w 0x158c4108b41056e 0x164c286850f06e6 0x214c12288cc83cb 0x23cc5a48b568a1b)) (q (w 0xefc1e486df0e1a 0x144c21e886d0b4a 0x15f42bf880d0fc6 0x171441485950e5a) (w 0x200454988170a6a 0x1734410850f0b9e 0x1434263470d83ca 0x218416c82d707d6))) (q (q (w 0xf042ee896d11e6 0x21b406386df078a 0x144c25587ad0b4a 0x10f42be880d0b02) (w 0x140c386857f0fc6 0x171441485950f92 0x200454988170a6a 0x1734410850f0b9e)) (q (w 0x140e27481e583ca 0x131a286c9bd03c9 0x20e40878aa503d6 0x23cc3528a6683d7) (w 0x12ac36f86e50dce 0x143c27f87948a1f 0x143428985350b4a 0x26dc28188170b2a)))) (q (q (q (w 0x20a40f2857f0fc6 0xdcc4d7470d8af6 0x2a9459e86a086e7 0xbcc27f87950362) (w 0x205c286851306e6 0x173c2c087ad0a06 0x20a40f2870d1002 0x279c49043738af6)) (q (w 0xb5c187862505e6 0x13cc406450385aa 0xdce0f283730e1b 0x2332396c0db025d) (w 0x1d5a3e4c5170a2a 0x205a3abc85710b6 0x247c4d347e389d2 0x20360d8829a9003))) (q (q (w 0x2d023f1c7e303c9 0x1eb415d87950432 0x14343f18373056e 0x143616a85dc86e7) (w 0x7960f283730e19 0xdf21b9c7d70c41 0x7344f1437d88ce 0x11a429e85ba8e1b)) (q (w 0xcbe061832e8a7b 0x1ada3cac4510961 0x2fc08f46b78bb2 0x6cc19684ba8f5b) (w 0x205e3eb811c8fc7 0x132a410c1d30bc1 0xf8c250482983aa 0x18840e985da91eb))))))) (q (q (q (q (q (q (w 0x26be17a8a30923f 0x3b607680f10bc1 0x16662cc82d70b4d 0xf0446649b7919a) (w 0x299e2ca89a6937b 0x2092307c61d0c1d 0x183c0ee41e583ca 0x183e2b684c683bb)) (q (w 0xb72412c535134e 0x2bca5a0c5d90c8e 0x10fc5254af380ee 0x2d2607b85da9497) (w 0x18a5abc75d0af2 0x76c2f74b598792 0x191c17b85d88bdf 0x6243964b5b85ba))) (q (q (w 0x2d7606485da8e5b 0xff25afc0f70bc1 0xe341fe4b61891a 0xb6c3b6438d8656) (w 0x2d9603081f896c7 0x12325b3c04103e9 0x6443a14b69863a 0xe242464b6b82ee)) (q (w 0xea400e86d8891b 0x20d42148413023e 0xfa41ff84010712 0x13941f0835c8853) (w 0x2dbe1ea8a5296db 0xc3a5b8c2910c49 0x6400f4b738312 0xe8c1d58556803f)))) (q (q (q (w 0x986130862096eb 0x2ce01f82db0165 0x287a2e0c2f50b81 0x6ac4284a1f85ea) (w 0x18825bbc1b10516 0x24402b4b7985ee 0x167416285be96f7 0xb7411081f296fb)) (q (w 0x6843674b7f8552 0x99c13186208343 0x110421c86649703 0x98613282609707) (w 0x98411f806303e9 0x7cc16d85db0c42 0x10020e8c2db03a2 0x169211fc3ff091a))) (q (q (w 0xad415242658ae2 0x2e1601d8b66891b 0x104c01e803703e9 0x16dc0f8403d970a) (w 0x7c615782ad03aa 0x6822dbc26902dd 0x1b620d0c5b50a6a 0x7541a445b585b6)) (q (w 0x86e0f2821a8db3 0x255a43bc1e510ed 0x794337495783ca 0xb8e0f282e28cdf) (w 0x25422f3c1e50bcd 0x7944df495183ca 0x21ee0f2887a937f 0x22085c1e50215))))) (q (q (q (q (w 0x7943e7400983ca 0x3e0f2800e8f9f 0x2592009c1e50025 0x794526496583ca) (w 0x28ce0f28a32949b 0xb42481c1e51205 0x79416f42d183ca 0x17ce0f285f285bf)) (q (w 0x8d2583c1e5160d 0x79456f423583ca 0x7960f289b495bf 0x18c0f7855504c1) (w 0x1b3a0f7c2db0bb6 0xb9c4df4261854e 0x2436d45558ba2 0x281e2ec8a06936b))) (q (q (w 0x245c2c0130d39 0x2e1e1ea83cb160e 0x24009800f0da1 0xb9c0c888ba9713) (w 0xa0c172810a9177 0x3c4da410b8ba2 0xc3a4dac01305cb 0x1a2a5c5c8770be6)) (q (w 0xc5a5c6c0090026 0x6fc10545f38be6 0xa6a5c7c2b915be 0x3c5c24b918ae2) (w 0x62c33f4b858012 0x1c9406387a48cff 0x1d6e041875a9727 0x1e9c5cac0c70e4d)))) (q (q (q (w 0x1f603e8134972f 0x29225ec5130979 0x16c0904b99812a 0x33406b86d68243) (w 0x2e7609d821a9737 0xb8c0aa8151010e 0x2e861e48490973f 0x8d25d1c3c902dd)) (q (w 0x3c5c642358272 0x3b41d1836a971b 0x31424b89f1117e 0x3b618f8467022a) (w 0x59c025c04b02c9 0x22fe09d8b8a8747 0xe8e45f88770745 0x9dc5c5c8bf02a1))) (q (q (w 0xa040474ba5861e 0x2e2c0a6830f073a 0x22ea5c5c8bf10ee 0x3ec11a48bb8ba2) (w 0x2e9e13b8876846b 0x1782555caab0632 0x8d25d4c0bf018a 0x20c43a42358022)) (q (w 0x2254255838c90eb 0x89c14d438d9072 0x2eae5ba876c844f 0x2c9659281cb0405) (w 0x6e25d6c3cd0a99 0x36433f4baf844a 0x2ec613785e68cff 0x135245ac8b50f5d)))))) (q (q (q (q (q (w 0x13ac3d44bb3876a 0x20d4076840e976b 0x3b61f4893d0d2a 0x9245dbc229140d) (w 0x22842d485a5058a 0x2ee62ca843d1066 0x24f435886f71049 0x137c3d44bbb8cfa)) (q (w 0x272a26fc9a70b76 0x3fc3e9486b90d6 0x1bdc5dc4bbd81f6 0x20d433c893d108e) (w 0x234c5c54bb988ce 0x802469c2e71062 0x6a41d1827700a2 0x1a9c41a84bd08be))) (q (q (w 0x19ac3388045107e 0x2ec05a8401021a 0xb9c4188bbd11a6 0x3a4204877d07d2) (w 0xc4c24e835e8403 0x14c44688770746 0xca4086864d00a2 0x234c1008831016a)) (q (w 0x7a420482e70cfe 0x21f43be810b1056 0x1d2c0748bb9100a 0x80622486fc8217) (w 0xa04027839906bd 0xc3c0b08153093a 0x21dc45f83a30626 0x26a44f1404f82ee)))) (q (q (q (w 0xbcc40d853510a6 0x22341878901039a 0x10cc326804f04ee 0x22ec415851312da) (w 0x1cc40798bb9100a 0x2ec06980d90fa6 0xb9c0bb883111a6 0x16543be81e907d2)) (q (w 0x1c42027c10b0e96 0x2244556410b8502 0x127609c80b88733 0x11dc37e467f81a6) (w 0x223605687109063 0x10a2027c04f10dd 0x190c44a85fd127a 0x162c408486f8c7a))) (q (q (w 0x5ac542404f809e 0x172c2c9489181d2 0x17bc2f048bb89f6 0x1d12232c46506d6) (w 0x1b7a2f7c69701f6 0xa9c4294901967a 0x23cc43086cf13c6 0x2cf60e68206854f)) (q (w 0x1a025c5c0410ed9 0x87c2ac4b439686 0xa445408a30977f 0x173c4494a818b3a) (w 0x252e21e894a9783 0x14de29b81d9098d 0x13a5a2c5191689 0x3ec36d404f8b02))))) (q (q (q (q (w 0x2cf60d48b3c9787 0x2f1622484550025 0x2ce407f80d70db5 0x1cec0bf88750da6) (w 0x3a445b48758106 0x20c43a87a51772 0x21d602787b30f62 0x22de0278bc10f61)) (q (w 0x3cc45b8bb90f49 0x13c3d988750e3a 0x13fc2e2859290eb 0x13e02788750f62) (w 0x21d6200801b12ed 0x100245bc2470b79 0xacc0274977803a 0x2f062e58aa89773))) (q (q (w 0x1ec25e3c45715b1 0x13e0278bb90576 0x12fa100c4550401 0xb9225fc527066a) (w 0x2cd2172c449178a 0x20d4209846d0076 0xfa42fb8679023e 0x4cc5de874a9773)) (q (w 0x2f26041818b1572 0x10406080c91755 0xabc14e84130956 0x17ac41f86cf0cda) (w 0x1bac36f86e70c8a 0xa2c28983e91396 0x2f2e29984d69757 0x2a6e23683431535)))) (q (q (q (w 0x2f36079886f165d 0x1bf25e7c0530d39 0x23ac2144bd187aa 0x18bc31b883f0bfa) (w 0x2f4e079883d0853 0x20d415783a91715 0x20d25c5c3e90826 0x10f423389111272)) (q (w 0x2a8e55189e29223 0x1d325eac1a91549 0x35c5e7495f92be 0x13fc4af80b50a52) (w 0x92c0f3495f8106 0x2f5e1058207179f 0x5425ecc1891571 0x2ef20accba502b2))) (q (q (w 0x20143a581971572 0x9dc18383a29573 0x65c55c8af48747 0x7a44418ab9900a) (w 0x3ec5ec86d6974b 0x220c2e7874301fe 0x21e236bcba503d2 0x1b5c2e787430106)) (q (w 0x1b5e0f48883174a 0x2d4086800301cd 0xc1c45f81528007 0x2eac214430784ee) (w 0x2cc25d2c0c7107a 0x2cc62358519130e 0x1abc4b683a10cea 0x564219820107fe)))))))) (q (q (q (q (q (q (q (w 0xc5d282d505b2 0x20ac2ca874b10fa 0x1df439885d1018e 0xfa420483f50fa2) (w 0x3a436b804f052a 0x110421c88cc9757 0x12ac4b68a9b17b3 0x14d42ca83e90a26)) (q (w 0x1284583810c97b7 0x5440ad80b7027a 0x19d42368b30960f 0x10cc1ff86af12da) (w 0x2eae2e78baa9663 0x2f6e2ca8b1d17b5 0x144c4b68433160d 0xa54001800b07d2))) (q (q (w 0x13c2ca83f50812 0x47c01189788017 0x81430580590372 0xbdc0e681a90bb2) (w 0x13dc59782af1182 0x2c408886f0852 0xa2c5d282d705b2 0xc14184882b0b2a)) (q (w 0xfa43e885d10616 0x7a444f80c701d2 0x1b5c5d585cf009e 0x2dac59881588017) (w 0xc5d282d505b2 0x173440185950e86 0x1d9c5c987250576 0x3a400588050f7a)))) (q (q (q (w 0xa541f4840907ea 0x1002001c6d7009e 0x1a0c005c8c10966 0x10e45dc88dd112a) (w 0x144c5ed896d0882 0xb5c14580c707d2 0x16540798ba505b2 0x6e401188748613)) (q (w 0x230417b85d90c16 0xc244378429165e 0x3cc5d282d705b2 0x31c41584b38b2a) (w 0xfa43e887310ba2 0x21d62e7804f03d2 0x5940b083bb013d 0x9bc140806f117e))) (q (q (w 0x6a4187820704ee 0xabc46082f3039a 0x21bc21482d5165e 0x3cc1848ba509fe) (w 0x16543a18b6b0516 0x1c9415d85cd1006 0x20143de87671726 0xa5436b800310ea)) (q (w 0x21cc4174003809e 0xb5446a40038006 0x227c184c5a91066 0x24f406388470dee) (w 0x1abc141816b0cf2 0x119c2e98a85106a 0x121c0f483e90b2a 0x3a436bc82f087a))))) (q (q (q (q (w 0xc2243ac003009e 0x19ac47588610dd2 0xfa43b880bb07fe 0x119c14181890b2a) (w 0x20bc21e84870ba6 0xc0f4889f0e62 0x3cc36b430990ea 0xc26001804f0612)) (q (w 0x154a290c6b70a41 0x15444b646b7818e 0x10f41f48595164e 0x2254430868f0922) (w 0x1a7a36bc3ff0cd6 0x35c066887901fe 0x1d240c480830da6 0x189243ac2bb0e5e))) (q (q (w 0xf242d7816f0c0e 0x1dcc17b82f50cf2 0x25e63c38835150a 0x1464289889516c1) (w 0x2c1e248884b0d1e 0x1b5e21e83e90dad 0x119c21e83e912f1 0x14d458949798516)) (q (w 0xf240b7898b15fe 0x2c1c233843d07d2 0x2664000865f0c06 0x304064897901ee) (w 0x21d42ca84670dae 0xc02783e9087a 0x197e16d83090b9a 0xc241fa857d12bd)))) (q (q (q (w 0x2bd243ac65f0e66 0x1ccc43a895f8312 0x197e18482bb0cbe 0x154e21e84670aa5) (w 0x119c36b4875818e 0x5b41e484988daf 0x13fc1408a7292f3 0x5b43228713055e)) (q (w 0x3cc41a8b0b0d02 0x31c43a84670516 0xc02782bb0cbe 0x255c3a540038612) (w 0xc260f4889f0efa 0x225c248465f8506 0x227c55c489787fe 0x1dca539c73103d2))) (q (q (w 0x6241e4877101d2 0xc2405d82810e22 0x7a444f84670dae 0x197c4158a730e62) (w 0x12a2184c82f0006 0x14cc2b3465f87b6 0x119c59385a50922 0x1a3c47586e90b2a)) (q (w 0xffc3358861112a 0x201421e83e9018e 0x1a0c00588108acf 0x19e429385eb112a) (w 0x11dc41a86fd0d02 0x31c1f4845f08e2 0x25b2005c0f30516 0x31c0058ae70866)))))) (q (q (q (q (q (w 0xfa428885950322 0x13f41418aa10e96 0x149e1eb856a8017 0xa0c417800b0acd) (w 0x2e02783090006 0x1f440f483e90965 0xc24417804f018e 0x22ea005c00b1056)) (q (w 0x11545824309857e 0x159e27585928967 0x2f4a3b9c13d029d 0xafc44948bb818e) (w 0x2a8623386ae94e7 0x224a55ccbb112ad 0xe00582bb0006 0x2e0d281a70405))) (q (q (w 0x224a583c45f1069 0xd0c58d4b138576 0xd045e54b1b868a 0x1c441408a3a9663) (w 0x10cc24883bf0792 0x2ef407d80d702b2 0x5663a581890efa 0x20d441f868d05da)) (q (w 0x2d86233800301d2 0x14dc31281b504ad 0x1a0c35886610b3a 0x19f421d84351072) (w 0x20d43578a9b0cf2 0x12ac145846707d2 0x166c23242578a6a 0x1a0c440810f07e6)))) (q (q (q (w 0x1bc437985eb071a 0x119c1f488d70df2 0x95c07a84ab0516 0x1b041e4855c88cb) (w 0x97c14088f30e22 0xbcc154830f13c6 0x206c29a825708ca 0x2bcc06687d30906)) (q (w 0xc027829505da 0x2ec5b084af0fa2 0x20ac5b081890ee2 0xc5e488050b8e) (w 0xbb40ac882a84af 0x20d441f868d0b8e 0x2f24402846701d2 0x8fc011840082b3))) (q (q (w 0x8fe46e8895053e 0x6243b88af31405 0x1134047830688cb 0x22cc1dd847d06e2) (w 0xa0418083a3117e 0x2bcc1768b8f04ee 0x1024232874b0312 0x13dc5e481590efa)) (q (w 0x20c00182571022 0x7a444f41598e62 0x20d20acc15904af 0x119c40243078e3e) (w 0x119600183a38b92 0x120e00185c91009 0x191c2ab85390c3d 0x2df411282dd096a))))) (q (q (q (q (w 0xa2c063829d12e6 0x1bdc2008717091e 0x24f42f588950cda 0x10d434086790cfa) (w 0x1f4435788350876 0x11940ac8483018e 0x20ac2d083e9009e 0x56407980030b8e)) (q (w 0x2df41128b5a8907 0x1bdc45d88571182 0x20d4340893d0bd6 0x120c07987d10b42) (w 0xc027815908ca 0x238c2ba82a082b3 0xcb40db840111be 0x76c1a289828543))) (q (q (w 0x1196229880483b7 0x2f1c53e84710df9 0x2014398817f08ca 0x2aac3a544658e96) (w 0x227c3be818905da 0xb8443b85f28907 0x13de0be8aab05d6 0xc0f484830e61)) (q (w 0x24c437e448382b2 0x117c25283d50796 0x201422b8805030a 0x8945a045f38e96) (w 0x91438fc2c5044b 0x17ac157883d1182 0x20d418386810c8a 0x168414580f30be6)))) (q (q (q (w 0x13c24181590006 0xbcc08583148be7 0x2c2c183816b02da 0xa2c07982ed08ce) (w 0x56424180c70be6 0x82a085c003009e 0x171400141598102 0x2e9c18943078216)) (q (w 0x17ce0bb848392ae 0x902241c1850905 0x18bc196877191e6 0x12ac5a5829f0df6) (w 0x2dda42bc28b0362 0x274c0f748bb835e 0x2d345a581f50482 0x22fe0ea828b0362))) (q (q (w 0xffa0edc0f703b5 0x2b6a453c1b1114e 0x21dc0b248d781d2 0x7341a0898291bf) (w 0xa6a471c4d509a6 0x2cec17a88bb16fe 0xa2c322861b0bd6 0x7bc47589769263)) (q (w 0xa7c0f981f50c6e 0x185459d82f51176 0xa2c16d823f0c7a 0x1dc20f7c85703aa) (w 0x12e435486a10c36 0x8fe14584ab0362 0x3d409780bb03dd 0x1dc60ed893f01d2))))))) (q (q (q (q (q (q (w 0x27424aec16d12b9 0x25842fc897782da 0x21dc18a496182da 0x2ee4195840093a3) (w 0x230431b88dd11d6 0x6c44604a038362 0x2cbc31e886f11ba 0x280a54dc0c701e6)) (q (w 0x280e07980c707d2 0x23042ff81ed023d 0x20d4214893f0d02 0x31c1f480f30516) (w 0x2c2e5a1883495e7 0x189c08f81f10be9 0xabc46081ab03da 0x21bc21482f505ee))) (q (q (w 0xfa4079828b1536 0x280a0f8caf3018e 0x1b72214c0c710ae 0x19d433885eb0d4e) (w 0x1abc21a84289407 0x3cc063846703e2 0x20e428886dc83e3 0x1a0433c85b30bd6)) (q (w 0xfa435784110866 0x2bce45d829e8853 0x15a245ac8b50f49 0x150c2b04b438a86) (w 0x11342d886fd0596 0xc544ea8a4c8b63 0x2c04295887716b7 0x6240cd874b0b62)))) (q (q (q (w 0x1394398877d05da 0x1a345d045b18af6 0x2264301883f02de 0xfa43b680011286) (w 0xfca000c46705b6 0x2301c0c91582 0x24fc44cc0c103a6 0x10cc30184670852)) (q (w 0x113422d86fd0742 0x10a62bd83e90516 0x607b80f50001 0x180c37e83a10852) (w 0xbb4219844d08b6 0x1cc415a87b10516 0x15a214c57b07d2 0x24d40e6874b02ba))) (q (q (w 0x8e411b815305e6 0xca41af83930a5e 0x18bc1a984011082 0x144414f87d31406) (w 0x4a406b8127019a 0x10a433485b30176 0x206c1f482ed0312 0x1ec40d884af0516)) (q (w 0x15ec4158731056a 0x1e6440d85b108ca 0x1aba02bc57b0216 0xa2c1f4893f1132) (w 0x1bf41d080018002 0x10cc226845b0c06 0x49e2bd83e90516 0x145c2af8b5903f1))))) (q (q (q (q (w 0x177c2ed86251702 0x19b414f80c90182 0x19f40e9861b0bd6 0x24fc17a82f70d02) (w 0xb6c1f487870822 0x2094c1b10516 0x3244cc82db0cce 0xcb43b6400185b6)) (q (w 0x20fc475891b0802 0x414f862f0c6e 0xfa40d8828b05b6 0x26604c821a8003) (w 0x234045836f11f2 0x4e409e86fd08fa 0x1df40a881550276 0xcb45ab86208117))) (q (q (w 0xaa417a82f704ce 0x23ac57e855d0802 0x18dc42088610cda 0x2ec14f862f0c6a) (w 0xe8429c83c10116 0x3a407b80f50002 0xb6c20481270252 0xa2c402874b0e62)) (q (w 0xfa408587990362 0xe8c415808b8af6 0x172417f830b060a 0xad43d880570b8e) (w 0x204202bc57b0e62 0x15ec02b82378b06 0x3dc0e9893e80af 0x8bc09385b28617)))) (q (q (q (w 0x1d2c4df88771056 0xc4c483877d08ce 0x15ec17687310312 0x15c2bd810b0f32) (w 0x49c2c387b0824f 0x8dc2bd84650af6 0x2ec58741278af6 0x9a42f58711053e)) (q (w 0xbcc57e88fd0df2 0x14e41e082ed0116 0x6c407480f50002 0x171c41580570252) (w 0xa2c18585c9100a 0x1d2c0be83e90746 0x1cc4093810b0f32 0x62bd82370af6))) (q (q (w 0x1f4c5de806d0255 0x600088ce80af 0x23c2045c06d0fa5 0x49e38c82b90106) (w 0x2094c68f0921 0x22fa000c57b1046 0x215c0ed801f0182 0x1ec45a5828b03aa)) (q (w 0x1e6439883e9056a 0x2d32117c8230216 0x1e64398890704be 0x233c11788230216) (w 0x902117c5831022 0x20e430c86b10fc6 0x6c4255863d0c82 0x1be441242378516)))))) (q (q (q (q (q (w 0x191c49886b506a7 0x3d40f780c90baa 0x8bc00041ef927e 0xc2c0f7422f8af6) (w 0xad43d881d50516 0x1e6439882db07d2 0x1dc20f7c8230216 0x1cc41f481d50516)) (q (w 0x624411810b0f32 0x171c41581ef0e62 0x218441241ef8b42 0x7bc467439391e6) (w 0x42bd822f0746 0x7be0bb874a8003 0xb02117cbb309b1 0x44c160c1e9052a))) (q (q (w 0x2a6a1d1c57b0002 0x208c0f7831305e6 0x15ec00083a30fa2 0x42e411810a83df) (w 0x15ec0f787990af6 0x1e620f7c2ed119e 0x7c43d8410b8216 0x20143e888230002)) (q (w 0x2752000c57b0b92 0x161c00041f185f2 0x15ec085400183de 0x1641af40018002) (w 0x23045d7883c8217 0x2d0a1d1c60b03df 0x9d44d24429879a 0x4f404686fc84eb)))) (q (q (q (w 0x22a046c15102aa 0x734598408b80f2 0x14be42b881888cb 0x2a922c3c6c30ab1) (w 0x19e401e45b18dde 0xd0452d403d8c2a 0x182e0d5829a8c07 0x2be2323c0d712e9)) (q (w 0x13c425f466981b6 0x19f62728a44897f 0x2a62325c3890c95 0x5e43ca46ef857e) (w 0x1dc60ca88f48edb 0x18a3cac3210f8d 0xae427b406385b6 0x1f1e18f8b3489ef))) (q (q (w 0x234a3f1c17d1555 0x14145a248258566 0x1f2628287c89133 0x2a02469c31f1635) (w 0x6c412048f185ea 0x1d663ca87588483 0x8d247cc2db1715 0xae43f14235819a)) (q (w 0x20960bb88248fc7 0x15a247ec17f14f9 0x13a483c3cd0a8e 0x1864120491b8f56) (w 0x11c4418493191e6 0x14e429a8b629063 0x17b62f685f492eb 0xa7a4d2c13d02c9))))) (q (q (q (q (w 0x15d44c14a81835e 0x12921ccc0f30732 0xd0408544a582f2 0x15d61e58ae88217) (w 0x1cba54cc0ff1785 0x109c2074a9b8106 0x1dfe46e877e9557 0x17e408e45878b0e)) (q (w 0x289651284969583 0x2ba604280e302a9 0x2be623b809702d1 0x25c0b483ad0159) (w 0x2c06126821a95fb 0x11ac1f7859b0855 0x12ee00e84ba8857 0x1842146c28d0539))) (q (q (w 0x1194455461187e2 0x256a232c37d0af2 0x3543e9495b81aa 0x104417b8610961f) (w 0xb6c41f8b090af2 0x2184232461181e6 0x119623380f3107e 0x59a51fc645147d)) (q (w 0xebc1d6825d173a 0x2cc600088c89637 0x103a020c0410829 0x1c218fc31f0642) (w 0x1842038c1b10356 0x20fc07985790082 0xb6c14580708083 0x4fe09f801280e3)))) (q (q (q (w 0x11ac190c3ef0821 0x18461f88b4e881f 0x24d259ac175173d 0x29a5a1c2f7039e) (w 0xebc00740a78122 0x3dc4fe438f871e 0x16fc20681a093fb 0xbd42ce8a31055a)) (q (w 0x27f443088bb0bbe 0x133c15141a18516 0x189c51b440d8dc6 0x1676145880c899f) (w 0x18c608e8631155d 0x5a2371c3291435 0x25457e8161085e 0x17ac00f8b22885f))) (q (q (w 0x8fc55286a90c36 0x7e0ea828b0362 0x260c15785731569 0x252211fc3990aee) (w 0x3cc11f43998652 0xf2c24f423f83aa 0xb8e13982e2893f 0x59a214c4e50851)) (q (w 0x6043a34a37812e 0x2bf60ea8392956b 0xc7e18f861116bd 0x2896430883f1449) (w 0x15062dd82490a81 0x5ba5a2c0db080d 0x221a5a7c5db0c0a 0x3d45a448878a6a)))))))))) (q (q (q (q (w 0xa5e14b8aa49693 0x2d5e037807b0d3d 0x12ee4c981b70975 0x2762a3809d04b9) (w 0x1261b3804906b9 0x10522a3c45f15f9 0x23d2078c0f1068a 0xaa4265418f831e)) (q (w 0x2d92265c8f31342 0xa044c448f584d2 0x264e2a184d29313 0x4723e2c5d10f89) (w 0x13a426949a1818e 0xf5c2a6823296b3 0x247a119c20f06da 0x764551491f839e))) (q (q (w 0x227c4af41d985ee 0x128a4afc11303d2 0x16ca223c4470322 0x1fda2d9c52b05d6) (w 0xd2c20c4aa39662 0x127e239849e96bf 0x2d7a3dbc7b71645 0x11d43a54b5f88e6)) (q (w 0x544015808e96c3 0x11cc53d402b82a6 0x2d9623a873c94f7 0x2e241928a3316d9) (w 0x3c009800914a6 0x114e0c8845296ef 0x115c24f4b7d8b92 0x1fcc0008af688af)))) (q (q (w 0x111e2378446893f 0x2f1a454c8a90e79 0x2dfe2e4873d08ea 0x2e2620f84750211) (w 0x111c5bf8457001d 0x242e484530b92 0x111e2e484470026 0x114e23485390b85)) (q (w 0x314091801d0805 0x1a3c44a86990bfe 0x6660cc80ac88af 0x244c37881eb0de5) (w 0x144c2558a670a6a 0xbae175887683d7 0xa0c2e10281 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,1135000021944164437),(4,119860593524869),(5,1044936280432255139),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(15,486445391383273513),(20,127557309087877),(21,66498447197157976790220944),(30,15348082927576656674823),(32,124825354434387695450136580),(36,127557309071495),(37,67102393472023290715431047),(38,113260906021007),(39,761166616981053492),(43,614073875976925149342383358084),(49,885524789128048197636),(56,51509734987502575367690101888523583492),(58,936845490254913669),(62,6789163015433339699345),(69,136349710696585),(70,614084758006532751171349897364),(76,6862963503626974257287),(78,72845418439608621499465887),(83,62870046294216368882516103),(84,62870636590030026458628232),(89,2619671858843062804484),(101,120960574496901),(118,1062184593820167800035664404501),(120,12618036868861837647879),(124,25994340200031293565616132),(133,114362363207689),(135,3449191),(136,117658348609669),(141,8412530502476195242009),(144,10330320810210796642311),(147,127554691555352),(148,1873550777609060432),(159,999920077381402771),(160,1139515171880034451),(171,4612122919274463871008),(172,8560118009301034107025),(189,716156463458975889),(199,123709958094993),(201,77380144848956866029813934),(204,8301971678658546483336),(205,16980517069),(206,1153022671489073213),(207,1616859344019447902),(208,4605525852409051265916048618507919395421044740),(209,218259904036963),(220,10773348923201055662084),(226,810742502202318980),(227,1026915284316102788),(228,1026919682362613892),(229,1026919682631049348),(232,402911936794567094396327479338964495679492),(235,10920936384940078211079),(236,549499634591768623),(237,463918595878305799),(238,262474118076930293647676858374),(242,9445746376822331130018),(243,126455515504774),(245,4612194981816908365865),(247,762659319474357767117593583620),(248,12617998495),(253,101716705206406),(254,1121523314164293729),(256,136354543149262),(262,1806001728584532012),(268,4612194981816908029993),(269,102266259734690),(274,4575269945379467411493),(275,11363685274753373192237),(279,1080991469421314214),(280,125355601207437),(281,8892375605099149762725),(282,8191345248616664211603),(283,11474338740140002156585),(287,463918595072925721),(288,886454532439467931273647169540),(289,1612345298225864751),(299,12416524312),(301,131401304367238),(304,15237560097920202039335),(306,1711436585126035507),(310,33853833920188962826453008),(314,72845455265533977341075592),(326,1387141674538803220),(331,107598382906348208862437427),(332,37782695435645196773670965),(336,30528513261090075635253253),(339,8376944688194368188018378387767378),(341,170428396429350),(352,1116994422614433833),(356,1117010915759415428),(357,136355616866513),(358,61147003104704680988997221355635703874),(360,77378189259869829949776020),(361,8744801651410431770822),(365,67),(367,1153022670549541009),(369,1139543209560907938),(370,8302030241950336450612),(373,1139515721770090655),(376,13134545706772720951337),(387,1157518020081016917),(388,1121528813467279513),(389,3468379744108309454855),(392,1153025970829459609),(397,80273342496835),(399,15090976935049859096580),(400,1540282755714834454),(401,125359158239381),(402,887298196832829572),(403,896305396087570564),(407,97926090784100854744162325),(408,1459221259950268420),(411,1044961021927227590),(415,1026937276964839556),(419,1468220762757849094),(420,1468229558850871302),(425,15939599230480971186214),(437,15053020595190753755202),(439,923326993851793540),(441,262463237744553761984097738756),(442,932334193106534532),(444,1860038328989302809),(445,986377388634980484),(446,1540284404713701401),(447,119860593524899),(454,15385048483766427336781),(455,1076480171736342663),(457,1860048775423967270),(459,12618969113984703447062),(460,13134969048988199067689),(465,960734561463297069618152284164),(467,1612345298024800335),(474,131957435981998),(505,11363649242107861958661),(514,120958427021465),(518,8458527442285725207711897794977828),(519,188022595969046),(532,1153054011261837488),(533,1891562427138105370),(535,37222724788103240020365959704943403144),(536,123709958086810),(547,1139534415212953804),(553,1720437186572705854),(555,13023815693936053395461),(562,15238055566997742870553),(575,123160269340830),(576,1008928925903593630),(577,77379554336947332837556383),(582,846776246755074196),(590,87421241950355),(591,9335034403677772824780),(594,9445746397716005126303),(598,1878069770868924493),(600,8302025743298779676831),(601,8302030248547540205592),(603,34156213174253781957345348),(605,881497936505247464562423439365),(606,13134644792563807584292),(607,132506520756388),(613,15237506057473788264511),(615,277332120402588641210264829996),(621,1071984270166909094),(623,7748497031952146771630088902131764),(631,1153058409979617464),(635,9445872469364620648601),(640,614087781132905173920030982280),(641,1128048431529247698034855224357506293546687880038613090342),(645,25636462686),(646,6973432260398871388180),(647,115154353777909426801123369),(656,277331515939669825596911108140),(657,108202661339683947062591529),(658,136354408882380),(659,9445818463007429730480),(660,8560316187477793742984),(663,594280736224135955935230500884),(664,1135037413527748780),(667,1612350795918622767),(670,1720442134777831503),(672,945896811228035281817214500927),(675,1860109249234657321),(676,131957436235982),(677,131957436039342),(678,131407076245678),(681,4612122915425703108628),(682,72846082495376425185706143),(691,1153058409308160169),(698,1013430876330262687),(700,1860038328989302806),(707,279807698323486957053413761044),(715,1711436585126027349),(716,1711436585125765173),(718,1387164214594281513),(719,1540278906014343187),(725,1711436585126035516),(726,1860096054423994406),(727,15385147558008279416877),(728,34156213174254881670037540),(729,1153060609002799277),(730,32040223973969267557703684),(731,10625833520155381211160),(736,210014103650363),(746,1751936540138848260),(747,8191210140627843072147),(748,1751958533056086060),(749,1787965337157812228),(750,4612100396326377136148),(751,1823994134176776196),(752,1842008532686258180),(753,4612235513113841639501),(754,15385147560759206117436),(755,12685000866),(756,14362615894),(757,3547445),(758,154484739457046),(759,8412404431376664789092),(760,7932928713543084351635),(761,9445579743635648561311),(764,2892057),(765,136348636086288),(766,3514649),(767,3547417),(769,1044962118418350151),(771,3318049),(772,3350817),(773,11363464594523139973161),(774,3252517),(775,1612356293946564646),(776,188022797295635),(779,1337631218984419376),(780,3481897),(781,3547433),(782,1769972931565568044),(783,14352044320389790793794),(784,1783483730447679532),(785,14499618272979467206722),(786,1819512527466643500),(787,1842030525603495980),(788,15503966423),(790,3350833),(792,2213847997219260776468),(793,1531274456545517588),(796,14056905428455328612372),(797,14020088513050473963612),(799,3137847),(802,3547447),(803,8117414157133347430533),(805,418872699906048006),(806,1116972981131706408),(807,1020100375804530819952653279273),(809,3252549),(810,3318085),(813,3252551),(814,3318087),(815,9445818456959310471328),(816,14942340130748496445506),(817,9445818437715709124753),(818,14610298737421724516418),(819,123314344747336099095494722),(820,84122639843412),(822,3481969),(823,633901471333153050184327233708),(825,14020088513050473570349),(827,936832844864536709),(829,136897519493157),(830,132506654990502),(831,99516473852051),(833,1878068121400131634),(834,80273342496875),(835,262472305979671137239970709570),(837,756685010740740136),(840,309514329740841444447195701270),(841,309519165960682797818697875488),(842,3514721),(843,1026900988382969956),(845,954843394345042004),(846,1134987379439861884),(847,1080944183911415920),(849,1724931989905834064),(850,3449189),(851,3481957),(853,2535581006945671939854045827956777),(855,3468402264857574031380),(856,3481959),(859,3468402264857574285337),(860,33853944789819434383802372),(861,2271904730338006202848682145497134),(862,963850593599782998),(866,4612194981816907989030),(867,3800484180132679155720),(868,828750302635278469),(869,10920688686960707051537),(871,1860053722890649650),(872,1035908187637710950),(873,1121489226686472340),(874,684627416702812184),(875,4612194978517433884692),(876,12027628455864977121286),(877,810728206269186100),(878,107605761626495690282967060),(880,1715933587817988144),(881,1603389776487833701),(886,1724940787072729168),(887,1121493075581239449),(893,30528992813381748808515604),(894,136354073264332),(896,4612194980714644938793),(902,1612380483202375781),(907,28412966877236173258014740),(911,4575269946479180365861),(918,117110337642646),(922,13209264933140576059430),(926,86871217586308),(935,1026940575633997924),(937,197365692940310),(939,1724930340168384534),(940,462804790350093481308189430282135533568004),(941,1085491218543354009),(942,170430141087763),(944,4612122914324513988628),(946,136353803935839),(948,12148088985),(950,1013428127954239647),(952,1013431976714248337),(953,8117553768722198593676),(954,1080990366486618164),(955,9445818456959444689056),(957,1720437186371412047),(959,15385071001762416369684),(963,423386199433396246),(970,32039670540121858879045636),(975,1914089222039158820),(982,10330559500991047294984),(987,267425577478387965482737369108),(989,855787295642746929),(991,1747442840008957956),(993,15385147566807594008612),(994,1085491220154384592),(995,32040297760945562395926534),(996,279807395833728110513388732462),(997,27808430103891370167156756),(999,102266460979345),(1001,136349240836228),(1003,1787965337627713540),(1009,9445579735388841566361),(1017,981902380337037398),(1024,36876406926329292692013126),(1030,11363649245956354228265),(1035,119996218070688392208875524),(1040,15089733912412425437188),(1042,815244452159545492),(1044,1612349146650951721),(1048,1117016417612955807),(1049,210015110283326),(1050,1540282755446382614),(1051,210013029818430),(1052,3416421),(1053,16711999623),(1054,1387155418501259289),(1055,3383639),(1056,3383607),(1057,2287634973514098982932),(1058,3136225744846726570006),(1059,3416445),(1060,1589839396126556220),(1061,37783433354953239219109968),(1062,4612172460519766794272),(1063,37783433323428041827393568),(1064,421967749281312230811522458248172875595780),(1065,1720443784716410942),(1066,127008694296791),(1067,3800484189479333339156),(1068,1013432525396541492),(1069,1540282755446104086),(1070,170428463489046),(1071,1531274456680013844),(1072,3383679),(1073,3137917),(1074,6936791011218947203212),(1075,84122774044758),(1076,123709488226454),(1077,13614260143428863828028),(1078,37783433377478385121067088),(1079,6308091860250353609142682482032660),(1080,1482876),(1081,141303955292256),(1082,4612122915425703338009),(1083,105014904504479),(1084,828749752879464584),(1085,105015844151461),(1086,16644317280),(1087,140754200363161),(1088,3449175),(1089,12416393256),(1090,10805780576),(1091,1720437186975457367),(1092,4501501003276764282912),(1093,4058720597062372016160),(1094,74961075454363176883257360),(1095,3121461),(1096,48664835593099931642683474),(1097,140754199969961),(1098,3416405),(1099,29319919527918515348176916),(1100,309519165997544756919495245870),(1101,1878030185027371028),(1102,15503909014),(1103,12415467544),(1104,210015110414430),(1105,13577366650333441073200),(1106,3449173),(1107,250091696365813768841123405844),(1108,8302003191211621400708),(1109,14094852763866106617878),(1110,210015110414398),(1111,122060220391559),(1112,101165338640520),(1113,7010478905023045746830),(1114,9187307310002356355124),(1115,1720442132025958439),(1116,120960574922900),(1117,6287809440369762416709180925820934),(1118,262472003526792244406432153644),(1119,2150190464162502338077017799442436),(1120,1387155418031357977),(1121,4612194985664729186352),(1122,3023207),(1123,16711122996),(1124,2072660),(1125,8855391997672062066729),(1126,262470492037476332793191841836),(1127,2072628),(1128,968383332164452484),(1129,262474421489161483201370275844),(1130,846777896827879487),(1131,136899466526743),(1132,127557107761288),(1133,12147957896),(1134,3416373),(1135,67101729398244386517762198),(1136,25692699239112873404039188),(1137,71939646596699985308696598),(1138,14429708423),(1139,14295867539),(1140,4612194981816908349520),(1141,3514709),(1142,9297843613625530097688),(1143,963858841211764822),(1144,60479716868155),(1145,3383655),(1146,10920981420936351916049),(1147,13134644792563942072388),(1148,6937351638104046737235724407554052),(1149,720660063086338184),(1150,1153045213557809305),(1151,4612194985665198800944),(1152,1715940185089040446),(1153,57430913245237297223557265),(1154,118207768879236),(1155,9445818460806728515759),(1156,855787295642878097),(1157,1391681012522254396),(1158,14295867540),(1159,36875853429412795251048468),(1160,4612122915425703395350),(1161,4612194984565821653040),(1162,4501514520122959978537),(1163,828750302635163781),(1164,554661822473859659052858130574),(1165,810740847498403892),(1166,1715922041267961924),(1167,262463237744544753136515039236),(1168,549490835746865190),(1169,1612350795918647337),(1170,6896281739058667973788143892611076),(1171,1661854653530554404),(1172,1878069772278267964),(1173,169328817643556),(1174,123314603042287727034376258),(1175,139102919516319),(1176,1052373858783932616013489971204),(1177,421967749342159459622477478531062644752388),(1178,170428463489062),(1179,4501442454832206561312),(1180,3121495),(1181,32644723813277031559643172),(1182,3514711),(1183,3468379744108309430294),(1184,10920927384338698674214),(1185,1540282755446382662),(1186,1711436585461653596),(1187,10805772312),(1188,13134568224770857803817),(1189,309514329408786528776199782420),(1190,37783433305411993916112928),(1191,9445818464106941382829),(1192,633901471333153050184327495884),(1193,6936768500367971418221),(1194,14020088513049064480837),(1195,1153022671489089695),(1196,77682671415708311308050484),(1197,8117526762517664358547),(1198,10330613552982870114321),(1199,11342651542),(1200,34155733495824480477544465),(1201,37783433354950489835864084),(1202,76473450466207301819949201),(1203,117658348167263),(1204,945843016316674879737429860401),(1205,8117414171977224282252),(1206,37783433354950489835978772),(1207,15200680126069894455316),(1208,1711436584052219964),(1209,11363577184513824161817),(1210,4169464099250867585028),(1211,10330613552982870097937),(1212,12987016787981905371153),(1213,13577312605488041033805),(1214,2810165),(1215,3210116313280252510233),(1216,1540284404713824326),(1217,3210102802481169088534),(1218,1261030437799796743),(1219,32039854985043497655459884),(1220,7010609525905987723409),(1221,3579082729299630407712),(1222,170427859386390),(1223,14899929223),(1224,1540278906014556182),(1225,1085495069048955078),(1226,7674638263316085088398),(1227,1711436584052031539),(1228,15089819494550180372486),(1229,138549270880380),(1230,12987016787981436035104),(1231,8117553784115428581524),(1232,10330559516384881221654),(1233,828749752879464596),(1234,8191340761509778415766),(1235,1720442135448969310),(1236,3137895),(1237,1121523316177813670),(1238,1607853794636169276),(1239,25636487227),(1240,123709756727494),(1241,4612122919274463854624),(1242,981897982156111924),(1243,517249969098023311461261407400700556984364),(1244,1612350795918647366),(1245,1657386792527913008),(1246,18777495616067495222851165422361100332),(1247,77380144632757691073429663),(1248,9445746393866908729503),(1249,9445818456958974943392),(1250,1153045213625295008),(1251,1153045214363574432),(1252,101165808427141),(1253,14020088513050473963580),(1254,1153058409979633848),(1255,828750302635278471),(1256,77378189223836085262745759),(1257,2941239),(1258,104466222637215),(1259,8117414171977224282260),(1260,1080990368634101844),(1261,127558852092039),(1262,4612194984565083340848),(1263,1153022670414536765),(1264,7637744768020833730696),(1265,1612349146651205670),(1266,1044962121102721159),(1267,14942340134597927993410),(1268,118208171507859),(1269,118209647992979),(1270,136351925542928),(1271,125355130912784),(1272,1585320401255964704),(1273,6494033124651959435400),(1274,29319919527918514005606420),(1275,1026918033095172228),(1276,1612345298024710185),(1277,1117015317564457119),(1278,1396163716596441095),(1279,12987070831176964505632),(1280,1585320401323090000),(1281,12581165902558564524052),(1282,1711436585461653564),(1283,3910984495093021786156),(1284,208915598762076),(1285,126035128889805808591347748),(1286,2941237),(1287,968387732626989206),(1288,1711436584052031547),(1289,1612345298024325127),(1290,10330559509787811454981),(1291,131956831281231),(1292,1459212464192790532),(1293,1603340847884836932),(1294,1612345298226110505),(1295,25636356155),(1296,101167217803412),(1297,130857454854359),(1298,124834577819939200553312288),(1299,136349710721158),(1300,10920927381589449711621),(1301,18135842874288826065534996),(1302,1396149423549333526),(1303,1720442134375030846),(1304,210014103388219),(1305,8043748802220791185540),(1306,2271899778577775274351287710793772),(1307,67103020796430335752749201),(1308,7707949547534089733677800754200668),(1309,9150521906050125414545),(1310,14610298741271156064322),(1311,170982246170686),(1312,139104865722574),(1313,9150553446643297149060),(1314,1085495069048955046),(1315,13577366650332836921392),(1316,12987070831177568526368),(1317,12987070831176427241489),(1318,132503634845858),(1319,15302140004),(1320,1153024871049330833),(1321,1080983771162443888),(1322,1711436585126035547),(1323,14430101663),(1324,8560316187477793636484),(1325,1044962120431894662),(1326,1589821251701473300),(1327,8560316187478465282246),(1328,29319919527918515347783700),(1329,15385134050510213890067),(1330,936857587298787463),(1331,1720443784716410974),(1332,53198639737299335484866695),(1333,131957436063918),(1334,1468220762757849127),(1335,1396172512689307655),(1336,130857387729111),(1337,140754199847065),(1338,12544240884268098854917),(1339,262463237744553761983627837444),(1340,16712081592),(1341,1153045214095073440),(1342,1153045213557817503),(1343,4612194984565821636688),(1344,11363433067675876753413),(1345,6198822165229935296552),(1346,29319919527919614859411478),(1347,1724947384947671100),(1348,57430433512784046031290513),(1349,6789122482486937452679),(1350,238047623168022),(1351,828750302635262087),(1352,8412679160296561352741),(1353,1121527164670107745),(1354,1540282755446358041),(1355,12544200348022960726041),(1356,6641544022998964535348),(1357,1080956828496298008),(1358,1044962121573073092),(1359,4501514520123564343376),(1360,3579082729299831341076),(1361,16980574422),(1362,1603340847884836900),(1363,4612122917624860639254),(1364,1153054010859307168),(1365,12617996335915704442950),(1366,1540278906820018201),(1367,169328817643540),(1368,1878069770667573301),(1369,1121520017173348512),(1370,126454642909286),(1371,1121520017173348505),(1372,9445584247235275931807),(1373,1153045214564941977),(1374,1153054010859307228),(1375,14765695109),(1376,1589788262325731348),(1377,720660063086346373),(1378,14429773959),(1379,1040453574142976135),(1380,1860034480363323417),(1381,136904701567144),(1382,596758434119235748101247860910),(1383,14430101654),(1384,1013411081497002132),(1385,1400686560898859058),(1386,136904768757913),(1387,1878068121400131637),(1388,1153045214564941983),(1389,136899466543252),(1390,12987016787982039588881),(1391,56826302716434799616319641),(1392,1044962120297414791),(1393,67103020796430335752716423),(1394,1013431976714674336),(1395,9445818456959444811936),(1396,8117526762517664243845),(1397,15680241429891399680048),(1398,7674768869354546274440),(1399,8892253978219376681096),(1400,828755250437603473),(1401,422001312409900257559334009408367641116678),(1402,828755250907390102),(1403,981901280825409620),(1404,68009715161141307633746065),(1405,131957436039345),(1406,1860048775423967273),(1407,4612181467719021535264),(1408,860289795288826018),(1409,1720435537305329726),(1410,981897982155882520),(1411,1540353673946374166),(1412,1860038328989499417),(1413,28412966877232324765974536),(1414,14020088513049064284205),(1415,1117009815576559748),(1416,1008926177124515936),(1417,17181909161),(1418,3579060210199834181654),(1419,3579060208550566739990),(1420,16712081577),(1421,34730280319139297086324912641604313230),(1422,67077121941551),(1423,1720497661390233703),(1424,15976740414958627766294),(1425,11363649242107862130708),(1426,574473093789347045242760929446),(1427,1720443784515035223),(1428,12544348973408069525524),(1429,1067474069577007252),(1430,990909029970133125),(1431,1396163717401845785),(1432,2072663),(1433,140754200355000),(1434,76472675441733133778714769),(1435,828750302635278483),(1436,828750302635253896),(1437,1396172513494868009),(1438,8560118005450527793189),(1439,4612194981816908103728),(1440,4575269945379467411500),(1441,170427859460137),(1442,120960574849177),(1443,140754200338616),(1444,1787976885251268612),(1445,1337625720956297257),(1446,463926290513526825),(1447,19948493616846533948391428),(1448,6789122482486937550995),(1449,60150036960040899428024454),(1450,231997674965759239698600960165566782870690562478080018),(1451,1080956829100482672),(1452,136905171460294),(1453,77380144641767089351426207),(1454,119989023840511190087385094),(1455,15101255887),(1456,136354543165655),(1457,3763487110841554223108),(1458,8302039254093500825732),(1459,10920792269752002215943),(1460,3689691126247949647876),(1461,1319008),(1462,1085494518890414276),(1463,8855450585157538005104),(1464,1819512526996881452),(1465,855787295642878105),(1466,1657386792527716423),(1467,557138912068617926374031491174),(1468,1783483730783322156),(1469,59847953106111429574983815),(1470,16980385997),(1472,14610330271413866733609),(1473,119688268305299409180672066),(1474,1135026966690889852),(1475,1135030815786934396),(1476,68010305569562547274793094),(1478,981897982156013608),(1480,1387176309222187044),(1481,8264952076524132671509),(1482,8412399899736201928725),(1483,8412526029114077519893),(1484,53199193144132843315757192),(1485,1008890439170834528),(1486,783720904035393691),(1489,10625833546546344632344),(1492,15089819494548301324294),(1494,1085498917272559790),(1496,103915728478370),(1498,9187527986387922763828),(1499,4021867623168180912174),(1501,1544796801508032550),(1502,1116980129031184516),(1503,13577312605488510509093),(1504,1121528813467713696),(1506,123709890871443),(1510,2150183032292206961375767458684948),(1511,126455716831366),(1512,1117016417277452494),(1514,1603372184301789285),(1515,70126183868677649702387846),(1516,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693846,get4 s2693846 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693846 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ea170c2d90c15 0x69c26c45c3878a 0x2a305c763069e 0x1154572497b8506) (w 0x2d760608b5c95cb 0x27c0bd81450ee1 0x5a40b2841b076e 0xede10a800d08ea)) (q (w 0x1de40b485470c25 0x97c14380a303ee 0x14340ea8059061e 0x4cc0068af10d16) (w 0x5f415e812f0176 0x28e00380110e32 0x22cc0b2847b013d 0xa2204fc215001a))) (q (q (w 0xc3c18985cd12be 0x10f4051809f0286 0xaf42bd812f0f02 0xbcc1db87670efa) (w 0x1cdc0be82150422 0x219c00680110d7a 0x2bd204fc719000e 0x5f43a880a38572)) (q (w 0x1c38c88670e6e 0x1c6204fc09f1676 0x15f43be40a38146 0x28c34582370ed6) (w 0x4439b817d013e 0x1c640038867001a 0x1c2bf87d2813f 0x27c34d800d0022)))) (q (q (q (w 0x27e00680070022 0xaf4097800d0cd1 0x1c6439b817d0efa 0x1d4c49140a387ea) (w 0x13fc34b868b03aa 0x34003801109e6 0x13e434f41438516 0x3400380110286)) (q (w 0x3400380110fa6 0x1daa051c0a301d2 0x1e0434582190b12 0x17342e281270ef2) (w 0x44051877d10fe 0x28e38c800d000e 0xabc11b857d0ed5 0x19aa0a1c1d50516))) (q (q (w 0x1de41ff84670726 0x164c09785cd0176 0x2b543b3843d07d2 0x75400087810e32) (w 0x1a5c10c87788423 0x3a410884f309f2 0x1c008868b0286 0x1c6439b817d001a)) (q (w 0x28c3af80010f02 0x13fc093409f813e 0x1c643be82bd013e 0x28e15e8a78813f) (w 0x27c3aa85810ef9 0x49e52e8490813f 0x22620a1c62d04d5 0x13a4117421185ee))))) (q (q (q (q (w 0x8540d3809f0ede 0x131c53684c4845f 0xae621b8a548513 0x3400380110fa5) (w 0x14362c08754876f 0x1e022a3c56d0f3d 0x144c34b462d8af6 0x1c00887810afa)) (q (w 0x18d2334c3b7001a 0x1af6145862f1262 0x13a454983b514b5 0x44345801f0ede) (w 0x85610a800d000e 0xf240b686930ebd 0x20412f80150afe 0x13fc15d82070016))) (q (q (w 0x1a5c2c086db042a 0x15ec3c0857d0cd2 0x3400380110a9e 0x8bc1db81a7034a) (w 0x2c4a005c54f076e 0x25f455641a78b9e 0xd044bf875e842b 0x343058a5b0afe)) (q (w 0x1b4410c862c876f 0x153c11783b70c17 0x1a2c15b86db0362 0x1c0058767034e) (w 0x182a117c011001a 0xadc36d822f09d2 0x4400680070d16 0x8be0058767034e)))) (q (q (q (w 0x144c0d3801f0d15 0x13a4368857b0f02 0x1d9c2e7822f0b26 0x3400380110016) (w 0x1c00886970a1a 0x6144e0400b801a 0x2e2be800a845f 0x14d42ca886b0ab1)) (q (w 0x111425143b78a26 0x1c00587d2888b 0x107a005c00d0022 0x1436482800b064e) (w 0x118c23488990b49 0x134c12a854a8c17 0x13a43e9462d89b2 0x2c1ba83270c5a))) (q (q (w 0x16043e946698a9e 0x1c6632d82888d27 0xf041e283eb0cca 0x25bc53f896d11e6) (w 0x31c21e84ab0a26 0x1a7434d86970b2a 0x1bf42bd857f0afa 0xdd41bd831b0d0a)) (q (w 0x1b54204800b06de 0x19a436885350a1a 0x106218dc6930db6 0x2c4428683271712) (w 0xdec1b783750636 0x1ac41a9431b8016 0x179a1a9c6410c8a 0x21ec18c450d812a)))))) (q (q (q (q (q (w 0x13a452d46698626 0x1b4410c86968d0b 0x1bf456a84e909e6 0x2c1b7837506f6) (w 0x1cde2be87d28da3 0x23d425483e30029 0x280c1ff86150866 0x1a6c1f480c70efe)) (q (w 0x64437e85cf0afe 0x1cdc34b85130362 0xc6c3f986d10daa 0x2c1bd836f06ea) (w 0x1a742c2849e8da3 0xdbc1ba831b0da2 0x19c2368c00b06f6 0x151e1ff896d0a8e))) (q (q (w 0x541e482690abd 0xaf40c4813500fe 0x151c05d80c7160a 0x144c0d88a0b0d86) (w 0x1a742be843d0d2e 0x1fcc34d849f07d2 0xdd43688b110636 0x56005837b06de)) (q (w 0x18ec132856d0f6d 0x99628981b10c72 0x563e9857f0029 0x19cc16c81b51721) (w 0xd8c04083e68637 0x1bf427f81a706ba 0xc942a780150d16 0xdbc1ba837b064e)))) (q (q (q (w 0x1a4c36d40158016 0x11cc4c74015802a 0xdee237898e86eb 0x189451e85390b81) (w 0x17842ef85db0cce 0x14e4450449f8876 0x29e03480a68b83 0x19c61f482151079)) (q (w 0x1a2e274834d14bd 0x237442389971019 0xd561aa89928d27 0x278234dc1d51319) (w 0x11e420e46d1831a 0x255c5d885f28dab 0x2542f389888be7 0xb40de80a510ee))) (q (q (w 0x272a052c281004e 0x17ac373829b0ae2 0x144c55286a90d4e 0x116422580088ae3) (w 0x1b6e43b830e8d4f 0x53232fc44f0cbd 0x247a39bc0b5016e 0x5cc11a475385ae)) (q (w 0x13be2e584ee846b 0x2db23b3c46f0839 0x2b145eb4771869e 0x92c5bd477d840e) (w 0x92e0488919085e 0xa8a217c4510941 0x149a10fc221043e 0x13cc19b42a38a5a))))) (q (q (q (q (w 0x119c4d943378f4e 0x14b61d683e68a4f 0x1e7e519834b0011 0x18b41b683af0d15) (w 0x277c59f468b96b2 0x24042d343b7876e 0xc6418b82d505e6 0x165428983b704be)) (q (w 0x12a41ed8858876f 0xf4417248678946 0x21ae0bf886707b6 0x21ac253845510b1) (w 0x1e8242cc17f10ce 0xf4c4da486b8afe 0x216439d43d387ba 0x21662798ad487bb))) (q (q (w 0xf7243dc0d71585 0xeda480c7af0b96 0x11544da49058b9e 0x24c629c8bd89233) (w 0x7ac3d484e915a9 0x257e42c87a708be 0x2b542e783b71769 0x1cea4bec8590f4e)) (q (w 0x1eac02787a308ea 0x15fc3d0895f0f06 0x2aec480c8c71202 0x25f4134878292bf) (w 0x1e9c28986ff13ba 0x62c25383bf10b2 0x257c48087af0866 0x216422483d290b3)))) (q (q (q (w 0x257c480818b094e 0xf742bd82bd0f66 0x33456843d38b9e 0x216606d8a5887bb) (w 0xa4c3ae83f115a5 0x28f42cd89a69203 0x166e32c865b0c46 0xe5a311c7190c41)) (q (w 0x1c660ea8bbb06a6 0x1cd6322810f0e69 0xf461e883db1369 0x270c3bb82e50945) (w 0x12a423783d085cb 0x11bc48c43d18946 0x6444e182e507a2 0x153c257868a85cb))) (q (q (w 0xf462bf834f09d2 0xf441edc57d0f4d 0x159e15d856687a3 0x18ec2198ad90e75) (w 0x144c0f5850f08be 0x231c2ca89198b9e 0x1ea42a7877507b6 0x173c172495f8f06)) (q (w 0x1ebc0c883b692fb 0x173c3d4859112fa 0x25fe463857d0f4e 0xaec4af82e50f5d) (w 0xb962e7897f0b26 0x297c0c2839510cd 0x8fc1a0873b06ba 0xf4c38e85cf07c2))))))) (q (q (q (q (q (q (w 0x246c3d048678f06 0x1dd448c491b8afe 0x1e0c46385950f5e 0x1e9c17287a31236) (w 0x22d248cc7a90afa 0x24642a788670b22 0x1ea42bf857d1236 0xb9617287a3090e)) (q (w 0x15862b082730a99 0x218431d84df0f4d 0x137e347868d108e 0x4bc03680cd0029) (w 0x137a433c1330d92 0x2a6226fc8c70b2a 0x624433873b1392 0xcda433c0a30f5e))) (q (q (w 0x137c24883bf0c76 0x298219bc8c70b2a 0x1ea226fc43d07d2 0x22d61a0834f1372) (w 0x1ebc36f88f30832 0x124248cc57d0f4e 0xc52424c43d1092 0x2c8436f491b8bce)) (q (w 0xa4448f495f8dd6 0x254e0d489528523 0x1f1a365c2690d95 0x26ac21f895916ea) (w 0xd044fe81cd066e 0x216c1cb87a107de 0x1eac41a841106fa 0x119c46387190f52)))) (q (q (q (w 0x147c503433781e6 0xbdc37485a50b52 0x1abc3c380ed05ea 0x15fc3d387a1087a) (w 0x1eac23380f30afa 0xaf438e88c70b2a 0xbdc50343978f62 0xa44156485b85ea)) (q (w 0x20cc37c86450562 0x16942d4851f10b6 0x25fe2ca87ab0f3a 0x1dd4143894f0cdd) (w 0x1bfc29983bf1526 0x1a544ae88a10922 0x1b7c37485ff10c2 0x231c2d0897f0dd6))) (q (q (w 0xaf438e82bb0f06 0x16fa4a7c7a70f62 0x1a3428f886110b6 0x454524884d129a) (w 0x1e8405f80c5129e 0x15f42bf85910f4e 0x231c2ca87ab0b1e 0x163e3d882bd0e3a)) (q (w 0x1e0c0f58acb0f51 0x28743ca4591918e 0x225447981d707fe 0x147425a832d0c36) (w 0x49c34c868f0d1a 0x15aa093c4911096 0x16b44b741d78ac2 0xefc0eb851105a6))))) (q (q (q (q (w 0x12ac39d8a57024e 0x1e8456587a903aa 0x1eac2e684f90afe 0xaec3c188c70b2a) (w 0xe5c3d182bd0e3a 0x49e257858f0f62 0xaec09385910f5d 0xf6c1cb87a30f62)) (q (w 0x10f443541278f62 0x18a225ac8c705a7 0x1e8c25a812708be 0x261a2b0c7b1072e) (w 0x12b415885a50a3e 0x1ad43568645108e 0xd0407484ab0992 0x106420e87a70f42))) (q (q (w 0x1eac3ce857d0afe 0x75425a88c70b2a 0x1be439a86f2895b 0x12b43d444c98b7a) (w 0x117c23184690ac2 0xe5c3d184b5024e 0x49e3d882bb0f06 0x11a444c89190b49)) (q (w 0xbd43ce845f08c6 0x231c2ca84c905ee 0x7ac1ed43978f5e 0x1ebc0ea88c7072e) (w 0xcdc2c94397896a 0x1b043d384f30e3a 0x7ac1a988670dbe 0x1e8c2338bbb15fa)))) (q (q (q (w 0x1ec446387af072e 0x1ec453c81d5024e 0x29e43ba4337824e 0x49c3d884c1066e) (w 0x14cc2748a92866f 0xe5e3d883370f52 0x144c4ac89cd0f5d 0x12b62be87a7118e)) (q (w 0x1bc442382d30b49 0x49c25688c70b2a 0x17344e642d38f62 0x12d448c863a895b) (w 0x1e8c22f84ad0f5e 0xe5c1698b271142 0xcdc3d4857d0f4e 0x49c3d888c70b2a))) (q (q (w 0xcde1078b2485a7 0x1b7c47988b50d15 0x10f4027863b0f46 0x1eac275857f0f42) (w 0x231c3d3854f0b2a 0x12d62cd8288872f 0xf04279c8f310c2 0x18ec43686df078a)) (q (w 0x1eac3ce843d009e 0x21ac25585130b2a 0xe5c3d4854f0eea 0x231c16987830f4e) (w 0x13e3d8857d0f62 0x1ebc2e684fb0b25 0x49c1698783009e 0x1514337404f8f62)))))) (q (q (q (q (q (w 0x20ca093c5e705d2 0x4f40b342d38eae 0x26fc13985e6872f 0x163e4ab81770ac3) (w 0x164623380f305a5 0x1eba2cdc5331141 0xb542f389cb04e6 0xbcc4ab88470626)) (q (w 0x20d43c3873b0cf2 0x1d542be87a701e6 0xf4c38e85cf0b2a 0x1e943d888c70322) (w 0x138c09345ad809e 0x1d5425789cb0f5e 0x173c46385950b42 0x1ec402787a505ca))) (q (q (w 0x1ec418183db05aa 0x135402a81fa87b7 0xf6c18a84e909a6 0x211c37b88a10a66) (w 0x1e1c33c893d05e6 0x6442d680f3106a 0xf4c38e85cf118e 0x1ec402787a505ca)) (q (w 0x1e9202ac7b110d6 0x7ee3d8804f12fa 0xb940fd83d10f5d 0x7ee3d8804f0f4a) (w 0xb941e8c5cf1665 0xb963d8804f0f4a 0x144c37f826913b9 0x1e9c21983bf07c6)))) (q (q (q (w 0x1e0c2be8ab3094e 0x231c3d782e50576 0x61422f87b10b9e 0x7ec3d180550e76) (w 0x6145e0804f0f4a 0x1e8c02a845f0e76 0x1ec402787a503f6 0x1565608498809f)) (q (w 0x59a0fdc359080d 0x2ca172c30f0a1a 0x284c53740b38042 0x10641a084c486b3) (w 0x95426c43d38ae6 0x15242a5834f09c2 0x12061b6848087b7 0x16fa1aac4dd06a9))) (q (q (w 0xd5c20f44c58a82 0x1356462855689a7 0x1dca26ec5d10cbd 0x179c4b5450d8896) (w 0x152a2a0c2710f9e 0x40443c454984b2 0x16b62338a248aaf 0x8b6167822d1601)) (q (w 0x2da2053c3d9014d 0xb3e20083ff0712 0x1de2200c0150d3d 0x384200400b8016) (w 0x43c5465f81a6 0x43fb466f8f12 0xf5c1b3469f8fce 0x2eda37fc33307af))))) (q (q (q (q (w 0x924450471d858a 0x4ec0b347359066 0x1d562a080ae8e77 0x2a3abc57b1545) (w 0x61c323400b92f6 0x60e0c18af8830f 0x1c720a0c2f90281 0x141c26746478a0a)) (q (w 0x9061458240899f 0x150238ec37f16ed 0xec458d4541831a 0x1ccc06387b28763) (w 0xa2c43782ae8ee7 0x17440cb8aa88eeb 0x112423884a48ef3 0x1e0e0048400894b))) (q (q (w 0x1bcc08a88810821 0x119c29a89a71112 0xb1e1638a2c822b 0x29a3c3c0dd0919) (w 0x21c0a940a78112 0xbec43b85e70f2b 0x1e862248aba8f3b 0x1af400e80190df5)) (q (w 0x7545a5892b03ea 0x660d884ab0516 0x1e8e02f80c5023d 0x5623d2c1790e8d) (w 0x5cc4d241598502 0x111623884448f4f 0x1e6a3d4c4551709 0x65403e47ab834e)))) (q (q (q (w 0x2e1c23887a080fb 0x11c423b87a88f43 0x5fc3d084a9094e 0x5fe24388730e9a) (w 0xe561ae839514bd 0x1e860ea85350991 0x190402f86b10481 0x6c45a582af03ea)) (q (w 0x1ecc409828b0f53 0x5fc39985810afa 0x9023d7c7ab03aa 0x18f446e8b230186) (w 0x1ec632086b10c32 0x1d343b38b87045d 0x1ebc07480f30ff2 0x121c439817f0e66))) (q (q (w 0x18bc1f48ac88f5f 0x2b2c46083410ff2 0x231c33d87e90d0a 0x1eac0f4857f1076) (w 0x1ebc40e817f0e66 0x1a162288abe82ff 0x1c4a218c13d0861 0x130c45547ab82da)) (q (w 0x58c216845c8987 0x1a642d647af82a6 0x20ba2d6c5f50bfe 0x33c34e484b82fe) (w 0x7543ba40cf81ba 0x15f441740dd81e6 0x125c2db855c8eeb 0x24ea2dbc68d0d82)))))))) (q (q (q (q (q (q (q (w 0x2e04154856d0a2e 0x287c22985bb093e 0x20fc4308b4311f2 0x176c30285b71082) (w 0x119c18580c90182 0x24b40d8828b07d2 0x114e3338539086a 0x287c2ae8b491701)) (q (w 0x20fc430866d106a 0x23843178635065a 0x199c29c84531646 0x119c14583e9125a) (w 0x20d2229c4350362 0x18bc196883f063e 0xc2c4cc8b2311c2 0xc7e0d8828b07d2))) (q (q (w 0x20fc4c083410d15 0x127e274854f07ea 0x32406083c9169d 0x1a345918a010926) (w 0xc7c229849f0c5e 0x209c08987751026 0xc2c40e882f0faa 0xfa4425880708ce)) (q (w 0x230218fc28b0f36 0x17fc2f5811f03da 0x7b641a893f0d02 0xc7c399877301e6) (w 0x212c40383e908ce 0xc7e3d9828b0f36 0xfa407980c703d9 0x32445f41ed8516)))) (q (q (q (w 0xcb435e4453904e 0x3cc22988e1053e 0x75411b875d055e 0xfa414581db0f36) (w 0x7d400e82ce88a7 0x210430c88eb0eba 0xa7c31786350c6e 0xa2c0ed81d511c2)) (q (w 0x235c417449f87d2 0x7cc13480628adb 0x15b4157406383ea 0x30403186131082) (w 0x2ec3b980c70192 0x1e6c0ea8453093e 0x1ecc145831f03b6 0x19ac167406387d2))) (q (q (w 0x4bc05d84670726 0x3d43a682bd02fa 0xa2c0ed81d501d2 0x6c41f4884b100e) (w 0x2c5c3cd81af105e 0x212c403828b03aa 0x372167c79b07d2 0x6c416787330ee6)) (q (w 0x1f54413831f00c6 0x201a031c7b30f36 0xb3e0ea884b162a 0xc7e3cd867b105d) (w 0x5cc229c2bd0255 0x16416780e90e9a 0xa7c0fa87330176 0x190446e86191182))))) (q (q (q (q (w 0x1e6c0ea882f0c7a 0xb3e18f87b30516 0xb542e682bd137d 0x114a2dbc7810adb) (w 0x18d430c81f500b2 0x2ec0b985b71256 0x127c00e824088a7 0x18d4479861903ea)) (q (w 0x114c470829f0c5e 0x3a4079874d0e66 0x20b441782cf055e 0xa2c3cd81d500c6) (w 0x90618f83e90f66 0xb3e4258467100d 0x20fc4a1834109b1 0x138c145829f0c5e))) (q (q (w 0xc7e40e82cf105e 0xd0426b85331605 0x201c41f88611286 0xb3c41784e31096) (w 0x18bc2b6829a893f 0x1d341548173093e 0x734145882f0f02 0x173415e83108553)) (q (w 0xab414d82f305aa 0x20d434086450bd6 0x73418f87730552 0x2074167828b105e) (w 0x1641b142a98f66 0x18d40fe861903ea 0x238414f831f0652 0x24fc074874d08a6)))) (q (q (q (w 0xfa441784e30552 0xb3c0f687330516 0x18c4168241103a 0x212c403879b0f66) (w 0x21c43cd882f0cf6 0x3cc233871880c7 0xaa655c87e28483 0xb544c442cf860e)) (q (w 0x209c00180628623 0x18e08189ce8007 0x16343f480030ff2 0x9c34e431f856a) (w 0x1d3408089eb0256 0xc3fc82e7091a 0xc7c067858d0fd2 0xcc2067c99b056a))) (q (q (w 0xe7c298412b8c76 0x119c39a431f8472 0x114e30f87be873f 0x100224fc4e91539) (w 0x4cc4e48b3900a6 0x19542cb8a1880a7 0x138e1c18625119a 0x14c628982b91259)) (q (w 0x210441f89910559 0xcf619e84068adb 0x2d4a2dbc1791389 0x16ee20d835100fe) (w 0x11761b6837708b9 0xafc36988910261 0x8ac01881ca8263 0x14a40fe8209040e)))))) (q (q (q (q (q (w 0xfa41fe41cb89fe 0xe1c2d2422b887a 0xcc215fc43f0922 0x174455e43318ca6) (w 0xdfe1bf879e870f 0x14a60a6813b1205 0x3a30fc38912a9 0x2e621bac37b06ea)) (q (w 0x17ba1bdc5e70a82 0x92c34b40ff81fe 0x22cc09d81390436 0x21c07f81750ed6) (w 0x17be2bf88108497 0x194e23884770e9d 0x195623d84790e9d 0x2b233dc44b133d))) (q (q (w 0x1a5c02280510762 0x1a764ea821a8763 0x71c15282b71021 0x2ec5cb82e7104a) (w 0x10f43b580f30d5e 0x71e08980011026 0x5d40a38a890bcd 0x21404381c68d7b)) (q (w 0x1fec32a87ed08be 0x17bc3ee80890ca6 0x4e40328696838f 0x194c0ba81610496) (w 0x1c9c07f80890caa 0x2e2032c085038e 0x2440af8697019a 0x2140e3872701fe)))) (q (q (q (w 0x2e443b80648173 0x1d3a032c0870ed6 0x4f409c87cf0762 0x5d40b3873b02d2) (w 0x21dc03280850112 0x2752032c76b010e 0x19404a821b0bce 0x196043876b10ee)) (q (w 0x230205cc76b10ed 0x210446e896f12a6 0x187c46640ff8c7a 0x28bc201824702bf) (w 0x218447586eb0b7a 0x165431786370bd6 0x8c2888962838f 0x23040d488510476))) (q (q (w 0xab449a80ef038e 0xa2c2ee82d701fe 0x204c3fd827d0b2a 0x10cc2268bc50296) (w 0x2c403287c11016 0x33439380bb05e6 0x3543ee80d3009e 0x2e43ce821d0846)) (q (w 0x4e40ba876b0e9e 0x2040e440b9812e 0xe441cd80af0476 0xbe43ce85e70f9e) (w 0x1940ba876b10ee 0x4e406980b9038f 0x179c0a640b9812a 0x5d43b580950172))))) (q (q (q (q (w 0x1d3a05cc13900ca 0x10b40558391075a 0x1dac0a6814f045a 0x1ebc00087ec8393) (w 0x58c03286530caa 0x71a116c7dd02ea 0x8b41c880ab049a 0x1940b181c90296)) (q (w 0x354069879d02ea 0x1dac05c81630392 0x2e609c806502ea 0x1cdc0a5c2fb0bcd) (w 0x1940ba876b0172 0x10b41c8874e8173 0x2ac05a83ad029e 0x254138816702c2))) (q (q (w 0x1940ba876b0bce 0x22820e3c0b90272 0x20442e6880f0aa2 0x2254430868f0922) (w 0x16541ff896d0cd6 0x299c4d489f88393 0x107c24f83411012 0xaec2e6878f101e)) (q (w 0x11f40e485731022 0x1fec22f830f062a 0x1dec4c341c99026 0x26f4248422d906e) (w 0x1bdc32286951686 0x202c1f5822d0df2 0x8b62ee82d90f82 0x299c404849f1021)))) (q (q (q (w 0x8b41ff866b10c2 0xb0c407878f08fa 0x7243e782870502 0xe4422d87fb1026) (w 0x1d3c3ee8bc50702 0x354191845f012e 0x10cc216804f0176 0x21940a6816502c2)) (q (w 0x2e40e3873702a6 0x1940ba876b0272 0x29e0ba80a680cb 0x25b444a85510251) (w 0x1cea05cc43d07fe 0x4a63e7827d10ee 0xa420e3c10309a5 0x15844ab41c98526))) (q (q (w 0x97c0ce8018845b 0x62418c419d969a 0x2d3412f801905aa 0x13a440787971032) (w 0xaf42c98b4714e6 0x1474281424b8146 0x6458e825f0446 0xa2c5a681d5003e)) (q (w 0xd0414c424d8b2a 0x1f94565868b0fea 0x93440c857f09d2 0xb6c15e81e90312) (w 0x20b42e78803103e 0x12bc051824b0b8a 0xc340fe82088497 0x15fc0e581350d16))))))) (q (q (q (q (q (q (w 0x72e27f80a3057a 0x1b4c4e4805310b1 0x92c3cb84ff1536 0x62415e8113095e) (w 0x1b454540538146 0x92e2be880e83fb 0x1002029c0a300a6 0x13a138c1fd01f6)) (q (w 0x1604027429185ce 0x1fa2029c0530527 0x29e2161c7f90006 0xe7c32342f9856e) (w 0x1bdc16985a50b52 0x119c35780ed0dd2 0xc362bf87e481db 0x2b94191c44914a5))) (q (q (w 0x1d2422f8a7d0946 0x1cbc149830d03da 0x69c3cb85cf00a6 0xec60d38aca875b) (w 0x128c254846f16dd 0x1154191444d94f6 0xeb43fa8a7b089a 0x18413643238b9e)) (q (w 0x8a40fa8b43075b 0x2d2c5a687b10556 0xa2c0ea801f0032 0x8a63cb81b1103e) (w 0x2c4c1148acb1031 0x229a114c57d101e 0x20b406383e9087a 0x15f459887e5101e)))) (q (q (q (w 0x1fd43cb828b0afe 0x8a6589872f0452 0x31c00085530005 0x8a61148802889b) (w 0x11f621e8a751249 0x15fc3f28acb0a5d 0x127e3cb857d101e 0xc32269c43d07fd)) (q (w 0x23ac24f87f51652 0x200c11485c5105a 0x18dc14980530646 0x140e063830c893f) (w 0xa4c029872f093e 0xa2c591824a893f 0x1e5c24f830d018e 0x92e14980530e5e))) (q (q (w 0x1c3c0b687170619 0xaec55782d51312 0xb4c179850301e6 0x20b423380f30e92) (w 0x1f5c5bc430d8b8a 0x10f4063869113ea 0x4145ab877c893f 0x117c20c841d069e)) (q (w 0x1c3c0b68749093e 0x6a40da82d702b2 0x31c460883d07e6 0x15f42bf880f0fca) (w 0x207c145830d0fea 0xaec2e2882d0f9a 0xd6423e430d89fe 0x206450b80c70956))))) (q (q (q (q (w 0x15fc549880f0fca 0x14cc145881f0afa 0x23cc42088a106b3 0x2c340af447d90c2) (w 0x31c21e840305ee 0xd643f285bd135e 0x11f423184690afe 0x23cc43088eb0dd6)) (q (w 0x18bc31b85eb1082 0x16543e6881f061a 0x92c27f85c5105a 0x1cbc19188030452) (w 0x1d820afc29300a6 0x15f45484229818e 0xc3658c88c10497 0x15bc14383e51471))) (q (q (w 0x25dc1ff87050647 0x17ac2fe88eb0dd6 0x21d43c5830d0c6e 0x2c6427c85cd087a) (w 0x2594382430d818e 0x18dc2fe89770e82 0x31c2c18a911182 0x19bc17680010ec6)) (q (w 0x2c6427c830d0586 0x11940ea87de861b 0xd6623380f30af2 0xafc170880d0a41) (w 0x1b7c317868d0b4e 0x165416982f506b2 0xbb42f382c3047a 0xa2c3af87e105aa)))) (q (q (q (w 0x11f63ec846701e6 0x17d4331895d0e05 0xb4c1ac82f30e7e 0x1ea21acc46701e6) (w 0x2cc4161449f83aa 0x1f6423e83590a07 0x1734186878906b3 0x57c2bf8b1909f2)) (q (w 0xaac1d6430d8526 0x7d428282231686 0x2d345a587b10032 0x75414581b1003e) (w 0x153411c85628447 0x21dc17d893501fe 0x295c5ad82f305fa 0x10f42ee874505aa))) (q (q (w 0x1f743b58813018e 0x169207fc1d50446 0x9645d642398c72 0xaae17e85630ad6) (w 0x15f42bf857b01fd 0x29e427c85cd1596 0xc8c38440ff9632 0x23ac375897709a6)) (q (w 0x2c8c31b85eb0bfa 0x2074063828b087a 0x15ec07f87df1012 0x1734565857d0afe) (w 0x2d5207fcb1909f2 0x1bac1f688410bd6 0xa2c2d2896d12de 0xaac28882fd818e)))))) (q (q (q (q (q (w 0xb5416c82d716b6 0x1ce42ca8b1d0452 0x1e3c3c8879b087a 0x3fc3a887930f12) (w 0x15ec2bf857d1596 0x2c6453c82db061a 0x57c2e6829309f2 0x49e181812681ff)) (q (w 0x15fc3ef8acb0fb1 0xb844478b0c8557 0xc362be87268607 0x1c82191c05301fe) (w 0xbd40e843ad8afe 0x2d2c49089010192 0x6c40ea84ab10ae 0x20ec30141d18516))) (q (q (w 0xc2c0e887290532 0xc0c39583e908ce 0x15ec3998595087a 0x22fa0e8c71b0516) (w 0x32415781f5006e 0x215c11b8b4b0182 0x1c8c565872903aa 0x1c6c0d8872b03a2)) (q (w 0xeb458c84f90516 0xa4c02980ff0646 0xecc25940ff82be 0x12a421684af072a) (w 0x2f0427c830d07c2 0x746392857f0b9a 0x1aba06ec0c701b9 0x29f439f4323818e)))) (q (q (q (w 0x117c1918af70767 0xf84254842d0866 0x15fc0798bc10b9a 0x17341f084a908aa) (w 0x17341f089c48647 0x1fcc53e874088fb 0x12a4216832308fa 0xc8e5e085cd07c2)) (q (w 0xe540eb839b06fd 0x29ec2be83b10afe 0x2f04254842d0646 0x75e27c85cd07c2) (w 0x1fec1118acb0ff9 0x1fea191c78d0afa 0xabc3d883958afa 0x3cc3c6828b03aa))) (q (q (w 0xd0410a8b228737 0x1fec52d80c707d2 0x15fc2be883b0fb6 0xc8c3f5839b0ffa) (w 0x75c3c6828b09f2 0x57c07f81d11632 0x79a07fc0530526 0x21d43c4415f84a2)) (q (w 0xd620e8c78d0f16 0x173407f8b6b10ea 0x15ec16185e909f2 0x88c52741d781fe) (w 0x25dc55a8708842b 0x31c59186370bfa 0x102410a82ab1012 0x1ff210ac28b1596))))) (q (q (q (q (w 0x6443fd42518f4a 0x2b2c10a82510446 0x75e2be80ff03ae 0x3fc0eb81770e71) (w 0x17dc2bb889a83af 0x85606389a11296 0x137a0ebc57f03ad 0x2c4c0eb425188ce)) (q (w 0xfc53b41d78b9a 0x24dc16c82d70492 0x2bfc54280c10192 0x9444c585950a4e) (w 0x92621e83e908ce 0x14c07f81d7128d 0x75c17c804e83af 0x3fc0bb874883af))) (q (q (w 0xa2c24f40ff83ae 0x946238843083af 0x1a9a155c1050839 0xaac2008abf14ae) (w 0x91411242f9915e 0x89615782ad058e 0x1ae2163c0ff1055 0xe6420343238716)) (q (w 0x10021acc4330b46 0xe2e43d812d00da 0x5821ccc44f1171 0x298a0b0c1650776) (w 0x9fc151439b851e 0x129c21684a884ff 0xeee0c887768547 0x9cc52685e713ad)))) (q (q (q (w 0x70c3c3442d82ee 0x10c605e864a8387 0x2c9a01dc03b068d 0x17342a5444f90c2) (w 0x152c1de899488fb 0x2ca2107c20f14d6 0x5fc40343bd818e 0x2ba44ad8014893f)) (q (w 0x9a430b88f489bf 0x1dfc05d835889f3 0xd660d888390f86 0x18ea28ec9151199) (w 0x144c21e85950c72 0x14be3768b268a4f 0x10360d888dd0819 0x103620684330d25))) (q (q (w 0x152e274834f0d15 0x151e11c856f0a8d 0x13a293c0c70a4d 0xfc4ba411b8236) (w 0x119c4c08b27106a 0x5ce0b987408a9b 0x31c33580b9089d 0x165423383e9077a)) (q (w 0x13a41da868a8173 0x113e1f4896c877b 0x222a8c9290cf1 0x12a22a9c4550892) (w 0x159a259c2a30966 0x2ca400145618b9e 0x118419045638002 0x39415b8a208643))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c19e4461809e 0xe3c1b2433d8012 0xc321b2c36309ae 0x842a6438f8a26) (w 0x2184452861107fa 0xff636f86e5107e 0xfa421e86d70b4a 0x1654233857f0e42)) (q (w 0x19cc4db438f871e 0x15f404181ca89af 0x1d7c12b82a90397 0x1c842758ad50fb6) (w 0x95e2bf85810e7e 0xb0c391838f01fd 0xaa612b83f50af6 0x1b5c1f4843d07f9))) (q (q (w 0x72c43f438f88ce 0x72e15484eb0b02 0xaa63918ad50fd5 0x173c38a8ab90905) (w 0x13ac15d800b0e4a 0x1ffc167874287fb 0x2b5412b82bb0016 0x72c15484eb07fa)) (q (w 0x2cf449541cb89d6 0x1bac31e85eb055e 0x15bc1fc85a90bca 0xaa621e85dd0516) (w 0xed457d84d1066d 0x12b42be854a859f 0x7a444f825707ea 0xb3c31641cb8396)))) (q (q (q (w 0xcde0e58aca84af 0x27245cd827115b5 0x12b4442874303fa 0xf441dac725057a) (w 0x2c14128871487a3 0xd340c884b307aa 0x173c274883b14b6 0xed41e882bd0396)) (q (w 0xab40e482b0876b 0xb643a941c985b6 0x2dca1e8c29b05b6 0x283a1fcc70105aa) (w 0x15fc16143fd8202 0x2512241c3370af6 0x1f721c7c43d071e 0x1fb2259c78907f2))) (q (q (w 0x12cc14c878b07f2 0x1a2c12782590682 0x1604549804f077a 0x130407f84e90afe) (w 0x12b419b83b50396 0x93e24182bd0afa 0x1ccc07f838f0619 0x9661da824f0af6)) (q (w 0x72c12c8acb0e45 0x72e12783ad049e 0x2792032c0650801 0x364027424f93b6) (w 0x114028836481b3 0x966007878280a3 0xa6622a8bc50892 0x18ea12cc01304b1))))) (q (q (q (q (w 0xcde220832b123a 0xd9625c84650d41 0x16f21d6c51913cd 0x1ba437b85a50422) (w 0x205a108c59505b6 0xb6c4c28a151752 0x159c41d8a5a876b 0x13a426c825508fa)) (q (w 0x297c1d7825596b2 0x13a42be857f16b2 0x3cc1f488e2877b 0xa2c54987eb0fb6) (w 0x7721fcc1cb0526 0x47c59182450072 0x19142ff85eb10ba 0x260c16c82d70d02))) (q (q (w 0x31c1f486710826 0x1ffc3fd87db01e6 0x12f201cc28b0fd6 0x20e43bf87c30862) (w 0x104c4c1867903a6 0x6c428980f30516 0x7742b9836483bb 0xb3a0eec5130362)) (q (w 0x7740e882458576 0x21d43ee80ff0a9e 0x13a41fc834d052a 0xd3c2bd82c30072) (w 0x72c149857d0682 0xa5412241d18982 0x2a442a341dd8526 0x3fc2a7851303ba)))) (q (q (q (w 0x1f643f680c7087a 0xb0c1fc803903a2 0xef41a0834d069e 0x72c14984c10afe) (w 0xe62be84e90af6 0x15fc2bd8acb0585 0x91612b8a9283bb 0x3fc2a781dd0576)) (q (w 0x15ec1498295093e 0xe41b6857d09d2 0xaec2a7824483bb 0x13a4149829501fe) (w 0x91601c836d0afa 0x1fac12a857f03a1 0x916122803906da 0xdb4122834f04a9))) (q (q (w 0x74412a42458072 0x1fac01cc03906da 0x746122857f1596 0x1f643f68a910a4d) (w 0xa4c2be81cb0072 0x7740e880ff048a 0xe61228acb0afe 0x23d425483e30e09)) (q (w 0x1dfc11c86150866 0x1e2c54880c70a26 0xc520e8c7d90fda 0x238c16a8afb0a92) (w 0x3cc14583e90ce2 0x9161ea825883bb 0x1cfc14c82510952 0x16540c881d103ba)))))) (q (q (q (q (q (w 0x15ec0bf81cb0526 0x153c2bf857d0762 0x296c1a6834101fe 0xe42e785611076) (w 0xe0c2af403989d2 0xf4415741cb9292 0x74614586450bd6 0x8b20eec539130d)) (q (w 0x27fa116c1770b9a 0x17e44bc42559582 0xa04528425792ee 0x169c4478aae859f) (w 0xb6411385a686cb 0xdb61ee8400844f 0x28121d8c02308a5 0xf4653383bd90c6))) (q (q (w 0x16645ba81b709c5 0x2a940ec8a9f1436 0x14d416d85131372 0x19b4379810f1072) (w 0x211c2ca86730dea 0x3fa1eeca670de2 0x65c1db43f98a9e 0xf1427944318b9e)) (q (w 0x144c31d886d0dbe 0x11f62ca84ab0a6a 0x17ac14e8225053d 0x31c14586b50c8a) (w 0x1f5c51e8adc8907 0x236403d8400895b 0x107c23c8259020a 0x1d3420c8a5711ca)))) (q (q (q (w 0x171453c84ff0586 0x1c2a259c2bb1126 0xf240d482fd02b2 0x21b411c82d905ae) (w 0x165421e85130452 0x31c15d84ff0966 0x12ac29b853505b6 0x106211cc9b90682)) (q (w 0xc1c1ee87eb08be 0xd0411c87ff10e6 0xaec44981a71372 0xfdc50d423981fe) (w 0x1654289894515ae 0xbf642388390956 0x120c38985c30959 0x56417e849f104e))) (q (q (w 0x1b041f9829f0352 0x1acc47985eb0d2a 0x14d411c86b50d5a 0x224c2e280ff09fe) (w 0xb6c14580c70576 0x6a40ac87088473 0x17ac34a829f12f2 0x10f431d86eb0dd2)) (q (w 0x8e43fe881d0b2a 0x13fc0d380390516 0xaec44985c501fe 0x12d211cc293018e) (w 0x11f421f848909aa 0x16542558a670a7a 0x90c26b42fd8a26 0x26e42e1855916ea))))) (q (q (q (q (w 0x211c087866d0572 0xbf437886f30dea 0x1f843da8581009e 0xe43ef81a70fb6) (w 0xec2087c5130b2a 0x211c50d8aa50572 0x1bc41e283c11072 0x144c0878b270a5e)) (q (w 0x1f844ec87db0fd2 0xe411c87b50fbe 0x171453c80ff034e 0x1b5a11cc2bb1126) (w 0x165421e83e9022a 0x1d141888706822b 0x214c4bc85a905e6 0x23ac430868f0dd2))) (q (q (w 0x90e2ca866b112a 0xb416a852907cd 0xaa41c08a4f0062 0x1ec2da8bd706ce) (w 0x3a40828697002e 0x10744c787450696 0x14f422f82f30832 0x29e40058a6710a6)) (q (w 0x160402785951016 0xe440481150fda 0x69c3fd85c51026 0x13fc15d80ff1126) (w 0x192018c32907d6 0x1c1c4728159014a 0x1a544bc874513de 0x134c20180310dee)))) (q (q (q (w 0x1fb42c08b970486 0x204c404843d022a 0x44c11c87fb0fba 0x3fc2be81a70072) (w 0x171453c84ff0016 0x1d12005c2bb1126 0xc615d80830aae 0x119c36b80bb0261)) (q (w 0x20c01887ed07d2 0x224c2e28813087a 0x1d1a018c7270576 0x155c3be81a9154a) (w 0x1b9435280390106 0xaec2ca85130b4a 0x14d417e406589fe 0xb6c394872b014b))) (q (q (w 0x1fc405287ee8263 0xb6c01c813100ca 0x144c2d286df10c2 0xc1a032c59501fe) (w 0x218403284670a16 0x144c21e85a50dbe 0xaec44980ff0b2a 0x20c2ab874c80cb)) (q (w 0xc403282c30e66 0x224c2e280ff0afa 0xd9a018c00b0576 0x1bc41df88390dc6) (w 0x144c2ca8a67153e 0x97c0e686c480cb 0x20c27f86ef040e 0x23cc38682088263))))))) (q (q (q (q (q (q (w 0x2a942d886a104be 0x144c04181310352 0x21cc3fd87250a6a 0x4c627f80390ffa) (w 0x20c087846700c9 0x27643ee87e90e42 0x2c09880310fbe 0xaec53c88930b8a)) (q (w 0x69c01c857d01fe 0xadc027400b89fe 0xfe414c84a28063 0x1962e7818514fa) (w 0x11c45c683d50b6d 0x173c0c28a7d00ca 0x1a8c53340658e72 0x1b9c4968aea821f))) (q (q (w 0x10f44b685a507d6 0x22541f584d28263 0x299c08786f1125a 0x9ac098851913ce) (w 0x189c312861d0c56 0x1e1429a8595163a 0x10f401c87910f26 0x8a416b82d9018e)) (q (w 0x1943c683f90f2e 0x56617381f08263 0x1e340b681310525 0x5ac4e4413180ca) (w 0x3340fe8014834f 0x69c0b58a83025e 0x1c6c44f83f90f2e 0x1e3a098c7390262)))) (q (q (q (w 0x1e4c3c2847d0afa 0x11a421e80390f22 0x14d42ca888908ce 0xfe43cb80390f22) (w 0x4c4032878d087a 0x84434a899c80cb 0x2c742348463119a 0x10f429a85951112)) (q (w 0x1942bf87888263 0x294431894480cb 0xcb40db86fa814b 0x1942bd879a834f) (w 0x6de08089a280cb 0x2bb20f8c0db1219 0x582108c18d050e 0xd2c1fe41618272))) (q (q (w 0x90e27284da8473 0x9ae18b82e30625 0x1e62154ca750fad 0x261c419406580ca) (w 0x1434174808e856f 0xae61b881770cf6 0xb0e28b8bbf0971 0x16ca072c0e5009d)) (q (w 0xad402742e38b8e 0x26540ae879c856b 0x13a13ec87704fa 0xbbc02742e78b1a) (w 0x6ee0dd804e85df 0x13a152c2a5009d 0xa5407342fd90ca 0x386070804e81cf))))) (q (q (q (q (w 0x13a069c0d3009d 0xacc02743118b16 0x7060e0804e8567 0x13a0e2c2950389) (w 0x27ac027431791b6 0xb46168804e865b 0x13a1a5c405009d 0x17c402743718ed2)) (q (w 0xa5614a8b928763 0x13a1f3c67f009d 0x123402743eb8aaa 0x101632f804e87fb) (w 0x13a067c0cf009d 0x56402741c38386 0x1f9c01c87de809f 0x12ac29a828882b3))) (q (q (w 0x11c62c787408513 0x117c2198a8714cd 0x16541ea84a70952 0xabc5a1837288fb) (w 0x15cc26343738516 0xbd445d448387fe 0x17c17a8932891b 0x7cc0fa826704c6)) (q (w 0x18643dc87f101fe 0xabc07589350c6a 0xc4145862f1082 0x1fbc15d878b03aa) (w 0x3ac077848d0072 0x18bc4208935055e 0xc414587b90fe2 0x1fbc15d878b03aa)))) (q (q (q (w 0x30c540405f8072 0x7d62bf87d883e7 0x92c02f80311182 0xdca02fc0310576) (w 0x6bc0d5893505ea 0x1fd42e684708497 0x2d1c3f642af8ec6 0x1d5c3fc83b706e7)) (q (w 0x173c01c87ef0322 0x43f743b78fee 0xf2c122447182b2 0x271c5e884a8848b) (w 0x2232246ca7b0402 0x15c2256c3bf0792 0x2c3a259c2d9036a 0x3541b744b5957e))) (q (q (w 0x26c412244bd957e 0x153c12c44c7965a 0x11bc1c344d18e3a 0xe1c17c8746870f) (w 0x12c21c3c85508de 0x13661ea8747030a 0xe1e5af838709a1 0x11420044d189b2)) (q (w 0xd3c26380b506be 0xe642688771113a 0x1161c383d50666 0x2d61a88a65083d) (w 0x32c068809f064d 0x3545b243278226 0xccc05a8399157e 0x27c1b7435187aa)))))) (q (q (q (q (q (w 0xdbe08980cb01a2 0x3541a881090839 0xccc05a836f0eda 0x2d6022839907aa) (w 0x4243b3837f083d 0x1402084cb5f06ea 0x107c3ad857f024a 0xdd41938401064a)) (q (w 0x32c05a84c10b12 0x114089809f01a2 0x10041f0876c808b 0x2afc06a83750212) (w 0x4a022c0b5008a 0x422065c13f08de 0x32c1f0876d1152 0xce405a837516be))) (q (q (w 0x32c2008045080e 0xdd45af84070672 0x11622880b5008a 0x27ca000c0010005) (w 0xe109871113da 0x2d603681030259 0x17e02f82bd0e45 0x171c13582eb137d)) (q (w 0x3461de88528197 0x1fd2084c19d0f15 0x4241848125876e 0x1fb401c87ef0526) (w 0x121c2e7805f11de 0x13bc09241098fee 0x4263fb810900be 0x190426486b10c1d)))) (q (q (q (w 0x4fe21e80a4824b 0x21fa0cec57d0fed 0x7d2135c5cd09f6 0x1fb413587f5027e) (w 0x1fbc3dc87f1033a 0x1fdc08487eb0072 0x171427b8740833b 0x1fdc3b1819d0ff2)) (q (w 0x7d617387d8833b 0x4960ea81251675 0x9ae3fb805f055d 0x17c3b189570e81) (w 0x2d341b942af8fee 0xe43f7878b00be 0xabc12f819d0fee 0xbae2c487d8855f))) (q (q (w 0x44c050816f0261 0x10f418186250c0e 0x5cc12687ed05d6 0x4243f5805f0f72) (w 0x14d409282f50516 0x165458e878b04d6 0xe43f785c50ff2 0x1fc43fb82af033a)) (q (w 0x230c1d689dc8143 0x28438282690792 0xbac21e83030c4a 0x4943f68b1d05ea) (w 0x1fe429a824d0b2a 0x1fc414582af0b8a 0x5cc08487eb0f72 0x6743c5826b00be))))) (q (q (q (q (w 0x2863fb80390fde 0x1fc409f83110fd9 0x1fac01c87ef0f72 0x7d43fb826b0212) (w 0x28605088cf0ff2 0x2b82084c18507d5 0x1eac399413189c2 0x676079863082e7)) (q (w 0xde41be84c30081 0x218441f846701e6 0x9361a086aa83eb 0x9ae41f88611155) (w 0x22aa157c17709bd 0x20fc43084670a6a 0x20fc23388aa85d7 0xbac2fa432590c2))) (q (q (w 0xf3c12c4327823a 0xd4646a885c8673 0x19ca1b7c10715c5 0x3840aa43758dd6) (w 0x2c7c1e94379810a 0x29ea1bec5350ade 0x17245be84470322 0x92c460437f8eae)) (q (w 0xacc0e082a4870f 0x67e0cf89b8875b 0x210443088b71269 0x1a2422143b785ee) (w 0x3bc2ea43bd8c4e 0x17ac1d143d381d6 0x126412a869907a6 0x16f212ac0c705b6)))) (q (q (q (w 0x31c51543eb8dda 0x82e10580648887 0x9ce2e882730631 0xec204fc09f0edd) (w 0xc6615a873d0312 0x1b418c80d9036d 0xc6605082b500f2 0xc5a0e1c2ef0385)) (q (w 0x40c3e942ef8632 0x14b41af410381fa 0x15a18cc4170902 0x293202bc2b502fa) (w 0x2b7c18985d3009e 0xad40be81c310ee 0x70e46783fd034a 0x70c02b8bbd07cd))) (q (q (w 0xe74167808e80af 0xd2c0a6802d0462 0xc4433482d10426 0xb60c483fd056a) (w 0x233c01682930ba5 0xd2c22a808e805b 0x1f420080b70e6e 0x65c15a8a8f025e)) (q (w 0xb41d683fd0376 0x1cdc188823080fb 0x2a3c09780270802 0xff415a807d062e) (w 0x1d2a013c02d032e 0x2d44200402d8526 0x444364407d951e 0x102415a831113ee)))))))) (q (q (q (q (q (q (w 0x2cc4c0408f85de 0x22042b1822b106a 0x16fc37886f3112a 0x624047830f05e6) (w 0x165415a82ef0226 0x23c173873e811f 0x1d0c4b383fd06e2 0x102401380a300ae)) (q (w 0x233c067405785de 0x424016405780ae 0xff40d2802700ae 0x9e06c8291056a) (w 0x192016c17d03f9 0x4ac115405780d6 0x266444a88470cae 0x43c1a286f1078a))) (q (q (w 0x10f41f48801134e 0x1b5c06484670b2a 0x9c2035c02705b6 0x1d1c05d812f1392) (w 0x205412486d702d6 0x9c16d854f00d6 0x1ae02982bd0072 0x23e15e84310e89)) (q (w 0x27c15e85f30e92 0xc242e781130072 0x1d1a051cad509ea 0xaf42e780a30be6) (w 0x28e0898039013e 0x1d0c3ff83070be5 0xe404f82bd0146 0x1f2051c06b0226)))) (q (q (q (w 0x8b401689c91736 0x44c01c809f057a 0x1f603588850e86 0x173c15e8b47011d) (w 0x2ada047c05300fa 0x11f447e86530532 0x10c42a785cf168e 0xc4c16a808f057a)) (q (w 0xaf429a812505e6 0x28c032806b110a 0x14c03e85cf004e 0xb4138836c811f) (w 0x153c04787471392 0xe4442807d00a6 0x20a2035c06b057a 0x1f629a8a671352))) (q (q (w 0x18c20080fd166d 0x28415e81891392 0x18e029854f00d6 0x2c409885700c9) (w 0xe440e83f50afa 0x9c3a681b70176 0x4050857b057a 0x15fc3f4406380c6)) (q (w 0x192035c57b00c6 0x144c00f800b8016 0x564029857d0fba 0x15fc0358063004e) (w 0x18e103806480a7 0x29fa035c2c51461 0x2172047c519087e 0xe43f7409f947e))))) (q (q (q (q (w 0x4e406981508147 0x206c0f588108167 0xd1a05bc82b105e 0x5407f40cf8782) (w 0x13f403240158fa6 0x4261f0824481b3 0x842071c0e30679 0x11440c7411187be)) (q (w 0x2e605c80008257 0x14820a6c38f0001 0x14fc0ec41598a0a 0x63e28386ba82d7) (w 0x114a0d2c5051469 0x5dc09441c3863a 0x7660a586bc8253 0x1d520d3c0c9034d))) (q (q (w 0x92400041fd8302 0x8460c0837a840f 0x1c2115c17716b5 0x6041724071835e) (w 0x6be0638bcc8303 0x72a093c305024d 0xb6c07c41cb8a2a 0x8b61ac840c81f3)) (q (w 0x192118c27700c9 0x9ec032424584f2 0x6f60de80648493 0x1920ddc1bb00c9) (w 0xa04032426f84de 0x9de141806484e3 0x19213cc4ff00c9 0x13b4032427b89ce)))) (q (q (q (w 0xa0e15d80648503 0x192159c2b300c9 0x2040324285850a 0x20e04180648103) (w 0x19203bc07700c9 0x19c032407380e6 0x1be037806480cf 0x1920e0c1c100c9)) (q (w 0x78403241df83be 0x78e0f1806483c3 0x1920dfc1bf00c9 0x7fc032407b80f6) (w 0x80e101806483ff 0x192104c20900c9 0x7a40e24065840a 0x7a618c847e838b))) (q (q (w 0x8aa102c50b056d 0x11ac54a42b590ee 0x6c14f42b787de 0x106a00dc0c3023e) (w 0x15cc3db42bb8202 0x6c450183ff0aee 0xe40298728857b 0x2bc02180aa858b)) (q (w 0x2ae289822c8087 0xebc12780290029 0xd3c53884e107b6 0x2f4147829e845b) (w 0xa3e3538abe849f 0xb3e16a818902a1 0x23cc430837d0d9d 0x71611981c485a3)))))) (q (q (q (q (q (w 0x8ce19a84f107ad 0xd8a172c61303ed 0x13341a08a59006a 0xbbe104820b039a) (w 0x18a172c39305c9 0x82a031c20b179e 0x26400a42498492 0x5940b481390276)) (q (w 0xc1e02988048133 0x98c45182471281 0xa3616b828c848f 0xc2620983a90821) (w 0x12e218bc06714d1 0x147c4d6851f036a 0x17ac2ce431985b2 0x1960de8064863b))) (q (q (w 0x11c10d81bb0415 0x64448d404783be 0x11e023820283bf 0x4c00780090029) (w 0x3e22284770013 0x254400783b90909 0x3e26e84a70546 0x4e02b80770029)) (q (w 0x2b4044809304b1 0x25c00440438086 0x84403980148127 0x6040a48147062e) (w 0x51e0c68271061e 0x12c20a4c189122d 0x6ec12441818212 0x1c00680148423)))) (q (q (q (w 0x25c426940078022 0x3621e8895108e 0x9c403a80430029 0x441ec83388023) (w 0x10e13889088023 0x2ba124c3070e49 0x9160ba8087048a 0x2dea12cc9790e09)) (q (w 0xd5c0f18067020e 0x16ac0108322820f 0x10f4423800d0bca 0xdc08b80f8801b) (w 0xde14582e08043 0x284207cc0270e4d 0x12f40fd411785ae 0xd8c1ae80510722))) (q (q (w 0x1c199834f113a 0x2bbc04980ac80a3 0x1572049c28502ea 0x2b617985b90f76) (w 0x5d60c48883061d 0x562035c06b1681 0xa7a0f1c2e1101a 0x289a0fdc29d0e3e)) (q (w 0x24c3884285814e 0x1f5a049c2cb0bf6 0x17fc2f589a107e6 0x52151c0c70516) (w 0x2b3c36a80e313d2 0x1cc406d8101038e 0xc1e080874a85c3 0x42218bc31d0d51))))) (q (q (q (q (w 0x11d408084a10ece 0xce629a83ea863b 0x99c0d589271375 0x14d40ea8125130e) (w 0x20b421e87e48357 0x207421e87de867b 0x22643f081aa8697 0xbdc17a843d087e)) (q (w 0x7ea0d5c535024a 0xd5e3f48827018e 0xdc0f987e11265 0x1a6c0758357087a) (w 0xa2c57e83530c5e 0x49417b82f503aa 0x215c16643598a6a 0x10ec06386350cda))) (q (q (w 0x11a40d587e906ae 0xbdc1ac84630912 0x14d416d828b024a 0x1c820d5c0390696) (w 0x17ac0fd42cd91da 0x125c445869905ee 0x19c0af43578516 0x6a402182030416)) (q (w 0x9c441e88c105aa 0x19c50682ee80cf 0xd5a0afc08104e2 0x57c38981730792) (w 0x15f440984ab04f2 0x14d43f48827018e 0xb3414180390696 0x15f41ee87dc82e7)))) (q (w 0xcf40b9843d0fc2 0x1aa0b9c0390696 0x1be422182c30a6e 0x1f5c35486b50d9a) (w 0x204c25581a70546 0x209c21d8a3d0afa 0xe41a585350fd2 0x35c48b0516)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,9150364271265933492240),(3,163),(4,14631420108),(5,16711843880),(6,1032479775828391192233274474540),(7,42540407629094653199688326819559899296),(8,72543592677950102306881576),(9,84122438541352),(10,9798992004),(12,463926290983329833),(13,93097618525725993520513029),(15,486445391383273513),(16,3172943575015552524292),(19,1253428),(20,127557309087877),(21,66498447197157976790220944),(22,101165741318279),(24,16711622708),(27,1387177408263987241),(28,2040039),(29,1468220762757849097),(30,15348082927576656674823),(32,124825354434387695450136580),(33,855787295642624040),(34,15101255893),(35,4705979597358883394684320961953832),(36,127557309071495),(37,67102393472023290715431047),(38,113260906021007),(39,12550660148),(40,8560329701576352112845),(41,2039961),(42,29319845686869884097708052),(43,84121834545192),(47,136903560470614),(49,70126183868674899044253736),(50,70124191570776442023223336),(51,6247556631622966589752288020332569),(53,343046002377852655937256139827635997286425),(55,9195020328),(56,6287809446716622969688733140688914),(57,79723788017704),(58,936845490254913669),(59,84121834528808),(61,9195003944),(62,4612194981816438407209),(64,9731907624),(65,10268778536),(69,136349710696585),(70,614084758006532751171349897364),(71,4612194981816639815757),(73,9150670547927571955728),(76,549702807765550169408331235460),(78,72845418439608621499465887),(79,549490835746889750),(80,14362550358),(81,136903559790678),(82,2535581006945672002919285763260482),(83,112710613344391),(84,62870636590030026458628232),(85,126038375570812574338818089),(86,911180695216684227091243860031),(89,8117414157133750100020),(90,968361891083747463),(91,76171477301772567651794985),(92,4169401057656674099225),(101,9335137969973172109471),(103,98531623699649384388550662),(104,4612194981816908103740),(105,10000425012),(108,16175145000),(110,2150190463861525459951848452857881),(112,10000310324),(113,119861063303301),(114,14295408692),(115,7822104116319625445429),(118,20771662150583564192132749380511014934),(120,12618036868861837647879),(124,125351036878872),(127,2039920),(129,1117010915356762244),(131,8523364123394603802664),(132,15101280465),(133,114362363207689),(135,37783101291041914310328400),(136,132504909652104),(138,37783101291041913840508953),(139,1711436584052023349),(141,8412152194057900466201),(144,10330320810210796642311),(146,495452588020768809),(147,623994626140793147029099847842),(148,8191151594932198842510),(149,123709958037649),(152,1040457421158416519),(159,2535581006945672002919285360599106),(160,139100771573907),(161,15089657353967874932752),(163,549702808208272026626732204072),(164,101165338525829),(165,105016045355167),(166,508962289740341333),(171,4612122919274463871008),(172,33853944789819433645621292),(175,21194338637368670241721288563777679578451985891353),(176,7637807818416556523667),(181,67077122334767),(185,41875732781491456796074691817086820392),(186,855787295105818664),(189,716156463458975889),(191,138555177050236),(192,8302025744948516880543),(193,8301967182756440096913),(195,990895282383364229),(199,277332120254960645426268094510),(201,77380144848956866029813934),(204,8301971678658546483336),(205,16980517069),(206,3210003713942310035476),(207,4501514517374651056198),(208,4605525852409051265916048618507919395421044740),(209,218259904036963),(210,277331515718263861816842534956),(211,3726683702385613094917),(213,5111783778337022906847906408767513),(215,262473514684107295089815363609),(219,968375085625974932),(220,10773348923201055662084),(221,95118829191208),(222,95118829854760),(223,125905692565544),(224,90718635196456),(225,32039855012066195602448388),(226,596757225119516543542083625001),(227,127008022667399),(228,93695662009124756369096708),(229,911231467481404650877782196265),(232,8782592875429484397964748338118660),(235,3800484171886341857302),(236,6973598930423086456973),(237,463918595878305799),(238,279808000481105357465560014892),(239,9445746380120866013346),(240,127005338427432),(241,419248647505930095806747381927993737068585),(242,9445746376822331130018),(243,126455515504774),(244,594278926931011600458341023880),(245,4612194981816908365865),(246,3468379745757778223129),(247,762659319474357767117593583620),(248,14295867545),(249,11363433067675876794373),(250,15237447501879384940548),(253,762608544811195802385639653396),(254,66498594654009828322672776),(255,101716033871912),(256,136354543149262),(258,945823972414286739894553821228),(259,32040113279997874037760032),(260,8560118009300832550952),(262,1806001728584532012),(263,8855513612460160712849),(264,72846340749789057327202344),(266,309514329408655926586499080214),(268,4612194981816908029993),(269,102266259734690),(271,1387137825576951828),(273,4132534598801453031449),(274,93696326290079139970195478),(275,114859316620756203868667949),(276,4612122914324513988633),(277,9445818437715709149343),(278,1080990919531618450),(279,1153045214095081631),(280,11879686184),(281,132506520756360),(282,999920074226868371),(283,11474338740140002156585),(284,118211392823449),(287,463918595072925721),(288,4169428084752130580505),(289,1085498367583903910),(290,7674624744819614875688),(291,911213334036886345598858813481),(292,15033171992),(293,767554863326364489163036991513),(294,4036509030292569337209723201912873),(295,1387137824704372755),(296,15101288607),(298,170157800778038081394164526973038545281028),(299,34155733486817281222803473),(300,871574470501428349508562632729),(301,131401304367238),(304,15237560097920202039335),(306,37783101282031963524636692),(309,1860047125552488470),(310,33853833920188962826453008),(311,11879702568),(312,11879456808),(313,8892344056810604716192),(314,72845455265533977341075592),(315,16174686248),(316,16712015912),(317,132506789404712),(318,66498594784615867790647441),(319,1153054011328929965),(320,15638257704),(321,16711622696),(322,9150508385904991838353),(324,108210888641608759284252750),(326,1387177408666705940),(327,14295875717),(328,1548340),(329,2039860),(330,8264825944947502260245),(331,107598382906348208862437427),(332,131956496638158),(336,30528513261090075635253253),(337,1072176063635361215153327833113),(338,846777896022474804),(339,8376944688194368188018378387767378),(340,983027153613915862538475741207),(341,122060220391571),(343,66498779238544155729772657),(345,12415565864),(346,9445818436615123779743),(347,188022595969049),(348,8080633258426521223300),(349,999917328065093785),(350,32644723786275775565864980),(351,114860939934234693262360653),(352,1116994422614433833),(353,111234309995293603084910637),(354,16710942744),(355,1966192),(356,1117010915759415428),(357,136355616866513),(358,9298113859840010592280),(359,990876590685716541),(360,124829523524663441254793266),(361,563001636306796566),(365,67),(367,1153022670549541009),(368,9150625510285655662616),(369,139104395952301),(370,34155954856757214356750344),(371,1744948),(373,15237519568273341603862),(376,13134545706772720951337),(380,1080985970789752991),(382,6936696435076211245108),(385,37783433282871452972195881),(387,136353871503511),(388,1540278906820091926),(389,3468379744108309454855),(390,136899399024664),(392,1876020),(395,1607840596335435817),(396,4612235513113841410093),(397,114859316620751259287593005),(398,8302025743295558443161),(399,138554371768461),(400,1540284404982276118),(401,4132561619850535206916),(402,1860047125753815062),(403,279805582297411199889548951572),(406,118208171499572),(407,97926090784100854744162325),(408,1787984032748314628),(411,37783433377473435775156301),(412,4501514520123564228670),(414,9298239993615932465245),(415,1026937276964839556),(419,1468220762757849094),(420,1468229558850871302),(421,9298194957618987671645),(424,93698687824664575028404246),(425,1400681613432176678),(426,1085494519158989007),(427,2515291169701563227750258744492052),(434,4612235516959581970452),(437,15053020595190753755202),(439,67103316020913201512439943),(441,9445854479706598703190),(442,15938549896716266938413),(444,8117414157132810461236),(447,2072801),(451,6288309580235888089219904729038873),(453,8855157815443671122066),(454,15385048483766427336781),(458,136904230862944),(459,8191340761509778415758),(460,123709353992340),(461,15385134050510213914643),(463,1720443783642538031),(465,960734561463297069618152284164),(467,1612345298024800335),(473,9445746392217574178900),(474,123627313031444986157334553),(475,227057338851375),(477,1153054010859307213),(478,2150173130585465956268739333046316),(488,4612194981816908365884),(489,1751936540608749572),(494,37783101304556012197101621),(505,11363649242107861958661),(508,2040049),(512,131951194325124),(514,131951395651636),(519,188022595969046),(532,1153054011261837488),(533,1891562427138105370),(534,8892321532763677384852),(535,1013431976244936864),(545,25691887514817985297719318),(550,436896998315434009),(551,37783433354950489970221076),(555,13023815693936053395461),(558,1135030266232471759),(560,136903493189684),(562,15238055566997742870553),(568,1139537163924963430),(577,886467830881747137868582928404),(582,1153057859149947040),(590,87421241950355),(591,138555176222816),(594,1153045214363517087),(598,614071458125209349542170599505),(601,4612194981816908029997),(602,1117013668162347142),(603,34156213174253781957345348),(605,881497936505247464562423439365),(607,132506520756388),(610,115465919339359775612452942),(613,15237506057473788264511),(615,33854018585804027250196524),(617,12544348973407935283220),(618,1616854396015837264),(619,4237311749177297981555786200275051154778791982),(636,34156139261143708042731537),(641,117661972267095),(647,115154353777909426801123369),(654,1360499282686944387093446715847649129130197033),(657,108202661339683947062591529),(658,136354408882380),(664,8276163990502839726534314276036674),(667,1612350795918622767),(670,1720442134777831503),(672,8117364618637360636044),(680,1544803399852851260),(681,123709890871429),(683,968375085625974920),(689,1531277205459083284),(694,1860034479557951510),(698,1013430876330262687),(700,1860038328989302806),(707,279807698323486957053413761044),(711,1153054008107352223),(712,563003285574238233),(715,1711436585126027349),(717,210022760947806),(718,1387164214594281513),(719,1540278906014343187),(726,1265564827444174880),(727,15385147558008279416877),(728,34156213174254881670037540),(731,1153045213625295007),(733,8191322731717636309137),(736,1720443784716337231),(747,8191210140627843072147),(748,1751958533056086060),(749,1787965337157812228),(750,4612100396326377136148),(751,1823994134176776196),(752,1842008532686258180),(753,4612235513113841639501),(755,12685000866),(757,3547445),(758,154484739457046),(765,136348636086288),(766,3514649),(767,3547417),(771,3318049),(772,3350817),(773,63140865403075485740866971965516628014),(774,3252517),(776,188022797295635),(780,3481897),(781,3547433),(782,1769972931565568044),(783,1711436586065436741),(784,1783483730447679532),(785,59485184138905808780496886024922054700),(786,1819512527466643500),(787,1842030525603495980),(788,15503966423),(790,1080991469421576390),(793,1531274456545517588),(796,14056905428455328612372),(797,14020088513050473963612),(799,3137847),(802,3547447),(806,1116972981131706408),(807,1020100375804530819952653279273),(813,3252551),(814,3318087),(816,14942340130748496445506),(818,14610298737421724516418),(819,123314344747336099095494722),(822,3481969),(825,14020088513050473570349),(827,936832844864536709),(829,8080633274370245255316),(830,132506654990502),(833,1878068121400131634),(834,15101239429),(835,262472305979671137239970709570),(840,309514329740841444447195701270),(842,3514721),(845,1396172512890789910),(846,7010609520408630935711),(847,139104865665236),(850,3449189),(853,2535581006945671939854045827956777),(855,3468402264857574031380),(856,3481959),(859,3468402264857574285337),(866,4612194981816907989030),(867,3800484180132679155720),(869,10920981420936486133777),(872,932341889620869256),(875,4612194978517433884692),(876,12027628455864977121286),(877,56826302716434799616327839),(878,107605761626495690282967060),(880,1715933587817988144),(894,136354073264332),(895,1085495067840979080),(896,4612194980714644938793),(918,117110337642646),(922,210015110283311),(940,462804790350093481308189430282135533568004),(942,170430141087763),(946,136353803935839),(947,123709756727446),(956,132506252460185),(959,15385071001762416369684),(970,8117414164280642846865),(975,981902929958592674),(976,549501283858890793),(977,10330559509787341668357),(979,8191340761509711257750),(982,10330559500991047294984),(994,1085491220154384592),(995,32040297760945562395926534),(996,279807395833728110513388732462),(997,27808430103891370167156756),(1001,136349240836228),(1003,1787965337627713540),(1024,36876406926329292692013126),(1030,11363649245956354228265),(1040,15089733912412425437188),(1044,1612349146650951721),(1048,1117016417612955807),(1049,210015110283326),(1050,1540282755446382614),(1051,210013029818430),(1052,3416421),(1054,1387155418501259289),(1055,3383639),(1056,3383607),(1057,2287634973514098982932),(1058,3136225744846726570006),(1059,3416445),(1060,37783433305411993446514748),(1063,37783433323428041827393568),(1065,1720443784716410942),(1067,3800484189479333339156),(1069,477416199211614252),(1071,1531274456680013844),(1072,3383679),(1073,3137917),(1076,123709488226454),(1083,105014904504479),(1084,828749752879464584),(1085,87971199107205),(1086,16644317280),(1088,3449175),(1089,12416393256),(1091,1720437186975457367),(1092,4501501003276764282912),(1098,3416405),(1099,29319919527918515348176916),(1100,309519165997544756919495245870),(1102,15503909014),(1103,12415467544),(1104,210015110414430),(1105,13577366650333441073200),(1106,3449173),(1110,210015110414398),(1111,122060220391559),(1112,101165338640520),(1117,6287809440369762416709180925820934),(1118,262472003526792244406432153644),(1120,1387155418031357977),(1121,4612194985664729186352),(1124,2072660),(1125,8855391997672062066729),(1126,262470492037476332793191841836),(1127,2072628),(1128,968383332164452484),(1129,262474421489161483201370275844),(1134,3416373),(1135,67101729398244386517762198),(1138,14429708423),(1139,14295867539),(1140,4612194981816908349520),(1141,3514709),(1144,60479716868155),(1145,3383655),(1146,10920981420936351916049),(1147,13134644792563942072388),(1149,720660063086338184),(1150,1153045213557809305),(1151,4612194985665198800944),(1152,549493036447744019),(1153,57430913245237297223557265),(1154,616562148430595163583396241509),(1155,9445818460806728515759),(1157,1391681012522254396),(1158,14295867540),(1159,36875853429412795251048468),(1160,4612122915425703395350),(1161,4612194984565821653040),(1162,4501514520122959978537),(1167,262463237744544753136515039236),(1168,549490835746865190),(1169,1612350795918647337),(1170,6896281739058667973788143892611076),(1173,169328817643556),(1174,123314603042287727034376258),(1175,139102919516319),(1176,20771479621279251839931340023090495532),(1177,421967749342159459622477478531062644752388),(1180,3121495),(1182,3514711),(1186,1711436585461653596),(1188,13134568224770857803817),(1192,633901471333153050184327495884),(1195,1153022671489089695),(1197,8117526762517664358547),(1198,10330613552982870114321),(1199,1715931938080210966),(1200,34155733495824480477544465),(1204,945843016316674879737429860401),(1206,37783433354950489835978772),(1207,15200680126069894455316),(1209,11363577184513824161817),(1211,10330613552982870097937),(1212,12987016787981905371153),(1219,32039854985043497655459884),(1226,7674638263316085088398),(1230,12987016787981436035104),(1232,10330559516384881221654),(1235,1720442135448969310),(1239,25636487227),(1244,1612350795918647366),(1251,1153045214363574432),(1256,77378189223836085262745759),(1257,2941239),(1258,104466222637215),(1260,1080990368634101844),(1265,1612349146651205670),(1267,14942340134597927993410),(1268,118208171507859),(1270,136351925542928),(1272,1585320401255964704),(1277,1117015317564457119),(1279,12987070831176964505632),(1282,1711436585461653564),(1283,3910984495093021786156),(1284,208915598762076),(1286,2941237),(1295,25636356155),(1297,130857454854359),(1299,136349710721158),(1300,10920927381589449711621),(1307,67103020796430335752749201),(1309,9150521906050125414545),(1310,14610298741271156064322),(1312,139104865722574),(1313,9150553446643297149060),(1314,1085495069048955046),(1315,13577366650332836921392),(1316,12987070831177568526368),(1317,12987070831176427241489),(1323,14430101663),(1331,1720443784716410974),(1338,12544240884268098854917),(1342,1153045213557817503),(1343,4612194984565821636688),(1348,57430433512784046031290513),(1350,238047623168022),(1355,12544200348022960726041),(1359,4501514520123564343376),(1360,3579082729299831341076),(1362,1603340847884836900),(1363,4612122917624860639254),(1365,12617996335915704442950),(1366,1540278906820018201),(1367,169328817643540),(1368,1878069770667573301),(1369,1121520017173348512),(1375,14765695109),(1379,1040453574142976135),(1382,596758434119235748101247860910),(1390,12987016787982039588881),(1394,123709957972128),(1395,9445818456959444811936),(1401,422001312409900257559334009408367641116678),(1406,1860048775423967273),(1411,1540353673946374166),(1412,1860038328989499417),(1413,28412966877232324765974536),(1422,67077121941551),(1425,11363649242107862130708),(1427,1720443784515035223),(1429,1067474069577007252),(1431,1396163717401845785),(1432,2072663),(1434,76472675441733133778714769),(1441,170427859460137),(1442,120960574849177),(1444,1787976885251268612),(1454,14647097636781151133702),(1456,136354543165655),(1457,3763487110841554223108),(1459,10920792269752002215943),(1464,1819512526996881452),(1472,14610330271413866733609),(1473,119688268305299409180672066),(1482,8412399899736201928725),(1486,783720904035393691),(1489,10625833546546344632344),(1492,15089819494548301324294),(1502,1116980129031184516),(1506,123709890871443),(1514,1603372184301789285),(1516,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693846 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa34101c2d91199 0x261c19c420b955e 0x15f43ee84b30a26 0x165421e843f0fc2) (w 0x118c244846900d6 0xb340d582db02e6 0x1ae01c833d0696 0x146c339821f0dc1)) (q (w 0xe9426a89b882e7 0xb5c46683dd0752 0x12ac289831906ca 0x110458e857d0ff6) (w 0x200c29a85950872 0x1ff43ed849f052a 0x15fc03587ff0f7a 0x1ae01c83f90af6))) (q (q (w 0x6ae3f482190fb9 0xc5210fc2790b25 0x262166c17705f6 0x86a177c87713f6) (w 0x268218cc0950282 0x94c0b480e90bda 0x288a129c28b039a 0x88422143398a66)) (q (w 0x1f24210855b01d2 0xa8211ec23d0c4a 0x21142de87d70ade 0x26bc063898705ba) (w 0x87443b869c8543 0xce44d7823d0542 0xa2440d834f0502 0xa8c35a86cd0df2)))) (q (q (q (w 0x279c51e86490cb6 0x117c244848b08d2 0x16843e888230812 0x20ac176843b086a) (w 0x1c3a5828b1022 0x1a641518664847b 0x31c1ab84970a72 0x12b412283188513)) (q (w 0x1c442fd82711476 0x1c0bb83bf0792 0xa8e04382ee8543 0x41409c81530112) (w 0x1c442fd8011000a 0x8f4150828902da 0x10cc3a58177125e 0x10d42d087d11046))) (q (q (w 0x201441582ed0876 0x160c3f380071022 0x1603585850e62 0x23040f987d70449) (w 0x17d446e8841107a 0x28f433383b50bee 0xa2c21d848b08d2 0x2cd404280e6844b)) (q (w 0xc3c10b81410a82 0x1c0bb82ed1206 0x39c0128002842f 0x21c0a9813902ba) (w 0x85c17d8877166a 0x5dc11289610e22 0x208c21982c10e96 0x1cc406385a10fa2))))) (q (q (q (q (w 0x1400387e705da 0x1ac40285851056 0xb8c17682b4800b 0x962e3874b000e) (w 0x160358433000a 0x4e44ad814b02c9 0x1f9c17c874a81cf 0x20ca0a9c45f087a)) (q (w 0x218433988a103ba 0x1654347868d108e 0x7762c487e682bb 0x239c4fd4225887a) (w 0x8f61df82f91476 0x1b7c12e88610b35 0x52c502809503c2 0x41c15782d50bce))) (q (q (w 0x206a04ac00704e2 0x894408809507ba 0x1d2c0ae8add0e22 0x10fc3e888230866) (w 0x20ac21e87e7086e 0x39a04ac82f02a6 0x39e0038177020a 0x20140028153105d)) (q (w 0xb7c388410780d6 0x574160874b15ba 0x1c39887d11046 0x20bc21b843f020e) (w 0x142e980951056 0x25603588050e62 0x106a083c2d9130d 0x1c55f80e711a2)))) (q (q (q (w 0x239c32686fe81cf 0x36416480e713f6 0x7640a740e7957e 0x5dc06a813912b6) (w 0x39c3a5414b800e 0xba40c68794829f 0x10cc0a787e682a7 0x53e402882f087a)) (q (w 0x5456382231035 0x1624408854f157e 0x766219843d0fce 0x38e23c847b01c5) (w 0x76407188e50029 0x10f43f38095029e 0x20143988005105e 0x3544f4409580d6))) (q (q (w 0x20bc21e87e7012a 0x1d2c0358805000a 0x18340f7400580d6 0x1d2c128818080d7) (w 0x25600281910866 0x24c206ac7011021 0xa0c10f40e38a76 0x232c461414f8b9e)) (q (w 0x4220c0c7e513b2 0x64425481d9938e 0x1421980950b9e 0x6dc02b8a26800b) (w 0x220c02bc74b0aae 0x23244174095800a 0x7862c1882e836f 0x3041fd80210d8d)))))) (q (q (q (q (q (w 0x215c11b81a70d36 0x6c420484ab0516 0x69e080889c8043 0xbc0f4421f800a) (w 0x289c0c3807902aa 0x106420f81c70206 0x8440d821f069e 0xbb40c481e11022)) (q (w 0x142198095036e 0x10cc4178025105e 0x4bc07e80128043 0x960028883026a) (w 0x7c17885a3062d 0x206c170874a803f 0xca44088025003e 0x36c0c484070b12))) (q (q (w 0x2014010843d0fce 0x7e00281130866 0x65c219831d0e95 0x140298005003e) (w 0x7e29b8622800b 0xb2404280730da1 0x9c40bb809702d2 0x225449283a28043)) (q (w 0x11a407783d30bd6 0x15434c868f08ae 0x96063849906ae 0x54c10d88771511) (w 0x4408281390282 0x940b687110bf6 0x1d2c0bb892f0542 0x1f4441180050a6a)))) (q (q (q (w 0x201400385a11056 0x206c39885850fce 0x21dc0408002805f 0x5b438880970042) (w 0x5dc150847b004a 0x208c00285350e96 0x1f9c2d0882b0fa2 0x206c39888050b0a)) (q (w 0xe003802f1482 0x17ac43081fb106d 0x15bc34c868d076e 0xbe14588970922) (w 0x15614083390049 0x44039c1050841 0x1540b687110bf6 0x1d2c0bb87d1069e))) (q (q (w 0x208c063802f08be 0x1d2c49782a1000a 0x1f9c40285a11056 0xe00187310b0a) (w 0x14444845f05f1 0x4641585350b2a 0x23344298863022d 0x146c2318469130e)) (q (w 0x8f40478a7f021e 0x440b6871104e2 0x1d2c3e88823000a 0x206c2ca882b163a) (w 0x267422b82548023 0x222423189e7125a 0x14444b7402f8b2a 0x6fc04388610476))))) (q (q (q (q (w 0xc54179887710a6 0xbc0b6871104e2 0xb6440886270c4a 0x8a409f82d505ae) (w 0x2c7400887e7018e 0x14204881b0a6a 0x165441587d11046 0x46003874b02ee)) (q (w 0xa044fd847900a1 0x1463a5802f8c52 0x115c423894504a9 0x274202ac9ff0d1e) (w 0x1c442fd8271048a 0x5dc02a83bf0792 0x1c11482d50e96 0x83c1408a2280ab))) (q (q (w 0x1c44138831510ee 0x8a416a805502da 0x5dc00880510fce 0x20bc00285d30e96) (w 0x1cc4402882b0006 0xa45214003800e 0x10a40c940118596 0x1bf443b852b01b2)) (q (w 0x5dc49782cd062a 0x66c2e382ed04ee 0xa63a580070006 0x22028c90b155d) (w 0x4202ac4590896 0x39c22c844b0f3e 0x272008c00701b2 0x2e74015408584a6)))) (q (q (q (w 0x1ec032402b800e 0xb240b0801480cb 0xac1b781e700ca 0x1f9c06c845d010a) (w 0xcac4f3406593f6 0x1f2c34880170372 0x1407482c9042a 0x19204ac7d11046)) (q (w 0x59409e86fd0042 0x440bb827713f6 0x124c22b87d68043 0x17ec12240658d22) (w 0x27fc52583bf0e22 0x21dc42187d708ae 0x279c1c0802105e6 0xb543e8809500ca))) (q (q (w 0xb64310860d0c4a 0x14416b881b163a 0x20bc00288050b2a 0x1c00887e71046) (w 0x91408288de8043 0xf9451d8479027a 0x5b438880930bf6 0x9dc40287310042)) (q (w 0x1c0bb80290006 0x2cac019833e8043 0xac0ff856506c2 0x291404283550a86) (w 0xd3c13d845d079a 0x13412d82428057 0xac0048397158e 0xae0bb8277061e))))))) (q (q (q (q (q (q (w 0xd3c42180e90841 0x91404a80988067 0xf94040860d00ea 0xbdc01586210c4a) (w 0x208c4fd803305e6 0xb5c16a817704ee 0x20142ca805105b2 0x1c3f3882f000a)) (q (w 0x18944f380648057 0x117c019404d8c42 0xe0402682f702ae 0xb5c3e888230056) (w 0x20142ca805105b2 0xae3f3882f000a 0xf9451d847900e5 0xac0b687110126))) (q (q (w 0x1cc4010802f069e 0xa40018277100a 0xb5c16c86208043 0x31c00887e68053) (w 0x1d2c00187310042 0x18a448685248007 0x29431c881b0176 0x208c0028409128a)) (q (w 0x162440885130fa2 0x20440d88585105e 0x20ac00188050b12 0x22543198b228023) (w 0x265436d402191ba 0xb0404b83cf0252 0xbb40c686fd13f6 0x85a015c007125e)))) (q (q (q (w 0x116c1ec827d0582 0x1c388818d0056 0x1f9c06382570e96 0x44402882b000a) (w 0xaf2015c7310006 0xb0416f402f8a26 0xac2e9874b000e 0x1f9c06382570e22)) (q (w 0x44402882b000a 0xd42008c7310006 0x3ac579402b8582 0x208c015828b01de) (w 0xb22019c7310fa2 0x206c44e8a57051e 0x1d2c2c488110446 0x442a780030e62))) (q (q (w 0x5dc16080ca809b 0x11a40d24065800e 0x292424c89f10706 0x211c34c84030b4a) (w 0x16542fb85ff112a 0x2bc03a82a280e7 0x1641f282870222 0x25dc09180e90e22)) (q (w 0x1c0bb80c71342 0x17dc010807280b3 0x153c3e8800500b2 0x16611482d9018e) (w 0x16942bb81f30645 0x225442383ff0806 0x7e2039c0c711ba 0x2d0c08c88bb04da))))) (q (q (q (q (w 0x1f44411802b01de 0x1cc31e86150e62 0x16542a78731000a 0x2c40bb8065105e) (w 0x1c441f282871476 0x188447582a880e7 0xac0198b430c6e 0x8431e87d11046)) (q (w 0xa1c0398731018e 0xb5402c816d0e22 0x20bc11482d705b2 0xc002817700ca) (w 0x1343f388050022 0x2042001c74b0e62 0x8c198401184ca 0x100c4a2861f0052))) (q (q (w 0x225442383b71182 0x16542fb85f511ba 0x5c2010c0c70bba 0x18942ed860700b6) (w 0x18a440d8b1d0052 0xffc20183ed003a 0x165424387d11046 0x31c2ee82d905ae)) (q (w 0x1143f380050e62 0xc23a837f105e 0xa44a2806a803b 0x17ac1db86e90036) (w 0x7433a866b11d6 0x17742ca811f023a 0x1f9c010828b018e 0xdfc417882b008a)))) (q (q (q (w 0x1441187310006 0x21a43b386fc803b 0x2b9400e80e90043 0x1d2c001819108ea) (w 0xae003821a803b 0x255a019c00710ed 0x1c2f3404d800e 0x16e00381e480b3)) (q (w 0x163a032c00703f9 0x1c216406b800e 0x206003812880e7 0x8aa042c007024d) (w 0x1c2dd4095800e 0x27600388d08133 0x77a057c007028d 0x1c02340b1800e))) (q (q (w 0xe9401d81f6800f 0x2b432d89691052 0x1864358866d0df2 0x19141a980290b4a) (w 0x2c74092895f0c82 0x165429a81d50d36 0x8b440d403b85aa 0x8407481050076)) (q (w 0x20bc41180050812 0x1d2c0c8882b06fe 0x165402882c115ca 0x1f9c06381910022) (w 0x20bc4158731008a 0x2d84002800306fe 0x123200ec01d0006 0x7401dc5d10322)))))) (q (q (q (q (q (w 0x283459140038006 0xc1c001401d9246 0x117c15d874a808f 0x12fc03c81c4815b) (w 0xc4a065c4f10466 0x33400940e78066 0xa009c133025e 0xc089889f00ae)) (q (w 0x2b411a809c80af 0x22403240ad88be 0xefc1e4871100fe 0x2b457e868d0922) (w 0x20bc4978a410dfa 0x624023887b000a 0xc02b874b0472 0x230c04789e680cb))) (q (q (w 0x22629a82690792 0x2640bd828513f5 0xc0c31280890e22 0xbd417b80650b2a) (w 0x15c02381250e96 0x208c3e880050516 0x201441585350006 0x32c40840479036)) (q (w 0x1f9c04e88571486 0x21ec05d80db019a 0x15c023874b0202 0x11e00181891036) (w 0x11c05a89e90fa5 0x6243a5810110f6 0x2b9401040478006 0x1d2c0c5810108ea)))) (q (q (q (w 0xc0d38003008e 0x8c407340038e96 0xe1a010c04d02ee 0x11e2f5864503aa) (w 0x75433a86b50905 0xf240124047808e 0x1c22012c2db02da 0x17ac34a806712f2)) (q (w 0x1f7c4a286eb0dd2 0xa0c2be857f1012 0x9e401c82c5103a 0x940af871280af) (w 0x15fc40987e90956 0x209c29a82830afa 0x15c13c80390e66 0x1f8405287dc804b))) (q (q (w 0x5b4057870680cb 0xefc4748727042a 0x6f401a803306ce 0x3a403d80630352) (w 0x2394155841d0802 0x18e01181ee806b 0x2e5430688c10806 0x251408b86210e4e)) (q (w 0x225442385af1412 0x269c37c86f10bd6 0xa2c58e803508be 0x165420482db00ca) (w 0x26616886de806b 0x2762ca84ab128a 0x15f401a828b0e8a 0x15c13c80390506))))) (q (q (q (q (w 0x962bd857f004a 0x1ff4403809d0729 0xe4145857b004a 0xd63da8064804b) (w 0xc002814f0049 0x743a24025858e 0x31c023401d8516 0x209c29a857f0fd2)) (q (w 0xb1c01c857b103a 0x15ec399405785b6 0x94001800500ae 0xbe017880880af) (w 0x1894201861f13cd 0xedc47586eb1142 0x18bc31b85eb10c2 0xba032c59505b6))) (q (q (w 0xbe01c87df0afa 0x1f5c1a9895f0c15 0xa2c14f81f30496 0x49417a81d505b6) (w 0x2c7402880290a6a 0x3bc1a3409d8b2a 0x218434d88290a7a 0x274317884111e6)) (q (w 0x2c7429a80290cb6 0x282204ec59500a2 0x165404e85090132 0x15fc017828b0812) (w 0x15f401a402f858e 0xbc063857f0fbe 0xc01c80050812 0xbe02b8025058e)))) (q (q (q (w 0x118c4f3892d011d 0x125401f80ce806b 0x1f41a9868d0d36 0x2240b7803515fa) (w 0x189431386070cba 0x4941818b1d05ea 0x1ca40ea85350b2a 0x14204802f0e56)) (q (w 0xa2c16380030072 0xbe02b82db004a 0x1ff410c85890ff5 0x202201ac039008a) (w 0x1f7c063857d04ca 0x15f40d5403f8072 0xb6c3ff804680fb 0x7641174047818e))) (q (q (w 0x15f400e81910b9e 0x1f40638535008e 0x16841638035007e 0x1ca410c830c803b) (w 0x1402b802f003a 0xb1c01280030072 0x760c88904800b 0xfe400180530009)) (q (w 0x30c02040038006 0xb5450283650dbe 0x165416982f3062a 0x1472002c51301e6) (w 0x16542338437087e 0x1fdc598882e804b 0x12ec2f0402f8006 0x24b42ff88390736)))))))) (q (q (q (q (q (q (q (w 0x1be43788345091e 0x269c0cf84ab153e 0x165441187d11036 0xc3fb843708ce) (w 0x9c400240358a26 0x1d2c56e81770e22 0x204401a84c102ba 0x10fc2e987e70b12)) (q (w 0x121c05c8467086e 0xc3fb88230fa2 0xdd2002c82b0b42 0x6bc10589870bd6) (w 0xd60638595163a 0x17ac14681731199 0xd201fc4d70dd6 0x16243f384410872))) (q (q (w 0x208c00187f7095e 0x11b440040358fa2 0xfa401a80418686 0xc3fb85890fce) (w 0xe1425b40358b2a 0x5ac01f40478712 0x208c3e88687018e 0x144c25580470b2a)) (q (w 0x11b40cf403f8a6a 0x1a0a02bc5950686 0xf443788839052e 0xfc2358427110e) (w 0x204428984ab00ae 0x165400187f7006a 0x6bc083890e806b 0xfa406385950516)))) (q (q (q (w 0x208c3e886650346 0x16243f384af007f 0xc2203ec0030fee 0x2284379888101e6) (w 0x110403e853908da 0x1fdc2c487e707d2 0x42203ec82b0006 0x117c217874b04a2)) (q (w 0x12c25a40898322 0x4ac15c813d072e 0xbcc2ba88310dfa 0x1fdc079809f0e96) (w 0x1a140c885950006 0xe04044c0890097 0x208c3e887e70d0e 0x22b2047c8050866))) (q (q (w 0x261c04ccb2f0c7e 0xd9416b82d901c6 0x23c22080c70b2a 0xc3fb88230fa2) (w 0x23e41588110a26 0x220418d88350779 0xbdc17a85eb108e 0x27c37c86f10de6)) (q (w 0xda429c846d1142 0x1f440880f3011e 0x165400187f71046 0x20ac0178005006a) (w 0x12425a407d8e62 0x1f9c02583330732 0x108c23584390212 0xd440d828100fa))))) (q (q (q (q (w 0xc3fb8005100a 0x20ac01784330e62 0x162406e87e6800b 0x1fdc41187d1095e) (w 0x98c26b40358006 0x109428780470b62 0x144c25580570362 0x14d401a8811016e)) (q (w 0x1fdc41187d11036 0x165441585a10006 0x12bc260803e806b 0x10e422080030fee) (w 0x7b201fc5890fce 0x16243f3803f08da 0x2d9a01fc0030fee 0x12a023c34900ba))) (q (q (w 0x208c3e886610702 0x117c0238aab0866 0x1874312812b0cb2 0x1b0c47a82470e22) (w 0x6c405586150cf2 0xb5c16c8025100a 0xc3fb85130e02 0x161a012c7d11046)) (q (w 0x31c0718bd904c6 0x208c3e880250fce 0x1c0416c82d70a26 0x193c1978948804b) (w 0x218432888390efe 0x245445085d90de2 0x941b4853908da 0x144c38082d705b2)))) (q (q (q (w 0xd4260803f1022 0x208c0178595000a 0xc3fb882b0e62 0x1f9c063885e800b) (w 0x261c29d8098804b 0xb6416b846d117a 0x114445e804a806b 0x201417a81b50732)) (q (w 0x1194597892b0176 0x208c3e88051076e 0x20442ca80030fee 0x191436f87310b12) (w 0x204431d86eb0bd6 0x1c0414085950b12 0x81201fc5891022 0xd616c80350b82))) (q (q (w 0x18ec36f8861007e 0x208c3e885891022 0x165400187f70e62 0x1ba401a85a8807f) (w 0xffc33588eb10c2 0xfc3f380c707d2 0x1fdc39888230fa2 0x165441580050006)) (q (w 0x22201fc81b005e 0x1fdc232880508a2 0xa0401787310006 0x169436f8381008f) (w 0x142ca882b0a32 0x20444158701005e 0x176a024c02f0b12 0x2e040618573007a)))))) (q (q (q (q (q (w 0x72c36e84b9049e 0x12416b80470362 0x208c3e885891022 0x206c00187f70e62) (w 0x1bac2f588470702 0x19b437286a50dbe 0xfc28c85a50dce 0x1401785951056)) (q (w 0x1f9c063844e807b 0x1fdc01f8519007a 0x20ac00287310006 0xada01ec02f0b2a) (w 0xc3fb86df107e 0x11e54b87e6807f 0x1624408803f0c75 0x1adc3f3403f8b2a))) (q (q (w 0x1cc401e846b007e 0xbc00280030fee 0x8c0e1403d9056 0x23a447b8aa50bc6) (w 0x162440885130956 0x942ca882307ea 0x22943528a6708da 0x1fdc36f86e510c2)) (q (w 0x218401a40238006 0x31c1f483ff0cd6 0x204428c85890fce 0x8c4a285a90b4a) (w 0x165439888230fa2 0x1fdc002802f007a 0x11a011c82b0006 0x211c4a288110b12)))) (q (q (q (w 0xfbc44386f1112a 0x1fdc398803d0046 0x20ac01780050006 0x8e160806a800b) (w 0x674553884f0405 0xddc1d0809302da 0x3cc00288230fa2 0x9600187f70e62)) (q (w 0x213c16c85ad1199 0x3cc0ce811d154e 0xbd417b84670b2a 0x52c51d40358b22) (w 0xd40b6871107ca 0x208c3e8802500aa 0x16542c4881104ee 0x164417a82f708ce))) (q (q (w 0x1fdc0028585105e 0x3c201ec7310006 0x24cc2ef8643127a 0x1b7c31782270c4a) (w 0xa2c06180bd03ea 0xbd417b84670b2a 0xc7c566403f8b22 0x17ec1f280a904ea)) (q (w 0xd401e816d0e22 0xbdc17a803f004a 0x1f442ca859108ce 0x1cc400187f71046) (w 0x204413b80d91036 0x161441781770b12 0x75c408403d800a 0x11343f38589007a))))) (q (q (q (q (w 0xc3fb873101e6 0x1624007403d9036 0x2c1a007c5d107c2 0x8043178ae7107e) (w 0x2c416a8907107a 0x9dc2e880f3062a 0x1406c800f0fce 0xdfc39880030fee)) (q (w 0x12ac558863c808f 0x11c17981af165e 0x36400787e707d2 0x1cc43fb88230fa2) (w 0xdfc4178003000a 0x201443e85d10046 0x3e002881b007a 0x1c444ad83e51475))) (q (q (w 0x9416a816d00aa 0x208c3e88aaf006a 0x11343f385891022 0xbdc2338595000a) (w 0xc3fb859105ea 0x5b409040238e62 0x19ec13a8058804b 0x1c4404985fb07ca)) (q (w 0x2ec05e85df004a 0x6c11386250046 0x119436f85f50c5e 0x16542c882f705ea) (w 0xa2c41187d104ee 0x11343f384e501e6 0x2cc44178177000a 0x6e00187f70e62)))) (q (q (q (w 0x1c4416a8287061d 0x17d4317895d101a 0xb042c8846505e6 0x16240bb88110036) (w 0x3cc145844d0fce 0x20bc00284e50e62 0x6e00187f71662 0x1bf4058827f0065)) (q (w 0x9dc2b484290a8a 0x1744252806b0582 0x139400d880507c2 0xaa002c005001e) (w 0x15942a18545011a 0x554165813b063e 0x1624272867b02a2 0x16002874a801f))) (q (q (w 0x15e43088a1f123d 0x2ef200dc83f10c2 0x5f443c813501be 0x8413780588047) (w 0x8c40154025809a 0x8e01187e68057 0x8c21e85511069 0x20c3a584670b2a)) (q (w 0x220c00187f7000a 0x352011c02f000a 0x20ac48887e70b12 0x1f9a01ac0030fee) (w 0xd4017403d8e5a 0xafc0f140358046 0x1b7c317868d0b4e 0x133c21f8302808f))))))) (q (q (q (q (q (q (w 0xc8420a83ab031e 0xbd4023883f064a 0xa2c2ca82d305ee 0x1260018764808f) (w 0xdc408800d03b9 0x1a6c31e88dd0b3a 0x11a006c81b0a9e 0x1fdc3e8800d0982)) (q (w 0xd4024854f0006 0x22c2006c02f0046 0x220c002808301d2 0x2122011c00d000a) (w 0x119c2ca82071746 0x10f42ee8b5d0c0a 0x1c0440885890fce 0x44c41187d11056))) (q (q (w 0x1fdc00680f70046 0xd601780050006 0xd6c40d8085001d 0x1cc408812d0032) (w 0x1f9c2c48b4501b6 0x140be8433087a 0x287c038400f8b42 0x17ac43083b71256)) (q (w 0x16a437586df0c8a 0x208c2338595001e 0xbc01a80030fee 0xc3fb80f50e96) (w 0x3e011800d01d2 0x14417872d0d3d 0xf200cc00301d2 0x1c414d4035887a)))) (q (q (q (w 0x1cd414580f5143e 0x1b7c32285eb10c2 0x165401a85a90dd6 0x1fdc41184670032) (w 0x3407480050006 0x2d0a006c00f0046 0x1b0a007c39f0c7e 0x16244088a470156)) (q (w 0x9200cc3c904d2 0xc2c5ae40239106 0xd614583e90dae 0x25c1e786771779) (w 0x19ec38886fd02f6 0x1f9c06d81f10032 0x8c0078621006a 0x121c41187d10ba6))) (q (q (w 0xc3fb882b05aa 0x1684002817d0092 0x3401782d905ae 0x73449040198e96) (w 0x3640ba820905e6 0xb5444182770106 0x119c002800d0032 0xbc2ca80030fee)) (q (w 0x274c34d40238516 0x73454640358a46 0x206c262867d0df2 0xe84145854f006a) (w 0x4b424e808a806b 0x19ec37e803501d2 0x162406d81f11022 0xfca01ac0050312))))) (q (q (q (q (w 0x19d41e381590bd6 0x158c44b896d1692 0xc2c0b78b5d1542 0x1f9c1f4843d040e) (w 0x1408987d1006a 0x119c00c854f05aa 0x1afc310828b0b2a 0x3c31286070c4e)) (q (w 0xb6400187f70046 0x3401782d71046 0x1dc0a4400d8e96 0x65c4418013177a) (w 0x1d2c0068805000a 0x51404d8162801f 0xdfc4174013944e 0xb417f87a68033))) (q (q (w 0x8e06b8a27177a 0x8c09a830502a1 0x8d4084808b027a 0x8e0c584a30942) (w 0x24ac06080c90341 0x1b7c32285eb155e 0x165438085a90dd6 0x35c5de8012805b)) (q (w 0xe2c17f85d68027 0x1aac40d4035825e 0x208c3e88341069a 0x3040e886ea806f) (w 0x204400881b1128a 0x5c01b835f0676 0x3a407d8bbd0116 0x23f41e58013006a)))) (q (q (q (w 0x10cc22882990fce 0x208c1bf882f0046 0x20ac00187f7001e 0x1400688050316) (w 0x2bf4098881a8027 0x2abc408862f066a 0x14036800f0e02 0xd7c126881a802f)) (q (w 0x208c3e883350262 0x144c07185868047 0xb6401188110022 0x289c036801705ae) (w 0x1fdc41187d10176 0x1f9c1ea800f0006 0x34402800503e2 0x22c5de849c8023))) (q (q (w 0x14270836700f2 0x1aac08582e4802f 0xcd400b881b03aa 0xc3fb88230fa2) (w 0x3440283d5001e 0x56c1c540178022 0x204438082cf0272 0x20c422a8011002e)) (q (w 0xbc3a5801308be 0x20140c5882b001e 0x9a4008c005001a 0x3e388800f1056) (w 0x1400687791009 0x20c42e885b68027 0x3440283e10026 0x3e3a5800f0027)))))) (q (q (q (q (q (w 0x1d451d8bbd11f5 0x1fc1f1801104be 0x34402800f032a 0x1d2c009874b000a) (w 0x36029872a800b 0x1c8a007c0530e41 0x132c42940118142 0x2262009c53510c2)) (q (w 0x221c4d785a708da 0x17ac43086eb14ce 0xa2c58e829d0c5e 0xdca00bc5950a6a) (w 0x1fbc02f85cf0432 0x8e00280390006 0x12017c57b0ff1 0x9439f40358afe))) (q (q (w 0x1fa42e280378506 0x140178001006a 0x904238403d8006 0x1fa43ed800f0072) (w 0xbc000803d006a 0xbe1638003000a 0xbc002837f02fd 0x1ec0378014805f)) (q (w 0x11e05c87de807b 0x17ac347806704b1 0x17c01c8675112a 0x18a024c0050006) (w 0x19401489730c1a 0x1fbc3f88535163a 0x31c00180050072 0xb6416b828b087a)))) (q (q (q (w 0x100c2b7813f0452 0x1fc43dc804909a6 0x10f406380390fde 0xc01780350fb2) (w 0x2740028279000a 0x1fbc3ec80c7087a 0xe400187eb0fe2 0x12601a802f000a)) (q (w 0x1c0a023c039008d 0xb54179816d0086 0x1ed400b8591064e 0xfc141804701e6) (w 0x2e43da87e1008e 0x1240178035000a 0xe412087de807f 0xd4002803f0172))) (q (q (w 0xd0c400403f8092 0xfa42208bd9117a 0x146445e40438b2a 0xb6402186af12da) (w 0x165400b8b1d05ae 0x1ef4079804787d2 0x1ff408982950ffe 0x12401f87db0072)) (q (w 0xfe01a802f000a 0x225442389450eb1 0x200437883c5068a 0x2c9c06080c9021e) (w 0x14d436b84670082 0xb1421e83e90b2a 0x4401a800f001a 0x1401782db0006))))) (q (q (q (q (w 0xe163803f0492 0x142e78035006d 0xf8c0c0400f8006 0x2acc254845f077e) (w 0xa62008c5cf0072 0x173c00780110766 0xd401780050322 0x53c001400f8006)) (q (w 0x8c0174011800a 0x422011c0110006 0x117c25184a70892 0x3c0c885cf03da) (w 0x8c00180050022 0x2264452842a8007 0x3d44b683ff026e 0xfa402080470086))) (q (q (w 0x5c16c820d0c02 0x49417a8595163a 0xa401640178a6a 0x76c02085db1706) (w 0x165458e828b07d2 0xb6c00b80c10192 0x8c00182c5001a 0xbc002800f0022)) (q (w 0xe00283f9058e 0x22002c26f0055 0x11441cc857504a2 0x73c5b8400d8322) (w 0x1b62007c2b1055a 0xfc43ae859f0612 0x3cc16d865b0bb6 0x19844c3800e8023)))) (q (q (q (w 0xc013400f85b6 0xc0138730802f 0x9e001804e8047 0x3b2014c0030621) (w 0xc2ca882301e6 0xb600182908057 0xa92017c0030061 0xc17e40318006)) (q (w 0xde00180e4806b 0x233a01fc0030525 0xc17340418006 0x126001832c808f) (w 0x281a025c0030235 0xc42d404d8006 0x1460018460809f 0x1012029c00301a5))) (q (q (w 0xc07040558006 0x166001837880af 0x70202ec0030565 0xc059405f8006) (w 0x19600181ba80c7 0x1a033c0030421 0xc07c40078006 0x15e02b80148007)) (q (w 0x5e42528a7d0011 0x1ae07587ac8013 0x206a036c03f0fcd 0x28c3fb406f807e) (w 0x262db800880e3 0xb40bb8033061d 0x5402f803080e7 0x19c039405580aa))))))))) (q (q (q (q (q (q (w 0xf42e9827701b2 0x9602e8049004a 0x208201ec05300ad 0x5c403086cb00d6) (w 0xdac3328609076a 0x12c012874a80a7 0x5c39887f7100a 0x9601f80410052)) (q (w 0x13a020cbd500a1 0x7543d086c504ce 0x144c2878a050b2a 0x43f3404b8a6a) (w 0xc2027c047004a 0xb401e807300ca 0x10f4015403180ba 0x11c02780230fce))) (q (q (w 0xf607f802b804a 0xf2429882210285 0xbac54f89130dbe 0x140a027c3d102d6) (w 0x14602380250812 0x5c001814d0e41 0x45440440038052 0x13a00bc0290fba)) (q (w 0x5343f087df03d6 0x165423380f305b6 0xac01c80170a26 0xf402380510006) (w 0x16144034003804a 0xc40240178006 0x102c130402b81fe 0x4c13589e310a6)))) (q (q (q (w 0x5c2ca88f310c2 0xe43fe85350956 0x3cc01587fb100a 0xa401280030492) (w 0x4c35080408027 0xe43fe80170a26 0xac00187fb100a 0xfa415340138052)) (q (w 0x14d425580010b2a 0x1f6c40280390ffa 0xc3fd80250026 0x10a00bc0290056) (w 0x1a8436089450586 0x23c40b580170dbe 0x16541f487ff0f7a 0x1ff429a84ab0002))) (q (q (w 0x4c3ed88050072 0xac00187fb004a 0xe02280018052 0x2042006c0370019) (w 0x16a009c02901fe 0x17440c8802d04e6 0x5e000827700ba 0x9601f803b0001)) (q (w 0xf84004402b8e82 0x943fb802b0b96 0x2004c2c70002 0x6a006c74b001a) (w 0x20fc207866508da 0x87401980948037 0x1a043d186450392 0x208c58488350bea))))) (q (q (q (q (w 0xb400085d101e6 0xe3453a88d2804b 0x2404158863d112a 0x3cc255823f03aa) (w 0x150c4a8402b87d2 0x804015881b09ca 0x11ac3e283bb0866 0x5c004802508be)) (q (w 0x16542e880231046 0x1d2c009837f105e 0x41f0800d0fce 0x174404a40098052) (w 0xbcc0044013805a 0xfc000874b0026 0xfc00c4009858e 0x12402a40138002))) (q (q (w 0x18b200bc05d005a 0xa041a7862908e6 0x6600080090a9e 0x96014803f1021) (w 0x7e16189af003d 0x117c3a588af002d 0xfc004854f14ce 0xfdc478804c802f)) (q (w 0x19b447b82c3140a 0x1bc437a8839108e 0x12ac29a8823002e 0x1654004802502d6) (w 0xe01f800300da 0x1a9433683a7003d 0x1b9437388f310c2 0xc4a288e90dbe)))) (q (q (q (w 0x12ac29a803f1046 0x1ba001c009004a 0xe00980030032 0x106200bc04b0011) (w 0x41a7874b08ea 0x208c00b806f007e 0x4c0018025007e 0x1fb400e80128007)) (q (w 0x1fdc01780710012 0xe01480030002 0x874179804d01a1 0x6140048073061e) (w 0x275200cc02d0002 0x23c400c80050602 0x165429a84ab02d6 0x17401080130012))) (q (q (w 0xa040034019805a 0x1cc018821300ca 0x9c002400780ba 0x1d2c00c881b000e) (w 0x204402387e707d2 0x1601480031046 0x1600280470015 0xf8c04880690331)) (q (w 0x25c0198166800f 0xd45e2808708ee 0xf8c51d80630272 0x2412f82690e22) (w 0x2e0168001030a 0x18642fe8a2900a5 0x11ac00786410c86 0x23fc169821d0a72)))))) (q (q (q (q (w 0xb6c24382f30066 0x3cc00288230002 0xfa4011874b066e 0x1654001800d0fce) (w 0xa400480131022 0x191441f8010801f 0x6cc36686c10036 0xb6c27c855f035a)) (q (w 0x2c19b80f31046 0x2044289859507d2 0xc01187e70e96 0x1400680090026) (w 0x165c02940118052 0x17fc30d88470f46 0xb6c24386cd0d86 0x3cc00288230002))) (q (q (w 0x1f9c1f48023066e 0x144c2ca8003001a 0xa400480131022 0x17d43e3856c8033) (w 0x2c2c08f84390b72 0xfa4079859512da 0x24e42cb401b8006 0x2ea45b1836b155a)) (q (w 0x228c00d80c5017e 0x5c00883c30032 0x2c19b82db1046 0x2044289859507d2) (w 0x4c00187e70e96 0x14030800d0012 0x228a006c0290046 0x15e436682b10b72)))) (q (q (q (w 0x1b2c309861b1082 0x2c079800d03a6 0xc011874b1022 0xa400280090026) (w 0x1c41880808013 0x1e0008091014e 0x61418a89d513d9 0x28da006c02d0002)) (q (w 0x18c09c8bc50936 0x1640c185528023 0x340088015021a 0x3c0048711000e) (w 0x61408980050016 0x4011802d0e96 0x1f80030812 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h91 h96 h100 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693846 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4136,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1036,(R (R Z2141 u44 44) u58 58),Z3446⟩,⟨(R u100 Z186 100),(R u96 Z1225 96),(R Z2432 u127 127),Z3724⟩,⟨Z545,(R u96 Z1641 96),Z2695,Z3905⟩,⟨(R u96 Z811 96),Z1905,(R u122 (R u121 Z2976 121) 122),Z4014⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4155,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R (R Z2222 u105 105) u123 123),Z3521⟩,⟨Z353,(R Z1313 u58 58),(R Z2483 u108 108),Z3775⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2776,Z3929⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,Z3158,Z4039⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),Z2346,Z3577⟩,⟨Z469,(R Z1444 u91 91),Z2594,Z3826⟩,⟨Z656,Z1765,Z2829,(R Z3971 u15 15)⟩,⟨Z923,Z2019,(R (R u63 Z3235 63) u64 64),Z4087⟩⟩,⟨⟨Z158,Z1188,Z2383,Z3661⟩,⟨(R u78 Z502 78),(R u96 Z1530 96),(R u100 Z2676 100),Z3874⟩,⟨Z771,(R u100 Z1867 100),Z2906,Z3997⟩,⟨Z969,(R u100 Z2054 100),Z3327,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1040,Z2170,Z3475⟩,⟨(R u78 Z288 78),Z1231,Z2437,Z3749⟩,⟨(R Z559 u91 91),(R u96 Z1650 96),(R u37 (R u21 Z2719 21) 37),Z3911⟩,⟨(R u96 (R u78 Z815 78) 96),(R u37 Z1910 37),(R u122 (R u121 Z2980 121) 122),Z4023⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4159,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u37 Z2287 37),Z3545⟩,⟨Z402,(R u27 Z1358 27),(R Z2487 u108 108),Z3783⟩,⟨Z605,Z1712,Z2793,Z3933⟩,⟨Z883,(R u37 Z1969 37),(R (R Z3181 u58 58) u64 64),Z4043⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),(R u78 Z2359 78),Z3603⟩,⟨Z479,(R u21 Z1456 21),(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨(R u78 Z707 78),(R Z1788 u36 36),(R Z2853 u127 127),(R Z3977 u15 15)⟩,⟨Z933,Z2031,(R u96 Z3306 96),Z4092⟩⟩,⟨⟨(R u100 Z174 100),Z1201,(R u63 Z2390 63),Z3670⟩,⟨Z512,(R u96 (R u78 Z1540 78) 96),(R u100 Z2681 100),Z3878⟩,⟨Z775,(R u37 Z1873 37),Z2910,Z4001⟩,⟨Z989,(R u57 Z2067 57),Z3337,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4145 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R (R Z2193 u44 44) u59 59),Z3505⟩,⟨Z331,(R u57 (R u27 Z1248 27) 57),(R (R Z2456 u44 44) u64 64),Z3760⟩,⟨(R Z564 u91 91),(R u96 Z1654 96),Z2753,(R Z3915 u60 60)⟩,⟨(R u96 (R u78 Z819 78) 96),(R u101 Z1933 101),(R u122 Z3093 122),Z4027⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1108 85),(R (R Z2325 u105 105) u125 125),Z3564⟩,⟨Z406,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2547,Z3789⟩,⟨(R Z615 u108 108),(R Z1735 u36 36),Z2804,(R Z3937 u60 60)⟩,⟨Z898,(R u101 Z1988 101),(R u122 Z3201 122),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1166 85),(R u78 Z2368 78),Z3632⟩,⟨Z489,(R u85 Z1487 85),Z2639,Z3835⟩,⟨(R u78 Z720 78),(R u100 Z1800 100),Z2862,Z3982⟩,⟨Z943,Z2045,(R u96 Z3310 96),(R Z4097 u60 60)⟩⟩,⟨⟨Z178,(R u96 Z1216 96),Z2412,Z3712⟩,⟨Z521,(R u78 Z1546 78),(R u100 Z2685 100),Z3882⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1891 101),(R u57 Z2925 57),Z4006⟩,⟨(R Z1010 u28 28),(R u57 Z2080 57),Z3412,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4150,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3512⟩,⟨Z343,Z1294,(R (R Z2461 u44 44) u64 64),Z3764⟩,⟨Z570,(R u96 Z1658 96),Z2767,Z3921⟩,⟨(R u96 Z823 96),(R u101 Z1938 101),(R u57 Z3112 57),(R Z4031 u60 60)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1112 85),Z2335,Z3570⟩,⟨(R (R Z455 u89 89) u105 105),(R u96 Z1437 96),(R (R Z2563 u52 52) u58 58),Z3816⟩,⟨(R u78 Z645 78),(R u100 Z1753 100),(R u63 Z2814 63),(R Z3963 u15 15)⟩,⟨Z906,(R u101 Z1998 101),(R u63 Z3231 63),Z4083⟩⟩,⟨⟨Z141,(R u85 Z1170 85),(R u78 Z2373 78),Z3644⟩,⟨(R u78 Z497 78),Z1518,(R (R Z2644 u113 113) u123 123),Z3861⟩,⟨Z762,(R u100 Z1857 100),(R (R Z2881 u52 52) u64 64),Z3991⟩,⟨(R u27 Z954 27),(R u100 Z2050 100),Z3319,Z4114⟩⟩,⟨⟨(R u100 Z182 100),Z1220,Z2421,Z3718⟩,⟨(R Z534 u15 15),(R u96 Z1582 96),(R u100 Z2690 100),Z3886⟩,⟨(R u78 Z807 78),(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4010⟩,⟨(R (R Z1015 u28 28) u52 52),Z2126,Z3434,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4137,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1037,(R (R Z2143 u44 44) u58 58),Z3470⟩,⟨(R u100 Z187 100),(R u96 Z1226 96),(R Z2433 u127 127),Z3737⟩,⟨Z547,(R u96 Z1643 96),Z2700,Z3907⟩,⟨Z812,(R u37 Z1906 37),(R u122 (R u121 Z2977 121) 122),Z4017⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4156 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),Z2276,Z3522⟩,⟨Z385,(R (R Z1314 u28 28) u58 58),(R Z2484 u108 108),Z3776⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2777,Z3930⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),Z3178,Z4040⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1133 21),(R Z2351 u14 14),Z3578⟩,⟨Z473,Z1447,Z2613,Z3827⟩,⟨(R u78 Z703 78),Z1782,Z2838,(R Z3972 u15 15)⟩,⟨Z926,Z2021,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4088⟩⟩,⟨⟨(R Z163 u36 36),Z1189,(R u63 Z2385 63),Z3663⟩,⟨(R u78 Z503 78),(R u78 Z1536 78),Z2678,Z3875⟩,⟨Z772,(R (R u100 Z1868 100) u108 108),Z2907,Z3998⟩,⟨Z972,(R u100 Z2055 100),Z3328,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,Z2181,Z3488⟩,⟨(R u78 Z291 78),(R u57 (R u27 Z1239 27) 57),Z2439,Z3756⟩,⟨(R Z561 u91 91),(R u96 Z1651 96),(R u37 (R u21 Z2720 21) 37),Z3912⟩,⟨(R u78 Z816 78),(R u37 Z1911 37),(R u122 (R u121 Z2981 121) 122),Z4024⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4162 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),Z2299,Z3546⟩,⟨Z403,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u57 Z2490 57),Z3784⟩,⟨Z612,Z1729,Z2794,Z3934⟩,⟨Z894,(R u37 Z1970 37),(R Z3182 u64 64),Z4044⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1156 85),(R u78 Z2362 78),Z3604⟩,⟨(R Z480 u14 14),(R u21 Z1461 21),(R (R Z2619 u52 52) u59 59),Z3831⟩,⟨(R u78 Z716 78),(R u100 Z1796 100),(R Z2856 u127 127),(R (R Z3978 u15 15) u60 60)⟩,⟨Z934,(R u100 Z2042 100),Z3307,Z4093⟩⟩,⟨⟨Z175,(R Z1203 u32 32),(R u63 Z2394 63),Z3707⟩,⟨(R u27 Z515 27),(R u96 Z1541 96),Z2682,Z3879⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z2911,Z4002⟩,⟨Z990,(R u57 Z2070 57),Z3339,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R (R Z2194 u44 44) u59 59),Z3508⟩,⟨Z333,(R u57 (R u27 Z1251 27) 57),(R (R Z2458 u44 44) u64 64),Z3761⟩,⟨Z565,(R u96 Z1655 96),Z2764,Z3916⟩,⟨(R u96 Z820 96),(R u101 Z1934 101),(R (R Z3103 u108 108) u123 123),Z4028⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1109 85),Z2329,Z3566⟩,⟨(R u1 Z408 1),(R u96 Z1431 96),Z2551,Z3791⟩,⟨(R Z616 u108 108),(R u100 Z1749 100),Z2806,Z3938⟩,⟨Z899,(R u101 Z1995 101),(R Z3208 u125 125),Z4048⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1167 85),Z2369,Z3635⟩,⟨(R u78 Z491 78),(R (R Z1496 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z3840⟩,⟨(R u78 Z721 78),(R u100 Z1801 100),Z2863,Z3983⟩,⟨(R u27 Z944 27),Z2046,(R Z3311 u127 127),(R Z4098 u60 60)⟩⟩,⟨⟨Z179,(R u96 Z1217 96),Z2413,Z3713⟩,⟨(R u27 Z522 27),Z1553,(R u100 Z2687 100),Z3883⟩,⟨(R u78 Z804 78),(R u101 Z1892 101),(R u57 Z2926 57),Z4007⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2083 57),Z3424,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4151 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2218 u105 105) u108 108),Z3515⟩,⟨Z344,(R (R Z1310 u28 28) u58 58),Z2464,Z3769⟩,⟨Z576,Z1659,Z2768,Z3922⟩,⟨Z830,(R u101 Z1939 101),(R u63 (R u57 Z3117 57) 63),Z4032⟩⟩,⟨⟨(R u1 Z92 1),Z1128,Z2340,Z3572⟩,⟨Z459,(R u96 Z1438 96),(R (R Z2565 u52 52) u58 58),Z3820⟩,⟨(R u78 Z647 78),(R u100 Z1754 100),(R u63 Z2815 63),(R Z3964 u15 15)⟩,⟨Z920,(R u101 Z1999 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4084⟩⟩,⟨⟨Z146,(R u85 Z1171 85),(R u78 Z2375 78),Z3645⟩,⟨(R u78 Z498 78),(R (R Z1521 u14 14) u32 32),(R Z2645 u123 123),Z3866⟩,⟨Z763,(R u100 Z1860 100),(R Z2883 u64 64),Z3992⟩,⟨(R u27 Z956 27),Z2051,Z3321,Z4115⟩⟩,⟨⟨(R u100 Z183 100),Z1221,Z2426,Z3719⟩,⟨Z539,(R u96 Z1587 96),Z2691,Z3898⟩,⟨Z808,(R u101 Z1898 101),(R u122 (R u121 Z2973 121) 122),(R Z4011 u60 60)⟩,⟨Z1020,Z2135,Z3436,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4138 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,Z2161,Z3471⟩,⟨(R u78 Z284 78),Z1227,(R Z2434 u127 127),Z3739⟩,⟨Z551,(R u96 Z1645 96),(R u37 (R u21 Z2710 21) 37),Z3908⟩,⟨(R u96 Z813 96),(R u37 Z1907 37),(R u122 (R u121 Z2978 121) 122),Z4020⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4157 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),(R u37 Z2278 37),Z3524⟩,⟨Z400,(R Z1335 u89 89),Z2485,Z3778⟩,⟨Z593,(R u101 (R u65 Z1692 65) 101),Z2778,Z3931⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),(R (R Z3179 u58 58) u64 64),Z4041⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),Z2356,Z3579⟩,⟨Z474,(R u21 Z1449 21),(R (R Z2615 u52 52) u59 59),Z3828⟩,⟨(R u78 Z704 78),Z1785,Z2839,(R Z3973 u15 15)⟩,⟨Z930,Z2025,(R u96 Z3303 96),Z4089⟩⟩,⟨⟨Z172,Z1194,Z2387,Z3665⟩,⟨(R u78 Z504 78),(R u96 Z1537 96),(R u100 Z2679 100),Z3876⟩,⟨Z773,(R (R u100 Z1869 100) u108 108),Z2908,Z3999⟩,⟨(R Z983 u91 91),(R u100 Z2056 100),Z3331,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2183,Z3491⟩,⟨(R u78 Z293 78),(R u57 Z1242 57),Z2444,Z3758⟩,⟨(R Z562 u91 91),(R u96 Z1652 96),(R u101 (R u85 Z2736 85) 101),Z3913⟩,⟨(R u96 (R u78 Z817 78) 96),(R u37 Z1913 37),(R u122 (R u121 Z2982 121) 122),Z4025⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4163,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u101 Z2304 101),Z3551⟩,⟨Z404,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2511,Z3786⟩,⟨(R Z613 u108 108),Z1732,Z2795,Z3935⟩,⟨Z896,(R u101 Z1986 101),(R Z3183 u58 58),Z4045⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1157 85),(R u78 Z2365 78),Z3613⟩,⟨(R u78 Z486 78),(R u21 Z1462 21),(R Z2620 u59 59),Z3832⟩,⟨(R u78 Z718 78),(R u100 Z1797 100),(R Z2858 u127 127),(R Z3979 u15 15)⟩,⟨Z936,(R u100 Z2043 100),(R u96 Z3308 96),Z4095⟩⟩,⟨⟨(R u100 Z176 100),(R Z1206 u32 32),(R u63 Z2399 63),Z3708⟩,⟨Z516,(R u96 (R u78 Z1542 78) 96),(R u100 Z2683 100),Z3880⟩,⟨Z795,(R u101 Z1889 101),(R u57 Z2923 57),Z4003⟩,⟨Z992,(R u57 Z2074 57),Z3341,Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4148,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R (R Z2195 u44 44) u59 59),Z3509⟩,⟨Z334,Z1288,(R Z2459 u64 64),Z3762⟩,⟨Z566,(R u96 Z1656 96),Z2765,(R Z3919 u15 15)⟩,⟨Z821,(R u101 Z1936 101),(R u63 (R u57 Z3106 57) 63),Z4029⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1110 85),Z2330,Z3568⟩,⟨(R u65 Z434 65),(R u96 Z1432 96),Z2560,Z3792⟩,⟨(R Z617 u108 108),(R u100 Z1750 100),(R u63 Z2811 63),(R Z3961 u15 15)⟩,⟨Z901,(R u101 Z1996 101),(R u63 Z3225 63),Z4081⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1168 85),(R u78 Z2370 78),Z3639⟩,⟨(R u78 Z492 78),Z1500,(R (R Z2642 u113 113) u123 123),Z3841⟩,⟨(R u78 Z723 78),Z1808,Z2869,Z3984⟩,⟨(R u27 Z945 27),(R u100 Z2048 100),Z3317,Z4099⟩⟩,⟨⟨(R u100 Z180 100),Z1218,Z2415,Z3715⟩,⟨(R u27 Z528 27),(R u63 (R u27 Z1566 27) 63),Z2688,Z3884⟩,⟨(R u78 Z805 78),(R u101 Z1894 101),(R u57 Z2927 57),Z4008⟩,⟨(R (R Z1013 u28 28) u52 52),Z2117,Z3432,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3517⟩,⟨Z346,(R (R Z1311 u28 28) u58 58),Z2469,Z3773⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2770,Z3923⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1940 101),(R u63 (R u57 Z3118 57) 63),Z4036⟩⟩,⟨⟨(R u1 Z102 1),Z1129,Z2341,Z3574⟩,⟨Z462,(R u96 Z1439 96),(R (R Z2567 u52 52) u58 58),Z3823⟩,⟨(R u78 Z648 78),Z1756,(R u63 Z2823 63),(R Z3968 u15 15)⟩,⟨Z921,(R u101 Z2000 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4085⟩⟩,⟨⟨Z149,Z1180,Z2376,Z3649⟩,⟨Z499,(R (R Z1524 u14 14) u32 32),Z2674,Z3868⟩,⟨Z764,(R (R u100 Z1865 100) u108 108),(R (R Z2884 u52 52) u64 64),Z3995⟩,⟨Z959,Z2052,Z3322,Z4116⟩⟩,⟨⟨Z184,(R u96 Z1222 96),(R Z2429 u127 127),Z3721⟩,⟨Z542,(R u96 Z1637 96),(R u100 Z2692 100),Z3899⟩,⟨(R u96 Z809 96),(R u101 Z1901 101),(R u122 (R u121 Z2974 121) 122),(R Z4012 u60 60)⟩,⟨Z1021,(R (R Z2138 u44 44) u58 58),Z3437,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4139,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,(R (R Z2165 u105 105) u108 108),Z3473⟩,⟨(R u78 Z287 78),(R u96 Z1228 96),Z2435,Z3742⟩,⟨Z556,(R u96 Z1647 96),(R u37 (R u21 Z2716 21) 37),Z3910⟩,⟨(R u78 Z814 78),(R u37 Z1908 37),(R u122 (R u121 Z2979 121) 122),Z4021⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4158,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u37 Z2281 37),Z3525⟩,⟨Z401,(R u27 Z1352 27),(R Z2486 u108 108),Z3780⟩,⟨Z594,(R u101 (R u65 Z1698 65) 101),Z2791,Z3932⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),(R (R Z3180 u58 58) u64 64),Z4042⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),Z2358,Z3598⟩,⟨Z475,(R u21 Z1452 21),(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨(R u78 Z705 78),(R Z1787 u36 36),Z2842,(R Z3974 u15 15)⟩,⟨Z932,Z2026,(R u96 Z3305 96),Z4090⟩⟩,⟨⟨Z173,Z1195,(R u63 Z2388 63),Z3668⟩,⟨Z509,(R u96 (R u78 Z1538 78) 96),Z2680,Z3877⟩,⟨Z774,(R (R u100 Z1870 100) u108 108),Z2909,Z4000⟩,⟨(R Z988 u91 91),Z2061,Z3333,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4144,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R (R Z2191 u44 44) u59 59),Z3500⟩,⟨(R Z296 u69 69),(R u57 Z1245 57),Z2450,Z3759⟩,⟨(R Z563 u91 91),(R u96 Z1653 96),(R u101 (R u85 Z2742 85) 101),Z3914⟩,⟨(R u78 Z818 78),(R u101 Z1932 101),(R u122 Z3091 122),Z4026⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4165 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u101 Z2317 101),Z3563⟩,⟨Z405,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2541,Z3787⟩,⟨(R Z614 u108 108),(R Z1734 u36 36),Z2802,Z3936⟩,⟨Z897,(R u101 Z1987 101),(R (R Z3184 u58 58) u64 64),Z4046⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1159 85),Z2366,Z3620⟩,⟨Z488,(R u85 Z1475 85),Z2630,Z3833⟩,⟨(R u78 Z719 78),(R u100 Z1799 100),Z2859,Z3981⟩,⟨(R u27 Z941 27),(R u100 Z2044 100),(R u96 Z3309 96),Z4096⟩⟩,⟨⟨(R u100 Z177 100),(R u96 Z1213 96),Z2409,Z3710⟩,⟨(R u27 Z520 27),(R u78 Z1543 78),Z2684,Z3881⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1890 101),(R u57 Z2924 57),Z4004⟩,⟨Z995,(R u57 Z2076 57),Z3351,Z4126⟩⟩⟩,⟨⟨⟨⟨Z35,Z4149,Z35,Z35⟩,(R u85 Z1066 85),Z2214,Z3510⟩,⟨Z335,Z1293,(R (R Z2460 u44 44) u64 64),Z3763⟩,⟨Z567,(R u96 Z1657 96),Z2766,Z3920⟩,⟨(R u96 Z822 96),(R u101 Z1937 101),(R u57 Z3111 57),Z4030⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1111 85),Z2332,Z3569⟩,⟨(R u65 Z443 65),(R u96 Z1433 96),(R (R Z2562 u52 52) u58 58),Z3810⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1752 100),Z2813,(R Z3962 u15 15)⟩,⟨Z903,(R u101 Z1997 101),(R u63 Z3227 63),Z4082⟩⟩,⟨⟨Z139,(R u85 Z1169 85),(R u78 Z2371 78),Z3641⟩,⟨(R u78 Z496 78),Z1507,(R Z2643 u113 113),Z3854⟩,⟨Z755,Z1811,(R (R Z2880 u52 52) u64 64),Z3990⟩,⟨Z946,(R u100 Z2049 100),Z3318,Z4100⟩⟩,⟨⟨Z181,(R u96 Z1219 96),Z2417,Z3716⟩,⟨(R u27 Z532 27),(R u63 (R u27 Z1571 27) 63),(R u100 Z2689 100),Z3885⟩,⟨(R u96 (R u78 Z806 78) 96),(R u101 Z1895 101),(R u57 Z2928 57),Z4009⟩,⟨(R (R Z1014 u28 28) u52 52),Z2122,Z3433,(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4154,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3519⟩,⟨(R Z349 u69 69),(R (R Z1312 u28 28) u58 58),(R Z2482 u108 108),Z3774⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2771,Z3927⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),(R u57 Z3124 57),Z4037⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),Z2343,Z3575⟩,⟨Z463,Z1440,(R Z2590 u113 113),Z3825⟩,⟨(R u78 Z651 78),Z1763,(R u63 Z2824 63),(R Z3970 u15 15)⟩,⟨Z922,Z2011,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4086⟩⟩,⟨⟨Z155,Z1182,Z2382,Z3651⟩,⟨Z500,(R u96 (R u78 Z1529 78) 96),Z2675,Z3873⟩,⟨Z765,(R (R u100 Z1866 100) u108 108),(R (R Z2885 u52 52) u64 64),Z3996⟩,⟨Z968,Z2053,Z3325,Z4117⟩⟩,⟨⟨(R u100 Z185 100),(R u96 Z1223 96),(R Z2431 u127 127),Z3722⟩,⟨Z543,(R u96 Z1639 96),(R u100 Z2693 100),Z3901⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2975 121) 122),Z4013⟩,⟨Z1023,(R (R Z2140 u44 44) u58 58),Z3439,Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
