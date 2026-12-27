import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2704203 : Store4 := (node (node (node (node (node (lf 57349) (lf 105565532881064) (lf 1071986469257216176) (lf 57349)) (node (lf 1543675923) (lf 565315) (lf 3195179) (lf 1543675923)) (node (lf 303139) (lf 12396644407632502292496) (lf 12080930868) (lf 303139)) (node (lf 15906250925) (lf 53332488618016) (lf 1032259) (lf 15906250925))) (node (node (lf 4630814725) (lf 68723839311925) (lf 68726792364093) (lf 4630814725)) (node (lf 1237015) (lf 5839118407) (lf 3326271) (lf 1237015)) (node (lf 88255274414894044026257412) (lf 6174687252) (lf 105564391079976) (lf 88255274414894044026257412)) (node (lf 1450033) (lf 129757943210180) (lf 15033417824) (lf 1450033))) (node (node (lf 11208351879) (lf 16980123837) (lf 572024230268092478) (lf 11208351879)) (node (lf 1794203) (lf 745549) (lf 3211615) (lf 1794203)) (node (lf 783718705347707014) (lf 68725987057755) (lf 123157382692916) (lf 783718705347707014)) (node (lf 11879686289) (lf 8121032807) (lf 1925246) (lf 11879686289))) (node (node (lf 11611021453) (lf 1564847) (lf 3178765) (lf 11611021453)) (node (lf 1318945) (lf 15906480269) (lf 3342703) (lf 1318945)) (node (lf 483375) (lf 69825498701911) (lf 12885884992) (lf 483375)) (node (lf 103915996881045) (lf 1941613) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 548883) (lf 8254890043) (lf 1007667) (lf 548883)) (node (lf 10134659219) (lf 1614019) (lf 3326251) (lf 10134659219)) (node (lf 1351843) (lf 15101206733) (lf 1335363) (lf 1351843)) (node (lf 15906218125) (lf 1153045214564843680) (lf 835670) (lf 15906218125))) (node (node (lf 10000375941) (lf 11658900734477227950124) (lf 140754468831452) (lf 10000375941)) (node (lf 1237139) (lf 6912794631) (lf 3244363) (lf 1237139)) (node (lf 99517413499013) (lf 51682885648454) (lf 123156577386536) (lf 99517413499013)) (node (lf 26941055115281) (lf 1062977070777794724) (lf 138553766936676) (lf 26941055115281))) (node (node (lf 2751537159) (lf 16980091053) (lf 17248821441) (lf 2751537159)) (node (lf 990879889287708812) (lf 1925325) (lf 3342687) (lf 990879889287708812)) (node (lf 468400752277372964) (lf 68725987057741) (lf 15772057652) (lf 468400752277372964)) (node (lf 7084346957107568115856) (lf 66527500738601) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 9731956871) (lf 35738356162593) (lf 3211553) (lf 9731956871)) (node (lf 1297089473536073744) (lf 6376005711) (lf 10939924496) (lf 1297089473536073744)) (node (lf 1925293) (lf 12913153249393756520526) (lf 1597526) (lf 1925293)) (node (lf 103366241058964) (lf 13429788191944845393964) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 1335431) (lf 12819341499) (lf 67076786634802) (lf 1335431)) (node (lf 172051) (lf 6778626117) (lf 3227955) (lf 172051)) (node (lf 55528357437477) (lf 1008921229322190992) (lf 15301640227) (lf 55528357437477)) (node (lf 7449485359) (lf 1876069) (lf 16912449622) (lf 7449485359))) (node (node (lf 13221798021) (lf 12685107381) (lf 1153060608667254972) (lf 13221798021)) (node (lf 2214764553) (lf 7047012421) (lf 3178833) (lf 2214764553)) (node (lf 8412490009117514285188) (lf 6376104027) (lf 15771959336) (lf 8412490009117514285188)) (node (lf 106114751783081) (lf 495453140528414790) (lf 983142) (lf 106114751783081))) (node (node (lf 139273) (lf 1432179870104240174) (lf 3195139) (lf 139273)) (node (lf 10403111055) (lf 1679437) (lf 3178861) (lf 10403111055)) (node (lf 97318121824421) (lf 16980353243) (lf 12885450816) (lf 97318121824421)) (node (lf 11289668610479358230546) (lf 15638233256) (lf 11289668610479358230546) (lf 11289668610479358230546))) (node (node (lf 1187857) (lf 35738289143840) (lf 3309861) (lf 1187857)) (node (lf 12953329809) (lf 7449862223) (lf 9664380944) (lf 12953329809)) (node (lf 3288703013) (lf 123160269373646) (lf 835651) (lf 3288703013)) (node (lf 1515671) (lf 69826438291535) (lf 1515671) (lf 1515671)))) (node (node (node (lf 1089541) (lf 35738222026805) (lf 8523833435) (lf 1089541)) (node (lf 434197) (lf 6778626117) (lf 3244349) (lf 434197)) (node (lf 55528894341157) (lf 6107619411) (lf 1335416) (lf 55528894341157)) (node (lf 7449600047) (lf 486445941139456068) (lf 15033262176) (lf 7449600047))) (node (node (lf 4764917767) (lf 12953559221) (lf 69827176546398) (lf 4764917767)) (node (lf 2147647496) (lf 57179302821896) (lf 3178845) (lf 2147647496)) (node (lf 10846892702916925472774) (lf 4501428942933745877018) (lf 105565196386356) (lf 10846892702916925472774)) (node (lf 106114751766697) (lf 1908841) (lf 1925240) (lf 106114751766697))) (node (node (lf 92918464454789) (lf 12953575599) (lf 3293443) (lf 92918464454789)) (node (lf 999887088542466190) (lf 6241755205) (lf 3342701) (lf 999887088542466190)) (node (lf 8560118009301034123428) (lf 1826911) (lf 125357211287616) (lf 8560118009301034123428)) (node (lf 32988906012708) (lf 876643) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 7674566190327676371080) (lf 9445602264933595545760) (lf 3260711) (lf 7674566190327676371080)) (node (lf 15100813457) (lf 1712209) (lf 138548129792016) (lf 15100813457)) (node (lf 7315234853) (lf 53332689952801) (lf 983107) (lf 7315234853)) (node (lf 12953526453) (lf 17248886961) (lf 12953526453) (lf 12953526453))))) (node (node (node (node (lf 155653) (lf 1531963) (lf 1153052362329948336) (lf 155653)) (node (lf 1812127763) (lf 581699) (lf 3244331) (lf 1812127763)) (node (lf 319523) (lf 15101206735) (lf 12886237248) (lf 319523)) (node (lf 12684992677) (lf 1013431976714698912) (lf 1597566) (lf 12684992677))) (node (node (lf 10000343173) (lf 68723839311917) (lf 68727664902236) (lf 10000343173)) (node (lf 5838659603) (lf 6912860231) (lf 3350935) (lf 5838659603)) (node (lf 99517413531813) (lf 5503483924) (lf 11274838056) (lf 99517413531813)) (node (lf 35737416622121) (lf 129757943210148) (lf 15301656676) (lf 35737416622121))) (node (node (lf 1122313) (lf 12685058221) (lf 17249050849) (lf 1122313)) (node (lf 10403094669) (lf 745551) (lf 3277151) (lf 10403094669)) (node (lf 1384489) (lf 8389369947) (lf 125356405981236) (lf 1384489)) (node (lf 12953460905) (lf 66527500754985) (lf 16912449656) (lf 12953460905))) (node (node (lf 13758505101) (lf 1581121) (lf 3277079) (lf 13758505101)) (node (lf 4362346513) (lf 8707854109071898083468) (lf 3252619) (lf 4362346513)) (node (lf 876603) (lf 69825498701903) (lf 138551351017536) (lf 876603)) (node (lf 103366442524836) (lf 68726792429645) (lf 103366442524836) (lf 103366442524836)))) (node (node (node (lf 9518817198302440767492) (lf 4228341811) (lf 811091) (lf 9518817198302440767492)) (node (lf 10403094675) (lf 1630403) (lf 3178801) (lf 10403094675)) (node (lf 1368227) (lf 123709085556881) (lf 704547) (lf 1368227)) (node (lf 1433647) (lf 1153045214430625952) (lf 876630) (lf 1433647))) (node (node (lf 11074117765) (lf 106115557187765) (lf 140754468831420) (lf 11074117765)) (node (lf 1237127) (lf 56630687948871) (lf 3260747) (lf 1237127)) (node (lf 125906229502117) (lf 51682885648406) (lf 125355600674856) (lf 125906229502117)) (node (lf 35737416572945) (lf 61029808365639) (lf 15301853284) (lf 35737416572945))) (node (node (lf 2751537157) (lf 1564735) (lf 141304157438144) (lf 2751537157)) (node (lf 990895282853200020) (lf 1925327) (lf 3228003) (lf 990895282853200020)) (node (lf 468396903785332744) (lf 8389369933) (lf 12080578612) (lf 468396903785332744)) (node (lf 3959857203) (lf 7047258153) (lf 3959857203) (lf 3959857203))) (node (node (lf 96216999387271) (lf 35738221944865) (lf 3326241) (lf 96216999387271)) (node (lf 1319057) (lf 7449747535) (lf 98965710602256) (lf 1319057)) (node (lf 1925295) (lf 12913288357932669026382) (lf 15033172035) (lf 1925295)) (node (lf 846777897163456660) (lf 16980484325) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 1597575) (lf 12819325083) (lf 8523849851) (lf 1597575)) (node (lf 3556941843) (lf 827461) (lf 3277107) (lf 3556941843)) (node (lf 29139809902597) (lf 712787) (lf 1925155) (lf 29139809902597)) (node (lf 4228243495) (lf 59930162520133) (lf 1032278) (lf 4228243495))) (node (node (lf 1543577607) (lf 139100906021045) (lf 69827243663455) (lf 1543577607)) (node (lf 2147663892) (lf 4765294601) (lf 3211601) (lf 2147663892)) (node (lf 1368103) (lf 8255152219) (lf 11275272232) (lf 1368103)) (node (lf 106114751783057) (lf 495453140528414758) (lf 16912449638) (lf 106114751783057))) (node (node (lf 2751602697) (lf 1432213954964701230) (lf 3227907) (lf 2751602697)) (node (lf 12819062927) (lf 5436448837) (lf 3195245) (lf 12819062927)) (node (lf 101716705222823) (lf 15101305037) (lf 13087801408) (lf 101716705222823)) (node (lf 1482805) (lf 1925227) (lf 1482805) (lf 1482805))) (node (node (lf 2951695233922430500872) (lf 35738289045536) (lf 3326245) (lf 2951695233922430500872)) (node (lf 15100813457) (lf 14966989007) (lf 123154966773776) (lf 15100813457)) (node (lf 4094042157) (lf 1843297) (lf 876611) (lf 4094042157)) (node (lf 1564839) (lf 69826438291503) (lf 1564839) (lf 1564839)))) (node (node (node (lf 4630585349) (lf 68723839311931) (lf 8523833403) (lf 4630585349)) (node (lf 3556941829) (lf 5167947781) (lf 3277117) (lf 3556941829)) (node (lf 55528894275589) (lf 5839151123) (lf 16912769148) (lf 55528894275589)) (node (lf 11879702695) (lf 486445941139456036) (lf 15772418144) (lf 11879702695))) (node (node (lf 4765048839) (lf 139101174472885) (lf 69827176546366) (lf 4765048839)) (node (lf 155037179535378) (lf 57179973926920) (lf 3277149) (lf 155037179535378)) (node (lf 10847144907794593103878) (lf 122060556427418) (lf 12080144436) (lf 10847144907794593103878)) (node (lf 97318390276241) (lf 66527500755045) (lf 16912449643) (lf 97318390276241))) (node (node (lf 92368171745412) (lf 1581247) (lf 3318163) (lf 92368171745412)) (node (lf 999903581619568790) (lf 7315497029) (lf 3211631) (lf 999903581619568790)) (node (lf 8560118005452542083208) (lf 53332690034775) (lf 12885737536) (lf 8560118005452542083208)) (node (lf 32988906012692) (lf 1007723) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 7674638256168252850316) (lf 9445602264933595480224) (lf 3309863) (lf 7674638256168252850316)) (node (lf 15101075617) (lf 6510223439) (lf 11274616867) (lf 15101075617)) (node (lf 7315365933) (lf 53332622934096) (lf 1597560) (lf 7315365933)) (node (lf 12416622761) (lf 15638077617) (lf 12416622761) (lf 12416622761))))) (node (node (node (node (lf 155655) (lf 4228358203) (lf 1007715) (lf 155655)) (node (lf 3422740499) (lf 680003) (lf 3260715) (lf 3422740499)) (node (lf 417827) (lf 123709085573265) (lf 548899) (lf 417827)) (node (lf 11611185293) (lf 1153045214564941984) (lf 15033172054) (lf 11611185293))) (node (node (lf 11074084997) (lf 68723570810925) (lf 68727664902204) (lf 11074084997)) (node (lf 5838659591) (lf 6912925767) (lf 3162443) (lf 5838659591)) (node (lf 99517145063557) (lf 6174572564) (lf 13087604776) (lf 99517145063557)) (node (lf 26941189333009) (lf 127558718357668) (lf 15772450916) (lf 26941189333009))) (node (node (lf 2751537159) (lf 139100905971885) (lf 17249050817) (lf 2751537159)) (node (lf 12684845197) (lf 876635) (lf 3293535) (lf 12684845197)) (node (lf 26940786663461) (lf 6510321741) (lf 12080431156) (lf 26940786663461)) (node (lf 11879653521) (lf 7047274537) (lf 1032312) (lf 11879653521))) (node (node (lf 13758472325) (lf 35738356260913) (lf 3293463) (lf 13758472325)) (node (lf 6509830161) (lf 1695823) (lf 3187075) (lf 6509830161)) (node (lf 10994736881380318609442) (lf 69825364451415) (lf 12885934144) (lf 10994736881380318609442)) (node (lf 103366442524820) (lf 68726792429613) (lf 103366442524820) (lf 103366442524820)))) (node (node (node (lf 1335429) (lf 3959840795) (lf 811059) (lf 1335429)) (node (lf 1220629) (lf 1613893) (lf 3211569) (lf 1220629)) (node (lf 1351717) (lf 14027432081) (lf 1335382) (lf 1351717)) (node (lf 3288719399) (lf 6913040483) (lf 1925206) (lf 3288719399))) (node (node (lf 11074183301) (lf 12953559227) (lf 140754468700348) (lf 11074183301)) (node (lf 2214780949) (lf 56630687883271) (lf 3293515) (lf 2214780949)) (node (lf 125906229436549) (lf 47834259308566) (lf 11275124776) (lf 125906229436549)) (node (lf 11215841098488869093392) (lf 61029808365607) (lf 876646) (lf 11215841098488869093392))) (node (node (lf 73733) (lf 69823350956091) (lf 3162371) (lf 73733)) (node (lf 990895282853200012) (lf 1925339) (lf 3309923) (lf 990895282853200012)) (node (lf 468400752277372936) (lf 12839492374438441861196) (lf 138550545711156) (lf 468400752277372936)) (node (lf 3557187603) (lf 8121032745) (lf 3557187603) (lf 3557187603))) (node (node (lf 11745239183) (lf 292768064666468384) (lf 3178789) (lf 11745239183)) (node (lf 1581217) (lf 6375989319) (lf 105562780467216) (lf 1581217)) (node (lf 1532067) (lf 15101321435) (lf 15033983072) (lf 1532067)) (node (lf 12819308695) (lf 16980484301) (lf 12819308695) (lf 12819308695)))) (node (node (node (lf 1597587) (lf 104466222637210) (lf 8389615707) (lf 1597587)) (node (lf 3556941829) (lf 565253) (lf 3309875) (lf 3556941829)) (node (lf 55528894308389) (lf 745555) (lf 1925283) (lf 55528894308389)) (node (lf 3154436111) (lf 59930162520101) (lf 125359358771296) (lf 3154436111))) (node (node (lf 4764803079) (lf 16980091067) (lf 69827243663423) (lf 4764803079)) (node (lf 1476558856) (lf 5436399625) (lf 3293521) (lf 1476558856)) (node (lf 56628003282983) (lf 6376087635) (lf 138549740404776) (lf 56628003282983)) (node (lf 12953460911) (lf 468430992672604198) (lf 1032294) (lf 12953460911))) (node (node (lf 335881) (lf 12953575611) (lf 3252619) (lf 335881)) (node (lf 14966546575) (lf 6241787981) (lf 3244397) (lf 14966546575)) (node (lf 128104984289447) (lf 16980386013) (lf 12885606464) (lf 128104984289447)) (node (lf 33538661834789) (lf 893035) (lf 33538661834789) (lf 33538661834789))) (node (node (lf 97316511015053) (lf 35738154827808) (lf 3211559) (lf 97316511015053)) (node (lf 15101075617) (lf 14027448463) (lf 15771762704) (lf 15101075617)) (node (lf 7315267629) (lf 53332690051153) (lf 1925187) (lf 7315267629)) (node (lf 1368215) (lf 13503516619794991923246) (lf 1368215) (lf 1368215)))) (node (node (node (lf 2483200005) (lf 68723570860085) (lf 2072701) (lf 2483200005)) (node (lf 12147925139) (lf 6778560517) (lf 3211583) (lf 12147925139)) (node (lf 88253503491431971867082756) (lf 6241689621) (lf 1335422) (lf 88253503491431971867082756)) (node (lf 12819243183) (lf 468429893160960036) (lf 15033368672) (lf 12819243183))) (node (node (lf 10134560903) (lf 12953559213) (lf 69827176415294) (lf 10134560903)) (node (lf 1269907) (lf 57179973910536) (lf 3293533) (lf 1269907)) (node (lf 11745435815) (lf 1810525) (lf 13087703092) (lf 11745435815)) (node (lf 106114751766673) (lf 7047274597) (lf 16913358972) (lf 106114751766673))) (node (node (lf 1207006484530044932) (lf 12953575599) (lf 3326211) (lf 1207006484530044932)) (node (lf 999903581619568782) (lf 7315628109) (lf 3244399) (lf 999903581619568782)) (node (lf 385069) (lf 69825498701915) (lf 12885778496) (lf 385069)) (node (lf 29140413874196) (lf 1941739) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 7674638256168252850312) (lf 9445602264933327044768) (lf 3326247) (lf 7674638256168252850312)) (node (lf 123708011454609) (lf 6510223437) (lf 11275624488) (lf 123708011454609)) (node (lf 11879686309) (lf 53332622934048) (lf 16912449603) (lf 11879686309)) (node (lf 12953526441) (lf 1153052362330144976) (lf 12953526441) (lf 12953526441))))) (node (node (node (node (lf 548871) (lf 4094124083) (lf 1007699) (lf 548871)) (node (lf 5570224147) (lf 811075) (lf 3309867) (lf 5570224147)) (node (lf 811043) (lf 14027448465) (lf 1597475) (lf 811043)) (node (lf 15906349229) (lf 9445746397716005126304) (lf 15301640278) (lf 15906349229))) (node (node (lf 13221568645) (lf 11658900736126696767532) (lf 68727664771132) (lf 13221568645)) (node (lf 1252047976952643590) (lf 5839052807) (lf 3195211) (lf 1252047976952643590)) (node (lf 125906229469349) (lf 52232641372183) (lf 11274993704) (lf 125906229469349)) (node (lf 35737416605737) (lf 129757741613220) (lf 15301804132) (lf 35737416605737))) (node (node (lf 73735) (lf 16980091061) (lf 141304224555201) (lf 73735)) (node (lf 846764701211852940) (lf 12175328519692063703106) (lf 3318163) (lf 846764701211852940)) (node (lf 22542605918217) (lf 8389402717) (lf 12080472116) (lf 22542605918217)) (node (lf 12953460881) (lf 8121032805) (lf 16912466044) (lf 12953460881))) (node (node (lf 918828891648401540) (lf 35738356260897) (lf 3162395) (lf 918828891648401540)) (node (lf 6510092321) (lf 5436465223) (lf 3219847) (lf 6510092321)) (node (lf 1532077) (lf 69825364418639) (lf 704579) (lf 1532077)) (node (lf 101167217803412) (lf 13429720636300764741676) (lf 101167217803412) (lf 101167217803412)))) (node (node (node (lf 1597573) (lf 4501284810151336230938) (lf 679987) (lf 1597573)) (node (lf 3556941843) (lf 630853) (lf 3195187) (lf 3556941843)) (node (lf 29140078370853) (lf 15101206673) (lf 15033720928) (lf 29140078370853)) (node (lf 4228259887) (lf 106993846205060452603936802) (lf 983126) (lf 4228259887))) (node (node (lf 13221666949) (lf 139101174472891) (lf 139104060407996) (lf 13221666949)) (node (lf 1543675913) (lf 5436399685) (lf 3342667) (lf 1543675913)) (node (lf 6641602578041397330052) (lf 51682885550102) (lf 11275165736) (lf 6641602578041397330052)) (node (lf 11215908654132681342992) (lf 61029808136231) (lf 1925222) (lf 11215908654132681342992))) (node (node (lf 2751602697) (lf 69823350956079) (lf 3187075) (lf 2751602697)) (node (lf 990895282853150860) (lf 1053962173398220994) (lf 3342691) (lf 990895282853150860)) (node (lf 468400752277356552) (lf 15101305051) (lf 12080627764) (lf 468400752277356552)) (node (lf 3959840787) (lf 15638241449) (lf 3959840787) (lf 3959840787))) (node (node (lf 13892722831) (lf 35738289143856) (lf 3227941) (lf 13892722831)) (node (lf 1843361) (lf 7449731143) (lf 13087408144) (lf 1843361)) (node (lf 1053944579064430754) (lf 15101321423) (lf 15301640259) (lf 1053944579064430754)) (node (lf 1564857) (lf 1957999) (lf 1564857) (lf 1564857)))) (node (node (node (lf 873787397950718084) (lf 1548349) (lf 8389615675) (lf 873787397950718084)) (node (lf 172037) (lf 6778560517) (lf 3326259) (lf 172037)) (node (lf 55528088969221) (lf 679955) (lf 983075) (lf 55528088969221)) (node (lf 7449468967) (lf 59930162274341) (lf 15033221216) (lf 7449468967))) (node (node (lf 2617434119) (lf 106115557138605) (lf 69826438225983) (lf 2617434119)) (node (lf 2147663880) (lf 57179973926980) (lf 3342673) (lf 2147663880)) (node (lf 56627600613383) (lf 8255168603) (lf 11275321384) (lf 56627600613383)) (node (lf 11879702673) (lf 495453140528185382) (lf 983147) (lf 11879702673))) (node (node (lf 92918464454791) (lf 12953575611) (lf 3260675) (lf 92918464454791)) (node (lf 855771900466610318) (lf 7315529805) (lf 3309933) (lf 855771900466610318)) (node (lf 128105521225897) (lf 16980353229) (lf 123158187999296) (lf 128105521225897)) (node (lf 33538661720085) (lf 909419) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 6493974569610265067656) (lf 7121298999747529801888) (lf 3227943) (lf 6493974569610265067656)) (node (lf 12953329809) (lf 8781650092566125265038) (lf 9664659472) (lf 12953329809)) (node (lf 4094009381) (lf 53332690051105) (lf 1925315) (lf 4094009381)) (node (lf 104465954029718) (lf 13503584176538449985582) (lf 104465954029718) (lf 104465954029718)))) (node (node (node (lf 4630683653) (lf 35738221977645) (lf 68727732019293) (lf 4630683653)) (node (lf 12147925125) (lf 112163408068740) (lf 3244351) (lf 12147925125)) (node (lf 88255274378863047984037892) (lf 6174687300) (lf 98967321215016) (lf 88255274378863047984037892)) (node (lf 11745419407) (lf 486445941139210276) (lf 138553498501216) (lf 11745419407))) (node (node (lf 11208302727) (lf 139101174472877) (lf 69826371108926) (lf 11208302727)) (node (lf 1532059) (lf 647245) (lf 3342685) (lf 1532059)) (node (lf 11342766215) (lf 6510321755) (lf 12080300084) (lf 11342766215)) (node (lf 12953460909) (lf 57731273498665) (lf 1032299) (lf 12953460909))) (node (node (lf 9731940485) (lf 1564859) (lf 3350935) (lf 9731940485)) (node (lf 999903581619536014) (lf 15906480325) (lf 3285391) (lf 999903581619536014)) (node (lf 483373) (lf 53332690001999) (lf 15772155968) (lf 483373)) (node (lf 32988905898004) (lf 1958123) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 7674638256168252833928) (lf 9445602263833815416992) (lf 3162411) (lf 7674638256168252833928)) (node (lf 1335331) (lf 6510223377) (lf 12080021539) (lf 1335331)) (node (lf 12685025453) (lf 53332622835744) (lf 16913031292) (lf 12685025453)) (node (lf 106115288703145) (lf 1153052362330144944) (lf 106115288703145) (lf 106115288703145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7aa2e4c2a50651 0x4a604f81290486 0xcaa2e5c4130879 0x101c18f45cd8626) (w 0xa9419745cf8846 0x174e18983208ba3 0x11e22eac1f103c9 0x3d42b1447989be)) (q (w 0x9740b745d78b3e 0xe341d8425784ae 0x167407a856084bb 0x176e27384a68bb3) (w 0x5ba2eec40b0739 0x42409181270b4a 0x17861dd85948bbf 0x10c22f1c1b902dd))) (q (q (w 0x116c23245e587d6 0x121c26384ac88b7 0x10b2232c165058e 0x117c24445e78476) (w 0x4fc0fb448982ca 0x10341ce45e984b6 0x17b6123842c8bd7 0x5a0bec17d02dd)) (q (w 0x10c22bdc5190af6 0x7921abc35707da 0x4f40fb43ed848e 0x17c618983228bdf) (w 0x5922f9c40f0645 0x104c2134487890e 0x17de1b083288beb 0xfd416385db09b5)))) (q (q (q (w 0x17ee27184528bf3 0x5ba2fec00b0906 0x12a2119c233048a 0x17ee163800b0bf6) (w 0x5ba2ffc293063d 0x117211ac2350492 0x102c1cc424988be 0x2740f2445d863e)) (q (w 0x180604e83ec88bf 0x33a301c09f07d9 0x8842134605813e 0x4541e5839c8c0f) (w 0x182e073837c8c13 0xc82306c2930ab1 0xd1c305460f8132 0x9f411e82568c23))) (q (q (w 0x8b413c461384fe 0x52a30ac16f04ae 0x104c21146178796 0x1154229800a8c33) (w 0x1156207832088a7 0x77230dc2930649 0xf2c15c445588aa 0x2fc06d461d80aa)) (q (w 0x150e14985428c3f 0x532310c2db0845 0x17f40b2462380aa 0x189609581e28bfb) (w 0x264313c40903b5 0x592303c6070442 0x101c21144838906 0x15415c46298642))))) (q (q (q (q (w 0x12a625482c68c57 0x5ba115c22b02dd 0x157c316c2430462 0xc7c20384268c5f) (w 0x60e0c181e48c63 0x10f2319c09903b9 0x113400546358812 0x26405c444d889e)) (q (w 0x18de12d8276889f 0x174a31cc21704ed 0x414319463b8132 0x234059463d8202) (w 0xc4c196463f8142 0x185e08a86168c83 0xdf2321c055016d 0x25405c464586c2))) (q (q (w 0x1926030807a8c8f 0x1ea233c4e508cd 0x15405c464b8382 0x185e02a86168c9b) (w 0x193e29383610a6d 0x176e16385db0981 0xe6a115c2370455 0x10aa11bc1dd081a)) (q (w 0x16f411546518302 0x8f40b746538476 0xa341d3422d845a 0x195e30683228cab) (w 0x59e0b3813103c5 0x19661f883f308c9 0x185232dc40b0769 0x185630981bf036a)))) (q (q (q (w 0x95a32ec1b50455 0x197e13c827f037e 0x9e413f81bd04ad 0xc7c19e842c8cc3) (w 0x198e05f8214885b 0x1996011802503d5 0x16f2333c3eb0855 0xa9419646698856)) (q (w 0x5f60ce817c8cd7 0x8aa124c2490015 0x19b613f827d04b2 0x79a337c06d01bd) (w 0xe341d94671825a 0x60e0c181e68ce7 0x37a33ac4430ac5 0x67e13081f7033e))) (q (q (w 0xed233bc30f00fd 0x95c13e4679871a 0x8bc0b7467b81ea 0x96c0fb423f847e) (w 0x19fe209843a8cfb 0x1976336865d0cbd 0x4c2336c23b03c9 0x1a06084802b030a)) (q (w 0x502144c289053d 0x42409841418216 0x4be084812e8263 0xfa20bec10902f9) (w 0xf541f3429f87aa 0x4e6081813887cf 0x74209dc1030275 0x40408e4105820a)))))) (q (q (q (q (q (w 0x7461eb83f6823b 0xe3a1f4c3d707e9 0x40408f438f87b2 0x4860808120823f) (w 0x18ba1fac0ab0bd1 0x91432843f78a06 0x59e0b681668bd3 0x2a0b6c3d70cb1)) (q (w 0x1144005445988b2 0x2e22b800a88a3 0x59222bc47f02c9 0x12140b2447f8902) (w 0x1206248810482cb 0x412242c4930209 0x1254082448f891e 0x41624b81048923))) (q (q (w 0xb1a249c4a5058d 0x12ac1634495894e 0x129625682c6892f 0xe3a163c4af058d) (w 0x133c1c744a78996 0xe3e266838e8957 0x124a22bc4e508ad 0x139c269449389ca)) (q (w 0x11462738450895b 0x123a23fc4e708fd 0x139c24a448f89ce 0x11be271846e892b) (w 0x120223bc4e308ed 0x138c253448189c6 0x2e26f800a894f 0x125a0b2c4df02c9)))) (q (q (q (w 0x131c25a449789be 0x12d626384bc895f 0x116225ec4c70989 0x131c2524459898e) (w 0x128625184a0894b 0x11f2239c4a308e5 0x128c235447d8946 0x416251810488d7)) (q (w 0x5a251c577002d 0xa2c00b44c58a0e 0x131e29280168517 0x5a265c553002d) (w 0x160c00b44cd8afe 0x134e2b48016899f 0x5a26fc56d002d 0x13bc00b44e38a7a))) (q (q (w 0x5600a82ce802f 0xb3a007c00f059d 0x145425140138026 0x128e07f84c4859f) (w 0x12aa1fac1fd07e9 0x41c1c744ab820e 0x129e08384a6871f 0x132a262c4fd098d)) (q (w 0x146c26644c78a06 0x133628e84ce8997 0x137a267c50d09a5 0x140427144d38a1e) (w 0x5e274801689bf 0xe7a11bc115046d 0x17ac0ec44e3822a 0x72c2fe44e5822a))))) (q (q (q (q (w 0x76c08984e7839a 0x9409844e983be 0x15ea277c1e70306 0x16e40078013002a) (w 0x145615285448a0f 0xcbc18d82a708a5 0x4940f3432b8656 0x14f612c827c8a4b)) (q (w 0x154e330823f0366 0x59c2b4c02d03c5 0x9e42f4819d02de 0x33a0b3c66d04fe) (w 0x15de0f5856d8d02 0x15fe18b83150bf5 0x102c0f5810d0739 0x160e192831f011a))) (q (q (w 0x17f22f4c5f303b5 0x59a2f9c135026e 0x6cc0b741678476 0x10d420841b3837a) (w 0x20e04180ba837b 0x2ee053800b08c5 0xc8a1c9c3930821 0x38431b4435811a)) (q (w 0xcfc1ae837c88c7 0x18be0fc81e28bfb 0x126a31bc10d03d1 0x13b2328c22902ca) (w 0xa4c15e44ed81d6 0xc82336c0550cb3 0x7e413b4683867a 0x1a403080768d0b)))) (q (q (q (w 0x118e0fc846280ef 0x16ea342c25b0d09 0x16ee1ea83db084a 0x10ea343c417084d) (w 0xc7a0c7c18f0322 0x9ea344c2850502 0xf5c21d468b888a 0x3b4342468d87b6)) (q (w 0x124c268829e8d1f 0x115c245469187aa 0x124c25841af835e 0xa7e0ba829e8917) (w 0xe6a258c1f903c9 0x1204241469387b2 0x52a34bc20b0d2b 0x1172081c1030202))) (q (q (w 0x40a34cc3e30532 0x86c343410380aa 0xe561ca84108d0f 0x19ca34dc0390769) (w 0x2e234ec191031a 0xe6a34fc04b012e 0xbc41d8439b871a 0x12c2351c2ed0d43)) (q (w 0xdc34d46a58476 0x1a9e1c683988d37 0x1aa60fc823b03c5 0xe7a355c2dd0d21) (w 0x114a356c2d905ba 0x7a2357c4a90122 0xf5c21c46b1848e 0x106c21e46b387b6))))))) (q (q (q (q (q (q (w 0x8e40f546b5849a 0xe6235cc1f90d6f 0xe3434d46bb85ba 0x1afe02a82ba8d7b) (w 0xd8c1bf82eb0871 0x1a4e1ea86928d83 0xe52361c24d04e1 0x4cc0a64395883e)) (q (w 0x8ec28d86528d8b 0x15b62b681e88ca7 0x1172363c24b0879 0xe6222ec2d305ae) (w 0x10ea364c3d507b2 0xc1c03d46cb8836 0xb5c2e746cd80de 0x135c1f345cf85a6))) (q (q (w 0x13841f446cf894a 0x1b4e20a84268da3 0xa4c15c80390175 0x2dc05c80810d3e) (w 0x159c28583c900aa 0x86c361450b8b0e 0x68c0d384868437 0x1b5612782728d87)) (q (w 0x540078013099d 0x8e423146d78b1a 0x155407284f1038e 0xe02231c50b01ce) (w 0xf2c336450b85fa 0x1b6635a84648cdb 0x108a36dc315063d 0x17c03d42d785ae)))) (q (q (q (w 0x118e231858e8dbb 0x1b7e1b1835d0949 0x1b861b1835d0951 0x142a371c2fb06fd) (w 0x5141ce450b868a 0x6fc0da816e8dcb 0x1b9e08481e2836b 0x160e2c182170c61)) (q (w 0x1ea318c1c709e9 0x15a40f246e9836e 0x1bae20984388ad3 0x1bb60db806d00f5) (w 0x2da172c2e50dad 0x88c13a46ef808e 0xa441f183988de3 0x1bd615182b68de7))) (q (q (w 0xec237bc6a306fd 0x1bdc175c2eb05ce 0x1be60e886728def 0x1bee14e80970649) (w 0x17b237ec2210849 0x10a237fc3550886 0x3c262470187d6 0x14b2381c0150026)) (q (w 0x196c2e447058782 0x92c05081f70266 0xa941e085cb0ba2 0x196e18985c88ba3) (w 0x1c1e05480ab0989 0x922384c09d0989 0xb1c19580a3014a 0x11bc254432b8952))))) (q (q (q (q (w 0xa4c1ce470b823a 0x7dc02080de8e1b 0x3f607e85528e1f 0x19c22a9c2430c49) (w 0x27c3844625813e 0xd2c14d83248e13 0xc8214dc49508a2 0xcb219ac331066a)) (q (w 0xa1414185f1015e 0x3ec32e47118502 0x14241a3856b0892 0xa1418f81f90aea) (w 0xc8a284c57d0502 0xa0414287138132 0x1c54284853a8e2b 0x111411d842c8a13))) (q (q (w 0x14ec14082850a12 0x84c0be442d8e2a 0x1a220bec27f04f2 0xc3c1c34213868e) (w 0xa0c2fb45098886 0xa0c1964717850a 0xbd406f4719850a 0xf3415c42f58712)) (q (w 0x1c7614082830e37 0x7aa38fc2410861 0x7fc0f5417d82fa 0x15438e4721824e) (w 0x2e2392c5230e47 0x1c5c2b5472780a2 0x1ca60d582728e2f 0x2e2395c2390e41)))) (q (q (q (w 0x111c2f3472d809e 0xa0414182b88bcf 0xcee1a7833a8e5f 0x1fa303c3470c0d) (w 0x1792186c30d00c6 0xeec1cc45e5848e 0x7da398c2870502 0x12bc23d46c78d8e)) (q (w 0x9c410386948e67 0x242b985050d2e 0x14160fd81e48013 0x1a560fd812703cd) (w 0xa04191808d0e4a 0x1a5e38a853b050a 0xe5400480b10571 0x4340cb86b10afa))) (q (q (w 0x1cc41ce83b102f2 0x1a5c2b783bb0cf2 0x1c5429d82870506 0xa04191808d0d12) (w 0x1542004c571050a 0x178a004c009085a 0xcc4163456f8362 0x65c09c45e385ba)) (q (w 0x92234bc3b1076a 0x76a392c0930136 0x89421344e789ce 0x1cde05584a28e6b) (w 0x18b239cc10309f5 0x17d239dc51301fe 0xf3c27d473d867a 0x1442081c3b90206)))))) (q (q (q (q (q (w 0x41c08081030e1a 0x8c0ad41018772 0x2240fa8737024a 0x78a081c1fb0202) (w 0x562083c1fb0e76 0x41c09e81f7033a 0x40608181fb0202 0x4f4083c26103ed)) (q (w 0x4fc04584a283eb 0x5bc12f81f7042a 0xb40f0812303ea 0x144c07f81030202) (w 0x2a439b402d83f6 0x1cec09e826103ee 0x7ec0f281e7024a 0xf3427d402d805a))) (q (q (w 0x1ce207fc517005a 0xa22016c0ff005a 0xd8421c40ff85be 0xd1c2e941018826) (w 0x7861f384248207 0xb7e14983c70b05 0xb6016863d09fd 0x1042179c2f30715)) (q (w 0xd8430544a38832 0x13fe13080de89f7 0x39c13a406b80d6 0xc601882888a23) (w 0x129a144c287071d 0xa1c255438f850e 0x12ae0fd8524894f 0x19ca289c3bb0cf1)))) (q (q (q (w 0xeec35e45178776 0x178e1ea85e28c17 0x19721cdc3bb0735 0x111c07e463d83f2) (w 0x1976071872881fb 0x117233cc34b0d31 0xd2c2e7445d85aa 0xcfc1a282c68b9f)) (q (w 0x17961aa85e48d33 0x77235ec3cd0e09 0xc4c2ff47058236 0x4dc022814a8e1b) (w 0xd461a885ec8e53 0x1a6239bc0550169 0xb42ff83230e4a 0xc6c051832c8e4b))) (q (q (w 0xa941d8431b854a 0x28c15585fa8e73 0x17ee01685cd0652 0x1cee24a84c106d5) (w 0xc7a39fc5810b7e 0x4823a0c34b0c42 0x5400b474382e2 0x5e27a8013001e)) (q (w 0x10ba179c2f30709 0xd4c1c3474586aa 0x88c21347478612 0x10641b284388e93) (w 0xd941b384648e97 0xc14007474d805a 0xb541be474f8616 0xb40b6475186fe))))) (q (q (q (q (w 0x13a601684e882db 0x11322f9c02d0be5 0xb4005444d805a 0x114601684508017) (w 0x9222bfc02d0afd 0xb42294249805a 0x1166016845888a7 0x1222243c02d090d)) (q (w 0xb42414489805a 0x115e01684568907 0x59223fc02d08fd 0xb405d4165805a) (w 0x1b6601686d88177 0x1b0a232c02d08c9 0xb40d746c3805a 0x19460168650835f))) (q (q (w 0xa6a357c02d0d5d 0xb4195429b805a 0xb601684e68657 0x4e2273c459090d) (w 0xb1a09cc48308ee 0xa8415b47538492 0x4540ee475585f6 0x6240c380ce8eaf)) (q (w 0x61c0c0827a8313 0xd9c15083288303 0x1d660fd81e2830f 0x1d6e1af835b0951) (w 0x1d4a3aec19107d1 0x1034304475f851e 0x70c298460983ba 0x10ae1ee842a8ec3)))) (q (q (q (w 0xb241d080310745 0xea42d2403187ba 0x1d861e187608ec7 0x1952318c04f0c61) (w 0xf740a782bd021a 0xae415286d68cab 0x53c08683a7051a 0xf7416682cb0592)) (q (w 0x5c29881a100a6 0xb2416682cb038e 0x2d200bc5b90ec2 0x5c2d240538132) (w 0x1d86318814e802f 0x1522318c6310a61 0x18c40a7811503f2 0x5c29883bf0342))) (q (q (w 0xefc0d087608ecb 0x78a3b0c531002e 0x1d863b0810d0472 0xefc0d08631029d) (w 0x15242988017022a 0x16bc0e187650ec2 0xefe3118530802f 0x1224368415582aa)) (q (w 0xa3414987628c63 0x71427a476187ba 0x1d961ee84288ec7 0x13d23b3c0e704e5) (w 0x9ca3b4c1c501c6 0x5c2af81a101c6 0x1da42af476b8ec6 0x157c0d08275002e)))))))) (q (q (q (q (q (q (q (w 0xcf427d4769802e 0x16f43a2842f0b36 0x1db610b83dd0442 0x7ec0f2863f03ed) (w 0x85c133876d0a92 0x16343b5824b0ed2 0x18fe2e080170abe 0x1bda348c5750d21)) (q (w 0x16bc00b855f01ce 0x1a4618a86908ed3 0x1a443b484430b35 0xc9419e82dd0862) (w 0xe741cc81d70646 0x16bc1c683bb07ba 0x8842de821f042e 0x16f2348c0170abe))) (q (q (w 0x1d1610b82210e8a 0x17ca3b4c0a10cd5 0x1b823b5c1cb039a 0xd0c3a4476d88a6) (w 0x12cc126847f092a 0xebc2e783010cfe 0x1d8415c82bd0546 0x5340a78135021a)) (q (w 0x6842ba83d300aa 0x157c2d783c30826 0xff422185bd002e 0x166c1ef83dd061e) (w 0x5c0e480710b72 0x18fc298816b02d2 0x53c00e832a80e3 0x39c02a87510172)))) (q (q (q (w 0x101c18c843907e2 0x1c42c683610b92 0x15d41e985b90786 0x16bc00b855f0342) (w 0x1c62e0863f0a62 0x19a218cc055029d 0xff61ee82170442 0x78c298810d0631)) (q (w 0x9bc07182170ec6 0x6840fb824b04e6 0x5c2af80710772 0x18940e283d08c7f) (w 0x85c13a80e309ea 0x2ac05482cf0ad2 0x5c2af80710342 0xfe41c4463f8c7e))) (q (q (w 0x724079807107f6 0xe260b58169002e 0x16bc1c483590b91 0xe262c683130b1a) (w 0x1d410b8605059d 0x9d419e80bd00d2 0x39c27d80db01be 0xe24075859b06e2)) (q (w 0x55c0e481ef03e2 0xb2c0b581690c7e 0x157c03881a1059a 0x1d62c685c1002e) (w 0x8040fb83130ed1 0x92c07184f5038a 0x6841fe826f04ea 0x157c2c685af0a92))))) (q (q (q (q (w 0x1d403883f9002e 0x1d6210865080e3 0x9d20abc3c10b5d 0x157c0d083dd0e8a) (w 0x78c2a4416b802e 0x68413a816b042e 0x13d4071815102a6 0x5c2af8071038a)) (q (w 0x1c409983be82d7 0x166c0ab816b0342 0x4cc0d0815482af 0xc42d783c100e2) (w 0x55434885a482ab 0x55c0d082930a22 0x5542d280170abe 0x157c073815682d7))) (q (q (w 0x10bc2de41c9802e 0x23430d833d068e 0x5542d283dd03d6 0x54c0b5854902ae) (w 0x9d20a8c07102a2 0x6840a882170392 0x157a0a8c0170abe 0xdf20a9c01701ce)) (q (w 0x138434c81d1086e 0x9cc0cc82050912 0x524088815304ea 0x15d41e981510a62) (w 0x144c33982ef0342 0x5c2af81570776 0x4cc2d781550b4a 0x109200bc5b900e2)))) (q (q (q (w 0xd040b640718826 0x54e04c85e882a3 0x45e08b82970739 0x9f20aac2930645) (w 0xc440fe80f704b6 0xf741ef84030596 0x10aa0abc2c9002e 0x5d41f3416b8482)) (q (w 0xb6424984d10caa 0x85c2fa84250682 0x104c07b825b04f6 0xaf4151816b0b7a) (w 0xf4402a86bf0722 0x166c18881570a62 0x15d41e982cb0592 0xffc1dc855f0b82))) (q (q (w 0xf741ef840305f2 0x16320abc5af002e 0x72615d816b854a 0x14417c83ff0772) (w 0xf7c201830f09ea 0x16bc0ab801707ba 0x12a41a0837a82af 0x7be2ba83d30dc2)) (q (w 0x1742166c34705bd 0xd1c2fa42cf86c2 0x3dc13b821705bf 0x96c00b81fd06e3) (w 0x14c40b586be8713 0xc442d783c10712 0xb241ef840105f2 0x170400b83dd0596)))))) (q (q (q (q (q (w 0x11142de84490b36 0x10420b5c5b90abe 0x23c0e680b5010e 0xb2615e829708a6) (w 0x73407b863903b5 0x14422984f5011e 0xa8c0f782c9009a 0x104c00b85750552)) (q (w 0x17042d7838d0de6 0x1a5c23b81ee81ef 0xaec1d8804707e2 0x16bc1c686f301ee) (w 0x13d207bc5c104b6 0x7f407b82ff06e2 0x17040a1801704b6 0x7fc16640f78772))) (q (q (w 0xf3c2d280f70a92 0x11242cd84450b7a 0x8942f940f78b72 0x76400c808f043a) (w 0x434097814b03ba 0x14c42ba83d302d2 0xd1c30740198a92 0x641d3412f881e)) (q (w 0xf7415e828d025e 0x662a4853100aa 0xdd41a0816d0871 0xfcc21c412f8826) (w 0x134426b84570dbe 0x894097842307ce 0x104c2ba83d3043a 0x152400c82fd05be)))) (q (q (q (w 0x166c2e084450b7a 0xee41e883910892 0x157c0b585af01ee 0x7e4167858c8033) (w 0x16bc2af85c10b72 0x166c22285bd0032 0x10e200cc55f0892 0x4be1b180f787e2)) (q (w 0x112a00cc01902ad 0x6420e826306e6 0x16e41e081c882af 0xc3c27a80510b5e) (w 0xf741ef840105f2 0x182c1644169802e 0x12340d68051016e 0x9d40c7848308fe))) (q (q (w 0xe342ba83d30436 0x16e4110842507ca 0xa4c2f4416b8826 0x76611081c98132) (w 0xe7415183e50e15 0x160c1a182b70732 0x196402681fb0526 0x1bcc0a1857507a6)) (q (w 0x4720f7c549071a 0xe7422c83e508e2 0x182c14980970732 0x15d405b80b90102) (w 0xade2d2838d0b72 0xad418087330d2d 0xbac3798051008e 0xade2d282b7071a))))) (q (q (q (q (w 0xa4c164c3430db5 0xc0425984950597 0x7bc17582b701c6 0x16941c686f303b2) (w 0x5a41dc83cf0b5e 0x166c2ba83d30286 0x7404084e682d3 0x2e4111803b049e)) (q (w 0x9cc0a7821b016e 0x6ac07182750c46 0xbe418786bf09ea 0x16e41e6857507a6) (w 0x115c26841d980aa 0x5d41f3818f056f 0x17d4212827505ba 0xb7e10d841307a6))) (q (q (w 0x7c33f83af0571 0x52c0a785f304ca 0x88c2a481e9021a 0x23416f82170442) (w 0x86c05b80b90102 0xf3400c857507a6 0xe4429880550b72 0x4341d7814a84cb)) (q (w 0xa3413483a70cfe 0xf7435f82bd0caa 0xb7e02a85b9079a 0xc0425982c90929) (w 0x15d41e982af0546 0xfc41a186ce8593 0x9ac33f85f5084a 0x4340a78269034e)))) (q (q (q (w 0xb2415c828d074e 0x15d41ee83d30b9e 0xe442dc83cd0826 0xf4413280e305be) (w 0x14c40ec840100aa 0x5c00c859b0b82 0x53a132c3dd07be 0xc02164c111034e)) (q (w 0x9942d742df8916 0x55e00c815702d2 0xe3430583270d2d 0x28c04880b482d3) (w 0x4dc156851284cb 0xc461b382c685ff 0x38c2cd830f09e9 0x7642e0437181ce))) (q (q (w 0x5c1ee83df0806 0xd2417684a883b3 0x166c1c0837f0682 0x20400f845303b2) (w 0xaf405b80b90072 0x15d41e986bf00aa 0xdc417c83ff0772 0x5c1ee83df0806)) (q (w 0x17040b581ee83b3 0x16bc1dc837105f2 0x76429883cf0b4a 0xf7c00b83ff0806) (w 0x55e00c815707ba 0xdf439482fd0ed9 0x7a419e810d0702 0x2642a48247085e))))))) (q (q (q (q (q (q (w 0x15d41ee83d30d3e 0x2e4040808d0b82 0x14c402a83cd016e 0x16f4221859b01ce) (w 0x16bc2dc801902ae 0x93c0eb865082d7 0x2e40a7820502ee 0x6ac1e9827504e6)) (q (w 0xc3c27a80550b82 0xffc1dc853102ae 0x5ac201801906e2 0x75e00b83dd07be) (w 0x166c1c0833d0ec9 0x100c17c837103ae 0x5c1ee83df02d6 0x5ae0ab85bd0032))) (q (q (w 0x114c14b801d0739 0x2dc05c860b0102 0x761c685b90aea 0x15fc14980910645) (w 0x11c229857507a6 0xf4c370801d009a 0x1aec1c041d78aea 0x1a5a0ecc2fd0522)) (q (w 0x11ec00e8047056a 0xdfc2fe84a50952 0xe3437b81d903ae 0x76073857507a6) (w 0xc62d283cf0061 0x50c018801d0b5d 0x16f4221859b0b82 0x741e38030803b)))) (q (q (q (w 0x14432c401d8b72 0xc617c830f09ea 0x166c1c0833d0851 0xbe41b885a50062) (w 0xffc20183b9079e 0x55c2de816b003a 0x5c1ee83df0032 0x10541988422802f)) (q (w 0x28c05282488033 0xc61538452803b 0x55e127824d090d 0x1c7a0b5c3130e81) (w 0x13920ebc44706aa 0x10141d941d98526 0x64c0cc83b283df 0x45414986088523))) (q (q (w 0x17fc14985dc856b 0x11405280b486e3 0xd401d814c86eb 0x2f412f82148713) (w 0x1b4262862d02de 0xe9e00b84fd00d2 0xcb21d9c021029d 0x5dc24343bf85da)) (q (w 0x53c22c8193040a 0x2941398275029a 0xcb21e8c0ad015e 0xf4e00e8249055a) (w 0xab40a680330c81 0x81c13742ad826e 0xe621eec4910416 0x12a414c831f0bc6))))) (q (q (q (q (w 0x173419682ed066e 0x24404b831307a2 0x114c1ee841107b6 0x25c18983d308b2) (w 0xab61c682ad0122 0x9cc13a820500e9 0x144c05682c9026a 0x1a2438c87110e62)) (q (w 0x1d615682830ae6 0xc7a106c20d0671 0x1042139c2990d76 0x58e1ed8163090a) (w 0x19cc28982ef03a1 0x138414f839b028a 0x10c20e8c69d09b2 0x15f419e83e1048e))) (q (q (w 0x1ad2156c6890e62 0xfc424382c706ca 0xe6c0a2867307ae 0x116426c81d1053e) (w 0xbfc0d181a707a6 0x15f422182ac853f 0x24404b829f0ad6 0xa7e189838d04e6)) (q (w 0x17ec0a282f10ce5 0xc741a1839d0952 0x69c18984870d0e 0x114c22c838d0346) (w 0x2c0b18091012e 0xe3404880970626 0xa043728512828b 0x9cc14f81450506)))) (q (q (q (w 0x74c189838d05fe 0xa7e1998410828b 0xf5c34981470ce5 0x17ec15586a0828f) (w 0xca417786ea855b 0xdbc381433986ce 0x91c1a8838506ae 0xe6600b80ef0886)) (q (w 0x114c0b182ad0951 0xd32156c3130016 0xd321cdc4970976 0xca400e8335097e) (w 0xc8c16c8281065a 0xd321efc3130642 0xc4c0aa43f98586 0x5140e9807507f7))) (q (q (w 0xe24196407587f6 0x9b20a2c01d0492 0x4ec0b081930452 0x2b405782c9029a) (w 0x11d41a183310b9a 0x114c22882c70932 0x1b2430e82a70542 0x19b414985ff08ba)) (q (w 0x74c1898009028a 0x1b2a114c091012e 0x55c1b383898eba 0x58e1ec816287fb) (w 0xe2626e83890905 0xc021ffc3430da5 0xa9c1508249096e 0x19b4149845d0c3a)))))) (q (q (q (q (q (w 0x8a40d58091012e 0xcc435740098012 0x17fc153845d0d92 0x25c189866d0526) (w 0x91c31b422985da 0xfec03a80088803 0xb9c19f84a88013 0xdfc194875106fa)) (q (w 0x11741c040758626 0x1d41af875b0d32 0x74229800b02c6 0x100e0738313014a) (w 0x15f2207c0e70c86 0xa1c109839d0802 0x74c004840f0502 0xfec0488097011a))) (q (q (w 0x91c1aa856c8013 0x100616582c68427 0x148c18983290542 0x148c200440f8a5e) (w 0xba415d44218a5e 0x19e420783270842 0x7407782130a6a 0x148c0468391015e)) (q (w 0x103e00483fb012e 0x1002109c0ef0425 0xf9421244018492 0x19e415384008843) (w 0xcb417682130a6a 0xc4c294840f0b9a 0x24404b808d0722 0x241fd852f0a46)))) (q (q (q (w 0xb1c14c831e881f 0xd7c1ad82490d32 0x2dc2e6832d006a 0x14bc20780e70806) (w 0x25c04880090a46 0x260e9831307f6 0x96c0fb81a10d89 0x158c0fc82390d0a)) (q (w 0x78c0fc85648807 0x53c1d7810d0882 0x18d40e8440f829a 0x3842018247081e) (w 0x10f42b241d18172 0x10ae2f68447081f 0x6cc12380eb0d09 0x10ac28784f30aae))) (q (q (w 0x71c342442b802e 0x175c2b184f90472 0x80c0e8804f0856 0xd0c20884910416) (w 0xc8419e833f0666 0x28c050800903a6 0xe3413983290b9a 0x18dc1ce41d18626)) (q (w 0x1242101c08d063a 0x1592106c409041a 0x104420c842b8d4a 0x74c1238203041a) (w 0x100a101c08d0626 0x1042201c56301da 0x100c1a18415041a 0xab40e880af0406))))) (q (q (q (q (w 0x45c139801d08b2 0x240e98313071a 0x173405280a30142 0x80e105849083a3) (w 0x52c0a7818d0275 0x43404686b08807 0x25c22884750806 0x7441fd80af0146)) (q (w 0x16d220ac5cd014a 0x19e420082ef0dd6 0x2c0b184150b66 0x2940e883fb012e) (w 0xc4c2e683290146 0x11ac07441d183a6 0xbb41bb8147058e 0x99419680b3009e))) (q (q (w 0xc8419a82ad0146 0xbfc0e8800903a6 0xc4c1c68273022e 0xffe1ff8562828f) (w 0x7e40fb82390ba9 0x100409986f88803 0x58421583ff04b6 0x136c2088491040e)) (q (w 0x1164161833706ca 0x23404882ad08a2 0xbfc08b8273028e 0x240e98313071a) (w 0xbb4249411783a2 0xcd41a683df0972 0xc4c190832305b2 0x2cc00e8698828f)))) (q (q (q (w 0xc4c190837706be 0x92402280b482c3 0xd9c2b242ff803a 0xcb401d814a87bf) (w 0x100a01dc0a5008a 0x11441968475015e 0x25c189803b0452 0xe5421243ff8122)) (q (w 0xfa43658203040a 0x444209818f090e 0xbb417486be8223 0x45c004855a872b) (w 0x136c088834c8803 0x125425281450972 0xd941b382c70926 0x25c189831d0d92))) (q (q (w 0x1862088c3ff0122 0xc4c088831f072e 0x1002088c67907fe 0x2341ff810d0d72) (w 0x45e0e8811707f6 0xe74046810d0d6d 0xa1c2a881f90646 0x2418981170502)) (q (w 0x14a42f38534822f 0x7415686990686 0xc84191833d053a 0x14bc29181d30626) (w 0x14b41c680a50146 0xab611c84b083a3 0xaac13981d1011a 0x1734194852d071a))))))))) (q (q (q (q (q (q (q (q (w 0x45c00485210626 0x96c383870e83a3 0x3ec2bb809f0e12 0x14840fc83910472) (w 0xc8419e83590012 0xc8c14e81610a52 0x148c0e8852f0626 0x11240be42ab822e)) (q (w 0x7ac34080fb018e 0x5f600b83910472 0x2340be864f0a51 0x14840fc81d10556) (w 0xe12004c1170012 0x45e07d844706aa 0x12420bec4b90699 0x100c208812102be))) (q (q (w 0xcac23a84710666 0x116425380550542 0x294051801d08a2 0x74616c83290506) (w 0x1684155c4430bc9 0x69c241439d8b56 0x100c0a7818d08ee 0x74400d80210296)) (q (w 0xffe05286b30d6a 0x28c005816303a1 0x7461948283014a 0x782200c2a5052a) (w 0x124c23284d1082e 0x105c21241e18686 0xc842008322882b 0x1734189832903a6)))) (q (q (q (w 0xcf41f5842e8803 0x5340ae813a882f 0x4ee20187430242 0x11d422c84710cb6) (w 0xc4c194828308a2 0x1b0c1e8442b83a6 0x28c05284590d6a 0x5dc129826c8883)) (q (w 0x1d0c090815f02ba 0x25c057842a82bb 0x29405180090802 0x8ec34242538b9a) (w 0xca415281d084db 0x10060fc867c83a3 0x7aa215c14b0266 0x1a3a225c10d03f2))) (q (q (w 0x8e4225814f0342 0x1afc17482c68897 0xa0400e800b02c6 0x124a22ec3270146) (w 0x124a1efc55d07be 0x9a41ce83670d1a 0x10741a684b907be 0xeb420843df86ee)) (q (w 0x8141d6c2070d96 0x3a40d481e10e9a 0xd9c20982c708d6 0xc4c2ae85630aca) (w 0x6a61ef818d06ee 0x5f624981e102f9 0x119c22b8083041d 0x101421283e709a2))))) (q (q (q (q (w 0xd9c1d885c7081a 0x9a42dd817d05e2 0xf7c0d4826b034e 0xa040c68377064e) (w 0x6c010814f0296 0xdd416c845d0d3e 0x74c0048323066a 0x20e12983130642)) (q (w 0x11fc20a839d0b8d 0x159413581a707ce 0x12b40b1849506ce 0x20c201847508f2) (w 0x1a7c1bb80a30502 0x840a7814b031a 0xc8416c845d0036 0x24129833506ea))) (q (q (w 0x10ac189832303a6 0x28422e801b0042 0xdd4129833503a6 0xc4c190832305b2) (w 0xc7415c40838e6e 0x19a0bec327015e 0x2fc263816f00d6 0x32c0158185017a)) (q (w 0x3bc12380cf0d62 0x5c28185570ac6 0x106c1d6827080d7 0x1d0c361814b049a) (w 0x5f4129418587a2 0x6ac180417d8106 0x1afc2b2815d029e 0x11743ad82c306ca)))) (q (q (q (w 0x12cc24e8453064e 0x1164238800b02c6 0x5760e980a508a2 0x155c03583550ac5) (w 0xd641b58619030a 0x130405680a1011a 0x11c409d800b02c6 0x2bc228847508b2)) (q (w 0xb6c1c081d3014a 0xafc16082d105a6 0xc4c0be831f02ba 0x24404b82530012) (w 0x2e04180af015a 0x1a6418f82d30701 0x234225800a80d7 0x2bc38e8083015e))) (q (q (w 0x1d0c01d400b8106 0xee23981450492 0x116423a84710275 0x15415282a708a2) (w 0x2c0a2c719065a 0x74c04180970122 0x512005c0090626 0x20e18980970122)) (q (w 0x5320a2c3830b31 0xa7a0aec14b0e86 0x1244152834d094e 0xb6400e8459097e) (w 0x13fa0b1c0a50146 0x4ac05f816f074e 0x58a0bec1e90196 0x148c0e98313052a)))))) (q (q (q (q (q (w 0x10441d583e882c7 0xa6c16384db020a 0x1bac2e582ef0332 0x1ad40b184130686) (w 0x14bc291800903a6 0xca4190832305b2 0x173405280a30626 0x39c00585370016)) (q (w 0xc8c19482b30172 0xd9c29b41058626 0x148c00e8163858e 0xc8419182d90a5e) (w 0x2c08283350626 0x5c27e817c820b 0xc8c14a810482fb 0xacc05a41058626))) (q (q (w 0x6c05c4185865a 0xc8c190816106ee 0x4140c241618626 0x35a082c3130646) (w 0x66c020816f017e 0x1a140fb85530e12 0x2840fc84b104b6 0x10600b823909fa)) (q (w 0x61618981850645 0x614020c0ed0081 0x2429581050a42 0x106429b41058016) (w 0x129c163820d0822 0xc74152828f0542 0x148c22c852f03a6 0x14d20cdc3130652)))) (q (q (q (w 0x10420d4c34b0732 0xccc29b843d0406 0xaf425382d5058e 0x66c18f82a50542) (w 0x14bc0e983130652 0x19a0cdc52308b2 0x33c096812b02fa 0x14d41aa824703d2)) (q (w 0xb4416d836b0c32 0x14a407782bf0582 0xf9c00c412d86b2 0xcdc29a817d8e92) (w 0xba41c182c706aa 0xc7409682bb05f2 0x1324046852b0a5e 0x14a4077852309b2))) (q (q (w 0x66c19382b906b2 0x1ac3ad412d8142 0x1484096807506be 0x2bc020801d08a6) (w 0x148c18980a5015a 0x25c004852b0a5e 0x10600581050122 0x92416383650a6d)) (q (w 0xbb42978523054e 0xc4c19685cd051e 0x1040828091012e 0x57c1fe412d8016) (w 0x104c208848107ba 0xf4c1c7834d06d6 0x12a425c84c309b6 0x125c24a84a5058e))))) (q (q (q (q (w 0xbb429785230926 0x6a41988521065a 0x14a4096831f067a 0x24404b800903a6) (w 0xc4c02085cd020a 0x1ac16340098016 0xd6c05b80350492 0x148c290800901ce)) (q (w 0x41404880970a5e 0x1734189832d05da 0x234156800b0082 0x8d420b4009820a) (w 0x62c2ac85030ac6 0x64c137400b802e 0x121c00586c30c46 0xccc20881cb03aa))) (q (q (w 0xbfc25f834d058a 0x100c08784590512 0xacc2288475054a 0xca414180a50146) (w 0xc8c19081d105b2 0x1572005c3130b9a 0xcac1ea83db0dfa 0x744150800b0686)) (q (w 0xca414185cd07f6 0xc4c190832305b2 0x89c0b2849a8017 0x77c0e581730083) (w 0x1ae2ae85390c66 0x153c1ff83af087d 0xca4134826b03be 0xc8c19085cd00d6)))) (q (q (q (w 0x103a035c18d0626 0x18cc0fb84090496 0x77c2a741058a72 0x414134826b0b96) (w 0x52c0a7813300d6 0xa7400d80210d3e 0x28418983230016 0x11042a7400b8b9a)) (q (w 0x26404b85470a72 0xa0c2e682010016 0x2e00483130652 0x6940a6819500e5) (w 0xccc20881cb090e 0xd3402e80e9058a 0xabc1448403021e 0x74415980b9054a))) (q (q (w 0x12fc22c826307f6 0x114423a8469003a 0xa0c051844d08c2 0xb642e680a50652) (w 0x17618983210646 0xcac1eb86eb0b7d 0xb6402e83430542 0xca414183210646)) (q (w 0x34033405d8626 0x2fc17081c7036a 0x60413d80cb019e 0x111c1aa81d70482) (w 0x96c07685410a9a 0xa84163400d802e 0x151c141834300cf 0x8140cc825080d7))))))) (q (q (q (q (q (q (w 0x1ce2fa86eb0b96 0x19e40358543063d 0x153a074c3130722 0x57409d83af0dd6) (w 0x264057800d01d2 0x11d4238805d011a 0x28c00e845108b2 0xca414185cd014a)) (q (w 0xa54191400d8626 0x2c006805d812e 0xb1a005c0090626 0xbe417480e1028a) (w 0x7402a86bf0172 0x6141408359064e 0xc8c16c833d066a 0x153a006c3130642))) (q (q (w 0x3a62a3801d0622 0xe22006c00d0015 0xf4413981a3071a 0xd941b3815701d2) (w 0x1164229854f0592 0x24418980a5015e 0x3a604c85470a76 0xc4c07482290659)) (q (w 0x1242074c0990a76 0xba4336410588b2 0x14ec00e82cb058e 0x4441b5412d8a8e) (w 0xb1c24b83d30986 0x4b419682ed0596 0x14e408b854d0cf2 0x2441ac831301d2)))) (q (q (q (w 0x2642a085470a76 0x6ac28484ea81d3 0x151c29d80ef07a2 0x4462a0854d06aa) (w 0xd6408880e90105 0xb1a041c0990122 0xd941b3841302d6 0xcc419b817c8223)) (q (w 0x26401d84d90582 0xdaa096c3130122 0x444264812d072a 0x3a401d85390106) (w 0x14ec2a383130122 0x3404c80090016 0x1534088854e8107 0x3a401d8083022e))) (q (q (w 0x24429d85470a82 0x24189800d0132 0x172005c00b06b2 0x742005c00b0626) (w 0xc8419185cd0526 0x904345400d8626 0x53c29c81a104b6 0x1a7c01080e101ce)) (q (w 0xd1c2a6800d0096 0x3618983210646 0x114c2a380ad00e9 0x28c052800d012e) (w 0x173418983290506 0xee35985be801b 0x176141801d00cd 0x72c0b9818d0081))))) (q (q (q (q (w 0x18cc0ef814b029e 0x39c01d805d0042 0xd141a382b30172 0x2641908323067e) (w 0xc4c2e68329001a 0xee0738380801b 0x2400683610a9d 0x16fc0b0405d8016)) (q (w 0xd8402e87150132 0x2e004800b001a 0x3610f811903bd 0xc4c19482a50a59) (w 0x1a5c296405d8016 0x740108633081a 0x58c052852308fa 0x17419a8185064e))) (q (q (w 0xc8c16c852f0a46 0x2c28f80990642 0x942004c0090626 0x1760cc82c70942) (w 0x1d4a033c2230841 0x104203ac2950542 0x6c1d940838412 0xf6c1ec84108037)) (q (w 0x46623a840281d3 0xe6a096c175029d 0x10f421f841905de 0x106c102843c8277) (w 0x12e41508492828b 0xa220a5c2d9069a 0xa84152815f894a 0xd2c1a184a882c7)))) (q (q (q (w 0x5d61aa855682cb 0x10a20bec2bf07f1 0x1d20c0c3eb0886 0x168203ac28f054e) (w 0xae20cac565088e 0x15020cdc2a70092 0x6962cf85570d52 0x5ba0d4c4430a81)) (q (w 0x5c12b416f802e 0x74600b862c8357 0x8b20eac0170455 0x5c30941e1802e) (w 0x80e00b865e83d3 0x19ea104c0170c79 0x5c11f420d802e 0x88e00b8232841f))) (q (q (w 0x59a007c017001d 0x5c3304167802e 0x6ce00b81b2844f 0x52009c0170025) (w 0x5c0da4015802e 0x8a600b8614836b 0x15ba07ec01701f9 0x5c3a7422b802e)) (q (w 0x8b60bd83e6802f 0x80a104c4490411 0x7da101c4490472 0x64c33f42338156) (w 0x107c1c94193832e 0x8ec3738166832f 0x2e0a1800a82cf 0x24414c83d3058d)))))) (q (q (q (q (q (w 0x1bec190831f0d12 0x3b427642358626 0xd7c11a85b4847f 0x3d4104423586b6) (w 0x8d42d085650a3a 0x94e3078538846b 0x8d412bc60f0a9d 0x1cac2d542358626)) (q (w 0xc840048235011a 0xc4c12b42738626 0x4240f3427384e6 0x148404686948537) (w 0x156418982530016 0xc4c190823504e6 0x45e08b8540846b 0x6ac129c22b04ed))) (q (q (w 0x9e412a822a84e7 0x8ac29e425584fe 0x83e12a822f041e 0x1a5a13cc08d07d9) (w 0xe5c08f427f8d36 0x92401a832c853f 0x39c048801d016e 0xd7c16380358626)) (q (w 0xc7c00f868906b6 0xb4c01d401f8626 0x174c189831f003e 0x7ec004401f846a) (w 0x86410f84868077 0xcb405782ba846b 0x7c39d82ed05d2 0x7e2e983130d12)))) (q (q (q (w 0x1a5400f82990b55 0xc7c2e9808d0012 0x85c0f2401f8626 0x174c046803b084e) (w 0xc4c12b801f066e 0xfac1d4401f8b8e 0x9e41904299879e 0x95c00f83130076)) (q (w 0x25c01a401f8626 0xd1c1a5873a806b 0xcc439d42578662 0xd601a81608543) (w 0x132a150c2a1003d 0xab629a856307ea 0xe5c0bc846d023d 0x10240108425089a))) (q (q (w 0x28c0a981db03be 0x54e0058099014a 0x5ba157c1270eb1 0x154c15fc26104be) (w 0x97409985ab03ee 0xcb405085b5076e 0xb0e28e82ed05e2 0x1cfa162c38d0d2d)) (q (w 0xc4c2a7803b0586 0x7c1a3834b0662 0x4cc1db85b48593 0xcb412d80a103ee) (w 0xc4c12b82ed05e2 0x14dc0fe8581003e 0x54c1df42578016 0xd1c2c083130542))))) (q (q (q (q (w 0x1594110801f0696 0x13320a9c2c904ae 0x8ec2b483f50c02 0x15942e3854f03fa) (w 0xa8607d820e84af 0x65415042c983fa 0x95c04c81610b42 0x2c29b856503fa)) (q (w 0x54c2e3851d0b02 0xd7c01a869882c3 0xe6c16c8322806b 0xc4c1f682c3011a) (w 0x171c2c0801f0662 0x58401a803b02a6 0x16aa0cac01f0b02 0xcf40a3829d0302))) (q (q (w 0xd42d081530b8e 0x264191801f0b02 0x5840ca854f0626 0xd605f8252803f) (w 0x51e01d81fd0a71 0x54e2a086950b29 0xc4c19482a50b69 0xb9c163401f803e)) (q (w 0xdfc2fe8751003a 0xa0c1b080ad012e 0x17dc1b085cd02c3 0x158a0cac313003e) (w 0xa54195425387da 0x17dc1418361030e 0xc8419f832305b2 0x65600f8313032a)))) (q (q (q (w 0xd9414180310951 0x25c048816b06ce 0x442018c01f0826 0xcb42168257803a) (w 0x7c18980970062 0x25c1e9855a8063 0xc42a881110122 0x32a018c01f0626)) (q (w 0x70c3424035806a 0xb0e07680090472 0xf4a139c0bf04e5 0xf943a6855b039e) (w 0xfdc212818b032e 0x156414e81e5042e 0xa0420983130d2a 0x5bc09181e2839f))) (q (q (w 0x7dc130825f07ee 0x27c263813f0156 0xb0c28181cf013a 0xc8c19082810222) (w 0x5ac00483130062 0xcb2018c01f0826 0x25c12b8249054e 0x14ec08883130122)) (q (w 0x8320e7c031003e 0x78411e81b10892 0x22426f420d8a02 0x9cc06680db0052) (w 0x83413b80350372 0xc8419e83f504b6 0x150429c80f5039e 0x2418980310a02)))))))) (q (q (q (q (q (q (q (w 0x240a38359032a 0x2a429282ac8053 0x8ec329813d0802 0xd6005803183ca) (w 0x134c115808b0429 0x96c136823b024a 0x143c2cf81a507ea 0x424354851a834b)) (q (w 0xd407681a50412 0x240ca8029006b 0x2ac05484c68213 0x88c09e826103ee) (w 0x69628184ab0a0a 0x36a0dcc13f0465 0x6e426380890116 0x1d642b48123057e))) (q (q (w 0x69407782470a06 0x2408485570ac6 0x2260148359032a 0x22429c81170a99) (w 0x51c0148359032a 0x59403940298012 0x20404b8453093e 0xbbc2e680390506)) (q (w 0x7c19484130872 0x7fc01840818626 0xa4040808d0016 0xeac14440318012) (w 0x105410581970822 0x2062098439028a 0x10e4177828100b9 0x129404083130652)))) (q (q (q (w 0xca421c828105de 0x174c1a583430646 0x7c18984130b96 0x7fc0ca803480bb) (w 0xa4018805d0012 0x4f41fb81e48063 0x173412580a103ee 0xd604682530b96)) (q (w 0x4f4045821502dd 0xafc0dc81f7098e 0x140c3ac85690246 0xafc2f74089834a) (w 0x224122808b8446 0x158c28185cd0142 0xc40a3803500ba 0xc60148009003e))) (q (q (w 0xca424f806b00e5 0x29400e816b08a6 0x14ec18984130b9a 0x1ae22382c8806b) (w 0x24404b80350a9a 0xa8201ac5390a02 0xd402e854d088e 0x14042a08539028e)) (q (w 0x7c0ca80290062 0x58c20840298012 0xd614a875e8063 0x17605480ab09a5) (w 0x7c1b082a50b2d 0x60c02e808a80e7 0x22628784ab0a0a 0x11f419681690b2d))))) (q (q (q (q (w 0x2242cf811100e6 0x2c189803b02a6 0x7c1b0856b0012 0x24404b824880e7) (w 0x1d415982648113 0xd9415380890646 0xc4c19682830222 0xfb42d9408b803e)) (q (w 0x45e1f685a88213 0x5dc0a3c17104e9 0x1ab415e811d0162 0xc7c163846d05aa) (w 0x1d408b8089089a 0xc4c0488097054e 0xa0c1b383650016 0x2400f803b0d2a))) (q (q (w 0xcb404581850052 0xb641cd408b8626 0x25c39782568163 0x2be045801f015e) (w 0x32c0f580bf0bbd 0xa6c077819f03a2 0xcf41408257053a 0xc4c05785d30646)) (q (w 0x284039801f06b2 0x1ce004803b0116 0x10441388207091d 0xe3423a84370866) (w 0x45c084816904ba 0xc9c0058313015a 0x2c2056c0a30076 0x2b42e983230502)))) (q (q (q (w 0xc4c045869500e6 0xd941b080090052 0xd2039c01f06ce 0xd940c280a3014a) (w 0x234191828106ce 0x1ce039801f0626 0xa9c19680330571 0x104c1a180308067)) (q (w 0x72018c2830626 0x5ac1a182c7012e 0xc7c19482830826 0x7c2e683130646) (w 0xc8c04681088117 0xa9404583130076 0x7c18981870652 0x41425384a28077))) (q (q (w 0xa541498075003a 0x1ad4152803b0146 0xc4c19480390506 0x7c01480730b9a) (w 0x4440d4854c8053 0xcc0778089070a 0xd842a083590a76 0xc7c19e83230052)) (q (w 0xcb2019c313003e 0xa3c1638515003a 0xcc29d8313052a 0xa400f836506ce) (w 0xa428a83288067 0x1c4a014c0330626 0xe1a019c0290626 0x8a201dc4430606)))))) (q (q (q (q (q (w 0x187c0b740738892 0x112433a408b857e 0x1d40e68030815b 0xcb2018c2930502) (w 0xd9414a803104ae 0xa04189841302d6 0x5e4010829e8063 0x86110842503be)) (q (w 0x7c01480310065 0x1ce07780728063 0xc4c01480310c1d 0xd941b080b08063) (w 0xcc140801f06ce 0xc4c014860f0062 0x26c22981648063 0x1d6191831f0126))) (q (q (w 0x1274040802104a1 0x59424a84a508de 0x104c0b5831d0686 0x1bac17780750332) (w 0xc4c38a83290072 0x24c04d84e68043 0x17d41908735028a 0x1bac01c81990042)) (q (w 0x172c38a85cd0652 0x7c00583130826 0x16ca005c0310052 0x86085855b00d6) (w 0x52c01084190d8d 0x1d2a010c3730502 0x52c127801d0da2 0xa5416c82810276)))) (q (q (q (w 0xca400f8187054a 0xdcc01885cd0626 0x156c0fe8020803b 0xc4c19480a1054a) (w 0xc400f85cd003a 0xcaa005c0330016 0x61c1528597067e 0xa0414a83130652)) (q (w 0xc4005803305b2 0x24014863b003e 0x2e0da827a8013 0xf641eb87390b59) (w 0x6c40f040098012 0x15ea00ec25503d2 0xca200fc0ab0152 0x8618985cd02c2))) (q (q (w 0x1c32014c3470c89 0xd3c2834031867a 0xc1418585068067 0x110c187838a80eb) (w 0x26e1b785068103 0xea057c6ff0b85 0x15c03b403b86de 0xfac1e783a280ef)) (q (w 0xe8c01780fe820b 0x6ec03b402f874a 0xd3c1a9801480ef 0x426060850681ff) (w 0x1c82019c3530065 0xa3421a402f805e 0x44605e857a8217 0x16c208bc2b707cd))))) (q (q (q (q (w 0x87c08f411d8b92 0x36a09dc1db03ba 0x2c419041098212 0xa341d040b18646) (w 0xc4c1e783eb0646 0x17120a5c5a70132 0x3b4107415386c2 0x138a0b0c51903fa)) (q (w 0xd20b1c43107c2 0x6ca0b2c36706ca 0x3c4113827d045e 0xa0401a40f184b6) (w 0xc4c3418700806b 0x594189811c82d3 0xf1415c80a50146 0x16dc2d882a50cd6))) (q (q (w 0x47618980550af2 0x14ca0b2c36f05e9 0x168a08ec11d02c2 0x241e383c102d2) (w 0x241e085450132 0xba0b0c445023a 0x111408e402f824e 0x1af401785a2823b)) (q (w 0xf041dc83c70476 0xbe0b0811d0012 0xf042da411d8b8a 0x474004802f02c3) (w 0x241e0855a805f 0x22017c02f0ac2 0xf34004411d878e 0x61e0e681dc82d3)))) (q (q (q (w 0x65610b83cb03b1 0xc4c3aa819b0e49 0x15e42db82930796 0xf2c0ca8162832f) (w 0x16741aa84430526 0x54c2e44163832e 0x54e2d8859d0626 0x169c0c0c3550301)) (q (w 0x152c299815302c6 0x13c07180b882c7 0x126024814c809f 0x720cac2850afd) (w 0x3ac03b401d83fa 0x65e071872680ef 0x52a04dc36d0135 0x58c2a5831302aa))) (q (q (w 0x66e19e842e8297 0x54c0a5841d015d 0xafc337808a815f 0x52e08981dc8117) (w 0xd842db8021015d 0xaac010c59d0b8a 0x234109415382c6 0x58c01080af034b)) (q (w 0x58e184809a8043 0x2ba010c1530041 0x6a62a581538132 0x860d481fb0041) (w 0x54c2a58279015d 0x66c19040218042 0xf0c2cb40af8626 0x99c31341538a52))))))) (q (q (q (q (q (w 0x8435e80088337 0x16ac1dd85b48353 0x6ce2f085968363 0x820e7c3c10b45) (w 0x73c004411d823a 0xa6208ec021023a 0x85c14681df021a 0x6a418980af0646)) (q (w 0x2be08e809907d6 0x2bc08ec3c10a89 0x22057c0210012 0x17da0ecc0210362) (w 0x39c2f880b90566 0x240d9802f0626 0x6a40fd82790042 0x412010c1d9015e))) (q (q (w 0x2bc0d48021024e 0x73a010c0af0dfe 0x68c36a402f878e 0x4161e48236815f) (w 0x304068801700f1 0x37a068c0c9002f 0x5ba0d1c36f00de 0x3bc00b419d833a)) (q (w 0xa5c2f5401780be 0x76a08dc11b0e0a 0x51c0ef41a98396 0x114408c4147843e) (w 0x73e05286ee8233 0x9d4138824d0d85 0x7a6034807883b3 0x53e08a83cb029d)))) (q (q (q (w 0x18aa028c05109ed 0x6dc0b741ff854a 0x12e0258646836f 0xa94205827f065d) (w 0x21c05d42078b92 0x8361e183b08417 0x1a9a107c1c102dd 0x1432109c293077a)) (q (w 0x111c33342158042 0x1434035421f8476 0x1a9429f406b8042 0x88e010808d0132) (w 0x59c27880e10e59 0x111c0fc821f01fa 0x88c03585270a1a 0xfac2c340fd8042))) (q (q (w 0x14fc0358527020a 0x75c11183e101fa 0x1ae010858f0042 0xb1a07ec1a70de1) (w 0x242aa41058682 0x69e2ed836882cf 0x11920ebc2eb0de9 0xc5c190421f85da)) (q (w 0x71c13b40938126 0x88e04c82b4838f 0x89e048809708b1 0x2da0ffc3c503fd) (w 0xe2a114c047006e 0x77a115c2f90892 0x114a0b8c17302e2 0x14fa0b9c04d008e))))) (q (q (q (w 0x194171422f8012 0xd8c17d837a80cb 0x5de0bb839e846f 0x83a11dc2910875) (w 0x83e02f86dd0dda 0x67211ec06900f5 0x1c6a0bfc21102fe 0x4ac317419d80aa)) (q (w 0x152a095c1ab03aa 0x842c741ab845e 0xbc419885f883ab 0x9bc21e843b0322) (w 0x1bf416e841d0b76 0x84611085f50826 0x6662e581990dd5 0x68a117c0bf01b9))) (q (w 0x96409540f381e6 0x68e1eb86308257 0x61a045c0eb0115 0xf042d94187811e) (w 0x1a5408583a884a7 0xf84038410b824e 0x42e157810b042e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,8121024599),(5,77378373754336014845100192),(6,454899300049461268),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,8301732974134400450693),(12,68726725271643),(13,468412297619251205),(14,1153027618821652640),(15,10134519928),(16,2072663),(20,572025878663061536),(22,2150098844208105591415719610859524),(23,15301812329),(24,14831886423),(25,123709890871416),(26,3911115110478472429574),(29,1139534415548506272),(32,37480611406061045989883948),(36,468400752277372935),(37,29139809861637),(39,35736879530001),(40,9664659465),(41,3556950024),(46,123155436830816),(50,8707854109071898083461),(51,563017030409134125),(53,16980385985),(56,69827377856572),(57,123708011643042),(58,1013429776952729720),(59,95119098388615),(64,1139534415548121233),(65,441397847553171506),(68,224854557237254),(69,999893686149103761),(73,6174449683),(77,123710025072760),(86,141302344679488),(87,571992889958408224),(88,307041169819174327052021547028),(93,3173137230899041058820),(104,4564086902801515780616983267049605),(116,7181320242),(120,9445872482560236601489),(121,1013423728363749521),(123,572024229798330447),(126,562985690569449504),(127,123709890871443),(128,572025879535558743),(129,68725987008532),(130,1010196854899879905402200621122),(131,101166815166614),(132,67102983966009075858325624),(133,70126146961678700918054994),(136,85221144821880),(139,32947139744644019507281964),(140,2109623158496576760461501847879684),(141,468429890140667909),(142,98964167532596),(143,10773348923201055662084),(144,10773348927599370608644),(148,101167217877125),(149,1031430430359199906),(150,4021858607171692167176),(151,572024229798355023),(152,1026915284316102788),(156,32038674249289998237229062),(157,722987208486467894123423760388),(160,95668787273862),(162,69825297096763),(163,292763115857379348),(165,238718270792957957),(167,454892702644117512),(168,21104030009139818081447655068085469228),(169,1008898683628757088),(170,6778667028),(171,14905541226988472623148),(174,722988418703555085364703068164),(175,262474119626695511910847709250),(176,8456708201),(177,123710025113720),(178,9445746389467654258838),(179,105561237291072),(180,8120885289),(181,68727664730189),(182,314470321470415540720478142508),(183,102266259734690),(184,29140346839060),(185,218257487446025),(186,1139532214645293120),(187,3984965149812410785837),(190,1567320846489067599),(191,105016045478050),(192,16980418785),(193,101167217877140),(194,5838651412),(195,3557064723),(196,1067474069577007252),(199,69827176046639),(201,69827377356839),(202,3911083585281550499844),(203,4362240017),(204,69827377741871),(205,4538191810746502094868),(206,66525151658025),(207,999900284091367574),(209,4095636594410358423596),(210,9335079445719279796245),(211,262472306053458114634320543810),(212,32989308690452),(213,12080447540),(215,32038895664264827462058000),(216,125352782274665),(217,1026943868463816800),(218,106115355779234),(219,837766849014022289),(220,104465954054279),(222,4685972948162437439538),(227,7121298999747529670801),(228,6778486837),(231,5838733319),(232,103915996954786),(234,2072696),(235,468430992672677956),(236,122106193731489567527477280),(240,106115557081250),(244,7674566190327542120583),(247,554003234286264358),(250,101166815191190),(255,56630687858729),(257,8301904129064598519968),(259,10847153946333620658216),(260,1013416031178473632),(261,3173213815732541898756),(262,4464607518428148318249),(263,62871005538427247334113413),(264,38388006918186353922916405),(265,7248601189),(266,2072739),(269,572025876515348512),(271,2150170653798176453410861072367660),(273,6778429481),(275,222655533981702),(276,2617507847),(277,1013430875390738513),(278,1639370194458083389),(279,999903583431557262),(281,104465954029703),(282,14905446628856040955950),(283,69825498677327),(285,38387896273771601955930159),(286,7674638256168252833927),(287,10805051408),(292,1842008532686258180),(297,138546787590249),(302,495453140528439366),(325,896305396087570564),(328,468430992672546863),(333,101167217795220),(343,125906699329705),(351,12819202210),(354,88859885128368867581952006),(355,15053020595190753755202),(357,8389435483),(358,6789217039385266790497),(359,55615273738284145050394711),(363,563017029805285453),(367,262472305868950137102397882384),(370,119860458340431),(377,1153045214430617760),(390,923334691372802184),(396,57177826205732),(397,6912925715),(410,6376087572),(412,572025877991931983),(413,123709958086810),(424,140754468692149),(427,140754468577468),(440,57181383393316),(442,47831507435527),(499,1639370194458083372),(502,139100570427540),(551,3557031944),(553,1787965337157812228),(554,50581091942420),(556,1823994134176776196),(557,3318039),(559,103366442524819),(561,1026920227353051177),(567,3252517),(569,3350821),(571,3252519),(574,3350823),(575,1769972931565568044),(577,1783483730447679532),(579,1819512527466643500),(597,99517144924293),(599,3318097),(602,3318109),(606,3318111),(615,80273342496854),(628,2150098844208105591415721020260358),(631,8412544059460069523593),(643,119860593524856),(645,6510190624),(651,544996034964398118),(681,125906430894253),(692,103366442524805),(699,564567155771016743521914978452),(701,80273342496888),(741,69827377741886),(748,88518739886144),(756,37387422310420),(759,855785096015585430),(760,5839028244),(762,69827377725500),(764,274854729019115366590001463342),(766,69825498669088),(768,139100570427539),(769,139100570427525),(771,68725986828341),(773,544992186538844167),(774,125357211033664),(776,68725987065921),(779,55528894308390),(780,69827377856604),(781,6778748948),(784,563017029805252677),(785,57177826205734),(786,125906430894213),(788,68726725246996),(791,106115490029732),(800,5839044630),(804,7674638263316085088398),(805,7674624745369370738828),(806,2751725588),(811,1026926273660190740),(814,35738288988177),(817,12752224443),(818,846777897163235461),(822,6778650665),(824,1031425481885515909),(827,8301827554674377588872),(828,68726456885325),(831,69827377872958),(834,869298094323663008),(845,468430992672219143),(847,2751725573),(849,468430992672809039),(851,486445941273698372),(853,37480722217145821701881900),(862,11275280489),(863,57179973926953),(864,572024229395554336),(869,69826370846779),(870,932341890627543180),(871,269902968788186869195566759980),(875,119860593524822),(876,21103644601263457654040081686669410348),(879,122408425186410819356295234),(881,53332622827552),(884,7674633752568625479820),(885,69827377872990),(886,936844940499099788),(894,563017030878896181),(895,16980385973),(896,140754468774108),(906,548917),(907,123153825849411),(913,8120721449),(915,2147647505),(916,468430988847120391),(926,121504558719036),(931,1153045214564819104),(939,454892702778335252),(947,53330676531248),(949,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2704203,get4 s2704203 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2704203 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x104212ac30305ed 0xd2074c0e902be 0xd0c32080e9010a 0xc4c2f883210562) (w 0xa0400483c702d6 0xc4c19c84130be2 0x47404c8185014a 0xc4c1e085ad0216)) (q (w 0x94c01786bd0772 0xbe00481610042 0x1ba201ac5610aaa 0xd540404085861e) (w 0x3a601085888103 0x170a085c0c10675 0xeec353415f805e 0x55416e819482c3))) (q (q (w 0xdc20aac293064a 0x7ac2bb810d067a 0x3ec0fc82390722 0xe440a184630b0a) (w 0x26429f808d0796 0xe404441958aaa 0xb7c071804f016e 0xb2c33682e7058e)) (q (w 0xa4c1e5819d0cf2 0x162c2b3858f00aa 0xe44111853f08c6 0x38404084f08073) (w 0x161402a80b9009e 0xe44111853f08c6 0x16440d280390b22 0x118c2c281430072)))) (q (q (q (w 0xe61c882230a7e 0xcf407d822b0cd9 0x118c2c28293064a 0x1554111853f0722) (w 0xe40ca404f8072 0xd840cc4039809e 0x2060e081b6809f 0x1afa044c35f0dc5)) (q (w 0x1843254195879a 0x6ac08e854a8333 0xd2416b837a823b 0x2e222800a834b) (w 0x188201cc0390b0d 0x31437641ab85b2 0x6de03680eb01ba 0x57a0f5c15f0b21))) (q (q (w 0x40e04c80210206 0x472085c36d0215 0xbc2c941f983f2 0x8ae01786d68447) (w 0xf601f803d03ed 0x1b3a129c02f0b11 0xc8419281ab062a 0x109c22a817b022a)) (q (w 0x94212bc4130c52 0x5e40ef4251893a 0x161212cc22500e2 0x198c005425f8042) (w 0x854120825b01da 0x5461a481508017 0x172c10ac47f04a1 0x2bc11a81d88483))))) (q (q (q (q (w 0x23e04a808f08b2 0x7660ed84090df9 0x462128c4630239 0x842aa42298452) (w 0x7460e8811c84cb 0x47211cc2390239 0x25405a426d8ad2 0x24293426f809a)) (q (w 0x9ce1a0837c84e3 0x472121c2430239 0x78c08e41238246 0x79e0f3811c83c7) (w 0x472094c1290239 0x27408e409f813e 0x496092811c813b 0x4720fdc1fb0239))) (q (q (w 0x49c08e42318462 0x74e0e98200824f 0x472100c2470239 0xfb408e4245848a) (w 0x9d6301811c848f 0x47213cc6650239 0x19c408e41838306 0x9f6277811c84f7)) (q (w 0x47213fc62f0239 0x154c08e42818d0a 0xa26312811c850b 0x472146c3510239) (w 0x1bfc08e4293859a 0xa6622f811c852f 0x47214ec2af0239 0x79408e42098412)))) (q (q (q (w 0xa6e14d811c83cb 0x47214fc6010239 0x4ac08e42038406 0x476255811c8257) (w 0xbcc184836d0dad 0xa8622483850716 0xd4c1a782e504ad 0x7429382a1067a)) (q (w 0x159c286858b0892 0x26403581eb01ea 0x1ae19a81a6803b 0x133a0d3c10f03bd) (w 0x88a12bc0ab0152 0x143407a8209003a 0x25604a814a803b 0x7aa010c02102bd))) (q (q (w 0x9940f5400b8016 0x4b2005c24f0016 0xb741f3412d821e 0x52e11084270dfa) (w 0x76207ac0f50405 0x18c376415f8442 0x80e1ae827283b3 0x33a104c2190351)) (q (w 0x7ba132c05f013e 0x9c20c6c18f031a 0x7be299852d0782 0x1220bbc17b02ed) (w 0x9b42bd4049879a 0x14640fa81d10532 0x4720bdc1fb0372 0x4760bd801f013e)))))) (q (q (q (q (q (w 0x7bc02c80570af5 0x16614e81ee80af 0x7ba0bdc1c303dd 0xf0c0044127824e) (w 0x56e0ad81ee8373 0x4420e1c2050d95 0x36e06f80db00d2 0x161a06fc2f10345)) (q (w 0xbc27b41118302 0xac06881a389e2 0xbc26780e3004a 0x9607080ab0152) (w 0xf0c2e582690291 0x7dc0f783590266 0xae07085ef033e 0xafc015873d0049))) (q (q (w 0x7ac10b81d1021a 0x7940f381830536 0x961118253048e 0x133a015c02f04ad) (w 0xc2c0f440d1805e 0x3cc06b80130186 0x1a408581f3007e 0x7bc0178038807f)) (q (w 0x7dc15f8077050a 0x4407181a3007e 0x27c04e802b01a2 0x31a008c0e1004a) (w 0x5e02f8279002e 0x9ec012c1b30011 0x161201cc05d013e 0x44073803f8012)))) (q (q (q (w 0x7d40e8829c80bb 0xe402e81b302a6 0x44073850f0b0a 0x44073859c8023) (w 0x17c13e80788073 0x1d408e809f04f6 0x984036810b003e 0x7c04f801680bb)) (q (w 0xe402e851903a2 0x13da00bc0e10022 0x4400b805d81c6 0x176008805c802f) (w 0xf404d806303d1 0x1a40cc82bf0116 0x141a03ac30f0a32 0x50408586ed00c6))) (q (q (w 0xc3c0fb80f3023a 0xa642bd407780ea 0x98415f81d10252 0x17428c807500ee) (w 0x3840088039002e 0xf8c0d581608023 0x34c01980cc802f 0x1840e081990d9a)) (q (w 0xc3c13082bf03a2 0x18c376816e8073 0x1a404d81990cc6 0x9942bd801f01b6) (w 0x26a02ec039061e 0x6dc036808500c6 0x83a03bc30f03a2 0x3cc037801f045e))))) (q (q (q (q (w 0xc3c1a980330136 0x2f404e80ca80f3 0x1dc03c805d018f 0x35a01cc4f70072) (w 0x994068802b00d2 0x30c11e402b818e 0x3cc009405d81a2 0x18c06880698156)) (q (w 0x2fc040805d019e 0x994187802b0182 0x174066402b818e 0xafc03081c1019e) (w 0xc3c13280c70056 0x3140f880d68057 0x74415f806d010a 0x7b406c405d8486))) (q (q (w 0x83c145406d81ba 0xafc05e80bf00d2 0x1bc12a819900da 0x172c1f783590456) (w 0x104c21382670cfe 0xd3c1a981eb0446 0xc3c02e802b067a 0x440718039052e)) (q (w 0xae07181a301c2 0xe628c802f0a19 0xfc2ce402b8056 0x16740a980e70056) (w 0x440fd80e70056 0x1b0410186d88023 0xfe0aa82128057 0x82014c0290041)))) (q (q (q (w 0xf5408b405d82d6 0x1b61eb85f880d3 0x63203bc3d50d9d 0x6ec0f740798322) (w 0x21609181ee8103 0x7ba055c3cf03dd 0x7140f740bd83fa 0x30e09281ee817f)) (q (w 0x7ba062c1fb03dd 0x4fc0f740c7827a 0x3360ac81ee8197 0x4c2067c1430281) (w 0x50c02d40d38286 0x35e0a181d280b7 0x1c6112812d00e1 0x15ea06cc3f30475))) (q (q (w 0x3e433b40d181a2 0x17e02f80bf01b7 0x16a01fc2a3007d 0xdc08c40238046) (w 0x46c05a81cd0ed6 0x185c02a81150eae 0x37609381e6806f 0x87a079c21d0351)) (q (w 0x10ec12e86eb0522 0x3e6209838d02da 0xc540eb81770d55 0xe340e48213064a) (w 0x1c042ac860d0cae 0xf042a8841d0132 0x3ee07d87468217 0x54009800f01a1))))))) (q (q (q (q (q (q (w 0x4e05e8072801f 0x314122808503c5 0x45e206813a802b 0x46608f846f09a9) (w 0x52a074c0e90b65 0x1bc00741198232 0x184040807e8237 0x4dc024407f81d6)) (q (w 0xc3408d807c8093 0xc1c007407d81d6 0x1f605f830d00fa 0x20621c819b087d) (w 0x83208dc1c30081 0x4bc1f882a3080a 0x48e34d80a6823b 0x46203ec0eb00f9))) (q (q (w 0x39439340eb852a 0x49611281a68233 0x1da009c0390025 0xc942118315051e) (w 0xe40e840778642 0x4b601c81e08253 0xafa097c0390369 0xe403941318072)) (q (w 0x3c601c80f080e7 0x4aa045c0390115 0xe40bf412b8072 0xe601c80f48267) (w 0x3d609a80790299 0x4d62c780990309 0x9da081c1030b1d 0x422096c0ed025a)))) (q (q (q (w 0xe2a07dc44901f6 0x59401980fb02c6 0x40c2ce85d90892 0x158409a825b0142) (w 0x40e0ea85c281f7 0x42607d859d0c0e 0x15c03780ff0705 0x3fe045807f0c92)) (q (w 0x9c06080650a0d 0x8c02d81890192 0x18403780db0066 0x17a011c1c10c92) (w 0x9e054801f00ae 0x3aa02bc0ef01fd 0x17a40e481df02f2 0x23402dc22102be))) (q (q (w 0x18c03d80d50192 0x15c1b7809b0066 0x13dc18780bf004e 0x40c209844f01c6) (w 0x171408480ef01f6 0x73c04780b88067 0xc3c077802280af 0x26c0ec80ce8047)) (q (w 0x8c098808b03ee 0x8e18780ef00ea 0x13dc01180a100a5 0x16dc2bc805701c6) (w 0xcc06b81090b1e 0x8e2e280fb04c6 0x1fc013836d0115 0xc3c02a804300fa))))) (q (q (q (q (w 0x8e084802300a2 0x16a013c0cb03ed 0x3da019c0990826 0x11c15d404386ce) (w 0x29c13740518552 0x13401640538006 0x47a016c0b9008e 0x37c33f405380a6)) (q (w 0x8a202bc2150b96 0x15439183cd0096 0x8c08a81870c2e 0x8dc30d80768097) (w 0x104c04c834704b2 0x16e07485970ae2 0x104c0c781930299 0x8c00e855480bf))) (q (q (w 0x3a4019801d80b6 0x53c134804a80b7 0x17d416e824d00d2 0x7411086fd0422) (w 0x1c8c02a807100be 0x3a4209805b079a 0x3cc02b401d8046 0x62c096404b84b2)) (q (w 0x166202bc25b017a 0x12a02dc3d70202 0x156c0bd80570132 0x12e00e80e900b6) (w 0x5a402580130069 0xca01ac01d0046 0x8c00e803502d2 0x13c200ec5b501d2)))) (q (q (q (w 0x46422280bd01e2 0x16142aa80990b22 0x42a025c013006b 0x158c1b9802302ea) (w 0x7401a80ad0096 0xf8c0288052806b 0x54436f861905fa 0x116c237867f0b96)) (q (w 0xf042438483042a 0x8c12c80f30b16 0x5cc09180b48097 0x364243848308b6) (w 0xf040c381dd081a 0x9da028c58b0046 0x92c0ed8217017a 0xfcc06c867f081a))) (q (q (w 0xf0411f80510096 0x3cc08c817b0826 0x8c01a801d04b2 0xed406c81388097) (w 0x12c1418007050e 0x8c1e080f304b2 0x7401a858b0826 0x155400985850132)) (q (w 0x6f43b340078b26 0x4ec0d6838d0a2e 0x11fc09c846f091a 0x1d9a009c0230906) (w 0x4a01ac079049e 0x2ec10c81cd010e 0x2cc0cb858b005a 0x2e40268047028e)))))) (q (q (q (q (q (w 0x8c1e0803501ce 0x45c34d40138e2a 0x2d405380010c16 0x11bc01183c102e6) (w 0x4ec01f82c48003 0x40018005039a 0x120c22d846f08ee 0x1c00e83c1090e)) (q (w 0x1a8c05840018046 0x10ec20284070832 0xf041f9800b087e 0x1c00e858b0026) (w 0x8242c580010046 0x4442c24001800e 0x4c000800d0b22 0x638a801d000e))) (q (q (w 0x2001c03b001d 0x164c00380330132 0x8c1e080088003 0x102000c01d0002) (w 0x77c0e5807902e2 0xf0408980950632 0x16011864d01ce 0x46c02083ab0105)) (q (w 0x21c0ed810f000f 0x1405d81cd030e 0x3d4391858b016a 0x193407383c100aa) (w 0x19fa002c2a90046 0x6bc10a814d075e 0x162c00280f3024a 0x4641e0805501ea)))) (q (q (q (w 0x16011864d01ce 0x6bc206814503b5 0x8c1e080490d36 0x13a40a280408017) (w 0x5c418c400b8016 0x3cc120400d821e 0x140ca83790016 0x2d4326811901ce)) (q (w 0x3d4391858b001a 0x1601183c100aa 0x1a005c41906d1 0x1040e580950416) (w 0x3415484e9016a 0x1c8c2c5805501ea 0x10ea003c0230782 0x188c1d780810016))) (q (q (w 0x8d4133826b097a 0xaa415184e9000e 0x1c8c2c5800d0c9a 0x8c1e0805501ea) (w 0x103434d4007800a 0x512005c4e903b6 0x46c02083f100d6 0x162c07a800b000a)) (q (w 0x1c8c02a80b5001a 0x6740ca82d30782 0x24a007c023000e 0x6c229830102fa) (w 0x120c25784b50092 0x65c104823504d6 0x6540ce82d3001e 0x2c002864d000e))))) (q (q (q (q (w 0x2d4006858b01ea 0x8c1e0872300aa 0xb040348018800f 0x10ec25e83f106d2) (w 0x104c2438215087a 0x2c0038221043a 0x162c07a8037000a 0x3402a80b50e46)) (q (w 0x742c980230782 0xf0400480990002 0x412000c023003a 0xf1c2c340058692) (w 0x1b41e08206800f 0x16c002834108fa 0x6941be8089009e 0x104c1b983610202))) (q (q (w 0x56c099803c800b 0x406580c5019a 0x40fc80388017 0x108c1168426801b) (w 0x411881e2801f 0x6600082428027 0x7e200dc00103cd 0x4090401d8002)) (q (w 0xb600082008047 0x4a2019c00104e9 0x413f40358002 0xe60008280806f) (w 0x94201dc0010471 0x4136403d8002 0x1060008288807f 0x78a023c0010519)))) (q (q (q (w 0x414940498002 0x136000815c8097 0xa7a028c00103c9 0x409540538002) (w 0x17e000809c80af 0x49a030c001013d 0x406140638002 0x46000801080cb)) (q (w 0x212034c0010189 0x402c406b8002 0x1b600080dc80b3 0x342000c0010029) (w 0x4dc026401580c2 0x3a026c4730492 0x3e26c82c70686 0x13604b80910099))) (q (q (w 0xa3c007831b0491 0x10c1ba81ff052a 0x17400740618826 0x342007c061009a) (w 0x1a4036804100be 0x16403180ab0016 0x142c02682c68017 0xe4402a864d023a)) (q (w 0x1932020c00b0786 0x1712026c00b044e 0x16600585b50372 0x60412f85fd0081) (w 0x159c2c5801103d6 0x1062c9858f0b12 0x11bc01187290099 0x3f410d8483090e)))))))) (q (q (q (q (q (w 0xf0c057869f0082 0x441c8858f0b26 0x2c2c485670b16 0x1060b4800a8047) (w 0x2c1c88055001d 0x15e401084130086 0x8c01785b70b62 0x2c01785b1078a)) (q (w 0x3e01180590046 0x156c2b083c302cd 0x10e00785548047 0x9dc08681a10631) (w 0x15c01d80ed006e 0x2c2c483c3003a 0x2a01bc58f0086 0xda005c00f0046))) (q (q (w 0xec0e3400f8082 0xa407080e509ee 0x15c01b80730b3a 0x164007800b003a) (w 0xfc069400b806e 0x6e032801a801f 0x3e005800f0025 0x4e029803301a1)) (q (w 0x4c0988257004d 0x9e03480010066 0x1a4013804b03d5 0x163c2c38585007a) (w 0x17c00a40278016 0x1a40638106802b 0x1a406582328053 0x409880130067)))) (q (q (q (w 0x12000c06903d6 0x1601380e70e2e 0x9c2ad8069059d 0x1582002c001000a) (w 0xd8400080050c22 0x840134001804e 0x13c07e802a800b 0x16c1b08413034a)) (q (w 0x8c07380270e2e 0x3a000c001000a 0xe40bd812f037e 0x400e803b01da) (w 0x401280268003 0x6000859d0016 0x169c017800b0b0d 0x3bc00140058016))) (q (q (w 0xd54016804706ae 0xe2c880010886 0x162400b82cb01f1 0x4410d858b0ace) (w 0x1c209855500ce 0x3400580050006 0xbc001c58f0002 0xcc00a8050800f)) (q (w 0xa400d801e801f 0xcc0078015006a 0x1ac00c8048801f 0x1c034800f0262) (w 0x4e2e58020801f 0x294051869f08b1 0x2cc0228226802b 0x19c0ab8015016e))))) (q (q (w 0x1400180210826 0xc3c0188382802b 0x197400984f706b2 0x158400880ef002a) (w 0x1c2db8579001a 0xc0028001001e 0x6c400485928003 0x42e2800b0002)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h42 h44 h58 h59 h64 h76 h78 h79 h91 h100 h106 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u108 := (R (R (R (R (R Z2273 u76 76) u100 100) u106 106) u107 107) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2704203 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1446 u76 76) u124 124),(R u120 Z2908 120),(R u1 Z3 1)⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1666 1) 37),Z3519,(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2035 u56 56),Z3984,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1106 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4101 u127 127),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1513,Z3178,(R u1 Z45 1)⟩,⟨Z512,(R u36 Z1770 36),Z3612,Z512⟩,⟨Z908,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z4019,Z908⟩,⟨Z1182,(R (R Z2588 u113 113) u122 122),(R Z4140 u127 127),Z1182⟩⟩,⟨⟨(R u65 Z126 65),(R u78 Z1542 78),(R (R Z3237 u59 59) u191 191),(R u65 Z126 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1875 37),Z3752,(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z985 u115 115),Z2332,Z4041,(R Z985 u115 115)⟩,⟨(R u120 Z1224 120),(R u36 Z2655 36),(R Z4161 u127 127),(R u120 Z1224 120)⟩⟩,⟨⟨(R u78 Z287 78),(R u91 (R u79 Z1596 79) 91),Z3372,(R u78 Z287 78)⟩,⟨Z777,(R u101 Z1941 101),Z3825,Z777⟩,⟨(R u21 Z1050 21),Z2388,(R Z4076 u124 124),(R u21 Z1050 21)⟩,⟨Z1331,Z2753,Z1331,Z1331⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1456 21),(R u57 Z2925 57),(R u1 Z16 1)⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1692 65) 101),Z3525,(R u65 Z434 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2051 120),Z3991,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),(R Z2486 u108 108),(R (R Z4126 u107 107) u115 115),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1525 u14 14),(R (R Z3205 u122 122) u125 125),(R u65 Z66 65)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u36 Z1775 36),Z3665,(R u91 (R u79 Z550 79) 91)⟩,⟨Z926,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4025,Z926⟩,⟨Z1194,(R Z2593 u122 122),Z4146,Z1194⟩⟩,⟨⟨(R u36 Z151 36),(R u78 Z1546 78),(R u120 Z3310 120),(R u36 Z151 36)⟩,⟨(R u78 Z719 78),(R u101 Z1892 101),Z3757,(R u78 Z719 78)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2343,Z4045,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1229,Z2662,Z1229,Z1229⟩⟩,⟨⟨(R u79 Z331 79),Z1614,Z3470,(R u79 Z331 79)⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1960 37),Z3899,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1064 85),(R Z2404 u15 15),(R Z4084 u107 107),(R u85 Z1064 85)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z2777 u56 56),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1475 85),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z26 65)⟩,⟨(R u42 (R u12 Z463 12) 42),(R u36 Z1724 36),Z3557,(R u42 (R u12 Z463 12) 42)⟩,⟨Z896,(R Z2059 u100 100),Z4001,Z896⟩,⟨(R u21 Z1133 21),Z2541,(R Z4131 u107 107),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u78 Z1532 78),(R Z3210 u122 122),(R u65 Z71 65)⟩,⟨(R u12 Z576 12),(R u36 Z1821 36),Z3689,(R u12 Z576 12)⟩,⟨Z932,(R u37 Z2278 37),Z4029,Z932⟩,⟨Z1213,(R (R Z2615 u59 59) u179 179),(R (R Z4151 u115 115) u124 124),Z1213⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1574 u15 15) u27 27),Z3319,(R u36 (R u12 Z159 12) 36)⟩,⟨(R u79 Z761 79),Z1905,Z3810,(R u79 Z761 79)⟩,⟨Z1016,(R u78 Z2365 78),Z4065,Z1016⟩,⟨(R Z1256 u27 27),(R (R (R Z2697 u100 100) u115 115) u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩⟩,⟨⟨Z353,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3495,Z353⟩,⟨(R u79 Z811 79),(R u37 Z1972 37),(R Z3908 u107 107),(R u79 Z811 79)⟩,⟨(R u21 Z1077 21),(R (R Z2429 u107 107) u127 127),(R Z4089 u115 115),(R u21 Z1077 21)⟩,⟨(R u123 (R u91 Z1377 91) 123),Z2823,(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩⟩⟩,⟨⟨⟨Z35,Z1501,(R u57 Z3117 57),Z35⟩,⟨(R u42 (R u12 Z475 12) 42),(R u42 Z1729 42),Z3601,(R u42 (R u12 Z475 12) 42)⟩,⟨Z901,(R u57 Z2076 57),(R Z4012 u124 124),Z901⟩,⟨(R u21 Z1144 21),(R (R Z2562 u58 58) u178 178),Z4135,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u78 Z1538 78),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z103 1)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3742,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R Z957 u27 27),(R Z2299 u173 173),Z4035,(R Z957 u27 27)⟩,⟨Z1219,Z2647,(R Z4157 u124 124),Z1219⟩⟩,⟨⟨Z179,(R u91 Z1584 91),Z3325,Z179⟩,⟨(R u79 Z772 79),(R u37 Z1910 37),Z3817,(R u79 Z772 79)⟩,⟨Z1037,Z2382,Z4071,Z1037⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 (R u21 Z2719 21) 37),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z401,Z1655,Z3503,Z401⟩,⟨(R u78 Z818 78),Z2011,Z3916,(R u78 Z818 78)⟩,⟨(R u21 Z1083 21),Z2444,(R Z4097 u124 124),(R u21 Z1083 21)⟩,⟨(R u91 Z1421 91),(R u120 Z2903 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1447,(R u120 Z2909 120),(R u1 Z5 1)⟩,⟨(R u1 Z417 1),(R u37 (R u1 Z1672 1) 37),Z3521,(R u1 Z417 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2045 120),Z3988,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1107 85),(R Z2483 u108 108),(R Z4102 u127 127),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1515,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z63 65)⟩,⟨(R u12 Z516 12),(R u36 Z1771 36),Z3613,(R u12 Z516 12)⟩,⟨Z920,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z4020,Z920⟩,⟨Z1187,(R (R Z2589 u113 113) u122 122),(R Z4141 u115 115),Z1187⟩⟩,⟨⟨Z141,(R u78 Z1543 78),(R u120 Z3304 120),Z141⟩,⟨(R u78 Z702 78),(R u37 Z1879 37),Z3754,(R u78 Z702 78)⟩,⟨Z989,(R u42 Z2335 42),Z4042,Z989⟩,⟨(R u120 Z1226 120),Z2656,(R Z4165 u124 124),(R u120 Z1226 120)⟩⟩,⟨⟨(R u78 Z288 78),Z1606,Z3427,(R u78 Z288 78)⟩,⟨(R u12 Z794 12),Z1957,Z3854,(R u12 Z794 12)⟩,⟨(R u21 Z1057 21),Z2390,Z4077,(R u21 Z1057 21)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2770,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1458 21),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1698 65) 101),Z3545,(R u65 Z437 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2052,(R Z3997 u107 107),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1129,(R Z2487 u108 108),(R Z4127 u107 107),Z1129⟩⟩,⟨⟨(R u65 Z67 65),Z1527,(R (R Z3206 u122 122) u125 125),(R u65 Z67 65)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1782,Z3666,(R u91 (R u79 Z555 79) 91)⟩,⟨Z927,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4026,Z927⟩,⟨Z1199,Z2606,(R Z4147 u127 127),Z1199⟩⟩,⟨⟨(R u12 Z155 12),Z1553,(R (R Z3313 u124 124) u127 127),(R u12 Z155 12)⟩,⟨(R u78 Z720 78),(R u101 Z1896 101),Z3769,(R u78 Z720 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u42 Z2346 42),(R Z4047 u124 124),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),(R u36 Z2663 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z332,Z1620,Z3475,Z332⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1961 37),Z3901,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1068 85),(R Z2406 u15 15),Z4085,(R u85 Z1068 85)⟩,⟨(R Z1340 u122 122),(R u120 Z2790 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1487 85),(R u57 Z3106 57),(R u65 Z27 65)⟩,⟨(R u42 Z469 42),(R u42 (R u36 Z1726 36) 42),Z3559,(R u42 Z469 42)⟩,⟨Z897,(R u57 (R u42 Z2067 42) 57),Z4006,Z897⟩,⟨(R u21 Z1140 21),Z2547,(R (R Z4132 u107 107) u127 127),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1533,Z3225,(R u1 Z90 1)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u36 Z1822 36),Z3690,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z936,(R u37 Z2284 37),(R Z4031 u124 124),Z936⟩,⟨Z1216,(R (R Z2616 u59 59) u179 179),(R Z4152 u115 115),Z1216⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1579 u15 15) u27 27),Z3321,(R u36 Z160 36)⟩,⟨(R u79 Z764 79),(R u37 Z1906 37),Z3811,(R u79 Z764 79)⟩,⟨Z1020,(R u78 Z2370 78),Z4066,Z1020⟩,⟨Z1288,Z2700,Z1288,Z1288⟩⟩,⟨⟨(R Z376 u136 136),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3496,(R Z376 u136 136)⟩,⟨(R u79 Z812 79),(R u101 Z1986 101),Z3909,(R u79 Z812 79)⟩,⟨(R u21 Z1078 21),Z2435,Z4091,(R u21 Z1078 21)⟩,⟨(R u123 (R u91 Z1385 91) 123),Z2824,(R u123 (R u91 Z1385 91) 123),(R u123 (R u91 Z1385 91) 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1504,(R u57 Z3118 57),(R u1 Z39 1)⟩,⟨(R u42 Z479 42),(R u42 Z1730 42),Z3602,(R u42 Z479 42)⟩,⟨Z903,(R u57 Z2080 57),Z4014,Z903⟩,⟨(R u85 Z1156 85),(R (R Z2563 u58 58) u178 178),Z4136,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1539,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z104 1)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3746,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R Z962 u27 27),(R (R Z2325 u105 105) u125 125),Z4036,(R Z962 u27 27)⟩,⟨Z1220,Z2649,Z4158,Z1220⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u91 (R u79 Z1585 79) 91),Z3326,(R (R Z191 u76 76) u100 100)⟩,⟨(R u79 Z773 79),(R u37 Z1911 37),Z3820,(R u79 Z773 79)⟩,⟨Z1039,Z2383,(R Z4072 u115 115),Z1039⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 (R u21 Z2720 21) 37),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z403,Z1656,Z3505,Z403⟩,⟨(R u78 Z819 78),(R u36 Z2016 36),Z3981,(R u78 Z819 78)⟩,⟨(R u21 Z1085 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4098 u124 124),(R u21 Z1085 21)⟩,⟨(R u91 Z1422 91),(R u120 Z2904 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1449 21),(R u57 Z2923 57),(R u1 Z9 1)⟩,⟨(R u1 Z420 1),(R u37 (R u1 Z1677 1) 37),Z3522,(R u1 Z420 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2046,Z3989,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1108 85),(R Z2484 u108 108),(R Z4124 u107 107),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1518,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z64 65)⟩,⟨(R u12 Z521 12),(R u36 Z1773 36),Z3661,(R u12 Z521 12)⟩,⟨Z923,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z4021,Z923⟩,⟨Z1188,(R (R Z2591 u113 113) u122 122),Z4143,Z1188⟩⟩,⟨⟨(R u12 Z149 12),Z1544,(R u120 Z3305 120),(R u12 Z149 12)⟩,⟨(R u78 Z705 78),(R u37 Z1885 37),Z3755,(R u78 Z705 78)⟩,⟨Z990,(R u42 Z2340 42),(R Z4043 u115 115),Z990⟩,⟨(R u120 Z1227 120),(R u36 Z2657 36),(R (R Z4166 u124 124) u127 127),(R u120 Z1227 120)⟩⟩,⟨⟨(R u78 Z291 78),Z1608,Z3428,(R u78 Z291 78)⟩,⟨(R u12 Z795 12),Z1958,Z3866,(R u12 Z795 12)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2394,(R Z4078 u127 127),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2771,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1464 21),(R u57 Z2927 57),(R u65 Z22 65)⟩,⟨Z459,Z1712,Z3546,Z459⟩,⟨Z883,(R u120 Z2053 120),(R Z3998 u107 107),Z883⟩,⟨(R u21 Z1130 21),(R u57 Z2490 57),(R Z4128 u107 107),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u78 Z1529 78),(R (R Z3207 u122 122) u125 125),(R u65 Z69 65)⟩,⟨(R u12 Z566 12),Z1785,Z3668,(R u12 Z566 12)⟩,⟨Z929,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z4027 u115 115),Z929⟩,⟨(R Z1205 u56 56),Z2607,(R Z4148 u115 115),(R Z1205 u56 56)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1557,Z3317,(R u36 (R u12 Z156 12) 36)⟩,⟨(R u78 Z721 78),(R u101 Z1901 101),Z3773,(R u78 Z721 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2353 u14 14),Z4048,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R u36 Z2667 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1627 u28 28) u160 160),Z3488,(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1969 37),Z3903,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1069 85),(R u79 Z2412 79),Z4086,(R u85 Z1069 85)⟩,⟨(R u91 Z1373 91),(R u120 Z2793 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1496 u89 89) u125 125),(R u57 Z3111 57),(R u65 Z32 65)⟩,⟨(R u12 Z473 12),(R u42 (R u36 Z1727 36) 42),Z3560,(R u12 Z473 12)⟩,⟨Z898,(R u57 (R u42 Z2070 42) 57),Z4008,Z898⟩,⟨(R u21 Z1141 21),Z2548,Z4133,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u78 Z1536 78),Z3226,(R u1 Z92 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u36 Z1825 36),Z3694,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z943,(R u37 Z2287 37),Z4032,Z943⟩,⟨(R u120 Z1217 120),(R (R Z2618 u59 59) u179 179),(R (R Z4153 u115 115) u127 127),(R u120 Z1217 120)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u91 Z1580 91),Z3322,(R u36 (R u12 Z161 12) 36)⟩,⟨(R u79 Z765 79),(R u37 Z1907 37),Z3813,(R u79 Z765 79)⟩,⟨Z1022,(R u78 Z2371 78),(R Z4069 u107 107),Z1022⟩,⟨Z1293,(R u37 (R u21 Z2710 21) 37),Z1293,Z1293⟩⟩,⟨⟨Z382,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3500,Z382⟩,⟨(R u79 Z813 79),(R u101 Z1988 101),Z3913,(R u79 Z813 79)⟩,⟨(R u21 Z1080 21),Z2437,Z4092,(R u21 Z1080 21)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R Z2829 u56 56),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1507,Z3158,(R u1 Z43 1)⟩,⟨(R u78 Z491 78),(R u42 Z1732 42),Z3608,(R u78 Z491 78)⟩,⟨Z904,(R u42 Z2135 42),(R Z4016 u127 127),Z904⟩,⟨(R u85 Z1157 85),(R (R Z2565 u58 58) u178 178),(R Z4138 u124 124),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u78 Z1540 78),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z116 65)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z3747,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u91 Z967 91),Z2329,Z4037,(R u91 Z967 91)⟩,⟨Z1222,(R u36 Z2650 36),Z4159,Z1222⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u79 Z1587 79),Z3327,(R (R Z272 u5 5) u14 14)⟩,⟨(R u79 Z774 79),(R u37 Z1913 37),Z3821,(R u79 Z774 79)⟩,⟨(R u21 Z1044 21),Z2385,Z4073,(R u21 Z1044 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z404,Z1657,Z3506,Z404⟩,⟨Z823,(R u36 Z2022 36),Z3982,Z823⟩,⟨(R u85 Z1103 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4099,(R u85 Z1103 85)⟩,⟨(R u91 Z1425 91),(R u120 Z2906 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1452 21),(R u57 Z2924 57),(R u1 Z11 1)⟩,⟨(R u1 Z421 1),(R u37 (R u1 Z1678 1) 37),Z3524,(R u1 Z421 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 Z2047 120),Z3990,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1111 85),Z2485,(R Z4125 u107 107),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1524 u14 14),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z65 65)⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z1774 36),Z3663,(R (R Z538 u15 15) u27 27)⟩,⟨Z924,Z2188,(R Z4024 u107 107),Z924⟩,⟨Z1193,(R (R Z2592 u113 113) u122 122),(R Z4145 u124 124),Z1193⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u78 Z1545 78),Z3306,(R u36 (R u12 Z150 12) 36)⟩,⟨(R u78 Z718 78),(R u37 (R Z1888 u5 5) 37),Z3756,(R u78 Z718 78)⟩,⟨Z992,(R u42 Z2341 42),Z4044,Z992⟩,⟨(R u120 Z1228 120),(R u36 Z2661 36),(R Z4167 u127 127),(R u120 Z1228 120)⟩⟩,⟨⟨(R Z296 u69 69),Z1609,Z3441,(R Z296 u69 69)⟩,⟨(R u12 Z796 12),(R u37 Z1959 37),Z3868,(R u12 Z796 12)⟩,⟨(R u85 Z1062 85),Z2399,(R Z4083 u107 107),(R u85 Z1062 85)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z2776 u56 56),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1470 u157 157),(R u57 Z2928 57),(R u65 Z23 65)⟩,⟨(R u12 Z462 12),(R u42 (R u36 Z1723 36) 42),Z3555,(R u12 Z462 12)⟩,⟨Z894,(R u120 Z2057 120),Z4000,Z894⟩,⟨(R u21 Z1131 21),Z2511,(R (R Z4130 u107 107) u124 124),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1530,(R (R Z3209 u122 122) u125 125),(R u65 Z70 65)⟩,⟨(R u12 Z567 12),(R u36 Z1819 36),Z3670,(R u12 Z567 12)⟩,⟨Z930,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4028,Z930⟩,⟨(R Z1206 u56 56),Z2613,(R Z4149 u115 115),(R Z1206 u56 56)⟩⟩,⟨⟨(R u12 Z158 12),Z1562,Z3318,(R u12 Z158 12)⟩,⟨(R u78 Z723 78),(R u101 (R Z1904 u69 69) 101),Z3774,(R u78 Z723 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u78 Z2359 78),(R Z4049 u127 127),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1254 57),(R u120 Z2686 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3491,(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1970 37),Z3905,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u79 Z2417 79),Z4087,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u123 (R u91 Z1374 91) 123),Z2806,(R u123 (R u91 Z1374 91) 123),(R u123 (R u91 Z1374 91) 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1500,(R u57 Z3112 57),(R (R u65 Z34 65) u69 69)⟩,⟨(R u42 (R u12 Z474 12) 42),(R u36 Z1728 36),Z3561,(R u42 (R u12 Z474 12) 42)⟩,⟨Z899,(R u57 (R u42 Z2074 42) 57),(R Z4011 u124 124),Z899⟩,⟨(R u21 Z1142 21),Z2560,(R Z4134 u115 115),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1537,Z3231,(R u1 Z102 1)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3696,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z946,(R u37 Z2290 37),(R Z4033 u127 127),Z946⟩,⟨(R u120 Z1218 120),(R (R Z2619 u59 59) u179 179),(R Z4156 u124 124),(R u120 Z1218 120)⟩⟩,⟨⟨Z173,(R u79 Z1582 79),Z3323,Z173⟩,⟨(R u79 Z771 79),(R u37 Z1908 37),Z3816,(R u79 Z771 79)⟩,⟨Z1033,(R u78 Z2375 78),Z4070,Z1033⟩,⟨Z1305,(R u37 (R u21 Z2716 21) 37),Z1305,Z1305⟩⟩,⟨⟨Z400,Z1653,Z3501,Z400⟩,⟨(R u78 Z817 78),Z2009,(R Z3915 u124 124),(R u78 Z817 78)⟩,⟨(R u21 Z1081 21),Z2439,Z4094,(R u21 Z1081 21)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z2830 u56 56),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1511,Z3166,(R u1 Z44 1)⟩,⟨(R u78 Z502 78),(R (R Z1760 u100 100) u106 106),Z3609,(R u78 Z502 78)⟩,⟨Z906,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z4017,Z906⟩,⟨(R u85 Z1167 85),(R (R Z2567 u58 58) u178 178),Z4139,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1541,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z117 65)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1873 37),Z3749,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u91 Z970 91),(R u42 Z2330 42),(R Z4040 u107 107),(R u91 Z970 91)⟩,⟨(R u120 Z1223 120),Z2651,(R Z4160 u127 127),(R u120 Z1223 120)⟩⟩,⟨⟨(R u78 Z284 78),(R u91 (R u79 Z1591 79) 91),Z3328,(R u78 Z284 78)⟩,⟨(R u79 Z775 79),(R u101 Z1937 101),Z3823,(R u79 Z775 79)⟩,⟨(R u21 Z1046 21),Z2387,Z4074,(R u21 Z1046 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 (R u85 Z2742 85) 101),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z405,Z1658,Z3517,Z405⟩,⟨Z830,(R u36 Z2029 36),Z3983,Z830⟩,⟨(R u85 Z1104 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4100,(R u85 Z1104 85)⟩,⟨Z1431,(R u120 Z2907 120),Z1431,Z1431⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
