import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362173526) (lf 155653) (lf 155653)) (lf 792726454291169416) (lf 16040714439) (lf 2089087)) (node (lf 92919001391241) (lf 3691421747) (lf 123709622509769) (lf 3522845)) (node (lf 954862087049461892) (lf 139100906021045) (lf 69825364418639) (lf 3408225)) (node (lf 855771900466610318) (lf 117111478853765) (lf 16980484301) (lf 139648178307096))) (node (node (lf 2483134469) (lf 11879686285) (lf 123709085524113) (lf 141304358969569)) (node (lf 13892722831) (lf 1387137825643986964) (lf 9150593986187843240136) (lf 3375413)) (node (lf 10268893319) (lf 11732696719620923932718) (lf 14967038159) (lf 3375473)) (node (lf 53330676293649) (lf 119310502125765) (lf 131407344681134) (lf 13423149096))) (node (node (lf 1543577607) (lf 11879702671) (lf 14430134419) (lf 3252619)) (node (lf 5570224147) (lf 100617327796375) (lf 68725718605909) (lf 3350935)) (node (lf 10330320810210796666888) (lf 17114325175) (lf 141302345490593) (lf 3441021)) (node (lf 1859747) (lf 1794243) (lf 2056419) (lf 116561118134336))) (node (node (lf 22541129293831) (lf 3288703017) (lf 990910679573102740) (lf 3391763)) (node (lf 46730922074117) (lf 68723839311931) (lf 123709890928845) (lf 3342667)) (node (lf 119859250946194) (lf 9445602264933595480224) (lf 2040009) (lf 123154966773776)) (node (lf 30239321546759) (lf 15906611405) (lf 16980599003) (lf 14228717652)))) (node (node (node (node (lf 1335429) (lf 15033262176) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 8781650092566125265038) (lf 1720444884831944766)) (node (lf 6198790635083801870468) (lf 3691405331) (lf 119311441666201) (lf 3375401)) (node (lf 47830433718291) (lf 139100905971885) (lf 140202833862875) (lf 3514795)) (node (lf 999903581619536014) (lf 14295801989) (lf 1135037413930401964) (lf 1597603))) (node (node (lf 4630814725) (lf 12684992653) (lf 1008921229322158224) (lf 141304224751809)) (node (lf 1187857) (lf 99517816152213) (lf 6376104027) (lf 3506485)) (node (lf 118207768879239) (lf 140200686117051) (lf 53332690051153) (lf 3482023)) (node (lf 12953329809) (lf 14564335817) (lf 202317522370640) (lf 13087703092))) (node (node (lf 4765048839) (lf 16040452263) (lf 1531274456545771540) (lf 3350935)) (node (lf 14161240211) (lf 104465886920854) (lf 68725987057749) (lf 3473729)) (node (lf 1261025489527668744) (lf 1441187619047702576) (lf 9445746397716005191840) (lf 3359103)) (node (lf 10773096719422698307588) (lf 6241787981) (lf 1859763) (lf 139650862661696))) (node (node (lf 9739988966106397196292) (lf 3288670225) (lf 1540278906820018198) (lf 3375385)) (node (lf 5704687637) (lf 35738221977645) (lf 1008927827197329612) (lf 3424597)) (node (lf 6241296397) (lf 581699) (lf 16644636840) (lf 92369177608216)) (node (lf 3691307015) (lf 1695823) (lf 2072701) (lf 1925320)))) (node (node (node (node (lf 1597575) (lf 2031851) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 6510223377) (lf 1153061709118554334)) (node (lf 95117487743109) (lf 12550856883) (lf 123709622493337) (lf 3506473)) (node (lf 47832446984211) (lf 35738356244535) (lf 15101321431) (lf 3424615)) (node (lf 4362346521) (lf 5839052807) (lf 909359) (lf 14362632278))) (node (node (lf 10000375941) (lf 1433647) (lf 6107603027) (lf 1157564759124410560)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 14967087323) (lf 3424567)) (node (lf 118209782145171) (lf 12953575599) (lf 12986944728738600452128) (lf 3391859)) (node (lf 123705863905425) (lf 745549) (lf 202317387923504) (lf 105565330604086))) (node (node (lf 13355786375) (lf 8781505959783715618958) (lf 119311307530389) (lf 3547567)) (node (lf 46730922074131) (lf 8254873627) (lf 8389402717) (lf 3178821)) (node (lf 972865490711134356) (lf 1441187618913386528) (lf 1941701) (lf 3506559)) (node (lf 12148088997) (lf 5167947789) (lf 17181909208) (lf 14228676692))) (node (node (lf 92919001325703) (lf 106114751766697) (lf 999917878962176150) (lf 3490073)) (node (lf 117110136283283) (lf 68723839311917) (lf 1135030266232471756) (lf 3359063)) (node (lf 10478164982626674442252) (lf 1630403) (lf 1007723) (lf 13087473688)) (node (lf 819747502366670982) (lf 6375989319) (lf 1711436585126035516) (lf 117661971955796)))) (node (node (node (node (lf 1089541) (lf 17047683198) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 123709085573265) (lf 1148555359906676926)) (node (lf 9731956871) (lf 29140480991253) (lf 136904298930377) (lf 3244331)) (node (lf 10256777044238822162438) (lf 69823350956079) (lf 140202699612375) (lf 3178861)) (node (lf 6510092321) (lf 118210990497927) (lf 8523735087) (lf 2031779))) (node (node (lf 13221666949) (lf 7449468967) (lf 14430150867) (lf 3162371)) (node (lf 7674638256168252833928) (lf 1396149973036711974) (lf 1810525) (lf 3211583)) (node (lf 118209782145159) (lf 140200551866551) (lf 1585320401323032608) (lf 3219847)) (node (lf 303139) (lf 1679555) (lf 811091) (lf 123157516910646))) (node (node (lf 13355901063) (lf 3288719401) (lf 990910679573217476) (lf 3293453)) (node (lf 1677893637) (lf 9224227824150620029082) (lf 8389369933) (lf 3162443)) (node (lf 1269787) (lf 141300197728417) (lf 196819964149830) (lf 13087408144)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 8389615675) (lf 2031683))) (node (node (lf 110510650499205) (lf 797232803100295312) (lf 123709622509781) (lf 3375389)) (node (lf 117110136283269) (lf 8389107765) (lf 53332690001999) (lf 3539287)) (node (lf 12819112087) (lf 117111747322053) (lf 1941613) (lf 123155503644696)) (node (lf 1333088032240467976) (lf 14966989007) (lf 1153060609606910140) (lf 16644735060))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 13893165199) (lf 69826438225983)) (node (lf 110511187435657) (lf 3959857203) (lf 136904298930391) (lf 3178789)) (node (lf 954862087250813060) (lf 106115557138605) (lf 12913288357932669026382) (lf 3440993)) (node (lf 999887088542466190) (lf 13490495621) (lf 16980484269) (lf 12080930868))) (node (node (lf 4630618117) (lf 15906250925) (lf 1008921229322191048) (lf 141304358969537)) (node (lf 11745222791) (lf 11363464594523139899412) (lf 8265118743802991411352) (lf 3391797)) (node (lf 12282175639) (lf 11732696719070832541742) (lf 17114587351) (lf 3408241)) (node (lf 10805780625) (lf 14564270279) (lf 7449976913) (lf 117659019165736))) (node (node (lf 4764803079) (lf 16040468655) (lf 1744981) (lf 3260675)) (node (lf 82814444134824463330082835) (lf 104465887019174) (lf 6241869909) (lf 3375425)) (node (lf 1261025489527685140) (lf 17114325167) (lf 141302345474209) (lf 3473789)) (node (lf 1351717) (lf 1053962173398220994) (lf 2056403) (lf 123158187999296))) (node (node (lf 22541666164743) (lf 4362477613) (lf 1761367) (lf 3211543)) (node (lf 46732801155093) (lf 4094124085) (lf 139103322218709) (lf 3293521)) (node (lf 6241624091) (lf 1153027620231053472) (lf 2039977) (lf 16644177936)) (node (lf 3691323431) (lf 14832738445) (lf 16980598971) (lf 14362935382)))) (node (node (node (node (lf 1597573) (lf 16644833376) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 1712209) (lf 1720444884026638398)) (node (lf 7379454313395251101828) (lf 12282405043) (lf 136903762043033) (lf 3408169)) (node (lf 30238247673863) (lf 864795044787683500) (lf 15101321435) (lf 3539297)) (node (lf 999903581216882830) (lf 7822338331541218279556) (lf 1957999) (lf 1638435))) (node (node (lf 9463472261) (lf 15906349229) (lf 1008921229187940496) (lf 141304224555201)) (node (lf 44531361882121) (lf 103366241173668) (lf 6376087635) (lf 3522869)) (node (lf 118209782161559) (lf 106115691372719) (lf 53332689952801) (lf 3506545)) (node (lf 15100813457) (lf 119311039013001) (lf 202317522370608) (lf 13423247412))) (node (node (lf 9597689991) (lf 12819226767) (lf 1531270608053633044) (lf 3416479)) (node (lf 1220629) (lf 855784546461073558) (lf 6510321749) (lf 3506497)) (node (lf 119307817394325) (lf 1441187619047702560) (lf 9445746397716005126304) (lf 3383707)) (node (lf 10773132750418740527108) (lf 7315529805) (lf 1728691) (lf 1638467))) (node (node (lf 9740061023700435124228) (lf 4362477585) (lf 1540282755446259734) (lf 3408153)) (node (lf 46732801122309) (lf 4362575925) (lf 1135030266232520916) (lf 3473749)) (node (lf 6241624085) (lf 680003) (lf 893035) (lf 98966247473176)) (node (lf 100616656707719) (lf 5436465223) (lf 1711436586065690716) (lf 2031816)))) (node (node (node (node (lf 1335443) (lf 17046683755) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 12396644407632502292496) (lf 1153061709118554302)) (node (lf 94567664820356) (lf 12282388627) (lf 136903762026697) (lf 3522857)) (node (lf 47832446984199) (lf 69823350956091) (lf 140202833862863) (lf 3457383)) (node (lf 6509830169) (lf 12027664488512300269574) (lf 8523735119) (lf 15033720928))) (node (node (lf 11074117765) (lf 4228259887) (lf 5704933395) (lf 1157564759124213952)) (node (lf 7674638247921714299016) (lf 103366241058964) (lf 14832853147) (lf 3473719)) (node (lf 12282159239) (lf 140200686117039) (lf 1585320401457348640) (lf 3252619)) (node (lf 123708011454617) (lf 745551) (lf 1007715) (lf 13087719478))) (node (node (lf 11208351879) (lf 1450033) (lf 121510330785941) (lf 3383707)) (node (lf 3556941843) (lf 12819341499) (lf 68725718556749) (lf 3227973)) (node (lf 972861642219094152) (lf 106115691421873) (lf 1941669) (lf 3539327)) (node (lf 12148121765) (lf 7315496973) (lf 2056315) (lf 14362894422))) (node (node (lf 110511187370119) (lf 106114751766673) (lf 972895731106496662) (lf 3522841)) (node (lf 99516071190661) (lf 8389140541) (lf 1826911) (lf 3424599)) (node (lf 10478164998020239933460) (lf 1728707) (lf 1941739) (lf 13423018008)) (node (lf 1384489) (lf 7449731143) (lf 141304224522429) (lf 123159530176596)))) (node (node (node (node (lf 872488965) (lf 139654889193596) (lf 872488965) (lf 872488965)) (lf 7315365933) (lf 123709085556937) (lf 141304359002361)) (node (lf 96216999387271) (lf 11363464594523139899412) (lf 123709622395033) (lf 3260715)) (node (lf 10268893331) (lf 69823216705591) (lf 14967070935) (lf 3309933)) (node (lf 35736342700049) (lf 927851487757353094) (lf 69826438094895) (lf 16912769148))) (node (node (lf 13221798021) (lf 7449600047) (lf 14698586323) (lf 3187075)) (node (lf 1204243) (lf 1396149973036711958) (lf 53332555817045) (lf 3244351)) (node (lf 1253401) (lf 17114325179) (lf 123710025212113) (lf 3375485)) (node (lf 1351843) (lf 1794253) (lf 811059) (lf 16644489270))) (node (node (lf 13356032135) (lf 4362477615) (lf 990910679573217428) (lf 3326221)) (node (lf 3556974613) (lf 1548349) (lf 123709890978005) (lf 3195211)) (node (lf 1270064576834265106) (lf 869299194305052832) (lf 196819964149798) (lf 13422952464)) (node (lf 1368103) (lf 14027432077) (lf 8523833435) (lf 2031811))) (node (node (lf 92919001325701) (lf 864788446912512144) (lf 119311441764553) (lf 3391773)) (node (lf 810731505810817156) (lf 8389107757) (lf 69825498701911) (lf 3211615)) (node (lf 12819062935) (lf 13758963909) (lf 8389501005) (lf 15771828248)) (node (lf 1333091880732508168) (lf 16040730831) (lf 1153060609606779068) (lf 138552693194836))))) (node (node (node (node (node (lf 1106053) (lf 16644751446) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 16040845519) (lf 1720444884832075870)) (node (lf 110512261177481) (lf 3557187603) (lf 123709622509721) (lf 3227941)) (node (lf 1237015) (lf 139101174472885) (lf 12913288357382577635406) (lf 3473761)) (node (lf 999903581619568790) (lf 14295867589) (lf 15906480301) (lf 12215148598))) (node (node (lf 2483200005) (lf 12684992677) (lf 941365585509941392) (lf 141304358772929)) (node (lf 13892706439) (lf 1387141674136010772) (lf 9150593986187708924056) (lf 3424565)) (node (lf 14429659287) (lf 106115691405495) (lf 17114587343) (lf 3441009)) (node (lf 12953329817) (lf 13490512009) (lf 7449976881) (lf 123156577386536))) (node (node (lf 2617434119) (lf 12819226791) (lf 1531274456545771588) (lf 3293443)) (node (lf 10134659219) (lf 104465887019158) (lf 8389369947) (lf 3408193)) (node (lf 1261021641035644936) (lf 1581121) (lf 9445746397716005191888) (lf 3506557)) (node (lf 29140078370853) (lf 1679437) (lf 2056371) (lf 16644571200))) (node (node (lf 22541666164741) (lf 35737416572945) (lf 1540282755446358086) (lf 3277079)) (node (lf 3556941829) (lf 68723570860085) (lf 139103322218701) (lf 3375445)) (node (lf 4093911061) (lf 1153027620096835744) (lf 1646761) (lf 139647641436176)) (node (lf 2751782919) (lf 15906480269) (lf 17114816731) (lf 15034024032)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 6510223439) (lf 14093884496544365527102)) (node (lf 1155085) (lf 12550840499) (lf 123709622493385) (lf 3424553)) (node (lf 47830433718279) (lf 1135012671898730668) (lf 123710025162959) (lf 3359079)) (node (lf 1318945) (lf 1630279) (lf 1040495) (lf 1638563))) (node (node (lf 10000343173) (lf 15906218125) (lf 1728595) (lf 141303956119745)) (node (lf 82209907429036952849055752) (lf 103366241173652) (lf 6376087579) (lf 3359031)) (node (lf 12282159251) (lf 12953575607) (lf 53332555735073) (lf 3539313)) (node (lf 15101075617) (lf 14564270217) (lf 1657385143260282928) (lf 117659824472116))) (node (node (lf 10134560903) (lf 16040583343) (lf 12544200348022960848916) (lf 3449251)) (node (lf 1677893651) (lf 4228341787) (lf 68725987057741) (lf 3522881)) (node (lf 720660063086346376) (lf 11806208975238779502624) (lf 9445746397715736690848) (lf 3408255)) (node (lf 99517413531813) (lf 5436448781) (lf 137454121795762) (lf 1638595))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 12617996332616565440534) (lf 3424537)) (node (lf 99516071190675) (lf 68723839311925) (lf 1135030266232520908) (lf 3490133)) (node (lf 6241624077) (lf 811075) (lf 909419) (lf 100065759117336)) (node (lf 819750800968704162) (lf 6376005711) (lf 1711436586065690684) (lf 16913072252)))) (node (node (node (node (lf 1597587) (lf 17047576702) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 123709085573321) (lf 1153061709118423230)) (node (lf 112161729937549) (lf 12550824083) (lf 119311307448473) (lf 3162411)) (node (lf 10256632912558071889926) (lf 35738356211759) (lf 15101321423) (lf 3506535)) (node (lf 4362346513) (lf 118211393167559) (lf 8523735087) (lf 1925283))) (node (node (lf 13221601413) (lf 7449485359) (lf 6107619411) (lf 1157564758855778496)) (node (lf 7674638256168252850316) (lf 1499191) (lf 14698569883) (lf 3506487)) (node (lf 14429642887) (lf 17114341567) (lf 12986944728738600452128) (lf 3449251)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 1007699) (lf 13423263798))) (node (node (lf 13355835527) (lf 35737416622121) (lf 121510599237781) (lf 3178761)) (node (lf 5704425491) (lf 12685107355) (lf 6241820749) (lf 3342661)) (node (lf 972865490711134344) (lf 106115557105825) (lf 1613989) (lf 83572547584016)) (node (lf 11611185285) (lf 14027432133) (lf 8523849851) (lf 15033172035))) (node (node (lf 110512261111943) (lf 106114751733905) (lf 999917878962077846) (lf 3244315)) (node (lf 117108257235077) (lf 4094074925) (lf 53332690034775) (lf 3473751)) (node (lf 10478164998020239884300) (lf 1613893) (lf 1958123) (lf 116558433779736)) (node (lf 26940786663433) (lf 7449862223) (lf 139104127525053) (lf 14227955796)))) (node (node (node (lf 2483101701) (lf 11879686309) (lf 114912724066449) (lf 141304359002337)) (node (lf 113809185431687) (lf 1387141674136125476) (lf 136904298930329) (lf 3309867)) (node (lf 100615582834835) (lf 69823216672815) (lf 17114587355) (lf 3342701)) (node (lf 53328528744465) (lf 963880284776317062) (lf 140203773255855) (lf 17046986878))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 14295916691) (lf 3195139)) (node (lf 1543675923) (lf 1396146124410372118) (lf 68725987057755) (lf 3277119)) (node (lf 18143619768341) (lf 12819292335) (lf 141302345490649) (lf 3391869)) (node (lf 1368227) (lf 1695939) (lf 679987) (lf 139650191573046))) (node (node (lf 7305658333200028598407) (lf 35737416605737) (lf 972894631594852500) (lf 3457297)) (node (lf 5704458261) (lf 35738222026805) (lf 139103322218715) (lf 3244363)) (node (lf 12550627475) (lf 1153027620231151792) (lf 196819158614054) (lf 116557896908816)) (node (lf 30239724216359) (lf 14832738501) (lf 8523833403) (lf 17046683715))) (node (node (lf 110511187370117) (lf 864788446778294416) (lf 136903762043093) (lf 3440925)) (node (lf 954846693886673028) (lf 106115557187765) (lf 69825498701903) (lf 3318163)) (node (lf 12819030159) (lf 112713432342661) (lf 8389500973) (lf 16644243480)) (node (lf 1333091880732491784) (lf 14027448463) (lf 1139548160517701820) (lf 139652204838996))))) (node (node (node (node (node (lf 1204357) (lf 139652339056726) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 16040714383) (lf 1720444884832075838)) (node (lf 110512261243017) (lf 3959873587) (lf 136903762043081) (lf 3309861)) (node (lf 30238247673875) (lf 139101174472877) (lf 123710025195735) (lf 3490145)) (node (lf 999903581619568782) (lf 13758931077) (lf 139104127393965) (lf 12886237248))) (node (node (lf 4630683653) (lf 11611185293) (lf 1008921229322190992) (lf 141304224751841)) (node (lf 927837190414786694) (lf 103915996995749) (lf 1794139) (lf 3473717)) (node (lf 100615582834823) (lf 12953575611) (lf 1843297) (lf 3457393)) (node (lf 15100813465) (lf 13490495625) (lf 7315529777) (lf 16644374568))) (node (node (lf 4764917767) (lf 11745419407) (lf 12544200348022960848916) (lf 3326211)) (node (lf 10403094675) (lf 100617260679318) (lf 53332555767885) (lf 3440961)) (node (lf 1261025489527685128) (lf 35738356260897) (lf 8302034753247350751392) (lf 3539325)) (node (lf 29139809902597) (lf 5436448837) (lf 1859795) (lf 138551351017536))) (node (node (lf 22541666230281) (lf 4362477609) (lf 1540282755446358038) (lf 3326231)) (node (lf 5704425477) (lf 8389107771) (lf 139103053717709) (lf 3391829)) (node (lf 4093812749) (lf 565315) (lf 16711753897) (lf 10939990040)) (node (lf 3691372583) (lf 8707854109071898083468) (lf 17114816699) (lf 1638507)))) (node (node (node (node (lf 1335431) (lf 2031723) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 6510223437) (lf 141304358756543)) (node (lf 9887797121270329483268) (lf 12148170899) (lf 136904298930389) (lf 3457321)) (node (lf 47832447000599) (lf 1564735) (lf 140202833862871) (lf 3408231)) (node (lf 2214797329) (lf 5839118407) (lf 909391) (lf 14228414548))) (node (node (lf 11074084997) (lf 8707709976289488437388) (lf 5839167571) (lf 1157564759124410592)) (node (lf 6493974569610265067656) (lf 99517749035156) (lf 8255135771) (lf 3408183)) (node (lf 14429642899) (lf 140200686117047) (lf 1585320401457348688) (lf 3359091)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 202317522141232) (lf 16644472884))) (node (node (lf 11208302727) (lf 16040452239) (lf 1531274456545656852) (lf 3514795)) (node (lf 29138736029715) (lf 8254906427) (lf 6510321741) (lf 3547567)) (node (lf 7969714099905612644488) (lf 1441187619047604256) (lf 9445746396616225063072) (lf 3441023)) (node (lf 99517145063557) (lf 6241755205) (lf 17249018073) (lf 14227767363))) (node (node (lf 110510650499207) (lf 106114751783057) (lf 999917878962176198) (lf 3473689)) (node (lf 117108257235091) (lf 4362575917) (lf 1135028616763703500) (lf 3539285)) (node (lf 10478020867438598586380) (lf 1614019) (lf 876643) (lf 105563317338136)) (node (lf 783718705347707014) (lf 7449747535) (lf 1711436586065559612) (lf 17047289982)))) (node (node (node (node (lf 873787397950718084) (lf 16913465468) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 114912858284177) (lf 1153061708313116862)) (node (lf 112161729912964) (lf 1482805) (lf 136903762026649) (lf 3195179)) (node (lf 10256777027746147745798) (lf 69823350956087) (lf 17114603743) (lf 3539303)) (node (lf 6509830161) (lf 113812943986823) (lf 8523735119) (lf 2031651))) (node (node (lf 11074183301) (lf 4228243495) (lf 5839151123) (lf 1157563659344150720)) (node (lf 7674638256168252850312) (lf 34638307680279) (lf 9224371956933029675162) (lf 3522871)) (node (lf 14429905047) (lf 12819325111) (lf 1585320401457250336) (lf 3187075)) (node (lf 1008911880453030032) (lf 1695949) (lf 1007667) (lf 116560447045686))) (node (node (lf 11208417415) (lf 26941189333009) (lf 121510330671253) (lf 3244301)) (node (lf 46732801122323) (lf 12819325083) (lf 8389369941) (lf 3342663)) (node (lf 972865490711117960) (lf 141300197728433) (lf 129757540286628) (lf 10939924496)) (node (lf 12148056197) (lf 14832771277) (lf 8389615707) (lf 15033983072))) (node (node (lf 84122371432581) (lf 864788446912544936) (lf 999917328870719638) (lf 3277083)) (node (lf 117110136316053) (lf 68723570810925) (lf 69825498701915) (lf 3490135)) (node (lf 10805797015) (lf 1459208065340948484) (lf 2056427) (lf 117657945423896)) (node (lf 1333091880732508196) (lf 14027448519) (lf 1153060609606910172) (lf 15772319828)))) (node (node (node (lf 4630585349) (lf 12685025453) (lf 123709085556881) (lf 141304359002305)) (node (lf 11745239183) (lf 1387141674136125460) (lf 136903761928345) (lf 3326251)) (node (lf 118207768879251) (lf 11732417495893935570990) (lf 140202699579599) (lf 3285391)) (node (lf 53330676293657) (lf 963883583311200390) (lf 139654017663150) (lf 105564391079976))) (node (node (lf 1105927) (lf 12819243183) (lf 14698602707) (lf 3227907)) (node (lf 1812127763) (lf 1396149973036613654) (lf 6510321755) (lf 3309887)) (node (lf 18143619768329) (lf 140200551833775) (lf 123710025179297) (lf 3416479)) (node (lf 1466531) (lf 1794255) (lf 1666398938913718322) (lf 13423345728))) (node (node (lf 1122313) (lf 26941055115281) (lf 990909030104334484) (lf 3522833)) (node (lf 29138736029701) (lf 4362575931) (lf 139103053766869) (lf 3293515)) (node (lf 14698373275) (lf 1153027620231151776) (lf 196819963920422) (lf 117657408552976)) (node (lf 3154452519) (lf 13758931085) (lf 17114833147) (lf 17047249022))) (node (node (lf 110512261111941) (lf 1466419) (lf 119311441764505) (lf 3490077)) (node (lf 954862087250813074) (lf 139101174472891) (lf 69825364451415) (lf 3375457)) (node (lf 14966841495) (lf 14295834821) (lf 13429788191944845393964) (lf 138548666662936)) (node (lf 11342766217) (lf 14966972615) (lf 1153060608667254972) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11921d4c3a90845 0x1c0a211c38f09f2 0x207633687038e6a 0x38c26481430a66) (w 0x208614582c4903f 0x83a411c42f08cd 0x11aa194c3290666 0x209633486530de2)) (q (w 0x38c14f4827828e 0x11ba415c2811053 0x1d2c378482d8a3e 0x20c63a586ac905f) (w 0x50c15d88338cd2 0x1cf241ac0e30502 0x20e638088378e7e 0x81418e81dd0571))) (q (q (w 0x190434186990392 0xc31c863f0c76 0x20f608781429077 0x2ca41fc58d0c0d) (w 0x2761e18097013a 0x19a2420c5c30c21 0x21162338843905e 0x1ad430485b70575)) (q (w 0x1bdc326864f0e9e 0x16f423348478de6 0x17dc2e1845a9093 0x21362ef85f69097) (w 0x11c2427c42f0891 0x1d2c3a44851824a 0x5a42ac73b10a7 0x11d242bc11b0242)))) (q (q (q (w 0x117242cc50d072a 0x1c8a42dc0f90702 0x21762d485eb106e 0xbac42fc0db053d) (w 0xa440b048618b7a 0x186c42648638526 0xc9c198820e90cb 0x21a60d2815490cf)) (q (w 0x21ae24b849f0fc1 0x21ac3f584950ff1 0x1dcc249877490d7 0x1f92436c86b0efa) (w 0x1faa437c49f093a 0x21c6437880b0936 0x1df43b984990ef1 0x1cfc33d487390e2))) (q (q (w 0x17ea43ac7010cf7 0x116a43bc5df0c3e 0x1d2c372487981ee 0x6b43e2487b8de2) (w 0x1cd433e487d9016 0xa6c0ba887f8d4a 0x220639f86c48537 0x1f1e311861b0f8d)) (q (w 0x1f1c40d86290f91 0x220e39c86da8f8f 0x17ea442c3350301 0xc1443b48878bbe) (w 0x222e3a586fe9113 0x1cbc2df488d8e92 0x18942a4472f8ca6 0x224639a86a4911f))))) (q (q (q (q (w 0x1f12449c39900b9 0x1f1c40b88190c3e 0x1c4c39486f48f8f 0x225e41886a0912b) (w 0xb1244cc3410591 0x1cfc373489b8682 0x1df244fc701113b 0x228e3b988a18ac2)) (q (w 0x1bc2452c89b0f01 0x222e23286f19116 0x1b2c453c7090e0d 0x1a8a455c5371153) (w 0xb440ad48ad9102 0x22943b642d1895e 0x1f2444d87b0895f 0x22be39a86e8914b))) (q (q (w 0x22c60ba844d0cfa 0x1812459c51108e1 0x69444248b58b6a 0x22de1bc8458910b) (w 0x17e2223c42f088d 0xe6423a48b98bbe 0x22f618b86089177 0x221a45fc74b0d85)) (q (w 0x198c08a48c18c3a 0x230e41886c28cc7 0x83a462c34f0572 0x127c3d748c784e2) (w 0xde423048c98f56 0x232e35682b886f3 0x1eaa466c2810541 0x1c82467c7e101ee)))) (q (q (q (w 0x3dc3fc48d18e96 0x193c33f48d38f5e 0x235639f87228cff 0xed434e86fd0dbd) (w 0xa3c15648d7840a 0xe6400b48d981e2 0x237618285fa91b7 0x237e0d2833506c5)) (q (w 0x1a7e10286490d3d 0x83a470c43908b5 0x148c42848e38bc6 0x239614582ac90a3) (w 0x83a333c6490ccd 0x1cfc35148e7843a 0x1e643ed801691d3 0x23ae38486a88fb7))) (q (q (w 0x23be15088ed8dda 0x23c6244849f1009 0x23c43f5848b0fc5 0x23d61cc847291e7) (w 0x1d2219cc339041d 0x23de1a788bf917e 0x1dfa47cc7090dd9 0xdc446d477f8992)) (q (w 0x23ee2bc85fe91b7 0x11d247ec5170311 0x1d2c38648ff8a22 0x240e2ed86089203) (w 0x12da482c5cb058d 0x6940a644b78bc2 0x1aa433f816e920f 0x16f42254909854a)))))) (q (q (q (q (q (w 0x1a7634e82049217 0x1532460c4e31181 0x1d22486c1a70a2e 0x22fc41f474991a2) (w 0x243e268817491a3 0x215e3e8878f10ad 0x6f40df82c70f09 0x244e461834a9223)) (q (w 0xa7c48ac8910e81 0x36c26882f90bde 0x245648a85ee922f 0x117248cc4d10bdd) (w 0x20c0a7491b86fe 0x24760cb8534829f 0xae248fc08302a9 0x188c3fe4921862e))) (q (q (w 0x244c15c49238f82 0x220439e4913862e 0x1a2a493c34b124b 0x1b1a494c6a30e7e) (w 0xa72495c68d0e6a 0x24b617c84d1122a 0x1bca497c5bd053d 0x11943a786f38e6a)) (q (w 0x24ce2ef86109263 0x1ac63a787350d61 0x18fa49ac6090572 0xc34c89378e66) (w 0x24ee184820e9273 0x1c9449ec7350d19 0xc06180893a927f 0xed400189370db9)))) (q (q (q (w 0x24ee01481f8926f 0x17ba4a0c8a70a6d 0x17ba4a1c64b0e7a 0x251e29c89459072) (w 0xaf24a4c1610315 0xaba356c6530d5a 0x13ec232494b8516 0x194e32988ca929b)) (q (w 0xae2462c3171189 0x74c15548cb8502 0x191e3248646929f 0xab419b8225041d) (w 0x19261458821055e 0x25463a888a70a5d 0x1bda4a9c32d0589 0x255e35a89558e12))) (q (q (w 0x256631d86d106ed 0x232a4adc3b50db2 0x3a4224495d862e 0x17542f7495f8996) (w 0x20e641c853892c3 0x258e29988a90695 0x14ca445c88b0a65 0x1d042f54965913e)) (q (w 0x259e22486e90c9a 0x17ba4b4c42f08c9 0x22b41a5496b924e 0x14ca4b7c29f12db) (w 0x1bc42994971928a 0x25d62f3820e92e7 0xbb41a889250bd9 0x255e4ab82bc92ef))))) (q (q (q (q (w 0x19aa4bcc57d0bd9 0x16942f6497b906e 0x19ce328867292fb 0x14da4bfc2811225) (w 0x22bc3a049818822 0x17bc2da84489307 0x193c3a086ed130b 0x193e35286a90c9a)) (q (w 0x18fe320863f0005 0x16f432686e90891 0x193c2f7829f0e82 0x193643d894c8c83) (w 0xd72352c42f0892 0x1902374c245047a 0xaaa376c0e305da 0x1c0c34649878516))) (q (q (w 0x1a4e32886928d1b 0xae435bc6510d6d 0xd6c18786068e07 0x23322d2c2530b4a) (w 0x194435548cd81c6 0x24e649c82048d57 0xa7a4c4c1d3130d 0x262e2db864f8c9e)) (q (w 0x1bb637682ed01c6 0xae234cc6990409 0xc3c30c498d8b76 0x1b741da498f8572) (w 0x264617e820e8dbb 0x17ba4c9c9250be1 0x1b9c39e84450b6a 0x1ca439349958c96)))) (q (q (q (w 0x16c44cbc7050e4f 0x1cfc33549998a72 0x1944396499b8d46 0xab2328c6cd0b62) (w 0x894156499d806e 0x2686208875a933f 0x18224d1c6c7069d 0x20cc0a346098b6e)) (q (w 0x22743354833857e 0x18ec31c8002934b 0x269e196835a8c77 0x26a632586e70891) (w 0x19bc347c7290d1d 0xc4ac86389357 0x20f442184688c73 0x26b62178959821e))) (q (q (w 0x14ca4d7c4cb0a65 0x255c23449b18326 0x15de2bb89749367 0x25d622489a50285) (w 0x26d62f2851d0c31 0x19b24dbc10b028d 0x26e6363866d8e6a 0x25cc4a649bb8286)) (q (w 0x177c30949bd89f6 0x2706217894c937f 0x22061a888810dcd 0xaf24e1c30f057d) (w 0x10e423849c58502 0x272637f8532938f 0x51a4e5c4ed08bd 0x25aa4e6c3511372))))))) (q (q (q (q (q (q (w 0x27224e7c5d5062e 0x18624e4c19309a2 0x37c0a449d18682 0xa7c2db85ee93a7) (w 0x192c351873d13ab 0x19c4475829e8c97 0x11ac37885368d47 0x23ae1c484608e7b)) (q (w 0x18624ebc37f08b1 0x1aa44ea49d98676 0x1dc05849db8e8a 0xbe4074864e93bb) (w 0x277e06381828c9f 0x1bea4b6c96d0539 0x141628283b51106 0x29a2f3c5e713b1))) (q (q (w 0x1b2c1a840a7848e 0x1c1e29c87070e12 0x2642441c26506a1 0x89418649918606) (w 0x27860eb82ae93b3 0xc36103820d0619 0x278e30287490b55 0xafa44bc897053d)) (q (w 0x151a4f2c34f1186 0xfdc2a349e78a22 0x24fe49f81fa93d3 0x11724ddc9bb06a1) (w 0x6441a849eb8872 0x135c32749ed85e6 0x27be09182c48c9f 0x213c4c1c9830bdd)))) (q (q (q (w 0x27c617c80e909ae 0x18324f9c9ab0291 0x15624fac5590b66 0x27e623489f78b72) (w 0xd8c1af826f1321 0x37426b884e93f7 0x17e42a982aa93fb 0xd94139832893ff)) (q (w 0x120c2e84a0186be 0x171410e82aa9407 0x1122502c2230bf2 0x281e26b89839306) (w 0x27c05b4a098baa 0x28362c686049417 0x16ba507c4d70891 0x284630287498e92))) (q (q (w 0x1742509c7350e9d 0x87c13c4a15891e 0x285e1b1835f0486 0x261a50cc62d1405) (w 0x11ba4cec28b133a 0x1f6a50dc43f0a0e 0x8741594a1d8262 0x21ec224421d86ca)) (q (w 0x19c3ad487b9046 0x157c3848714943f 0x145c30a46f78dee 0x288e44a84689443) (w 0x4144524a258abe 0x289e06e8a08914b 0xb1a514c5610f69 0x1f6a515c05900b6))))) (q (q (q (q (w 0xab44c380c5006e 0x16e42ae4a2d8516 0x16ac39a8724945f 0x9140f747258e22) (w 0x172c48282c51463 0xc7427f88d69467 0xfb41e5857d0636 0x16bc2d586070c0a)) (q (w 0x1d2c39a87210e9e 0x78c2af870d0e22 0x156a1f6c58d0baa 0x13c0aa470d8e4a) (w 0xb145158a308e4b 0x1d2e0958473058e 0x3cc0ab802f055d 0x163437b84649463))) (q (q (w 0x28d62d985588def 0x1fb251bc4d70bdd 0x142c0b04a398ac2 0x15843c64a3b8302) (w 0x139420d854e947b 0x29062b087aa947f 0x1c42521c5610fdd 0x17545084a139426)) (q (w 0x1c4e39487129423 0x2442522c5110a99 0x1d2e3a58a478256 0x542524c55508b9) (w 0x2762525c155005a 0x276615782ad05a6 0x219c526c23d06c5 0x219a527c3031322)))) (q (q (q (w 0x29461af836504e6 0x219c137809f04a1 0x29441818991149e 0x28be5178468949f) (w 0xb0a529c325041d 0x11e44e34a55865e 0xb401782b294af 0x239e11f88e694b3)) (q (w 0x117252dc0cb141d 0xd5c5054a5d81ee 0x297e2e482aa9417 0x2972530c5c9055d) (w 0xf642a74a638872 0x191e323800294cb 0x299e1958a4d0585 0xb0a19cc33f0671))) (q (q (w 0xcfc3098a698492 0x9141634a6b8bbe 0x182a536c28b1042 0x16341a68a6f917e) (w 0x178c536820e869b 0x16ac46a86e694e3 0x23564cf82ae8dcf 0xb224cfc2670699)) (q (w 0x16aa539c1db061e 0x162c30c4a758b1a 0x29e607989e094ef 0xb22366c6cf0d99) (w 0xce44104a7b847a 0x1926536864894fb 0x102253fc32f1041 0x29ac18044098142)))))) (q (q (q (q (q (w 0x18b42e84a818516 0x28262178a089507 0x219c1b14a8581ba 0x1407e4a87835a) (w 0x15c1614a89801a 0x2a36509860a9517 0x291a388c7350e21 0x138c22d4735856a)) (q (w 0x2a3e1218576948f 0x2a4618382ff041d 0x2a4e5488243137d 0x29ee1958a7b06c5) (w 0x54243dc42f10f5 0x15442fb4a958246 0x2a6617987ec952f 0x226a54dc57b12b5))) (q (q (w 0x2a7e1458a9d8246 0x17dc550c5c10aad 0x83c19d86149547 0x14c0534aa58aee) (w 0x7c60de81f0814f 0xe7a0f6c1bd03d9 0x15d42d0439f86e2 0x15d62ba859e8b43)) (q (w 0xe2a1cdc3710735 0x120442c438b86de 0x7be0de81ee8b3f 0x16221cec3710739) (w 0x6ec0ec45738ae6 0x162623f8a6283b3 0x15fa42cc1bb11cd 0xd9c1bb457f8ad6)))) (q (q (q (w 0xe4e1b4839286ef 0x72a0e4c1b90391 0xc2450241cb8372 0x229608788a491cf) (w 0x2a4a502c1a914a1 0x15ac54d4a5186ae 0x293e0d48a4e94c7 0x2723a5c2b50e95)) (q (w 0x6e441d409d8022 0x191632280028373 0xa31ec63d0005 0x198406140038c86) (w 0x190e34a82048187 0x812330c6970409 0x1b641da42058d36 0x1a5e36d83b48d2b))) (q (q (w 0xed234dc6df0769 0x1cc42df43b58dc2 0x30e39f80c28b7f 0x19722dfc73f0b7d) (w 0x1c24338465d8e52 0x1a0636786808ce3 0x190a32fc6cf0cbd 0x1cdc34a46438e6e)) (q (w 0x18f639c863c8d2b 0x1a5a330c7390cc1 0x1ccc34246978e72 0x1b3e39986d28d0b) (w 0x812001c71f0005 0x1bf432c42058e3e 0x1b4e37e86e28cb3 0x1a6a322c6fd0c89))))) (q (q (q (q (w 0x1b0432d469b8dfa 0xef61de80168cb7 0x5a1b9c373002d 0xdc400b436f86de) (w 0xee61dc801686e3 0x5a1e0c3c1002d 0x1f4400b46c18f9a 0x1b6e3ef80168db3)) (q (w 0x5a36fc7d3002d 0x1dc400b46e18f66 0x1bf63eb80168dc7 0x5a384c7a9002d) (w 0x541e140178eb2 0x1c7e3c483c2802b 0xf0a005c00b0785 0x1e5438f40118022))) (q (q (w 0x1b063c686c08787 0x1b6a36cc78f0db1 0x1e4436f46db8f3a 0x1b863c286e08dbf) (w 0x1bf2371c7670dc5 0x1e0c38446fd8f26 0x5e3ab80168e13 0x298a1a9c35314a1)) (q (w 0x1404e471f86ce 0x10f41c08372813b 0x1ca6271845b08c2 0x1cc614282831271) (w 0x1cce152829f038e 0x2c00880150fb5 0x4741b747379022 0x192c3624739824e)))) (q (q (q (w 0xbac26b83510e7f 0x4743ed475781d2 0x1adc15d4759824e 0x1dc619c82c48ecf) (w 0xdba3c2c1cf055d 0x1e262308879087a 0x2a3a3cac8471045 0xccc1b147a9843e)) (q (w 0x294a199ca9106a6 0xd941af826f04e6 0x1ece195836286a7 0x1f361a98a9104de) (w 0x2ba199c33306bd 0xaaa3e8c23f0496 0x10c449b47d3806e 0x242c14f47d78866))) (q (q (w 0x238a3efc8e9113a 0x20ee2ff85fb0446 0x1742320c98b0c81 0x79449c487988fa) (w 0x177c30a48e383be 0x9cc137820e926f 0x24e6083863e84e7 0xed2481c4f71205)) (q (w 0x5224c5c40d081e 0x180c29b4a5181b2 0x99c1a846038b5e 0x298e339872c94a7) (w 0x2a3e03c806f0fb5 0x1e6440882730ec5 0x1c2c39686029527 0x46400186648c07)))))))) (q (q (q (q (q (q (q (w 0x1a6c38d857e8233 0x240c44685328e37 0x254a481c4bb09ee 0x2a9e1458a9b826e) (w 0x13dc2994aa98f76 0x1ef2556c4bb1557 0x1cda557c32d066a 0x2640c44ab18a32)) (q (w 0x2ad619a89369567 0x2aaa55bc61f0a46 0xf7c04b4aab897e 0x2aee0f1855c9573) (w 0x17ea55ec397075d 0xe5441643e187c2 0x22de27388b6957f 0x1cda560c0f908b5))) (q (q (w 0x1912561c5210a36 0x78415e4ac5819a 0x2c00886da958f 0x187c49b4ac9902a) (w 0x2b3620785389597 0x2ad249cc10b1271 0x4d445d4ab58c3e 0x2b462648538959f)) (q (w 0x14e2569c5710bd5 0x4d447a4ad58b4e 0x2b5e290847491eb 0xb9c56cc5d90bdd) (w 0x4bc09a87da95b7 0x287609c8a1c95bb 0x8d611982350c15 0x2b7e143831b0571)))) (q (q (q (w 0x2b8621c847b08e1 0x2b4a571c341126d 0x84c2f84ad38ad6 0x2b961708ad88427) (w 0x2b9e03280e10291 0x2ba61f883f50ab1 0x261a575c30511c9 0x33431f4aed860a)) (q (w 0xfbc3024aef8dba 0xdba578c4fd0a6e 0x18c4db4af38076 0x3440608448936f) (w 0x84e10a82128183 0x2bd6337868f03f5 0x2bde0a489ab03f9 0x2bca578c5b315e1))) (q (q (w 0x4dc1654af38376 0xe34279847495f3 0x2bf62ee860695f7 0x2bfe22e83dd09d9) (w 0x1a72580c01506e1 0x1b7a581c25504ba 0x200c00a800b0022 0xc8e35e83229007)) (q (w 0x1af61a7892b03f5 0x11c2495c5c10c31 0x4e42394a1d943a 0x10c42224b058732) (w 0x29be537834e960f 0x11d2584c3350c2d 0x2c360828b0b871a 0x2582587c3bf09d9))))) (q (q (q (q (w 0x17544b84927924e 0x1344179896a9623 0x13f427b869a92d7 0x13f427b86dc9627) (w 0x205400a8ac8962b 0x10e423e845a902b 0x2c5e29187ee9593 0x226a454c8a90a65)) (q (w 0x186c45c4b19826e 0x26ae4d581469637 0x186c49b4b1d83f6 0x27ec1268990963f) (w 0x28160d48a05149e 0x14ca527c4c90a65 0x6ec1554b2189a2 0x17141574b23837e))) (q (q (w 0x52440e8536964b 0x1fa4502875a964f 0xe645804b298f1a 0x20c415d4b01872a) (w 0x3c41b84b2b8d86 0x2cbe4cb8534965b 0x10e442d4b318b62 0x15f44c9835090b7)) (q (w 0x19b44d1499385e2 0x2cce361834e9347 0x117259ac1e313c9 0x227c2244b3781e2) (w 0xab259dc5331673 0x9342d047d38fa6 0x2cfe49b8933167b 0x14ca1f0c3e11635)))) (q (q (q (w 0x23441a74b41914e 0x223430248d18baa 0xa2c58c488d8a66 0x2ba657485369633) (w 0x2d0e18a81e70571 0x2ba41f783eb0ab1 0x2dc01580b487d7 0x2ba628c846e87df)) (q (w 0x17425a2c4010735 0xeec2754b478916 0xac04b44eb89e2 0x26ba015c0b5016e) (w 0x10542a644f18332 0x21725a4c515135f 0x174242ec58d0baa 0x18842e84b4b8c4e))) (q (q (w 0xc41f18096969b 0x2d3e05880b70442 0x2d4603e80f302ad 0x189419483030439) (w 0x2d4e24e8b4a843b 0x22a5aac4e308c1 0x2d5e0aa8101001a 0xcca111c22304f1)) (q (w 0x88c2ff4333865e 0xb540b0422386ca 0x2d66028839a85ab 0x2d6e23884730a1a) (w 0x2d7624281251165 0x17425afc49d1699 0x13c0a94b618c46 0x1bc42334b63858e)))))) (q (q (q (q (q (w 0x4ac23846f18a66 0x2d9e2c185f896cb 0x26fa199c61f0665 0x1dc0ab4b698c3e) (w 0x2db631485d096d7 0x2dbe095890508e5 0xe6a5b8c07306e5 0x11cc5b9c47107fe)) (q (w 0x5525bbc44116eb 0x1b40d18b798242 0x2df62c6860a96f7 0x2dfe2d789970a71) (w 0x1b45c0c12902a9 0x54402681569707 0x25c42da86f0970b 0x20e641c85f0970f))) (q (q (w 0x2da5c4c1d30565 0x17e25c5c09f0816 0x9345344b8d8aa6 0x2e3e07c89e094d3) (w 0x11825c8c43908e5 0x2a2c4104b9386fe 0x9242d04a8b8516 0x2e5e02b81ee972b)) (q (w 0x1b7243cc62910f1 0x22542ae4b998d0a 0x2e6e1db84e8912b 0x15da5cec43908b1) (w 0xce430b861514d2 0x253e181894e973f 0x2e860d4827306b5 0x18525d1c15902e5)))) (q (q (q (w 0x12344eb4ba58c46 0x2e9e2468b9293af 0x27e6417890113f1 0x1f325d4c4e30bfd) (w 0x4e45c847cd836a 0x2eb621a86f09757 0xd425d7c4bd09ea 0x1122109c2f10426)) (q (w 0x11a2255c4a90956 0xa0414f4bb1821e 0x116401c845a9767 0x1acc389855c8073) (w 0x2ede19a8ba4976b 0xacc156828f15e5 0x2ee606d814295e7 0x26b25ddc19f0285))) (q (q (w 0x132c22749ad81ba 0xc5c4234bbd81ba 0x25f4303484789f6 0x1b143a6873b0692) (w 0xa0417685bf0e5e 0xc5c2ea836d06d6 0x13c627d84f086db 0xaca2dfc8ed053d)) (q (w 0x102c2a3497d83a2 0x27a628689e8977f 0xa7a5e0c383075d 0x6940a84bc381d2) (w 0xdac074844a978b 0x145c30b4bc786ce 0x177c18385f89793 0x1a140e44bcb8b06))))) (q (q (q (q (w 0x1d9e3b386f8979b 0xd7a5e7c6cd06a1 0xffc2394bd1834a 0x11f42384bd388e2) (w 0x53e0d1814e97ab 0x1562459c4831165 0xf7422e4bd78b16 0x2bfc22d43dd88b6)) (q (w 0x2f6628f8bd495ff 0xd3a5edcb2b0695 0x175445e4bdd84ca 0x2f86270846097bf) (w 0x2f8e237805908e1 0x11da5f2c43908fa 0x15445aa4be7826a 0x2cf430a484b9096))) (q (q (w 0x1adc4904b3d8c22 0x13ec5ef4be98e2e 0x2fb6065829e97d7 0x22de21c847b116d) (w 0xd6a5f7c19d1301 0xbe414f4bf190ce 0x2fd62e18be297e7 0xd2a532ca650bfd)) (q (w 0x14445674bf78322 0x2fee090814c97f3 0x2e4a5f9c28117e5 0x8b42b94b9381ee) (w 0x2ffe21e891a97fb 0x237225bc507096d 0x16fc2254c018c56 0x300e474829e8b7f)))) (q (q (q (w 0x30161fc83fb0c2d 0x1164603c5c30bed 0x151a604c3d507b2 0xbc44bc4c0b834e) (w 0x3036115857292f3 0x1f2a607c43f17c5 0x99c2d74c118ac2 0x30561fc83ae9827)) (q (w 0x305e094847500e6 0x2e4a608cc110fb1 0x11fc4704b93892a 0xdfc5ce48e181ee) (w 0x10fc28d8470973b 0x306e21f84709833 0x2ffa60ec293058d 0x1cc0aa4c1f81de))) (q (q (w 0x2d8a611c1271843 0x99c5e74b63824e 0x30962c68a6e979f 0x1742613c3410595) (w 0x125c2e84c298c36 0x30b62e582c49857 0x2132617c4e308b1 0xaba618c4e30c3a)) (q (w 0x69c0a84c3381ee 0x13c0288b6e986b 0x74407682ae96df 0x30e60438154986f) (w 0xb62113c22703b1 0x7444a54c3b82ba 0x30fe03c83ae987b 0xaf2620c0e31079))))))) (q (q (q (q (q (q (w 0x5436c4c439092 0x1fde3fb80110016 0x31160e8828d0555 0x231a4e0c38f1381) (w 0xc7446b48c784da 0x105c2044c478636 0x31262ea888c8813 0x13244ca4c4b8992)) (q (w 0x4400a86e2932b 0x277a3bdc77b0016 0x10fc25b49df818a 0xb5c0b044b789ba) (w 0x105420d801085af 0x313e19c89be989b 0x17dc11582d3041d 0xb4100422b8bf6))) (q (q (w 0x1cc414f4c51806e 0x2ba621f8ae88e63 0x246216bc2d70305 0x128248cc5d505f2) (w 0x314e0a681510106 0x3156095848508e9 0x7222c2c5850aad 0x19143428113158e)) (q (w 0x1682342c69d0d32 0x25c2127c24f080e 0x1e2a62bc4d105e6 0x102c059478b8ac2) (w 0x1576511855c8167 0x11ca511c6710291 0x1e2c3cb4c598256 0x1e5e07c87848f17)))) (q (q (q (w 0x2bb242dc47b10b5 0x4dc23b4c5b83a2 0x22d645a846698bb 0x55262fc0670291) (w 0x16342ad4b6f96de 0x318e2e582ae98c3 0x246a4abc95708cd 0x3182632c43908f6)) (q (w 0x2a342ad4c618e26 0x1ac63588606951b 0x319e30c85c308ed 0x2832634c4831699) (w 0x1812635c5d509f6 0x2fc2636c5d509f6 0xbf46224bf1834a 0x31be0c78148988b))) (q (q (w 0x1a22638c37f08bd 0x21c2504c738d5a 0x2b3263ac151029a 0xfe42a74acd898e) (w 0x2da61978b6898ef 0x190263cc7470bdd 0x1ec0ab46418992 0x29962728a6498f7)) (q (w 0x31f621c8479148d 0x2f525fec3e517f9 0x12045fc4bd58872 0x2f2e30f8bca97f3) (w 0x307a5cec47b1739 0x10e45ec4c1f892a 0x30261eb8c0897b3 0x2dda394c48d0e51))))) (q (q (q (q (w 0x177c1f04b77801a 0x1e2607b878887c3 0x25aa38dc56b0e35 0x18ac3e6496b8332) (w 0x2c3e1db8b0e8f9b 0x9f24c9c2631325 0x10a213dc27b040e 0x40a13ec42b076e)) (q (w 0x30da07fc0ff000e 0x186c1f04103851e 0x1e9c042876287c3 0x1e9c03a87da810b) (w 0x12ec26383b48853 0x1e2c06c8ac48857 0x30de50f8772958b 0x24ca31cc78b0c71))) (q (q (w 0x43c43d4c7f8c3a 0x20c44178c429903 0x50c42188229907 0x16dc2de89829087) (w 0x26364c6855a9307 0x140a642c10908cd 0x2cb2281c6970df6 0x10fc23b469781f2)) (q (w 0xed426084448df7 0x2cb63c586470c72 0xa2608882890579 0x72a643c2110395) (w 0x3cc5b54c898d06 0x47c076815096d7 0x12440d981569917 0x155c5fe803c991b)))) (q (q (q (w 0xacc53083050712 0x323e07b807b039e 0xee41e0836f1395 0x6fc2e581211397) (w 0x3dc08181d1055e 0x241a648c305191e 0x6fc2e589cb00e2 0x3dc08181d1055e)) (q (w 0x25f46488305191e 0x31dc2a4497d81ee 0x31de19a8a209397 0x16a42d782150e35) (w 0x2cae5958348842b 0xaec15c8045022d 0x15c02d8474822f 0x1340288474991f))) (q (q (w 0x1d263a4860a9923 0x181261fc381187d 0x235a2edc5db09fe 0x18163c584ff0a02) (w 0x2b8a414c2831051 0x160c2fb4c938c3a 0xfb63c583ec992b 0x238a399c78b0e65)) (q (w 0x1e2c31d48e38f16 0xe3c580028c77 0x1f5a31ec78b0c79 0x1e2c32347d78f16) (w 0x18fe3c5863e8c8f 0x1a72322c78b0c89 0x1e2c34f469d8f16 0x1a663c586988d3f)))))) (q (q (q (q (q (w 0x1982321c78b0c85 0x1e2c10246618f16 0x4663c58118840b 0x2c0a46bc78b11ad) (w 0x1e2c5774b038f16 0x24e63c5893895df 0x1cc2623c78b188d 0x1e2c34247318f16)) (q (w 0x1df423f88048d0b 0x11f424b87768f17 0x122c3ba478b8f16 0x1b3c1bb4c978fe2) (w 0x325e3c58c968d9f 0x1faa64cc0810401 0x18ec32a4c9b8aca 0x1a1a64fc06b193b))) (q (q (w 0x328e0e48ca18c8a 0x2cea652c4831695 0x182a653c4f50976 0x43c4214ca989f6) (w 0x32b632383b49957 0xd2c1a883111605 0x2c860cc8b20995f 0xaf4658c5bb0ab5)) (q (w 0x32d635b8cb39202 0x166418e86b11195 0x4c4238459983ce 0x12142a746b18882) (w 0x16dc3274cb78366 0x12d40b049f193e2 0x324444940c98192 0xb1225ac129191e)))) (q (q (q (w 0x271a449c5cb0256 0xe6c23a49c78256 0xa7c0128ca29973 0x18f43314ca3853a) (w 0x81c106830a8cc7 0x81610283229977 0xc8e27c84f50db9 0x23a426b80e913a9)) (q (w 0xce430c49d5906e 0x32fe1168094997b 0x1182660c2eb1785 0xe0407a8cc3892a) (w 0x118401683ae998b 0x3e422f4cc78702 0xa0408782ba9993 0x2bcc2e58a5c9997))) (q (q (w 0x333607b8b85055a 0x333e0aa80c502ad 0x20fa668c1e31195 0x19cc0a24cd38baa) (w 0x2c2e585855e99ab 0xb0a66bc57d11ad 0x2e5c1624cd983de 0xa2c66c4b978586)) (q (w 0x3d46464cd99516 0x320e0878c82991b 0x2d7266dc06703f5 0x15c3924b5d8872) (w 0x2fb62de8bec8e4b 0x337627184390071 0xd2266fc90508e1 0x327403448ad915a))))) (q (q (q (q (w 0xe440898a2e80d3 0x32760cf834e945f 0x11d2510c3411441 0x35c3314ce1824a) (w 0x339602d839a99c7 0x328a673c59111ad 0x334414f82bb017a 0x25744bc81e90502)) (q (w 0x1aac35b85d505da 0x334c3a688370ea6 0x22a41a84ca3862e 0x24c64988a0c9153) (w 0xd223f4c5610fd1 0xe6a45fccd3117e 0x4dc5704ce980aa 0x33b614382b899d7))) (q (q (w 0x2bf2677c9390285 0x12044f34cf18626 0x33ce210854693cf 0x262a67ac2670691) (w 0x33de2998537097a 0x33e6084810d0c8d 0x15fa67dc1e3057d 0x17545064cfd8796)) (q (w 0x26c626889b099ff 0x1a72680c13714ad 0x20fa681c3190626 0x71c0dc4a35946a) (w 0x341e0ed855e9a0b 0x2834684c5b30ab5 0x44c31f4d0b8b1a 0x28be0f48a2e9a1b)))) (q (q (q (w 0x8de11b823b0ab5 0x199211dc0f502a5 0x30e208bc1170006 0x6845ee46658912) (w 0x1fa63f4881097bb 0xd22408c5171925 0x187449b416582ca 0x12a62548b069873)) (q (w 0x7e2583c06703f9 0x321c0fd40498092 0x7c31c4c8783f2 0xfc400f895a9927) (w 0x208c2558469028a 0x10bc224844b079e 0x18261a386089a1f 0x34463da88110fdd))) (q (q (w 0x324c0f1893b0c71 0xc1431583649277 0x199c00081149927 0xf3c608842b12b6) (w 0xcbc16241158976 0x342c5398b7c8ccf 0x29c63f48a7094e7 0x1cba689c28b058d)) (q (w 0x1a622b7c5710ade 0xba4152425784ae 0x3ac6714571838a 0x3044331472f9822) (w 0xcb41af4ce3808e 0x345e2ca860a9a2b 0x346614081c50371 0x17268dc5830aad))))))))) (q (q (q (q (q (q (q (q (w 0xcbc3c34d1d8132 0x1e1e3f489bf189e 0x18e212bc25f04ad 0x97e224844b079e) (w 0x12268fcae30f69 0x1040fc40498086 0x1260248469008a 0x155c113c033044d)) (q (w 0x34861978aca88d3 0xa1414188e30ab5 0xbd415242858b76 0x78c15e4d23838a) (w 0x349e19786149a4b 0x140a694c1e30abd 0x8741af4503879e 0x16c210ec7e90366))) (q (q (w 0x1fa41944d2b84ce 0x83e3f4820e8653 0x219a04ec7e90139 0x1fa432448678fd2) (w 0x26463f489908c93 0xce242cc7e910b1 0x1fa454343398fd2 0x2a463f48a90950f)) (q (w 0x2a92180c7e90601 0x1fa45404aa58fd2 0x29f63f48a7c9503 0x1dc24fdc7e913f5) (w 0x1fa400547718fd2 0xd4e3f483528017 0x20ea500c7e91401 0x1fa4139483b8fd2)))) (q (q (q (w 0x463f4801084e7 0x281200ac7e90029 0x1fa41994a058fd2 0x2c063f48b008667) (w 0x2e825cfc7e9173d 0x1fa43e64ba18fd2 0x8ae3f4822a8f9b 0x231a627c7e9189d)) (q (w 0x1fa462648c78fd2 0x2fc63f48bf0989b 0x95a3f4c7e91979 0x18fc03481f515be) (w 0x65c29c41f59822 0x72e10c81ca84af 0x6b43bc421983ee 0x48c4a94adf834a))) (q (q (w 0x77c0fb49538516 0x34b618a869c997b 0xd94697c3030651 0xca41af4d3186c6) (w 0x34c413682711322 0x34ce06e87789a63 0x1daa69ac0dd0f01 0x16aa3b5c0dd01d2)) (q (w 0x231c1b14d378e4e 0x34ee62288c69a73 0xc944634d3d9926 0x1eca69fc36506be) (w 0x34fc17f8a91118e 0x34fe1a1820e8f67 0x48405282d70311 0x22e62c188b8814b))))) (q (q (q (q (w 0x1a7214ec5b70539 0x17ba6a0c2dd05d2 0x6ec157429d853a 0x179c69f42af837e) (w 0xefc4a445e78c32 0x33ca6a1c24f0b42 0xcdc1074cf38936 0x41443d433d867a)) (q (w 0x351e014825e9a8b 0xb126a4c44b0542 0x229608288a5155e 0x83a6a3cd470549) (w 0x16442d74d4b864a 0x6ec576879a9a9b 0x18ac0d687b28f37 0x2fee0388bfa9a9f))) (q (q (w 0x2f441b2827110cd 0x352e1958d4a84e3 0x308a69ecb231a79 0x4cc37e4d518936) (w 0x3843234d53825a 0xd9c4ad4d5581a2 0x85620582149aaf 0x88a6acca9106bd)) (q (w 0x85c0e442239522 0x30d60918c34842f 0x1e0e0dd894b0f05 0x356e099812d0fb5) (w 0x29f26aec0dd0ef9 0x132c59c4d5f8eb2 0x281a59cc42f09e2 0x326a503c5d505e6)))) (q (q (q (w 0xc044ec4d618ac6 0x186c4434d63855a 0x1c4c3a88d0a910f 0x1f6a6b2c6f512aa) (w 0x20f26b3c11b0242 0x2696217844b134a 0x1cda44ac8951761 0x6444ba4d698a2a)) (q (w 0x1f6a6b5c77d1aba 0x147439b4d6d80e2 0x35c628e81609adf 0x211e27d88471045) (w 0x227433889551a1d 0x206235ac6af0d6a 0x46c3704ab5956a 0xed451786469ae7))) (q (q (w 0x18fc1914d758846 0x335666a86f89aef 0x35d26bcc9a31079 0x1cf26bac82f1202) (w 0x1cf627c840d071e 0x156a6bdc4c912e9 0x335a6bec59103ce 0x7c2254cd78af6)) (q (w 0x360612d834e9aff 0x28922cec59d0c31 0x1d444fa4a258722 0x119437a89550e26) (w 0x165e1c785010b2e 0x1f6a4fac49d1505 0x144c39b4d8381da 0x14946b745138a12)))))) (q (q (q (q (q (w 0x1f0c2518b609adf 0x160c4334d85901a 0xed26c3c5f906be 0x1ad46654d8999f2) (w 0x93c30c4d8b821e 0x212414f4d8d8312 0x19c447c8d0e9093 0x343e35086a9105e)) (q (w 0xaec35788e91981 0x35ce0908d729b1f 0x2ce2515ca2b06e1 0x23b46604d9181d2) (w 0x235a6c9c28112be 0x259a6cac4d30982 0x10bc2ea8c6d0b46 0x214c380852f0992))) (q (q (w 0x10bc22486e5113a 0x14e22d1c4fb0992 0x29ca6cbc19d0822 0x1bd44aa87130ea2) (w 0x132c0c9896492ab 0x21545f5496592be 0x227c2974beb92c2 0x179463b489f8892)) (q (w 0x15341eb8c050e6e 0xcd428b81ad0a92 0x366e08789749b33 0x32b61c8838f1959) (w 0x35226cec4110b5d 0xd226a4c8e9113a 0xa046c74d9f8ca2 0x1d9e3b388229b1f)))) (q (q (q (w 0x1f1c31584fb1015 0x340a6d0c5e90f8a 0x2b346bb4da38c8a 0x369e21789649b4b) (w 0x36a626e84e50e6d 0x15245a484dd0e6d 0x36ae3f58873147e 0x36b60f483911365)) (q (w 0x202c3f58873147d 0x2d2428587369b5f 0x34b61888d2c9b63 0xc1c17f88671a71) (w 0x363a69cc1a504e2 0x69c6d54d8f862e 0x32526d5c80b0efa 0x9ac1a64db38bbe))) (q (q (w 0x36ac6d78db0869b 0x1df40d387eb10e6 0x351c3ef4dab9016 0xd4436288e9113a) (w 0x13ec57188189a8f 0x1aac4154daf89e6 0x208c3b383470df2 0x43c14080e31956)) (q (w 0x33044cd8c40868f 0x20aa3b3c2810322 0xc54474869f05d2 0x25d4335842b0622) (w 0x67c5dd84f9106a 0x132c0c989748857 0x310624e854c906b 0x50a6d8c1910285))))) (q (q (q (q (w 0x4341c889f90cd2 0x16a44cb85369b6b 0x3044217842a932f 0xd1e087834701c6) (w 0x1122215c5610f41 0x1aa449d88f9098e 0xa04217829f0b7e 0x34660e38d188b7f)) (q (w 0xb6c1ae825303ee 0x3344187831b0b7e 0x44c6a486af0d16 0x78c140842f0222) (w 0x10ac0f1895701d2 0xa04608842f09f6 0xc6c1088d048b7f 0x17c66881fb03f2))) (q (q (w 0x35240aa86af0d16 0x4140888113034a 0x34160f18281085e 0x112c00083cf12b5) (w 0x13fc44e8d490892 0x26cc4ab86af071e 0x228c6828dad057a 0x21cc1408c11085e)) (q (w 0x44c6d6400183c6 0x10ac07480009a0b 0x1122000c5630b7e 0x21cc2e845bf91de) (w 0x7d447c8d7e91df 0xa840fb81f90d52 0x1a2c668831b1a32 0xa046088d490d5e)))) (q (q (q (w 0x58c22441f583c6 0x23a444e80c3053e 0x10bc08882890d5e 0x78c07481f50502) (w 0xa04000879f1a0a 0x29ca000c563085e 0x24044298467020a 0x29ec6ac40c3905e)) (q (w 0x1b940618a2882c7 0x427d842f12be 0x44398b6c8003 0x174424f87be8003) (w 0xca2000c0010ede 0x15843b9479f9796 0xefc2588b3c9797 0xf8443b84e989d2))) (q (q (w 0x90c46f4d598bbe 0xc1c54883290c26 0x1e343f785df1ab2 0x110c5b68b53093e) (w 0x24da000c0011146 0x177c3098d59880a 0x36b62b087be9aff 0x17145c640018002)) (q (w 0xc145c6c2b3055a 0x219a6dbcb6d1192 0x36e61af836511ce 0x23240a5878d060a) (w 0x228c5b68db7093e 0xa344ff40018002 0x2c8c473820f0bc6 0xf8427485fa8297))))))) (q (q (q (q (q (q (w 0x46d643e18bbe 0x43148dac8003 0x13a60ce8c5e8003 0x23260ce8981103a) (w 0x1744473c5610945 0x4ec23184431303 0x27fe29386290002 0x208a591c0e31b15)) (q (w 0x1ad46924cd599aa 0x3496071810f0502 0x287e50f878d0f99 0x30442b08d250f69) (w 0xbfc1394d8b8856 0xcb40d4835306c6 0xcb40d6816286a7 0x36de08281638f1a))) (q (q (w 0x643604dbb99aa 0x58c1bb812d0266 0x11241e786950da2 0x19ac44e8bc70896) (w 0x38c50f842f028a 0x36ec6db84ff0a02 0x110c2b084a3143e 0x1744071813b08c6)) (q (w 0x1e820a2c6291b16 0x17440a287a50932 0x128c5b641458c52 0xd7c198814a82c7) (w 0x1eac18281ad1926 0x118c221856102c6 0x27fc0a286290276 0xb220a2c0010ac6)))) (q (q (q (w 0x348c399414b8492 0x43437786ab02c7 0x158463b8d848d2b 0x118c2218a430bbe) (w 0x51431480010276 0x2a92000cdad13fe 0x24dc1a183011172 0x18c2068aee828b)) (q (w 0x51c29b8acd155a 0x1bfc37c867301c2 0x1e9627d8823105e 0x445cc5610fcd) (w 0x27fe0d685488003 0x287e3b4849f0f41 0x255a0ecc22503b1 0x3452112c11303c2))) (q (q (w 0x132c6a24aa5834a 0xc143cc8db8955b 0x48c53d4aef834a 0xa3c03987da98ef) (w 0xacc156814d03ae 0x351654883609927 0x24d26c2c7531a15 0x361c27d830f0ba6)) (q (w 0x1df40d28dab06be 0x2f4249ac2810f32 0x78c49a88190f3e 0x35843d387990efa) (w 0x1eec552877c926b 0x2bbc3be4935926a 0x24d600089350f5e 0x255c08880e903e9))))) (q (q (q (q (w 0x10bc0f18281044a 0x8964078d610f4e 0x1cbc22481150895 0x27044a684670722) (w 0x1df4407812312aa 0x10bc3dd80c30dca 0x456315880b044a 0x89648088531a15)) (q (w 0x111c297840f1275 0x89434486e50dfe 0x44464980cb0996 0x25342338391020a) (w 0x10bc0f181a51aca 0x17f2223cd610f4e 0x2645388553169e 0x65c205876303a6))) (q (q (w 0x14cc2978073031a 0x1bfc3ac87db0996 0x2bb406180f301da 0x1ebc22387bb15d6) (w 0x1df4608842f022a 0x18ac40587eb0f32 0x17a449a87c71b42 0x257c6d541158002)) (q (w 0xa0414f86a911f2 0x1a844188288888f 0xa04682829f03ea 0x31da0fac42f03c6) (w 0x7d43dd872f834a 0x35843d380e90efa 0x10bc22341f5901e 0x2ab4164444781d2)))) (q (q (q (w 0x13cc0d982491016 0x1eec69083330f0e 0x7d440c8329088e 0x2a443be830705b6) (w 0xc143d780e90f32 0x2e2a0fac001022a 0x1c043b1852f0106 0x257c59d889d032e)) (q (w 0xd5c1ac880b0996 0x3a40fa862b1b42 0x1e643f587af1522 0xc14000842f0efa) (w 0x19cc2744115822a 0x6a44af87630dde 0x7d6071842f10fa 0xc3c591832d0f75))) (q (q (w 0x1f6440781f506be 0x111e09d8d5c8667 0x1e9a3c3c4fb0f29 0x369c3d749358aca) (w 0x18ac4058da1022a 0x2e843b1493b8002 0x1e543d2830f033a 0xab43dd828d021e)) (q (w 0x1f6440780cb15d6 0x43c3c3419d8f32 0x2e844d3830f0f76 0x1d8c0d487991526) (w 0xab40ae80fc8f0f 0xc9c14682d90fa6 0x110c46487870bc6 0x6760ce87878276)))))) (q (q (q (q (q (w 0x408a83330f5d 0x9bc2ba84088667 0x63c4fc8763071a 0x11244ba87370dca) (w 0x10bc25c84dd09ca 0x1bd42dd8c608aeb 0x43c217882312ae 0x1c323d2c1e3022a)) (q (w 0xd84129857511f6 0xafc15e830f0b76 0x21f46ae858d0d6a 0x1e9427984fb1016) (w 0x45409d810f03c6 0x180400087d9101e 0x1e1c43e835e86c3 0x2bb43cc81d31a96))) (q (q (w 0x408a813b1aba 0x36bc43e8d148aeb 0x41b087bb0aea 0x29ac66c43618666) (w 0x32022bac28b065e 0x1eec44484b9088e 0x1b92223c1f30aea 0x1ad622486ef196a)) (q (w 0x357435a858b1611 0x4ec217844709e6 0x78c08788890972 0x20640f985750f76) (w 0x454000833306c2 0x24ec199c001126a 0x24d21b0c0010fd6 0x1f1c08a8361033a)))) (q (q (q (w 0x18ac4058da10bd2 0x67600087eb0666 0x10bc41a869512bd 0xd860828a7a8667) (w 0x343c0b181e51449 0x7d41b0858d085e 0x2a441188d250f76 0xc1406e87af0f32)) (q (w 0x45440787d905b6 0x20620fac001033a 0xccc40581f51022 0x1f644078d250f76) (w 0x1ebc08a80dd05b6 0x6745488231060a 0x326a0fac0010f32 0x40fa87a70002))) (q (q (w 0x36844b2880a83eb 0xc143d781f50c56 0x454000842f033a 0x2c00886c0822b) (w 0x85c415419d802a 0x266c15241f5919a 0xcce6b087a6842f 0x600081150f89)) (q (w 0x456071819f1675 0xb2a1b0cd930f69 0xcec69f44478246 0x15d62b887328677) (w 0x214c27d86091675 0x182621784490dca 0x1bbc35582a50b7e 0x278a2dfc42f0892))))) (q (q (q (q (w 0x17fc2fd85790ba6 0x16844df46958b1a 0x2c412082768e1b 0x48c0aa40b98172) (w 0xfa411888d68f0f 0x178c2c18815041e 0xb742fd85ff0bc2 0x204c6a382db05d2)) (q (w 0x1b123cec79d0fba 0x351c1a883670fbe 0x177c2fd82db0f4b 0x10bc08681090f3a) (w 0xb6c2c089bb0002 0x1fbc2ef85fb0bee 0x45425c84c70ac2 0x10bc000819f194e))) (q (q (w 0x1c045738da48f3b 0x227408681090ce6 0x10bc22489750dde 0x1fbc1a38d1e8fbf) (w 0x1e7427985610fce 0x26fa1a3c00104ce 0xd0444c8525172a 0x1dcc1b0812315c6)) (q (w 0x10bc1a385610fde 0x1d9c00043478002 0x158468887e486c3 0x2d4c3b9436186c2) (w 0xd843cec5610fca 0x4243d24347868e 0xd8621789bb021a 0x290a3d2ccf90285)))) (q (q (q (w 0x6721a3c3470c36 0xd1a40ac51d0a4a 0x340a1a3c42b01d2 0x19345e348238d36) (w 0x198a326c42f06d2 0x11c35b856f1a32 0x182437786e5038e 0x11242df86a510f6)) (q (w 0xb6c16e85fb0972 0x193400084fb085e 0x15be2c68d36808f 0xd8425c82db0d29) (w 0x13ec217819f022a 0x11a08ac00104ce 0x1d341a488bd0ba6 0x44c0888d490d8a))) (q (q (w 0x10bc1408317108e 0x11e326800109f6 0x131c25d840d0e35 0x15c42248c130b56) (w 0x30c35086e50e42 0x45402387b50b1a 0x19342b087a104ce 0x42f4842f09f6)) (q (w 0xd3c5738da2808f 0x45633986cd04ce 0x12ee086806319a9 0xd82263c2eb0001) (w 0x99c26383618322 0xe4437b45bf8002 0x16fc3ce460983ca 0x3a42158347008e)))))))) (q (q (q (q (q (q (q (w 0x1d3429689a8808f 0x16345be874914de 0x3644000452d84ce 0x19362b087e48b7f) (w 0x16ac331c3cb0e35 0x16fc32646959826 0x29041a380470c4e 0xd1e0318146808f)) (q (w 0x1c32352c6ab0ae1 0xb4c18546f79afe 0x198e3318c128617 0x1aac39385710d29) (w 0x1a5613386ef0dd6 0x367a386c2811981 0x1d2634d871b1a06 0x16bc3a486a50e59))) (q (q (w 0x96c6a046a584ce 0xbac0cc88808e93 0x1ebc3d3826712be 0x20d6023842f0002) (w 0x1eea423c58f19cd 0x46d588110ece 0x1ebc41a880b0c3a 0xd423b3c0471032)) (q (w 0xa9241ac1a11156 0x131c3d74881915a 0xd843be4899808e 0x1ebc3d3800104ce) (w 0x1a521b0c899008e 0x214c23285db071e 0x22662c686e5105e 0x165c44081c712b5)))) (q (q (q (w 0xebc04187628b2f 0xd441c6840b032a 0x1c9c36284651826 0x1a8435388e9105e) (w 0x130c2cb83190aea 0x112c2248375079e 0x17a421786091132 0x1fac13387d9101e)) (q (w 0x1a921bac58d0002 0x11241e784b9177e 0x13fc34a81a70896 0x131c1ba84f30a02) (w 0x202c2c6836110e2 0x203c2f4842f0b7e 0x1d9c3d787a70fb2 0x1ebc0748001008e))) (q (q (w 0xd455c4361808e 0xf3e1f28cbe86eb 0x1e5a261c5190df5 0x11fc4e344c78516) (w 0x165e1458a788aeb 0x35ca2dfc47919b9 0x122425a46098246 0x6c60d88cf2896b)) (q (w 0x18e21b5c36b0fad 0x3044034436786ce 0x18e6157864880d3 0x87234ac4d71305) (w 0x34052421d8c4a 0x9c60d28270814b 0x32b2352c56b19ad 0x18946cc436986d2))))) (q (q (q (q (w 0x15b62b688468df7 0x22923b3c435194d 0xabc6b14797856a 0x211e1b58b2c8faf) (w 0x34f2440c6271429 0xbe44ea4899860a 0x2961df80a4914b 0x2cea3cbc6010f2d)) (q (w 0x12645a547df8fbe 0x1f7e21787de9157 0x3f419e80c50589 0x261c4ce82ad03a6) (w 0x41453648ad8516 0x22f616d83011376 0x186c5358341172d 0x23260238a430516))) (q (q (w 0x7ec566801d1ae9 0x1a4c380828903ee 0x1bbc372889d0d6e 0x78c21784490ece) (w 0x213e265884e8ecf 0x19a449b88311385 0x64441e8cab09e6 0x186c000810f03c6)) (q (w 0x10bc59d48fb9452 0x10ac47d8bca926f 0x2d02464c8c91486 0xd440a286cb09e6) (w 0xf8416d82670332 0x127c50f878d0996 0x4ec5af8c2910e2 0x186c00084431192)))) (q (q (q (w 0x13c21f0c0471486 0x10bc27d80c30dfe 0x64445e48c98002 0x1e4c456c267115a) (w 0x1e3445647938276 0x110c09d87931156 0x23243ce88c90002 0x33ea3c6c3e1008e)) (q (w 0x64441e86691062 0x45148317021e 0x1e760d38b488f27 0x14b621784fb0a59) (w 0x2a343a985bb0e05 0x23ba381c58d16fa 0x43c983170a5a 0x1e4e1f0878d1452))) (q (q (w 0x1e4c313852d0fc9 0x1e3451483170ac2 0x158c21583e10002 0x14b66b0836087c3) (w 0x35a23c6c5c50595 0x2ce440c47938a16 0xf84405800107c2 0x22f60c8877c915b)) (q (w 0x2b9c10d86e704bd 0x1b34339811506a2 0x2bda08ac58d04ce 0x112c12f8029003e) (w 0x42413381150dde 0x203c2178843022b 0x12ec40c80010fb2 0xf843be8c9b0f4e)))))) (q (q (q (q (q (w 0x36d421781148977 0x86c41141158b1a 0x304c2d5834f0796 0x19bc33887270d96) (w 0x163408a81431376 0x12ec27f850104ce 0x203c64d87a70322 0x1df440c80010fb2)) (q (w 0x308c6c1411587c2 0x48c0d38c351496 0x1eec296821b8936 0x1fac08a88ad07c2) (w 0x8fc51d44bb87c2 0x88413b81b1041a 0x26405b8b4f0162 0x108407680f30fb6))) (q (q (w 0x69c24d8083029e 0x1d8c0ca8c24829f 0xc5c3ca8105029e 0x1b9e1a287a704ce) (w 0x12e40118bbf0159 0x112c224825f003e 0x1b14364889d0cba 0x53c3b18195069e)) (q (w 0x10bc08281110226 0x1e9c13383450fb2 0x151a0a7c1a70936 0x12e426a8727042a) (w 0x163415f86b50d66 0x140427f814f03c6 0x1f6421786e709e6 0x1e9c0d3849b062e)))) (q (q (q (w 0x17a408a8565115a 0x206400084bb0a5a 0x4561f087eb07c2 0x202a0a7c10f1b55) (w 0x203c3ef88110996 0x2a7c3be819f0fb2 0x1eec408880b0a5a 0x1e9c00083e1022a)) (q (w 0x18740a7421587c2 0x74034414f9016 0x252212fc1fb03ee 0x74342444b8686) (w 0x7ec0fb831105de 0x1a4c1a783511686 0x14cc38586cd0d6e 0x2f7225dc1e30332))) (q (q (w 0x1a4c12f44ff861e 0x11243b386ef0342 0x97e0f18267085e 0x444089814f0996) (w 0x1f644078215021e 0x41f087a7022a 0x14b6265887a829f 0x1c2c56682ef11ad)) (q (w 0x26ec3398311062a 0x203c0cf8bbb1af2 0x97a35ac2670fb2 0x20bc4808289145e) (w 0x112437786e50d6e 0x1ad426581e3085e 0x203c29684f909ea 0x41f087a70fb2))))) (q (q (q (q (w 0x36aa12fc215029e 0x119c37c86731b62 0x18740a78001085e 0xf8408a825f1016) (w 0x35ac25585028a5b 0x1f64407842f134a 0x6444d683f10276 0x36ac6d8866b113a)) (q (w 0x8540a786010002 0x45412f880b0c3a 0x326a08ac52d07c2 0x19a208ac11507c2) (w 0x71c150414f8d5a 0xe0c39c8154842b 0x17e42e08557074e 0xc946a588590b06))) (q (q (w 0x1bc212fc36506be 0x3743c084fb0996 0x4146998199085e 0x45406587830c92) (w 0xc9602382970002 0x43c44a85bb1365 0x26643498218874f 0x29ba10cc6870e16)) (q (w 0x13ec133858d0332 0x1db43c083e1862e 0x34cc00080dd0ed2 0x1dca192c115064a) (w 0x48c31c450381ba 0xc9408a80470196 0xc5c0f18702808f 0x1e8400084fb0f6a)))) (q (q (q (w 0x5941a743258fde 0x11c19287e482cb 0x357408a40478ac2 0x26f467186f0864b) (w 0x39c06a81990996 0x13ec08a842f056a 0x592296c13b0002 0x258c36682df1606)) (q (w 0x66426586450e16 0x44c27d80e709e2 0x1eec18b8795017a 0x13ec00083250a5a) (w 0x1f643d3880b1032 0x11e08a8047101e 0x2f608a80dd1145 0x258a0a2c61b0289))) (q (q (w 0x99c0cc84bb056e 0x1bc400087e70996 0x10bc26580d50332 0x5142798a290002) (w 0x127c5c682db1502 0x2f46088c29055e 0x186c1b081150196 0x287c6144145808e)) (q (w 0x11c0a280bd0276 0x16720a2c325017b 0x592157c5250686 0x1c2c17786cd1a5a) (w 0x191419185331152 0x357a15bc1990c7e 0x1e64145859711aa 0x2b3420782188687))))))) (q (q (q (q (q (q (w 0x39c13382b70c8a 0x356265819901aa 0x34141c885bb0ab9 0x1eec0f180d50226) (w 0x1f643d381450686 0xd8414b80bd101e 0x454065842f0002 0x21c46144001808e)) (q (w 0x440581151a66 0x22ac2814001808e 0x45a98001022a 0x36aa05ec325008f) (w 0x4ec02380010a4e 0x342441f40d5817a 0x214c2c681e3028b 0xc5c0b286c31202))) (q (q (w 0x1f14133821b0f76 0x187440c87eb0f4e 0xd8400080d50c56 0x358408a8047017a) (w 0x137428585488003 0x2f62e482c4808f 0x50a06ac1330db5 0x262c4a04115908a)) (q (w 0x10dc084811482cb 0x8664128142822b 0x35fa10dc4190a8d 0x196434e42b7865e) (w 0xd0e01b8460864b 0x21f451f87930a91 0x12343e2880b0c56 0xd3a1b0c80b09c6)))) (q (q (q (w 0x12ee681834b0e92 0x13c626e84e50fed 0x14b626f84e70e6d 0x340a11fc23f041d) (w 0xbbc34e455d84c6 0x15741a842df85be 0xbd434e455d8696 0x80c6a0459d85c6)) (q (w 0xa7a101c4bb0aba 0x8441a842838506 0x1dea108c2e9054a 0x541b742e9947e) (w 0xe241c283c30022 0x2b432f870a8977 0xd1e08683468abb 0x2e9a2e0c1331209))) (q (q (w 0x71434245c989c6 0xd2c1898b028bf3 0x10ec25d464986a2 0x304414085f88cb3) (w 0x10d621a84668bf3 0x197e18e81dd1195 0x2c2342c26903f5 0x2ecc3dd46878132)) (q (w 0x1b6e03d8d6c8d6b 0x2b1a04dc09b015d 0x24a415241138226 0x14f40c446e783fa) (w 0xd941228a908a7b 0x10ec22c470386c6 0x266c5d9473989be 0x1a8c0a147498286))))) (q (q (q (q (w 0xa04087819301b6 0x23a441788488ecf 0x36c0a1866b0cd2 0x1dee2e582c28ed3) (w 0x117a3c1c49716d9 0x2c008837301f6 0x160425d83c3002a 0x85e10b814888bf)) (q (w 0x26cc15e85b91769 0x11621d3c3a70b7a 0x43c1d347958b86 0x26a3efc1e3074f) (w 0x6cc4e5409b80da 0x10542a248118922 0x31407d4823891a 0x123420d8544904b))) (q (q (w 0x210e44b8cca907f 0x3bc137809b06dd 0x116c01c8a9106ea 0x10ec39c85fb192a) (w 0x302421287370bc2 0x12440d988110a9e 0x30ba04dc79909c6 0x138c42543758b86)) (q (w 0x2a5c39c4811891e 0x15441ba47398bc2 0xdd62718ba90bf6 0x12ec22f8c07185d) (w 0xf0c1b9455189c6 0xdd62478374908b 0xd3a424c4cf0a71 0xaa12ac31904aa)))) (q (q (q (w 0x20f2015c0b50452 0x43c3da42298326 0x2834167831e9097 0x16d406142cf96fa) (w 0x125422c40c3941a 0x9a4598489586fe 0x17ea44bc5790822 0x34b23cac37f0f2a)) (q (w 0x22b61a8834b04c6 0x532424c40f1091 0x19467c406d80da 0x23be0328a509193) (w 0xd4247dc06513a5 0x155a177c2ef04ba 0x1dc36049298b8e 0x25061bf8cc29277))) (q (q (w 0x14dc29984bf1315 0x25362c685da9293 0xd941b1824b1521 0x9d404081af016e) (w 0xb7c18a8d808497 0x5a4aac69b115a 0x3c0dd81bd1932 0x3432004c0130012)) (q (w 0x187c584400f8222 0x44642489548027 0x30a0dec10f1771 0x4b406a40c390a6) (w 0x2556005837281ab 0x11aa4abc0f90dc5 0x32124adc10d0722 0x9a45834437886e)))))) (q (q (q (q (q (w 0x75c1c4855692c7 0x18c1c8882692cb 0x191c4a44827821a 0x266e20085a09307) (w 0x2696287848108dd 0x8ea4d3cce50591 0x154c58d423b80fa 0x11ba4d4ca81130e)) (q (w 0x30a24d6c43908f2 0x13cc30549b38916 0x26f61648cdf061e 0x116245cc8b9101d) (w 0x4dc16249bf8976 0x10b423b49c1861e 0x271e49784489387 0x25c24e9c0e30285))) (q (q (w 0x64c4eac4d105f2 0x18fc26286dc93c7 0x145410d49f99822 0x11cc290839a8437) (w 0x28961228a4c943f 0x1092517c61d167d 0x275c51dc3bb077e 0x5dc60d4a4d89ba)) (q (w 0x294626e8549096e 0x29363fc843b1499 0x29340008a511009 0x13742a481ab0a8a) (w 0x29342b08a3a949b 0x13742a481ab0a8a 0x29366c787ba9477 0x1732192c325011d)))) (q (q (q (w 0xb2a0e0c1bf0382 0x9cc6a245cd80b6 0x4dc0c48425013e 0xeec1df815f065a) (w 0x152c51d8481096e 0x70428384dd0c56 0x57e0d6843f0bc2 0x299c0a4827f0d45)) (q (w 0xb6c548876b031e 0x17ec3f88c370eee 0x201444088ab16a6 0x1ecc3d187cd0ebe) (w 0x137446e87910f5a 0x6b40af862b0bc2 0x1fe445587e082bf 0x12343f541c18002))) (q (q (w 0x11c0af81c11102 0x1fe20afc62b035a 0x26e315877d0136 0xc140e98d4b06bd) (w 0x123c3f543bb95da 0x17dc22f89cb091a 0x57c1dd81c109c6 0x299c54844b78c56)) (q (w 0x1faa2a5c62b0b8a 0x138c4eb854b06ea 0x12dc0e0862b0b86 0x1e3c44087988383) (w 0x12de1ff8cc686eb 0x7061ba81ad0381 0x9e41bac6e90585 0x18ac0e98d4b06ba))))) (q (q (q (q (w 0x1f34576828b060a 0x11ba2a5c5e90f36 0x280c3fc45e1872a 0x17de0e0862b0fe2) (w 0x16fc50e850d0aa1 0x1a8e402843908f2 0x17dc315815f1102 0x1a8a2fbc1c10a96)) (q (w 0x7040af862b18b6 0x1fe22fbc8810bee 0x7042fb87f1194a 0x353c09b89108383) (w 0x1e446a745f7856a 0x17de2fb81c10002 0x70400088ab0fc5 0x1a8e0e08001100a))) (q (q (w 0x178628684810bc1 0x1faa374c62b1405 0x2274224842d0bc2 0x36a40c781490cd6) (w 0x178607180670972 0xd742e283751075 0x794342435d8bf6 0x1ba43ec88b902c6)) (q (w 0x1a3c33588e90d46 0x19c0c781490cde 0xc143d743758462 0xd7416d8a9106ea) (w 0x1ba40e0862b1aba 0x1eba1aec32d0d46 0x7041ae85e10a96 0x1a8c37487630bee)))) (q (q (q (w 0x1a8c37487990f9a 0x1a8c37485f70f4e 0x70635186e90efa 0xd76240850d135d) (w 0x2a421bac51108dd 0x6cc315825f0e5e 0x1e4212fc1c10936 0x704000825f0e6a)) (q (w 0x7045a987f884bf 0x40212fc25f09c6 0x43c7454b802a 0x316440145e18f22) (w 0xdcc61787f70002 0x54005836f06e2 0x28fc12f89cb0786 0x57c315849b1aa2))) (q (q (w 0x88a0afc1c10366 0x18ac3d987cd0e5e 0x1782111c1c10366 0x704111825f8e6a) (w 0x88c221809a8447 0x57c0e08b530276 0x88e00088048137 0x17860e0836f96a6)) (q (w 0x26c271825f0775 0xeee0e081b30c56 0x1fc22fbc0010fc1 0x26c27185f70bc2) (w 0x292c5ab45e182be 0x1784242812b02a2 0x97c3d987cd0776 0x6cc0af809b09c6)))))))))) (q (q (q (q (q (q (w 0xe6a04dc62b0382 0x33840afc3f70022 0x13740d9862b0a9a 0x5520e0c48509ca) (w 0x4400581250116 0x12140d981c10a1a 0x15220e0c4dd09ca 0x6cc0e0825f8a22)) (q (w 0x97a0e0c62b090a 0x97e31584850366 0x14ec00881251971 0x137427284850832) (w 0x12140d98a448777 0xeec0e0453b8c56 0x25a0e0c53b04be 0x1c0c3e8841f18a2))) (q (q (w 0x55c1838a910496 0x2041b283630012 0x6cc31580a904ea 0x138c26e854a8013) (w 0x6cc44c8425196e 0x18ac0e084850012 0x333c2208b5a8013 0x32dc6048101023e)) (q (w 0x121444c800909ca 0x260d981c10c56 0x1abc07488e91765 0x291c14082bb0db2) (w 0x47c37083730e12 0x240a88b85020a 0x82c44c84850136 0xd8c187836505b6)))) (q (q (q (w 0x6cc0e0862b04da 0x246288c7a8013 0x6cc315826d144a 0x28ea004c1c1090a) (w 0x6ec55140818a0e 0x32dc54883d907aa 0x18ac24284e514ca 0xf0c69c40a98366)) (q (w 0x18ac04080090152 0x3382004c4850382 0x24286854d07ee 0x2631584850366) (w 0x20451f8b470e6d 0x6cc004835d090a 0x2c041ba40098c56 0x2a631584810102))) (q (q (w 0x7061e181ad06b9 0x7040548bf906e5 0x2a631584810102 0x18ac05481ad147d) (w 0x2a600a800b0902 0x70627e85930c15 0x3840a4801f089d 0x1c0444e870b0ce6)) (q (w 0x92e17c87668417 0x7a60f48391074d 0x30e212fcd2d1655 0x177c31a426d8a1e) (w 0x2da183c5ff0bfa 0x46c00b4375836a 0x24ea00bc08300fa 0x2e1400b875b0236))))) (q (q (q (q (w 0x30ea00bc15702a2 0x9e2041c5e305fe 0xed213cc209041a 0x7c1b542ff897a) (w 0x52422784490082 0x172c23743918286 0x1a7c38e857e874f 0xf0e2b087e08777)) (q (w 0x17bc1eac5d70d49 0xf5229dc4d115b6 0x99c45f43d58bb2 0x15fe0cd88828a97) (w 0x25d22f0c2811085 0x8022f1c4d7085e 0x1d4c0a242019a76 0x334435986b70e26))) (q (q (w 0x28f43cc45f783c6 0x182e242854c8bff 0x15d2342c50f18fd 0x11fc21c812b143e) (w 0x35c07581168aeb 0x101c63340d78502 0x1122075c1890806 0xfdc1cd41178866)) (q (w 0x1b662b087988d47 0x182e312850f0c15 0x1a92370c31b15f9 0x99c57b46e9863a) (w 0x143c52b4703833e 0x1c763168a148e13 0x1a8c397c1ad1489 0xf5c2a446a388de)))) (q (q (q (w 0x1d7e2f28b3c8e6b 0x30ca3b5c4db0a91 0x309a0dfc1bb037e 0x66c1a84791826e) (w 0x66c62f479b84d6 0x189428786a28f47 0x121409288fe8d47 0x130626085ee8f5b)) (q (w 0x19123d9c2f11a59 0x1f6a3e6c0d101c2 0x1c4c6c247d19432 0xd923fbc6b30d6e) (w 0xd7a1b2c35f10b2 0xd8e30b83630f52 0xf040ce85610fb5 0xee62ff83b9077a))) (q (q (w 0x36221e0c109193d 0x2923d4c40d09ea 0x2f8a052c515034e 0x6cc44748038a0e) (w 0x210e30e8a3a9077 0x117242ccd2d069d 0x15c52a488f81ea 0x242a02bc28b14fe)) (q (w 0x22744748cc101d2 0x1a1e03786869133 0x17c4455c92514a5 0x23fe179819111bb) (w 0xa72441c1a11105 0x206a14ec8e9106e 0x206240dc0010992 0x26ac0fe490b9486)))))) (q (q (q (q (q (w 0x24ee26685389223 0xd0a4d5c1e31389 0x99c0fb403b8076 0x25b6176896c8687) (w 0x57a4d7cc1508e9 0x15242a684db09c2 0x10042028474938b 0x285621e8b36880b)) (q (w 0x287617d857d0be1 0xd421afc62f06bd 0x306a50fc2f3032a 0x146c25d4a3b8a0e) (w 0xe061c0888e8a37 0x30403183d106cd 0x23bc0a48175089e 0x19c433f88f90286))) (q (q (w 0xfd430340c181ba 0x11442989f917be 0x1364361802501a6 0xd2c4b6896f17b6) (w 0x17541408913139e 0x32e2012c2f3062e 0x13ec58840d38a22 0x2c041ca800a87eb)) (q (w 0x244e0628c64911f 0x22fa1c2c38517c1 0xefc3af496d862e 0x78c65889208ebf) (w 0xbcc45f49218b1a 0x285c30949f984ce 0x285e0bc854c8c27 0x78c6b287f71885)))) (q (q (q (w 0x294600280fa947b 0x263635b87111319 0x21ea52bc4d711fd 0x132449b4a6589f6) (w 0x1d1c65a873a926f 0x42c0f0814e94cf 0x14120f0c5bd136e 0x9a466d4a6b881a)) (q (w 0x29e61c68d2894e3 0x1d3a28dc5210a35 0x26363038753131a 0x29ee5748c0f0735) (w 0x13b2540c48916c9 0x2640c14a8d87ae 0xfdc420882c8307 0x10e4237484187f6))) (q (q (w 0x214c51a4a9188fa 0x247251ac58d1202 0x27c015491d8822 0x11da015c26f0352) (w 0x32f2160c5cb0582 0x143c5174a978386 0x2a8e03e8b70945f 0x2a96070836b0889)) (q (w 0x2ab61498131058d 0x2f945ea80c506e1 0x345284ab99522 0x8ac126893294a3) (w 0x2b22115c5df0c2a 0x10e423e80391572 0x27562ea89d4849b 0x116a497c92f12bd))))) (q (q (q (q (w 0xc5c1a7478b8f16 0x2b1e0d28c7492bf 0xd601a83df0715 0x8fa1c5c12510d1) (w 0x2d6210fc2d3043e 0x8fe5e98473074a 0x315a169c46907cd 0x341c57c44698332)) (q (w 0x11c423a85cb071a 0xe1c2ab4869826e 0x25c05c438783ae 0x74c18482b08173) (w 0x2bb627385fc95c7 0x26222c2c1d30b09 0x155a4c4cd4b1322 0x43bb4035806a))) (q (q (w 0x74c68d4aef8eea 0x193c074869495fb 0x1ebc32788168d2b 0x88c3fc464f8ff2) (w 0xf7c1ed82d28447 0xef21edc3e307ca 0x255a1efc0ef01ea 0x99450f495781e2)) (q (w 0x8ee24a823a84cb 0x17c411983cb11ad 0x84c57283510696 0x287e06d8c6e8797) (w 0x18fa580c1a506b5 0x5a583c8ef068e 0x484036401790da 0xab414783b880db)))) (q (q (q (w 0x8aa584c2b303ae 0x2a942274b118c3a 0x16cc5eb8618954b 0x12743c34b1b8ba6) (w 0x138439b4b23834e 0x187c15b4b2b89b6 0x13c627184f0856f 0x3402596c629168d)) (q (w 0x14244214b318a22 0x255e07b89569087 0x2fea3cec49b0f39 0x138441f4b37834a) (w 0x20463138810907f 0x20a305c1b30c15 0x10fc4014083864e 0x200e28f8840864f))) (q (w 0x1e1a195c32b1311 0xdb46514841834a 0x1ce626f873886db 0x3aa4c4c61b1351) (w 0x15ac1dd40eb8a4a 0x15ae0938b6e8777 0x34ac2f90d29 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(4,1139534415212847257),(5,119860593524869),(7,14647106643980540108804),(8,119860593524871),(9,1148557009174118593),(10,119860593524883),(11,5903647235699541999632),(18,38388006936200202005422112),(21,7674764375102714142865),(26,8707881132868349755533),(28,990910679573217413),(29,990910679572848773),(35,9445872500154771898528),(36,103374078441400680801665031),(43,1148524020133961863),(52,885524789128048197636),(54,720660062952104071),(64,9445872500154771898583),(65,1139516821147631763),(66,1117003217700716560),(77,139103321989303),(78,539804728798110070748749037703),(82,123708950913159),(83,113260906021007),(84,626465669999504545310672756929),(89,6493907013966452818001),(92,4219246335130361661489451642192004),(94,124807321936022),(96,129660688737417497971785753),(97,1860087259941552215),(100,14161494171),(105,68010047315149916608839814),(106,1144014920800567422),(107,51509329334361160360861263421866418182),(117,9408807865323961450646),(127,116560313385109),(129,99517144965267),(136,58492522448082075042694697135748079648),(137,11437373169107428777991),(138,3468379716618840866835),(139,1531274456545263635),(140,25994340335139282386731012),(162,14094924830807066918950),(165,1076464776828543126),(167,1265541735216627734),(175,981899631423717575),(177,6247244621162532862840330308976646),(178,1062275868051603612512635338784),(193,8191075029339883053191),(206,119860593524936),(216,8302034753246343667857),(220,3456788386828252150479121184780894575161032708),(222,10330568524685056933913),(223,117110136397977),(224,1720444883154100286),(228,1315075283132653572),(229,1315111018065862660),(236,851279296895164548),(240,3062407236757427003399),(244,47832447000583),(246,100067236446375),(247,95668787273862),(248,100066833784966),(250,762659318920820336917485920260),(256,58337349278960148035158152),(257,122113314269300151913193504),(258,38085074311363111413989420),(261,13023815693936053395461),(263,102266259734690),(264,96725429056282854917668884),(265,114859759342597481028755488),(266,11363433067675876753413),(267,18135842811238431282331656),(268,28412966809682178847457300),(269,8302025743848468381841),(270,631417429234187251788138356884),(271,105016045478050),(273,139104865665236),(274,227057674731558),(275,98967322140813),(276,10330613578273650843668),(277,9445881522747390787746),(282,1720444882952527919),(283,196819158556719),(285,959377231817392261),(287,972895731106103433),(293,4612122915423690072089),(294,9187478468785342161058),(295,1958031),(298,11806488200064071442464),(299,1585320401323032593),(303,8194355942810861777645007886712854),(306,1441220604597706769),(310,1148557008301646014),(312,9445602263832808669337),(313,869296994543485073),(316,102816216842384),(317,105564995911824),(318,123159329702032),(321,1387141674538803220),(322,7261375016954910224157817308520452),(324,1396163716931960851),(333,227799103071384261606997393420),(334,15385147558008749203492),(343,140204511453359),(347,1148557007093506231),(352,8191322751510859112615),(359,115464148474436799477235758),(360,155039394127890),(361,584376010969011970168549965992),(362,119859452272786),(363,67103426629303556386209934),(367,1819512527936528430),(372,42540427871885943911050497455595651096),(375,1441187617906696224),(383,1010196854899879905402200621122),(384,1139514621721690274),(387,76473708738658527365038268),(389,864796144500637868),(390,138551351550127),(401,119687567288493311217205314),(402,262466260059102798556430442500),(403,1013430327178879111),(404,1148524020670759074),(405,869299743725363362),(409,2031656),(412,1148522920622260386),(413,140200551743650),(414,105015642783906),(417,1333101226581344292),(419,10330568516987066195975),(422,38386863053418398358962193),(425,9445872482560169492625),(430,9445746393866841956512),(431,628949711434202874278854492320),(432,9335169511116099027008),(433,633902378396380563593334374560),(434,9445602263833949544608),(435,342311506039324676),(436,32039855025575894636969988),(437,32039670540121858879045636),(438,572025876515315765),(439,1139534415145410645),(440,896305396087570564),(441,950348591616016516),(442,68009752068149049088393352),(443,178125984538628),(444,8117540287063462060180),(448,7969952822025367265413),(450,1013428677710028948),(451,1062973770632175749),(453,972895729965277320),(456,56497869158019043824780075127055523860),(457,1468220762757849094),(461,113263121064070),(462,117661167575174),(463,117661570228358),(467,999917878962077875),(468,1008925627570045132),(474,15053020595190753755202),(476,9798992004),(477,4575283464424686731308),(478,932334193106534532),(480,1764733055693061634021262897496068),(481,16711843924),(485,4237577169921814795490488230662781812961935392),(487,15905980557),(490,4612240021110173220910),(493,1017926227808551053),(494,972894631594926228),(495,7859245309593845407878),(496,4685909891719199383593),(501,13209454077727453339680),(502,2576175536713327757454785777106985),(503,7674638256168252850309),(506,38388006895682650913603616),(514,1076479072627450006),(516,8781650092015966797969),(529,1540284404713799759),(532,9150490364358582894632),(533,16711483432),(538,1540282755714834454),(539,1540282755445891091),(547,855784546461073561),(549,631416523462150734003139920014),(559,626469296850763880140341936280),(564,563017030140936257),(596,1531276106215891012),(597,1531276106215890964),(599,6567725519855788933144),(602,8191322753158112985223),(603,552187756411311228135876927621),(605,119861063303365),(608,14020088513048997437500),(609,1148538315932745878),(611,959367338091946117),(628,10330613552982870097937),(629,138553499295956),(632,1139534415615606868),(639,11806776448033617158161),(641,109961364021269),(642,311992929939422362203222278210),(649,1148554259522642124),(653,122609976647877),(662,1139547059999383758),(669,940872212810579066202964328494),(670,77681785922458677255782542),(677,4686035980413936566313),(680,5192923324204827137583255054090392),(686,106690655276233193636855816),(693,7969961814378463568007),(694,4095582550115855319084),(695,233654744612912),(696,11363487112520941248532),(697,138554371571884),(698,7933059328379182063750),(699,1148555905367113890),(703,11806208974137992618001),(706,1017926228882399405),(708,968391031027835033),(715,100617461899397),(716,572024226576769071),(718,1819512527668027438),(719,1013428127551529110),(720,16040706222),(721,4686035998007800537108),(722,945844527621523353362957705265),(735,1139534415213011077),(736,116010759012487),(740,1139534415078695060),(742,7342659925882862485639),(749,1720444884026613847),(752,26296424243129542303227924),(753,37782141979249549361987604),(755,9408965508355497230498),(763,4685968424769788747817),(764,421967749017621098016838501415330152333316),(767,163),(769,130568674428267821642678304),(770,2576128491667288936085707345477676),(772,84122774044726),(773,9408852905719489896601),(777,633902378359356469405977673872),(796,100617461874836),(797,1751936540138848260),(798,1769950938648330244),(799,1787965337157812228),(800,4612122914324513988628),(801,1751958533056086060),(802,1823994134176776196),(803,1842008532686258180),(804,1000352270494106844473351020576),(805,15385147558008749203476),(806,16711942240),(807,1135043459767762994),(808,176478864670768),(809,1860020734655873062),(812,117112150016197),(813,3350797),(814,3481873),(815,11437553313092724973609),(816,1769972931565568044),(817,61147003097276738152841103681773731881),(818,7933005268139679883414),(819,1148524020133937302),(822,3449113),(824,3514649),(825,3547417),(829,3416349),(831,3514653),(832,3547421),(834,1148557009174143191),(835,7674750846158937096327),(838,2892073),(839,3481897),(841,3547433),(842,8389304373),(843,7859209291242790887558),(844,1783483730447679532),(845,14942340130748496445506),(846,1819512527466643500),(847,1842030525603495980),(849,631417430082859092314185801862),(850,37782953658532082238308398),(853,3547445),(854,1860016886029533206),(856,999917878961954963),(858,11364311342172256772116),(859,3547447),(862,19647332181198188725927944),(864,109960961769604),(870,3547457),(871,218258158952452),(873,3318097),(876,1646755),(877,1116985626589282441),(878,14610298737421724516418),(879,963850593599782998),(880,1720444884026351671),(881,684627416702812184),(883,18135842865286575351300104),(884,2576175537620132838658997471363127),(886,4612100396326712680473),(888,29319919527919614859411478),(889,3449175),(891,1153061709319487662),(893,1148554259522584769),(894,1008886589873487968),(897,29318849387051717337710600),(899,29319845686888028388589600),(900,1148541614467752086),(902,1387155418836820021),(904,3449191),(905,3481959),(909,37480722203628425615786028),(910,136904298897601),(911,4612176960270029594628),(914,972869339471618183),(915,3481969),(916,76472860084835697019748486),(919,9445746394417134698689),(920,51177427936563469212387987540404125700),(921,51177427936563469212387987541813526534),(922,77379554490087315038904480),(923,136354073264332),(924,1153060607526371541),(926,436896997912608790),(927,11843372695856515293204),(932,18135916674775919785852948),(933,65289927304998209549828249),(939,4612068860133399461920),(940,1116993323170717828),(943,140754602934491),(947,3579060196456274501657),(948,28412966764657727915630614),(949,77379554490088964776173728),(952,9408663734191759048854),(957,116011228913830),(959,9297843613625530097688),(961,1139547609218162841),(962,815249400431542405),(963,972878135564640392),(964,544758907138954726934582444164),(965,8117526774611486359576),(966,1130507972356915350),(968,1148536114761842854),(969,136354543165644),(970,77380587498748243787456700),(971,77075773310452154306338839),(973,1441187618913198097),(974,1153045213558153369),(975,1148557006153965730),(977,10330469437794794242065),(978,1012719580152844812904445411332),(980,17614238573116594117520286645661917188),(982,123709488152729),(985,122106119944513272890761271),(995,141295700901952),(998,14942245541958624911366),(1000,8302003213201853956228),(1001,103366241173637),(1003,7084410011351044702356),(1005,136349240836228),(1007,391851654179528729),(1012,77078245444448234050519202),(1019,170982581714982),(1025,9445881502405955821775),(1032,1139547610023633044),(1034,140202699489480),(1037,9371513496330056687701),(1038,2892057),(1039,309514329740841444447195701270),(1040,104465887043734),(1041,77379554490089514330611913),(1042,810731505945059460),(1043,3468379721567112994823),(1044,11363577188362718978073),(1045,11363577188362450542617),(1046,9408812373322977894598),(1047,3383639),(1048,3383607),(1049,18740379517029239962648584),(1050,29319919473864323226796049),(1051,3416445),(1052,37782916796576829731733536),(1053,77077323035185857238147225),(1054,10330568524683647590420),(1055,9445746397715535339721),(1056,972883634666283144),(1057,1148557008301678808),(1058,65894242622850078675615876),(1059,56494725384528361937416607972364173316),(1060,193520556679200),(1061,900819986870902807),(1062,1153061709319864540),(1063,1531277205459083284),(1064,1148536666665402521),(1065,3383679),(1066,3137917),(1067,954847243776589908),(1068,1000352269719158940294464241696),(1069,968391031363379333),(1070,572025879401300048),(1071,1387141674136125465),(1072,1387154319325175833),(1073,119859049816219),(1074,1148557009912430812),(1075,106115691282594),(1076,108207052182773767941316718),(1077,14563876948),(1078,14563311640),(1079,136903761535072),(1080,14563876960),(1081,14563409944),(1082,2892061),(1083,1148557007965921468),(1084,1139547609352544449),(1085,3468402264857574031380),(1086,136350247157824),(1087,2531613),(1088,139104932864213),(1089,11806353092076122742801),(1090,9408708756992618053774),(1091,1148557009912299708),(1092,1148557007965921461),(1093,29319919527919614859722784),(1094,38387896273767753061204000),(1095,8043748802220925706402),(1096,3449141),(1097,968389931113570457),(1098,990909030104375449),(1099,71632433903906023513784337),(1100,1878047778421612597),(1101,140200014921878),(1102,3416405),(1103,29319919527918515348176916),(1104,13490126872),(1105,1245208),(1106,229256563695669),(1107,3514721),(1108,29319919527907518755242016),(1109,1715907196182929440),(1110,122113314174702019414515744),(1111,3449173),(1112,227806659927749087301925502988),(1113,1121520016703504534),(1114,115465033918161135642271766),(1115,1139528917520589001),(1116,107),(1117,8191327264457543041159),(1118,136349642924065),(1119,4686035980413936566320),(1120,1148557008301629628),(1121,2629943),(1122,38385793097219529056239648),(1123,869296994543542434),(1124,123615875086324775648419849),(1125,1396149973036736550),(1126,11363577185613537116185),(1127,900804048113532980),(1128,4686035980413936468000),(1129,1116976830227316788),(1130,99517749108884),(1131,262470492037476332793191841836),(1132,117110606307475),(1133,7933005284632488460420),(1134,37782916774043986845573152),(1135,1153061705292841113),(1136,990910129817165977),(1137,262463237744544753136515039236),(1138,103366375415956),(1139,9187487474335262343320),(1140,3416373),(1141,990910679572709509),(1142,2793781),(1143,1261030437799796741),(1144,119310501748822),(1145,14563876950),(1146,972895731106521223),(1147,1724914395571945504),(1148,3514709),(1149,10330415394599735599109),(1150,9408852891972372971662),(1151,4612172457769041207321),(1152,3383655),(1153,4685909893919564873760),(1154,116010759012502),(1155,869278850789572744),(1156,18135842811238431349440524),(1157,2080894),(1158,9445881507353825247385),(1159,85838345315539250143461388),(1160,14508622630536774728990728),(1161,968391031363133587),(1162,1391681012522254396),(1163,4612235510911798231065),(1164,1711437685778554933),(1165,972894631594893460),(1166,1585320401457348625),(1167,7969898751338826875025),(1168,13209264942483874701353),(1169,9482747966750613733440),(1170,3121473),(1171,38388006873149807692054560),(1172,129756533653668),(1173,1148548762098712766),(1174,4612235510911798231076),(1175,102770058298488782059905044),(1176,4686022485559650959430),(1177,1153061709319880926),(1178,16644644904),(1179,37782510954693660795731988),(1180,14647012062339038109700),(1181,12987070831176628936736),(1182,3449129),(1183,1661854653530554376),(1184,990909029500002452),(1185,1878069772278267964),(1186,1589839396126556220),(1187,37783433305410893599178784),(1188,123323420585954960468361248),(1189,100617461989524),(1190,210015244476503),(1191,106115020243117),(1192,1724931989905834064),(1193,106115154485401),(1194,65894242622850079749456006),(1195,959366236432547864),(1196,26297162157928485549711380),(1197,1540282755445891079),(1198,11437553318590417379366),(1199,11806488200064608370720),(1200,1711437685778513980),(1201,1333088032106160145),(1202,1062973771169046661),(1203,37783433354950489835978772),(1204,1540282755446382662),(1205,563017030140698686),(1206,4686035980413802307632),(1207,19647332235247982129446932),(1208,37783433305411993916112928),(1209,1544788004811014176),(1210,27808430166941764950343700),(1211,37783433354935644281241632),(1212,1711436586065338413),(1213,3121433),(1214,8265100717857529208985),(1215,38385793119740276307705888),(1216,9445854485206171025560),(1217,7139670653093635900643494749847556),(1218,114860497212360430753120276),(1219,103366375415972),(1220,9408979025199076122786),(1221,15053020599039849799746),(1222,4686022494354066038822),(1223,767599902602380218662916603942),(1224,869298644079460514),(1225,563000535318634528),(1226,15385147560759206117436),(1227,4058770138308480204832),(1228,3984933619668022067232),(1229,16040648878),(1230,103366375415941),(1231,38386863053418398359035936),(1232,109960827248721),(1233,1265547233580154912),(1234,9408852905719624179910),(1235,7600959387707968512150),(1237,1396146124611723286),(1238,1013431976379195590),(1239,534855084371945943980223676552),(1240,1585335794821480473),(1241,1148557009912258713),(1242,140203706245310),(1243,10330424401798990340103),(1244,2629913),(1245,19647258394216945212899348),(1246,945851479941213921694813511790),(1247,8117549295912521187534),(1248,118209782366271),(1249,999917328065019987),(1250,633893310382795286997393531040),(1251,102770058275970783923052564),(1252,1855551772463710233),(1253,9445746396616225054880),(1254,19647258394216945212899336),(1255,38388006873149807557795872),(1256,1148555359906676919),(1257,10330559516384881221654),(1258,4686035998008270037024),(1259,1013430876733325513),(1260,9298023809293577765012),(1261,15790975927630359339028),(1262,62870046267194771252543621),(1263,999887088206897294),(1264,99517748904069),(1265,4612235510914549719065),(1266,19647332212727234408218646),(1267,8302025743298780012704),(1268,68010194893611054185111712),(1269,972895731307806868),(1270,1441220604597764121),(1271,104465887019161),(1272,68725315903541),(1273,1337586683192967176),(1274,136904298733721),(1275,196819964026950),(1276,572025876515373097),(1277,77378373754332164943773841),(1278,1531292598621872153),(1279,9445746397716005191873),(1280,77380661164111952100982929),(1281,140754200305879),(1282,1153027619626958993),(1283,4686035991410395062292),(1284,4686035992510107975700),(1285,636364051456599911014700556424),(1286,210015244730462),(1287,1531292598487629844),(1288,4686036005155095838768),(1289,3137895),(1290,972894630655205523),(1291,77379554490087314971680919),(1292,136904298913985),(1293,1013430327178879174),(1294,208915598639149),(1295,1261037034399735816),(1296,1153061709118447799),(1297,1932061834005872648),(1298,1153027619224346784),(1299,4686035991410395021337),(1300,16711598134),(1301,7342628397935618048132),(1302,9150431837907345137798),(1303,1148557008301646030),(1304,7969808689242353901701),(1305,7785350250207089180806),(1306,227057674534974),(1307,1711436586065502268),(1308,16913473660),(1309,1013430327178879126),(1310,4685896380919646068758),(1311,77380587521266241387438240),(1312,16711581748),(1313,17047691390),(1314,9445746394417134698656),(1315,9335065929974743187604),(1316,972894631594598548),(1317,972865490711134341),(1318,74960116002953725391314966),(1319,12987070831177568526368),(1320,98966248267911),(1321,1441187618913329184),(1322,1148524020133937318),(1323,4612172453920750510105),(1324,103366240837765),(1325,1531305795311542354),(1326,7969952822025031950489),(1327,124807187701924),(1328,124806717800596),(1329,3023129),(1330,38386973855493776128262164),(1331,1715931934858985494),(1332,131403921899695),(1333,2555846082668395386435645477584962),(1334,100617462079638),(1335,38387453479834795660148768),(1336,1333088032240377873),(1337,14094924861596077383774),(1338,202318663221296),(1339,1148555358832672879),(1340,1612398075388026921),(1341,77077212341208417008468168),(1342,9408663735841026490518),(1343,1148524020133961878),(1344,8191322758109136871577),(1345,136904298922177),(1346,4686035992510107975705),(1347,9445746381770133438626),(1348,116558434312327),(1349,104465887043719),(1350,1135030266232520913),(1351,1117003218305556617),(1352,1121518367436087494),(1353,1116998822943662096),(1354,972878135564640404),(1355,1333156202632568873),(1356,138551887405117),(1357,118210453495986),(1358,140200014921881),(1359,140200014946457),(1360,138004548583588),(1361,7785431311701242953865),(1362,6896281736338326593711902633959430),(1363,118210453495989),(1364,1117010918041362486),(1365,1585336894333083680),(1366,118209782268051),(1367,106115690905654),(1368,9408956492909435797708),(1369,8191210140627239051399),(1370,1139547060066328702),(1371,140204712845505),(1372,75263823593770421912248452),(1373,1612342547366469673),(1374,65289669037080275546341511),(1375,9408812373322977894601),(1376,8117540287063797440645),(1377,136354408882380),(1378,1823994134646661126),(1379,5030592243528567753659633907187860),(1380,1121517267924459668),(1381,1148557008100139198),(1382,1585320400853245984),(1383,999917878962102407),(1384,12987070831176964505632),(1385,208915598762076),(1386,12986998773583396085792),(1387,972895730905170070),(1388,1711436584052031547),(1389,208915598639163),(1390,136353871487108),(1391,106113677393944),(1392,999917329072070806),(1393,1139510223473844372),(1394,1711436584052072507),(1395,10330559509787811454981),(1396,1148538315999994054),(1397,1139516820879220884),(1398,9335178530960543686844),(1399,1139528367697231896),(1400,115465402853036562720612384),(1401,887312492832915590),(1402,1265537886321950728),(1403,14508622630536774728974344),(1404,968378385771675814),(1405,972895727079120967),(1406,1139534963693494445),(1407,76170591758970140204089492),(1408,869299194305052825),(1409,14905446628855839596585),(1410,7969961829224622252167),(1411,983009019209995691255138557970),(1412,103366240927878),(1413,108207052182773765256364070),(1414,999917878961037335),(1415,138553499295951),(1416,9408979012007554154658),(1417,122408425186410819356295234),(1418,119688342092277903713206338),(1419,122609976541310),(1420,140202162446517),(1421,13209017296739560808518),(1422,14508622639543973983731720),(1423,1148557009912316094),(1424,1585335794821480513),(1425,1121520014555553928),(1426,138000857333908),(1427,29319919473846178935898120),(1428,1153031468723118096),(1429,1117016417478811854),(1430,1139547609352380569),(1431,13614134027244725207072),(1432,123709488275639),(1433,1855518784765689888),(1434,19647332212727234609545238),(1435,869287647083921543),(1437,29319919527918515347783700),(1438,1153061709118423246),(1439,1153061709319749838),(1442,131405062922374),(1443,140754200223897),(1444,9445746394416597770400),(1446,140204444491992),(1447,66800826099900788803485832),(1448,7969898762884168753285),(1449,139104932864153),(1450,9335065929974743072916),(1454,123709488275609),(1455,140204444491929),(1456,140204444418241),(1457,7969817696441138839687),(1458,8191327264458147291289),(1459,1153060609606516909),(1460,1148557009173881015),(1461,7969808679346279424133),(1462,139104932790465),(1465,65289927305007556807803014),(1466,7969961829224554872966),(1467,972895730435014803),(1468,972865490711019655),(1469,118757524643975),(1470,210015244501054),(1471,4058720595962860273696),(1472,7969961801733609947271),(1473,7969961801733610020999),(1474,972865490711117959),(1475,309514329740872988338164072470),(1476,103366241132692),(1479,117110136520837),(1480,972895731307823254),(1481,990909029500231833),(1483,855784546461139112),(1484,10810269458237556883522),(1485,1008927827197329615),(1486,120960709206217),(1487,77380661294713593589498018),(1489,10478448742390829416468),(1490,9408965514402811355326),(1491,1013430876733251732),(1493,7969961830873688367239),(1494,29319919527921814218211350),(1495,4612122917624860639254),(1496,12617964804669589348377),(1497,1387141674270367764),(1499,1148555360644874433),(1501,10330613566177009647636),(1502,1531277205324726297),(1504,7969930299079226622085),(1505,1387155418501259314),(1506,972883632652992660),(1508,1153061708313141438),(1509,16711352344),(1510,1787953244006555652),(1511,1950094376806195232),(1513,972895731106570390),(1516,9408960992110882447510),(1517,19647332235249081641074710),(1521,999917878962176135),(1522,1121518367436087431),(1523,999917328870719623),(1524,13245334237813953413158),(1525,314474552489432276284576596023),(1526,1387190604416909365),(1527,1585320401456799761),(1528,7121289985950399873177),(1529,1387177408398270484),(1530,1130525566757953671),(1531,1441187619047702553),(1532,123709488177287),(1534,16913375373),(1535,972894630990479507),(1536,9335178524913699397813),(1537,1878034033519509524),(1538,1153061706366836926),(1541,8302034753247350751385),(1542,138554371571901),(1544,67),(1545,1657385141381111849),(1547,534855084371945943980223701127),(1548,120411020517526),(1550,100616455241875),(1551,117111478493331),(1552,7969898751338826875015),(1556,140204713124056),(1557,140754200207513),(1558,116011228913814),(1559,9335065929974743187652),(1560,1148557009039925461),(1561,959366238378950809),(1563,900803498021822473),(1566,100617462030484),(1567,65289853509024612403519621),(1568,77380439947316950446899353),(1570,106115422920873),(1571,2576128490155799620174094440783916),(1572,38388006954232195318513696),(1573,38388006954232195318456352),(1574,1013429776953188487),(1575,77380661434355418943291554),(1577,5030592243528567605032049909596305),(1578,8302034750497363517593),(1582,999917328870719671),(1585,116010624778388),(1586,118211795820692),(1588,140204444491991),(1589,1720444885033295959),(1590,14093884498193632993367),(1592,990909030104375444),(1593,1337599329254555670),(1596,1945623766688825404),(1598,1139534415213011092),(1601,15237433991081509568537),(1603,89471283784231328468238340),(1604,1747425245675167748),(1605,7969961813278951940243),(1606,8301994206003068993669),(1607,999917878961823879),(1608,999917878961578119),(1611,1121515609998917656),(1614,11806353092076257017881),(1616,1319590975911280644),(1618,139104932864215),(1620,14093884489946423287870),(1623,1000352269719158943043713048608),(1625,15238406781245405315094),(1628,67103352950438944727810182),(1629,105565801316527),(1632,1387155418836803634),(1634,990909029500002437),(1635,66498890031625530464845957),(1636,8117526774614708363397),(1638,7969952809929397239961),(1640,1396149973036736553),(1641,210015244755006),(1650,113263121064103),(1652,113263121064079),(1653,999917329072070839),(1654,1396149973305188390),(1655,983009018435182895615164186628),(1656,1720444884026400827),(1658,1441187619047702569),(1659,1010265462141159845005571407904),(1660,15089828501747556081668),(1662,1639378441399312428),(1663,210015244755038),(1665,14905541226988472623148),(1668,196820836663334),(1673,100617462005910),(1675,1720444882952634415),(1678,7305658333200229924999),(1680,1148557008100139191),(1681,1387137825308483604),(1683,9445881521098123124919),(1684,1612349144436236329),(1685,1657384041869484073),(1686,14905446628856175190060),(1687,9408708777335999340706),(1688,77380661164108104280064160),(1690,1143997876692230165),(1696,14905446628856040955950),(1697,72241508932129015689560210),(1701,869299743725289634),(1702,202315508613167),(1704,8301940157310452310151),(1705,1008906931979452512),(1706,15089819494548301324294),(1707,3911115110478942609412),(1708,9445881522748531531966),(1709,136351724003460),(1710,136349643087893),(1712,169),(1714,188574767759398),(1715,136349710737540),(1719,140204377366732),(1720,1148540513009492114),(1723,2150175607069896720337864199553028),(1725,309514329408786528776199782420),(1726,196819158491183),(1727,1153061709319626942),(1734,9408965499557256626326),(1738,2535563671855448907461402672087084),(1739,1585320401322582033),(1741,227807264501402406704774324244),(1742,1657385142521823249),(1748,1139547060267884750),(1750,16711680064),(1752,1261043631469543444),(1753,1153061709319733421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178a00bc13b002d 0x1a8c1ce45e381ba 0x35e60880d6873b 0xf2a088c1990221) (w 0x2c1dc43cb95a6 0x26a62878b108d47 0x1d3c09e86f308cd 0x13ec2c68a0d111a)) (q (w 0x51c0858d54827b 0x352c16144678292 0x217e17c885e8de7 0x67620c841f0339) (w 0x189c3168a990f7d 0x20842cb86088833 0x22fc4b6830f0f6a 0x158c3d082670832))) (q (q (w 0x18b431387bf0fda 0x17443d58b5f0fde 0x143c5f14419893a 0x32bc3d9834e883f) (w 0xd1c41e87cd1606 0x2912304c6730d9a 0x34a3d0c5110e6a 0x12140d3815500a2)) (q (w 0xe6a069c1250f5a 0x15145fa846f0836 0x1daa3d5c5c3076e 0x1444126450b8a16) (w 0x15241eb854c8ed7 0x20c448089208f5b 0x1e123d9c34f0d86 0x136c4eb47858516)))) (q (q (q (w 0xa4c4f7483d8876 0x25b651c88169243 0x1a24f7c3c71aad 0x1a60fc81f704d2) (w 0x7e608784fb1479 0x2d2473c8e716c1 0xc8c4a440b587c6 0x28f631f864707c7)) (q (w 0x12140aa85111921 0x4a42448c20948b 0x2ce626587fa95a7 0x23260a188c90291) (w 0x13d41da898b1275 0x247a49dccf709f2 0x77c2ad491f835e 0xa1c5ed4b418b22))) (q (q (w 0x29a45cb4b4385c2 0x2d2e583832294d3 0x66417984d10e0d 0x132421784448e0f) (w 0xbcc1e5853896af 0x10f463843cb89a2 0x224e4498a8096b3 0xf2a5adc3150c85)) (q (w 0x29043d743cb8332 0x29062018ce88f5f 0xab2505ca0b1321 0x2b2a5afc28f01da) (w 0x3a45f94acb8f3e 0x2dc64c887ae96df 0x1eba5c5cc450f5d 0xdfc3f64305860a))))) (q (q (q (q (w 0x219c4c88b88971b 0x147c55843318662 0x2ac607783b89323 0x2de25c4c28b1865) (w 0x46c1dc4b7980e6 0x1d7a5cacb790237 0x38c3204ba18a32 0xa042ea89168c83)) (q (w 0x24de27d8936922f 0x2ea617c84d71229 0xee21bcc4e106f1 0x2ed65a88c8b15a6) (w 0x73c5638b370235 0x3346bb41cf8566 0x2cde2448bb4958f 0x1d2a579caf313d5))) (q (q (w 0x292c1dc82930882 0x4ac2448ad30cca 0x16c02783ae8ccb 0x4e409883b88e97) (w 0x13c02682c88273 0xde62468378976b 0x11da553caa70f5d 0xb41de4bb9911e)) (q (w 0x294c06086ca877b 0xb7616e88288183 0x95612a8d410c91 0x192631384830101) (w 0x25dc36285b71805 0x1ffa414c26714a6 0x25cc23549778002 0x25ce589820288d7)))) (q (q (q (w 0x24ea5dfc2f10d3d 0x6bc4ee493b9192 0x2f1e26888fe93bb 0x2f4614780f10561) (w 0x116221ac4f50869 0x32725eac43908fa 0xc445a14bd79606 0x2f6e08d81509687)) (q (w 0x31aa41ac26b1069 0x35a5eec73b10a6 0xa0415d82b9008a 0x35e4bb87f2808b) (w 0xae624e87351881 0x1eba15dcb830771 0x12c0c0449d95e6 0xe2c64582d50772))) (q (q (w 0x1cd60d281251496 0x27ea4bbc12515ad 0x2f6a500ca011a5e 0x2b5e0d18b7b16d6) (w 0x259a115c61b0455 0x2552579c4d701ba 0x255620d8415189a 0x318a005c00b1089)) (q (w 0x211656080f90076 0x2dc0588221012d 0x5400886a2812f 0x2e008800a816f) (w 0x88627a84bf1759 0x1f8a2c9c5930d49 0x181a249c49308fa 0x1d143a885eb0dd2)))))) (q (q (q (q (q (w 0x33ba351c5d51822 0x30444db8ae71aaa 0x23e437086a28dd3 0x1fc2351c6e510a6) (w 0x1b8624987e1090e 0x1d4626f84e7016d 0x2da3d0c1ad0f41 0x20746cb4ac18836)) (q (w 0xbe42f044e989d2 0x285c202481d81b6 0x143c51786851006 0x16c41e4856c942f) (w 0x43f143c98b56 0x28be4408ca50fc2 0x2e0e220812f08e1 0x25ba5d6c57b188d))) (q (q (w 0x168a5edc281062e 0x1754264842f027a 0xd0e0f18342827b 0x2a42188c31116b5) (w 0x1d7a4e2c483138a 0x254467f45098a12 0x2d6e4538acc92a3 0x9325efcccd0f5d)) (q (w 0x12ec5ea451b8a36 0x16d444644bb8ea2 0x20b42008932911b 0xe244f5482d8a3e) (w 0x103427c852e93d7 0x2f160928bc497c3 0x1e9a3e9c7d30f5d 0x12244bb442b8856)))) (q (q (q (w 0xe5460b4977872a 0x2fee071839097e7 0x2cf2601c633168d 0x18fa603c8510b86) (w 0x43408483230036 0x50c0a489b1121e 0x276c33587010cfe 0x243e26880db0c96)) (q (w 0x20e2410c8210f5d 0x29ea604c40f0af6 0x1eba53dc3bf0a32 0x12f44b8428f851e) (w 0x87c05744bd8bae 0x215448c40af830e 0x1c2c56a85f0843f 0x50c3358673106e))) (q (q (w 0x26743d748559376 0x13c63ce84f0933b 0x2b5630586251005 0x42c083801b0c89) (w 0x22b40a1814902ea 0x64436686730d02 0x1bbc3a38984915b 0x96c1668204930b)) (q (w 0x264c45689ed0696 0x64434081730d9a 0x7343d7420585e6 0xaae15587ae839b) (w 0x1eba156c2ad0f5d 0xc0c3d742fd85fa 0x3de07b87ae8607 0x1eba158c2b10f5d))))) (q (q (q (q (w 0xa5c07d42b38566 0x40614b810081f7 0x1eba076c0ed0f5d 0x3cc3d740f181e2) (w 0x3e607c87ae81e7 0x1eba145c28b0f5d 0xaa43d742a7854e 0xa3614687ae8553)) (q (w 0x1eba0e8c1d10f5d 0x75c3d741d383a6 0xc2618487ae83af 0x1eba456c9870f5d) (w 0x252c3d746398c72 0x261e53f87ae9297 0x1eba52cca590f5d 0x29743d74a7f953e))) (q (q (w 0x16262c487ae94bb 0x1eba46ac8d50f5d 0xc043d749d993b2 0x28b651687ae8603) (w 0x1eba53eca7d0f5d 0x28c43d74a6d94da 0x27864f087ae9463 0x1eba4fdc9fb0f5d)) (q (w 0x29843d74a5f94be 0x2a7e55487ae94c3 0x1eba3c4c7890f5d 0x23943d74aa995d6) (w 0x222644487ae91cb 0x1eba502ca050f5d 0x2ca43d74a8b9516 0x2ca65a887ae95d7)))) (q (q (q (w 0x1eba58ccb190f5d 0x30043d74b519726 0x216e42d87ae9727 0x1eba600cc3d0f5d) (w 0x40c3d748e191c2 0x25f64be87ae8207 0x1eba607cc8b0f5d 0x1a5c3d74b6b96d6)) (q (w 0x3fe14b80fe8d2f 0x1eba263c4c70f5d 0x165c3d74c159992 0x305e14b8cba8b2f) (w 0x1eba10ec21d0f5d 0x254c3d74c1b9a26 0x1f5e3eb87ae92a7 0xc2a610cd310f5d))) (q (q (w 0xa5c22f430b852e 0x154614b855088bf 0x1eba4b2c9650f5d 0x26243d742018402) (w 0x6fe0df87ae9313 0x762412c2971049 0x28543d741d9852e 0x236646c87ae942b)) (q (w 0x1eba113c297044d 0xa5c327405780ae 0xcae19587ae8c9f 0xf6a1c3c3870f5d) (w 0x16143d743db852e 0xb4e14b82d28b0b 0x1eba571cae30f5d 0xa5c528495792ae))))))) (q (q (q (q (q (q (w 0x294658487ae852f 0x1eba584cb8f0f5d 0x2c943d74afd95fa 0x2e3e63187ae964b) (w 0x1eba3c2c7850f5d 0x73c3d74b899712 0x2cde59b87ae839f 0x1eba505ca0b0f5d)) (q (w 0x2f443d743318662 0x2d7e5af87ae97a3 0x1eba39ac7350f5d 0x2b5c3d74a019402) (w 0x211642287ae95af 0x29ea3d7c94f0f5d 0xa045e1494f890a 0x2e2e5c588c69787))) (q (q (w 0x1b7e099812d0dbd 0x308e22485b90ab5 0x852612c5610fc5 0x12643f1421581be) (w 0x7fc0f7449996da 0x1c960aa82c70e4a 0x285a613c2f311b9 0x9b430e8a178902)) (q (w 0x88c50b826c9867 0x158440b85c90c3a 0x1bc61f87da8b93 0x28840f187ba942f) (w 0x9a40c687c50d7a 0x207446a46bd8ec6 0x1af419783290f76 0xc3c1d7805f142e)))) (q (q (q (w 0x153430886150802 0x319440280b71142 0x2ffc4aa85cb0b86 0x1e9c289883d0bfe) (w 0xdfc246891b0aca 0x144e1bc85c90ac2 0x259402f80b90ec5 0xa740fe896303a6)) (q (w 0x1b1c2ab893d0386 0x99c52985790d8a 0x1f1447f82f30322 0x1e9c28985430c4a) (w 0x12e42e389550aca 0x2e9c48d8bff0ac2 0x22842ff883d06fe 0x2e61bc848d0b92))) (q (q (w 0x294a1bcca530f4d 0x105456045138e7e 0x143c2a6875f0a87 0x17265ce87f88a9b) (w 0x1af623c8439137d 0x117439fcbfd1251 0x1f6c0eb80f9007a 0xac5b8445d942a)) (q (w 0x1d7e19a88188057 0x2efa40ec4fb0449 0x133460442e185c2 0x12e426485c89143) (w 0x15641f8852e8b93 0x16cc1ea840d0b1e 0x1f642e485ef0be2 0x1d1c15e81e70fd6))))) (q (q (q (q (w 0x1aac4188901114e 0xa045d986a10d52 0x201463287ea8a5f 0x246429188188ab3) (w 0xa0442f86ab0e8e 0x1345c845c9900a 0x216c3ed8399075e 0xf5c40b85c901e2)) (q (w 0x20143f5847b116e 0x115e4028ac308ae 0xf5c39b45598ab2 0x6cc59445c98962) (w 0x10e423d8abe916f 0x3d40ec855691ff 0x76622c84610b8e 0x160439b830b1809))) (q (q (w 0x30c442185451b66 0x23aa39bc61d1182 0x33408a48c181ea 0x11a62da8468822b) (w 0x167a475cb4508dd 0x138426d80151226 0x32441de4015973a 0x10e41bf891b075e)) (q (w 0x2dc2a1888f0a1a 0x138426d84810bfe 0x223a00ac015173a 0x2aea1dec4dd09ca) (w 0xe1c04a44db8b76 0x29840d78303079e 0x1f41c182b3007a 0x25b204ac1d71652)))) (q (q (q (w 0xbe451b43cf8002 0x23a444e89c69227 0xefc27789ca9253 0xf5c41d44ef876e) (w 0xd6a305c50f0c16 0x201241dc26f035e 0x2fa468449c7984a 0x1c4c6844a218b6e)) (q (w 0x25742c686b3131a 0xc5c4c6495d862e 0x15b46844a3783c6 0x2afe592861294c3) (w 0x55a2fac5f50ae5 0xf2560c15302f2 0x7560ea8557045a 0x18c2116cac10c31))) (q (q (w 0xfb231ac63516aa 0x1eec3b1881704d2 0x2774560c80f100a 0x15cc2ab82271216) (w 0x10e42e381d51822 0x44c2fc80688ae7 0xc7418d86890512 0x13ec2fb881d0fee)) (q (w 0x202c2c681e30502 0x203c40287bb1032 0x4ec21585730e52 0x10e41168019071a) (w 0xe5c1ef83710b86 0xebc20083ff0806 0x159424a8561076e 0x1b641bf8c1f1546)))))) (q (q (q (q (q (w 0x1f140f1897e80d3 0xb6416d87bb0f4e 0x9ec128820f1216 0x6340bc81a302ee) (w 0x7c4034823b02ae 0x75411684030b96 0xffc1ef83710b8e 0xebc2b08401072e)) (q (w 0x307c551856506fe 0x1a636c84950b86 0x44e1db879d09d9 0x1b0c16581db1039) (w 0x29bc529830f0246 0x202c27d819905d6 0x163413381130e52 0x20143d387c51032))) (q (q (w 0x250421d85cb0c6a 0xe5c1ff83df045a 0xdfc1d785610802 0x10e460f8aa30aca) (w 0x1a436c84950b86 0x2a8c24a80691082 0xac2034cc1f0db2 0x1a40eb89650bea)) (q (w 0xf7c1b8894103aa 0x171c2e583b7072e 0x1b645518495075e 0x54a034c37f183e) (w 0x1a41cf805901ee 0x12541bf83af0872 0x44e60f86d91546 0xe7c02c845302a5)))) (q (q (q (w 0x12541bf83af0872 0x307c03486d91546 0x1e9c414881682ef 0xbac0aa818d02f3) (w 0x756065839f00b2 0x1ad20f8c1b302a9 0x17c43a386ab058e 0xbe40f8880b09a2)) (q (w 0x16040ea87c5102e 0x250416980cb0af2 0x1d2c02c811302ee 0x1584034800b073e) (w 0x12541bf8565075e 0x10e421d85c70b96 0x1a660f86d91546 0x16c42c882610e65))) (q (q (w 0x1d0c35587270b52 0x203c60885f10e8e 0x1c3c2d98aba8227 0x1eec140864b125a) (w 0x144a0bbc4d105f2 0x21043e281d58332 0x15e42ab81c302ee 0x202c17c84d10226)) (q (w 0x158401f87a7102e 0xdfc06580f506e6 0x102c55185c7092a 0x10ec36c806912aa) (w 0x35f41ea4177983e 0x192c496870f0b66 0x134417c87bb0502 0x134417c81d483e3))))) (q (q (q (q (w 0x70c42081f083ab 0x1f142bc838f0aae 0x13440ea811302ee 0x1e9c40b880b05f2) (w 0x304424a837f0ac2 0x271c2058aa30b8e 0xfc4a080cb0872 0x25545468cc506e6)) (q (w 0x1b6460f843b00d2 0x2d0439841138aca 0xa7c0e281c70b76 0x9646a64177854a) (w 0xbe4268864a83e3 0xf640ec8aec8477 0x10ec2e1800b0ea2 0x7660ec85fc84a3))) (q (q (w 0x163427d8b2f0b5d 0x9ec116881884f7 0x202c3b1819704d2 0x12e421c89c70f4e) (w 0x7662e181d908a6 0x1d8c0cb826904f5 0x8b64e387a71016 0x78c18784470f75)) (q (w 0x163440e8ca903b6 0x1f1a13dc8530b96 0x2064499861909fe 0x1cb439086cd04f6) (w 0x202c3b182690b62 0x7642bc89c70f4e 0x9441fd841707f2 0xdfc08985e90ac2)))) (q (q (q (w 0x2a8c21c85c3092a 0x1b6403489550816 0x44e2b28c1f0876 0x2bf411685e71031) (w 0xfe42058a8d0972 0x158400583fb082e 0x15940898b5107ae 0x10ec21c806912aa)) (q (w 0xdfc36c85c30b8e 0x2af405b4069983e 0xdfc41e84e1189a 0x307c1dc8073112a) (w 0x44e24a80690702 0x2d3a0ecc4171579 0x2a32128c3af00aa 0x11d41d787510962))) (q (q (w 0x1254094839917e6 0x2dec213427b80e6 0x307c1dc811307ee 0x22541eb84950702) (w 0x6bc0c1429f80d2 0x12cc0ea8d670f8a 0x109c05b85c9102e 0x1e9c40583d70ea2)) (q (w 0x7b4106844a8307 0x177c6b3805d13a2 0xfec1fe822d1032 0xefc20b83f9161e) (w 0x102c14f85610306 0x12e448d80cb14ba 0xee4089827b00e6 0x225424a8381183e)))))))) (q (q (q (q (q (q (q (w 0x1762b2837f00d2 0x1c040c1c41104ad 0x94411d8763045b 0x1cc25c80cb034a) (w 0x1d4440b81d50f8a 0x15841cb880b0f4e 0x44c2b2805d075e 0x297460f83b900e6)) (q (w 0x246c065838106fe 0x1760348895092a 0x2a034c4fb164d 0x1d22005c43d0876) (w 0x1642e64113821e 0x131c07887da84a3 0x6443e242579802 0xfb213dc05d0efa))) (q (q (w 0xebc3dd8253071a 0x1bc3d386f306ea 0x15942c2874b0132 0xdfc36c80fb0fb6) (w 0x150c40787d900ba 0x206400a8805107a 0x331a14fc48d0df6 0x1e4c14f8005073e)) (q (w 0x86c2e585c7087a 0xdfc22c84610a8e 0x150c00a848d031a 0xd8440b880b107a) (w 0x63c3b1827b068a 0x1cfa10dc05d0efa 0x2c413a891b044e 0x1e41f7845d169e)))) (q (q (q (w 0xd840c6837f000a 0x150c246827b068a 0x86c59580a1107a 0x1df40c787631016) (w 0x277c5ff40b180ba 0x2c404b806f0772 0x138459587930142 0x150c0c787630436)) (q (w 0x1df4405848d107a 0x22d204bc18d00ba 0x25a050c82f10a6 0x25e02e877d0326) (w 0x612058c2ed0a25 0x61627984fb0ebe 0xa940c7c2590b39 0x191c34d81c715ee))) (q (q (w 0x25244ad840d097e 0x6a40c28b270a66 0x203c3ec81f30112 0x2124334882f11d2) (w 0x52433586730e16 0x6163be80db00be 0x4c3cf824f0315 0x2fbc03484f31032)) (q (w 0x31c0c280850822 0xa5c07d88250176 0x19cc38586d9005a 0x524335823b102e) (w 0x1df406d805f012e 0x12e45ac406980ba 0x1d403f8d970772 0x1743be842b010a))))) (q (q (q (q (w 0x13ec5658818830b 0x31c425c853309e6 0x86e04b86d9087a 0x13e4113c71b0b61) (w 0x365c5f78269097e 0x2a3c3b142758822 0x614691821b04ea 0x1c9c47487d900d2)) (q (w 0x19cc38588490cde 0x524335823b102e 0x1df406d805f012e 0x1e6c042406980ba) (w 0x1a43e282eb14a6 0x36c0a486710d96 0x1743be805f012e 0xb6c08789cc80d3))) (q (q (w 0x9ac2148bd10f76 0x1d403f81d104ae 0x1743be87a7010a 0x365a03ac05f012e) (w 0x1e8c042c0ad02d2 0x1b2c336865d114e 0x104413386c70d92 0x59c2ae8d9682d3)) (q (w 0x2b20b3c41102d6 0x13a4337816d0cba 0x5a43cd81670292 0x28f2056c2670822) (w 0x43445381679092 0x7f448880d90d22 0x1f645e881c30e06 0x1f14133877d101e)))) (q (q (q (w 0xd1c0b341698176 0x1b2c33688a711de 0x5a416d8a530d8e 0x1e403787db0176) (w 0x1f1403a80ad0ec6 0x17c04b880f0fb2 0x1d6034805d0efa 0xac137809f0169)) (q (w 0x122015c1a916e2 0x23940e187bb03c2 0x31c41d5802b17a2 0x1c21e8a150112) (w 0x1d4034837f0db2 0x19a4417803f03e6 0x1df41a3866f0d1e 0x212003c09700ba))) (q (q (w 0x1e43b1841104d2 0x19bc32e80070772 0x212451e803f068e 0x17c04b880f0fb2) (w 0x1df406c80cd0196 0x31ac40c400780ba 0x1eec5548987102e 0x214c0a38105021e)) (q (w 0x1c38586ff0ce6 0x1df402f80970196 0x1e03a806900ba 0x14e42f885a703f9) (w 0x205c4a584d10386 0x98434f402b9552 0x2c741da8233050e 0x78c39e8833057a)))))) (q (q (q (q (q (w 0x1eec0878221021e 0x19a4418880f0fb2 0x524339870b1092 0x1743be805f000e) (w 0xb6c0154049812e 0x2ed43ed80f111b2 0x124195828b1612 0x19cc41b868f0e16)) (q (w 0x1c0a4866b0cde 0x1df402f80970db2 0x1e03a806900ba 0x1c015c5650855) (w 0x10e4062823e800f 0x1c4028c6508f6 0x32442ac87ba8093 0xb402483b9160a))) (q (q (w 0x31945ce843908f6 0x1743be8007100a 0x78c57a8140800f 0xcac1644049821e) (w 0x1b141ea894280d3 0x77c13282f3184e 0x205c1f489f303f6 0x1f6425c84e31656)) (q (w 0x1243dd80690f8a 0x1df404b805f04d2 0x5440286d900ba 0x275a03ac0071016) (w 0x1243dd8075120a 0x134027876304d2 0x3ec21483b900de 0x1743be80cb005a)))) (q (q (q (w 0x54402805f012e 0x5da037c0071016 0x1aac38880db05f2 0x1f143a9874f0656) (w 0xb2c18788d119a6 0x1f6401f804d009e 0xbe4325404d901e 0x29d4158872301b6)) (q (w 0x1d62ab8579181a 0x17ac66985db1759 0x20dc42987bb143a 0xee43458689009a) (w 0x1d40e1802f12c6 0x285c2c6876304d2 0x17542b283a50f4e 0x12e42e585c707d2))) (q (q (w 0x246c05b88171032 0xe145aa80b9174e 0x1f641bf86d900de 0x25c407805d0efa) (w 0x201441e8543091a 0x136003880b002a 0x17c04b8a2313b5 0x12e402e877d01b6)) (q (w 0x30bc40b82f908b2 0xdfc0268a15087a 0x1e003880b091a 0x260a026c1391041) (w 0x19a437f895b11de 0x13ec0618d65022a 0x117202fc80f0fb2 0x20f42a1874b0136))))) (q (q (q (q (w 0x206402f880b091a 0xdfc034877103b6 0x13440287af0f4e 0x1594195828b1612) (w 0x1743be8097000e 0xa2c5848d5b0db2 0x21240668a3c809b 0x19a437f822911de)) (q (w 0x984032804880bf 0x1afc330863d158a 0xa1c11b83210d72 0xafc15e82890b76) (w 0x78c02f88311202 0x1df43ec806983f2 0x1eec1a28097101e 0x15943d3805d009a))) (q (q (w 0x2012037c03f020a 0xee2037c06f026a 0x1d6632885b01e2 0x2014034c1e900d1) (w 0x1f64082806f00ea 0xd1404b880f0efa 0x1e9c02e804d0f76 0x43c034406f8aca)) (q (w 0x25c407877d0fb2 0x17402687bb068a 0x22ea034c5650f4e 0x2e7423d80750ab2) (w 0x1df40378069100a 0x1a602687bb00ba 0x138c595839708b9 0xdfc41e8543075e)))) (q (q (q (w 0x2062037c48d000e 0x151c31281b51582 0x5424687d9107e 0x1c4c26d82bc80f3) (w 0x11b437c86f50d6e 0xe5c008807909e6 0x170c21683731726 0x78c03789d7108a)) (q (w 0x20141d7810f071a 0x20f400a8543142a 0x1eec034880b091a 0x1b642b287a7009a) (w 0x1c02e877d06fe 0x20640d588fc8023 0x27943b1830f062e 0x12408781e300ce))) (q (q (w 0x16402a82670f76 0xdcc06587a71456 0x2e9c42285650b96 0x285440283af13ae) (w 0x20f400a854300de 0x1df41bf86d9091a 0x1f14003809700ba 0x25643dd40498022)) (q (w 0x1164065842d120a 0x2f3c3d3404d88c2 0xab40e886f905b6 0x10b42288b8f1762) (w 0x1c2c08840558b96 0x19cc27a80698d96 0x32c0a182190ce2 0x43c39e805518e2))))))) (q (q (q (q (q (q (w 0x1f1404b880f0fb2 0x202c5ce88050022 0x15602e877d0092 0x1543dd828b1455) (w 0x1402c805b009a 0x25c1bf86d9001a 0x1743be8b9d100a 0xe8c230404d871a)) (q (w 0xdfc36c804d0d2e 0x78c2e087ba809b 0x1b1c49e81f703b6 0xb6c3d3826714a6) (w 0xab40e181d10fb6 0x10f42288b8f1612 0x443e280970b96 0x22a42bd87a880ab))) (q (q (w 0xbcc5e3870710aa 0xc1c032881709a2 0x1f640e185530e06 0x1f14133880b101e) (w 0x78c356805e80b3 0xaac3dd827f021e 0x203c3ec8059115a 0x21241f140599016)) (q (w 0x19b44538b071192 0x26ec36386cb0212 0x99c02c82db14a6 0x203c3ec85650f4e) (w 0x201400887c5012e 0x1df4024880b173a 0x1f6c01f80cb00ba 0xdfc60a8c7101e2)))) (q (q (q (w 0x43c53687ba80b7 0x17e18089bb020a 0x205a02ac05500b5 0x16438382db00be) (w 0x102c01f87a704ce 0xebc3ed80cb0aca 0x15450a8461108a 0x1b645ce8805009a)) (q (w 0x25c02e877d06fe 0x1f14024880b000e 0x76c3bd403f8022 0xd0c0fb833b0f76) (w 0x1b1c27d893d1032 0x1e9c1338a531152 0x20140e181d105b6 0x114c5c782ad11aa))) (q (q (w 0x25c36c85cb0872 0x443e280491016 0x226a026c03f0972 0x22a427d88191ab6) (w 0xa2c58482ad05b6 0x14e4207836880ab 0x13d441888a70512 0x294c45486c30d96)) (q (w 0xd0a02cc1e304ce 0xab40e1827f18e6 0x19402c82db0566 0x99c3ef81e3163a) (w 0x203c02a87bb021e 0x99c01f84b9012e 0x12440580110f8a 0x2d2a02ac05d0efa))))) (q (q (q (q (w 0x1b1c2bd81090cda 0x27b45e388a91376 0x7643a8881705e6 0x115427487db0ec6) (w 0x15406580f901e2 0x25c40787d906fe 0x12e4024880b000e 0x99c02e877d007e)) (q (w 0x2b3a008c0110f8a 0x1d458287bb08ae 0x444028c6508f6 0x124405805d0efa) (w 0x4649a804d007e 0xfe27d858d1891 0x12640b82ed02f1 0x1361db8297073d))) (q (q (w 0x206202ac34510f9 0xde439b86c90ade 0x1f1417582670092 0xec2ab857900aa) (w 0xe5c1ff83b90a8e 0x10f4065804d0016 0x1744eb8ba70b8e 0xebc00a8011012e)) (q (w 0x150c24685650f4e 0xdfc003880b107a 0x7940ef81628017 0x1c3c3a3855f0d56) (w 0x16342ea864b0bde 0x17843dd403b85f2 0x189430b830f065e 0x144c3e2803b1032)))) (q (q (q (w 0xffc20080db05f2 0x12e42718b2b102e 0x15941c687a70016 0x542a183af100a) (w 0xdfc405848d107a 0x203c02e877d0fb2 0x2e0088007012e 0xcbc3558b1b18f1)) (q (w 0x14bc03187bb02ee 0x1f6457081050282 0x1f143878523101e 0x19ac49d880503aa) (w 0x203c06d823b0e02 0x2a3201dc7a70fb2 0xea024c3af15d2 0x201423d8049071a))) (q (q (w 0x203c3ec87a71276 0x1c0433584b90a4e 0xee40b80db0476 0xea024cc09121d) (w 0x1743be837f0aca 0x2c0088007012e 0xee008881705f2 0x33fc40284f319d5)) (q (w 0x214c5d987bb007e 0x24643a3873b0d56 0xec40c80db05f2 0x25c02e877d0972) (w 0xee40b800b0022 0x1df43ec82f90091 0x25c2688817101e 0x2e744028011102e)))))) (q (q (q (q (q (w 0xee02e800b0076 0x20bc48089f708c9 0xfe27c858f071e 0x964385869f1291) (w 0x2bdc33982f505c6 0x1940e388ef042e 0x37c40787d90f4e 0x4400585650efa)) (q (w 0x5ca024c05d012e 0x156299804d90ea 0x8a4338867300d1 0x5bc01082a480b3) (w 0x242202dc67b11d2 0x19ac0a4801d0036 0x93c0c5815900b6 0x1eec6ad89d10682))) (q (q (w 0x1f643e282eb00b2 0x2ad406f8019101e 0x1743be8011012e 0x177c27a84f909e6) (w 0x2c02484fb1032 0x20944d740498076 0x2e7423d852d072a 0x64024880518ca)) (q (w 0x44003805d06fe 0x298c0a040498076 0x19c13481050b5e 0x1e9c3b184750b1a) (w 0x1594205841707f2 0x23fc1ca8819075e 0x2e7423d80cb0a5a 0x1743be837f18ca)))) (q (q (q (w 0x1e01d8007012e 0x27443e280590f75 0x13ec40c85df0026 0x1f641c6840108d6) (w 0x16aa009c0db101e 0x23c2c58175031e 0x1a6c38d865b0812 0x1c2c6918849076a)) (q (w 0x19cc33d88e90e4e 0x50c3b1866b0cde 0x1f642b287a709d2 0x36c02485e9101e) (w 0x12e429682210026 0xec00388050e7a 0x1df404b80110016 0x163445a401380ba))) (q (q (w 0x2ad401d405989f6 0xa945298bcc80b7 0x84442482eb0dba 0x203c3ec805b0f8a) (w 0x19ac474873d0092 0x19cc38586710d96 0x50c334882f086a 0x44082800b012e)) (q (w 0x1c402805d0efa 0x19a4417885300b2 0x201400580970286 0x41402e877d000e) (w 0x1743be801101b6 0x1e6c08683c080b3 0xbac0a1814914a6 0x25c3ec87c501b6))))) (q (q (q (q (w 0x1743be80490022 0x19a43618007100a 0x17e3d2894880b7 0x1eec690881909f6) (w 0x203c3ec80db037a 0x12401d8011012e 0x1c402805d0efa 0x16c37f86690016)) (q (w 0x133c1e9817080b7 0x1a0439386dd0b5a 0x1c2c38282350846 0xb3c4c585b505a2) (w 0x16342ed8a0d1292 0x19dc690881909f6 0xc31f87bb0d7e 0x4240878cf90c8a))) (q (q (w 0xd1440787d9021a 0x13ec2c680a080d3 0xb6c3b387ba80df 0x1bc40c88771a42) (w 0x25c06d80690026 0xec008800b0092 0x1c402805d0efa 0x4e02d8853105e)) (q (w 0xa944248b990391 0x99c13188e90e16 0x36c44dd866b0ce6 0x10d4034c0db05d6) (w 0x1f1439e805b105e 0x12400388050026 0x203c04b80110016 0x1e63ec805d0efa)))) (q (q (q (w 0x136267804d1091 0x15425f803f0769 0x32c175804d0646 0x5643e2880f0fb2) (w 0xd046168c70807f 0x137c43182c4809b 0x93c0c5803f009a 0x25c2ef89d10682)) (q (w 0x16401d80110016 0x18fc67c801300b6 0x124084810f0f76 0x201403c810d0fb2) (w 0xfe02e877d000e 0x80c2ed81650d95 0x206427d80598b1a 0x42467c8645007e))) (q (q (w 0x4c3e28079021a 0x203c3ec805b10a6 0x20140058049012e 0x1743be8011000e) (w 0xbac5f684228027 0xf1427383b5009a 0x41408787bb1ade 0x14dc38586ab0f8a)) (q (w 0x12421b86471316 0x1f6401d801112b6 0x201402e877d101e 0x13cc0058097000e) (w 0x1cf4034403f8026 0x12404b880f007e 0x2c00388050fb2 0x1743be80110f8a))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c5e7806a807f 0x16e29b8835164e 0xf9c2b280bd07b5 0xbac065805b0816) (w 0xd042738581009a 0x41408787bb1ade 0x16440c803f086a 0x25c407837f0f8a)) (q (w 0x1954322864710a6 0x1f6402484370c76 0xec008882f12b6 0x1c402801309e6) (w 0xfe02e877d0016 0x14743a8845f1099 0xc7a026c61f056e 0x16cc2ee810f046e))) (q (q (w 0x16345068ca90142 0x240427988051032 0x1eea02cc34510a6 0x1c2c33981bd009a) (w 0x1aec01f80591292 0x256c21b86470c7e 0x25c40787d9105e 0xec008800b0092)) (q (w 0x1c402805d0efa 0x17a01dc01309e6 0x4440787d901b6 0xec37f86690092) (w 0x1743be8007100a 0x25c005801309e6 0x2e41684ba800f 0x22b2008c5430a89)))) (q (q (q (w 0x29b4180820f03a6 0xee18c8d168027 0xe6a01fc0e30089 0x1162418a1b064e) (w 0x11bc2a287ab02bd 0x103c58940498b86 0x1664f883ce809b 0x2612022c3bf0089)) (q (w 0xbac5ed405b840a 0x1104098847680bf 0x74c433835e80d3 0xf1c0708d5680d7) (w 0xe4203cc4450892 0x366a042c44f078e 0x135c21780dd0322 0x2e6c1154089879e))) (q (q (w 0x25e30d8ba1167e 0x16f42da8ba91981 0x26e4ed88f9089a 0x143c30e88430021) (w 0x11c2a140118902 0x6cc24d862b0a9e 0x2861b7862b09e2 0x11c5a48a3f016d)) (q (w 0x284577848d15be 0xba2023c62b0a4e 0x2b7c240808106ba 0x18ac29380470012) (w 0x120404080a8808f 0x105439740818c56 0x202050c4810c56 0x18ac24080a10f42))))) (q (q (q (q (w 0x2042b082228103 0x18ac18287948103 0x286040848d09c6 0x2a6246883d0aa1) (w 0x255441184b701f5 0x20f45d380a9087a 0x123405086d913ae 0x11c09d808109c6)) (q (w 0x6b44e540478c56 0x1faa040c62b09c6 0x20424780a1808e 0x2a6440877c8103) (w 0x28ba056cb0d0abd 0x2060408223008e 0x11c0408ca50fd5 0x36c07487748103))) (q (q (w 0x28644080a0816b 0x120c32487a1016d 0x20402387eb0c56 0x28402387e08103) (w 0x424c8804808f 0x1fe2023c0470102 0x2a457740819432 0x28c442b81508143)) (q (w 0x1bdc60b85fa8153 0xce46ac40b98bbe 0x23cc45d40bb989e 0x31609484630fd6) (w 0x33647d864504a9 0x163448088530289 0x3c62eb84c081b3 0x3ee083810b0c75)))) (q (q (q (w 0x25d2088c4d11671 0x223459d41418b7a 0x22743368390828b 0x5144b986c50d8e) (w 0x51e5bf840f081a 0x2a2c410812d0771 0x26e074809a82bf 0x4a40a980511721)) (q (w 0x2d1a028c47f01ee 0x3cc5e241638c46 0x3cc0eb82b282cb 0x5a6245880a82cf) (w 0x2f120b5c9c702ca 0x271c079816b090a 0x6cc60787d082d7 0xd64607416d890a))) (q (q (w 0x202c2458b4716be 0x271c0b5816d0dfa 0x69456987e482d7 0x29120b6c16b138e) (w 0x5ac094816d0366 0xcd41ad416b938e 0x5be195882082db 0x1f82028c0510939)) (q (w 0xd411741778996 0x2fc40e6858314be 0xd65c583050bfe 0x6941388a2516e1) (w 0x158c31786db0402 0x149c2f4810303a2 0xd2081c16b0bfe 0x25b4293897d0bfe)))))) (q (q (q (q (q (w 0xd60b585650206 0x271c0d28b370ad1 0x4ac5364103806a 0x47c09487da82d7) (w 0x303c5b582ba82f3 0x3220c2c48b035e 0x1cd40c08bf104f2 0x172c21f87af10ce)) (q (w 0x4a40aa804b047e 0x3262ff8c0f0772 0x322094c28d05b1 0x5940c2848b034a) (w 0x271c01a81030916 0xe9c5a28618806b 0x1404a89e10b8a 0xc0c3cc832901e6))) (q (q (w 0xd640aa409582c6 0x11041b886151922 0x5e423884750b86 0x1e641818329012a) (w 0xd4479852302c6 0x148c01a4095938e 0x3143ed40c9938e 0x2540b38b5f0192)) (q (w 0xd64e3803502c6 0x16b204acb57079d 0x643ed40c594ee 0x1fac046808f0d0e) (w 0x262c295865b02e2 0x574062840b081e 0x94c549812902b2 0x17c42e982db1602)))) (q (q (q (w 0x10bc3ec880f12ce 0x69419a84f509e6 0x1bac39386ef0d02 0x1d8c47c8745143a) (w 0x213c44e87010306 0x359c559408d806a 0x2dc45af81670fb6 0x1d8c04686a50462)) (q (w 0x1c043a28adb0306 0x1e64427889d11f2 0x13e427a84f30fb2 0x23601a81a5066a) (w 0x2d7c3ed8121120d 0x23440c40c582ce 0x1324065889f0b46 0x3472064c035085e))) (q (q (w 0x25a4090838d03da 0xca402b808d1076 0x104440c882f0ec6 0x296c06485a30dca) (w 0x1e642b280c50196 0x1c3fc842f0992 0x2d7c3ed8073006a 0x6bc0b6408d82ce)) (q (w 0x104440c87631526 0xacc06580c90b46 0x1fe4046820903a6 0x27ea046c035000e) (w 0x69429387630c5e 0x316182879910ce 0x65c26882db07e9 0x20641828817006a))))) (q (q (q (q (w 0x1f6a062c303018a 0x359c0368c5311b2 0x88c4358bde80db 0xd423181a50002) (w 0x6943cc806a8207 0x202c08185270566 0x118c4be81ce80d7 0x35c40c44103806a)) (q (w 0x29440258b5f110a 0x359c036814d04f2 0xd6c081803508c6 0x59c0d2806b066a) (w 0x6ec10e83650c46 0x694156828d0566 0x1b62b1842a8097 0x484051853d1709))) (q (q (w 0x74c19883b9041e 0xd9414781bb02ce 0x69415982ad051a 0x55c01783b88147) (w 0x28c03585cf170a 0xab4146828f06ca 0x12e02582b3034a 0x6cc45b8b9502a1)) (q (w 0x1ae4fa87eb0936 0x28e0d287991841 0x55c55f802f0115 0x237c1aa8273170a) (w 0xbf418187990652 0x118c03584a10096 0xbe0518443006a 0x24c1f38525016d)))) (q (q (q (w 0x75c2aa85e50aa6 0x2afc309827d0c2e 0xbf41aa82730486 0x2dc4182844309d6) (w 0x1ac46f83030652 0xbc2b1804b0bfe 0xf541f9888a805f 0x13cc4cc8b7f128e)) (q (w 0x90c20881970c2e 0x281446f876304a6 0xca4118880b09a2 0xb6c60885ff16e2) (w 0xc144b6842f0606 0x12c01780350ac2 0x6fc3c7402f80d6 0x17c45f0853a8147))) (q (q (w 0x1743f5410389a2 0xf9a0aecc2b0253 0x34045837b0756 0x215c0a6818105aa) (w 0x17c42bc81d70126 0x134448e8701106e 0x1fcc275875d0152 0x147429280b702ba)) (q (w 0x2afc30b82a709e6 0x231c13982430482 0x2dc419488df06aa 0xc0c16d802f0146) (w 0x12c182896d05fa 0x251448e402f80d6 0x1d7426885d509f6 0x30ac062408b8ffa))))))) (q (q (q (q (q (q (w 0x25b416d80350116 0x30ac405408b860a 0x1742045c08b0fe6 0x24e035880b10de) (w 0x1754051cbdd0bdd 0x3c37840a98992 0x213c013869909f2 0x26542ec83d50afa)) (q (w 0x1c044a38839113a 0x1d940c18411032e 0x132405488130f7a 0x3044045842f0126) (w 0xc144b682db006a 0x2dc4118802f00d6 0x17fc502804b0bfe 0xbe062880a804f))) (q (q (w 0xd42ea82db0145 0x12c182896d09a2 0x128420e83a88117 0x24e04f8ad707de) (w 0x10444a383d51071 0x1d8c0cb86f109f2 0x75c59282af0126 0x118c60881051ace)) (q (w 0xeb425040938462 0x2dc4049814d02a2 0xb6c217802f0f32 0x9c1ac835700d6) (w 0x25b4268803508c6 0xbe3fc804b060a 0x24e6b080070ad1 0x2ca45ca402f805e)))) (q (q (q (w 0x1fbc051c49f02a2 0xd64045802f0c46 0x1f92017c04b004e 0xbc01383590146) (w 0xbc405806b0096 0xf0c3fc402780d6 0x9e4a98026805f 0x149c4388b790fd5)) (q (w 0x3cc07683b90366 0x2de2025c9f5004e 0x3b41dc849f034a 0x232035c02701e6) (w 0x10443b18a011416 0x202c0d280c90816 0x1ac039804b0bfe 0x9c07980ed0772))) (q (q (w 0x22e013806b11a6 0x118c045822312d9 0x1ac01380f7006a 0xf3c2d1880a8117) (w 0x1ac045881911a6 0x12c01a80270196 0x1ac467802680d7 0x2274116875a8117)) (q (w 0x1f940bb8a0f1402 0x9c07b80cb0fde 0x22c21783cf0bfe 0x236025803500d6) (w 0x234051c5a30fc9 0x22c1e780270196 0x236025803500d6 0x188c3f780a3079d))))) (q (q (q (q (w 0x28c0d2808c8147 0x1ac02580270196 0x1faa013c0350116 0x10aa013c02700d6) (w 0x1a54013403580e2 0x188c1b18ba48097 0x33fc5098d2880d7 0x175448940718b1a)) (q (w 0x18b4311880c8117 0x122c08f8b76811b 0x271c5968a388147 0xe2a025c04b079e) (w 0x10e42458125047e 0xf0c3c1896c8153 0x12c1e140c58096 0x1f92054c0a90097))) (q (q (w 0x326025871d00ba 0x31b20aec05d0f69 0x32405489c7043e 0x2a606280270b1a) (w 0x17c2062c56b0ae9 0x1fba064c2f909a2 0x125c5b080a900ba 0x4ac53e404b8096)) (q (w 0x58e2428ad48153 0x5962bd84cd10b9 0x18845e48d6114d1 0x59e1a0828b0efa) (w 0xa2c3e9830d172d 0x6640b3877882db 0x1bf20b3c19114fe 0x6443bc41778332)))) (q (q (q (w 0x13c16341818332 0x281a0c1c1230516 0x201440b8185885e 0x3dc46988190446) (w 0x60c0a68b230196 0x6340528d5101a6 0xee20c1c12302ce 0x60c31c80f301da)) (q (w 0x6543b041838246 0x3cc0a680770332 0x1de0918183031a 0x25b2079c1230c71) (w 0x1fcc06b87ff030a 0x3b40bb8b7b02d2 0x1d8407980cb01ee 0x60c0b3880d032a))) (q (q (w 0x67203bc19900ee 0x27e43c040d78842 0x22042158a390322 0x18e41638a8903d6) (w 0x6040b3830f117a 0x208403b81330516 0x158c51940f38266 0x5a62ff81371166)) (q (w 0xb1c536856303dd 0x32c50441778516 0x131c3c287ed0786 0xb6c3bb85670142) (w 0x5b2050c28b0fa6 0xa2c4ab888113b2 0x24401680ae8307 0x1f5c0bf817b02fa)))))) (q (q (q (q (q (w 0x2bbc0b6830d067a 0x1b8c3e980a10306 0x1d540b48177025a 0xa2c2ff8781032a) (w 0x6040b3818d068a 0x64403b88bd01e6 0x146428f80b6805b 0x20e14a808280ef)) (q (w 0x1b7a048c6210a11 0x27f41e740a1826e 0x3ce49b83ce815f 0x182a0b3c4810a99) (w 0x2a141e74169890a 0x5de00a89c482db 0xf3a0bdc5950b25 0x104441a417d8bc6))) (q (q (w 0x26e17c809a82ff 0x10aa0c1c28104bd 0x21c21541858ace 0x1ee03d842a810f) (w 0x10aa0c7c1ff0855 0x7cc0f7407f80fe 0x6960f98276833b 0x26b20d7c2f317d5)) (q (w 0x5421c850f073a 0xf1c1b441b588f2 0x1c2c04a8bb115a2 0x34407086ef0df2) (w 0x10bc5a18d7b0c12 0x2560cf810f175e 0x357402dc2f300b5 0x19120ddc77d101e)))) (q (q (q (w 0x119a08bc7cd022e 0x11c20dfc3151346 0xd9a0e4c4770742 0x2ef41e880bf0082) (w 0x46441586a911f2 0x24a433581490082 0x20aa0e6c0bf01c6 0x73408c817510fe)) (q (w 0x24a433581490082 0x22c20e6c0bf01c6 0x7c00d829b0b7a 0x2244497401b803a) (w 0x7340b9867d115e 0x24a433581490036 0x197c0fa401f81c6 0x19e433e88311122))) (q (q (w 0x2c542cd860c839b 0x1d4c5de83d117f6 0x73e35786b7113a 0xc740e781e71195) (w 0x73e17182f50d32 0x214c46582390c19 0x2fec37786e50d6e 0x56c1d983b1095a)) (q (w 0x38c0e681cf02e2 0xbd434c831d0cea 0x2ac29841cd85c6 0x2ae32b8b15011e) (w 0x5c405583cd0a71 0x1bbc44e86810e02 0x7342da82d10892 0x19d417a80e30292))))) (q (q (q (q (w 0x20c40dc82a08157 0x2ac335866911d2 0xa0449c80fb0d06 0xb8c07181070216) (w 0x2ae0c9801f05ea 0x3ee09288f308e9 0xd40c78c1d0771 0x135c0dd418f80f6)) (q (w 0x1b3c34c41b98fb2 0x14443f841bb8ae2 0x73e04c819c839b 0xce1f280330aad) (w 0xee20e8c07b1919 0xe2a0eac787176a 0x2f4c4d341d9806a 0x46a0f2c4391722))) (q (q (w 0xcfc0ce411b8242 0xee41498aad058a 0x54c03e808700e6 0x183c2e840738256) (w 0x2d942398ce50592 0x67203ecbd30256 0x1b419f860f191e 0x4ac2e882c7058a)) (q (w 0x2cf420286108243 0x60a0a9c523024a 0x15ec36e869b001e 0xbb42f785f10bae) (w 0x10f45b183b88307 0x10e400541e98b96 0xc340ce82c28017 0x162c2dd898e83d7)))) (q (q (q (w 0x20c44808d291576 0xe242c441ed83c6 0x7ce5b98b9083df 0xedc1ee82970735) (w 0x7de01c882483eb 0x42e08583f10725 0x13cc239838d00e1 0x1c621c8be5026a)) (q (w 0x26f427981db1615 0x1634480885314e6 0x2df457d8a34826b 0x7a452441ff90a6) (w 0xee20f4c0f71712 0x2cca100ca2b1756 0x4dc4108135061e 0x99c59a4209805a))) (q (q (w 0x85e47b86068423 0x6720f9c43903e5 0x4c455682c5048a 0x165c0f441318526) (w 0x49c08e83b883d3 0x8660f1895c824f 0x199a10dc64d1015 0xb94141421d8526)) (q (w 0x47608e821c843f 0x9745818d2d19d9 0x1940e386e6843b 0x36467888e2838f) (w 0x340c1a486c310a6 0x33206cc58d04ce 0x19c436281fd027e 0x1a9c35488e90d1e)))))))) (q (q (q (q (q (q (w 0x191406c81c50ae2 0xee2066c267038e 0x110425a8aa31782 0x139426e80b681b3) (w 0x71602387c0827f 0x101c416880301b1 0x12042878685027e 0x462ff8011077a)) (q (w 0x5a40b1894f016d 0x4fe04f81ce81b3 0x58e2858515016d 0xd601a807b0771) (w 0x363203dc18f02a9 0x23aa0aac5230682 0x185430b85c317ea 0x1fb20b4c3350a46))) (q (q (w 0x9ac6ce418f8d2a 0x4630e8010839f 0x21220fec54313cd 0x52c3f442298326) (w 0xb020a5c207067e 0xb2416286191336 0x8b62e282078296 0x6243c6813f014d)) (q (w 0x29e09b815501d6 0x11d42e1838d03d9 0xd0405340eb88e2 0xb2c124819c814f) (w 0x67209fc2510c32 0x172c09f4155848e 0x304c67e85aa845f 0x3632119c58b0e32)))) (q (q (q (w 0x294c67a818d061e 0xc441198618846b 0x99c1a782ef061e 0xee446d8be68467) (w 0x8dc2528be2846f 0x269211cc5ff0772 0x172c11c423f871a 0x9060f18a608473)) (q (w 0x4ac540822f08e9 0x17141978206845f 0x752103c12b0cce 0x14c0aa42459496) (w 0x1ec4013876c80a7 0x741888c8882ab 0x94e1728ad884a3 0x19143e681071775))) (q (q (w 0x87442c41079822 0x3dc2f98050843b 0xee2028c47f11c2 0x8b4162412f825e) (w 0x3d41dc422d8bfe 0x11fc07b83dc84ab 0x132c3fe42578872 0xd2c461803e84bb)) (q (w 0x2bc41f5403f862e 0x97e38587170ea6 0x265a01fc03f17b5 0x24c3fc42618af2) (w 0xc2a138c4cb04df 0x186c03b80b90b0e 0x17fc432822b110e 0x9ce03682708457))))) (q (q (q (q (w 0x209414b8b9d03e5 0x9d628d8bd483e7 0xb1213bc4b90bfe 0x17fc19e820f0522) (w 0x9ee26587f884f3 0x23a43938571044d 0x89e13386c50d92 0x89c393858f1825)) (q (w 0x2b2401742278d92 0x9f613884b90196 0x12e43fd8b8d17a9 0x2f541bf87ee84ff) (w 0x235a141c4b904ba 0x14a401d8cf11a46 0x89c42988e9081a 0x6641a886c30d8a))) (q (q (w 0x99c26784bf05d6 0x9dc3fa87cf0b1a 0x9f413f822b0506 0x134413983450972) (w 0x172c03e403b84e2 0x122c2b0812b0242 0xee265803a80fb 0x11f4564803903e5)) (q (w 0x12459e41218872 0x143c2a285431006 0x15fa024c6210122 0x4c20f9c7a31372) (w 0x148c0534131801a 0x9c62b68284814f 0x1fca024c4830091 0x9ce51c8121194a)))) (q (q (q (w 0xc3c48081cd10d1 0x2344361858d0f6e 0x99c52987fd17b6 0x120c17684630092) (w 0x1dd406d806d0322 0x73609082730fe6 0x33c40dd831903fd 0x214c4748899090e)) (q (w 0x1b0c36287e5020a 0x294c2c681c71376 0x2034175880904ce 0x7fc0c287e483ff) (w 0x135426b8a390456 0xd1425c81810ef2 0x329451c418581d2 0x73426b818503ff))) (q (q (w 0x1fca0c2c03b0972 0x7520e6c5ff04ea 0xe400a854116ee 0x30ac0958439049a) (w 0x7562ff848b0786 0xc3c0ea8b5d0f6d 0x28e417582190a96 0x1ff20eac1cd194a)) (q (w 0x73402481d50ed6 0xd45c040498bfe 0x30ac07783b90a82 0x10e41268ac90072) (w 0x1241e185ff0916 0xc641dd4039839a 0x33d46918a750626 0x4d436186a10e42)))))) (q (q (q (q (w 0x99c10c87b90256 0x203417580e90916 0x135c51c822b00da 0x1261a284b909aa) (w 0x2d4c0e6c4d71471 0x12e40c280390092 0x2cc43dd40398076 0x135c01287f90093)) (q (w 0xe4407803b1016 0x89a012c039117a 0x7f43fc84a709aa 0x151c20587eb002a) (w 0x202c28880db0fb2 0x22f452984b90076 0x17a401c82eb0efa 0x202c0f987630356))) (q (q (w 0xbac3be80db0076 0x12043f541858072 0x614012881683ab 0xe401d880b03aa) (w 0x6162ff8b10804b 0x7540f9c1f708b5 0x135c3fc84390e12 0x61640c8185102e)) (q (w 0xec4058511004a 0x1eea012c0390972 0x36c45e8b3100be 0x7f43f541f78efa) (w 0x1fc019803c844f 0x1fac46d888f06fa 0x1b1447482a50386 0x89c0d587630f36)))) (q (q (q (w 0x11d42388a3b0b8e 0x2f6c3dd81370d62 0x22f417581f701fe 0x17fc288877d01b6) (w 0x9425c803b1016 0xec40581d50072 0x12e428881850072 0x9601c803b1016)) (q (w 0xce082812b1499 0xf63fc80150fd5 0x69c0fe89e901a5 0x121423a8a3b090a) (w 0x12e4288803d0066 0xec01c880b004a 0x1fe2ff89a8807b 0x1fe438488c102f1))) (q (q (w 0x206403f881709ae 0x202c0128485007a 0x9625c803b0072 0xe63e184cb0f81) (w 0xee0e681110fe5 0x132c23186e116d9 0x193401282770072 0xf63bf87748073)) (q (w 0xe601c82770075 0xee405827b0126 0x21f44f440398072 0x7cc14b84751972) (w 0x10e429384b908b6 0x135c3fc8479002a 0x943e28047102e 0x7f8072))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(3,16644743369),(4,1139534415212847257),(5,633902378470289150823752196309),(7,14647106643980540108804),(8,9408979012007084236953),(9,9334890271443910836276),(10,123709488275657),(11,720660062951604240),(13,227806659116024778670326489093),(15,16118755643527019778630344752138231831),(18,118203741642805),(19,12953264180),(21,1646632),(22,100609676443681),(23,1736788),(25,614083244893736702591654961205),(26,84122438541352),(28,123159731478581),(29,1117015867319361589),(30,9298113859840010592280),(31,314462765019847563847076847648),(34,1121520016971981000),(35,16980385985),(36,1117016417076158518),(37,16711688345),(38,122408425186410819356336194),(40,9482765982804229693492),(41,11208351785),(42,29319919527904768096944148),(43,1148524020133584948),(44,5839167541),(45,2555893127109860622025570702794772),(46,14295834777),(47,4685765758938131988500),(52,999917328065290387),(53,77078208478886550144565408),(54,2039848),(55,1860056471602651158),(56,5050854846393858945159117473767465),(57,77076990962256885499240596),(58,968391031362994228),(59,140202699579596),(60,6896281736338511092681136528801817),(61,7969817686545534205992),(62,1148554808607039641),(63,9150584977884915146805),(64,1013428127887007828),(65,139101174456467),(66,56497869158019043824793587025449263124),(67,110511187370024),(68,391859901187940377),(69,1711437685778456629),(70,1157562006384918624),(72,140204444491995),(73,2031829),(74,20771337609743962485371081084346114073),(75,631425893781122042577962041506),(77,4612100396326914105397),(78,539804728798110070748749037703),(80,100615448461398),(81,1121514518138265747),(82,123708950913159),(83,1148536114761695273),(84,77076953924637605676392500),(85,1416241615949024690923046359754548778883014660),(86,108207052182773762571419671),(87,186922815889433),(88,37782326356629839856009236),(89,6493907013966452818001),(90,116558433525781),(91,14631420108),(92,77380661434345523942768693),(93,77380661434338376513061026),(94,124807321936022),(96,27808430090395965521657881),(97,1860087259941552215),(98,65289927318518354616254617),(100,1711436585126076469),(102,1416241610797718517814644385281830349051150342),(106,1144014920800567422),(107,123709689569425),(108,9408852905718953025689),(117,1022615549662051804130683838505),(118,84122639949876),(120,1711436583985127484),(121,4685909891720541372436),(123,117108257234996),(124,117107988668468),(125,999917328065044566),(128,954845044417790005),(129,940940819941138011715136880686),(131,8215069165220513699564082417418244),(133,98530959567314886861201431),(136,138552692973661),(137,26296350433634148407255060),(138,423386195876323347),(139,1002834193910409017964586123268),(140,25994340335139282386731012),(141,10268893316),(142,1148524020133732499),(144,9187469458837173633077),(147,100615582834820),(148,16644743321),(151,118207634522244),(152,118209782112297),(154,15237983500613383798911),(156,118209782145156),(158,4686035998007800537113),(159,5172633486053544296781800698724393),(160,27808430027330176501858324),(162,314470019017617731374547206164),(163,11601895931595803427633486729926817078091685502996),(165,77078245372369198998896790),(167,1265541735216627734),(169,9445881521097720651929),(170,819690320177823768),(174,117110203424822),(175,104465886642228),(177,77379554494590914934702240),(178,572025878663004237),(179,9445881507353758081184),(180,9445881502405955748033),(181,968374536943902772),(182,572004987136606233),(183,869295344269312052),(187,77380439947316950917095584),(188,1117010915356762244),(189,38388006958742391747002426),(190,391859898973102102),(191,436900845264011281),(192,123155503390753),(193,34712057827478863932476069913911183876064002015236),(199,138551887568949),(206,95668719894569),(210,864788446912544809),(215,38388006895682650913644599),(216,8302034753246343667857),(218,9408852905719825440902),(220,9150269676980919771201),(221,419245489859174322372326456263760494624772),(222,10330568524685056933913),(223,67958505452747866653790152214800703496),(224,1720444883154100286),(226,1139534415010627648),(227,18135842865286574613102597),(228,8191322758109136986262),(229,1315111018065862660),(231,1657385142521962513),(232,8301994206003068969000),(233,11611185204),(235,11074052148),(236,7969961819875551797288),(240,3062407236757427003399),(242,65289927318518355086205078),(244,972894629782560820),(245,623979815249787189706007560233),(246,124830999840710011491115049),(247,968391028141760564),(248,202315508604969),(250,534854480019734616606116085813),(252,4685909891718528180249),(255,136904298913916),(256,534855084593225797074047615108),(257,122113314269300151913193504),(258,8782595357053916196466676484743188),(259,77077212323181371967422617),(260,65289927183370225700995120),(261,13023815693936053395461),(263,102266259734690),(264,2398355982998460170262),(265,114859759342597481028755488),(266,11363433067675876794373),(267,38387896273750158727315488),(268,571992890495377449),(269,1835104),(270,67132504925766283405657929528910331936),(271,1387177408666705940),(272,436899197472735254),(273,139104865665236),(274,227057674731558),(276,193520556679193),(278,9408839394919399743638),(279,42374213517755773736388148575998255145),(281,500948818400086300903780481225470146584608),(282,792358703388015726985113731113),(283,67103316034430047842615428),(284,5030592245946530158927224924946564),(285,1878069770600226836),(287,9408852905719624179783),(288,7261407198560597359018566362693673),(290,65289004846184688071655570),(293,4612122915423690072089),(295,1958031),(296,262462935697606835859867607049),(297,1711436584052023349),(298,959350843269857414),(299,968391031631585332),(302,1144030862041161821),(303,1945624864522625056),(304,8744252140229961056288),(306,1441220604597706769),(310,1148557008301646014),(311,2031700),(312,487301963527333080978906213915630516903940),(316,100616992293014),(324,1396163716931960851),(325,12282388532),(326,12550823988),(327,12013690932),(334,15385147558008749203492),(340,98417364869172),(341,103366039732276),(342,103366039601204),(345,103365100077108),(347,1148557007093506231),(348,77380439947316950245572761),(363,67103426629303556386209934),(366,11363577191111498047513),(367,1819512527936528430),(368,15089999660526313381934),(383,1010196854899879905402200621122),(384,1139514621251829812),(386,139101174472756),(388,139100905906228),(390,138551351550127),(402,262466260059102798556430442500),(405,869299743725207604),(409,2031656),(412,1148522920622260386),(413,140200551743650),(414,105015642783906),(417,1333101227520892964),(419,10330568516987066195975),(422,38386863053418398358962193),(425,9445872482560169492625),(437,32039670540121858879045636),(438,572025876515315765),(443,178125984538628),(451,1062973770631782452),(453,972895729965277320),(476,9798992004),(477,4575283464424686731308),(481,16711843924),(484,911156513342669235277688864812),(485,7708187255893969360900892949758017),(487,8322211925),(490,4612240021110173220910),(496,4685909891719199383593),(524,1121520015696404532),(527,9408852906269715611783),(564,563003286044172353),(585,136903762026582),(596,1531276106215891012),(597,1531276106215890964),(599,6567725519855788933144),(606,4612122919274396745760),(609,1148538315932745878),(628,3579082704007037354001),(631,77380550627778094438146208),(641,109961364021269),(642,311992929939422362203222278210),(645,9445746396066469290144),(649,309512817513543179895493099540),(669,940872212810579066202964328494),(677,4686035980413936566313),(680,5192923324204827137583255053860917),(696,11363487112520941248532),(699,1148555905367113890),(706,1017926228882333748),(715,100615582687284),(716,572024226576769071),(718,1819512527668027438),(719,1013428127551529110),(720,16040706222),(722,945844527621523353362957705265),(735,1139534415213011077),(767,163),(769,130568674428267821642678304),(770,2576128491667288936085707345477676),(796,100615381483572),(800,4612122914324513988633),(801,1751958533056086060),(802,1823994134176776196),(805,15385147558008749203476),(806,16711942240),(807,1135043459766722610),(808,176478864670768),(809,1860020734655873062),(812,117112150016197),(813,3350797),(817,61147003097276738152841103681773731881),(818,968384433085481113),(822,3449113),(825,3547417),(829,3416349),(831,3514653),(832,3547421),(838,2892073),(841,3547433),(842,8389304373),(844,1783483730447679532),(845,14942340130748496445506),(846,1819512527466643500),(847,1842030525603495980),(849,844313494799583576927473614903),(850,37782953658532082238308398),(853,3547445),(856,999917878961954963),(862,8302025744948517314766),(864,109960961769604),(870,3547457),(873,3318097),(884,1012754948353597334298070089753),(886,4612100396326712680473),(893,1148554259522584769),(899,563003285104500784),(902,1387155418836820021),(904,3449191),(905,3481959),(910,136904298897601),(911,4612176960270029594628),(914,65288746569257355052261526),(915,3481969),(920,51177427936563469212387987540404125700),(924,1153060607526371541),(926,436896997912608790),(936,139103053717710),(939,4612068860133399461920),(940,1116993323170717828),(947,3579060196456274501657),(948,28412966764657727915630614),(949,9187491979584224272546),(963,972878135564640392),(964,544758907138869153592584994868),(965,8117526774611486359576),(968,1148536114761842854),(971,77075773310452154306338839),(977,10330469437794794242065),(982,9445746397715736666272),(983,106114818875444),(985,38385793128747475226927136),(998,14942245541958624911366),(1032,1139547610023633044),(1034,140202699489480),(1037,9371513496330056687701),(1039,309514329740841444447195701270),(1040,104465886789684),(1043,3468379721567112994823),(1048,3383607),(1051,3416445),(1059,56494725384528361937416607972364173316),(1060,193520556679200),(1061,900819986870902807),(1063,1531277205459083284),(1064,1148536666665402521),(1065,3383679),(1070,572025879401300048),(1071,1387177408264028185),(1072,1387154319325175833),(1074,1148557009912430812),(1075,106115691282594),(1076,108207052182773767941316718),(1077,14563876948),(1078,14563311640),(1081,14563409944),(1084,1139547609352544449),(1085,3468402264857574031380),(1088,139104932864213),(1089,11806353092076122742801),(1092,1148557007965921332),(1093,29319919527919614859722784),(1097,8191322753160596349081),(1099,71632433903906023513784337),(1101,140200014921878),(1102,3416405),(1104,563003284903133216),(1105,1245208),(1106,229256563695669),(1107,3514721),(1108,29319919527907518755242016),(1109,1715907196182929440),(1110,103366375276596),(1111,3449173),(1116,107),(1118,136349642924065),(1119,4686035980413936566320),(1120,990910679572750469),(1121,2629943),(1122,38385793097219529056239648),(1126,11363577185613537116185),(1128,4686035980413936468000),(1130,97868145918004),(1131,262470492037476332793191841836),(1133,7933005284632488460420),(1134,37782916774043986845573152),(1136,990910129816936500),(1137,262463237744544753136515039236),(1139,77078208487905295748047000),(1140,3416373),(1142,2793781),(1143,1261030437799796741),(1144,119310501748822),(1145,14563876950),(1146,972895731106521223),(1148,3514709),(1152,3383655),(1153,4685909893919564873760),(1157,2080894),(1158,9445881507353825247385),(1162,1391681012522254396),(1163,4686035998005652791321),(1164,1711437685778554933),(1167,7969898769480768733329),(1168,104465886814355),(1169,9482747966750613733440),(1170,3121473),(1171,38388006873149807692054560),(1172,15384998935372755279892),(1173,1148548762098712766),(1176,4686022485559650959430),(1180,14647012062339038109700),(1181,479164098140097501676431540506424969994260),(1182,3449129),(1183,1661854653530554376),(1187,37783433305410893599178784),(1190,210015244476503),(1192,4686035998008270356560),(1199,11806488200064608370720),(1200,1711437685778513980),(1205,563017030140698686),(1206,2064508),(1207,19647332235247982129446932),(1208,37783433305411993916112928),(1211,118211393167513),(1212,1711436586065338413),(1213,3121433),(1216,9445854485206171025560),(1217,7139670653093635900643494749847556),(1220,9408979025199075967028),(1221,15053020599039849799746),(1222,4686022494354066038822),(1224,1148554259388358860),(1225,563000535318634528),(1228,3984933619668022067232),(1230,103366375022644),(1231,38386863053418398359035936),(1232,109960827248721),(1237,1396146124611723286),(1240,1585335794821480473),(1241,1148557009912258713),(1242,140203706245310),(1243,10330424401798990340103),(1245,19647258394216945212899348),(1247,8117549295912521187534),(1248,118209782366271),(1249,999917328065019987),(1251,1753174),(1252,1855551772463710233),(1253,9445746396616225054880),(1255,38388006873149807557795872),(1256,1148555359906676919),(1257,10330559516384881221654),(1258,4686035998008270037024),(1261,15790975927630359339028),(1264,97866468073524),(1265,4612235510914549719065),(1269,972895731307413637),(1270,1441220604597764121),(1271,3911115112128344268804),(1279,9445746397716005191873),(1281,140754200305879),(1282,1153027618351751220),(1283,4686035991410395062292),(1286,210015244730462),(1288,4686036005155095838768),(1292,136904298913985),(1294,208915598639149),(1295,1261037034399735816),(1296,4686026997953894735910),(1298,1153027619224346784),(1299,4686035991410395021337),(1300,16711598134),(1301,7342628397935618048132),(1302,9150431837905331732532),(1307,4686022494354267365417),(1308,16913473660),(1309,1013430327178879126),(1312,13423403151),(1313,17047691390),(1315,9335065929974743187604),(1317,972865490711134341),(1319,12987070831177568526368),(1320,103364026220596),(1321,1441187618913329184),(1322,1148524020133937318),(1323,4612172453920750510105),(1324,103363288014900),(1327,124807187562548),(1330,38386973855493776128262164),(1331,1715931934858985494),(1333,2555846082668395386435645477584962),(1334,100617059221556),(1335,38387453479834795660148768),(1336,1333088032240377873),(1338,202318663221296),(1340,1612398075388026921),(1341,1148538315999994056),(1343,140200014716980),(1345,136904298922177),(1347,9445746381770133438626),(1348,116558434312327),(1349,104465886666804),(1352,1121518367436087494),(1354,972878135564640404),(1355,1333156202632568873),(1356,138551887405117),(1357,118210453495986),(1358,140200014921881),(1359,1117010918040322100),(1360,138004548583588),(1362,6896281736338326593711902633959430),(1363,118210453495860),(1365,1585336894333083680),(1367,106115690905654),(1368,959350843269759108),(1371,140204712845505),(1372,75263823593770421912248452),(1379,17614238573116593933007787372035751940),(1382,1585320400853245984),(1387,972861642084851764),(1390,136353871487108),(1393,1139508573870653492),(1394,1711436584052072507),(1395,10330559509787811454981),(1397,1153031468722061328),(1401,4612235516961259929625),(1404,968378385771675814),(1406,1139534963693428788),(1407,76170591758970140204089492),(1412,117109934825524),(1417,122408425186410819356295234),(1418,119688342092277903713206338),(1419,122609976541310),(1420,140202162446388),(1422,14508622639543973983731720),(1423,1148557009912316094),(1424,1585335794821480513),(1428,7969898751338826735668),(1432,123709488275639),(1440,196819158425641),(1441,4611978784842451255318),(1443,140754200223897),(1446,140204444491992),(1449,139104932864153),(1450,9335065929974743072916),(1453,1932097572160774176),(1456,140204444418241),(1459,1153060609606516909),(1460,1148557009173881015),(1462,139104932790465),(1463,1387177410411552821),(1466,7969961829224554872966),(1468,972888031169290375),(1469,118757524643975),(1471,4058720595962860273696),(1473,122060287959187),(1475,309514329740872988338164072470),(1480,972895731307823254),(1487,77380661294713593589498018),(1489,10478448742390829416468),(1495,4612122917624860639254),(1497,1387141674270367764),(1498,104465886683271),(1499,1148555360644874433),(1500,549711271832923659125763883158),(1502,1531277205324726297),(1505,1387155418501275701),(1508,1153061708313141438),(1509,16711352344),(1513,972895731106570390),(1515,8194885793540530675556662273974297),(1516,9408960992110882447510),(1517,38385793119740276307656724),(1522,1121518367436087431),(1527,1585320401456799761),(1531,1441187619047702553),(1532,123709488177287),(1537,76776087826061569155399833),(1539,77380661294731738014662809),(1541,8302034753247350751385),(1544,67),(1545,1657385141381111849),(1548,120411020517526),(1549,100616455241780),(1553,108211405136925975881498644),(1554,16711860310),(1556,140204713124056),(1561,1148557008301646025),(1563,900803498021822473),(1568,77380439947316950446899353),(1573,38388006954232195318456352),(1578,8302034750497363517593),(1582,999917328870719671),(1588,140204444491991),(1598,1139534415213011092),(1601,15237433991081509568537),(1603,89471283784231328468238340),(1611,1121515609998917656),(1614,11806353092076257017881),(1616,1319590975911280644),(1618,139104932864215),(1625,15238406781245405315094),(1632,1387155418836803634),(1640,1396149973036736553),(1641,210015244755006),(1656,1720444884026400827),(1663,210015244755038),(1665,14905541226988472623148),(1683,9445881521098123124919),(1684,1612349144436236329),(1685,1657384041869484073),(1686,14905446628856175190060),(1690,1143997876692230165),(1697,72241508932129015689560210),(1705,1008906931979452512),(1707,3911115110478942609412),(1710,136349643087893),(1727,1153061709319626942),(1734,9408965499557256626326),(1738,2535563671855448907461402672087084),(1739,1585320401322582033),(1748,1139547060267884750),(1750,16711680064),(1752,1261043631469543444),(1753,1153061709319733421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e283850d0d79 0x205c26b87f90972 0x1fc01287c5008e 0x135c3fc407f8072) (w 0x18b424189fe81ff 0x144401c807f0972 0x135c3e041858072 0x1daa0d5c4b90242)) (q (w 0x6ac0ff41c38bfe 0xe403f8025030a 0x6160bc8bd280ff 0x55c0a8811f0069) (w 0x744558403580fe 0xd407f848503b2 0x2440b81b3090a 0x943e2807f0076))) (q (q (w 0x17b40bd8d28806b 0x11d4668838d0636 0x34c41889010e8e 0x17545d986a10d56) (w 0x36406288190f76 0x12e406580f502f2 0xd40d984851822 0x1fe400a84c505f2)) (q (w 0x1fc004881709ae 0x1e2c01d80250f8a 0x118c26b87f90872 0x2440b813b0972) (w 0xec01287c500fe 0x135c0e187c0806b 0xe402581ff0972 0x96012807f006a)))) (q (q (q (w 0x82c33980ab0285 0xd606d81930e16 0x206201cc0830771 0x24545d9403b956e) (w 0x14cc105893880ff 0x1a6434e8b13103e 0x14e42188a6a8107 0x1c2c2248acd0a66)) (q (w 0x2ae3358673113a 0x14e401483c706d5 0x1c2c4668449089e 0x19ac33988e9113a) (w 0x784224402981c6 0x1ba43358029113a 0x14e427e8b151316 0xd45668aab0a66))) (q (q (w 0x274a014c19301c6 0x38c494801f0cd6 0x2d6c6ab401f8326 0x5142ad84fd0e2a) (w 0x10c410a858d11c6 0x113c2de85b90866 0x203c474889d0892 0x1fe407181930fb2)) (q (w 0x5c201ac2e305ea 0x2fc377808f0d02 0x262c08c80850cb6 0x14cc29c806309fa) (w 0x274c0a48acd1556 0xd4335870115ce 0x38c274801f05ea 0x1f643fc80290326))))) (q (q (q (q (w 0xec2318025101e 0x1fe44058695102e 0xccc3be87c50126 0x67c17580c0806b) (w 0xccc012880b011f 0xd43be80930ff2 0x175403f8048806b 0x1df406d80251032)) (q (w 0xd4023881705f2 0x12420f81b48093 0x12601a84790872 0xd40238695102d) (w 0x1263e280490ff2 0x31742e580530595 0x28ec05b40539482 0x83a05fc4810b3e))) (q (q (w 0x17fc43340c18bfe 0x3662ff8576818b 0x2a1a07ac5ff0671 0x17fc18040ff8bfe) (w 0x47e2ff8b9e8233 0xd4a0abc5ff0679 0x17fc4c441718bfe 0x5ee2ff8ab882f3)) (q (w 0xcea0d5c5ff0655 0x17fc51541b58bfe 0x7362ff8bb88387 0x28120e8c5ff0f11) (w 0x17fc00941d58bfe 0x7662ff88da8027 0x25a0b7c5ff02dd 0x17fc03540978bfe)))) (q (q (q (w 0x2ee2ff80ba80d7 0x802054c5ff0151 0x17fc0a541e18bfe 0x7ce2ff82368297) (w 0x45a0fbc5ff040d 0x98c12d873111da 0x24a4362820306a2 0x8c1e88324822f)) (q (w 0xd2c0b98175059a 0x9ac12d86c50cfe 0x1d5c04d88a513b6 0x205c175880f1326) (w 0xf445a081ba8047 0xa94010844d0b76 0x5d44308cc105ba 0x240433d88e9113a))) (q (q (w 0x203c52986c30d8a 0x38c45e82eb0666 0xd43f580150ff2 0xd601280490efa) (w 0x2f4c60c8751137d 0x14c0c440498872 0x1f14043838a80a7 0xd43f580878912)) (q (w 0x6ee09a87208137 0x34a4279838d01f5 0x4d445387bb0a6a 0x16bc390872b1202) (w 0x247c3b1819704d2 0xd4244802508c6 0x49401a41978b1a 0x1d8a0cbc19703fb)))))) (q (q (q (q (q (w 0x7f40cb8411123e 0x26c01d80350912 0xee40587c50fd6 0x26e23184f301f5) (w 0x1eea043c0870069 0xc3c1c688931a52 0x33fc66984f30136 0x163439d890110a6)) (q (w 0x90204dc0351232 0x17bc2f880f10af6 0x1c3c3a38a1d04a6 0x1eec5e188a50d56) (w 0x155a078c2f90fb2 0xdc3b1837b112e 0x264405e818d0202 0x1994039891f09e6))) (q (q (w 0x4ac0fb811d065e 0x206402e87f901e2 0x1f1401280870136 0xec40b80350912) (w 0x62a01bc80b0fd6 0x18640b9824f02b2 0xc3c33f81250a46 0x25bc40c86a90bbe)) (q (w 0x3a401f870d0046 0x118c14080070ff2 0xbac0cc8035004a 0x4d439081ce800f) (w 0x12240d187630b1a 0x8b2011c0350256 0x8c40c85230682 0x1c3dd812b0cca)))) (q (q (q (w 0xd440580370fd6 0x21442e1822e800f 0x8e24485230682 0xde2c681bb0b5d) (w 0x28ec0d382d700a5 0x290424286b10256 0x59a01dc51118aa 0x2dbc3dd403f8c4a)) (q (w 0x22c3a386650d56 0x6cc40b803f1032 0x1fe401a87c50012 0x6c43b14009802a) (w 0x167c0ca85111b52 0xdb40198bdb102e 0x543fc80e9006a 0x193a019c00905d6))) (q (q (w 0xd401988190022 0x1c3f580150502 0x14446d48c0a8023 0x1eb2019c035090a) (w 0x214c50684f3034e 0x18c404585d50e76 0x12143008033102e 0xaa019c345006a)) (q (w 0x1fe401988190046 0x106c2cf8009002a 0x1eec01a812b017e 0x1e00387eb0022) (w 0x1dcc3e582eb003d 0x6c08b40098fc2 0x19ac6d881490082 0x20243f982eb1252))))) (q (q (q (q (w 0x2d400487790faa 0x1b400340098302 0xb9417b80828023 0x562ea807f0b32) (w 0x7c412c81df127d 0x18a40b887b48037 0x1f2c00487bf0052 0x38c274875b0fce)) (q (w 0x51a004c7730fc2 0x7e071819f04ce 0x118c23e84830011 0x227438f8aa48013) (w 0x6c391806300ca 0x13f427b88d703e2 0x6e4a8816510ba 0x1ed4196813700a5))) (q (q (w 0x1f2c625801509e6 0x235a00ac0e30fce 0x11242dc84311682 0x1d343a7889d0e22) (w 0x103c00a852b19fe 0xb9417b801b081a 0x6a400487ed0c82 0x13a43ad801f0f7e)) (q (w 0x1f2c3f380e30b1a 0x1f9423e87e10ee6 0x9400887ef0906 0x148c04b4009800e) (w 0x2adc04787be802b 0x1dcc3f0818f0037 0x2400887e508fa 0x2600380250906)))) (q (q (q (w 0x8e196813703c9 0x29ec005c61b0015 0xce31181688053 0x2da01ac1370091) (w 0x10e45c88bd903ea 0xfa41ea403f94f6 0x1c4c53c8a908083 0x26ac3a886b30a42)) (q (w 0x2402481050242 0x14e003858d0022 0x2402980350f69 0x7c5b687be806b) (w 0x942c680350fc2 0x1f9c3e587730012 0x1f8200fc0070022 0x1fbc53d800b0036))) (q (q (w 0x240038025003e 0x1fb2005c0110ee6 0x8c3da401b922e 0x6e3b987ef0036) (w 0x67c17688ab12c1 0x6c34a87e0803f 0x1dcc3f7801f0f7e 0x7e019801b8fda)) (q (w 0x4e447182bd0f69 0xa744f582530532 0x33c06f8831106e 0x144c36186c50196) (w 0x67c176899314a6 0xfc082801f0f7e 0x1fb43b987e70f96 0xcc3df401f8036))))))) (q (q (q (q (q (q (w 0x6c00f87e10dda 0x1dcc008800b0fda 0x2e0048007004a 0x16fc27180d302f5) (w 0x34c27080b68037 0x6b40bb401f8a1a 0x8e022862d003e 0x1efc10c8b310f69)) (q (w 0x8e3f787e50046 0xf342dd8b410775 0x33042b88c130b56 0x23a43938cf102ea) (w 0x1b2448088530cf6 0x64452986c30d8a 0x99c071858d05d6 0x2a0c3df87730bd2))) (q (q (w 0x1f943f780230fc2 0x1c00480110016 0x14444344033804a 0x192c45f870f061e) (w 0x1ed401987ed05da 0x2a0c3df821904ce 0x163401187e101c6 0x943b987e50fde)) (q (w 0x1c008800b0012 0x2463487e48013 0x1b02004c0070016 0x26840d18b7b1496) (w 0x2c01d87e48017 0x8643da812b006e 0x99c051848b0fde 0x1fb2005c04b0f7e)))) (q (q (q (w 0x54c11a861b05da 0x214407585c30d86 0x1efc2458b17024a 0x1f43da86010096) (w 0x1c00480110016 0x242b080068013 0xe3c2808930800f 0x67c17587688013)) (q (w 0x4632883508017 0x222a011c0ef04a9 0x960cc84d108d2 0x235c69685d912d5) (w 0x24940c140338d36 0x1a6201ac2ed06a2 0x2e1c2ec825b001e 0x3e4c989711152))) (q (q (w 0x201404980590ff1 0x39401a4037800e 0xee02085ee806b 0xfe17c84d1128d) (w 0x1dca020c06d006d 0x1dca029c06f1096 0x14dc3858673143e 0x16427d87ee80b3)) (q (w 0x1c612806d186e 0x86c4d08037031a 0x33403640598eb6 0x42408687cb0fce) (w 0xbac27d80db0016 0x1fbc005c7bf0ee6 0x1c61280590352 0x1fba02cc21b006e))))) (q (q (q (q (w 0x13ec3f1407393aa 0x1c4b680730fde 0x68c0bf875a80e7 0x12c3df82eb09f6) (w 0x16400389c70436 0x6f202cc7ef006e 0x64c02987b50cd2 0x5c43ad40538ee6)) (q (w 0x18a406186ff17de 0x2c029877309f6 0x1fbc01b8007184a 0x1dca005c0730436) (w 0x2e10d800b0326 0xc5c065834d002d 0x13ec0cc82eb00be 0x267a00bc007138e))) (q (q (w 0x8c03d8bb5061e 0x1ed454a81230f0e 0x21ac3f084fb002e 0x66417580010fde) (w 0x1c4e3804b0f7e 0x1efc0cc8073006e 0x164005804b0436 0x984432400b806e)) (q (w 0x128c27987510b16 0x2d8469382b716d2 0x1d4200bc5df0c36 0xd0405c80239afe) (w 0x1a6c2ce876680a7 0x1c2c15e884903ce 0x19cc110873d1062 0xa040de810f0cd2)))) (q (q (q (w 0x5c44d040598326 0x1ed4029861b002e 0x1dcc3f0819300b2 0x2c30d87cb0fce) (w 0xdc0038c250002 0x5c4358c28802f 0x1c61280010016 0x350a00bc21b006e)) (q (w 0xa4414986190296 0x2a741a081230b8a 0x92c3b9405389e6 0xd405840598fc6) (w 0x1f2c27c806d04ce 0x1efc0cc89930fce 0x8ea01ac4d10096 0x2c84007870101ca))) (q (q (w 0x1f8c3f387cb006a 0x1efc0cc84d105f2 0xdc00380590096 0xfa007c0170fda) (w 0x1ac2e981a91342 0xf2a01ac341176e 0x81436287010e8e 0x13e401a87bf0476)) (q (w 0x1f2c30084f309ea 0x64c06d84d10fce 0x5d40108002806b 0x1aac34086770546) (w 0x1764084810d02b6 0x2e1c02a870b0b6e 0xd44d884bd13c6 0xdc3b980db0326)))))) (q (q (q (q (q (w 0xbe400387e30f96 0x2d04036400389a2 0x20dc48080c90a76 0x1c0437f85b3071e) (w 0x1f2c2998971004a 0x134417c80070fc6 0xdc02587bf0332 0x3c3da800300a6)) (q (w 0x86c00b800b0fda 0x2e2b080368007 0x12c3c040038006 0x1c3f1400f8f92) (w 0x8644081c4802f 0xc51c8017079e 0x20c44d54025806e 0xd60878bb30d42))) (q (q (w 0xfe2a784e102c5 0x5c06d80350f69 0xdc012806d05f2 0xf3c0108a38804b) (w 0x6b428b806a8043 0x1f840b68aaf0fde 0x8417c82b50e3a 0x9401b80170f7e)) (q (w 0x12c3b940218006 0x860108037004b 0x1efa01ac5010d49 0x943df40218042) (w 0x5c08987b4804b 0x840c880db05d6 0x25343318a748097 0x2ea029c2670b1a)))) (q (q (q (w 0x14c3f780559b66 0x138c39c855107d2 0x15c43e587e1091e 0x1b2442988e90e4e) (w 0x1b452986c30d8a 0xbac51c83cf0c4e 0xdc0c880db0276 0x87c1384017802e)) (q (w 0x2404474857110be 0x131426c86c30d8a 0x99c0588a53038e 0x5c3e587e70082) (w 0x12c0c880db05d6 0x310200bc0210006 0x123c28580d7007e 0x7c401d403f834e))) (q (q (w 0x102c21284b91a56 0x243401f82b90a92 0x188424781a70a2e 0x1b2439386c5106e) (w 0xf3c44087e08077 0x99201fc0371472 0x10943ad84ef0076 0x1b40d382b901ae)) (q (w 0x18840488517121a 0xfc2f4836d0fde 0xdc3da877310e6 0x8417580030a4e) (w 0x1c00b89c71822 0x14c02a87808077 0x214c47487270ae2 0x294c36186c50d92))))) (q (q (q (q (w 0x15441f489cb031a 0x138c40880cb0e72 0x2d4c1e1806d091e 0xbac51c83cf0c4e) (w 0xdc00389c71822 0x69c0918244800f 0x1fbc2a5830f1242 0x1043b98873169a)) (q (w 0x149c01b803b000e 0x5c01082eb0006 0x32c4dd40038016 0xe3c498400785b6) (w 0x10bc2698d950c0a 0xd453a400b8baa 0x214c3938cff129a 0x12f200bc73b0e86))) (q (q (w 0x27c060402189ea 0x189419a8bc8806b 0xee26682fe806f 0x291a01fc137017d) (w 0x2d1a020cb550cb2 0x1d440c2800300a2 0x11fc21c88e103de 0x102025c00312da)) (q (w 0x10646081d1014a 0x174028c06d0fd5 0xc24b81e880a7 0x4a41f0815d00ab) (w 0x30a4485405380a6 0x271c0298129092e 0x1244271804080a7 0xc07b80530436)))) (q (q (q (w 0x25b402e804b0f7e 0x23d2020c003004e 0xc21c807508f6 0x14e09881e08097) (w 0x1faa02cc0f913d5 0x176036804b8096 0x31f2014c5610051 0x104451401b8036)) (q (w 0x41418b82108083 0x99c10480490f6a 0xa42b087ef0f7e 0xa60c9800308fa) (w 0x1584014801b0fc9 0x1744b680410126 0x6c43c804a8037 0x1b4049401b92da))) (q (q (w 0x12651c80928053 0x45447783471305 0x30c33486ff0326 0x28a42b087cb0fce) (w 0x2c72025c4fb03f2 0x193202ec26900ce 0x10401488810096 0x124049801b184a)) (q (w 0x1d442c088648097 0xc3c58f8d7f102a 0x8a02fc61b0422 0x17c3df8889066a) (w 0x15843f7861b0326 0x8e001806d021e 0x15843f781790f69 0x2204326405f8006)))))))) (q (q (q (q (q (q (q (w 0x104025805f0046 0x24c00d8c250092 0x6ac4ce815e8037 0x28da011c003060a) (w 0x1262ea80418b1a 0x24ea025c00300b1 0x8a44778347158e 0x27b202cc1931362)) (q (w 0x1064319405f84ce 0x6c2f487730ba2 0xee2033c0030126 0x28c12b807717ca) (w 0x12c3b9806700e7 0x19e00180930ac2 0x2dd2039c00300e5 0x10e4038c071025e))) (q (q (w 0x2d84039876e80eb 0x1cc03a800e80e7 0x1584025801b02aa 0x3e001809300da) (w 0x3e007834500cd 0x2f94033cb830771 0x271a00fc045003e 0x24c2218c97001e)) (q (w 0x2a6426889ce801f 0x1ed42f487e5033e 0x7c00d80930ac2 0x24c23e804b0ac2) (w 0x148c0bd8afe808b 0x10e42f487ef14f6 0x12c022801f08fa 0x24c00d847d0ac2)))) (q (q (q (w 0x1162b08092803f 0x24c007801f1849 0x2d8403887ee801f 0x12c23e84390f7e) (w 0x6c049856108fa 0x15843da800f0052 0x3094049400f8126 0x230c5fb400f801e)) (q (w 0x43c0f18a99057e 0x17540208028803f 0x184650404b8036 0xd0c0fd801d0396) (w 0x1b1c418893d0512 0x68444180110d86 0xbcc56b875b1342 0x78c3b980f704ce))) (q (q (w 0x304400d80450006 0x228a00ec029001e 0x86c02280030832 0x110c4368093003a) (w 0x14cc17883c8803b 0x1b0c37f872114a6 0x1a9413381e31906 0x43c39e8211062a)) (q (w 0xb840084061833e 0x262a008c5290076 0x4446e899905c2 0x84418a86a500c2) (w 0x1143f382670e7a 0x6c0cf8baf1686 0xa400e810f1822 0x20c46594011801e))))) (q (q (q (q (w 0x2f24361858b0077 0x188400f830f00be 0x4402287ef0fca 0x12c049801b0bd2) (w 0x78c007801d021e 0x1143da40118052 0x92008c011003b 0x44049801f8ac2)) (q (w 0x18627d89c88097 0x188c0c9805d15d5 0x7e402287bf0fde 0x43c008809303c6) (w 0xc014800f0096 0x12e02287be801f 0x12c022871d0fc9 0x74008800f0126))) (q (q (w 0x124c02987e2801f 0xee2008c0030516 0x2c24008401d9516 0x3c02280290516) (w 0x162008c0030126 0x1b1c365866d114e 0x1f2c3f38a9914a6 0x72029c5e90ee6)) (q (w 0xd0444d801d825a 0xa202cc0030516 0x154022801100a6 0x6c007802d0126) (w 0x740b740118006 0x11400887bf0356 0xc007828b1612 0x2344187815e8023)))) (q (q (q (w 0x99c001802d0fde 0x6c022828b1612 0x164001800f0052 0xc007828b1612) (w 0x354c0b7401b8096 0xa2c584801b0e3a 0xc049800f0022 0x1b0c2db8652801f)) (q (w 0x664179896b0696 0x148c4bb8c068023 0x25b431b80491032 0x1df43dd83450a4e) (w 0x1040f18a208037 0x664119401d8b1a 0x49407586c30e42 0x7440c85df0a46))) (q (q (w 0xccc478801b0bd2 0x20143be87bb101e 0xa626585388037 0x1f1200dc01b0fd5) (w 0x6c022c77d004e 0x13240d7401b8006 0x39c4f7404b879e 0x1324217884f088a)) (q (w 0x10340194053879e 0x443838993062a 0x77401940118332 0x2284010840d0022) (w 0x66417987071326 0xf3c264833304ce 0x3c3fc880f0f76 0xc022801b1822)))))) (q (q (q (q (q (w 0x84c6968bd68023 0x20dc4db810715ca 0x1c0410586cd0ce6 0x5f200dc19f0e16) (w 0x53a019c805021e 0x355a022c1430282 0x7045de8ae71092 0x214c44e866d114e)) (q (w 0x1b0c36286c70d96 0x64c18b895f1206 0x90c059405584ce 0x15e430c809f1332) (w 0x2bf42ab81b50182 0x7cc1c18a590062 0xaac2e5828f051a 0x205c2ef82b314be))) (q (q (w 0x1fe41e788050a46 0x8e2018c003001e 0x3c52882ad001a 0xd40c5400d8006) (w 0xaa407e80c705b2 0x75c0da8add001a 0x132c293803103a6 0x201429188170bbe)) (q (w 0xc00787f9079e 0x62c33d8ba2801b 0x6d404f86c5020a 0xc2408c8a531376) (w 0x2064291800d05b6 0x203c3e2826700aa 0x132c27487630326 0x1eec015813b1aba)))) (q (q (q (w 0xf3c40288170022 0x36001800f0ff2 0xc623883a308ed 0x41401884f30289) (w 0x172c2c681e3008a 0x64c155800f0ff2 0x201455b8819060a 0x3c3fc8d5d0996)) (q (w 0x302018c0030276 0x62404f80990072 0x2b742c6814509e6 0xc40e981d7018a) (w 0x3455b81a91032 0x64c1e78817100a 0x357426584e90ec6 0xac09d800f0ff2))) (q (q (w 0x3600180110f76 0xc6265805500b5 0x132c27481d50ec5 0x4ec00787f91aba) (w 0x149c300862f0006 0x357401887c50bd2 0x3c3fc880f0276 0x7340e48584806b)) (q (w 0x26d449585c301b2 0x62404f824f1b1a 0x148c19a8143020a 0x118c01a88190156) (w 0xc43e281a90326 0x30443dd880f001a 0x132c6ae84e90ec6 0x4ec015800f0ff2))))) (q (q (q (q (w 0x64c01980030022 0x1eec00787f90022 0x462b0800d8fd6 0x32012c04b0049) (w 0x3c1e1403180da 0x1eca01ac00d0067 0x3418b806d04ce 0x2f2c4d98a428073)) (q (w 0x25b41e789c70072 0x1dca01cc035001a 0x158401289c7168e 0xd1429386010c66) (w 0x1b1444e8052804b 0x843838351081a 0x9440fd402185e6 0x1b0c344834f0686))) (q (q (w 0x78c58b812501d6 0x23cc00182670fce 0x945218021138e 0x13244c982670bd2) (w 0x4401887730fce 0x66401a800d0072 0x1ed200fc00d003e 0x7e00f80218022)) (q (w 0x99c02085b71189 0x1a34538402583c6 0xf3c61240359b2e 0x2b9c4db81068073) (w 0x1b14357866b043a 0x6fc3214041833e 0x211c36886d500c6 0x2b9407080d106ee)))) (q (q (q (w 0x227441b84ab0952 0x14e420685050082 0x264c00d8a4f159a 0x78c13384c9012a) (w 0x1fb200dc19f004a 0x1fbc00d8039002a 0xc401287e10fce 0x67c00685271822)) (q (w 0x84007801f0022 0x21744bd80848023 0x13dc35286a30bd6 0xc6c18e814509fa) (w 0x20044c680dd0326 0x13240f181f90b1a 0x18a457540158baa 0x132c01a80030fda))) (q (q (w 0x78c01985610f7e 0x29044e18af28037 0x13dc08281890d4a 0x51402284f309fa) (w 0x1d6c28181a90326 0x2634187831b063a 0xd400d85d5002a 0x4ec0f1858d0996)) (q (w 0x5601985610f7e 0x12e412e88890221 0xd4575401b8006 0x3c00d87ef0c46) (w 0x15840f187bf0006 0x346088031002a 0x345148011003e 0x4600182ac801b))))))) (q (q (q (q (q (q (w 0xa2a00ac00301d9 0xc0e9401b8006 0x8600181d6803f 0x2082012c0031159) (w 0xc31c40318006 0x106001899c806b 0x2352022c00314fd 0xc08c404b8006)) (q (w 0x1560018a2c80a7 0x278202dc00314d9 0xc54f405d8006 0x1c60018a8a80db) (w 0x2ca2039c00315d5 0xc58c40758006 0x1ee001859680ef 0x306a03fc003190d))) (q (q (w 0xc02b40838006 0x21600181aa80af 0x2b8a043c003070d 0xc20c408b8006) (w 0x24600187ae811f 0x4a049c003154d 0xc01340138006 0x256001816e804f)) (q (w 0x2a2016c0030059 0xc0b540978006 0xee400a81508007 0x565bc80750236) (w 0x2ba03ac00d0435 0x163404cc03b0dca 0xac028409b83c6 0x1dcc04787ea8057)))) (q (q (q (w 0x7600e802a80a3 0x11c00e8ca50f89 0x1f02023c07512da 0x15843e240818102) (w 0x28643b7408f804e 0x23e028808f0efa 0x89401d810b0abd 0x113204fc58d1202)) (q (w 0x1941bb86450866 0x64033406380c6 0x1a24372806300fe 0x1b5436b8683013e) (w 0x1a7c34e86430af6 0x118c6088a1d0bd6 0x78c4c6831d0636 0x1444240880f0baa))) (q (q (w 0x135c09d8d5d17f2 0x1fac015808f0b1a 0x1d400e8081008e 0x24040564019801e) (w 0x144400c873b14ce 0x16340f187eb0902 0x36b200cc02b00ea 0x1d400e80191432)) (q (w 0x76007802e8033 0xbe4b680390445 0x3c015801d0092 0x43c04d40398032) (w 0x1f14013877d100a 0xe400c802b003a 0x1a2453840478ac2 0x78c2c680730076))))) (q (q (q (q (w 0x1443df810f0c5a 0xe402387e30fd6 0x6600c80750056 0x5201cc0890f89) (w 0x1df443987eb034e 0x7b200ac00d1016 0x155c55085c7047e 0x295c02f85790d86)) (q (w 0x1f141dc80210706 0x25b437d8bf91706 0x1fac28784811866 0xac00a87f91032) (w 0x3c00680191016 0x1fe401c88048043 0xe60108015001e 0xe401b858b0131))) (q (q (w 0x43c01587f903c6 0x8440c8015100a 0x3c00680191016 0x643f78561002b) (w 0x5463480748033 0x158402840218032 0x5400680378436 0x54006864c8073)) (q (w 0x1f8404487e2801b 0x3c01080390ac2 0x6b40354021802a 0x843df8517066a) (w 0x5400680190ac2 0x342b087ba801b 0x1e8a006c00d0f6a 0x209c3a987cd0ce6)))) (q (q (q (w 0x15ec3528605129a 0x25e46818d950bd6 0x234418c8313002e 0x175400482670336) (w 0x104c5084015885e 0x662f5857b0c0a 0x86405813d1031 0x14c012801f04f1)) (q (w 0x7c01240398006 0x21c0ec401f80a6 0x11d435885810b8e 0x4dc240803f08e2) (w 0xe201dc511001a 0xe6006807b0eb2 0x229c014852900f1 0x1b2c2da84fd113a))) (q (q (w 0x85c53789030d8a 0x7445c802d193a 0xac006858d04ce 0xa640580390efa) (w 0x14a40218d571549 0x13dc0fd8ae7159a 0x229c301825f0abe 0x89444e893d0cda)) (q (w 0x1b1c36586cd1202 0x163401586c30d8a 0x2dfc0268144807f 0xb46ae84cb05be) (w 0xe43ec801d1172 0x163401582671016 0x205c0148319001a 0x2be40ed803f14a6)))))) (q (q (q (q (q (w 0xb400d8029061e 0xe43be801d1172 0xac133880b102e 0xec3f54029801a) (w 0x25a014c8170052 0x7e0068003003e 0x6dc04581a50139 0x13c1db83fb01fa)) (q (w 0x1a40ce85a1000a 0x274409f82490986 0xd043c88523014e 0xac00d800f026e) (w 0x7c2ef800d068a 0x1640b80291032 0xcfc07a805316cd 0x177c002861d04da))) (q (q (w 0x3401488171032 0x1ec0e18c54800b 0x7200fc00d0036 0x249a00ec00509ae) (w 0x34016801d05e6 0x3400d89c1000a 0x206403b800c800b 0x1f46014005800a)) (q (w 0xc419b8012803b 0x3c5444013801a 0x16c0ce8013003a 0xac09b80350106) (w 0x4e0068005068a 0x7602d8a890339 0x3c09b80350106 0x1c92014c00d0056)))) (q (q (q (w 0x49c001801f0a82 0xa4006801b00f6 0x4c400984831406 0xe015800d000a) (w 0x1606582db0021 0xd2009c0031009 0x6c00782c7003a 0x25c200ec00d0056)) (q (w 0x13ec07984c9000a 0xf3c2ea800d0036 0x7e0658a06800b 0x2ed4164830d0339) (w 0x44025814d02ae 0x86c3ac81a7003e 0xd14015801b000a 0x10bc00083cf005a))) (q (q (w 0x102008c00d00f6 0x443be401f83d6 0x62008c01304de 0x4400a80090016) (w 0x5c4bc8d030da6 0x1446883190626 0x99c016858d0baa 0x203c3ec83cf085e)) (q (w 0xac006801304de 0x206402281b88013 0x4c13783cf0012 0x1c02e4009801a) (w 0xc4e340078082 0x2e01980088007 0x2c0048005006d 0x16006802d0006))))) (q (q (q (q (w 0x4cc09680070771 0x1e09d801d020a 0x99c016801b000a 0x1fba002c00d0056) (w 0x340048561008a 0x4cc00f4009800a 0x1e0425780590682 0xd14015801b056a)) (q (w 0xc0058001001a 0x99c0038009000a 0xac006801b005a 0x1df401387c48003) (w 0x24c3f840038002 0x4006800f0f82 0x1f140368804800b 0x1e000800d056a))) (q (q (w 0x2a5a004c0010f89 0x30c01286050b4a 0xbec2bd869310a6 0x1bbc37282db05ce) (w 0x6b40578a2715e6 0xac30085d50042 0x203c00687d90012 0x10bc0018463005e)) (q (w 0x2e003800f0ff2 0x13cc08f8359030d 0x35740b084d710f6 0x9241068247136a) (w 0x1e5c096819d00aa 0x206444d805714aa 0x2443fc802f0016 0x1c2318009010a)))) (q (q (q (w 0x6c00780030276 0xe000802b001a 0x308a003c0011b5a 0x1cec3a08901115e) (w 0xb6c06584d70bde 0x10402e858d0baa 0x2a6c00280a1005e 0xb0c0ed8095001e)) (q (w 0x3400d8007010a 0x264738806800b 0x201c08f853f1449 0x24450c8a830c5a) (w 0xac00d82c3033a 0xc003808500e2 0x22005c005001a 0x3c002800b1536))) (q (q (w 0x9c001800d0036 0xf45324005800e 0x41400783c30ef2 0x32c01380050046) (w 0x25409683b900ba 0x6c003808500e2 0x182004c00d0006 0x25408287f300de)) (q (w 0x1c006802312da 0x5b40028009001e 0x10416d80050012 0x1c404a812d0772) (w 0x260068007010a 0x24005c62d01fd 0xb0c0ce823d0122 0x214038802b0036))))))))) (q (q (q (w 0x260068003000e 0x9c001800f1301 0x460028463000e 0x1d1402082db0205) (w 0x227447c80d50e02 0x1f742178d350892 0x23431189231036 0x8c404a80010022)) (q (w 0xac00d82c3033a 0x8c4b6808500e2 0x1c001800d004e 0x2c004800f000a) (w 0x1c4161819d047a 0xc00380850122 0x6801b0056 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h51 h56 h58 h59 h64 h78 h79 h92 h114 h115 h116 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4127,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1036 u92 92),(R u101 Z1996 101),Z3211⟩,⟨Z184,(R u57 Z1239 57),Z2254,Z3458⟩,⟨(R Z510 u78 78),Z1533,Z2399,Z3759⟩,⟨(R u79 Z771 79),Z1753,(R u114 Z2796 114),Z3939⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1105 85),Z2055,Z3296⟩,⟨(R u79 Z335 79),(R (R Z1312 u28 28) u58 58),Z2270,Z3563⟩,⟨(R u79 Z543 79),(R Z1577 u15 15),(R u79 Z2426 79),Z3826⟩,⟨Z797,Z1846,(R (R Z2855 u115 115) u120 120),(R Z4022 u36 36)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1158 85),(R u121 Z2106 121),Z3322⟩,⟨(R u1 Z421 1),Z1381,Z2335,Z3613⟩,⟨(R Z586 u28 28),(R u79 Z1598 79),Z2471,Z3876⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),(R u121 Z2939 121),Z4068⟩⟩,⟨⟨Z147,(R u56 Z1195 56),(R Z2169 u122 122),Z3403⟩,⟨Z474,Z1504,Z2366,Z3670⟩,⟨(R (R Z669 u69 69) u78 78),Z1656,(R u116 (R u114 Z2687 114) 116),Z3909⟩,⟨Z944,(R u101 Z1939 101),(R u121 Z3137 121),(R Z4103 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4135,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),Z2009,(R (R Z3234 u59 59) u64 64)⟩,⟨Z188,(R u57 Z1251 57),Z2258,Z3508⟩,⟨Z516,Z1544,Z2411,Z3763⟩,⟨(R u79 Z775 79),(R u114 Z1758 114),(R Z2803 u120 120),Z3992⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1110 85),(R Z2062 u120 120),Z3303⟩,⟨Z353,Z1322,(R u37 Z2278 37),Z3569⟩,⟨Z547,Z1583,Z2437,Z3830⟩,⟨(R u79 Z811 79),(R u116 Z1861 116),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4037⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),(R (R Z2140 u44 44) u58 58),Z3328⟩,⟨(R u65 Z450 65),(R (R Z1392 u92 92) u123 123),Z2341,Z3617⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),Z2484,Z3880⟩,⟨(R Z906 u50 50),(R u37 Z1907 37),(R u121 Z2943 121),Z4078⟩⟩,⟨⟨(R Z163 u36 36),(R u56 Z1201 56),(R (R Z2194 u44 44) u59 59),Z3432⟩,⟨(R u14 Z478 14),Z1511,(R Z2377 u78 78),Z3710⟩,⟨(R u14 Z689 14),(R u37 (R u1 Z1672 1) 37),(R (R u116 (R Z2698 u115 115) 116) u120 120),Z3922⟩,⟨(R u51 Z956 51),Z1958,Z3158,(R Z4109 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4157 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R u56 Z2031 56),(R Z3258 u123 123)⟩,⟨Z285,(R u121 Z1274 121),Z2262,Z3514⟩,⟨Z528,Z1554,(R u79 Z2415 79),Z3787⟩,⟨(R u14 Z789 14),(R u51 Z1785 51),(R u56 (R u51 Z2813 51) 56),Z3998⟩⟩,⟨⟨(R u65 Z66 65),Z1129,(R u57 Z2070 57),(R Z3312 u120 120)⟩,⟨Z401,(R Z1339 u122 122),(R u101 Z2304 101),Z3575⟩,⟨Z554,(R u79 Z1587 79),(R Z2457 u44 44),Z3835⟩,⟨Z821,(R u37 Z1875 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4050⟩⟩,⟨⟨(R u65 Z118 65),Z1180,Z2147,Z3339⟩,⟨Z463,(R u21 Z1467 21),(R u14 Z2345 14),Z3632⟩,⟨(R Z614 u92 92),(R (R Z1632 u28 28) u64 64),(R u116 (R u114 Z2579 114) 116),Z3885⟩,⟨(R u114 Z924 114),(R u37 Z1912 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4082⟩⟩,⟨⟨Z175,Z1219,(R Z2219 u123 123),Z3437⟩,⟨Z495,Z1515,(R Z2381 u78 78),Z3716⟩,⟨(R u14 Z693 14),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3927⟩,⟨(R Z986 u115 115),(R u37 Z1969 37),(R (R Z3184 u58 58) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4166 u60 60),Z35,Z35⟩,(R u21 Z1083 21),Z2046,(R Z3263 u123 123)⟩,⟨(R u79 Z331 79),Z1296,Z2266,Z3521⟩,⟨(R Z538 u15 15),Z1562,Z2420,Z3810⟩,⟨(R u14 Z793 14),Z1800,(R u51 Z2824 51),(R Z4012 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1142 21),(R u121 Z2093 121),Z3317⟩,⟨Z405,(R (R Z1363 u28 28) u59 59),Z2329,Z3608⟩,⟨Z558,Z1592,(R (R Z2461 u44 44) u64 64),Z3868⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),(R u57 Z2926 57),Z4056⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1189 56),(R Z2164 u122 122),Z3378⟩,⟨(R u14 Z470 14),Z1496,(R u14 Z2349 14),Z3661⟩,⟨Z618,Z1648,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3905⟩,⟨Z930,(R u101 Z1934 101),(R u57 Z3112 57),(R Z4097 u60 60)⟩⟩,⟨⟨Z180,(R Z1231 u120 120),Z2250,Z3451⟩,⟨Z505,(R u14 Z1519 14),Z2387,Z3724⟩,⟨(R u79 Z756 79),Z1749,Z2753,Z3931⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1986 101),(R Z3206 u122 122),(R Z4121 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R u101 Z1997 101),Z3231⟩,⟨Z185,(R u57 Z1242 57),Z2255,Z3488⟩,⟨(R Z511 u78 78),Z1537,(R Z2406 u15 15),Z3760⟩,⟨(R u79 Z772 79),(R u114 Z1754 114),(R u114 Z2797 114),Z3984⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1106 85),(R Z2058 u120 120),Z3297⟩,⟨(R u79 Z343 79),(R Z1313 u58 58),Z2271,Z3564⟩,⟨(R u79 Z544 79),(R Z1579 u15 15),(R u79 Z2427 79),Z3827⟩,⟨(R u79 Z808 79),(R u116 Z1852 116),(R u56 Z2862 56),Z4024⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),Z2117,Z3323⟩,⟨Z429,(R (R Z1389 u92 92) u123 123),(R u14 Z2336 14),Z3614⟩,⟨(R (R Z588 u28 28) u44 44),(R u79 Z1599 79),Z2477,Z3877⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4070⟩⟩,⟨⟨Z149,(R u56 Z1197 56),Z2170,Z3424⟩,⟨Z475,(R u14 Z1506 14),Z2367,Z3694⟩,⟨(R u14 Z681 14),(R Z1657 u92 92),(R u116 (R u114 Z2688 114) 116),(R Z3915 u60 60)⟩,⟨(R u51 Z945 51),(R u101 Z1940 101),(R u121 Z3138 121),(R Z4104 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4138 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨Z190,(R u121 Z1265 121),Z2259,Z3509⟩,⟨Z520,(R Z1547 u78 78),(R u79 Z2412 79),Z3764⟩,⟨(R u79 Z776 79),Z1760,Z2806,(R Z3993 u36 36)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1111 85),(R Z2063 u120 120),Z3306⟩,⟨Z366,(R (R Z1336 u92 92) u122 122),(R u37 Z2287 37),Z3570⟩,⟨Z548,Z1584,Z2444,Z3831⟩,⟨(R u79 Z812 79),Z1862,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z4038 u36 36)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1169 85),(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨Z459,(R Z1393 u123 123),(R u14 Z2342 14),Z3618⟩,⟨Z604,(R (R Z1629 u28 28) u64 64),Z2485,Z3881⟩,⟨(R Z908 u50 50),(R u37 Z1908 37),(R u121 Z2944 121),(R Z4079 u36 36)⟩⟩,⟨⟨(R Z164 u36 36),(R u56 Z1202 56),(R (R Z2195 u44 44) u59 59),Z3433⟩,⟨Z479,(R u14 Z1512 14),(R Z2378 u78 78),Z3712⟩,⟨(R u14 Z690 14),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3923⟩,⟨Z970,(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64),(R (R Z4111 u36 36) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1078 21),(R Z2033 u36 36),(R Z3259 u123 123)⟩,⟨(R (R Z294 u69 69) u78 78),(R u121 Z1277 121),Z2263,Z3515⟩,⟨Z532,Z1557,Z2416,Z3789⟩,⟨(R u14 Z790 14),(R Z1787 u36 36),(R u56 Z2814 56),Z4000⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R u57 Z2074 57),(R Z3314 u120 120)⟩,⟨Z402,(R (R Z1340 u92 92) u122 122),(R u101 Z2311 101),Z3577⟩,⟨(R u79 Z555 79),Z1588,(R (R Z2458 u44 44) u64 64),Z3854⟩,⟨Z822,(R u37 Z1879 37),(R u57 Z2923 57),Z4052⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2150,Z3341⟩,⟨(R u14 Z465 14),(R u85 Z1475 85),Z2346,Z3635⟩,⟨(R Z615 u92 92),Z1634,(R u116 (R u114 Z2580 114) 116),Z3886⟩,⟨(R u114 Z927 114),(R u37 Z1915 37),Z3105,Z4084⟩⟩,⟨⟨Z176,Z1222,(R Z2220 u123 123),Z3439⟩,⟨Z499,(R u14 Z1516 14),Z2382,Z3719⟩,⟨(R u14 Z694 14),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z3928 u36 36)⟩,⟨Z989,(R u37 Z1970 37),Z3200,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4167,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1085 21),Z2048,Z3291⟩,⟨Z332,(R Z1309 u28 28),Z2267,Z3522⟩,⟨(R u79 Z539 79),Z1566,(R u79 Z2421 79),Z3816⟩,⟨Z794,(R Z1814 u115 115),Z2826,Z4014⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1144 21),(R u121 Z2096 121),Z3318⟩,⟨Z406,(R (R Z1364 u28 28) u59 59),Z2330,Z3609⟩,⟨Z565,(R u79 Z1595 79),Z2463,Z3873⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R u57 Z2927 57),(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1191 56),(R Z2166 u122 122),Z3380⟩,⟨(R u14 Z471 14),Z1500,Z2356,Z3663⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1653 u92 92),(R (R (R u51 Z2616 51) u52 52) u59 59),(R Z3906 u36 36)⟩,⟨Z936,(R u101 Z1935 101),(R u57 Z3117 57),(R Z4098 u60 60)⟩⟩,⟨⟨Z181,(R Z1233 u120 120),Z2251,Z3452⟩,⟨(R Z506 u78 78),(R u14 Z1520 14),Z2388,Z3752⟩,⟨(R u79 Z762 79),(R u114 Z1750 114),(R u56 Z2767 56),Z3935⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1987 101),(R Z3207 u122 122),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4130 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64)⟩,⟨Z186,(R u57 Z1245 57),Z2256,Z3491⟩,⟨Z512,Z1539,(R Z2408 u15 15),Z3761⟩,⟨(R u79 Z773 79),(R u114 Z1755 114),(R u114 Z2798 114),Z3986⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1107 85),(R Z2060 u120 120),Z3300⟩,⟨(R u79 Z344 79),(R (R Z1314 u28 28) u58 58),Z2275,Z3566⟩,⟨(R u79 Z545 79),Z1580,(R u79 Z2428 79),Z3828⟩,⟨(R u79 Z809 79),(R u116 Z1854 116),(R u56 Z2863 56),Z4025⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),Z3325⟩,⟨(R u65 Z434 65),(R (R Z1390 u92 92) u123 123),(R u14 Z2339 14),Z3615⟩,⟨(R (R Z589 u28 28) u44 44),Z1606,Z2482,Z3878⟩,⟨Z894,Z1905,(R u121 Z2941 121),(R Z4076 u60 60)⟩⟩,⟨⟨Z155,Z1199,(R (R Z2191 u44 44) u59 59),Z3427⟩,⟨(R u14 Z476 14),Z1507,Z2369,Z3707⟩,⟨(R u14 Z683 14),(R Z1658 u92 92),(R u116 (R u114 Z2689 114) 116),Z3917⟩,⟨(R u51 Z946 51),(R u101 Z1941 101),(R u121 Z3143 121),(R Z4105 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u56 Z2019 56),(R Z3237 u59 59)⟩,⟨Z247,(R u121 Z1268 121),Z2260,Z3510⟩,⟨Z521,(R Z1550 u78 78),Z2413,Z3784⟩,⟨Z777,Z1765,(R u56 (R u51 Z2811 51) 56),(R Z3994 u36 36)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1112 85),Z2064,Z3309⟩,⟨Z379,(R (R Z1337 u92 92) u122 122),(R u37 Z2291 37),Z3572⟩,⟨(R u79 Z550 79),(R u79 Z1585 79),Z2450,Z3832⟩,⟨(R u79 Z813 79),(R u116 Z1864 116),(R (R u56 Z2883 56) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R Z2142 u58 58),Z3333⟩,⟨(R u14 Z460 14),(R u21 Z1461 21),Z2343,Z3619⟩,⟨(R Z612 u92 92),(R Z1630 u64 64),Z2486,Z3882⟩,⟨Z920,(R u37 Z1909 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4080 u36 36)⟩⟩,⟨⟨Z172,Z1213,(R Z2196 u59 59),Z3434⟩,⟨Z488,Z1513,(R Z2379 u78 78),Z3713⟩,⟨(R u14 Z691 14),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3924⟩,⟨(R Z984 u115 115),(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64),(R Z4112 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4161,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),Z2042,(R Z3260 u123 123)⟩,⟨(R (R Z297 u69 69) u78 78),(R u121 Z1280 121),Z2264,Z3517⟩,⟨(R Z533 u15 15),Z1558,(R u79 Z2417 79),Z3791⟩,⟨(R u14 Z791 14),Z1796,(R u56 Z2815 56),Z4008⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1133 21),(R u57 Z2076 57),(R Z3315 u120 120)⟩,⟨Z403,Z1341,(R u101 Z2320 101),Z3578⟩,⟨(R u79 Z556 79),(R u79 Z1589 79),(R Z2459 u64 64),Z3861⟩,⟨Z823,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),(R Z4053 u36 36)⟩⟩,⟨⟨(R u65 Z127 65),Z1187,Z2156,Z3351⟩,⟨(R u14 Z466 14),(R u85 Z1481 85),(R u14 Z2347 14),Z3641⟩,⟨(R Z616 u92 92),Z1646,(R u116 (R u114 Z2583 114) 116),Z3895⟩,⟨(R u114 Z928 114),(R u101 Z1932 101),(R u57 Z3106 57),Z4085⟩⟩,⟨⟨Z177,Z1225,(R Z2221 u123 123),Z3445⟩,⟨Z500,(R u14 Z1517 14),Z2383,Z3721⟩,⟨(R u14 Z697 14),Z1712,(R u101 (R u85 Z2742 85) 101),Z3929⟩,⟨Z995,(R u37 Z1972 37),Z3204,Z4118⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1103 85),Z2050,Z3293⟩,⟨Z333,(R (R Z1310 u28 28) u58 58),Z2268,Z3524⟩,⟨Z541,Z1571,(R u79 Z2424 79),Z3817⟩,⟨Z795,(R Z1815 u115 115),Z2852,Z4016⟩⟩,⟨⟨Z87,(R u85 Z1156 85),(R u121 Z2100 121),Z3319⟩,⟨(R u1 Z408 1),(R (R Z1365 u28 28) u59 59),Z2332,Z3610⟩,⟨Z566,(R u79 Z1596 79),Z2467,Z3874⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R u57 Z2928 57),Z4064⟩⟩,⟨⟨Z139,Z1193,(R Z2167 u122 122),Z3395⟩,⟨(R u14 Z472 14),Z1501,Z2358,Z3665⟩,⟨(R u79 Z656 79),(R Z1654 u92 92),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3907⟩,⟨Z941,(R u101 Z1936 101),(R u57 Z3118 57),Z4101⟩⟩,⟨⟨Z182,(R Z1234 u120 120),Z2252,Z3454⟩,⟨(R Z507 u78 78),Z1527,Z2390,Z3756⟩,⟨(R u79 Z767 79),Z1751,(R u56 Z2768 56),(R Z3937 u60 60)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1988 101),(R Z3209 u122 122),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u101 Z2000 101),(R (R Z3233 u59 59) u64 64)⟩,⟨Z187,(R u57 Z1248 57),Z2257,Z3495⟩,⟨Z515,Z1541,Z2409,Z3762⟩,⟨(R u79 Z774 79),(R u114 Z1757 114),Z2799,Z3988⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1108 85),(R Z2061 u120 120),Z3302⟩,⟨(R Z349 u69 69),Z1319,Z2276,Z3568⟩,⟨Z546,(R u79 Z1582 79),Z2435,Z3829⟩,⟨(R u79 Z810 79),(R u116 Z1860 116),(R u56 Z2875 56),(R Z4031 u60 60)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),(R Z2139 u44 44),Z3327⟩,⟨(R u65 Z437 65),(R (R Z1391 u92 92) u123 123),Z2340,Z3616⟩,⟨(R (R Z590 u28 28) u44 44),Z1609,Z2483,Z3879⟩,⟨Z897,(R u37 Z1906 37),(R u121 Z2942 121),Z4077⟩⟩,⟨⟨Z158,(R u56 Z1200 56),(R (R Z2193 u44 44) u59 59),Z3430⟩,⟨(R u14 Z477 14),(R u14 Z1510 14),Z2372,Z3708⟩,⟨(R u14 Z688 14),(R u37 (R u1 Z1666 1) 37),(R u116 Z2693 116),Z3921⟩,⟨(R u51 Z954 51),Z1957,(R u121 Z3144 121),(R Z4108 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4156 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 Z2025 56),Z3247⟩,⟨(R Z270 u5 5),(R u121 Z1271 121),Z2261,Z3512⟩,⟨Z522,Z1553,Z2414,Z3786⟩,⟨(R u14 Z788 14),(R u51 Z1782 51),(R u56 (R u51 Z2812 51) 56),Z3996⟩⟩,⟨⟨(R u65 Z64 65),Z1128,(R u57 Z2067 57),(R Z3311 u120 120)⟩,⟨Z400,(R (R Z1338 u92 92) u122 122),(R u37 Z2296 37),Z3574⟩,⟨(R u79 Z551 79),Z1586,(R (R Z2456 u44 44) u64 64),Z3833⟩,⟨Z820,Z1866,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),(R (R Z2143 u44 44) u58 58),Z3337⟩,⟨Z462,(R u21 Z1462 21),(R u14 Z2344 14),Z3620⟩,⟨Z613,(R (R Z1631 u28 28) u64 64),Z2487,Z3883⟩,⟨Z923,(R u37 Z1910 37),(R u116 Z3095 116),Z4081⟩⟩,⟨⟨Z174,Z1216,(R Z2217 u123 123),Z3436⟩,⟨Z489,(R u14 Z1514 14),(R Z2380 u78 78),Z3715⟩,⟨(R u14 Z692 14),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3925⟩,⟨(R Z985 u115 115),(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64),(R Z4113 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4165 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1081 21),Z2044,(R Z3262 u123 123)⟩,⟨(R (R Z298 u69 69) u78 78),Z1288,Z2265,Z3519⟩,⟨(R Z534 u15 15),Z1560,(R u79 Z2418 79),Z3792⟩,⟨(R u14 Z792 14),Z1798,(R u51 Z2823 51),(R Z4011 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),(R u57 Z2080 57),(R Z3316 u120 120)⟩,⟨Z404,Z1353,Z2325,Z3579⟩,⟨(R u79 Z557 79),(R u79 Z1591 79),(R (R Z2460 u44 44) u64 64),Z3866⟩,⟨(R Z829 u78 78),(R u101 Z1889 101),(R u57 Z2925 57),Z4054⟩⟩,⟨⟨(R u65 Z128 65),Z1188,Z2161,Z3375⟩,⟨Z469,(R u85 Z1487 85),(R u14 Z2348 14),Z3651⟩,⟨(R Z617 u92 92),Z1647,(R (R u114 Z2592 114) u122 122),Z3899⟩,⟨(R u114 Z929 114),(R u101 Z1933 101),(R u57 Z3111 57),Z4086⟩⟩,⟨⟨Z178,(R Z1230 u120 120),(R Z2222 u123 123),Z3446⟩,⟨Z501,Z1518,Z2385,Z3722⟩,⟨(R u79 Z751 79),(R (R Z1735 u36 36) u50 50),(R u101 (R u85 Z2746 85) 101),Z3930⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1985 101),(R Z3205 u122 122),Z4119⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1104 85),Z2052,Z3294⟩,⟨(R u79 Z334 79),(R (R Z1311 u28 28) u58 58),Z2269,Z3525⟩,⟨Z542,(R Z1574 u15 15),Z2425,Z3823⟩,⟨Z796,(R Z1817 u115 115),(R (R Z2854 u115 115) u120 120),Z4019⟩⟩,⟨⟨Z88,(R u85 Z1157 85),(R u121 Z2102 121),Z3321⟩,⟨(R u1 Z417 1),(R (R Z1366 u28 28) u59 59),(R u14 Z2333 14),Z3611⟩,⟨Z570,Z1597,Z2468,Z3875⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4067 u36 36)⟩⟩,⟨⟨Z141,Z1194,(R Z2168 u122 122),Z3399⟩,⟨Z473,(R u14 Z1503 14),Z2361,Z3668⟩,⟨(R u79 Z660 79),(R Z1655 u92 92),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3908⟩,⟨(R u51 Z943 51),(R u101 Z1938 101),(R u121 Z3132 121),Z4102⟩⟩,⟨⟨Z183,Z1235,Z2253,Z3456⟩,⟨(R Z508 u78 78),Z1530,Z2394,Z3758⟩,⟨(R u79 Z769 79),(R u114 Z1752 114),(R Z2778 u50 50),Z3938⟩,⟨(R u116 Z1025 116),(R u101 Z1995 101),(R Z3210 u122 122),Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
