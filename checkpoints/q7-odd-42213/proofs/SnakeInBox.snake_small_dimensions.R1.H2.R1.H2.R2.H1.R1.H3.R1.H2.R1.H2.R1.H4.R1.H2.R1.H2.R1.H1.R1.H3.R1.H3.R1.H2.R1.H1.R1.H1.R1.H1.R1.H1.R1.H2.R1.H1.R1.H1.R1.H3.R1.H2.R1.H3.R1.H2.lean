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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 1728595) (lf 3260675)) (node (lf 94567664820356) (lf 1482805) (lf 9224371956933029675162) (lf 3342661)) (node (lf 10256777044238822162438) (lf 140200686117047) (lf 123710025179297) (lf 3539325)) (node (lf 12953329809) (lf 12175328519692063703106) (lf 2056403) (lf 17046986878))) (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 12544200348022960848916) (lf 3277079)) (node (lf 7674638256168252850316) (lf 1396149973036711958) (lf 8389369933) (lf 3473749)) (node (lf 118209782145159) (lf 141300197728433) (lf 196819964149798) (lf 117657408552976)) (node (lf 1351717) (lf 6241755205) (lf 16980598971) (lf 12080144436))) (node (node (lf 2617434119) (lf 16040452263) (lf 12617996332616565440534) (lf 3309863)) (node (lf 46732801122323) (lf 16845873339) (lf 69825498701911) (lf 3473761)) (node (lf 972865490711134356) (lf 1728707) (lf 1941613) (lf 117657945423896)) (node (lf 3154452519) (lf 7449731143) (lf 1153060608667254972) (lf 12214689846))) (node (node (lf 2751537157) (lf 106114751766673) (lf 136904298930329) (lf 3391797)) (node (lf 117110136316053) (lf 139101174472885) (lf 17114587355) (lf 3457393)) (node (lf 14966595735) (lf 5839052807) (lf 140203773255855) (lf 1335363)) (node (lf 10920688686960707141640) (lf 663631) (lf 141304359002337) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 138552693194836) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 6107619411) (lf 3416479)) (node (lf 9731956871) (lf 1387137825643986964) (lf 68725718605909) (lf 3457353)) (node (lf 10268893319) (lf 12819325111) (lf 9445746397716005191840) (lf 3441023)) (node (lf 123708011454617) (lf 1925325) (lf 1728691) (lf 11274838056))) (node (node (node (lf 9463472261) (lf 16913358972) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 121510599237781) (lf 3473689)) (node (lf 82814444134824463330082835) (lf 100617327796375) (lf 123709890928845) (lf 3408215)) (node (lf 10330320810210796666888) (lf 1153027620231151792) (lf 1612349146315407398) (lf 16644177936)) (node (lf 10773132750418740527108) (lf 14832771277) (lf 2072701) (lf 123157382692916))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 972895731106496662) (lf 3457321)) (node (lf 29138736029701) (lf 1548349) (lf 12913153249393756520526) (lf 3359079)) (node (lf 1269787) (lf 5704818693) (lf 16980484301) (lf 16644243480)) (node (lf 3691372583) (lf 100949364644900102929432590) (lf 1720444884832075838) (lf 139650191573046))) (node (node (lf 2751668233) (lf 1466419) (lf 1117015867454554264) (lf 3522869)) (node (lf 954862087250813074) (lf 1135012671898730668) (lf 17114587343) (lf 3359091)) (node (lf 999903581619568790) (lf 5436399685) (lf 202317522370608) (lf 14362001443)) (node (lf 1333091880732491784) (lf 663629) (lf 141304358772929) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 15772336214) (lf 1335443) (lf 1335443)) (lf 3020201997) (lf 14295916691) (lf 3547567)) (node (lf 11745222791) (lf 103366241173668) (lf 68725987057749) (lf 3195211)) (node (lf 118207768879239) (lf 140200551833775) (lf 1859683) (lf 83572547584016)) (node (lf 303139) (lf 1794243) (lf 2056315) (lf 123156577386536))) (node (node (node (lf 13221601413) (lf 17047683198) (lf 13221601413) (lf 13221601413)) (lf 4228243471) (lf 990909030104334484) (lf 3277083)) (node (lf 12013756563) (lf 100617260679318) (lf 1008927827197329612) (lf 3539287)) (node (lf 1261025489527685128) (lf 1153027620096835744) (lf 893035) (lf 10939990040)) (node (lf 12148088997) (lf 13758931085) (lf 1711436586065559612) (lf 138550545711156))) (node (node (lf 11208417415) (lf 3288719377) (lf 136903762043093) (lf 3195179)) (node (lf 5704425477) (lf 4094074925) (lf 123710025162959) (lf 3506535)) (node (lf 4093861909) (lf 954875284410613892) (lf 1040495) (lf 11275624488)) (node (lf 96218610196615) (lf 14027448463) (lf 141304358985919) (lf 14362869846))) (node (node (lf 84122371432581) (lf 3959873587) (lf 6376087635) (lf 3473719)) (node (lf 30238247673875) (lf 69823216672815) (lf 1585320401457348688) (lf 3187075)) (node (lf 1318945) (lf 180324605132808) (lf 1007715) (lf 1925155)) (node (lf 483373) (lf 663569) (lf 141303956119745) (lf 1925315)))) (node (node (node (node (lf 872488965) (lf 15033262176) (lf 872488965) (lf 872488965)) (lf 15906250925) (lf 1744981) (lf 3211535)) (node (lf 44531361882121) (lf 103366241058964) (lf 8389402717) (lf 3359055)) (node (lf 118209782145171) (lf 141300197744829) (lf 1613989) (lf 100065222246416)) (node (lf 1351843) (lf 5436448837) (lf 8523833435) (lf 138549740404776))) (node (node (lf 7231862348606289805445) (lf 11879702671) (lf 1540282755446358086) (lf 3522845)) (node (lf 29138736029715) (lf 4094124083) (lf 1826911) (lf 3318163)) (node (lf 119307280507017) (lf 680003) (lf 1941739) (lf 12886147096)) (node (lf 6641602578041397330052) (lf 8707854109071898083468) (lf 1153060609606910172) (lf 13087719478))) (node (node (lf 22541666164743) (lf 11215841098488869093392) (lf 136903762043033) (lf 3326251)) (node (lf 117108257235091) (lf 106115557187765) (lf 15101321423) (lf 3285391)) (node (lf 4093812749) (lf 712775) (lf 8523735087) (lf 12215148598)) (node (lf 783718705347707014) (lf 16040845519) (lf 1153061709118423230) (lf 2031808))) (node (node (lf 756683911430455428) (lf 12148170899) (lf 14967087323) (lf 3277119)) (node (lf 47832447000599) (lf 12953575611) (lf 1585320401457250336) (lf 3416479)) (node (lf 53328528744465) (lf 876621) (lf 811059) (lf 2031779)) (node (lf 1532077) (lf 123159329751244) (lf 3187075) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 14227955796) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 5839167571) (lf 3293443)) (node (lf 112161729937549) (lf 11363464594523139899412) (lf 1810525) (lf 3375433)) (node (lf 10268893331) (lf 12953575599) (lf 123709890961569) (lf 3359103)) (node (lf 15100813457) (lf 1695949) (lf 2056371) (lf 98967321215016))) (node (node (node (lf 4630683653) (lf 2031723) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 3375385)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 123709890978005) (lf 3490133)) (node (lf 1253401) (lf 141300197728417) (lf 1612349146315407398) (lf 123154966773776)) (node (lf 29140078370853) (lf 7315497029) (lf 17114816731) (lf 13087703092))) (node (node (lf 4764917767) (lf 12819226767) (lf 122610110881943) (lf 3375401)) (node (lf 1677893637) (lf 12819325083) (lf 69825498701903) (lf 3490145)) (node (lf 972861642219094152) (lf 1859779) (lf 8389501005) (lf 123155503644696)) (node (lf 30239321546759) (lf 5302181903) (lf 2089087) (lf 15772074038))) (node (node (lf 22541666230281) (lf 106114751733905) (lf 1117015867454570708) (lf 3424565)) (node (lf 117110136283269) (lf 139101174472877) (lf 140202699579599) (lf 3482023)) (node (lf 14966841505) (lf 118211393151111) (lf 131407344681134) (lf 1597603)) (node (lf 1333091880732508196) (lf 6510223439) (lf 141304359002305) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 139652204838996) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 5839151123) (lf 3449251)) (node (lf 96216999387271) (lf 11363464594523139899412) (lf 6241869909) (lf 3490121)) (node (lf 12282175639) (lf 140200551866551) (lf 9445746397716005126304) (lf 3473791)) (node (lf 123708011454609) (lf 1695939) (lf 137454121795762) (lf 13087604776))) (node (node (node (lf 10000343173) (lf 17046683755) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 990910679573217476) (lf 3490073)) (node (lf 10134659219) (lf 105015642742935) (lf 139103322218709) (lf 3424599)) (node (lf 10330320810210796666888) (lf 1153027620231151776) (lf 2039977) (lf 138548129792016)) (node (lf 99517413531813) (lf 15906513101) (lf 68726792364093) (lf 12080472116))) (node (node (lf 13355786375) (lf 1450033) (lf 999917878962077846) (lf 3506473)) (node (lf 46730922074117) (lf 4094124085) (lf 123710025195735) (lf 3408231)) (node (lf 1270064576834265106) (lf 11953868503918561476612) (lf 16980484269) (lf 138548666662936)) (node (lf 3691307015) (lf 14027448519) (lf 1720444884831944766) (lf 1572931))) (node (node (lf 84122371432583) (lf 3691421747) (lf 1794139) (lf 3359031)) (node (lf 954862087049461892) (lf 1135011022429913260) (lf 9371954918371161194702) (lf 3391859)) (node (lf 999903581619568782) (lf 4765294601) (lf 1657385143260282928) (lf 14362632278)) (node (lf 11342766217) (lf 6510223437) (lf 141304224751841) (lf 876611)))) (node (node (node (node (lf 1597587) (lf 16644751446) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 14698602707) (lf 3383707)) (node (lf 13892706439) (lf 103366241173652) (lf 6510321749) (lf 3244363)) (node (lf 118209782161559) (lf 17114325175) (lf 1941731) (lf 9663963152)) (node (lf 319523) (lf 1925339) (lf 8523849851) (lf 11275165736))) (node (node (node (lf 11074183301) (lf 139654889193596) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 990910679573102740) (lf 3375389)) (node (lf 14161240211) (lf 104465886920854) (lf 1135030266232520916) (lf 3391835)) (node (lf 1261025489527668744) (lf 1597507) (lf 909419) (lf 92369177608216)) (node (lf 11342749829) (lf 15906611405) (lf 1711436585126035516) (lf 139650057355316))) (node (node (lf 13355901063) (lf 3288703017) (lf 119311441764505) (lf 3244331)) (node (lf 5704687637) (lf 68723570810925) (lf 140202833862871) (lf 3539303)) (node (lf 4093911061) (lf 1630279) (lf 909391) (lf 12080021539)) (node (lf 100616656707719) (lf 14966972615) (lf 141304358756543) (lf 15033958496))) (node (node (lf 92918464454789) (lf 3691405331) (lf 6376087579) (lf 3506487)) (node (lf 47830433718291) (lf 1432179320012849198) (lf 12986944728738600452128) (lf 3219847)) (node (lf 2214797329) (lf 180325276237832) (lf 1007699) (lf 1335403)) (node (lf 10994736881380318609442) (lf 6510223377) (lf 1157564759124410592) (lf 2031683)))) (node (node (node (node (lf 1409359877) (lf 15772418144) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 1531274456545771588) (lf 3522833)) (node (lf 82209907429036952849072136) (lf 1499191) (lf 68725718556749) (lf 3375445)) (node (lf 12282159239) (lf 141300197744817) (lf 129757540286628) (lf 12886081552)) (node (lf 1368227) (lf 6241787981) (lf 8523833403) (lf 139649252048936))) (node (node (lf 1105927) (lf 16040468655) (lf 1540282755446358038) (lf 3178789)) (node (lf 46730922074131) (lf 8254873627) (lf 53332690034775) (lf 3375457)) (node (lf 119307817394325) (lf 811075) (lf 1958123) (lf 10201096216)) (node (lf 1368103) (lf 1695823) (lf 1153060609606910140) (lf 116560447045686))) (node (node (lf 1677795335) (lf 106114751783081) (lf 136904298930389) (lf 3178801)) (node (lf 117110136283283) (lf 139101174472891) (lf 17114603743) (lf 3375473)) (node (lf 10478164982626674442252) (lf 5839052807) (lf 8523735119) (lf 1572899)) (node (lf 819750800901554310) (lf 16040714383) (lf 1153061708313116862) (lf 16913006716))) (node (node (lf 756688309946753158) (lf 12550856883) (lf 14832853147) (lf 3547567)) (node (lf 47832446984211) (lf 140200686117051) (lf 1585320401323032608) (lf 3441021)) (node (lf 10805780625) (lf 745551) (lf 679987) (lf 16912449571)) (node (lf 1925293) (lf 114912791199888) (lf 3195139) (lf 17046683715))))) (node (node (node (node (node (lf 1204357) (lf 15772319828) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 6107603027) (lf 3326211)) (node (lf 112161729912964) (lf 1387141674136125476) (lf 68725987057755) (lf 3408201)) (node (lf 100615582834835) (lf 140200686117039) (lf 9445746397716005191888) (lf 3383707)) (node (lf 15101075617) (lf 1679555) (lf 1859795) (lf 100066832859176))) (node (node (node (lf 4630814725) (lf 2031851) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 117112149942421) (lf 3408153)) (node (lf 1812111379) (lf 1396149973036613654) (lf 139103322218715) (lf 3539285)) (node (lf 13745439023113) (lf 141300197630113) (lf 196819158614054) (lf 9664552976)) (node (lf 29139809902597) (lf 5167947789) (lf 17114816699) (lf 116560312827956))) (node (node (lf 9597689991) (lf 16040583343) (lf 999917878962176198) (lf 3408169)) (node (lf 3556974613) (lf 16845889723) (lf 69825364451415) (lf 3514795)) (node (lf 972865490711134344) (lf 1613893) (lf 8389500973) (lf 10201423896)) (node (lf 3691323431) (lf 7449862223) (lf 69826438225983) (lf 16644489270))) (node (node (lf 1677860873) (lf 864788446912544936) (lf 1008925627905638552) (lf 3473717)) (node (lf 810731505810817156) (lf 139100905971885) (lf 14967038159) (lf 3506545)) (node (lf 855771900466610318) (lf 113263053914246) (lf 7449976913) (lf 14227767331)) (node (lf 1333088032240467976) (lf 53331750412305) (lf 141304358969569) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 14430150867) (lf 3514795)) (node (lf 11745239183) (lf 1387141674136010772) (lf 8389369947) (lf 3539273)) (node (lf 14429659287) (lf 17114325179) (lf 9445746397715736690848) (lf 3506559)) (node (lf 1008911880453030032) (lf 1794255) (lf 17249018073) (lf 116559507521576))) (node (node (node (lf 11074084997) (lf 17047576702) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 990910679573217428) (lf 3522841)) (node (lf 10403111059) (lf 104465887019174) (lf 139103322218701) (lf 3473751)) (node (lf 1261025489527685140) (lf 9445602264933595480224) (lf 2031784) (lf 139647641436176)) (node (lf 11611218085) (lf 14027432077) (lf 1711436586065690716) (lf 15772057652))) (node (node (lf 11208351879) (lf 26941189333009) (lf 999917328870719638) (lf 3522857)) (node (lf 46732801155093) (lf 68723570860085) (lf 140202833862875) (lf 3424615)) (node (lf 14698373275) (lf 14295867589) (lf 1135037413930401964) (lf 139648178307096)) (node (lf 88858040197222780681601030) (lf 14966989007) (lf 1720444884026638398) (lf 1597632))) (node (node (lf 92918464454791) (lf 3959857203) (lf 6376104027) (lf 3408183)) (node (lf 954862087250813060) (lf 1564735) (lf 1843297) (lf 3252619)) (node (lf 999903581619536014) (lf 5436383241) (lf 202317522141232) (lf 15033172003)) (node (lf 11879653513) (lf 794705) (lf 141304224751809) (lf 1925187)))) (node (node (node (node (lf 873787397950718084) (lf 138552827412566) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 14430134419) (lf 3178765)) (node (lf 13892968591) (lf 99517749035156) (lf 68725987057741) (lf 3293515)) (node (lf 12282159251) (lf 17114325167) (lf 1941701) (lf 10939924496)) (node (lf 417827) (lf 1053962173398220994) (lf 8389615707) (lf 15771959336))) (node (node (lf 13221666949) (lf 11879702695) (lf 1761367) (lf 3391773)) (node (lf 1220629) (lf 855784546461073558) (lf 1135030266232520908) (lf 3440987)) (node (lf 119307280507029) (lf 565315) (lf 876643) (lf 98966247473176)) (node (lf 12148121765) (lf 14832738445) (lf 139105067049149) (lf 12886392886))) (node (node (lf 13356032135) (lf 3288702993) (lf 136904298930391) (lf 3260715)) (node (lf 46732801122309) (lf 8389107765) (lf 15101321431) (lf 3309933)) (node (lf 6241394701) (lf 5839118407) (lf 909359) (lf 12080930868)) (node (lf 100617059360903) (lf 16040714439) (lf 1153061709118554334) (lf 1572971))) (node (node (lf 92919001325701) (lf 12282405043) (lf 8255135771) (lf 3522871)) (node (lf 30238247673863) (lf 1432213954964701230) (lf 1585320401457348640) (lf 3375485)) (node (lf 6509830169) (lf 180325276221448) (lf 1007667) (lf 1925283)) (node (lf 1433773) (lf 123709085573265) (lf 1157564759124213952) (lf 2031811)))) (node (node (node (node (lf 2483101701) (lf 16644833376) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 1531274456545771540) (lf 3522835)) (node (lf 82209907429036952849055752) (lf 34638307581975) (lf 6241820749) (lf 3391829)) (node (lf 14429642887) (lf 141300197744801) (lf 7449665575) (lf 13087408144)) (node (lf 1466531) (lf 7315529805) (lf 17114833147) (lf 100067638165556))) (node (node (lf 1543577607) (lf 12819226791) (lf 1540278906820018198) (lf 3227941)) (node (lf 3556941843) (lf 12819341499) (lf 69825498701915) (lf 3408225)) (node (lf 720660063086346376) (lf 1614019) (lf 1925347) (lf 13087473688)) (node (lf 30239724216359) (lf 6376005711) (lf 1153060609606779068) (lf 117659958689846))) (node (node (lf 2751537159) (lf 106114751783057) (lf 123709622493337) (lf 3244337)) (node (lf 99516071190661) (lf 139100906021045) (lf 140202699612375) (lf 3408241)) (node (lf 10478164998020239933460) (lf 581639) (lf 8523735087) (lf 1573027)) (node (lf 1384489) (lf 1712209) (lf 1148555359906676926) (lf 17047224446))) (node (node (lf 756688309946753156) (lf 12282388627) (lf 14967070875) (lf 3178821)) (node (lf 47832446984199) (lf 106115691372719) (lf 123710025212113) (lf 3473789)) (node (lf 12953329817) (lf 876623) (lf 1666398938913718322) (lf 16912769148)) (node (lf 1433763) (lf 123159329751184) (lf 3227907) (lf 17047249022))))) (node (node (node (node (node (lf 1335429) (lf 16644735060) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 5704933395) (lf 3350935)) (node (lf 1216014783430647814) (lf 1387141674136125460) (lf 6510321755) (lf 3424585)) (node (lf 118207768879251) (lf 17114341567) (lf 8302034753247350751392) (lf 3408255)) (node (lf 106113677861009) (lf 1794253) (lf 1859763) (lf 12886278184))) (node (node (node (lf 78582687194285503361908741) (lf 16912449643) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719399) (lf 121510599237829) (lf 3424537)) (node (lf 1812127763) (lf 11437260579116744491030) (lf 139103053766869) (lf 3359063)) (node (lf 18143619751945) (lf 869299194305052832) (lf 196819963920422) (lf 15771762704)) (node (lf 10773096719422698307588) (lf 14027432133) (lf 9372081034554964132026) (lf 117659824472116))) (node (node (lf 10134560903) (lf 16040452239) (lf 999917878962176150) (lf 3424553)) (node (lf 5704458261) (lf 12550824091) (lf 69825364418639) (lf 3539297)) (node (lf 972865490711117960) (lf 5704884293) (lf 13429788191944845393964) (lf 15771828248)) (node (lf 2751782919) (lf 7449731087) (lf 1720444884832075870) (lf 138550679928886))) (node (node (lf 2751602697) (lf 797232803100295312) (lf 1117012018962530456) (lf 3506485)) (node (lf 954846693886673028) (lf 864795044787683500) (lf 17114587351) (lf 3539313)) (node (lf 999887088542466190) (lf 117661100425350) (lf 202317522370640) (lf 14228414548)) (node (lf 1333091880732508168) (lf 6510223437) (lf 141304358969537) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 14362173526) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 14698586323) (lf 3522821)) (node (lf 13892722831) (lf 103915996881045) (lf 53332555767885) (lf 3162443)) (node (lf 100615582834823) (lf 12819292335) (lf 9445746396616225063072) (lf 3539327)) (node (lf 1335331) (lf 1925327) (lf 17181909208) (lf 117659019165736))) (node (node (node (lf 13221568645) (lf 16913465468) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 972894631594852500) (lf 3244315)) (node (lf 14161207443) (lf 104465887019158) (lf 139103053717709) (lf 3490135)) (node (lf 1261021641035644936) (lf 1153027620231053472) (lf 1925227) (lf 10200834072)) (node (lf 99517145063557) (lf 14832738501) (lf 1711436586065690684) (lf 16644472884))) (node (node (lf 13355835527) (lf 3288719401) (lf 123709622509781) (lf 3162411)) (node (lf 3556941829) (lf 8389107771) (lf 15101321435) (lf 3457383)) (node (lf 119859250946194) (lf 14295801989) (lf 1957999) (lf 11274616867)) (node (lf 100617059377319) (lf 16040730831) (lf 14093884496544365527102) (lf 14228652116))) (node (node (lf 92919001325703) (lf 3557187603) (lf 6241869851) (lf 3424567)) (node (lf 1237015) (lf 69823216705591) (lf 53332690051105) (lf 3449251)) (node (lf 999903581216882830) (lf 180325276237892) (lf 202317387923504) (lf 15033720928)) (node (lf 792726454291169416) (lf 6510223377) (lf 141304224555201) (lf 1597547)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 8043744303020015894674) (lf 3244301)) (node (lf 1187857) (lf 846776247694688404) (lf 6510321741) (lf 3342667)) (node (lf 14429642899) (lf 106115691421873) (lf 1941669) (lf 92368640737296)) (node (lf 811043) (lf 1679437) (lf 8389615675) (lf 16644374568))) (node (node (lf 13221798021) (lf 12819243183) (lf 52232641372183) (lf 3440925)) (node (lf 1677893651) (lf 4228358203) (lf 1135030266232471756) (lf 3211615)) (node (lf 119307817394327) (lf 581699) (lf 1007723) (lf 100065759117336)) (node (lf 12148056197) (lf 15906480269) (lf 141304224522429) (lf 12214362166))) (node (node (lf 1122313) (lf 3288670225) (lf 123709622509721) (lf 3309867)) (node (lf 99516071190675) (lf 8389107757) (lf 140202833862863) (lf 3342701)) (node (lf 6241624097) (lf 647239) (lf 8523735119) (lf 12214255651)) (node (lf 819750800968704162) (lf 13893165199) (lf 1153061709118554302) (lf 1925312))) (node (node (lf 92919001391241) (lf 12550840499) (lf 104576584825608357357961242) (lf 3211583)) (node (lf 47830433718279) (lf 106115691405495) (lf 12986944728738600452128) (lf 3391869)) (node (lf 6509830161) (lf 745549) (lf 811091) (lf 2031651)) (node (lf 1417379) (lf 123709085556881) (lf 3162371) (lf 16912449603)))) (node (node (node (node (lf 4630585349) (lf 138553498501216) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 1531270608053633044) (lf 3211543)) (node (lf 6493974569610265067656) (lf 1396149973036711974) (lf 8389369941) (lf 3424597)) (node (lf 14429905047) (lf 106115557105825) (lf 196819964149830) (lf 116557896908816)) (node (lf 1859747) (lf 5436448781) (lf 16980599003) (lf 12886376500))) (node (node (lf 4764852231) (lf 11745419407) (lf 1540282755446259734) (lf 3309861)) (node (lf 5704425491) (lf 12685107355) (lf 53332690001999) (lf 3440993)) (node (lf 7969714099905612644488) (lf 1630403) (lf 2056427) (lf 116558433779736)) (node (lf 25841275035655) (lf 6375989319) (lf 1139548160517701820) (lf 123157516910646))) (node (node (lf 1677795333) (lf 106114751766697) (lf 136903762026649) (lf 3375413)) (node (lf 117108257235077) (lf 106115557138605) (lf 14967070935) (lf 3441009)) (node (lf 10478164998020239884300) (lf 5839118407) (lf 69826438094895) (lf 1597475)) (node (lf 26940786663461) (lf 6510223439) (lf 141304359002361) (lf 14227767363))) (node (node (lf 9887797121270329483268) (lf 6863008549520194945170) (lf 14698569883) (lf 3227973)) (node (lf 10256777027746147745798) (lf 12953575607) (lf 141302345490649) (lf 3506557)) (node (lf 15100813465) (lf 876635) (lf 2056419) (lf 17046683683)) (node (lf 1532079) (lf 123159329734800) (lf 3252619) (lf 117661971955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e241ac3590871 0x1afa41bc35f097e 0x189e31388398dde 0x172a41dc275055d) (w 0x100c21d483d8b26 0x16b42b9841a907f 0xbec18282069083 0x210e2b985ca85f7)) (q (w 0x188c30986a7087d 0x211e0668286908b 0x138c222484984d6 0x213638286a69097) (w 0x1c14335484f8d06 0xa84429c62310a3 0x33442ac26b025a 0x216637c86f690af))) (q (q (w 0x6f414f485b8d7a 0x194c0d381f305e2 0x17f42fc85ff0c76 0x4b242ec0010bee) (w 0x15442e4485f81f2 0x218e2c085d490c3 0xa82432c84d0c45 0x1c2433985cb0aea)) (q (w 0x1aac357860b0c1a 0x21a62bd843a90cf 0x16e4435c5810859 0x21be13582a090db) (w 0x1072438c59d0b71 0x43422348738806 0x21de382870290eb 0x42400a48798dea)))) (q (q (q (w 0x216436e487b8206 0xa1a43ec5670b5a 0x9ec0a7487f818a 0x177c438488184fa) (w 0x1ebc3d887b31107 0x17b42f587d2910b 0x207c2f887da910f 0xc0c1034889910e)) (q (w 0x5f40a242f985f2 0x1af437c86349117 0x16742f185bc8c6b 0x223e382869a911b) (w 0x6143ec48918d4e 0x1bbc31b4893903a 0xa0c0af88958cc6 0x179c2ef87da8507))) (q (q (w 0x20cc2f687dc912f 0x1bcc3484899912e 0x227618381649137 0x1aea44fc2e11119) (w 0x228e38188a18e0a 0x1ba42be48a589f2 0x17a428446e98c26 0x22a63778662914f)) (q (w 0x5140bf888b0fa5 0x20c42f187d89157 0x1ab2456c899105e 0x197a457c6cf0dc6) (w 0xc4c15948b190a2 0x22d618982ae9167 0x1af445bc6f90d39 0x1e1c29587d89173))))) (q (q (q (q (w 0x1a9e45086a69177 0x1a9c21c48a189e6 0x1b0e36286c2917b 0xaee23a82bb0295) (w 0x11d63ee88b50f69 0x18dc45fc6ef0d3d 0x111a210c15f0842 0x15cc2e348c189aa)) (q (w 0x2272462c4391187 0x16742dd489d82fa 0x232638286f4918f 0x11be239846f09e5) (w 0x81a07fc61f01fd 0x9ac144461f84be 0x233638286da9197 0x38440348cf8d92))) (q (q (w 0x1be436e48d18f5e 0x195c35c869491a7 0x112246ac1f30702 0x9e414948d78802) (w 0xf1c46248d981b6 0xb842de43c38786 0x5f4183832e878f 0x7cc3038658918b)) (q (w 0x236e206842c8cb3 0xaba46ec30702d9 0x168410348df84fa 0x21d6273887491c3) (w 0x81a471c2750525 0x1be433048e5842a 0x1de43fa801491cf 0x23a636286668feb)))) (q (q (q (w 0x107c14488eb8d46 0x23be37186a091db 0x81a478c8b909f5 0x23c4211430b8616) (w 0x23d636286a291e7 0x1f3a47bc4910e95 0x112a47cc8010312 0x1c1436448fb89aa)) (q (w 0x23fe2c482b091fb 0x4f2240c59f0901 0x15ec20f490182fa 0x195e32b81f29207) (w 0x24160bf84db0a19 0x2372466c8cd0e05 0x21ea46ec18509b6 0x241e086876b0fca))) (q (q (w 0x21ee3f0876710f5 0x66c0ce82b10eb1 0x242e45486fa9213 0x243e146890d8b62) (w 0x1f42488c4990b61 0x244e16a88150bda 0x202a27bc17709ed 0x13aa48ac7cf0bce)) (q (w 0x15ec143447d88fa 0x684330828c89d7 0x5c40b649178c12 0x1bbc355491981de) (w 0x247621c87091237 0x1afc48fc6ef0d0d 0x13e4491c3731243 0x249e2ce85d4924b)))))) (q (q (q (q (q (w 0x19be38486ef0cdd 0x24a6305868706e5 0x17f2495c0670e21 0x4329892d8dda) (w 0x17e433e834a925f 0x81a347c3810d1e 0x1bbc323493185ca 0x24c249ac6df1267)) (q (w 0x24b434942dd85ba 0x5ba496c3810002 0x160c2ee49319102 0x182437b85b0926f) (w 0x24ee42d85b09273 0x19ac151493d89f6 0x9d414a46138c26 0x25062608438927f))) (q (q (w 0x250e34e86f90d09 0x9ac14f494586de 0x25260da8290928f 0x81a302c6070c09) (w 0xa5414983090436 0x13c2303c2751076 0x2536386894b8d86 0x1bd24a7c2ff055d)) (q (w 0x1b143574951909a 0x162a4aac67312a7 0x34c20e49578b3e 0x216c27d49598926) (w 0x22f645e84f492b7 0x16b24aec8b909e9 0x107434f860b0df6 0x2586164832c92bf)))) (q (q (q (w 0x13d24b1c3ed09f5 0x169410349659276 0x25a64aa82a292cf 0x192c4b5c6c50d15) (w 0x18b24b6c1e706e6 0x25be099862d8c22 0x10724b8c8bf0df5 0x1bec35185b10ae6)) (q (w 0x198c333860b0c1a 0x17fc2fe80008c1b 0x182c34f841c8bfb 0x16c414386fb0af6) (w 0x22444a045ff8c1a 0xca2305c403083a 0x16b2331c23d046a 0x9d4148469f8746))) (q (q (w 0x191e41c86468d47 0x79c326c6110c99 0x19d630886749073 0x1a44b9c3ed06e5) (w 0x232e06688ca92eb 0x19a24bbc17512c5 0x24bc0f946118c22 0x24be0da86a28cd3)) (q (w 0xa1a4bcc92109f5 0x25ee2ba860d8c1a 0x7ca4bec3ed06dd 0x15e414f46538ca6) (w 0xa7c17685dc92ff 0x10742b985ac9303 0xdc24c1c69b0dea 0x1a4c1c0498580d2))))) (q (q (q (q (w 0x261e16c82068d27 0x106c4c4c5730b61 0x262e304869d0dee 0x1b04370c6e30dc1) (w 0x263e27d856f131b 0x264633086f90c49 0xa4a4c9c0330525 0x334144421b8436)) (q (w 0x265e3718688932b 0x2c413f49998c52 0x266e4a1841e8163 0x13ea4cec54b0b7d) (w 0x18924cfc1330c4e 0x123c20d49a1916e 0x17e42fb8000891f 0x17e617f83268bef))) (q (q (w 0x18a4324c6e30c91 0x217c432843c9347 0x10f24d2c40301f2 0x14fc4b3496992d2) (w 0x10744d0812c92cf 0x26a64d0841c934f 0x175a179c67705e5 0x100c4a046778b3a)) (q (w 0x26b61f689249357 0x111a4d7c26b0545 0x1aec27a49b1881a 0x26d62bd843c9367) (w 0x26ca4dbc4b50861 0x17724d9c1750932 0x15d42d849b98626 0x182433086f7050e)))) (q (q (q (w 0x18ac47482868c13 0x1bde07782a28cc3 0x23a621f86a709f1 0x10ca4ddc9990261) (w 0x3bc0b649bd869e 0x1e3c260879a937f 0x25be4b786c69383 0x182a4e1c3ed11d1)) (q (w 0xfe2305c0d30926 0x2716051809f075a 0x19ac4e3c7050c85 0x124c47889588cd7) (w 0x34c30648f18806 0x1a9c278460d85aa 0xe0444d86b69393 0xa9c4aa843c8d6f))) (q (q (w 0x226e16f8986854f 0xba24aac1b70529 0x105a4c3c1f503fe 0x22c414340af815e) (w 0x272e1e585069163 0x10ba4e6c93503cd 0x127c30649cf881a 0x274608582ae8c1b)) (q (w 0x274e16a849f0bfd 0x21cc4b8c9710b61 0x275616a80d3093e 0x1a40f389a30265) (w 0x275e03481e69347 0x276628f85710b9d 0x276e44d892f040d 0x14f43f880af0b15))))))) (q (q (q (q (q (q (w 0x147a057c53f0726 0x277e21e89dd8aee 0xcbc195825d1135 0x278e24f887293c3) (w 0x145c14849e5818e 0x152c17d49e78b76 0x167417085bb0656 0xcc413082fa93d3)) (q (w 0x11542c749eb8656 0x160c10a829093db 0xdca4f7c2190b76 0x25c420e49f187e2) (w 0x27ce2c9849f12e3 0x10724fac5510b8d 0x23342b649f7893e 0x1c224fcc5c7119b))) (q (q (w 0x116c2c749fb8dde 0xcbc10b832a93fb 0x8ec10b826693ff 0xdd2500c32f0656) (w 0x17c44f64a039286 0x9d44c986a2940b 0x104c26584449327 0x282608c87f4940f)) (q (w 0x85619882150531 0x1aac37787091079 0x16c42c988308d57 0x224420e4a0b8bd2) (w 0x20a444d4a0d907e 0x1b143684a0f85c2 0x284e26d85d89423 0x4aa50ac62d0255)))) (q (q (q (w 0x232436449a99352 0x149c457843c9193 0x2846508868a942f 0x27ca50cc0ef08e9) (w 0x26640954a1b818e 0xbf44ed499986e6 0xac24edc2ad05ee 0x235250ec05300aa)) (q (w 0x149250fc55b0aba 0x1bbc36f4a218aee 0xabc11e81d89447 0x2352512c58911fe) (w 0x151417782f1098a 0x17242e383bd073a 0x1b6c384856d0ad2 0x1b2436687050dde))) (q (q (w 0x15442c981c50a4e 0x289e0248144873b 0xd6443988910879 0xb414a48918806) (w 0x1492514c0dd028e 0x1abc2bc86c50da2 0x28ae2b8851e8d5f 0xa9a516c49f0b61)) (q (w 0x1b32153c43d0d5e 0x223c38146af93f6 0x223e2c989f88e07 0x1432367c6e30d9d) (w 0x44c48446e389aa 0x1b264e386c893f3 0x5024e3c519085d 0x1a1a4fdc1450056))))) (q (q (q (q (w 0x8d419746879446 0xb7c44d82f91447 0xcc413082f8945f 0x2341244a318656) (w 0x226c51782f904ba 0xa4a124ca3105be 0xbdc1034a2f8b06 0x28d618082ac9467)) (q (w 0x146a51bc44f1361 0x8dc4724a398a82 0x28ee05a89f691cb 0xa4c14c827711c9) (w 0x1a2c1b94a3d8662 0x384217468b8d8a 0x29062c38290947f 0xa52521c3f106e9))) (q (q (w 0x103451f45878b0e 0x291e1d5850e948b 0x106a302c6050001 0xab2344c68911de) (w 0x1cb2477c2fd1446 0xd641534a4984ae 0x292e1ac8526854f 0xc2a526c08d02d9)) (q (w 0x904156430b8622 0x167418885d7149f 0x20ec11e82b094a3 0x1a1c1b94a5384ea) (w 0xfc42a8856d0d0f 0x1a76469869c94ab 0xdc210dc21b0529 0xbb415948d39336)))) (q (q (q (w 0x3744aa4a578376 0xacc11f816c94b3 0x8d41594a5b861e 0x181e529860694bb) (w 0x20ea52fc2570e21 0xd6450b4a618602 0x294416e4a638aa2 0x17c42c74a6584ea)) (q (w 0x29a612b872a94cf 0x27a535c2570e3d 0x27ca536c049009a 0x29c60638a6f8806) (w 0x29ce0c282f9065d 0x29d6005800301cd 0x173253bc0510559 0x1bbc3664a798d5e))) (q (q (w 0x1bbe1f887108d9b 0x10b24fcc29b13f1 0x8ec4b34a7b8956 0xb8c16d820694fb) (w 0x2a0606989f694ff 0x2a0e0fa81ff05d5 0x2a1653f823b0ced 0xcba543c5830bad)) (q (w 0x283252ec2fd14ba 0xbc2174a0d8806 0x95c1f8888e9513 0x2a3603389f09517) (w 0x1c6a547c59313a9 0x42c0a04a9184ae 0x2a562c985c89527 0x9d454bc10b1169)))))) (q (q (q (q (q (w 0x16e42bf851a9533 0x81c18685d89537 0x14e42dd4a9d92ce 0xcac1498a3d0b06) (w 0x66c0eb4a3d85c2 0x9fe0ce827e83af 0x158a2d3c53f0b4d 0xcfc1b245638a76)) (q (w 0x105e1a0841686cb 0x76a1a8c33d06a1 0x66c0ec41db8336 0xd9e19f836683b3) (w 0x6e22a6c5390a99 0xb1c05841b98332 0xb1e2298a448163 0x151a472c19911c9))) (q (q (w 0x64c0e645478a62 0xd2e19a834a839b 0x6a20d3c191034d 0xb944f741a98322) (w 0x27be07c8a1885cb 0x28c24e9c0d313a5 0x131c1e14a198302 0x282e2f88a0a8787)) (q (w 0x287a518c3211509 0x6041244a1f8a66 0x21760c8885c8493 0x2301c6030001) (w 0x180400045fb8bf6 0x9e30780268003 0x7ca054c61d0151 0x19440f946018c9e)))) (q (q (q (w 0x7ce32a81f28c1f 0xe0230ec6910701 0x1a5c1c0464f8d2a 0xf2634c83c88703) (w 0x11da328c6b308ed 0x1bac2be44778d6a 0xf2638283c88afb 0x15f2328c6f90ca1)) (q (w 0x1b14315457d8df2 0x18e633d86388c57 0x9a30dc67b0c35 0x19ec05440278cf6) (w 0x180637886008153 0x183a2fdc6f30bf5 0x1bcc30e460f8de6 0x18f6376863c8c3b))) (q (q (w 0x232ac6ed0cfd 0x1b640f940018db2 0x180e35c860283e7 0x52327c6b90c9d) (w 0xe2c00a467b8fe2 0xd061a080148717 0x5219ec33d0029 0x1fbc00a467f8ebe)) (q (w 0xcce19980148d23 0x5219fc33f0029 0xe1400a43438686 0xe461c88014870b) (w 0x5234ac78b0029 0x1f3400a46978fc2 0x1ace3fc80148d33 0x5235ac7fd0029))))) (q (q (q (q (w 0x1ee400a46b98fca 0x1b6639e80148d8b 0x52375c7e90029 0x1c7400a46ed8f46) (w 0x4e0098394802b 0xe52378c7630729 0x3c1ca40098012 0xe563ba86f0801f)) (q (w 0x2c233dc7750cf5 0x63c33f40b1833a 0x1a463b986908cff 0xd0a199c7610665) (w 0x1d4434a4343833e 0x1a5e3b386968d2b 0x1aca34cc75d0d31 0x1e0435a46b38efa))) (q (q (w 0x1ae63b586b88d6b 0x1b62362c7590d89 0x1dbc37546d98e62 0x1bb63aa86ec8dd7) (w 0x28c200ac7150029 0x178c4f446f1862e 0x43c08286988de7 0x9bc13686688df3)) (q (w 0xa3414381a50e0b 0x3c00987f48e2b 0xa8238ec8250012 0xa4a39ec70f0cea) (w 0x160c2d2821b05d2 0x6c413c829485d3 0x36406f86948ebf 0x1dd610b8a7c8ec7)))) (q (q (q (w 0xcbc19585d90bb6 0xcba3c5c4e7060e 0x1bc653f86f1060a 0xcac12e82611465) (w 0xbf419747a38662 0x1e8c53f825d0f73 0x1bc6378832a8f9b 0x27a3f0c0ef0891)) (q (w 0xa423f2c2370486 0x101449647e98066 0xfb41ba47ef880e 0x124c06388f28fe3) (w 0x4cc4d084228ff3 0x24b624980c70ffb 0xa1a4bcc97906e9 0x240e47388b71206))) (q (q (w 0x17042de821911c1 0x17fe4bd85fe91c3 0x19a24bdc4510b1d 0x1762334c1c1038e) (w 0x97410349a18b3a 0x3c42fe49e984c2 0xf8c1f583809463 0x291601a80e69467)) (q (w 0x29f6098829d03cd 0x2a162a784b90ba9 0x2a7e2b685c509f1 0x2a860c9819103c5) (w 0x29f2551c62d0dcd 0x2a7a53ec64d0c5a 0x188254fc6c70dce 0x151a080c1010002)))))))) (q (q (q (q (q (q (q (w 0x253a310c64f0daa 0x2a9613a86d5823e 0x1f22553c4bd09e9 0x1072554c2ff060e) (w 0x1aec45b88771086 0x1c72555c4f50d7a 0x19dc4d083d909ba 0x2abe044816c955b)) (q (w 0x139c558c3071341 0x121c5534ab38bc6 0x2ad61d88084954f 0x149255bc4e70889) (w 0xecc2de4ab9838a 0x16744638aad1577 0xecc253871c955b 0x2af62ce88c70b7a))) (q (q (w 0x2afe27284df0e39 0x1a62560c0b70c05 0x2b0e004800f0026 0x2682562c1c30545) (w 0x15042b34ac78bc6 0x2b2e2a8851e9593 0x28c2557c11d155d 0x1a40984a3181ea)) (q (w 0x2ac62f18ab0959b 0x209a567c49109f5 0x2b4629885370b5e 0xadc17a81f30cf1) (w 0xbd629b85ac83e7 0xb3c33cc5970b61 0x6a4301863e95a7 0x45c08e87f495ab)))) (q (q (q (w 0x28260908a0895af 0x2b66114822b0b91 0x2b6e19c83350835 0x268256ec5e3118d) (w 0x15e42924adf8626 0xbd629882f495c3 0x2b8e0c9819103c9 0x1492572c4e70fb9)) (q (w 0xb8447140438086 0x106020804295cf 0x1a4a021c06903c9 0xb843514ae987be) (w 0x2bb62c185bc95d7 0x2bbe29b85330b8d 0xdca2e5c59b0b95 0xdc19e4af180d2))) (q (q (w 0x2bce0348132806f 0x79a010c02103c9 0x283a57ac6290c92 0xda507c2e10efa) (w 0x3bc22540378332 0x2b0e3eb8ac295ef 0x12d22cdc59b0b91 0x4c257cc42f075e)) (q (w 0x3c35c4afb8c4e 0x2bf640880130012 0x177257fc92106e9 0x2824223457f8afe) (w 0x2c0e206844c9603 0x792491c92309f5 0x101420d4b058376 0x2c261848206960f))))) (q (q (q (q (w 0x2afe56b8abf0895 0x176a364c6c903cd 0x7140f24b0b860e 0x2c3e1788656961b) (w 0x3bc588c3530895 0x2c561c684b49627 0x25920dfc1bf03cd 0x19d436949658b26)) (q (w 0x12f43274b17853e 0x12f43494b198986 0x31c5554b1b8986 0x11442164aab8926) (w 0xd4c3f04b1d881a 0x2c7e08f88b48fc3 0x2682590c5df118d 0x91444d4b238bbe))) (q (q (w 0x60450c824913c2 0x6740cc82908493 0x2c9e2c18294964b 0x2ca607783530899) (w 0x4cc595c62709f1 0x2cbe24887c6965b 0x1c7a57fcaff09e1 0x2cc63b388050492)) (q (w 0x10ba599c0db067d 0x22e420e4b3581b6 0x1fa41494b3789ea 0x2ce612285628fd3) (w 0x171a55dcabb1641 0x171a59dc4f51146 0x9d458f4b3d8b26 0x2d0606389f6967f)))) (q (q (q (w 0xa8a5a1c3530889 0x180c5188b458396 0xdba5a3c6570ca6 0x2825a4c337066a) (w 0xab25a5c0a30052 0x13742224b4d839e 0x2d461ea8364969f 0x17462e882c50b4d)) (q (w 0x13c25a9c4590b1d 0xe1c2594b5587da 0xa404244b3896e 0xaca014c0a10146) (w 0x164c43e44b781de 0x17ac2c74b578aa2 0x2d6e2f2858e96b3 0x17a417d82df0429))) (q (q (w 0x213425c8438842b 0x2d7e2308b5896bb 0x1e25b0c4ab0865 0x2d960758b638016) (w 0x8641334b67828a 0x1bc618086f08433 0x86619882190b81 0x15b25b4c70d0b99)) (q (w 0x295c2e44b6b8dc2 0xd642c985510a4e 0x29561ac8a5496db 0xd925b7c2bf029d) (w 0x11242688b718096 0x11845ad4b73888e 0x2dde2f3858e96eb 0x2de615880490285)))))) (q (q (q (q (q (w 0x10ea5bdc5730875 0x111a5bec4f50d4e 0x178c3784b7f8226 0x2e062f186768de3) (w 0x163a5c1c071028d 0x23fc2244b858bda 0xfcc2b74b878226 0x28e61a28a389713)) (q (w 0x2e2e22383d306c9 0x2e3e20a8b8d8892 0x40c08480710d29 0x5125c8c141028e) (w 0x2e4e035817b0212 0x2e562a983570a3d 0x13ea5cbc5510b99 0x5125ccc56d131a))) (q (q (w 0x51a5cdc06b0222 0x147a5cec141008e 0x2e7e1ac8835150a 0x149a4adc95b0b65) (w 0x288441a48cf919e 0x2e860da82989443 0x16ea5d1c6bb09e1 0x254c5b44ba58a2e)) (q (w 0x27425b4c8350aa2 0x15c42924ba7861e 0x1ab442c86cf0b62 0x124420188350d52) (w 0x9145274ba986b2 0x2eae0718954949f 0x20ea5d6c40d0891 0x158a53bc27514ee)))) (q (q (q (w 0xd6421f4baf8482 0x2ece02881d89763 0xab405580510d29 0x17b44bd4bb5855e) (w 0x2ee62ab85c6976f 0x155c1aa83c30791 0x147a1e1c877109a 0x22bc29243c9915e)) (q (w 0x176452789669777 0x25225dec30b0bb6 0x27a4193494985be 0x179c2ec4bbf8302) (w 0x2f0e0ec8a349783 0x17642ed8583149e 0x19452a4bc58bce 0x290e0328a42978f))) (q (q (w 0x277e42688fd13bd 0xdca5b5cb6b0c51 0x12ac2e04bc98d06 0x2f3635785c89797) (w 0x298a3e6c18b0f99 0x4845d64a638806 0x6ec08d82b0979f 0x12ec2048b7c97a3)) (q (w 0x216c2d94bd3890a 0x216e24a854312c6 0x11c623684710839 0x2f560c98195053d) (w 0xa1a5ebc0f90879 0xd42164bd984d6 0x1b3c2924bdb8856 0x5d44964bdd8ce2))))) (q (q (q (q (w 0x2f7e0ba84fa925b 0x2b6a5f0c3071781 0x9e401b4be38922 0x4b201bc2990526) (w 0x124c2114be5818a 0x127c56d4be7818e 0x2fa62f683c695b7 0x2564475c8eb050d)) (q (w 0x176c123816c97d7 0x2fbe0d8829897db 0x2fc6206845310e9 0x176a4e5c4d11395) (w 0xf440b64bf389ae 0x34c1434bf58a1a 0x2fe60be814097ef 0x2fee19d83371571))) (q (q (w 0x16ea5fec4db0bb5 0x2ffe2a5859d05c6 0xcaa600c63d034d 0xf4c2244c0382fa) (w 0x6240a04c05888e 0x11442234c0788c2 0x230622a88c09813 0x10ba605c52b0f11)) (q (w 0x10b2606c42d075e 0x11842c74af995f2 0x3046357851e981f 0x304e12582ed065d) (w 0x1e22608cc1113e9 0x12a42194c15930a 0x1b2603486c88867 0x111a60bc1830a19)))) (q (q (q (w 0x25f260cc44500a6 0x112a4bec335066e 0x30621b1c11d06c6 0x112260dc40d08a2) (w 0x17c43e54c1d80a2 0x21b428a8b60983f 0x2d86032813090db 0x2ce62ea8b390bb1)) (q (w 0xc9a610c0b5050d 0xb541434c2385f2 0x309e2c08c18984b 0x4f2523ca470b81) (w 0x136c2854c298212 0x30b6110854c9857 0x176a240c4cb0901 0x16e2617c3cd079e))) (q (q (w 0xeac2158c318b02 0x2fec3db4c33874e 0x164c3744bfb91fa 0x305e26d8c16986b) (w 0x1fcc60f858f0fe5 0x30de2098c18983f 0x2fee5fd86831691 0x147c368896b1691)) (q (w 0x265c2958c149873 0x1f8c39d8bd70d5a 0x1fcc60f845508c2 0x1edc19a8339066e) (w 0x1f9c1f68bfa8f6f 0x2d223dbcc0b0f6e 0xce41f68835109e 0xcdc2a88c389693))))))) (q (q (q (q (q (q (w 0x22942e64bfb8676 0x30561b284449817 0x236a3dbc7b70fe5 0x111a46dc0e108a6) (w 0x51260fc41309be 0x13045a4416382c6 0x2d7c2ef87e70ff6 0x2de60878b789693)) (q (w 0x1f9a61cc31d0f95 0x2db44be87fb16b6 0x1a8447e8877132e 0x42c56d87b70d36) (w 0x1edc2c78b490fee 0x51461c82b295b7 0xf4c1b2804b00aa 0x1edc0898449088e))) (q (q (w 0x2d262ef858e87a7 0x2fea5b6c45f0b1d 0x16241574c3987da 0x30f6255842a9877) (w 0x50261fc0e10529 0x12c5c34c4182fe 0x117c3f94b878092 0x311624c84fa9887)) (q (w 0x17c43fd8c390fcd 0x1f2c3f98b6d16ee 0x9a41434c399886 0x30e456d87de9887) (w 0x11844be87e695b7 0x31264b58c4795b6 0x1fdc2ef859d173d 0x25f434288b717c6)))) (q (q (q (w 0xce419b89410ff6 0x1b4461c87df0676 0x118456d49419892 0x311a4a0c9410fce) (w 0x25064a086ad132e 0x287402481630895 0x162447f8a25055e 0x11642c7852b07a6)) (q (w 0x1d844a087e30226 0x35c14a41638f6e 0x58c3f943d38362 0xcec19b8aca82c7) (w 0xcee0d8893e866f 0x3c00480130d2d 0x9dc1484941900a 0x96c30f497d8362))) (q (q (w 0xbbc17888d48c3f 0x149411781cc944b 0x164c59d41cd8a3e 0x6143c54acb8922) (w 0x12444c54adb8bd2 0x3c00986d8973f 0x12025f1c7470012 0x53a240c4a50826)) (q (w 0xc2c33b42c38586 0x87c15e82069873 0x7ba10fc5bd0b72 0xa1a015c0330056) (w 0x104c5a742bd8e0a 0x59e16181668e0b 0x2442161c5ed1479 0x502488c59305aa))))) (q (q (q (q (w 0x2b140d34b4f88c6 0x194c301863d01fa 0xf6c2b14c478cae 0x160c4774247848e) (w 0x12443748ba29893 0x1d941f684030982 0x65422c845f0ed2 0x782374c593032e)) (q (w 0x1c4c3a7864904ae 0xa8c03880750ce2 0x51c3ab867f00ae 0x5f408581030212) (w 0x3bc0c881950326 0x1db43bd86e917f2 0x179c2f885ed0efe 0x1ba6426883483c3))) (q (q (w 0x2c225d1c52b0e9d 0xb741488b09836a 0x9d43b8818f061e 0x264c170875a9897) (w 0x20ec53b80ab0cfe 0x45433f4c4d9896 0x29dc6268955189f 0x312e625883b04ea)) (q (w 0x313a626c2170055 0x24fe49f8051036e 0x1dfa627c3ed1245 0x27dc5e2869b186a) (w 0x65450684030972 0x1da25e2c49f032e 0x38c3b28bc5023e 0x24fc05a80ab0cfe)))) (q (q (q (w 0x1d6c0778c4b0ef6 0x276c02882ab03ba 0x1d6c13a8771031e 0x276e17e8b4c927f) (w 0x1d6a49fc93f1745 0x294c3b8818f1136 0x63c5844bc5927e 0x9d45e282910ee2)) (q (w 0x24fe49f883b14a6 0x65c0c983590a49 0x28fa5e2c8fd1613 0x24fc3bb4a3f88be) (w 0x6440c98042927f 0x312e0d88aea986b 0x19fa628c2571541 0x113233fc0d701ba))) (q (q (w 0x315625c8c53823e 0x4ca21dc8c30875 0x2e1c0a248c380c6 0x31662c4829498af) (w 0xa8c33886490085 0x6440ca819301f2 0x24fc3ab852b0e9e 0xb840be83308087)) (q (w 0x1924550875b0496 0x1cbc295874f0ce2 0xb846014c5b8086 0x316c5ea82ed0eb6) (w 0x10c397893f0eae 0xbb433b877e8087 0x14845ea854f0aa2 0x2b8c321885111fa)))))) (q (q (q (q (q (w 0x64c5a9872f00d2 0x1d3c49f8757032e 0x1ddc02187690a56 0x1d6c2f687768087) (w 0x29e429040438086 0x24d649a856c94f3 0x316e2a784b90bb5 0x148262ec66f0b91)) (q (w 0x16042264c5f91fa 0x2d6a631c5dd18c3 0x5c43c54c6588aa 0x192c1f686c309f6) (w 0x14ac3a7806915c6 0x25ec39787650922 0x1dec0c785e716a6 0x317a325c75b0086))) (q (q (w 0x2b8c3218c5f8aa2 0x64c295874f00d2 0x11643978ae3832e 0x15f2633c64b0efe) (w 0x19fc365804b11ae 0x15440a081450a42 0x2b8c397817d021a 0x164c0cb81950326)) (q (w 0x10c3bd864b0efe 0x1db22bec75b18ce 0x15f63ad857d140a 0x193462882490e25) (w 0x14ac3a78b090da6 0x1da42f88771031e 0x2c220c7c75b0afa 0x512325c6710d9e)))) (q (q (q (w 0xbb4077832f0b1a 0x6540c98bd50546 0x191445b88728cff 0x92c3b28aa10922) (w 0x4f433f845f016a 0x1db4021877b1116 0x1cbc0be80ef031e 0x6540c982a301f2)) (q (w 0x15f43b4893f0eae 0x63e5e286428087 0x192c021805703ca 0x15f43b481910326) (w 0x27d2021cba30eb6 0x171a2bec5930982 0x21ca325c5930982 0x10c3bb467f8922))) (q (q (w 0x1c4e1f784fa8087 0x25f23abc17d1845 0x5cc099476d85b2 0x2d416a828a8ee3) (w 0x10c3a98191032a 0x64416a828491af 0x654021875311ce 0x25f60628288927f)) (q (w 0x24fe49f86cb1611 0x654550c0d30511 0x2b8e02187530322 0x2c2436986111541) (w 0x10c3a98191032a 0x6440ca897c9543 0x1d6a021c0430ea6 0x1d940c8c45f170a))))) (q (q (q (q (w 0x65649f877b1542 0x14ac3a7818f1869 0x143a0c7c1950e5e 0x63c3bb4195879a) (w 0x1d4e1808b80831f 0x10c33286491869 0x64439740439746 0x317c32f41918086)) (q (w 0x7820c9c1970326 0x2ddc3bf819311ae 0x6443bd875b16a6 0x1cbc0c7876908a2) (w 0x30d439740438086 0x19240c7876916a6 0x63e295874f0cca 0x63c2f381930efd))) (q (q (w 0x2b8c3b2418f8eb6 0x51a021c18f0086 0x12b4523418f80ea 0x10342278a7a8323) (w 0x10e02187768327 0x30b20b1c1630e75 0x10346044197876e 0x1cbe2f18bfe83c3)) (q (w 0xba239dc3a91865 0x2c5c742e98b3a 0x1d6e2ce8aba8e9f 0x1f32310c5310c41) (w 0x5d43fc47658bde 0x1dde1c18b148ed3 0x2aaa1e1c4c70785 0xc03e477b82ea)))) (q (q (q (w 0xe0c1fe407b80f6 0x14076407d87fe 0x9e41e9400581d2 0x3b62ef875a81d3) (w 0xf0a1e9c4c116d1 0x30c56043c387c2 0x1a449540c38086 0xffe08f87b487fb)) (q (w 0x171c10982b7143d 0x194438685ad107a 0x20fc354895310b2 0xa6c3db80fb014a) (w 0x2c3a052c0430806 0x16b441e8213056e 0x254c42c870d05ea 0x20d4328c0430d52))) (q (q (w 0xa6c3db80fd0c06 0x54423b475b8086 0xbd42e385570c9e 0x246c32888590e1a) (w 0x1d6c41f86a912a6 0x100c14d87b7014a 0x16c420e83470692 0x100c37486f50d36)) (q (w 0x106c374869a814b 0x106a052c403014a 0x178449341519406 0x194606d875e88ef) (w 0xd64097886517ad 0x10f2374c0f900d2 0x1d6e1ac840b01e6 0x1d7e0968865107d))))))))) (q (q (q (q (q (q (q (q (w 0x224237cc0dd0df1 0x15ec4b8477f81f2 0xae414f47cd8aea 0x25fc29042b9856e) (w 0x8a611582290ff3 0x4ba115c3590a3d 0xd6421e486581f2 0x24ae0718b3291af)) (q (w 0xa8a49fc4130899 0x6a2139c0fb04e6 0x2ec56a49718412 0x4bc10480cb019a) (w 0x10c03481e703ca 0x25f606e8b828413 0x25fe08380d70281 0x287e22e8189028d))) (q (q (w 0xd3c28d81970071 0x6bc14c858705c2 0x26da2c3c0e100ea 0x26de1c28391067a) (w 0xa540ce85890212 0x161c07080e90362 0x1bc4804a4785c2 0xa540ce8589136e)) (q (w 0x161c07080e90362 0x1ca22c3ca4705c2 0x161c5f7490182ee 0x7440f7458781c2) (w 0x6560ca8508936f 0x20fa523c5df124d 0x1a9e24884f10d4e 0x107421183490fdd)))) (q (q (q (w 0x16ae02185ab0a86 0x89e113822f0ad9 0x30f2550c5731771 0xc1c5094aab889e) (w 0x15b410686209577 0x22944fa4ac18ace 0x14402a844a914b 0x11c025844a95ab)) (q (w 0x166426285c695c7 0x131426388d48b8f 0x9b44234b098086 0x17862f08ade908f) (w 0x10c2587c54b0b71 0xe6c27a4b158b0a 0x10c1ce44f589f2 0x1c560218714873b))) (q (q (w 0x17da334c0430cd1 0x10c00045f78086 0x17ee02185fa8003 0x18123f7c0430fdd) (w 0x10c2fe46058086 0x180e02186028bfb 0x196232bc0430cad 0x10c32946598086)) (q (w 0x180602186008ca7 0x402307c0430c1d 0x10c46a41018086 0x7ce02181f291ab) (w 0x2d1a518c0431461 0x10c5124b338086 0xaf602182bc944b 0x204a021c043188d))))) (q (q (q (q (w 0x1d025a3c74908a6 0x2d1e5a3845108be 0x2da63ff84590e7d 0x14925c1c6030cad) (w 0x2d1c5b44b8f86ba 0x2e8e03b81ee96d3 0x2d625e2c3ef0e55 0xfb42b64bd588aa)) (q (w 0x1d7e07c875e97ff 0x4c004800f0dd5 0x18141c04c099036 0x11e41ec8be29847) (w 0xecc2f18b811342 0x2b761708add113e 0x23f415185790a41 0x2b7439782fa985b))) (q (q (w 0x251a56ec7310e8e 0x7242ae82f118ba 0x30ce2c185b88abb 0x30d60c484570a1d) (w 0x311e4ea85750c19 0x2ce059847f029d 0x112a23fc1131361 0x7fc17349b186ca)) (q (w 0x12ec34942e783ea 0xc2c2ee4c51897e 0x886110808298bb 0x51a62fc3471845) (w 0xbe1a8802f006a 0x17240f189330e11 0xd62c98551038a 0xd40d083510a35)))) (q (q (q (w 0xd629e85390712 0x24ce13580f90541 0x24cc633c2ff0f85 0x31a617686a50cea) (w 0x31ae29c853f0b75 0x20b2636c2cd11a9 0x11644124c6f860e 0x164c26080a498e3)) (q (w 0x130435589aa98e7 0x2014604835918de 0xe24412845f08c2 0x20a41768393071e) (w 0x204418d831718d6 0xc6c2c746ab98e2 0x51a355c8250d56 0x19ea4d5c1450156))) (q (q (w 0x251a638c105021e 0xf4c6374c75838a 0x201460488110806 0xe2422f846108b2) (w 0xf4e1768393071e 0x209263bc59310c1 0x25ec01a4c798a56 0xc1c57e87e9105a)) (q (w 0xa7c3d680f904d2 0x190c4288c75054a 0xe3c1c481c513ae 0x31ac41482ed0726) (w 0x209463c879518ce 0xc6c18b86ab17c6 0xe4c1c783890496 0xc5e08f8afc806b)))))) (q (q (q (q (q (w 0x1f0a355c0cd025d 0x1fa60dd81c5055a 0x1094638827f0b15 0x51401780e101be) (w 0x16343a381471356 0x15c28d882513ae 0x14fc0f181e70342 0x14f429c8389040a)) (q (w 0x130418b402f8f2a 0x20b41f68551111e 0x17c42f388291812 0xe24125852d0bda) (w 0x4ba0d0c393071e 0x68415943178c5a 0xbc0dd81c50f86 0xc943ca80350496))) (q (q (w 0x6862a88bfe805f 0x17c42f38c09105a 0xbc32686e7104a 0xe4c1c783890496) (w 0x306c2068c14805f 0x10965888526864b 0x2c4616481810655 0x204426083ed111d)) (q (w 0x16c2633c24b12f6 0x2ffc36e88591622 0x92c63388050922 0x2352588c593006a) (w 0x2c441334c678a8a 0x2094017820103f6 0x1b242934b118aa2 0x1aac3d646c98aa2)))) (q (q (q (w 0x3bc4ef82750c46 0x1b240dd87e90566 0x11844028be300d2 0xe743e1858f13fa) (w 0x206c4f6881106b2 0xe3c1c4824b1622 0xd43f6852f0726 0x1544412802f0f2a)) (q (w 0x1fa62bc822a8d93 0x2c4630888fd050e 0x34c20e86a50d36 0xb2425588050806) (w 0x14e42dc848318d6 0x252c3724c718a7e 0x30242608bff07da 0x120c1c9838f0712))) (q (q (w 0x14e42dc855118e2 0x25ec258494b8a7e 0x1eb44a58afd13da 0x20a463582e10b72) (w 0xe2429f824b0d92 0xbc29c8393071e 0x175c41646c9904a 0x14ec29f802f0d92)) (q (w 0x179c2eb402f806a 0x1b260ec82ac806b 0xaba4a5c1c503cd 0x1b225d9c2ad1766) (w 0x20d2364ca7704ea 0x37c50f4c71915e 0xbe63c802e98f7 0x10fa63cc35906dd))))) (q (q (q (q (w 0x18c0f34c7d81f2 0x14e429f85b898ff 0x283c2c98a2c9903 0x1445134a0f8592) (w 0x2aae2068aaa944f 0x320e255840d17b5 0x4f247fc8ff088d 0x136c2ea4c85821a)) (q (w 0x9d405782b0990f 0x322608f82b2815f 0x19a2640cc811051 0x3fa645c26d04de) (w 0xd6451040ff8bf6 0x120c2488c808bf7 0x165424485ac9443 0x284e1898a129903))) (q (q (w 0x992646c2ed17f9 0x8040fd88250a56 0x44c159402f805e 0x323e086844a84cb) (w 0x2f3a25bc2ed096d 0x75e0ec81d700aa 0x17ea60ec0551839 0xd92648c84d11fa)) (q (w 0x155446a4c9380aa 0x75e22881d6992b 0x321e29d853f190d 0x15c464bc8fd0455) (w 0xfb427c88a50d76 0x235a64cc4c10aa2 0x180c3204c9b909a 0x2db43a341cd839a)))) (q (q (q (w 0x190606980c5100a 0xe245b684610961 0x245c28d4c9d8726 0x12c409984270c4a) (w 0xe4c1c484ed02ea 0x21ca1c4c53d0a72 0x2014408832f18d2 0x206c22d84550a06)) (q (w 0x14ac3ca80690712 0x163c3208c9d0e8e 0x16e424182c9005e 0xb843d6853f0a72) (w 0xd21c4c5ed18d6 0x14ec29f882d18de 0x7ec1758328884f 0x1d1a0fdc02f040a))) (q (q (w 0xcbc48f83d312ea 0x326432581710e12 0xbc1ac84270aa2 0x20a42c7852b0f2a) (w 0xc1c01a402f8712 0x822102c53b0a7e 0xd24316864d1462 0x25e43638b1b06ba)) (q (w 0x14bc4b18acb1246 0x150c2a880690fda 0x8260e283ed16ae 0x5d41048aa50f85) (w 0xf4c4e987ac87a7 0x2884102882d0b26 0x2d4c2288747100a 0xe24414802f1022))))))) (q (q (q (q (q (q (w 0xbe2c7852b0f2a 0x298a102cc871059 0x105a1e9c1c501f2 0x2bc2c581d90016) (w 0xe4c100853f04ea 0x7ea057c52b0a7a 0xf4c3e180af05fe 0x20144088747040a)) (q (w 0x206c4fe89ed08c2 0x1e541c4858f005e 0x15dc115402f8a56 0x246c36680af906a) (w 0x7ee260864b0e12 0x71429387e10545 0x1f0c17f8c88840b 0x1c2433a86cd040a))) (q (q (w 0x12e413489f50e1e 0x10340eb83250b16 0x14f41c782010a7e 0x164c2c6852b0f2a) (w 0x206c2a881fb1022 0xbc2f3882d0be2 0x223a1c7c3891052 0x2b8c39384b904ae)) (q (w 0x1d3c4fd867b00d6 0x1e540be810d028a 0x20441f6858d0a56 0x17c440d855103f6) (w 0x20a401785e7105a 0x5d410443938712 0x14ac3ca83930e8e 0x20142f3882d0922)))) (q (q (q (w 0xbc2f8881b071e 0x762104c3891052 0x2ecc1598589183a 0x8243e182ff023e) (w 0x206c2a881fb1022 0x16342f385f1105a 0xe24414852b005e 0x1304278402f8402)) (q (w 0x12d4215420187da 0xbe01787d68413 0x1cf21c4c9df0c45 0xe721c7c86710d2) (w 0x24744fa439386b2 0x15dc366822a87a7 0x15444fa83d30e12 0x1ac0a2422b86b2))) (q (q (w 0x109e4b78962882f 0x194a027c04f06c9 0xb2414344b59462 0x14e62608c7c8a5f) (w 0x2ee229dc0f10259 0x1224583453d8986 0x190633485248a7f 0x211a28ec51d03cd)) (q (w 0x70c2fe467b856e 0x71415241c38ca6 0x1c9e2c989f4854b 0x142239ec2ff065d) (w 0x2d419d474788ce 0x16b41cd85668f2b 0x1eb62f485da8737 0x149a3e1c11f146d))))) (q (q (q (q (w 0x6ec29347d78aa2 0x20162b885208fdb 0x3242408c55113ea 0x3f42fe481b838a) (w 0x8b411985209053 0x84e109856e905b 0x2092423c04b0899 0xef42b6402f805e)) (q (w 0x136c2f043bd878a 0x17863e987b50fba 0x39a412c2ff1075 0xce5738aeb0066) (w 0x79a02cc059025d 0x4ba433c1e512e2 0x100c20f843d06d6 0xd241aa8c2286d7))) (q (q (w 0xb842f78330922f 0x1d2c56e874c923b 0xc0415749718e6a 0x204452b8b9693a7) (w 0xbf40cd82069443 0xbc15782b105ee 0x122c24e8c2294af 0x6c010449d81a2)) (q (w 0x8613a82b08037 0xe0256ec63f10cd 0x62448e4b07868e 0x172e17785ca9773) (w 0x307613581a310b9 0x31a6129824f0ca5 0x31ae24d84890d25 0x21a583cb070835)))) (q (q (q (w 0xd6c48b40878462 0xc045634231868e 0x2aec2c189d2922f 0x6740cd82ac98df) (w 0x321e56f87b498fb 0xa3264cc05703cd 0x149a64ec1a305a2 0x327e0e28c750b8a)) (q (w 0x1762650c1c50545 0x7142934ca38602 0x127605f849c994b 0xbc0c482150655) (w 0xbee01782fa842b 0xbe2103c02f040d 0xbc30342f9805e 0x226e017889a8c0f))) (q (q (w 0x2392379c02f0de5 0xbc18548e5805e 0x28660178a188617 0x29fa539c02f14e5) (w 0xbc16e4a7f805e 0x2a760178a9c85bb 0x2782532c02f14c9 0xbc00449e1805e)) (q (w 0x1e8e01787a28013 0x23824f5c02f13d5 0xbc4f448e1805e 0x3e017800e93d3) (w 0x922009c02f0025 0xbc3784249805e 0x2ef60178bbc8de3 0x1d925dfc02f177d)))))) (q (q (q (q (q (w 0xbc10f4765805e 0x30e60178c38843f 0x1d5a30fc02f0c3d 0xbc62e4757805e) (w 0x31760bb84fa805f 0x1aca17ac2f5104d 0x6143a14ca78206 0x92c1934ca982fa)) (q (w 0x32b600486ec9957 0x32be13a810b129d 0x1b12658c11b0565 0x92c1974cb3946a) (w 0xcac16c861e996b 0x32de18385e9065e 0xcc465cc2df05f5 0xbec1954cbb865e))) (q (q (w 0x32ec12d825f1136 0x32f606387429977 0x1cd265fc0c70e99 0x32b2660c0c701a6) (w 0xbea656c013001e 0x330e195833104be 0x226c30f8303065d 0x32ca662c76d17de)) (q (w 0x674003800d0336 0x6141954cb38022 0x187c1974cc79552 0xe8e1d185669993) (w 0x1cbc30f82fb0651 0x178c170876d164a 0x33363b6861e9997 0xbdc30f4ccf923a)))) (q (q (q (w 0x1ee2668c3310656 0x334416d8a7f0c3e 0x24c0b3816c8f73 0x15d414240938212) (w 0x1d0c06687a882cf 0x59e0b385b099a7 0xa5266ac35b0879 0x5b266bc19d0332)) (q (w 0xc545f64cd9848e 0x335266dca9d17db 0x6c43514cd581fa 0x337e65986f099bb) (w 0xc3e1878309040d 0x2b0a4b8c9710e71 0x1cda670c4e109d2 0x2aa41574ce3818e))) (q (q (w 0xcba4f7c0ef13de 0x33962f4830104be 0xe42a4854b0105 0xbde17b82068107) (w 0x1efa673c5550ad9 0x2bac3be4ce9830a 0x28bc1e34ceb8332 0x6143dc4a2f85c2)) (q (w 0x18145834ced8bde 0x1bc614449d893a 0x34405f849c960f 0x127607d88d681a3) (w 0xcc4614c25f05f1 0x187c5394c039806 0x33c617182db19df 0x333a17bc2fd05ed))))) (q (q (q (q (w 0xd2462f4ccf964a 0x45408d86ea98bf 0x2ec065860499e7 0x33de2ac85c899eb) (w 0x31aa67cca7f0655 0x106c06080d50bfa 0x3545c14c6b883e 0x183c17940c18182)) (q (w 0x86653f821885e7 0x31020d3c20f034d 0x4543fa460f8216 0x31c3a44c418236) (w 0x22be45788d699f7 0x15b267ec52b0f5d 0xfcc5cc4cff931a 0x1e563ca8cfc9a03))) (q (q (w 0xc3a4edc9db1135 0x149a155c2ab189a 0x154463b8c4d8d5e 0x341624f88909a07) (w 0x43c0734d078d66 0x20c2684c0ab0006 0x16c40e78593146a 0x1de413a82c91136)) (q (w 0x23d437f88e31a17 0x2b9c417849f13ee 0x1bfc6858cdc91c7 0x20bc24f89f711ea) (w 0x34243fa80dd0066 0x1f6447184190156 0xce3ec88250806 0x73c16e8d050fb5)))) (q (q (q (w 0x39c4c982ab055a 0x106419d86f90156 0x2d32155c0ef04ea 0xa4c10d889b05ee) (w 0x9d44ed433b84ea 0x4d45c28d068df3 0x342437c899301ce 0x1064155833b0156)) (q (w 0x163a155c0ef0066 0x2c940738319026a 0x1c3ae8cd718fa 0xcc20c82ab0022) (w 0x16c42c984748067 0x127c4fb88f50dfe 0x100c16482dd0fb6 0x66c529829b19ba))) (q (q (w 0x1a8a155c2750562 0xaac37c8a570356 0x9d401982b10336 0x1fd2019ccfd0f2a) (w 0x16c2155c1030212 0x1aa442c815382a6 0x1244506883f16fa 0xcee2c984030982)) (q (w 0x1be61fa83f70e39 0x226a3cacbbb17ad 0x98c19380a3011a 0x1de41ee83f30e52) (w 0x276e26c871c91c7 0x2d3614c81af0555 0x37414789b70fe9 0x2d3a147c13d01ae)))))))) (q (q (q (q (q (q (q (w 0x1bc3fa49b7969a 0xa3c06b80dd169b 0x138438e428f969e 0x2f5e270814e9777) (w 0x2df405a8171136d 0x100c21a8419141a 0x332c41849b789da 0x26de17089b70982)) (q (w 0x7ba665ccfb1419 0x177403a82410476 0x341658383150fea 0x22dc315895306d5) (w 0x2242683c66d0ce6 0x1d43fa4d09816a 0x258a685cb07027a 0x343e45b8d0d8d7a))) (q (q (w 0x213445f8cd501a1 0x282c4f986f50df6 0x100c5f78cc50592 0x131c2628d09093e) (w 0x20c42c9849f014a 0x2963bc8189196e 0x12e403a88e30d4d 0x5f45a78d050556)) (q (w 0xc1440e84350832 0xaac06e89550b06 0xc1c193889b051e 0x207419d883102fa) (w 0x10d420c80e9014a 0x1de43b6861f0362 0xf0c1aa8bc8814b 0x146c13c8a4481a3)))) (q (q (q (w 0xb2414c8a410522 0x10644af85b10a82 0xcee0328728851f 0x32dc0b8818b1352) (w 0x1bfc14785931062 0x33ec24f89f711ea 0x1d240d887790806 0x5d468789f68317)) (q (w 0x62c40e849119f6 0x1edc20180a50e92 0x2963ec80330f8a 0x32dc29385511061) (w 0x7bc23181bb06b2 0x1a6c03788fd1116 0x342c06e8a3b0fea 0x3e43a4817d01d2))) (q (q (w 0x1db430f80a501de 0x1f1420184190fb2 0x6c401984350ef2 0x62e2a88a2a814b) (w 0x1f643b6861f1771 0x81a147c82f0ef2 0x39c2a5802b047a 0xca42c182790b76)) (q (w 0x17bc30f82990522 0xa3c3ec82e10eda 0x20bc0d887790832 0x124c4db87d8851f) (w 0x238e2498cca8d4f 0x12e42608ab11061 0x207435387d911c6 0xd42147c82f051e))))) (q (q (q (q (w 0x152c2df851b075e 0xa443ab80dd0b06 0x1db430f82991482 0x3e43a487d905c2) (w 0x6c4052882f051e 0xcc3bc87c50832 0x29607d8c5e8067 0x31ca147c1030d89)) (q (w 0x14ac01943af8922 0xdbc25d80a48067 0xd6441a883711ae 0x1ac2052c40319aa) (w 0xd7c4744317862e 0x319a353c4bf07c6 0x92c5e348378a86 0xce0198cfc91c7))) (q (q (w 0x1722474c4b917c1 0x91410f49a9845e 0x282e4cb8372936f 0x2eea515c46114cd) (w 0x11945bb4a4589d2 0x1b3c3f482a09773 0x235c35886ad0cea 0x2eee02d812e8fd3)) (q (w 0x24da633c109194d 0x91c2ee4937848e 0x24dc0b64c7382da 0x21a64348286926f) (w 0x213431588f506d5 0x3e4424865f0cce 0x424147436b819a 0x42408186b4851f)))) (q (q (q (w 0x287650e833e994f 0xa8a65bca8f1041 0x46c3594cc58376 0x265c0524ccb822a) (w 0x197c33280a5909a 0x1a6c05286a099ab 0x17a45478830814b 0x3416019881d0fb2)) (q (w 0x17c42f28a8f0fb9 0x1f4c2f38cb69a13 0x32de0198d051a12 0x15441ac89df1791) (w 0x126c24488d49793 0x32dc444882e9a0b 0x342616a882e996f 0xcc685c0d31121))) (q (q (w 0x20bc687c0ef0922 0x8b40f94d11996e 0x345649982a31a27 0x118c0a880570289) (w 0x10d420c83ed0462 0x2a43f984ed0806 0x21340b4843d0292 0x1a9434d84b90976)) (q (w 0x2d3c05a841d141a 0x10d420c830702fa 0x9ac24884ed0806 0x34242ff40a98066) (w 0x5f45a780b50463 0x10d427687490fb2 0x342641784910832 0x34460198cb71a22)))))) (q (q (q (q (q (w 0x20bc24880cd0461 0x8c60198cb71a22 0x27261f689c91069 0x10dc62f894518d5) (w 0x251620184bf0976 0x164c325856512bd 0x8c22b2c4910806 0x159427842318a56)) (q (w 0x1a6c45b88770d7a 0x15962488403083a 0xd6441a85710791 0x154426083c98456) (w 0x1596260856498d7 0x2572389c1790e25 0x32de4ac849302ea 0x328c2eb84d70ac5))) (q (q (w 0x20c41808ce512ce 0x2a0c16480d313e6 0x20bc3bc828119a2 0x136c12f8a9c99a3) (w 0x20c46618a83118a 0x1de41408189151e 0x8c441787d90e92 0x42c6844a9d8066)) (q (w 0x22e42784cc38e92 0x3ec07e8945083a 0x100c5fc80a9016a 0xfb424887f30066) (w 0x20c466187c51a1e 0x2a7440e8463151e 0x1f643a484350832 0x23c2054c033105e)))) (q (q (q (w 0xb2442448b982ee 0x168c55d48f18f8a 0x14341d48c2f0e3a 0xc1c26d81850a12) (w 0x212466887c4928b 0x2a0416a86a50c22 0x8c40198403030a 0x2a3e05487d9105e)) (q (w 0x60439e88f10659 0x1c4c394830704c6 0x1a9445b86110d7a 0x12442b2841d1062) (w 0x2a40668a8f103a 0x8c401984030fb2 0x264442440a9905e 0x2a629580a88463))) (q (q (w 0x1f6239ec2d31a25 0x166411548f18bde 0x23c40544a8f898a 0x23c4635881c91e3) (w 0x2a42d488ad0806 0x2a762018cb691e3 0x330e25284ad0e39 0x33460e5836112d1)) (q (w 0xb8c16d82f91991 0x2c3a664c17d1806 0x33243ec4ce58b3a 0x23c43bc80a90e92) (w 0x130456f88309a13 0x1de46764d0f8972 0x1d1a688c0a90fb2 0x12e409184350832))))) (q (q (q (q (w 0x25823a3c81d030a 0x24cc424826305da 0x5cc33a86110e52 0x120c4d3841d0d4a) (w 0x33420181850e8e 0x21223a3c0f9103a 0x2834358861102ae 0x3e43a3875f107e)) (q (w 0x23c440e8d110f8a 0x1f640198d09019a 0x2564249895c82af 0x1de43dc81710806) (w 0x5d44d347479a1e 0x1d1c3e280f90926 0x342406687d902ae 0x2a4019840311e2))) (q (q (w 0x1a620abc52b0153 0xf223a3c1030212 0x263427c43c98aa2 0x30a4195475f8ace) (w 0x23c60c28cf10662 0x33424aec1a51839 0xd64305496181fa 0x29cc4f48b648c17)) (q (w 0x1e424c6c2e305b6 0x10e260ec73316be 0x214442688fd193e 0x1dbc23087309853) (w 0xcac11b88e1170a 0x107416484830662 0x8dc4704c9f850e 0x1a6c0698c9e99a3)))) (q (q (q (w 0x30746548c290cbe 0x14ac20183590c16 0x28645b2460b84d6 0x100c635498d931a) (w 0x6542678ac296cb 0xb2424181910a12 0x1a6c143841d02fe 0x11841ac8c290cbe)) (q (w 0x1e1c0698b650fa6 0x100c135860b0e72 0x13b4232460b8a56 0x307621a8b850832) (w 0xd1c26384c50c41 0x107c21c856b0346 0x22dc42686e503d2 0x1a14341896b0c9a))) (q (q (w 0x1bbc2a883730d1a 0x1d941ac83fd14be 0x1cdc0698c1d0e86 0x16a420187310e66) (w 0x15e428f456b82c6 0x184445b86cf193e 0x1bbe35886a90d5a 0x301c4fd898d0289)) (q (w 0x154437788d701de 0x1efc3ac818908c2 0xd6414084030832 0x27a428b80828eb3) (w 0x9ec61986eb065e 0x43c0828137026a 0xbb415982ad0272 0x276424183450376))))))) (q (q (q (q (q (q (w 0x1c3420e841f0a4e 0x1ab44a988b70d9e 0x1dbc20184390d52 0xbfc52d8cf88107) (w 0x20c25c8ca90216 0x2d7c3b78b850aa2 0x34c5b283590eb2 0x20e305852b0ad6)) (q (w 0x4d65af8b650fa5 0xbea041c0830e72 0x1bbc21c441f8e5e 0x26842a784b90a02) (w 0xd6439782fb0bae 0x34c5bb846509da 0x1064398874d0b3a 0x15ae0418403086a))) (q (q (w 0x2ce2305c06712e5 0x1bbe258838d08f2 0x1d662ce80ed111a 0x1cb24c6c23b1189) (w 0x1a844cb860b1432 0xd643c0840312b2 0x3bc0be8a5c94b7 0x124c05288910f92)) (q (w 0xfb452d8a7f12b2 0x100c3cd87811042 0x2d7c3ac4a5b96be 0x256465287be8eb3) (w 0x1ab415988b70d9e 0xcbc21c81370d52 0x153c120823b0972 0x29fc17d85d71342)))) (q (q (q (w 0x4de171859d0806 0x32cc4ac83ed0149 0x2e1420181370ede 0x10643ac835916be) (w 0x26845ae869a814b 0x1d443c882fb12b2 0xd643ac82e3014a 0x100c20c8b5f14b6)) (q (w 0x58c2b5852b01a6 0xf644d040a58106 0x15ae2ce85d7026f 0x153c1858ca50f69) (w 0x10e425c85d50bb2 0x107434d884d11fa 0x231c2de854b0906 0x296e2ce875d0806))) (q (q (w 0x2d761358cd5050d 0x213421c84b9190d 0xfb45ae89590d36 0x296c1648b750fa6) (w 0x1e1c3ee80d306b2 0x100c04180a50e72 0x2e92041c1630a56 0x29614c82930b06)) (q (w 0x119252dc2e505f1 0x28f45178b850a06 0x1ea2517c7310e6a 0x100c0528a3d98d6) (w 0x2943d94b5d96be 0x28f43d940a596ba 0x2945aec2e1147b 0x1064517840316be))))) (q (q (q (q (w 0x296c19540a5886a 0x1cc46548a2f923a 0x163c23284ed05c2 0x279a52dc4350e6a) (w 0xb9410385a104ee 0x8dc51e89e7964a 0x2d74201832b0662 0x100c5c28b5f0276)) (q (w 0x20c20c80a514b6 0x1d6620c8758814b 0xfb441a81711141 0x124c2eb823b065e) (w 0x1ea453f82fb11d2 0x1d6417182e10eaa 0x16744b88b8508c2 0x16a420180a50b86))) (q (q (w 0x1bbc2de40a58106 0x3292377c59d01da 0x26842a784b918e2 0xc541ac859d0bae) (w 0x1bbc16e8a650f6a 0x10645af81350fba 0x1e7c3ae87870806 0x14ac04180a50e72)) (q (w 0x2963708bfe8107 0x20c44c8b65110d 0x27a419640838b52 0xc560bc88c2826b) (w 0x1064377c4650b1d 0x17b40418123086a 0xc5c41f48a189da 0x9ac6838ca09187)))) (q (q (q (w 0x268a51ec0cd01f2 0x9b46344a5b82e6 0x193430881e9132a 0xc5e18b88d683d3) (w 0x149c4ec867b0cd1 0x1b3c38685510346 0x1ab44a9861103d2 0xd242fe84390d62)) (q (w 0x3dc0f4c35911a6 0x1edc034831701e6 0x317a33dc403019a 0x234c33d84c7098a) (w 0x1a418b80f701e6 0x1edc066840306b2 0x168417681348cf7 0x16f40b889330e2e))) (q (q (w 0x26941648d0700ca 0xd641b583170906 0x1d443c280f90efe 0x3342f684030cf6) (w 0xcbc16d89e8826b 0xdae17f81810f46 0xbfc33dcc7d19f1 0x18b4099817114ba)) (q (w 0x3bc1ac84390d62 0xc5a4d2c4031186 0x3344ecc0690806 0xcd619a8c5e96bb) (w 0x3dc079843711a6 0x269426384c516ba 0x4d4066840300d2 0x297433d49a58bda)))))) (q (q (q (q (q (w 0x3bc5d2c2ff030a 0x1c5c0328c07862e 0x26943a887910eca 0x17b420180cd026a) (w 0x26962328b84826b 0x1e72614c069062d 0xc0c4f346e98dd2 0xb840c2891d0656)) (q (w 0x269406386e9123b 0x48c20184350832 0x1e42374c1350bda 0x17b43748783123a) (w 0x1a460346e9826a 0x247606385ed0806 0x264c5da81b505ed 0xb8413a8ae715d6))) (q (q (w 0x269448e87830ea2 0x106445081350dd2 0x20c091852b086a 0xab43318bb2826b) (w 0x247612082b28dd3 0x29ca4f3cc9d0e29 0xacc1718a7f046a 0xc5c0778aa9198e)) (q (w 0x1e0441087c900d2 0x31c61443178bda 0x2b9e041840301f2 0xc5c55dc59d1575) (w 0x106457389a5018e 0x20c0918403086a 0xc5e45081350bda 0x1e6c2f68abb0f21)))) (q (q (q (w 0x14ac09a88a1062e 0x4d451e8786826b 0x2a7218bc52b0106 0x158a450c0830982) (w 0x33842eb80ed05ce 0x1674643831309d2 0x1ed445088990fba 0xa0409a85a9062e)) (q (w 0xc5e03488c285cf 0x1a943168069025d 0x7a2450c483083a 0x3cc07b87cb0806) (w 0x14ac3c3806916ba 0x7a609a8083019a 0x131421b8c5f11a5 0x3dc07981e9098e))) (q (q (w 0x1e1c201806916ba 0x14ac04180cd0f96 0xc5c3c341e9826a 0x4d42958083019a) (w 0x11dc45089b6862f 0x100c18b84b91342 0x20c066875d0f0e 0xb9c3e988870a56)) (q (w 0x4d40f487dd0b3a 0xc5c07c85e0862f 0x4d404182e703d2 0x2764063808283d3) (w 0x4d429587870106 0xc3c16e892e85cf 0x1ed418bc83b14a6 0x20c17380ef01f2))))) (q (q (q (q (w 0x4d40f4879f0eba 0x254c3868aee8107 0x1d6209ac4c1107e 0x342c0f4c7ab05c2) (w 0x17b409a882b0926 0x1f5460e80830faa 0x325c34d41358106 0x14d4299840312b2)) (q (w 0x15ac5d742e78106 0x1f0455488b30bae 0x167407785ed01f2 0xb9c0f444779056) (w 0x2d9441584770e8a 0x20c3ea85ed026a 0x7a62308b84826b 0xb9e2958c290f25))) (q (q (w 0x3bc07c8ba50f81 0x11de0f487450bda 0x1d1420180c705cd 0x4d440c847703d2) (w 0x1422041c0830faa 0x42c52e4135830a 0x11de53f832c85cf 0x158a2f0c70f1021)) (q (w 0x21dc40847598476 0x5f4173483f91fa 0x22860ee852c85cf 0x208c45080a90f2d) (w 0x152446340838106 0x230e07c8ce88153 0x69e46581a71091 0xa32463c2ff18f9)))) (q (q (q (w 0x13645fa48d39322 0x9bc13686409343 0x26962b186768c83 0x5124dbc4b915bd) (w 0x19bc5cb49d98216 0x15ac4d2466f98ea 0x25ce02e8972934b 0xc3c103827b13a1)) (q (w 0x2a7647e8ca4947b 0x26e255dc5531929 0x26e6189810b19b2 0x2ad256fc1a30509) (w 0xedc1104ab58062 0xede229847e8443 0x320a23fc27514b1 0x42c1474a59889e))) (q (q (w 0x1fbe19c87ee851f 0x337a192c4510649 0x335c3034ae78536 0x1f3624f87cc95df) (w 0x24a10ac5e90429 0x5f460140938016 0x20de298883696cb 0x2aea4a2c5e91289)) (q (w 0x7241144abb8a66 0x27be14d89ee8453 0x27f2068c3e101a1 0xb846674ba58bd6) (w 0x24e1c68092976b 0x27ba478c5ef11e1 0x14c42d549ef8b86 0x219603488648b57)))))))))) (q (q (q (q (q (q (w 0x177c52883131765 0x124c4394a5184ea 0xfa40308c2297eb 0x301e2c182b49807) (w 0xdc24edc4cf13b5 0x21a601c36f1806 0x184c311403f807e 0x184e3668526810f)) (q (w 0x2df260ec1a50511 0x15e44b44c238926 0x1f5a3cac0f90f2a 0x27223ebc359038a) (w 0x1cca614c4030926 0x7141534c5f818e 0x31c63708670854f 0x2182546c9971519))) (q (q (w 0xafc0b54c7d900a 0x320e08d86b4857f 0x21c2422c8450259 0x33fc27c4c878a82) (w 0x325e180856a992b 0x1c42313c6270259 0x1cc41b58c9f82ee 0x1a41f68b2c9943)) (q (w 0xcb412e88e0998f 0x25be034896e999f 0x250266ac08f02d9 0x28a66bc4a5095a) (w 0x23e047816d079a 0x33461958cd10661 0x336625384af0e39 0x32b2505ca0b0c51)))) (q (q (q (w 0x15244384cdf89c2 0xb2c168865699c3 0x3c009833c99d3 0x33c61a7834d072a) (w 0x1edc13581a30085 0x2cac09840438536 0x129c2578cac9657 0x13e45538ae8995b)) (q (w 0x6f44a344f589ea 0x37c3754aa785e2 0x95c0f34ae981b2 0x2d3603a8b4c99f3) (w 0x2b12045c08b013d 0x33c3014ac581fa 0x13fc0b64cff817a 0x33fe67f8ce889ff))) (q (q (w 0xcbc198823d14fd 0x3426207842a9a0f 0x107c2b54d0b894e 0x291466c8ce09a1f) (w 0x26445ec4cd989d2 0x2f62688c12d19c3 0x19840964d13816a 0x9ac07c8175018a)) (q (w 0x239c42688689a2f 0x21a609686250c46 0x23c0b2847d02d9 0x117c5c2447d811a) (w 0xc34189827e9a33 0xd040728430861b 0xe540098009001e 0x22ca218c54919e2))))) (q (q (q (q (w 0xc1c59186f102c2 0x22ce50581328de3 0x234c0994a0b86b2 0x26ee4dd837291a7) (w 0x25a4151857717b9 0x1e563ca857b17bb 0x2d82182c30517e5 0x153c0574b6182e6)) (q (w 0x1e5607c8794815f 0xd643ca4bf3838a 0x1ac0454d1b838a 0x65268ec3910117) (w 0xc1268fc45d0312 0x2b40a743058ac2 0x392056c16d02d6 0x22c44994d218156))) (q (q (w 0x974045833c9163 0x2f6c53f8ab501b2 0x342c2de8b0f085a 0xfec38e859f081e) (w 0x62468f850f0e76 0x22e3bc84ab08ba 0x30f255ac24b1931 0x12ac4364b0f8b02)) (q (w 0x1454587486d88b6 0x2c3e2558bcb0b7a 0x33c42188c311879 0xe541a04bcb8956) (w 0x2c3e22d8b0e9863 0x316a64cc57b11ad 0x125c27d4c5b85da 0x87401443e787ce)))) (q (q (q (w 0x5d442f40298142 0x8ac2b983c88143 0xf260e2883e8457 0x4f242fcb250ea9) (w 0x178c4154b2580d6 0x94c5124d0b8faa 0x171e2a885c69a47 0xcc4197824314fd)) (q (w 0x98c03b81870146 0x66c5d180148487 0x44003800d0332 0x20a607d88289747) (w 0x349629885330acd 0xdcc1b7801f0695 0x2f9607c8be49a4f 0x34a606480b90c09))) (q (q (w 0x2612641c1151905 0x153c646498586b2 0xd643ad81cc991b 0x277c14e8526839b) (w 0x23f40e6429d91fa 0x180432d41cd909a 0x196e1ea85628c03 0xaca695c3ed1a49)) (q (w 0x2ebc1594d2d9926 0x342c1808b81192e 0x1f52685c82b0faa 0x342a697c45116ee) (w 0x3492685c12f01de 0x1f0468586290dc2 0x209c248887c9a17 0x1e4c03483ed1a16)))))) (q (q (q (w 0x34bc40180cd0a56 0x20ac29985370a62 0x1a8c28b8b209a17 0x2cfc3d54a6594ca) (w 0x208c63288191a16 0x2c86415880f0f82 0x2cfe206844f0889 0x2d22590cb210e89)) (q (w 0x20ac4118b4988b2 0x349663288229a17 0x124429488c905e9 0x23fc40183530376) (w 0x14d429983b70896 0x206427388270226 0x116441142f59a4a 0x20ac5908d0b05ea))) (q (q (w 0x111a17ac80f0f82 0x12e42e648c99876 0x173615988ff05da 0x324a430c53710c1) (w 0x1624223844909ca 0x218417688ff855e 0x34ac36d88770b9a 0x44c2998b5f1032)) (q (w 0x44c47f486188b2 0x14d453c48ff88b2 0x23fc17681bb0a66 0xd4c5e6852294f3) (w 0x14dc53c84b90896 0x116408985350a66 0x148e47f82ed0376 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(2,116560313385109),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(13,1333088032240345093),(16,100617462005910),(19,130868728892618215167950853),(20,62871669742819887916654734),(21,792726454291046533),(23,77078245444448234050519202),(25,761166616981053492),(26,9408965514403885097150),(27,887312492832915590),(31,1216014785108762639),(32,196819158228999),(33,421967749017621098016838501415330152333316),(39,13826056335),(44,10330361342607443001351),(61,92369178460297),(62,15034097808),(65,16979255381),(67,1265541735216627734),(69,77380587624853981156090009),(71,62568921720526574835605640),(73,999912927468396679),(80,10330613578273650843668),(82,233653603672112),(84,1153061709319610556),(86,8191336257911895883918),(87,1612476699126775895),(88,100067639189659),(89,14161494171),(96,2150145887743171664255145149112326),(97,1823994134646661126),(104,69824827482120),(116,99517144965267),(118,1148557009912176828),(127,25994340200031293565616132),(128,25994340335139282386731012),(154,9445746397716005191873),(155,9445881522748531531966),(168,3394583760616229994504),(169,14020088513049064120341),(171,92915846799445),(177,548888),(179,114859316620739711664037924),(197,196821105205318),(199,7969754636150751002757),(200,77380587521266241387331744),(201,1139534415213011092),(202,9445746396616225054880),(203,16913375373),(208,202318663131184),(211,762659318920820336917485920260),(212,1315079681447600132),(220,810742502202318980),(223,10920688690259443122183),(225,17613609726801645310645872814238875652),(230,8376877828852411609676381008478212),(235,9187446939736908038311),(236,95668787273862),(237,100067236438150),(240,1121518367436087446),(244,1139547610023469209),(249,4649056922774018572332),(253,572025879535558743),(256,1585336894333091927),(258,7261870226221582252501622537469993),(259,102266259734690),(260,623989487689483388551901577412),(265,1657368647431487533),(266,631417429234187251788138356884),(268,5192923322692747336685356793987216),(269,99517749108884),(271,77380587633858430155210914),(272,15905980557),(275,202315508604967),(276,1612459094592331823),(277,8523595863),(280,10367453008382134755353),(289,633901772346920148354513182865),(291,1958031),(292,1153027619626958993),(306,968378385771577497),(313,1396163716931960851),(319,837769598330101906),(321,227799103071384261606997393420),(327,84122774044726),(334,15237506048676554334263),(338,1396149973036638230),(339,3210102798083458146326),(341,136349710737540),(348,1396149423549374502),(349,155039394127890),(350,51177427936563469212387987540404125700),(351,8191210156572640805006),(353,76473745438468247414636692),(355,968391031027835033),(366,1139514621721690274),(370,1153060604975915181),(371,1153027619761283225),(372,1148555906575147156),(377,3910993502292410744876),(378,69276413902902),(379,869299743725289634),(380,106115691282594),(381,1148524020670759074),(386,9445881507353221144751),(389,1148522920622260386),(390,1148522920420991122),(391,105015642783906),(394,10330613552982870097937),(395,1139511323186708630),(402,1121518367436087502),(409,80273342496835),(410,32039855016569794759639046),(411,24026013763),(413,136349105725449),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(421,1459212463857246212),(424,116561924366468),(433,999917878962151559),(434,13826056326),(435,14362927238),(437,9445872482560169492625),(448,15053020595190753755202),(450,923326993851793540),(452,1265571974269681686),(453,932334193106534532),(455,115759333124481663594061846),(456,986377388634980484),(457,314474552821451140067668394025),(458,119860593524899),(461,114861530230045052840542285),(462,2576175536713327757454785777106985),(465,1657385141381210181),(471,4686035998007800537143),(475,999917329071923353),(478,202316515500080),(481,227057674674255),(483,9445872513898734166197),(484,1860056471401062441),(489,4686022485559650959430),(499,193520556679200),(510,83572547723273),(511,118210386124854),(523,7969714099905612619911),(527,1148557006153965730),(528,227806659927749087301925502988),(530,108207052182773765256364070),(531,3579082699059235029000),(536,626469296850763880140341936280),(537,8302007727800557535380),(541,115465033918161135642271766),(567,12986944727088527310875),(568,1531276106215890964),(570,864788995057369142),(571,633901771793504319193440600224),(574,42207532655818064223487422742362464392),(575,100617461899397),(576,1139534415481462938),(583,12544222866021097775172),(590,1540278906819895315),(601,138553499295956),(602,2150098843603716468584700197396484),(603,100616454529047),(629,1387154318989631508),(634,980554901272097694702830632992),(635,12986944728738600452113),(639,77681785922458677255782542),(654,10920972430230577029128),(657,75263565195212912531071083),(663,1387212592636117012),(668,103367843486942513972305945),(669,10330424396850718212115),(670,1720444884831969359),(671,1531292598890307652),(675,1639378441399271468),(678,138554371571884),(686,572024226576769071),(689,16040706222),(690,4686035998007800537108),(693,1153061709319626942),(702,1720444885033295959),(703,1148548762098712766),(707,8265100717857529208985),(717,1720444884026376251),(723,1144052860663316666),(725,6896328783197754171519024765239302),(739,210015244476503),(741,1720444882952609847),(742,945851479941213921694813511790),(744,1157563659545428159),(752,1945751860129021990),(763,1751936540138848260),(764,869298094457880736),(765,1612476689395933222),(766,1787965337157812228),(767,4612100396326377136148),(768,1373656164356964396),(769,1823994134176776196),(770,1842008532686258180),(771,824258248483979412),(772,15385147558008749203476),(773,1477234008789426193),(774,68725181423666),(775,1013428675696337044),(776,3547445),(777,231454580195366),(781,3547409),(782,14499618272979467206722),(783,869296994543542434),(784,37480722203628425615786028),(787,1589788262325731348),(789,3514649),(790,3547417),(794,2892061),(796,3547421),(798,3252517),(800,59485102989450378726497030797378527236),(803,2892073),(804,3481897),(805,14093884498193632993367),(806,3547433),(807,14942340130748496445506),(808,117110136447123),(809,1783483730447679532),(810,3252549),(811,1819512527466643500),(812,1842030525603495980),(813,16040648878),(816,1265544484197122068),(817,1153027620096827559),(820,262463237744544753136515039236),(821,2548009),(823,4685896367175750819881),(826,3547447),(827,1153061709319880894),(828,1711436584052031547),(829,77380587377136758183805088),(831,12544348973408069525524),(835,202865264607240),(836,1481734860644696132),(837,235850613440520),(839,262470492258846274375257702404),(840,80273342496875),(841,14610298737421724516418),(842,756685010740740136),(843,954843394345042004),(844,105562915258500),(846,3023189),(847,14020088513049064480837),(849,103366375415972),(851,436896997912608790),(853,10330559516384411435016),(855,3137895),(857,1134987379439861884),(858,1143994578694602878),(859,12950091770787864870978),(860,963850593599782998),(865,3514721),(866,819735405523927094),(868,855784546662465704),(870,3449191),(871,3481959),(874,118210453495986),(876,684627416702812184),(880,3481969),(881,9445746394417134698656),(884,77378373754336014643904680),(885,1008886589873487968),(886,810728206269186100),(887,9445854485206171025560),(888,77078356174436329290252450),(889,9408978994412616171680),(891,1396198901304148006),(892,1117016417277452433),(897,3137877),(898,1148538315999994054),(905,1585320401322582033),(906,51177427936563469212387987541813526534),(910,136354073264332),(915,210015244755038),(919,140204712665261),(925,9445872495206566863053),(926,38085775481295445602770983),(931,105563385159812),(935,118761685434515),(937,1148557009173881015),(939,7121289985950399873177),(940,16040706225),(941,188022327025683),(943,4058770138308480204832),(945,7859069664260307075112),(946,9335065917328345809041),(948,436895898468384793),(950,106115422920873),(952,1261021640901402632),(954,9408970012502665863330),(955,138553499295951),(957,4685909895568832315417),(959,3394592769463074103316),(965,9445881501854723227808),(970,391851654179504153),(977,77378373745326065200660625),(982,9408911458013143376062),(987,1491011),(988,77380587377132908953485472),(993,1013431976379195575),(998,562996686692442132),(1003,1612358491425923113),(1008,972895731105456151),(1010,7047444454062500708488),(1012,4058675554467820527638),(1014,196823789453382),(1015,32039670540121858879045636),(1016,180326417072136),(1018,136349240836228),(1020,13209264933137824538662),(1022,27808430103891370167140360),(1026,196820836663334),(1032,1720571878760497190),(1037,1860038328989442089),(1042,106115154485398),(1044,14647106643980540108804),(1046,196819158556719),(1050,188022797295698),(1051,37782953658532082238308398),(1052,1950085029682266120),(1053,104465887043734),(1054,1720444885033271358),(1055,227057674731558),(1056,114860497212369227316109380),(1057,1720444882952806462),(1058,28412966809682178847457300),(1059,8191322758105713942663),(1060,11363577188362450542617),(1061,9408812373322977894598),(1062,3383639),(1063,2810185),(1064,3383607),(1065,2547993),(1066,18740379584583234373206036),(1067,25691961310803128658108438),(1068,3416445),(1069,563003284903133216),(1070,3456788386828252150479121184780894575161032708),(1071,12617801780),(1072,76473745537548538124165227),(1073,1153061708313116883),(1074,10330568524684251570196),(1075,89471283784231328468238340),(1076,232759023736076107084845989908),(1077,1130524467246309524),(1078,9445872513349314060436),(1079,1396149973036736534),(1080,1153061709319864540),(1081,1531274456680013844),(1082,1148536666665402521),(1083,3383679),(1084,3137917),(1085,954847243776589908),(1086,4612235518062315143248),(1087,1387141674136125465),(1088,119859049816219),(1089,1148557009912430812),(1090,8707854093673433104436),(1091,141304224751712),(1092,141303955292256),(1093,972883632652992648),(1094,1148557007965921468),(1095,4686036005155095838768),(1096,414379000178327572),(1097,16644317280),(1098,2531613),(1099,141304358969468),(1100,141303955308668),(1101,869298644079460514),(1102,9408708756992618053774),(1103,1148557007965921461),(1104,2031657),(1105,3137889),(1106,4686022487209388146720),(1107,77077323035185857238147232),(1108,3449141),(1109,972861642218995808),(1110,17248010364),(1111,197368176328726),(1112,215420307399717210549720915988),(1113,2951794321361308123144),(1114,140200014921878),(1115,3416405),(1116,3579060210201847570449),(1117,1572904),(1118,29319919527919614859722784),(1119,3449173),(1120,1121520016703504534),(1121,58337386136381010359820311),(1122,1153061705292841113),(1123,12953510051),(1124,8191327264456805114006),(1125,11363577185613537116185),(1126,210563859349552),(1127,202867277873190),(1128,1116976830227316788),(1129,18135842811238431282331656),(1130,262470492037476332793191841836),(1131,188022327492630),(1132,117110606307475),(1133,990910129817165977),(1134,1148541612990840974),(1135,104465886789779),(1136,77380587498732848208527522),(1137,797206958871617553),(1138,105015844151461),(1139,3416373),(1140,1148555360644636767),(1141,1535760461839351828),(1142,25692699239112873404039188),(1143,9445602261084633686176),(1144,1139534413736255650),(1145,29319845709414273399390228),(1146,3514709),(1147,9297843613625530097688),(1148,954851641957023828),(1149,1013428677844189334),(1150,3383655),(1152,136349106315297),(1153,15384967400829514850324),(1154,9445881507353825247385),(1155,84122774044758),(1156,10939973686),(1157,3121461),(1158,1391681012522254396),(1159,37783433282875301464145940),(1160,1711437685778554933),(1161,9482747967847440818229),(1162,1157562007659987028),(1163,1148557008100139191),(1164,999903580410617879),(1165,3449175),(1166,1076464776828543126),(1167,3449161),(1168,2892105),(1169,3579082725450534092808),(1170,3579091732649788833800),(1171,1153061709319880926),(1172,231452566929416),(1173,7859209291242790887558),(1174,436895897662726152),(1175,103366375415981),(1176,67103426624812603088748686),(1177,11437373172956055117849),(1178,163284859355184),(1179,9408839381174766010518),(1180,1878069772278267964),(1181,1589839396126556220),(1182,37783433305410893599178784),(1183,999919528229519510),(1184,981901280825409620),(1185,2793801),(1186,1148554259522584769),(1187,1396149973036736550),(1188,106115020243117),(1189,1333095729492992008),(1190,1724931989905834064),(1191,106115154460822),(1192,3121495),(1193,3514711),(1194,99517748904069),(1195,1139534965237235890),(1196,1531277205324841013),(1197,37782916796576829731733536),(1198,421971238626495623837783361260723659489286),(1199,37783433354950489835978772),(1200,391858251249369095),(1201,193520556802080),(1202,38388006895683750760775712),(1203,1148555905367113890),(1204,26297162157928486757777430),(1205,3514697),(1206,2951794330158475034632),(1207,1589793210597842964),(1208,684616420914790424),(1209,1477234008789426183),(1210,1477234008789426201),(1211,193520556802073),(1212,3579082725450399875080),(1213,140754200223957),(1214,7969808679346279424133),(1215,7969961813278951940243),(1216,767599902602380218662916603942),(1217,15200680126069894455316),(1218,1477228511097069593),(1219,138551351550127),(1220,1711436584052219964),(1221,15385147558010427047996),(1222,9445881515048862867609),(1223,3984933619668022067232),(1224,2531609),(1225,103366375415941),(1226,11363577184513824161817),(1227,3481929),(1228,24181099080591836279111688),(1229,1481731012152557588),(1230,1139548159443697837),(1231,29319845686869884097691656),(1232,77379554463060768196919446),(1233,1771072099553707761684),(1234,1153061709319487662),(1235,27808430166941764950343700),(1236,14093884496541143916583),(1237,972865490711109768),(1238,436900845599326216),(1239,1396146124611698710),(1240,8191327264457878585478),(1241,1855551772463710233),(1242,1540278906014556182),(1243,1153061709319430239),(1244,9408965499556786864281),(1245,2951794321361308139528),(1246,990910679572709509),(1247,999903581619470359),(1248,9371909852130196578344),(1249,3579091736498079531030),(1250,67707446749699107198189704),(1251,972894631594598548),(1252,436900847076171858),(1253,68010194893611054185111712),(1254,1661854653530554376),(1255,972895731307806868),(1256,104465887019161),(1257,1148524020133937302),(1258,563017029469773877),(1259,1333091880732508185),(1260,972878135564640392),(1261,136354543165644),(1262,196819964026950),(1263,1860047125082587158),(1264,77378373754332164943773841),(1265,1531292598621872148),(1266,1531292598621872153),(1267,6247244621162532862840330308976646),(1268,869296994543485073),(1269,77380661164111952100982929),(1270,140754200305879),(1271,9408663734186053672983),(1272,180324604715016),(1273,4686035991410395021332),(1274,210015244730462),(1275,1531292598487629844),(1276,118209782243481),(1277,972865490711134341),(1278,140754200305877),(1279,1153027620231028896),(1280,77380070868302693309612176),(1281,187472101801992),(1282,136904298913985),(1283,1013430327178879174),(1284,1117010917370028164),(1285,3210093774389515550728),(1286,3468402264857574031380),(1287,114855074157882070537330773),(1288,2941257),(1289,1153061709118447799),(1290,15975024496765919461384),(1291,4058675554468357259286),(1292,1153027620096721041),(1293,4686035991410395021337),(1294,7342628397935618048132),(1295,8301994206003069091976),(1296,14094924861596077383774),(1297,9445602264932722991264),(1298,2576128490155799620174094440783916),(1299,972869339471618183),(1300,7969808689242353901701),(1301,136904298733721),(1302,1711436586065502268),(1303,633901772974109457307273543840),(1304,14647012062339038109700),(1305,15053020599039849799746),(1306,1148524020133937318),(1307,1013431976379195542),(1308,124255820685381),(1309,1531305795311542354),(1310,824254400864469145),(1311,9187437930889862357145),(1312,124807187701924),(1313,180324470562833),(1314,140204377366732),(1315,1148557009912447198),(1316,1143993478645424169),(1317,196819964059686),(1318,8191210148874247389329),(1319,131403921899695),(1320,9408979025199076122792),(1321,100617462079638),(1322,572004984653225992),(1323,869295345343234198),(1324,1139534415213011077),(1325,1771072099553237958673),(1326,9445602261084432236694),(1327,684626311486185496),(1328,1148524020133961878),(1329,572004987136426006),(1330,77380661434361466257318050),(1331,136904298922177),(1332,1134986279256465449),(1333,954842291477291049),(1334,6494006103054195196039),(1335,4686035992510107975700),(1336,4686035992510107975705),(1337,9445746381770133438626),(1338,116558434312327),(1339,104465887043719),(1341,9335065929974743187604),(1342,1072075116632156291904443719688),(1343,1139516821281816738),(1344,1531292598487629877),(1345,138551150149807),(1346,1153061709117513823),(1347,1153061708312854707),(1348,7969952822021810364549),(1349,4686036005155095519249),(1350,233650918858769),(1351,8523571287),(1352,105562780344361),(1353,972878135564640404),(1354,1720444885033402430),(1355,140200014921881),(1356,140200014946457),(1357,9445872506202152796324),(1358,1860047123941613609),(1359,130568674428267821642678304),(1360,1720444882952806479),(1361,3023129),(1362,118210453495989),(1363,11437553313092724973609),(1364,106115690905654),(1365,1139534415213011140),(1366,77380661434360918649061564),(1367,8191322747111268819079),(1368,140204712902849),(1369,140204712845505),(1370,1333162805674975270),(1371,1148536666665402566),(1372,1612342547366469673),(1373,4095582550115855319084),(1374,77380661434360918514974908),(1375,9150557956290641444996),(1376,911161349673136999998436245570),(1377,119860593524928),(1378,11437373169107428777991),(1379,1148557008100139198),(1380,202326045212752),(1381,38388006954232195318456352),(1382,1261030437799796758),(1383,12987070831176964505632),(1384,208924121587772),(1385,208915598639163),(1386,999917878961823879),(1387,136353871487108),(1388,1720444884831576111),(1389,1148541614467588258),(1390,122112428487778905861718020),(1391,11363464594523139973161),(1392,196817279410214),(1393,999917878961578119),(1394,122609976475774),(1395,1148557006153900192),(1396,8265100695865148883040),(1397,1139516820879220900),(1398,1153060607593250995),(1399,100617461874836),(1400,1477224662940590105),(1401,1261030437799796756),(1402,1265537886321950728),(1403,999917878962077719),(1404,76170591758970140204089492),(1405,1589788262325731336),(1406,981902380337037398),(1407,3579091739247529984008),(1408,74961592143371466979074180),(1409,999917329072046230),(1410,1333157301674344456),(1411,761196308224704647),(1412,2576128491667288936085707345477676),(1413,1153061708313116865),(1414,1333095729023189000),(1415,9445872513349314060476),(1416,130881457479332284045107220),(1417,999917878961037335),(1418,1022438075987951764),(1419,1616826354777866278),(1420,122408425186410819356295234),(1421,119688342092277903713206338),(1422,1121517267924459668),(1423,140202162446514),(1425,1148557009912316094),(1426,5903647236803349586055),(1427,138000857333908),(1428,999917328869679127),(1429,29319919473846178935914504),(1430,29319919473846178935898120),(1431,9297978721614351212598),(1432,9445687834975312445456),(1433,421967748591690496340042742049644080152580),(1434,7969952822025031950483),(1435,29319919527918515347783700),(1436,1153061709118423246),(1437,38387896273767753061204000),(1438,1720444885033402462),(1439,1013431976379195590),(1440,1531292598487629849),(1441,999917878962176071),(1442,1396146124410241031),(1443,119311306506264),(1444,1148557009912258713),(1445,7674638256168252850309),(1446,1116985626589282441),(1447,614085967227608350223638904980),(1448,16040648838),(1449,140754200223897),(1450,193520556818524),(1451,572025879401300048),(1452,139104932864216),(1453,140204444491992),(1454,3210116303933598277654),(1455,139104932864153),(1456,153933305790481),(1457,756685561167683716),(1458,9445602263832808669337),(1459,35893456202737897653340617637281005700),(1460,1121515609998917656),(1461,154488766332976),(1462,140754200207513),(1463,119859452272786),(1464,13826056329),(1465,8302007728900404330633),(1466,140204444491929),(1467,140204444418241),(1468,7969817696441138839687),(1469,1540298698834763798),(1470,29319919527919614859411478),(1471,8191327264458147291289),(1472,1148557009173881022),(1473,262463237744553761983627837444),(1474,139104932790465),(1475,7969961814377993674887),(1476,1657384043010195473),(1477,7969961829224487764102),(1478,972895731106103430),(1479,196819158351879),(1480,65288193085858804795580456),(1481,118757524643975),(1482,24025776207),(1483,210015244501054),(1484,4058720595962860273696),(1485,7969961801733610020999),(1486,972865490711117959),(1487,15385147560759206117436),(1488,103366241132692),(1489,792726454089752592),(1490,139104932864213),(1491,100617260753049),(1492,37782510954693660795961382),(1493,117110136520837),(1494,972895731307823254),(1495,16040706215),(1496,188022797295638),(1497,855784546461139112),(1498,9335065917328211648672),(1499,1139547609352544449),(1500,77078208487905295748047000),(1501,1261021641035644935),(1502,77380661294713593589498018),(1503,7121298999747663904913),(1504,9408965514402811355326),(1505,77076142267901661796434054),(1506,1134986279256858705),(1507,572004984653291537),(1508,572004986800750600),(1509,5192923324204827137583255054090392),(1511,7969961830873688367239),(1512,100617260425255),(1513,4612122917624860639254),(1514,139104932864215),(1515,1148540513009492114),(1516,1387141674270367764),(1517,990910679573217413),(1518,3210048751039303434262),(1519,1585320401323032601),(1520,1148555360644874433),(1521,981897982155882520),(1522,10330568524685056933913),(1523,1531277205324726297),(1524,9335178538107838931125),(1525,29319587441475446460792852),(1526,9445881505701805949078),(1527,103366241099924),(1528,140202162692249),(1529,391851654179528729),(1530,1531277205459083284),(1531,1387155418501259314),(1532,972883632652992660),(1533,8523481155),(1534,1153061708313141438),(1535,202317522280496),(1536,1787953244006555652),(1537,54500497985452321573822414011513323526),(1538,972895731106570390),(1539,1130507972356915350),(1540,1008926177124515936),(1541,38387453493361538668937248),(1542,972894631594926228),(1543,140754200305817),(1544,4686022494356482277446),(1545,1153027618216861745),(1546,8191327264458147479686),(1547,9445881507353825247377),(1548,999917878962176135),(1549,1121518367436087431),(1550,11363433067675876753413),(1551,120411020517526),(1552,1387190602873348146),(1553,29319919505400517210931222),(1554,1387177408264028180),(1555,1130525566757953671),(1556,53332622893141),(1557,9445881507354093682848),(1558,15238406781245405315094),(1559,1153061706366836926),(1560,65894242622850078675615876),(1561,1153060608667254963),(1562,77379554481079565961142425),(1563,999919528296767623),(1564,77380661434355418943291554),(1566,9335065929974743187652),(1567,959366238378950809),(1568,136351724003460),(1569,1387207095547764756),(1570,1585335794821365792),(1571,68725315903541),(1572,9445863475360914858144),(1573,1139516820879220905),(1574,210563859267622),(1575,436899746087698440),(1576,119687567288493311217205314),(1577,999917328870719671),(1578,968389381894627423),(1579,65289927183388373549236359),(1580,116010624778388),(1581,1153061699789250623),(1582,1585320401323032593),(1583,756688305986535445),(1584,1130525566690705558),(1585,77077802650529023699435670),(1586,140204444491991),(1587,1134991228871409788),(1588,1783483730447704105),(1589,69825498636370),(1590,20771337592410081520240228794185924652),(1591,9445881507352281538710),(1592,3023159),(1593,9408965499557256626326),(1594,1396149973036736553),(1595,210015244755006),(1596,180325746081860),(1597,8301994206003068993669),(1598,14094924830807066918950),(1599,10920688686960707051537),(1600,1711436585126027349),(1601,1144014920800567422),(1602,968361891083747464),(1603,1153061709319733357),(1604,118210252169382),(1605,262463237560108839246212947972),(1606,1153061707439792191),(1607,999917878962077849),(1608,227055460081702),(1609,13826056359),(1610,4058720597062371901472),(1611,9445881522746383933623),(1612,188022327238678),(1613,227054990278678),(1614,1387137825308483604),(1615,684626314707345432),(1616,633901771793472780796741034008),(1617,9445881521098123124919),(1618,1612349144436236329),(1619,1143998428126150782),(1620,106113677393944),(1621,869299194304921649),(1622,9335047913926496256052),(1623,106115154485401),(1624,104465886920839),(1625,140200685887542),(1626,1153027620230922289),(1627,3579091735399373381657),(1628,9408708777335999340706),(1629,77380661164108104280064160),(1630,1008889885857849365),(1631,1143997876692230165),(1632,98966247743509),(1633,1139547060267884750),(1634,1396207697397170198),(1635,3579091711206761898004),(1636,9445872482559229968537),(1637,1135007721545826428),(1638,869294245764472994),(1639,5192923322692747408753945948192913),(1640,77380587498735597725696160),(1641,8264952076524132671509),(1642,8191286718314249896081),(1643,9335065932723455115348),(1644,9445881522749135642837),(1645,77380661294707545201705110),(1646,103366375415977),(1647,9408843893572164288564),(1648,1265544484331364372),(1649,819738700769837077),(1650,1153061709319733421),(1651,202315508613167),(1652,1819512527668027438),(1653,869295345544487036),(1654,9335065917328345866402),(1655,77379554359466430687420578),(1656,119861063303365),(1657,1008906931979452512),(1658,15089819494548301324294),(1659,1720444884831682607),(1660,1333088032240312328),(1661,136349643087893),(1662,12080980020),(1663,32038969464754120205443078),(1664,4058720595960712658961),(1665,572025876850917414),(1666,2535563671855448907461402672087084),(1667,77380587377129060528570528),(1668,990912329042010308),(1670,228704928890912),(1671,9445881522746383933602),(1672,18135916674775919785852948),(1673,1387190602873364533),(1674,421971072473048145111643598972307040837654),(1675,3579060196456274501657),(1676,1139547609218162841),(1677,47832447131673),(1678,36391186522030295863961056291794813060),(1679,77379554481078466382405785),(1680,810731505945059460),(1681,21103644591356310488466181658901880873),(1683,12102523324817591599174),(1684,15089733919008555704326),(1685,24696938593),(1686,927850937397469334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c42c82d515a1 0xac413a87ab0b9a 0x116443088270a46 0x1f0441181130a66) (w 0x2186077812e8a47 0x203c4118a050fa9 0x29e6678842a91ff 0x1724176811f055d)) (q (w 0x75a29bc5330a6e 0x9d452982b10a56 0x47c3b9831683af 0x12444c14317901e) (w 0x14dc40180b510ee 0x1dcc29881d70c0e 0x209c08f882304ea 0x75e4078819062e))) (q (q (w 0x1034228811f0891 0x1e4c0668cc6862f 0x1f5229bc1750f56 0x47c2268589129e) (w 0xc5c40185370972 0xc5e411852b1046 0xbfc15981bb0a51 0x12444c187d511fa)) (q (w 0xd4c29a85330a62 0x13ac20e4529819a 0x14de3708ac08a6b 0xde41be89630d82) (w 0xfb43f5853306fe 0x78440185290926 0xde63d584b9023e 0x14ac3c980691359)))) (q (q (q (w 0x2d2a1bcc37906a6 0x1a444f483d70796 0x9f413d80551926 0x47c17f894f0566) (w 0x5c40bc87250faa 0x208c3b9831706f2 0x1d1447f881903ae 0x1f0440782f50a46)) (q (w 0x6f60de81c280ab 0x19d430880430509 0x13941b241c384d6 0x23ac54041d78892) (w 0xd2447642f581a6 0x8f45114317834a 0xe1c1c683fa86f3 0x129428481830a0a))) (q (q (w 0x6740cf858a86fb 0x2344f4847686ff 0xbfc08f816d07f6 0x12041c3838d029a) (w 0x132c25285ef0a16 0x614209859f06fe 0x1e9404187a6829b 0x1416134866088ef)) (q (w 0x268a291c4cd1945 0x2e9439f452984ae 0x141409945338e92 0x29fc660817311de) (w 0x1ffc1fe87410592 0x204c5d28b5f0b7a 0x1ee43c787650e42 0x12941e3876b0f4e))))) (q (q (q (q (w 0x6140a685ef0b3e 0x29ac1fe8a54829b 0x1d9c40587650e3e 0x92c52a43c78106) (w 0xbdc3b2832f0e52 0x2e943bc883100d2 0x141609185ef078e 0x1412303c9bf1791)) (q (w 0x16f417181850a46 0x5342f7859f094a 0x1de43dc87968cc3 0x231c3dc878c8e4b) (w 0x17bc3928b5908b6 0x20c0c286610e4b 0x22c4034661829a 0x14ca045c5ef0e92))) (q (q (w 0x20c330808b16be 0x325c1e3414d829a 0x17bc3dc878d19ae 0x250464b85048a67) (w 0x16f42dc82e30a92 0x1e3439f814d0a66 0xcaa282c5ef0f72 0x2bac17081b505ee)) (q (w 0xf741e886068a67 0x8ac03484b90a16 0x65422d808b1062 0xb8c21882f7192e) (w 0x12ac39285bd0b72 0x17bc0a685330a0a 0x160c4778a7e87a3 0x238c39445058bde)))) (q (q (q (w 0x20c417b8ccf065a 0x1704587854b0e92 0x17bc2ce84ab0a0a 0x1e342ce83c68a0b) (w 0xf442f787b90a0a 0x1d9c5d28778878f 0xf440c283c687a3 0xf4633182ac878f)) (q (w 0x6d417b832904ce 0x2bac13a82e10bde 0x14162d48ceb0eca 0x17bc3ff89ed100d) (w 0x13445e54607878e 0x10342278a591602 0x5345d286619026 0xf1c28286070bde))) (q (q (w 0x17bc62586608c0f 0x2e9430383c7029a 0x1ffc5ea8806829b 0x24220a6c3c7029a) (w 0xf1e14d8ced023e 0x534041876b19d9 0xd7457043c7878e 0xa1c14680251916)) (q (w 0x240c47e8c9d13ce 0x4cc312862311ce 0x1e9c063822502e6 0x1dac16482e114fe) (w 0x2bb2303c0830fc6 0x198c19582ad0a06 0x2382330c5ef05fa 0x17bc194867b0a06)))))) (q (q (q (q (q (w 0x1c8430382ff0cc2 0x1d043c780690eca 0x17bc2c788ff078e 0x204c0a680830ed6) (w 0x27b2281c14d0106 0x9340df46078bde 0xb2c1a3833511aa 0x15ec2038405050e)) (q (w 0x22dc3248c9d083a 0x1ff4312862911ce 0x330c1dd81730266 0x33403187f30906) (w 0x160c1e888e0837f 0x33e2126c5bd0652 0x20c47f89e7038e 0x140c30387f3029a))) (q (q (w 0x18a4324862511ce 0x89403181730266 0x198417087ae8cc3 0x33ec12682c914fe) (w 0x140c303814d0bde 0x14143d7424d85fe 0x20c47f824d037e 0x181c39483c7029a)) (q (w 0x181c3bc87650a06 0x181c1e387970a06 0x140c30387490a06 0x6fe00980ea829b) (w 0x9363b580830ecd 0xf1e57e80831281 0x1ee43b282e70431 0x8660a681890bde)))) (q (q (q (w 0x864281c9f90499 0x10640454219829a 0x5345af81230432 0x86604188128117) (w 0x181e0a6850596be 0x22c25585030a65 0x14ce0a681890bde 0x29ac38f806714a9)) (q (w 0x1986041880b0f1a 0x1d9433086070ffd 0x12ac28185ef0f72 0x5340c48ae70116) (w 0x5044fd8b668c0f 0x14cc30384570226 0x12ac28187b90eca 0x17bc0a681890116))) (q (q (w 0xf2c00783648117 0x17bc2868c8f029b 0x115c25684a50312 0x43403c81448a07) (w 0x140c268800f0012 0x129425684570312 0x14ce26a85088a07 0x17bc22b81890a06)) (q (w 0x115c0c485328a07 0x4344d845338bde 0x115c1fa84fd001e 0x1b8a27ec4a5095a) (w 0x181e2f784570312 0x181c29984fd0a05 0xfdc015808489fb 0x29fc1218d070fca))))) (q (q (q (q (w 0xcbc5d1814705c6 0x25c13180770662 0x6fa04bc1890bde 0xfec61a84ab094a) (w 0x115c04b8189176a 0x2dca04bc5ef09fa 0x3ac08389ab082a 0x25c2568c350e76)) (q (w 0x13f42f78457176a 0x239c5ec40978312 0xa8434b866d01a6 0xd043768a7b04d6) (w 0x2e7407781070d8a 0x115c04580970282 0xcc416481fd176a 0x17bc12d832f05da))) (q (q (w 0x63a04bc18909fa 0x96c1bc80970056 0x13f422b81890bde 0x25e265837c8057) (w 0xeac1d381991535 0x12b40c88c3514fe 0x6460c485ef08ae 0xac0c883951991)) (q (w 0x115c27e85ef012e 0x14341e58c8e8057 0x115c0c4802b09a2 0x1a457d402b8bde) (w 0x4cc00f84228323 0x22dc363862d0196 0xb5468b41bf8d7a 0x72c1b087948487)))) (q (q (q (w 0x7e40ff826686c3 0xdf61698ade83f3 0x1fba1cac4850701 0x108c20e803d003e) (w 0x11121d3c12d0266 0x151a27ec33f0682 0x8aa281c6590dae 0x165441b45338982)) (q (w 0x126456985b10a8f 0x151e2cb85468c0f 0x27ec15980490d2d 0x5f417f888b04fa) (w 0x233c5ff4661929e 0x198633087ce8cc7 0x2f0401a83d9175d 0xc044e982b30b06))) (q (q (w 0x2004299880b0f9e 0x48c330846116d2 0xd644e143d98216 0x277c542843e8cc3) (w 0xb4c636443f909a 0x3bc05a8aee8daf 0x22c2392c1310266 0x100c4d3476584d6)) (q (w 0x33340f747b9893e 0x2e945ea824c8fcb 0x1fae2958750849b 0x3400380110d31) (w 0x1b3c3878c7c9163 0x71463a86710cea 0x17ee25c85fa919f 0x176a470c5df1349))))))) (q (q (q (q (q (q (w 0x23f4293854f0bf6 0x14322fdc359109a 0x1adc26448e388ae 0x44c0eb83b68993) (w 0x318a1dbc453081a 0xf6e0b683d707b6 0x1ade0e5835d0a4d 0x2352475c4070839)) (q (w 0x1d842bb8405105a 0x3ac0a0482d8ee6 0x1cc4458817d01d7 0xa0400380110832) (w 0x1de422c80ea91db 0x1ae4458817d0502 0x1c483800d0022 0x1fd2075c4190e62))) (q (q (w 0x75c0f048ff88b2 0x1cc43fa8453081a 0x1a5c0068011000e 0x4435c890701d6) (w 0x3ae398800d000e 0x24420ebc0b51849 0x1df2481c1d71216 0x1e041358903170a)) (q (w 0x22c422f814116ee 0x31d434a49038e62 0x197c17681ed10a2 0xbac0eb832b0662) (w 0x1dbc12685f10efa 0x117c0a081451206 0x1c00881f70ef2 0x9ac1408203001a)))) (q (q (q (w 0x75e458873102fa 0xd645ee81c50fd5 0x1c00887f504d6 0x3ac0eb80ef001a) (w 0x9ac1ac896883af 0x151a0f6c1c50806 0x198c2d985b10aaa 0xcac12586f50592)) (q (w 0x1ad418388c50bf6 0x1c0088491075e 0x1cc40be8761001a 0x714041877d1162) (w 0x1184476490386b2 0x1d9c34a81ed01de 0x34003873103ae 0x1ad20f6c0eb0022))) (q (q (w 0x1dbc1d789030bce 0x1a54041877d03da 0x1d9c008800d000e 0x14ac45880eb03ae) (w 0xfb462240eb8ef2 0x7b625c8b4283af 0x51a476c3cb06c9 0x28ac4584909816a)) (q (w 0x14cc3b749418e62 0x1cc44fc876b1282 0x1b144588cb30f02 0x25a6008800d000e) (w 0x154463b84b713bd 0xa3c15944b790ee 0x4407586c505fe 0x1cc40cd800d000e))))) (q (q (q (q (w 0xb8442f40eb9162 0x29bc3b5419b8eaa 0x17c45ba8b530f02 0x2d43be8c3f0ece) (w 0xb240cc819d052a 0x1d540cd877910be 0xa3e39888b101d6 0xdfc2a683870b4d)) (q (w 0x10741a284010a36 0x283c37d88bf0846 0x67c0cc81f70b86 0x1df424f820303fa) (w 0x1a521c3c767016a 0x2d4c3b580331206 0xe1c35a8cb30bce 0x1dcc00680070022))) (q (q (w 0xa5461f876710be 0x1cc4458819b0ef2 0x6640758755033a 0x2ac2075c28f0ede) (w 0x92c462428f8972 0x3ac1ab85530cc6 0x179c3988cb3038a 0x443fa87eb1162)) (q (w 0x1faa1c3c00d000e 0x346434b4663994a 0x17b45a9876b0106 0x1cc400680070022) (w 0x1c2c59e47319162 0x1cc4331877d0d9e 0x156c261877912d2 0x3ac1ab83870f02)))) (q (q (q (w 0x3ac4a0876e81d7 0x3400380110fea 0x17a426988e281d7 0x4400387f4870f) (w 0x15443c0455b801a 0x1cc625c854f148e 0x1b12471cac90a35 0x1c00888c7918e)) (q (w 0x1faa481c75d001a 0x2506075835917e6 0x1c00887f51206 0x180412c4969801a) (w 0x1fc403480ea8c03 0x146c29583450d2a 0x216448f85b30a82 0x126427886bd0d7e))) (q (q (w 0x66c42f877d0592 0x66400680070022 0x1de43ae83ed033e 0x3942da8b1c90bf) (w 0x1c00881f705d6 0x1a5c206837f0406 0x1c00882c91092 0x16d60918281001a)) (q (w 0x95c19681810029 0xbb44eb85e70496 0x1c9c63a81c50f02 0x443be852b0d2a) (w 0x23824c1c00d000e 0xf2463a878105da 0x16d44c187eb03fa 0x19d4326861110ee)))))) (q (q (q (q (q (w 0xfb427886c70d76 0x25a435c89030eba 0x217c0068011000e 0x2c7434b45b58ef2) (w 0x1ae424180e50926 0x34008800712d2 0x48c42f82810ef2 0x2c2a2dac0eb0b6a)) (q (w 0x179c228844516a2 0x1ae43fa840d001a 0x1d7400680070022 0x1de23f5c5b50972) (w 0x1fae48187eb1282 0xc941bf838d0b4d 0x443fa840d0406 0x130435c800d000e))) (q (q (w 0x1c00887eb0f02 0x80e2da84b9001a 0x1a543318a1112e9 0x1144222852b06a6) (w 0x103407585510ef2 0x443c084c10d72 0x12e4481800d000e 0xc1c470437f8b6a)) (q (w 0x166a331c1fd0ef2 0x198c1bf47eb85de 0x1e02101c75d0406 0x1e021bfc4c3051e) (w 0x20da331c4bd1566 0x150c420485f85e2 0x1a434a4841868e 0x442ad80eb0a56)))) (q (q (q (w 0x4ba4a0c00d000e 0xdd419a8cf501e2 0x18b447e891f0d6e 0x159c37386db0dbe) (w 0x66428d85410e62 0xfb43b98761033e 0x250410187671206 0x156c1bf866301d6)) (q (w 0x4400389690d72 0x260e3ae85b5001a 0x80c3b383451259 0xdd2496c0eb1282) (w 0x1b7c1c0891f068e 0x1dcc3b085671306 0x2504101876707da 0x25a435c837f0cc6))) (q (q (w 0x146c39885410eba 0x67c0cc892d0b6a 0x3400380110ab6 0x158c2f38b0a86eb) (w 0x15345ab83830f02 0x1df40fe81f70a82 0x82c15c882c83ef 0x23f45ca829f13ae)) (q (w 0x15dc33a864d1316 0x1a3434286830af6 0xd443f88151072e 0x7140fb851b068a) (w 0x1df4248852b0d2a 0x25042ad80eb06ea 0x16d425c82030ece 0x1c008875d1206))))) (q (q (q (q (w 0xfb40cf8199001a 0x67e140819a82a3 0x27f20fbc4d3146d 0x61437141fd8be2) (w 0x1dba101c44511da 0x231a0a8c151140a 0x1a540a8876b1a36 0x3400380eb0a56)) (q (w 0xea428441518022 0xdd62d18b388573 0x14220a8c1511161 0x67461f437f8946) (w 0x5443fa419d8332 0x1e0068011000e 0x362f481851855 0x462f484d30405))) (q (q (w 0x23ea0a8c4550889 0x1132101c457021a 0x12242d8455b89ce 0xe2c295871c8913) (w 0x16d60038391070a 0x1a52331c9070899 0xcfc55b47318a56 0x126c420475d8682)) (q (w 0xd0419f86628937 0xcfc2244663886a 0x23fc08680070682 0x2ec06586028ec3) (w 0x32e50287f48177 0xe141c8838b1586 0x29f454f476f800e 0x1a41f6817904ae)))) (q (q (q (w 0x1b645618249002a 0xe2c3b78c090ec2 0x1a540038391070a 0xb842d347738b6a) (w 0x1b24374858b03fe 0x16d43b986c504ea 0xe2c56183410686 0x170c00383850722)) (q (w 0x2a9456146c985da 0x1c1c883850716 0x1c2c12580a48ee7 0x12e40b089f5064e) (w 0xb642a884450892 0x1c742f685a70b1a 0xcfc1a1858b0b22 0xbb42e18ac30682))) (q (q (w 0xe141c5876f1812 0x29636480070722 0x1b3429582050d29 0x27d438787090cea) (w 0xd0419f84450972 0x16342c98551000e 0xe2c56185ed0d66 0x1b240038391070a)) (q (w 0x29413487730d8a 0xf2434a40a58fea 0xe2c38e84b90a56 0x1b1400383850722) (w 0xa8c0e2873082c3 0x21440b0844d01de 0xe2c38e8341067e 0x9ac00383850722)))))))) (q (q (q (q (q (q (q (w 0x58605286ed0d8a 0x19c433a86cf0bc1 0x11444ca8696840b 0x3d4078844912ba) (w 0xccc34882a301de 0x1a435545e184d6 0x3bc22886970d57 0xd0419f844d09fa)) (q (w 0x1b2425c82048d93 0x16d434a81c50bc2 0xbbc0b086230cbe 0x1b641a0833f0d8a) (w 0x1c7405286ed0ec2 0x1c1c283910716 0xfb40dc88e282c3 0x47c15981d903ea))) (q (q (w 0x302419e83430db6 0xe141c58ac3140a 0x16d60ee80070722 0x16d441f81bb1911) (w 0x584052855105da 0xe441c2838b0e3a 0xe2c38e8731000e 0x31540038391070a)) (q (w 0x1c1a0833f02c2 0x1b643bd8696814b 0x116422884b902c3 0xcfc08f8449089a) (w 0x16d600380a50682 0x2b0c2da8a051811 0x1c1c283910716 0xcfc26a81508b6b)))) (q (q (q (w 0x1a522f0c0070682 0x1c3c33a852b054a 0xcfc22480ef172e 0x16d436280a50682) (w 0x11440b042a5800e 0x302405282a508b2 0xe441c2838b0bc2 0x16c19a4161800e)) (q (w 0x1074211812f080e 0x19cc27788b70c56 0x33443788570cda 0xb8416c85a6854b) (w 0xcac47283308d93 0x1b2407382928e63 0x11441a083430b16 0xe141c8838b1586))) (q (q (w 0x12c45f446c9800e 0x31c50a86c68ec3 0x540bc871300ca 0x1acc248858d0492) (w 0x302434b80ef0ec2 0x1c1c883850716 0x15362a6851a82f3 0x1bb4364858302f1)) (q (w 0x114436c8697054a 0x113427e866301de 0x58425c84bd0986 0x16d436285e11812) (w 0x2b0c1a0833f0d22 0x1c1c283910716 0x2963fa80a50b86 0x25ea0b0c49109e1))))) (q (q (q (q (w 0x139c59c41798bce 0xe441c58ac30bce 0x1c05286b5070a 0x16d6228875c854b) (w 0x54363862d16c1 0x1e2c0b8818112c6 0xd0419f844d01de 0xe141c8838b1586)) (q (w 0x139c05286b5000e 0x1acc24880a50d6a 0x1a5c2f382a50b3a 0x2b0c05286b50b6a) (w 0x1c1c283910716 0x5462698150802b 0x302400a8b5317c5 0xd0419f85e702a2))) (q (q (w 0xe141c8838b1586 0x1fd405286b5000e 0x328c2c182ae802b 0x1dd419540a58602) (w 0xa962ed832f02a3 0x17442d381ff1765 0x9d42c78b5b0b16 0x1a541a18d1b0d8a)) (q (w 0x1b64295845b187a 0x2bf419e8341147e 0xe441c2838b002a 0x12644bb45b5800e) (w 0x294436086b30ba3 0xdcc35a86c5132e 0xfb41ac853317e6 0x1b6403485b51812)))) (q (q (q (w 0x2bf41a0833d147e 0xe441c2838b002a 0x16d62958695000e 0x3bc4ba884f11ad) (w 0x1ad454c88b50db2 0xd6413a840318d6 0xe141c5801515fa 0x2eca2f0c0070722)) (q (w 0x2ef2162c1ff058a 0x86a331c27509b6 0x17945ba866301ce 0x178460482c50b4e) (w 0xf1c34b852b0d2a 0xe141c880150b6a 0xd0413a858b0716 0x1aca073c343000e))) (q (q (w 0x16d434b83c7093e 0xe441c58385002a 0x1a2460142c5800e 0x100c07e80fb066a) (w 0x2d42f382e8878f 0xbb42a785dd0bb6 0xf1c44882a7142e 0x1ad425c84bf0976)) (q (w 0xccc3488c6b1392 0x1b141ac81c50806 0x1a5c295869501ce 0xe1400a8afd0b6a) (w 0xb1400383910716 0x131c26283c685d3 0x2dd435a822b14c6 0x2f8c16282e91812)))))) (q (q (q (q (q (w 0x1b141ac81c517e6 0x1a542da869701ce 0x2bf419986910a56 0xe441c2838b002a) (w 0x6e42a640e7800e 0x39c62386ec8373 0x5457e80830d66 0x1c1c883850716)) (q (w 0x10bc5ba80e4858b 0xb1434b845b01ce 0xba6003833d0682 0x16c43808b110de9) (w 0xba435a85930aa2 0x120c05a86b305aa 0x116c215842f187a 0x5457e8341067a))) (q (q (w 0x1c1c883850716 0xb1434b80e70dda 0x2bf429986b485d3 0xe2c1748c09002a) (w 0xcce0038391070a 0x2a1a104c45f0411 0x2b0c18082ad0bce 0x82436c8bf30d8a)) (q (w 0x7d42b181d906b2 0xcf41a185a90372 0x5457e82e90682 0x1a5c29586950666) (w 0xe2c1c280e7058a 0x1a6200ac0070722 0x7fc120827f0de2 0x162c18688e10cee)))) (q (q (q (w 0x54359859d0bbe 0xd041a180e70666 0x24a00ac7f5000e 0x30620dcc4d902fe) (w 0x132c60c41ff89a2 0x9060c488a68413 0x31e213fc5730879 0xb16201841b1286)) (q (w 0x9d453080511469 0x35c06e86b880a3 0x41408786b885d3 0xcce42c85b2861b) (w 0x59e473885902cd 0xbd219ec5710b61 0x124441942f585aa 0x16c0e643438106))) (q (q (w 0x1a459541cd80be 0xe460e289ae870b 0x3141e3c175084d 0xd645ee443d80d2) (w 0x9fc2d6454d838a 0x72c04381308b17 0x9ec103408780b6 0x12a40a641cb94ae)) (q (w 0x536284850d0946 0xa32284c0691619 0x2cd22d3c0c505aa 0xb340de45b58822) (w 0xb5c2a285b28bc3 0x19de26f8cf08cc7 0x1a260ba80691249 0x202a348c62b15e5))))) (q (q (q (q (w 0x22242c7469596ea 0x1b1623084ed0d2f 0x2592364cb190cad 0xd3421946d98982) (w 0xdd61c683748867 0x1e7a376c52b0f05 0x1e92378cc0f0be2 0x28042eb475d8066)) (q (w 0x117c5bb879e8ec3 0x1ec42ef8b6c8edf 0x1cd468d86ec8ee7 0x177c4bd47738ee6) (w 0x1dcc3d347758f62 0xc4c2b547738eea 0x337a3bac5df195a 0x15241858b230ad6))) (q (q (w 0x1e743ba888519ca 0x177c2e187550ee6 0x2acc3cf47738f62 0x1dce3d8877308ee) (w 0x1dce3b985330f65 0x48c6608493084d 0x5d4295878300d2 0x3bc1a989ba8eeb)) (q (w 0x103422881e1088a 0xe143f089248ef7 0x1a41f6877b0972 0x14ac3c18451081a) (w 0x3923bdc7730f4e 0x1dec3d240e58006 0x1e7a3bac1750eea 0x1dd439a8459170a)))) (q (q (q (w 0x1dce3b987a70f62 0x1dd633a86cd0ff1 0x1e743878709038a 0x1dee17682ff0b92) (w 0x1ea43d88ba508ed 0x5cc29444778ee6 0x1ea45ea84768f03 0x29c223bc7b10ee6)) (q (w 0x6143bd832b0592 0x17c43c189fd0f4a 0x154437887350b26 0x14ac23b8a050f4e) (w 0x116c3ae87a68ee7 0x1eca3aec7ab08aa 0x1d745ad87738ee6 0x1aec43b89f48ebb))) (q (q (w 0x164c24884f10ef7 0x8023d5c3ed08ee 0x80623b85930ef6 0x1dee23b85930ef5) (w 0x149a3f0c82918a1 0x28323f8c9751422 0x1d6419447f98982 0x24ec27847598bae)) (q (w 0x25bc4b1482d8922 0x3304427c1751083 0x12642f38b530e6a 0x1e9423b8a050f52) (w 0x33f43c187af02f2 0x1e740778c6e82f3 0x179c0348865025e 0x215e0bc87a70f5e))))))) (q (q (q (q (q (q (w 0x18b442b875d0f05 0x31c4f284650d4a 0x1e9c3d784770246 0xa923aec7a502f2) (w 0x12e4474830702fa 0x1cd437887a91392 0x127c2f387550eba 0x1e9420187af08ee)) (q (w 0x175a378c1790f4e 0x1bb23aac583175e 0x247c1f6835915e2 0x5d43d389630d7e) (w 0x11dc3d484990e6a 0x1bc43b7845b02f2 0x95c63f41798f5e 0x1ebc0bc8b768ddb))) (q (q (w 0x1bc63bd8b5482f3 0x19da3aec3531949 0x126423b467789ca 0x1c3c3ba87088edf) (w 0xfb45ab47758b92 0x1e8425e84c3106e 0x164c3ba82f105de 0x1dbc0e286f108ee)) (q (w 0x15440bc87b30f5e 0x23223b7c1790f66 0x1dee25c82ff023e 0x1c9a3d5c7ab0f49) (w 0x11241a98551189a 0x253c15985890376 0x11dc3bd811f05fe 0x1dbc3ce81790f66)))) (q (q (q (w 0x15440fd476f8f5e 0x1ecc3b787a708ee 0x1e0a0fdc7af02f2 0x20f20fdc1fb19fa) (w 0x31dc23b438f871e 0x1dee129856e8edf 0x1e9c26084990401 0x11dc0fd84510403)) (q (w 0x1e0e0bc87b30f5e 0x116436189770e69 0xebc2d687a70dfe 0x164c3c187a50922) (w 0xbc43d0883703f6 0x1ecc17787af08ee 0x12f4378478382f2 0x1bc63d78477090a))) (q (q (w 0x1e9c39a83550a71 0x12443d2845108be 0x1c3448d86c309e2 0xf8c2618b3d0e12) (w 0xd563d784770aae 0x7ec1aa86f10f05 0xe3a1aac1790f66 0x1e9c39a84c101f2)) (q (w 0xe3e23b845108be 0x1dbc38686c317bd 0xebc3d384590e6a 0xe3c3d2849107da) (w 0x1ecc1aa847703f6 0x24c21aac7af02f2 0x1134649838d07ae 0xbfc08f85890566))))) (q (q (q (q (w 0x11443d584b90daa 0x1e740fd81790f66 0x1ecc10087af06aa 0x7ee3d7847702f2) (w 0x7ec3d481790ee5 0x189c27d41798f5e 0xd92100c0ef03f7 0x17f21aac705186e)) (q (w 0xcd21c7c05f00b6 0x212a29cc35d06ae 0xf2e1e783cb10c6 0x189e228840d0889) (w 0x2d1227bc3f309ed 0x23401440418082 0xa653f825d0302 0x1132378c5e31a1d))) (q (q (w 0x147a154c5890552 0x10042bb844506a6 0x1cd625e8a248e0b 0x13c2247c347091d) (w 0x2121efc4c307be 0x20fc35d4085843a 0x9f408c82b08edf 0x1e0e06f8a888ee7)) (q (w 0x111c1a984b91249 0x2ac19f479d8892 0x2ae3138c1b03c2 0x13d2072c00b01c9) (w 0x914493433f9636 0x87e2ce85d9043e 0x11445ed80ab1639 0x13ac4ac4245881a)))) (q (q (q (w 0x1b1c30880d309d7 0x10b227ac6bd116e 0x5f45a747a1968e 0xc41d883508f4b) (w 0xd46086888a8063 0xec66028b710891 0x23523d4c0c50e81 0x104c4ab47ab859e)) (q (w 0xbdc44d892e8f5f 0xc6018851a8f67 0x215e39f80830e81 0x21961fe8a9103cd) (w 0x21be30680d30f99 0x1ffc3d3860d1029 0x1e3430687988f4f 0x221620182f48c1b))) (q (q (w 0xe2a10cc219100d 0x28ba453c0d901be 0x22c60c282e10bde 0x7e413382390159) (w 0x1dc60628770815b 0x52463c1091649 0xa640db829304f2 0x23862f18c969193)) (q (w 0xc12471c4ab19ad 0x17b45a943058bd2 0xc36089830c91cb 0xb0a3e1c4d50f85) (w 0x5f4583419f833e 0x21b62f5886c8587 0x148a1c3c189070d 0x104c10445238b46)))))) (q (q (q (q (q (w 0x2962f380a48413 0x1eca1e5c4e30795 0x177c53247b385fa 0xf6e27483da91db) (w 0x315a281c5310a05 0xb544374531821e 0x23ee0038cda90df 0x1ee206ac0d5062d)) (q (w 0x3d40434317818e 0x73603481cc810f 0x52008c01106cd 0x11b42d843678012) (w 0x3d467a47b98b2a 0x14ea47fc1330262 0x17c02d860519ea 0xbdc156453b91fe))) (q (q (w 0x63e06e818e91ff 0x306243fc2d510fd 0xae4371490389a6 0x140c2b342b989aa) (w 0x11c623884c88a07 0x8b611682330a4d 0x9121bfc4cf06fd 0x14ac3cc44cf89aa)) (q (w 0x43c4778bc29237 0x24b62a8877491df 0x281440a492f838a 0x1f6c362874b1a36) (w 0x29d457749319236 0x3bc52982b103b2 0x31c097494184ea 0x250446b884d0c46)))) (q (q (q (w 0x24c43e381dd08ee 0x1b143a5891b00d2 0x202422a88150806 0x160c45a494188b6) (w 0x26124a1c5e51426 0xcd24abc4031336 0x21cc41a846d098e 0x1a1434188b7109a)) (q (w 0x2a3c19a48358806 0x20cc41a8af107c2 0xd6449887c71286 0x1b143a58957104e) (w 0x3bc07980f71236 0x115440a891b16ba 0x2024362874b019a 0x13b434b894108b6))) (q (q (w 0x1b162f28a128d2f 0x274241ac0ef129d 0x1a5c417487384fa 0x37406b86b29237) (w 0x25064148c689263 0x22dc648848f18a1 0x250e20186450c86 0x92c3ed88ad1189)) (q (w 0x17f44a181e312af 0x3543a5883301f6 0x209c68d85330a9a 0x25843cc81c50fee) (w 0x246c40f87b104d6 0x255c41940d58806 0x2d41648bea92af 0x179c183813d0656))))) (q (q (q (q (w 0x19c39587db02f6 0x250c4ab81e700ae 0x1d2c41980ef1052 0x209c68d85330a9a) (w 0x1e640e2882f0fee 0x100c48d881f04d6 0x1ec406a8799034a 0x1ec668d879881ab)) (q (w 0x1fde48d8c29103d 0xcac2d182170159 0xc1c5e08249118a 0x20cc3ed88ad02fa) (w 0x1d2c3fb84b90982 0x207c3be80d50f62 0x99a056c82f1236 0xcac10b87611892))) (q (q (w 0x274a06ac301065e 0x3544f4827b11de 0xc043be817d065e 0x225c5dc80ad0f8e) (w 0x1f6c48d8419086a 0x100c61140d5905e 0x20d40ba891b103e 0x1304417847704ea)) (q (w 0x100c65b891b103e 0x130405687c70fb6 0x246c40f80d51066 0x11f403886b2842f) (w 0x29b40ec426783aa 0x2efc1338a3d043a 0x246c21a82ff0566 0x1f1c13d89e904fa)))) (q (q (q (w 0x1f1c4a7877d015a 0xfcc45c421d815a 0x246c40f821d0e56 0x87605687c70216) (w 0x99e4178caf08ed 0x1d2c133817d0439 0x2b43e380d5042e 0x14ac41740ad8fb6)) (q (w 0x28a2056c0ad01ab 0x51c63387830b12 0x246c40f42178282 0x85e0708216843b) (w 0x3843c1802d18b1 0x85c0be87da84cf 0x85c22f882e842f 0x10142038334842f))) (q (q (w 0x2b8a23bc423083a 0x11f622b814509aa 0x252a359c4931011 0x13e4363864d14d2) (w 0x1cac5e284b902ee 0x2e1c0358ae30f8e 0x5040a2893100ae 0x1a5c40f80d50f32)) (q (w 0x2b440a882f08b2 0x205408682171012 0x1df610b8809015a 0x32523c1c1870fb5) (w 0x112c25c8a690a3a 0x248c36383530c9a 0x1cac5e2806709f6 0x3543cc84930f06))))))))) (q (q (q (q (q (q (q (q (w 0x207c22c877d02e2 0x202405688150d2e 0x2054417810d042e 0x35610b8809015a) (w 0x148210bc0c7074d 0xa8228ec5550382 0x1cae428884d136a 0x1e7a3beca4f1765)) (q (w 0x22bc55c417982f2 0x1e0e2a685790af6 0x106e24884030835 0x1e7e35e85731271) (w 0x1ec625d84091179 0x148a0e6c1cd0d75 0x12645ef45238bd2 0x146c0d9852c8fef))) (q (q (w 0x1dee2a2877a904f 0x33da41ac0f51775 0x15a244bc8d5144a 0x1802457c5af0416) (w 0x8362b3856d041a 0x13a05fc0bf1705 0xf34049404f87ae 0x28c04f83ad07f2)) (q (w 0xa4a049c08900d6 0x1ae2051c27901ae 0xc6c18c80a30126 0xc663b5824902fa) (w 0x1dac4f0858d1725 0x241c0a043cd830e 0x117c070897d07af 0x35c1eb4601830e)))) (q (q (q (w 0xf5e0c3897d0d72 0x22e65df82770525 0x2dbc1d6838d07f1 0x4e40818b4b013e) (w 0x12e40b5816d120e 0x226c190882d011a 0xf5c2c988b90592 0xfb41e686010ffe)) (q (w 0x179c40b85ed01aa 0x20340c3876b13c2 0xc6204fc3cd05d2 0x27a09cca2b01ba) (w 0x61c09c89e10be2 0x17b4195409f8ed6 0x107c563413985c2 0xc6644d817885d3))) (q (q (w 0x2bf2190c76d02f1 0x5e21d6c4a5095a 0xe8434f43cd85c2 0x133426b8afc87af) (w 0xbe444d8ba087f3 0x7fc00744a58606 0xb0410341ff8412 0xf1467b88d4895b)) (q (w 0x11da1e2c83d0b92 0x2a84512460187be 0x62c4fa469f9086 0x1db606c80148317) (w 0x24f2416c275187d 0x22dc16a89590ae6 0x20f624884fb0d7a 0x210e1358c210281))))) (q (q (q (q (w 0x2022081c1030029 0xdd244dc815015a 0x124420e48b989ba 0x21fc4c8877091df) (w 0x76e11e81da9237 0x40a498cbd90f79 0xa640d787a50586 0xde01b89ce835f)) (q (w 0x1e9609081190029 0x11e02480470565 0x5e2024c86f02f1 0x3543a54939954a) (w 0x14e029816c9287 0x25a4a5c3d90e7d 0x207a4a7c5eb08aa 0x5cc4cc49578d2e))) (q (q (w 0x13045f087c892c3 0x7b44dd49658972 0x1a43ce80ef070a 0xbfc65841ed87da) (w 0x1e760ba8132870b 0xa5e13c80db052d 0x25a620684510855 0x24cc151873d050d)) (q (w 0x9ac07c86730cce 0x24ce08181408e7b 0x15f637a88770af9 0x524b7c18102d9) (w 0xdc0bc49779736 0x1edc16985e0806f 0x1140b245e18536 0xd444bf8b6f002a)))) (q (q (q (w 0x260e0be810d13f6 0x262e4f58cb913c1 0x24ca4c8c86f0e95 0x24ce0bd8b9312fa) (w 0x30c24cac5df043d 0x3c1b340098012 0x266625c862686cf 0x302a009c01306cd)) (q (w 0xd9e58d86930aae 0x266e3e780830fa1 0x268e3e984550fa1 0x12445658557042d) (w 0x130c25e8380842f 0x216429d849b042e 0x1b1c35e862d116e 0xfb414d87b7159e))) (q (q (w 0x260078008842f 0x1722007c557106d 0x1bfc38685ad10be 0x1fac2c9829b0f6e) (w 0x14ee34d887711ea 0x3b42de84790025 0xfe242fc59d0bbe 0x1dac441821f0a92)) (q (w 0x22dc23b421f8bd6 0x19cc315812e87f3 0x129c2578012934f 0xa8c42986aa895f) (w 0x1edc32981bd1462 0xae20dec26b0536 0x242c5ec42b9830a 0x214e06282d50b5e)))))) (q (q (q (q (q (w 0x4a2251c4a31a11 0x45c223490b99c2 0x150c5124415882a 0x45c08e86989357) (w 0x20c4f180ac8d33 0x29744ff81ca935b 0x22443c280ef05fe 0x72e3a880cd0efe)) (q (w 0x23f436186b70c01 0x1b7436d86e5116e 0x1e4c2a883ed0ace 0x1e1407788248c03) (w 0x72c3bf889102f2 0x1ccc3cc8c5f093e 0x6142f88c0f0106 0x72c4fe878c8397))) (q (q (w 0x53431341cb8be2 0x28143c7462788aa 0x13341ba41cb8396 0x13364a6872686eb) (w 0x1c343618175159d 0x9a4306482587da 0x1e1455286d502f2 0x12f44128c77144a)) (q (w 0x15142a184cd0986 0x1e34399849116ae 0xfb43c7845108b2 0x1e4c3c485a90a66) (w 0x2e62306c1cb0f22 0xadc32b8ad902ea 0xd1c3b448258b92 0xb441f688250c9e)))) (q (q (q (w 0x12f429e87930f12 0x15440e5879113ea 0x5d427a89628c9f 0x193e0e587910c9e) (w 0xca40b8824b1731 0x193c0bc82e10272 0x17b42a885c905da 0x1e341f6860d0f32)) (q (w 0x1e3c22c873308a2 0x193e0e587910a66 0xa643c280b50c01 0x16ec2a085170d46) (w 0x72c3c885ed05c2 0x22dc35e8bde85c3 0xb840bc80cd083a 0x1e6432785910ae6))) (q (q (w 0x11443c683ed0c1a 0x14cc3c784590e66 0x1e3424981cb0f22 0x1e44299878f08a2) (w 0x124c5ef42e18396 0x1ccc170870d0d86 0x1e3c22884590f1a 0x72c3c8853307da)) (q (w 0x12bc643875e85c3 0x175c2b584b90a9e 0x167420f81751782 0xb843cd85e70ea2) (w 0x1e441f6845f0e66 0x150c69346018396 0x15bc2aa82588c1b 0x197433e860d0ace))))) (q (q (q (q (w 0x198c3ad838f0bee 0x2164426891f0dc2 0x1b04032805f00b6 0x313c35e86bb0d7e) (w 0xfb424c817509f6 0x12e4585425986b2 0x180412c87988c1b 0x117c22887330f1e)) (q (w 0x72c3c887890f1a 0x23140be815084b3 0xc5a0a8c3070bce 0x1df43c2817501f2) (w 0xc1c12c80830f32 0x2f840a887330b06 0x1e442f3860d0972 0x1d44170879b0396))) (q (q (w 0x100c3cc84911392 0x9640e587910106 0xb240b8893c82a3 0x259c11d8329065e) (w 0x2f042c185911292 0x139c18385e70bb6 0x1e6c0a8878f07da 0x1e44248875105c2)) (q (w 0x96402482590396 0x964559879884b3 0x5443c782e10f36 0x72c0ba879082a3) (w 0x25f406b80e684b3 0x5dc38b89331726 0x5c40a881cb0f22 0x12612c87330092)))) (q (q (q (w 0x13f2073c5e713d5 0xd4408680710e9e 0x92c2fc42599726 0xfb410b8b990f0a) (w 0x12e44e082590e66 0x1e6c2a885931676 0x5443a8879301ce 0x1240e587910922)) (q (w 0x164c1f6893c81cf 0x12440a88b770f36 0xb2402481cb0f22 0x5445bb40e781ce) (w 0xc9c1258bfe842f 0x31dc49e82ed0592 0x21dc3cd85510b26 0x13ec36086e10d76))) (q (q (w 0x124073871707e6 0x85c0e587910922 0x150c12887aa81cf 0x2e6449e87170a8a) (w 0x12f41f6818116ae 0x15442c98b3b0986 0x1e2407382170f36 0x72c3c884910f26)) (q (w 0x1d8c5c840498092 0x5dc39987171726 0x5440e5879102ea 0x39e0b880490f1a) (w 0xc92128c6770489 0x12e44e082450eee 0x16a43a884991676 0x1e6c2c985510f22))))))) (q (q (q (q (q (q (w 0x1e340e5821701ce 0x33c44b440498092 0x5445c240e7895e 0x11da024c0490f32) (w 0x2cea0a8c577172a 0xf5449341cb8ae6 0x273a10bc4e31096 0x12fc2784259869e)) (q (w 0x4345fc42e187c6 0xca606683a6862f 0x1e1a1d3c4850f61 0x20ec0bc40498092) (w 0xe3426e835487c7 0x9e613c817886ab 0x123c46b80230fc1 0x22dc426841b0cfe))) (q (q (w 0x106e20186bd0d76 0x1c9c242c8791221 0x13f64c98178891f 0xf2e1c385e90795) (w 0x5e20d5c1ab02f1 0xa540bc42918522 0xa4e1498178852b 0x5e216cc2d902f1)) (q (w 0x3840bc42df85be 0xa6614c817881c3 0x5e206bc0d702f1 0x3740bc40db81b6) (w 0x38e071817881bb 0xbaa13ac27502f1 0x9dc0bc42eb8502 0x6c60d8817884ef)))) (q (q (q (w 0x5e20dac1b502f1 0x1a8c0bc41b7836e 0x180657781788bf3 0x5e2058c2810161) (w 0x29840bc460d8de6 0xb1e16381788c9f 0x5e2172c2e502f1 0xb740bc421b8436)) (q (w 0x1976529817885bb 0x5e233ec95502f1 0x29040bc467f93c2 0x1bce1408a828d47) (w 0x5e238bc89f02f1 0x9240bc47339662 0x1d4653b81788493 0x5e23adcbef02f1))) (q (q (w 0x236c0bc419f833e 0x3a607481788ec7 0x5e22c3c58702f1 0x25f40bc476992fe) (w 0x194632881788efb 0x123c2c92b02f1 0x11fc0bc40058502 0x85610a817888ff)) (q (w 0x334a010c02102f1 0x32bc0bc47878502 0x1e3666e81788f13 0x10c23c8ccbb02f1) (w 0xa045e544318502 0x1c9639281788f27 0x5e23ccc7e502f1 0x6740bc479b91da))))) (q (q (q (q (w 0x1eae1408d20833b 0x5e22dac5b502f1 0x1440bc47b191b2 0x1ece3d9817880a3) (w 0x1e9a3f0c8b102f1 0xa0407247a78502 0xa06464817881cb 0x5e23f2cbab02f1)) (q (w 0x3540bc418f831e 0x2096593817881ab 0x5e2133c26702f1 0x6bc0bc482d905a) (w 0x20ee4a18178835f 0x5e204fc09f02f1 0x4e40bc44a5894a 0xa5e14b81788273))) (q (q (w 0x5e2051c0a302f1 0x262c0bc484b9306 0x227e499817890f3 0xd520bcc94902f1) (w 0x9ac5fb48b188ae 0x1bde37b89a09193 0x187a02cc0f500b1 0x2ad409e43218642)) (q (w 0x45435c48d9865e 0x1943b848db8236 0x23b6295878e8ee3 0x9ac1518aa70969) (w 0x24ae2bb8520896b 0x107c2b5885f0bb1 0x17b43b588170b3a 0x24ae495841c90bf)))) (q (q (q (w 0x21fa297c7a90a5d 0x269c151493384d6 0x3260648c1c9287 0x17b4091852f0655) (w 0x251c17784b49293 0x1c8225ac1a50346 0x48c0c087a90a52 0x21f2294c171038a)) (q (w 0x23545198837092a 0xbbc25e84c30cb2 0x12d43ba855d040a 0x203440b85930aa2) (w 0x17b42f885e7102a 0x68c0e287e3101e 0x92c2978330929b 0x12d4338864913ae))) (q (q (w 0x9ac09187e3101e 0x14be4a68529038a 0x24cc40a841f1291 0x1dac294852f102e) (w 0x1ea4144452f84d6 0x14be297826b0246 0x214432484b50a11 0x14bc499c65f0cca)) (q (w 0x25263f1880f038a 0x1dac4a488f10f1d 0x87c2b583ac929b 0x1dac4a68817083e) (w 0x14a465a421f8be2 0x19242f3830713ae 0x14bc4a48665102e 0x1fac36443ad838a)))))) (q (q (q (q (q (w 0x23b2294c5510e4e 0x289c35c43ad875a 0xc340a082b301b2 0x289c0f581d8861b) (w 0x204a0f5c1450562 0x103453c456b9456 0x139c64746b9889e 0x23b61e486ba8d93)) (q (w 0x11124a4c0df1379 0xc742ee444596a2 0x2da40a0431d8baa 0x2b604180ac8bab) (w 0x3fa4a6c2d51459 0x15ec20382a30082 0x239c45b85348083 0xe1c1d4824081ff))) (q (q (w 0x61c193424189a6 0x5f43e8425d84ba 0xe1c48385d4870f 0xea640984190246) (w 0x51c2a0802d0a35 0xe1c40683ed10fa 0x20542f885930aa2 0x2ddc68c8b6d102e)) (q (w 0x120c21785851026 0x1f441d48949069e 0x146e2b587d08753 0x16aa29ac52b1025) (w 0x181c1ae809d02b2 0x248c30d88b710b2 0x1b1c35e85550aa6 0x13ec5cc898f00ce)))) (q (q (q (w 0x203204ec25707e6 0x81a0acc51b0932 0xcc4172823703f2 0x17b409c83cd013e) (w 0xe1c29a876b033e 0x2720cfc8130fa2 0x56429a878f0fc6 0x3843ff819f102a)) (q (w 0x203404f872102ee 0x27e3e888130a36 0x2e7211bc2571a01 0x27c1c382810b1a) (w 0xa6413b87311026 0x1f441c3809f0526 0x15ae3b582f8813f 0x1c8404ec1770139))) (q (q (w 0x2db43ff856b0cfe 0x1e3c28d880d0fc6 0x56440983870a6a 0xb7c3b5819f102a) (w 0x14a22b5c7d1013e 0x2d5c2b483eb04a6 0x1e243de87eb106e 0x1b84393853d097a)) (q (w 0x16c437a86fd10ee 0x146c40687e3101e 0x20542c981590fa2 0x1e3c40b8551033e) (w 0x8942b585e70a6a 0x1dac04f82c90632 0x24c204fc7d11026 0xea405a80df061a))))) (q (q (q (q (w 0x205c1c38c7705da 0x1ffc0918b6916ee 0x184443b88130fa2 0xb5448887010dea) (w 0x205c04f851b101a 0x1f440918b6916ee 0x346440a41599026 0x204c3e887ff02b2)) (q (w 0x2ffc07f86dc82b3 0xcbc195824b0592 0x154420c87a70bda 0x203424987d1070e) (w 0x27c069826b0a36 0x1020cfc81302b2 0x78c20e801d0aee 0x191436588f503ce))) (q (q (w 0xa1c07f86670cda 0xcbc195824b0592 0x1f8c0cf88170bce 0x124c3e883870246) (w 0x9ac0e2851b101a 0x14d43c7809f01a6 0x217a020c81302b2 0xcc440a824b0342)) (q (w 0xa1c16482d51226 0x19b433888e70dc2 0x9ac02082ed18ea 0x1f441c3851b101a) (w 0x1e3c04f815901a6 0x19ea020c8130a6a 0x1f441c385ed05ce 0x1f343d3419f9026)))) (q (q (q (w 0x10640cf881505aa 0x1043de82ff01a6 0x1063e8809f02b2 0xaf204fc8250ec1) (w 0x68c0d285790a3a 0x339a0acc28d050e 0x1264304419f849e 0xfcc62e41a185aa)) (q (w 0x1044207800883c7 0xaf607c8d108013 0x10ea173c30b0bad 0xc52186c84d10ee) (w 0x95c1f9856f1546 0x71457a8128870f 0x1ecc159412981f2 0xfae0e089e68753))) (q (q (w 0x1c042938611038e 0x164c30485b10d96 0x20ba207c2d50aa2 0x277421c443b8932) (w 0x154c1af884d11fa 0x18d40ae4439897e 0x13042a8830c8a37 0x14a66008b1a861b)) (q (w 0x39a024c0490f2d 0x6d42fc40e7842e 0x85e32e82dd040e 0x159a0b0c3ed02c1) (w 0x8241b242dd87c2 0x2012104c455140e 0x311c0564535844e 0x8261c682088ad3)))))))) (q (q (q (q (q (q (w 0x17bc25581850329 0x1ca419d89608ad7 0x276c28583dd0df2 0xe0c40980f906b2) (w 0x113c2f784ab071a 0x15ae0c2856b08b6 0x15aa2c2cbb11025 0x2e943a4456b818a)) (q (w 0x17bc2558d1f0ad6 0x16ae58985268ad7 0x15ac42b8bd50e91 0xbb433a86f68bab) (w 0x71465288cf0da6 0x202c2a8852b0092 0x864230835916b6 0xac0c485050082))) (q (q (w 0x15ac13585ef0baa 0x346c47880488bab 0x175412683ad0baf 0x2892126c56b0432) (w 0x290c10783a10916 0x21244658477053e 0x239c45b8851132e 0x21c31286230c52)) (q (w 0xa6c3db81730ee2 0x2862043c0cd04d6 0x21c39483f50052 0x20c44788049038a) (w 0x201c3bc88231a1e 0xe0c2f7824d17aa 0xa62ea856b0776 0x21e24080b10f5d)))) (q (q (q (w 0x25e22780970f25 0x1dc2058c77911e1 0x1cfa107c2c90462 0x204a118c0c501a6) (w 0x2c4024424d974a 0x2e9412687491a36 0x25e01485ef012e 0x2c62768bd51125)) (q (w 0x11544a782b90025 0x144c043424d8bde 0x330c2cf829b0b72 0xa400985ef049a) (w 0x1ca410785c0810f 0x142c04383f70756 0x13541268cc3100e 0x25c01485ef0162))) (q (q (w 0x21c1268748810f 0x175c3ff40878052 0x25c0438857000e 0x20c10f88128163) (w 0x2c404b808710ae 0x1c2f78cd0810f 0xac28288e30312 0x86204bc029010e)) (q (w 0x2c6043802b03d2 0x27a453d80d91a39 0xfec04280130012 0x117428789490e76) (w 0x25c16d8a7f0162 0xac0c4850511c6 0x17bc0148007010e 0x240cd87e08013))))) (q (q (q (q (w 0xa62a480128013 0x3292042c0f91089 0x5ec049408786b2 0x30e41858136812f) (w 0x21dc4d489468163 0x2b209bc2f110a2 0x1b43fa419b875e 0x122036c04900e6)) (q (w 0x165424440738f1a 0x5643348b8e83d3 0x15e4136826f034a 0x17da0acc287051a) (w 0x1eea107c0f101ea 0x1264359421f965e 0x9b624987ba849b 0xf343d985ed0dd1))) (q (q (w 0x28c419f428d84ea 0x4cc09683e700be 0x12215cc62b0d86 0xe34258430b8362) (w 0x186401f433f8706 0x187404d85c912ea 0x125c30d8877123e 0x1b6c36f84bd0986)) (q (w 0x2e244528b990dce 0x5d4031825707e6 0x2864390403f8aa2 0x205c2a08591007e) (w 0x203c44685c10b7a 0x1d042f6876b0fc6 0x604197403f8082 0x2dac18a406393d2)))) (q (q (q (w 0x18c390825707e6 0x167440b855105f2 0x17b402087410ed6 0xe1c03187208137) (w 0x1dac1d687bd05ee 0x150402087410bda 0xb6c3d4809b0b72 0x203401f82e3079a)) (q (w 0xfe2f680490082 0x26e004808b0f79 0x1ea429786910ccd 0x1c8217bc0410e82) (w 0x217c2a88249046e 0x1243b582f7079a 0x1d0440681750bda 0x26c01f84830082))) (q (q (w 0xa343d48840846f 0x20340ba80490ed6 0xfc24180410e82 0xfe11b87bd0136) (w 0x1f4204dc1cb166d 0x5201fc52b007e 0x72e3a883e3022a 0x2eb211bc17b19a9)) (q (w 0x38408881430096 0x179c5a9404b88a6 0xbde06e8316851b 0xc5606e81b70531) (w 0x10417b84591039 0xe0c22b83168707 0x32a1c1c04101ba 0x32e22b81890ed2)))))) (q (q (q (q (q (w 0x2d4c05183230ed1 0x32c375881d08b2 0x2a2a065c0410706 0x2b8c39180490972) (w 0x4440a2806b00de 0xa34410855102fa 0x207422c88e512ae 0x11f21c1c0cb0082)) (q (w 0x32c08883830312 0x1ecc1f140cb8082 0x24c18d816c8707 0x5f464240938112) (w 0x24e0c380928637 0x114c01bc04b006d 0x15841b2404b81c2 0x88a1c3c5dd089a))) (q (q (w 0x6ac2a586a30062 0xc841e680070eae 0x6ae03780148063 0xde418c422393f6) (w 0x2d343cc817d16ca 0x3a40d8852b0be6 0x32c00384ed0b52 0x161c003803081d3)) (q (w 0x32c07480d509da 0x24e04982488063 0x24f2074c0310a59 0x1c4394817707de) (w 0x1fd20d8c4990636 0x25da18dc1070222 0x11640c387690efa 0x1d5c0fc80b28643)))) (q (q (q (w 0x5e417c884b02ca 0x1141d885890826 0x1da400a8111028a 0x11640be812301d6) (w 0x3a422c82f70642 0xe1a018c0410062 0x164433e8589021a 0xa3400180dd0362)) (q (w 0x17641918c728007 0x5dc52687288167 0x2cc2c8893d02e2 0xb241f680030636) (w 0x1de416f82fb0632 0xf3406a828d0932 0x10401880cb09ce 0x5dc04987288007))) (q (q (w 0x13b40b084fb0972 0x28ea049c3ed0ef2 0x1aec45b88fd02a2 0x208c05a80930d7a) (w 0xc5405187f50076 0x58c04e403b900e 0x81c12e87290246 0x6d4024827705f6)) (q (w 0xec14c875b0526 0x201c18a831b0ef2 0xc4020828d0096 0x2ab201dc0030196) (w 0xec06a88ad083e 0xc14687790b86 0x35201dc0410062 0x27624184910e2e))))) (q (q (q (q (w 0xea059c187082d 0xc0258807013a 0x104018828d0196 0x198c56980be8007) (w 0x1ca42f9867e8063 0x1de417c817d09da 0xb2436c403b879a 0x20bc00181770932)) (q (w 0xb7c01d8831079a 0x2d3c3d887f48077 0x20c2025c2ab118e 0x2074001809d8a66) (w 0x10d42c381ae817f 0x2f5c0b640cb8006 0xa0402280a3113a 0xaac025813d03f2))) (q (q (w 0xc9c0658003086a 0xc540be80bf060e 0x12e2c18292808b 0x85439885e70089) (w 0xa4c13b82990332 0x14ac024404582fa 0x24427f8b9c8147 0x129400a82070212)) (q (w 0x9e40cc8315036a 0xa6414982770e62 0xb400a409182fa 0x2fc2c68b9d028e) (w 0x9dc13c87310122 0x11414c817d0526 0x246515852c808b 0x117432882670355)))) (q (q (w 0x208c01940bf943e 0xc2f880bf100e 0x1de467740bf8122 0x2fc60782d905be) (w 0x1e42048c0450122 0x1e205fc17d0ef2 0x2e740a3809f005a 0xbec462831f13d2)) (w 0x11416c82df0ef2 0xc21a809108c6 0x16c0bf0832 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(1,106113140441140),(2,116558434312245),(3,163),(4,139103321989175),(6,1148541614803255489),(7,314474553006017673191443873838),(8,77077323008158760774934662),(9,14631420108),(10,9798992004),(13,1333088032240345093),(16,100616455241780),(19,130868728892618215167950853),(20,139104127500494),(21,1139534415212847257),(22,633902378285569472768831561780),(23,77078245444448234050519202),(24,63140865363455057180329338915566698500),(25,761166616981053492),(26,9408965514403885097150),(27,65289927318511755533123636),(29,76775939999888154731225140),(31,139104932773974),(32,14362550358),(33,421967749017621098016838501415330152333316),(34,869298092444385332),(35,104465886683271),(36,1376296),(37,138001326964788),(39,1630351),(40,1148524020133584948),(41,8191250689517230866567),(42,7181353014),(44,10330424401798520537095),(49,9445602264933461147793),(54,1116972981668618280),(57,103366374359080),(61,92369178460297),(62,15034097808),(65,16979255381),(66,28412966809694823700963348),(67,1612349145577087017),(69,139103321989303),(71,62568921720526574835605640),(72,1013416029299310644),(73,479158782607434597444984602920518503014452),(75,1008903083823079559),(77,314470019017617731374547206164),(78,139654620520535),(79,42540468357468524448313100551071072308),(80,10330613578273650843668),(81,2039848),(82,9408960995957830770838),(84,1153061709319610556),(85,75263823593770421912248452),(86,8322211925),(87,1612476699126775895),(88,77380661434338376513061026),(89,7969862718693315846279),(93,14942245541958624911366),(96,2150145887743171664255145149112326),(97,1823994134646661126),(100,11363433067675876794373),(104,69824827482120),(106,138548733771828),(107,84122639949876),(109,117107988783156),(110,84122639835188),(112,117108257234996),(113,117107988668468),(114,83572884037685),(115,5192928284428608723548177992163538),(117,1335320),(118,1148557009912176828),(127,15384998935372755279892),(128,25994340335139282386731012),(129,84122774061188),(148,215418191336747965238302900232),(154,9445746397716005191873),(155,15237582629110666403887),(156,9335174003719872446516),(166,77379554490087315307290784),(168,886467830734123641834580377606),(169,14020088513049064120341),(171,92915846799445),(172,7261865241210467266272974264934420),(176,1585335794821480533),(177,548888),(179,15385147558008749203492),(188,106114818875444),(197,1720571878760497222),(199,7969754636150750879796),(200,1589793210597842966),(201,1139534415213011092),(202,9445746396616225054880),(203,16913375373),(205,572010484829167671),(206,117108928356404),(207,202315508604969),(208,1878069770600226836),(211,762659318920820336917485920260),(212,1315079681447600132),(219,11074052148),(220,123708950913159),(222,144293847798449069675703121449807792717828),(223,13023815693936053395461),(225,589386673542727774707744133008072867201028),(229,104465886642228),(230,106691319534678926828969993),(235,193522435891232),(236,95668787273862),(237,105015575634054),(240,1121518367436087446),(241,193520556802065),(244,1711436583985127484),(245,65288746569257355052261526),(246,65289927304950921354805273),(249,4649056922774018572332),(251,1148541614467752086),(253,29319845686869884097708052),(254,136904298897601),(255,8302007728900404772999),(256,45640528773177699329056788),(257,123709488152729),(258,170982581714982),(259,102266259734690),(260,136904298946775),(262,911157118285149348113598971920),(263,14351864157159685283844),(265,1657368647431487533),(267,9334890271443910836276),(268,139104865665236),(269,97868145918004),(270,16912449632),(271,9298113876332685008950),(272,15905980557),(273,65288229979346952348909705),(275,202315508604967),(276,1612459094592331823),(277,8523595863),(278,196817279508527),(280,116558433525781),(283,8191286718313780134033),(288,77077323008161509956657305),(289,4612122915423690072089),(290,9187478468785342161058),(291,1958031),(292,1153027618351751220),(294,138552692973661),(296,9187469458837174001826),(300,972895731307413637),(306,968378385771577497),(307,7969952790684990742580),(310,954863183070994486),(313,1396163716931960851),(314,12282388532),(315,12550823988),(316,12013690932),(319,1540298698364862486),(321,227799103071384261606997393420),(327,140204712665183),(328,103366039732276),(330,97867541938228),(331,959370085729984564),(332,103365100077108),(334,15237506048676554334263),(338,633902378396380563593334374560),(339,3210102798083458146326),(340,8191322751510859112615),(341,136349710737540),(348,8701468188776658283868982085885972),(349,155039394127890),(350,26296350433634148407255060),(351,8191210156572640805006),(353,869287647083921543),(354,414379000178802756),(355,968391031027605556),(364,106115557187636),(366,202317522370639),(367,106115557072948),(368,1585320401323089999),(370,1153060604707446836),(371,77380661420844620061180066),(372,1148557008100139170),(373,1135011022429847605),(377,3910993502292410744876),(378,562996688168853554),(380,106115691282594),(381,1148524020670759074),(386,1148541613930717359),(389,11073388584),(390,1860056471602651158),(391,105015642783906),(395,972895729965277332),(396,869298643609600052),(397,1117010915356762244),(398,9408965508355497402529),(402,1121518367436087502),(404,56497869158019043824780075128464867353),(409,1878069771338743868),(410,32039855016569794759639046),(411,24026013763),(413,136349105725449),(414,1711436584522055740),(415,123160135106767),(416,950348591616016516),(417,9371513496330056687701),(421,1459212463857246212),(424,972895729965277320),(426,140202431152343),(432,47832447000583),(433,999917878962151559),(434,13826056326),(435,65799361919845607571282826844671819808),(437,9445872482560169492625),(442,140754602959067),(444,1153027619224346784),(446,11363757328498919055401),(447,9445746396066469290144),(448,15053020595190753755202),(449,869295344269312052),(450,106115154362503),(452,1265571974269681686),(453,932334193106534532),(455,1787965337627672585),(456,1396146124611723286),(457,314474552821451140067668394025),(458,1010196854899879905402200621122),(461,114861530230045052840542285),(462,2576175536713327757454785777106985),(465,1657385141381210181),(467,4612122917624860950560),(468,7121267462454033694772),(472,972895731106103433),(475,968391030155190406),(478,202316515500080),(481,227057674674255),(482,519972560685230347577418159904106148741164),(483,436899743067701256),(484,1860056471401062441),(485,77077323008161510090875033),(486,139101174472756),(488,77378373754336014643904687),(489,4686022485559650959430),(491,1711436586065436741),(492,1121512867729973332),(493,9408807865323961450646),(495,1585336894333091919),(497,104465886789684),(501,6247244621162532862837581395689478),(508,126034427818946618084982790),(510,83572547723273),(511,118210386124854),(519,2576175536713512224895522738348052),(522,122060287959187),(525,7160000107138974320749876328546359),(527,1148557006153965730),(528,227806659927749087301925502988),(530,108207052182773765256364070),(531,3579082699059235029000),(536,626469296850763880140341706805),(537,1013428677710028948),(540,227055661408335),(541,138555108892765),(542,436899744946921497),(543,124831036756731551350833174),(546,8818543585112127848582),(567,12986944727088527310875),(568,56494339993990114379708428226505752596),(570,864788995057369142),(571,102762605791365006471888902),(575,100615582687284),(578,1724948484660666421),(583,572025878663118901),(589,1711554783766814797),(590,1540278906819895315),(593,1013430327178862788),(598,1130507421997170850),(599,139103053717710),(601,138553499295956),(602,51510160965148391471071185977613787161),(603,124828343131208805505491014),(612,262472306053458114634320543810),(614,4686035998008270356560),(615,9187491979584224272546),(629,102770058298488782059905044),(634,1589824000480477237),(635,1585320401457348625),(638,103366375022644),(641,911161349673091961801796861996),(644,1333095729023189017),(653,13023815680192158056468),(654,196819158425641),(657,1148541614736023735),(660,21103644608692608973194857235114926084),(664,7969961814378463568007),(665,8523620439),(666,13578415994544176365615),(667,1052286514151670351336936407106),(668,3911115114326897762322),(669,844313494799583576927473614903),(670,1720444884831969359),(671,1531292598890307652),(675,4612240021110173220910),(678,391843407506776086),(685,1148536116573946006),(686,572024226576769071),(689,16040706222),(690,4686035998007800537108),(692,5839167541),(702,1715941285405925463),(703,1148548762098712766),(706,1540367426364620822),(707,8265100717856723771444),(709,940937797626638517488289628182),(717,1720444884026376251),(723,1387177408263913497),(725,108207052182773762571419671),(730,972894630654926900),(739,210015244476503),(741,1720444882952609847),(742,945851479941213921694813511790),(744,193522435891225),(752,2535563662182935433296210846433284),(763,1751936540138848260),(765,15238163666589180420134),(766,1787965337157812228),(767,4612100396326377136148),(768,100615381483572),(769,1823994134176776196),(770,1842008532686258180),(771,940872212810579066202964328494),(772,15385147558008749203476),(773,1477234008789426193),(774,9408978994411341086772),(775,1013428675696337044),(776,3547445),(777,231454580195366),(783,869296994543542434),(784,37480722203628425615786028),(787,77380439947316950917095584),(789,3514649),(790,3547417),(796,3547421),(798,3252517),(800,59485102989450378726497030797378527236),(803,2892073),(804,3481897),(805,14093884498193632993367),(806,3547433),(807,1148524020133707828),(809,1783483730447679532),(810,3252549),(811,1819512527466643500),(812,1842030525603495980),(813,16040648878),(814,100617059221556),(816,436900846740176918),(817,208915598639149),(821,2548009),(823,4685896367175750819881),(826,3547447),(827,122609976647877),(828,1711436584052031547),(830,97866468073524),(831,77378373754321719448969268),(835,202865264607240),(836,3579091732649788907545),(837,235850613440520),(839,262470492258846274375257702404),(841,14610298737421724516418),(842,9187491975182016299092),(843,138555177050236),(844,118210386124932),(846,3023189),(847,63473212927221098099349964316182241324),(849,124807187562548),(851,436896997912608790),(853,10330559516385485201430),(855,3137895),(858,1143994578694602878),(859,196819963797511),(860,8302025744948517314766),(866,1148555360644898999),(868,1148536666665304217),(870,3449191),(871,3481959),(874,118210453495986),(875,2535563670948496279326199803977774),(880,3481969),(881,9445746394417134698656),(886,1333088032240377873),(887,9445854485206171025560),(888,1148557007093506210),(889,138551150108725),(897,3137877),(898,13208868674655000313939),(905,1585320401322582033),(906,51177427936563469212387987541813526534),(907,1148557007965921332),(910,136354073264332),(914,10331000868598607716360),(915,210015244755038),(917,15237402456538739040278),(919,140204712665261),(921,9445687834968802623504),(922,21103644608692609047026881622398394412),(926,8681183309035657821822893972201492),(931,105563385159812),(935,118761685434515),(936,104465886666804),(937,1148557009173881015),(938,9445881496906719715495),(939,7121289985950399873177),(940,77380661420827028546371772),(942,1612398075388026921),(943,4058770138308480204832),(944,633902378359356469405977673872),(945,990910129816936500),(946,26296424243129542303227924),(950,959350843269759108),(951,194072325898278),(952,153935184863249),(953,118209782268051),(954,4686022494354066038822),(955,138553499295951),(957,1657393387718156329),(959,3394592769463074103316),(960,184668477121003537),(961,391851654179528726),(962,7859209280796557885492),(963,8264825944947502260245),(964,106115154255924),(965,9445881501854723227808),(968,77380661164101506740518964),(970,391851654179504153),(973,9408979025199075967028),(974,1261061223655571464),(975,1589839394113216572),(976,8117526774611486359576),(977,77378373745326065200660625),(978,118209782145156),(980,963853888912793621),(981,684630166488514613),(982,9408911458013143376062),(985,869299743725207604),(987,1491011),(988,1711436584253612092),(993,123709488275639),(1003,1612358491425923113),(1010,117109934825524),(1012,4058675554467820527638),(1013,1720444884026351671),(1014,196823789453382),(1015,32039670540121858879045636),(1016,4058720583865615040537),(1018,136349240836228),(1019,1585335794821365785),(1020,38386973855493776128262164),(1022,27808430103891370167140360),(1026,196820836663334),(1032,1720571878760497190),(1037,1860038328989442089),(1043,1117022465128169605),(1044,14647106643980540108804),(1046,959367336950964276),(1050,1261038133911388167),(1051,37782953658532082238308398),(1052,1950085029682266120),(1053,138546787024920),(1054,4612122914325856165920),(1055,227057674731558),(1056,3579082704007507157012),(1057,762636352097700676110737924149),(1059,8191322758105713942663),(1060,11363577188362450542617),(1062,3383639),(1063,436899744141484052),(1064,3383607),(1065,4612235516959246426137),(1066,18740379584583234373206036),(1067,1139528367697231896),(1068,3416445),(1069,563003284903133216),(1070,3456788386828252150479121184780894575161032708),(1072,1261090910469521416),(1073,1153061708313116883),(1074,10921337266337057415206),(1075,89471283784231328468238340),(1076,232759023736076107084845989908),(1077,1130524467246309524),(1078,1139547610023633044),(1079,8389304373),(1080,1153061709319864540),(1081,104465886814355),(1082,1148536666665402521),(1083,3383679),(1084,77380661164097658315481140),(1085,954847243776589908),(1087,1387177408264028185),(1088,119859049816219),(1089,1148557009912430812),(1090,562997787881807922),(1091,141304224751712),(1092,141303955292256),(1093,972883632652992648),(1094,1148557007965921468),(1095,4686036005155095838768),(1096,414379000178327572),(1097,16644317280),(1098,2531613),(1099,519972560624343499849060016147181626384428),(1100,141303955308668),(1101,138552828133500),(1103,972861642084851764),(1104,2031657),(1105,3137889),(1106,4686022487209388146720),(1107,7859245309593845407878),(1108,3449141),(1109,972861642218995808),(1110,17248010364),(1111,114861530230045052840542253),(1112,1148541614736203929),(1113,2951794321361308123144),(1114,140200014921878),(1115,3416405),(1116,140754602909911),(1117,1572904),(1118,29319919527919614859722784),(1119,3449173),(1120,1121520016703504534),(1121,58337386136381010359820311),(1122,1153061705292841113),(1124,1387155418501275701),(1125,11363577185613537116185),(1126,210563859349552),(1127,4685968424769788747817),(1128,1116976830227316788),(1129,18135842811238431282331656),(1130,262470492037476332793191841836),(1131,188022327492630),(1132,49186628618802707169305109526911197222),(1133,963870935705747542),(1134,1148541612990840974),(1135,104465886789779),(1136,1148557007093506231),(1138,1139547609352380569),(1139,3416373),(1140,1148555360644636767),(1141,1531274456545263635),(1142,1589840493758832681),(1143,12544348973407935283220),(1145,29319845709414273399390228),(1146,3514709),(1147,9297843613625530097688),(1148,954851641957023828),(1149,9445881505701604622486),(1150,3383655),(1151,7121267469051774681250),(1152,136349106315297),(1153,9408852906269715611783),(1154,9445881507353825247385),(1156,972865490711019541),(1157,148569429399764334885707350024),(1158,1391681012522254396),(1159,37783433282875301464145940),(1160,1711437685778554933),(1162,1157562007659987028),(1163,1148557008100139191),(1164,999903580410617879),(1165,4611924736697107095560),(1166,1076464776828543126),(1167,3449161),(1168,2892105),(1169,3579082725450534092808),(1170,3579091732649788833800),(1171,1153061709319880926),(1172,231452566929416),(1173,108211405136925975881498644),(1174,572024227046547494),(1175,572024227046547497),(1177,6267579036337314085322047130746905),(1178,163284859355184),(1179,9408839381174766010518),(1180,118210453495860),(1181,1589839396126556220),(1182,37783433305410893599178784),(1183,999919528229519510),(1184,2150150839503328814785093066481668),(1185,16624574865259053319356424),(1186,1148554259522584769),(1187,1396149973036736550),(1189,1121512867729408024),(1190,1711436586065502261),(1191,1139547610023682263),(1192,3121495),(1193,3514711),(1195,138555176222816),(1196,1531277205324841013),(1197,37782916796576829731733536),(1198,421971238626495623837783361260723659489286),(1199,37783433354950489835978772),(1201,193520556802080),(1202,619045282396224069032445927478),(1204,1121517267924459716),(1205,3514697),(1206,2951794330158475034632),(1207,8191223667918795579534),(1208,684616420914790424),(1209,1477234008789426183),(1210,1477234008789426201),(1212,3579082725450399875080),(1213,140754200223957),(1216,767599902602380218662916603942),(1218,1477228511097069593),(1219,138551351550127),(1220,1711436584052219964),(1222,9445881515048862867609),(1224,1134990674685763608),(1226,9408979025201693687970),(1227,3481929),(1228,1121514519011049567),(1229,139102583947456),(1230,1139548159443697837),(1231,29319845686869884097691656),(1233,1121515617112555606),(1234,1153061709319487662),(1237,21104030004188964360348868416266231852),(1238,186922815889428),(1240,8191327264457878585478),(1241,1855551772463710233),(1243,1153061709319430239),(1244,9408965499556786864281),(1245,2951794321361308139528),(1250,67707446749699107198189704),(1251,972894631594598548),(1252,436900847076171858),(1253,68010194893611054185111712),(1254,1661854653530554376),(1257,1148524020133937302),(1258,563017029469773877),(1259,1333091880732508185),(1260,972878135564640392),(1262,196819964026950),(1263,1860047125082587158),(1266,1531292598621872153),(1268,869296994543485073),(1271,9408663734186053672983),(1272,180324604715016),(1273,4686035991410395021332),(1274,210015244730462),(1275,1531292598487629844),(1277,972865490711134341),(1281,187472101801992),(1282,136904298913985),(1284,1117010917370028164),(1285,3210093774389515550728),(1291,4058675554468357259286),(1292,1153027620096721041),(1293,4686035991410395021337),(1294,7342628397935618048132),(1296,14094924861596077383774),(1298,2576128490155799620174094440783916),(1301,136904298733721),(1304,14647012062339038109700),(1306,1148524020133937318),(1307,1013431976379195542),(1308,124255820685381),(1309,1531305795311542354),(1314,140204377366732),(1315,1148557009912447198),(1316,1143993478645424169),(1317,196819964059686),(1319,131403921899695),(1323,869295345343234198),(1324,1139534415213011077),(1325,1771072099553237958673),(1327,684626311486185496),(1329,572004987136426006),(1331,136904298922177),(1332,1134986279256465449),(1333,954842291477291049),(1335,4686035992510107975700),(1336,4686035992510107975705),(1337,9445746381770133438626),(1338,116558434312327),(1340,8117549295912521187534),(1341,9335065929974743187604),(1343,1139516821281816738),(1350,233650918858769),(1352,105562780344361),(1353,972878135564640404),(1354,1720444885033402430),(1355,140200014921881),(1358,1860047123941613609),(1363,11437553313092724973609),(1364,106115690905654),(1365,1139534415213011140),(1367,8191322747111268819079),(1368,140204712902849),(1369,140204712845505),(1372,1612342547366469673),(1373,4095582550115855319084),(1374,77380661434360918514974908),(1375,9150557956290641444996),(1376,911161349673136999998436245570),(1378,11437373169107428777991),(1382,1261030437799796758),(1385,208915598639163),(1386,999917878961823879),(1387,136353871487108),(1389,1148541614467588258),(1390,122112428487778905861718020),(1393,999917878961578119),(1394,122609976475774),(1395,1148557006153900192),(1396,8265100695865148883040),(1400,1477224662940590105),(1403,999917878962077719),(1404,76170591758970140204089492),(1407,3579091739247529984008),(1409,999917329072046230),(1410,1333157301674344456),(1412,2576128491667288936085707345477676),(1418,1022438075987951764),(1419,1616826354777866278),(1420,122408425186410819356295234),(1421,119688342092277903713206338),(1422,1121517267924459668),(1423,140202162446514),(1428,999917328869679127),(1430,29319919473846178935898120),(1433,421967748591690496340042742049644080152580),(1439,1013431976379195590),(1440,1531292598487629849),(1443,119311306506264),(1444,1148557009912258713),(1449,140754200223897),(1450,193520556818524),(1451,572025879401300048),(1452,139104932864216),(1453,140204444491992),(1455,139104932864153),(1456,153933305790481),(1457,756685561167683716),(1460,1121515609998917656),(1462,140754200207513),(1463,119859452272786),(1466,140204444491929),(1467,140204444418241),(1468,7969817696441138839687),(1469,1540298698834763798),(1470,29319919527919614859411478),(1471,8191327264458147291289),(1472,1148557009173881022),(1474,139104932790465),(1475,7969961814377993674887),(1477,7969961829224487764102),(1478,972895731106103430),(1481,118757524643975),(1482,24025776207),(1483,210015244501054),(1484,4058720595962860273696),(1486,972865490711117959),(1487,15385147560759206117436),(1490,139104932864213),(1491,100617260753049),(1492,37782510954693660795961382),(1494,972895731307823254),(1499,1139547609352544449),(1500,77078208487905295748047000),(1502,77380661294713593589498018),(1504,9408965514402811355326),(1507,572004984653291537),(1508,572004986800750600),(1511,7969961830873688367239),(1512,100617260425255),(1513,4612122917624860639254),(1514,139104932864215),(1516,1387141674270367764),(1517,990910679573217413),(1520,1148555360644874433),(1522,10330568524685056933913),(1523,1531277205324726297),(1526,9445881505701805949078),(1528,140202162692249),(1530,1531277205459083284),(1532,972883632652992660),(1533,8523481155),(1534,1153061708313141438),(1535,202317522280496),(1538,972895731106570390),(1539,1130507972356915350),(1540,1008926177124515936),(1542,972894631594926228),(1544,4686022494356482277446),(1545,1153027618216861745),(1546,8191327264458147479686),(1547,9445881507353825247377),(1549,1121518367436087431),(1551,120411020517526),(1555,1130525566757953671),(1558,15238406781245405315094),(1559,1153061706366836926),(1561,1153060608667254963),(1568,136351724003460),(1569,1387207095547764756),(1575,436899746087698440),(1576,119687567288493311217205314),(1577,999917328870719671),(1578,968389381894627423),(1581,1153061699789250623),(1584,1130525566690705558),(1586,140204444491991),(1588,1783483730447704105),(1592,3023159),(1593,9408965499557256626326),(1594,1396149973036736553),(1595,210015244755006),(1596,180325746081860),(1597,8301994206003068993669),(1600,1711436585126027349),(1601,1144014920800567422),(1606,1153061707439792191),(1609,13826056359),(1612,188022327238678),(1613,227054990278678),(1614,1387137825308483604),(1615,684626314707345432),(1616,633901771793472780796741034008),(1617,9445881521098123124919),(1618,1612349144436236329),(1619,1143998428126150782),(1620,106113677393944),(1621,869299194304921649),(1630,1008889885857849365),(1631,1143997876692230165),(1634,1396207697397170198),(1635,3579091711206761898004),(1637,1135007721545826428),(1644,9445881522749135642837),(1649,819738700769837077),(1652,1819512527668027438),(1657,1008906931979452512),(1658,15089819494548301324294),(1661,136349643087893),(1663,32038969464754120205443078),(1665,572025876850917414),(1666,2535563671855448907461402672087084),(1670,228704928890912),(1673,1387190602873364533),(1674,421971072473048145111643598972307040837654),(1675,3579060196456274501657),(1676,1139547609218162841),(1677,47832447131673),(1681,21103644591356310488466181658901880873),(1683,12102523324817591599174),(1684,15089733919008555704326),(1685,24696938593),(1686,927850937397469334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2041dc84e90025 0x6dc28c85a30a2e 0x27c3b0807d0bb6 0xb6418f89e90476) (w 0xc641e684190966 0x24446282df05f6 0x14ac022812301d6 0x6743b3402d805a)) (q (w 0x16cc170860680fb 0xf0430340818932 0x247c2d98b990c16 0x13dc35e86bf10b2) (w 0x1ca424c83f302ee 0x48c0b18b6d103a 0x2441e680d50592 0x27a4024824b044a))) (q (q (w 0x176c25c82d90c3e 0xbec18c88c50476 0x11416f802d00fa 0x5945b18b6e817f) (w 0x2fc0db887b027a 0x8e404f85db09c2 0xc7c30f89e90476 0x1f418c82fb118a)) (q (w 0x11416c82df005a 0x130449d84f6805b 0x202c38f84990b26 0x1f45b6803a80fb) (w 0xf3406a82c90006 0x20045b6881c8077 0xe4c024403b8076 0xbe4197824b0c3e)))) (q (q (q (w 0x208440c87bf1952 0xb7c001812302c6 0x244016800705b2 0x1f602283cd01aa) (w 0x164c04fc57d0b61 0x20a45be40bf8922 0x2fd40118653097e 0x2e7c2cb85470a8a)) (q (w 0x1af449e895b116e 0x1cb40f183f302ee 0x124405f882b0f92 0x58c01d840300fa) (w 0x35416480030246 0x8940168091079a 0x92402280070632 0x99c03c402d800e))) (q (q (w 0x117c44f8b9d028e 0xee01680450646 0xc2c982c9013d 0x1141e680d50932) (w 0x2fe40c7810280fb 0xb0c022802d0646 0x24544158032813f 0x27a05fc0030bce)) (q (w 0xc21a858708c6 0x2442c380bf0122 0x1f4296809f805a 0x1bd44148c9a817f) (w 0xd1c1a4808118a2 0xfb45d482c50836 0xc640e28403044a 0x3ac41587c91016))))) (q (q (q (q (w 0x2fc2f384990076 0x58c03e809f0092 0x35416480030246 0x1f6022802d079a) (w 0x16c40248a9d0de9 0xea04fc49f0066 0xd6404f88010b0e 0x179c41085510b26)) (q (w 0xf3406a82c90006 0x1f43df8819005a 0x1f440e8091008a 0x2342016c7890122) (w 0x251201dc0e10d2a 0x95c41c404596ea 0x1ca403386a5038a 0x1142308a3b0f8a))) (q (q (w 0x1443c888790092 0x62409180eb0bd2 0x540018403015a 0x11601680dd01ae) (w 0xec0228a2b1061 0x131c29d403b805a 0x1f141158a3b098a 0x234424f84030aa2)) (q (w 0xb4070821901aa 0x1e2401d8003086a 0x2344016403b9456 0xec2998800808b) (w 0x14601680e10006 0x19c306824d189d 0x1e4438f804902ee 0x24545bb813b10f2)))) (q (q (q (w 0xd6402280511016 0xb407080031002 0x11601d812301d6 0x182c3a8867f0e31) (w 0xcc41480491552 0xd1c1a48d2b0d26 0x10e44cb86e10976 0x1a844e482c51122)) (q (w 0x2fd424c83ed0d36 0x1461ac80ad0806 0x1243508a8d0e45 0x208401989ad10f2) (w 0x58c1ac80511032 0x11409180eb016a 0x35c00a803b0006 0xf12019c02d01ba))) (q (q (w 0x150c195887705da 0xb5c167869b098a 0x26b4115895f0592 0x159440c849f13e6) (w 0x48c0b180330b26 0x2b4201802d016a 0xce01d8003008a 0x23f443b822d0789)) (q (w 0x1a6c26285431612 0x8ac4af82d7059e 0x127c4f989ad06b2 0x100c2c985651032) (w 0x2b4c32c4051815a 0xe04024877b033e 0x55c37086ff068e 0x23d416284bb097e)))))) (q (q (q (q (q (w 0x2fd41f689c90d42 0x144410882b0686 0x14605684030bce 0x58c028817d0065) (w 0xec01680b50246 0x1fd2019c003008a 0x1af444880ef0126 0x2d45fa8499116e)) (q (w 0x2b401680d701ba 0x20740198003008a 0x122001c03b0066 0x21bc001402d80de) (w 0x179c1528bc08067 0x9ac2a680488077 0x14616a8a6e808b 0x223a03ec1c512d9))) (q (q (w 0x1abc65240918972 0x2532049c5510e4e 0x27ec00a409f8b26 0x116408985310e9e) (w 0x27ec0598014817f 0x32e0c384590e9e 0x35e2f885e71041 0x4341a8874f0445)) (q (w 0x1d3a074c45902fa 0x1e2081c459020e 0x5f41a889fb15c6 0x1efa09dc4590213) (w 0xf2436d4157940a 0x4ec53484b90ada 0x3a406587c70092 0x15444ab83ed017e)))) (q (q (q (w 0x2b402088e5021a 0x20ca05fc17d0066 0x239422c80bf16ee 0xce01980ad0082) (w 0x116408683b106a1 0x239440480bf881a 0x14cc41940e98066 0x255c22f8b770277)) (q (w 0x59607480411136 0x14cc02041879a32 0x1eec004880101d2 0xcc0c3816507b2) (w 0x2e044c689a481d3 0x3ac074880b083e 0xcc0b285ed0246 0x24408440e9830e))) (q (q (w 0x43406583ed14d6 0x1544299804116d2 0x48c2f889151002 0xcc295804901d2) (w 0x197c68988d88123 0xb2425c881b0c86 0x5f4183832b0076 0x14cc405804501de)) (q (w 0x714001812301d6 0xf643dd852b0092 0x2445a980410066 0xe7460987748197) (w 0x2dd440585930aa2 0xd6406588f91002 0x7140488b530082 0x48c0b1852b0092))))) (q (q (q (q (w 0xf643dd880301d2 0x11c57440338066 0x117c3df8a9313b2 0x32a451587bf05fe) (w 0xca048c0330246 0x1b6c1cd40bf817e 0x94c41b88d510b2 0x131c26286cb11fa)) (q (w 0xd640498527073a 0x164c09181631032 0x1040fe81c50aa2 0x157446782ef017e) (w 0x164c01980030122 0x14ac024855101d2 0x104242864a8123 0xc2a88091017e))) (q (q (w 0x14c41db409181d2 0x5f416a88428197 0x9ac0e282a301de 0xcc22f80e90006) (w 0x3a602486650ce2 0x21cc4fd80470d69 0x2aa40be810b13b2 0xcc22f8b770f92)) (q (w 0x14ac07440eb8122 0x12642d940e981d6 0x2cc524410985aa 0x15c06c81e70d6a) (w 0x192444589fb0282 0x24407581c501d2 0x124019845f16ee 0x3bc02240b382fa)))) (q (q (q (w 0x11607580030166 0x51c44580df194d 0x244019845f16ee 0x3645fc40b382fa) (w 0x1bc03a86b5194e 0x117c5bb80450166 0x1af2019c0910066 0x2fc02040458342)) (q (w 0xadc2cd40338066 0x139426f8c0880df 0x2ce22b83ca8123 0x2fe24c81751279) (w 0x3a62a1849516ad 0x3ae26e84e30025 0x128a0b2c10d0ab5 0x17941ba418788b6))) (q (q (w 0x6662728362831f 0x2b20cec11f11b5 0x135404841a193ca 0x6ae22b82408123) (w 0x2b20d7c9d50159 0x9d447f41b194e2 0x3e2ac800e836b 0x1a7a021c1a50085)) (q (w 0x12b402541b78672 0x122025c5830436 0x96c02441f984be 0x86e1318048842b) (w 0x12203bc0770091 0x73c024407580ea 0x7460e88048839f 0x1220d6c1ad0091))))))) (q (q (q (q (q (q (w 0x74c02441b38366 0x1260f7804883a7 0x1ea0ecc1dd03b1 0x77403c407b83ba) (w 0x7762738b0280f3 0x10342698011167d 0x23ac3014011889e 0xdb423740bb8176)) (q (w 0xf400086310296 0xf9403f4001814e 0x458d81f109e6 0x2f9c4ac83a50fde) (w 0x212430a866711ea 0xf408085f70bfa 0x13d407f86250266 0x2122000c0a7019a))) (q (q (w 0x4080815f112a 0x3fc3128133007a 0x1082000c0a7019a 0x7c00c82830af6) (w 0x22a42754019803a 0x40ae8637117e 0x3fc31281330032 0x2a9c0d34001819a)) (q (w 0x18cc31b88511152 0x2c6c2af85ce8033 0x1c3c5f383a50652 0x763368675116e) (w 0xbc400e81c9128d 0x7616582d10ca6 0x21dc4a3822f0b9d 0xca4352869b0cea)))) (q (q (q (w 0x52c1bd837708e6 0x33400c801d02b6 0xb4432982f10c5e 0x26427940198596) (w 0x7630b8b1b00fe 0x56c00e839f09f5 0x1a9445b86390d7a 0x642b982bb083a)) (q (w 0x18bc16880cd0266 0x214442e82888033 0x64312862311ce 0x9ac518820f0c76) (w 0xb2c06680f101ea 0x60ba800105a2 0x6638686d10315 0x76394833b13e1))) (q (q (w 0x1f1200fc3f10e51 0x154c16e403d8566 0x1a041f08d2680ff 0x16c1c786050d26) (w 0x123441b405b80be 0x29e03a8c7a8133 0x34b207ac02d06a1 0x4062068bad180a)) (q (w 0x163a0a5c08b0e6d 0x112464982b30ba6 0x56e602811316fe 0xc442e98ad503b1) (w 0x163c15882af0146 0x2de400a415d8226 0x39a0c5c5890822 0x76415640e7881a))))) (q (q (q (q (w 0xcf455c41a7930e 0x197c30888fd0e02 0x153c2bc898083df 0x214447e8ca51572) (w 0xd3c16341f1838a 0x8b65c58bac8447 0x24a117cbdb0f55 0x47425c844906a6)) (q (w 0x2662049c40d1836 0xb4455423986a6 0x12e40dd84248477 0x23f443b8a210b9a) (w 0x2e1c1a842418aa2 0x976027816c84b7 0x37433e425f8896 0x20b40c589c681bb))) (q (q (w 0x2f3c00a418b81c2 0x10341164263943a 0xabc11e81d8845b 0x46613e81190ee6) (w 0x520c5c47f0315 0x1f4a082c10f020a 0x8f640e810f8066 0xb7c18c81cf0369)) (q (w 0x13740148870836b 0xa637882e9095e 0x1f3c004808b0f75 0x134c4818c1484cf) (w 0xc14025831c84fb 0x240c1ea8785029a 0x10342278b3f04fa 0x346c3e3404b89a6)))) (q (q (q (w 0x9f610d832e829b 0x6ac05988b10025 0xdfc26c80128167 0xb403a80148357) (w 0x82e1058212805b 0x176c2c08c270889 0x6ec52542138bb2 0x13c2c081648503)) (q (w 0x2acc40f416598e6 0xc1c27382128507 0x52e0a5874a8427 0x16ca146c00715b5) (w 0x2aea149c6930a86 0x1c14569866307ae 0x127c2118573080a 0x23ba151c0c71682))) (q (q (w 0x124445b88591312 0x22e40548012854b 0xade00385e30de2 0x8f43a142bb879a) (w 0xc4448e802e8587 0x196c154402f83ea 0xbc15982af0bba 0x7d61ae8972805f)) (q (w 0xba154cabb0a05 0xd4c0f8402f8b06 0xb1e223844b0b02 0x7ca11fc23f03b1) (w 0x3c42f041f38416 0x31a2105c6ab13ae 0x1edc355820b1462 0x28e4640420b8536)))))) (q (q (q (q (q (w 0xb3e42c88b70a7e 0x5b2163c10d058d 0x219a0b2c10d02ca 0x6c10781250c76) (w 0x136026823e8037 0x42c0b689b9180e 0x1ed400187368217 0x83e135837c824b)) (q (w 0xda11fc2cd0cf1 0x114c3b180e10b6e 0x45e08b8014806f 0x12e00385e90095) (w 0x14e027805306c9 0xbe003802f055d 0x7c216bc38f06e1 0x9620f8c3911652))) (q (q (w 0x47442342d981be 0xb7606f8014823b 0xb7e3d288df0029 0x103422980e11819) (w 0xba6249880a85c3 0x15b217bc4930e7d 0xbee17685c51956 0x99419381cf14fd)) (q (w 0x2ffa182c00705fe 0x2652188c559049e 0x16fa18ac00709ce 0x15043af43198b06) (w 0x1eac072822c863f 0x1c12889688643 0x934191c48304a3 0x81c13d82ae8653)))) (q (q (q (w 0x201a187c007061e 0x16240ad43398926 0x56e22c811302ba 0x114458e8bdb0641) (w 0x2c08c415d881a 0xfd41fb80128017 0xc865ea89568233 0x1f1219ec49f12ad)) (q (w 0x8bc21643518f86 0x1f4c24887da845f 0x1f4c24987ce86c7 0xd8e1b187ce86cb) (w 0x20021b6c1c51265 0x93419e4375849a 0x1a2c00c433d86ea 0x130c29b86288033))) (q (q (w 0x121c0ba8cc70266 0xfb43ef80c5092e 0xdd62d4855100d2 0xdd21bbc2fd07a1) (w 0xdd605183230926 0xdf62a882ed119d 0xbde191837505ed 0x16842a58377040d)) (q (w 0x17b42de85c10b06 0xe416f4375800e 0x88428a851703aa 0xdac61982b300f6) (w 0xbf42f686d5023e 0x14003837514fe 0x4cc04a8918800b 0x24410382f90d56))))) (q (q (q (q (w 0x15242a5862b0026 0x1704339859f0b42 0x232c16484b50b7a 0x714034836d1092) (w 0x20642f680050f7e 0x1d0c40087870fce 0xbdc0518005800e 0x1ee241832306ca)) (q (w 0x1cfa048c2050721 0x194106409591ee 0xc8c19e41d586e6 0xc54174407b80f6) (w 0x886241815d0906 0x160c52781d91469 0xbc65185db0242 0xaca017c3010bce))) (q (q (w 0x163a090c2af0eaa 0xbc27181210886 0x176a017c5e70602 0x88419442df848e) (w 0x127c400422180f6 0x208418a895702ba 0x1ee241807b0442 0x25d4663835318a9)) (q (w 0x1a40998629132e 0x20740ba80c5081a 0x234a110c07b0e92 0x33a42b7829f03be) (w 0xefc58c8621144a 0x2a9c1f68975198e 0x21444cb86e1193a 0x1894311862911ce)))) (q (q (q (w 0x1fcc41180690266 0x3140ba826b0b52 0x8843e28497090e 0x77e03d8749103a) (w 0x2b02110c0250695 0x83214fc4c30aa2 0xd9c34982f10aae 0x194316812d1462)) (q (w 0x2cb42e586c700be 0x1c341f6829f09f2 0x1fcc41182b90dca 0x207406281750b52) (w 0x81c53f899c80bf 0xacc2c1827b039e 0x1c17f811f0daa 0x73c02f87c4839f))) (q (q (w 0x1f6440e8487092e 0x1ec3a481df0906 0x20c4456802880bf 0x1ec3ec805f0053) (w 0x1f1202fc0070b52 0x17c19c41cf839e 0x207421d807b103a 0x22c3e2405f80f6)) (q (w 0x224c4e5407b8012 0x8bc072844b1362 0x10342768483085a 0x20bc24f8807089e) (w 0x22e02f87d900f6 0x39626584d10d71 0x20bc24f88070906 0x17c04587d900f6)))))))) (q (q (q (q (q (q (q (w 0x77e0e082f28117 0x13241df86870779 0xa7e24f8806845f 0x4d2174c49f0e7d) (w 0x22c24185f108aa 0x4d602f84d500be 0x1f3a17bc4ed0641 0xbf6241815d093e)) (q (w 0xbda18ac007099d 0x17c045813505fa 0x2f6c07a876c80bf 0x201c2068b470f42) (w 0x124c045c123086a 0x2074241805f0fb2 0x20c41be8052826b 0x5f40cc8677157e))) (q (q (w 0x2d1c12d87c51566 0x541a684350246 0x1e845ed842b01b2 0x10d4403840d168e) (w 0x1f6402f81230906 0x207409a8493105e 0x96e18d8c04826b 0x51c0a081070059)) (q (w 0x126409a410780be 0x29c3b64135903a 0x41c14f845701ea 0xac417818908ae) (w 0x41e3ec805f026a 0xbbc2d7800f1949 0x1c042258c7506a6 0x1844072885111fa)))) (q (q (q (w 0x1f142c98bd90cbe 0xc6c05980cb1062 0x58c24180b501be 0x41c0c484570246) (w 0x127c403848d05aa 0x1f6402f802b105e 0x201c20687a1026a 0x48c2418435093e)) (q (w 0x1f6402f802b105e 0x9443e7400f826a 0xcc3e984830926 0x1f3a083c05f001e) (w 0xc84241849f062a 0x3c083803309da 0x4096400f80be 0x5d436381bf0c5a))) (q (q (w 0x1dc41064001818a 0x1b44114862d0fd6 0x1b1c33986e50e1a 0x17e4b182b91732) (w 0x208c007855107da 0xa406281750fe6 0xa600385a9100e 0x3c21a800112c5)) (q (w 0x60ba87f31046 0x4083cab31061 0x1d240e780290003 0x162423484468053) (w 0x26c25c811f0daa 0x3140ba800f0aa2 0x4d64038749103a 0x2352014c0291039))))) (q (q (q (q (w 0x1b845ca8abb0a6a 0x16542cb854511fa 0x256c35d86c10ae2 0xfb44b1885b127a) (w 0x3c0dfc7f31046 0xa441782d502ea 0x17a014c749103a 0xfb406281750aa2)) (q (w 0x73e2718ab080bf 0x20c43f9882300bd 0x5ba02fc00f039e 0x13942268881009e) (w 0x1f1408f82ff0daa 0x103425384af00be 0x1f1409a810680bf 0x1d2402f88070002))) (q (q (w 0x3432000c029103a 0xb5406281750c12 0x1d240078001105e 0x8541874001903a) (w 0x101429c402983f2 0x24345ec405f880e 0x600087d8826b 0x20743a4800f0879)) (q (w 0x33442740018002 0x164c09a835082df 0x1d24062800f1062 0x403d882f05aa) (w 0x73c4818010839f 0x46000844f081a 0x73e16a80c51215 0x147c5ca835d08ed)))) (q (q (q (w 0x1544106c8fd117e 0x27c2bb86f50df6 0x208c007883113e6 0x21bc417422985aa) (w 0x44403800100f6 0x108c1a480ba8003 0x199c09b88f50cae 0x1f62008c0cd0cbe)) (q (w 0x101c0de40018002 0x22dc09b80c9083a 0x334312862311ce 0x19ac105413784d6) (w 0x4446580c912ba 0x4dc355883501e2 0x17fc16982cd04d6 0xad2008c593019a))) (q (q (w 0x13c6298589009a 0x1b340a8841c809b 0x1c9c3838709116e 0x3c600382068193) (w 0x286209bc00705f1 0x1c5394151800e 0x81e0038a7e837b 0x1e2a105c0070f45)) (q (w 0x1c1a0429f800e 0xae6003838a856b 0x1d5a17bc0071779 0x1c1b542f9800e) (w 0xc3e003879a85fb 0x1eca055c0070155 0x1c4534315800e 0x91600382448637)))))) (q (q (q (q (q (w 0xb9a124c0070491 0x1c1d442e7800e 0x85e00382168643 0xea191c0070705) (w 0x1c031403b800e 0x2c600380b080c7 0x6d2131c00704c5 0x21bc4034007800e)) (q (w 0x12bc18d8316836b 0x201c0458b4701ea 0x43ec8123086a 0x84429481b68117) (w 0x3d6135828b02be 0xb2c0db84c3112d 0x15cc20280f505a2 0x18e445b8877083a))) (q (q (w 0x1b1c35e86bb0c22 0x23cc27d8349068e 0x12207ac0d307da 0xc9c17c81ad03b6) (w 0x23404789c482bf 0x25c0af82070606 0x1ca403b821b021a 0x1f1407a817102ee)) (q (w 0x43f98823001e 0xa4182408d903a 0xa6000811302fa 0x22c014808d020d) (w 0x27345ff40298fb2 0x29e2045c551038a 0x10346028c1f095e 0x48c4038b47021a)))) (q (q (q (w 0x348a046c4350002 0x2e6425e84c3068e 0x23e1f6809b11e6 0x1a1447a81f508ed) (w 0x13d407f866707be 0x4a04bc0d31192 0x8dc1cb804f127e 0x43425c8b1902da)) (q (w 0x57e47684f081eb 0x1ca404b8ce901ea 0xbb4178808f02ee 0x208c0078551119e) (w 0x406983ed0fe6 0x2a9c6388310811f 0x40be808e81eb 0x136026816c811f))) (q (q (w 0x13425c876f09e1 0x5f417f82650376 0x3c04787c50226 0x207404683ed0002) (w 0xa63ec8029020e 0x222c18b80d90059 0x48c21a8b47021a 0x170c114402d8002)) (q (w 0x592026c82f01a6 0x12e40268831060e 0xa940b886bd02c2 0xb440380d3107a) (w 0xb541f687d90002 0xb640e8029105e 0x31dc29e87350f89 0x208c06580e913ea))))) (q (q (q (q (w 0x2d1c2c983ed0fe6 0x21dc0be84350246 0x207441789110dea 0x1bf4370877b0002) (w 0x20741f6882f1222 0x2026c82f036a 0x6d4026883117e2 0x1f64014882f005a)) (q (w 0x80c086825c8053 0x31dc39382ed0972 0x164c2d886f510ee 0x62400780b31062) (w 0xb6000802b105e 0xb2026c21b0091 0x1f64015882f05aa 0x22a000c0290002))) (q (q (w 0xf7a014c06704ae 0x14da015c53d1146 0xd1c36084c3097a 0x28c000402d8136) (w 0x23616a80be80cf 0x1bd437d85770419 0x33416a809f1436 0x8c41e3408f8aa2)) (q (w 0x7044e6409f8e7e 0x27a059c19f049e 0x5bc04fc73f00d2 0x108a065c451017f) (w 0x92c1a38bff0d3a 0xb24168832d11aa 0xbbc17684c3097a 0x233c07a815f012e)))) (q (q (q (w 0x1cda04bc55107da 0x1d140b880971942 0x23ca04bc7390bda 0x25c1f684fb005a) (w 0xfb45fd85510b52 0x27c06580d3013e 0x27c065899108a2 0x1bc281402d88a2)) (q (w 0x21dc3708c9d02b2 0x1a6c350861111fa 0x25e2a884710d4a 0x2e5a04fca030845) (w 0x327438a806f05e6 0x1a6c30888770792 0x641ae84770d4a 0xd1c0598551012e))) (q (q (w 0xb2c1544097813e 0x8bc07f86e504a6 0x2bc400c868512d6 0x2cc04b837b06ae) (w 0x334034809f068e 0x20042d48819086a 0x6622a87e708a2 0x22dc47e89dd0839)) (q (w 0x4cc1b486250c46 0x31842dd40978ffa 0xbb407782c900a6 0x1aac64e81590766) (w 0x23f443b84b10b92 0x11ac2cc862d0c22 0x11c426486a50d36 0x20643f384350972))))))) (q (q (q (q (q (q (w 0xcfc2a88801019a 0x15cc2bb8c1080a7 0x1544211841d06d2 0x1bc0ef8b968197) (w 0x20fc1e48c9d02b2 0x1a6c30888fd10ee 0x1f9c02980cb0d4a 0x5c41f083e91032)) (q (w 0x3340348551012e 0x1f4c44380051002 0x11543a1801908a2 0x17c5784005805a) (w 0x18a445b8997083a 0x66034809f0c4a 0x207c029c819011d 0xb43a18801000a))) (q (q (w 0x1e72002c45508a2 0x33403483ed0032 0x1d34410882b1016 0x11440078067000a) (w 0x62002c00108aa 0x153c02a8019812e 0x3b4075892703e2 0x214420e82c90802)) (q (w 0x189431188b701fe 0x177c2ce84350266 0x1f3c0ba80cd00d2 0xb62288ab30e72) (w 0x2fb42ed83db0ac5 0x2da202fc4e7060e 0xb421a843d1322 0x60448d8722805b)))) (q (q (q (w 0x250c077828300be 0xbc3df826b038a 0x268c017c5c301ae 0x1d0c40080690f0e) (w 0x11540028067005a 0x4007843508a2 0xbfc08f8100800b 0x25d411c84f0805b)) (q (w 0x18a431689970d8e 0x177c073405f87da 0x25d449084f080df 0x2eb40f083530972) (w 0x306c08b409787da 0x10bc1a28aff0972 0x3bc09780b504b2 0xfb4034805f012e))) (q (q (w 0x218404b40cb881a 0x84a02fc06900be 0x32c05f40978bce 0x2fc5c28738817f) (w 0x2c6407780908197 0xbbc0498657045a 0x58c0e280f5119e 0xfb407485510e8a)) (q (w 0x1cdc01687388123 0x1d345ab85450122 0x2fc065874b07da 0x24404b87388123) (w 0x32c4c84091817e 0x19c05f80910e7e 0x2460028001001e 0x4d204bc1190a19))))) (q (q (q (q (w 0x1a6412c82d5016a 0x10343ee85931182 0x1ddc2738324817f 0x1f4a065c00102ba) (w 0x39405540e7970a 0x29ec055ca590956 0x21fa073c40d01ce 0x20643f3826b06da)) (q (w 0x1efc01687d281db 0x39c4ab882101da 0x3bc0b881ce805b 0x3b62f881e10c4e) (w 0x134407284a90025 0x2fc00080ed01cb 0x2fe0348001001e 0x1edc3e480c5081d))) (q (q (w 0xcdc308815881db 0x243c36587010346 0x3d62c986090b62 0x2fc02a87c301d9) (w 0x8240728b3f06a6 0x10d40738957005a 0x40488005001e 0xe4439b402d80ce)) (q (w 0x96438087a50cea 0x103c2c980b50b62 0x3bc1a9895705aa 0x9140f08b3f0956) (w 0x1d0c3a2816301ca 0xb43a1874d0412 0x19c0488005001e 0x14c4ab402d8002)))) (q (q (q (w 0x208440087d3170a 0x2440168b5900a7 0x2fe000800f000a 0x6603480190265) (w 0x1ed43e787d50021 0x1c0c63b40118f6e 0x97c20082ed083a 0x640b8811f1182)) (q (w 0x10d414d8055019a 0x71c30940e58aa2 0x1c9c064870906ba 0x1f3c06680e50972) (w 0x1544008829b00aa 0x255c53387dd086a 0x140078053017e 0xb400080670122))) (q (q (w 0x1ce453387428023 0x404880050022 0x1e1c01787d28023 0xd54037802d9002) (w 0x44065874300d2 0x4048800500ce 0x43a18069005a 0x319400880670122)) (q (w 0x57a002c0010022 0x4340bd825f0972 0x233c01482ed0e36 0xae40888c048023) (w 0x17d412882d9095e 0xcc22c840d12f6 0xfb4008402d8206 0x2d454940118aa2)))))) (q (q (q (q (q (w 0xf7c27d847702e2 0x1a0c34d86bb03ea 0x443da81130482 0x1f743ea802d0f9e) (w 0x461f6803308b2 0x1f4a016c1ef17b1 0x97a008c0330022 0xbe08684d502fe)) (q (w 0x16c2029c8cf05da 0x1a5c37a859305aa 0x1ed40898b5f0482 0xcc2a8845900a6) (w 0x1403380330fba 0x19c008800f0002 0x460078001000a 0xd4c05a82d50059))) (q (q (w 0x4440758bad181a 0x103416c80151836 0x67c060402d88b2 0x23bc11f820f03ea) (w 0x197c341869b0db6 0x21d416384010dea 0x1f6c01687cf15ca 0x58c08184591692)) (q (w 0xfb43ea85c30246 0x1ed2016c0330fa6 0xb6019802d02b6 0x4401685e516a5) (w 0x19c0008005001e 0x404e88128003 0x15141e18a24800b 0x21fc42987650cbe)))) (q (q (q (w 0x164c062848d0942 0x20bc007c2d504d6 0x20c4002881d00f6 0x208c00088130e92) (w 0x12da008c7d90fe6 0xd642a888fd0502 0x9bc11082d6805b 0x1a4c32a887f0b4e)) (q (w 0x197c34180538942 0x8ac23684c7005a 0x204c41187f306b2 0x1ec41788310002) (w 0x201a02ac419103a 0xb434d80550342 0x20bc3a480011026 0x20c4002881d00f6))) (q (q (w 0x463ec80110f8a 0x204c03d85331039 0x131c1e940558002 0x1543ec406786be) (w 0x31e202ac831105e 0x23f44b586db0746 0xf2037c3e90da2 0x3bc07c81bb05da)) (q (w 0x21dc4ef8a4b18ee 0x164c2d886f511fa 0x440983590aa2 0x4402a874905aa) (w 0x153c3af40119062 0x1f1448b87530972 0x22342a082c91a2e 0x5d4409848310e2))))) (q (q (q (q (w 0x1ec40e83ed0002 0x2f9417e87c4807b 0x248c363833b0c5a 0x5d41f6803d12c6) (w 0x22b403d881d06b2 0x442e18813105e 0xf63a480010fb2 0x34a41c7835b1375)) (q (w 0x314415e83810172 0x3e41f684ef0d4e 0x3e41358d1480ab 0x125436b80548123) (w 0x9fa02ac4bf0976 0x3e409a873d12a6 0x150c19986848173 0x34a4093838106e6))) (q (q (w 0x208c3f981bf0172 0x4409836106b2 0x254c2c540bf87da 0x20dc336867310b2) (w 0x2fc16682d30122 0x1fcc25d84bf00aa 0x1e540e480f91046 0x156000881306b2)) (q (w 0x158c10a86f30659 0xc1c0068bfd185e 0x346c01e85a91126 0x440987490f8a) (w 0x1f64008881d0bd2 0xf43e280550906 0x363a480110b86 0xd6441180c50171)))) (q (q (q (w 0xf43e280011026 0x343a480110b86 0x21fa006c03d05aa 0x342c286b10c22) (w 0x204c07c826b007a 0x363a487c50002 0xb5424c8175037d 0x53a02ac749103a)) (q (w 0x224c46e816b022a 0x17642d2852309da 0x91c3ec85e90602 0x1542f483010bb6) (w 0x343ec8011007a 0x4401e805509b6 0x1ee44a888d6801b 0x23f432040118812))) (q (q (w 0x188c2bc81a50346 0x5cc3b8891b11a6 0xf616a80c500d2 0x1b2c30883eb0a49) (w 0xbd407f86a50af2 0x33416a849f0342 0xa1a02ac0ad0806 0x188c473884d1932)) (q (w 0xcaa048c12f0c4a 0x5f41838215040e 0x198205cc5e3118a 0x20bc3ec8005051e) (w 0x27205fc0011026 0x204c006882f0172 0x1532060c7d90002 0x32e3e280c984d6))))))))) (q (q (q (q (q (q (q (q (w 0x30400080c91025 0x1f14573809c8193 0x20bc3ec88130192 0x27605f81710002) (w 0x204c05fc4c1091d 0xafc17540c98002 0x2314195824703f2 0x336183817d0bb6)) (q (w 0x91c38e847b02d5 0x2c542bf8777076a 0xd3c01c8197104e 0x13b400680df0366) (w 0x146c0f140398b52 0x54044872902ee 0x5b405a80d90292 0xe4155813d02d2))) (q (q (w 0x12e401cc00d0932 0x1b042aa80808113 0x1a0c4cb885913be 0x1fcc02b83730d0a) (w 0x4409835907da 0xc1c0be808901bf 0x27400680c91062 0x37c48440898fb2)) (q (w 0x118c00688131122 0x201c24884ed0002 0x274044800d02fa 0x2dec2d840898fb2) (w 0x1af435d8859109a 0x204c064c49916aa 0x22604e80890002 0x440980bf1061)))) (q (q (q (w 0x204c08580ca817f 0x12e4065c00d0002 0x2fc006817d060e 0x32404487d9013a) (w 0x22604e80011026 0x81a04ec0b9105d 0x2e6195832f042a 0x248a064c3350589)) (q (w 0xe402b80771202 0x208c24c80c9100e 0xc1c1f6800d02fa 0x12ec25c8359017e) (w 0xe60008813097e 0xfb4278879f1391 0x204c24c803901bf 0x3ec3ec80c10002))) (q (q (w 0x4409808901fa 0x274c25c89368073 0x440980bf01be 0xbfc24c800d02fa) (w 0x3bc3ec80390f8a 0xad201cc0c10112 0x23ea038c06b00e2 0x2262f1872f19b2)) (q (w 0x1a1201cc8a10071 0x20a469381a502ce 0x2fe21b8c510caa 0x3064dc84b901bd) (w 0x32a072c3591249 0xc1c522808901de 0x410c800d02fa 0x22b4054800d013a))))) (q (q (q (q (w 0x20bc01c82c90b86 0xe416a80050fb2 0xe606c82dc800b 0x502044cb93028e) (w 0x624155823b0072 0x1f6440e80a708ba 0x204a04ec00d000a 0x20bc069800100a2)) (q (w 0x1440e87d900f6 0x17a426d80cc80a3 0x27440380511062 0x20743ec807b001a) (w 0xd6403e4005800a 0x164508004801b 0x24f2028c13b1029 0x164c03ec2d50932))) (q (q (w 0x27600083ed00a2 0x230c03283f11791 0x274161880d014f 0x1f22054c1710002) (w 0x20cc40b88210486 0x63400080a90e9a 0xa1467f82888153 0x33605180048197)) (q (w 0x29e16180a71041 0x29243e480c50251 0x3341fe85330e9a 0x4054803f014e) (w 0x29e0c68171000a 0x1c8439685330e45 0x1d340628a0a8153 0x28c1fe80e50982)))) (q (q (q (w 0x140b88001007e 0x126462740d987da 0x1d3440b806506b2 0x406c8051013a) (w 0x23f43f6405182e2 0xdcc07786830566 0xfc42a883591792 0xb0c410880d00ca)) (q (w 0x63405382ff00a2 0x1460c080010152 0x1f4c032c5330fb9 0x29e0028001007e) (w 0x1f4c00080650fa1 0xfb403e405180a2 0x36640b88150b26 0x126462780690145))) (q (q (w 0x2743a6883306b2 0x276002800101b2 0x402085330479 0xcc3ee40e580a2) (w 0x146002805101ca 0x140008533007d 0x215417680b881cb 0x1f242f68d1b01f2)) (q (w 0x5d40628051014e 0x401f80e50e9a 0xff445940a7800a 0x17b417f82fd0172) (w 0xfb405387dd01cf 0x1d34062817506b2 0x401f805101ca 0x3e41c440a7800a)))))) (q (q (q (q (q (w 0xfc405440e597ca 0x42f680e705fa 0x3943df87d3000a 0xb0c1ac8551018a) (w 0x14000803f1042 0x54417181368153 0xbf43df40b98172 0x221c39180b91a36)) (q (w 0xb0c05481730fa6 0x14000803f014e 0x5d406c405180a2 0x15c40e640a78e82) (w 0x14404e40a9989e 0x5d4299874c813b 0x14400080a7013a 0x3140078134813b))) (q (q (w 0x16c2007c59305aa 0x1bd432f868300a6 0x6c400787bf005a 0xb542c984c5098e) (w 0x20344ab822b06b2 0xb0c41087e71032 0x140008051013a 0x104032823c801f)) (q (w 0x14000800f0066 0x1462ce88e8801f 0x213447e80af0069 0x14427c86bb060e) (w 0x1ce201ac3ed0b3a 0xd64523854f01ca 0x198407c873880a3 0x1ed401a80510972)))) (q (q (q (w 0x4002803f006a 0x153c18f8882806b 0x1d4c23284b9095e 0x177c5bb8ca311c2) (w 0x1a2405140518b3a 0xd642ef8739136e 0x1401f83ed00a2 0xd600780350002)) (q (w 0x13a425784311105 0x215c39c8be109c2 0x14000803502ea 0x1f3a01ac00f0b3a) (w 0xcc04185df16da 0x3c0028001007e 0x2e43914035806a 0x188c5f28b6102e2))) (q (q (w 0x346c07c843f0fa6 0x1461ac859d0bbe 0x48416480ef10d1 0xc0447084b90eb2) (w 0x142ef803f1946 0x27600082c30b3a 0x1f4c04e817115cd 0xb0c06280510f7e)) (q (w 0x14000803f006a 0x1143fb4035801e 0x1ea43a0881507da 0x2152022c0010082) (w 0x3e4072808518b6 0x150c05f4051818a 0x1534442895b01be 0x1d2c16a84990146))))) (q (q (q (q (w 0x9ac2f380510e8a 0x1f6a028c35907da 0x14602887390486 0x20dc05188fd0a39) (w 0x15c42cb84bf0d76 0x256c1d380df09f6 0x1f6c16a849900fa 0x2161ac83ed0066)) (q (w 0xea028c00500a2 0xc1c04ec0df0972 0x1d2c39c82d50932 0x1dc22f8088814f) (w 0x1bec02b892880ef 0x150c05a8109027e 0x7bc07780bf17b2 0x1f3c22f80770a9a))) (q (q (w 0xb5424c80df0ad2 0xcc3ea87db0e36 0x5d40bb8359014e 0x3c1f6805102e2) (w 0x1401a80450f6e 0x2a4046405184d6 0xd641f681750fee 0xcc3da40778932)) (q (w 0x1443e380770e6e 0xd400287b7008a 0x1de03488b280a3 0xfb41ac80c50146) (w 0x1b8411385208113 0x12fc41b8abb11fa 0x15142a186bb0d82 0x13ec06f85710b2e)))) (q (q (q (w 0x126403e83a712b6 0x2240b1874b05aa 0x27203ec3ed06b2 0x1ce416a84990602) (w 0x1f40b881750e96 0x1140288005001e 0x58c042407d806a 0xd4022807d0246)) (q (w 0x160c0604085800a 0x1f6c54b82d50932 0x144007808502e2 0x1403e8033008a) (w 0x346c0514045806a 0xb042b182e680a3 0x18c37984e904c2 0x1f6105803b065e))) (q (q (w 0x1f4c39185e704f9 0x1d940b8817305da 0xb540628d1b057a 0x102c037805a810b) (w 0x1a0c50b8a4b0256 0x6bc4ef81bb0c46 0x16442a78011146a 0x328c2ed80ef0b06)) (q (w 0x3142f38301014a 0x1f4c25c82d506b2 0x2143df88190fce 0xb0c406803512ae) (w 0x114002800f0002 0x27bc13d80628023 0x28c01e88690e46 0x1f9c3e985e70602))))))) (q (q (q (q (q (q (w 0xb541ac80c51032 0x255c00880850f7e 0x4161880d006a 0x460228005001e) (w 0x1c8c2f3830100f9 0x440b881730fa6 0x20344ab80850f7e 0x3c01a80450586)) (q (w 0x1f52007c0050002 0x1d32008c7450066 0x32a01ac7dd0066 0xbbc56282730086) (w 0x19bc102865f05e2 0x10e13581c50792 0x11639f80330f9d 0xbb41258185065d))) (q (q (w 0x1a40e28c7503ce 0x19944288649019a 0xb540628bd90cbe 0x17c4000803f102a) (w 0x136c052405b800a 0x3fc31286ab01de 0x127c04788170146 0x16c3de81fd0ffe)) (q (w 0xfc40a87d105aa 0x3140028001101e 0x1be5d2826680b7 0x13b44ab805b015a) (w 0xe4203ec005001e 0x3e45ec865f10a2 0x143c25481aa810b 0x116c1bf81190a1a)))) (q (q (q (w 0x3dc38c80550f76 0x17c4048803d1186 0x1f043da806906b2 0x1edc06284ed010a) (w 0x28c16a800500b6 0x1f6007800500fa 0x13b4056806f12ad 0x1a0c02980f4810b)) (q (w 0x200c3ef84c50cbe 0x6c4115802d01a2 0xd6403482d5018a 0x2214362880a80a7) (w 0x2aa415782690b06 0x1a404880ef00a6 0x7f416a829b018a 0xd140134053810a))) (q (q (w 0x61c0d281550d1a 0x4642fe807715e2 0x1284283869307ba 0x3d425c84c50906) (w 0x3cc1ac822b01a2 0x314034809101ee 0x305a013c45b05aa 0x1f742f2818f0232)) (q (w 0x1f3c0c1845b004e 0xf407b871b00aa 0x1f5403483590122 0xb5406680530f96) (w 0x14062805b010a 0x1ba013c00f00fa 0x44ab803f0106 0x1d0201ec00509da))))) (q (q (q (q (w 0xdfc04b40538082 0xe7465484b914be 0x10e0b184ed0086 0x237426d830705bd) (w 0xc740ca405581de 0x4c24184b910d6 0x15dc21985b10882 0x2ae405a854f0ae2)) (q (w 0x1b3c4a98bd9010e 0x19c433988e710b2 0x63c02a83910cda 0x116c0668043006a) (w 0xd642f882d50022 0x1400080530066 0x10c442873e8087 0x14019873704d6))) (q (q (w 0x9c01e800100a6 0xa7463b4043801e 0x20da02dc55110ee 0x171c3f585af098e) (w 0x184443b87010e4e 0x9ac2ae82870cbe 0x58c037c5930aa2 0x1d1a03bc00100a6)) (q (w 0x5fc0a3814100ea 0x2dd401a8077016a 0x1439c846105aa 0x33c17781c280eb) (w 0x340c2ae86d3017a 0xb542c987d700de 0x3292037c1c506b2 0x214447e8c75191a)))) (q (q (q (w 0x4fc1fa807880ef 0x5fc48281b90e8e 0xd3c431842e80f3 0x11844828079079e) (w 0x10cc00984d70bca 0x1dc32f8bd9016a 0x1bc01a85e5031e 0xb54008816300ea)) (q (w 0x1184000805306b2 0x3c00280270e72 0x4c44287ce8027 0x14c02187b504d6) (w 0x3c013803d0002 0xabc3088c428027 0x22444d680ef0d4a 0xb54174894b0462))) (q (q (w 0xcc0a581fd05fe 0x233454a40338536 0x1c6c54882ed07e2 0x276401c806b008e) (w 0x255c230817f0c1e 0x154445d84ed16be 0x1ce42308b5b006a 0x2dd401a4039800a)) (q (w 0x252c20180d313e6 0x2d7c4ab82d50072 0x14c00980330e72 0x13b40028001004e) (w 0xfc40a4001801e 0x3e0e98384800b 0x18a009c1fd0fa1 0x54416d82e3026e)))))) (q (q (q (q (q (w 0xce26a8a36804f 0x200401cc2671011 0xfe24a8394807b 0x96c000803716a5) (w 0x10343b18223095e 0xde00080d508a6 0x10e000845f0315 0x163c08785331131)) (q (w 0x1043ec845f10da 0x38400180d5006e 0x1f9466540378002 0x1060008275116a) (w 0x5425784290331 0x11e00080db01c6 0x47200dc01b1599 0x7443af80490972))) (q (q (w 0xc640788541042a 0xa4413b8583133a 0x18e000830b079a 0x1034035c17503d9) (w 0x255c01b874b00df 0x1d641784510146 0x1d22005c00b04c5 0x96203bc0370146)) (q (w 0x11c031407981c6 0x103415b88310aa2 0xa6407187f507da 0xc2c1e682970146) (w 0x1d445d81750002 0xd340ff404780ee 0x113c55580db0fea 0x11c40e819314b2)))) (q (q (q (w 0x403a840d0146 0x18e0558192808f 0x1ba03bc0370e71 0x18c3e9406f88a2) (w 0x1d403b87d900de 0x22840234063808e 0x11e03a8063176e 0x20c2031cd1b0f89)) (q (w 0x1b1c38b84f90982 0x2840fd862d0906 0x2d41f680f902ea 0xc2c03982990f8a) (w 0x403d881d079a 0x1cbc058806280df 0x14cc4568831157a 0xf3403d881d00de))) (q (q (w 0x1d2441788130fb2 0x18e0008047006e 0x1040a6406f8146 0xdc3a58047000a) (w 0x255c09d806f00c6 0x1060238063000a 0x2e9416185330009 0x25c4023804100c6)) (q (w 0x85a01bc001006e 0x1f9467983e30612 0x14cc68d87bf04ea 0x11c002803700de) (w 0x40208063174a 0x5d4316872480df 0x1a43e489750d1a 0x25943da40758002))))) (q (q (q (q (w 0x167418783ed0d12 0xd6402880a300ea 0x14020803700de 0x1d60008063008e) (w 0x208418780510f7d 0xdc0378ba500ea 0x18c02380050082 0x14cc3e940378002)) (q (w 0xc5427e81ca8083 0x1f62023c001079a 0x1d24028c0010006 0x9e406d829480c7) (w 0x1d6000807880df 0x31dc2b384bd1355 0x164c2a888a50a7a 0x7203bc29b0f6e))) (q (q (w 0x7741a9804f12de 0x13e077830709ce 0xa5402482691989 0x15c19d80b50436) (w 0x20c40278131025a 0x247c370866300ee 0x19d4316885910ee 0x1af435d86bf0d82)) (q (w 0x5d424c87f70d8e 0xdc40e83ed0fb2 0x4411830b00c6 0x20c456b81f6809f) (w 0x1ee077803280f3 0x224c26a8ad704bd 0x16ba03ec4ed05da 0x2e5416485b10132)))) (q (q (q (w 0x9a42bc82710522 0x19d442c86cd0542 0x1c3c38387090392 0x1ec03e8c770eea) (w 0x12c41885930aa2 0x13c22780750fb2 0xa6c3db80371026 0x1ba025c0010616)) (q (w 0xe3c149404f8002 0x216414c81310592 0x1af405a80b70c5a 0x2f4c35381fb0d8e) (w 0x5d424c83ed12c6 0xa6c3db8037103a 0x12c07c88230616 0x132037c00100c6))) (q (q (w 0x1a0c098801d00ae 0x12e43d6401d8c46 0x1614176854f1062 0x213439589df00b6) (w 0xd643ca81bb003a 0x12200ec0f9086a 0x1ca40dd821b00da 0x741ac81730f2a)) (q (w 0x12c03787d9009e 0x403180370616 0x30c3268adc803b 0x25e4363835d0046) (w 0xfb44b18c4f133e 0x1a414d87b7038a 0x12640318175003a 0x24b2011c001006e)))))))) (q (q (q (q (q (w 0x714227859300fa 0x1d400e803700f2 0x204c011881d089e 0x76031801d1a36) (w 0x95443b86e100ed 0x2e6435d86c10e52 0x12641f681d70492 0x16a440e85f302ea)) (q (w 0x42a885c31046 0x1fd400787d88047 0x9d4185804f0fca 0x3e000801d0f8a) (w 0x5e452b87e51411 0x1f1413a88130fb2 0xc82024c001003a 0xe643478025160a))) (q (q (w 0x1a0c4c28af11882 0x34401684c50c86 0x208c01b84190456 0x18c00780690fe6) (w 0x1f643f2804906b2 0x400e87c504ea 0x20c4620864e801f 0x9d43ec87e5001e)) (q (w 0x3e000801d0f8a 0xb840758c1b0029 0x2e3200ec0010206 0x1262068093022e) (w 0x765bb801d0e71 0x49400e80490069 0x3c0518075006e 0x10645b480530002)))) (q (q (q (w 0x28c007401d801e 0x114403a80488097 0xca024c037001e 0x17a019ca050d32) (w 0xc9423c8af9016a 0x13b412884830eee 0x3c228840d0b52 0x2ddc3e9404d806e)) (q (w 0x1d4019404f9042 0x13a019c00f08a2 0x740248033009a 0xce00784510096) (w 0xcc3da806b02ad 0x74007840d08a2 0x30c4cf40338096 0x195c32c803f02ea))) (q (q (w 0x22c1ab835d04a6 0x1a440783ed0fe2 0x15443ba82f105de 0x1bb2024c593038a) (w 0x1c8412583f1126a 0x17c40c28249065e 0x1dd41768049101a 0x2ddc40b85930aa2)) (q (w 0x400781c5006e 0x18b4326801a8093 0x12640eb899f0d8e 0x1a440683ed02ea) (w 0x1f440e2804908b6 0x7402580330f7a 0x43db800f006e 0x761ac87828037))))) (q (q (q (q (w 0xdc2019c8511859 0x190c03081e5004a 0x15c00640258d06 0x38444f81431522) (w 0x360008b770e72 0x126438886bb03c5 0x179c18382490bf6 0x3bc006845f0e72)) (q (w 0xfb42998035003a 0x6c01b804b038a 0x26ca006c001001e 0x346c00640498982) (w 0x75a006c04b0036 0x227c548404d8322 0x3845ba8035073a 0xd6400880370e72))) (q (q (w 0x299c000800f08b6 0x3c161845b0096 0x12c00d8d1b0f6e 0x1b040eb400d801a) (w 0x28c4ba899702ea 0x49400d803706b2 0x6e000800f001a 0x1ed400d81fd0f7d)) (q (w 0x28a006c00f001a 0x10645b480530016 0x400782750fca 0x13e3a880148037) (w 0x15e00082750015 0x15c3e8819d0645 0x3413a87e50096 0x5d402640578002)))) (w 0x11443e8832301de 0x12c01b801b00ae 0x6e000800f001a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,12953264180),(2,136903559970902),(3,869298644212678696),(4,139103321989175),(5,65289927318509008431644713),(6,1745078),(7,2031829),(8,16710983704),(9,1121520016636420182),(10,9798992004),(12,272378848571587186223957090324),(13,14294982742),(14,47832447131670),(15,16644178001),(16,100616455241780),(17,74961665826716586170834969),(18,1855521532135391237),(19,140754468479121),(20,572010482681323537),(21,572024229395660879),(22,1860087259941806167),(23,1013428677844123801),(24,63140865363455057180329338915566698500),(25,1860047122934841366),(26,139654687866904),(27,1745020),(28,123709286219860),(29,9408960995957830828192),(30,116556554829908),(31,123315045764145496264917058),(32,123158188253271),(33,136903493345433),(34,136903425425432),(35,16980123831),(36,15200689142615333593113),(37,1744936),(39,855784544313311284),(40,2031769),(41,14362001432),(42,1153061707440463895),(44,10330424401798520537095),(45,15237582630762081468471),(49,2031640),(50,139650862424151),(51,572024228724490319),(56,950343643813781641),(57,103366374359080),(63,24696946767),(64,940940819941138011715136880686),(65,16979255381),(69,4685909874125872373768),(74,9298113859840010592280),(77,314470019017617731374547206164),(79,3394583759515912667144),(81,2039848),(86,8322211925),(89,43983619563528),(93,1002834193910409017964586123268),(97,1823994134646661126),(100,2150163226158346632556925994287110),(104,69824827482120),(107,1157562006384918624),(110,97866803617844),(116,572025878663004237),(129,136903627317395),(130,100615582834820),(140,123709689569425),(146,100059182432280),(155,12953575596),(156,9335174003719872446516),(169,14020088513049064120341),(175,38386973864503723826798633),(188,106114818875444),(205,572010484829167671),(206,100615448461398),(207,202315508604969),(208,186922815889433),(211,623979815249787189706007560233),(212,1315079681447600132),(216,572004987136606233),(222,1153045212618424492),(234,61151140708834976030271963278623440921),(236,95668719894569),(244,1711436583985127484),(245,65288746569257355052261526),(249,111225824461478004074717230),(250,180326416850951),(254,136904298897601),(256,45640528773177699329056788),(267,1139512972588269620),(268,139104865665236),(269,106114751537192),(270,16912449632),(271,9298113876332685008950),(277,8523595863),(286,15033639008),(292,140750441553972),(294,138552692973661),(303,8191327264456804925590),(310,954863183070994486),(314,12282388532),(321,9408848402118855327840),(326,140202833797313),(328,103366039732276),(332,103365100077108),(335,1153061706769375392),(337,63145591744287941327951589817469911065),(339,3210102798083458146326),(349,1148557007630377012),(353,15033171992),(354,414379000178802756),(359,15385602461157894611029),(370,1153060604707446836),(379,9445881505702342967468),(381,911182206521532705663970050111),(389,11073388584),(390,1860056471602651158),(394,106115691372596),(401,106115154231348),(417,9371513496330056687701),(433,1135030265628328029),(444,1153027619224346784),(448,15053020595190753755202),(462,2576175536713327757454785777106985),(467,4612122917624860950560),(472,972895731106103433),(483,436899743067701256),(486,139101174472756),(497,104465886789684),(508,126034427818946618084982790),(511,118210386124854),(522,122060287959187),(531,3579082699059235029000),(568,56494339993990114379708428226505752596),(570,864788995057369142),(571,102762605791365006471888902),(575,100615582687284),(589,1711554783766814797),(590,1540278906819895315),(614,4686035998008270356560),(638,103366375022644),(644,1333095729023189017),(669,844313494799583576927473614903),(725,108207052182773762571419671),(730,972894630654926900),(744,193522435891225),(768,100615381483572),(769,1823994134176776196),(773,1477234008789426193),(789,3514649),(790,3547417),(798,3252517),(803,2892073),(804,3481897),(806,3547433),(811,1819512527466643500),(812,1842030525603495980),(814,100617059221556),(817,208915598639149),(830,97866468073524),(839,262470492258846274375257702404),(849,124807187562548),(859,196819963797511),(868,1148536666665304217),(870,3449191),(874,118210453495986),(880,3481969),(881,9445746394417134698656),(886,1333088032240377873),(887,9445854485206171025560),(905,1585320401322582033),(915,210015244755038),(921,9445687834968802623504),(936,104465886666804),(942,1612398075388026921),(954,4686022494354066038822),(957,1657393387718156329),(959,3394592769463074103316),(960,184668477121003537),(987,1491011),(1010,117109934825524),(1012,4058675554467820527638),(1013,1720444884026351671),(1016,4058720583865615040537),(1020,38386973855493776128262164),(1026,196820836663334),(1032,1720571878760497190),(1044,14647106643980540108804),(1051,37782953658532082238308398),(1053,138546787024920),(1056,3579082704007507157012),(1062,3383639),(1068,3416445),(1074,10921337266337057415206),(1075,89471283784231328468238340),(1082,1148536666665402521),(1092,141303955292256),(1097,16644317280),(1101,138552828133500),(1104,2031657),(1111,114861530230045052840542253),(1114,140200014921878),(1115,3416405),(1117,1572904),(1118,29319919527919614859722784),(1119,3449173),(1131,188022327492630),(1146,3514709),(1150,3383655),(1162,1157562007659987028),(1167,3449161),(1173,108211405136925975881498644),(1175,572024227046547497),(1180,118210453495860),(1184,2150150839503328814785093066481668),(1185,16624574865259053319356424),(1186,1148554259522584769),(1189,1121512867729408024),(1191,1139547610023682263),(1201,193520556802080),(1205,3514697),(1208,684616420914790424),(1212,3579082725450399875080),(1218,1477228511097069593),(1229,139102583947456),(1252,436900847076171858),(1259,1333091880732508185),(1275,1531292598487629844),(1282,136904298913985),(1291,4058675554468357259286),(1298,2576128490155799620174094440783916),(1308,124255820685381),(1325,1771072099553237958673),(1327,684626311486185496),(1329,572004987136426006),(1331,136904298922177),(1338,116558434312327),(1354,1720444885033402430),(1367,8191322747111268819079),(1376,911161349673136999998436245570),(1385,208915598639163),(1400,1477224662940590105),(1403,999917878962077719),(1419,1616826354777866278),(1423,140202162446514),(1433,421967748591690496340042742049644080152580),(1440,1531292598487629849),(1449,140754200223897),(1451,572025879401300048),(1466,140204444491929),(1467,140204444418241),(1478,972895731106103430),(1481,118757524643975),(1482,24025776207),(1484,4058720595962860273696),(1491,100617260753049),(1500,77078208487905295748047000),(1507,572004984653291537),(1512,100617260425255),(1514,139104932864215),(1575,436899746087698440),(1576,119687567288493311217205314),(1586,140204444491991),(1588,1783483730447704105),(1601,1144014920800567422),(1615,684626314707345432),(1630,1008889885857849365),(1631,1143997876692230165),(1649,819738700769837077),(1657,1008906931979452512),(1658,15089819494548301324294),(1661,136349643087893),(1665,572025876850917414),(1666,2535563671855448907461402672087084),(1677,47832447131673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x22d4026c115009d 0x13e00082750626 0x13618a804d0645 0x6c026804f00c9) (w 0x400682750fca 0x9d4228800a8037 0x4c406400b8002 0x1f94025800b0036)) (q (w 0x4007800d04ea 0xb0c0fe87388017 0x545e880248027 0xd141cc85b50d1e) (w 0x1314341898515e2 0x116c11580d1005a 0x1f543ee835900d2 0xdc20c87d30f96))) (q (q (w 0x1f9402580130016 0x34021801b04ea 0xc8a005c001001e 0x1f9400581fd19e6) (w 0x3c006801b04ea 0x9d43f2804f0002 0x11da005c001001a 0x8045c6400d99ea)) (q (w 0x162453a849302ea 0xf3414c8291016a 0x18c09184690fb2 0x204c41783ed09da) (w 0xc2c0058807015a 0x124c1e3400f8002 0x48c007806919f6 0x3e005880700c6)))) (q (q (q (w 0x22dc42c88fd0545 0x1af435d881309ce 0x8c2e8877f1062 0x13b4091846919f6) (w 0x2c40387d90922 0x1edc03187c5001e 0x112009c0a3001f 0x112a00dc00f0016)) (q (w 0x1aec25c88fd0eba 0x43424984fb02be 0x116400187dd0aa2 0x1c41d840238002) (w 0x545c9871a806f 0x16241a980dd0c16 0x1afc48f88750d92 0x8c2ef836309f6))) (q (q (w 0x2c5a984590206 0x427683ed0006 0x324426849c8047 0x13ec25f805d0d76) (w 0xd8c45e83a7189e 0x266c056840306b2 0x2c009802300a6 0xfb400d80030022)) (q (w 0x8e000800f09da 0x43438d80370289 0x40b8800302ee 0x20201bc4590206) (w 0x216437086bb03e6 0x1aa4356884d0466 0x20a446b82a7142e 0xb141a4834718a2))))) (q (q (q (q (w 0x66c1ac83631392 0x14c4cd80ad0806 0x8c00981c5006e 0x1edc005800307da) (w 0x3c008801b09da 0x124c5cc40238002 0x1544051802714be 0xfb441d89710bda)) (q (w 0x11da01bc0010e72 0x25e41ab83490062 0x1af442c88b7189e 0x10e1f6849109f6) (w 0x180c018840713ed 0x2b4c32b804300c2 0x28c0fa819f0ef6 0x22dc42c891f0dc2))) (q (q (w 0x13ec35e86bf0d82 0xfb400880370922 0xcc417281368063 0x20ec2f683cd0272) (w 0x11da01bc0010e72 0x1c1c1ae885902a6 0x289429d8a951a06 0x2d5c01584bd0a8a)) (q (w 0x164c2a884cd01d2 0x327c12485e70e9a 0xdc24880a3038a 0xfb4008803102e2) (w 0x6c01180010e72 0x4092800f0f6e 0x1c4c32386ec8037 0x1605680048047)))) (q (q (q (w 0xaec40580290e65 0x28c68d87ff0bda 0x109a014c0010016 0x196401f81750186) (w 0xd5c1ae82ef0cae 0x22c3f8877504a6 0x71440185510b26 0xae03483ed0166)) (q (w 0x245412680230e65 0x71401488090056 0x400587cf0146 0x31c24988408047) (w 0x1edc009802302ea 0x2b02011c01b001e 0xd7412786e10086 0xd1c26184bd0d82))) (q (q (w 0x26c4b18c4f1732 0x9b46718175013e 0x1edc2a883ed00d2 0x2c3dd87c10246) (w 0xa601180130036 0x1af41ab835d07f1 0x338c0ba85d1189e 0x1a415d87c7043e)) (q (w 0xa43e48b7708ca 0x1eec3e087b50026 0x3c00d81230046 0x3e000800b09da) (w 0x6a2009c00104e9 0x41f1401b8002 0xa600086008047 0x1972015c00109f9)))))) (q (q (q (q (q (w 0x433e40318002 0xfe00086a2806f 0x11fa021c0010ea1 0x443340458002) (w 0x8600080208097 0x20ea026c0010629 0x40bc40578002 0x17e000893880bb)) (q (w 0x85a030c0010491 0x418540658002 0xe000800280d7 0x1ca036c0010645) (w 0x4003406f8002 0x60008124800f 0x12a038c0a31039 0x1641a480bb0c7e))) (q (q (w 0x22dc324862b0846 0x1a433686710ce6 0x16600780708097 0x1c8a038c00f0585) (w 0x7140138cbd0f02 0x1643e9881d1112 0x3c0058801103e 0x2cca013c0710246)) (q (w 0x198c2bd84070692 0x22dc42c8b410846 0x163412f4073893e 0x4bc40880ef0972) (w 0x1cc31286cb0e0e 0x5c40b9872300c2 0x32f424f804b0032 0xbb417782f100d2)))) (q (q (q (w 0x7142a887750fa6 0x9c2c98059103a 0x20043db80710246 0x9e00788190016) (w 0x1544019869b0341 0xb0c07c8059038a 0x2c4008027101a 0x2f543ec4027801e)) (q (w 0x12e01380570012 0x28c3a480031175 0xb3c164803e80af 0x1f6201fc85903d2) (w 0x9c051882f0012 0xdbc2888a3880b3 0xf841ab8b9500fe 0x1b8438486cd123e))) (q (q (w 0x86c00f40718e16 0x16c4164832705f6 0x1a8447a86e10dfe 0x75200fc2ed0b26) (w 0x1b4447e896b0db6 0x11c41f08357172a 0x27dc2118577068e 0x224c67d849f003e)) (q (w 0x1fac2e4872705e2 0x208c21a800f0f6e 0x1643ec85930aa2 0x15c091800b100e) (w 0x20dc457401f8146 0x127c00640739a0a 0x1b3424d86b70702 0x1c445b8859007e))))) (q (q (q (q (w 0x16400f87070e12 0x2c40388230aa2 0x15c051806b0f6e 0x15d458b8804801b) (w 0x2bdc4a1401f8eea 0x1484293857906a6 0x5c408c86e2807f 0x18b4326813310ca)) (q (w 0x1354063803f0da6 0x17ac4a784550246 0x15440048069038a 0xf410e80090fb2) (w 0x34007800b0096 0x16ac0194009804e 0xf6450800c8067 0x6a019c8fd0065))) (q (q (w 0x2abc31e8015002e 0x21941298c690306 0xcc321850913ae 0x135420a802f0e72) (w 0xf422a8a050faa 0x154449782ed05de 0x242c98027038a 0x1410c4009801a)) (q (w 0x1cc2d640059136 0xbbc37a86db106e 0x1fa4262805b0392 0x19c115835914c6) (w 0x226c20185930aa2 0x864403882301f2 0x1edc00580631026 0x5e051800d8012)))) (q (q (q (w 0x92c39080c714b5 0x17c40c2832f00c2 0x154400f87d105da 0x6e3ff8053038a) (w 0x3400d80ad0071 0x2c0138009002e 0x941778940803f 0x74497839d00b6)) (q (w 0x1edc00881c506b2 0x2400b800d0036 0x7c2c9800b004e 0x5c006801b1a36) (w 0x2600480270016 0x1f62006c9450fb1 0x20744098831051a 0x32008c009001e))) (q (q (w 0x2074418805108ce 0x240078011086a 0x46051800d8016 0x1f4a00bc00f0479) (w 0x127c00c401b801e 0xa7c65e854f02e2 0x179c18382830bb6 0x139c00b87430036)) (q (w 0x2c40088191042 0x340088009001e 0x340048034802f 0x281400487dc8033) (w 0x5a00dc00d002e 0x5e00d800d18ca 0x2dd400e80550e71 0xb0c02980190bca))))))) (q (q (q (q (q (w 0x5c0068011001e 0x3c68d880c8033 0x6e0088019002e 0x5c0048d1b102d) (w 0xea004c0110032 0x7626d8307030a 0x2400e8d1b0fa1 0x3400b80190036)) (q (w 0x28c3e240098022 0x28143da400d8012 0x3c00487bf0f8a 0x600480008023) (w 0x1f2438c8257178d 0x1ed42f8801d00c2 0x1ef43e2800d0002 0x3c00487bf0022))) (q (q (w 0x1bc00388ba8003 0x29d40ec40078002 0xa401080098062 0x4003800b023e) (w 0xac40048028801b 0x400380130016 0x2e9c0bf81ea8013 0x3e0228461020a)) (q (w 0x3a008c1a70055 0x42007c0010026 0x4602783130236 0x4bc00a80b5006d) (w 0x1f3c02f87fe802f 0x1a00cc0010016 0x1942fa401b9142 0x8c5a9800f0612)))) (q (q (q (w 0xa6c2e183ff001a 0x363e880010036 0x1f440068b1f0fb9 0x104006c0010026) (w 0x4543118016803b 0xb403480ef0236 0x7400787390012 0x2b400d80070026)) (q (w 0x4006800b0f9e 0x1f7400884748013 0x1f3c00680830012 0x1c009829b0016) (w 0x22fc49540098002 0x16c437a86fb11fa 0x164c16480b5093e 0x1401580370aa2))) (q (q (w 0x2c36a8019033a 0x13415681bb00da 0x1600080130012 0xde2006cbb9102d) (w 0x17c440b82f70a02 0x76402e8a0514ce 0x10c0038013055a 0x400d8009009a)) (q (w 0x1b54006400f800a 0x4c0058005001e 0x24001801b0002 0x1d0c04a87f8800b) (w 0x11c077800b1296 0xdc05a8003000a 0x10c0368115002a 0x6c0098009009a))))) (q (q (q (w 0xc34024400d8002 0x226c03680ef1002 0x10d40048001008e 0x6c4002800d0016) (w 0xac1648005001a 0x10c0368115002a 0x360008009009a 0x34007c5f10379)) (q (w 0xab40ec823500ba 0x13402180070026 0x36000801b0012 0xc00d800b0ddd) (w 0x4600284350012 0x1bfc01582c90101 0x22dc47a8c830d7a 0x1fec2018cbf083a))) (q (q (w 0x35c2f389150686 0x764112806d0022 0x10c0038013055a 0xc023889b009a) (w 0x10d4004801b0002 0x3c006800b000a 0x10c15681d9046a 0x6c004804d00ba)) (w 0x8013000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h51 h56 h58 h59 h64 h78 h79 h92 h114 h115 h116 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u100 := (R u36 Z1818 36)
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
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),Z2064,Z3323⟩,⟨(R (R Z294 u69 69) u78 78),Z1288,Z2325,Z3641⟩,⟨(R Z538 u15 15),Z1586,Z2468,Z3879⟩,⟨(R u79 Z811 79),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z4016⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4140,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R Z2142 u58 58),Z3427⟩,⟨Z403,(R (R Z1364 u28 28) u59 59),(R u14 Z2349 14),Z3712⟩,⟨Z558,Z1647,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3908⟩,⟨Z883,(R u37 Z1910 37),(R u121 Z3138 121),Z4036⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R Z2196 u59 59),Z3505⟩,⟨Z469,(R u85 Z1482 85),Z2388,Z3761⟩,⟨(R Z614 u92 92),(R u101 (R u65 Z1703 65) 101),Z2753,Z3930⟩,⟨(R u51 Z943 51),(R u37 Z1970 37),(R Z3210 u122 122),Z4059⟩⟩,⟨⟨(R u36 Z157 36),Z1222,Z2268,Z3564⟩,⟨Z501,Z1539,(R u79 Z2424 79),Z3829⟩,⟨(R u79 Z757 79),(R u51 Z1785 51),Z2852,Z3991⟩,⟨(R Z1010 u28 28),(R u56 (R u36 Z2017 36) 56),Z3293,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u57 Z2076 57),Z3331⟩,⟨(R u79 Z331 79),(R (R Z1312 u28 28) u58 58),Z2335,Z3656⟩,⟨(R u79 Z543 79),(R u79 Z1591 79),Z2484,Z3883⟩,⟨Z822,(R u101 Z1892 101),(R u121 Z2944 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4159,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),Z2156,Z3436⟩,⟨Z429,Z1381,Z2366,Z3718⟩,⟨(R Z586 u28 28),(R Z1654 u92 92),(R (R u51 Z2620 51) u59 59),(R Z3915 u60 60)⟩,⟨(R Z908 u50 50),(R u101 Z1933 101),Z3158,Z4041⟩⟩,⟨⟨(R u65 Z117 65),Z1180,(R Z2220 u123 123),Z3512⟩,⟨Z473,Z1500,(R Z2404 u15 15),Z3784⟩,⟨Z618,(R u36 Z1727 36),(R u114 Z2796 114),(R Z3937 u60 60)⟩,⟨(R u51 Z954 51),Z1983,(R (R Z3233 u59 59) u64 64),Z4064⟩⟩,⟨⟨(R u36 Z161 36),Z1235,(R Z2275 u100 100),Z3570⟩,⟨(R Z508 u78 78),(R Z1550 u78 78),(R u79 Z2428 79),Z3833⟩,⟨(R u79 Z773 79),(R u36 Z1819 36),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3997⟩,⟨(R (R Z1015 u28 28) u52 52),(R u56 (R u36 Z2023 36) 56),Z3300,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1082 21),(R u121 Z2100 121),Z3339⟩,⟨(R u79 Z343 79),(R (R Z1336 u92 92) u122 122),Z2341,Z3663⟩,⟨Z547,Z1597,Z2488,Z3895⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z3105,Z4025⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4166 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1143 21),(R Z2168 u122 122),Z3446⟩,⟨(R u65 Z449 65),(R (R Z1391 u92 92) u123 123),(R Z2377 u78 78),Z3724⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1658 u92 92),(R u37 (R u21 Z2710 21) 37),Z3921⟩,⟨(R u114 Z924 114),(R u101 Z1938 101),(R (R Z3181 u58 58) u64 64),Z4048⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1192 56),Z2252,Z3519⟩,⟨(R u14 Z477 14),(R u14 Z1517 14),Z2413,Z3791⟩,⟨(R u14 Z677 14),(R Z1760 u100 100),(R u56 (R u51 Z2811 51) 56),Z3982⟩,⟨Z968,(R u101 Z1988 101),Z3241,(R Z4069 u32 32)⟩⟩,⟨⟨Z178,(R u57 Z1248 57),(R u37 Z2287 37),Z3577⟩,⟨Z515,Z1571,(R (R Z2456 u44 44) u64 64),Z3866⟩,⟨Z777,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u57 Z2923 57),Z4006⟩,⟨(R u21 Z1046 21),(R u56 (R u36 Z2030 36) 56),Z3309,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4135,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1106 85),Z2117,Z3384⟩,⟨Z366,(R (R Z1340 u92 92) u122 122),(R u14 Z2345 14),Z3680⟩,⟨Z554,Z1636,(R u116 (R u114 Z2583 114) 116),Z3902⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1906 37),(R u57 Z3117 57),Z4032⟩⟩,⟨⟨Z87,(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),Z3458⟩,⟨Z462,(R u21 Z1452 21),Z2382,Z3756⟩,⟨Z600,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),(R Z3925 u32 32)⟩,⟨Z930,Z1957,(R Z3205 u122 122),Z4052⟩⟩,⟨⟨Z149,(R Z1203 u32 32),Z2259,Z3525⟩,⟨Z489,Z1527,(R u79 Z2417 79),Z3823⟩,⟨(R u14 Z688 14),(R u51 (R u36 Z1773 36) 51),(R u56 Z2815 56),Z3986⟩,⟨(R Z985 u115 115),(R u101 Z1998 101),(R Z3260 u123 123),(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1271 121),(R u101 Z2304 101),Z3610⟩,⟨Z522,(R u79 Z1582 79),(R (R Z2460 u44 44) u64 64),Z3875⟩,⟨Z795,(R u37 Z1876 37),(R u57 Z2927 57),(R Z4012 u60 60)⟩,⟨(R u85 Z1062 85),(R (R Z2058 u100 100) u120 120),Z3318,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u57 Z2067 57),Z3325⟩,⟨(R (R Z297 u69 69) u78 78),(R Z1309 u28 28),Z2329,Z3652⟩,⟨(R u79 Z539 79),(R u79 Z1587 79),Z2474,Z3880⟩,⟨(R u79 Z812 79),(R u101 Z1889 101),(R u121 Z2941 121),Z4017⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4156 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R (R Z2143 u44 44) u58 58),Z3432⟩,⟨Z404,(R (R Z1365 u28 28) u59 59),Z2356,Z3713⟩,⟨Z565,Z1648,(R (R u51 Z2617 51) u52 52),Z3909⟩,⟨Z894,(R u37 Z1911 37),(R u121 Z3143 121),Z4037⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),Z2203,Z3508⟩,⟨(R u14 Z470 14),(R u85 Z1487 85),Z2390,Z3762⟩,⟨(R Z615 u92 92),(R u101 (R u65 Z1704 65) 101),(R u56 Z2767 56),Z3931⟩,⟨Z944,(R u37 Z1971 37),Z3211,Z4060⟩⟩,⟨⟨Z158,Z1225,(R Z2270 u100 100),Z3566⟩,⟨Z505,Z1541,Z2425,Z3830⟩,⟨(R u79 Z760 79),Z1809,(R (R Z2855 u115 115) u120 120),Z3992⟩,⟨(R (R Z1011 u28 28) u52 52),(R u56 Z2019 56),Z3294,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u57 Z2080 57),Z3333⟩,⟨Z332,(R Z1313 u58 58),(R u14 Z2336 14),Z3658⟩,⟨(R u79 Z544 79),Z1592,Z2485,Z3884⟩,⟨Z823,(R u101 Z1894 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4021⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4160,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R Z2164 u122 122),Z3437⟩,⟨(R u65 Z434 65),Z1384,Z2367,Z3719⟩,⟨(R Z587 u44 44),(R Z1655 u92 92),(R u116 (R u114 Z2688 114) 116),Z3916⟩,⟨Z920,(R u101 Z1934 101),Z3178,Z4044⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R Z2221 u123 123),Z3514⟩,⟨Z474,(R u14 Z1506 14),Z2409,Z3786⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1737 u50 50),(R u114 Z2797 114),Z3938⟩,⟨(R u51 Z956 51),(R u101 Z1985 101),(R (R Z3234 u59 59) u64 64),(R Z4065 u32 32)⟩⟩,⟨⟨Z172,(R u57 Z1239 57),Z2276,Z3572⟩,⟨(R Z510 u78 78),(R Z1551 u78 78),Z2429,Z3835⟩,⟨(R u79 Z774 79),(R u36 Z1822 36),(R u56 (R Z2882 u52 52) 56),Z3998⟩,⟨(R u116 Z1025 116),(R u56 Z2025 56),Z3302,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4130 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),(R u121 Z2102 121),Z3341⟩,⟨(R u79 Z344 79),(R (R Z1337 u92 92) u122 122),(R u14 Z2342 14),Z3665⟩,⟨Z548,(R u79 Z1598 79),(R u116 (R u114 Z2568 114) 116),Z3898⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),(R u57 Z3106 57),Z4028⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4167,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),(R Z2169 u122 122),Z3451⟩,⟨(R u65 Z450 65),(R (R Z1392 u92 92) u123 123),(R Z2378 u78 78),Z3735⟩,⟨(R (R Z591 u28 28) u44 44),Z1659,(R u37 (R u21 Z2716 21) 37),Z3922⟩,⟨(R u114 Z925 114),(R u101 Z1939 101),(R (R Z3184 u58 58) u64 64),Z4049⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1195 56),Z2253,Z3521⟩,⟨(R u14 Z478 14),Z1518,Z2414,Z3792⟩,⟨(R u14 Z683 14),Z1765,(R u56 (R u51 Z2812 51) 56),Z3983⟩,⟨Z970,(R u101 Z1995 101),Z3247,(R Z4070 u32 32)⟩⟩,⟨⟨Z179,(R u57 Z1251 57),(R u37 Z2291 37),Z3578⟩,⟨Z516,(R (R Z1574 u15 15) u32 32),(R Z2457 u44 44),Z3868⟩,⟨(R u14 Z788 14),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2924 57),Z4007⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2031 56),(R Z3311 u120 120),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4136,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),Z3399⟩,⟨Z378,Z1341,Z2346,Z3707⟩,⟨(R u79 Z555 79),Z1641,(R (R u114 Z2592 114) u122 122),(R Z3903 u32 32)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),(R u57 Z3118 57),Z4033⟩⟩,⟨⟨Z88,(R u85 Z1159 85),(R (R Z2193 u44 44) u59 59),Z3488⟩,⟨Z463,(R u21 Z1467 21),Z2383,Z3758⟩,⟨Z604,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3926⟩,⟨Z936,Z1958,(R Z3206 u122 122),Z4054⟩⟩,⟨⟨(R u36 Z150 36),Z1213,Z2261,Z3545⟩,⟨Z495,Z1530,(R u79 Z2418 79),Z3826⟩,⟨(R u14 Z693 14),(R u36 Z1774 36),(R u51 Z2823 51),(R Z3987 u32 32)⟩,⟨(R Z988 u115 115),(R u101 Z2000 101),(R Z3262 u123 123),(R Z4077 u32 32)⟩⟩,⟨⟨(R Z192 u100 100),(R u121 Z1274 121),(R u101 Z2311 101),Z3620⟩,⟨Z528,Z1583,(R (R Z2461 u44 44) u64 64),Z3876⟩,⟨(R u79 Z808 79),(R u37 Z1879 37),(R u57 Z2928 57),Z4013⟩,⟨(R u85 Z1064 85),(R (R Z2060 u100 100) u120 120),Z3319,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4119,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u57 Z2070 57),Z3327⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1310 u28 28) u58 58),Z2332,Z3653⟩,⟨Z541,Z1588,Z2482,Z3881⟩,⟨(R u79 Z813 79),(R u101 Z1890 101),(R u121 Z2942 121),Z4018⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4157 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2152,Z3433⟩,⟨(R u1 Z411 1),(R (R Z1366 u28 28) u59 59),Z2358,Z3715⟩,⟨Z567,Z1652,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3912⟩,⟨Z897,(R u37 Z1912 37),(R u121 Z3144 121),Z4039⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1170 85),(R Z2217 u123 123),Z3509⟩,⟨(R u14 Z471 14),(R u85 Z1488 85),Z2394,Z3763⟩,⟨(R Z616 u92 92),Z1712,(R u56 Z2768 56),Z3934⟩,⟨(R u51 Z945 51),(R u37 Z1972 37),Z3231,(R Z4062 u60 60)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1230 u120 120),(R Z2271 u100 100),Z3568⟩,⟨(R Z506 u78 78),Z1544,(R u79 Z2426 79),Z3831⟩,⟨(R u79 Z771 79),(R (R Z1814 u100 100) u115 115),(R u56 Z2862 56),Z3995⟩,⟨(R (R Z1013 u28 28) u52 52),Z2020,Z3296,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u121 Z2093 121),Z3337⟩,⟨(R u79 Z334 79),(R (R Z1314 u28 28) u58 58),(R u14 Z2339 14),Z3660⟩,⟨(R u79 Z545 79),(R u79 Z1595 79),Z2486,Z3885⟩,⟨(R Z829 u78 78),(R u101 Z1895 101),(R u116 Z3095 116),Z4023⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R Z2166 u122 122),Z3439⟩,⟨(R u65 Z443 65),(R (R Z1389 u92 92) u123 123),Z2369,Z3721⟩,⟨(R (R Z588 u28 28) u44 44),Z1656,(R (R u116 (R (R Z2698 u100 100) u115 115) 116) u120 120),Z3917⟩,⟨(R u114 Z922 114),(R u101 Z1935 101),(R (R Z3179 u58 58) u64 64),Z4045⟩⟩,⟨⟨(R u65 Z126 65),Z1188,(R Z2222 u123 123),Z3515⟩,⟨Z475,Z1507,Z2411,Z3787⟩,⟨(R u79 Z660 79),(R u114 Z1755 114),(R Z2803 u120 120),Z3939⟩,⟨Z957,(R u101 Z1986 101),(R (R Z3236 u59 59) u64 64),(R Z4066 u32 32)⟩⟩,⟨⟨Z173,(R u57 Z1242 57),(R u37 Z2278 37),Z3574⟩,⟨(R Z511 u78 78),Z1553,Z2435,Z3854⟩,⟨(R u79 Z775 79),(R u36 Z1831 36),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3999⟩,⟨(R u116 Z1034 116),(R u56 (R u36 Z2028 36) 56),Z3303,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4131,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R u121 Z2106 121),Z3372⟩,⟨(R u79 Z346 79),(R (R Z1338 u92 92) u122 122),Z2343,Z3668⟩,⟨(R u79 Z550 79),(R u79 Z1599 79),(R u116 (R u114 Z2579 114) 116),Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),Z4029⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),Z2170,Z3452⟩,⟨Z459,(R Z1393 u123 123),(R Z2379 u78 78),Z3737⟩,⟨Z595,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3923⟩,⟨(R u114 Z927 114),(R u101 Z1940 101),Z3194,(R Z4050 u32 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1198 56),Z2255,Z3522⟩,⟨Z479,(R u14 Z1519 14),(R u79 Z2415 79),Z3816⟩,⟨(R u14 Z686 14),(R u36 Z1770 36),(R u56 (R u51 Z2813 51) 56),Z3984⟩,⟨Z979,(R u101 Z1996 101),(R Z3258 u123 123),(R Z4073 u32 32)⟩⟩,⟨⟨Z181,(R u121 Z1265 121),(R u37 Z2296 37),Z3579⟩,⟨Z520,(R (R Z1577 u15 15) u32 32),(R (R Z2458 u44 44) u64 64),Z3873⟩,⟨(R u14 Z790 14),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2925 57),Z4008⟩,⟨(R u85 Z1060 85),Z2046,(R Z3314 u120 120),(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4138 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),(R (R Z2140 u44 44) u58 58),Z3410⟩,⟨Z379,Z1358,(R u14 Z2347 14),Z3708⟩,⟨(R u79 Z556 79),Z1642,(R u51 Z2613 51),Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),(R u121 Z3132 121),Z4034⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),Z3491⟩,⟨(R u14 Z465 14),(R u85 Z1475 85),Z2385,Z3759⟩,⟨(R Z612 u92 92),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3927⟩,⟨Z941,(R u37 Z1960 37),(R Z3207 u122 122),Z4055⟩⟩,⟨⟨(R u36 Z151 36),Z1216,Z2262,Z3547⟩,⟨Z499,Z1533,Z2420,Z3827⟩,⟨(R u14 Z694 14),(R u51 (R u36 Z1775 36) 51),(R u51 Z2824 51),(R Z3988 u32 32)⟩,⟨Z989,Z2011,(R Z3263 u123 123),(R Z4078 u32 32)⟩⟩,⟨⟨(R Z193 u100 100),(R u121 Z1277 121),(R u101 Z2317 101),Z3632⟩,⟨Z532,Z1584,Z2463,Z3877⟩,⟨(R u79 Z809 79),(R u37 Z1880 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4014⟩,⟨(R u85 Z1065 85),(R (R Z2062 u100 100) u120 120),Z3321,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4121 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),Z3328⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1311 u28 28) u58 58),(R u14 Z2333 14),Z3654⟩,⟨Z542,(R u79 Z1589 79),Z2483,Z3882⟩,⟨Z820,(R u101 Z1891 101),(R u121 Z2943 121),(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z61,Z4158,Z61,Z61⟩,(R u21 Z1130 21),Z2154,Z3434⟩,⟨(R u1 Z417 1),(R Z1367 u59 59),Z2361,Z3716⟩,⟨Z576,(R Z1653 u92 92),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3913⟩,⟨(R Z906 u50 50),(R u101 Z1932 101),Z3155,Z4040⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R Z2219 u123 123),Z3510⟩,⟨(R u14 Z472 14),(R u85 Z1490 85),Z2399,Z3764⟩,⟨(R Z617 u92 92),(R u36 Z1723 36),(R Z2778 u50 50),Z3935⟩,⟨(R u51 Z946 51),(R u37 Z1974 37),(R (R Z3232 u59 59) u64 64),Z4063⟩⟩,⟨⟨(R u36 Z160 36),(R Z1231 u120 120),(R Z2273 u100 100),Z3569⟩,⟨(R Z507 u78 78),(R Z1547 u78 78),(R u79 Z2427 79),Z3832⟩,⟨(R u79 Z772 79),(R (R Z1815 u100 100) u115 115),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3996⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z2022 36),Z3297,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),(R u121 Z2096 121),Z3338⟩,⟨(R u79 Z335 79),Z1331,Z2340,Z3661⟩,⟨Z546,(R u79 Z1596 79),Z2487,Z3886⟩,⟨Z830,(R u101 Z1896 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4024⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4165 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R Z2167 u122 122),Z3445⟩,⟨(R u65 Z447 65),(R (R Z1390 u92 92) u123 123),Z2372,Z3722⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1657 u92 92),Z2700,Z3920⟩,⟨Z923,(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1189 56),Z2250,Z3517⟩,⟨(R u14 Z476 14),(R u14 Z1510 14),(R u79 Z2412 79),Z3789⟩,⟨(R (R Z669 u69 69) u78 78),(R u114 Z1758 114),Z2806,Z3981⟩,⟨Z967,(R u101 Z1987 101),(R Z3237 u59 59),(R Z4068 u32 32)⟩⟩,⟨⟨Z175,(R u57 Z1245 57),(R u37 Z2285 37),Z3575⟩,⟨Z512,Z1566,Z2439,Z3861⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4000⟩,⟨(R Z1036 u92 92),(R u36 Z2029 36),Z3306,Z4093⟩⟩⟩,⟨⟨⟨⟨Z35,Z4132,Z35,Z35⟩,(R u85 Z1104 85),Z2112,Z3375⟩,⟨Z353,(R Z1339 u122 122),(R u14 Z2344 14),Z3670⟩,⟨(R u79 Z551 79),Z1634,(R u116 (R u114 Z2580 114) 116),Z3900⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R u57 Z3112 57),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),Z2188,Z3454⟩,⟨(R u14 Z460 14),(R u21 Z1449 21),(R Z2381 u78 78),Z3752⟩,⟨Z598,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3924⟩,⟨(R u114 Z929 114),(R u101 Z1941 101),Z3200,Z4051⟩⟩,⟨⟨Z141,(R u56 Z1201 56),Z2256,Z3524⟩,⟨Z488,(R u14 Z1520 14),Z2416,Z3817⟩,⟨(R u14 Z687 14),(R u51 (R u36 Z1771 36) 51),(R u56 Z2814 56),Z3985⟩,⟨(R Z984 u115 115),(R u101 Z1997 101),(R Z3259 u123 123),(R Z4074 u32 32)⟩⟩,⟨⟨Z184,(R u121 Z1268 121),Z2299,Z3608⟩,⟨Z521,Z1580,(R Z2459 u64 64),Z3874⟩,⟨(R u14 Z792 14),(R u37 Z1875 37),(R u57 Z2926 57),(R Z4011 u60 60)⟩,⟨(R u85 Z1061 85),Z2052,Z3317,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4139,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),(R (R Z2141 u44 44) u58 58),Z3424⟩,⟨Z400,(R (R Z1363 u28 28) u59 59),(R u14 Z2348 14),Z3710⟩,⟨(R u79 Z557 79),Z1646,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3907⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1909 37),(R u121 Z3137 121),(R Z4035 u32 32)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),Z3495⟩,⟨(R u14 Z466 14),(R u85 Z1481 85),Z2387,Z3760⟩,⟨Z613,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3929⟩,⟨Z942,(R u37 Z1969 37),(R Z3209 u122 122),Z4056⟩⟩,⟨⟨(R u36 Z156 36),Z1219,Z2265,Z3563⟩,⟨Z500,Z1537,(R u79 Z2421 79),Z3828⟩,⟨(R u14 Z697 14),(R u51 Z1782 51),Z2826,Z3990⟩,⟨Z990,(R u36 Z2016 36),Z3291,Z4081⟩⟩,⟨⟨(R Z270 u5 5),Z1282,(R u101 Z2320 101),Z3635⟩,⟨(R Z534 u15 15),(R u79 Z1585 79),Z2467,Z3878⟩,⟨(R u79 Z810 79),(R u37 Z1885 37),(R u121 Z2939 121),Z4015⟩,⟨(R u85 Z1066 85),(R (R Z2063 u100 100) u120 120),Z3322,Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
