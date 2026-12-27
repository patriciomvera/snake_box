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
private def s2611072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214362166) (lf 57349) (lf 57349)) (lf 1333091880732508168) (lf 663631) (lf 1153060609606910172)) (node (lf 84122371432581) (lf 97318524493969) (lf 136904298930389) (lf 3309861)) (node (lf 30238247673875) (lf 68723570810925) (lf 15101321431) (lf 3408215)) (node (lf 999887088542466190) (lf 117661100425350) (lf 8389500973) (lf 138548129792016))) (node (node (node (lf 2483101701) (lf 876611) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 5704933395) (lf 1153061709118554302)) (node (lf 11745222791) (lf 33538661720085) (lf 14698569883) (lf 3326251)) (node (lf 118207768879239) (lf 69823216672815) (lf 12986944728738600452128) (lf 3539297)) (node (lf 15100813457) (lf 1695949) (lf 140203773255855) (lf 139648178307096))) (node (node (node (lf 1105927) (lf 139652204838996) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 1531274456545656852) (lf 3252619)) (node (lf 10403094675) (lf 1396146124410372118) (lf 6241820749) (lf 3350935)) (node (lf 119307280507029) (lf 175926021586976) (lf 9445746397716005191840) (lf 3506545)) (node (lf 10773132748219717271556) (lf 7315497029) (lf 1666398938913718322) (lf 1925155))) (node (node (node (lf 13356032135) (lf 17046683755) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 1540282755446259734) (lf 3211543)) (node (lf 46732801155093) (lf 12685107379) (lf 1826911) (lf 3539273)) (node (lf 6241394709) (lf 14295867589) (lf 196819158614054) (lf 3383707)) (node (lf 2751782919) (lf 6375989319) (lf 17114833147) (lf 11275165736)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 11879653541) (lf 6510223437) (lf 1153060608667254972)) (node (lf 756683911430455428) (lf 3691421747) (lf 1117015867454570708) (lf 3309863)) (node (lf 47832447000599) (lf 139100905971885) (lf 140202699612375) (lf 3539287)) (node (lf 999903581216882830) (lf 180325276237892) (lf 16980484269) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 2031683) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 14698586323) (lf 141304359002361)) (node (lf 82209907429036952849055752) (lf 1387137825643986964) (lf 68725987057755) (lf 3391797)) (node (lf 118209782145171) (lf 17114325179) (lf 123710025179345) (lf 3457383)) (node (lf 303139) (lf 1695939) (lf 7315529777) (lf 12080930868))) (node (node (node (lf 1543626759) (lf 16644751446) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 119311307415701) (lf 3350935)) (node (lf 14161240211) (lf 105015642742935) (lf 123709890978005) (lf 3473729)) (node (lf 720660063086346376) (lf 581699) (lf 1859683) (lf 3252619)) (node (lf 11611218085) (lf 14832771277) (lf 1859795) (lf 2031779))) (node (node (node (lf 1677795335) (lf 139654889193596) (lf 1677795335) (lf 1677795335)) (lf 16040452239) (lf 118211661586583) (lf 3424537)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 69825498701911) (lf 3260747)) (node (lf 10478020867438598586380) (lf 954875284410613892) (lf 2031784) (lf 3506559)) (node (lf 100617059377319) (lf 100949364644900102929432590) (lf 17114816699) (lf 139649252048936)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 6510223377) (lf 1720444884832075870)) (node (lf 112711552868493) (lf 3691405331) (lf 1117015867454554264) (lf 3457321)) (node (lf 10256777044238822162438) (lf 138551150149804) (lf 14967038159) (lf 3277151)) (node (lf 270353) (lf 180325276237832) (lf 1957999) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 8043744303020015894674) (lf 141304291885304)) (node (lf 7674638256168252850316) (lf 103366241173652) (lf 8389369947) (lf 3522869)) (node (lf 118209782145159) (lf 17114325167) (lf 141302345474265) (lf 3309933)) (node (lf 1351843) (lf 1925339) (lf 202317522141232) (lf 1335363))) (node (node (node (lf 9597689991) (lf 15772418144) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 990909030104334484) (lf 3547567)) (node (lf 29138736029715) (lf 104465886920854) (lf 139103322218709) (lf 3178821)) (node (lf 972865490711134344) (lf 1630403) (lf 1941669) (lf 3375485)) (node (lf 12148121765) (lf 13758931085) (lf 17249018073) (lf 17046986878))) (node (node (lf 2751537157) (lf 401455) (lf 999917878962077846) (lf 3277083)) (node (lf 99516071190661) (lf 8389107771) (lf 12913153249393756520526) (lf 3457359)) (node (lf 12819112087) (lf 712775) (lf 876643) (lf 92368640737296)) (node (lf 819750800968704162) (lf 14027448463) (lf 1711436586065690716) (lf 116560312827956)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 114912791199888) (lf 14093884496544365527102)) (node (lf 9731956871) (lf 12550856883) (lf 8255168603) (lf 3195179)) (node (lf 10268893319) (lf 4228309039) (lf 1843297) (lf 3440993)) (node (lf 6509830169) (lf 876621) (lf 8523735119) (lf 10201423896))) (node (node (node (lf 11074183301) (lf 14227955796) (lf 11074183301) (lf 11074183301)) (lf 90673421238059478307602444) (lf 12544200348022960848916) (lf 3162371)) (node (lf 1543675923) (lf 1499191) (lf 68725987057741) (lf 3473719)) (node (lf 1261025489527685140) (lf 4094042145) (lf 141302345441489) (lf 3408241)) (node (lf 1351717) (lf 6241787981) (lf 1007667) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 2031723) (lf 11208351879) (lf 11208351879)) (lf 91277957943850287122137102) (lf 52232641372183) (lf 3293453)) (node (lf 1677893637) (lf 4228341811) (lf 1135030266232520916) (lf 3408201)) (node (lf 14698111123) (lf 5704884293) (lf 7449665575) (lf 3473789)) (node (lf 30239724216359) (lf 1695823) (lf 8389615707) (lf 13087604776))) (node (node (lf 79790579942186610048679940) (lf 3288670225) (lf 119311441764505) (lf 3490077)) (node (lf 810731505810817156) (lf 8389107765) (lf 140202833862875) (lf 3473749)) (node (lf 12819030159) (lf 5839052807) (lf 1925347) (lf 117657408552976)) (node (lf 26940786663461) (lf 16040845519) (lf 141304224768189) (lf 15772057652))))) (node (node (node (node (node (lf 155653) (lf 13087719478) (lf 155653) (lf 155653)) (lf 1333091880732491784) (lf 6510223439) (lf 1153060609606910140)) (node (lf 92918464454789) (lf 97318390276241) (lf 123709622493337) (lf 3326245)) (node (lf 47830433718291) (lf 8389107765) (lf 140202833862863) (lf 3424599)) (node (lf 999903581619568790) (lf 5436399685) (lf 7315497005) (lf 139647641436176))) (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 6107619411) (lf 1153061709118423230)) (node (lf 13892706439) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 3391789)) (node (lf 118209782161559) (lf 11732696719070832541742) (lf 1585320401457250336) (lf 3359079)) (node (lf 123705863905425) (lf 1679555) (lf 131407344681134) (lf 11274616867))) (node (node (node (lf 1543577607) (lf 123159664394326) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 117112149942421) (lf 3260675)) (node (lf 12013723795) (lf 1396149973036613654) (lf 8389369941) (lf 3375425)) (node (lf 88520954929289) (lf 175925887369248) (lf 9445746397716005126304) (lf 3539313)) (node (lf 10773132750418740527108) (lf 7315628109) (lf 2056419) (lf 1335403))) (node (node (node (lf 7305658333200028598407) (lf 17047576702) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 12617996332616565440534) (lf 3277079)) (node (lf 3556941829) (lf 12819325083) (lf 53332690034775) (lf 3162443)) (node (lf 6241624097) (lf 117111747289221) (lf 196819963920422) (lf 3408255)) (node (lf 3691372583) (lf 5302181903) (lf 16980599003) (lf 15771959336)))) (node (node (node (node (lf 1335429) (lf 12214689846) (lf 1335429) (lf 1335429)) (lf 11342749833) (lf 794705) (lf 2089087)) (node (lf 1155085) (lf 3959857203) (lf 1008925627905638552) (lf 3375401)) (node (lf 47832446984211) (lf 103916332548268) (lf 14967070935) (lf 3178845)) (node (lf 1318945) (lf 1477224662940811272) (lf 15906480301) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 2031811) (lf 9463472261) (lf 9463472261)) (lf 3288702989) (lf 14295916691) (lf 141304359002337)) (node (lf 6493974569610265067656) (lf 1387141674136010772) (lf 6510321755) (lf 3424565)) (node (lf 12282159239) (lf 12819292335) (lf 141302345490649) (lf 3506535)) (node (lf 319523) (lf 1794255) (lf 202317522370640) (lf 12214255651))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 990910679573217476) (lf 3416479)) (node (lf 7748434236364146507923) (lf 104465887019174) (lf 139103322218715) (lf 3506497)) (node (lf 7969714099905612644488) (lf 680003) (lf 1859781) (lf 3449251)) (node (lf 99517145063557) (lf 15906513101) (lf 1859763) (lf 16912449571))) (node (node (lf 2751537159) (lf 1450033) (lf 999917878962176198) (lf 3473689)) (node (lf 99516071190675) (lf 1548349) (lf 69825498701903) (lf 3293515)) (node (lf 10478164982626674442252) (lf 1630279) (lf 1925227) (lf 3539327)) (node (lf 96218610196615) (lf 14027448519) (lf 16846119099) (lf 100067638165556)))) (node (node (node (node (lf 1597575) (lf 139650191573046) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 123709085573265) (lf 1720444884832075838)) (node (lf 112711552835717) (lf 12282405043) (lf 1794139) (lf 3506473)) (node (lf 10268893331) (lf 1564735) (lf 17114587351) (lf 3318163)) (node (lf 6509830161) (lf 180325276221448) (lf 1040495) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (lf 7315234853) (lf 1744981) (lf 141304291885280)) (node (lf 7674638256168252850312) (lf 99517749035156) (lf 53332555767885) (lf 3359031)) (node (lf 1253401) (lf 1144019321196298414) (lf 123709890961569) (lf 3342701)) (node (lf 1368227) (lf 1053962173398220994) (lf 202317387923504) (lf 1597603))) (node (node (node (lf 10134560903) (lf 16644833376) (lf 10134560903) (lf 10134560903)) (lf 3154436111) (lf 990910679573102740) (lf 3383707)) (node (lf 46730922074131) (lf 855784546461073558) (lf 139103322218701) (lf 3227973)) (node (lf 972865490711117960) (lf 1728707) (lf 1613989) (lf 3391869)) (node (lf 11611185285) (lf 15906611405) (lf 17181909208) (lf 98967321215016))) (node (node (lf 1677860873) (lf 3288703017) (lf 999917328870719638) (lf 3293467)) (node (lf 117108257235077) (lf 68723570860085) (lf 12913288357932669026382) (lf 3375445)) (node (lf 14966841505) (lf 5839052807) (lf 1007723) (lf 100065222246416)) (node (lf 783718705347707014) (lf 14966972615) (lf 1711436586065690684) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 1728595) (lf 141304358985919)) (node (lf 113809185431687) (lf 12282388627) (lf 8255135771) (lf 3244331)) (node (lf 12282175639) (lf 8523341879) (lf 53332690051153) (lf 3473761)) (node (lf 6509830161) (lf 876623) (lf 8523735087) (lf 15771828248))) (node (node (node (lf 13221666949) (lf 15772319828) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 1531274456545771540) (lf 3187075)) (node (lf 1812127763) (lf 34638307581975) (lf 6510321741) (lf 3506487)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 123709622460577) (lf 3441009)) (node (lf 29140078370853) (lf 7315529805) (lf 811091) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 2031851) (lf 13355835527) (lf 13355835527)) (lf 12819243183) (lf 1540282755446358086) (lf 3457297)) (node (lf 3556974613) (lf 4228341787) (lf 1135030266232520908) (lf 3424585)) (node (lf 14698373275) (lf 5167947781) (lf 196819964149830) (lf 3506557)) (node (lf 3154452519) (lf 5436465223) (lf 8389615675) (lf 116559507521576))) (node (node (lf 84122371432583) (lf 401449) (lf 136904298930391) (lf 3522845)) (node (lf 954846693886673028) (lf 499757) (lf 15101321435) (lf 3490133)) (node (lf 14966513807) (lf 118211393151111) (lf 2056427) (lf 123154966773776)) (node (lf 10920688686960707141640) (lf 16040714383) (lf 141304224653533) (lf 16644472884))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879653543) (lf 6510223437) (lf 1153060609606779068)) (node (lf 92919001325701) (lf 97318457409704) (lf 136903762026649) (lf 3211559)) (node (lf 30238247673863) (lf 8389107757) (lf 15101321423) (lf 3473751)) (node (lf 999903581619568782) (lf 4765294601) (lf 13429788191944845393964) (lf 10200834072))) (node (node (node (lf 2483134469) (lf 1597547) (lf 2483134469) (lf 2483134469)) (lf 1417261) (lf 5839151123) (lf 1153061708313116862)) (node (lf 927837190414786694) (lf 1387141674136125476) (lf 1810525) (lf 3457327)) (node (lf 12282159251) (lf 12819325111) (lf 1585320401323032608) (lf 3408231)) (node (lf 123156108083344) (lf 1794253) (lf 7449976913) (lf 11275624488))) (node (node (node (lf 2617319431) (lf 14362173526) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 121510599237829) (lf 3293443)) (node (lf 14161207443) (lf 11437260579116744491030) (lf 8389369933) (lf 3408193)) (node (lf 119307280507017) (lf 1597507) (lf 9445746397715736690848) (lf 3359091)) (node (lf 99517413531813) (lf 7315496973) (lf 2056403) (lf 1925283))) (node (node (node (lf 1122313) (lf 16913465468) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 122610110881991) (lf 3375385)) (node (lf 5704425477) (lf 16845889723) (lf 69825498701915) (lf 3195211)) (node (lf 6241296397) (lf 13758931077) (lf 1612349146315407398) (lf 3441023)) (node (lf 3691307015) (lf 7449862223) (lf 16980598971) (lf 16644374568)))) (node (node (node (node (lf 1597573) (lf 15772074038) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 6510223377) (lf 69827243532351)) (node (lf 9887797121270329483268) (lf 3557187603) (lf 1117012018962530456) (lf 3408169)) (node (lf 47832446984199) (lf 138551150198964) (lf 17114587355) (lf 3277149)) (node (lf 270361) (lf 1477224662940811272) (lf 139104127393965) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 14698602707) (lf 141304358969569)) (node (lf 7674566190327676371080) (lf 103915996881045) (lf 68725718605909) (lf 3473717)) (node (lf 14429642887) (lf 140200551833775) (lf 141302345490593) (lf 3539303)) (node (lf 417827) (lf 1925327) (lf 202317522370608) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 139652339056726) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 990910679573217428) (lf 3449251)) (node (lf 1220629) (lf 104465887019158) (lf 139103053766869) (lf 3522881)) (node (lf 972865490711134356) (lf 811075) (lf 15235326117) (lf 3187075)) (node (lf 12148088997) (lf 14027432077) (lf 1728691) (lf 16912769148))) (node (node (lf 22541666164741) (lf 3288719401) (lf 999917878962176150) (lf 3490073)) (node (lf 117108257235091) (lf 4094124085) (lf 69825364451415) (lf 3342667)) (node (lf 10478164998020239933460) (lf 5839118407) (lf 893035) (lf 83572547584016)) (node (lf 100616656707719) (lf 14966989007) (lf 9372081034554964132026) (lf 12080144436)))) (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 123709085556881) (lf 1720444884831944766)) (node (lf 112161729912964) (lf 12550840499) (lf 6376104027) (lf 3522857)) (node (lf 100615582834835) (lf 4228341815) (lf 17114587343) (lf 3375457)) (node (lf 794657) (lf 647245) (lf 909391) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 51132995510293) (lf 141304291852512)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 68725987057749) (lf 3408183)) (node (lf 13745439023113) (lf 4228358193) (lf 141302345474257) (lf 3285391)) (node (lf 1466531) (lf 1679437) (lf 1007715) (lf 14227767331))) (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 1761367) (lf 3178761)) (node (lf 3556941843) (lf 1531963) (lf 139103053717709) (lf 3293509)) (node (lf 1269787) (lf 1859779) (lf 129757540286628) (lf 3416479)) (node (lf 12148056197) (lf 15906480269) (lf 2056315) (lf 100066832859176))) (node (node (lf 2751602697) (lf 3288703017) (lf 123709622509781) (lf 3391773)) (node (lf 117110136316053) (lf 4094074925) (lf 12913288357382577635406) (lf 3391829)) (node (lf 10403111055) (lf 581639) (lf 1941739) (lf 9664225296)) (node (lf 819750800901554310) (lf 16040714439) (lf 1711436586065559612) (lf 123157382692916)))) (node (node (node (node (lf 872488965) (lf 15033172035) (lf 872488965) (lf 872488965)) (lf 1925295) (lf 5839167571) (lf 141304358756543)) (node (lf 11745239183) (lf 6863008549520194945170) (lf 14967087323) (lf 3260715)) (node (lf 14429659287) (lf 8523341871) (lf 1585320401457348688) (lf 3490145)) (node (lf 10805780625) (lf 876635) (lf 8523735119) (lf 16644243480))) (node (node (node (lf 13221798021) (lf 16644735060) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 1531270608053633044) (lf 3195139)) (node (lf 5570224147) (lf 1396149973036711974) (lf 8389402717) (lf 3522871)) (node (lf 1261025489527685128) (lf 175926021685280) (lf 9445746397716005191888) (lf 3457393)) (node (lf 29139809902597) (lf 5436448781) (lf 811059) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 16912449643) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 1540282755446358038) (lf 3490065)) (node (lf 5704458261) (lf 8254873627) (lf 1135028616763703500) (lf 3457353)) (node (lf 119859250946194) (lf 5704818693) (lf 196819964149798) (lf 3539325)) (node (lf 30239321546759) (lf 6376005711) (lf 8523833435) (lf 117659019165736))) (node (node (lf 92918464454791) (lf 3288670225) (lf 123709622509721) (lf 3178789)) (node (lf 954862087049461892) (lf 8389107757) (lf 123710025162959) (lf 3539285)) (node (lf 14966841495) (lf 117661570228418) (lf 1941613) (lf 15771762704)) (node (lf 1333091880732508196) (lf 1712209) (lf 141304224653501) (lf 138550545711156))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 11342766217) (lf 663629) (lf 1139548160517701820)) (node (lf 92919001391241) (lf 1466419) (lf 136904298930329) (lf 3227943)) (node (lf 47830433718279) (lf 139100906021045) (lf 17114603743) (lf 3490135)) (node (lf 999903581619536014) (lf 5436383241) (lf 16980484301) (lf 10939990040))) (node (node (node (lf 2483200005) (lf 1925315) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 14430150867) (lf 1148555359906676926)) (node (lf 82209907429036952849072136) (lf 1387141674136125460) (lf 53332555817045) (lf 3375413)) (node (lf 14429642899) (lf 140200551866551) (lf 123710025212121) (lf 3424615)) (node (lf 1335331) (lf 1925325) (lf 7449976881) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 15772336214) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 121510599237781) (lf 3326211)) (node (lf 12013756563) (lf 100617327796375) (lf 105181121531399715726983244) (lf 3440961)) (node (lf 88520954912905) (lf 565315) (lf 9445746396616225063072) (lf 3391859)) (node (lf 95119098552453) (lf 14027432133) (lf 2056371) (lf 2031651))) (node (node (node (lf 1140924423) (lf 17047683198) (lf 1140924423) (lf 1140924423)) (lf 16040583343) (lf 119311441649815) (lf 3408153)) (node (lf 5704687637) (lf 12550824091) (lf 53332690001999) (lf 3244363)) (node (lf 6241624085) (lf 14295801989) (lf 2039977) (lf 3473791)) (node (lf 88858040197222780681601030) (lf 7449731087) (lf 17114816731) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 16644489270) (lf 1204359) (lf 1204359)) (lf 385069) (lf 663569) (lf 69826438225983)) (node (lf 95117487743109) (lf 3959873587) (lf 1117015867454570648) (lf 3424553)) (node (lf 10256632912558071889926) (lf 138551150198956) (lf 140202699579599) (lf 3211615)) (node (lf 6509830169) (lf 180324605132808) (lf 1135037413930401964) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 14430134419) (lf 141304224751841)) (node (lf 7674638247921714299016) (lf 103366241173668) (lf 6241869909) (lf 3506485)) (node (lf 14429905047) (lf 17114325175) (lf 123709890961617) (lf 3178861)) (node (lf 811043) (lf 1794243) (lf 1657385143260282928) (lf 1597475))) (node (node (node (lf 4765048839) (lf 15033262176) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 972894631594852500) (lf 3514795)) (node (lf 1677893651) (lf 100617260679318) (lf 123709890928845) (lf 3547567)) (node (lf 972861642219094152) (lf 1614019) (lf 1941701) (lf 3219847)) (node (lf 11342749829) (lf 14832738501) (lf 137454121795762) (lf 17046683683))) (node (node (lf 1677795333) (lf 3288719401) (lf 972895731106496662) (lf 3522841)) (node (lf 117110136283283) (lf 499771) (lf 69825364418639) (lf 3359055)) (node (lf 10478164998020239884300) (lf 647239) (lf 909419) (lf 9663963152)) (node (lf 100617059360903) (lf 16040730831) (lf 2072701) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 123159329751244) (lf 1720444884026638398)) (node (lf 1171471) (lf 12148170899) (lf 6376087635) (lf 3162411)) (node (lf 118207768879251) (lf 8523341883) (lf 9371954918371161194702) (lf 3408225)) (node (lf 2214797329) (lf 745549) (lf 909359) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 7315234829) (lf 1531274456545771588) (lf 141304157634784)) (node (lf 1204243) (lf 103366241058964) (lf 6510321749) (lf 3424567)) (node (lf 18143619768329) (lf 4228358177) (lf 141302345474209) (lf 3375473)) (node (lf 1859747) (lf 5436448837) (lf 1007699) (lf 14228414548))) (node (node (node (lf 13355786375) (lf 139653010145376) (lf 13355786375) (lf 13355786375)) (lf 4228243471) (lf 52232641470535) (lf 3211529)) (node (lf 5704425491) (lf 4228358203) (lf 1008927827197329612) (lf 3375433)) (node (lf 1270064576834265106) (lf 1613893) (lf 7449894951) (lf 3441021)) (node (lf 1368103) (lf 8707854109071898083468) (lf 8523849851) (lf 11274838056))) (node (node (lf 2751668233) (lf 401453) (lf 136903762043093) (lf 3440925)) (node (lf 117110136283269) (lf 499765) (lf 123710025195735) (lf 3424597)) (node (lf 12819062935) (lf 5839118407) (lf 1958123) (lf 116557896908816)) (node (lf 1384489) (lf 13893165199) (lf 1711436585126035516) (lf 12080472116)))) (node (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (lf 1532067) (lf 6107603027) (lf 1153061709118554334)) (node (lf 13892722831) (lf 1482805) (lf 14832853147) (lf 3309867)) (node (lf 100615582834823) (lf 69823216705591) (lf 1585320401457348640) (lf 3514795)) (node (lf 15100813465) (lf 12175328519692063703106) (lf 8523735087) (lf 138548666662936))) (node (node (node (lf 7231862348606289805445) (lf 138552693194836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 12544200348022960848916) (lf 3227907)) (node (lf 10134659219) (lf 1396149973036711958) (lf 68725718556749) (lf 3277119)) (node (lf 1261025489527668744) (lf 1441185969645944864) (lf 8302034753247350751392) (lf 3482023)) (node (lf 10773096719422698307588) (lf 6241755205) (lf 679987) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 16913358972) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 1540278906820018198) (lf 3522833)) (node (lf 46730922074117) (lf 12819341499) (lf 1135030266232471756) (lf 3490121)) (node (lf 4093911061) (lf 11953868503918561476612) (lf 1612349146315407398) (lf 3359103)) (node (lf 3691323431) (lf 7449747535) (lf 8523833403) (lf 123156577386536))) (node (node (lf 92919001325703) (lf 401425) (lf 136903762043033) (lf 3227941)) (node (lf 1237015) (lf 1024061) (lf 140202833862871) (lf 3359063)) (node (lf 855771900466610318) (lf 113263053914246) (lf 8389501005) (lf 16644177936)) (node (lf 1333088032240467976) (lf 6510223439) (lf 141304224522429) (lf 139650057355316))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x116a435c37108b5 0x1c62436c37709ce 0x21c6334886f8e96 0x1852439c2930599) (w 0x107422e48758bae 0x17c42db843690ef 0x21ee2db861490f3 0x199432986ff08c1)) (q (w 0x384153487d827a 0x11aa440c28910ff 0x1d8437f48838a1e 0x1aca443c6d7110b) (w 0x222e33288898ec2 0x1c5c446c7550ea5 0xc840ec82bc911f 0x19f434d81bf0422))) (q (q (w 0x18e431f863b0c82 0x42409c4891800a 0x22562c986129127 0xecc04a809b015d) (w 0x225e2e2861e8137 0xafa44cc8850cc9 0x1aec30a889b8b72 0x1c1c326864f0eca)) (q (w 0x16fc22e489d8e06 0x18042e2844c913f 0x228e2f086009143 0x11b2452c41d0875) (w 0x1d843af48a7823a 0x62455c7511153 0x1ce2456c1130232 0x16ac2f888af911a)))) (q (q (q (w 0x22ce06d82a69163 0x228a45ac5bf05ee 0x1ff43ff88b78c52 0x67c0a848b98ff6) (w 0x19d63aa86749177 0x1bca45ec0f50899 0x19da45fc6ff0ec2 0xa8c0b786ab0e96)) (q (w 0x230e3aa86c49183 0x1812462c74f0dc9 0x1d8438a48c78bc2 0x148c465c75f1193) (w 0x194c3a285c0919b 0x233e3a586aa8e8b 0x1c12468c51308d9 0x1ba2469c7290e7e))) (q (q (w 0x19c61cf86710e6a 0xb4246ac8890d4d 0xcbc16648d7865e 0x236e3aa86f491b3) (w 0x23643d048dd8e2e 0x232646486fe91bf 0x1c7c38e48e188b6 0x148c472c6cb11c7)) (q (w 0x1aa2474c33f11cf 0x238c29048eb9186 0x126c16e815691db 0x126e46f878c85bb) (w 0x237e32586a90551 0x19dc477c74b0ded 0x11b233bc16f087e 0x16dc30848f18a02))))) (q (q (q (q (w 0x107421c48f388b6 0x23d62f086028873 0x1b0a47bc31b0c29 0x18ac46348f98ec2) (w 0x23f63b0875091f7 0x1b0a087c661021d 0xd0415e86619112 0x95c12982bc91ff)) (q (w 0x240635982bc84a7 0xa8a481c2890551 0x3d43e942a38512 0x1d8439b49058fb6) (w 0x20f2484c723120f 0x180a485c7fb01ea 0x193c33c490d8b8e 0x20fc07a87fc8cf3))) (q (q (w 0x1ffc07a8840921f 0x244e3aa87389223 0x1baa48ac7150a45 0x8441cf869f0e26) (w 0x24660f682ce922f 0x246e07782970561 0xf8e1f183e711e5 0xf9e10886490d41)) (q (w 0x116a350c4270899 0x7b416848f390f6 0x247e1898340923b 0xac2453c513114d) (w 0x1d5435449218526 0x1f2441580189247 0x249638f86ae9057 0x10f415489278df6)))) (q (q (q (w 0x1be2495c2891253 0x2374292492d8e7e 0x24c60f482d0925f 0x1d7a193c3270445) (w 0x24bc22048f991f2 0x24d638f86fa9267 0x11c249bc5cd08dd 0x1d8439149398a02)) (q (w 0x24f62ee86149277 0x128a49fc5cd059d 0x16fc21e49418bc6 0x1a7e34f82109287) (w 0x15124a2c4d111f5 0x1d7a4a3c19f0a0e 0x23e444a4907920e 0x21ee43d845c9293))) (q (q (w 0x4743dd881b1159 0x253625e816e9297 0x22b640b87b71159 0x6cc0da82cf0f59) (w 0x47c08a8018929f 0xcf24a8c8331026 0x233c3ab49538cc2 0xc0c2fa82a7119f)) (q (w 0x17d24aac0db097a 0x25661558957919e 0xa9a4adc4bd0be9 0x64c290495d91d6) (w 0x25861b3844e92bf 0xaf24b1c31b0579 0x1d4a4b2c31b12a6 0x25a619e89679186)))))) (q (q (q (q (q (w 0x25ae35487550d19 0x25b6347874b0d8d 0x23ca4b7c5bf054d 0x193432787650e0e) (w 0x13a415e86b70d76 0xbfc1a148f38636 0x25ce3a5870292e3 0x25de22d89758eca)) (q (w 0x23cc2dc85bf11ee 0x1d2c36d48f389d2 0xe444bdc71912f3 0x187a4bfc52312fb) (w 0x1d2c35b49818bc2 0x18fa4c1c7650d6f 0x1434d89858e92 0x26261848222930f))) (q (q (w 0x1cec4c5c74b0d1d 0x263e2528450931b 0x1b9a183c3071311 0x26161cf8005130a) (w 0x189a4c4c8e30a45 0x1d4c2fa49918b8e 0x223c2fa49938c96 0x6224cbc525132b)) (q (w 0x1acc160499982ba 0xa24152499b8ca6 0x267e3a486e6933b 0x116a4d0c2930565) (w 0x1d5436c49a389d2 0x194c48049a58dea 0x23fe18d88fe9203 0x191a4d3c2890579)))) (q (q (q (w 0x90c11146478c92 0x21cc15982b1064a 0x238c28e46498526 0x1c7c38349a98ed2) (w 0x88a4d6c6bb1357 0xcdc43a49af8532 0x1d443b2851f0bea 0x1c0c329864d0e2a)) (q (w 0x175c20e845b0dfe 0xc6c4d346ff896a 0x12dc073843a8e07 0x26ce2eb85f49363) (w 0x14924dac40b0a45 0x239419e49b7911e 0x147a4ddc51f1373 0x237428f48e191c2))) (q (q (w 0x19343ab85f0937b 0x116a4dfc43b0dee 0x25a42fa49c1883a 0x2716475833c9387) (w 0x102c29249c7854e 0x26564ca851e9393 0x88a4e5c8c90a3d 0x259c2f949cd8bd2)) (q (w 0x274617c8343139f 0x17ca4e9c9ad0581 0x1c7c36f49d58b02 0xe444ebc6930dbf) (w 0x9ec20589d98402 0x27762d385f293b7 0x4fc337c6510cdd 0x2786477875693bf))))) (q (q (q (q (w 0x278e2fa85b70875 0x193432787570df6 0x12327c6ab0d5e 0x10ea31fc6410c7e) (w 0x1d5c2df864d0dee 0x190632785f5054e 0x17c2326c0e105f2 0xa4c15746ab8782)) (q (w 0x1a3e437868e8def 0x1af234ac6510d29 0x1bee15e86bd8ca2 0x1dc437c40b0721) (w 0x240e070890293cb 0x1ac24f3c18f1391 0x261c10846b18ca2 0x27a60e886f6930f))) (q (q (w 0xa9a4f5c97b0a49 0x27b62dc864f8c9e 0x193632682f901c2 0x102c1c449ef8fa6) (w 0x1a6e34d821093e3 0x189a4f9c5bd0579 0x17c24fac2bd0626 0x1bcc3a8843b0b6e)) (q (w 0x27e603b838e93ef 0x17da373c6e7073d 0x16dc2fa49fb92ce 0x192c37a8753086e) (w 0x1cf639f873c93fb 0x14942d989ff8e36 0x280e4bd83889403 0x281635487550ccd)))) (q (q (q (w 0x1b342d986510e85 0x281e01c82b08ca3 0xaa2504c2430561 0x1cfc36e4a0b81c2) (w 0xa72507c66b141b 0x283c09f40c7818e 0x284e4d2843c9423 0x1d7c4b185b911ed)) (q (w 0x1102329c6530d66 0x1d7e1ab864b0dea 0xd0250ac5890c0d 0x1cc3b84a178d8e) (w 0x28444374a1980ee 0x21c42924a1180ee 0x16e430a4a1b827e 0xb0c445813c943b))) (q (q (w 0x287e46d86669117 0x12510c4b3086d 0x10ea31cc63b0c72 0x1cfc348463b896e) (w 0x117a511c66b0d23 0x107408488931132 0x289e25b851e944b 0x117a514c18f0a3d)) (q (w 0x13a437f49d393a6 0x28ae14988d88dff 0x4e24e6c57b1399 0x10da516c43b143e) (w 0x1d2c3344a2f86ae 0x4e4518c6c70cd3 0x13a44e589a29467 0x28d62f086209397))))))) (q (q (q (q (q (q (w 0xd0c37ac8c30de9 0x28de037813e9187 0xb0251cc40b12fd 0x109c2364a3b8512) (w 0x28fe2df845e947b 0x29061a18a310279 0x290e2eb831b1385 0x269a522c32f0c4d)) (q (w 0x16e42fa495392a6 0x1aa43a98a47854e 0xbe44a9464b8c96 0x19b449282a68d53) (w 0x11844648522924b 0x283e507813c92a7 0x114a524c0af0349 0x3342284a4b86ce))) (q (q (w 0x13a43f44a4d854e 0xca43134a4f8fba 0x277e4ef872094a3 0x291a529c5b9054d) (w 0x254a523c75b0d5e 0x2040564a558816 0x29663b0868a94af 0x24bc4d846b38d66)) (q (w 0x61a497c41d096e 0x39c3274a5b87e6 0x62c0a6464f8606 0x27164e282a494bb) (w 0x297e2c083010be5 0x522530c8c90a39 0x23143874a6380ca 0x13d627a88c5873e)))) (q (q (q (w 0x292528c5e914a1 0x9fc19f40a584c2 0x1c7c365834294cb 0xd0a38ec5250e3a) (w 0x26b422f4a6784f2 0x90c18742c5858a 0x29a60ea82b2935b 0x29ae109821b061d)) (q (w 0xc42062c0c50861 0x16b2186c30d042e 0xa9a188c611120e 0x9ec10048d591aa) (w 0x8044eb838e94db 0x29c61f5853e94df 0xd0a4c6c98d0401 0x109c2274a339466))) (q (q (w 0xbfc0c6834294e7 0x193e261864e94eb 0xb3253bc18b0679 0x27842fa4a798236) (w 0x39c26188a513c3 0x288c09f4a7b8606 0x80253ec0770402 0x16d430c4a7f80ee)) (q (w 0x3142e746198ab6 0x15ec1d88579104e 0x2a062dd855a818b 0x130c4524a8388be) (w 0x174a543c0dd150b 0x103c1c84a8988f6 0x27864f0843a9517 0x2a3e2eb8a8d8986))))) (q (q (q (q (w 0x10ea548c5930c21 0x241c2d84a938986 0x1d9254ac611120f 0x12042e94a978e96) (w 0x2a6e4d283929533 0x281e1498a070ded 0x2a7621684f708d5 0x10ea54fc1291055)) (q (w 0x188a550c877117e 0x23f43914aa38a0e 0x2a96469845e91fb 0x3745474aa78ac6) (w 0x17c03082ce9553 0x2ab626e853c9557 0x1cea557c5bb0ac1 0x97c0f94ab18e96))) (q (q (w 0x2ace2e6893f059a 0xc7c19084ed122d 0x18441ee83bb0b02 0x1d942d885ad0c26) (w 0x1c9c3b0874b0e6e 0x175c0ef85630e46 0x1cdc2d84ab58b26 0x2ae602a8150956f)) (q (w 0xdc445288bf08bd 0xbc1594abb883a 0x158255ec0f102a6 0x1c1c2de871f0e56) (w 0x2afe2da855a8e0f 0xb12560c4c30be9 0xaca162c45f0e0e 0x2a5c39347078aa6)))) (q (q (q (w 0x2b0e2708544952f 0x155254ac5d71529 0x1cfc3944ac5855a 0x2b1e28085448e53) (w 0x1c8a564c123129d 0x154c227472394b2 0x544016814c94b3 0xac416f89ac9597)) (q (w 0x2ac436d49ad8566 0x2ac6557845e8db7 0x1552566c4751479 0x180c42f4acf8afa) (w 0x2b4e0668a9295a3 0x2a5256ac0f5089d 0x22bc2d94ad78b26 0x172c15748af8be2))) (q (q (w 0x2b6e2e582b295b3 0x25256ec42715a9 0x191c0024adf87aa 0x1b7449684368c8f) (w 0x24b61b882c48dbb 0xc9a570c3710ac5 0x98c1654327865a 0x1784196862115c7)) (q (w 0x21cc12f82ce95cb 0x23e430b4ae78526 0x1794573822295d3 0x16c436d839095d7) (w 0xaca576c40f0b26 0x13fc2364a099412 0x2bc6509838e95df 0x2bce0eb831305a1)))))) (q (q (q (q (q (w 0x181a57ac5930b59 0x14b40a84ac5958a 0x1d4c48985ac95ef 0x1bd637a833e8ea7) (w 0x54a489c0f114d1 0x1b3c3664af98a6e 0x2bee18982ca8d9b 0xcac1688261030d)) (q (w 0x2bfe193887295fb 0xa12580c5d50c0d 0x2b9c324423b8476 0x164c1b88aa68c93) (w 0xa4c57283069607 0x2c1e13e8780960b 0x374547c41d151d 0x3c00380fa9613))) (q (q (w 0x2c3602e82ca9617 0x1c9a587ca970c2d 0xae456447278e96 0x2c46268844c8e97) (w 0x2a82589c0e71525 0xc42274aa1883a 0x2c5e2eb8a7a962b 0x180258cc11b0299)) (q (w 0x175c3094b1b8a9e 0x2c7e17f8810963b 0x267e1cf899f0da5 0x2362590c6cd0681) (w 0x2c961498b238236 0x188a593c5c30aa9 0x2ca64e682230652 0x7c2052c0590149)))) (q (q (q (w 0x6d414e41f18366 0x17b62bd85ec853b 0xdf22d1c5770b45 0xd441bf437d86a2) (w 0x10c61a9843086ff 0x7d21b4c34f06d1 0x6cc0f941f58366 0xe061a8838083e7)) (q (w 0x31a2c7c5750b1d 0x11e456e40c785ce 0x16162b6858485cf 0xd7a0f3c1ab03cd) (w 0x6a40df435f868e 0x70e0d481c2837f 0x25420e0c1a90381 0x13bc1f149518fa2))) (q (q (w 0x26e009809a87c7 0x12448c1a91121 0x18f400246458c8a 0x1632180048c7b) (w 0x842321c6970421 0x1a7410846978d32 0x8e635182388423 0xe7a12cc6a504b1)) (q (w 0x1b941cf46998dc6 0x1a8e374839e8d3b 0xe7a352c6eb073d 0x1bbc1f4439f8dda) (w 0xfa637883e88dc7 0x1b8a2e0c7470b81 0x1d5411c46e38ec2 0x17063aa85c08473))))) (q (q (q (q (w 0x96232dc73f0cb5 0x1cfc1f442598e7e 0x197638f865c87d3 0x19ea336c71f0cd9) (w 0x1b3c32f467b8d9e 0x190e3a686428cbf 0x18f234cc74d0d31 0x1d3c34b463d8e9e)) (q (w 0x1a763a7869c8d2f 0x1a1a33fc7490cfd 0x1d2436946878e92 0x1639a80048d9f) (w 0x1a8a108c7350421 0x1c4c32c46a38e6a 0x19ce38986728cb3 0x1912369c7130da9))) (q (q (w 0x1c4c35246458e26 0x1a0e36086828d4b 0x62360c8270031 0xd4c00c43a98752) (w 0xd3e1a7801886a7 0x6236ac7af0031 0xd1400c46e5904a 0xd461a88018868b)) (q (w 0x621aac3550031 0xebc00c43a38746 0x1ba63ec8018875f 0x62375c8170031) (w 0x20cc00c46ed905e 0x1bc640d80188ddf 0x62389c8030031 0x207c00c471f8f22)))) (q (q (q (w 0x663f780188e6b 0xeca00bc0170765 0x341d9473f8f66 0x4e00983b2801b) (w 0x1b021d9c7c50e7d 0x6d406346c18f8a 0x1b560d386d4818f 0xd12372c7c30dc9)) (q (w 0x6dc1aa43458f62 0x1ba63d286e886ab 0x1bb2375c7b70dd5 0x1f4437746ed8f9a) (w 0x1bc63dd86f08ddf 0x1c7a389c7ad0e25 0x1efc39a471f8f0e 0x663d480188e6b))) (q (q (w 0x17da04dc0070135 0x113c25285c9159e 0xa2c4c3473f88a6 0xa9c0de8747851a) (w 0x5c41547498556 0x1d3642d800d0026 0x1d3e08f8115069d 0x20aa3aac64b0d89)) (q (w 0xafa3b0c11f022a 0x140c00947918d7a 0xc3c15847af89f2 0x17a62e385e91412) (w 0x1ece0e682970565 0x1ba23e2c3270599 0xaca3ecc0ed01e6 0x10ac1a747ef8396)))))))) (q (q (q (q (q (q (q (w 0x1ba2401c453117a 0x21da40bc11f022a 0x3fc237481b913a 0x96c13280aa903f) (w 0x209601c82ae84cb 0x209e210841f1309 0x20be09f8a1f0881 0x11ca419c4b701ba)) (q (w 0x250c153498589c2 0x19024a1c92311b6 0x11dc2e9464193da 0x76c0f0898693db) (w 0x2cae2f0862295bb 0x24f2596c1010c7d 0x10241cf493d89ca 0xaec1004b2f8806))) (q (q (w 0x138430f4b31827a 0x183c2914b338b22 0x9ec1a14b358b62 0x15b42b785ac966f) (w 0x6ac0d481fc9673 0x2cf633787429677 0x2cc634a866f1661 0x2cd639087431669)) (q (w 0x1608880050cc5 0x44635287310b09 0x139449e88cb0a3d 0xa4415f4663894e) (w 0x139428f47318202 0xf4404a48cb8956 0x2cfe289846a87a3 0x18125a0c1df0ac1)))) (q (q (q (w 0x142c3a643d387a6 0x33c3224b438a22 0x2d1e0ee82c0968b 0x218c00680130ddd) (w 0x2d2e2be85aa9693 0x14925a6c5930ab5 0x4145964b4f8812 0x2d4603b813c965b)) (q (w 0x263a5a9c1b90ded 0x12d4292498f819a 0x15cc2f9885c96ab 0x15cc2f84b578ada) (w 0x2d6e2d4852496b3 0x20aa5aec5db0be9 0x2a7a5afc127025a 0x9443094a9f8262))) (q (q (w 0xd1c21b4b61849e 0xcbc5954b638696 0x15dc131830696cb 0x16f42b04b678366) (w 0x2d662b68b5896d3 0x2dae0d581a903fd 0x2d725b6c2290bed 0x1342b04b6f85e2)) (q (w 0x1b406f813e96e3 0xf841f2855a80db 0x2dc60258b7096e7 0x7fa5bac51310d1) (w 0xffc3734b7780ee 0x1b9c067863e96f3 0xad42e3860496f7 0x2dfe213845096fb))))) (q (q (q (q (w 0xe425c0c2eb0679 0xf7c3084b8380ee 0xcf25c2c4eb0a46 0xf41a74b87862e) (w 0x2e2e03b813e9713 0x10ea5c6c02703fd 0x2db205ec0d3017a 0x288c1014b6d845a)) (q (w 0x16d45c24b8f827e 0x2e260d88b88970b 0x11c25c8c12f05a5 0x184a5c9c36b09c2) (w 0xf3c26d4b958bbe 0xbc45c34b97889e 0x9b4139869e970f 0x3400986f09733))) (q (q (w 0xe4a5cdc847002e 0x2e7e2918b9d92f6 0x802191c6bf0645 0x25b61a086bf92da) (w 0x11b25d0c5c30c4d 0x1b3419e4ba3953e 0x2e9e2138472974b 0xcf24bec97d0a49)) (q (w 0x88a5d4c6690d8e 0x28c409f4bab864a 0x2ba65748340975b 0x7fa5d7c7230401) (w 0xdac2384bb183be 0x2ed61d584da9767 0x26524b4c9691365 0x12f44ca4bb78bae)))) (q (q (q (w 0x2eee35e872c9773 0x270e25e82ff1385 0x1a925dec9cf0679 0x1b9a5dfc4eb09ca) (w 0x10f25e0c4eb09ca 0x5c5a44bc391b6 0x11dc2264b4990c6 0xdac40f4bc5884e)) (q (w 0x2f1e472851e903f 0x23d25e4c12f11b1 0x288c09e4bcb8c52 0x2caa5e7c201179b) (w 0x2cc41a04bd18c52 0x148c3908bd38d9a 0xfac20b4bd584f6 0x2f6625a851e97af))) (q (q (w 0xaba5edc4bd0a3d 0xaca5eec1b50362 0xdac2394bdf8b8e 0x21c42914be181fe) (w 0x20425f2c13f17c7 0x2e7428e4be7896a 0x1b0c44482be973b 0x16044fd834297d3)) (q (w 0x19a450b49fb85fa 0x2fae3618340942f 0x25b2347c68f0401 0x253c5594bed83be) (w 0x10ea234c2b908d2 0x253e28f88dd91ba 0x184a412c8250561 0x99c2d14bef9152)))))) (q (q (q (q (q (w 0x2fce595898117e3 0xd021e9c3d31795 0x18424a4c5d71292 0xa4c5e44bf58bae) (w 0x2fe6034813c97ef 0x189a5fdc0dd1525 0x11aa5fec3130a26 0x2dcc2914bff86d6)) (q (w 0xc640f182bc9803 0x30160f282c09807 0x1a7c34d8645165a 0xf7c1ed855a980f) (w 0xd1c1c443db9802 0xac05843df8692 0x1424235402b8166 0x189c2c8855c8163))) (q (q (w 0x30062fa85d50b6a 0xdfa604c2f90be5 0xb942f64c0b87ea 0x11fc2e9461b8c36) (w 0x137c1d284d8981b 0x137e0ca8a2689b3 0x22c2513c0ff05a1 0xc42458c5930bae)) (q (w 0x1882188c5930bae 0x18bc2e94c0f8b46 0x304e31685d29823 0x304260ac0550dd1) (w 0x13442294c17890e 0x306e39e85aa9833 0x184a60ec7690c2d 0x175c2c9856315e6)))) (q (q (q (w 0xdc45764c1f86e2 0x11f408e88f095db 0x308e2438c129843 0x53a383c70715a9) (w 0x1172612c2cf00aa 0x309e28f88c99192 0x11b4030817305a1 0x11b2614c42708de)) (q (w 0x16243014c2b8246 0x175c4c98762985b 0x30be2db89949327 0x205a618c08102a5) (w 0x24fc23748178102 0x30540a84c338246 0x10442d94c159596 0x9fc2088a00986b))) (q (q (w 0x11b41f9837e986f 0x10bc61dc46f1873 0x67408c8150987b 0xdbc2ad4c3f80f6) (w 0x164c30b4c418b2a 0x31164ff85249887 0x306c38d4c478b62 0x312609081509837)) (q (w 0x312e0a6805302a5 0xdc44358b330ab5 0x26de4db85f69667 0x21aa626c9090ac5) (w 0x15443014aaf955e 0x313e0ca892e8c07 0x21ac2c989ab1839 0x31461958a78983b))))) (q (q (q (q (w 0x1ca42fa85b50ac1 0x21ac3808705111a 0x314e1b884b5083a 0x1ba2571c26715c5) (w 0x29a262ac1250256 0x109c2374c5781ee 0x3dc07786e898b3 0xa4c586887298b7)) (q (w 0x31761b88460961b 0xb4262fc05d03e5 0x16643084c6183ae 0xdb41f186e298c7) (w 0xf8e45488850b32 0x1582371c8d30ab5 0xe8426b4c6591a6 0x188c57189cc98cf))) (q (q (w 0x2bb24e6c3270c4a 0x24ec5414c6980e6 0x9743124a83910a 0x31b636b839098d7) (w 0x61a637c4d10c11 0x184a638c2d100b2 0x10745814c73952e 0x31de0988c5898eb)) (q (w 0x138c63cc423184d 0x223c2fb4c7b8952 0x12e4447c57f1392 0x2db65b6834298fb) (w 0x125c21d4c7f85fa 0x6b415e4497892a 0x42422f4c818356 0x321614482a69907)))) (q (q (q (w 0x321e225803b0899 0x322635c87290ac1 0x1492419c18f1065 0xdfc2394c8b831e) (w 0x323e25a8b62991b 0xadc15882971711 0x324606d81389713 0x2892649c1990271)) (q (w 0x12dc2204c9581ba 0xc6c44e4c9781ba 0x2774309489d89d2 0x1b143b187510676) (w 0xa2417c85c10e8a 0xc6c2eb834d0696 0x137e27484de9933 0xa9a5b1c4c316c5))) (q (q (w 0x9a40c34c9b924e 0x120c45e4c9d8c4a 0x32860d0853e993f 0x229a651c1cd056d) (w 0x29c2652c42708f2 0x341a24a7189fa 0x39c1534ca7802e 0xd341a48b409953)) (q (w 0x32b628386249957 0xd0a3c8c7910e11 0xcc45514caf8d9a 0x1512658c62f0bc2) (w 0x226409c4cb38826 0x11b41f9846e996b 0x32e623b846c996f 0x23c265accb508bd))))))) (q (q (q (q (q (q (w 0x21c0a448f188f6 0x159c3eb4cbb833a 0x32fe2c8855a997b 0x330622683cf089d) (w 0x32e25cbcb970899 0x2fa419e4cc38a1e 0xd02663c2f9198b 0x175c47b4cc984f2)) (q (w 0x332e24385d291ef 0x225454bca970ab5 0x33361a683490b26 0x2a42667c82d0bae) (w 0x27e43eb4a97952e 0x2ebe03b8bae99a3 0x11b2669c1a10a89 0x27c266ac46b00be))) (q (q (w 0x11c266bc3470692 0x336e0968cd986f6 0x3376213847719a9 0x333266fcb0f0ab5) (w 0x1742374ccd8636 0x338e007815c99c3 0x20c441685d71999 0x3062666c62d0c5e)) (q (w 0x188a450c8a10a9e 0x258a5f8c61f17e2 0x23ca672c72d0d7a 0x13a447b48f383be) (w 0x17342ff82b099cf 0x61a674cad508a6 0x11ca04bc313012e 0x127c226437b86f6)))) (q (q (q (w 0x171466a4ceb8942 0x33be0c6833c99db 0x329a678c1190291 0x3362653c8230026) (w 0x9242c74cd98242 0x326e64d843c8b1f 0x33ce27b84fd194d 0x33d61f683ef0c49)) (q (w 0x112c67bc5c50c01 0x271a67cc3c70796 0xbf44ea4cfb85ee 0x24ec655880093ab) (w 0xa2418d82be9957 0x334e2838cd299fb 0x16c267fc5e11545 0x1dd4680c27f081e))) (q (q (w 0x174c4144d038346 0x33364148801199a 0xf7a682c42d19a9 0xd12655ccab0dae) (w 0x1b7c1ef4d0781da 0x1b1a684c55b0e56 0x159c6684d0b92f2 0x1e3c6418705141a)) (q (w 0x333423d84871032 0xd1c1a583491052 0x102c65548019002 0x200665e8801103a) (w 0xa92655c27b0b61 0x221c1ef4cbd85f2 0x33361a5840b10d6 0xd341a485931a11))))) (q (q (q (q (w 0x3426466861699a3 0xcf2683c0f31a0d 0xdfc2354d0d832a 0x200640088289a1f) (w 0x1a8607a84790d41 0x3446216850b08d9 0x11b2689c17302a1 0xa6c1674d15885a)) (q (w 0x20c42748ccc9a2f 0x346660b8629103a 0x2aca612c11f1849 0x113c2e68c250236) (w 0xcfa68dc8010f62 0x62c18186cd04f6 0x15840a8882d0e5a 0x75c02a83131a32))) (q (q (w 0x109c49f82cd1032 0x47c1a683490b9a 0x9ec6574d1d9002 0x102c4f583de9a3f) (w 0x12940c58537103a 0xe3436f8a4693d7 0x19403d8775081e 0xd1c1a489eb02a2)) (q (w 0x27ae2528801023e 0x31dc02b8c2902a1 0xc0c4f54c29823e 0x30a440c8d19105a) (w 0xd143f68d1d0896 0x33407680f301ea 0x1f5c40085d31a36 0x20c4609881c93d7)))) (q (q (q (w 0x22a45068c1f19ae 0x200437986f91276 0x3464416811b16c6 0x2ba25b1c8010ba6) (w 0x20c413d8c1f8b26 0xb440c583130c3a 0xdfc02b806102a2 0x11bc23684e107e6)) (q (w 0x30a640081230fae 0x1384418859319bd 0xb3423883130c3a 0x30a455985cd1556) (w 0x20545b188190246 0xd242b385d313d6 0x20a4400834d0f62 0x337e19782d293d7))) (q (q (w 0xcea68dc91f05a5 0x46c4004d1d8626 0x16442f08a449a43 0x235c0eb85609a47) (w 0x13a436b88311276 0x207440c8ccd19ae 0x3484414848708fe 0x20041a6834913d6)) (q (w 0x348631485d293d7 0x341a692c4850ba5 0x13442254d2780c2 0x228e31588a29a53) (w 0x3d41594d2b89a2 0x34be0cf814c9a5b 0x34c6018803b029d 0x30ce02a80571865)))))) (q (q (q (q (q (w 0x2e5a3a7c3670e9d 0x1134065849f033e 0x341c14d842b029a 0x27ac1b38801068a) (w 0x9ec1898b208197 0xe3c3eb82d10dc2 0x19403f80550316 0xd1c1a4814f029a)) (q (w 0xc4c667449f9002 0x2c86400805505a2 0x22144d1819f1039 0x2072667c34b0692) (w 0xf7c25e85a51a06 0x1b5c39b89b30be6 0x2c840a88ccf0ea2 0x2ee2590c5d70bde))) (q (q (w 0x33cc0a8881d0316 0x20642368c3309c2 0x127c22182ff1642 0xd842f788010196) (w 0x20a2065c5d713d6 0xb42065c0cb090a 0x341c02a82ff1a3a 0x127e400814d02a2)) (q (w 0x62c590c4bd0a49 0x2834366871b093e 0x102c13d83df0dc2 0x308c2b3881d0fae) (w 0x20a40658831090a 0xf7e23688188197 0x33041f984cd194d 0x109c236846f089a)))) (q (q (q (w 0x127e065882d08f2 0x1842378d191031 0x34c414d83451a4a 0x20b440085cd13d6) (w 0xf7a5dcc4850196 0x104447484e109d2 0xc4c61f877504fe 0xbdc0ca8bb905a2)) (q (w 0xa4c14d87ed068a 0x20744f58d310b9a 0x12146908831182e 0xf7e065882d1002) (w 0xd2c1a48c651345 0x127a3bac1d7069a 0x2064213846f1a4e 0x20c460b881d0eea))) (q (q (w 0x32c41684851a42 0xf7c16740cb9052 0x1d3c40088290196 0x32e4f588010f62) (w 0xf7e0658b631029 0xf7c2438cd71039 0x2cca3bac6df093f 0x323c41686290bc2)) (q (w 0x20c466b86d911b6 0xd341a583491346 0x1dd439580cb102a 0x207424383de8197) (w 0x283424f40cb8196 0x11c2065c0cb0e0a 0xb3455580551a26 0x30a42e6893f1566))))) (q (q (q (q (w 0x48c23f85d30ace 0x20043d880cb1032 0x73407582b28197 0x127e0c5815087bf) (w 0x2d32065c0cb1051 0x26821a6c34d0692 0x3844494775839a 0x3400b86ea9347)) (q (w 0x1baa4f5c83b0026 0x261a599c0eb01e2 0x300c16083150172 0xa541574987857a) (w 0xc8448b4b4d839a 0x2cc43844b63863e 0x4240ef888b10ee 0x158412a81e69773))) (q (q (w 0x12d44fe4c298ab6 0x4c00b871e991f 0x572653c79b001a 0x171456242e385c6) (w 0xc9c51a4ac58b92 0x42444f82be999f 0x88a44fc8851112 0x1814300824705be)) (q (w 0x33ce08d82d099af 0x340e01c802d0419 0x2c23a3c747054d 0xb8c0c040b1885a) (w 0x175c181895a8303 0x48c23e847085c7 0x4345a381be92b7 0x1a7c34d86450cfe)))) (q (q (q (w 0x9a41fd85a29a0f 0xc6c274887a84d3 0x15843918b3a9a27 0x6bc0d5837104f6) (w 0x347623f8d198f72 0x26ac20e84e910d5 0x6542924d278d76 0x18a43e584b50816)) (q (w 0x1aec4718d270f9e 0x6a40d68cbc9a4f 0x34c60fd87a2997b 0x1c54699c88510d5) (w 0x34de20e84e91a6b 0x1e8c5b589d70725 0x5243b780651976 0x148c21a818b0336))) (q (q (w 0x102c2748d370a3a 0x11fc24287b90f6a 0x21cc3d349d7819a 0x258c17b83130f56) (w 0x1b3435e83430682 0x26d269bc1ad0356 0x5340c58d370e42 0x21c3d14d3789d2)) (q (w 0x34e613f827b0ede 0x34de066814f1a6e 0x7ec4b686951669 0x1b5269dc1a90356) (w 0x34f603f8085187a 0x104469e8d3b0f45 0x5340c5819d0ede 0x3340a78d3900ca))))))))) (q (q (q (q (q (q (q (q (w 0x34ec69b87b89a77 0x159c3d149d793ae 0x159c4c58d309a6f 0x6ac17f83430d8e) (w 0x34e403287cb0352 0x34c6066814d0316 0x1e8c0cd80870edd 0x1a4447181fb0a4a)) (q (w 0x6a40d586ad0d5e 0x1ecc36a4d3b80ca 0x276a69ec07f010a 0x1e9c69e87a306e2) (w 0x102c25a8d3b197a 0x11fc24287b90f6a 0x6ac0328d391a62 0x1f3c31487cb019a))) (q (q (w 0x17440a749d793ae 0x34ba4ebc0cd13ae 0x3344eb87bd090e 0x1e8c34881fa93af) (w 0x1b5416080850d72 0x6ac08d81130f56 0x19407f81a9035a 0x1ed20fdcd3900a6)) (q (w 0x25c265ec4851a4e 0x62c0ce876f04fe 0x18a43e58cbd02a6 0x1aec4d58d130f9e) (w 0x1af43b588890d86 0x1dbe0d681ab0582 0x32f6243819f02a5 0x1eac3dc876f0f7a)))) (q (q (q (w 0x7ec07f811b023a 0x1e8a0fdc0cd13ae 0xbfc4ca476f8eea 0x2fc36a49d7897a) (w 0x7a41838a070562 0x69c4398b0d0596 0x1b52689c2930f82 0xa4c08f81151226)) (q (w 0xabc0e88baa9a4f 0x1f040d3832b060e 0x9ec51941a78526 0x1b5450382eb031a) (w 0x3fc58680cd017e 0x349c3c28d130f46 0x1b523e0c1a710e6 0x2c343e08a69024a))) (q (q (w 0x69e0d388730526 0x3fc3e0cba90271 0x1f2c17f818d019a 0x2ea65868313034e) (w 0x199c46d888d13c5 0x1ed426182ff0272 0x6345d486d501ee 0x69c3e580cd017e)) (q (w 0x1c8c2ae46d581fe 0x1e8c13d8a7f0e47 0x6bc0d585930eea 0x15825d4c62d0f9e) (w 0x10741b88aa5954a 0x2a2454c87b90f6a 0x2ea60d781ab1752 0x66403b8bcd16d5))))) (q (q (q (q (w 0x3fc36a8ba90f7a 0x2daa36ac6d50ede 0x102c4be476f9446 0x1dc3b7813e8f7b) (w 0x63406685670f46 0x21cc14981a7135a 0x2c943c246d58daa 0xc4c53c476f8daa)) (q (w 0x157439487670c26 0x25f60d781ab0b26 0x25f2511c48515a9 0x175c36a87850526) (w 0x1dbc3e781a70f96 0x6ac5bb41a78f8e 0x3dc3f746d58352 0x25f609784728edf))) (q (q (w 0x15725d4c27b1675 0x17341594bab8b26 0x1ae43488b76979b 0x6b40d581090582) (w 0x1eac2b387a30352 0x1a445d44b77834e 0x1e8c68e85d29753 0x2dde5bb87850ace)) (q (w 0x164c1898a350f9d 0x24ec2ae8c810b22 0x1dc5b5868b1112 0x6bc0d58c0d0f0a) (w 0x159c3d181a70f56 0x1ee63e38b770f72 0x1ee63dc86290f8d 0x258c35c87291755)))) (q (q (q (w 0x1f3c0d781ad0356 0x1ee60d387ab0f72 0x184a587cb0f0ab9 0x175c4b1831b1306) (w 0x69c3d581ad0356 0x2cea3dcc7b90f96 0x6bc0d5827b0e46 0x171423941af9a6e)) (q (w 0x171423647238c4e 0x144c31286270ba2 0x3204160831301fe 0x9ec59d868b1112) (w 0x6bc2c885670f46 0x69c3d581ad0356 0x6ae23d8c12834f 0x1ee20d7c6330ba5))) (q (q (w 0x69e0d387cf0b26 0x1eae07f836b1309 0x34623dcc4e11521 0x69e3e38d37034e) (w 0xaa23e5c40d0a49 0x39c15447cf81b6 0x69c3d381a9035a 0x2d3e2598b4e930b)) (q (w 0x1e9c0d481ad0f9d 0x237c34647cf834e 0x159c3d1827b1676 0x6b424285d303f6) (w 0x69e0d387a70352 0x10ea0d4c3ed0a8d 0x2cd41a041ad924e 0x1ab434886d483f7)))))) (q (q (q (q (q (w 0x1e1236acd370f9e 0x1ab20d3c6d5034e 0x1ed236acd371752 0x69e36a81a7130a) (w 0x1b5621384751621 0x1e3a0d3c1a70f8d 0xf542c740cb8196 0x163e2138cb887ab)) (q (w 0x330a3c2c0f51665 0xf2467c478f884e 0x17a62f085e88f47 0xf4a3d3c00f1879) (w 0x3d440143d38bc2 0x4462b681108f6b 0x2ed23e3c1951385 0x9dc4fd47cf8742))) (q (q (w 0xf8e27783e29007 0xf4a1efc29707bd 0x10041f143d38c52 0x237e0cc8bd487c7) (w 0x261625384b3073d 0x270e0d380d91689 0x1eca4fdc62b1301 0x226464147b381de)) (q (w 0x42403b83710276 0x1094081845e9667 0xcbc3114b3b86e2 0x4e444c8876968b) (w 0x16e42df89e09133 0x27ce4f9855c93c3 0x156a5b5c251049e 0x17842e74b7786e2)))) (q (q (q (w 0x2eae081845c9753 0x2ed609081170ddd 0x1a7634e870f09e5 0x11ca5eac37108bd) (w 0xa441604c3d885a 0x1aac21b4c818216 0x32e644688db097e 0x70a661c2270385)) (q (w 0x3c46184cf98cfa 0x6a60d485409863 0x16c2689c6291301 0x34a212ac24d04aa) (w 0x8b40884d1988ea 0x2a4268ec5ab0b62 0x2fa419d4d27919a 0x174030847097d3))) (q (q (w 0x14c02b84709a63 0x241e48386169a6f 0x34e62ee84ed0c21 0x69c27684ef122d) (w 0x21fe145887e9a77 0x180269ec62b16c9 0x17242284d3f8b12 0x148c1dc851e9a83)) (q (w 0x2ad60d38ab49a87 0x2b723a4c1a70e91 0x69c31c4add834e 0x18f60d3863c8c73) (w 0x191a413c1a7104d 0x69c31f4647834e 0x19160d386448c7f 0xf9a34fc1a70d3d))))) (q (q (q (q (w 0x69c34d43e7834e 0x190e0d386428d37 0x84234bc1a70d2d 0x69c0024211834e) (w 0x245e0d38916800b 0x2dea5ccc1a71731 0x69c5964b7b834e 0x301e0d38c06965b)) (q (w 0x2d8a4c3c1a7130d 0x69c3a34b63834e 0x69e0d38d068e8f 0x341e3ce84791091) (w 0x341c23b84850f29 0x20d423f87929a0f 0x351e20588e89a8b 0x1a7a386c6a30e19))) (q (q (w 0xdd42b04d498c8a 0x35166838d449a97 0x1e026a6c0e1138d 0x2e943b54d4f881a) (w 0x6fc3228680974b 0x1a6c34381e69aa3 0x354e23d8c108d0f 0x16c2483c40b120d)) (q (w 0x129c4a74d558816 0x42444c4d5789c6 0x1cd26adc0dd1ab3 0x214400b800d0026) (w 0x357e323839e9abb 0x15725edc19517b5 0x4a42364d618b7a 0x171c3004d63885e)))) (q (q (q (w 0x29ec2dc864e9acb 0x324250815c9acf 0x12860918a3c8193 0x354251ec37f08e1) (w 0x35a615282a7004e 0xc2a087c63d021d 0xc8a6b5c2130436 0x138c37343238422)) (q (w 0x7a44d74d6d89ce 0x189a4d7c2d10f8a 0xbdc6544d6f864e 0x35c61ac8d5e9953) (w 0xda4018803b02a5 0x35ce4c587648077 0x164c0ef861303fa 0xda42aa4d758bae))) (q (q (w 0xa2408482be86d3 0x2e242e68ad49aef 0x35e607a8c4b0562 0x35ee0a880bf02a5) (w 0x35f608a811f0d81 0x22526bfc1df134d 0x38409d4d818bae 0x35f414e85ce9b07)) (q (w 0xec07a80f30886 0x1e6c0a98d7b02a2 0x155442d8a7f0ba2 0x7f410081b900ca) (w 0x15d41d382210af6 0x4ea221c7e30af2 0x164c6aa4d7b8cde 0x33742138d0e9afb))))))) (q (q (q (q (q (q (w 0x2ece5d985629b0b 0x158a6c3c581122d 0x36262c98baf975e 0xa9c6c5c5bd16ed) (w 0xb2a6c6c6b11276 0x77c1004d8f83e6 0xb2c62f82cc9b23 0x2c341498d8e98bf)) (q (w 0x364e1b883889b1f 0x320a6cac96b0405 0x17026cbc2c10b7e 0xd9c01f45c1884a) (w 0x366e085845c9b33 0x3c02f805b1331 0x3ac089814c9b3b 0x3686076814c9b3f))) (q (q (w 0x2b026d1c4271841 0x17455c4ac18bae 0x34662138d189573 0x36962688427190d) (w 0x187a49fc93f08d9 0x3141674da78a0e 0x4bc16840c58526 0xbb417a83e69b53)) (q (w 0x36b61898cf29b57 0xaba6d7c8eb0675 0x12d43264db1861e 0x66403b896c9b67) (w 0xbc417e89169b6b 0x2abe1b88aae9b6f 0x2ac61bc810d1561 0x17c26dcc1990681)))) (q (q (q (w 0x2a8a6ddc5d9095a 0x2da415e4aa3865e 0x36f635e893b16d3 0xc4c18d8da91019) (w 0x36fe08e84709b53 0x1dc1014dc188fe 0xbac17c8ad09b87 0x289a568c5750af6)) (q (w 0x18463b4a278626 0x33820f8c1f303e2 0x24ec5574ce180c2 0x1841bf4dc5910a) (w 0x37262cb89169b8f 0x7c26e5c2a10685 0x15ec6d341f188ee 0x24ec5bb4da78aee))) (q (q (w 0x148c69387150b6a 0x373627485930816 0xa9c15f80b91ad1 0x27540f282891afe) (w 0x1af42eb82f90e06 0x1d8c446876b0d62 0x2f526e7c31b1b02 0x42463a4dd1910a)) (q (w 0x3c2184dd383be 0xa4c06285cf03e6 0x15e41d8821d0af6 0x16ec5bb40c58ace) (w 0x25cc393843190d6 0x371c49f4dd58eca 0x338667081f29baf 0x11b423880611565))))) (q (q (q (q (w 0x24245bb4dd9927e 0x136e26d844a9213 0x36723f1c5670fc5 0x17341bf8aab0666) (w 0x138408e846d08e2 0xec41d68221043a 0xcce5e383428443 0x1a541d8c1b90405)) (q (w 0x148c1ab87210aaa 0x2e7e2bc8575173e 0x1cf45c185591aa9 0xd0436386c912f2) (w 0x138431383131b6a 0x9ec2bb857b173e 0x6643f180770816 0x1a5436481fa973f))) (q (q (w 0x1b6c6aa41fb8d22 0x15541ab85930726 0x218c0fd82030372 0x15d403b8199173e) (w 0x102c3f1827b0af2 0x138417588e883f7 0x28d468988f50626 0x9ec2ba85770c52)) (q (w 0x25c2474c40b0fc6 0x23a442f87e304f6 0x102c29187210d9a 0x1b2c4718b2092e3) (w 0x138431383130682 0x15ec474885f12e2 0x102c3f1827b0aee 0x8844c44577832a)))) (q (q (q (w 0x211c6aa847f0e82 0x1f8c13d8dcd0b26 0x218c0fd879b0816 0x21420fdc1950aee) (w 0x2a42110c1fb1b4e 0xbe42eb834311f2 0x363c60887f910be 0x2ba4189831b101a)) (q (w 0x87460988630b26 0x7dc0fd885104f6 0x2bcc57445778fc6 0x203407f85931b12) (w 0x8845dc887d10c6 0x11ec41d884706e2 0x9ec2bb85d10902 0x1f8c03b81fb10a2))) (q (q (w 0x15ec3168bf08443 0x15ee0fd8851075a 0x4f443eca830cc9 0x252418982d101fe) (w 0x77c4068c1110be 0x9ec1b88d8903ae 0x1f8c03b81fb10a2 0x13842bd88630b26)) (q (w 0x34c40f948e98442 0x354c42f89491b52 0x9ec10e88e9108e 0x1f8c0fb81fb10a2) (w 0x884270857b10c6 0x25c65d6834291d3 0x3143fc8ad101c2 0x20ec4238dd3101a)))))) (q (q (q (q (q (w 0x23a42e8848108f6 0x138403b857b10c6 0x7ec428827b0442 0x25dc54840c58fc6) (w 0x3160c680c48443 0x21440628c230f35 0x1c9c5bb457b83f6 0x2a4411087650b76)) (q (w 0x1b023fcc3710b26 0x1df461f81f31a2e 0x22ec565806515da 0x2ad4406819f0236) (w 0x208c2b5821d06e2 0x77c221421d83ee 0x30cc360444383ee 0x48c3d381511596))) (q (q (w 0x1dac34a8443101a 0x9ec2bb8a910316 0x217c2eb85d30fc6 0x3143cd84871822) (w 0x15ec43181fb10a2 0x62c01d85548887 0xc6c6ba89490372 0x9ec2bc8575074e)) (q (w 0x48c6eb895a8077 0x13846c2803b101a 0x218c3f183ad0886 0x121c608885f0af6) (w 0x7ec42880c50f36 0xec10e88468077 0x1f8c13d8c1110be 0x2144062879b090e)))) (q (q (q (w 0xee2bd886303f6 0xcec36188891afd 0x7ee18d8bec818b 0x29fa10ec9df1391) (w 0xc6c0ef8d811ae6 0x1b3459a43a784f6 0x66420583431292 0x110e47c833a875b)) (q (w 0x16c1bf456b9b02 0x31613d80c480b7 0xa922bacb2d0d35 0xa3c15e45778516) (w 0x15ee2758c628af3 0x2e52360cadd0ac1 0x75c165477d862e 0x1f8e03b83928f37))) (q (q (w 0x191a406c27b0675 0x17ca411c103020e 0x161241dc5db05e6 0x175c54848478776) (w 0x217e25e8a2890a3 0x42402380451b2d 0x218e0668774808b 0x2b32474c3130679)) (q (w 0xc5c34f4977825e 0x164c2b14989863a 0x2ad655f88949453 0x107465c4ad18b26) (w 0x2e7e1438a6895d3 0x158a5d6c03102a5 0x2f1e1688bb983ae 0x2a44631c5b50ab9))))) (q (q (q (q (w 0x77c6e24cb98b26 0x35d6086863e9ae7 0xa92558c1e51561 0x1ac419d89a703f2) (w 0x11020fcc6cd0d7a 0x66c6644d8986ba 0x32a42df89b09993 0x216a6c7c6b111b6)) (q (w 0xf742d8403b8076 0x141c69e485b87ca 0x57e0af833a9a7b 0x184a6cbc62b1655) (w 0x330c1004d9d8636 0xe1409d41ff83fe 0xe1620e843d08be 0x1ff43fa8d3d0ffd))) (q (q (w 0x369e1b68d5e9987 0x76c48b4da986ba 0x32e45798c429ba7 0x2bae01d8aea9baf) (w 0x39425784c11abd 0x2e3600f8b8c9bb7 0x377600f80270405 0xe7a6efc293059d)) (q (w 0xbd41554de186b2 0x32c0874de38376 0x185a026c04d021f 0x16242aa4de58b36) (w 0x12fc25686e69bcf 0x15de17985769bd3 0x10da087c0b9021d 0x1640f94de19bc2)))) (q (q (q (w 0xd641b98da89bd7 0x61c1fd86269b53 0xe7c1e085b29bdb 0x6cc1654def965e) (w 0x42c22f4df1836a 0x37d60ef85629be7 0x376a6fbc08d02d1 0x9ec2d94ddb81ae)) (q (w 0x88e01d82229bf3 0x192204dc03b0135 0xec19346498076 0xc1e01d8306864f) (w 0x2c12594c03b1651 0xec57f4b058076 0x1f1601d87c495ff 0x4a006c03b0019))) (q (q (w 0xec00b40138076 0x1ebe01d87ae802f 0x335a4e6c03b1399 0xec6674cd78076) (w 0x35be01d8d6e999f 0x149201dc03b135d 0x2d6442e49af876e 0x7f411981c29bf7)) (q (w 0x37fe08986ec9bfb 0x1a72700c00d0031 0x1a7a701c45f07c2 0x2d8c34e4e058632) (w 0x3826260869c9c0f 0x1e5a108c2110e21 0x3743d04e0b81ba 0x374073878a9c1b)))))))) (q (q (q (q (q (q (q (w 0x5c0098e009c1f 0xee197803a9c03 0xcbc46c85c70c45 0x2dcc34e4e118236) (w 0x16b224cc5b50932 0x5c3744b738e7a 0xf042d54e13801a 0x385e19882229c2b)) (q (w 0x28c70cc181030d 0x162447a40a38232 0x2dc65b88c289c37 0x117a614c2f90bed) (w 0x16e41524047808e 0xbb417a869e9c3b 0x388607387fc9c3f 0x388e3cb80e10fe9))) (q (q (w 0x117a70ece1d0be9 0x6c41594e2586e6 0xcc45954e27836a 0x38a67138ca3060e) (w 0x3272715c269030d 0x17f42aa4c9d8662 0x7346518e2915b6 0x38be2c886249c5b)) (q (w 0x389264ecc9d1651 0x73437b4e25821a 0x38ce07f88d89c63 0x6fa48ec11f1239) (w 0xeac4cc4e3584ee 0x6fa4ccc2690b46 0x34f43ea4e378cfa 0xc941114e398fce)))) (q (q (q (w 0x2840314e3b8656 0x1454607406383d6 0xcbc46c8e110b8e 0x38f606e878c981f) (w 0x357271fc3070c09 0x3592720c50d0a2a 0x4c7094e438b0e 0xa417a8d509c27)) (q (w 0x391e2cb85b09c8b 0x24c2724c2e90445 0x392e18483071c76 0x376e6ed86471bc1) (w 0x376a678c07f19e1 0x35c26edc0e501ae 0x4ac39a4d7186ba 0x38ec6794de1824a))) (q (q (w 0x2ddc2da889499e7 0xc1c12d820c9c9b 0x2f1e1898bc69c9f 0x16b2728cb610675) (w 0xee41c4459b8b36 0x34be08d8d2e9ca7 0x20aa72ac11b0c91 0x1e7272bc12b024a)) (q (w 0x234c5ea4e5981ba 0x396e2b387fa91a7 0x1bb24ffc9ff0b61 0x397608f8115182e) (w 0x396a72fc76115fd 0x12dc46e486390c6 0x398620e88dd89be 0x20aa156c2ad1c9d))))) (q (q (q (q (w 0x46c07880eb1232 0xbfc54649198526 0x31a43bf4a8d8bae 0x7a4681826b0502) (w 0xa4c72b8825060e 0x219448c879d0f92 0x3922681c41d151a 0x30471d8aeb1262)) (q (w 0x209437b80fb038a 0xa4c2198d031c96 0x2a3443289190f92 0x7164318775083a) (w 0x138449d875b1801 0x2a4c55086f3126a 0xbac18388650986 0x7a471887c9083a))) (q (q (w 0x3fc19782cb03ae 0x71443388d90526 0x7162b3829310c6 0x1dd615883071359) (w 0x396a431c629118d 0x46441541c5838a 0x10543a648c78226 0x287c44949198826)) (q (w 0x287e0cd87ca9263 0x24c2575cc651905 0x39643ce8a93031a 0x28c4154931883a) (w 0x28b2600c0eb01e2 0x31963ce8e59031a 0x1f02681c50d0e99 0x1f063ce82eb1cb2)))) (q (q (q (w 0x214131825d0419 0x33c4198882b0c4e 0x19b44d583849c93 0x392e35a86bb11b6) (w 0x3894727c4ed1bb5 0x22141f18d3311de 0x2a344d987510eae 0x7d41064d33883a)) (q (w 0x39241878085047a 0x17a467882951056 0x39261ef81cd0566 0x3924731c0cd1575) (w 0x2f52724c19f0a0e 0x15541ab89fd0e02 0x2b6c14a830f048e 0x17bc0e6841d0566))) (q (q (w 0x39244334e6585d6 0x203c40082eb1a66 0x398c6514d338bde 0x203c26189311a66) (w 0x214415493190a6 0xe22651ccf10292 0xf9424c8d710776 0x17dc2da85d916ee)) (q (w 0x116c17f83710bea 0x24ec506875b06e2 0x24d42618a8d110a 0x33456986f30df2) (w 0x1e740cf83df1946 0x3fc084810b021a 0x200420e88531262 0x399415b4499901e)))))) (q (q (q (q (q (w 0x1c5c4e44931839a 0x24c45698cf191b6 0x24c620e84b5032a 0x155438b835713f9) (w 0xc3c20882470a4a 0x2b6c65d82950efe 0x17bc0e682b70566 0x139c3384d33896a)) (q (w 0x17d42fb83c505ba 0x1d6c4a6816d17b6 0x236c49a867b0e2e 0x3345698d570dfa) (w 0x1e7417f81951a66 0x24c407f81090216 0x200420e8499096a 0x31b224cc1c5101e))) (q (q (w 0x1dfa338c3e306da 0x164c55f493180e6 0x1ca43b48ad098db 0x2f541b887051356) (w 0x390a568c31b083a 0x140c27c874d09a6 0x18ac0e682b31c52 0x8341568c6a9a67)) (q (w 0xc1c2c381eb0f5e 0x17840e688fb0c02 0x129455d47af8c56 0x20ac03f87af18d7) (w 0x219c69980cd01e2 0x21943e4880f15a2 0xa1c15747af87be 0x13ca3e0c7c1057e)))) (q (q (q (w 0x1a8c38887c10636 0x356c1f084c1095e 0x63464a8c651c96 0x1ebc72c879d083a) (w 0x73440788010a32 0xd5c67884368d47 0x13a443384b71c5a 0x398c0ca8c2709c2)) (q (w 0x1a8c429841d096e 0x296c1be46a390ca 0x7ac0508063055a 0x96c0c34063860e) (w 0x88c0f580a1041a 0x181c30285890a56 0x149c600874c8143 0x171c05084cb09a6))) (q (q (w 0x22ec0318b4d055e 0x328c078882b00fe 0x7341ef87c9033e 0x155446d8a2e80c7) (w 0x30dc292857d0e2e 0x2b6c65d877f0822 0x2860e68195096e 0x2840668cf10875)) (q (w 0x214c25b841d032a 0x1e7422a80ff00c6 0x126443286a30212 0x35c2031c1c5101e) (w 0x44c38940a18216 0x1fc08c88ba838b 0xe7c5588646855b 0x1fc376437d90da))))) (q (q (q (q (w 0x159c03143df810a 0x126631f8d6c80c7 0x2f541c484e30141 0x38941b8886b10da) (w 0x1b343a140a1883a 0x2f544ba88948a4f 0x1c466bd87088d47 0x1ebe1bc81e50589)) (q (w 0xdf23e0c1e50c7d 0x4f21bec8851276 0xddc4a94045808a 0x1572517c4e70806) (w 0x361a52dc59703c6 0x18c72d4ad18afe 0x2d36293834080c7 0x189a600c2710681))) (q (q (w 0x28341c845a18b42 0x1ca43b48618986f 0x167422d87051356 0x1d3230cc37709de) (w 0x340a64ac4f90a06 0x362c15f4ca38a2a 0x1c2438286bd0e52 0x25d44e04cf197aa)) (q (w 0x25d6277836d11ee 0x166a4e0c31d1ca1 0x4646ff4d0384e2 0x356e411839e9a67) (w 0x35ee4328b1700c5 0x61c16682691321 0xcbc283811b033e 0x61c13486269323)))) (q (q (q (w 0x362e261864c9b0f 0x219c4c88dff8f3a 0x38a603188651af6 0xe12716c681037d) (w 0x1abc442866d126a 0xa2432743858d4e 0x18c4328e29101e 0x250c333813a9c53)) (q (w 0x390e6af80290042 0x38a25f7c31317dd 0x248c6544e298ace 0xc6c724c2bf0d6a) (w 0xc4c2da86a29c97 0x75c39482d116ee 0x10745ea8c750e0a 0xc7434346a38b26))) (q (q (w 0x71608c81c49ca3 0x396e08c81130ddd 0xd42714ce290c6d 0x39c7304aab9556) (w 0x39964938ca89cc7 0x38a2733c2891362 0x4ac3764e298ace 0x28340504e69824a)) (q (w 0x28637986f9110a 0x130c65488cf1851 0x12fc25689169cd7 0x102c530886a9cdb) (w 0x21ac2da86e294c3 0x13a4371c7f906e2 0x1da46eb4e6f8b26 0x39c638289ab0e52))))))) (q (q (q (q (q (q (w 0x26c425b818f1379 0x39ce39e8d00937b 0x1dfc73ac27f15d9 0x384273bc065010e) (w 0x214c7148e798a0e 0x35ee3ce8d7b10ce 0x203c1448e651625 0x18c432841d1af6)) (q (w 0xec1098c0e9af7 0x313e2058c4e981f 0x22ac6734e2980c6 0x38a46bd4e659366) (w 0x1cc13f89709af7 0x39ee3bf8e29832e 0x6a427d874d082a 0x4cc24685470a82))) (q (q (w 0x35ec6c58864891b 0x46c4074d7b80c6 0x39f60848a2c9b17 0x369a6bdc5671af5) (w 0xfbc5f84da786f2 0x75c6d688949cff 0x22a45bb85630b6a 0x3a062c983711276)) (q (w 0x33cc0e482830419 0x91458041c9810e 0xc4c71d86130b12 0xcc07e80c10306) (w 0x3f410280b481fb 0x75c2b187290ece 0x1dfc0438cbb0392 0x164c74087371a02)))) (q (q (q (w 0x14e4298852b06e2 0x18ac43387c90866 0x22ea07ec19f0236 0xa7c08d80fd1cee) (w 0x116a07ec62b10ce 0x72643383711ce2 0x1e7407e8c4f10a5 0x2244010838e81fb)) (q (w 0xbd417686bd141a 0x10f464d86fd0df2 0x1fe2102c2891256 0x14c6276852b8bba) (w 0x43408582051ae2 0xdc42c9861919e2 0x39c102c31b083a 0x203c03188919052))) (q (q (w 0x24ae0318d7b01fa 0x219c3158e6710a5 0x107407e880f1256 0x399a07ecd7b00c6) (w 0x194419d492b883a 0x32ee36d85aa9603 0xa9c15482f5037d 0x33ce1448e488553)) (q (w 0x88a64dc2f71935 0xa041114e49813a 0x1e4443b4e718506 0x1c04023813a8f23) (w 0x390a023c1070cce 0x3194155828d0982 0x4cc41482f71952 0x38420e838501c2))))) (q (q (q (q (w 0x13b4277806301fa 0x35ec429862b10ce 0xa9c7228a0a98cb 0x1bc6ad4a0b81c2) (w 0x28341c4838f080e 0x10746b8843d0df2 0x390e22c8d5b8206 0x3f4070882918ca)) (q (w 0x219c27684ef00c6 0x31966bd88530c56 0x1a0c1558e351465 0xefc1cf82f7031a) (w 0xe1446d843d0876 0x31940008107008e 0x18ac43384ef09da 0x20a40fb841d10a6))) (q (q (w 0x18c07e8d7b01c2 0x11e5a784988003 0x1644522892b101d 0x12cc28d873d1a3a) (w 0x107409c8a2d0cd6 0x138407088290bde 0x66427184e700c6 0x13a443385e101fa)) (q (w 0x390a1c2cd7b0002 0x139c2718385020e 0x3f407088290002 0x63444c400180c6) (w 0x394465c438581c2 0x1bcc49d88a91886 0xa9c21e82f505da 0x3840fb841d1416)))) (q (q (q (w 0x214c315886700c6 0x40c41480011af6 0x126607e8109020e 0x24d422d8da90879) (w 0x107435386af110a 0x1fe2341c0e11052 0x40c34184990b72 0x18ac4338063070a)) (q (w 0x3f40008d7b10a6 0x214c31588670a56 0x44de80011af6 0x6031841d01fa) (w 0x79407ec37913a5 0xc5418c8d48870b 0x14ae13f8c348933 0x18a341c3151c09))) (q (q (w 0xc6c679492b81ce 0x10ec1f08e089417 0x221449a845f092e 0x30d665486a70d5e) (w 0x362c1448829083a 0x219a632cd8b1416 0x31ac66b46a38d46 0x178401d8b2b0426)) (q (w 0x203c27087c90d46 0x30d201dcd7b0002 0x319401d82891416 0x20a4031841d1256) (w 0xd6468e403b8f3a 0x164c36b87370712 0x17bc2a183fd1d02 0x1bca351c8671052)))))) (q (q (q (q (q (w 0x1a8c252843b1d02 0x107443384ef09da 0x39c73c819f09c2 0x34fa351c459101e) (w 0x219c64e8c358bc2 0x10ec6b884a509de 0xaa43578935092e 0x326c1ae86450d02)) (q (w 0x434085819f1256 0xec07f86a30512 0x18c0fb841d09c2 0x1e7400087c91052) (w 0x1e7201dc8531af6 0x34f40e442a99b16 0xaa44078853083a 0x1c243588ca88393))) (q (q (w 0xaa614480ff10ee 0x18c01d88910391 0x6b465446a39af6 0x32720d6c4a501ce) (w 0x141c47d8601048e 0x6b435188670bc2 0x72414482a9033e 0x1f24031841d0076)) (q (w 0x214c6bd879d0002 0xec73180628077 0xaa608d8c0e8393 0x1f2440781c910ce) (w 0x1074733879d0002 0x1d0a01dc03b00c6 0x374433241c9995e 0x634070841d0272)))) (q (q (q (w 0x3844148d5a8d47 0x13b43518459020e 0x35ec69e886709de 0x18c01d880f10a6) (w 0x38a40d0877e8d47 0x84155448d891a 0x1154219848c9123 0x1236070885305ee)) (q (w 0x5bc01082311aa1 0x1ac433d813f0556 0x129421d86fd0cde 0x22640818107091a) (w 0x20a40fb841d0d46 0x18c17b80e10002 0x219a118c03b031a 0x26f427084e916ca))) (q (q (w 0x35ec20e880f0462 0x6031803b0002 0xcdc38486b11101 0x3846ac88770f22) (w 0x268a118c1090512 0xa240c68ca9140a 0x18c01d8001091b 0x24ba01dc5670003)) (q (w 0x121c2a246a38822 0x1b8e2c986e28f23 0x19bc43bc18d0271 0x220620e8bd50e12) (w 0x3f21c2c10d0709 0x107473740fd83ba 0x24ae03a886e9133 0x135c1d5849d17e1))))) (q (q (q (q (w 0x26f61fc8b2a9347 0x180a607c5e10c42 0x180e15b82b10b8e 0x17841e989a30c09) (w 0x319639e8d549347 0x1074388c71117a9 0x35c2635c0e100ee 0x2ccc3f54c9b868e)) (q (w 0x33ce6f18748995f 0x27a671d830713d1 0x2ca26a8c87315ce 0x2cac19883071c36) (w 0x24ec4548cb89ab3 0x35c60fb85689973 0x28726bdca050555 0x259419e8d8b91f2))) (q (q (w 0x38ec6304da98636 0xa2c3604c6183fa 0x29e2360c5bd051a 0xca470b4e059c76) (w 0x23ce1b888f29c13 0x61a474c18b11d1 0x168c51a4e179c76 0x38d62708b649c37)) (q (w 0x11a721c11b02a1 0x40c337871700da 0x28b437e88db020e 0x384a023c41d0876) (w 0xeec088406d8a1a 0x394665585ad1c8b 0x2842733c6b11bc5 0xa2c48b4a118332)))) (q (q (q (w 0x39e660b87a09cef 0x76c333892319e5 0x1c4453e813f020e 0xbdc13d8077031a) (w 0x20c420e8e791d03 0x39c627885710c2 0x8c469e87ac9cf3 0xd7436042318f0e)) (q (w 0x250c3948de31952 0x1c2438087050d62 0x135c66b46c185ee 0x2fc413383a10756) (w 0x116c2708d1317a2 0x1efc42783710d82 0x178420e8433103a 0x386e6078e1a9287))) (q (q (w 0x129422d88bf1149 0x10741188cd706e2 0x250c70d8c170bc2 0x32a2118c9431962) (w 0x1ac449d8b770b7a 0x22fe45286fd0de6 0x34fc658c2df0615 0x22fa47dc5e111f6)) (q (w 0x2f442c888fb094a 0x250c11884e11a26 0x251c73f8d128463 0x250e24388fb8a0e) (w 0x313c73c80e70461 0x17bc2468e388463 0x250c3c4448d8fbe 0x178462787df091a)))))))))) (q (q (q (q (q (q (w 0x37e2118c2310fd2 0x3914655448d8afa 0x1cf46f18e509c73 0x9ec37e86f90d62) (w 0x38ec1708a789ca3 0x180430285890616 0xc4c22188949cf3 0x39e42e385d514f2)) (q (w 0x129417b8e810f2e 0x13b44048e51114a 0x164c371820509de 0x20743df884f04f6) (w 0x107411885ef1132 0x1dc0c689708887 0x356e0838d5a9cf3 0x183c19d4e7f89da))) (q (q (w 0x9ec37e8e510d9a 0x15c44848b389d07 0x40c64d49098ade 0x1dc4408af1020e) (w 0xb4a742c371083a 0x1cdc170893b1772 0x15f42c485ad0446 0xb86300860519ae)) (q (w 0x162430482430aa9 0xb842e185e50446 0x16b40eb8c4c85c3 0x18242e3857d05a6) (w 0xb846b5832b0c0a 0x10f45ea835701fe 0x81472886c10f1a 0x129474280cb0f0e)))) (q (q (q (w 0x1b8c45f84ef09da 0x9ec48483710b26 0x32a2170c41d0bde 0x305c170432b8512) (w 0xb8607382310886 0x305c3c48d5b1101 0x1b8c3ef84ef09da 0x1f8420e83711cde)) (q (w 0x39c11882e10fae 0x16cc1ac81108463 0xb86506873d0712 0x18a43178c4f10ad) (w 0x4444c48b008887 0x399c3a145e58d4a 0x179613d85b10bca 0x38ec111829914f1))) (q (q (w 0x22fe293833a9103 0x89408889890b5a 0x1dec0ce8afd1102 0xbdc35285e5081e) (w 0x1e5c452811b0982 0x13b44048e851ca2 0x1b8c10284e109de 0x20743df884f0b26)) (q (w 0x18bc2f7841d1132 0x2ada102c27b0886 0x110e20083e30b32 0x81255bc4070711) (w 0x387a102c23101ce 0x398c3ef4b0184e2 0x8c431487e90c5e 0x123445c4205840a))))) (q (q (q (q (w 0x298438284a50e7a 0x8c61b8840b08b6 0x1fac39b893b1be9 0x2f442c8832f1956) (w 0xdc411884e11a26 0x107420587ff0bde 0x313e6618cae8463 0x17bc62789430f15)) (q (w 0x1fd43ff86290bc2 0x8143e9841d0462 0x1fd44a18e0e989f 0x17843148c4f0462) (w 0x8c610287d30ffe 0x107403b8d5b0e21 0x383c1b887ed0fee 0x1b8c2768c170f16))) (q (q (w 0x8c422188990fea 0x107410287d304f6 0xbdc0ca88c2840b 0x16546e442319362) (w 0x46c7158a449187 0x239c1a14943865e 0xa92627c19b11cf 0x36bc1554caf8376)) (q (w 0x81417b87fa9987 0x362e6c589c69ab7 0x8c613d841d0461 0x18040cf85891939) (w 0x34f44078289035a 0x2f5443580ff09c2 0x18ac74086c10f3a 0x17841b8823110a6)))) (q (q (q (w 0x1f24414885910ce 0x81420e87fb0fca 0x248c50e82a6835b 0xcec36186c51152) (w 0xc6c6d782a68463 0x4445b946c18512 0x330c19d81bb0d92 0x36546f14a1d84f6)) (q (w 0xe1c50e89890376 0x10f41ac86a50bca 0x164c37184ed1d06 0x10740d684431ab6) (w 0x1fec41488590bde 0x6b610287e504f6 0xe1e10287fb01ce 0xf4207ec10d01f9))) (q (q (w 0x142461e43d1806e 0x2876149876e8bcb 0x244a250c4790941 0x11d46d249138526) (w 0x71608d81c496e7 0x36121a5c34b104d 0x389c324482788ee 0x278626189e0987b)) (q (w 0x2b42051c00f0145 0xd246d34ad18ada 0x1ebe08687ae8693 0x2daa461c56f1185) (w 0x108c6ab4b6b83c6 0x1dd671387749987 0x37ba338c4010ce1 0x18bc54c4347868e)))))) (q (q (q (q (w 0x28e1d580a29533 0x253a1a3cb39068d 0xb32023c41d008e 0x74407d8e3b017e) (w 0xa4c37b8a070562 0x2b941978c5e9673 0x2ce2572c2930c52 0x1c4407f8ae7060e)) (q (w 0x355e3e887a100ee 0xc1c37b81d11101 0x355c489895115ce 0xae457287d10fd2) (w 0x2206102841d0866 0x2846abc4b71149 0x305c43088570816 0x1fa44098b330f42))) (q (q (w 0x3562050c801083a 0x10744a74d5b89c2 0x36561b88a109b0b 0x20246d2c5071ab1) (w 0x36563d686291b2a 0x356e25b8d5b14c1 0x36543c68c231012 0x1eb6314841d0f5a)) (q (w 0x36563d6841d1665 0x65413d840b0e39 0x14644d184b705d6 0x1e5a6d3c6290866) (w 0x37d26d7c7871b4a 0x1c146e4c5910e52 0x1384198886b146a 0x1efc4d18d59060e)))) (w 0xdc46d38daf1846 0x107421987ad1b2a 0x3d6c0a10c52 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116985623434682453),(2,25994340335139282386731012),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(21,7674638256168252850309),(29,92915846799445),(34,6937351691901245574968838457573383),(35,17614238565688954029336907846244311060),(38,2619680866042317520900),(45,13826056335),(49,761166616981053492),(54,9408843893572164190248),(75,999887088273317903),(77,539804728798110070748749037703),(80,5152358512249750332629209655713812),(81,999912927468396679),(82,113260906021007),(88,1148538315999994054),(94,12544200348019135275027),(98,279256165937225769),(99,100067639189659),(100,14161494171),(101,548888),(126,3210102794234831904775),(135,1992356458997481521156),(136,37480722203628425615786028),(175,1441185968840515605),(192,67103426629303556386209934),(211,3456759799952514301659015063176339587286056964),(212,9445746396616225054880),(213,140204444491991),(214,9334863241594775707668),(215,1144052860529148120),(223,1315075283132653572),(224,1315079681179164676),(225,1315079681447600132),(226,84122774044726),(228,202863922249760),(243,10846928735012546469894),(248,9187446939736908038311),(249,95668787273862),(250,100067236438150),(252,130868507639794965915516969),(253,4685720719092762279944),(255,89471283784231328468238340),(258,9335173996571569872981),(264,1580821747216007212),(270,3579082699059235029000),(272,4686022485559650959430),(273,102266259734690),(280,38386863039906499495591956),(284,126034501461787381667758092),(285,97318457376933),(297,1396146124410445839),(298,202315508604967),(300,128452426897000134244352014),(306,7047444454062500708488),(308,1958031),(334,837769598330101906),(337,11363464595622852853780),(340,9445881484260926570649),(342,1013428674756812935),(354,26297162157932335384018966),(366,155039394127890),(368,70617752517719408252012950940157345836),(369,1711437685778554933),(371,968391031027835033),(387,1139514621721690274),(390,16912982196),(392,572025879401316400),(401,38085074311363111413989420),(403,1148522920622260386),(405,169330495381557),(409,3579091739246187642912),(418,80273342496835),(419,123324010841229073163264048),(420,32039855025575894636969988),(421,32039670540121858879045636),(422,24026013763),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(431,1459212463857246212),(436,8707881132868618190980),(445,8191322758109539254407),(446,562164084391951078835256411449327188328452),(447,13826056326),(448,14362927238),(450,391858251249369095),(451,1139509673046237269),(463,15053020595190753755202),(465,923326993851793540),(467,572025875844112409),(468,932334193106534532),(470,4686035998005988294681),(471,986377388634980484),(472,1333156202632519688),(473,119860593524899),(488,13221855373),(489,1148557009912176828),(490,16913375373),(493,13209454077727453339680),(495,9297920205609078169724),(497,227057674674255),(499,1842030525603495980),(500,128452427041132916653998094),(536,1612476690469732439),(540,12544200349122673803284),(545,69824827482160),(564,7933050320630171631750),(582,202326044966953),(587,1531276106215890964),(588,262463237929061735117369688068),(589,6567725519855788933144),(591,972861642218995745),(592,999917329071923353),(620,138553499295956),(621,623989487689483388551901577412),(623,1585336894333050965),(634,311992929939422362203222278210),(659,3023169),(661,202317388062737),(664,8523571287),(693,572025876314030128),(698,2150098843603716468584700197396484),(699,1387177408666705956),(700,1396149973305188390),(701,1720444884831969359),(706,1639378441399271468),(711,1121518367436087446),(717,1657394489108856879),(720,9408965499558397722799),(721,16040706222),(736,15385134050510213890067),(754,1148538315932745878),(756,140204578349204),(758,1144052860663316666),(769,1153060605445709972),(780,572004986935435326),(781,1157563659545428159),(796,1751936540138848260),(797,1531277205324840980),(798,1769950938648330244),(799,1787965337157812228),(800,4612100396326377136148),(801,1751958533056086060),(802,1823994134176776196),(803,1842008532686258180),(804,824258248483979412),(805,15385147558008749203476),(806,563000536660877337),(807,68725181423666),(808,176478864670768),(809,1860056471401062438),(812,3318029),(813,3481873),(814,3514641),(815,3547409),(816,2629943),(817,4685909893919564873760),(820,3449113),(822,3514649),(823,3547417),(824,69824827482120),(825,3318043),(826,3416349),(827,227806659927749087301925502988),(828,3514653),(829,3547421),(831,3252517),(833,1819512527802261548),(835,262460819745340580137078677510),(839,1589797059492626440),(840,3481897),(842,3547433),(843,1769972931565568044),(844,14352044320389790793794),(845,1783483730447679532),(846,311992929976338370547801489474),(847,1819512527466643500),(848,990910129817165977),(849,3579060210200035459089),(850,14942340130748496445506),(852,4611965271844411719712),(853,14020088513049064480837),(856,3547445),(857,2548009),(859,3449143),(862,3547447),(863,1445681871416770568),(864,4685743240939995267092),(870,3547457),(871,3252549),(873,3318085),(874,1139534415213011092),(877,3023177),(878,1481734860644696132),(879,3514697),(881,69825297309778),(882,80273342496875),(883,14610298737421724516418),(884,756685010740740136),(885,954843394345042004),(886,1134987379439861884),(887,1143994578694602878),(888,963850593599782998),(890,1535761561820725280),(891,103366375415972),(893,1950092727203282982),(895,4686035998007800537158),(897,1396185707164639270),(899,65289853518020815199871124),(902,12876304794493026664514),(904,3210102777740278267912),(905,819735405523927094),(910,3579082725449863135264),(911,684627416702812184),(913,77077802650529023699435670),(915,3449191),(916,3481959),(920,1396149973036507155),(922,1008886589873487968),(926,3481969),(927,940899719710343969995888762940),(930,1860053722890649650),(931,51177427936563469212387987540404125700),(932,51177427936563469212387987541813526534),(933,118209782243481),(934,136354073264332),(935,7859200285143047807127),(937,209464347951152),(938,11843372695856515293204),(943,1878109352683544596),(944,1116993323170717828),(951,959366238378991749),(954,860287046576881812),(958,210015244632123),(962,815235655193903188),(967,9408960992110882447510),(968,77380439947316950446899353),(973,104465887019047),(977,9445872495206566863053),(979,118761685434515),(981,968389374981496855),(982,42041886137354158138407953334291210260),(983,391858251719172103),(985,117110136447123),(986,544758907138954726934582444164),(988,210021687222394),(990,436899746087698440),(992,14647012062339977592836),(994,9408663734191759048854),(995,68727664812094),(997,1585320401322639377),(999,138553499295951),(1004,7859069664260307075112),(1009,1477224662806372377),(1015,815249400431542405),(1020,69827176415319),(1024,1491011),(1025,68725651120160),(1030,175926021685289),(1035,55314555042511816999641128),(1037,38386863152510234679238678),(1039,972895731105456151),(1041,15089828501747556081668),(1042,103366241173637),(1043,1121518367436087502),(1045,136349240836228),(1047,27808430103891370167140360),(1049,436895897662726152),(1053,1711436585125765173),(1059,1639378441399312428),(1064,210015244755038),(1069,202316515500080),(1071,1585335794821480473),(1073,1148557009912299708),(1077,188022797295698),(1078,1540284404713799759),(1079,180326417088520),(1080,2892057),(1081,104465887043734),(1082,1720444885033271358),(1083,153933305790484),(1084,114860497212369227316109380),(1085,115465033918152339079282710),(1086,1265571974269681686),(1087,11363577188362718978073),(1088,626472922262938434755248168980),(1089,9408812373322977894598),(1090,3383639),(1091,2810185),(1092,3383607),(1093,18740379517029239962648584),(1094,3416445),(1095,4612122918173945593888),(1096,11363464594521126412293),(1097,10330568524683647590420),(1098,210015244730430),(1099,1153061708313116883),(1100,69825498636373),(1101,1396183508611162134),(1102,12655038445049581330454),(1103,15237433991081979469849),(1104,77380587521268441148989588),(1105,1148557009039925468),(1106,1531274456680013844),(1107,1148536666665402521),(1108,3383679),(1109,3137917),(1110,954847243776589908),(1111,4612235516961729675312),(1112,572025879401300048),(1113,1387141674136125465),(1114,169330361147417),(1115,1148557009912430812),(1116,8707854093673433104436),(1117,1013428673683046536),(1118,8117540287063797440665),(1119,202864056565808),(1120,227799103071384261606997393420),(1121,4095582550115855319084),(1122,12950091770787864870978),(1123,136349710737540),(1124,1589822351347433494),(1125,1585336894333083680),(1126,1724931989905735712),(1127,3121461),(1128,1148536666665402518),(1129,197368176328726),(1130,1400652473018236948),(1131,140200014823574),(1132,140200014921878),(1133,3416405),(1134,4685909891720541782036),(1135,29319919473858824393400328),(1136,29319919527919614859722784),(1137,3514721),(1138,2892097),(1139,3579091732649117876256),(1140,175934679556156),(1141,2629941),(1142,15827743316089871400992),(1143,3449173),(1144,1121520016703504534),(1145,572010484828921897),(1146,1153061709319864508),(1147,1720444885033271351),(1148,3137857),(1149,633902378470293671466413785241),(1150,3121511),(1151,4685720720192743718944),(1152,1860020734655873062),(1153,11363577185613537116185),(1154,6198795141428650868776),(1155,4685968444013859553328),(1156,7181361200),(1157,1116976830227316788),(1158,1153060608666992819),(1159,9297848145814540156980),(1160,9371635122109512581172),(1161,100617461899397),(1162,1855536379099480096),(1163,262470492037476332793191841836),(1164,1117016417277452433),(1165,117110606307475),(1166,855784545856987271),(1167,175934678630432),(1168,103366375415956),(1169,3416373),(1170,1265544484197122068),(1171,2793781),(1172,25692699239112873404039188),(1173,1477234008789426193),(1174,3210102798083458121750),(1175,3579060210201847570464),(1176,136349105725449),(1177,29319845709414273399390228),(1178,3514709),(1179,972895730301034646),(1180,1013428677844189334),(1181,3383655),(1182,1720444883154198590),(1183,8191327264456335212694),(1184,9335052421375286984858),(1185,9408965499556786864281),(1186,1148557008301629628),(1187,9445881507353825247385),(1188,572025876313931808),(1189,84122774044758),(1190,85838345315539250143461388),(1191,29319919527918515347783700),(1192,9371635123209427206198),(1193,29319919505397767626555414),(1194,4612235510911798231065),(1195,1391681012522254396),(1196,37783433282875301464145940),(1197,8302034750497363517593),(1198,1445688469291941908),(1199,12986944728738600452113),(1200,972894631594459269),(1201,1396185707164614694),(1202,4685743240939793858592),(1203,3121473),(1204,4686035995257343541280),(1205,2531625),(1206,2287612460464636952584),(1207,1387154318989631508),(1208,2213825479221123907592),(1209,3449175),(1210,4686035992510108131383),(1211,1013431976379195575),(1212,3449161),(1213,2892105),(1214,999917328870719671),(1215,3579091732649788833800),(1216,1153061709319880926),(1217,3137847),(1218,123314344747336099095494722),(1219,51509734935508186912649946079026003972),(1220,1819524075560099884),(1221,3449129),(1222,1661854653530554376),(1223,959382182504931349),(1224,140202833535129),(1225,1724948484660625468),(1226,37783433305411993916112928),(1227,37783433305410893599178784),(1228,72241508932129015689560210),(1229,1860016886029533206),(1230,1387141674270367780),(1231,11990861078954968186946),(1232,100617461989524),(1234,2793801),(1235,1396149973036736550),(1236,1724931989905834064),(1237,3514711),(1238,1135012121605980308),(1239,12986944727638082101280),(1240,1531277205324841013),(1241,1711437685778513980),(1242,193520556818464),(1243,37782916796576829731733536),(1244,194067963543584),(1245,3579091739246321958944),(1246,9445881522748531531966),(1247,37783433354950489835978772),(1248,14094753694022032130095),(1249,1823994134646661126),(1250,2287666510258040504352),(1251,2287666510258040471572),(1252,193520556802080),(1253,38386973855493775927328800),(1254,77380661294713593589498018),(1255,1445724208050831420),(1256,4612235516959112167456),(1257,26297162157928486757777430),(1258,208915598884909),(1259,563017030140936224),(1260,2951794330158475034632),(1261,436887649513685000),(1262,14020088513050339409969),(1263,1589788262325714952),(1264,562996686692442132),(1265,114860497212360430753120276),(1266,1477234008789426201),(1267,193520556802073),(1268,9334912789443322953890),(1269,981901280825409620),(1270,140754200223957),(1271,54407860551667615931891737),(1272,180326417088580),(1273,13209264933137824538662),(1274,767599902602380218662916603942),(1275,15200680126069894455316),(1276,1477219165248233497),(1277,1148557009174143198),(1278,15385147558010427047996),(1279,194071184932912),(1280,3984933619668022067232),(1281,194069171585092),(1282,2531609),(1283,103366375415941),(1284,99517749108884),(1285,572003885611655190),(1286,3481929),(1287,1481701871268839432),(1288,436887649513578516),(1289,1481731012152557588),(1290,1139548159443697837),(1291,154485544845344),(1292,92368640614409),(1293,29319845686869884097691656),(1294,959367338091946117),(1295,193520556802065),(1296,12544222866021097775172),(1297,9187437930889862357145),(1298,26297272838392927807021076),(1299,100616454529047),(1300,196821104771110),(1301,140200014946454),(1302,27808430166941764950343700),(1303,436896997912608790),(1304,2629913),(1305,2213825479221123923988),(1306,1153061709319880894),(1307,1261025489527668741),(1308,436900845599326216),(1309,1396146124611698710),(1310,8191327264457878585478),(1311,1540278906014556182),(1312,2213825479221123923976),(1313,4686035995257209282592),(1314,1148555359906676919),(1315,15790975927630359339028),(1316,554660008236449400930075508872),(1317,990910679572709509),(1318,762637562979131893020652642354),(1319,9371909852130196578344),(1320,140203706269883),(1321,1387176309222187028),(1322,3579091736498079531030),(1323,62870046267194771252543621),(1324,972894631594598548),(1325,196819158491183),(1326,972861642219094049),(1327,1711436586065240109),(1328,436900847076171858),(1329,720660063086346249),(1330,1441185969645813777),(1331,1441184868859117585),(1332,99517748904069),(1333,16912982191),(1334,162730472685576),(1335,2582850441485029261320),(1336,68010194893611054185111712),(1337,972895731307806868),(1338,175930249445401),(1339,175932665479228),(1340,104465887019161),(1341,563017029469773877),(1342,1771072099553707761684),(1343,1333091880732508185),(1344,196819964026950),(1345,1860047125082587158),(1346,1531292598621872148),(1347,1531292598621872153),(1348,140754200305879),(1349,180324604715016),(1350,572025877857714196),(1351,4686035992510107975700),(1352,210015244730462),(1353,1531292598487629844),(1354,4686036005155095838768),(1355,4686022494356482277446),(1356,139104932864213),(1357,187472101801992),(1358,1013430327178879174),(1359,1117010917370028164),(1360,3468402264857574031380),(1361,1153061709118447799),(1362,3615953696699328020502),(1363,4058675554468357259286),(1364,4686035991410395021337),(1365,7342628397935618048132),(1366,5192920848324896149784143857320140),(1367,1612476689395933222),(1368,1612476688925908999),(1369,7785350250207089180806),(1370,14094924830807066984510),(1371,180325074911300),(1372,972869339471618183),(1373,414379000178327572),(1374,7969808689242353901701),(1375,196820836663366),(1376,1711437685778456636),(1377,9445746394416664543327),(1378,76473265944736015861588117),(1379,9445746394417134698656),(1380,968374536138596406),(1381,972865490711134341),(1382,1013431976379195542),(1383,124257968619629),(1384,37782953658532082238308398),(1385,1531305795311542354),(1386,7969952822025031950489),(1387,572025878461677616),(1388,124807187701924),(1389,124806717800596),(1390,262463237744544753136515039236),(1391,130303671771268),(1392,196819964059686),(1393,131403921899695),(1394,9408979025199076122792),(1395,100617462079638),(1396,15385147574503235821645),(1397,29621892683360896284934169),(1398,572004984653225992),(1399,9408852906269715611798),(1400,3136315826187538694152),(1401,100615380787239),(1402,202318663221296),(1403,77681785949494568201404552),(1404,77681785940487368946647176),(1405,100617260679231),(1406,999899734335553686),(1407,9408663735841026490518),(1408,1819512527668027441),(1409,572004986935099414),(1410,77380661434328480908484770),(1411,1134986279256465449),(1412,4686035992510107975705),(1413,116558434312327),(1414,104465887043719),(1415,4685968444563615367206),(1416,9335065929974743187604),(1417,1531292598487629877),(1418,7969952822021810364549),(1419,572025877991956533),(1420,972878135564640404),(1421,1153060609606779077),(1422,1720444885033402430),(1423,138550679412790),(1424,1585335794821365792),(1425,140200014921881),(1426,140200014946457),(1427,138004548583588),(1428,9445881505701738938530),(1429,1153061709319749822),(1430,14647012062339038109700),(1431,15053020599039849799746),(1432,1072075116632156291904443719688),(1433,3210102794234227793940),(1434,130568674428267821642678304),(1435,175925887311904),(1436,7822266264600257511576),(1437,188022327025683),(1438,3023129),(1439,1148536666665402566),(1440,1612342547366469673),(1441,136354408882380),(1442,1153061709118423223),(1443,11437229051169969717255),(1444,1144034165945630846),(1445,202326045212752),(1446,202864056467488),(1447,1585320400853245984),(1448,1261030437799796758),(1449,103366375415845),(1450,12987070831176964505632),(1451,208924121587772),(1452,208915598762076),(1453,12986998773583396085792),(1454,1711436584052031547),(1455,136353871487108),(1456,1720444884831576111),(1457,2576128490155799620174094440783916),(1458,1153061709319749815),(1459,1139542110049312935),(1460,13209264911147591983142),(1461,1612459094592331823),(1462,114859759342597480693211168),(1463,208915598639163),(1464,108209707982415902366040087),(1465,1139534415213011077),(1466,1135029716073300092),(1467,196819964149847),(1468,119687567288490562035482690),(1469,2150158270771006118223683948429316),(1470,77380587498732848476881044),(1471,990910129817288852),(1472,175934544527392),(1473,1477224662940590105),(1474,115465402853036562720612384),(1475,1441221708136013856),(1476,887312492832915590),(1477,1261030437799796756),(1478,1333088032240345093),(1479,14508622630536774728974344),(1480,968378385771675814),(1481,972895727079120967),(1482,1720444884026376251),(1483,76170591758970140204089492),(1484,1819512527466668073),(1485,981902380337037398),(1486,3579091739247529984008),(1487,99515735515187),(1488,1148548762098712766),(1489,74961592143371466979074180),(1490,210560637960224),(1491,999917329072046230),(1492,1148557008368713906),(1493,12617996332616565071891),(1494,7969880736940317376645),(1495,4058598974581048131609),(1496,1333095729023189000),(1497,108207052182773765256364070),(1498,9371914347487110922366),(1499,38388006895683750760775712),(1500,196823789453382),(1501,2941239),(1502,4612235516959716245536),(1503,122408425186410819356295234),(1504,119688342092277903713206338),(1505,1878047779361161236),(1506,1121517267924459668),(1507,13208692997978602389567),(1508,140202162446514),(1509,1148557009912430780),(1510,116010624778388),(1511,14508622639543973983731720),(1512,1148557009912316094),(1513,130868249331327040462462984),(1514,188022327492630),(1515,123159329734855),(1516,12987070831177568526368),(1517,193522435891294),(1518,12617949347),(1519,138000857333908),(1520,999917328869679127),(1521,1265564827913945120),(1522,29319919473846178935898120),(1523,9297978721614351212598),(1524,2287666511357552230422),(1525,226503556464672),(1526,2287643989510520569864),(1527,1860091657988292718),(1528,1153061709118423246),(1529,1153061709319749838),(1530,1720444885033402462),(1531,140202162446517),(1532,1261025489527685127),(1533,1531292598487629849),(1534,1148555359906619455),(1535,999917878962176071),(1536,175926021578784),(1537,170427993702447),(1538,1396146124410241031),(1539,421967748591690496340042742049644080152580),(1540,1711436586065690677),(1541,16040648838),(1542,140754200223897),(1543,1153061709319626942),(1544,139104932864216),(1545,140204444491992),(1546,534840878017641273863835893800),(1547,139104932864153),(1548,9335065929974743072916),(1549,194071185162320),(1550,572008835561701438),(1551,572008833883701280),(1552,123709488251033),(1553,140204444491929),(1554,7969817696441138839687),(1555,29319919527919614859411478),(1556,1711436585126035509),(1557,8191327264458147291289),(1558,1153060609606516909),(1559,37782510954696409440813088),(1560,7969808679346279424133),(1561,7969961814377993674887),(1562,1153061709319733421),(1563,233651590184968),(1564,7969961829224487764102),(1565,972895731106103430),(1566,100617461874836),(1567,118757524643975),(1568,24025776207),(1569,210015244501054),(1570,1661881594988331040),(1571,4058720595962860273696),(1572,7969961801733609947271),(1573,972865490711117959),(1574,202867277873190),(1575,3579091732649117876241),(1576,100617260753049),(1577,37782510954693660795961382),(1578,824251100920053800),(1579,117110136520837),(1580,972895731307823254),(1581,7859128219301800099880),(1582,188022797295638),(1583,855784546461139112),(1584,732915817959602118987337768996),(1585,196820836663334),(1586,233653603672112),(1587,1008927827197329615),(1588,572004984653291537),(1589,3210116303933598277654),(1590,196821105205318),(1591,9445872506202488479932),(1592,8191210153272293900423),(1593,1616862093402554430),(1594,572004987136426006),(1595,7969961830873688367239),(1596,29319919527921814218211350),(1597,4612122917624860639254),(1598,563003284903133216),(1599,14020966716625668907040),(1600,1396163716931960851),(1601,12617964804669589348377),(1602,1387141674270367764),(1603,990910679573217413),(1604,170980635361318),(1605,1585320401323032601),(1606,8191322758109472145542),(1607,15385147560759206117436),(1608,1261037034869563414),(1609,1261061223655587860),(1610,1148554259522642124),(1611,1531277205324726297),(1612,572025876649533493),(1613,32039855016569794759639046),(1614,77380661294707545201705110),(1615,8302025742199402438809),(1616,8302034753247350751377),(1617,140204377366732),(1618,140202162692249),(1619,981897982155882520),(1620,169330495365170),(1621,202317522141225),(1622,1153061708313141438),(1623,11363464594523139973161),(1624,105016045502636),(1625,77379554490087314904318097),(1626,26297162157915840696205332),(1627,972895731106570390),(1628,227057674731558),(1629,180877045629008),(1630,1121520012542247048),(1631,196828621193286),(1632,972894631594926228),(1633,3579078225700204052500),(1634,2287666511357552099350),(1635,37781219506949421613187094),(1636,1441205211233591313),(1637,140754200305817),(1638,53332622893123),(1639,77380661434355418943291554),(1640,8523481155),(1641,9445881507353825247377),(1642,999917878962176135),(1643,77380587633858430155210914),(1644,8191327264457945718919),(1645,999917878962151559),(1646,1121518367436087431),(1647,1148518522240155798),(1648,7969961829222810189991),(1649,119859250946183),(1650,1616862088905768998),(1651,14093884498192760496183),(1652,636377652720728900920893710484),(1653,986407079945396372),(1654,1130525566757953671),(1655,175926021685273),(1656,4058675554467820527638),(1657,6247244621162532862840330308976646),(1658,1153061706366836926),(1659,1153060608667254995),(1660,1747425245675167748),(1661,279252317310812180),(1662,1396185707164639254),(1663,1153061709319774398),(1664,24696963089),(1665,202318663221295),(1666,999919528296767623),(1667,119311306506264),(1668,38387453493361538668937248),(1669,2695489),(1670,175928370511932),(1671,8191327264458147479686),(1672,120411020517526),(1673,1148557009912447198),(1674,999919528296767638),(1675,100616455241875),(1676,1139534415213011140),(1677,96720817879233314876162080),(1678,911161349673136999998436245570),(1679,238048294281248),(1680,140204713124056),(1681,1148557008100057199),(1682,140754200207513),(1683,4686022487209388146720),(1684,9335065929974743187652),(1685,1148557009039925461),(1686,959366238378950809),(1687,1013428675696337044),(1688,999917878961823879),(1689,1134991228871409788),(1690,194070111248466),(1691,999917878961578119),(1692,1720444884026613847),(1693,2576128491667288936085707345477676),(1694,140204712927415),(1695,1153060609606779053),(1696,1022438075987951764),(1697,1585320401457225760),(1698,1121515609998917656),(1699,3579091722753513226272),(1700,262463237744553761983627837444),(1701,196819158351879),(1702,25691961333321128002977817),(1703,1134986279256858705),(1704,1139511323186708630),(1705,139104932864215),(1706,202317522280496),(1707,1531277205459083284),(1708,9445881522747390468258),(1709,5192928284426099714087144827560018),(1710,1008926177124515936),(1711,262470492037476332790507159556),(1712,196819963764774),(1713,999917878961954963),(1714,1153060608667254963),(1715,68725315903541),(1716,6247145584145743035067464222392326),(1717,12685050031),(1718,119687567288493311217205314),(1719,77078245444448234050519202),(1720,2031657),(1721,1860038328989442089),(1722,119989097627488584571437060),(1723,11437373172956055117849),(1724,7969952809929397239961),(1725,1265544484197007380),(1726,202318663131184),(1727,1396149973036736553),(1728,210015244755006),(1729,10330559516384411435016),(1730,29319919527919615060738068),(1731,9408965499557256626326),(1732,1531274456545263621),(1733,794795892084254042984733212692),(1734,130881457479332284045107220),(1735,1950287893336072245),(1736,1333095729492992008),(1737,180325746081860),(1739,1148557008301703358),(1740,7859051647112414560389),(1741,12617996332616565317651),(1742,1720444884832075831),(1743,972877036053012627),(1744,7969952794534355320979),(1745,123709488275609),(1746,9445881522747591794850),(1748,4685896366076239069216),(1749,1842030525804879918),(1750,100616455266367),(1752,9297996782198054027428),(1753,563003285439946777),(1754,3578947599867580825625),(1755,309517049676330112222436499502),(1756,1441205211233648665),(1757,1711436585126027349),(1758,15976740392965643886630),(1759,999917878962077849),(1760,1121518367435964569),(1761,1333091880732491801),(1762,227055460081702),(1763,13826056359),(1764,1914161237970051113),(1765,11806154924345126027285),(1766,69825498636320),(1767,572025876582424629),(1768,227054990278678),(1769,2150158270771006118241827434078247),(1770,210563859464279),(1771,14094924861596077383774),(1772,67103352950426298196705430),(1773,6896281735733863701920085933465606),(1774,1333091880732368901),(1775,100617462005910),(1776,1008906931979452512),(1777,1387137825308483604),(1778,1720444882952634415),(1779,1139534963693428900),(1780,119688268305299409180672066),(1781,95668787273871),(1782,77078245372382394145046678),(1784,12752183459),(1785,12617964804669589348371),(1786,1612349144436236329),(1787,47193029724323313617888397695094226948),(1788,202317387923497),(1789,208924121587804),(1790,732948758863401412310371450884),(1791,1116976278860898357),(1792,981897982156111924),(1793,465527215438950561632823577518010874216470),(1794,824256599887724697),(1795,17614218290707897049534109230584750124),(1796,140200551743650),(1797,1008889885857849365),(1798,1143997876692230165),(1799,98966247743509),(1800,1153061707239055513),(1801,981897982156013608),(1802,1657385141381210181),(1803,67102135271651103980306574),(1804,8191336241416805433486),(1805,1153061709319487662),(1806,114859316620739711664037924),(1807,1819512527668027438),(1808,1135006070466060309),(1809,8264952076524132671509),(1810,1540278906819895303),(1811,12148039828),(1812,32987026718737),(1814,1819478441398149124),(1815,1153061707239112815),(1816,103366375415977),(1817,140200014921751),(1818,1153061709319430239),(1819,1747420847360221188),(1820,7464233776523039325297986289106985),(1821,105015642783906),(1822,819738700769837077),(1823,77380587633858429484122274),(1824,1148541065248735328),(1825,972878135564640392),(1826,37480722203630075017445420),(1827,202315508613167),(1828,837764099563724943),(1829,4685855830930679545878),(1830,14094924830807067123774),(1831,462805122657080048741485993683696188825606),(1833,1477231810236170308),(1834,824258248484003988),(1835,136351724003460),(1836,136349643087893),(1837,1143998428126150782),(1838,75263934130086690006532220),(1839,631424380188683624286507966596),(1840,572010484829167636),(1842,38388006895682650913603639),(1844,1135007721545826428),(1845,563009332753899570),(1846,2535563671855448907461402672087084),(1847,69825498636370),(1848,837766848812695697),(1849,28522168337),(1850,69824826974216),(1851,2150158270771006118239079124811820),(1852,270242368672964628),(1853,1116971876451819540),(1854,227807264501402406704774324244),(1855,172881056593825229181006296636336415891476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611072,get4 s2611072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7a4d1c18d1449 0x268c3c48c231ab6 0x1eb43ea87a506e2 0x107444080a10c52) (w 0x74471d40a1840a 0x1dac2de86fa8f5b 0x1bee2c98c43161e 0x75c370869514fd)) (q (w 0x41c64d82cf071e 0x1c4427680ff0206 0x19c448483710dc6 0x1dc20e829304f6) (w 0x1b8c73f87109103 0x2004405867106e2 0x2ccc03b841d1102 0x39bc3cb4711883a))) (q (q (w 0x29e462889e89103 0xa4c44088990f7e 0x2022440c711083a 0x220620e888111ba) (w 0xb2c07f81d71605 0xc241838e3b15ce 0x305c3c388dd9672 0x1c4420e84330526)) (q (w 0x305c3c649e99102 0x2206388888113d2 0x27a620380711abd 0x16b4599ce450b61) (w 0x58c22086f90e7a 0x58e19d834105f6 0x326c0b18bc30d89 0x164c58184ed0216)))) (q (q (q (w 0x24240ef87af183a 0x10742f7827b0886 0x220418d87110196 0x1c4664d843c82c7) (w 0x2372440c29314f1 0xa4c44c87df182e 0x1e9420e84330faa 0x23761b889a302c6)) (q (w 0x1f7c46e8c170f11 0x81405081631132 0x65c039813e8143 0x2862b380a082c7) (w 0x6b405088590001 0x22662e382d2835b 0x214c0508e6110cd 0x6343ce48dd8142))) (q (q (w 0x2ce65c587e49347 0x1b8a5e1c1d71a35 0x34ea60ec867083a 0x8bc6558d1b880e) (w 0xd0c18b831d0c1e 0x2e3c39e86cb0682 0x9ec03b866b0cda 0x20a442c87e51672)) (q (w 0x219c42c8c1d0002 0x1e740c680a10f3a 0x28460e460f8142 0x74471d8c709673) (w 0xac441280eb1056 0x67c57e8307055e 0x183c59c84e10236 0x1f24407829311ba))))) (q (q (q (q (w 0x1bca307c0a1035a 0xe7a46ec6fd1b7a 0x1be43238a0d156e 0x326c578843d00e2) (w 0x1074085810d08b2 0x1b8c0ef84ed058a 0x20a442c841d06e2 0x9ec221860f0636)) (q (w 0xe3a307c0a110ce 0x1f924f4c38913d2 0x28442c860f0002 0x34f425b88528c1f) (w 0x6644148859008e 0x214c0d68b250f3a 0x284307880f1a7a 0x1992023c0a10fca))) (q (q (w 0x34d4291499b9336 0x65455bc40b083a 0xc5418c83e695e3 0xd0421c8347046a) (w 0x1b3446d873d0686 0x280439087170e36 0x138c25b81950a4a 0x21642058af109ce)) (q (w 0x11c05087e504f6 0x18ac3e48da4808f 0x183c02388530873 0x216400080a1035a) (w 0x362c19e40478142 0x13a425b8c268143 0x65420e80dd0f42 0x274a0d6c0ff1c16)))) (q (q (q (w 0x183e0848aeb0b7a 0x1c8450086951bf9 0x6b461e4aeb8d02 0x23cc3c641ad819a) (w 0x6b406e87890f42 0x6b602382051c16 0x30f2464c8c90a45 0x11c10280cd0236)) (q (w 0x160c17048f3835a 0x139c27184590e36 0x2adc2928a011ada 0x3940ca84b70c7e) (w 0x32c2f780b9021a 0x102c40988610266 0x1c52170c7e904f6 0x65425b85251ba2))) (q (q (w 0xb8620e840b05c2 0x160e18d81df0df5 0xb8620e8e6f05c1 0x28a20afc15f0681) (w 0x1b0c49d837103be 0x2ade18d827b02be 0xb843ef88571012 0x6b602381ad11e6)) (q (w 0x309a170ce59008d 0x65425b89cb009a 0x107415c80e501ae 0x13609984e9008e) (w 0x1b341778b9902bd 0x12dc32287211376 0x13a407284df032a 0xc6c40d80b9021a)))))) (q (q (q (q (q (w 0x13a4170804d101e 0x20a43f2885310ce 0x13602381ad10b2 0x35620d6c0dd0f0d) (w 0x138457844df8c52 0x11c0668e2709be 0x1e22479c04d070e 0x23cc17049bb81ba)) (q (w 0x145419885a09397 0x1b34341815e8b43 0x147c199872105f6 0x65431f86451ada) (w 0x244c5048e5e8667 0x52a59cc7c90526 0x10245754c1d8102 0x9ec1998645169e))) (q (q (w 0x12dc0ca80d701ca 0xde42de8aa48667 0x77c199810d070a 0x1f944e58b39101e) (w 0xa7c47988591052 0x11c066841d070e 0x37243104333809a 0x138443583310e0a)) (q (w 0x180c183837109be 0x10741c38ae51012 0x1efc2f08047019a 0xccc42986290fbe) (w 0x1a2c101404d809a 0xdc42c9827b1506 0x326c4f4433380ee 0x78436b84ed09bf)))) (q (q (q (w 0x2c0c54186e30886 0x35c1b8859304f6 0x3fc19980cb0f32 0x38f44d086490372) (w 0x10740d68e0d1376 0x77c4964333819a 0x1074727881a8c07 0x26ea40dc2b91002)) (q (w 0x11c1998e0d156e 0xcce0268c17040a 0x308c31781ad1b49 0x13402382050666) (w 0x2da2102c2e1035b 0x1c2438286bd0e52 0x6b421c804c85c3 0x2bf427086e28667))) (q (q (w 0xa4c08d82b1060e 0x17746ed44398f92 0x13b422c84de91e7 0x389440d88f30c2a) (w 0x221445488db12f2 0x57c36186c50d8e 0x35c21c880f0636 0xe1c19988670886)) (q (w 0x33420e819f04f6 0x20a442c804d008e 0x11e10281ad0fca 0x112026cc631129) (w 0x1b1c44488850cd2 0x159c02340458d86 0x9dc13883e682bf 0x21640008046835b))))) (q (q (q (q (w 0xcdc529400182be 0x56e0ad84a2808f 0x14fa0afc0ff19f9 0x135470942058826) (w 0x27fc2914333899a 0x10e64388138870f 0x137e03b840b17c9 0x277a30ac03908a5)) (q (w 0x6cc167481b80ee 0x2c041a04871836a 0x61a479c989067a 0x272e282892d813e) (w 0x277e2c383610aa9 0x27fe26684d50e99 0x19aa12dc25b0445 0x1cc2078a53986e))) (q (q (w 0x1434700407382c6 0x2ade13b89888a1b 0x2bae17782fb0d3d 0x2ade19e8ab70685) (w 0x23cc55b820f1c3d 0x23ce14582a6841f 0xd0a580c41313d5 0x2c0e17a82ab044e)) (q (w 0xd3a5b4c2790405 0xd841d98013002e 0x1a43224c2786ce 0x69e0dd81a6986f) (w 0x1b2c638cdcb0405 0x4f4335866d0d22 0x260c43d4d3584f6 0x13a418d8cfd113a)))) (q (q (q (w 0x22762148c2690f7 0xae44008289034d 0x260e03b8d34834f 0x31c267ec2a10405) (w 0x148a638c6cd0d2a 0x1b8439089e508b2 0x66413d898318e2 0x4f24c1c0770816)) (q (w 0x13547004be397c6 0xc40564c71899a 0x33dc2284031806e 0x366a01bc3c70796) (w 0x232c5bc4d35884a 0x269a5bccd430a46 0x245a69ec32103b2 0x9ec4734d438976))) (q (q (w 0x9fc3b848e78816 0x3cc39a4d5984f6 0x2640564d5b81da 0x2d1e0868b469abf) (w 0x334101896b0555 0x25ae0a8814d00ca 0x362e26684290895 0x6fa6cac11b11ad)) (q (w 0x28146424d9b804a 0x249409c4a058272 0x369e0c780db124b 0xa76194832f0539) (w 0x4c1a980f908a1 0x309c1d98017001a 0x294c09f43298b0e 0x36c6bd813e94a7))))))) (q (q (q (q (q (q (w 0x283c1c84d7b85ee 0xa2417b8da6941f 0xb042dd8c889b4f 0x183c2df89d393a6) (w 0x2d2626a8b488c1f 0xac2644c0ff1131 0xa3c6a44daf81ea 0x183e084860e9a93)) (q (w 0xdc43074dbd83be 0xc4c7174dc983be 0x2fc07c4dcb9506 0x235646a8d769bb7) (w 0x118a6f7c0750ef5 0x171469444638b6e 0x120426888a09bfb 0x178c58d8d8a9143))) (q (q (w 0x18142a78dfc9637 0x34a2637c4d118de 0x1344613832919ee 0x33de1d983528653) (w 0x2f52637c48118dd 0x12ec2924d8b8b7e 0x9b41a04dfd880a 0x2da603a8b6884db)) (q (w 0x224a136c31d04d9 0x16dc3714e27831e 0x2f743d446e38ff2 0x2f7607a8e548ff3) (w 0xd0c19e82770d05 0x4fc00e81689c57 0x38be33d866f01b2 0x393e17d82730685)))) (q (q (q (w 0x2dea368c6390da1 0x12ac5974e518976 0x34e2597c5230a3e 0xc646004e558b26) (w 0x1a9472fce2b15d6 0x35d60858d749cc3 0x398e2b6856f0b55 0xd7a733caeb1c55)) (q (w 0x39fe1c883890046 0x195c31e84251be5 0xe241c8802300f2 0xe2606583711562) (w 0x195e3528e1f1c55 0x32426f9cdfd1cc1 0x115c2ad4c918212 0xdc44fc44578b76))) (q (q (w 0x3a066ee810e93f3 0x3012741c9c315d5 0x1a0c34d86451aea 0x3dc38f4c05862a) (w 0x2eae2128baa9d0b 0x63443b89c31ccd 0x3a261a48a829d0f 0x24ec54182bb0ac5)) (q (w 0x24ec4548e4c9d17 0x1bc1c74e4d8b26 0x1a74387863d06b6 0x108c2b783e509e6) (w 0x320c4008a8308c2 0x24ec15c81091562 0xd6e4428b3b06e2 0x1a2431e89c3146d))))) (q (q (q (q (w 0x28dc32244f38d0a 0x28de34f869d9386 0x2ac60ea83670aa9 0xafa4c1c9831421) (w 0x115e2df84571776 0x245a5ddc6cb1cc1 0xc6c3ea4e8d862e 0x2f0c53f4e8f8fd2)) (q (w 0x19ac33686910d96 0xfd42d14bc384f6 0x171444c847304c6 0x398a748c6230c4a) (w 0x11dc4b04e938816 0x371c1684961884e 0x1d6439e8e929d2b 0x11dc690885d1812))) (q (q (w 0x4fa74bc5730ada 0x1cf47314e998332 0x1dc2058e990cd6 0x20e407085670fc2) (w 0x2f2a731c8611d2e 0x154658286f70aa2 0x213c7318bf70fed 0x211440588590356)) (q (w 0x11d42354e6390c2 0x398c3cc4e97884e 0x3a6e23f8d209cc7 0x216274ec86110b2) (w 0x23f46fd4e9f8356 0xdac0eb84b50aca 0x1284238893f1072 0x217409185710ade)))) (q (q (q (w 0x159674f884f0a26 0x3a742b2847f10b1 0x211440588611cc6 0xc4c27086168acb) (w 0x225247ec2d1127e 0x14446e34dfb8ae6 0xb342e6846d08de 0x23f46fd83131cc7)) (q (w 0x213c74987371152 0x11fc091856f182e 0x11fc0918e629bf7 0x15bc2b88b0e9cc7) (w 0x3a4e731831303ae 0x11c41b58c730abd 0x15bc2b98e9309c2 0x75c23f81230ae2))) (q (q (w 0x2d5a2afce630626 0x23f43b1888d0606 0x157c16782930fee 0x15bc23f8dfb10ba) (w 0x157e40588590246 0x21622b8ca8910b1 0x15c642285710c5e 0x6e417586f70fed)) (q (w 0x223410185f31812 0x16b43a187390d2a 0x15b43f0807704f6 0x21742b3856f0ae6) (w 0x157c3cc857110b2 0x15c640588450aca 0xb325abcc270895 0x184c639c313025e)))))) (q (q (q (q (q (w 0x7c26fdc56f0ae6 0xa4c57382cf0ace 0x4bc3e18d5083e3 0x12d44fb4d51908a) (w 0x37ec41c80cd1152 0x1f0c2b681f10c92 0x217409788590526 0x7c6422884f1aa2)) (q (w 0x109c23b812f08dd 0x1f8407084de93ef 0x4fa6a8c18f0fee 0x11cc2e681991786) (w 0x3846a884e1025e 0x1f8403b89f71072 0x21642b388590fee 0x2f0e4b7843a93ef))) (q (q (w 0x272438d873d1a39 0x15bc1ce83990736 0x36cc25b840b1042 0x1384097858f1072) (w 0x1dc51c43998fee 0xe641b585670fc2 0x7c442c89f70332 0x157c3cc8571109e)) (q (w 0x7c640588450aca 0x32c31f84b10dcd 0x184c2d38c088733 0x1a9c35888a90eba) (w 0x175c14482a70d82 0x474280858e8737 0x8162828204873b 0x148a046c3c50119)))) (q (q (q (w 0xd74494455f8336 0x18ac5f94565837a 0xe941d584188ae3 0x132c2a081a10a7a) (w 0x16be29385ae9043 0x173a494ca0b101d 0xb4a4fbc1b5036e 0x43f94a0b80c2)) (q (w 0x43db4a398fe2 0x44f54d518f76 0x442449eb9736 0x398e03a8aec9bf7) (w 0x3a4e1f5801306fd 0x1102659c4fd1965 0x19bc06f813f0046 0x3a7638b88db0e42))) (q (q (w 0x4e21c0c4670701 0x183a00fc13d003e 0x34ea233c1e506f2 0x191a74fc2fd05e2) (w 0x22243348731003e 0x1a6a750c6c30d8e 0x2fa2751cc7f16de 0x13fc6cb4be98d06)) (q (w 0x181c2f086349b2f 0xc046574ea58c12 0x3a9e2e68cc0995f 0xd2a754c4a9073d) (w 0x110421d80430046 0x11aa1a5c139027e 0xd4c2354eab8b9a 0x44024ead86a2))))) (q (q (q (q (w 0x1ccc2c24eaf900e 0x2ae43c2458587ce 0x22b40cf8d2f059e 0x22b624382931226) (w 0x1e1469881731571 0xa4c09182cf10e6 0x20d46a281230c92 0x1b8a0b9c1330f6e)) (q (w 0x20dc420864989d2 0x5ce5928173115a 0x2b4224fc065093d 0x20d2456c5db0bb2) (w 0xbe419d4dd99bb2 0x6ec20485849d63 0x1cdc0fe8cab0b5a 0xb440eb8cb90d16))) (q (q (w 0x241c1898317063a 0x3762204c27b1072 0x164c20484e109d2 0x305c69088371082) (w 0x5cc3f887b7107e 0x6ba204c5670fb6 0x2ae437549078bde 0xb416682d10536)) (q (w 0x34bc45d819f0626 0x9ec30589070ad6 0x102417c85670fb6 0x3552204c1730fe2) (w 0x6743bb4907989a 0x276c032807502a2 0x20dc453883506e2 0x235c61185cd03ae)))) (q (q (q (w 0x1f6c20488411646 0xbe415344098ace 0x18a46e2883f0d4e 0x52431084e1019a) (w 0x16443bb819d0c4e 0x276c483806500ea 0x1924420837104f6 0x1f6c2e882a88eef)) (q (w 0xcbc14385c70eee 0x1fc43db81d71646 0x3514324884102e6 0x102424388370266) (w 0x3514324884111ae 0x102424388370266 0xdc452a41738236 0x102613d856a8553))) (q (q (w 0x174621184ed10d5 0x4fc07f80cd1879 0xa2446a4777827a 0x221445a8bd491ab) (w 0x21dc33386651246 0x14247004a5581b6 0x354c6a84c4d8a1e 0x8546d84d519532)) (q (w 0x36c610f81b1036a 0x8041a1894b093d 0x1ab449186910d8a 0x1944a5814e893f) (w 0x252c52e4dd98016 0x80434886c90686 0x127c15380cd1bb2 0xa24005827b03be)))))))) (q (q (q (q (q (q (q (w 0x159c3d2449f85f2 0x1f3422a849f1297 0x36c400c874b0e26 0x2c00a847f1a42) (w 0x2b24389449f8022 0x1d2e008800b002a 0x1ea252ec7b11b9d 0x17bc52e8ac99b62)) (q (w 0x29763a5849f0fa2 0x149438b875f1589 0x27dc25b81950816 0x17fc06687850f7e) (w 0xacc6a985f90bfa 0x440da8c0d055e 0x319435c45f98362 0x1ba46bf827b0b26))) (q (q (w 0x4400580150ace 0x1f446a987bf0636 0x2c00885f90032 0x29743e6874b002a) (w 0x714438449f893e 0x4400580150e26 0x36c400087848bf3 0x6c400881b50566)) (q (w 0x1f222fec49f0f76 0x1dac026474b8ace 0x35fc35c86bd0e52 0xc6c3a586e903be) (w 0x17f400c85930bf2 0x1f2400a800b0022 0x1d7e2708aae8bf3 0x164475887cd1a26)))) (q (q (q (w 0x26ac36183710ac6 0x1ae435d88890e52 0x1bbc24f87bb1afe 0x1f242fe80190bf2) (w 0x2c00a827b03be 0x18a470d46bb8022 0x1a6c6ba89d28f0b 0x1a9c0fe8caf037a)) (q (w 0xa243e187b10d16 0xdc418a831903be 0x16443af86249357 0xdc4442893b0ac6) (w 0xdf425c88ae8ebf 0x276c271807115a2 0x16ec3df840b10d6 0x158431685950b6a))) (q (q (w 0x24ec3af8c810ac6 0xdc44d58889110a 0xc6418a87850f9a 0x77c13d86bb0626) (w 0x1eec3e187b10432 0x642fc86ef093e 0x543c387c90bfa 0x1f244a580110016)) (q (w 0xdf4591871286fb 0x440da85f90dde 0xdf63c380150016 0x394a24fc42713ed) (w 0x178424f45f9877e 0x17f646284f0893f 0x14fa35dc4ff13f5 0x161c2aa475f882a))))) (q (q (q (q (w 0x142428783b28f0f 0xfdc1fd87228767 0xdd42b14723830e 0x108421d48af83ca) (w 0x26ae23f882a918b 0x2ffa52ec40b1641 0x289c5414aaf89c2 0x289e45485931b02)) (q (w 0x1fe617582f90ff1 0x2e422c804f0009 0x4fc53f8ddd13ca 0x19bc34a8979027a) (w 0x32ac1c387430e76 0x159c374807704f6 0x4400580150f92 0xdf40cc85910f62))) (q (q (w 0x2f4c3a140058816 0x2e603b827b1956 0xdf40cc840b1296 0x1d2c3d24ac58b22) (w 0x66420585930172 0x2d346aa40b986fa 0x2c865df89888e97 0x4400a800b1055)) (q (w 0x1c4c0978870969b 0x4400580150172 0x2d9456287128173 0x13a43e886291a26) (w 0x1384008800b002a 0x344c562800490e3 0x2e43e484e10fa2 0x2c3e488710de2)))) (q (q (q (w 0xda2002c011002a 0x168c2d583a10afa 0x8640db81b10b22 0x2e041e940b98016) (w 0x127c05c8d130766 0x27dc20d886b0de2 0x1cf462187d10bc2 0x1c6c36688851152)) (q (w 0x1429187210e2a 0x102c008800b002a 0x163e4837d0332 0x1c8436687f90679) (w 0x143e6837d0332 0x1f341be819914ba 0x2e443894005800a 0x2c0da80150636))) (q (q (w 0x2e618981b30022 0x1b0c31f88851675 0x283c32b8d6d00de 0x119c63d8953145e) (w 0x1f0c3d883190212 0xbe463e83710816 0x1f341be81991592 0x2d3432487d10f0a)) (q (w 0x6ce10c80050626 0x6cc0dbcdf10e25 0xc4c008800b002a 0x1dc4a541b3800a) (w 0x11ac07f836b141e 0x11dc21385131876 0x6642058db30dd6 0x1f443c287cd06fa)))))) (q (q (q (q (q (w 0x2c0d986f10172 0xc4c5a68011002a 0x2b221b4c219000a 0xda410c83130f0a) (w 0x145a680b90fa2 0x5400581b30de2 0xc7c5ca40058022 0xd642bf88788173)) (q (w 0x66413d8b8e8367 0xafc3308db88433 0xece27f8acc86d3 0x2fc224fc3c90a81) (w 0x3ec15a46578bce 0x6d400a8215061e 0x4cc10f81b10016 0x38473c41b186fa))) (q (q (w 0x9ec3e6801905f2 0x54008800b0f6e 0x159c37481b106fa 0x6c6008800b002a) (w 0x304a0dac0db1cf1 0x143df82158902 0xc4c0db41b18362 0x6c43e8856b074e)) (q (w 0x159c374827b05fe 0x2c00a837d0f9a 0x143df8d510022 0x6c62648540800b) (w 0x5400580051055 0x4bc66f40058022 0x9fc0cb83428017 0x5623d846a8023)))) (q (q (q (w 0x6de23e811d1271 0xd441d7818d194e 0xe9e00283a30752 0xebc1d381951ab9) (w 0xe9e00283a30752 0x1a0a256c4ad0be9 0x20aa3d8ce2b05fa 0xd4c1a884ff002a)) (q (w 0x159c3a647b7800a 0x141d783a30752 0xe9c1a0827b0dd2 0x148c2708bf08f87) (w 0x1edc6ae83a70816 0x18a41d783a30752 0x1b2c47185e1000a 0x331a3e1c82b0f86))) (q (q (w 0x159c37447f98512 0x1c84366834104f6 0x1bb425e83a71392 0x1d343e187b71aba) (w 0x141d183af0752 0x1c7c6d986ea8f87 0x30da438c47f08ee 0x1a0c649813d01a6)) (q (w 0x3a7439088030cde 0x1b9423b86eb1392 0x1edc6ae83a7068a 0x3fc1d783a30752) (w 0x11cc08e871f1d5a 0x141a983510a26 0x357425e882b0f86 0xebc1d183a90f6e))))) (q (q (q (q (w 0x2f444154879800a 0x144c43c89398dda 0x1c4a43cc7c30626 0x2cfa43cc87917ee) (w 0x252e002835306a2 0x35744a588711055 0xebc1d183a90f6e 0x24e443c8019000a)) (q (w 0x1ede28987c30626 0x22a46218af31971 0x357420585230e2a 0x4bc23988f109c2) (w 0xe8c1d48351075e 0x1bbc1d3800506a6 0xc6c60f47c38f6e 0x16e4454889490e3))) (q (q (w 0xc6c1a083690d86 0xafc0348d4886d3 0x1adc09e801f0e62 0x1c646f946b78cd2) (w 0x9dc13886b70d8e 0x3fc27284eb06d2 0x138400a84731aba 0xd441d783450dca)) (q (w 0x141a983a30752 0x1edc377831b074e 0x1ada1b4c7c30e26 0x26d46ae487981fe) (w 0x238c43c846f08f6 0x9c462187650ed2 0xc6c1b4887104ee 0xd1437287c30e26)))) (q (q (q (w 0xe8c1d48351075e 0x1bbc1d3800506a6 0x6ca1b4c82b0f6e 0x26ac65341b3897e) (w 0xebc1d483a306d2 0x47423743a7800a 0xda4653835306a2 0x141d783a90746)) (q (w 0x37c3224369874e 0x11dc22743a781a6 0x1ede03b8d82897f 0x523e1c4750895) (w 0x86c62f401589fe 0x304c2e7861b0bda 0x372438982930ba6 0x120469486e906aa))) (q (q (w 0xd4c511871f0ace 0xea41b48b9b069e 0x186e00283af0746 0x1c6c37684bd13cd) (w 0x1bbc3898a0d15ca 0xdc43248dbd0722 0x1dc30d8d5d0816 0xd4c1a78a230e3e)) (q (w 0xe8c1d483691736 0x159c3748005075e 0x27944438bd48c37 0x2c9446c871f01fe) (w 0xa4c20e8e6f0dde 0xea41b48b9b06e2 0x21c600283af0746 0xb9610d82e518bd))))))) (q (q (q (q (q (q (w 0x21e614985071399 0x308c43c80fb1411 0x357417285ed0c5a 0x1bac2b386e910e2) (w 0xebc1b4861b13d6 0xa4c2e783a90746 0xb961aa800506a6 0x1bac4f584c30dd9)) (q (w 0xea41d183690c36 0x27a21aac005075e 0x4340858c9b0dba 0x3342f445ed883a) (w 0x2a9c18985910c4e 0x138c2f68abb0c06 0x298437784e109ce 0x10741a286e51cde))) (q (q (w 0xb94389837103be 0x186c37585670dd2 0xea41d183691736 0x1b761aa8005075e) (w 0x31d427784ed0bd9 0x357461186ef0dc6 0x36f465383550dba 0xb94389837103be)) (q (w 0x159c374861b0dd6 0xda45cd83450dca 0x141d783a30752 0xb946b3801885cb) (w 0xda45cd80010dda 0x141d783a30752 0x113c61180f8868b 0xd14375848105ca)))) (q (q (q (w 0xd56002834f06a6 0x17d43ae8d8d0ea1 0xd5437785d70b26 0x129406686ed0606) (w 0x1204225844f1a52 0xda45cd8353069e 0x141d783a30752 0xd1437582e50032)) (q (w 0x2e6c32486ee86ab 0xea41aa8d5d06d2 0x17b600283af0746 0x1c7a26dc48509b5) (w 0xdc426d861b9306 0x35741a9834f0bde 0x1ba41b48b9b06aa 0x641a286eb0ace))) (q (q (w 0xebc1d483a305ca 0x349430d44db800a 0x136c376862906e2 0x1ba41aa8d5d0bda) (w 0x641a286eb0ace 0xea41b48b9b05ca 0xb9600283af0746 0x20aa1a2c59316ed)) (q (w 0x67c05142e585ca 0x13f466a43558a0a 0xebe27b8cd48747 0x364a26dc5b708bd) (w 0x141620e8437134a 0x17b607580f10de1 0x186e08a811f0de1 0x1b76040807b0de1))))) (q (q (q (q (w 0x1b962fb8967166d 0x299a375ca59056d 0x223470e419b8336 0x16d42fa47139246) (w 0x34942a98ce890e3 0x14dc3194879890a 0x121421586ef1896 0x221c2a98a22910f)) (q (w 0x21e6692887903aa 0x21e4443c55308a5 0x1ffc4208911090a 0x2446262891690f3) (w 0x24e6080869d1ccd 0x370a4a5c1cd0ffd 0x2cdc13d86c71316 0x6343f487a10372))) (q (q (w 0x2c324a9c2eb0f42 0x281c48d86ef0f5a 0x1f441b88dbd1026 0x1e843f48477109a) (w 0x101425c85248f5b 0x26d603b8be29357 0x1fa24e6c27b1aa9 0x138426f49e99b92)) (q (w 0x1bac37780cd19ba 0x246c426842703aa 0x1fa403b821889bf 0x204c14982b1019a) (w 0x1e840dc84df13d2 0x252c4a987ad0fd2 0x210443387ff10f2 0x219c43c87a1031e)))) (q (q (q (w 0xbfc3648b368433 0x9ec03b82030d22 0x6e43f48a9910d2 0x252c10c8857031a) (w 0x210443388790f42 0x137e0c68d7a8433 0x1852375c1df1475 0x6e426f4615807a)) (q (w 0x137e3f487a100ee 0xfc605a83f10155 0x36c377c18f0439 0x77c40947ad80ee) (w 0x1b1c4c581fd0236 0x62c13d82f7166e 0x3cc0178153029e 0x276a43cc4850372))) (q (q (w 0x3094559491b83be 0x246c4098a590b9a 0xdc472d814f00ca 0x12143f488790fa2) (w 0x6743c147d1909a 0xaac49186c50336 0x1f443f480cd05ee 0x12745a447d18372)) (q (w 0x154c1f9844b0c66 0x2ed4213846f0b1e 0xbdc4b543f3890a 0x12140dc8e5b04f6) (w 0x1fa443c83f30fa2 0xfce24285d30a32 0x1f4617b81b91339 0x1a4443cc27b03f9)))))) (q (q (q (q (q (w 0x6e40ef87d10d5a 0xbe44e247d18fd2 0x252e13d874a9237 0x254e0ef837113a5) (w 0x3cc0178af90c29 0x25440cf896a8c2b 0x21a417c827b0c2a 0x1fa40dc8c171a4a)) (q (w 0xfce1f98857090a 0xfca4a8c27b1d61 0xfce43384df0fa2 0x1a40f2899b0279) (w 0xfce2b383f289bf 0x12fa3e8c427097d 0xe6213803d0072 0x219c42083f30431))) (q (q (w 0x13242678e92807b 0x11c210cc5410a8a 0x2ec21f9c3f507f2 0xc0c15543f980ee) (w 0x16042fb44bf81b6 0x93c1914305860a 0xd7a4b5c343067a 0x6441a143b7876e)) (q (w 0x13dc68a499b85fe 0x274e2858c26938b 0x1c5a4f4c4850299 0xaaa4f5c7211b1e) (w 0x271a113c229044e 0x27de144818d01b6 0xe6447b83e50c25 0x9c06a804b1152)))) (q (q (q (w 0x271c66284c50d86 0x2594521833d1236 0xc6c4fb85d70512 0x140451e491b85fe) (w 0x20dc611884093ef 0x348460988549447 0x215c54c88689477 0x288e51184851476)) (q (w 0x321c22785371759 0x163c6198af6947b 0x39343614a5d890e 0x1e0413d81910682) (w 0x1fc03d83130fce 0x288c55c815105a2 0x297442584330a32 0x1bb424385d31cba))) (q (q (w 0x67c54c80f301da 0x1f9c17b80c494bb 0x10cc511831b0ace 0x34ba511ca990a32) (w 0x121c511881114ba 0x30c3834a239532 0x14dc0a68c4b069e 0x114a061c44d15aa)) (q (w 0x34b462585530a6e 0x30c2e6842b06a6 0x18545e68a3c8187 0x1ff44878d250186) (w 0x1f3421984871446 0x39c11840c39532 0x13a45db423185ee 0x18560cc8386869f))))) (q (q (q (q (w 0x1c1e17f899311ed 0x258a32bc3ab0cad 0x23de2c981df1ac2 0x23dc487c5670fa5) (w 0x1dac3b286bd0e4e 0x18b43ff831b1b02 0x264e665862f0ffa 0x288e13d82ff0ad5)) (q (w 0x2b4251ec1d71b5a 0x34e4200831d062e 0x1d9c65585ad1b02 0x158c49d87290e6e) (w 0x164c3f68371147a 0x17346104a3d84f6 0x29760918313059a 0x2b2c0a88c3306d1))) (q (q (w 0x1e9c52e89490316 0x9ec51e87f30246 0x264c3f585670fa6 0x1ff431687ff090e) (w 0x621b4cccb0c5e 0x349200cc121022e 0x243a4c9c7fd0c52 0x264e4c9878b1b92)) (q (w 0x27b63fe862913d9 0x264e4f689930fe5 0x18a4638832f181d 0x2f44607850c93db) (w 0x22e461a8587064e 0x1ea44c987eb13da 0x14363fe86290c16 0x2fc413d84e11a8d)))) (q (q (q (w 0x9ec62349938742 0x28f62898d1293db 0x264c26b83ab0b45 0x1784189890f0a32) (w 0x35ac51e82eb0c52 0x28e45e5860b1172 0x35ac70d87fd0a1a 0x22e63fe8bcb0c52)) (q (w 0x22e40c78c0d0f15 0x1ff42868a390c52 0x344c1338b289173 0x161c2c48c4d17a2) (w 0x143451c86290f52 0x1fd23d4c8b90ffa 0x143451c87a91aa6 0x24dc169450d8ffa))) (q (q (w 0x15742ad81d706d6 0x143432487fe8f53 0x245c1ac84369173 0x22a444a8b950b6e) (w 0x9c438b871511b6 0x198c623852504ee 0x102c2c98d0909d6 0x383c25b821c8cc7)) (q (w 0x159c3e980770266 0xdac507421d831e 0x11dc2c7846b01fe 0x207c4bf4937884e) (w 0x102c49b84e1136a 0x1f4c23b842700ee 0x207e45c87f30ace 0x1fc249bc00701f1))))))))) (q (q (q (q (q (q (q (q (w 0x8760c7821d103e 0x1e2c00c80f312c1 0x6645c87f3043a 0x32dc63889d30895) (w 0x11fc21380190b1e 0x1fcc3fe821d0f16 0x102c4f640199172 0x1ffc2b387d30b26)) (q (w 0x1fc425b81950a1a 0x1d045a540198032 0x1af439389f2843b 0x207e13f8c688a1b) (w 0x1fd43fe8a991471 0x643fa8d530032 0x273c53a40198ffa 0x1b3453a48b985fe))) (q (q (w 0xda43c588510ed6 0x25863e9827b0032 0x15fc2fe84b11365 0x223439e85ad10b6) (w 0xbfc53a86c50d92 0x1e2c28c87f70fda 0x164c22a801906d2 0x25864b087d304f6)) (q (w 0x17146768c0b0029 0x264e25a8d84802b 0x206e0c7881b1391 0x1d924e7c51113a5) (w 0x1436309876b0a1a 0x149213ac2750b65 0x34141bf44398872 0x1a431f40b18162)))) (q (q (q (w 0x47468a49d380de 0xdd41b78c9a93db 0x225e44b888293e7 0x14bc29a85d30ff5) (w 0xfac44b452f8fea 0x11fc4f643eb87de 0x11dc213846a8a6b 0x14bc28c87ce912f)) (q (w 0x27b63fd80190bde 0x14bc28c83c9082d 0x22a455a452f93da 0x156a4f6c5931276) (w 0x10444af4a399186 0x11ac1b5855a92bf 0x367251ec41b0b76 0x13fc2b8489b9136))) (q (q (w 0xd74013843c8ae3 0xd6451041c38386 0x288603d8d5e887b 0x297627583ff0a39) (w 0x1502122c2450129 0xb3a297c5450a5e 0x2c52533c29b0252 0x13844bf4ab581e6)) (q (w 0x2b16237846d06d6 0x33742c780bf06a1 0x3c49b4351912e 0x2b265e08b78926f) (w 0xede1c883b7071d 0x2602566c36716fd 0x17843118cd704ce 0x321c1a88bc484cf))))) (q (q (q (q (w 0xdea572c42708ee 0x25bc4d8437b825a 0x236c39086b101ce 0x1194313496f8e2e) (w 0x26c6683844c88cb 0x1a92579c31b0681 0x13bc57bc9890786 0x2fd430985f30bea)) (q (w 0x1ac4454875d1a72 0x96a57cc5d70d4e 0x4ea12dc2df047a 0x36c3ca42df9432) (w 0x275e0ca89d69433 0x17341b58bb91721 0x2c56097846d08e2 0x118422d85bb16e1))) (q (q (w 0x1e1a594c93b110a 0x1e1e0ea800d06ca 0xad259fc27b1cf1 0x181a5a4c1d10612) (w 0x29b43ee4b4b89aa 0x2d361758b3694db 0x1e525bcc12f0fb9 0x1f725c0c7930002)) (q (w 0x379a5d6c7db0002 0x39c4f04bb183a2 0x273442a464f8c9e 0x37ec41e49cd8fce) (w 0x2ed649b8ea693c3 0x2ede26484cf1c25 0x266a5dcc0ef1d09 0x3cc4154bd384f2)))) (q (q (q (w 0xeec48b4be381da 0xd0c19e85f7049e 0x145a1ddcc7f16de 0xb9228bc3a1074a) (w 0xadc0ea82b1052e 0x2ffe315826683ab 0x17542da8cbf0c4d 0x67c2438e42983f)) (q (w 0x1324267874c986f 0x31362838e408993 0xe02046c2370119 0x48c30d423780be) (w 0x186e28089768703 0x2ee229ac50b0a69 0xf2401b497781ea 0x272e0d089ca806f))) (q (q (w 0x31ba450c62f1141 0x10b41d74bb98c5e 0xfae28783ea875f 0x2c6a637cc991b9d) (w 0x18a42a84b1b899a 0x1c8e28a87228aa3 0x193a2c2c56d0b09 0x1464e464f8606)) (q (w 0x3a6074856498e3 0x3a8a26fc10509bd 0x6546f9456596b2 0xeee5ac83ba9933) (w 0x17d25acc00d05c9 0x2ffa64ec5d9092a 0x168c6b74ca789fe 0x323210bc2170436)))))) (q (q (q (q (q (w 0x22ca646c00f0252 0x11fc3d348b38606 0x331e27f8cd4997f 0x63418d8ba51b39) (w 0x11741f08e06974b 0x22244428c831aee 0x127c563445d8212 0x15c4fb4c838a02)) (q (w 0x6dc23e819f02a2 0x16142d549f7823a 0x125e24b85fc99af 0x14fa66fc9d30d35) (w 0x343a674c41309fa 0x343e2e283a119da 0x61c46b8afd1bd5 0x34a608d8869065e))) (q (q (w 0x62c0ce86a30f01 0x21a43168d2910aa 0x1a8e4348e1110ca 0x2b920d8c4fb0361) (w 0xfac2a244fb8a02 0x15041e485449a53 0x62c0738cfa8793 0x159c3f34d398512)) (q (w 0xc6c22b8cf09a8f 0x1af43b3889a88af 0x226e18d872d0e52 0x21aa6a4c9ed0d85) (w 0x10740ef837105c2 0x357e6e48d469aa3 0x398a6b0cdc90f3d 0x1bb26b7cd4704f2)))) (q (q (q (w 0x68c6188c3f1b3e 0x304c4348d6f0f02 0x13b43884d6f890e 0xdc46a8861911ba) (w 0x42c710841d03be 0x1ff414480fd10ba 0xc6c7258d47083a 0x1e7c6b787fd0512)) (q (w 0x30c6b046199abe 0x18666a38619107e 0x46c40887119096 0x474665862d10d2) (w 0x11b427082309abf 0x351c13d86ed085e 0x332c31688690636 0x542118c4871abe))) (q (q (w 0xc6c69c8d5f090e 0x3586665862d10d2 0x6dc02b8acb0461 0x34e46af84871ac2) (w 0x332c31688690636 0x332c31688690e22 0x2b2c55c86ec8463 0xb34168829b033e)) (q (w 0x2bb442547118626 0x19403d8c330f02 0x1afc19d4d3982a2 0xa6c16782f703ae) (w 0x2b2c0328d390dda 0x1c440cf827b02a2 0x21a424382311022 0x357c6a38ccb0c5a))))) (q (q (q (q (w 0x1bb402a88ba8463 0x30f416780eb01e2 0x646af84870526 0x24ec47b46bf8462) (w 0xd0436187119112 0x351c13d818b1177 0x21a435f88110636 0x212a47bcccb0c5a)) (q (w 0x1bb402b8619036e 0x5440a68acb01d6 0x6435f881111ee 0x21a42438d5f0462) (w 0x20fa118cccb0c5a 0x22ea061c2310186 0x30c3cf827b031a 0x212a118c31b1a8e))) (q (q (w 0x8c443481ab1b92 0x8c6061879f1a8e 0xb0e53f86b30585 0xb3c0f98b0b1879) (w 0x186614980ff15ce 0x221433280dd0275 0x7dc00c861917aa 0x351c03b82311022)) (q (w 0x212c20e80c30f3e 0x1866240883f08f6 0x18b455185c711b1 0x107450989f88d67) (w 0x12542778c9a8d7f 0x236c44288a510d6 0x229620e86d90dae 0x2e0c20085311935)))) (q (q (q (w 0x20443598869114a 0x1afc42e83710462 0x41c6a380c30f3e 0x351c63580ff0206) (w 0x1e7c070847b1096 0x1864240883f0186 0x8c430d88108c33 0x39343458a7e8d67)) (q (w 0x21cc167831303ae 0x315c359884b1cd2 0x1e7c609829310d2 0x204430c827b0186) (w 0x6d230ccd470462 0x351c13d81b585ee 0x30c3cf86190ffa 0x1ace36883b68c33))) (q (q (w 0x645c782eb16a5 0x6d40c680dd1cf2 0x8c4408827b00ee 0x1e7c30c883f1a8e) (w 0x18b455140c38186 0x8c614987ee836b 0x21a230cc29b14f1 0x30c42a86491646)) (q (w 0x1b4606188648d7f 0x1fbe07880eb0dd9 0x3714452c43d1ad9 0x1074346868b11b6) (w 0x3a4085863f10f2 0x77c416885d12a6 0x1ff414483850fce 0x1a3620e86d110aa))))))) (q (q (q (q (q (q (w 0x1a0c46e88a51aa1 0xdc40858d750c8a 0x77c416885d12a6 0x215414483850fce) (w 0x6f40dd841d0da2 0x1a363fe868d0fce 0x1f9a3fecc031809 0x33431d48a59b92)) (q (w 0xde40868aa48c77 0x1b44578885486f3 0x1b3438b8c9891ef 0x217431d86fd11b6) (w 0x34cc0a8463b905a 0x1d43c0819d1862 0x254a42ec9db00ca 0x3fc0a08d33173e))) (q (q (w 0x50431d81488283 0x19403a8781033a 0x138c273841d13b6 0x1e7c47b837110ba) (w 0x1f9c34681df114a 0x191a0a0c6d110aa 0x1384351463b837a 0x442346c1411022)) (q (w 0x37e421a85951bc6 0x283439e8d93139a 0x1c1425384b30d62 0x1a344358a610e12) (w 0xdc420589830f3e 0x21543f3841d105a 0x1afc3cf44a78da2 0x21943828a0d13ca)))) (q (q (q (w 0x21540a088110fce 0x2f52259c3710da2 0x204420e84b31c66 0x6414988690282) (w 0x5044088865094e 0x50636888550c92 0x504253c56710c9 0x22f42528c468283)) (q (w 0x189c2e6827f0b22 0x6740b8876f0f02 0x3fc15484e11a66 0x21a40a781530bd2) (w 0x1ecc2058dcd07be 0x30c2428855032a 0x39821efc141107e 0xf7c43244b38d9a))) (q (q (w 0x2ad42e68abc87bf 0x20403d86ec8d1b 0x1afe36888548d47 0x1afc0ef837110b9) (w 0xf7e07a83df0fce 0x1f341ef8bdd1021 0x2e5c29a886487bf 0x3d41ef884b084e)) (q (w 0x21921efc6bf0a32 0x326a1efc3df090a 0x110421d841f0842 0x1bb601786ec8da3) (w 0x2bba382c4b7107d 0x1dbe23e8117085e 0x1c8434a8b071b21 0x353c27081930a46))))) (q (q (q (q (w 0x1ec69b88110f02 0x5443f780651866 0x215425387e7029a 0x212c432847f0186) (w 0x4741ef883f0282 0xf7c41f81411096 0x10bc3768bcc8327 0xec2376c46d1a6e)) (q (w 0x1a542378bcd160e 0x148c4bf872106d6 0x62c25387e71a9e 0x138403280c310aa) (w 0x64c0a181470dda 0x20fc0a0884b08fe 0x32fc351414787be 0x5044258143028e))) (q (q (w 0x21940c983df107e 0xbbc1ac8584828f 0x236c59b8e4f0882 0x165c39087170d9a) (w 0x102c5008c470a4a 0x215425b818b04f6 0x1f9c0a780cd0186 0x212c23f8193094e)) (q (w 0x4741ef883f0282 0x5044258865028e 0x2d120a3c3df107e 0x141c29741938baa) (w 0x15fc4618b768763 0x129e13f899a87bf 0x1572297c19916a9 0x1faa351c59703b6)))) (q (q (q (w 0xa3c66246ed9b92 0x42402247b385e2 0x11417f833c808b 0x221451f82be808b) (w 0xbfc00c47cd9112 0xf8464e839e8fdf 0x227c3e6888d0afe 0x1b0c3628ea1177a)) (q (w 0x1fbc662833d0b72 0x643f687f7008a 0x1160c687eb0212 0x159c3e9827b1291) (w 0x18b41d847eb8032 0x12040c687eb0ffe 0x1fac60987fe8763 0xec624083b10316))) (q (q (w 0x13b410081b31ba5 0xbf43a8868b0de6 0x15ac4f686e305e2 0x110c3f687f706e2) (w 0x1dc3f8801904f6 0x1b1c17f833a8fd7 0x32223f7c27b0032 0x75c5ea81b5065e)) (q (w 0x1fbc4b9898b0402 0x11403b87eb0ffe 0x1e2c1d887f1083a 0x1f4a022c27b06d2) (w 0xec43f8804500c6 0x1161b4878b0fee 0x114189862d1959 0x383c17f8e7880c7)))))) (q (q (q (q (q (w 0x17ca1d8c78b0032 0x1ce44468ae91d3e 0x1b8c2768ad10b5a 0x175c18e83170886) (w 0x1fbe5718c5e8fd7 0x18c3f785c70369 0x1fb43fb87eb0ffe 0x1fc437680450626)) (q (w 0x1f4c13d878b0902 0x6d61b480190ace 0x16442c980630ffd 0x2b4445c4063836a) (w 0x1fb422186e309da 0x1f4c13d83690f16 0xc7400c85d70ace 0x27e20dac045062e))) (q (q (w 0x3344bc844f06ae 0x29d473c87f10d8e 0x188c2e282ff0762 0x6d43ff862d0a0e) (w 0x6413d80450626 0x159c3e983690f16 0x25843ff404580c6 0x1143f985670356)) (q (w 0x18e2618a42808b 0x19142b287b11801 0x4f4069806913a6 0x1b34337888d1926) (w 0x6d64e487210e2e 0x1c821b4c5d713ad 0xbfc25e85251a3e 0x102c00c83b1832a)))) (q (q (q (w 0x6648780450fea 0x65417f84bd0e39 0x16fc4698b40808b 0x34322b2c9530b7a) (w 0xc646dc46ed8636 0x2cb434d871d84e2 0x1b344018e9d036a 0x1c5c4468b6f0e42)) (q (w 0x25fa0dac1991392 0x23823c5c3ff06da 0x311a3d8c4e30846 0x12f464547d38b2e) (w 0x1fb60978e908fd7 0x14923f8c3ff0a45 0xeee25e82ff0776 0x1fce5b78c7f12d5))) (q (q (w 0x1fd6230801f0691 0x15a62aa81cf0ad1 0x245a321c3190c85 0x160413a47f796de) (w 0x191c2128bd484eb 0x92456f47ff9aea 0xe4e03783928493 0x8a62f982290b59)) (q (w 0x1fea015c26b0055 0xfdc02d40198032 0x105c1f680a280b7 0x1ec05980ab079a) (w 0xe0443943cd8132 0xefc35543f79226 0x13e42818b9a877f 0x1fee2c983868d57))))) (q (q (q (q (w 0x4a42ec101180d 0x245a1d1c3af0746 0x26e44f3489f84e2 0x63450b48a58332) (w 0x31b454848b990ee 0x2dcc07682e491a7 0x1a3247bc4271622 0x34b20a1c1450286)) (q (w 0x44c17241458526 0x212c0a0883e8d1b 0x25862848656921f 0x7d24b5c4b50875) (w 0x2f456e41f584be 0x26e62748992817b 0x167c0f18b6b04b1 0x3452129c32104a6))) (q (q (w 0x130c4ab42598a12 0x2e2453949cd8606 0x170614685c09427 0x285e098812905c9) (w 0x14e02a805305a1 0x1e7a51fcbdd0031 0x17c0c34aa3828e 0x16be2d78342954b)) (q (w 0x21fa4d2c9a50881 0x5cc3c9487f85da 0xa9c0688d68956b 0x2af62dc8c0881a3) (w 0x210a56fc0c310a9 0x233c6044ae38002 0x2bc65df820e95df 0x205e4f4881702a5)))) (q (q (q (w 0xa9a583c2fd07cd 0xbe42df85b715de 0x2af655e82a695df 0x2f2a5a2c4151c25) (w 0x2abc5074b538afa 0x1dc56280ff136a 0x20417249b58816 0x5340a98c4b022a)) (q (w 0xc4c0978872955f 0x23e443a4ac592d2 0x23e664e83ba90eb 0xad25aac6830f99) (w 0x245a5b5c29701de 0x2f342264b8985b6 0x11dc2254b9b890a 0x42443b4b9f884e))) (q (q (w 0x300617c8c8497bb 0x19b444686cb16d9 0x1eca5b6c2fd0cce 0x1a340a647b3862a) (w 0x301e13f8c4e980b 0xdce086837308c1 0x17dc5b7857f113d 0xc6c1cd4c3384ee)) (q (w 0x2b8e57188369897 0x313e3b68e730d91 0x127e243849f0f21 0x620fcc28903f1) (w 0x193c3cf4a139426 0x28860ce8a2098d7 0x9ec636c40b0089 0x7e45a3849898ff)))))))) (q (q (q (q (q (q (w 0xa2415c88010d7a 0x30fc6188c0483f3 0x18a41334499833a 0x2741988184968f) (w 0x322617f8b08980b 0x1f9a645c00d19ed 0x8fc04a4c9d85fe 0x2d6204ac0b3015a)) (q (w 0x138444b40ad8026 0x5e00b80ac847f 0x3422056c4b50369 0x2fe474341b58b32) (w 0xae440086c50cce 0x20040564b59831a 0x4c64540ad8572 0xae44008c9897f3))) (q (q (w 0x1c8433686cb0fc2 0x12ac63c4c8b8cde 0x41434e4c7989c6 0xae440086b715d6) (w 0x13841898bd08d6f 0x181424e8016997f 0x33de2f0862907a6 0x22dc13385870d55)) (q (w 0x5a355c62f0f76 0x312a266c4cd09aa 0x233c6424c4b85f2 0x176422e48cf8be6) (w 0x2bbc64288cf0d4e 0x233a22ec2b91002 0x1892467c0db0606 0x11ec3168623002a)))) (q (q (q (w 0xfbc556401589fe 0x195c5f8861f0742 0x208631788208c3f 0x2ab6217812708d9) (w 0x271a3fcc31b0ff1 0x21e2577c2890636 0xc54321487983be 0x454281408c87)) (q (w 0x122c5fb89ee950b 0x1f7c3c487db096a 0x141c37187e89a2b 0x4743c44d1f89c2) (w 0x10b4285815a9a67 0x10b65db8b5682b7 0x86623d8219112d 0x214232bc4f90cad))) (q (q (w 0x15fc73f49a99352 0xa9c1758cf69a73 0x353e6bc80189a8f 0x2e7a6a8c9cf15c9) (w 0x26026afc4cd184e 0x220e287888307ea 0x1e22539c36714e5 0x358606689051c4e)) (q (w 0x35a62e285e7172d 0x1b26b7c4bd0fcd 0x209400c406d8a2a 0x145628a8dec904b) (w 0x325c25b89af0695 0xd2e3c487e11376 0x2ca24d7c1990f11 0x32740314b2986e2))))) (q (q (q (q (w 0xd9c37440638bde 0x35de2f78c9c992f 0x26a26bcc5930fd1 0x102c25a86631642) (w 0x26a468a87e89353 0x66405688030faa 0x1f843eb847f0f12 0x34563ed84b50a32)) (q (w 0x1f840568bf70fa9 0xcf26bdc4b513de 0x35ec3ed4d83993a 0x200c4d487e90fce) (w 0x12d43f087d70332 0x26a63f383b50fb6 0x182c6c2c6331819 0x1842344d8d8a32))) (q (q (w 0x48c615893f08e2 0x30fc6ac8c6c80c3 0x144c08e847106fe 0x34541d08d8d0fd2) (w 0x26a43c487e7076a 0x291c20588ec88d3 0x337427084bd032a 0x33421989050fb2)) (q (w 0x11dc2138cc11aee 0x1d1a476c7e708d2 0x1ac41a1822704e2 0x1c8403780690d9a) (w 0x102c270852317ca 0x6643f087d7104e 0x33046bb80cd0742 0x3a3a49fc477084e)))) (q (q (q (w 0xcf41898b0d0a26 0x1b2c47189c89353 0x316c1a884bd1352 0x66449f801901ee) (w 0x33046bb88ed0f12 0x1e942348477084e 0x28ac52744698fce 0x217c476c7d501fe)) (q (w 0x19a44718e270272 0x24fe3ee86c70d96 0x245c39084e710bd 0x358463c866f16da) (w 0x2c343ea8109062a 0xcf41a18313049e 0x1e240ca84bd127e 0x3346bb890518b6))) (q (q (w 0x10cc3ee87e10fae 0x30f43ea49a98032 0x1fd2515c0ff0212 0x1c5433788851756) (w 0x31ec3f0885f0e42 0x641da89a91456 0x1f523fac7dd0332 0x168c7158a6b1242)) (q (w 0x17a419e83130c4e 0xe842f4c7e1193a 0x1f843eb84e70d4a 0x293c0cc8a2b18f6) (w 0xed44d487f509c2 0x11a43ee80190fce 0xd0c24c8d588feb 0x1e2424282ff032a)))))) (q (q (q (q (q (w 0x11a44d480190fea 0x257a3fac7e7076a 0x168c3b88a5109c2 0x1f5467387e90932) (w 0x26b4535830f18be 0x28242a98453094a 0x12147538daf1a5a 0x643ee83a10f12)) (q (w 0x1f9c1da84691352 0x1b2c47186c31152 0x136c2fa49218fea 0x327425e80cf0692) (w 0x66463d83b50fc2 0x7c23487dd0fce 0x24840cc8a2b0272 0x1b1c442888d0cd2))) (q (q (w 0x26a43fa86c30d8a 0x1f741da87e70032 0x12a43d8401f88d2 0x248627387f08feb) (w 0x40c6b6801d0c7d 0x4fc42f894d020e 0x199c38b86790272 0x12f406d864b148e)) (q (w 0x1f843eb819910bf 0x2e224afc2f9076a 0x93c27184e70456 0xd0c5ed894d02da) (w 0x1b1438b8679067a 0xbe425e864b148e 0xed43f087d70457 0x1f541448384929b)))) (q (q (q (w 0x23846b6863f1646 0xd3c3f487e10fae 0x138c4eb434f85f2 0x38c1a783490bb2) (w 0x106c3f084bd01aa 0xed40668ea71982 0x25344af8789090a 0x1f9c00f81950fba)) (q (w 0xd743ff401f88d2 0x1b144428c8f1c4a 0x1a941d085e90d86 0x1f543fa84e7073e) (w 0x35b43278019164a 0xed427087e10fae 0xdc447086ff0fd2 0x10740ca87e7096a))) (q (q (w 0x11a43ee801f0fb6 0x102c297434f993a 0xd2422f88850e2a 0x28b463d80df01a6) (w 0x1e240cc89ef1456 0x10741da87e1069e 0x7c3ed87e7096a 0x2f62069c4690fba)) (q (w 0x27bc09c889311da 0x1c5c37e866f0332 0x1f7425a8d5711b6 0x1f5c66183ba81bf) (w 0x24d43ad86fd0d9a 0x1074379888510da 0x1f746ab88db0e2e 0xbe4320434f819a))))) (q (q (q (q (w 0x34c0ca834e8777 0x1f9c234801f0fb6 0x65447c8bda803f 0x1c5c3ad886d193a) (w 0x236c49a86cd110a 0x10746ab86fd0de6 0x34e06687e70fae 0x19e429283bd02dd)) (q (w 0xd3e3258a470e2e 0x35dc25e81950456 0x1f843eb80d3120a 0x384a069c0cd0fce) (w 0x484115ccb70a16 0x1f6c21387d919aa 0x2b1403187d488d3 0x3362031c195096a))) (q (q (w 0x1fa412c8e130a1e 0x3274374812100c6 0xeec00c80f101d6 0x1f7423f8469096a) (w 0x33400f87e701a6 0x1fa464e806281a7 0x1f9c6d980191af6 0x163a031c0d30f12)) (q (w 0x62115c4270456 0x4bc62d87d50ff2 0x66411580ff025a 0xc4c3928c1e825b) (w 0xa24662864b12aa 0x316c1b587d50032 0x225c07f812f094a 0x144c2c78ae519ba)))) (q (q (q (w 0x1e240cc80cd0f4a 0x1e2409687e91aee 0x34c03187db003e 0x21cc00c40638fce) (w 0x1f546458d60825b 0x8ae19e831310e6 0x644d4893f072a 0x124c6bb87dd0332)) (q (w 0xe5606680df0fb6 0xe541a7c34f10bd 0x6643f087d7097a 0xe560668d770fba) (w 0xd3e0cc84bd069d 0xeee06687e10fae 0x26a41cb893f0455 0x384c1ec83bb0032))) (q (q (w 0x35dc3ee8199072a 0x8ae06680df0fb6 0x5bc29283bd1351 0x1f843eb84bd069e) (w 0x1f6c6bb87dd0332 0x199c33a80cd01be 0x8aa06fc66f0e42 0x33406f813901fe)) (q (w 0x11dc68a40df8332 0x34c3c480df00c6 0x24ca115c7e7003e 0x12d41158359080a) (w 0x37c03184770fb6 0x33406987890332 0x31c01f0fce 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,163),(5,1148536114761842854),(6,119860593524869),(8,175925887180817),(9,119860593524871),(10,1148554809278390462),(11,14631420108),(12,1474612),(15,9298280522168046198824),(21,7674566190327676313649),(24,7674732831760427630725),(27,9445872493557030953108),(28,1121514519010779269),(29,92915846799445),(30,139649050722388),(34,68725986951216),(35,11363748326797423681556),(38,14094924830807066918950),(41,104465886683271),(45,1630351),(48,8191327264456335229081),(49,9298280501825806016552),(54,1148540514217558056),(57,38484584857617),(70,1207024624592855044),(74,62871669612198455084646532),(75,999887088273317903),(77,539804728798110070748749037703),(80,38386863039906499495460884),(81,999912927468396679),(82,113260906021007),(86,4612163453319907827737),(88,9408839397120168091854),(92,1720444884026351671),(94,3791270978761626531738039741116345158356623364),(97,138555177050236),(98,279256165937225769),(99,100067639189659),(100,14161494171),(101,548888),(104,6247145584145743035067464222449670),(116,3136315816840482070533),(126,3210102794234831904775),(135,1992356458997481521156),(136,37480722203628425615786028),(150,104465886789684),(160,138546787311701),(161,7859128211055597133957),(162,959367338091905177),(163,138550613057660),(173,1126020867820282043),(175,1396198906136027189),(177,153933305774097),(185,1121512867729973332),(192,67103426629303556386209934),(201,1153061707239055483),(205,1441205211099373585),(211,421967749017621098016838501415330152333316),(212,9445746396616225054880),(213,140204444491991),(214,224857241894961),(215,1144052860529148120),(216,9445746396066469290144),(217,1711554783766814797),(218,38386973864497126689980448),(219,123709488152729),(223,1315075283132653572),(224,1315079681179164676),(225,102769467948633578021421093),(226,84122774044726),(228,202863922249760),(234,103366240927878),(243,10846928735012546469894),(248,7181353014),(249,95668787273862),(250,105015575634054),(252,71946615422696261450314445896686911492),(253,4685720719092762279944),(255,89471283784231328468238340),(258,8302025743848468381841),(263,14906410433264178602016),(264,1580821747216007212),(266,140204444491989),(267,77078245372381844188094626),(268,77380439947316950917095584),(270,235311394046032),(272,4686022485559650959430),(273,102266259734690),(275,1387137825576951828),(276,114861530230045052840542253),(280,824258248953725061),(283,14564253847),(284,126034501461787381667758092),(285,97318457376933),(287,1121514519011049567),(290,112162870763652),(292,15905955972),(297,128461577598996833016102959),(298,202315508604967),(300,1148538315999994006),(301,105016045478050),(306,7047444454062500708488),(307,9445881522747390787746),(308,1958031),(310,1441221702901375008),(314,1657393387718156329),(334,1148522920420991122),(337,11363464595622852853780),(340,436900846740176918),(342,1013428674756812935),(353,18740379562070184911118358),(354,26297162157932335384018966),(366,155039394127890),(367,10330933365181262250004),(368,1544773159256252454),(369,1711437685778554933),(370,9798992004),(371,968391031027835033),(386,208915598639149),(387,1139514621721690274),(390,16912982196),(392,572025879401316400),(401,38085074311363111413989420),(403,1148522920622260386),(404,5192923324204827137583255054090392),(405,169330495381557),(409,9335047913926496157736),(418,196821105000535),(419,123324010841229073163264048),(420,32039855025575894636969988),(421,58492928527098742468195515392657260576),(422,24026013763),(423,2535563673064448460005832285954068),(424,75263823593770421912248452),(425,950348591616016516),(426,123708950913159),(429,124833692506829151200010265),(431,1459212463857246212),(436,69827377766494),(441,1540282755446136839),(444,3615953696698321387527),(445,999917328870793351),(446,1335320),(447,13826056326),(448,824242854582845526),(450,391858251249369095),(451,4058720597062371901472),(452,7261949488229296514067774193205264),(457,1477224662806241285),(460,2535563671855190644014079054757892),(461,38388006738039069622050836),(462,1121520016703529113),(463,15053020595190753755202),(465,8302007728900404772999),(467,14942245541958624911366),(468,932334193106534532),(470,4686035998005988294681),(471,1013430327178879111),(472,68725986951209),(473,1148541614467752086),(475,12102523324816919953412),(479,1711436586065436741),(484,9445746397715736666272),(486,8264934066527495397511),(488,13221855373),(489,1148557009912176828),(490,16913375373),(493,13209454077727453339680),(495,7261412156063963908550732473122860),(497,227057674674255),(499,1842030525603495980),(500,128452427041132916653998094),(501,9445881502405955821775),(504,7637744768020833730696),(505,1076479072627450006),(507,855784546662293590),(508,1333095729023189017),(516,572025876314030121),(534,557138912105542943020330319912),(536,1612476690469732439),(540,29319845686869884097708052),(542,1531277205324841037),(545,69824827482160),(555,4685968442913878106134),(558,1393943594504892062658823086292937354258882580),(561,12618126940854385426454),(562,77078245444445487419154622),(563,47832447000583),(582,202326044966953),(587,56494339993990114379708428226505752596),(588,972877035583209617),(589,6567725519855788933144),(591,77380439947316950245572761),(592,999917329071923353),(595,21475860497),(598,14020088513048997437500),(601,1072088113876124361560296972320),(607,1387177408263913497),(612,1117016417478811854),(614,139103053717710),(620,138553499295956),(621,1540298698364862486),(623,247725469443760135),(633,89168609670515348253851654),(634,311992929939422362203222278210),(637,9187491979584224272546),(642,414379000178802756),(646,4686022494354066038822),(650,9408965491310919418006),(651,1144037465621446861),(659,3023169),(661,202317388062737),(663,12987070831176964505625),(664,8523571287),(666,136903896260761),(680,9408979025199076122786),(687,1585320401457250321),(690,391851654179528726),(692,1117022465128169605),(693,572025876314030128),(696,1148557008301646030),(698,2150098843603716468584700197396484),(699,1387177408666705956),(700,1396149973305188390),(701,1720444884831969359),(705,69825297047593),(706,4575283464424686731308),(711,1121518367436087446),(717,1657394489108856879),(720,140204511453359),(721,16040706222),(727,4058770128960349405216),(736,15385134050510213914643),(744,188025011920983),(754,1148538315932745878),(758,7896021699202881994838),(764,180326148710470),(766,262472306053458114634320543810),(769,3210102798083458146326),(775,391851654179504153),(778,4058720597062371901465),(780,104465886814355),(781,123709488275639),(783,633902378433400170124653822164),(796,1751936540138848260),(797,123615100264526885496700934),(798,1769950938648330244),(799,1787965337157812228),(801,1751958533391704108),(802,1823994134176776196),(803,1842008532686258180),(804,8523620439),(805,15385147558008749203476),(806,563000536660877337),(807,8389304373),(808,176478864670768),(809,1860056471401062438),(811,140754602959067),(812,3318029),(813,3481873),(814,3514641),(815,3547409),(816,2629943),(817,314468810091789105696552239136),(820,3449113),(822,3514649),(823,3547417),(824,69824827482120),(825,3318043),(826,3416349),(827,227806659927749087301925502988),(828,3514653),(829,3547421),(831,3252517),(833,1819512527802261548),(835,262460819745340580137078677510),(838,84122774061188),(839,1589797059492626440),(840,3481897),(842,3547433),(843,1769972931565568044),(844,14352044320389790793794),(845,1783483730447679532),(846,122414069709917650558271494),(847,1819512527466643500),(848,990910129817165977),(849,196819158425641),(850,14942340130748496445506),(852,4611965271844411719712),(853,77078356174453923959717974),(856,3547445),(857,812114055796262785337379569668),(859,573082031024801785517971022415680835362834),(861,1148557009174143191),(862,3547447),(863,16912449632),(864,4685743240939995267092),(870,3547457),(871,3252549),(872,102762605791365006471888902),(873,3318085),(874,1139534415213011092),(877,3023177),(878,7895895594564756512854),(879,3514697),(881,8523595863),(882,4612172457768705663008),(883,14610298737421724516418),(884,756685010740740136),(885,1396146124611723286),(886,1441221706256973879),(887,436899743067701256),(888,963850593599782998),(890,1535761561820725280),(891,103366375415972),(893,572008833883758630),(897,1396185707164639270),(898,1135023662652203101),(899,572025878461775927),(902,12876304794493026664514),(904,227057674412073),(905,15385147558008749203492),(910,1441205210763878425),(911,684627416702812184),(913,9408807865323961450646),(915,3449191),(916,3481959),(920,1396149973036507155),(922,1008886589873487968),(926,3481969),(927,940899719710343969995888762940),(930,1860053722890649650),(931,51177427936563469212387987540404125700),(932,51177427936563469212387987541813526534),(933,495449289485844512),(934,136354073264332),(935,7859200285143047807127),(937,209464347951152),(938,11843372695856515293204),(943,68010268698602297154076817),(944,1116993323170717828),(951,1148541614467260563),(954,860287046576881812),(955,10331000939517107707912),(958,210015244632123),(962,1148557009912053934),(963,9335070434673412186245),(965,3579091736498683510792),(967,9408960992110882447510),(968,77380439947316950446899353),(973,104465887019047),(977,9445872495206566863053),(979,118761685434515),(980,886430358055547203042895839330),(981,968389374981496855),(982,436899744946921497),(983,391858251719172103),(984,3579082731498989207584),(985,562982392705581078),(986,544758907138954726934582444164),(987,10330559516385485201430),(988,210021687222394),(990,436899746087698440),(992,14647012062339977592836),(993,8302025743299115630788),(994,9408663734191759048854),(995,68727664812094),(997,1585320401322639377),(998,15237402456538739040278),(999,138553499295951),(1000,1121514519011033236),(1001,3579082725449057820704),(1009,1477224662806372377),(1013,1585335794821365785),(1014,9445881505704490549431),(1015,1076464776828567720),(1016,1585320401457242144),(1017,7708107969098552885787279382462496),(1018,4612122917624860950560),(1019,63140865363455057364850839343885303852),(1021,4685909895568496656416),(1022,51509734987504993588304749965982449668),(1024,1491011),(1025,68725651120160),(1030,175926021685289),(1035,41376602896697666595588602578634678312),(1037,436899744141484052),(1039,69824827039761),(1040,9335174021314206458072),(1041,15089828501747556081668),(1042,103366039478324),(1043,1121518367436087502),(1045,136349240836228),(1047,27808430103891370167140360),(1049,436895897662726152),(1053,1711436585125765173),(1059,1639378441399312428),(1064,210015244755038),(1069,202316515500080),(1070,421967748591690496340042742049644080193540),(1073,1148557009912299708),(1077,188022797295698),(1079,180326417088520),(1080,1711436584522055740),(1082,1445725307763671102),(1083,153933305790484),(1084,162731412234276),(1085,4685909891718528278550),(1086,1265571974269681686),(1087,1387155418434150425),(1088,104465887043737),(1089,77380661434343326463181007),(1090,3383639),(1091,990910679572848788),(1092,3383607),(1093,18740379517029239962648584),(1094,3416445),(1095,4612122918173945593888),(1096,11363464594521126412293),(1098,210015244730430),(1099,1121518367436087494),(1100,1130507972356915350),(1101,1616862092596797462),(1102,117112150016197),(1103,262470492037476332793191866412),(1104,1139547610023633044),(1105,1148557009039925468),(1106,436899745551056921),(1107,1148536666665402521),(1108,3383679),(1109,3137917),(1110,4612240021110173220910),(1111,196819963797511),(1112,572025879401300048),(1113,1387177408264028185),(1114,169330361147417),(1115,1148557009912430812),(1116,279249566853939220),(1117,4685752248138914406432),(1118,8117540287063797440665),(1119,202864056565808),(1120,227799103071384261606997393420),(1121,4095582550115855319084),(1122,1531274456545263635),(1123,136349710737540),(1124,29319919505398867809271830),(1125,1585336894333083680),(1126,1724931989905735712),(1127,4612235516959246426137),(1128,1148536666665402518),(1129,1720571878760497222),(1130,26296424243129542303227924),(1131,140200014823574),(1132,140200014921878),(1133,3416405),(1134,1535765960001511462),(1135,29319919473858824393400328),(1136,29319919527919614859722784),(1137,3514721),(1138,2892097),(1139,436900844928311328),(1140,175934679556156),(1141,2629941),(1143,3449173),(1144,1121520016703504534),(1145,1387141674538803220),(1146,1153061709319864508),(1147,76472860098354195905847430),(1149,633902378470293671466413785241),(1150,945851479941213921694813511790),(1151,4685720720192743718944),(1152,1860020734655873062),(1153,11363577185613537116185),(1155,495449290022715430),(1156,7181361200),(1157,1116976830227316788),(1158,1153060608666992819),(1159,138552828133500),(1160,2535563671855633374902139767603244),(1161,100617461899397),(1162,1855536379099480096),(1163,262470492037476332793191841836),(1164,1117016417277452433),(1165,4686036002953455116320),(1166,855784545856987271),(1167,175934678630432),(1168,1585320400987480096),(1169,3416373),(1170,18135842874288826065534996),(1171,2793781),(1172,9150404785516812083222),(1173,1477234008789426193),(1174,8191286718314249896081),(1175,3579060210201847570464),(1176,136349105725449),(1177,29319845709414273399390228),(1178,3514709),(1179,98966248267911),(1180,53174799168548895017744278586344529926),(1181,3383655),(1182,1720444883154198590),(1184,9335052421375286984858),(1185,9408965499556786864281),(1186,1148557008301629628),(1187,9445881507353825247385),(1188,572025876313931808),(1189,495449289485787168),(1191,29319919527918515347783700),(1192,1441220604396478505),(1193,391843407506776086),(1195,1391681012522254396),(1196,37783433282875301464145940),(1197,8302034750497363517593),(1198,1445688469291941908),(1200,140754602909911),(1201,1396185707164614694),(1202,4685743240939793858592),(1203,3121473),(1204,4686035995257343541280),(1205,12544348973407935283220),(1206,2287612460464636952584),(1207,1589824000480477237),(1208,2213825479221123907592),(1209,3449175),(1210,4686035992510108131383),(1211,959366236432547864),(1212,3449161),(1213,2892105),(1214,999917328870719671),(1215,3579091732649788833800),(1216,1153061709319880926),(1217,3579060201953698324505),(1218,123314344747336099095494722),(1219,51509734935508186912649946079026003972),(1220,1819524075560099884),(1221,3449129),(1222,1661854653530554376),(1223,959382182504931349),(1224,140202833535129),(1225,37782510954693660795731988),(1226,37783433305411993916112928),(1227,37783433305410893599178784),(1228,72241508932129015689560210),(1229,175930249445393),(1230,1387141674270367780),(1231,11990861078954968186946),(1232,100617461989524),(1233,16644243489),(1234,1481734860644581396),(1235,1396149973036736550),(1237,1585335794821341216),(1238,1135012121605980308),(1239,756688306791841825),(1240,8117526774611486359576),(1241,1711437685778513980),(1242,65289927304950921354805273),(1243,37782916796576829731733536),(1244,38388006895679902000087060),(1245,756688305986535445),(1246,9445881522748531531966),(1247,37783433354950489835978772),(1248,14094753694022032130095),(1249,1823994134646661126),(1250,1013430327178879126),(1251,2287666510258040471572),(1252,193520556802080),(1253,1013423728363749521),(1254,1391681012522197045),(1255,122609976647877),(1256,4612235516959112167456),(1257,1787965337627672585),(1258,208915598884909),(1259,68727664812126),(1260,2951794330158475034632),(1261,436887649513685000),(1262,14020088513050339409969),(1263,1139534964834541732),(1264,139104865665236),(1265,114860497212360430753120276),(1266,1477234008789426201),(1267,193520556802073),(1268,9187437903399185727636),(1269,194070312558645),(1270,227057674534974),(1271,54407860551667615931891737),(1272,180326417088580),(1273,3911115114326897762322),(1274,767599902602380218662916603942),(1275,123709488218265),(1276,1477228511097069593),(1277,1148557009174143198),(1278,15385147558010427047996),(1279,1139547059999383758),(1280,3984933619668022067232),(1281,194069171585092),(1282,18135916674775919785852948),(1283,103366375415941),(1284,99517749108884),(1285,7342659925882862485639),(1286,3481929),(1287,2951794321361308139528),(1288,436887649513578516),(1289,65289927318511755197464628),(1290,1139548159443697837),(1291,118209782145156),(1292,963853888912793621),(1293,29319845686869884097691656),(1294,959367338091946117),(1295,193520556802065),(1296,936832844864520327),(1297,69827377479721),(1298,26297272838392927807021076),(1299,124828343131208805505491014),(1300,196821104771110),(1301,54710092110151312855998487),(1303,436896997912608790),(1304,2629913),(1305,2213825479221123923988),(1306,1153061709319880894),(1307,46525129951315658936051424686912978950),(1308,886394690131669080569289326636),(1309,1148554808673665120),(1310,13208868674655000313939),(1311,959367336816746548),(1312,2213825479221123923976),(1313,4686035995257209282592),(1314,1148555359906676919),(1315,15790975927630359339028),(1316,554660008236449400930075508872),(1317,990910679572709509),(1318,762637562979131893020652642354),(1319,9371909852130196578344),(1320,140203706269883),(1321,2951794321361308123144),(1322,47832312782870),(1323,62870046267194771252543621),(1324,972894631594598548),(1325,196819158491183),(1326,1585336894333091919),(1327,1711436586065240109),(1328,436900847076171858),(1329,720660063086346249),(1330,1441185969645813777),(1331,118209782268051),(1332,99517748904069),(1333,16912982191),(1334,10921436354321060249608),(1335,2582850441485029261320),(1336,68010194893611054185111712),(1337,972895731307413637),(1338,175930249445401),(1339,175932665479228),(1340,104465887019161),(1341,563017029469773877),(1342,1771072099553707761684),(1343,1333091880732508185),(1344,196819964026950),(1345,1860047125082587158),(1346,186922815889428),(1347,1531292598621872153),(1348,140754200305879),(1349,180324604715016),(1350,572025877857714196),(1351,4686035992510107975700),(1352,210015244730462),(1353,1531292598487629844),(1354,4686036005155095838768),(1355,4686022494356482277446),(1356,139104932864213),(1357,187472101801992),(1358,1013430327178879174),(1359,1117010917370028164),(1360,3468402264857574031380),(1361,138550612819992),(1362,8191250689517230866567),(1363,4058675554468357259286),(1364,4686035991410395021337),(1365,7342628397935618048132),(1366,122060287959187),(1367,7969817686545534189713),(1368,1062973771169046661),(1369,7785350250207089180806),(1370,1121512867729408024),(1371,14906410433264178659360),(1372,972869339471618183),(1373,414379000178327572),(1374,114859316620748507757060116),(1375,196820836663366),(1376,1711437685778456636),(1377,9445746394416664543327),(1379,9445746394417134698656),(1380,980554901272097694701622673440),(1381,972865490711134341),(1382,990910129816895621),(1383,124257968619629),(1384,37782953658532082238308398),(1385,1531305795311542354),(1386,7969952822025031950489),(1387,572025878461677616),(1388,124807187701924),(1389,124806717800596),(1390,262463237744544753136515039236),(1391,138555176222816),(1392,196819964059686),(1393,1139533865390080096),(1394,9187478468785342161058),(1395,100617462079638),(1396,15385147574503235821645),(1397,222108462850094),(1398,572004984653225992),(1399,4685743240939995136020),(1400,6490685541978626338274668043477024),(1401,1441221703438303264),(1402,202318663221296),(1403,2576135922632292076293463875248172),(1404,6267579042081335271672296522612780),(1405,100617260679231),(1406,999899734335553686),(1407,9408663735841026490518),(1408,68010121088617062100770900),(1409,11807303344999421444116),(1410,77380661434328480908484770),(1411,15089999660526044921902),(1412,4686035992510107975705),(1413,116558434312327),(1414,104465887043719),(1415,4685968444563615367206),(1416,9335065929974743187604),(1417,1531292598487629877),(1418,108207052182773767941316718),(1419,572025877991956533),(1420,972878135564640404),(1421,1153060607526371541),(1422,1720444885033402430),(1423,138550679412790),(1424,314468810091802611547632033836),(1426,140200014946457),(1427,138004548583588),(1428,15238334714857421979688),(1429,1153061709319749822),(1430,14647012062339038109700),(1431,123323420585954960468361248),(1432,1072075116632156291904443719688),(1433,7464233776523039325297986289139756),(1434,130568674428267821642678304),(1435,175925887311904),(1436,9408956470916921106580),(1437,188022327025683),(1438,3023129),(1439,32988100501524),(1440,1612342547366469673),(1441,136354408882380),(1442,68010121075104611535298600),(1443,9408979025201693687970),(1444,1139510223473844372),(1445,9335178530960543686844),(1446,175934544355360),(1447,1585320400853245984),(1448,1261030437799796758),(1449,1148557009912037485),(1450,1022660577868606779893926428694),(1451,8117549295912521187534),(1452,15348168481126505193494),(1453,12986998773583396085792),(1454,1711436584052031547),(1455,136353871487108),(1456,1720444884831576111),(1457,2576128490155799620174094440783916),(1458,1153061709319749815),(1459,1139542110049312935),(1460,162730472669201),(1461,959370086870974611),(1463,208915598639163),(1464,108209707982415902366040087),(1465,1139534415213011077),(1466,1135029716073300092),(1467,196819964149847),(1468,824251100919676968),(1469,2150158270771006118223683948429316),(1470,77380587498732848476881044),(1471,990910129817288852),(1472,1139528367697231896),(1473,1477224662940590105),(1474,115465402853036562720612384),(1475,1441221708136013856),(1477,1261030437799796756),(1478,1333088032240345093),(1479,14508622630536774728974344),(1480,968378385771675814),(1481,972895727079120967),(1482,1720444884026376251),(1483,76170591758970140204089492),(1484,1819512527466668073),(1485,75263749797769335767507092),(1486,3579091739247529984008),(1487,1121517267924459716),(1488,1148548762098712766),(1489,74961592143371466979074180),(1490,4686022494353931821081),(1491,999917329072046230),(1492,1148557008368713906),(1494,1139528367697362984),(1495,4058598974581048131609),(1496,1139534963693494445),(1497,108207052182773765256364070),(1498,65289853495502267374305415),(1499,8302030245798761267240),(1500,1139547610023633084),(1501,1059708713483270558811305730080),(1502,4612235516959716245536),(1503,122408425186410819356295234),(1504,119688342092277903713206338),(1505,102770058275970783923052564),(1506,1121517267924459668),(1507,13208692997978602389567),(1508,140202162446514),(1509,1148557009912430780),(1510,116010624778388),(1511,14508622639543973983731720),(1512,1148557009912316094),(1513,175930249388049),(1514,188022327492630),(1515,123159329734855),(1517,193522435891294),(1518,1261055728110739476),(1519,138000857333908),(1520,999917328869679127),(1521,1117009815845118086),(1522,29319919473846178935898120),(1523,9297978721614351212598),(1524,1000287590490664064107285938198),(1525,226503556464672),(1526,2287643989510520569864),(1527,1860091657988292718),(1528,1153061709118423246),(1529,1153061709319749838),(1530,1720444885033402462),(1531,140202162446517),(1532,981900731069595794),(1533,1531292598487629849),(1534,1148555359906619455),(1535,9408979012007554154658),(1536,1387177408398270484),(1537,170427993702447),(1538,9408839372927153684625),(1539,436900846270644241),(1540,1711436586065690677),(1541,16040648838),(1542,140754200223897),(1543,1153061709319626942),(1544,139104932864216),(1545,140204444491992),(1546,534840878017641273863835893800),(1547,139104932864153),(1548,9335065929974743072916),(1549,194071185162320),(1550,65287897906426778783719557),(1551,13209017296739560808518),(1552,123709488251033),(1553,140204444491929),(1554,7969817696441138839687),(1555,119861063303365),(1556,1711436585126035509),(1557,8191327264458147291289),(1558,1153060609606516909),(1559,37782510954696409440813088),(1560,7969808679346279424133),(1561,7707625166437384932232767803457585),(1562,1153061709319733421),(1563,1121520014555553928),(1564,7969961829224487764102),(1565,972895731106103430),(1566,100617461874836),(1567,118757524643975),(1568,24025776207),(1569,210015244501054),(1570,1661881594988331040),(1571,4058720595962860273696),(1572,7969961801733609947271),(1573,572025875844210708),(1574,140202699489376),(1575,1445739052934217752),(1576,100617260753049),(1577,37782510954693660795961382),(1578,824251100920053800),(1579,117110136520837),(1580,972895731307823254),(1582,188022797295638),(1583,855784546461139112),(1584,732915817959602118987337768996),(1585,196820836663334),(1586,233653603672112),(1587,1008927827197329615),(1588,572004984653291537),(1589,1134990674685763608),(1590,8389402672),(1591,69827377422389),(1592,9445881505701604622486),(1593,118209782366271),(1594,572004987136426006),(1595,7969961830873688367239),(1596,436899197472735254),(1597,4612122917624860639254),(1598,563003284903133216),(1599,8389402665),(1600,1396163716931960851),(1601,9445746394417134674080),(1602,1387141674270367764),(1603,990910679573217413),(1604,572025877991956505),(1606,8191322758109472415891),(1608,10330568524685056933913),(1609,1261061223655587860),(1610,1148554259522642124),(1611,7859200276895636701224),(1612,871606505633623526136498110519),(1613,32039855016569794759639046),(1614,138549739888680),(1615,8302025742199402438809),(1616,8302034753247350751377),(1617,140204377366732),(1618,140202162692249),(1619,9408979012007419895970),(1620,169330495365170),(1621,202317522141225),(1622,1153061708313141438),(1623,11363757328498919055401),(1624,105016045502636),(1625,77379554463065167384281233),(1626,26297162157915840696205332),(1627,972895731106570390),(1628,227057674731558),(1629,180877045629008),(1630,1121520012542247048),(1631,1148557009911275583),(1632,972894631594926228),(1633,3579078225700204052500),(1634,2287666511357552099350),(1635,9408852906269715611783),(1636,1441205211233591313),(1637,140754200305817),(1638,53332622893123),(1639,77380661434355418943291554),(1640,8523481155),(1641,9445881507353825247377),(1642,999917878962176135),(1643,911161349673091961801796861996),(1644,8191327264457945718919),(1645,999917878962151559),(1646,1121518367436087431),(1647,262463237744553761984097697801),(1648,7969961829222810189991),(1649,119859250946183),(1650,1616862088905768998),(1652,68010194893611054184792209),(1653,986407079945396372),(1654,1130525566757953671),(1655,175926021685273),(1656,4058675554467820527638),(1657,6247244621162532862840330308976646),(1658,1153061706366836926),(1659,9408979025201760682172),(1660,1747425245675167748),(1661,279252317310812180),(1662,89462761392976722774892552),(1663,1153061709319774398),(1664,24696963089),(1665,202318663221295),(1666,999919528296767623),(1667,119311306506264),(1668,38387453493361538668937248),(1669,2695489),(1670,175928370511932),(1671,1130525566757953741),(1672,120411020517526),(1673,1148557009912447198),(1675,100616455241875),(1676,1139534415213011140),(1677,2576128491667288958603705482330156),(1678,911161349673136999998436245570),(1679,1013432522979860520),(1680,140204713124056),(1681,1148557008100057199),(1682,140754200207513),(1683,4686022487209388146720),(1684,633902377437149884406499500192),(1685,1148557009039925461),(1686,959366238378950809),(1687,1013428675696337044),(1688,999917878961823879),(1689,968366288995155992),(1690,1540282755446136851),(1691,999917878961578119),(1692,99143871261569238558179398),(1693,2576128491667288936085707345477676),(1694,11437553313092724973609),(1695,1153060609606779053),(1696,1022438075987951764),(1697,2150175606465544500002193808932908),(1698,1121515609998917656),(1699,6247613583818495608105924764778516),(1700,176480139657278),(1701,196819158351879),(1702,25691961333321128002977817),(1703,7969952809927987896372),(1704,9187469458837174001826),(1705,139104932864215),(1706,202317522280496),(1707,1531277205459083284),(1708,11275468849),(1709,8265100695865148883040),(1710,1008926177124515936),(1711,9335174017465445949646),(1713,999917878961954963),(1714,1153060608667254963),(1715,68725315903541),(1716,77078319289972425771098260),(1717,12685050031),(1718,119687567288493311217205314),(1719,1134999471584419880),(1720,2031657),(1721,1860038328989442089),(1722,14647106643980540108804),(1724,139649251926056),(1726,202318663131184),(1727,1396149973036736553),(1728,210015244755006),(1729,11807051206643348209696),(1730,9372081033454781391001),(1731,9408965499557256626326),(1732,1531274456545263621),(1733,188022327238678),(1737,180325746081860),(1738,140200014823577),(1739,1148557008301646014),(1740,7859051647112414560389),(1741,1315075283132653581),(1742,1720444884832075831),(1744,7969952794534355320979),(1745,123709488275609),(1746,9445881522747591794850),(1747,436879403981676566),(1748,4685896366076239069216),(1749,1842030525804879918),(1751,959370086871089305),(1754,3578947599867580825625),(1755,309517049676330112222436499502),(1756,1441205211233648665),(1757,1711436585126027349),(1759,999917878962077849),(1760,1121518367435964569),(1761,1333091880732491801),(1762,227055460081702),(1763,13826056359),(1764,47832447131673),(1765,1022615853111018767876459323414),(1768,227054990278678),(1770,210563859464279),(1771,14094924861596077383774),(1773,810731505945059460),(1774,1333091880732368901),(1775,100617462005910),(1776,1008906931979452512),(1777,1387137825308483604),(1778,1720444882952634415),(1780,119688268305299409180672066),(1783,1008885487810977801),(1786,1612349144436236329),(1787,47193029724323313617888397695094226948),(1790,193520556679200),(1791,1116976278860898357),(1793,465527215438950561632823577518010874216470),(1794,824256599887724697),(1796,140200551743650),(1797,1008889885857849365),(1798,1143997876692230165),(1801,981897982156013608),(1802,1657385141381210181),(1803,67102135271651103980306574),(1804,8191336241416805433486),(1805,1153061709319487662),(1807,1819512527668027438),(1809,8264952076524132671509),(1811,10330613578273650843668),(1812,32987026718737),(1813,14906410421716219519008),(1814,1819478441398149124),(1815,15975150601404045008901),(1816,103366375415977),(1818,1153061709319430239),(1819,1747420847360221188),(1820,7464233776523039325297986289106985),(1821,105015642783906),(1822,819738700769837077),(1823,77380587633858429484122274),(1825,972878135564640392),(1826,37480722203630075017445420),(1827,202315508613167),(1828,837764099563724943),(1830,227057674674238),(1831,175924880678944),(1832,17614238568165740544017953539158491140),(1834,210015244476503),(1835,136351724003460),(1836,136349643087893),(1839,1819630178432114720),(1840,792313664997628419433094897696),(1842,38388006895682650913603639),(1844,1135007721545826428),(1845,563009332753899570),(1846,2535563671855448907461402672087084),(1848,837766848812695697),(1850,69824826974216),(1851,2150158270771006118239079124811820),(1853,1116971876451819540),(1854,227807264501402406704774324244),(1855,12102523324817591599174),(1856,732876825526582012090662428678),(1857,32038969464750270505459718),(1859,6491064351629503786345736662335494),(1860,8376907545156637694326583937089540),(1861,15237506048676554334263),(1862,2576128490155799620174094440710188),(1863,1144014372185038888),(1865,119860794851527),(1866,927850937397469334),(1867,1013431976379195590),(1868,1261061223655571464),(1869,1148557009912258713),(1871,2576175536713622981926657091674158),(1874,9335169523762027266236),(1876,1010196854899879905402200621122),(1877,999917878962077875),(1878,67103352950414751847989380),(1879,1139528367697477686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a069c19d1839 0x1dc450f87210d9a 0x144466c86e901a6 0x14d408e8e130f4e) (w 0x7c03187e7096a 0x30f2069c7db08fe 0x2b43ea40df825e 0x34c3c489ef01be)) (q (w 0x18c3f384b50fc2 0x142405840ad8fb6 0x102c50140b18756 0x144470940d393ce) (w 0x49c64b40df893a 0x7c06f858f19ba 0x18c0568bc50fa2 0x37e14b8018815b))) (q (q (w 0x2e6a115cc2f11c1 0xa5e00c8485110e 0x113422985531799 0x39dc15343958032) (w 0xcf41a1824f1606 0x17642548994872f 0x1b41b487e88777 0x7e00f87e709c2)) (q (w 0xda60c2825b0155 0xef618988811d1d 0x293c1de88751a19 0x22ac17144058fd2) (w 0x1fa452782e390a2 0x17d42db8a6088d3 0x1c5c5ed44a9911a 0x32743ee84a98952)))) (q (q (q (w 0x154e3f380ad1ade 0x1a6c07180d50f81 0xc5464280ff0582 0x35a43ea8d870512) (w 0x200c28c8485102e 0x93c18986b508d2 0x30cc3ae86b1067a 0x1f842a984e709c6)) (q (w 0x35643ee819d0fae 0x65464e86c50686 0x18c056801f1ade 0x36c1a7401f8fce) (w 0x6fc33f8d6c869f 0x1c4c61480e30afe 0x1e2400f888d0c96 0x154c32787db069e))) (q (q (w 0x1f743f087d71006 0x2b46b78195193a 0x1044022401f8fce 0x121424c87711ab2) (w 0x2d5436141bf8fb6 0x35b473086a51aea 0xd3e27184e70692 0xd3c1dd83490455)) (q (w 0x223c40180e501ae 0x1bf427384b281cb 0x3944b5894f1986 0x1f540df841d111e) (w 0x1f843eb8405164a 0x17da072c0190fba 0x19bc446872116b6 0x6fe51981390cce))))) (q (q (q (q (w 0x17dc2bf85a71d11 0x1c54366888d0686 0x33c4e487210e2e 0x28ac63d81bf01b2) (w 0x7c00c80e50f12 0x1f746b78195193a 0x1f9c3f08063015a 0x186460a82d0803f)) (q (w 0x18e243819f0236 0x2c0a067ca070031 0x2c02072c18d01b6 0x7432241bf882a) (w 0x4fc0b781050202 0x19bc33d8e2b0272 0x278a115c18d0d9a 0xc8a1a4c6fd0eba))) (q (q (w 0x29d419e827105b6 0x5b436688030456 0x8ae17f818d0cf6 0x62157c2af0031) (w 0xac400c42b38566 0x3d607a80188563 0x6215ac2b50031 0xa7c07c42b7856e)) (q (w 0x3ae075801881f3 0x62077c0ef0031 0x3dc00c40f181e2 0x72e0e5801881ef) (w 0xc2a149c2930031 0xa5400c430b853e 0x7360e68018852b 0xc320e8c1d10031)))) (q (q (q (w 0xc2400c430d853e 0xd3e45e80188613 0x62202c6f70031 0x268400c4469987a) (w 0x31e14f80c68967 0x622a9cb250031 0xb9c00c45e995aa 0x1866504801885cf)) (q (w 0x62320c9ad0031 0x2c1400c4307860e 0x1bde57f80188dd3 0x6237fcae70031) (w 0x2b6400c47c194d2 0x1f6656d80188fa3 0x623dac7b50031 0x2d9c00c47f996fa))) (q (q (w 0x205e58680188fff 0x6242fcbf70031 0x34b400c486d993e 0x1a86350801890e7) (w 0x6243acc310031 0x244c00c4881943a 0x223e14f8d6a910f 0x388a449cddf0031)) (q (w 0x1dd400c48ab853e 0x22f671880188eeb 0x62476cda50031 0x36bc00c48f99672) (w 0x244e14f8cb0920b 0xca214ec29f0539 0x2ac400c4329853e 0x1dde3bb8018927f)))))) (q (q (q (q (q (w 0x622a8c5510031 0xa7c6ed494d9c7e 0x255614f8bb4929f 0x623c3c7870031) (w 0x25dc00c495f9692 0xa7e14f893692d7 0x620eac1d50031 0x2ec400c493798ae)) (q (w 0x51e0a3801892ef 0x624d0cbdf0031 0x8c400c49a9979a 0xfde1fb80188463) (w 0x620a2c1450031 0x17b400c49ad9546 0x278e5b580188bdb 0x620a1c1430031))) (q (q (w 0xef400c44998932 0xef60dd82aa8033 0x27be09581250de1 0xa241608d3d0ae9) (w 0x10ec2dd855c8aeb 0x269c18f85749407 0xfe42bac1bd0376 0x1a9c35688890d22)) (q (w 0x78c13888fe87f3 0x1bc655c86f0940f 0xb3c55c820703e5 0x2cdc3f24a0982a2) (w 0x1d563aa8b36943b 0x28ae23a842716ad 0x2c4405f8cd51d59 0xecc27f842716e6)))) (q (q (q (w 0xbc458340bf88ea 0x293e2898dbe945b 0x25e05380970681 0x3a1a534c2ff0be9) (w 0x19bc09e80690e3a 0x6544f387210d9a 0xe2238ec109027b 0x16ec5a083c10a56)) (q (w 0x39845ea83711b26 0x2214205882910b2 0x6545178c791276 0x1c84366871510a6) (w 0x1c6c39e871912f2 0x20a438e840b0a4a 0x214c252819510b2 0xbdc189812c8a57))) (q (q (w 0x2a8e13d8b370682 0x275a525c0f31495 0x223455e49d78b6e 0x11744244ab19246) (w 0x2ae6605846a88bb 0x11742138475198e 0xc4c31382770646 0x1b1419e8a75049e)) (q (w 0x17540c680db1562 0x20f426285db0ae6 0x175c43385071cd6 0x1d742fb84bd10a6) (w 0xbdc2dc88b30d62 0x2ac613c81fa88bb 0x309a0a0c0010281 0x11d468c8cb7138a))))) (q (q (q (q (w 0x68c43a4abd884e 0x2b1627f8d2890eb 0x173416381ef1875 0x248c46d8bc283df) (w 0xeac26e81a8858f 0xbdc6624ad58742 0x16e45d24ad98512 0x35f256dc31b198a)) (q (w 0x304c4264ae784f6 0x2c062438d2e95ff 0x1c0c4b182870565 0x804345888915fe) (w 0x9e4580880703be 0x1de43ee8065090e 0xb401780850dba 0x2132004c0091086))) (q (q (w 0x35fc381831319fe 0xa2465486a71112 0x1cfa017c1df0c5e 0x30dc40346dd8372) (w 0x308c426827b0d82 0x32f42f680cd05ee 0x2400385670fba 0x339463140098a32)) (q (w 0x1ca463145ed8b72 0x1c0c2c986b90a1a 0xc6c28646c18636 0x67c378450d83be) (w 0xc4c16682d10536 0x201c1c082ff0ad6 0x175c13d85930a1a 0x18bc316884b109a)))) (q (q (q (w 0x2424387dd1996 0x2642485671092 0x38da378c5671091 0xc6c33147038c86) (w 0x2bfe1758bca92c7 0x333c270858911ce 0x1f2a580c6291a26 0x266c36588e3097a)) (q (w 0x6743bc818b04f2 0x2442186f10fba 0x201c6ca884c8f97 0x32ac0eb81df0b26) (w 0x1b244c5873d14da 0x1d417b819b0d8e 0x1de420686f10fba 0x66e0048843033a))) (q (q (w 0x164c40385511099 0x1cf45368cab03be 0x1eec36386c91316 0x1014403499b8fba) (w 0x80c53681b903be 0x95c2c24b058fba 0x2a405385b3078a 0x1a4c34a865d0e86)) (q (w 0x393c16b82eb160a 0x9e44cd8cc90686 0x10340cd884b0fba 0x24421884900ea) (w 0x1de40c586f10fba 0x2a8a053c7cb033a 0x32ac08d87430d9a 0x24421840b0b26))))))) (q (q (q (q (q (q (w 0x210c0ca86f10fba 0xcbc51a419b8012 0x98c3c242578c52 0x95c08d832f11ae) (w 0x66e424819b109a 0x361c28a89871a8d 0xc4c07f81bb0042 0x269c16081fd14da)) (q (w 0x1d0c35e86950d62 0x21144838d5506ea 0x29c00488431032 0x66c403828903be) (w 0x9ec424884d0bc2 0x16ca0fec6f10fba 0x203420582eb16a6 0x1ae4444873d0d86))) (q (q (w 0x164451a83131afe 0x24421827b03fa 0x66c40386f10fba 0x1b04424884d0c52) (w 0x1f740cd880703be 0x31b442141fd8de2 0x9ec0fe884b0012 0x3a320fec6f10fba)) (q (w 0x654686826d1c9e 0x1bc41d887dc84af 0xb0600488430816 0x66e160819b1095) (w 0x28d45e58331060d 0x21342c8857d0c52 0x21144b18c471402 0x21240fe88190f76)))) (q (q (q (w 0x102c37887dd04f6 0x66c40382c11096 0x65425b80091086 0xe52004c0091086) (w 0x349407a8d4f0bfe 0x212c00488351a8a 0x212409981fd0582 0xc0c4084009814e)) (q (w 0x16f43518746814f 0xaac15381bb037a 0x7f61378e468337 0xb0618184bd0c95) (w 0x2fe216bc4ab1a85 0x28121cac42b0852 0x17c50543c58212 0x145608885b280bf))) (q (q (w 0x33ca32ec0ef05c9 0x158c35881e103b6 0x192c2fa87250eba 0x1a8e18185930bae) (w 0x17dc2fa85a5157d 0x1bc625e88648b4b 0x221449d8a8108b5 0x1f2e273859506ee)) (q (w 0x248c0b480250555 0x24dc62a40258cea 0xff4650499b825a 0xe5422649a78ee2) (w 0x157a1e3c453078e 0xccc5ab455f881a 0x11dc213850b0a22 0x4f43ef43338fca))))) (q (q (q (q (w 0x4bc25284d10faa 0x11b457280ff1a66 0x1f5c3d287e10666 0x4f63f28477084e) (w 0x3422199c8831abd 0x5c410c48838816 0x13fc31683b3002a 0x4f405687df0fd2)) (q (w 0x186c3ea40158fca 0x543f3818d1486 0x1e945728c9d094a 0x4f43f280ad0fbe) (w 0x11dc213846d1a66 0x13dc21640158fca 0x11dc213801509fa 0x1f9409e80ad0fbe))) (q (q (w 0x2be43ae8a5e802b 0xa5a056c5d70d62 0x424252878901ea 0xd142de82bf0bea) (w 0x1d9435e888d0e4e 0x31bc6ce876b0ec6 0x543ee87d51d1e 0x1f942c985d70c16)) (q (w 0xcf4189899a827b 0x866149876b0d9a 0x317c62a8a6b019d 0x8643098313025a) (w 0xa4c51f8789031a 0x164c2eb85ef0f4a 0x16b40158c548433 0x68404f84131396)))) (q (q (q (w 0x39543b8831315a2 0x129c4e0877d0c26 0x1d6436688a90e7a 0x17d41ec875d0ea2) (w 0x1f743eb84a5176e 0xae2c985d7002a 0x1cf400889a70b55 0x1e243ae87590d9a)) (q (w 0xc7456880630be6 0x184c72a84ef0626 0x1f743eb8a910efa 0x164c2eb8481002a) (w 0x18e09e802b0fca 0x81406683c70a7d 0x16f43b882a70342 0x1c9c39e83451a02))) (q (q (w 0xac03187650ece 0x164c09e8219015a 0x543ee87d70fc2 0x17bc64e87e50902) (w 0xac60987e88057 0x1fa2015c7e50902 0x384c63483ef1a26 0x1e8c6ac87890ee2)) (q (w 0x150429e819f0342 0x30c31784d11042 0x120400a87dd0056 0x348400f402b8fca) (w 0x18e3f2802b0fbe 0x1e2438e8b650fa9 0x99c2528063090a 0x1f5c3d287e10c52)))))) (q (q (q (q (q (w 0x1f7c00f80150fba 0x1f72031c7e50056 0xac3ef80150c92 0x1b2015c0630fd2) (w 0x1f7a031c02b09aa 0x1f743f486491532 0x1b209ec7e5002a 0x4f403188b70b0e)) (q (w 0x3752031c02b0fca 0x543ee88510b26 0x18c3f3802b09c2 0x1f7c01585070fd2) (w 0x563f28063003e 0x21443b1888d1581 0x17bc64e80150fb6 0x102c13b86148057))) (q (q (w 0x11fc34387df0f12 0x234c3d4804f08f6 0x1f943f0893b1972 0xc4c54885b50efa) (w 0x3a3c097831b063a 0x1f7430585930c2e 0xa9411985ac80c7 0x32a2036c2f504ee)) (q (w 0x4bc09680630d4e 0x185c2dc83131d1e 0x1f742c9860b1522 0x4f600a87db0282) (w 0x1a1c3ef840b04a9 0x156c3d4804f08f6 0x1f842da85df18c6 0x81615c87dd0b26)))) (q (q (q (w 0xb342e681ef19c1 0x1f6c0a087dd05a2 0x66469341ef802a 0x11fc3ef87890816) (w 0x8663ee87e508f6 0x1c9c3f2820503de 0x4f43b3873d0eca 0xac00a87db0282)) (q (w 0x1f6c0a08b7883df 0x13c3434205802a 0x220a027cb0f0ab6 0x174c31787df0332) (w 0x16d410c87e50fce 0x1d9439382b9009e 0x5043f08593027a 0x335a10cc0150fb6))) (q (q (w 0x305c3ef840b087a 0x13c2dd82190f12 0x1f943f385930fc2 0x1d8c46d80150fb6) (w 0x1d9c39e87650e4e 0x349a027c2b9027a 0x305c3ef840b032a 0x74420242198fca)) (q (w 0xa5e37f83070446 0x177c10c878910fe 0x543ed87a505aa 0x36e410c8788878f) (w 0x181c31785d50fbe 0x15f419d82eb0c12 0xf1c0278d0304e2 0x1f9410281ef0626))))) (q (q (q (q (w 0x1cf43b586b10d9a 0xac3f3813d0ece 0xa1c53c8788809f 0x4b4155806d01c2) (w 0x8d419d8313025e 0x13c13b85ad0466 0x1ac436687dd0b26 0x4f43b3873d0ed6)) (q (w 0xac00a87db0282 0x16b411a833a809f 0x12dc290406d84ee 0x1f7c6aa83390b52) (w 0x1f6c2be86090c5e 0x7be17587e7002a 0x1f7c31781a30a8d 0x16b41fe8d590816))) (q (q (w 0x11fc3f381ef0b56 0x543ed81410fba 0x81623f8c1083df 0x7bc1028d0d0fbd) (w 0x5043ee87e70f12 0x7be36680150fb6 0x1f840c686b719dd 0x1cc4036866f0eca)) (q (w 0x1bec0f181ef0d7a 0x1da4471860b1d1e 0x164c3f287670e7a 0x1dac366804f0faa) (w 0x384a015c02b027a 0x22dc28785090b0e 0x1f9400f8b47175a 0xac3f480150f4a)))) (q (q (q (w 0x1e946538bac809f 0x343c70941ef802a 0x258429e83eb17e2 0x29a210cc4ff08f6) (w 0x8643f242338986 0xce431687e48673 0x13c3ef802b0fd2 0x58e07081628673)) (q (w 0x1e221e3cccb0fc9 0x1c0446d83c717f6 0x1f94316837108b6 0x1f9c19c87dd083a) (w 0x1fa402787df03de 0xae00a87db0056 0x16aa027c31d1bc9 0x6544b141ef8802))) (q (q (w 0x1f5c3f083e7130a 0x355219cc0150fb6 0xce413b8235117e 0x36e43c443398b26) (w 0x245c238827708fe 0x16dc15f843d01fe 0x27b46ce836b0b72 0x1b3435e88db1152)) (q (w 0x16ac3a187390e6e 0x1f543f28e8f0672 0x543ed87d70fc2 0xafe20585930c16) (w 0xbd423f89af0b5d 0x9dc71d812d162a 0x24ec09787a5044a 0x2d3a19cc5ab0e6e)))))))) (q (q (q (q (q (q (q (w 0xce448b842d832a 0x1f842d5874111c6 0x543ed840b0fae 0x18623f80608673) (w 0xcd41d382c70259 0x311c38b83750626 0xd644f380d30cc6 0x1a7c1f38585130a)) (q (w 0x102c2c987d70fc2 0x7c2f780150fb6 0x7246aa40d38332 0x6640698277046a) (w 0x164c19c80610f12 0x1f94069c2bf025e 0x72627084e509d6 0x11ec54e83af06fd))) (q (q (w 0xc4c58a8e8e857f 0x182c49d89ed066b 0x6843af43398b26 0xce439b8d010ee2) (w 0xf641f082bf1c26 0xce623d859309c2 0x124c29f8ce91689 0x115427084f10342)) (q (w 0x8b434b870f0fbe 0x34042d885ab0ee2 0xdd63ef847b0fc2 0x18142a082eb14ed) (w 0x184c3f385d50c5e 0x1d0c36685931b02 0x24ec19a87371152 0x11ec2c9860b0e6e)))) (q (q (q (w 0x34044d38374866b 0x1f9423d8339066a 0xac27081c90fbe 0x18bc6c141c98b26) (w 0xce629f853d0316 0x105420982bf1c25 0x11ec68087710672 0x1d9c366873d0fca)) (q (w 0xc5c2c98b950ed6 0x238c2168d1c8673 0x1df43b387690e7a 0x13ac3f2801f0bde) (w 0xce43ef840b09ca 0x138400a87db0fae 0xdac6e043398b26 0x1cdc0cc89ed0f12))) (q (q (w 0xc741388d550e96 0x95463143758b26 0x13841ba87e4875f 0x34044d385b0885b) (w 0x1f9423d833504e2 0x10b43ef859309c2 0x72601583390392 0x11ac29e8d0f1d25)) (q (w 0x93463143358b8a 0x7c3f2424d96c2 0xce45a387e48673 0xac27081c90fd2) (w 0x18b410c43398f4a 0xce43ef81c90fd2 0x1d6c3f941c98fca 0xd2449a8a250d9a))))) (q (q (q (q (w 0x3274543818d0986 0x1f6c0a087e11376 0xdc41e38789002a 0x1f7c3ee860b0c5a) (w 0x7245d687e5003e 0x1df45684219802a 0x14fc1fe8d791162 0x2a1c3c48487033e)) (q (w 0x1b3445488ef1382 0x17d43ae87510eae 0x13bc2eb8c9d0986 0x1f7c10c87e909da) (w 0x2eb40a087e5003e 0xac27081c90fba 0x7e00a87db0fae 0x8cc00c8e4d0ea1))) (q (q (w 0x1f6c0a08d670bae 0x386200cc60b002a 0x4740db842f00b6 0x643ee85351842) (w 0xae6b381408033 0x643f4862d078d 0xf245628e128033 0x72623d862d12c2)) (q (w 0x1dc416f8b3d1a01 0x384c2388cb301fe 0x7243f485931d26 0x86623d83c90a8a) (w 0x28f215fc3ab057d 0x8cc55487511276 0x18bc3f38c9d0bae 0x1fa42c982bf0432)))) (q (q (q (w 0x543ed847b0392 0x86611583488393 0x2eb40a08c89193a 0x1f5c3f081c90fba) (w 0x1e244dd80150fb6 0x129400a87db0032 0x347c3ee4019803e 0xbdc57741c98a02)) (q (w 0x14cc29b85d28457 0x1f9400f81c90032 0x10bc09484728033 0x7c2f784d88393) (w 0x2fca16fc0150032 0x258426b83a10a26 0x6400f8629002a 0xb7c0a087dd0fce))) (q (q (w 0xce63f280150fb6 0x13943be837501a5 0x1f9409e859309c2 0x5043ee87151152) (w 0xd2a069c0150fb6 0x13840308397124e 0x147c3ea86c50cce 0xb1c52e88cb169e)) (q (w 0x65417b89eb15de 0x1f6c07387d70fc2 0x7c25287e5002a 0x5043ee80190fbe) (w 0x1fa400a87db05be 0xc4c1fb40618672 0x6544b186630faa 0x7c25287d70fc2)))))) (q (q (q (q (q (w 0xce43f480190fbe 0x1f6c16f814100c2 0x13ac0314061802a 0x272438a80d31152) (w 0xb7c0a0801f094a 0xce43f480150fb6 0x1f7c03087890332 0x1ee451e40158032)) (q (w 0x39f200cc5930b6e 0x130c20e80dd031a 0x319c5a3401f8282 0x186314896117e6) (w 0x16fc2db89cd1951 0x18e5238935087e 0x1e72069cc5d1091 0x15d4481413d9532))) (q (q (w 0x36c073879285bf 0x4f609e8b808673 0x4242c984570dc5 0x161c64a82668697) (w 0xdd6268862b1a56 0x91412485e30c0d 0x2cc05584151232 0x1dfc2418c3e848b)) (q (w 0xe5e0ca819110a6 0x278407980ed1056 0x2bbc43343c788aa 0x448582f7019a) (w 0x1f241ba43f7878e 0x33ea21ec9e1085b 0xbdc4ae443f8512 0x238c64c44578512)))) (q (q (q (w 0x139c27182a70d5e 0x20a442c84570512 0xaec6e2446b85ee 0x1154442846b01a6) (w 0x12ac3d840d3887e 0x2c0c6fe8921122e 0x115c06986a70e2a 0xdc421f8319062a)) (q (w 0x148a069c8591052 0x1c544908c9909c6 0xf3215dc40b0d86 0x9fc3bf83cd833a) (w 0x334069443f84d6 0x214c1e380011216 0x34e22a83f7087a 0xc4c48e827b0029))) (q (q (w 0x385a1e3c33d0686 0x288404a80910a2e 0xff403d819d0132 0x13a42af85230efe) (w 0x1d843e4845510ce 0x16446aa409590a6 0x148c270843f148a 0x238c04a85e10816)) (q (w 0x20ac36486cb0e7a 0x3cc069880f01da 0xf1c429845513c2 0x242c17b80ed1056) (w 0x3cc069880f0002 0x32aa04ac45513c2 0xab400a8a1d0a4e 0x13840cf853f07fa))))) (q (q (q (q (w 0x20ac43386e30b26 0x242c17b80f301da 0x25424184d10002 0x2541ba845513c2) (w 0xe5c22a89e10f92 0x278407980ed1056 0xd541a9409588aa 0x114c3e48a4b184e)) (q (w 0x2c44214842b09a2 0x11544f080950906 0x34c0ca885281a7 0xe9420b8030855b) (w 0x3240ae84510756 0x26a422840318436 0x99443d83d1006a 0x3fc602818510ce))) (q (q (w 0x2040ce811b101e 0xd604e8213118e 0xc401a84e10551 0x3fc156809513c2) (w 0x214c46384550226 0x14ac04e819d01a6 0x34c08d880f01fe 0xd6069852a8063)) (q (w 0x114420d8dd10575 0x2164414808f07a2 0x46c40788c701fe 0x21ec43340c990a6) (w 0x8ec73881cb14a2 0x11544f08d990f92 0x2ac1f683ef10a6 0x2040ce809f14ae)))) (q (q (q (w 0x5d40bd8940813f 0xd8c006841714ae 0x8ea006c19d08a2 0x9dc63240ab8412) (w 0x164473086830d92 0x90c1858a5115b2 0xdc5a58635060e 0x1f2405580b50796)) (q (w 0x11544f08363007e 0x216441483b50d4a 0xde4298a2f18f2 0xe5401b84e11191) (w 0x27c00685c50836 0xc401a840b0192 0x67404080d310a6 0x3fc156809513c2))) (q (q (w 0x46c4078455118e 0x386c4478604801b 0xc9c4de40318bc2 0x344244035999e) (w 0x22a4026400d823a 0x5201bc5931276 0x256175804d917a 0x352a04fc5d90959)) (q (w 0xa340de819b15ba 0xa9c15585bd0516 0x17d42bf83988157 0x223417c85c11812) (w 0x40408286388193 0x5765f3880481a7 0x20120bac4bd0e09 0x4426417b896e))))))) (q (q (q (q (q (q (w 0x1b8c43341859082 0x38ec166419b9092 0x101406781d113de 0x28ca0e5c7bb0526) (w 0x1bfc0c680dd01fe 0x9ec0e582eb060e 0x1a2a0e5c7bb106a 0x4dc44d4209806e)) (q (w 0x1a2c6318af314da 0x164c01b850d0d86 0xc6c004879504f6 0x2cb4564413783ee) (w 0x4fc09c8dfd00de 0x5211dc66d11c6 0xeac26b41cd839a 0x12945a342438742))) (q (q (w 0x16441c38c4709c2 0x9ec3dd8b010816 0x243ca8199002a 0x4fc67e877684cb) (w 0x1b343378695166e 0x102c03b894b166a 0x21342c9819904f6 0x243ca801504ca)) (q (w 0x1564632866a84cb 0x1dc5088a7d027e 0x2aa156c19904f6 0x1b1449d89231bc6) (w 0x20644228b370d86 0xbdc004879501c2 0x149c59b42bb802a 0x2ee442682eb15ea)))) (q (q (q (w 0x134400a827b0d56 0xaec41a82651086 0x75c4a782d286eb 0x262c3098a7f0626) (w 0x1b1c2c98c871152 0x21342e285d50d86 0x22dc3008d65166e 0x13441ba857d05ee)) (q (w 0xaec41a88a10902 0x54004879504f6 0xaee13288430c5e 0x243ca8a990395) (w 0xaec1328843002a 0x240c687948397 0x1aac42641cb8396 0x201c00a81df026e))) (q (q (w 0xbc47642658396 0x1eec13284d1106a 0x77c09b884d0c52 0xbe0e58807002a) (w 0x1dc6da8cbf11bd 0x243ca82658816 0x77c09b884d04f6 0x210c0e58807002a)) (q (w 0x9ec132402f805e 0x86c1858cf6826f 0x1e146078bd10426 0x159c01741cb8c52) (w 0x4b409282e4805f 0x39c0314213902e 0x86e0ce892c80c7 0x4840a7805718b1))))) (q (q (q (q (w 0x214a132c47901ea 0x173415842bb88fe 0x3ac06f82b286eb 0x9961328a12870f) (w 0x20aa1cbc1230dfd 0x31021d5c1170242 0xdd423743c78b76 0xdd6090814f00ae)) (q (w 0x521e5c64910cd 0x9f457643ed8ace 0x20f213ec8570ef6 0x1fc00a43f7956a) (w 0x10f60ef89d880ff 0x1e9a21fcacb05c9 0x21a208bc47f022e 0x192400444538c92))) (q (q (w 0x390c0298d5a88af 0x11ae24288091632 0x1c5a249c0cd0155 0x16d451c42c18582) (w 0x135609186f6895b 0x135e288850b1ab9 0xd0c18b827307cd 0x9b61368dab067a)) (q (w 0x22c226cc88310cd 0x2d42285c57f0972 0x145e0cc83431462 0x18b4656803b0fdd) (w 0xcbc3cc82930f3a 0x20945358c5e8077 0x8543ce45278526 0x4bc3ca803b0f26)))) (q (q (q (w 0xcbc09681950f2e 0x8560c6803b8aa6 0x1e5a295c1950e69 0xb3a29bc195031a) (w 0x156608d829300aa 0x21942afc41d1519 0x242c43389e11092 0x52461b80cd01ea)) (q (w 0x62c1aa89f70ab2 0xb922acc11b042a 0x156423480f101d6 0x6443bd45598236) (w 0x3c40a48081032a 0x15d608d85590316 0x51a2d4c11b08d1 0x20dc57188430abe))) (q (q (w 0x14ac61f82bb0abf 0x16a406680f501d6 0x85442b81910ef6 0xaee0ca85750ab2) (w 0x30c0c68a230f41 0x2c2c0f68a99002a 0xc4c4d18469059e 0x4ac1498537042a)) (q (w 0x14ae095812d0576 0x4bc47885671565 0x159c0f9455986fa 0x159e14982cf0dfe) (w 0x30c55a80cd151d 0x1e5409e88810462 0x4f6149882505d6 0x25ac54c86410a4d)))))) (q (q (q (q (q (w 0xb41b442318526 0x5f40bb8179011e 0x149c5358e3b0eea 0x209409e82311702) (w 0x15642b381250e3e 0xdf43d081910eda 0x14dc10a818b0526 0x63415d89a30a56)) (q (w 0x14242878016827b 0x5e6593860682ef 0x113a0bec6d913f1 0x17ac0ad421581f2) (w 0x8c6316865682b7 0x27ba15dc51119b5 0x2a1c0a04369825e 0x135e28084d686fb))) (q (q (w 0x502288c9b90281 0x2c240a0452794f6 0x156657481408a57 0x32322b3c9930281) (w 0x120c47b442f885e 0x16be64481408aeb 0xde22e0c62b11d9 0x87c10b41e583ca)) (q (w 0x87e273878a842f 0x9321bcc9750281 0x38c012424d84a2 0x946569890a804b) (w 0xe6a2eacc530281 0x175c4e0439b85f2 0x10462088c068bbf 0x227a0d3c1bd034d)))) (q (q (q (w 0xc0c031422d845a 0x17ae1448be880c7 0x52141c2830029 0xa0400a41c7838e) (w 0x21e04380148503 0x52042c0850029 0x1f400a40838106 0x81e103801480fb)) (q (w 0x520f4c1e90029 0x73c00a41eb83d6 0x82e1058014839f 0x520f6c1ed0029) (w 0x7dc0f94015841a 0x8360fb828483e7 0x2e9a044c1f70111 0x263c15541f78a26))) (q (q (w 0x16e452642858e26 0x15f42fb85f3094a 0x223414281b90aaa 0x18061498904850b) (w 0x2dc2304c2ff1cc9 0x20c05a461589e6 0xb9205ac08f0506 0xbfc10c465783da)) (q (w 0x1e7442c8e590433 0xe9c46286448cc7 0x23042df8676874f 0x760108023003a) (w 0x214c752840b0919 0x81c68b82e4891b 0x198a103c08500fe 0x20d2331c8290986))))) (q (q (q (q (w 0x109c3e146778a02 0x1dfc4988a8a8d0f 0x1aae168880e8d2f 0x35c235bc09903e5) (w 0xa435946d98902 0x2cec53f820303c2 0x1dc1b889731316 0x28da101c97913f2)) (q (w 0x41c13b827105b6 0x4e40b48343067a 0x19e436289a31676 0x1abc49188850cda) (w 0x20a442c82ab0d4e 0x420b4c08b0f3a 0x1ace3bf86971a16 0x73417c80db02d1))) (q (q (w 0x18520b4c79d0372 0x19a459d813917ba 0x1b0c36388851276 0xb34407461586e2) (w 0x1bde2e580ff0212 0x221454184db13b9 0x21dc3338665111a 0xd0c19e83130dee)) (q (w 0x3bc17280410c2a 0x3342a483711052 0xba472444db85fe 0x203c0d08e3b02fe) (w 0x253c18683c50182 0x268c17f84db01f2 0xcc039877f0122 0x2c9c2e58d41019a)))) (q (q (q (w 0x1e743e481690aaa 0x1b6442483710906 0x219426783610d0e 0x197c04b40338902) (w 0x283c37080ff0d9a 0x24c434b819704fe 0x14ec29489190efe 0x19d40b5407387fa)) (q (w 0x5544d1813f0cce 0x68471d80d90306 0x274c73a877f0122 0x1f2407f81031046) (w 0xe7c37384e10116 0x20a442c84ef09da 0x22e3ce86e3076a 0x268c55b820f0129))) (q (q (w 0x131c0458a830d86 0x203c35286990e16 0x164c37184ef09da 0x17bc45188670696) (w 0x14641da83d70066 0x1b6441488590866 0x120c3ce837100e6 0x133c1b086871092)) (q (w 0x34ea019c3a50902 0x132039c6e3170e 0xb5416c830f1166 0x1cc1ad880f0646) (w 0x29d419e827704e2 0x1d5c36686b112f2 0x20a442c875d0ea2 0x203a039c86505fe))))))))) (q (q (q (q (q (q (q (q (w 0xc5441d830f009a 0x39fa045c86505aa 0x100436985ab0db6 0x22c48b869f1186) (w 0x29d419e827704e2 0x219417f882910b2 0x2462ca81ee8117 0x274c09f80d9076d)) (q (w 0x2cec04886e70d9e 0x22144bc86690e7a 0x22c36186c70d92 0x12c41b8882910b2) (w 0x219417f80730bee 0x120c3ce84330a32 0x268c24086871092 0xcc2be85870b16))) (q (q (w 0x120436c8483076a 0xb42019c4cf06c2 0xb92039c1ed1cae 0x234a045ce4300a6) (w 0x3a5204ac4e106d6 0x25e2138c59196e 0x1a32060c08702a1 0xdd40ea40f98232)) (q (w 0xb4430e85d282d3 0x48c615846f1b8e 0x34c40f9416b996e 0xb341f6832d0c3a) (w 0x5fe09185d3059e 0x35fc0cbc66112a1 0x9ec5f641d58626 0x35d42f541ef80ee)))) (q (q (q (w 0x17642bf86e70d4a 0xb5617c85f50bee 0x1b720d3c315034d 0x262c1c68b6906ae) (w 0xe6216cc07512f2 0x784174c0e301aa 0x158c26280ab0802 0x16442fa8a5f0b62)) (q (w 0x1b0c49d8627183e 0x1cf4362888d1246 0xa9a186c3710d92 0x10042d281e105d2) (w 0x16c42b185bd080e 0x248c361893b16ee 0x1b2439e86c5111a 0x118c06442e986e2))) (q (q (w 0xb4467980ff01c6 0xbdc0eb81e10aae 0x1b1449186c3110a 0xe62064c5950b2e) (w 0xa9c2fa80d5098a 0x16f42da806b00e2 0x165406485610402 0xdc418684e105d2)) (q (w 0x1b0c49d827b05ee 0x262c362888d1246 0x48c04b40c98d8e 0xba60c5846a812f) (w 0x171c142874f0599 0x32449185c30b8a 0x210c1748b370d8a 0x213c3df881d012e))))) (q (q (q (q (w 0x202451d82f70266 0x10ac61282e4812f 0xcbc04b40c98b9a 0x22204bc8531012) (w 0x44c0a6814f033a 0x1440c4408985ca 0x33ac2e7829d029e 0x4640078b970bce)) (q (w 0x1aa4189830c80a3 0xe54051818b166e 0x4cc04480510b8a 0x9ec2f781df05ee) (w 0x300c0d3887880a3 0x222434882bd1902 0x77c14486a70d5a 0x31341b380508113))) (q (q (w 0x2d0439f854906c2 0x6e40fc872d0eba 0x32bc06680e301aa 0xdc40448c85133a) (w 0x213c40e8ca51086 0x14604b828905ee 0xbdc0e583130189 0x28e2138332812f)) (q (w 0x1b1c4c580750401 0x12643bd80c5894e 0x44e13d80f503be 0x46653581f30595) (w 0xa4c3008c250c82 0x18a451d81131012 0x2d02089c0f50ba6 0x1ac449d875d10e2)))) (q (q (q (w 0x16f44fa41a78d4e 0x24ec6fa8b410b22 0xb9a0e5c1df1112 0x30e462c428586ce) (w 0x330414f837e853b 0x321c4a742e78742 0x22a400c874485d3 0xdac11f40199276)) (q (w 0x13840eb8bb2847f 0x24ec4548dd711fa 0x16c0c3430d8b26 0x2e4c4f6433388e2) (w 0x1f021adc8a91886 0x32452c437581e2 0xd3a064c0f5028a 0x73415941458bfe))) (q (q (w 0x2aac63b82e4869f 0x3dc01c84b2871b 0xc341898bea8073 0xe5609e812f025a) (w 0xa721ccc35b0d85 0x37c1a7429d884e 0xb3412f81f2869f 0x4a614d812914ce)) (q (w 0x82613d82090401 0x157a064c8870191 0x7a4111425f819a 0xc9c14c82d1076b) (w 0xa6c32b43b78f8a 0x5021e2c8d911ae 0x44c1f643d7962e 0x14451d4113890a)))))) (q (q (q (q (q (w 0x2152231c48507da 0x12140898051012e 0x1a0c0cb405187da 0x2246008caf130e) (w 0x254c07e810b0c8a 0x213c40e828901d2 0x25e20e814103be 0x15840e185b513a9)) (q (w 0x2234348872910f2 0x77c35a86b911b6 0x334531820081d3 0x1b944df86950316) (w 0x16544ea8de90eba 0x77c2b08df50b6a 0x3f617e858104f6 0x6cc6dd80910dcd))) (q (q (w 0x24ec46d888d0e6e 0x1ff42c080fd0e4a 0x191434080e9057a 0x10740ef83711aea) (w 0x254c08580ff0282 0xd740388a6e8123 0x21e44ea81c281d3 0x1a0434a88db111a)) (q (w 0x2d04322872d0e4a 0x2442dc85bd0522 0x9ec0748141083a 0xe12048c37103be) (w 0x25c04881e50b7a 0x20740288837083a 0xb92028c3ed109e 0x1bd2048c11f022a)))) (q (q (q (w 0xc4c0668a8505fe 0xec048812d08d2 0xfb413d8133110e 0x193c02888090282) (w 0x32201dc8370282 0x202401d848508c6 0x1efc51f403b80a2 0x14412f85a880a3)) (q (w 0x14601d885708aa 0x42c64d84c3086d 0x10741bc86030f5e 0xb842e888dd0282) (w 0x25e0ef83710636 0x6740328ab10ef5 0x3a60a6814f0316 0x3a407f8d8b12a5))) (q (q (w 0x25c41b848501ea 0x20240ef831b05c2 0xdc41f6884f00a2 0x1b02028c03b10ae) (w 0x2bdc2b5409783be 0x9f2074c9b31812 0x27a40a7819d00ca 0x3a442a8ae3090a)) (q (w 0x1b8c22184ed0236 0x213c40e85b504f6 0x14404b880908aa 0x3a61f6803b10ae) (w 0x16c43be831d1a35 0x1b3439b8767101a 0xd14396893b0e52 0x207413d85930dc6))))) (q (q (q (q (w 0x3a407ec857109e 0x3a61f6803b111a 0xfb40dd803b01f9 0x784514410b80a2) (w 0x42c2dd845f021e 0x6ec07487010e4a 0x25c1b882a5037a 0xfb401d885700a2)) (q (w 0x14417b80cd0266 0x3f41128e0481d3 0x14404b88090f7e 0xa1c1f6803b10ae) (w 0x14417b80fd8b7a 0x27a40c58b368217 0x115406682f715c6 0x3a408d89230d8a))) (q (q (w 0x14404b88090216 0x43e1f6803b10ae 0x3a02089c5930159 0x158c541827303c2) (w 0x1a44353893b15f2 0x58413641158d5a 0xf0c08a859d073e 0x21542eb89b31812)) (q (w 0x1b143ae85d1021e 0x1a9c49186b1110a 0x207417b810b01d2 0x14404b8371109e) (w 0x4cc1f6803b10ae 0x3a407e82a681d3 0x3182074c05105f2 0x3f611281bb04e6)))) (q (q (q (w 0x207417c811301d1 0xec42b8051109e 0x164c5998af481d3 0x24ec5e389ec8217) (w 0x3f4085410f8b26 0x46c087868b0e6e 0x9ec371844309da 0x14404b880901d2)) (q (w 0xfb41b8803b10ae 0x12ca01dc7bf103a 0xec4294051839a 0x3a617988f28077) (w 0x15fc2bb863b073d 0xe1c17240fd95a2 0x45603f80850416 0x9cc5cc86830af1))) (q (q (w 0xc742cf8b1c823f 0x2e9c2488470832f 0x132c00b41b386fe 0x2c9a0dec26709a6) (w 0x70e2c581d306ca 0x1ada0e9cdc91021 0x140c00b41e5813a 0x1fc04282e48417)) (q (w 0x99e103815084bf 0x9b60f6807d0029 0x9ce289832f1b0d 0x4c60f681311125) (w 0x13213ec03b1085 0xcbc3f642918dd2 0x1414842a58a26 0x6b60d6839e8523))))))) (q (q (q (q (q (q (w 0x2ae2013c0270e05 0x188c31285c519da 0xb86581885c857b 0xd160cc813d0f19) (w 0x15c46cb88e91589 0x310456843658c56 0xe160eb8ae086f3 0xb26164825b0029)) (q (w 0x6f21cfc27d0f2d 0x2920dec4ff0c56 0x1c8c0c3889903ca 0x72a052c12f04e6) (w 0x11b423885c506d6 0x29619780a483cb 0x189c169826303e5 0x9840f9427380be))) (q (q (w 0x32ac42385ac84c3 0x228a21bc5910e5e 0xc4c6c3445f8b0e 0x118e59b880d0316) (w 0xc4c32184370c4d 0x10de13d83411c9e 0x279c15684350fc5 0x37746c4446b8816)) (q (w 0x1aec1f981bc88db 0x4d433e81fe837b 0x22a069cb8d01a6 0x16413041359596) (w 0x61c4a1889900b3 0x4f41a041ff8236 0x48c096426192a2 0x11be3218cf887e7)))) (q (q (q (w 0x2d72259c32f1021 0x17fc13242f385e6 0x99623c86a101ea 0xa2460182e11925) (w 0x20c17242e18332 0x49c172408380fa 0x16c552837e8997 0xe3e4e9838e89b7)) (q (w 0x622281c9391d0d 0x16c11b837f19c6 0x1bac5f081ca8313 0x2fe00280be846f) (w 0x2dfa1bfc0f305c9 0x3d46604529984e 0x210229dc42708f2 0x11c30b4557896e))) (q (q (w 0x3a6c3c640478c22 0xed22afc80f1026 0xb3416882250532 0x6d627581b4844b) (w 0xed60028513168d 0x158636686b11605 0xf6a2bbc5c70c0d 0x1c84396876b170a)) (q (w 0xb8618a82e087b7 0x654376823b0d95 0x16761b08b428af3 0x25c22cfccb7184d) (w 0xa3414589d3035a 0xb84677428b8dce 0x1b3435e866f0d62 0x148c5f2872100de))))) (q (q (q (q (w 0xb8606d819505ee 0xa8a2d2c0ff1b4d 0x15847178cef0e06 0x55437086cd0d62) (w 0x14a41ab894113e2 0x16940d9829f16fe 0xb8427a83e107b2 0x65441488590a32)) (q (w 0x102c28982f701b6 0x109c43384551a0e 0x2ba0aac479101e 0x3a941d2824917ae) (w 0xa040c48083000e 0x85c21781b3111e 0xcbc097805b0b46 0x25f42f08a4507ea))) (q (q (w 0x38a43bf851302aa 0x1154683847901b6 0x219c21382f70a32 0xeac12c859e8107) (w 0x2be213844b190e 0x1134057894f11a1 0x109c4338083190e 0x196405d8df68107)) (q (w 0x158410781390d3a 0x1bc366866f0cf6 0x148c5f2872100d2 0xbdc06d8e29032a) (w 0x25e473f40af8816 0x25f436786c706d6 0x2bc2708bc115e2 0x36c2bc840b101e)))) (q (q (q (w 0x20a442c84551a0e 0x20f4213819505ee 0x1bb418d8d488273 0x1284238880f06d6) (w 0x5565af859d05ee 0x15e42708ba3101d 0xbdc4148859015e 0x112c06681550f3a)) (q (w 0x20c09c8c87089a 0x12ec255883d084e 0x244a041c4a5096e 0x18a40bb80310b1a) (w 0x1445b8b4710c6 0x20e1f680828063 0x2be4a7829f0539 0x2e7a09cc0830de1))) (q (q (w 0x129400281559aa2 0x20c09c81750313 0xc4c11289888107 0xa641664139800a) (w 0x5d60028e3b0446 0x2b5a07ec1e101f9 0x1fea10bc27b0816 0xab2112c27b0816)) (q (w 0x44212cc08301b6 0x378c2d98cab0b2a 0x1b1436489230e7a 0xbdc13d840b166e) (w 0x12ac4148281832a 0x109c4d880cd0976 0x20c2528455107a 0x123212cc259097a)))))) (q (q (q (q (q (w 0x148c175871b0e7a 0xa7e205851911ce 0x248c39e8de30a29 0xa8e13d86c50d92) (w 0xa8c39e85951955 0x12dc12c42a38d92 0x25c1fb880484b3 0x20fc018855701b6)) (q (w 0x20c25280cd178a 0xa02170c259097a 0x20b4140c4bb0956 0xa06418828087c3) (w 0x13c3be8de3122d 0x22a449184030a36 0xd0c36186c50546 0x12ec25582f7032a))) (q (q (w 0x20e440a859304f6 0xf8401882810312 0x12f404184a505c2 0x17340b5404f84b2) (w 0x20e23f812302fe 0x11e35888a9008d 0x2ba027c4b7009d 0x109c23b8bc5190e)) (q (w 0xfac19a8bf0815f 0x18b411884ff0a7a 0x22240af835a82d7 0x1b345a6415f8636) (w 0x32ac19a87430c0a 0x150429e818b07fa 0x3e007812882ff 0xc4454a840115a1)))) (q (q (q (w 0x144c05241298b26 0x104c20a8016814b 0x5ae23d816a8313 0x2b7c0578d53106d) (w 0x24ec33b8b1484b3 0x1b0c2c988050626 0x2cdc4208aef1292 0xbe422a816b04f6)) (q (w 0x36c1f6818d08f6 0x2bc12c88370f26 0xa0617b8b3e84b3 0x17f4361836f13d9) (w 0x1a9a050c0a1067a 0xa1c1b782a7021e 0xc4c09c82cd0d4a 0x213c22a812f0142))) (q (q (w 0xa045778809103a 0xbdc56f803110ae 0x1e5c25784c10986 0x43e07384a50a6e) (w 0x130c0878d5315bd 0x43e02784a504b2 0x4e60028155106d 0x321c29687a70115)) (q (w 0x3494091842715ca 0x22e002847f02e6 0xc4c0458da31009 0x2b7c17b80970812) (w 0x2102045c1391aa6 0x4e40b5808b09f6 0x97c624408b800a 0x349407682e50a5a))))) (q (q (q (q (w 0x109c5728bc5190e 0x21020aac00508fe 0x5540b9880518de 0x5ac0458d5315be) (w 0xc742c2408b8272 0x20346f18af5062e 0xc3436186a70e6e 0x9ec04b88090246)) (q (w 0x215c17b80e708fe 0x130c56f803107da 0x2b7a018c4a50982 0x22c0188c170986) (w 0xc602784a5021e 0x22e1a08a311715 0x19a43ce80db1715 0xbdc4d18b370d8e))) (q (q (w 0x145ff410f8062 0x556174844c8273 0x268c30d822b101d 0x39ea115c79d01b6) (w 0x58a12cc53f1232 0x1dfc00886c70cd2 0x4bc4e282590342 0x8ac41e8aef101e)) (q (w 0x1e7406d89a305ee 0x129402788530a02 0x34fc18540118062 0x24642f1815b0c0a) (w 0x5d20adc1a10a86 0x26421782e5016a 0xc4c0c389cb013a 0x20a442c84550142)))) (q (q (q (w 0x203c09788530342 0x214c0ad853915de 0x38a4432877f05ee 0x20f425784c10986) (w 0x268c17b801108ea 0x214c280879d01b6 0x43c01884a5009e 0x11d40aa83b28023)) (q (w 0x2194261883d084e 0x140400888670272 0xc40278853094a 0x3fc09189288023) (w 0x3060d180c08143 0x62c13582450efd 0x1cdc19e833b1a02 0x57c02d85930d86))) (q (q (w 0x34dc40784710636 0x15d42508b730242 0x140423e82f7107a 0x67c53889f6821f) (w 0x28423e847108fa 0x442528501021e 0x286027803110a6 0x1504407818b1235)) (q (w 0x20f431885010942 0x182c05088650986 0x4423e8859094a 0x286027803110a6) (w 0xeaa0aac005194d 0x130c41e83b31496 0x284433815510ca 0xc4429801108fa)))))))) (q (q (q (q (q (q (w 0xfe2008c4a5009e 0xc041de403183be 0x297c1138752809f 0xa41af40a18b02) (w 0xffc466857a8053 0x13dc27e8a2a82ab 0x58e1ae839282b7 0x32da113c36f09e1)) (q (w 0xebc48b42458756 0x24ec39e8c411186 0x16d42ec85db0b02 0x265c4db87150e36) (w 0x216420589c918fa 0x107c4f942599052 0x1bc41942818842 0x255c64242a386ba))) (q (q (w 0xb6c05d8cde85c3 0xd0c21c813f049e 0x36c68680e502da 0x1ac433d819905ee) (w 0x1c84366866f0177 0x102c174c9e7049f 0x4442c882910a6 0x37f459043018f3a)) (q (w 0x1c840728d0d0a3e 0x19b433789230d96 0xc2e17b81990cce 0x58a188c0e11035) (w 0xb4a0b1c35d134a 0x16c4be85cd00b2 0x88e002822280b3 0xc1a169c005064d)))) (q (q (q (w 0x141a94307800a 0xcd600283a8864f 0x17021a9c0051c75 0x142a8435f800a) (w 0xea6002894c8727 0x38221a8c00506a1 0x1412d43af800a 0xef60028ae484b7)) (q (w 0x1ed21f0c0051555 0x145a343eb800a 0xa5e002829687eb 0xd2030c00500c1) (w 0x1426a4035800a 0xe36002838c87ef 0xeda164c0050591 0x140de43b7800a))) (q (q (w 0x3534115883c800b 0x268c3ce83010636 0x1b420dec28905ee 0x24943578105126a) (w 0x15c441e83d90656 0xa240de8867017e 0x268c18088590022 0x6f617b879d01b6)) (q (w 0x1b545b9894f1579 0x1d1c49383a68457 0x83c1a1827704e2 0x2ca1d3c2c70d8a) (w 0xb4c1f785330506 0x15c409c800507f6 0x219c27f89fb1b2e 0x1a403783a71262))))) (q (q (q (q (w 0x21dc09f80ff00ca 0x8ac41e82c70cce 0x216400881bd101e 0x36c4d183011052) (w 0xb72002c2f70f3a 0x256422e808d0006 0x1964339867f1b36 0x9c416d869f0d36)) (q (w 0x5bc2538a75067a 0x200c33c86c502da 0x144328a470c96 0x36c4d188590022) (w 0x199a001c2f70f3a 0x1641e8b8b058e 0x14045d18097101d 0x109c05f8b7310ce))) (q (q (w 0x2192046c30108ea 0xbdc002808d0eaa 0xc00889a301b6 0x13345ab40038f3a) (w 0x162138cb71a22 0x97a02cc059030d 0xc3439b408d81da 0x14944b7883c8167)) (q (w 0x4cc00884551a0e 0x2fe17b81950006 0xbdc0af86c30dd9 0xc3438a85248273) (w 0x47405f8139101e 0x102c0ca80030022 0xc652883c817f 0x5b64b785248273)))) (q (q (q (w 0xbdc0ca80110272 0x2fc43388530816 0x134408740bf90a6 0x2194353832b107a) (w 0x2fc23e8c6f02be 0xd64256410f8006 0x8cc179809f06d6 0x21940db8063060a)) (q (w 0x24ec362875d06ca 0xcac35389230d62 0x20a40088ca5107a 0x219c17b800308fa) (w 0x16c2031c0bf021e 0x219a059c5930166 0x103c13f80b31322 0x11f409180c10efe))) (q (q (w 0x2fc031880f0006 0x18e031880e8167 0x27140cf818100b1 0x16c23e8d630246) (w 0x2cc001850112b6 0x2ea001c063017e 0x102c390830b0d9a 0x1e4c40a883913ce)) (q (w 0x164c6208d1c80c7 0x1cf421d85bb083e 0x1c5438d88db1276 0x24cc29283590e2e) (w 0xce4031840b19a2 0x10c00e83a680c7 0xb1c3338877027e 0x2074427883705ee)))))) (q (q (q (q (w 0x14dc19c80630f2e 0x18e1f68002803b 0x2ce3c983390ddd 0x7f413781db1319) (w 0x1e4c03b80b28177 0x11dc05fc3110167 0x762f7801c821f 0x43c635847708f6)) (q (w 0x802059c4770166 0x1102087c1db049a 0x21fc05e41399536 0x236c3db8a7f1bc6) (w 0x1ce433786950d62 0x58c13d8cab0e86 0x20dc070884f103a 0x2f623d859308ee))) (q (q (w 0x236c49d8a810875 0x4fc1c186670cca 0x16ec54b415f905e 0x110421d83830b6e) (w 0x17745f741638b26 0x125c2fe80590de6 0x1bca02cc45509c2 0x1640b186fd008e)) (q (w 0x62c04b8809025e 0x2f4203840102be 0x1dc070884f103a 0x164c23b88370f2e) (w 0x2e0a023c47b0166 0x236c506843b0502 0x1dc09c86670cd6 0x1af40ef82de80b3)))) (q (q (q (w 0x7845d740b38d62 0x100422086d10706 0x102c02c8e98817b 0x218442080e100ee) (w 0x18c02387a110ae 0xc23d84770022 0x4e62c483ae808f 0x16440f8815f00b1)) (q (w 0xf4c0bb8981046e 0x222421d82eb0836 0x199c33288db058e 0x18a42f08455027e) (w 0xb1a02cc0e100ee 0x280438b857d15fe 0x9ec20585370a4a 0x1b3448f8a3481c3))) (w 0x149462387210b22 0x2bf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,16644759605),(2,1139529467410686102),(4,14362550358),(5,1148536114761842854),(6,1139547055435473041),(7,118209782112297),(8,14429167669),(9,119860593524871),(10,792724804889280552),(11,14631420108),(12,124829560836994051875815474),(14,76472823186817009589125173),(15,47834460512281),(18,15384854802590614110213),(19,32038858757263131979063317),(20,1459212463857246245),(21,5839167541),(23,139104932773974),(24,765085331584144785805913956377),(25,123709622493389),(26,9445881522746383851692),(27,227057674469414),(28,9187446939737511731252),(29,123155570753623),(30,139649050722388),(34,68725986951216),(35,1144033616793370677),(38,103366374359080),(39,11363757328498583478292),(40,100615246479400),(41,104465886683271),(44,42374274431833040042933516589609517081),(45,1630351),(47,896320791733747847),(48,77078356174453374338130132),(49,14428839976),(54,1657500592115269677),(57,9150440845103512715304),(62,79723788034088),(63,84121834545192),(65,1148554808607039641),(66,84121834528808),(67,84122371432488),(68,11400565266945451401257),(69,2287612460464234242068),(70,959350843269783592),(72,100615582834820),(74,1720571885203808383),(75,69822679785513),(77,539804728798110070748749037703),(79,1711436583985127484),(80,93091900345844505076146196),(81,633902378470289150823752196309),(82,1148536114761695273),(83,1135007165749575733),(85,7261865241210467266272974264934420),(86,6267579042081335271672296522612789),(87,9187469458837173633077),(88,140202431152343),(89,8782597827190822243707003471208473),(90,7674624745369370665000),(92,1720444884026351671),(93,43983619563528),(94,56494421148386423040821499500660203540),(95,64078676686673498910040089),(96,8302007694811517296680),(97,138555177050236),(98,562976344452153361),(99,100067571884085),(100,972894629782560820),(101,548888),(103,103366375022644),(104,6247145584145743035067464222449670),(105,6003756667390728781437967131664405),(111,12013690932),(112,347130056145598565086748696488812130672660),(114,1441321209106374681),(116,1387177408666705940),(117,84122639949876),(119,117107988783156),(120,84122639835188),(122,117108257234996),(123,117107988668468),(124,10268893316),(126,3434484919870058033868481706730741713162526738),(133,911162256884010543933867556908),(135,115465624975089174067879944),(136,37480722203628425615786028),(137,765085332285301222185030352949),(138,84121833865256),(139,136903627317395),(140,76169337249750594469543977),(143,122112945239815046927032358),(148,314474552378742793097722593326),(150,104465886789684),(152,968374534258720808),(154,65289004846184688071655570),(155,631425893780549993604386701337),(156,140204713025727),(158,12281348129),(160,8322211925),(161,7859002109165579575348),(162,636377652720728908618011975732),(163,138548733771828),(170,4686022487209388138528),(173,1013432526470570197),(174,9298113876332685008950),(175,633902378469604534402031157280),(180,7969961817126772834356),(181,1148554809278431447),(182,29319845709414272862691360),(185,1121512867729973332),(186,100616992293014),(187,140202699579596),(188,9335115471768526487716),(189,954863183070994486),(190,1873545278305673241),(191,42540427871887152984498116120003067945),(192,67103426629303556386209934),(194,1144053407936053374),(196,123709689569425),(201,1153061707239055483),(203,210015244754991),(205,139654621479006),(211,93394131665618183785996329),(212,9445746396616225054880),(213,140204444491991),(214,32039854985043497655418929),(215,1144052860529148120),(216,9445746396066469290144),(217,614085967522769791490574172294),(218,4685909887871848267808),(219,123709488152729),(223,8302016734450324480084),(224,1315079681179164676),(225,138002468020357),(226,84122774044726),(227,95118829854760),(228,999917328065290387),(229,124830999840710011491115049),(230,11073388584),(231,11074052136),(232,11611185204),(233,9297978736457355173913),(234,860256251995922473),(242,1022615549662051804130683838505),(243,10846928735012546469894),(244,100617059360808),(245,96218475716648),(246,100616522227752),(247,279253416218460185),(248,7181353014),(249,95668719894569),(250,105015575634054),(251,1148536116775272598),(252,71946615422696261450314445896686911492),(253,4685720719092762279944),(255,77077212210585882181443625),(257,127242652626247201904205849),(258,1139547610023649433),(259,824242854515777576),(260,571991240288288776),(261,1148541615004664012),(262,97318457409577),(263,14906410433264178602016),(264,1580821747216007212),(265,104465886642228),(266,534854480019694057817633751093),(267,572025878663118889),(268,311998672742902907962105470996),(269,8191286718313780134033),(270,235311394046032),(271,436896997912608776),(272,4686022485559650959430),(273,12483674284),(274,572010485298569248),(275,12913153249393756520519),(276,114861530230045052840542253),(278,269902968419197943425664499761),(280,140204444491995),(281,208915598884949),(284,126034501461787381667758092),(285,8701468188776658283868982085885972),(287,1121514519010205767),(289,123160135106767),(290,74961370777936233856442500),(292,15905955972),(295,874017707848780987202177245209),(296,102767844941436704780861492),(297,128461577598996833016102959),(298,202315508604967),(299,53171695959888906778687652572753788969),(300,9150148063845847367712),(301,12819341489),(303,84122438541352),(304,11806740434629559713833),(306,9482765982804229693492),(307,7969817686545534205992),(308,1958031),(310,6752301054681798467624),(313,5172633486053544296781800698724393),(314,1657393387718156329),(318,123159664861280),(321,97318390079528),(322,968391028141760564),(325,144294678971646624732332543899214616403988),(328,9445881522744772165672),(329,12282388532),(330,12550823988),(331,1139512972588269620),(334,972895731307430022),(335,76473708666531105881792544),(337,53332018405381),(338,140754602877111),(340,436900846740176918),(342,53329065615380),(343,103366039732276),(344,103366039601204),(345,97867541938228),(346,846774597487591476),(347,103365100077108),(349,118761685901447),(350,9445881505704557863102),(351,136904298946775),(352,1589839394448515092),(353,18740379562070184911118358),(354,26297162157932335384018966),(356,57733181580107307199561768),(361,140200551833772),(362,4237311746518416007382332753117949216875184132),(363,262472608211071987804788867116),(364,573098648606188037556649525406338264670225),(368,37783433282875301598502932),(369,572025878663118901),(370,9798992004),(371,65289853518034010748682293),(372,32040113302513123395543065),(386,208915598639149),(387,139100905914420),(388,139100905906228),(390,15237983500613383798911),(401,38085074311363111413989420),(403,116008275722372),(404,5192923324204827137583255053860917),(409,8191327264456804925590),(410,113809252466820),(412,116558433525781),(418,684600473298567201),(419,123324010841229073163264048),(420,15938549880221713530900),(421,69824827285529),(422,24026013763),(423,81373725884456),(424,9187478466036428349572),(425,12819292332),(426,123708950913159),(429,15237983500611169017918),(431,140204712927284),(436,100615448461398),(441,1540282755446136839),(442,97866803617844),(444,886402851082026844304099983406),(445,999917328870793351),(446,186922815889433),(447,959350843269857414),(448,824242854582845526),(450,196823789453399),(451,90170222338100),(452,7261949488229296514067774193205264),(454,65289927318509008431759492),(455,119997988976153660796117010),(457,1148557009911996468),(458,7969961814376248148016),(459,968374536943902772),(460,11843782591048611520574),(461,4686035978764199305236),(462,1121520016703529113),(463,123159664394264),(465,8302007728900404772999),(468,9445872513898734010420),(469,1117010915356762244),(470,4686035998005988294681),(471,17114325164),(472,68725986951209),(473,1148541614467752086),(474,1148557009912299735),(475,1148518521837371432),(477,4612122919274396745760),(478,1121518367771648213),(479,1711436586065436741),(482,1148518520360828968),(483,24025653327),(484,9445746397715736666272),(485,139654620520535),(486,1008903083823079559),(488,13221855373),(490,16913375373),(491,69824827531317),(493,1945624864522625056),(495,7261412156063963908550732473122860),(496,896316943107244164),(497,227057674674255),(499,1842030525603495980),(500,128452427041132916653998094),(501,66498890031595289398247476),(502,2039848),(504,7637744768020833730696),(505,968378385771470900),(506,1148557009912316124),(507,9408807852128613900340),(514,103366375276596),(516,572025876314030121),(520,53332622671889),(534,1148557009845231829),(536,1612476690469732439),(539,61150978808604284778293515773922320416),(540,29319845686869884097708052),(542,2951794334007235518472),(543,7969714099905612628102),(545,69824827482160),(553,1144052852139499607),(555,117658012868705),(559,1148557008301686989),(561,96723474534669888547946537),(562,77078245444445487419154622),(563,47832447000583),(564,100615381483572),(565,12987985061901320396825),(566,102769615554113014088409093),(567,32038858757267530294009860),(585,7261865254207895593681581316079657),(588,972861642084851764),(589,6567725519855788933144),(591,77380439947316950245572761),(595,21475860497),(596,4612122919274464075836),(601,1148556456263385142),(607,1387177408263913497),(612,1117016417478811854),(613,118207634522244),(614,139103053717710),(619,122609976574048),(620,76775939626038804164886560),(621,999912380330131616),(623,247725469443760135),(633,89168609670515348253851654),(641,6491064351629503786345737132122118),(642,414379000178802756),(645,572025878663004237),(646,572024230267772969),(648,4685909891720541372436),(651,3578938592668325978134),(659,67076048461877),(660,8117549295362765340820),(661,572004987136606233),(663,12987070831176964505625),(664,8523571287),(666,136903896260761),(667,15033630753),(669,968391031631585332),(681,140200014716980),(683,1144030862041161821),(684,1878068120661958733),(687,9335020875280932061208),(690,391851654179528726),(691,3579091736499086163988),(692,1117022465128169605),(693,572025876314030128),(699,1139540462862303411),(700,314468810091671998361606758420),(705,69825297047593),(711,1121518367436087446),(717,1657394489108856879),(720,140204511453359),(721,16040706222),(727,69824827531289),(746,3579091736499086393382),(751,14094753694022233456687),(754,1148538315932745878),(756,7969952822025031721012),(758,572024780023586854),(764,180326148710470),(766,262472306053458114634320543810),(772,4686035998008136097847),(775,391851654179504153),(780,97868145918004),(781,123709488275639),(783,633902378433400170124653822164),(796,1751936540138848260),(798,1769950938648330244),(799,1787965337157812228),(802,1823994134176776196),(803,1842008532686258180),(804,8523620439),(805,15385147558008749203476),(806,563000536660877337),(807,8389304373),(808,176478864670768),(809,1860056471401062438),(813,3481873),(814,959348643239854132),(817,1116976278928334933),(822,3514649),(823,3547417),(824,69824827482120),(825,3318043),(829,3547421),(831,3252517),(833,1819512527802261548),(839,1589797059492626440),(840,3481897),(842,3547433),(845,1783483730447679532),(846,122414069709917650558271494),(847,1819512527466643500),(848,990910129816936500),(849,2576175536713512224895522738348052),(850,14942340130748496445506),(852,4611965271844411719712),(853,1116997172333822006),(856,3547445),(857,1116971877123194905),(862,3547447),(863,16912449632),(870,3547457),(871,3252549),(872,102762605791365006471888902),(874,1139534415213011092),(879,3514697),(881,8523595863),(883,14610298737421724516418),(885,1396146124611723286),(895,100617059221556),(899,572025878461775927),(902,12876304794493026664514),(904,227057674412073),(905,15385147558008749203492),(911,684627416702812184),(915,3449191),(920,1396149973036507155),(926,3481969),(932,51177427936563469212387987541813526534),(934,136354073264332),(944,1116993323170717828),(951,1148541614467260563),(955,10331000868598607716360),(963,9335070434673411792948),(967,9408960992110882447510),(968,77380439947316950446899353),(973,104465887019047),(977,9445872495206566863053),(979,118761685434515),(981,968389374981496855),(982,436899744946921497),(985,562982392705581078),(988,210021687222394),(990,436899746087698440),(992,97866468073524),(995,68727664812094),(997,227055661408335),(998,15237402456538739040278),(999,138553499295951),(1000,124807187562548),(1001,3579082725449057820704),(1004,124805576818740),(1009,1477224662806372377),(1013,1585335794821365785),(1016,1585320401457242144),(1018,4612122917624860950560),(1019,63140865363455057364850839343885303852),(1020,77380587498732847335899188),(1022,51509734987504993588304749965982449668),(1023,1139542110049198132),(1024,1491011),(1025,68725651120160),(1030,175926021685289),(1035,104465886666804),(1039,69824827039761),(1041,15089828501747556081668),(1043,1121518367436087502),(1045,136349240836228),(1059,1639378441399312428),(1064,210015244755038),(1069,202316515500080),(1071,140202162446388),(1077,188022797295698),(1078,8302025742199402209332),(1079,180326417088520),(1081,959364588171894836),(1082,8302007694811181654068),(1084,162731412234276),(1086,1265571974269681686),(1090,3383639),(1091,100615582687284),(1092,3383607),(1093,18740379517029239962648584),(1094,3416445),(1096,11363464594521126412293),(1097,100616455241780),(1098,210015244730430),(1099,1121518367436087494),(1102,117112150016197),(1104,1139547610023633044),(1106,436899745551056921),(1107,1148536666665402521),(1108,3383679),(1109,8264825944947502260245),(1110,4612240021110173220910),(1111,196819963797511),(1112,572025879401300048),(1113,1387177408264028185),(1114,169330361147417),(1116,279249566853939220),(1117,4685752248138914406432),(1121,4095582550115855319084),(1123,136349710737540),(1125,1585336894333083680),(1127,4612235516959246426137),(1129,1720571878760497222),(1130,26296424243129542303227924),(1131,140200014823574),(1132,140200014921878),(1133,3416405),(1134,1535765960001511462),(1135,29319919473858824393400328),(1136,29319919527919614859722784),(1137,3514721),(1138,2892097),(1139,436900844928311328),(1141,2629941),(1146,1153061709319864508),(1148,9408956470915042017332),(1149,633902378470293671466413785241),(1151,4685720720192743718944),(1152,1860020734655873062),(1155,495449290022715430),(1156,7181361200),(1158,1153060608666992819),(1159,138552828133500),(1160,2535563671855633374902139767603244),(1162,1855536379099480096),(1163,262470492037476332793191841836),(1164,1117016417277452433),(1165,4686036002953455116320),(1169,3416373),(1173,1477234008789426193),(1175,3579060210201847570464),(1178,3514709),(1179,117109934825524),(1181,3383655),(1182,1720444883154198590),(1183,1062973771168653364),(1186,1148557008301629628),(1187,9445881507353825247385),(1188,572025876313931808),(1189,495449289485787168),(1194,65289853495501715806412853),(1196,37783433282875301464145940),(1197,8302034750497363517593),(1198,1445688469291941908),(1199,1139508573870653492),(1202,4685743240939793858592),(1203,3121473),(1204,4686035995257343541280),(1206,2287612460464636952584),(1209,3449175),(1211,1139534963693428788),(1212,3449161),(1213,2892105),(1215,3579091732649788833800),(1217,3579060201953698324505),(1220,1819524075560099884),(1221,3449129),(1226,37783433305411993916112928),(1227,37783433305410893599178784),(1228,72241508932129015689560210),(1231,11990861078954968186946),(1232,137999716352052),(1233,16644243489),(1236,116009483796532),(1237,1585335794821341216),(1238,138546787024920),(1241,1711437685778513980),(1242,65289927304950921354805273),(1243,37782916796576829731733536),(1249,1823994134646661126),(1251,2287666510258040471572),(1252,193520556802080),(1253,1013423728363749521),(1255,122609976647877),(1256,4612235516959112167456),(1257,1787965337627672585),(1258,208915598884909),(1259,68725987065939),(1261,436887649513685000),(1263,1139534964834541732),(1264,139104865665236),(1265,959370085729984564),(1266,1477234008789426201),(1267,193520556802073),(1270,227057674534974),(1278,15385147558010427047996),(1279,1139547059999383758),(1280,3984933619668022067232),(1281,108211405136925975881498644),(1283,571987392601645088),(1284,65288746569257355052261526),(1286,3481929),(1287,2951794321361308139528),(1290,1139548159443697837),(1291,118209782145156),(1292,963853888912793621),(1293,29319845686869884097691656),(1295,193520556802065),(1299,124828343131208805505491014),(1302,1842040974185308206),(1305,2213825479221123923988),(1306,1153061709319880894),(1312,2213825479221123923976),(1313,4686035995257209282592),(1314,1148555359906676919),(1316,554660008236449400930075508872),(1317,990910679572750469),(1319,1148536666665304217),(1321,2951794321361308123144),(1322,47832312782870),(1325,196819158491183),(1328,436900847076171858),(1330,1441185969645813777),(1333,16912982191),(1337,972895731307413637),(1338,175930249445401),(1342,1771072099553707761684),(1343,1333091880732508185),(1345,1860047125082587158),(1348,140754200305879),(1350,572025877857714196),(1353,1531292598487629844),(1356,139104932864213),(1359,1117010917370028164),(1360,3468402264857574031380),(1363,4058675554468357259286),(1366,122060287959187),(1367,7969817686545534189713),(1370,1121512867729408024),(1373,414379000178327572),(1377,9445746394416664543327),(1379,9445746394417134698656),(1382,990910129816895621),(1383,124257968619629),(1384,37782953658532082238308398),(1386,77380550627778094438146208),(1389,38387453326706908757958678),(1391,138555176222816),(1392,196819964059686),(1395,202318663131177),(1397,222108462850094),(1399,4685743240939995136020),(1402,202318663221296),(1405,100617260679231),(1406,999899734335553686),(1413,116558434312327),(1416,9335065929974743187604),(1417,1531292598487629877),(1418,108207052182773767941316718),(1421,1153060607526371541),(1423,138550679412790),(1424,314468810091802611547632033836),(1427,138004548583588),(1428,15238334714857421979688),(1429,1153061709319749822),(1431,123323420585954960468361248),(1432,1072075116632156291904443719688),(1435,175925887311904),(1439,32988100501524),(1440,1612342547366469673),(1448,1261030437799796758),(1452,15348168481126505193494),(1455,136353871487108),(1457,2576128490155799620174094440783916),(1463,208915598639163),(1465,1139534415213011077),(1466,1135029716073300092),(1469,2150158270771006118223683948429316),(1471,990910129817288852),(1472,1139528367697231896),(1473,1477224662940590105),(1479,14508622630536774728974344),(1480,968378385771675814),(1483,76170591758970140204089492),(1486,3579091739247529984008),(1488,1148548762098712766),(1490,4686022494353931821081),(1492,1148557008368713906),(1501,1059708713483270558811305730080),(1502,4612235516959716245536),(1503,122408425186410819356295234),(1508,140202162446514),(1511,14508622639543973983731720),(1513,175930249388049),(1514,188022327492630),(1515,123159329734855),(1518,1261055728110739476),(1521,1117009815845118086),(1528,1153061709118423246),(1530,1720444885033402462),(1534,1148555359906619455),(1536,1387177408398270484),(1537,170427993702447),(1540,1711436586065690677),(1542,140754200223897),(1544,139104932864216),(1547,139104932864153),(1548,9335065929974743072916),(1549,194071185162320),(1551,13209017296739560808518),(1552,123709488251033),(1553,140204444491929),(1555,119861063303365),(1556,1711436585126035509),(1558,1153060609606516909),(1562,1153061709319733421),(1565,972895731106103430),(1567,118757524643975),(1568,24025776207),(1569,210015244501054),(1570,1661881594988331040),(1571,4058720595962860273696),(1573,572025875844210708),(1575,1445739052934217752),(1576,100617260753049),(1580,972895731307823254),(1585,196820836663334),(1589,1134990674685763608),(1591,69827377422389),(1592,9445881505701604622486),(1593,118209782366271),(1594,572004987136426006),(1598,563003284903133216),(1599,8389402665),(1601,9445746394417134674080),(1602,1387141674270367764),(1608,10330568524685056933913),(1610,1148554259522642124),(1617,140204377366732),(1618,140202162692249),(1621,202317522141225),(1623,11363757328498919055401),(1626,26297162157915840696205332),(1627,972895731106570390),(1629,180877045629008),(1632,972894631594926228),(1634,2287666511357552099350),(1638,53332622893123),(1641,9445881507353825247377),(1642,999917878962176135),(1646,1121518367436087431),(1654,1130525566757953671),(1656,4058675554467820527638),(1658,1153061706366836926),(1664,24696963089),(1666,999919528296767623),(1667,119311306506264),(1669,2695489),(1670,175928370511932),(1672,120411020517526),(1673,1148557009912447198),(1676,1139534415213011140),(1678,911161349673136999998436245570),(1680,140204713124056),(1681,1148557008100057199),(1682,140754200207513),(1687,1013428675696337044),(1690,1540282755446136851),(1692,99143871261569238558179398),(1693,2576128491667288936085707345477676),(1698,1121515609998917656),(1705,139104932864215),(1706,202317522280496),(1707,1531277205459083284),(1718,119687567288493311217205314),(1720,2031657),(1721,1860038328989442089),(1722,14647106643980540108804),(1728,210015244755006),(1730,9372081033454781391001),(1731,9408965499557256626326),(1737,180325746081860),(1739,1148557008301646014),(1741,1315075283132653581),(1742,1720444884832075831),(1744,7969952794534355320979),(1748,4685896366076239069216),(1755,309517049676330112222436499502),(1761,1333091880732491801),(1764,47832447131673),(1765,1022615853111018767876459323414),(1776,1008906931979452512),(1777,1387137825308483604),(1783,1008885487810977801),(1786,1612349144436236329),(1790,193520556679200),(1791,1116976278860898357),(1793,465527215438950561632823577518010874216470),(1797,1008889885857849365),(1798,1143997876692230165),(1802,1657385141381210181),(1807,1819512527668027438),(1811,10330613578273650843668),(1812,32987026718737),(1813,14906410421716219519008),(1814,1819478441398149124),(1818,1153061709319430239),(1820,7464233776523039325297986289106985),(1822,819738700769837077),(1825,972878135564640392),(1826,37480722203630075017445420),(1830,227057674674238),(1831,175924880678944),(1832,17614238568165740544017953539158491140),(1834,210015244476503),(1835,136351724003460),(1836,136349643087893),(1839,1819630178432114720),(1844,1135007721545826428),(1846,2535563671855448907461402672087084),(1857,32038969464750270505459718),(1859,6491064351629503786345736662335494),(1861,15237506048676554334263),(1865,119860794851527),(1867,1013431976379195590),(1869,1148557009912258713),(1871,2576175536713622981926657091674158),(1874,9335169523762027266236),(1876,1010196854899879905402200621122),(1877,999917878962077875),(1879,1139528367697477686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb46a2833901c1 0x38623d847708aa 0x11543d68c6b1a89 0x14dc02c40e181c2) (w 0x164326885480b3 0x18c0708797106e 0x4423b847b008e 0x9c19e40478006)) (q (w 0x1c5c366864b0e26 0xbe440185250e42 0x225c1b58c1e804f 0xc4c3ae85130bea) (w 0x30044e387250d62 0x38614482f90c96 0x32dc66e81270e3d 0x113c6608c2702ee))) (q (q (w 0x65407080cd14e6 0x1472070c79f084e 0x283439089e5047e 0x49e205866b0cde) (w 0x2c4051c6290145 0x27944bd851c82c7 0x31642c7836b09c2 0x337426541bd8816)) (q (w 0x113c1ab8b9d09c2 0x3fc09d80cd14e6 0x102c03b8127037a 0x1205fc0bf084e) (w 0x49e04b878d025e 0x2fc09381630f41 0x85c590856a824f 0x22c42c0827b05f2)))) (q (q (q (w 0x1e6406587a10a16 0x2fc093879f0816 0x1e3c17380168277 0x6f6058842718b2) (w 0x4bc05880e10f19 0x2fc093813b037a 0x38428c801c81c3 0x7469087a0803b)) (q (w 0x3843c98c6b017e 0xc0088063017e 0x22b4614401d808e 0x1c943ae8c031882) (w 0x192c35885b50d6a 0xbe41448c0105c2 0x144c41340bf81b6 0x2be00180af0f9e))) (q (q (w 0x2012070c64d1081 0x273c10a41278c9a 0x163c3d3829d000e 0x215c04b8809025e) (w 0x56c1a8413b884e 0x2c440decb7309a2 0x22ca09dc4270276 0x213c40e82890062)) (q (w 0x17c4aa84d68063 0xc4c62c858f053a 0x9ec17c856b025e 0x2b7c42b80311012) (w 0x133c00b40318276 0x2fa02fc4fd02b6 0x2fe00882b91002 0x200440980db0d45))))) (q (q (q (q (w 0xd3435880aa82b7 0x2564392875d0376 0x2ae2eb864b0bea 0x2fc0f8861b02b5) (w 0xafc02f8e9706d6 0x115409d8adf0062 0xc00e80470022 0x1bac3c6403180c6)) (q (w 0x29cc3ae8a170d7a 0x1a8c2eb80cd0bea 0x3fc1b58adf0606 0xef42c78e9709a2) (w 0x1e5c3cc80cb00be 0xc43cb87a1057e 0x18c00e80470022 0x1cb450140318006))) (q (q (w 0x2ce05981df0dfa 0xc7419b81e10e91 0xd6c09f8a7f1bc6 0x1bcc33786950d62) (w 0x2fe13d80770dfa 0x16ec65580190e6d 0x10ec05e85bf0b6e 0x202413d812f017e)) (q (w 0x213c42b85930166 0x304441b88ab103a 0x11c00e80630062 0x49a00cc0030022) (w 0x36c05540b398de 0x2cc15c81f105f2 0x6456f80e108aa 0xc031801d0022)))) (q (q (q (w 0x313c59b40198062 0x3a4c2a2818b0342 0x134c17b812f08e2 0xafc317850102fe) (w 0x25c3c685930f2e 0xc0318047003a 0xbe407380aa8167 0x1e843c980b315be)) (q (w 0x4401880190f32 0x660018063003a 0x2c40518059106d 0x6405780318f2e) (w 0x74008804700c6 0x193441b40598006 0x1e5c0188adf00b2 0x7402380030022))) (q (q (w 0x640d5801900c6 0x5cc40240198006 0xcd40908cb6803b 0x3340d38c848063) (w 0x4c1b58b751982 0x31642c78005196e 0xbdc08e85351876 0x4e213847f012e)) (q (w 0x22a462c80950b1d 0x2b9c39b811d1276 0x18ca023c47f1026 0x11c0918d25000a) (w 0x5b2009c47f0026 0x2104023c19505ee 0x166009840b012e 0x4c02c80470039)))))) (q (q (q (q (q (w 0xc4c09a40138816 0x1b0c59b880d0316 0x202417b8123061a 0x11fc0098857012e) (w 0x67c1994013822e 0x3a4a02cc11d0a02 0x67c0db8ac71906 0xafc00c847f0c5e)) (q (w 0x75419940958006 0x30c08e8501033e 0x64031847f012a 0xe641a040958006) (w 0x81432780c28147 0x4c04a839d003a 0x44001801900c6 0x1ac368883e8027))) (q (q (w 0x21e410082f90542 0x1bcc2b7859508c6 0x79448386c30d16 0x229c289836b0b8a) (w 0x77c13d811d149e 0x20dc327885480d7 0x11fc74d8ca500d6 0x74205804680d7)) (q (w 0x2022023c06b194a 0x11e03580470106 0x4c023862d1819 0x18c00180190022) (w 0x22a43dc8b148007 0x2122008c5931276 0x2d8a009c0030796 0x2354353858107c6)))) (q (q (q (w 0x12c426288b3119e 0xc0c14485d701b6 0x24ec1c28a268033 0xe3a023c3710b26) (w 0x22cc25f828d0052 0x18e26286e70d9e 0xf0c1dc8cbb0bf1 0xddc277822080d7)) (q (w 0x13bc38684c6812b 0xdc4371806b092a 0x50442c88290c92 0x219c00185931092) (w 0x36c14588b280d7 0x83a057c2f9031a 0x1a940c680af11d6 0x216441484c50962))) (q (q (w 0x2be433806b0f3a 0x1242df8b8301a1 0x10041f4846108b6 0xc424882906da) (w 0x22344b9897913aa 0x2fd43b187650ece 0x2bc2cc84ef015a 0x20a403582f90bae)) (q (w 0x2124433879d10b2 0xa2c4ae40498006 0x1a940c680db041e 0x1e7437184ef00d7) (w 0x216443380031092 0x393439b40ad9052 0x4444c481ad0b36 0x2b417a82ed1c3e))))) (q (q (q (q (w 0x13bc42c88290d4a 0x219c00188490dc6 0x1cdc70a8d92815b 0x101c395893b0dbe) (w 0x79c33684f2815f 0xa9c08381030d5e 0x20a44d180db14aa 0x2ce3ce80031092)) (q (w 0x2cc06d831d138d 0x21243ce834b1346 0x80c39d40b38006 0x2ca05ec27b1956) (w 0x156c2de80bd05ee 0x2b420380af0ac6 0xdc42c981411052 0xc424879d10ce))) (q (q (w 0xc42488670a62 0xc840ec82c2815b 0x1aaa057c26f0212 0x3fc08481d70626) (w 0x22a45418ae11b02 0x175c2fa87511276 0xc42483710b26 0x124056879d0606)) (q (w 0x42452a404990ce 0x21243ce880f015b 0x2ca438a40b38006 0x19146b68b2f0d12) (w 0x294c03789d31046 0x295425d81070206 0x260c205819901b6 0x2164414806f86e2)))) (q (q (q (w 0xba400188490572 0x2fe20588591052 0x30e3e584031229 0x2fe3ce80bf0165) (w 0x12405f842d10a5 0xc52a884881a3 0x1d34019853e81c3 0x361c26485e70312)) (q (w 0x3fc28381a11396 0x124059832f01c2 0xbe442483710d66 0x1e7400180d110ca) (w 0xd0a019c0bf10a6 0x37fc0a040498ca2 0xc4248033107a 0x177c07289108067))) (q (q (w 0xbe427684ef1366 0x1b2c33288a9111a 0x248c06d80e90cda 0x16544cf40b38cce) (w 0x2fe2d985b11a72 0x21c1e68be30291 0x1ec040832681a3 0x3860ac8c2680f7)) (q (w 0xdfa072c37112fd 0x38422840e781da 0x1b3c0148d9281c3 0x238c1558dfd1ada) (w 0x1b1c365892312f2 0x20a413f83430d8a 0x212417b819510b2 0x18fa014c40d0006))))))) (q (q (q (q (q (q (w 0x5946b680a900ce 0x196c4718a1f1bfa 0x35407186c90d96 0x20a413f80290686) (w 0x654001884910b2 0xa6206843305ee 0xf340c38283075d 0x361a033c19d0132)) (q (w 0xd8c20b40a9833a 0x23c0e383f1007e 0x2a2047c283016a 0x21c0ce808f075e) (w 0x3403380e70bc2 0x4c27080290efe 0x2124015883d0a32 0x382047c0330006))) (q (q (w 0x67410d818313fe 0x22441c540a98856 0x114431f835701c6 0x14946fe84a51ada) (w 0x1b2c491897911c6 0x43422c86c50d8e 0x2a41898cc5067a 0x23c41580b70856)) (q (w 0x20a4205806701ce 0x65428c801310b2 0x34270828905ee 0x20f4014877f0066) (w 0xc424880f0056 0x6542058026801b 0x21640068865097a 0x12ac0b7400d901e)))) (q (q (q (w 0x19fc1558d9b02ae 0x191434d80e3004a 0x19cc18c831504ee 0x34341a18d3506e6) (w 0x1ac433d88851c56 0x1c8438b87150d9a 0xbdc0ca840b0a46 0x2164414800d004b)) (q (w 0x360018849101e 0x37f408881bb10f1 0x114024898b11c6 0x2cdc13d86c70d96) (w 0x9e17b81950816 0x20a4014c4e309ce 0x340018849101e 0xbdc0ca800d11ce))) (q (q (w 0x171c4cc8a44801b 0xcbc166829b0532 0x19e08d88d703d2 0x20f40798363007d) (w 0x138465185d50126 0x75c04281c700ce 0x46c46b83c5076e 0x21946918d5480cf)) (q (w 0x9ec36480450e7a 0x19c0ca840b166e 0xcc00982f7001a 0x239a047c0031092) (w 0x34033808f09c2 0xc42480130066 0x2382006c2f7032a 0x4e0ca84bd13ae))))) (q (q (q (q (w 0x245c34185db0f8d 0x259c16a40678d4a 0x1062047c2f90686 0x151c0d487a31232) (w 0x624561409389a2 0x6440b0877f0e0e 0x24c432891b0736 0xc6c0cf88590362)) (q (w 0xcc00688530906 0x16ac1e08d1c8153 0x1cdc29f83fd1b26 0x138427684ef0dae) (w 0x13440cd85931c9a 0x120c05486310bde 0x67c41483d7107a 0x214c01980031092))) (q (q (w 0x203c433831b001a 0x200c071808e8153 0x64413f8313138e 0x21943bf83d919ea) (w 0x24c48c874d094a 0x6c41e48541128e 0xbdc14488591052 0x20f42418507033e)) (q (w 0x214c00188490056 0x173a047c033001a 0x128c22580c70a96 0x1dfc0c485e70852) (w 0x300449186c5094e 0x2194407814b019a 0x67c283853f0c56 0x214c2418a4b118e)))) (q (q (q (w 0x15a2049c033001a 0xfc22783d50b92 0x52c4638367039e 0x231c6d0825e807f) (w 0x120c0cf8a4b0126 0x24e019800d10a6 0xfc0a68085118d 0x24c264835501ce)) (q (w 0x20f4241808f0c56 0x2124407819f0056 0x3442980330006 0x234721403f8152) (w 0x20f4241819f1a5e 0xcc0068853007e 0xc141ef8c28801b 0x1bcc49a893b0eb6))) (q (q (w 0x2c4c2da85d90bb6 0x107441484c30a4e 0xc424800d0282 0xce1b8843c801b) (w 0x622006cd710019 0xfe2a0854709f2 0x265a042c4531095 0x175c046c303097a)) (q (w 0x23e001840b010a 0x1dea049c3ed0019 0x2a63bc87830c92 0x204a05ac2e31099) (w 0x2b632487a1015a 0xe7c42b834b1011 0x34001802f015a 0x28645778806816f)))))) (q (q (q (q (q (w 0x2140568303109a 0x36c62540ad8006 0xe7c42b880915be 0x3400180b7015a) (w 0x93c29240ad8316 0x20c4430840b00de 0xae40c586490f42 0x34001802f015a)) (q (w 0xbdc59f83ec815b 0x3861cf80c781b6 0x2b60068003015a 0x2d418184bd0951) (w 0x102c04640b58006 0xab41f640e98bae 0x21407487a101b6 0x340c580858006))) (q (q (w 0x8471640ed815a 0x4fc34e8407017a 0x12fc0508103020e 0x2954059811300d6) (w 0x1b8c27684ef0606 0x2b7c06d85930bae 0x215c40e884f1086 0x10cc05680ed073e)) (q (w 0x62c00680030916 0x2134074884a8043 0x216042800c80d7 0x3401080ad035d) (w 0x24324803a8043 0xfb2050c0210006 0x9e27184e7004e 0x32c0ce80a90822)))) (q (q (q (w 0xc004803b0266 0x287a056c00d05ee 0x15dc36584a511c6 0xd4c12d8a650482) (w 0xb3c16880150626 0x81c0a780e703da 0x342c59b40b38236 0x2a4059807510de)) (q (w 0x204c17b83710316 0x401e8485015a 0x2840c280090076 0x67400680210006) (w 0x8b43e940a18042 0x139c2ed88ad0afe 0x12f43fa808d136e 0xdc420582f7016a))) (q (q (w 0x23e047886110d2 0x2401d80cb0142 0xc0c580210266 0xc324802e8043) (w 0x1bc17440a1801a 0x102c05b82b900df 0x2843d0883110c2 0x2860068003005e)) (q (w 0x2a6648810910f9 0x2b6006800301c1 0x63c03540a18142 0x284042406b8f2a) (w 0x63c32487a0810b 0x284001806b010a 0x36c00c82e080d7 0x17d200cc5d70606))))) (q (q (q (q (w 0x1d4435386d700c6 0x14ac00c8809008e 0xc0c2eb84ed09de 0x210c56f86e306e2) (w 0xe7c42b881d109e 0x3400180a100d6 0x11e00184568033 0x9e09980cb004d)) (q (w 0x32c01388e70049 0x9e17b88610266 0x46c3668b3704cd 0x390c03283910dc2) (w 0x121417b80271026 0x11c0c283710816 0x6540018009001a 0xec0658195011e))) (q (q (w 0x8400c81330012 0x25e41c440198006 0x9ec13f88851276 0x149462387150e32) (w 0xfd42c884a50152 0x861b8840b1a26 0x1c543cc8d730049 0x138415485230212)) (q (w 0x8620588010042 0x84405806f0f19 0x3401788010816 0x18a471a40218006) (w 0x299413d8078804f 0x18e418983470caa 0x16440118a350c8e 0x364c2118425116a)))) (q (q (q (w 0x25e439e886b0862 0x1b3435888851276 0x1c5438c871b0086 0xaa4061897f0e42) (w 0xbdc0138523199a 0x18a4017840b06e2 0x640108003001a 0x34941214021832a)) (q (w 0x178431483f517e2 0x946928838804f 0xbdc01384e111ce 0x32c00080190c52) (w 0xc01780210266 0x34947574025801a 0x340018629004a 0x960ca80190042))) (q (q (w 0x840128d2502e5 0xbc00c86290002 0xc070800d0006 0xb043f54021801a) (w 0x28643ca884b0816 0x239a012c0030012 0x65417b80930052 0x9e01080251002)) (q (w 0x8b439e88c30b61 0x1c6c2ed85810afe 0x654292808d136e 0x12f425484e309ce) (w 0x202c40880a70816 0x844008025004e 0xfb403b8a52804f 0xa6205837101b6)))))))) (q (q (q (q (q (q (q (w 0x24ec39e82550ab9 0x1c6c2738ad11186 0x176c2c0857f0e2a 0x26dc29284a90b6a) (w 0xc0c25e808d0fea 0xdc401480cb0f3e 0x9400681950816 0x6743c040298042)) (q (w 0x12cc4bc81ff1256 0x239c59b84e10d8e 0x6417b83710126 0xae40148021004a) (w 0x1cf405f4019804e 0x1c6c2bf822d12f2 0x15cc2ed84e70e32 0x1fd40098525136e))) (q (q (w 0xbdc00c84bd011a 0x102c09980cb125e 0x84012802906e2 0x37241f64013832a) (w 0x2abc61f80e68033 0x4e00980ac8043 0x1e52012c18919a5 0x3a2c6c040278012)) (q (w 0x2b42014c5931152 0x38e457a403b89de 0x11e13d85931caa 0x3201acc350069) (w 0x178447d4063818e 0x2e0404b8487030a 0x18bc1f68a991d5e 0xc28c800d15be)))) (q (q (q (w 0x175c293880480cb 0x6fc20c406b98de 0x141c4a38ad5093e 0x67c243862d0462) (w 0x1ac01587931082 0x22a469d88d280d7 0x1b0c2c0857f1276 0x175c13d8b3713a2)) (q (w 0x1be204831d062e 0x5340a980810389 0x6443b98c3f01ce 0x31bc3c6819f00de) (w 0x1e624080cb05ee 0x58456883150d51 0x165c2fa8c090962 0x2d046fa85b50b2a))) (q (q (w 0x38c0fc872d0eba 0x22465782a701aa 0x20617b828903be 0x103c16c82750925) (w 0x248c361893b0d8e 0x1b2439e86c5111a 0x133c1058790810b 0x12040d1803f0312)) (q (w 0x2145e9403f8c5a 0x8c401f8773010b 0x1e4040878d1026 0x32c17b848106e2) (w 0xfb4035827b1212 0x4c00680650bde 0xfe0018063004e 0x378c02380350f41))))) (q (q (q (q (w 0x1b2445489230e7a 0x62c59b86c30d8a 0x2c6c19483d90352 0x120426888a1019a) (w 0x18bc60b8ab507da 0xbdc28c8adf0282 0x3400180270196 0x131469d8128806b)) (q (w 0x11e055804f0962 0x2bd465583dd01f9 0x1cf44698ae11caa 0x1d443ac893b1152) (w 0x11c06a81611366 0x44c0378317063a 0x9ec17b85930812 0xbdc042404786e2))) (q (q (w 0x96012876c809f 0x1e843168231009e 0x242402383710902 0xc013827b001a) (w 0x68c01040658196 0x194611804f0f06 0x12041b88909008e 0x9c065802b156a)) (q (w 0x24c13d800d0006 0x18c009803f006a 0x36017884a8007 0x364c21280230c79) (w 0x2ca44bc886b0d0a 0x10c38a8719110a 0x102c1b8897f0a46 0xbac0668a328027)))) (q (q (q (w 0x4e00982a88043 0x8e1e2812b05c9 0x4e15481090025 0x1b1a015c8e50a41) (w 0xec57a402f8406 0x22a439e88511caa 0x55201ac7510eb2 0x104172403b89d6)) (q (w 0x10627183ba807f 0x89a021cdcb0f99 0xc6c6ce89ed0bba 0x1a92023c5931152) (w 0x37f44658bbf0fe2 0xd4c5c8404f832a 0x19604c82e480c7 0x2c42035c4b91d51))) (q (q (w 0x95a037cc19113a 0xc2027c04f15d6 0x109c23c80f5069e 0x3032018c003050a) (w 0x1334122800304ca 0x11e421386a1050a 0x1ba03cc003028e 0x1be52583eb06aa)) (q (w 0x1ffc12e81150029 0x7341d78ca30c4e 0x219c00183070612 0x134443640818c92) (w 0x277c1f6808110a6 0x26a415b87d91342 0x20600180f5039a 0x21600184850191)))))) (q (q (q (q (q (w 0x280417d82ef05ad 0x231a024c1950092 0x2745d08187127e 0x3a941848307075e) (w 0x67428c829f09c2 0x21e2044c003032a 0xd04727808d88de 0x149439086cd0d2a)) (q (w 0x1242be8089094a 0x16542cb877f032a 0x241c03880750b22 0x32c1b881df0066) (w 0x102c13d88590266 0x219c47c880f0102 0x2400180f50c92 0x26a40a282b68093))) (q (q (w 0x12142e98d21007a 0x3d421986490092 0x1ba01ec0030012 0xf413e848309a2) (w 0x51c03c800301ea 0x24dc734403d8006 0x126001829311b2 0x4c402889370cb9)) (q (w 0x3352037c0030526 0xb942138449139e 0x1c600180ef01ee 0xb9426684470575) (w 0x1e600180ef01ee 0x206213818f1369 0xfb456f803d0f3e 0xe32044c86508ee)))) (q (q (q (w 0xe61498039001e 0x23e01e83ed0f39 0x36425d810516f5 0xbac2bc88a515b6) (w 0x25e07b8a728127 0x16001800516be 0x12942be8c1b1391 0x102c15a87f9121a)) (q (w 0x8740bc40998006 0x33403880790476 0x1394049840b0132 0x6d442c859309b2) (w 0x18d4205831b0332 0xfb440785190c16 0x7340378801011e 0x23d2049c0030112))) (q (q (w 0x2dfa04ccb2b0272 0x3a9204ec5fb0a9e 0x26404e8555088a 0x172c4ef8177000a) (w 0xfb40e68519056a 0x97452440998006 0x15c5eb84db0b46 0x9241d7846500b6)) (q (w 0x5e450a81f70b0e 0x1c403c8b5f06f6 0x3dc4158513000a 0x109c01e89e30132) (w 0x219c2f08519039a 0xc1f680890126 0x6cc02b8a48800b 0x2d7c20b81f71b0e))))) (q (q (q (q (w 0x2dfc56683a507a2 0x9a41f6803d0a52 0x15e28983af0c4e 0x20ac00a807d0efd) (w 0x33407780f71c52 0x27fc3ff825d00ae 0x144c1d785a10c4e 0x141758309060e)) (q (w 0x17840478519039a 0x2241f6809310ce 0xd841d140058006 0x11d468c80ef1056) (w 0x15e42986d516e6 0x22421383ed000a 0x164c4a540058006 0xe543c640718636))) (q (q (w 0xc13d819500e2 0x1f60de86d480f3 0x58c3d080790f2e 0x115401e879d1a0e) (w 0x13a03cc0050112 0xf6c08788cb1bfa 0x22a434886cb0e42 0x19ac336866f1276)) (q (w 0x1b3412b404f8cca 0x311c3a184bb02ce 0x164c57384eb09ca 0x9ec0cc82ad044a) (w 0x23e41488590816 0x237c4ed87ab179d 0x9ec0cc807703be 0x238c4f340938816)))) (q (q (q (w 0x370c2288693094a 0x26613d81b90a9a 0x138407f827308e5 0xad417588e70a2e) (w 0x2ea44af82d30132 0x334049880f0526 0x9ec0cc8427055a 0x23c43380030bc2)) (q (w 0x15c03c80050112 0x15e0018089084e 0x2022040c4770101 0x1dc13d81fb0072) (w 0x20403e88570a6e 0x1e402b847702c6 0xc0028089007a 0xc1c72b8afc800b))) (q (q (w 0xa4c02681a1126e 0xd2c3bf84e1101e 0x214c001881f0dc6 0x212401e879d0c92) (w 0x364a01cc865000a 0x12941ab89e712f6 0x15e205844d089e 0x277c3a685a1060d)) (q (w 0x17342e48429056a 0x15e00185e100ae 0x10e433684bb1775 0x1e60cc81091c4e) (w 0x3dc03c8023101d 0x138c02b80cd01de 0x20a442c801309ce 0xc20581cd0332))))))) (q (q (q (q (q (q (w 0xf43ce8519091e 0x219c43280051092 0x199474340138072 0xdc423380430d86) (w 0x3254125880f0212 0x18ac22f83070522 0x4c42984d1128a 0x20a442c803910ce)) (q (w 0x14424803d0f3a 0x3942009c00310ca 0x283c27180d90096 0x39415689db0f7a) (w 0x66410f840b06e2 0x20a442c802380ee 0x14424803d0f3a 0x8d459b40398026))) (q (q (w 0x1b1c39d85ad0216 0x1b8c101859309da 0x19c413d8829027a 0x2902021c00300ee) (w 0x268c0ee88b91d06 0x42418d80af0586 0x21642198043101e 0x1dc00288491052)) (q (w 0x4c13d803d0f3a 0x268c0178b368087 0x10c433894505d6 0x4c01c885304f6) (w 0xf43ce88290866 0x4e43280051092 0x1240e9402f87da 0xf43cf8005001a)))) (q (q (q (w 0x2b7c229802f0026 0xe60028013001a 0x2a641cf86490019 0x10e00280390026) (w 0x12943108c35075d 0x102c483815f0b22 0x6540ef827b06e2 0x18a42f083930f1a)) (q (w 0xfb41cf80430f42 0x2a64002800d007a 0xf600180390026 0x37840968325052d) (w 0x37244048293126e 0x3401e802f0c92 0xe40098a99000a 0x19bc3bb402f8006))) (q (q (w 0x204c4f286e1031e 0x8a021c00300ee 0x10c1c988011016 0xbc1b8801907da) (w 0x140068039007a 0x2022011c0030026 0x8c42b83930032 0xe401e802f1532)) (q (w 0xc0098005001a 0xb9424e8d04800b 0x1a841428387002e 0xc0e6803108f2) (w 0x53a009c0030a76 0xb9403f801500ba 0xa541878367047a 0x26a415983870bd2))))) (q (q (q (q (w 0x17bc07a8483056e 0x5e00181cd000a 0x175c00cc5930a19 0x231c0ce80d08047) (w 0x91c13f893f0efe 0x102c1878045047a 0x1f6415b827d052a 0x734009801710e6)) (q (w 0xc07a80050bde 0x5e516806a8027 0x4a017c27b0189 0xaca009c79d1ae2) (w 0x25a018c0df01de 0x26ac6db40398006 0x1c840cb893d067a 0x19b433788a90d96))) (q (q (w 0xf62eb803b0cca 0x66425e82ff04b1 0x10e42980050026 0x4c2eb85931749) (w 0xeca024c00505fe 0xe4024886716be 0x10e424804308ea 0x17ca018c0030061)) (q (w 0x16ec211893b06f2 0x2f7465a86650b6e 0x4243d982b91002 0x8e2024c2ff06e2) (w 0x9dc182858102ca 0x270c340869f0382 0x2d64446804901b2 0xdc430781e305fe)))) (q (q (q (w 0x216415c880108ce 0x10c08480050f66 0x4cc4d180030026 0x26ac5df40498026) (w 0x222432988e3023e 0x4fc069868b0d26 0x77c0fd803d1116 0x66403b82b91002)) (q (w 0x2ef201ec0030636 0xf942628495045a 0x290c6d4896d051e 0x63418d89650a1a) (w 0x77c15c880105fe 0x3724021404b8bae 0x29d2021c0130092 0x96c136404984f6))) (q (q (w 0x20ac1b886b300e6 0xc449b884905d6 0xa4c0e6806f009a 0xc0098043101e) (w 0xec00b8c468063 0x102c2eb8593075a 0x5c1528866802f 0x9ec20586370176)) (q (w 0x216400285ef027a 0x214c01880771052 0x10c40788490c36 0x12200bc0030026) (w 0xee13d82030d8e 0xc441480050866 0xb92009c013002e 0x45c29d817719ba)))))) (q (q (q (q (q (w 0xac59b40178006 0xd4417f84bd09c2 0x102c21385ef172e 0x2c400b8797032a) (w 0xe400285ef035e 0xb9200bc01307da 0xafc02f8cdd155a 0x9c01c80170057)) (q (w 0x5e00984331a8a 0x175c01e856f0a19 0xc4427804a8063 0x34445cb403180ee) (w 0x2d4409f80ff019a 0x20241a28077009e 0x20042f780311016 0x11dc1f684270266))) (q (q (w 0xac00180050026 0xc600984770072 0x29f201ec4270125 0x2c429b8b97019a) (w 0x77c01e885704f6 0x11dc21381330bde 0x20241a289b4807b 0x11dc2138133007a)) (q (w 0xe4018802b0006 0x4c002847707da 0xc61f680128057 0x29fc34886c90091) (w 0xc401cc1df04f6 0x5c0158807000a 0x175c00c8030802f 0xdc42b2402b800a)))) (q (q (q (w 0xc463f8004807b 0xbc24c87828087 0x4c00280f51846 0x92025c00303be) (w 0x1e843168231005e 0x77c021839f0096 0x5c22a8013000a 0xe7a012c02b0062)) (q (w 0x14012848118fe 0xc4009801708aa 0x9601880171b92 0x5340a981430389) (w 0x1214021839f033e 0x5c22a878d01ea 0xec0018013004a 0x200400284330062))) (q (q (w 0x205c1724017802e 0xa4c19788d9024a 0xc4c10940258006 0xc09e87a11292) (w 0x9840eb8afa8057 0x19b434886cb14fe 0xac03b87770cd6 0xa4c49b827b027a)) (q (w 0xc40028013010a 0x24dc0128003002e 0x1600180170526 0x1c5400a81d7006d) (w 0x654623852504d6 0x164c18d840b096e 0x45441e880f10ce 0x4e00181cd000a))))) (q (q (q (q (w 0x176c49d8a5b06f1 0x265c38a85b50bb2 0xbfc0ca89b70a4a 0x20f420589ad096a) (w 0x1e1a00bc003000a 0x3c428785090fb2 0x7ac0fa82e50c4e 0x16cc2c8826b002a)) (q (w 0x17840e683870b56 0x14243c3402b8006 0xb9431385490a1e 0x7ac13181f50aba) (w 0x9ac2d3801503ae 0xc600185e1039a 0x311c19f859117f9 0xbac183802b0062))) (q (q (w 0x1c8436685e1070e 0x1c6c39e87151276 0x12dc0ca81150a4a 0xc002883d039a) (w 0x88c2be802a8063 0x11041ab89770aaa 0x1f4415b8295019a 0x236c08a8031055e)) (q (w 0x149438d873d0e2e 0x20f40e684b7032a 0x5c001840b000a 0x9c4008013101e) (w 0x1a3c50f40138f3a 0x240200bc07504f2 0x1f1c19e86c30b72 0x17b2015c19505fe)))) (q (q (q (w 0xc62c9801903be 0xc6c13d81950681 0x1cf45734037901e 0x26b201bc0370d92) (w 0xee001840b008a 0x12dc0ca8c45086d 0x20f442488590a26 0x17842f7840b000a)) (q (w 0x65425b85248087 0xec02186cb11c6 0x9ec205803710ce 0x14009883d101e) (w 0x3ac01f86d08027 0xde00180cd01e2 0xee0a084b50c11 0x200c18c840300cd))) (q (q (w 0xae0ca802b008a 0x26840a981710c45 0x35d455d80cd029e 0xd642708d6d022a) (w 0x102c2828a6106ba 0x107440081cd0912 0xec4338141096a 0x18dc41e8859101e)) (q (w 0x1464002845513c2 0x764033403b8006 0x31f402084030056 0x65417f80451006) (w 0x50425a803b04f6 0x20f442c880f0f3a 0x4e0098801000a 0x1c8432286cd1cbd))))))))) (q (q (q (q (q (q (q (w 0x10e44f380690202 0x396425b82a31436 0x4c09988010332 0x203c42c8005107a) (w 0xae1f680138816 0xea201dc07107d9 0x16442528a350662 0x77c13d890702be)) (q (w 0x178400683ed06e2 0xec4208e9b0c52 0x65400180050816 0xc0028793135a) (w 0x102c1d8802a8077 0x22ea01dc0130076 0x4c18d83ed04f6 0xed4252815e807f))) (q (q (w 0x1e8420580418c52 0x67461f843e8087 0x4742ab80170f06 0x45c23f8e9b03be) (w 0xfc1f6827b0086 0x144d68141004e 0x5e001803b0026 0x236c1a0846d0119)) (q (w 0x1c5c2b686cd0d2a 0x102c2928a010e42 0xc25a880304f6 0x65401d80170056) (w 0xaec6768bf0802f 0xf1c549403b8a26 0x311a01fc0cd006e 0x142af859302f6)))) (q (q (q (w 0x4c1f6827b0816 0xbac0b44043802e 0x22b446d8037132e 0x280438b85970b2a) (w 0x26b40ae8525188e 0x202c40288010086 0x9ec23f840b000a 0x5c3c6801307da)) (q (w 0x1fda01bc1950006 0x280444685970b02 0x149413d8717188e 0x139c40588010056) (w 0xd6420e8a6109c6 0x504757815d0a0a 0x20142058037004e 0x5e0ca8017000a))) (q (q (w 0x9ec00c85b911fd 0x504006403783be 0x4dc022883e801b 0x77c13d88410816) (w 0x11aa01bc199006e 0x1dc59886e10e42 0xdc13d819903de 0x1400b80130056)) (q (w 0xd045b78322806f 0x1c5c2cb86cd111a 0x9ec2978c470e42 0x10e0cc84b51006) (w 0x1cec21a89790fc5 0x6642c98ae7188e 0x9ec2058005100a 0xdc00b802b055a))))) (q (q (q (q (w 0x2044020800c808b 0x102c00288050332 0xac13d80170026 0x10c01b80451026) (w 0x202c205802b008a 0x5c0028037100a 0x5e00182b08027 0x3c2015c00301d5)) (q (w 0xc14940378006 0x10e00181d08083 0x4b2022c0030809 0xc234404b8006) (w 0x15e00180ce809f 0x186202ec0030aa5 0xc183405f8006 0x1a6001825080cf))) (q (q (w 0x1f02035c0030dfd 0xc3ec406f8006 0x1e6001885e80e3 0x224a03ec003110d) (w 0xc1af40818006 0x226001895e810b 0x21d2046c0031359 0xc14b408f8006)) (q (w 0x25e00181cc8127 0xfda04cc0030279 0xc1cb409d8006 0x29e00183868143) (w 0x142026c0030099 0xc1ca40518006 0x2ae00183748153 0x214a001c00307e5)))) (q (q (q (w 0x30fc17240ad87da 0x15641df817c815f 0x2b600980ac8167 0x1774036885b1c89) (w 0x1b0c39b8cab0b5a 0x1c442c985830032 0x2b405ac27b0636 0x6405640b79002)) (q (w 0xb9200cc0b70bae 0x11c475581210156 0x13842da855b06d6 0x22a42c98c430c26) (w 0xeac06040ad9276 0x1cdc680877f011e 0x11f41f680a7015a 0x354c3ce8593012e))) (q (q (w 0x23600c808d0636 0x2b405bc7510465 0xfb4053883d0636 0x175c04b800508fa) (w 0x23400c83ed0f3a 0x1b0c33285028033 0x13042fe836f13da 0x63421d8a0709be)) (q (w 0x310c42c845501ba 0x22542ee85b70b72 0x64002883d0636 0x236400801307da) (w 0x1cf4129806d0421 0x1b3435e893b008e 0x23437e86f30df2 0x2e444a8c430b72)))))) (q (q (q (q (q (w 0x164c42c84550026 0x397a023c3ed0636 0x1cc445789a30d3a 0x1b3435e866f0e4e) (w 0xc6c023876b0eca 0x6409988591002 0x8a200cc3ed0b26 0x62023ce6d15a2)) (q (w 0x344f040198062 0x393405b400d921e 0x20f448785d70636 0x64002802713c2) (w 0x2b4402385f08063 0x78c18f87510e6e 0x31d467884ed0052 0x164c04a86e306e2))) (q (q (w 0x424487841d0bae 0x21244f0883d10b2 0x6440080050062 0x200405a401987da) (w 0x8c00c40298032 0x16c0c040198052 0x16408e819f0047 0x11f427f80b1149e)) (q (w 0x4c429879d0ede 0xa600c88671092 0x21435f84c30431 0x219c42c80131002) (w 0x1400c883d1cb2 0x4c42980290266 0xd5c0388ace8053 0x22344fe803f0bee)))) (q (q (q (w 0x1b0c362893b11b6 0x1a40a440318986 0x75c16288dd01fe 0xfe19d826b002a) (w 0x5240c3803700c9 0x223418287fc808f 0x1c0406b82870d7a 0x6c01b806f0e12)) (q (w 0x3fc07c8bd51576 0x21c01f8313008e 0x67c01884a70efe 0xdc426182ff0a0e) (w 0x107404b8801014e 0x219c42c88530282 0x14009883d0052 0x7c3ce401b8032))) (q (q (w 0xa4002883d0036 0x103c019401b87da 0x35c400d401f80ea 0x80461f8dee8053) (w 0x72c055868b05ca 0xdac2e285cd04f6 0x45c23f8a4f114e 0x144c00d802903be)) (q (w 0xc600c801310ae 0xbfc26186cd0691 0x382c03088550092 0x144c00288370052) (w 0xc43cb801910ae 0x542018c01b0026 0x67c08e8c2100f6 0x18bc56f802f0f06))))) (q (q (q (q (w 0x1e84606811703be 0x11ec00d80190026 0xb92017c0290062 0xebc30f84dd0386) (w 0x21401d8aad0067 0x8c40b584ff057a 0x11ec002802f0c5a 0x29f2017c0290062)) (q (w 0x77c13d8e0d031a 0x6c00c80051082 0xc2017c02f0266 0xbe01780290356) (w 0x23c0a6802b015d 0xf43c180ff0346 0x1e8413d8487003e 0xe7c01480270032))) (q (q (w 0xae00d8013005e 0x162c1e78b2717e1 0x150c02184dd0742 0x1db40d0818918e2) (w 0x3fc283827b003e 0x8c46118b81007a 0xe7c013802b0c5a 0xa400d8013000a)) (q (w 0x3724421401f805e 0x6c00f802f0026 0x646e4884c8057 0x6600d801f005e) (w 0x7c042803915bd 0x4c01580190036 0xfb440740198052 0x64407401b8032)))) (q (q (q (w 0x45c0118332803f 0x4740cf801f057e 0x1e3423e8501036e 0x7e00c80131012) (w 0x1ccc655884715e9 0xbbc33583e70e7a 0x2e3c09f81db045e 0x38f40c68a7d167e)) (q (w 0x164c03b81331016 0x2c7c59f402384f6 0x8c2f780299c7a 0x14402801b0266) (w 0xca00fc019003e 0x5ac55682bd0076 0x203c23d82bf0c5a 0x140400f8813010a))) (q (q (w 0x4c00c8809000a 0xc7418b8034803f 0x175c58f82330812 0x1e3413d8c231026) (w 0x344038eaf1002 0x1400f880f100a 0x4c00c88090036 0x76c2ac8d3a8027)) (q (w 0x8243b182fd05e2 0x8e2eb88950812 0xd42f980b31d3d 0x8c18e831715a2) (w 0x175c371844309da 0xa2011c07704f6 0x4c099801b1d5e 0x1400c8805003e))))))) (q (q (q (q (q (q (w 0x1f405382e48027 0x20f200cc013012e 0xb2200dc00507da 0x1ac1658a9f005a) (w 0x104432806703d2 0x4c028804d012e 0x2a4c2db8232803f 0x20f2014c8db111a)) (q (w 0x31cc6c0402b800a 0x1044d987511152 0xb45e48866805b 0xfb400d801f0986) (w 0x4c02682eb0082 0x7c002800c803f 0x64c2fa400d8036 0x24d443384e10eb6))) (q (q (w 0x355c2888567096a 0xbac31b884910a6 0x26402880cd009a 0x342f7801f0026) (w 0x96c00a402d8036 0x6403f81ed00e6 0x4c026809700fa 0x21242d7801a802b)) (q (w 0x6600a879d003e 0x33407f8e031541 0x75c631402f883a 0x15fc461802f059e) (w 0x2dbc2fa85f7060a 0x1c04392875b013e 0xdf42618029126a 0x216400a879d0032)))) (q (q (q (w 0xb428c88291092 0x33402682eb0082 0x3400f801300a2 0x5d2006c3ed0036) (w 0x28403380450086 0x11f418980a2802b 0x26403e83810006 0x3413d801308aa)) (q (w 0x1bc50b804e8007 0x210200cc0130082 0x20dc0d5847b0152 0x9ec00c80cd055a) (w 0x34002802b156a 0x10c02240198026 0x224031401b80ce 0x25b404581d7019a))) (q (q (w 0x4c03b80990082 0x1d8400a401f801a 0x4200ac01300fa 0x89418987370c1a) (w 0x1e74248801f1aaa 0x2640028853002a 0x164c006886504f6 0x396453e40118026)) (q (w 0x7c1898b9103ae 0x219400880030f3a 0x6400980990082 0x272001c00d04f6) (w 0x4600980a10036 0x694044820d0135 0x1541d083ef01f6 0x7240f985a3000e))))) (q (q (q (q (w 0x291413982630bca 0xcbc0058513014a 0x340208005025e 0x219c00885e10026) (w 0x30b2003c8650006 0x365c19682d300ce 0x219c2f080070c56 0xe009800310ca)) (q (w 0x10403e83e112b5 0x130c00c40078026 0xbfc4b4400b8006 0xc00980990016) (w 0xe009804118e6 0xc43380790025 0x2e0418d848007 0x4c02583250125))) (q (q (w 0x2c0028b0a8023 0x20403581f30022 0xc006812f009e 0x2c2c0f9400b8026) (w 0x13c040801180d6 0x4c0068005025e 0x1c2968a08802b 0x10403e80910142)) (q (w 0x11ec54480150026 0x4c001800f0016 0xbac00b4003801a 0xc4244007819a) (w 0xb3c008804e8017 0x4c0068041000a 0x12d40038994801f 0x4c02084e90a22)))) (q (q (q (w 0x2a32003c1410bae 0x29ac0f94011819a 0x5241a9805305a2 0x67c008801700be) (w 0x104003827d0ec2 0x5040018099001a 0x4c03e841d0002 0x31440cf8a088023)) (q (w 0x5603e84870122 0x1e7200bc11900ad 0x8c005802b0022 0xac42c88290282) (w 0x198a008c00d0016 0x504008886700ba 0x2e009800b0056 0x4602b802100dd))) (q (q (w 0x2400780ff06d2 0xc04c8041004e 0x26009800d04f6 0xbac0068b3f1569) (w 0xb9403780cd00ae 0x74007812b024a 0x2c02080050572 0x10400a40058026)) (q (w 0x1e6c55340158026 0x25241b880ff0626 0xe7c00a800f0b26 0x3413d80030082) (w 0x5040058007083a 0x4c04c8009000a 0x49400882e4800f 0x4cc00780ff0256)))))) (q (q (w 0x2640208007001f 0x1e009800d04f6 0x33429280290e2d 0x1f4048804f0816) (w 0x50425a80130132 0x5a008c009000a 0x126c012832f0256 0x3402082b90f42)) (q (w 0x2400280010026 0x4413e4001800e 0x2c0018001002a 0x10404c827b001e) (w 0xd0026 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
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
  have good : Claims4 f s2611072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4051,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1014 u28 28) u52 52),(R u56 (R u36 Z2017 36) 56),(R Z3205 u122 122)⟩,⟨Z178,Z1214,Z2261,Z3495⟩,⟨Z515,Z1518,(R u79 Z2415 79),Z3718⟩,⟨(R u79 Z772 79),(R (R Z1815 u100 100) u115 115),(R u56 Z2768 56),Z3916⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4091,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),(R u57 Z2074 57),(R Z3259 u123 123)⟩,⟨(R u79 Z343 79),Z1305,(R u101 Z2320 101),Z3525⟩,⟨Z547,Z1571,(R Z2459 u64 64),Z3764⟩,⟨(R u79 Z812 79),(R u101 Z1889 101),Z2852,Z3939⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨(R u65 Z437 65),(R (R Z1365 u28 28) u59 59),(R u14 Z2347 14),Z3613⟩,⟨Z595,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2484,Z3831⟩,⟨(R Z907 u50 50),(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),Z3424⟩,⟨Z475,(R u85 Z1478 85),Z2382,Z3660⟩,⟨(R u14 Z684 14),(R u114 Z1755 114),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3881⟩,⟨(R u51 Z946 51),(R u37 Z1969 37),(R u121 Z3132 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 Z1028 116),(R u56 Z2025 56),(R Z3210 u122 122)⟩,⟨(R Z190 u100 100),(R u57 Z1239 57),(R Z2270 u100 100),Z3505⟩,⟨Z522,Z1544,Z2420,Z3724⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u114 Z2797 114),Z3922⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4097 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u121 Z2096 121),Z3291⟩,⟨Z379,(R (R Z1312 u28 28) u58 58),Z2332,Z3564⟩,⟨Z554,(R u79 Z1595 79),Z2466,Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),(R u56 Z2875 56),Z3984⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4130 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1112 85),Z2158,Z3328⟩,⟨(R u65 Z450 65),Z1384,Z2356,Z3617⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1672 1) 37),Z2488,Z3854⟩,⟨(R u114 Z922 114),(R u101 Z1933 101),(R u121 Z2942 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4167,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1171 85),Z2211,Z3434⟩,⟨Z479,Z1496,Z2388,Z3666⟩,⟨(R u14 Z692 14),(R Z1760 u100 100),(R (R u116 (R (R Z2698 u100 100) u115 115) 116) u120 120),Z3885⟩,⟨Z967,Z1983,(R u121 Z3144 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2031 56),(R (R Z3232 u59 59) u64 64)⟩,⟨Z289,(R u57 Z1251 57),(R Z2275 u100 100),Z3512⟩,⟨(R Z538 u15 15),(R (R Z1552 u78 78) u96 96),(R u79 Z2426 79),Z3754⟩,⟨(R u32 (R u14 Z791 14) 32),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2806,Z3927⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4101,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),Z2112,(R (R Z3312 u96 96) u120 120)⟩,⟨Z403,(R (R Z1337 u92 92) u122 122),(R u14 Z2339 14),Z3570⟩,⟨Z558,(R u79 Z1599 79),Z2473,Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3991⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R Z2168 u122 122),Z3339⟩,⟨Z462,(R (R Z1392 u92 92) u123 123),Z2367,Z3632⟩,⟨(R Z616 u92 92),(R u101 (R u65 Z1698 65) 101),(R u116 (R u114 Z2580 114) 116),Z3873⟩,⟨(R u114 Z927 114),(R u101 Z1938 101),(R u116 Z3095 116),Z4016⟩⟩,⟨⟨(R u36 Z157 36),(R u56 (R u32 Z1191 32) 56),(R Z2221 u123 123),Z3446⟩,⟨Z499,(R u32 Z1504 32),(R Z2404 u15 15),Z3684⟩,⟨(R u79 Z756 79),(R u51 (R u36 Z1773 36) 51),(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨(R Z984 u115 115),(R u101 Z1988 101),(R (R Z3179 u58 58) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R (R Z2060 u100 100) u120 120),(R Z3237 u59 59)⟩,⟨(R u79 Z331 79),(R u121 Z1274 121),(R u37 Z2290 37),Z3519⟩,⟨(R u79 Z543 79),(R u32 Z1558 32),Z2435,Z3760⟩,⟨(R u32 Z796 32),(R u37 Z1876 37),(R u56 Z2814 56),Z3934⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1102,(R Z2139 u44 44),Z3317⟩,⟨(R u1 Z408 1),Z1341,Z2343,Z3577⟩,⟨(R (R Z588 u28 28) u44 44),(R u32 Z1620 32),Z2478,Z3827⟩,⟨Z883,(R u37 Z1907 37),(R u57 Z2925 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4156 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1154,Z2188,Z3378⟩,⟨(R u14 Z470 14),(R u21 Z1458 21),(R Z2378 u78 78),Z3653⟩,⟨(R u79 Z657 79),(R u36 Z1723 36),(R u51 Z2613 51),Z3877⟩,⟨Z941,Z1958,(R u57 Z3111 57),Z4021⟩⟩,⟨⟨Z162,(R u32 Z1199 32),Z2253,Z3456⟩,⟨(R Z506 u78 78),(R u32 Z1513 32),Z2411,Z3712⟩,⟨(R u79 Z767 79),(R u51 Z1785 51),(R u101 (R u85 Z2745 85) 101),Z3908⟩,⟨Z990,(R u101 Z1998 101),Z3188,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1015 u28 28) u52 52),(R u56 Z2019 56),(R Z3206 u122 122)⟩,⟨Z179,Z1220,Z2262,Z3496⟩,⟨Z516,(R u14 Z1519 14),Z2416,Z3719⟩,⟨(R u79 Z773 79),(R u36 Z1819 36),(R u56 Z2769 56),Z3917⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),(R Z3260 u123 123)⟩,⟨(R u79 Z344 79),(R Z1309 u28 28),Z2325,Z3528⟩,⟨Z548,(R Z1579 u15 15),(R (R Z2460 u44 44) u64 64),Z3784⟩,⟨Z821,(R u101 Z1890 101),(R (R Z2855 u115 115) u120 120),Z3981⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4124,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),Z2152,Z3323⟩,⟨(R u65 Z446 65),(R (R Z1366 u28 28) u59 59),(R u14 Z2348 14),Z3614⟩,⟨Z596,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2485,Z3832⟩,⟨(R Z908 u50 50),(R u37 Z1913 37),(R u121 Z2939 121),Z4007⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,(R u85 Z1168 85),(R Z2196 u59 59),Z3427⟩,⟨(R u14 Z476 14),(R u85 Z1487 85),Z2383,Z3661⟩,⟨(R u14 Z687 14),Z1756,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3882⟩,⟨(R u51 Z954 51),(R u37 Z1971 37),(R u121 Z3137 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 Z1031 116),(R u56 (R u36 Z2028 36) 56),Z3211⟩,⟨Z247,(R u57 Z1242 57),(R Z2271 u100 100),Z3508⟩,⟨Z528,(R (R Z1547 u78 78) u96 96),(R u79 Z2421 79),Z3742⟩,⟨Z777,(R (R u36 Z1840 36) u44 44),(R u114 Z2798 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4098 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1079 21),(R u121 Z2100 121),Z3293⟩,⟨Z400,(R (R Z1314 u28 28) u58 58),(R u14 Z2333 14),Z3566⟩,⟨(R u79 Z555 79),(R u79 Z1596 79),Z2467,Z3791⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3985⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R Z2164 u122 122),Z3331⟩,⟨Z455,(R (R Z1389 u92 92) u123 123),Z2358,Z3618⟩,⟨Z613,(R u37 (R u1 Z1677 1) 37),(R u116 (R u114 Z2570 114) 116),Z3861⟩,⟨Z923,(R u101 Z1934 101),(R u121 Z2943 121),Z4013⟩⟩,⟨⟨(R u36 Z151 36),Z1182,(R Z2217 u123 123),Z3436⟩,⟨Z488,Z1500,Z2390,Z3668⟩,⟨(R u14 Z693 14),Z1765,Z2700,Z3886⟩,⟨Z968,(R u101 Z1985 101),(R u121 Z3150 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),Z2046,(R (R Z3233 u59 59) u64 64)⟩,⟨Z292,(R u121 Z1265 121),Z2276,Z3514⟩,⟨(R u79 Z539 79),Z1553,(R u79 Z2427 79),Z3756⟩,⟨(R u14 Z792 14),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 (R u51 Z2811 51) 56),Z3929⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1083 21),Z2117,(R (R Z3314 u96 96) u120 120)⟩,⟨Z404,(R (R Z1338 u92 92) u122 122),Z2340,Z3572⟩,⟨Z565,(R Z1601 u96 96),Z2474,Z3817⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4138 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1141 21),(R Z2169 u122 122),Z3341⟩,⟨Z463,(R Z1393 u123 123),Z2369,Z3635⟩,⟨(R Z617 u92 92),(R u101 (R u65 Z1703 65) 101),(R u116 (R u114 Z2583 114) 116),Z3874⟩,⟨(R u114 Z928 114),(R u101 Z1939 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4017⟩⟩,⟨⟨(R u36 Z159 36),(R u32 Z1193 32),(R Z2222 u123 123),Z3447⟩,⟨Z500,Z1507,(R Z2406 u15 15),Z3707⟩,⟨(R u79 Z760 79),(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37),Z3902⟩,⟨(R Z985 u115 115),(R u101 Z1995 101),(R (R Z3180 u58 58) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,(R u85 Z1066 85),Z2064,Z3241⟩,⟨Z333,(R u121 Z1277 121),(R u37 Z2296 37),Z3521⟩,⟨(R u79 Z544 79),(R u32 Z1560 32),Z2437,Z3761⟩,⟨(R u32 Z797 32),(R u37 Z1880 37),(R u56 Z2815 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R (R Z2140 u44 44) u58 58),Z3318⟩,⟨(R u1 Z417 1),Z1358,(R u14 Z2344 14),Z3578⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2479,Z3828⟩,⟨Z894,(R u37 Z1908 37),(R u57 Z2926 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4157 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),Z3395⟩,⟨(R u14 Z471 14),(R u21 Z1461 21),(R Z2379 u78 78),Z3654⟩,⟨(R u79 Z660 79),(R u36 Z1725 36),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3878⟩,⟨(R u51 Z943 51),(R u37 Z1959 37),(R u57 Z3112 57),Z4023⟩⟩,⟨⟨Z172,(R u56 (R u32 Z1200 32) 56),Z2255,Z3458⟩,⟨(R Z507 u78 78),(R u32 (R u14 Z1514 14) 32),(R u79 Z2412 79),Z3713⟩,⟨(R u79 Z768 79),Z1809,(R u101 (R u85 Z2746 85) 101),Z3909⟩,⟨(R Z1010 u28 28),(R u101 Z2000 101),Z3198,(R Z4047 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u116 Z1022 116),(R u36 Z2022 36),(R Z3207 u122 122)⟩,⟨Z181,(R (R Z1230 u96 96) u120 120),Z2265,Z3500⟩,⟨Z520,(R u14 Z1520 14),(R u79 Z2417 79),Z3721⟩,⟨(R u79 Z774 79),(R u36 Z1822 36),(R Z2778 u50 50),Z3920⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4093,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1076,(R u57 Z2080 57),(R Z3262 u123 123)⟩,⟨(R Z349 u69 69),(R (R Z1310 u28 28) u58 58),Z2329,Z3540⟩,⟨(R u79 Z550 79),(R u79 Z1591 79),(R (R Z2461 u44 44) u64 64),Z3786⟩,⟨(R (R Z829 u78 78) u96 96),(R u101 Z1891 101),(R u56 Z2862 56),Z3982⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4127,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),Z2154,Z3325⟩,⟨(R u65 Z447 65),(R Z1367 u59 59),(R u14 Z2349 14),Z3615⟩,⟨Z600,Z1659,Z2486,Z3833⟩,⟨Z920,(R u37 Z1915 37),(R u121 Z2940 121),Z4008⟩⟩,⟨⟨⟨Z141,(R Z4165 u60 60),Z141,Z141⟩,(R u85 Z1169 85),Z2201,Z3432⟩,⟨(R u14 Z477 14),(R u85 Z1488 85),Z2385,Z3663⟩,⟨(R u14 Z689 14),(R u114 Z1757 114),(R (R u51 Z2620 51) u59 59),Z3883⟩,⟨(R u51 Z956 51),(R u37 Z1972 37),(R u121 Z3138 121),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1036 u92 92),(R u36 Z2029 36),Z3227⟩,⟨(R Z270 u5 5),(R u57 Z1245 57),(R Z2273 u100 100),Z3509⟩,⟨Z532,(R (R Z1549 u78 78) u96 96),(R u79 Z2424 79),Z3746⟩,⟨(R u32 (R u14 Z789 14) 32),(R (R u36 Z1841 36) u52 52),Z2799,Z3924⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u121 Z2102 121),Z3296⟩,⟨Z401,Z1331,Z2335,Z3568⟩,⟨(R u79 Z556 79),Z1597,Z2471,Z3792⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3986⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R Z2166 u122 122),Z3333⟩,⟨Z459,(R (R Z1390 u92 92) u123 123),Z2361,Z3619⟩,⟨(R Z614 u92 92),(R u37 (R u1 Z1678 1) 37),(R u114 Z2577 114),Z3866⟩,⟨(R u114 Z924 114),(R u101 Z1935 101),(R u121 Z2944 121),Z4014⟩⟩,⟨⟨Z155,(R u32 Z1187 32),(R Z2219 u123 123),Z3437⟩,⟨Z489,(R u32 Z1501 32),Z2394,Z3670⟩,⟨(R u14 Z694 14),(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37),Z3895⟩,⟨Z970,(R u101 Z1986 101),Z3155,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),Z2052,(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z298 u69 69) u78 78),(R u121 Z1268 121),(R u37 Z2278 37),Z3515⟩,⟨Z541,(R u32 Z1554 32),(R u79 Z2428 79),Z3758⟩,⟨(R u32 (R u14 Z793 14) 32),(R u37 Z1873 37),(R u56 (R u51 Z2812 51) 56),Z3930⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),Z2135,(R (R Z3315 u96 96) u120 120)⟩,⟨Z405,(R Z1339 u122 122),Z2341,Z3574⟩,⟨Z567,(R u32 Z1608 32),Z2475,Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,(R u57 Z2923 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),Z2170,Z3351⟩,⟨(R u14 Z465 14),Z1447,Z2372,Z3639⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2592 114) u122 122),Z3875⟩,⟨(R u114 Z929 114),(R u101 Z1941 101),Z3105,Z4018⟩⟩,⟨⟨(R u36 Z160 36),(R u56 Z1195 56),Z2250,Z3452⟩,⟨Z501,(R u32 Z1511 32),(R Z2408 u15 15),Z3708⟩,⟨(R u79 Z761 79),(R u51 (R u36 Z1775 36) 51),(R u101 (R u85 Z2736 85) 101),Z3904⟩,⟨(R Z988 u115 115),(R u101 Z1996 101),(R (R Z3181 u58 58) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4085,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1068 85),(R u57 Z2067 57),Z3247⟩,⟨(R u79 Z334 79),Z1282,(R u101 Z2304 101),Z3522⟩,⟨(R u79 Z545 79),(R u32 Z1562 32),(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨(R u79 Z808 79),(R u37 Z1885 37),(R u51 Z2823 51),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4121 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R (R Z2141 u44 44) u58 58),Z3319⟩,⟨(R u1 Z421 1),(R (R Z1363 u28 28) u59 59),(R u14 Z2345 14),Z3579⟩,⟨(R (R Z590 u28 28) u44 44),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2482,Z3829⟩,⟨Z897,(R u37 Z1909 37),(R u57 Z2927 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R (R Z2193 u44 44) u59 59),Z3397⟩,⟨(R u14 Z472 14),(R u21 Z1467 21),(R Z2380 u78 78),Z3656⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1727 36),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3879⟩,⟨Z944,(R u37 Z1960 37),(R u57 Z3117 57),Z4024⟩⟩,⟨⟨Z173,(R u56 Z1201 56),Z2256,Z3488⟩,⟨(R Z510 u78 78),(R u32 Z1515 32),Z2413,Z3715⟩,⟨(R u79 Z769 79),(R (R Z1812 u100 100) u115 115),Z2753,Z3913⟩,⟨(R (R Z1011 u28 28) u52 52),Z2011,Z3199,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u116 Z1025 116),(R u56 (R u36 Z2023 36) 56),(R Z3209 u122 122)⟩,⟨Z184,Z1235,Z2268,Z3501⟩,⟨Z521,Z1533,(R u79 Z2418 79),Z3722⟩,⟨(R u79 Z775 79),(R u36 Z1831 36),(R u114 Z2796 114),Z3921⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u121 Z2093 121),(R Z3263 u123 123)⟩,⟨Z378,(R (R Z1311 u28 28) u58 58),Z2330,Z3563⟩,⟨(R u79 Z551 79),Z1592,Z2462,Z3787⟩,⟨Z830,(R u101 Z1892 101),(R u56 Z2863 56),Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4128,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),Z2156,Z3327⟩,⟨(R u65 Z449 65),Z1381,Z2350,Z3616⟩,⟨Z602,(R u37 (R u1 Z1666 1) 37),Z2487,Z3835⟩,⟨Z921,(R u101 Z1932 101),(R u121 Z2941 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4166 u60 60),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1170 85),Z2205,Z3433⟩,⟨(R u14 Z478 14),(R u85 Z1490 85),Z2387,Z3665⟩,⟨(R u14 Z690 14),(R u114 Z1758 114),(R u116 (R u114 Z2688 114) 116),Z3884⟩,⟨Z957,(R u37 Z1974 37),(R u121 Z3143 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R u56 (R u36 Z2030 36) 56),Z3231⟩,⟨Z285,(R u57 Z1248 57),(R Z2274 u100 100),Z3510⟩,⟨(R Z533 u15 15),(R (R Z1550 u78 78) u96 96),Z2425,Z3752⟩,⟨(R u14 Z790 14),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2803 u120 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u121 Z2106 121),Z3302⟩,⟨Z402,(R (R Z1336 u92 92) u122 122),(R u14 Z2336 14),Z3569⟩,⟨(R u79 Z557 79),(R u79 Z1598 79),Z2472,Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),(R (R u56 Z2883 56) u64 64),Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4135,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R Z2167 u122 122),Z3337⟩,⟨(R u14 Z460 14),(R (R Z1391 u92 92) u123 123),Z2366,Z3620⟩,⟨(R Z615 u92 92),(R u101 (R u65 Z1692 65) 101),(R u116 (R u114 Z2579 114) 116),Z3868⟩,⟨(R u114 Z925 114),(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4015⟩⟩,⟨⟨(R u36 Z156 36),(R u56 Z1189 56),(R Z2220 u123 123),Z3439⟩,⟨Z495,(R u32 (R u14 Z1503 14) 32),Z2399,Z3680⟩,⟨(R u14 Z697 14),(R u51 (R u36 Z1771 36) 51),(R u37 (R u21 Z2716 21) 37),Z3898⟩,⟨Z979,(R u101 Z1987 101),Z3158,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R (R Z2058 u100 100) u120 120),(R (R Z3236 u59 59) u64 64)⟩,⟨Z300,(R u121 Z1271 121),(R u37 Z2287 37),Z3517⟩,⟨Z542,(R u32 Z1557 32),Z2429,Z3759⟩,⟨(R u32 Z794 32),(R u37 Z1875 37),(R u56 (R u51 Z2813 51) 56),Z3931⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1086 21),(R (R Z2138 u44 44) u58 58),(R (R Z3316 u96 96) u120 120)⟩,⟨Z406,(R (R Z1340 u92 92) u122 122),(R u14 Z2342 14),Z3575⟩,⟨Z570,(R u32 Z1609 32),Z2477,Z3826⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),(R u57 Z2924 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1143 21),Z2181,Z3352⟩,⟨(R u14 Z466 14),(R u21 Z1449 21),(R Z2377 u78 78),Z3652⟩,⟨(R (R Z644 u5 5) u15 15),Z1712,(R u51 Z2607 51),Z3876⟩,⟨Z936,Z1957,(R u57 Z3106 57),Z4020⟩⟩,⟨⟨(R u36 Z161 36),(R u56 (R u32 Z1197 32) 56),Z2252,Z3454⟩,⟨Z505,(R u32 (R u14 Z1512 14) 32),Z2409,Z3710⟩,⟨(R u79 Z762 79),(R u51 Z1782 51),(R u101 (R u85 Z2742 85) 101),Z3907⟩,⟨Z989,(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1069 85),(R u57 Z2070 57),(R Z3258 u123 123)⟩,⟨(R u79 Z335 79),Z1288,(R u101 Z2311 101),Z3524⟩,⟨Z546,Z1566,(R (R Z2458 u44 44) u64 64),Z3763⟩,⟨(R u79 Z810 79),(R u37 (R Z1888 u5 5) 37),(R u51 Z2824 51),Z3938⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,(R u85 Z1105 85),(R Z2142 u58 58),Z3321⟩,⟨(R u65 Z434 65),(R (R Z1364 u28 28) u59 59),Z2346,Z3610⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u32 Z1630 32) u64 64),Z2483,Z3830⟩,⟨(R Z906 u50 50),(R u37 Z1910 37),(R u57 Z2928 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),Z3399⟩,⟨Z474,(R u85 Z1475 85),(R Z2381 u78 78),Z3658⟩,⟨(R u14 Z683 14),(R Z1737 u50 50),(R (R u51 Z2617 51) u52 52),Z3880⟩,⟨(R u51 Z945 51),(R u37 Z1961 37),(R u57 Z3118 57),Z4025⟩⟩,⟨⟨Z175,(R u56 (R u32 Z1202 32) 56),Z2259,Z3491⟩,⟨Z512,(R u32 (R u14 Z1516 14) 32),Z2414,Z3716⟩,⟨(R u79 Z771 79),(R (R Z1814 u100 100) u115 115),(R u56 Z2767 56),(R Z3915 u60 60)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2016 36),Z3200,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
