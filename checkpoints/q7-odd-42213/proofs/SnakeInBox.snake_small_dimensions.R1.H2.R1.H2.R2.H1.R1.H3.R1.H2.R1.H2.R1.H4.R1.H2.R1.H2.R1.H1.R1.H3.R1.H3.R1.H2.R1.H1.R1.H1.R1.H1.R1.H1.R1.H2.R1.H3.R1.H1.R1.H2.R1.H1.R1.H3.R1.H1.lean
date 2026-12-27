import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12148170899) (lf 129757540286628) (lf 141838207991812)) (node (lf 10134659219) (lf 4228341815) (lf 1139548160517701820) (lf 10134659219)) (node (lf 972865490711134344) (lf 5436465223) (lf 3506485) (lf 972865490711134344)) (node (lf 1384489) (lf 14564368537) (lf 3457383) (lf 1384489))) (node (node (lf 1543577607) (lf 1396149973036711958) (lf 15906480301) (lf 1543577607)) (node (lf 10268876933) (lf 141300197728433) (lf 3227907) (lf 10268876933)) (node (lf 53328528744465) (lf 6510223377) (lf 3440961) (lf 53328528744465)) (node (lf 3288703013) (lf 139103053766869) (lf 3416479) (lf 3288703013))) (node (node (lf 1677795333) (lf 1548349) (lf 2023603) (lf 1677795333)) (node (lf 47832446984211) (lf 712775) (lf 3375385) (lf 47832446984211)) (node (lf 15100813465) (lf 1744981) (lf 3293515) (lf 15100813465)) (node (lf 7449468967) (lf 6376087639) (lf 100065759117336) (lf 7449468967))) (node (node (lf 13758505101) (lf 106115557138605) (lf 1024123) (lf 13758505101)) (node (lf 12282159239) (lf 1477237857751433224) (lf 3424553) (lf 12282159239)) (node (lf 11342749829) (lf 1540278906820018198) (lf 3178845) (lf 11342749829)) (node (lf 11215841098488869093392) (lf 1585320401457348640) (lf 1572928) (lf 11215841098488869093392)))) (node (node (node (lf 1409359877) (lf 33538661720085) (lf 7449665575) (lf 1409359877)) (node (lf 29138736029715) (lf 12953575611) (lf 210014909087806) (lf 29138736029715)) (node (lf 1532059) (lf 7449862223) (lf 3424567) (lf 1532059)) (node (lf 10920940892388331913224) (lf 104576584825608357357961242) (lf 3244397) (lf 10920940892388331913224))) (node (node (lf 9597689991) (lf 100617327796375) (lf 909391) (lf 9597689991)) (node (lf 117110136316053) (lf 9445602264933595480224) (lf 3326211) (lf 117110136316053)) (node (lf 1319065) (lf 123159329751184) (lf 3178821) (lf 1319065)) (node (lf 7315365933) (lf 15101305045) (lf 3359103) (lf 7315365933))) (node (node (lf 2751602697) (lf 35738221977645) (lf 1859763) (lf 2751602697)) (node (lf 10256777044238822162438) (lf 5839052807) (lf 3490073) (lf 10256777044238822162438)) (node (lf 106113677861009) (lf 1531270608053633044) (lf 3391829) (lf 106113677861009)) (node (lf 11879702671) (lf 15101321435) (lf 100066832859176) (lf 11879702671))) (node (node (lf 11745239183) (lf 139101174472877) (lf 1007675) (lf 11745239183)) (node (lf 13745439023113) (lf 1794253) (lf 3162411) (lf 13745439023113)) (node (lf 30239724216359) (lf 8191327264458147414166) (lf 3211615) (lf 30239724216359)) (node (lf 106114751766697) (lf 123709890961569) (lf 1835104) (lf 106114751766697)))) (node (node (node (lf 4630814725) (lf 1387141674136010772) (lf 1612349146718060582) (lf 4630814725)) (node (lf 46730922074117) (lf 12819325111) (lf 17249050849) (lf 46730922074117)) (node (lf 990895282853200012) (lf 13893165199) (lf 3391803) (lf 990895282853200012)) (node (lf 1044928033423917192) (lf 68725987057755) (lf 3482023) (lf 1044928033423917192))) (node (node (lf 13355835527) (lf 1107986125593821334) (lf 1007667) (lf 13355835527)) (node (lf 117110136283269) (lf 5704884293) (lf 3482023) (lf 117110136283269)) (node (lf 10805780625) (lf 6107603027) (lf 3424585) (lf 10805780625)) (node (lf 15906218149) (lf 16980353237) (lf 3506559) (lf 15906218149))) (node (node (lf 92919001325703) (lf 11658900736126696767532) (lf 16577650871) (lf 92919001325703)) (node (lf 12282175639) (lf 5436399625) (lf 3244321) (lf 12282175639)) (node (lf 1351717) (lf 990910679573217428) (lf 3539285) (lf 1351717)) (node (lf 12819226767) (lf 14967070935) (lf 100067638165556) (lf 12819226767))) (node (node (lf 97316511015053) (lf 16980091061) (lf 1711436586065690716) (lf 97316511015053)) (node (lf 1261025489527668744) (lf 6241787981) (lf 3309867) (lf 1261025489527668744)) (node (lf 3691372583) (lf 9076798001593970114710) (lf 3408225) (lf 3691372583)) (node (lf 1466419) (lf 1859683) (lf 1466419) (lf 1466419)))) (node (node (node (lf 11074183301) (lf 846776247694688404) (lf 1941613) (lf 11074183301)) (node (lf 10268876947) (lf 1441187619047702576) (lf 141304157438144) (lf 10268876947)) (node (lf 999903581619568790) (lf 53331750412305) (lf 3211583) (lf 999903581619568790)) (node (lf 1433773) (lf 68725987057741) (lf 3187075) (lf 1433773))) (node (node (lf 22541666164743) (lf 4094124083) (lf 1666398938913718322) (lf 22541666164743)) (node (lf 47830433718291) (lf 14295801989) (lf 3178773) (lf 47830433718291)) (node (lf 15100813457) (lf 14430150867) (lf 3162443) (lf 15100813457)) (node (lf 1433647) (lf 6510338139) (lf 123154966773776) (lf 1433647))) (node (node (lf 92919001391241) (lf 139101174472891) (lf 17181884632) (lf 92919001391241)) (node (lf 118209782161559) (lf 1477237857751449668) (lf 3227943) (lf 118209782161559)) (node (lf 1315079681447600132) (lf 1761367) (lf 3473751) (lf 1315079681447600132)) (node (lf 35737416622121) (lf 53332690051105) (lf 123157516910646) (lf 35737416622121))) (node (node (lf 7674638256168252833928) (lf 4362592315) (lf 141304224653501) (lf 7674638256168252833928)) (node (lf 720660063086346376) (lf 7315628109) (lf 3375413) (lf 720660063086346376)) (node (lf 100616656707719) (lf 123709622509721) (lf 3539297) (lf 100616656707719)) (node (lf 3959873587) (lf 15906414757) (lf 3959873587) (lf 3959873587))))) (node (node (node (node (lf 1204359) (lf 12550856883) (lf 129757942939812) (lf 1204359)) (node (lf 10403094675) (lf 4228309039) (lf 1153060608667254972) (lf 10403094675)) (node (lf 972865490711117960) (lf 7449747535) (lf 3522869) (lf 972865490711117960)) (node (lf 26940786663461) (lf 15101272217) (lf 3506535) (lf 26940786663461))) (node (node (lf 4764803079) (lf 1396146124410372118) (lf 139104127393965) (lf 4764803079)) (node (lf 12147957909) (lf 869299194305052832) (lf 3252619) (lf 12147957909)) (node (lf 53330676293657) (lf 12396644407632502292496) (lf 3506497) (lf 53330676293657)) (node (lf 7315267629) (lf 14832853205) (lf 3441021) (lf 7315267629))) (node (node (lf 2751537157) (lf 35738222026805) (lf 2056419) (lf 2751537157)) (node (lf 47832446984199) (lf 5839052807) (lf 3408153) (lf 47832446984199)) (node (lf 12953329809) (lf 51132995510293) (lf 3342667) (lf 12953329809)) (node (lf 7449600047) (lf 6376054863) (lf 123155503644696) (lf 7449600047))) (node (node (lf 13758734477) (lf 12953559221) (lf 8389615707) (lf 13758734477)) (node (lf 14429642887) (lf 745549) (lf 3457321) (lf 14429642887)) (node (lf 12148121765) (lf 1540282755446259734) (lf 3244381) (lf 12148121765)) (node (lf 11215908654132681342992) (lf 1585320401457250336) (lf 138551351017536) (lf 11215908654132681342992)))) (node (node (node (lf 2483101701) (lf 1387141674136125476) (lf 1612349146718289990) (lf 2483101701)) (node (lf 46730922074131) (lf 106115691372719) (lf 210014908956734) (lf 46730922074131)) (node (lf 1794203) (lf 14027448519) (lf 3473719) (lf 1794203)) (node (lf 97318121824393) (lf 9224371956933029675162) (lf 3309933) (lf 97318121824393))) (node (node (lf 10134560903) (lf 855784546461073558) (lf 909359) (lf 10134560903)) (node (lf 12147925125) (lf 1153027620231053472) (lf 3350935) (lf 12147925125)) (node (lf 1319057) (lf 123159329734800) (lf 3293509) (lf 1319057)) (node (lf 11879686309) (lf 16980386013) (lf 3383707) (lf 11879686309))) (node (node (lf 2751668233) (lf 68723839311925) (lf 1728691) (lf 2751668233)) (node (lf 10268893331) (lf 13826056326) (lf 3522841) (lf 10268893331)) (node (lf 123705863905425) (lf 1531274456545656852) (lf 3424597) (lf 123705863905425)) (node (lf 16040468655) (lf 123710025162959) (lf 105564391079976) (lf 16040468655))) (node (node (lf 13892722831) (lf 16980123837) (lf 16980599003) (lf 13892722831)) (node (lf 1261025489527685140) (lf 1794255) (lf 3195179) (lf 1261025489527685140)) (node (lf 30239321546759) (lf 9076798002144061571222) (lf 3293535) (lf 30239321546759)) (node (lf 97318390276241) (lf 141302345441441) (lf 138553498501216) (lf 97318390276241)))) (node (node (node (lf 10000343173) (lf 103366241173668) (lf 1908841) (lf 10000343173)) (node (lf 46732801155093) (lf 12819292335) (lf 17249050817) (lf 46732801155093)) (node (lf 990895282853150860) (lf 8781650092566125265038) (lf 3440955) (lf 990895282853150860)) (node (lf 1044931881915957384) (lf 68725718605909) (lf 3391859) (lf 1044931881915957384))) (node (node (lf 13355901063) (lf 1107989974220062870) (lf 811091) (lf 13355901063)) (node (lf 7822230218758660702340) (lf 5704818693) (lf 3514795) (lf 7822230218758660702340)) (node (lf 12953329817) (lf 5704933395) (lf 3457353) (lf 12953329817)) (node (lf 12684992653) (lf 16980353229) (lf 3539327) (lf 12684992653))) (node (node (lf 84122371432581) (lf 11658900734477227950124) (lf 17248887001) (lf 84122371432581)) (node (lf 14429659287) (lf 7047094341) (lf 3178789) (lf 14429659287)) (node (lf 29140078370853) (lf 972894631594852500) (lf 3359063) (lf 29140078370853)) (node (lf 16040583343) (lf 14967038159) (lf 123157382692916) (lf 16040583343))) (node (node (lf 6493974569610265067656) (lf 16980091053) (lf 1711436586065690684) (lf 6493974569610265067656)) (node (lf 119307280507029) (lf 7315529805) (lf 3326251) (lf 119307280507029)) (node (lf 3691307015) (lf 14564384981) (lf 3440993) (lf 3691307015)) (node (lf 3691421747) (lf 15906709701) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 13221666949) (lf 103366241058964) (lf 200118431744044) (lf 13221666949)) (node (lf 99516071190675) (lf 1441187619047702560) (lf 3162371) (lf 99516071190675)) (node (lf 999903581619536014) (lf 6510223437) (lf 3309887) (lf 999903581619536014)) (node (lf 1532079) (lf 68725718556749) (lf 3219847) (lf 1532079))) (node (node (lf 1677795335) (lf 94905178124558541550665754) (lf 2056439) (lf 1677795335)) (node (lf 30238247673863) (lf 116561924366468) (lf 3211543) (lf 30238247673863)) (node (lf 15101075617) (lf 14295916691) (lf 3195211) (lf 15101075617)) (node (lf 3288719399) (lf 53332690001999) (lf 1179664) (lf 3288719399))) (node (node (lf 756683911430455428) (lf 12685107381) (lf 16510681304) (lf 756683911430455428)) (node (lf 12282159251) (lf 1477224662940811272) (lf 3309863) (lf 12282159251)) (node (lf 99517413531813) (lf 52232641372183) (lf 3490135) (lf 99517413531813)) (node (lf 35737416622097) (lf 53332689952801) (lf 1490998) (lf 35737416622097))) (node (node (lf 1812111379) (lf 35738356211759) (lf 1153060609606910172) (lf 1812111379)) (node (lf 7969714099905612644488) (lf 15906480325) (lf 3391797) (lf 7969714099905612644488)) (node (lf 100617059360903) (lf 14564384921) (lf 3359079) (lf 100617059360903)) (node (lf 3691405331) (lf 129757943185604) (lf 3691405331) (lf 3691405331))))) (node (node (node (node (lf 9798992004) (lf 12282388627) (lf 7449944103) (lf 9798992004)) (node (lf 7748434236364146507923) (lf 11732417495893935570990) (lf 7449862207) (lf 7748434236364146507923)) (node (lf 155037179535378) (lf 6375989319) (lf 3359031) (lf 155037179535378)) (node (lf 10920940888539839889416) (lf 1008925627905638552) (lf 3539303) (lf 10920940888539839889416))) (node (node (lf 2617434119) (lf 1396149973036613654) (lf 138554371571884) (lf 2617434119)) (node (lf 14295441557) (lf 1153027620231151792) (lf 3260675) (lf 14295441557)) (node (lf 53330676293649) (lf 123709085573265) (lf 3522881) (lf 53330676293649)) (node (lf 4094009381) (lf 16980353243) (lf 3506557) (lf 4094009381))) (node (node (lf 22541666230281) (lf 68723839311931) (lf 2056371) (lf 22541666230281)) (node (lf 10256632912558071889926) (lf 581639) (lf 3424537) (lf 10256632912558071889926)) (node (lf 15100813457) (lf 1531274456545771588) (lf 3178833) (lf 15100813457)) (node (lf 11879702695) (lf 12913153249393756520526) (lf 1245208) (lf 11879702695))) (node (node (lf 9731956871) (lf 139101174472885) (lf 8389615675) (lf 9731956871)) (node (lf 14429905047) (lf 181425459019852) (lf 3506473) (lf 14429905047)) (node (lf 12148056197) (lf 119311441649815) (lf 3277149) (lf 12148056197)) (node (lf 106114751783081) (lf 1585320401323032608) (lf 1736788) (lf 106114751783081)))) (node (node (node (lf 4630585349) (lf 1387141674136125460) (lf 1612349146718289958) (lf 4630585349)) (node (lf 46732801122323) (lf 12953575607) (lf 210014103650366) (lf 46732801122323)) (node (lf 990879889287708812) (lf 14027448463) (lf 3506487) (lf 990879889287708812)) (node (lf 792726454291169416) (lf 1810525) (lf 3342701) (lf 792726454291169416))) (node (node (lf 11208302727) (lf 1107989974220161190) (lf 1007715) (lf 11208302727)) (node (lf 14295408773) (lf 1153027620096835744) (lf 3416479) (lf 14295408773)) (node (lf 1581217) (lf 1728595) (lf 3375433) (lf 1581217)) (node (lf 15906250925) (lf 139103053717709) (lf 3408255) (lf 15906250925))) (node (node (lf 84122371432583) (lf 68723839311917) (lf 2023639) (lf 84122371432583)) (node (lf 118207768879251) (lf 5436399685) (lf 3162395) (lf 118207768879251)) (node (lf 123708011454617) (lf 119311307415701) (lf 3473749) (lf 123708011454617)) (node (lf 12819226791) (lf 15101321431) (lf 123156577386536) (lf 12819226791))) (node (node (lf 11745222791) (lf 12685058221) (lf 16980598971) (lf 11745222791)) (node (lf 1261021641035644936) (lf 14631420108) (lf 3244331) (lf 1261021641035644936)) (node (lf 3691323431) (lf 9076770979996205891734) (lf 3318163) (lf 3691323431)) (node (lf 106114751766673) (lf 8302034753247350751392) (lf 2064508) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 103366241173652) (lf 860201) (lf 11074084997)) (node (lf 46732801122309) (lf 1581121) (lf 141304224555201) (lf 46732801122309)) (node (lf 855771900466610318) (lf 1712209) (lf 3178813) (lf 855771900466610318)) (node (lf 1044931881915941000) (lf 53332555767885) (lf 3252619) (lf 1044931881915941000))) (node (node (lf 13356032135) (lf 9076653868811560468630) (lf 811059) (lf 13356032135)) (node (lf 1237015) (lf 1459212463857246212) (lf 3547567) (lf 1237015)) (node (lf 15100813465) (lf 6107619411) (lf 3490121) (lf 15100813465)) (node (lf 15906349229) (lf 1826911) (lf 92368640737296) (lf 15906349229))) (node (node (lf 92918464454789) (lf 106115557187765) (lf 140753999036632) (lf 92918464454789)) (node (lf 100615582834823) (lf 5436383241) (lf 3227941) (lf 100615582834823)) (node (lf 29139809902597) (lf 990909030104334484) (lf 3408215) (lf 29139809902597)) (node (lf 8781505959783715618958) (lf 1008928926708973774) (lf 1474612) (lf 8781505959783715618958))) (node (node (lf 7674566190327676371080) (lf 1564735) (lf 1711436586065559612) (lf 7674566190327676371080)) (node (lf 119307817394325) (lf 6241755205) (lf 3178801) (lf 119307817394325)) (node (lf 10846928735012546469894) (lf 119311441764505) (lf 3490145) (lf 10846928735012546469894)) (node (lf 3959857203) (lf 15906709669) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 7231862348606289805445) (lf 1499191) (lf 16980484301) (lf 7231862348606289805445)) (node (lf 12147925139) (lf 1441187619047604256) (lf 3187075) (lf 12147925139)) (node (lf 1318945) (lf 5436448785) (lf 3375425) (lf 1318945)) (node (lf 12483674284) (lf 12839492374438441861196) (lf 3375485) (lf 12483674284))) (node (node (lf 2751537159) (lf 12819341499) (lf 2023651) (lf 2751537159)) (node (lf 47830433718279) (lf 1630279) (lf 3277079) (lf 47830433718279)) (node (lf 10805780625) (lf 14698602707) (lf 3244363) (lf 10805780625)) (node (lf 4228259887) (lf 6510338135) (lf 92369177608216) (lf 4228259887))) (node (node (lf 9731940485) (lf 139100906021045) (lf 17181769944) (lf 9731940485)) (node (lf 14429642899) (lf 1477237857080344584) (lf 3375401) (lf 14429642899)) (node (lf 11611218085) (lf 1540282755446358086) (lf 3539287) (lf 11611218085)) (node (lf 35737416605737) (lf 1585320401457348688) (lf 138550679928886) (lf 35737416605737))) (node (node (lf 1812127763) (lf 4362592311) (lf 1153060609606910140) (lf 1812127763)) (node (lf 972865490711134356) (lf 8707854109071898083468) (lf 3424565) (lf 972865490711134356)) (node (lf 95668787273862) (lf 15101272277) (lf 3408231) (lf 95668787273862)) (node (lf 12282405043) (lf 129757943185572) (lf 12282405043) (lf 12282405043))))) (node (node (node (node (lf 1089541) (lf 1482805) (lf 7449894951) (lf 1089541)) (node (lf 1220629) (lf 106115691405495) (lf 210014909087838) (lf 1220629)) (node (lf 1269907) (lf 7449731143) (lf 3408183) (lf 1269907)) (node (lf 10920940892388331929608) (lf 6376104027) (lf 3178861) (lf 10920940892388331929608))) (node (node (lf 4764917767) (lf 11437260579116744491030) (lf 1957999) (lf 4764917767)) (node (lf 99516071190661) (lf 1153027620231151776) (lf 3293443) (lf 99516071190661)) (node (lf 1297089471455625232) (lf 123709085556881) (lf 3547567) (lf 1297089471455625232)) (node (lf 7315234853) (lf 139103322218709) (lf 3539325) (lf 7315234853))) (node (node (lf 1677860873) (lf 68723570860085) (lf 1859795) (lf 1677860873)) (node (lf 10256777027746147745798) (lf 5839118407) (lf 3473689) (lf 10256777027746147745798)) (node (lf 15101075617) (lf 1531274456545771540) (lf 3375445) (lf 15101075617)) (node (lf 12819243183) (lf 123710025195735) (lf 98967321215016) (lf 12819243183))) (node (node (lf 96216999387271) (lf 12953559213) (lf 1007707) (lf 96216999387271)) (node (lf 1253401) (lf 1695949) (lf 3522857) (lf 1253401)) (node (lf 1368103) (lf 9076798002144061571270) (lf 3342685) (lf 1368103)) (node (lf 106114751783057) (lf 141302345490649) (lf 1753174) (lf 106114751783057)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 1612345847780524070) (lf 2483200005)) (node (lf 29138736029701) (lf 12953575599) (lf 1720442135247568958) (lf 29138736029701)) (node (lf 990895282853200020) (lf 14966972615) (lf 3522871) (lf 990895282853200020)) (node (lf 1044931881915957412) (lf 53332555817045) (lf 3285391) (lf 1044931881915957412))) (node (node (lf 13355786375) (lf 1107989974220161174) (lf 1007699) (lf 13355786375)) (node (lf 14295670933) (lf 1613893) (lf 3449251) (lf 14295670933)) (node (lf 1843361) (lf 5839167571) (lf 3408201) (lf 1843361)) (node (lf 12684992677) (lf 14832804045) (lf 3441023) (lf 12684992677))) (node (node (lf 92918464454791) (lf 68723570810925) (lf 2023607) (lf 92918464454791)) (node (lf 10268893319) (lf 4765294601) (lf 3195163) (lf 10268893319)) (node (lf 123708011454609) (lf 990910679573217476) (lf 3490133) (lf 123708011454609)) (node (lf 11745419407) (lf 15101321423) (lf 1376296) (lf 11745419407))) (node (node (lf 26940249612297) (lf 139100905971885) (lf 2072701) (lf 26940249612297)) (node (lf 1261025489527685128) (lf 5436448837) (lf 3260715) (lf 1261025489527685128)) (node (lf 2751782919) (lf 9076798002144061472918) (lf 3375457) (lf 2751782919)) (node (lf 106114751733905) (lf 9445746397716005191840) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 13221568645) (lf 99517749035156) (lf 1908905) (lf 13221568645)) (node (lf 10182981044251920580612) (lf 35738356260897) (lf 17248821441) (lf 10182981044251920580612)) (node (lf 999887088542466190) (lf 6510223439) (lf 3277117) (lf 999887088542466190)) (node (lf 163831125229612) (lf 68725987057749) (lf 3449251) (lf 163831125229612))) (node (node (lf 1122313) (lf 4228358203) (lf 679987) (lf 1122313)) (node (lf 30238247673875) (lf 14295867589) (lf 3383707) (lf 30238247673875)) (node (lf 12953329809) (lf 5839151123) (lf 3539273) (lf 12953329809)) (node (lf 8707709976289488437388) (lf 53332690034775) (lf 100065222246416) (lf 8707709976289488437388))) (node (node (lf 92919001325701) (lf 12953559227) (lf 17181884648) (lf 92919001325701)) (node (lf 118207768879239) (lf 7046995977) (lf 3309861) (lf 118207768879239)) (node (lf 1315075283132653572) (lf 990910679573102740) (lf 3424599) (lf 1315075283132653572)) (node (lf 1450033) (lf 1843297) (lf 105565330604086) (lf 1450033))) (node (node (lf 7674638256168252850316) (lf 35738356244535) (lf 141304224768237) (lf 7674638256168252850316)) (node (lf 119307280490633) (lf 7315497029) (lf 3211569) (lf 119307280490633)) (node (lf 100617059377319) (lf 15101272279) (lf 3514795) (lf 100617059377319)) (node (lf 3557187603) (lf 15637979301) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1105927) (lf 1396149973036711974) (lf 16980484269) (lf 1105927)) (node (lf 14295408787) (lf 1441187618913386528) (lf 3195139) (lf 14295408787)) (node (lf 35736342700049) (lf 53331750395921) (lf 3408193) (lf 35736342700049)) (node (lf 1417261) (lf 12839492372788973043788) (lf 3391869) (lf 1417261))) (node (node (lf 22541666164741) (lf 9224227824150620029082) (lf 2023635) (lf 22541666164741)) (node (lf 47832447000599) (lf 5839118407) (lf 3326231) (lf 47832447000599)) (node (lf 12953329817) (lf 14430134419) (lf 3260747) (lf 12953329817)) (node (lf 7449485359) (lf 6510338127) (lf 98966247473176) (lf 7449485359))) (node (node (lf 11611021453) (lf 16980091067) (lf 2056315) (lf 11611021453)) (node (lf 118209782145171) (lf 1477237857751449608) (lf 3408169) (lf 118209782145171)) (node (lf 12148088997) (lf 1540282755446358038) (lf 3391835) (lf 12148088997)) (node (lf 35737416572945) (lf 12986944728738600452128) (lf 123158187999296) (lf 35737416572945))) (node (node (lf 5570224147) (lf 4362592303) (lf 1153060609606779068) (lf 5570224147)) (node (lf 972861642219094152) (lf 1695823) (lf 3473717) (lf 972861642219094152)) (node (lf 100067236438150) (lf 123709622493337) (lf 3424615) (lf 100067236438150)) (node (lf 12550840499) (lf 127558517031076) (lf 12550840499) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd722f7c2c106b9 0x8ca2f8c2c70776 0x15ca115c22b0882 0x17ce26282338b2e) (w 0xe5c07585f587c2 0x7f411745f78126 0x17ee230848a8bf3 0x122a2fec32f06bd)) (q (w 0x154c1b145ff885e 0x3bc300c4c1096e 0x7cc049820c8c07 0x181e2d585528c0b) (w 0x143420784350445 0x156c25884b30b02 0x10540b683630ab2 0x16ac28244b18582))) (q (q (w 0x167a305c4c10c13 0x183e2b8860d8b42 0x65c1418169043d 0x128c26984ed02ae) (w 0x424d84a1093a 0x184e05f80ea8c23 0x88230ac6070981 0x16bc286848b0862)) (q (w 0x155c2ad84af0966 0x186621b835e8c2f 0x16a230dc32f068d 0x10fc1b7461d8b56) (w 0x4d4080436986d2 0xa24147819c86df 0x188609981008c3f 0x188e2a985ab0a8d)))) (q (q (q (w 0x14ea312c5a10a3d 0x16ac2b7453b8b36 0xf8c314c5a90c4f 0x18b62cb84fc8c57) (w 0x18be2c085910ab1 0x1522318c60909f1 0x18d62b886338b42 0x154a2e5c4170b95)) (q (w 0x18de1ae86278c4e 0x13ea2bac5770ae9 0x165c2a546398c4a 0x18f621784868c77) (w 0x122a31fc4b30b61 0x16ac28e464184fa 0x133e2cd84ce8c87 0x1472062c4bb0189))) (q (q (w 0x110410a44bb8c12 0x191e0f4819c8c8b 0x83a324c129022d 0x15b42a0464b83e6) (w 0x19360cb82e509e2 0x1162327c44d08b1 0x80410a4651889e 0x1956132847e8ca7)) (q (w 0xe3432bc24108fd 0x65c25584f28cb3 0x196e2ff835c89e7 0x11fa32ec1790455) (w 0x11b40ce465f84e2 0x198e1d883508cc3 0x67225fc4ab097d 0x168427d46658356))))) (q (q (q (q (w 0x153c2bb85008ccf 0x7cc1a4820f0cd3 0x19b613882148cd7 0x16a2337c1770455) (w 0x15dc2a746438c86 0x19ce1e683688ce3 0x122a2bdc5ab0af5 0x112c11845ab88ce)) (q (w 0x10dc1a44675887e 0x13c627881968cef 0x11fa32fc3ab0cbd 0x28c08146798876) (w 0x7f4336467b827e 0x4fc13582ac8cdb 0x19fe25d829a8cfb 0x11d4316c62d0b45))) (q (q (w 0x87c304859c8d03 0x1a0e230827d08ea 0x87a342c27d043d 0x167a33fc27d0cfe) (w 0x40a312c29b0c4a 0x165c29046878142 0xbec212468989c2 0x16bc2ad865a8d17)) (q (w 0x142428684af0966 0x196e13e83bd043e 0x16bc346c5970aad 0x10dc320835d0d1f) (w 0x196e1de865b0862 0x14c2348c12b0235 0xb7c2b985318b2e 0x1422349c3e30ae7)))) (q (q (q (w 0x87c284c5af0b2e 0x165425046958916 0x1a6600084ed0d2f 0xfec1ff81b10849) (w 0xfee137819c8363 0xfea34dc59709c1 0x1a5c29e425d84ba 0x11d21fdc2e50002)) (q (w 0x1a5e1f2860f8c1e 0x1a7625b85050445 0x14ba34fc3bd06b9 0xe2a350c5490b42) (w 0x87a1c5c10b074a 0x9cc0ce46a383e6 0x640db425f84be 0x1a96314848a8033))) (q (q (w 0x672254c4ab0951 0x85c10a8291035e 0x8ba0d7c1fd0bf2 0x181c2ce44ab851a) (w 0x1aa62bb855a8d4f 0x27432946ab8a1a 0x1ab6101819c8ca7 0x17ea357c0ab0cd9)) (q (w 0x16bc1f08475052e 0x12dc257856f0b3a 0xcbc1ae85530aae 0x1a8a2a9c39708c2) (w 0x118423a455784fa 0x18de31b83e08d63 0x152c25785a308e1 0xcbc1ae46b3868e)))))) (q (q (q (q (q (w 0x189631284748d6b 0x83431cc6390535 0x183e30783e08d6f 0x88a35cc62707c1) (w 0x15dc29a46bb8d56 0x12d426544e589ca 0x14d6133861e8997 0x1af609682ad0556)) (q (w 0xd2c31dc63b0b45 0xffc20c82af08e2 0x10bc1a346bf87fa 0x12cc2d1854f08ea) (w 0x12ce27e8501095e 0x227ec12d054d 0xd1a250c4a30942 0x10dc251c4af0a96))) (q (q (w 0x12cc23a820d0b46 0xd1c311869e895f 0x714152454b865e 0x17d407842a5839a) (w 0x17d608481188a9f 0x1b06049824b095d 0x106a361c2f708e1 0x14e424e86c58b0e)) (q (w 0x21c1a546c785ca 0x1b2e0fe82128d93 0x139a119c23309c1 0x12d428744e1896a) (w 0x143e084811089cf 0x140a325c0930c95 0x1a640cb44b5896a 0x1a6620c84708a07)))) (q (q (q (w 0x832366c1630d95 0x24c259c4310966 0x65a360c6c10496 0x10d410f44ed89da) (w 0x1b4602582dc8d9f 0x67229ec53d05c9 0x96c0ce425584aa 0x10bc23a46d384da)) (q (w 0x12b42a4859f068a 0x13ec2d084c28a93 0x1b5e049820e8dab 0x14ca36cc49308ad) (w 0x1b6e26385338b22 0x190236ec6a10691 0x14142d486850862 0x17cc1f244b7896e))) (q (q (w 0xff22d4c0f10a0b 0x10c424546df883e 0x1b8e31984c28dc3 0x126e24e849b0001) (w 0x138a24ec49908ad 0x1b9626384e38b22 0x184c373c61506c1 0x121a374c32f017e)) (q (w 0xd8231fc55b0c7e 0xef42a946bb8d76 0xd1c37180ea8aa7 0x1bb605d80ee8dd7) (w 0xa12377c1370545 0x24c2a545198a32 0x13162cb84c48de3 0xcbc34f46f38a42))))) (q (q (q (q (w 0x1bde0f982228deb 0x3ba37cc43706c1 0x9f431246fb8096 0x23c078462588c2) (w 0x1bfe02f80768dfb 0x167c106843108e9 0x1332256c4ad09f6 0x189c1f144cd8b32)) (q (w 0x1b6c07744fb86c6 0x1b6e15c83568b3f 0x212380c04b01e1 0x1c0e04f8085820e) (w 0x116a382c38108b5 0x4a407e470786f6 0x18e631c820a8e13 0x15a2313c62707b9))) (q (q (w 0xa7a29dc2e50a76 0x1aac1b0456983be 0x952113c2270d57 0x59410b425584c2) (w 0x1c36318820c8e17 0xfb2387c38308b5 0xce41a947118616 0x1c5602581868e27)) (q (w 0x1c5e205842d091d 0xaac15381e704a9 0x11f41fa82128e33 0x116421d84410e37) (w 0xddc327471d88ba 0x11140d582128c9f 0x11620d5c1ad08fa 0x1a84170471f86fa)))) (q (q (q (w 0x193e24b864e8e43 0x1c8e19e83c706cd 0x1c962fe8623068d 0x99e12b82670339) (w 0x1c9e214842b0c99 0x5f2394c433081d 0x112c33a822f039a 0x186c31183608e57)) (q (w 0x116a311c32f0582 0x160c207472d889e 0x156e2ad84350aee 0xaac156828b04cd) (w 0xd842ad82268b07 0x156e2c88580844f 0x3f21fbc3f706a5 0x86a2c0c1010026))) (q (q (w 0x71415545918146 0x98412a861f0e5f 0xab40f6861e8e63 0x1a40ea4733854e) (w 0x1cc430f81e70e6b 0x986399826104aa 0xd82398c4450429 0xeac23f47378e52)) (q (w 0x1cee143819c8e73 0x86a11fc109047d 0x179a009c013002a 0x71c332473d8582) (w 0x85410d81ff0ccb 0x1124109473f855a 0x1d0e22482168e83 0xb82254c4a90001))))))) (q (q (q (q (q (q (w 0x1cbc11647458092 0x734118472f8516 0x12323a3c1fd0bf2 0x1b7416e47498c86) (w 0x1d360ef85ba8e97 0x46a292c5270a49 0x73e149822b039e 0x6ba293c1c50455)) (q (w 0x125c32841af8e8e 0x4ec30f82aa8e8f 0x15fe2cb857e8e9f 0x165e13482590339) (w 0x149e14585270555 0x1222392c32f0e49 0x1cfc153475188c2 0x113c2fc473f84ca))) (q (q (w 0x1d4e22784568bf3 0x1cca0d5c26f0355 0x10fc395426f826e 0x98609b82608e57) (w 0x2253c4a70001 0x1294000449f893e 0x129627481968003 0x65a274c4eb032d)) (q (w 0x144411d419789de 0x8ee289823a89d7 0xb92277c53905c9 0x150417245118a7e) (w 0xb962a182e48a27 0x10e21c4c55f0711 0x168427544398b26 0xe262d0838889d7)))) (q (q (q (w 0x132221cc5a10871 0x166425244c98aee 0x13be2cc84ee894b 0x13a224fc59b093d) (w 0x165426a44e98b36 0x13662ca84d889ab 0x65a000c58f0001 0x163c28841978b1e)) (q (w 0x14ae2b6852a8a23 0x129a29cc56d0ad5 0x15b428944a78ada 0x7dc0fa85028a27) (w 0x14fe108820d02aa 0x16cc2a0c4e70441 0xcdc16184a08a87 0x122afc35f06c6))) (q (q (w 0x185c2fe456b8676 0x79c0f6873a8adb 0xaaa2bbc2ad054e 0x15dc2cb81e70516) (w 0xccc19883fa8b1f 0x3c4371834a8b27 0x18cc33b820c8b2b 0x6b433045998cce)) (q (w 0x12ba0d6c48308fe 0x79c0ce44af8966 0x2dc25041ed83da 0x166e1dc85aa8967) (w 0xe2a03ec07d0209 0xe2e23583d1067a 0x12f22d0c38f05c9 0x12f606480018002))))) (q (q (q (q (w 0xee42cd862907c1 0x7ec11045ab871e 0x12aa33bc0b70cc3 0xee41f044ab81ca) (w 0x65c28b4733871e 0x5b4207419784a6 0x12ce05d84b284a7 0x11d228bc39707c9)) (q (w 0x6fc244473b88ca 0x129427a4755837a 0x15120f1c1e309eb 0xa4c39a454589de) (w 0x12fe25f82e48e6b 0x1cea3abc435081d 0x2440784759848a 0xc24205475b807e))) (q (q (w 0x11a42454305860a 0xb7a3afc2790ebb 0xc0c24347618096 0xa6a3b1c3bf07c6) (w 0xc5c16f476584f2 0x1bb601c86ec8ecf 0xd1a3b4c00f0309 0x61a03fc08b00fe)) (q (w 0x10b43b1476b89c6 0xaf41da83688edb 0x1dc623484888edf 0x13c23b2c2450ec9) (w 0x61a3b9c1d903ba 0xf92344c29d0d12 0x5bc20745738ae6 0x1d7e3af864c8eeb)))) (q (q (q (w 0x1dde26285210535 0x12023a4c7490539 0x5b40c2477988da 0x1df614184f08ef7) (w 0x6123bfc05d00ed 0x118430746e58dca 0x1e0e27385848f03 0x1e161df83b90a25)) (q (w 0x1e1e1df83b90a79 0x1e2619c837306a1 0x9523c5c5b30919 0x9bc130871903a6) (w 0x17cc1f141d3826e 0x1c660e985ba84c3 0x1e3628e86090441 0x1782119c233030d))) (q (q (w 0x18a4243478f83be 0x1184243479187c2 0x1e5615e83668f27 0x87a182c30507c5) (w 0x88a3cbc27b02e2 0x13b425384b302e6 0xc04205479989e2 0x11ca180c3050606)) (q (w 0xdec22c43038496 0x124422c4305889a 0x1e761c1844f0f37 0xb2a3cfc0d901f9) (w 0x106420147a1805e 0x8c401680fe8f47 0x1e96217835e81ff 0x40a3d3c42f0c1d)))))) (q (q (q (q (q (w 0x124c22c47a980a6 0x1eb630385ee8f57 0x1ebe06c867506d9 0xdb41b5830f0595) (w 0x4023d8c44d067e 0x1ece0268131019e 0x1ed607e802b0205 0x86a394c7290bdd)) (q (w 0xfe41aa47b782c6 0x854222844b0902 0xfd61fa847c86ab 0xf7421682d3081d) (w 0x15242ad856f08ea 0x15542ac86070c1a 0xb041cb832f0bde 0x28402980f885a7))) (q (q (w 0x1526070800487f3 0x2c438547b981b6 0x1eee19c836c8163 0x1af204ec09d0009) (w 0xf8212bc25703da 0x2f425446a58d4a 0xb942af87bd8172 0x18bc207455f8a7a)) (q (w 0x95e12b826e8f7f 0xa8a385c0ab0e15 0x163a3e0c13703da 0x9b4366414f829e) (w 0x276055809c84db 0x832055c0bf06c1 0x6c1a8458f83e6 0x15c34346cd869e)))) (q (q (q (w 0x1f0e135847e8d0f 0x185a3e2c4170321 0xfba3e3c3bd04fa 0x19a410647c9826a) (w 0x1f2e0af821a8cd3 0x3f21e5c3cb0e21 0x15042ae47118266 0x197e248865e8a83)) (q (w 0xa9a3e6c41708b9 0xc3c1b647cf8266 0x53407e430f86d6 0xdcc1b547d18706) (w 0x124439c47d3889a 0x4c402c80f88e73 0x92c3c6829a8fab 0x1f660ef829c8faf))) (q (q (w 0x11723edc4610c81 0xdaa3eec383092e 0xdcc019c3670066 0x1c1a1b3c44d0672) (w 0x113422d4707889a 0x1f8609783ee8fbf 0x196a3f1c4e70d09 0xef43ed465b82da)) (q (w 0x198e05286628fcb 0xd421bac33906ea 0x19a41a447e78676 0x7cc13e82208cd3) (w 0x10923f5c0bf0fd3 0x139c3c54425836a 0x1fb6315848c8f17 0xdaa3f7c6e301d9))))) (q (q (q (q (w 0x3fa3f8c33d07a2 0x50407e40ff81aa 0xb401787ae8fe7 0x29407e47af88a2) (w 0x1fde01b836e8feb 0x1fe611781f10419 0x1fee0af809b042d 0xa6a1a6c34d07fd)) (q (w 0x186411147fd8496 0x1a0c1ec86948fff 0x19fe13e84610cfe 0x1a0e0af81ff0425) (w 0xb92323c1e50c8d 0x1932400c2f9070e 0x5d2401c2810506 0x5d6205840f0382))) (q (q (w 0x1de60ce825f0ef1 0x201604680950951 0x179211ec23d0339 0x1cfa403c0930762) (w 0x93c23a473f8926 0x110c135847c9013 0x1fce1c187f29017 0xd7a3bbc77701d5)) (q (w 0x114078463d8c7a 0x1ebe3d78100901b 0x115a407c4910609 0x14242444811882e) (w 0x116a409c27d0a13 0x11341bd8815882e 0xbee17d82ba902f 0x121a35fc0870d7d)))) (q (q (q (w 0x3e240cc461077a 0xc841f2481b8252 0x35402880f8903b 0x208620b87dc903f) (w 0x2042411c38308b9 0xbc41cf4825889e 0x8fe101823e873f 0x209e23085a708e9)) (q (w 0x40a414c397095d 0x75c33e482b80ae 0x1f4e19c87d2905b 0x53a001c0030f61) (w 0xb9c194414f892a 0x8043fd43298656 0x20142d083448657 0xc6c18b803d0b26))) (q (q (w 0xf604a82d905ba 0xb661c7839505c9 0x121c0d482370e4d 0xe242d884710bf6) (w 0x17f42aa86a90c1a 0x1ee19780c100f6 0x17ec0d482370ef9 0x1aa430685b108e2)) (q (w 0x30c25385ef0aaa 0x168625286c48713 0x17ec0d482370506 0x1aa430685b108e2) (w 0x1ec1c485fd0aaa 0xd1c15882b3065e 0x1eb42ce854708ea 0x1eb42a3407b865e)))))))) (q (q (q (q (q (q (q (w 0x1ee197807b068a 0x6121c4c7210689 0x88a362c16f0072 0x2fc392472182da) (w 0x182430387fe8efb 0x3b430a80aa8f63 0x1fee05f804b0582 0xb0419b80b906c1)) (q (w 0x3ac30a85fc866f 0x1ffe05f86228c2b 0x8e611b8239043d 0x102a367c6cf0819) (w 0x5e40c8440b8582 0xb041b0482f80a2 0x3040fd82229063 0xe6c361834483f7))) (q (q (w 0x562361c60d0c66 0x29c3d441598342 0x33404d80fc8f53 0x7cc125867e9067) (w 0x7cc3c682988cff 0x6cc11e478d84fa 0x1924086810f03a2 0x94063410d8232)) (q (w 0xda2063c221043e 0x45a08cc02b005e 0xf0c32641178272 0xbc41f041398782) (w 0xc5c32641b387c6 0x1440bc819283a3 0x17141c085e48327 0xe7c2888564847b)))) (q (q (q (w 0x55c25384d6873f 0x20de1bb879a906b 0x185241cc0510201 0x1424351483b817e) (w 0x14260b8842b0506 0x20d241ec2cb06d1 0x3e105820d001e 0x1ab2062c49f0189)) (q (w 0x113c115822f02ee 0x20d615883fa893f 0x20fe0f980bf0441 0x1ee23083bd00f5) (w 0x3b2420c16d0d45 0x132c07648438126 0x1ec605f87b0908b 0x3e2423c0bf06c5))) (q (q (w 0x1f1c1b148498142 0x19d41b5484b877a 0x90c12484f28ceb 0x18742ff85ee909b) (w 0x2014400484f8c0e 0x11cc35881730852 0x1a8c2448641041a 0x182430e86670c1a)) (q (w 0x7cc14c851d0a3e 0x2006125846104fa 0x1e1a428c3970d81 0xb0439448538942) (w 0xb2406187368e53 0x2156091829c8e6f 0x215e231839308e1 0x15ec3abc757043d))))) (q (q (q (q (w 0x12c0c4485989ce 0xdb43d080fa90b7 0x31604680c490bb 0x62e016818b02f9) (w 0x1ca6303857b0e51 0xa7a01ac0350595 0x150c24642098412 0x2fc13e87c70c32)) (q (w 0x102434a485f877a 0xef43e3884b0c32 0x217e05f827d10be 0x102a430c1510421) (w 0x1a342bf85ef0866 0x20661de88190b5e 0x150a431c0930b31 0x1f6c2a1c6170c32))) (q (q (w 0x40230bc27d017e 0xc41654865809a 0x219e25984ec8063 0x3aa423c3bd108d) (w 0x7e410f4869816e 0xefc214848690d7 0xc8e2a2832290db 0xcec10280db0e05)) (q (w 0x2e404580ec8a8b 0xf041e1853c8e07 0xbd41f2486f8942 0x1dc2438c31b05c2) (w 0x1fc25e477184f2 0x12f602582e080ff 0x21ce276816b0941 0xe723fec1230ff9)))) (q (q (q (w 0xf92288c5110aca 0x9e42784565872a 0xcbc361487584fe 0x1b6e05686da90ef) (w 0x94243cc42d0819 0x1ca2128c4a50a2a 0x15c424451582da 0x21ee06184a09093)) (q (w 0x82a39bc1730e6d 0x12d414c86a30306 0x31a0c1c52509ce 0x81404240018002) (w 0xd0c16a83dc818f 0x4fc3fa42d5807a 0x1f6609287d88feb 0x21f601c80bd01d9))) (q (q (w 0x1e4a43fc2c906c1 0xc1e1e1835d060e 0x11ca440c45f090d 0x9f4244488388ca) (w 0x6140ac8186910b 0xd8416780ec82b3 0x4560848114859f 0xb3e19782cf0691)) (q (w 0xf0c230887705c9 0x28c33648878782 0x220e12288829113 0x125613284950559) (w 0x222e143828b0339 0x243b4488d845e 0x1da626b81588013 0x223e0a982490421)))))) (q (q (q (q (q (w 0xa9a062c0950189 0xa043ae4891851a 0x7cc0a986108ebb 0x11a411b848a9127) (w 0x158415f84ee912b 0x175a2b0c2f5073a 0xe4c29e489784d6 0x202c20048998736)) (q (w 0x202e12482988803 0x226e15385270b2d 0x5b442084850821 0xe1e1c3839c890b) (w 0x106a330c0c10cc1 0x4ec2e141a98352 0x384115489d8266 0x228613d84f0913f))) (q (q (w 0xaaa451c12d0bc1 0x9c43e548a58c8e 0x24c2e047cb810e 0x7602e801c914f) (w 0xa62011c02306c1 0x22a6105800f0342 0x22ae121824909e1 0x170e2e180930ba5)) (q (w 0x22b62e280930ba9 0x1b2a43fc0c310fd 0x1a403948af82be 0x197606a865c9163) (w 0x672459c0a10009 0x44c087805f0212 0xa440ce410984be 0xbd41a4410f8526)))) (q (q (q (w 0x56c36542918a22 0x436083810c82b7 0x1b2e13287310ca9 0x187a086c0cb0219) (w 0x1f3c15688b583d2 0x964323874e8f9f 0xacc41a464784d2 0x22c04884a88e9f)) (q (w 0x206e043881a906b 0x67245bc1a70415 0xa9a2fac10f0bea 0x128444c45978b2e) (w 0xd241a2808d012a 0x146627485189173 0x1245dc7270919 0x6940ab48399072))) (q (q (w 0x113c06881ae917b 0x18be3178830917f 0xd041ac83851029 0xe143d548c1889e) (w 0x43c369815a9187 0x1b4c0bb822d0526 0x1754457844f03fa 0x22be248838482b7)) (q (w 0x1b7a40fc129103d 0x1b8c30948c582ba 0x2072371c32f0692 0x1efc055481d824a) (w 0xef43e385fc8f7f 0x132435482ce918f 0x2326283850d0c66 0x6722c8c2710b21))))) (q (q (q (q (w 0x1b7c0ce48cb883e 0x71412e86830e82 0x1ea12ec191032a 0x144002407b872e) (w 0x1b4c10d468380ae 0x6540c881c50146 0x105c0af832b0d06 0x1a0e1c1879a8657)) (q (w 0x86c3a1847907f9 0x9760af825c88f3 0x1a2a3cdc8450ab9 0x86c1ff83fd036a) (w 0x6d60af84170e86 0xffc1fe801b05f5 0x64401b80ec8037 0x132c2ad840f02ce))) (q (q (w 0x2fc055855d0ab2 0xcbc2e282c10bb6 0x6c1f8808702be 0xd040af8417036a) (w 0x110400d82168323 0x12440c841b5887a 0x6d422d8457070a 0xd641a0841702be)) (q (w 0x56e2ea832b02b6 0x12440c8c3830f99 0xd2400587ee85f7 0x7060e084888657) (w 0x14420d8c2bb0361 0xb0405542bb8562 0x1f82055c5470c0e 0x1c5a288c4910756)))) (q (q (q (w 0x1564354855b0b62 0xb1c1e1842906ba 0x17a41c18458858f 0x6d422b468b889e) (w 0x187a38bc41702be 0x11f623e82a7083e 0x1ad2323c13b0c8e 0xf0c15f87db0d1e)) (q (w 0x1f3601d80ec8d1f 0x9f43028631107d 0xb92318c5c50bb6 0xabc3d147e18f7a) (w 0x92c30688630606 0x155425a88610f47 0x1fbe049824b0aba 0x20c230cc6190419))) (q (q (w 0xcbc110850d0d52 0x22a2422c27d03e6 0x1d3a430c525096a 0x169c45c86b10726) (w 0x30434788610aa2 0xcbc13e88450186 0x2012431c1f30496 0x156c354820d0e6e)) (q (w 0x142c2868667110e 0x9f4110856d0a0e 0xb3a2b6c1f30496 0x140430384c90ce2) (w 0x1cde30282cf89f2 0x1fbc41848878126 0xcbc05a84611153 0xe0c2e2815b082e))))))) (q (q (q (q (q (q (w 0x1245cc4170e5a 0xe0c06780cb0d0e 0x22a42e04687825e 0x2d420b832f0d0e) (w 0x56c23088b90ada 0x18ec1814687816a 0xff415784190692 0x130c076441987fe)) (q (w 0xfec008800b0b32 0x84415f82c303ee 0xe6c1c98361041a 0x24c36087ef059e) (w 0x92c20b832f0b8a 0x22b21fdc46102b6 0x22a60ad863b840e 0xfc444c84d902e9))) (q (q (w 0x1e8c20c83c30afa 0x17d439e815d06ba 0x8740c0832f06b2 0xfc60ad84610fde) (w 0xfc220cc10f093d 0x92c2578417039e 0x22a42e280bd02b6 0xfac1f3838307f6)) (q (w 0x20e20e7c4170e5a 0x1fcc0a080990142 0x56c12586310706 0x24c05f873687d7) (w 0x1a1c0e783ea87e3 0x1a9c2fe41cf8bda 0xfae1cb83bd0d62 0x9c2d180c50945)))) (q (q (q (w 0x92c19785530d62 0xdc2b94027872e 0x92c01383ea818b 0x73c14a8498804f) (w 0x9443085b2839f 0x19fc463827d0fca 0x92c257808d03e6 0x3e2013c027072e)) (q (w 0x4a41908125018a 0xb641a240c58b76 0x1e5c2cd84f30e9e 0x18cc2d882490486) (w 0x1554354886109ce 0xb1c06080c30aba 0xcbc13e884b0dea 0xb040ad81f30302))) (q (q (w 0xfee04c800487d7 0x7a424fc2670545 0x4cc251c4190cde 0x73c2f044d9851a) (w 0x19322bec4970ae7 0x17a22fac39b0726 0x44195457d8afa 0xa0c25284d302ae)) (q (w 0x2324167883f0c96 0x2fc4438247049e 0xa34251432b8bae 0x129603d85d68947) (w 0x1362313c6270bdd 0x13662b985c501a2 0x15f426c807b0bb5 0x128c2ed44d98bda))))) (q (q (q (q (w 0x1c9445180b5017e 0x17b40498397077a 0x73c0ad857309b2 0x18d41ee41cf8afa) (w 0x2fc2b644a3868e 0x15b60e7882489b3 0x6462e281cf0321 0x56c12583f10bb5)) (q (w 0x604197856d0656 0xcae0ad81910126 0x20ec2b382f5070d 0xa5c27986eb0dc6) (w 0x90c464883f04f6 0x177405f83f10492 0x24c19585e3104a 0x56c19783d70322))) (q (q (w 0x218c2ec4191839e 0x6040ad80270302 0x214426c85d8804f 0x15b40c8815b004e) (w 0x177c2b684a4804f 0x1772013c191004e 0x6442f5856d07d6 0x17a2013c0270bc6)) (q (w 0x9c20b85c50fba 0x9ee41285da8323 0x6460c881cf00f6 0x884120827509f9) (w 0x7cc05f88c907e2 0x9c0e788250bb6 0x17b40ad81910126 0x184400582dc804f)))) (q (q (q (w 0x92412184e70a66 0xd2433485510a9a 0xd1a0c8c1f30cd6 0x55a0e7c3490576) (w 0xaee106820f0492 0xd241a3856106c1 0x141c28686330d52 0xbd60f9832f0442)) (q (w 0x1232195c5410bf9 0x181c30e86f50812 0x15e42b784e70aae 0x155401180ec86c3) (w 0x1aea011c0bd0986 0x12960b983878592 0x229213bc2771141 0x1f3c13482590c3e))) (q (q (w 0x9f417a42598266 0x12d430242698782 0x17f419582970aba 0x2fc0f980931076) (w 0x8dc0d28250852f 0x9c24885e8846f 0xbd61c6838884a3 0x9421c4c0bf04d1)) (q (w 0xc8416f44d9877a 0x3e42dd80370582 0x176c06881290faa 0x156429984fd8b8a) (w 0xcbc1ac873d06ba 0x140ae882e8a83 0x3cc05080990832 0x176c20b872d09fa)))))) (q (q (q (q (q (w 0x156429982510b8a 0x20ba079c4d90bfa 0x105c10181930cca 0x1432e81790462) (w 0x150422780a10132 0x136412885c50bb6 0x9441f580f3016a 0x3ce01384930bc2)) (q (w 0x176c07384911181 0x56c26c80f3052e 0x124c2f040f3804e 0x3ce07980270327) (w 0x176a118c68b0b89 0x9460498231108a 0x16e418e82f50219 0x14402c8383000a))) (q (q (w 0x206c07e803700ae 0xb942e280870252 0x94405a80c3100a 0xf041e183b5065e) (w 0xef407982310bb6 0x1fa2086c15b0126 0x21fc061855d09ce 0x234197810d0e9e)) (q (w 0x8c42ed83c10786 0x56c04983bd01e6 0x3f41c185e8821b 0x2d42e280870252) (w 0x7cc086827d0656 0x24c07982310bb6 0xfac2a0425182b6 0x4340ad8093010e)))) (q (q (q (w 0x1d3c0c8410d84a2 0x30c060835b0323 0xcbc1e183c104d2 0x434013846f02b6) (w 0x123c203855684a3 0x119c27385b10872 0x6442ae85550d52 0x30416082c70d6a)) (q (w 0x176a0c8c32b0186 0x946079823104a2 0x188c2aa86330521 0xaea148c32f1062) (w 0x135c26d8175086a 0x14cc16e8041094e 0x151c2a684b50af6 0x2f43a783490aa2))) (q (q (w 0xcbc16082910172 0x434237815b0302 0x9441e083c3004e 0x11bc0ad82510712) (w 0x642013c027021a 0x8c42ed81f304fa 0x434079815b065e 0xa5c13d410d804e)) (q (w 0x3cc0ad8027021a 0xfac079827a804f 0x19641064027804e 0x3cc12c85e0821b) (w 0x10ec32341758b8a 0x5443e241919022 0x3b43258167006e 0x139c26584b50446))))) (q (q (q (q (w 0x24c197835f0aba 0xa9a118c0bf03e6 0x94609686bd116a 0xb043ff83d90dd1) (w 0x8c613d80930462 0x220212cc3850ca1 0x9040d2847f0e4e 0x12d42d886050c96)) (q (w 0xe3c1ca855d0d52 0x1c941af8281071a 0x24c19783bd0656 0x9ac12841a583e6) (w 0x90433c881084a3 0x24c3ff83f1071a 0x9ee0ad80f302ea 0x9ec0c882590bb1))) (q (q (w 0x5d4073815b0462 0x5d61a0835901e6 0x5d42eb85cb0ea5 0x3ce079827b0302) (w 0x12920bac1551125 0x20b40c341918186 0x83c16a81848463 0x7ec0c8828102ea)) (q (w 0x15bc2e7816d1082 0x138425a86330a66 0x15542ac860709ce 0xcbc1de869f0aba) (w 0x11f20fdc2c103e6 0x1a0c21d814d04d6 0x434311414d8b9a 0x5360a685bc821b)))) (q (q (q (w 0x181c2bd848506b9 0x71c0d642598c12 0xe3413dc2ad054e 0xa4610683470482) (w 0x8c640d80370461 0x170c13583ab04f5 0x13e42a382910462 0x2d444e825909ba)) (q (w 0x7ec0a6816d0d76 0x81c079832f0582 0x5ac1c3414d83e6 0x5360a685e082d7) (w 0x10020fdc3210e89 0xa1c4458665083e 0x9ac33e813f054e 0x14cc01e82af0bb6))) (q (q (w 0x173c2aa85590c66 0xcbc1de82c10bde 0x8c6079814d0b8a 0x113c2ec88970e71) (w 0x9ac44842598876 0x4fc12c86830bb2 0x5342e2823104b3 0x6b414582a68463)) (q (w 0x176c135867d027e 0x1714160854b071a 0x171412c8231029a 0xfd20a6c5e1029a) (w 0x8c610d8215088a 0x11f212cc1ab0c3d 0x1752143c71d01ea 0x1752118c4570462))))))))) (q (q (q (q (q (q (q (q (w 0x8c6118829184ca 0x8c415dc6450ba9 0x96415342318522 0xf5c132889d092a) (w 0x16fc132871d070a 0x7fc38d425986b2 0x6ae0d5819d08da 0xa9c15681c70baa)) (q (w 0x1eac07a829108ae 0x10ec14385d481eb 0x8c412c826b01ea 0x3d62f0814d0682) (w 0x3d2042c4470109 0x7b415440f58326 0x64e05f81a4829b 0x11620d2c1211019))) (q (q (w 0x39c1ac8341070a 0x71e1eb849301ea 0x17f2118c0bf0961 0x232439042598f36) (w 0x24c143c0bf03e6 0xb1e3cd88308523 0x532148c2910bb5 0x20fc2da846d04ea)) (q (w 0x2324023847f023a 0xb1c1c686e90482 0x2fc3ff82c107e2 0x124c19782910b92) (w 0xa342cb414d8126 0x132c078811d0a4e 0x2d4160835d0aba 0x73a12cc32f04b2)))) (q (q (q (w 0xcbc07684c30c66 0xf0c049804b08de 0x1d3c3a541cf8782 0x73c05e80b906b6) (w 0x12c12c83c30782 0x124c0a68093065e 0xa3409d889a839f 0x16d402382c7016a)) (q (w 0x5340e785cd029e 0x536249832f0126 0x1cfc36583e908b1 0x53e24980870baa) (w 0x6aa0e7c7fb0ba1 0x4ec24a82a7051e 0x73c0d5c45704ca 0xd641a088c3029e))) (q (q (w 0x53424980e7065e 0x171c0d585cc829f 0x5360a68493029e 0x160c222872f0359) (w 0x9ac39c83ab028e 0x71c0a688c30926 0x39c07983590682 0x64c2ed414d81ea)) (q (w 0x534227849301ea 0xef411885d0829f 0x6ae08e847c8327 0xe34043877d0bb5) (w 0x64c1328655042a 0x113c220843b0926 0x53c0a680f5077a 0x21c0d586148327))))) (q (q (q (q (w 0x17241328215017e 0xef40a781930b8e 0x10ec24980f501e6 0x53e0a6844f0882) (w 0x3d40a6844f0521 0x7cc167810c8327 0x24c0c985c9017e 0x10ec24980f501e6)) (q (w 0x184a086c14d089e 0x16e408e80450dca 0x21c0a881d308fa 0x5b413282150426) (w 0x11f2022c4930ba6 0x99432a871d07d2 0x124c02285d50327 0x1762022c4410876))) (q (q (w 0x3d402285d10326 0x534227843b0926 0x1732022c10d029e 0x43402285c70326) (w 0x3cc0a6843b029e 0xb1a022c5e10926 0x3ce0258093065e 0x94207ac13b07dd)) (q (w 0x1054086c5cf0926 0x1812022c5e1008a 0x84209dc64b117a 0xe9423f414d8daa) (w 0x64e11f819c829f 0x1c9a0d5c6430dc1 0x71e245848704f2 0x10b423487270815)))) (q (q (q (w 0x156c2d8888f038e 0x1aa41ca838f096a 0x73e2a5855d0ab2 0xd720e9c2c10cb5) (w 0x181c011870310de 0x15442a386330996 0xe3c3af4023865e 0xef42a5888f072a)) (q (w 0x834218886c8463 0x223c29f42318462 0x9460688100847f 0x64a12cc46d1195) (w 0x64e240841f021e 0x163a01cc03901dd 0x96424142658482 0x195a12cc25f08fe))) (q (q (w 0x6e40e3823108be 0x12d42d88259111e 0x1aa41c68395071e 0xb042f7854b0aba) (w 0x17a402283bd065e 0x13e41e087ac838f 0x158c30d823f073a 0x129c25080231156)) (q (w 0x2f405c82b10566 0x12c0dc82c70e96 0x171412c84150582 0xeac022846f065e) (w 0x1f8c2ae402387ae 0x176c2f781f302da 0x5041f783b50463 0xeac01183830f3a)))))) (q (q (q (q (q (w 0x1f22011c32f008a 0x8c0e3423f876a 0x1439580c68047 0xd0c0628053009a) (w 0x18cc29980f9007a 0x15542ac80d10252 0x105416085ef0462 0x21c19785e9077a)) (q (w 0x8c022803d915a 0x8c41d5823e818b 0x31445683830f3a 0x173c022832f0046) (w 0xb040e785ee8047 0xef4022832f082a 0x1244022803d0bd2 0x8e2ea85cf0046))) (q (q (w 0x1ada01ec1530415 0x30c0b540c58356 0x5ae0e2818a818f 0x19d20c5c44d106d) (w 0xec41aa41ab88a2 0x71613880af0436 0x10fc1a783f308b9 0x10ec1d3847b06fa)) (q (w 0x64a0e3c4910e3e 0x1fdc0c3419384be 0x17e20e7c0b509c2 0x1abc13687b9021e) (w 0x82e19787fb0bb6 0x176c10588890b89 0x8fe0e985e88463 0x8c2148c1d30089)))) (q (q (q (w 0x157211fc045047e 0x5b42f784b1039e 0x1d3c1a441cf865e 0x181c319866110fe) (w 0xa6428e851f0c12 0x73c1e083c3065e 0x26c00241cf84fa 0x89c05a87b301fa)) (q (w 0x52c3d4816d0582 0x104c12081cf0e9a 0x17141c1845d0e3a 0x8c413e823f0922) (w 0x173c1058045065e 0x23140ce409b8046 0x52e0c9844308da 0x2fc4638269052d))) (q (q (w 0x47c02380f0839f 0x82e39685da808f 0xe1424887530bb5 0x39c1ac83410416) (w 0xb1c16b8348844f 0x56c05580bf065e 0xcbc2378227039e 0x52a055c045082e)) (q (w 0xe3406884190332 0x105c2f482c10a96 0xd6420b820b070a 0x17020a5c5db0682) (w 0x52c24883830ea6 0x52e05584170416 0x16c42ab84050919 0x1bd42ae86a909ce))))) (q (q (q (q (w 0xb042ea85e9077a 0x26c022814b04fa 0x52e04d8045004e 0x52c24888230b89) (w 0x2ae04d84170156 0x11e422d80f7115d 0x9740af8717036a 0xd0404d84170156)) (q (w 0x21642a3409b86b2 0x1e0c20740ab8aa2 0x52e34e84c081ef 0xa6a0adc155041d) (w 0x21c33640c5818a 0x73e05f88c68333 0x2fc3df84350d75 0x1140e785da8417))) (q (q (w 0x16f40e985c0839f 0x17a40cc8045039e 0x22fa0ccc09b0046 0x66404d8023010e) (w 0x173c14885da8333 0x3ea0ccc1990bd2 0x9c4398405380a6 0x66404d80870cbe)) (q (w 0x156c3ab40238046 0x6662ae855909ce 0x9f4215878b0f2d 0x89e456809a839f) (w 0x1446282050109 0x207c06888490832 0x8c04385db0252 0x9c209809b044e)))) (q (q (q (w 0xf8a013c0450046 0x16ec092832106c2 0xef446380b50faa 0x8c022827d0bd2) (w 0x89c013809b010e 0x8c11382fb0baa 0x9c3e5809a804f 0x112411740238046)) (q (w 0x18040754027887a 0x21619283ec808b 0x6b204dc5f301d5 0x44a0d6c2a903ce) (w 0x832089c05d015a 0x68414f422783ea 0x9ea0d0c2490422 0xadc176423184d6))) (q (q (w 0xec1618602847f 0xe605e803884bb 0x62212ec0bd04b9 0x9e43b942098412) (w 0x822134c29f0536 0x3ba104c52509c2 0x12e404b426184c2 0x4ac08440978936)) (q (w 0xa0c0b486a28213 0x1d6032807484e3 0x186213dc3e70235 0x130c26086670c0e) (w 0x534078429181d6 0xa5e1d887c2829b 0x3da161c59f05bd 0x3de35d82230866))))))) (q (q (q (q (q (q (w 0x852105c20b086e 0x2fc10540a98152 0x82a163c16d0417 0x20fa105c16d0582) (w 0x105410542cf8e1a 0x9fc0ec829c8417 0xb5e19085ba85ab 0x1ef217ac04d01f1)) (q (w 0xfc37e42fb807e 0xd5624d85288657 0xb920b5c16b0469 0x30443d42358636) (w 0x23c04484a886bb 0xd8616086d086bf 0xe1605e82c906c5 0x1e921c3c4f503c1))) (q (q (w 0xef405f885f0f8e 0x21d40fa86388713 0x1cb21cec1dd0ee6 0xd411543a786f6) (w 0x114424b84588757 0xd40d543e786ee 0x6ae11f834e806b 0x25a0b4c16910e5)) (q (w 0x21204bc4a11132 0xbdc20d4085879e 0x8601080f085ef 0xd2a1e7c0d30201) (w 0x132c04880f1001a 0xfa62b886330af2 0x1c2201ec24f0079 0x99c15343eb81a2)))) (q (q (q (w 0x15a21f8c14707df 0xf042f743f3823e 0x7cc16743f5866a 0x100629d83c4859f) (w 0x7cc04680950001 0x101619983468003 0xb2a203c3b50f29 0xea41ab430b8616)) (q (w 0x102e08f880c86af 0x103e1bc80d30ce5 0x129a20cc1f30fad 0x210a045c08b0122) (w 0x199415644398096 0xdfc1ab42ad854e 0xce1e3803286af 0x86a026c04d0009))) (q (q (w 0x1a6c42d437f87ee 0xe641f243c78a42 0x12c13043f78636 0x10f60b686f684c3) (w 0xc3603c830d00e5 0x79c133443f8286 0x5b416080f6888f 0xeec18b84fa81ef)) (q (w 0x5cc0a580ee88b7 0xebc1a7445f8076 0x11b61e9823e88d3 0x1dea23cc6ad1119) (w 0x10fc176447b8096 0xad221fc3af0746 0xf4411f42b585de 0x7615c801c85df))))) (q (q (q (q (w 0x20f21abc0a506ad 0x5c2b5447d879a 0xd5c3da810306a2 0xe0c05281410752) (w 0xd461de8780802f 0xd5e1908505008d 0x1216273857f0d9d 0xbba018c3110061)) (q (w 0x12142d742ef87a6 0x12aa188c4890b66 0x150c2fd4485889e 0x15da243c3bd017e) (w 0xf92223c583088e 0xec250409b8136 0x17c4326448f8082 0x112c11483708923))) (q (q (w 0xefc18b83dc8453 0xaf41da8692892b 0x1215ec36d06d6 0x2061b387d30102) (w 0x2254326824d0509 0x118424587930386 0xb72142c5130a36 0x1da15ac2df056a)) (q (w 0x99c287407780ca 0x1e220f3c1e703da 0xce41b986cd0102 0xb7e13e87d88103) (w 0x8b214ec27d0539 0x34c31044a1888a 0xc3c3d0836c894b 0x7b414481148957)))) (q (q (q (w 0xf2408b41158256 0x112c234410b8216 0xb9c17483d4822f 0xb9e06782f48513) (w 0xf841f1839103a1 0x68c23941b38366 0x1e4a0d1c24d0532 0x8920e8c5fb0386)) (q (w 0xba619780bf0d56 0xc1217ac44f0f55 0xcf401943058926 0x76056801c8067) (w 0x1eba19ec41506c1 0xafc22d40d581aa 0xf2620a847a86c3 0xe7a0f3c14303cd))) (q (q (w 0x105407b42f185e2 0xd5e090835681ef 0x117a1cfc30f10b9 0x2ec41a43d58176) (w 0x1592077c0f101de 0x20d443443e38636 0x3bc020803b0952 0x116e04f87e681df)) (q (w 0x4d4080802f08f9 0x4d6069840f06f2 0x117e19786dd0679 0x18f21aac3550569) (w 0x77c34444098812 0xa26144811a88d3 0x1d3a098c13105cd 0xd2c1a383310666)))))) (q (q (q (q (q (w 0xe4c1cd832285cf 0x11ee025854e8647 0xbee07582fb01e1 0x145a0e8c3bd03a1) (w 0xafc3b3447d8246 0x181c37c82208953 0x18bc12944b18c12 0x12e607b8435086e)) (q (w 0xafe18b82bf0d25 0xede1db83350c6d 0x1634172841b10ad 0x14e050805289af) (w 0x10460dd81bf0821 0xe641ee82f308e1 0x135e27984d689b3 0x1f32170c04105c1))) (q (q (w 0x9543db44db8176 0x86a12ac28f0c3e 0x22c21a6c741069a 0x1227ac26703ce) (w 0x20a204fc0ad013e 0x18b440440ad8126 0x7340bf44fd807a 0x7363da800482ff)) (q (w 0xd1a1f7c52707dd 0xac11545058bea 0x19c0ea402b805a 0x1a841a5402d82f6) (w 0xb54455826880cf 0x834044800e82f7 0x17b442885e4801f 0x10c418141d58b8a)))) (q (q (q (w 0x10c635c836284d3 0x4940fd82090a6d 0x93427941fb8092 0x9a6134820c8413) (w 0xb0a287c37d0e8d 0xaf405a8261080e 0xa3444f42618096 0x6cc4388784857b)) (q (w 0x3ec029804c8367 0xce41b9834e809b 0x87c012800081f7 0x60a000c1f30442) (w 0x4c0e6402583e6 0x19ec05182631066 0x8542ea4013827e 0x1d340fd85ba8307))) (q (q (w 0x1bb43ad8502839b 0x132c3b282d50cee 0x7ee13e852509ce 0xb9a0e2c1c50ba9) (w 0xecc17642158c66 0x132407642c3874a 0x90c35b40ed8a1a 0xe841d682ec869f)) (q (w 0x88c30584388743 0x7cc27681690966 0x118440987e882d3 0x93c45b8472874b) (w 0xece1d4845a875b 0x37619f80dd06d5 0x1ada1b5c27d0831 0x1c8a203c1f304fa))))) (q (q (q (q (w 0x98c2ea4419889a 0xed419684a284c7 0x10e61d780fa865b 0x1c4a22dc2ef0101) (w 0x34c38842b98572 0x17ec40182848a07 0x1cc017830a850b 0xbe018805f0dfe)) (q (w 0xeda039c0af0ba9 0x6f424840af8722 0x1ff414f843703ea 0x148c10681a10722) (w 0x132433384ad0c0e 0x48c12584c30982 0x28e05185d48343 0xbb20dec24b095d))) (q (q (w 0x17e42ea430b87a2 0x6841cc84ac876f 0x8042ea41a18986 0xf463d386368403) (w 0x118e23183910c1d 0x1752109c2130ba9 0x8642ea4217842e 0x86e10d85d48433)) (q (w 0x1752059c2070165 0x7f42ea40a7814e 0x7fe0ff85d483fb 0x1752103c25b0ba9) (w 0x58c2ea415f82be 0x5960b285d482c7 0x17520d7c1af0ba9 0x1d042ea425b8da6)))) (q (q (q (w 0x12b63a185d48923 0x175228dc7190ba9 0x9b42ea409d813a 0x149e38585d484db) (w 0x1752294c73f0ba9 0x194c2ea45378f52 0x6d60da85d48a77 0x175229fc5910ba9)) (q (w 0xdfc2ea40a98152 0x2c605885d486ff 0x175212ac2550ba9 0x4c2ea434d869a) (w 0xd2421b86d68027 0x1002005c00d0016 0x118424485fb0612 0x10060a98210801b))) (q (q (w 0xe8e1d183af05d9 0x7cc111827110cd 0xd1c219840c84e3 0x5d61408174875f) (w 0x56a076c0ed0445 0xa04138415b811e 0x88e0aa81530d46 0x13fc30484e30792)) (q (w 0x12b41ff427189f2 0x82612282088793 0x9a6333860d04d1 0x15ec10f843504a5) (w 0xe641c886c687ff 0x118423a847310da 0x8e01185ec8723 0xad210bc441042d)))))))) (q (q (q (q (q (q (q (w 0x129c16286c509ca 0xad602584150a56 0xad40bd839d078d 0x10540a6808f0112) (w 0x18341c842b58096 0xe4628e851f0c3a 0x11d418182f90835 0x15d40d942f98496)) (q (w 0xbe42d185a50a62 0x5ec3b284f30b1a 0xad40a9839105aa 0x92c23081230096) (w 0x5b433f4153882a 0xc442ad88788367 0x9f418842b58a16 0xad4420431182da))) (q (q (w 0x102442342b582da 0x181c1de80bf0f62 0xe41af43918c3a 0x514042403985f6) (w 0x11e0498046810b 0xb2a000c0930001 0x11341bb84190066 0x168418487708067)) (q (w 0xbac01941458d8e 0x7e00f82e68067 0x114419f80df06e1 0x866364821881bf) (w 0x112165c2230c95 0x70435142eb817e 0x70614186090c3a 0x5ea17dc07b0045)))) (q (q (q (w 0x11a20bdc32b094e 0x2ec24d43098092 0x7542f0432b816e 0x1ac40c8809686e3) (w 0x7cc197824b0c1a 0xb6a04bc08d012a 0x1d3c093831d00de 0xf041ad84d10a7a)) (q (w 0x1fa443f864106ba 0x15542d6829b0532 0x25c28f85070a5e 0xcbc1258095011a) (w 0x1be347807b08c2 0xd2418181a305ed 0x19c428f85a70b0e 0x140433384b509de))) (q (q (w 0x6f42c783930736 0x92c230868f00de 0x10dc375406f865e 0x23c01f814c80f7) (w 0x2360af85ce807f 0x86a04ac1950b9d 0x60a04bc0a702ca 0x1e0c12940a78892)) (q (w 0x179c1bd8012824f 0x5360a488648027 0xaec382838106fd 0x173a054c0a90896) (w 0x9ec3da415f902a 0x140ce80cf00da 0x80404b816304aa 0x86c0c181ff055a))))) (q (q (q (q (w 0x54002406d8266 0x6c200ac7b50206 0x3e401482550512 0x114c04b8005019e) (w 0x1b424980a9002a 0x60c0ff8201055a 0x29c00983590266 0x173a009c2630436)) (q (w 0x28c009402980a2 0x7cc07b85ce8027 0xe0c32885da80a3 0xb5c313406d8bd2) (w 0xcbc1de85db088e 0x1b609f806d072e 0x12540e8889509ad 0x15bc2d884751012))) (q (q (w 0x181c354860d0d86 0x11841de869f0aaa 0xcbc00983970582 0x25c24b85e8812f) (w 0x20842f4406d80da 0x25c2f440a7812e 0x83c0ba8840812f 0x137c26e86670c12)) (q (w 0x4040438037030e 0x14405a80c10fa2 0x1f74209838302da 0x4c0f9832f018e) (w 0x4cc35e81d70b9e 0x29c0368097092e 0x16040a6800480db 0x25e0a4837b0006)))) (q (q (q (w 0xe1bd80cd0005 0x21c16b832d0231 0x25c2c0805b0956 0x4cc06984a50a06) (w 0x205c32785e9072e 0x1b42f3844d06f6 0x179c18285ec80b7 0x16e2f2805b0046)) (q (w 0x142f3882b00a1 0x32c06780d30bb6 0x1fd405280b501a2 0x4cc02d83810026) (w 0x14620b85ce8027 0x13ca02dc3d30615 0xa6c14f827903ba 0x32036c2d5109a))) (q (q (w 0xb8c1e240978c3a 0x2a609e83f8814f 0x8a2063c5530045 0x4f402940cd8882) (w 0x33e43b802280a7 0x3fa07bc143088d 0x105428a40f9889e 0x4ce02e843e81ff)) (q (w 0x9a209fc3bb057d 0xb4c01141498496 0x5d61cb8322829b 0x13209bc13709e9) (w 0x244005404d827a 0x2460f485ce8017 0x173a0c1c1eb0b9d 0x7bc2e7419183ca)))))) (q (q (q (q (q (w 0x16602c85ce832b 0x173a02bc0570b9d 0x13c2e7405580aa 0x5de0bb85ce809f) (w 0x173a0aec15d0b9d 0x5e42e7416182c2 0x63e0c785ce82f3 0x5f20c6c18d0b9d)) (q (w 0x92c0d0417d8302 0x686445849e8303 0x8ac151817704cd 0xe1a0d8c0e5051a) (w 0x101425341bd8eaa 0x9ac0a7408b8116 0x441aa414f88d6 0xcdc38a818902de))) (q (q (w 0x12c160868d0d36 0x120b7c531067a 0xac0024189840a 0x17c0d0402b84a2) (w 0x6540c6807902ee 0x160406a83fa80f3 0xc3c1d540d58f3e 0x63622883390f76)) (q (w 0x68604481f7041d 0x120e8c0510e0d 0x3e6225833b01f2 0x16e02d82b70871) (w 0x1172093c1271081 0x14439641e580a2 0x7ae0bb819c83d3 0x12640f7c05108ad)))) (q (q (q (w 0x9f403780228403 0x3e636d80f880df 0x21aa102c247044d 0x89e0ee877304ee) (w 0x8a613f842b0ea1 0x2f416486e710f9 0x5ce0b982e684a7 0x157a12ac20b0bb5)) (q (w 0x17bc21b833502b6 0x17c0c181b684d3 0x5741fe418382ba 0x15c00241b7883e) (w 0x213417240298052 0x55c26a858880af 0xc9c19282ec82af 0x55e0ab82f884ef))) (q (q (w 0x41423281f909d5 0x78427b84cf09d2 0x60e20f8182820b 0xff415784490431) (w 0x65437741e18806 0xaac0c883f08433 0x32c014427b828e 0x84a065c0fd0206)) (q (w 0x124400d41ff83fe 0x3a426981588037 0xaa004c0090656 0x7cc01e402b8b02) (w 0x566123873a81d3 0x9a2012c24b0049 0x12134c04b0952 0x72144c04f00aa))))) (q (q (q (q (w 0xbfc176401d82c2 0x123c45e81a0853f 0x2e005878709aa 0x2440c880e508f1) (w 0x92408787f88323 0x6dc3bc41a1833e 0xab603682d88557 0xb92157c3bf07b2)) (q (w 0xee418d83db00da 0xaee0e1851880db 0x83a01ec03d0b41 0xd3a106c20d046e) (w 0x6405941f583ea 0x42421181110106 0x4ac149810f04be 0x80c0f5401980c2))) (q (q (w 0x20e117822b033e 0x15fc07882d10821 0x16cc2d7864d0996 0x1fb43a4848d062e) (w 0x7d406282490e4e 0xa2418640b38246 0x17c01782ed01be 0x76c2dd812b0032)) (q (w 0xe2c087819f0c9a 0x76c2dd401983ae 0x1adc01888ab0d22 0x8bc11581f1019a) (w 0x7d407284510032 0x123c0fb800e8033 0x684078803b0016 0x14843338633098a)))) (q (q (q (w 0x1e1c00c88550a3e 0x2cc1da83bf0f0a 0x39c07284510682 0xa7a005c1230126) (w 0x67c240864d0846 0x80c0bb819d04be 0x9fc117822b088a 0x942007c27504f2)) (q (w 0xdec00181290052 0xe2c007800b0b8a 0xe3c1c6845101ca 0xe2c007400b872a) (w 0xdec1e7400f81ca 0x1e5a00cc12900b2 0x22ac018c0ef0c16 0x101c1df878505b2))) (q (q (w 0xe3c04981230166 0x16613e81f3072a 0x176c02c81d10b89 0xc641c3400b8016) (w 0xefc3f681cf0e92 0x12ec000405984fa 0x1fb202fc27d0536 0x2ce1df83170852)) (q (w 0x16142d9876d0601 0x131401040c58af2 0x1ddc0fb85210192 0x101a010c6b70536) (w 0x12fc010405f80be 0xc42e240218166 0x1640e882d90c9a 0x90c1ca838f0e4e))))))) (q (q (q (q (q (q (w 0xd640f9805f0492 0x11dc15540318bb6 0x21340dc81930886 0xe34059802105b2) (w 0x3c10e8395071e 0xe3c1c6863b0b8a 0x115c1ac8413072a 0x11342098031074e)) (q (w 0x642dd400b8016 0x2c09281230b8a 0xe2c236400b8bca 0xe3400580fb0102) (w 0xe3422d80fa8017 0x6614a8200801f 0x2e005844d07ae 0x8613a808310e9))) (q (q (w 0x43c0ce8203045d 0x1494265817a8063 0x4c4054800480b3 0x2061bd80d480bf) (w 0x202041c00f0bc9 0x2a6094808181b2 0x20420a813d0399 0x1c9c0ee880a8193)) (q (w 0x16cc157875d091a 0x155c30484e70a3a 0x3242ed816d04fa 0xd0c1ca838f0b8a) (w 0x31415640c98126 0x48c26484cb0a46 0x3160918701082a 0x223c157875d1175)))) (q (q (q (w 0x139c333851d0b66 0x9f42ab85070c12 0x171405485db02da 0x3241ca838f018a) (w 0x1f7a005c00b0106 0x9cc0c140c580a2 0x33600585e88193 0x1bcc1f940d58316)) (q (w 0xacc0ab40d98816 0x25e04b84f881bf 0x3941b483cb0069 0x16da01ac3cd06ee) (w 0x20042e088a701b2 0xd401982770e9a 0xf341bb83ed0496 0x3542f6838d025e))) (q (q (w 0x4d2019c0cd0106 0x5041bb840f0796 0xce066838d0066 0x176c13e80970c09) (w 0xd41ac824b0b8a 0x35c4594035825e 0xc01481010206 0xddc01980350282)) (q (w 0x17b41c9839b019a 0x2c1c6808301aa 0x6dc0bb80308017 0x9c2013c0270456) (w 0x75c3b5402982da 0x83c11182a90a16 0x7cc0b68029051e 0x228c025826b04b2))))) (q (q (q (q (w 0x104c17a838d0bb6 0x24c226849308aa 0x124c45182308063 0x46c1b283128067) (w 0x7240e5832907a6 0x107415481ad05da 0x9640968483051e 0xd61c6826b029e)) (q (w 0xa9425040838926 0x9ac12c828b08fe 0x17940418030812f 0x7bc005800f0bc2) (w 0x2c2f08493089a 0x124c04b40318b8a 0x17b41cb85e48107 0x39409683ee812f))) (q (q (w 0x13c0bf40cd851a 0x54410c818f012a 0x654302864b0482 0x2561278400809f) (w 0xc400780970bd1 0xc5c315886c801f 0x17402a81368063 0x6c202ec12d0226)) (q (w 0x135409d40d5825a 0x58402a807881af 0x1e615982e080ab 0x3d206cc3770189) (w 0x3c1c6849706ee 0x2c2f0800f079a 0x3c00985e0801f 0x8342ff400b8016)))) (q (q (q (w 0x15bc0e084b50c3a 0x128c1ee842f0af2 0x64406a400f83e6 0x1a042c740d588a2) (w 0xf841f484b281cf 0x13b427887850bee 0x91c12784ec81eb 0x1fa080c4b301f7)) (q (w 0x1fe2b883e90c66 0x12540dd831b00ad 0x166c14d829d07ca 0x187429185790aae) (w 0x130426484cb0c12 0x79a02bc27d0246 0x454038806b0746 0x11c41fb86c680d7))) (q (q (w 0x199c3068579012a 0xee41df84c30996 0x1184025847b01e2 0x5640f1818680e3) (w 0x141c285860d09c6 0x5b421e8509082a 0x25623081f309fa 0x11c419882b10d8d)) (q (w 0x18cc30683470696 0x3ec15980d68207 0x199c31981c10696 0x24c07384c30982) (w 0x19c03c40d788c2 0xacc04540678566 0x70433884f10696 0x1e604984f90a02)))))) (q (q (q (q (q (w 0x6aa045c2150a0d 0xce418787f10742 0x42630f82a681f7 0x44643686290929) (w 0x1361cf833f0099 0x155c059800102e5 0x124c0f7400184fa 0x2440844113889a)) (q (w 0x1782048c6bd025a 0xdcc2f241098226 0x43c07280268227 0x3c401d807e8237) (w 0x139c26586330002 0x26c1f285790ae2 0x16ac17240018246 0x48c13e805701de))) (q (q (w 0xec08d85da8077 0x324000831b062e 0x18ec1ab85bb00a2 0x2c1ac81130b8a) (w 0x4241bb85e9089a 0x91c12780788077 0x35c07384db009e 0x15c41278102809f)) (q (w 0x13a02bc5170d2e 0x35412b85db08a6 0x13e23081210b76 0x1424123824f01e9) (w 0x176a03cc46101ce 0x15c18d807901aa 0x17b42308111009e 0x17942e285e10c76)))) (q (q (q (w 0x113400c83730016 0xddc2f4803b06ee 0x124c12b85b68033 0x1f0201dc493019a) (w 0x13e14684850406 0x15e11180bb0115 0x3c32580ed077e 0xec0f9802902da)) (q (w 0x11bc02585a90242 0x3c13782d6801f 0x3e2f0849304d6 0x3c418b86f300d9) (w 0x48c000803b88f6 0x60258359001e 0xf7c19982c510a5 0x14cc2bc83470ec2))) (q (q (w 0x130c26384cb0c66 0x12c2ca80f10562 0x15c076400f80ce 0xa40b6864b05fe) (w 0x1dd202bc2c303e6 0x15ec1a382e70866 0x130c26083170c66 0x1654078800f059a)) (q (w 0x1b1c359400f8096 0xac416283b90b26 0x19c25e876107ba 0x1aca036c4610222) (w 0x1e4c19881c30b42 0xc6c1ed82850bf6 0x14bc2b885ad00da 0x444123824f0206))))) (q (q (q (q (w 0x42f68461015a 0x17942e2863b001e 0xb2a000c41506e6 0x1b625a84e702da) (w 0x641bb80010bd1 0x3940c640018016 0x40624019851a 0x21c403878880f3)) (q (w 0x3b405a80fa80ff 0x982045c1f302da 0xbd42f081230076 0x12c226808b0bb6) (w 0xee20a807f0672 0xbd401980570bb5 0x12c00781230bc2 0x105401d85e50126))) (q (q (w 0x2540ad81008067 0x7cc014858f0a12 0x176a01dc4610096 0x1c4090803b0032) (w 0x37400240198bc2 0xae41a982ef06ce 0x11340a98019010e 0x662f683390682)) (q (w 0xec120804f0bb5 0x3c09084af0b76 0xdc40ea85e50126 0x105401985ed0032) (w 0x400580790b8a 0xce36085e08033 0x374002809f0571 0xee226805b06ce)))) (q (q (q (w 0x16141d740018002 0x13e036816d0aa2 0x15e00c818b0bd1 0x8140ad80b702d1) (w 0xa4076842b01d2 0x12c0f9816d009e 0xf9c01940298126 0x17b42f280290bb6)) (q (w 0x6400585e900ae 0x17140008079082a 0x20200cc1d10003 0x9441340298282) (w 0x12012c27d0496 0x1340298087003e 0xdd409e85e501a6 0x18cc28e82df0b76))) (q (q (w 0xad428386090852 0x5b413e85ed0d0a 0xdec22681f30366 0x4c2f084150006) (w 0x7c05485da803f 0x942f6401f8bd2 0x2c00985e1101e 0x176a012c0010032)) (q (w 0x2c00f80250052 0x1a52000c0190002 0x9ea005c127085a 0xbf200cc0910a6a) (w 0xa4200fc0630842 0x9741b082e506be 0x15e426c8268804b 0x199c30686070a66)))))))))) (q (q (q (q (w 0x130c26084c70996 0x1aa41c24029882a 0x13c43cc84a70a1a 0xe442ce84f9075a) (w 0x11840f9808f0112 0x121c1408283077a 0x1040c086fc8067 0xb9401287bd06be)) (q (w 0xd44018825d0732 0x92c0918461077a 0xd7c23d4025815e 0x10618d82f105ca) (w 0x1041fa80590ab9 0x97430186930172 0x4fc1608023077a 0x106091804b082a))) (q (q (w 0x183404483ad0209 0x141c16781bf0cce 0x1fac13e878d074a 0x118412581f3017e) (w 0x8440d380de809b 0x199c30681490b32 0x136401e404f8496 0x167427c856f08e6)) (q (w 0x10540b6800a807b 0xf2005c1f30582 0x3fc00585090502 0x2e23083bd03e6) (w 0xf616084150d25 0x452029c4150e51 0xd7444c405780ca 0xd141fa874e80b3)))) (q (q (q (w 0xb0419780ab0332 0x8a40a2830280b7 0x213c30680cf07ea 0x147428f86070c3a) (w 0x9d40878299033e 0x18e011824b08c2 0x79201fc155007d 0x1712036c37d092e)) (q (w 0x176a038c5e10026 0x10ec086820b0106 0x17941d88493052e 0x8c2f080710bda) (w 0x32a03cc0010bce 0x74002407f8252 0x122c010854501c2 0x1aa425384670b62))) (q (w 0x224178803705ae 0x13ec1b1825d011e 0xef402284310c06 0xd842ed80230bca) (w 0xe242ed844f0246 0x3b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761333),(1,14429659283),(4,6003850750833714470338859465105429),(5,37782510923153617984069673),(6,115457027891610561595146302),(7,257520848017068490009524510740),(9,1581209),(10,7969736621752241520786),(11,15101239449),(12,140752589430824),(13,8560244116687334580276),(14,2515258977517147909894408998428694),(15,990906280989720749),(17,8322211925),(18,309514329482519480019330531353),(19,76473634933649139836305448),(20,5699666620511757324180589159718937),(21,65289004846184688071655570),(22,71938096854073946101915783),(23,896313094481117329),(24,549492487162028064),(25,37782510923150869070553109),(26,77380587516763192186904669),(28,123622995624119417853706265),(29,14497276117),(30,29319919505397765680398344),(31,2213848002167532888069),(32,37480279468252709335146521),(35,10330559522983360274449),(38,2535524055960065072517774292754448),(39,1032479776197258502118721257492),(40,1908776),(41,1860038328989327398),(42,62871263887419871442542632),(43,869292044929081479),(44,309513120556767426531526107140),(45,17281830142314701688722802547879985158),(46,8117526765265436581928),(47,689133216293077137),(49,57732959786789421976035376),(51,31435465893739871569346565),(53,959372835381493905),(54,123709353893928),(55,3210116310531607797784),(56,524312),(57,14295408692),(58,7674566190327542120583),(59,7674638256168252833927),(60,8322023477),(61,27808430027330176501858324),(62,155037179535383),(63,118757524668456),(66,1013430876934627473),(70,11073388584),(75,138552692973661),(78,10000318516),(81,10268876852),(83,12913153249393488019533),(87,4612122917624860950560),(88,117109934825524),(89,53331616055328),(99,436896998315573313),(103,1878068120661958733),(108,15101255720),(119,15090697706923012390937),(121,3210116303933598277654),(123,140750441865361),(124,66498890031627178523959444),(133,1013430322749120654),(135,12819292332),(139,972894631259308211),(140,999917878961578119),(153,66801010715975157009154181),(156,3505273228957730586668),(159,3837359664329499344904),(165,1265541735216627734),(166,3579091736499086393382),(174,11611185192),(175,16510550056),(177,11611185204),(178,11074052148),(181,74355948493304304097214601),(183,127243279829066402515722265),(186,4612104899927413997584),(187,100617059360808),(188,100616522227752),(190,95668719894569),(196,100617327526020),(201,1139548159443656878),(202,106114751537192),(203,4575067281746565644332),(209,114859759342613973703311405),(210,10330613552982870097937),(212,200118431744061),(215,1107986123714625588),(218,1112516665537757236),(222,115456917039986790690521104),(226,16980287540),(227,16980386005),(233,436896996973273129),(240,841870561897551867150017929268),(244,14497013800),(246,106115355779217),(247,17181884456),(253,8782592869083066629900508305031193),(254,12282388532),(255,103366643712052),(259,12685107252),(260,1842040971433844782),(261,47832447131673),(265,103366039732276),(267,135800693096500),(268,869299194304798760),(269,103365100077108),(275,122112945055167462204842022),(281,13023869716791220813832),(282,1837521980321570894),(284,1396149423549374502),(285,126941712344346214680379418),(286,14563311640),(287,119861063303365),(297,3210102786536572616711),(298,100061396934681),(301,12685000756),(305,12953559092),(306,1387212592770359316),(307,12953559214),(310,12282339380),(315,123709689569425),(323,26297272770837834488815636),(324,80274080735272),(334,1441187618577842208),(349,4095465449378181201964),(350,106115154362503),(355,3837314618985766264857),(363,9664471121),(364,1837521980522930254),(370,224306412503116),(372,26297272838396777641328665),(373,28412966809694823700963348),(381,53332153114679),(387,14094852772111974023247),(388,31434469665955660219809809),(392,4501501007123108519977),(411,188022327025683),(422,8560266648430977515572),(431,1842001386330562566),(432,436896997912608790),(437,4611978782643293782038),(439,1013428673683046536),(452,436896996973273113),(473,123709555384467),(475,104465886789684),(484,1044942876696543284),(488,309514329740872988338835390496),(490,247725469443760135),(497,1585320400853245984),(501,118759537975444),(503,9445602264933259804822),(505,11806208974137992618001),(507,1585335794821341216),(509,84122639843460),(511,1022632168037982294221770792998),(530,138554371571901),(559,3210116312179935485972),(561,4612122919274396745760),(574,106390084249001693230407705),(579,4612122915424159850521),(583,218254735982601),(584,124807187562548),(586,193520556802127),(590,1135042361598673088),(595,222652312633348),(598,124805576818740),(599,4612100396326377136148),(600,15237402456538739040278),(602,3547445),(603,1860038327513047078),(604,3837314618985766264854),(610,3449113),(612,3514649),(613,3547417),(614,3186971),(624,3547433),(625,3481897),(627,3547447),(632,222105241501740),(637,29319919505397767626555414),(642,6896328775944088573362408406745108),(647,123709353894071),(648,139103322226904),(649,222657145061452),(653,140750440792080),(658,3547457),(659,11946467380),(660,1139516819335446580),(667,7969714099905276977204),(668,3318111),(669,12617670708),(670,217709342736460),(671,139099228020788),(674,14295687315),(676,100615448576132),(698,3514721),(704,972865490711134341),(720,490934144717930540),(725,436899197338763296),(759,188022797295698),(765,210015110283326),(769,28412966809682178847457288),(772,3383607),(773,2547993),(774,3416445),(775,37783433305411993916112928),(779,4612109404625479065625),(783,12953575596),(786,4612100385331260874784),(793,3416405),(799,188574432346206),(804,999883789940473998),(807,15101255873),(817,1139529467276443801),(836,257511175503540295367743766536),(838,3449175),(844,1711498158918287452),(850,4501442454832206561312),(852,3514711),(863,574472488588427835350440443989),(867,490941842641748012),(876,139104731594945),(877,120960776315013),(879,1139538264241578148),(888,29319845718424221567590425),(893,1261030437799796758),(899,15571017881),(903,135255501316249),(915,499949041762123820),(921,1585320401255964704),(922,8781474434586324025489),(926,1753159),(934,79169199677481),(935,3320796782121629925382),(940,1711436584052072507),(944,12101532530699875459097),(945,14094897806459651350560),(948,1000345016090395721732169203716),(951,972895727079120967),(959,7674638256168252850309),(962,222657614962764),(967,105556404936721),(968,4501501003276764282912),(969,210015110414430),(985,118757524643975),(986,972865490711117959),(990,1842020078028251140),(992,869299194305134737),(1005,1720443783441031223),(1008,27204041026120535947534340),(1031,139103322169497),(1036,563010433540956247),(1038,1585320401322909713),(1048,188022327492630),(1059,12618009843414642122777),(1089,1711436585125814331),(1090,1720442135247331383),(1105,1318976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x57436f84430325 0x144013810f0526 0x1cf400e80b5089e 0x17941d883890bb6) (w 0x1e42f485ed0046 0x1e402080010bce 0x7600085e70bd2 0x3e2010c0a500fd)) (q (w 0x74c2ed4027814a 0x8f43318021004e 0x17941d8801d0b8a 0x8c03c85e90bda) (w 0x17b200ec0010bce 0x8c2f2801d038e 0xaf200ec0010bce 0x862a2800502f2))) (q (q (w 0x65402e82890265 0x8d2013c5450042 0xf541b084fb06be 0xde0f980bf05d6) (w 0x5dc01681890459 0x9d410c805504ce 0x16c43c985fb084e 0xb5c3548143032a)) (q (w 0x10627d8363062a 0x1043de80070041 0x176c230803105ca 0x1e1cc80af006e) (w 0x1e44123824f0575 0x1184003860f0d4a 0x2bc01b85db089e 0x992003c5e1077a)))) (q (q (q (w 0x9d42ae8219096a 0x176c2438033108e 0x1c09085bb004e 0x48c01240078bc2) (w 0x179c00e873d000e 0x5f2003c5e90002 0x80c035822d01c2 0xa343e082a30336)) (q (w 0xe411a4021889e 0x96025803d015e 0x14c18a852d0ec1 0x1cd400281670efe) (w 0x99c1508069005a 0x4842dd802101ee 0xa42138429004a 0xef42a284611032))) (q (q (w 0xb1c2ed828d025a 0xe643f04021882a 0xfc1e8813f0c06 0x1784125812308c6) (w 0x105402583bd0042 0x42f3801d0e7a 0x1fa003c0070bd2 0x17140528341047a)) (q (w 0x92c0054021800e 0x2c1f585da8017 0x7403885e70042 0x171405280010bd2) (w 0x1e1a08007047a 0x1b2005c4970031 0x1784038850f04aa 0xf0408f804c8033))))) (q (q (q (q (w 0x171405f861706d6 0x176a010c019002e 0xdf4010802583d2 0x7400380010bce) (w 0xfcc0b785208043 0x5aa013c2950f1e 0x7c03b8075021e 0x9dc11f8061022e)) (q (w 0x214032810b05da 0x4bc07080270b76 0x176c12583a90682 0x1b6c002401f8416) (w 0x176c22783a9003e 0x7e1be83b30416 0x7c00bc0170b89 0x7400c8021082a))) (q (q (w 0x1e00085e7000e 0x179c03882c10de1 0x17a404b85e50002 0x66003801d08de) (w 0x179c2f2873d018d 0x1c2f480190002 0x2d414683ee8033 0x2c14380f30bb6)) (q (w 0x178424b81470126 0x1d3c24782da8017 0xc1c0ba80bd0a7a 0x16b402383371062) (w 0x13c261852f0aaa 0xe6c230832f0e7a 0x179c04984af0726 0x1c2f2800b0496)))) (q (q (q (w 0x6400e80010bce 0x10a431f85ee803f 0x2e43a780218786 0x24c19780f308be) (w 0x12bc1c9801f04a6 0x92c049832f08c2 0x179c00385e50016 0x2e00e80190002)) (q (w 0xe0c038806f0049 0x1d34031401d8b8a 0x284002802b0f66 0x176c1f580d10132) (w 0xe0c2e2807100de 0x2c00e85c50282 0x42f380070bca 0x4641fd40018032))) (q (q (w 0xf341b780fd0b02 0x1bea003c0d306f2 0x7142f6400b8012 0x18241ff40198002) (w 0x7e17986c6803b 0x85a012c3730075 0x4046815f00e6 0x9601285e6804f)) (q (w 0x12b415b842507f9 0x400c846f0792 0x2a00cc34d00e6 0x2e2bc84cb09c2) (w 0x144013808d0031 0x5c2f440198002 0x82c00c802503a6 0x12e200bc019004a)))))) (q (q (q (q (q (w 0x5c2ed40278582 0x61400882dc802f 0x4629684dd0086 0x94105801700e1) (w 0x6ba00bc5db0032 0x2c403985450a92 0x400b844f03fa 0x660928308802f)) (q (w 0x1240ef82331039 0xa740b68226804b 0xee400f40298246 0x7e3b183e107ca) (w 0xae39980ef05c9 0x18cc306869903c1 0xc7c393402d8002 0xa7423e8885037a))) (q (q (w 0xb428f85710b5a 0x904122824d0b56 0x234091862504fa 0x1afa016c00108c2) (w 0x98c018c21b0922 0x16cc00f84708067 0x9340fd85790b4e 0x7e09184610c4a)) (q (w 0xa2018c0010061 0x130426486090a46 0x12541f1802b0f0a 0x11d2014c12307c2) (w 0x130c30684710352 0xfdc3c2802b0b16 0xde24a846107c2 0xe6075807b0295)))) (q (q (q (w 0x179438380230bcd 0xee00b80510b8a 0x5201ec0170bc9 0x429f80a3027a) (w 0x5b413e80190b76 0x171420a800306f6 0x179c01d85ed00e2 0x562ed803d0046)) (q (w 0x53403483b50c91 0x14ec083824104b6 0x6600080a300be 0x23402881b50939) (w 0x1c414a846f07ae 0xee0008017002a 0x16ec01380b50031 0x660b68415004a))) (q (q (w 0x4f43da85370009 0xc1bd80010146 0x942dd80190bce 0x25c01d816d082a) (w 0x1c42e285db0bca 0xe00b801508de 0x56000820703fd 0x66120801b0435)) (q (w 0x144c077860b044d 0x6e091839505b2 0x3a00fc397003d 0x10540b680370016) (w 0xf8c015400b8002 0x148429184c50aea 0x6414d400f8246 0x14413e80b3001e))))) (q (q (q (q (w 0x40918017011a 0x65c27382388033 0x3c014829b0af2 0x2cc0ec81dd0036) (w 0x48c13e86890b56 0x1054000816d0096 0x3e00b85e50032 0x14a200cc3d70069)) (q (w 0x42f080871146 0x129c27187688037 0x19c26380b70176 0x6400d81a50072) (w 0x104c22c851b0642 0x7bc0b6804b0db2 0x17b400785e10926 0x179401185e7089a))) (q (q (w 0x146a00cc001002e 0x178424980190242 0x3e00085ed001e 0x17941cb80510059) (w 0xc2ed800f002e 0xc2ed800f003e 0xca00cc0170bca 0xe5c046805108c2)) (q (w 0x179400185db001e 0x400c85e1002e 0x176c00783970016 0x2e00b85e50006) (w 0x38c30f802f06d9 0x2743e081ed0896 0x98c10d80150426 0x38c02b40158002)))) (q (q (q (w 0x59430f80050546 0x4131853b02c6 0xc422980148037 0x11842f3844d0036) (w 0x16ec131851b05f6 0x1784005811d0242 0x179400783970032 0x400b80030bb6)) (q (w 0x2e00081fc8007 0x9b2007c001076d 0x429340158002 0x6e00081b48033) (w 0x2200fc0010119 0x203c2f340018002 0x17b400185e90b8a 0x72004c03d0046))) (q (q (w 0x4402c401d82da 0x8413e801d00b6 0xb04197816d08c2 0x105401380c10186) (w 0x14400d870e8023 0xc2f4801f002e 0x50400340218b8a 0x179a003c0030bd2)) (q (w 0x178401080070022 0xf400485c50026 0x7e40008504800f 0x610f8225086e) (w 0x149427382270531 0xb94104800d0b66 0x5b421584290a26 0x261cd839304fa))))))) (q (q (q (q (w 0x13742a381a30001 0x72000c51d0b3a 0x2d400084b70ede 0x10ac13e816d044a) (w 0x623083110852 0x161a006c0030bd1 0x4620d807d099a 0x13c42d08539014d)) (q (w 0x8ea009c1a308e2 0x91444182210022 0x4c3ed401183f2 0x183428e85b30eb2) (w 0x4e283860909ce 0x33c0d180110271 0x5c428e859d09ce 0x12c42ae85550d1a))) (q (q (w 0x9f4160883105d2 0xf0419780bf08c2 0x36400640118c2e 0x10ac0048012803b) (w 0x118418880010852 0xf341bb85110bda 0x34001801d082a 0x1c1ac80170bca)) (q (w 0x193c2f0400184fa 0x8a000c00d0002 0xe00b85e50022 0x7bc00f80510035) (w 0x5c2f084970416 0x3400085e70006 0x43a000c5db000e 0x40078001002a)))) (w 0x36c00c80048007 0x4005800301c2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h28 h36 h44 h51 h56 h58 h59 h63 h64 h78 h79 h92 h100 h114 h115 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1271 121),(R (R u114 Z2592 114) u122 122),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z434 65),(R u63 Z1566 63),(R Z3209 u122 122),(R u65 Z434 65)⟩,⟨(R Z616 u92 92),(R u37 Z1959 37),Z3569,(R Z616 u92 92)⟩,⟨Z989,(R u124 Z2265 124),Z3789,Z989⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1364 u28 28) u59 59),(R u114 Z2798 114),(R u1 Z90 1)⟩,⟨(R u78 Z496 78),Z1647,Z3321,(R u78 Z496 78)⟩,⟨Z795,(R u36 Z2029 36),Z3616,Z795⟩,⟨(R u21 Z1077 21),Z2361,Z3875,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z156 36),Z1500,(R u121 Z2938 121),(R u36 Z156 36)⟩,⟨Z528,(R u51 (R u36 Z1773 36) 51),Z3432,Z528⟩,⟨(R u78 Z816 78),Z2117,Z3668,(R u78 Z816 78)⟩,⟨(R u21 Z1142 21),(R u63 Z2394 63),Z3924,(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1537,(R u63 (R u57 Z3106 57) 63),(R u78 Z288 78)⟩,⟨(R u79 Z555 79),(R (R u36 Z1844 36) u44 44),Z3510,(R u79 Z555 79)⟩,⟨(R u114 Z925 114),(R (R Z2194 u44 44) u59 59),Z3742,(R u114 Z925 114)⟩,⟨(R Z1205 u56 56),(R (R Z2458 u44 44) u64 64),(R (R Z4075 u56 56) u120 120),(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1305,(R u51 Z2613 51),(R u1 Z37 1)⟩,⟨Z462,(R u79 Z1582 79),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z462⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1972 37),Z3575,(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1015 u28 28),Z2299,Z3813,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z115 65),Z1381,(R u63 (R u51 Z2823 51) 63),(R u65 Z115 65)⟩,⟨Z501,Z1656,Z3327,Z501⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z2062 u100 100) u120 120),Z3632,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1085 21),(R u78 Z2368 78),Z3880,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1511,(R u121 Z2943 121),(R u36 Z160 36)⟩,⟨(R Z538 u15 15),(R u51 Z1785 51),Z3437,(R Z538 u15 15)⟩,⟨Z820,(R (R Z2141 u44 44) u58 58),Z3708,Z820⟩,⟨(R u85 Z1158 85),(R u79 Z2412 79),Z4018,(R u85 Z1158 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1541,(R u63 (R u57 Z3118 57) 63),(R u79 Z334 79)⟩,⟨Z567,(R u101 Z1891 101),Z3517,Z567⟩,⟨Z941,Z2218,Z3752,Z941⟩,⟨Z1219,Z2474,(R (R Z4137 u56 56) u120 120),Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1314 u28 28) u58 58),(R (R u51 Z2619 51) u59 59),(R u1 Z45 1)⟩,⟨Z474,(R u79 Z1591 79),(R u124 Z3302 124),Z474⟩,⟨(R u78 Z721 78),(R u101 Z1997 101),Z3591,(R u78 Z721 78)⟩,⟨(R Z1039 u92 92),Z2332,Z3830,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1391 u92 92),(R u57 Z2925 57),(R u65 Z127 65)⟩,⟨Z505,(R u36 Z1723 36),Z3335,Z505⟩,⟨(R u79 Z808 79),(R u57 Z2070 57),Z3654,(R u79 Z808 79)⟩,⟨(R u85 Z1109 85),(R u78 Z2374 78),Z3885,(R u85 Z1109 85)⟩⟩,⟨⟨Z175,(R Z1524 u14 14),(R u121 Z3041 121),Z175⟩,⟨(R u79 Z544 79),(R u36 Z1825 36),Z3471,(R u79 Z544 79)⟩,⟨Z883,(R Z2166 u122 122),Z3715,Z883⟩,⟨(R u85 Z1169 85),(R u79 Z2421 79),Z4034,(R u85 Z1169 85)⟩⟩,⟨⟨Z382,(R u78 Z1545 78),(R (R Z3179 u58 58) u64 64),Z382⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1907 37),Z3524,(R (R Z591 u28 28) u44 44)⟩,⟨(R u51 Z954 51),Z2222,Z3759,(R u51 Z954 51)⟩,⟨Z1235,Z2488,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1339 u122 122),Z2753,(R u65 Z69 65)⟩,⟨(R u78 Z486 78),(R (R Z1628 u28 28) u64 64),(R (R Z3314 u120 120) u127 127),(R u78 Z486 78)⟩,⟨(R u79 Z773 79),Z2020,Z3608,(R u79 Z773 79)⟩,⟨(R u85 Z1060 85),Z2343,Z3866,(R u85 Z1060 85)⟩⟩,⟨⟨Z149,(R u21 Z1452 21),(R (R (R u57 Z2929 57) u58 58) u59 59),Z149⟩,⟨Z516,(R u114 Z1758 114),Z3412,Z516⟩,⟨(R u79 Z812 79),(R u121 Z2093 121),Z3661,(R u79 Z812 79)⟩,⟨Z1129,(R u63 Z2385 63),Z3909,Z1129⟩⟩,⟨⟨Z184,Z1530,(R u124 (R (R Z3101 u92 92) u122 122) 124),Z184⟩,⟨Z548,(R (R u36 Z1839 36) u44 44),Z3501,Z548⟩,⟨(R (R Z908 u17 17) u50 50),Z2170,Z3721,(R (R Z908 u17 17) u50 50)⟩,⟨Z1187,Z2439,Z4056,Z1187⟩⟩,⟨⟨Z405,(R u63 Z1557 63),Z3199,Z405⟩,⟨(R Z612 u92 92),(R u37 Z1913 37),Z3563,(R Z612 u92 92)⟩,⟨Z970,Z2256,Z3764,Z970⟩,⟨(R u57 Z1248 57),(R u114 Z2586 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1274 121),(R (R u114 Z2593 114) u122 122),(R u65 Z25 65)⟩,⟨(R u65 Z437 65),(R u63 Z1571 63),(R Z3210 u122 122),(R u65 Z437 65)⟩,⟨(R Z617 u92 92),(R u37 Z1961 37),Z3570,(R Z617 u92 92)⟩,⟨Z990,(R u124 Z2268 124),Z3791,Z990⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1365 u28 28) u59 59),Z2799,(R u1 Z92 1)⟩,⟨(R u78 Z497 78),(R Z1653 u92 92),Z3322,(R u78 Z497 78)⟩,⟨Z796,(R Z2035 u56 56),Z3618,Z796⟩,⟨(R u21 Z1080 21),(R u78 Z2362 78),Z3876,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z157 36),Z1501,(R u121 Z2939 121),(R u36 Z157 36)⟩,⟨Z532,(R u36 Z1774 36),Z3433,Z532⟩,⟨(R u78 Z817 78),Z2135,Z3670,(R u78 Z817 78)⟩,⟨(R u21 Z1144 21),(R u63 Z2399 63),Z3931,(R u21 Z1144 21)⟩⟩,⟨⟨(R u78 Z293 78),(R u78 Z1538 78),(R u57 Z3111 57),(R u78 Z293 78)⟩,⟨(R u79 Z556 79),(R u37 Z1875 37),Z3512,(R u79 Z556 79)⟩,⟨(R u114 Z927 114),(R (R Z2195 u44 44) u59 59),Z3745,(R u114 Z927 114)⟩,⟨(R Z1206 u56 56),(R (R Z2460 u44 44) u64 64),Z4077,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1310 u28 28) u58 58),(R (R u51 Z2615 51) u59 59),(R u1 Z38 1)⟩,⟨Z463,Z1584,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z463⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1985 101),Z3577,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1021,Z2325,Z3816,Z1021⟩⟩,⟨⟨(R u65 Z116 65),(R Z1388 u92 92),(R u63 (R u51 Z2824 51) 63),(R u65 Z116 65)⟩,⟨(R u78 Z502 78),(R Z1657 u92 92),Z3328,(R u78 Z502 78)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z2063 u100 100) u120 120),Z3639,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1103 85),(R u78 Z2371 78),Z3881,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1513,(R u121 Z2944 121),(R u36 Z161 36)⟩,⟨(R u79 Z539 79),(R (R (R Z1814 u97 97) u100 100) u115 115),Z3439,(R u79 Z539 79)⟩,⟨Z821,(R (R Z2143 u44 44) u58 58),Z3710,Z821⟩,⟨(R u85 Z1159 85),Z2413,Z4019,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1542 78),(R u121 Z3137 121),(R u79 Z335 79)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1895 101),Z3519,(R (R Z588 u28 28) u44 44)⟩,⟨Z944,Z2219,Z3755,Z944⟩,⟨Z1220,Z2480,Z4139,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1336 u92 92) u122 122),Z2647,(R u65 Z63 65)⟩,⟨Z475,(R u79 Z1596 79),(R u124 Z3303 124),Z475⟩,⟨(R u78 Z723 78),Z2009,Z3593,(R u78 Z723 78)⟩,⟨(R Z1040 u92 92),Z2335,Z3835,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1392 u92 92),(R u57 Z2926 57),(R u65 Z129 65)⟩,⟨Z509,(R u36 Z1727 36),Z3337,Z509⟩,⟨(R u79 Z809 79),(R u57 Z2074 57),Z3656,(R u79 Z809 79)⟩,⟨(R u85 Z1110 85),(R u78 Z2375 78),Z3886,(R u85 Z1110 85)⟩⟩,⟨⟨Z178,(R Z1525 u14 14),(R u124 Z3095 124),Z178⟩,⟨(R u79 Z545 79),(R u36 Z1830 36),Z3488,(R u79 Z545 79)⟩,⟨Z894,(R Z2167 u122 122),Z3716,Z894⟩,⟨(R u85 Z1170 85),(R u79 Z2426 79),Z4041,(R u85 Z1170 85)⟩⟩,⟨⟨Z400,(R u78 Z1546 78),(R (R Z3180 u58 58) u64 64),Z400⟩,⟨Z595,(R u37 Z1908 37),Z3525,Z595⟩,⟨(R u51 Z956 51),(R u124 Z2252 124),Z3760,(R u51 Z956 51)⟩,⟨(R u57 Z1239 57),(R u114 Z2579 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1340 u92 92) u122 122),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u65 Z70 65)⟩,⟨Z488,(R (R Z1629 u28 28) u64 64),Z3317,Z488⟩,⟨(R u79 Z775 79),(R u36 Z2022 36),Z3611,(R u79 Z775 79)⟩,⟨(R u85 Z1066 85),Z2346,Z3868,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1470,(R u121 Z2935 121),(R u36 Z150 36)⟩,⟨Z520,(R (R Z1760 u97 97) u100 100),Z3424,Z520⟩,⟨(R u79 Z813 79),(R u121 Z2100 121),Z3663,(R u79 Z813 79)⟩,⟨(R u21 Z1130 21),Z2387,(R (R Z3914 u56 56) u120 120),(R u21 Z1130 21)⟩⟩,⟨⟨(R Z190 u100 100),(R u78 Z1532 78),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z190 u100 100)⟩,⟨(R u79 Z550 79),(R (R u36 Z1840 36) u44 44),Z3505,(R u79 Z550 79)⟩,⟨Z920,Z2188,Z3722,Z920⟩,⟨Z1190,Z2444,(R (R Z4061 u56 56) u120 120),Z1190⟩⟩,⟨⟨(R u1 Z411 1),Z1558,(R Z3205 u122 122),(R u1 Z411 1)⟩,⟨Z613,(R u101 Z1937 101),Z3564,Z613⟩,⟨Z979,(R u124 Z2259 124),Z3784,Z979⟩,⟨(R u57 Z1251 57),(R (R u114 Z2588 114) u122 122),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1277 121),(R u51 Z2601 51),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z455,(R Z1574 u15 15),(R u63 Z3231 63),Z455⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1969 37),Z3572,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R Z1013 u28 28),(R Z2271 u100 100),Z3792,(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1366 u28 28) u59 59),(R (R Z2803 u117 117) u120 120),(R u1 Z102 1)⟩,⟨(R u78 Z498 78),(R Z1654 u92 92),Z3323,(R u78 Z498 78)⟩,⟨Z797,Z2046,Z3619,Z797⟩,⟨(R u21 Z1081 21),(R u78 Z2365 78),Z3878,(R u21 Z1081 21)⟩⟩,⟨⟨Z158,Z1504,(R u121 Z2941 121),Z158⟩,⟨(R Z533 u15 15),(R u51 (R u36 Z1775 36) 51),Z3434,(R Z533 u15 15)⟩,⟨(R u78 Z818 78),(R (R Z2138 u44 44) u58 58),Z3689,(R u78 Z818 78)⟩,⟨(R u85 Z1156 85),(R Z2404 u15 15),(R (R Z3936 u56 56) u120 120),(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1539,(R u57 Z3112 57),(R u79 Z331 79)⟩,⟨(R u79 Z557 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3514,(R u79 Z557 79)⟩,⟨(R u114 Z929 114),Z2205,Z3746,(R u114 Z929 114)⟩,⟨Z1213,(R (R Z2461 u44 44) u64 64),(R (R Z4120 u56 56) u120 120),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1311 u28 28) u58 58),(R (R u51 Z2616 51) u59 59),(R u1 Z39 1)⟩,⟨Z469,(R u79 Z1585 79),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z469⟩,⟨(R u78 Z719 78),(R u101 Z1988 101),Z3578,(R u78 Z719 78)⟩,⟨(R Z1036 u92 92),Z2329,Z3817,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1389 u92 92),(R u57 Z2923 57),(R u65 Z117 65)⟩,⟨(R u78 Z503 78),(R Z1658 u92 92),Z3331,(R u78 Z503 78)⟩,⟨(R u79 (R u78 Z806 78) 79),Z2064,Z3652,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1106 85),Z2372,Z3882,(R u85 Z1106 85)⟩⟩,⟨⟨Z172,Z1515,(R u124 (R u121 Z3028 121) 124),Z172⟩,⟨Z542,(R u36 Z1819 36),Z3441,Z542⟩,⟨Z822,Z2158,Z3712,Z822⟩,⟨(R u85 Z1166 85),(R u79 Z2415 79),Z4025,(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u78 Z1543 78),(R u121 Z3138 121),(R u79 Z343 79)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3521,(R (R Z589 u28 28) u44 44)⟩,⟨(R u51 Z945 51),Z2220,Z3756,(R u51 Z945 51)⟩,⟨Z1222,Z2483,(R (R Z4163 u56 56) u120 120),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1337 u92 92) u122 122),(R u51 (R u36 Z2657 36) 51),(R u65 Z64 65)⟩,⟨Z479,Z1606,Z3306,Z479⟩,⟨(R u79 Z771 79),Z2011,Z3598,(R u79 Z771 79)⟩,⟨(R Z1041 u92 92),Z2340,Z3854,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),Z1393,(R u57 Z2927 57),(R u65 Z130 65)⟩,⟨Z512,(R (R Z1737 u33 33) u50 50),Z3339,Z512⟩,⟨(R u79 Z810 79),(R u57 Z2076 57),Z3658,(R u79 Z810 79)⟩,⟨(R u85 Z1111 85),Z2382,Z3900,(R u85 Z1111 85)⟩⟩,⟨⟨Z179,Z1527,(R u124 (R Z3099 u122 122) 124),Z179⟩,⟨Z546,(R u36 Z1831 36),Z3491,Z546⟩,⟨Z897,(R Z2168 u122 122),Z3718,Z897⟩,⟨Z1180,(R Z2429 u127 127),(R (R Z4046 u56 56) u120 120),Z1180⟩⟩,⟨⟨Z401,Z1553,(R (R Z3181 u58 58) u64 64),Z401⟩,⟨Z604,(R u37 Z1910 37),Z3545,Z604⟩,⟨(R Z957 u17 17),Z2253,Z3762,(R Z957 u17 17)⟩,⟨(R u57 Z1242 57),(R u114 Z2580 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z87,Z1341,(R u114 Z2796 114),Z87⟩,⟨(R u78 Z491 78),(R (R Z1631 u28 28) u64 64),Z3318,(R u78 Z491 78)⟩,⟨Z777,(R u36 Z2024 36),Z3614,Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2353 u14 14),Z3873,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1475 85),(R u121 Z2936 121),(R u36 Z151 36)⟩,⟨Z521,Z1765,Z3427,Z521⟩,⟨(R u78 Z814 78),(R u121 Z2102 121),Z3665,(R u78 Z814 78)⟩,⟨(R u21 Z1131 21),(R u63 Z2388 63),Z3922,(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1533,(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u78 Z284 78)⟩,⟨(R u79 Z551 79),(R (R u36 Z1842 36) u44 44),Z3508,(R u79 Z551 79)⟩,⟨(R u114 Z922 114),(R (R Z2191 u44 44) u59 59),Z3724,(R u114 Z922 114)⟩,⟨Z1193,(R (R Z2456 u44 44) u64 64),Z4063,Z1193⟩⟩,⟨⟨(R u1 Z417 1),(R u63 Z1560 63),(R Z3206 u122 122),(R u1 Z417 1)⟩,⟨(R Z614 u92 92),Z1957,Z3566,(R Z614 u92 92)⟩,⟨(R (R Z985 u81 81) u115 115),(R u124 Z2261 124),Z3786,(R (R Z985 u81 81) u115 115)⟩,⟨(R u121 Z1265 121),(R (R u114 Z2589 114) u122 122),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z1288,(R u51 Z2607 51),Z35⟩,⟨Z459,Z1580,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z459⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1970 37),Z3574,(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1014 u28 28),(R u37 Z2278 37),Z3810,(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1367 u59 59),Z2806,(R u1 Z103 1)⟩,⟨Z499,(R Z1655 u92 92),Z3325,Z499⟩,⟨(R (R Z799 u14 14) u15 15),Z2052,Z3620,(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1083 21),Z2367,Z3879,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1507,(R u121 Z2942 121),(R u36 Z159 36)⟩,⟨(R Z534 u15 15),(R u51 Z1782 51),Z3436,(R Z534 u15 15)⟩,⟨(R u78 Z819 78),(R (R Z2140 u44 44) u58 58),Z3707,(R u78 Z819 78)⟩,⟨(R u85 Z1157 85),Z2409,Z4017,(R u85 Z1157 85)⟩⟩,⟨⟨Z332,(R u78 Z1540 78),(R u63 (R u57 Z3117 57) 63),Z332⟩,⟨Z565,(R u101 Z1889 101),Z3515,Z565⟩,⟨Z936,Z2217,Z3749,Z936⟩,⟨Z1216,Z2467,(R (R Z4129 u56 56) u120 120),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1312 u28 28) u58 58),(R (R u51 Z2618 51) u59 59),(R u1 Z43 1)⟩,⟨Z473,(R u79 Z1587 79),(R u63 (R Z3237 u59 59) 63),Z473⟩,⟨(R u78 Z720 78),(R u101 Z1995 101),Z3579,(R u78 Z720 78)⟩,⟨(R Z1037 u92 92),Z2330,Z3823,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1390 u92 92),(R u57 Z2924 57),(R u65 Z118 65)⟩,⟨(R u78 Z504 78),Z1712,Z3333,(R u78 Z504 78)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u57 Z2067 57),Z3653,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1107 85),(R u78 Z2373 78),Z3883,(R u85 Z1107 85)⟩⟩,⟨⟨Z173,Z1518,(R u124 (R u121 Z3029 121) 124),Z173⟩,⟨(R u79 Z543 79),(R u36 Z1822 36),Z3443,(R u79 Z543 79)⟩,⟨Z823,(R Z2164 u122 122),Z3713,Z823⟩,⟨(R u85 Z1167 85),(R u79 Z2417 79),(R (R Z4030 u56 56) u120 120),(R u85 Z1167 85)⟩⟩,⟨⟨Z370,Z1544,Z3158,Z370⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1906 37),Z3522,(R (R Z590 u28 28) u44 44)⟩,⟨(R u51 Z946 51),Z2221,Z3758,(R u51 Z946 51)⟩,⟨Z1225,Z2484,Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1338 u92 92) u122 122),(R u124 (R u114 Z2688 114) 124),(R u65 Z65 65)⟩,⟨(R Z481 u14 14),Z1609,(R u124 Z3309 124),(R Z481 u14 14)⟩,⟨(R u79 Z772 79),(R u36 Z2016 36),Z3602,(R u79 Z772 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2341,Z3861,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R u57 Z2928 57),Z141⟩,⟨Z515,(R u114 Z1755 114),Z3341,Z515⟩,⟨(R u79 Z811 79),(R u57 Z2080 57),Z3660,(R u79 Z811 79)⟩,⟨Z1128,Z2383,Z3902,Z1128⟩⟩,⟨⟨Z181,(R u78 Z1529 78),(R u124 (R (R Z3100 u92 92) u122 122) 124),Z181⟩,⟨Z547,(R u36 Z1834 36),Z3495,Z547⟩,⟨(R (R Z906 u17 17) u50 50),(R Z2169 u122 122),Z3719,(R (R Z906 u17 17) u50 50)⟩,⟨Z1182,Z2435,Z4050,Z1182⟩⟩,⟨⟨Z403,Z1554,Z3186,Z403⟩,⟨Z606,(R u37 Z1911 37),Z3546,Z606⟩,⟨Z967,(R u124 Z2255 124),Z3763,Z967⟩,⟨(R u57 Z1245 57),(R u114 Z2583 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1363 u28 28) u59 59),(R u114 Z2797 114),Z88⟩,⟨(R u78 Z492 78),(R (R Z1632 u28 28) u64 64),Z3319,(R u78 Z492 78)⟩,⟨Z794,Z2026,Z3615,Z794⟩,⟨Z1076,(R Z2354 u14 14),Z3874,Z1076⟩⟩,⟨⟨Z155,Z1496,(R u121 Z2937 121),Z155⟩,⟨Z522,(R u36 Z1770 36),Z3430,Z522⟩,⟨(R u78 Z815 78),(R u121 Z2106 121),Z3666,(R u78 Z815 78)⟩,⟨(R u21 Z1133 21),(R u63 Z2390 63),Z3923,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u78 Z1536 78),Z3105,(R u78 Z287 78)⟩,⟨Z554,(R (R u36 Z1843 36) u44 44),Z3509,Z554⟩,⟨(R u114 Z924 114),(R (R Z2193 u44 44) u59 59),Z3735,(R u114 Z924 114)⟩,⟨Z1199,(R Z2457 u44 44),Z4070,Z1199⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1562 63),(R Z3207 u122 122),(R u1 Z421 1)⟩,⟨(R Z615 u92 92),Z1958,Z3568,(R Z615 u92 92)⟩,⟨(R (R Z988 u81 81) u115 115),Z2262,Z3787,(R (R Z988 u81 81) u115 115)⟩,⟨(R u121 Z1268 121),(R (R u114 Z2591 114) u122 122),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
