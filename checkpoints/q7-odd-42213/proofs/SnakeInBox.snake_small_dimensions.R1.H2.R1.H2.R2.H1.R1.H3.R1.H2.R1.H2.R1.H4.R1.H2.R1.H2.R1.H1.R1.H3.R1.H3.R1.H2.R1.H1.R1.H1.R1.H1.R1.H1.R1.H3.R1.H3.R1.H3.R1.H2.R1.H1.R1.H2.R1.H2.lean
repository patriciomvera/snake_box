import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2596661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139652339056726) (lf 57349) (lf 57349)) (lf 101716168335497) (lf 14295916691) (lf 3449251)) (node (lf 110511187370119) (lf 483379) (lf 123709890928845) (lf 3408193)) (node (lf 99516339658901) (lf 1597507) (lf 1612345298024710182) (lf 3219847)) (node (lf 121506840682637) (lf 12175328519692063703106) (lf 2023603) (lf 14228414548))) (node (node (lf 1409359877) (lf 1053944579064430754) (lf 120960574963908) (lf 3473689)) (node (lf 3154239495) (lf 846777897163571348) (lf 69825498701903) (lf 3244363)) (node (lf 204823) (lf 117111478853765) (lf 1908937) (lf 92368640737296)) (node (lf 123705863938193) (lf 14832771277) (lf 17181884648) (lf 117659019165736))) (node (node (lf 13221798021) (lf 3288719375) (lf 999917328870719638) (lf 3211559)) (node (lf 10403094675) (lf 12685107379) (lf 1144036915530088654) (lf 3318163)) (node (lf 1253401) (lf 98531217785703672605851654) (lf 130307833036972) (lf 13087473688)) (node (lf 11611218085) (lf 16040714439) (lf 208915397443644) (lf 13422362691))) (node (node (lf 13355901063) (lf 401455) (lf 16846119067) (lf 3375413)) (node (lf 29138736029701) (lf 499757) (lf 1153045214564941984) (lf 3539303)) (node (lf 3959660571) (lf 12101424440460528091144) (lf 202317522370640) (lf 117658213859356)) (node (lf 88859811084653856798556166) (lf 123709085573265) (lf 9445881521099197104318) (lf 117661166649416)))) (node (node (node (node (lf 9518817198302440767492) (lf 139653010145376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 8043744303020015894674) (lf 3358983)) (node (lf 110512261111941) (lf 837768498751226002) (lf 1008927827197329612) (lf 3522881)) (node (lf 117110136316053) (lf 811075) (lf 128108608413863) (lf 3441021)) (node (lf 8117414157133615939724) (lf 1925325) (lf 1859795) (lf 15033720928))) (node (node (lf 2483200005) (lf 4094009381) (lf 120960574849172) (lf 3293467)) (node (lf 113261375774854) (lf 20804157478) (lf 8523604059) (lf 3391829)) (node (lf 5838675991) (lf 13758931077) (lf 893035) (lf 109960827043856)) (node (lf 417827) (lf 13758931085) (lf 17181769912) (lf 15771959336))) (node (node (lf 1543577607) (lf 11879702695) (lf 1794139) (lf 3408169)) (node (lf 12013723795) (lf 12550824091) (lf 193520556818524) (lf 3473761)) (node (lf 153933305790472) (lf 118210990497927) (lf 7449927727) (lf 123155503644696)) (node (lf 12148121765) (lf 53331750412361) (lf 1720444884832075870) (lf 14362001475))) (node (node (lf 40133852209159) (lf 3288670225) (lf 6510321755) (lf 3506485)) (node (lf 46732801187861) (lf 4094009373) (lf 13060772241828601151522) (lf 3408241)) (node (lf 120407060603027) (lf 1477224663142137864) (lf 202317522141232) (lf 15771861020)) (node (lf 783718705347707014) (lf 123709085524113) (lf 17249059040) (lf 15772221512)))) (node (node (node (node (lf 1597573) (lf 17046683755) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 1531274456545771588) (lf 3211535)) (node (lf 110512261243017) (lf 1387137825643986964) (lf 1008927826794610844) (lf 3342663)) (node (lf 117110136283269) (lf 1859779) (lf 9076870068535266394278) (lf 3383707)) (node (lf 6375563287) (lf 1053962173398220994) (lf 2089207) (lf 1925283))) (node (node (lf 9463472261) (lf 12685025453) (lf 1540282755446358086) (lf 3490077)) (node (lf 7674638247921714299016) (lf 170427658059798) (lf 123710025195735) (lf 3539285)) (node (lf 5838659591) (lf 47834058006599) (lf 1941739) (lf 126453501706256)) (node (lf 1466531) (lf 6376005711) (lf 1007675) (lf 109963242962996))) (node (node (lf 4765048839) (lf 11745419407) (lf 14967087323) (lf 3522857)) (node (lf 1220629) (lf 4094124085) (lf 123710025212113) (lf 3228003)) (node (lf 101715094462601) (lf 127007486173319) (lf 69826438291503) (lf 139648178307096)) (node (lf 3154452519) (lf 5436448841) (lf 141304358985967) (lf 15435874371))) (node (node (lf 40134925950981) (lf 97318524493969) (lf 6510321749) (lf 3424567)) (node (lf 83418980840616371454885892) (lf 103916332482716) (lf 129757943185572) (lf 3539313)) (node (lf 1286173) (lf 128107132035271) (lf 1007667) (lf 12080021539)) (node (lf 10920688686960707141640) (lf 1728595) (lf 3252619) (lf 126458065109076)))) (node (node (node (lf 1335443) (lf 1433763) (lf 1531274456545656852) (lf 3293461)) (node (lf 86321394720901) (lf 103916265447589) (lf 6510338139) (lf 3457353)) (node (lf 1677910035) (lf 11953832472922519257092) (lf 15638257865) (lf 3506559)) (node (lf 157236471218190) (lf 6241755205) (lf 16577781975) (lf 11274838056))) (node (node (lf 11074117765) (lf 15906218149) (lf 12617996332616565440534) (lf 3522847)) (node (lf 1543675923) (lf 12416524441) (lf 140202833862863) (lf 3473751)) (node (lf 118207768879239) (lf 56629748359175) (lf 1941613) (lf 10939990040)) (node (lf 29139809902597) (lf 14027448519) (lf 17114816699) (lf 126455917625396))) (node (node (lf 13355786375) (lf 1450033) (lf 14967070931) (lf 3260715)) (node (lf 29139004465171) (lf 4094074925) (lf 141302345474257) (lf 3408231)) (node (lf 828746454143238280) (lf 8486466157489704943750) (lf 131407143362735) (lf 10469531676)) (node (lf 56627600613383) (lf 53331750363153) (lf 141304358887615) (lf 1597547))) (node (node (lf 40134926082057) (lf 1466419) (lf 6241820701) (lf 3359035)) (node (lf 99516339626131) (lf 2621500) (lf 1892455) (lf 3539315)) (node (lf 10478164998020038606860) (lf 1044949476249747592) (lf 1666398938913718322) (lf 1597603)) (node (lf 1333091880732491784) (lf 6107619411) (lf 3326211) (lf 123159664394326))))) (node (node (node (node (node (lf 155655) (lf 126458870415456) (lf 155655) (lf 155655)) (lf 101716168319113) (lf 14698602707) (lf 3482023)) (node (lf 84122371432581) (lf 417811) (lf 123709890928797) (lf 3440961)) (node (lf 117108525703317) (lf 565315) (lf 1612349146650951718) (lf 3375485)) (node (lf 6936696433977169445004) (lf 1695949) (lf 2056419) (lf 14362001443))) (node (node (lf 2483101701) (lf 3288703013) (lf 120960574963860) (lf 3490073)) (node (lf 5301985295) (lf 828761849185206420) (lf 6510338127) (lf 3293515)) (node (lf 5838675991) (lf 13490495621) (lf 1908905) (lf 98965710602256)) (node (lf 123705863905425) (lf 15906513101) (lf 140753999036600) (lf 123156577386536))) (node (node (lf 7231862348606289805445) (lf 3154436111) (lf 1108007568553951382) (lf 3227943)) (node (lf 12013707411) (lf 12685107355) (lf 1843297) (lf 3375457)) (node (lf 13745439023113) (lf 118211393167559) (lf 1957999) (lf 109961363914776)) (node (lf 99517145063557) (lf 16040845519) (lf 208915397312572) (lf 13423370312))) (node (node (lf 13356032135) (lf 3288703017) (lf 9224371956933029675162) (lf 3391797)) (node (lf 46730922074117) (lf 499741) (lf 1153045214564843680) (lf 3211631)) (node (lf 6107144219) (lf 12101424440460528091144) (lf 202317522370608) (lf 123155772080156)) (node (lf 127005338443943) (lf 123709085556937) (lf 9445881518900173848766) (lf 123158724870216)))) (node (node (node (node (lf 1106053) (lf 15435915366) (lf 1106053) (lf 1106053)) (lf 8560118009301034123400) (lf 1744981) (lf 3383707)) (node (lf 92919001391241) (lf 1482805) (lf 1008927827197329564) (lf 3547567)) (node (lf 99516339626117) (lf 1614019) (lf 127008828350631) (lf 3506557)) (node (lf 8117414155484147122316) (lf 1695939) (lf 1859763) (lf 15435874339))) (node (node (lf 4630683653) (lf 7315234853) (lf 1761367) (lf 3326235)) (node (lf 44533509398537) (lf 20804157462) (lf 69825364418639) (lf 3424597)) (node (lf 188435) (lf 14295801989) (lf 909419) (lf 116557896908816)) (node (lf 811043) (lf 15906611405) (lf 2056315) (lf 139649252048936))) (node (node (lf 2617319431) (lf 11879702671) (lf 6376104027) (lf 3424553)) (node (lf 12013756563) (lf 16845856923) (lf 1585320401457348688) (lf 3490145)) (node (lf 153933305774088) (lf 127007083520135) (lf 8523735119) (lf 126454038577176)) (node (lf 12148056197) (lf 5436465225) (lf 210015244730478) (lf 14362894422))) (node (node (lf 40134925950983) (lf 401449) (lf 6241869909) (lf 3522869)) (node (lf 46732801122309) (lf 103916399665309) (lf 1892579) (lf 3441009)) (node (lf 102265051635858) (lf 114912455614661) (lf 202317387923504) (lf 139648446742556)) (node (lf 1035923583015338118) (lf 1008921229322191048) (lf 3162371) (lf 139651399532616)))) (node (node (node (node (lf 1204359) (lf 17047576702) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 1531274456545771540) (lf 3178773)) (node (lf 7379454313395251101828) (lf 1387141674136010772) (lf 1826911) (lf 3375433)) (node (lf 6641530511650192507012) (lf 1613893) (lf 9076843046387410583718) (lf 3408255)) (node (lf 6375530511) (lf 1679437) (lf 2023655) (lf 17046683683))) (node (node (lf 10000343173) (lf 15906250925) (lf 1540282755446358038) (lf 3522845)) (node (lf 7674638256168252850316) (lf 101716973658265) (lf 140202833862875) (lf 3359063)) (node (lf 712727) (lf 56630151028807) (lf 1958123) (lf 139647641436176)) (node (lf 1859747) (lf 6375989319) (lf 8523833435) (lf 116560312827956))) (node (node (lf 79187223900077411688054791) (lf 16040452263) (lf 14832853203) (lf 3162411)) (node (lf 15944596496403) (lf 4094124061) (lf 141302345490653) (lf 3309923)) (node (lf 101715631349909) (lf 127008023044231) (lf 110621361574202983892762670) (lf 10940022812)) (node (lf 56628003282983) (lf 6510223437) (lf 141304358985951) (lf 15436636262))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 6510321741) (lf 3473719)) (node (lf 86321931657363) (lf 12819316910) (lf 127558517031076) (lf 3359091)) (node (lf 51129237069845) (lf 1044949476249747652) (lf 811091) (lf 12080930868)) (node (lf 1333091880732508196) (lf 5839167571) (lf 3260675) (lf 14227955796)))) (node (node (node (lf 1597587) (lf 1532079) (lf 121510330785989) (lf 3375385)) (node (lf 112710479126669) (lf 101716973625493) (lf 53332690001999) (lf 3490121)) (node (lf 1677910035) (lf 117111747322053) (lf 15638257833) (lf 3539327)) (node (lf 157236471185422) (lf 7315497029) (lf 17249001705) (lf 13087604776))) (node (node (lf 13221601413) (lf 15906349229) (lf 118211661586583) (lf 3178789)) (node (lf 1812111379) (lf 101716906541208) (lf 140202699612375) (lf 3490135)) (node (lf 83573018345606) (lf 56630687948871) (lf 893005) (lf 92369177608216)) (node (lf 10773132750418941878306) (lf 14966989007) (lf 1144052309766652090) (lf 12080472116))) (node (node (lf 11208351879) (lf 3288719401) (lf 16846151899) (lf 3309867)) (node (lf 46732801122323) (lf 4094074909) (lf 141302345474209) (lf 3424615)) (node (lf 828750302635278472) (lf 1646665) (lf 1076488969238724782) (lf 13087506460)) (node (lf 3154436103) (lf 5436416017) (lf 9445881521099734106334) (lf 17046683715))) (node (node (lf 79791760605864921497911300) (lf 434227) (lf 123709890978005) (lf 3391803)) (node (lf 117108525670547) (lf 21475328048) (lf 61029808136231) (lf 3252619)) (node (lf 10478164998020038557708) (lf 1044949476249731208) (lf 2056439) (lf 13422362659)) (node (lf 101716168335525) (lf 5839151123) (lf 3350935) (lf 126458199326806))))) (node (node (node (node (node (lf 548871) (lf 15033262176) (lf 548871) (lf 548871)) (lf 8560118009301034123428) (lf 14430134419) (lf 3514795)) (node (lf 92919001325701) (lf 12550840499) (lf 123709890863261) (lf 3473729)) (node (lf 99516071190661) (lf 581699) (lf 13208364209366475784230) (lf 3391869)) (node (lf 8117288054694580748428) (lf 1679555) (lf 2056403) (lf 14362632278))) (node (node (lf 4630585349) (lf 4094042157) (lf 117112082825364) (lf 3522841)) (node (lf 9961593105863934074886) (lf 846776247694688404) (lf 8523620447) (lf 3342667)) (node (lf 1677910023) (lf 14295867589) (lf 15638012073) (lf 9664225296)) (node (lf 303139) (lf 14832738501) (lf 17181884600) (lf 126455112319016))) (node (node (lf 1105927) (lf 7449468967) (lf 1108003719927611542) (lf 3309863)) (node (lf 14161191059) (lf 12819325083) (lf 53332690051153) (lf 3408225)) (node (lf 153933305790484) (lf 127007486189767) (lf 8523735143) (lf 116558433779736)) (node (lf 12148088997) (lf 16040714383) (lf 208914457788476) (lf 14227767363))) (node (node (lf 1122313) (lf 3288703017) (lf 1810525) (lf 3424565)) (node (lf 46732801155093) (lf 4094074925) (lf 1153045214430625952) (lf 3285391)) (node (lf 10404369013426366930962) (lf 1477220814650114056) (lf 1657385143260282928) (lf 126454307012636)) (node (lf 127004935774343) (lf 114912724066449) (lf 9408965512754617893054) (lf 126457259802696)))) (node (node (node (node (lf 1204357) (lf 15772467302) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 51132995624981) (lf 3178761)) (node (lf 110511187435657) (lf 1387141674136125476) (lf 1008927827197264028) (lf 3178821)) (node (lf 117108525670533) (lf 1630403) (lf 131407143297191) (lf 3539325)) (node (lf 8117414157133615890572) (lf 1794255) (lf 1728691) (lf 15436374118))) (node (node (lf 4630814725) (lf 7315234829) (lf 52232641470487) (lf 3391773)) (node (lf 6493974569610265067656) (lf 170427658059798) (lf 8523604055) (lf 3473749)) (node (lf 5838659603) (lf 7822338331541218279556) (lf 876643) (lf 117657408552976)) (node (lf 1351843) (lf 15906480269) (lf 1040507) (lf 12080144436))) (node (node (lf 4764803079) (lf 16040468655) (lf 6376087635) (lf 3457321)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 193520556818512) (lf 3514795)) (node (lf 101715094462613) (lf 127008023109831) (lf 8523735087) (lf 10201423896)) (node (lf 6641602578041397330052) (lf 6510223439) (lf 210015244730462) (lf 15033172035))) (node (node (lf 22541666164741) (lf 3288670225) (lf 6241869853) (lf 3359031)) (node (lf 83417800140907063963435012) (lf 103915996946589) (lf 15637979301) (lf 3457393)) (node (lf 119857237680274) (lf 128106595147973) (lf 1007715) (lf 11274616867)) (node (lf 1384489) (lf 941365585509941392) (lf 3187075) (lf 117661971955796)))) (node (node (node (lf 1335431) (lf 1532077) (lf 1531270608053633044) (lf 3227925)) (node (lf 7379454317793297612932) (lf 101716973740197) (lf 53332690034775) (lf 3408201)) (node (lf 7822122132367603810436) (lf 46734412161093) (lf 9076870067985174806694) (lf 3441023)) (node (lf 157231907782670) (lf 5436448837) (lf 2023639) (lf 17046986878))) (node (node (lf 11074084997) (lf 12684992677) (lf 1540278906820018198) (lf 3359007)) (node (lf 7674638256168252850312) (lf 12416622761) (lf 123710025162959) (lf 3408215)) (node (lf 5838659591) (lf 56630687899719) (lf 1925347) (lf 85772107743256)) (node (lf 1351717) (lf 7449862223) (lf 8523833403) (lf 117659824472116))) (node (node (lf 10134560903) (lf 16040583343) (lf 16846135515) (lf 3195179)) (node (lf 29138736029715) (lf 499771) (lf 141302345490641) (lf 3342691)) (node (lf 720660063086346376) (lf 7896134315035445444742) (lf 140203773452495) (lf 92369446043676)) (node (lf 2751782919) (lf 53331750395921) (lf 141304358953199) (lf 876611))) (node (node (lf 40133852274697) (lf 97318457409704) (lf 6510321693) (lf 3506487)) (node (lf 99516071190675) (lf 21475328048) (lf 129757540286628) (lf 3391859)) (node (lf 51131384569877) (lf 936859236700815496) (lf 811059) (lf 548899)) (node (lf 1333088032240467976) (lf 6107603027) (lf 3293443) (lf 15772319828)))) (node (node (node (lf 873787397950718084) (lf 1925295) (lf 117112149942421) (lf 3408153)) (node (lf 112710479093893) (lf 103915996881045) (lf 69825498701911) (lf 3539273)) (node (lf 47830433718291) (lf 13758963909) (lf 15638257865) (lf 83572547584016)) (node (lf 88521223381137) (lf 7315628109) (lf 17249001657) (lf 109962437656616))) (node (node (lf 11074183301) (lf 15906218125) (lf 122609976533143) (lf 3227941)) (node (lf 1812127763) (lf 1531963) (lf 140202699579599) (lf 3539287)) (node (lf 117657945956498) (lf 56630687883271) (lf 892973) (lf 98966247473176)) (node (lf 10773096719422698307588) (lf 16040730831) (lf 7315628093) (lf 15772057652))) (node (node (lf 13355835527) (lf 3288719401) (lf 14967070875) (lf 3326251)) (node (lf 29139004497941) (lf 499765) (lf 1153045214564942032) (lf 3457383)) (node (lf 828750302635262088) (lf 40136939708425) (lf 1144045712696787118) (lf 109961632350236)) (node (lf 6912598055) (lf 6510223377) (lf 9445881521099734106302) (lf 17047249022))) (node (node (lf 110510650499207) (lf 3959857203) (lf 123709890977949) (lf 3350935)) (node (lf 117110136283283) (lf 2621488) (lf 1612349146651181126) (lf 3449251)) (node (lf 121506840682651) (lf 647235) (lf 2023651) (lf 13423108168)) (node (lf 92919941079177) (lf 14430150867) (lf 3375365) (lf 14362173526))))) (node (node (node (node (node (lf 548883) (lf 15772418144) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 14698569875) (lf 3547567)) (node (lf 110511187370117) (lf 12148170899) (lf 121510330736797) (lf 3506497)) (node (lf 117108257235077) (lf 680003) (lf 131407277777095) (lf 3416479)) (node (lf 8117414157133615939732) (lf 1794253) (lf 2056371) (lf 15033172003))) (node (node (lf 4630618117) (lf 7315267629) (lf 990909030104334484) (lf 3277083)) (node (lf 113809185431687) (lf 846777897163456660) (lf 69825364451415) (lf 3375445)) (node (lf 47830433718279) (lf 117111747289221) (lf 15638012073) (lf 13087408144)) (node (lf 319523) (lf 15906480325) (lf 16510681272) (lf 11275165736))) (node (node (lf 1006706695) (lf 11142328842871013425166) (lf 1108007568553853078) (lf 3375401)) (node (lf 10403111059) (lf 16845889723) (lf 1585320401457348688) (lf 3440993)) (node (lf 1261021641035644936) (lf 127008023060679) (lf 7449927759) (lf 117657945423896)) (node (lf 11342749829) (lf 1712209) (lf 2089087) (lf 14228676692))) (node (node (lf 22541666164743) (lf 401453) (lf 53332555817045) (lf 3473717)) (node (lf 29139004465157) (lf 4094074909) (lf 1859683) (lf 3375473)) (node (lf 102814874558611) (lf 1477224663142154248) (lf 1657385143260282928) (lf 10469859356)) (node (lf 127005338427527) (lf 123709085556881) (lf 17249067233) (lf 13422649416)))) (node (node (node (node (lf 1335429) (lf 139653412798566) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 51132995510293) (lf 3227913)) (node (lf 110512261177481) (lf 1387141674136125460) (lf 995415378645057692) (lf 3227975)) (node (lf 117110136348821) (lf 1728707) (lf 9076870068535266394310) (lf 3359103)) (node (lf 1812127759) (lf 1794243) (lf 1126035161941164210) (lf 1335403))) (node (node (lf 78582687194285503361908741) (lf 11879686309) (lf 52232641372183) (lf 3440925)) (node (lf 7674566190327676371080) (lf 20804059158) (lf 8523604047) (lf 3490133)) (node (lf 188423) (lf 1630279) (lf 1007723) (lf 123154966773776)) (node (lf 1368227) (lf 1695823) (lf 1007707) (lf 13087703092))) (node (node (lf 2617434119) (lf 12819226791) (lf 104576584825608357357961242) (lf 3506473)) (node (lf 7748434236364146507923) (lf 1548349) (lf 193520556802128) (lf 3539297)) (node (lf 101715631349911) (lf 118211393151111) (lf 69826438291535) (lf 15771828248)) (node (lf 1368103) (lf 53331750395977) (lf 210015244632158) (lf 15033983072))) (node (node (lf 40133852209157) (lf 401425) (lf 53332555767885) (lf 3408183)) (node (lf 83418980732527781374738436) (lf 103916332548268) (lf 129757943185604) (lf 3482023)) (node (lf 119859250946194) (lf 110514274869385) (lf 1007699) (lf 11275624488)) (node (lf 26940786663461) (lf 1008921229322190992) (lf 3227907) (lf 123159530176596)))) (node (node (node (lf 1597575) (lf 1925293) (lf 12544200348022960848916) (lf 3277077)) (node (lf 1155085) (lf 101716973740181) (lf 69825498701915) (lf 3424585)) (node (lf 1237015) (lf 46734143692805) (lf 1908967) (lf 3473791)) (node (lf 157236471218198) (lf 7315529805) (lf 17114783959) (lf 98967321215016))) (node (node (lf 13221568645) (lf 11611185293) (lf 1540282755446259734) (lf 3490079)) (node (lf 7674638256168252833928) (lf 12416622745) (lf 140202833862871) (lf 3424599)) (node (lf 118207768879251) (lf 47833655336967) (lf 2056427) (lf 10200834072)) (node (lf 29140078370853) (lf 6375989263) (lf 17114816731) (lf 123157382692916))) (node (node (lf 11208302727) (lf 16040452239) (lf 14832853147) (lf 3244331)) (node (lf 46730922074131) (lf 4094124085) (lf 141302345490593) (lf 3359079)) (node (lf 828750302635278484) (lf 8486430125394151096454) (lf 140203773452463) (lf 98966515908636)) (node (lf 6912548903) (lf 6510223433) (lf 141304358887647) (lf 1925187))) (node (node (lf 40134926016521) (lf 97318457409680) (lf 6241820749) (lf 3522871)) (node (lf 117108257235091) (lf 21475328048) (lf 129757942939812) (lf 3506547)) (node (lf 10478164998020038606868) (lf 1044945627757707400) (lf 679987) (lf 1335363)) (node (lf 1333091880732508168) (lf 5704933395) (lf 3318163) (lf 139652204838996)))) (node (node (node (lf 872488965) (lf 1532067) (lf 121510330671253) (lf 3424537)) (node (lf 918828892453707908) (lf 846777897163571364) (lf 6510338135) (lf 3162443)) (node (lf 1677910023) (lf 14295834821) (lf 15638257833) (lf 10939924496)) (node (lf 123705863938201) (lf 14027432133) (lf 17248886969) (lf 116559507521576))) (node (node (lf 13221666949) (lf 1433647) (lf 1108007568553951430) (lf 3309861)) (node (lf 10134659219) (lf 11585104750433446281242) (lf 1144037465621479630) (lf 3391835)) (node (lf 117657945956486) (lf 98530627489893313900199942) (lf 15906480301) (lf 10201096216)) (node (lf 10773132750418740527108) (lf 14966972615) (lf 208915397443676) (lf 139650057355316))) (node (node (lf 11208417415) (lf 3288719377) (lf 14698569883) (lf 3457327)) (node (lf 46731190542357) (lf 4094009373) (lf 1013431976714698912) (lf 3506535)) (node (lf 1269787) (lf 1477224663142154308) (lf 7449976881) (lf 116558702215196)) (node (lf 6912532487) (lf 123709085573321) (lf 9445881521099733975230) (lf 116561655005256))) (node (node (lf 92919001325703) (lf 3557187603) (lf 121510733455517) (lf 3375425)) (node (lf 86321931657349) (lf 21475328048) (lf 1612349146651181094) (lf 3187075)) (node (lf 121508719730843) (lf 745539) (lf 2023635) (lf 14227767331)) (node (lf 101716705222823) (lf 14698586323) (lf 3416479) (lf 15772336214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c240ac3350861 0x1b1a40bc33b0936 0x206e30f88198dfa 0x70e08581c3054d) (w 0x10ca40ec5ad0b99 0x8dc0c1481f87e6 0x15bc2084821846a 0x15bc2e648238b7e)) (q (w 0x204043801c904b 0x182c3598436904f 0x10da414c1490c36 0x394147482b893e) (w 0x10fa417c27b105b 0x1aca418c597097a 0x20d634988338e22 0x186c41bc7110cd9))) (q (q (w 0x9ec0a282ab1073 0x129440e483b81ca 0x20fe3838704907b 0x1b400448418d8a) (w 0x744154484380ce 0x18ec32b81bd041e 0x17ac2f785ed0be2 0x4a40a248458012)) (q (w 0x21262a285ca908f 0xe4404f80a70161 0x15fc2c285da814f 0x634161816e9097) (w 0x20cc30d484d830a 0x21462b882aa909f 0x1c5433a88538b9a 0x1adc35d86010c0a)))) (q (q (q (w 0x215e2bb843290ab 0x108c01f80fb0039 0x9ec15540fb8842 0x104a42dc13310b3) (w 0x165c221485d87e6 0x110c2cc835690bf 0x1c4438748618882 0x1734432c70310c7)) (q (w 0x219e2d684ad0b86 0xfcc434c1330869 0x12b442a843290d7 0x21be1f9813310db) (w 0x1106220857f088d 0x1092223c4b50686 0xa3a438c1110642 0x21ce2bb82db01ba))) (q (q (w 0x169a415c1231055 0x1c1c3164875856a 0x21de08484228c5b 0xae443cc5270b51) (w 0x1acc38886a690f7 0x199437e862e90fb 0x21fe38386808c5f 0x1c3c440c7110d85)) (q (w 0x15e2442c4cd1107 0x1992379c60b0de6 0x1bbc35c48878dfa 0x20dc33048898dba) (w 0x223638386a89117 0x14843a1488f8d8a 0x224e29284ee9123 0x10c4440c8810d65))))) (q (q (q (q (w 0x225e1a38512912b 0x1a1c44cc6cd0d95 0x198a44ec4cd1137 0x2264265489f90fe) (w 0x1112451c7191143 0x1bf435548a5868e 0x22a618d8420914f 0x22ae15b82b90f2d)) (q (w 0x19fa456c2b510f1 0x20dc33f48af8e22 0x22ce15c87549163 0x22d63ab81090ebd) (w 0x10a245bc5810541 0x9ec14848b98636 0x16442ca88009177 0x1e7c0848796917b))) (q (q (w 0x18c63028630917f 0x23063df81090fed 0xe0432d86c10d45 0x16542d248c3841e) (w 0x231e14382a0918b 0x3f400e48c981fa 0x233629385a69197 0x197610785fb0cb9)) (q (w 0x10c2467c3fd0845 0x1b142674825904a 0x40408187b291a3 0x121c1c848b5916a) (w 0x226c17e48d388fe 0xe7c1bc48d5899a 0x1c1c33148d786ee 0x1abc366866891b3)))) (q (q (q (w 0x237637786ac91b7 0x1c3a46fc88f099d 0x238617e88af915e 0x1062471c89f05fd) (w 0x1b3435748e591be 0x23a615a85a291cf 0x1732475c7110dad 0x196c10745b38b66)) (q (w 0x23be2c885a491db 0xe42478c2b90f45 0x118a479c451074a 0x212247ac40702d2) (w 0x4dc00e48f7915e 0x11d40bd48f98272 0x23ee45882f882f7 0x163c064832b0039))) (q (q (w 0x10941d2839108aa 0x23f63f481af0846 0x7401f803d09e5 0x6bc43088fd017e) (w 0x221c38448fd87fa 0x3ee46980fa910f 0x232a443c8870b85 0xe9427748cb8222)) (q (w 0x1fa422883910756 0x116c192839091a7 0xfc00e80c30b1e 0x23f446984230842) (w 0x1fa41aa87df07fa 0x18c0d78593061a 0xa92061c50b0a12 0xe84178837b006a)))))) (q (q (q (q (q (w 0xe4400e831b0852 0x234e2c683ff0802 0xe4414384550b1d 0x108c190831b003a) (w 0x234e46588d3084a 0x121c18d810d0851 0xffc2008391003a 0x121c45c48fd81f6)) (q (w 0x23fe1ff83911173 0xc6c1bd83a10851 0xffc2008391104e 0x240618f8424904f) (w 0x72413c30d104e 0x209c481c10701ee 0x9ac17f4827861a 0x241e29c84f0920b))) (q (q (w 0x1941bd4909836a 0x243619584249217 0x3ec19384550919 0x108a487c4250846) (w 0x240c479c42511e6 0x116c2e985ba9207 0x1c0a2e9c21d0436 0x240c2214911906e)) (q (w 0x2444154491387fa 0x13ba488c5ad0b86 0xfac1cf89158746 0x1d1415b87b2922f) (w 0x53448788f89233 0x24242b548f987fa 0x124c2e6490f83e6 0xaa408b857110c2)))) (q (q (q (w 0x182c336870f055e 0x1082430c2fd0cfe 0x23ec154491b864a 0x247e34082f8923b) (w 0x248616d827b1239 0xbe443fc87f0e09 0x198c38386489247 0x249e07f815c924b)) (q (w 0x24a632586fd0d05 0xe9c2a0492b85fe 0x6bc1a28826925b 0x13ca413c50900c6) (w 0x43c47f492f863e 0x84410d88d301f6 0x73c49048d383d2 0xad446948ff8e7a))) (q (q (w 0x23fc469c5a7035e 0xc341a288fd0e6a 0x142403181af0b26 0x7247fc74f0a16) (w 0x108c221803f017e 0xff422a845b0842 0xf5c135890e9243 0x24c60da81f2921f)) (q (w 0xc341aa83fd01f5 0xd7a499c063035e 0x1aec41249358626 0x19d430086050e2a) (w 0x209624e82a90ce2 0x24de13d82dd1239 0x243a49cc1cf0e7a 0x1804301864b0dda))))) (q (q (q (q (w 0x13c2301c6830d0a 0x9ac0f9890f836a 0xc4c14d84249277 0x1a6c2b5835f120e) (w 0x193c30086050dd6 0x17942c2893b0c96 0xcbc1c183bf0a82 0x24ee13583d70e9e)) (q (w 0x1cd449ec2e305fd 0x9ac301893b1266 0x1cec3a1874f039e 0xad40f4824f0422) (w 0x24ee03181af0b4e 0xc341aa83fd10c1 0x1ada430c063039e 0x24fe38a86b78dfa))) (q (q (w 0x15dc2e689418862 0x209624e88250ae2 0x1d1c1a6826b10c1 0x1cec49d8751104a) (w 0xcbc2d38939056a 0x143428481cf0b26 0x1a5a430c8ff0a16 0x24e636388ff8dfa)) (q (w 0x250e266893b86ce 0x1c54338c6fd0ce1 0x251e2e682a9128b 0x20f24a4c1330559) (w 0x1c724a5c60b0e1e 0x1bec2f7494d80ee 0x25460048657129f 0x254e29c831309dd)))) (q (q (q (w 0x13bc27982390a81 0x59e0b3818a92ab 0x1a824abc6fd0c95 0x253e1c08009129e) (w 0x25662ff87050b85 0x25524adc8410b85 0x9ec146495d8656 0x258638285c092bf)) (q (w 0x13ba4b1c49d0861 0x237c20849658a72 0x11c43a789550626 0x1c1c34a49678e8a) (w 0xf5c4b349698d52 0xd541c1874507e6 0x1424031830d0856 0x259e1ad88610a16))) (q (q (w 0x13c24b5c27b0551 0x220c2e6496d838a 0x25be25284cd1107 0x33a2fcc5fb0bf1) (w 0x8cc49640cf850e 0x714278820d09e6 0x16dc2c745fb856a 0x8542f48289125b)) (q (w 0x100c196800d0a82 0x25c62fd839112aa 0x13cc4b9c1fb0b4d 0xc344b883a712eb) (w 0x13c24bbc1af0986 0xd6c3a7897712e6 0x15bc48385be92e7 0x17fc35487050822))))))) (q (q (q (q (q (q (w 0x1940fe83610d2a 0x1d14238832f12e6 0x7f4189897483fb 0x16fc4a5870283fb) (w 0xf5c0fe49738a72 0xd3428585090b26 0x7a20fec8610e8e 0x25de0318975835e)) (q (w 0x180e135860305f9 0x228e41e84a51145 0x142c28481cf0c05 0x7f64b381fd0e76) (w 0x1aea301c6c50991 0x25e633a89678d9a 0x16fc2b882a90862 0x1c0c208831312ca))) (q (q (w 0x11c41f9832f0d4e 0x182c359843092f7 0x25ee19783f312f6 0xc662f6868d0631) (w 0x25ea346c3810d3e 0x142c28481cf093e 0x7f43a183470e8e 0x231a0fec8610e8a)) (q (w 0x70c00e869f81f2 0x231e4b285be90c3 0x170a4bdc31309e5 0x12944a3497d8b5a) (w 0x2104267497f8b5a 0x26062c985a09083 0x7f60fe89838a12 0x13244c2c89b05f1)))) (q (q (q (w 0x225644a84c8930f 0xbe24c4c9230b85 0x262e147889f913e 0x2636305866d12d5) (w 0x13224c7c3d7099d 0x2204264495b92b6 0x1702415c82b1323 0x9ac17e4907920e)) (q (w 0x181433a885a9327 0x7fc0f449958d76 0x16e411041ff8492 0x266643f85c0932f) (w 0xab24cdc2dd05fe 0x14f42e0499d92f2 0x25862ff8960933f 0x193c4d0c6cd0d35))) (q (q (w 0xf5c0fb83671347 0x157c2e049a584d6 0x18963038624934f 0x1c224d4c0df0ead) (w 0x16fc20c88a7914e 0x13c427985390626 0x170c2b784129357 0x181438486af135b)) (q (w 0x199633286690c02 0x26be2f885ef0011 0x15dc30086ab0825 0x19942e1828f0e12) (w 0x16fc4a984188d57 0x10644b4836092a7 0x26c62b882ac92d3 0x7324d9c0730291))))) (q (q (q (q (w 0xb7435549b58082 0xe6c2df49b781ca 0x133c40c864a8737 0x194630386509033) (w 0xaa433bc6070ced 0x133c49c83609373 0x26f6143801c9377 0xd9a0e1c2a10386)) (q (w 0x270603c89bf87ae 0x13ba45dc0e51175 0x270e23885ad12e6 0xd842bb81430559) (w 0x1ec41eb88a2938b 0x181c33548a388e2 0x6d435888bb0cd7 0x228c07289ab0832))) (q (q (w 0x270c18984710b5a 0x25464a8820e9147 0xd1c28585091145 0x72c4de48a383fa) (w 0xcb24dec2a70542 0x13c42798037074e 0x7a24e1c1c50bf6 0xe1c2c785bb0436)) (q (w 0x741968405050e 0xc3427784f10082 0x25ca4e3c063035e 0x271a4b9c5ad08e2) (w 0x1040e2832d0712 0x228c4b984ef09e2 0x14242c9830d0b8e 0x228e1a3840b0a16)))) (q (q (q (w 0x269240cc81903e1 0xf7440c497380f2 0x25cc394826b00e6 0xf5c03a89ba9033) (w 0x2c440c879d0e42 0x16e411082510492 0xe7c1d4858f138e 0x25420282870712)) (q (w 0x7140e4801d065a 0x13c41898041036a 0x6bc197830d09de 0x1e721c4c063039e) (w 0x2c440c84cf07ae 0xeb41d182510492 0x6bc2dc85410442 0x1eaa2dcc531039e))) (q (q (w 0x1b142dc87eb1382 0x16fc38285ff0d2a 0x1014143858f0b56 0x7240e5801d012a) (w 0x6bc197830d036a 0x15022dcc53900c6 0x13cc1d381e90422 0xe2429889c30b72)) (q (w 0xe2603181af061a 0xa3a2dcc1b512f5 0x25ee2b886658cca 0x26de4db82dd01ca) (w 0x26dc3d849bb8f2e 0x26ee23889bb12e6 0x231a4e1c471136d 0x239420983130ade)))))) (q (q (q (q (q (w 0x1b142ff87050d52 0x59a463c471099e 0x1714110801d059e 0x8e40e383ab075a) (w 0x13bc27989550a72 0xc4c4e2841082cf 0x34406f875702ce 0x1aa43828697118e)) (q (w 0x182c2ff86010cda 0x133c36186c50d8e 0x270c3d887bd07ae 0x11c403181af061a) (w 0x78c19781cf1376 0xcbc45183891376 0x142c28481cf0b26 0x11c41a3840b03fa))) (q (q (w 0xe261eb835e82cf 0xaa2451c657041d 0x1a841c048c78aea 0xbb417582208d43) (w 0x70e15a81c305d7 0x170a176c87f0b89 0x1c1420888e58ade 0x1bb24ddc5ff0d52)) (q (w 0x271636486ed8dde 0x17924e3c4cf0ad6 0x24e41af49c98926 0x13cc1d389709273) (w 0x6bc0fd820109e2 0x1c1c30e49718b4e 0x181c37849cb8cc6 0x252303c6890ad6)))) (q (q (q (w 0x164c2d349cd806a 0x20ee090883a939f 0x18844e8c6ef0d31 0x26a607289a893a7) (w 0x52a4eac0cb0511 0x15c42e649d793a6 0x19b438782a913b3 0xf74394470f8c16)) (q (w 0x1a0c17e49db87ae 0x1e403a872093bb 0x1e44eb89be93bf 0x275e09082ae937f) (w 0x5224b4c0df12d1 0x18724f0c2af1072 0x17ac00449e3911a 0xad443045ed8bda))) (q (q (w 0x181433a82ae90c3 0x4a421a89e58d76 0x27a6377864c93cf 0xc642f549eb8c42) (w 0x213c21a43198012 0x17ae1f98129108e 0x9ec4cec99d0869 0x127c41549ed8252)) (q (w 0x265e29b89969057 0x170c26485ab1391 0x17fc30287050d96 0x181617f86810d0e) (w 0x27261f984711129 0x27be20989e30289 0x27c6238832f1055 0x17a24e1c9c303f9))))) (q (q (q (q (w 0x164c43a49f38986 0x270c3da89f58a12 0x27de0fe816713e2 0x5140a5811b1085) (w 0x1aa4382895293f3 0x17bc4fc861d0bfe 0xb5410786570be2 0x27cc135860505c2)) (q (w 0x1ff43c187c908e2 0x17fc249860292a7 0x104c40086a90bca 0x254c2b785ab0b5a) (w 0x1e8411f824f08e2 0x6bc2c989f703d2 0x142c286850900c6 0x7f40b3898313e2))) (q (q (w 0x6bc0e181e88c07 0x254e18984108387 0x170c29c856f09de 0x27de38286a90b8a) (w 0xe044b283f512a5 0x254e3fe87c9072e 0xedc4a989b10b7d 0x1b1c02984c9099e)) (q (w 0x182c30086090cda 0x4940a4861b0c3e 0x17bc35188430012 0x195c32d85f10bee) (w 0x27dc17082d5041e 0x1f2423886a90e0a 0x522029c7fd0f06 0x210c00483b7824a)))) (q (q (q (w 0x83c32b85f10bde 0x1a0448282e105aa 0x1e8402985ff0c3a 0x1d840e1823f03c6) (w 0x34406b80e301be 0x1ffc4e187b50c06 0x27c43e487830ffa 0x18c0e7832f061a)) (q (w 0x59c0fe850b0a12 0x59e37e861e80a7 0x3440a241c38d06 0x48c4f245f1822e) (w 0x7fe0d781fe8bef 0x108a300c27b0559 0x51426780d108ca 0x1f82301c61b0d86))) (q (q (w 0x2002304c7a112e6 0xd14469461f893e 0x14240318593061a 0x15dc156465b8a16) (w 0x17dc33688d3886a 0x16141eb86030c16 0x20941df87ab0bca 0xc343d083550252)) (q (w 0x24722fbc79d065e 0xe4422a858f04f2 0x10943aa83a505c6 0xd341fe80fb0846) (w 0x18c0e781af061a 0x93c2fb87a90a16 0x164c3d4865b03d2 0x232c0fe850d039e)))))))) (q (q (q (q (q (q (q (w 0x27d418681af00c6 0x180e19584f28bef 0x10d24a9c287003a 0x1acc46949658aee) (w 0x19fc48246b38cda 0x4a4359860b11a7 0x7f40e7832f0c12 0x196c16785f713ea)) (q (w 0x3ec1784609843a 0xc34304834d07fa 0x86c1088063035e 0xa1c09d40fb843a) (w 0xe4422a858f0c13 0x108c2128443074a 0x164c1a683fd11e6 0x6bc03188cb0a16))) (q (q (w 0x72479c21d061a 0x163420082a50082 0x26c646584230852 0x3ec18681af00c6) (w 0x254e14a89529387 0x206405a81810161 0x254c15281b5139a 0x270c232848d137a)) (q (w 0x142c28481cf065e 0x27d40d788cb03fa 0x92412885f70986 0xee41c6838301f6) (w 0x196c18688f306aa 0x52207dc063043a 0x17de17f81818386 0x6bc4fa80fb03d1)))) (q (q (q (w 0x4a435940fb80c6 0x20ae23a882a9033 0x1f7a465c5ad1311 0x20ac3f6834712e6) (w 0x3ec0fe81cf065e 0x21d43cf482b80a6 0x3ec28485931056 0xbac430482b80a6)) (q (w 0xbf2430c1af03c6 0x1acc30588f38cfe 0x1f7c1a387ed0252 0x21843cf897304d6) (w 0xcbc186882b0ebe 0x1fd40fe8063039e 0xa3207dc05301f6 0x198438185c11212))) (q (q (w 0x15bc359860b05ba 0x182e13d89ed0252 0x266a415c4071259 0x3840a5486184d6) (w 0x73c197860a9213 0x1ecc0fe850b0a12 0x25ca305c05301f6 0x7f40e787df065e)) (q (w 0x14c30587ed068e 0x130c1868970925b 0xd34496879f0fea 0x260c30587ed068e) (w 0x14c28585090b26 0x24b60e789368c17 0x6bc18688fd06a9 0x127c26648fd80c6))))) (q (q (q (q (w 0xa3c2b885c2926f 0x17fc331870512a7 0x1c1626786c50bff 0x23f647e83471265) (w 0x1332499c98d0cfd 0x5224b8c4371102 0x127c4b8497393a6 0x26f61958428931b)) (q (w 0x10824e1c31f06f5 0xf5c4c649d3863e 0x24b43da87b10252 0xd3407d81fd065e) (w 0x2614267498d868a 0x261623a82e307ae 0x24b43de88fd0eae 0x263402980fb0186))) (q (q (w 0xf1c4e140538c16 0x1b0c0a484cf00ca 0x1d5c38884750c36 0x1ef409488fd0d66) (w 0xcbc0e7892d0f6a 0xd1c4c680fb03fa 0x14e305850900a6 0x30e385866912a5)) (q (w 0x2b405a809b07d5 0x226c26740fb833a 0x25c2305c2fd03fb 0x20c057498d87ae) (w 0x27c603b89a493cb 0x19b44fbc7110c8d 0x27e62e385e88cdb 0x16a24fdc2b90b4d)))) (q (q (q (w 0x3a433249fd8572 0x227c146466585ce 0x28061fe844293ff 0x244e186834d1225) (w 0x30a263c881098d 0x25aa357c6af0d9a 0x2792501c7070cde 0xb0c17740998132)) (q (w 0xae4048815c85df 0x281613782fa93cb 0x1b2c366868705fd 0x9a417f46cb899e) (w 0x240c47c85e4940f 0x7a410e824f1226 0x6bc2d383fd0572 0x1424031830d0b26))) (q (q (w 0xd3402984c30a1a 0x282615b85a69207 0x3ec3ab82e30c09 0x944127872300ca) (w 0x7a413589f1134a 0x169c15c88ab03fe 0x1ec426181af039e 0xcbc4f984711412)) (q (w 0x9e44bf40fb80c6 0x244c3df88f90b1e 0x1ecc2d383fd1206 0xd3450487bd01f6) (w 0x164c0d781cf068e 0x142c2848063061a 0x24b402984c30a1a 0x27c01d842481f7)))))) (q (q (q (q (q (w 0x2d40588153033a 0x179439180650b0a 0xefc1dc89f1134a 0x209c1aa87b10706) (w 0x18c186832f039e 0x272204fc7bd0a1a 0x1efc04f87b3093e 0x844128824f104a)) (q (w 0x22ac0ff87b503d2 0x6bc0e782b70572 0x14c031832f0b26 0x14242d380fb125a) (w 0x164c28485a10b26 0x1c44381890680a7 0x1edc09482dd0d66 0xa3a04fc7490ff2))) (q (q (w 0x22c415740b59116 0x242c0f840fb85fa 0xfc44f6880082a7 0x120c47e8423069a) (w 0x34406e87f70ed6 0xcbc0e7828f105e 0x14c40482dd1026 0x280c33141ff84f6)) (q (w 0x7fe0e781ff049f 0x143627983a709e1 0x1c1c331828d036a 0x9ec16e82f70d02) (w 0x169c15c87ab04d6 0x25544da84f08c0b 0x7a410886050a82 0x18c0d785a70572)))) (q (q (q (w 0x7fc3a8828b1026 0x7fe28585090b26 0x18160fb89a306c9 0x26c4331c4830ed5) (w 0x137a412c2cf05c6 0x209e24183bf0772 0x1bf4341882505fd 0x1fac03c81f70c96)) (q (w 0xc340d781cf0cb6 0x28243a8881300c6 0x169c15a87ab04d6 0x7fc3df85090b26) (w 0x7da412c0531012 0x222e13580791256 0x1c4447cc67f05fd 0xd1c40081290d66))) (q (q (w 0x222c3f54903865e 0x158a445c26b1206 0x13bc2a989038a72 0xd941b383130796) (w 0x1bf436686eb0d36 0x1e40fb864b0c9e 0x51c07181be8797 0x210c30d864703e2)) (q (w 0x267435982830e22 0xd1c400812907e6 0x1b8c2f783cb0fd6 0x1bfc38086fb0c76) (w 0x83c32986550cae 0x1fdc44582d505c2 0x1eac11f826b104a 0x73c2d382b503d2))))) (q (q (q (q (w 0x18c19784f9035e 0x1f6c3c988110a16 0x7fc3df8a090ea2 0x17aa0f8c5930a12) (w 0x24cc17b41ff81be 0x9ac0e787b705ba 0x14c28485931412 0xf2e4c181f10bce)) (q (w 0x193437786210291 0x1e42f5c1f70aa7 0x1d241a287e304d6 0x179c02981cf0796) (w 0x1fe4091898303e2 0x179c1e58749069a 0x17be029898303e2 0x3943b188fd0fdd))) (q (q (w 0x192e029880701ba 0xa3a326c68105ed 0x9ec325865791c6 0xf2c3a4826b05ba) (w 0x260c0f885e70bde 0xeb405846e380a6 0xe8c0a94825939a 0x255427984ef036a)) (q (w 0xe44415801c82a7 0x9e40a9831d0646 0x1fbc32383f3133a 0x4a440c865b0e22) (w 0x164c0d787f906aa 0x1424031830d065e 0x1d2413588070a16 0x1edc0e785ef0796)))) (q (q (q (w 0x260c0f885e70dc6 0x2094277415380a6 0x10922f7c95509e6 0x17bc397465b87fa) (w 0xd9c18983c707b6 0x193c366869b06ca 0xd1c3f1807903ee 0x142c284832f02a6)) (q (w 0xf2c3a4826b100e 0x73c0f482510492 0x179c03181af03da 0x54e029898303e2) (w 0x1d240f4c8f10b4d 0xf2e23c866484a3 0x54c284859303d1 0x14c4c181f10bce))) (q (q (w 0x15bc0da809e83d3 0xb7413d89ed051a 0x1acc38886610f6e 0x21d43fc87490252) (w 0xcbc2c981cf03d2 0x54c3d1850b0a12 0x14c4c181f10bce 0x54c4fa87a2813f)) (q (w 0x14c4c181f10bce 0x9ec325898a83d3 0xd340f487b705ba 0x260c0f885e7013e) (w 0x14242c9825100a6 0x260c0f885e700a6 0x12b42e6409f82a6 0x7a645385c282a7))))))) (q (q (q (q (q (q (w 0x4844f041f190ba 0x7dc4f5814a84a3 0x1e40fb450980f2 0x173629085a88a17) (w 0x104a2f7c3db06cd 0x7a62d6847903d2 0x104a325c5450b91 0x1bf438a466588f2)) (q (w 0x145c27585128d37 0x12d421f46b38b26 0x100c258843e8dc7 0x209620284449033) (w 0x1ca603c80730e51 0x10d2415c5170b45 0x222e28188439112 0x20aa0f4c0df03d1))) (q (q (w 0x1c1c36c482b8b26 0x123e24784dc914f 0x632471c3c10ab9 0x154446148f1846e) (w 0x15cc28048fd8a9e 0x242e28e85a6920f 0x172a489c6fd0dd5 0x21f421a49338e2a)) (q (w 0x25fe1f9833510ba 0x10e24c1c4ad1039 0x19cc35c82b10aee 0x1b3436f85008563) (w 0x10d44ce86bb0aea 0x4cc25682b08d77 0x26c629087b08563 0x1b6a4dac5210fd5)))) (q (q (q (w 0x1ae4218469b8d36 0x1b7637786dc9393 0x1382354c8a70d51 0x27dc36b48a788fa) (w 0x249e04389268daf 0x105a4e6c4ed0849 0x145c2d348db91b6 0x244c34b49f18b26)) (q (w 0x73c19785128d2f 0x241e48384349227 0x13d24fac93f103d 0xfcc3fd49f78a72) (w 0x27d44c14a038fe2 0x282e02c851293eb 0xa7a506c1090849 0x162c1514a0f8b16))) (q (q (w 0x28461fe8a0c8b17 0x11022fcc5f90011 0x23742084a13896e 0x1dc1b446998d32) (w 0x2856136873291bb 0xbc235dc3350d75 0x22bc2e74a178436 0xbee2a282fb1433)) (q (w 0x15142b4869706cd 0xd2c1bc469787b6 0xbee13582fa9437 0x219e171847910cd) (w 0x1c72344c68b0d11 0xcd44454a1d84da 0x16c056488b8a8a 0x4c09e405b80ae))))) (q (q (q (q (w 0x1a6c2e740ad827e 0x4fe37e86da827b 0x199236dc3db0e39 0x1a2c31c46fd81d2) (w 0x287e2d685ca8c73 0x1d72510c2e30ec9 0x14ec3464a2385c6 0x289e4708982944b)) (q (w 0x17862f0857b0bc5 0x16ea144c1b10511 0xc341ac45378a6e 0x156e299855a86b3) (w 0xd521abc30d06ad 0xc3c2044355861a 0xcb6185832c8813 0x15720f5c1af03d5))) (q (q (w 0x14c42a0455d8a66 0x7360d681cc8a83 0x27522ddc5950b41 0x16542d342c98592) (w 0x238e29988e28bc7 0xcfa0f0c1a703c1 0xc141a0433f860a 0x13a629684e88683)) (q (w 0x6fa0dec1a50379 0x6940dd41bf834a 0x2660ce80988377 0xaba296c5931215) (w 0xe3c490490b8266 0x27562948a249243 0x29a47ec52b11f9 0x69442240a7802e)))) (q (q (q (w 0x17d62fa8008908b 0xba004c5f30011 0x194c107402f8bfa 0x17f632a820e8be7) (w 0x91a107c659041d 0x19e415f42478cbe 0xafe33d82be8ca7 0xe0232ac6a30701)) (q (w 0x1afc22743818d4a 0x196636884e8889f 0x13a232fc6d509d1 0x1bd42bc44e98da6) (w 0x19ee37c85788cf3 0x18d22bcc6f70af1 0x1c4432946358e22 0xafe38382be8ca7))) (q (q (w 0x19e2227c707089d 0x1bbc12346798e0e 0x188e3668622848f 0x18ca31bc6cd0c6d) (w 0x1bfc2f946338d16 0x17f638085fc8be7 0x1852307c6fb0c1d 0x1bec31e46158df6)) (q (w 0x190e37d86428c7b 0x1962345c6fb0d1d 0x1b9400446598df6 0x83e372820e8013) (w 0x18a230cc6c10c31 0x1b042fa46298d82 0x195636086548beb 0x72315c67d0c55)))))) (q (q (q (q (q (w 0xc3c00e438b8716 0xc2e185801c861f 0x7233ec7d90039 0xc3400e43018602) (w 0xc46188801c861b 0x721c2c3850039 0x1e6c00e438f871e 0x1a8e3e1801c8d1f)) (q (w 0x72352c7c70039 0x1f2c00e46bf8fba 0x1b363e9801c8d83 0x72368c7410039) (w 0x1ebc00e46d38f9e 0x1b96393801c8dab 0xe4200ec75b0039 0x1de41c8401b8036))) (q (q (w 0x4600883908ddf 0x1bba00bc0170721 0x6c416443918f22 0x19f63c7867c8593) (w 0xc42180c7770601 0x6ac32f43118366 0x13a60d584e88cbf 0x1a3a32cc1ab0cb1)) (q (w 0x1df4351468f8ede 0x1a963c086a48d47 0x1b0235fc7950d7d 0x1e3436646c18f0a) (w 0x1b4639c86d08d9b 0x1b52369c7890da5 0x1c7c37246d58ee6 0x763a9801c8dcb)))) (q (q (q (w 0x2752377c57b1241 0x148c2fd46f58606 0x29e00580a68bf7 0x11942c489f70b89) (w 0xbd237bc429084a 0x1bf217ac85b1162 0x1abe07484790d5e 0x1be613f827d12a1)) (q (w 0xaaa37dc1330555 0x1bfe38d86fd8cee 0x1c0625984b9002d 0x1c1e0e282870545) (w 0x1c4607b81070d1d 0x1c7e3d883350f71 0x1d5a393c5450f71 0xbd23a0c2dd05c6))) (q (q (w 0x2d442d42f585b6 0xb6c17c40b584f6 0xfdc1fa894e8ea7 0x1de61eb83688eb7) (w 0x1aaa3c7c9e30831 0x7644a846ab92f6 0x46c4d741d383a6 0x16ce24b85b283b3)) (q (w 0x1e461e683d30701 0x7ca3cdc4990991 0xaaa3d7c1a7034a 0x1f1e08d87c38506) (w 0x512233c4670f35 0x1e6e06b81198232 0x20dc20985770555 0x51430e861b111a))))) (q (q (q (q (w 0x1940fc47cb8242 0x2430b47cf836a 0x1f4e0eb85008013 0x1f6607e81110601) (w 0x20c23eec10f0845 0x5c35f48b18686 0x133a490c8130022 0x19c1db494f87a6)) (q (w 0x76609281d8876f 0xaaa4a8c0790291 0x18e40cb497b8242 0x214a4fbc71b13ab) (w 0x11c4267485390c6 0x14a429785c0944b 0x28ae29785be9453 0x1042516c5b10b85))) (q (q (w 0x28aa517c3070606 0x8942e24a2b8a52 0x28b616a8a2c9463 0x52a004c00901e1) (w 0x66a519c06d01c6 0xd1c28742418482 0x28de03c8366946b 0x2251cc3fd0fb9)) (q (w 0x1041854a3b8172 0x28fe16a82f8947b 0x28c2520c02903e9 0x43c2134a31844e) (w 0x6b451e4a4387fa 0x16d62da85ca947b 0x291621283a50919 0x522523c01b0619)))) (q (q (q (w 0x98c4764a499036 0x5c360426384b6 0x292e3ff801b0022 0x293617e892903ed) (w 0x133a527c68905f1 0x1a0c17c493b9276 0x70c0a54a5182ce 0x286650c82fc94a7)) (q (w 0x7da429c83710a5 0x1a4419f46d78dae 0x45c1978440867f 0x275c4a2883c94ab) (w 0x27ae4f581f494af 0xedc3cd8a33135d 0x296e189836494b3 0x262252ec6770dc1))) (q (q (w 0xbe24c4c47505c6 0x125c32a49999332 0x6c49044978942 0x1a2417e49219026) (w 0x235613588d494bf 0x1f2a530c3b907d5 0x11c42644a6381be 0xf561ea84ce94cb)) (q (w 0xa7a533c4750991 0x1332534c1b1035a 0x29b60a58a6b9036 0x29be08781110039) (w 0x291e1a18349148d 0xaaa538c791099d 0x15c4539c67f106e 0x29de07e830c94eb))))))))) (q (q (q (q (q (q (q (q (w 0xbfa438c3fd10e1 0xbb6170853d05da 0x25d2537c0fd14dd 0x29e6289850f04a6) (w 0xfba53dc16713b9 0xdca1f7c37911ae 0x23ca53ec379006e 0x75c07d4a7f90a6)) (q (w 0x2a0e07e84249503 0x104a542c1d71499 0xc32543c4c9111e 0xff41a4836d1506) (w 0x9542ad436d90e2 0x16b447b82fc84ab 0x2a2622a853691ef 0x1572545c405061d))) (q (q (w 0xdb421f4a8d877a 0x37c332436d87fa 0x2a3e51787c48ccb 0x66a548c32f087d) (w 0x774154419b8242 0xc0c1af87c09527 0x128c2664a95860a 0x2a6625d843e952f)) (q (w 0x27e287809f0a21 0x170254dc5910b8e 0xf041ab4a9d85ba 0x10f41aa45078a0e) (w 0x5ba21ec061077e 0xe1c2454a9f818e 0xf7c271448b8922 0x2a8633c87128923)))) (q (q (q (w 0x17762c8855b0bb9 0x572477c5e711dd 0x10c2551c087020a 0x239c20b4aa58926) (w 0x2aa628385da954f 0xfb234bc3350d2d 0x14e427b4aab8106 0x282e02b8a0a955b)) (q (w 0x220626488810865 0x2abe2d689590e25 0x572558c56f12b5 0x1643474ab38106) (w 0x2ade040830e956b 0xd5a55cc5210b4d 0x111455dc443077e 0x13f255ec595080a))) (q (q (w 0x173a199c5470666 0x27142674abf8a8a 0x4e40ad49c58ad2 0x55c02a815c9583) (w 0x2b162c584f29587 0x13ca420c8410b89 0x14c2884ac78afa 0x13ac2784ac98a1e)) (q (w 0x145c27584ee9597 0x17141898539159b 0x1aca567c83f1376 0xff42224ad1865e) (w 0x2b5607c868e95a7 0x1a3a56bc31f0851 0x132256cc11101fa 0x13ac56448839106))))) (q (q (q (q (w 0x13f256dc5930a2e 0x22242804add9112 0x2b861fe842095bf 0x17ba34bc0750d2d) (w 0x20cc21a45ef80ea 0x222e1f9888a95c7 0x220256ac10b15a9 0x2b96234849507f2)) (q (w 0xb84518ca3105fd 0x112c226841295cf 0x69c0d482a8889b 0x2bae094843495d3) (w 0x6840a480750e49 0x23b4314816495db 0x2bbe275858e8c53 0x2bc62ca843f06ae))) (q (q (w 0x19cc3cc86dd0fa5 0xc1409d82ab0572 0xa3a579c1170612 0x31c5794af584f6) (w 0x10fc1a387d10886 0x9ec22e845f0b2a 0x117409d844295e7 0x2bc257bc59508be)) (q (w 0x117c230838d15e6 0x2bc614582c908ba 0x117422f80c70885 0xfc2114af38b2a) (w 0x2bcc57b4af98842 0x2bc657887ad056e 0x4ea3c7c78f0289 0x117422180c70282)))) (q (q (q (w 0x1f6a579c45f0b2a 0x2bee2f38af79196 0xb8c57d85df15ed 0x5c423c816b058a) (w 0x137a0b5c45d08c2 0x67c0ae89271556 0xe340b5875901fe 0x2be43e2845d070e)) (q (w 0x23420b5c45f08ae 0x1c9416783d91376 0xc404187c1031a 0x3fc181815d124e) (w 0x2234208403188e2 0x1c9413482fd0d02 0xc1c2388031033a 0x29d417c40318606))) (q (q (w 0xc43ac82e31312 0x20f425289f68063 0x5ac01887cc8107 0x2be43e28af30e7e) (w 0x110c08b80c70602 0x165422b845d08be 0x31c09d403195e2 0x149c28f835682d7)) (q (w 0x117c1c6843f0b4e 0x1e64578859508ba 0x223c51740318062 0x28ba447c471131e) (w 0x27de44688d188e2 0xc141838aeb0d6a 0x4a442c4a758f92 0x2bac35e867715e3)))))) (q (q (q (q (q (w 0x1e62579c305060e 0x2bde15a814900f2 0x1e64383832b0601 0x2bdc3ec814900f2) (w 0xc1c57586bd0c4a 0x109c09487c1060a 0x1f1457987ad0fb2 0x1f2422b845f14ea)) (q (w 0x29d63ec84228e0f 0x1c6447789830fb5 0xc141838aeb12ce 0x1af4312812915ee) (w 0x1f34182830715d6 0x2bcc42c87ac95e7 0x2bac35e86770e0e 0x4a418383050f82))) (q (q (w 0x2b8c33f47078f92 0x2bce52f86bc95c7 0xc1c182826f15d6 0x12b442a843895f7) (w 0x13742f387db15fb 0xc1457d872507d2 0x4a422b845d060e 0x2bfe060830095f7)) (q (w 0x115c22f8af90846 0x2c0e24e88549603 0x2c04582c8d10f89 0x1f3457586b5111a) (w 0xc1c182870715f6 0x14842d047078f92 0xc0c182838895f7 0x1ae4583c9d10713)))) (q (q (q (w 0x21a457d87c11613 0xc43e48307060a 0x1a9c41988689617 0x2c36183830511a2) (w 0x1d0423c8aa70185 0x1eb43ac8303060e 0x41407f8b010f8a 0xc4383873f01a2)) (q (w 0x1c9413482f4954f 0x1e640cf81a30eb2 0xadc15c84e10f5a 0x117458585a50f9a) (w 0x1c1c39f87c908ae 0x269c2e54b0b8062 0x1c4c38189a785ee 0xb7433c86f30d02))) (q (q (w 0x16b4184830704f6 0x137c555815c961f 0x219c3ac4aa39546 0xadc551819f1557) (w 0x179c3ed8b0f0f5a 0x18e409981969547 0x2c343e64b118d7a 0xe345538b0b1546)) (q (w 0x1f2422b845d070e 0x1c1c39f8b010f8a 0x2c343e447078062 0x2a8e0188b010f8a) (w 0x179c47a8aab0fb5 0x11843838b0b0602 0x1f3458087c50f92 0x117422b80311546))))) (q (q (q (q (w 0xc140998afc8e0f 0xc145754aa3860e 0x275435e4aa7860e 0x4cc25689d58872) (w 0x2aae0af8307060a 0x1f6a57ec479145d 0x1f2438385911556 0x41c57f40318062)) (q (w 0x2aae24f88808e0f 0x4844284aff8266 0xe261c487c090a3 0x21a6183830510d1) (w 0xb8c580c4791195 0x21a2585c19f0eb2 0x72c1524b139066 0x21a424f8b10962b))) (q (q (w 0x213258bc15f1623 0x67c0b64b19813a 0xc1c18289d49637 0xc1c1828434963b) (w 0x21a443e8a2e963f 0x6c008830090d3 0x236e46d828e90fb 0x1112517c0e9051d)) (q (w 0x13ac53c4b218b32 0x2c9611c81cc9647 0x2292593c31f0ded 0xc143e948a58b32) (w 0x18f40de4b298612 0x30408683009657 0x43637e86bc8183 0x233237ec10b1629)))) (q (q (q (w 0x14843e04b158572 0x2cbe33b86fa965b 0x1112598c5230b51 0x110a1dfc443077e) (w 0xadc3d64b338b2a 0x2cde15b82a0966b 0x18be147862f02ed 0x1e624cac9950871)) (q (w 0x14744c04b398a46 0xc1c07488da9677 0x37431748db8606 0x1092317c27b05ce) (w 0x29144674b3d874a 0x2cf42114b3f87fa 0x29165228422967b 0xc3c19081cb0085))) (q (q (w 0x2c1c3e08a45019a 0x52403286b90eee 0x5e404b81290c4a 0xc1c57586bd0c66) (w 0x1f6459f87c9060a 0x11d40af862f0f5a 0x1d6417187590f9a 0x2914066816c82f3)) (q (w 0x5e60bc873f0e0e 0x24341fe8b170f91 0x81a317c3010182 0xbfc0e781b504b2) (w 0x9ec16e89ed051a 0xc1c5848aea8e0f 0x18bc0bc49ed860a 0x1f42317c7cd0062))))))) (q (q (q (q (q (q (w 0x1a243834b098d66 0x18940a480650cd6 0xc141838aeb0d7a 0x12f459947078252) (w 0x2c443ed87c9162f 0x57c16e88cb1623 0x3342118465018e 0x4840418b10967f)) (q (w 0x2cfc3d68b370e7e 0x108c59e817f0036 0x18bc06680c70196 0x57c3eb81790182) (w 0x1a9a060c7cd0062 0x2c5c3ed88d11296 0x22c404187da8197 0x1f6a041c11702be))) (q (q (w 0x5fe4188179907a 0x5bc16582c50bc9 0x5e406385950062 0x218c0bf843d0782) (w 0x32c04188d10d4e 0x20e06087c50f9a 0xb74065ca7305f1 0x2cdc3d6817984f6)) (q (w 0x5b40b780ff0586 0x163401881170276 0x1ddc0418405061e 0x1ab44e88a9482ff) (w 0xd0c3e088d107ae 0x1d62161c4bd0882 0x1eb416782e30dfa 0x1bcc385827b0b86)))) (q (q (q (w 0x16b446886a711ce 0xc3c0bf82c30fb6 0x1ddc041858d080a 0x1f342388309060e) (w 0x20e3e480c10f8a 0x147421f8a7d1515 0xf1c1eb87c1068e 0xb142f2855b099e)) (q (w 0x16543bb821b0596 0x2a7c066885e82ff 0x20f43ed817f02de 0x1a9c43187c908e2) (w 0x1f34468888d0d8a 0x1b14532417f8f8a 0x124c3e688d1111a 0xbf20bfc7c502fe))) (q (q (w 0x75c4b542c384d2 0xadc3cc87ad087b 0x20c0bf455b8572 0x1f1458680c10062) (w 0x177a018c7cd0182 0x1eb2041c2cb058a 0x2652060c2b7161e 0xc1425b87c90266)) (q (w 0x20720bfc493060e 0x5fc3ed85ad1542 0x9ec18483070926 0x1b8434482f682ff) (w 0x168428b87d11652 0x1f6c2c885e704d6 0x1e643d682dd0182 0x23bc060c2b9056e))))) (q (q (q (q (w 0x1a6c27e45e58062 0xc2418285451092 0x1a6e4f887d08c5f 0x1f6c37ec5ad0c5e) (w 0x30601880c10bca 0x2c7a2f2c4ad1639 0x1f44094854515ba 0x169446285930f92)) (q (w 0x26024a5c309060a 0xd1c3e449958a2e 0xabc28581290f82 0x19fc341883712ae) (w 0x150c28881cf05fa 0x29e452f871b0b96 0x9ac4ca859f09d6 0x1f4415a85930f32))) (q (q (w 0x1bf4587862f0f5a 0x297e2d680c10e7e 0xc1c18281290871 0xc1c13d8578953f) (w 0x16822bcc5ad0612 0x1f6c550c5e70b22 0x1f42586c03114be 0x214433c4b118a2e)) (q (w 0x2ca437086d90cee 0xc2418385230f32 0x1f4439f87ad04f6 0x21460608b0d0a2e) (w 0x2ca436f896715d5 0x148c28b87990fa2 0x2c3618383051542 0x2ca40eb80790dad)))) (q (q (q (w 0x1e643e887c104d6 0x168415a85170a42 0x214458687c9118a 0x297c3ed85910bce) (w 0xc601880c10e7e 0x30621f80610885 0x264a36bcb291621 0x2ca437088518d12)) (q (w 0x145c3e885230f32 0x2c3643a87ac94bf 0x2c762ca83fd0181 0x1ac433582dd105d) (w 0xc0c18380e5082a 0x2cfe2d6862e963f 0x11c454786a91651 0x2cfc3ed85e70f9a))) (q (q (w 0x2c7c3d682b50f32 0x1f142ca85a70b42 0x19dc2ad46a9963a 0xae43cc8b290dc2) (w 0x16542d386a90e7e 0xb7447d855a8d53 0x165450485a70f5a 0x18de31b86749683)) (q (w 0x4844eb8b43832e 0x2d0439f4b458926 0x25ea5a0c1d7168a 0x9ec5a1c1211686) (w 0x2c362ca8b0d0926 0x2c3439f82b90bc5 0x1aa40af8b410f32 0x1572354ca5f0062)))))) (q (q (q (q (q (w 0x144c28781e70786 0xeec20180168787 0xde446b84450882 0x2c3602b805f0b2a) (w 0x17c50983c30881 0x284e2ca83530a26 0x11041e185d70b41 0x13ac289850f00be)) (q (w 0x297c35487d106a6 0xbca354c5950062 0x11842ed85df0aae 0xc4009808302de) (w 0x2752041c5e70b26 0xc1c18284930266 0x1f2404189d582be 0xc7c58240838d52))) (q (q (w 0x1ad41a58377111a 0xc144f68aeb0f82 0x164c2758a0b060e 0x2d0629f81cc960b) (w 0xc942778b4589e6 0x163c22f8409002e 0x1cfc15c8a090592 0x2b6c2aa85d1160a)) (q (w 0x4c3eb85a709d6 0x1aa43e480310016 0x145c04187cd0b26 0x2c1c4e44083932a) (w 0xc1c182851d0f82 0x15e62bc87ac9393 0x79c582ca8d06f1 0x13ac3598a0b0a1e)))) (q (q (q (w 0x2c1e2c9851d0696 0x1e41b2883515d5 0xad415b87990e7e 0x27c41818307060a) (w 0x2c3c3d68b070f82 0x1f2401880830fb6 0x2cfc3ed40838d52 0x5225a4c5e7168f)) (q (w 0x120c0b64b4b80ea 0x119422b88690f8a 0x1772434c7cd0026 0x130410d82cb058a) (w 0x139422e83bb02de 0x13720b7c01309c2 0xe341c3845d07da 0xd7a162cb1b0346))) (q (q (w 0x27444ea84dd078e 0xb1439f8aeb0d72 0xd6c5a4886902de 0x4c1818307060a) (w 0x5be3e487d10f9a 0x9562ed82550bbd 0x17943ed42c58b22 0xf7c00b8461058a)) (q (w 0x1f5c4ea84dd07c6 0x5bc3e087cd02be 0x1f6a165c7c90266 0x138c38083ed9546) (w 0x12140be801707be 0x1f5c165845702da 0x5bc3e087cd0026 0x179c1f6416d8f92))))) (q (q (q (q (w 0x1f343e4816d02df 0x5f64dc86e082db 0x151431785050ae2 0xb2e0eb8309060a) (w 0x20c354816d0061 0x1eb4383873e8063 0xfb624e881c82db 0x16442eec5230b4d)) (q (w 0x258c3ed45e58572 0xd7c34988330bca 0xc144f6873f07ae 0x2afa380c303060e) (w 0xad40b64707893a 0x5b629385a7162a 0x24fc38348698b22 0x1f0443487db12c6))) (q (q (w 0x1c0618383050e02 0xb7437b80d1051d 0x28243d6831f04f6 0x1f140da83890a42) (w 0x164413588d103e6 0x2a9c4b1873f0fb6 0x223441f89a112ce 0x1b6436f86510cd6)) (q (w 0x1e640eb8b290dc2 0x20c3e880310e02 0xc1c18286a90f92 0x20e45287d08063) (w 0x1aa62bd85850181 0x137a37bc0d11201 0x484576470187c6 0x1f5c00b887c90d3)))) (q (q (q (w 0x229611e854090fb 0x21f249fc4011201 0x118a4b1c4b1096a 0x236a4eac4b30b6e) (w 0x12143ac88db85ce 0xadc37e49ed88ca 0x179c3ed8b0f0f5a 0x2d2434d46fd89ba)) (q (w 0x1f22576c2b70d37 0x1f6c57688c510ce 0x236a433c2b711de 0x219c3d688db84f6) (w 0x120424287c50eb2 0x130237ec6fd08ca 0x23bc1c38383118a 0xadc37e869b056e))) (q (q (w 0x179c58787da8983 0x13040bf87ac8d37 0x148c2d044c18dfa 0x2a7c094810c8dfb) (w 0x12044f687c4821b 0x219c0bf84dc90cf 0x29fa0bfc27b0d36 0xad4090879904d6)) (q (w 0x124c08687c9118a 0x12dc08687c890cf 0x1cfc24988670fb6 0x1204547410d8982) (w 0x1cc3cc486788ca 0x6843e08725115a 0x7fc414875910d2 0x16920ffc129060a)))))))) (q (q (q (q (q (q (q (w 0xc6c2bf87c115ee 0x5140688429167a 0x219c27281ff0f8a 0x1af435a8625111a) (w 0x130439f8a9f0252 0x147431787d083ff 0x18bc57b87c08c5f 0x1f6c09088530c36)) (q (w 0x165425b88c50b42 0x4342b881ff0f92 0x43624984c10e7e 0xb8c17082430c51) (w 0x28fc4eb819b032e 0x19dc31c812105f2 0x1f6c40e871b0d12 0x1dd4249810d0bce))) (q (q (w 0x1cfc1bf80070faa 0x26c0c4410d8982 0x1d6439284850342 0xbf416782e304de) (w 0x5120c4c03105f2 0x59417188cb02e6 0x184431380a5032a 0x1dd41be85fd041e)) (q (w 0xdfc00380050faa 0x296170899e800f 0x1c32189b303c1 0xa0412280a51146) (w 0x25ec4eb88490b96 0x20dc431883f02ce 0x19fc34086830c6a 0x1f543ba81210312)))) (q (q (q (w 0x179c3ed85ad000a 0x2412002c4c10e7e 0x231415a879905c6 0x1a244198aa70f92) (w 0x37c20b86b10d4e 0x120424287c50eb2 0x43400284dd08ca 0x130439f817f0f5a)) (q (w 0x1b5a002c303060e 0x1eb2003cb3911d6 0xae415a873f15e2 0x151428281d70f32) (w 0x164c3ed87c90fa2 0xc2418285910b2a 0x23ac00385a90b42 0xc1427e4007906e))) (q (q (w 0x4364c087d10612 0xae439f81290555 0x626165879882ff 0x434370867702fe) (w 0x16543e485a904f6 0x26043e885450b42 0x1eb415a8188821b 0x1f442d4810d02ff)) (q (w 0x16443ed410d9302 0x275a086c5a1021a 0x75c59486e10cee 0xadc15a873f0f32) (w 0x19dc4b587ac8313 0x6240eb8b290dc2 0x4343ed8b3911de 0x7fe291810c8313))))) (q (q (q (q (w 0x19dc0ff843d0f31 0x6242a284fd0dc2 0x6240bf8309060a 0xc140eb82b082ff) (w 0x9bc1ed856883ff 0xdf60d187250563 0x1cfc1be8aa509c5 0x1e6443c87c11296)) (q (w 0x5fc46287c903fe 0x13f436f86dd12ce 0xc1c18281890a8a 0x2c4400386e70612) (w 0x2a8c3e44007821a 0x8ec2a0417f92c6 0x5be0b780068313 0xcb40ffc00d0275))) (q (q (w 0x1f5c4aa87770dde 0x21f42018443068e 0x13ac5098a79069a 0x145c50485a7056a) (w 0x1eb459f87d10b26 0x5fc0b787c90d36 0x1400385e70fb6 0x1d6417181e886fb)) (q (w 0x118c23d847d0f8a 0xd3443e840306fa 0x5bc3e48a1314f2 0x282415a873f09d6) (w 0x1f442c985170b4e 0x1f6c3d6817f167e 0x1400385e70d36 0x1d62002c031060e)))) (q (q (q (w 0x11ec23e87c512d2 0x1e181830508ca 0x21a40c382cf1209 0x105457e80d10eb2) (w 0x18943448031060e 0xd8434a888d0d3a 0xc141818005078e 0x15e43ed416f80f2)) (q (w 0x1f141ff89d514ea 0xc141b089a102de 0x1e400380310606 0x302003c005078e) (w 0x20d41b0416f8806 0x1c0b787c915d6 0xc0c183830500f2 0x2a52003c005078e))) (q (q (w 0xf1c0bfcb130d26 0x7a6002816f0f92 0x2be421180f70601 0x2cd21b0c47b07fe) (w 0x13643ac85a511b6 0x28221bec46508fa 0x2d243d687d10a2e 0x1f6c58584e10d36)) (q (w 0x1f221bfc03113aa 0xdf41bf840302fe 0x1cfc0f483610f8a 0x141e387c1000e) (w 0x2c1c1b58a7882ff 0x1f6c16587d112aa 0x5fc29085a10bce 0x5fe0f680050fae)))))) (q (q (q (q (q (w 0x2ca40e785150fa1 0x1a4c32888eb03ee 0x9b403b83630d3a 0xef41dc87c10e4a) (w 0x5fc43e83df07c2 0x141e38303060a 0x2ca40e78b0882ff 0x1a4c32888eb03ee)) (q (w 0x9b403b83630d3a 0xf841dc87c10e4a 0xc0c182887d07be 0x1c59641e9878e) (w 0x1f142d0837d0e7e 0x1624231847b09b2 0x7a4018817f0b06 0x223457e4007800a))) (q (q (w 0x1f143ac8b290db2 0x118c3e8847b08fa 0xc42bd857f0b26 0x1e00281e9000e) (w 0x1f44018c59315dd 0xabc15581d704f2 0x4cc21c86bd0cee 0x1f2443e845908b6)) (q (w 0x1c24989630776 0x1e0028307060a 0x1f440bfc51f0b4d 0x1f6c3d68b3f056a) (w 0x1e6437e85e70d36 0x268454a4007800e 0xc141ad84fd0dbe 0x16443ed85450612)))) (q (q (q (w 0x2d1a0f4c5930fa2 0x1c2c987d10b22 0x9b656687d0800f 0xd8c34988eb1652) (w 0x23fc34142cb80ee 0xc0c18282ca86c3 0x7a60f486fc8597 0xf1c0f482cb0f31)) (q (w 0xf8c3e083a3073e 0x1400383e70e4a 0x7a45a4826c83d3 0x14003839f0746) (w 0x1e1358568800b 0x27e2086ca5f0219 0xc020f4c10d000a 0xdec01e80c51416))) (q (q (w 0xeac1d18ad70842 0xc7c4978acd12aa 0x13ac3eb88d10f8a 0x1f6c2c880050f9a) (w 0xb74146426d83d2 0x1ad4446826c8597 0x1f3435c89d10712 0xc144e48431000a)) (q (w 0x9b600287cd060e 0x1ae43cc86dd1651 0xc1c182843102da 0x1f440f487db0b22) (w 0x20d454a416d84da 0xc1c3e083d7102a 0x1f3413687d102da 0x143e6849f000a))))) (q (q (q (q (w 0x2be405f830082db 0x119422180c1119e 0x1654266898f0926 0x223c3e2893907fa) (w 0x1f243e08303060a 0x7a600287cd02da 0x9b60b685e30f91 0x20a1b1c2dd11f1)) (q (w 0xff4480814d0ab6 0x11c44dd864c8107 0xd8c41b80830f8a 0xc0c3cc82bb04d6) (w 0x140b687c90f9a 0x20e0f482dd0516 0x108406884650e09 0x1f141fe831f1202))) (q (q (w 0x20c58a873f163e 0x165400287cd05ba 0x20e0f4816d0f92 0x3041d584bb10f9) (w 0x108414d87d909ee 0xff418f88b11202 0x11c446f88d086fb 0xdfe2ca837d0f8a)) (q (w 0x1f341bf80830f59 0x5b43e4826d0bd2 0x1484086800503d2 0x27dc36c408383d2) (w 0x75c1be85010f8a 0xc2418282b50f32 0x148413685e90b2a 0xf5c3e0816d0f92)))) (q (q (q (w 0x43400287cd0106 0x7a604789c2821b 0x50458f82bb0f8a 0x9b41ee8725078e) (w 0x20c1eb87c10a42 0x4343d680050f9a 0x23ac280426d8fa2 0x1e6413581d706c6)) (q (w 0x1eb4136873f162a 0xc2418287d1021a 0x1f040b687c90b2a 0x143e6808307ae) (w 0x23c03e8b22821b 0x1484086834706f2 0xf741eb87250f82 0x143e68083078e))) (q (q (w 0x160b687c90b2a 0x16543598b0d14f1 0x13ac041c51d068e 0x5b615a85e2821b) (w 0x233a136c1d714ad 0xff4480437d8206 0xe2624f84c886ff 0x274a22cc357087d)) (q (w 0x424467445b87fa 0x156e20184428983 0x16242798b2509dd 0x160e07b893e8af3) (w 0xa8a308c08102b5 0x218c0a946278212 0x3d415141538b5a 0x8dc0e64629838a))))))) (q (q (q (q (q (q (w 0x193616e82f88c5f 0x1a92349c8570559 0x1fd400b80110036 0x110c1a98a8a8d2b) (w 0x157234dc5990882 0x112c1c0469d849a 0x1040e6439d873a 0x36c07585f88083)) (q (w 0x1b7e23889ba8daf 0x4400b801b0da1 0xf8c00b46ef8e9e 0x215c155470587be) (w 0x20cc41b81290e4b 0xa42fc839c8e7f 0xa342e1828f0b82 0x1be637c828e8eb3))) (q (q (w 0x1dd62cb84031531 0xb2a3bbc4811151 0x207a0d2c1a50352 0x1eba165c67512ce) (w 0x1db413582fd1252 0xfcc23888808f83 0xb8c4ad47c5893e 0x29440a247d588ea)) (q (w 0x20d642185008fb3 0x1402421c5170f15 0x219e0d581a7066a 0x151427f48439086) (w 0x189c2768a0c90d3 0x1ebe13587ae90f3 0x6ae0d581a710d1 0xab2434c58d0545)))) (q (q (q (w 0x27a43d7487d8252 0x13ac51a488f8ce6 0x22b650487369153 0x27c209ec13d09fd) (w 0xadc46248d1856e 0x237e15a87c091b7 0xcb247cc5391595 0x237c2f14929874e)) (q (w 0x26aa3e0c7c10a46 0x23bc3c948df81a2 0x6ae28b878b0356 0x168e2c885e70b45) (w 0x172c2a289cf0f15 0x6ac2d187930b5a 0x19cc33b86dd0e36 0x223c15641ab95d2))) (q (q (w 0xadc3b687370252 0x6a40d381ab056a 0x210a0d5c7c10f06 0x2522421c6730dba) (w 0x1f043c181a9034e 0x1dec3e087831086 0x1c1c3c548438a42 0x1c1e2c885930f26)) (q (w 0x104406883131589 0x69c43e47938826 0x263c3bd41a98352 0x1c1c0d48737162a) (w 0x223433b88630d8a 0xfcc3c986b10d4e 0x210c3e0878308e2 0x71415a81ab0f0e))))) (q (q (q (q (w 0x169c2c086268e6f 0x1e4e42188748c4f 0x1c543bd813f10cd 0x164c383892f0f16) (w 0x1cdc3bf87930afa 0x1e1c3e08783038a 0x1eba39bc8430356 0x1cdc3b6871b0ca2)) (q (w 0x20dc0d488ac8ef7 0x1db442187af0c8e 0x1e1c3bd87070e6e 0x6a63e087830356) (w 0xd520d5c47110b9 0x1cde28887078782 0x6a43b888d90349 0x13bc1d1837a834b))) (q (q (w 0x1dee237894e8edb 0x2b323bfc3bb09c9 0x1a1417e47838626 0x694337478793d2) (w 0x6a43b881a712d6 0x69e25b84e0834b 0x13a20d4c3fd0ded 0xc2432c44e98612)) (q (w 0xc26184865e8cb3 0x2cca32fc3ad1149 0x164c56446f787fa 0x1e2e1fe8b168ee3) (w 0x18a21cec5290739 0xadc31342b38566 0x18a60098abc8c4f 0xbb2357c2e70d5d)))) (q (q (q (w 0x148c0b642ed84ce 0xace14382b282db 0x1d0a3c9c0bf1049 0xc623d7c729129a) (w 0x160443c4319834a 0x1f0615b85a50afe 0x1a4e41b88330d25 0xcd41fd811d0869)) (q (w 0x514427881e904b 0x213e094897e9087 0x13f242ec8c709fd 0x4a40a34867866a) (w 0x21e608e843290eb 0x29da43ec3350869 0x11ac208488f8222 0x6942fc83190702))) (q (q (w 0x4b414182ac914b 0x11dc1cd8410915b 0x3b21cdc83f111a 0x3b60d285ed0c26) (w 0x2aca463c223037d 0x3d40ab493f820a 0x197c0214949826e 0x187e252861e8087)) (q (w 0x17562ea85d10b1d 0x3b23bfc77f09c1 0x3b6094812d026a 0xbda4a5c8850c95) (w 0x11024a6c27b14e6 0x20624a7c05500b2 0xd024b1c599068e 0x12ac46149698d22)))))) (q (q (q (q (w 0x20b24bdc1a5094e 0x48c0a4482d84fa 0x23f60d288fc92ff 0x17b20e9c1a503a5) (w 0x6943ad45ed834a 0x17e60d285f88eb7 0x17d24cfc1a5135d 0x69447645f5834a)) (q (w 0x19760d2865c91db 0x17ca451c1a51145 0x6942fe45f3834a 0x83e0d2820e8bfb) (w 0x98a461c1a51185 0x69452c4263834a 0x260d280089343 0x7624d5c1a51475))) (q (q (w 0x69437c41d9834a 0x1d660d287588df3 0x7820d2c1a50dad 0x22a2322c5f50c8a) (w 0x17d447646d78a32 0x26be527871a9153 0x17b430649b3907a 0x17d431f460d80f6)) (q (w 0xf5c2b449bb837a 0x16442c9880e9387 0x273e09488429393 0x6c00880170da5) (w 0x17e41c049d5900e 0xab42ba84fe93db 0xdd24fbc67711d6 0x2be401989f98742)))) (q (q (q (w 0x1d0a51ac31b167a 0x3743af46db8db6 0x8ec0c64a3b81ca 0xd5c220423d847a) (w 0xa44dd4a518d36 0x144a4ddc28d051e 0x7962cc81e506a6 0x295e24d84950d41)) (q (w 0x236423c80e912a5 0xb6c5174953907e 0x296618a89ec945f 0x297e19081070851) (w 0x172c0f989570e29 0x29ce2d6854503ae 0x29d628880630a1d 0xd0253bc5350a66))) (q (q (w 0x572345c6a10d16 0x212253fc15b017e 0x14842784a8b8b5a 0x7cc28581b50fd2) (w 0x51a547c5350a62 0x151c19f4a9581ca 0xcfe27f85010bf2 0x116254cc5951571)) (q (w 0x2a7e2ca8b1d07fa 0x219a551c53d1185 0x145c4064aa58aea 0x1a4e0948692954f) (w 0x25a2559c1cf13ad 0x29dc4ba49698bf2 0xab42bb8aea94ef 0x157b)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,202317522141225),(4,207993875794555023565875363844),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,124521868339641412000743429),(24,137454457340082),(32,887308094182588581),(33,8744639486635178786949),(41,127006949040225),(45,6494006103054195196039),(65,8634116682269236732072),(76,7674552683927042113669),(79,9076870068535266394238),(82,25502367789),(83,38884340957047103400135936313234882695),(86,14362542231),(90,47832782774292),(96,1108007568553951367),(97,1927591222076416020),(101,4026941462),(103,7748447747163028619411),(118,26296571781038489540403204),(125,3221536790),(134,1053969320827756712),(140,153933305774099),(158,4685968447312663134246),(159,3449191),(169,27717001303),(179,3449113),(181,85222352937094),(182,14429888681),(183,1108007568822427783),(188,434198),(189,10478187516018175410188),(190,24092491814),(191,135255433871529),(192,176473294159880),(196,15906472125),(205,157236471209998),(210,15089819494550180372486),(211,9445881507354093740192),(212,118211795820565),(213,1531277205459083284),(221,1315079681447624741),(222,1315075283132653572),(223,1315079681447600132),(225,2629913),(230,810742502202318980),(233,2150190453584585897409895756611588),(236,1787965337627713540),(240,10847144907794660253702),(242,8560329705974398263431),(244,8560248631284561420433),(245,126455515504774),(248,4501419932985309233172),(254,176478126571600),(255,83573018247301),(263,1806001728584532012),(286,8744747577974843482260),(288,1288081173763186710),(291,15680227885003563122702),(295,20737073190),(296,2550341640),(298,77380661420849021262217422),(305,1819512527466668073),(310,572013784034779161),(324,102266662445202),(344,202317522083857),(345,99517144965267),(351,15385134029617613914138),(353,21475172369),(354,9445881521098660233422),(356,12081062043),(357,1400671166997897238),(373,8633927506343123763357),(374,753709),(375,103915929829531),(378,47832312971293),(381,572013783833608233),(384,80273342496835),(388,27381252195),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(396,22972247214609227875139588),(406,954875284611965060),(409,1612345298024783945),(415,59485042142226403696183686003423232004),(416,12027736546106405347334),(426,963883583378350214),(427,1035941177416278150),(428,1035945575865442438),(432,2695489),(433,27649286192),(438,609136927448722407158200049826),(446,990910129816969369),(447,118211795820692),(448,15053020595190753755202),(450,923326993851793540),(452,193520556802135),(453,932334193106534532),(455,986377388634980484),(456,119860593524899),(461,1878068120527716429),(462,15053034108739421585474),(475,153934379556871),(479,1108003719927685270),(481,628947897455209185317934907527),(485,46732801359901),(490,1585320401323008017),(502,210015244525655),(503,70125962606845551457730696),(516,981902380739747986),(542,170431214952489),(544,122060220711062),(547,1013428127551529110),(550,1531276106215890964),(551,126035018123768025208995866),(556,609136020754357694537387278470),(557,120960709206217),(563,193520556793941),(581,123160135106716),(583,633893310382804293647429370012),(584,9445746397715132653728),(587,122408425186410819356295234),(608,990910129817165977),(611,1544788004811014224),(628,27112816739),(643,1076488417469587590),(644,2693440830086247030804),(645,10920801280799883444249),(646,127558517104804),(662,15503794360),(667,139654822838458),(672,15906472108),(681,163279154626568),(685,1108007568822427798),(686,139654017433774),(700,8560239617486827618436),(705,117111478493331),(709,1022418282630906004),(721,140203303641272),(729,210015244525659),(730,210015244632123),(732,127558515990565),(733,17181769943),(742,17181515960),(745,141304090321071),(746,9482775003198496850098),(750,16510288041),(752,1153061708313116862),(753,15571017912),(754,17114144921),(757,1771072099553237975048),(758,1751936540138848260),(759,1477220814649761809),(760,153941762547737),(761,1751958533056086060),(762,1823994134176776196),(763,270242367599198216),(764,1842008532686258180),(765,1053966569766723720),(766,1769972931565568044),(767,1878051626175340564),(768,170427859386390),(769,1044959372659425413),(770,22065479058408467467649032),(771,176478864670768),(772,815249949046530182),(773,53332488618032),(774,178283314408939000453610389508),(775,3252489),(776,7416419867933875028103),(778,3252501),(780,3318037),(783,139652338819167),(785,3514649),(786,3547417),(787,1044952223686361241),(788,1035946125218201747),(789,3350811),(790,3416349),(791,810740302977540228),(792,3514653),(793,3547421),(794,3383583),(795,2547999),(796,3547423),(798,3252517),(801,3252519),(802,252559716987521837668862312452),(805,1720444884832018526),(806,2621493),(808,3547433),(809,15237560077027937501210),(810,14942340130748496445506),(811,270245118056202260),(812,26643054691),(813,118211795779732),(814,1842030525603495980),(815,1941645),(817,9371959420870940672028),(818,1531270608053313561),(821,3547445),(822,2548009),(824,3449143),(827,3547447),(828,1878068121400131634),(829,1945622115810689074),(830,80273342496875),(836,3547457),(837,2150187984958800258232302042628102),(838,262470492037476336092465086468),(839,756685010740740136),(841,1860038328989302809),(842,981901280825409620),(843,38387195193896963441631249),(844,1481734860644696132),(845,8523395679379461947524),(846,139654017433777),(847,846777897163399315),(848,14610298737421724516418),(849,900800198816596040),(850,954843394345042004),(852,138003609215111),(853,414377898989232148),(855,46734747541533),(857,15503769766),(859,3449175),(861,3800421137436624863254),(863,1143994578694602878),(864,963850593599782998),(869,436899746759016496),(870,1035908187637710950),(872,684627416702812184),(873,1008886589873487968),(874,810728206269186100),(875,1108016365720756425),(877,900803498022150168),(878,3481959),(879,1878054376632254524),(881,9076811512392852299974),(882,657604719426961424),(886,3481969),(887,981897982155882520),(889,1860053722890649650),(890,4021795574920931483652),(891,122060220833942),(892,51177427936563469212387987540404125700),(893,20804460594),(894,17181884585),(895,25703104534),(896,8302034753246612496544),(898,8634089656273023344775),(899,1076477972109123718),(903,227057674731558),(904,7859069664260307075112),(911,8486403092793753395252),(914,1540401503171960854),(915,1035926878865449012),(916,900799093062967305),(923,4990047236500344315685013342699654),(927,227055460081689),(928,12080873533),(937,21475270685),(940,4237560835869742099448911441112741049941508102),(941,262468981064678267941168398340),(950,8560307176430450016392),(952,1071984270166999137),(954,140202431144134),(955,1013427028241260745),(956,1477234008990973960),(957,193520556744781),(959,1153045214430617760),(961,15839584325),(963,2433072),(965,1148536116775346326),(967,3394583752915957235732),(968,15053020599039849799746),(969,1108003719121903763),(973,153937332346899),(983,900803498021822473),(992,1153049612007153817),(993,20803928083),(994,53332153114646),(995,20803952659),(997,50583239335956),(999,1333156208605265961),(1001,1612345298024710185),(1002,67076719624221),(1004,32987026735124),(1006,990909030104211613),(1034,12618036868861838114889),(1035,12618036870511105556559),(1036,1108009218089869510),(1037,2892057),(1038,25636626526),(1039,1540282755446382614),(1040,6383316631413488566420),(1041,14021056779272367808580),(1042,12618036865012607426579),(1043,8301994213702737592477),(1044,3468379737509561810952),(1045,17181761720),(1046,11363577188362718978073),(1047,1387155418501259289),(1048,1148536116574019782),(1049,3383639),(1050,31133455808773400576704534),(1051,3383607),(1052,2547993),(1053,5704687641),(1054,25636626529),(1055,3416445),(1056,486442092244631612),(1057,3468379745755899019284),(1058,51509734935509093607014656500949893124),(1059,153937466564628),(1060,210015244730471),(1061,1153061708313116883),(1062,66498963579883003948712076),(1063,31133234447846165530746900),(1064,3547177),(1065,227057674731542),(1066,188574767759382),(1067,1540282755446104086),(1068,20804182038),(1069,20804460597),(1070,1612459098283761702),(1071,1148539965200285846),(1072,67077457485865),(1073,3383679),(1074,3137917),(1075,13208364209366475923529),(1076,950360688592978068),(1077,188022327517254),(1078,69824827506710),(1079,8523538517),(1080,968391031363379333),(1081,1387154318519672857),(1082,1261055726097432584),(1083,990909030104211609),(1084,12617996332616565071891),(1085,140750978621593),(1086,12618036865013211799574),(1087,3121473),(1088,3579091739247999860758),(1089,572024229395677276),(1090,210562987049040),(1091,169882734526524),(1092,2941271),(1093,38387195193903562189226006),(1094,3416405),(1095,7859209291242790887558),(1096,128103305773080),(1097,1062973770363863209),(1098,3579091739247999860806),(1099,74357498236005668642955430),(1100,3514721),(1101,2892097),(1102,176478126587984),(1103,2531388),(1104,1932097572764876880),(1105,1783483730447679532),(1106,462801633007628322499197941831284318846980),(1107,9445746397715937624221),(1108,262463237744553761983627837444),(1109,101715093651496),(1110,170430141087763),(1111,3137857),(1112,1148536116574019785),(1113,833251703238492188),(1114,689132662241525788),(1115,1112492474403037332),(1116,959379434061930644),(1117,1387155418031357977),(1118,16576921686),(1119,6198795141428650868776),(1120,9371635122109512581172),(1121,262470492037476332793191841836),(1122,17181630648),(1123,1315079681783144452),(1124,959370087072440467),(1125,8523579452),(1126,135253420605609),(1127,120960709206164),(1128,15503630489),(1129,27649343529),(1130,53332622835753),(1131,1044947826982305928),(1132,3416373),(1133,140751918243993),(1134,12101424440460393652241),(1135,70126036204642069543354453),(1136,3137584),(1137,139654017376430),(1138,208913383972924),(1139,3514709),(1140,1153056760107802793),(1141,3383655),(1142,1819512527466643500),(1143,17114603704),(1144,66497856833789775383339156),(1145,3375152),(1146,9224371956933029240979),(1147,8523669552),(1148,127558852313197),(1149,2547772),(1150,314470321470415540720478142508),(1151,3449161),(1152,117112082866324),(1153,202326045212720),(1154,21475328041),(1155,108211478892374323542409238),(1156,1261037034399662085),(1157,20804460582),(1158,117112082432133),(1159,129757943185445),(1160,572007734237872166),(1161,9076843046387409543207),(1162,1044959372391325892),(1163,8560307186876347433160),(1164,954864831465685016),(1165,120960574963917),(1166,4026941478),(1167,3407932),(1168,1144034165945630846),(1169,3121212),(1170,2531625),(1171,7416419867934143488133),(1172,1067469673342738564),(1173,19931824176),(1174,1368117),(1175,1044959372659728548),(1176,1333156202632519718),(1177,230905965658222),(1178,1477288985042165830),(1179,193520556761168),(1180,1589814653826416708),(1181,3579082725450735730696),(1182,21475229725),(1183,6789217058628868120709),(1184,1724930340168548422),(1185,3579091732649990471688),(1186,3137847),(1187,572024229193990182),(1188,7932928713543084351635),(1189,4686022490508124471376),(1190,32988905996310),(1191,122060220211335),(1192,1261048030589820950),(1193,1878047777884643357),(1194,1053969871321792708),(1195,3449129),(1196,229256362426428),(1197,549492487162134588),(1198,8634121185868729909381),(1199,169328817643556),(1200,229256362557500),(1201,1040455223679312073),(1202,1540278906014556182),(1203,3514711),(1204,252563344724350999821138575364),(1205,20804182054),(1206,1062977070576345257),(1207,69827176439888),(1208,3579091736498750930966),(1209,180871340670984),(1210,95668787273862),(1211,109413085282471),(1212,2810167),(1213,2576128491667288936085707345477676),(1214,208915732856892),(1215,153937466564616),(1216,17181769959),(1217,25636626519),(1218,6510157853),(1219,53332622934076),(1220,8188076061),(1221,32988906012692),(1222,3579091736498281168918),(1223,193520556802121),(1224,188572754493532),(1225,2621481),(1226,2097383),(1227,1148555905367113890),(1228,8188166204),(1229,67077457485872),(1230,3210102802481169088534),(1231,1787965337157812228),(1232,14647975849154721423385),(1233,2695465),(1234,3578997151558109806600),(1235,14095024016102882492476),(1236,810733700538114069),(1237,207993875794555024665588318212),(1238,14021056770475804819476),(1239,3137596),(1240,128105184821300),(1241,8523620412),(1242,139653614125128),(1243,50583239565337),(1244,29058547750),(1245,6247145584145743035067464222392326),(1246,120960574455941),(1247,3578997151558109700116),(1248,12101501001654193168409),(1249,1657385142522028080),(1250,495449291499372592),(1251,486442092244631600),(1252,16576921702),(1253,2531609),(1254,1049455825259896980),(1255,423386199433093140),(1256,3481929),(1257,120960574963913),(1258,1008926177124515936),(1259,20804059161),(1260,210015244501043),(1261,109960827248721),(1262,3440688),(1263,756683907134595081),(1264,20892398829576),(1265,2793753),(1266,905316444572688532),(1267,391858252255903769),(1268,3481897),(1269,1265534037829910536),(1270,262470492037476332790507159556),(1271,3394583760612538630164),(1272,1892536),(1273,17249058913),(1274,572008835561725974),(1275,15976740414958627766294),(1276,8154384229017440518280),(1277,135255500857497),(1278,140753058996377),(1279,32988906012708),(1280,1108007568553975958),(1281,1035945576267300947),(1282,21475328017),(1283,175925887311889),(1284,135255500955801),(1285,9076843046387410083975),(1286,959382182505652377),(1287,1022420481855627428),(1288,968391031027835033),(1289,8560329705975069728903),(1290,1143993478645424169),(1291,103915594285212),(1292,69826371108912),(1293,8560329696077853819015),(1294,684626311486185496),(1295,25636626542),(1296,126454307012669),(1297,109961632350269),(1298,193520556744784),(1299,8523538480),(1300,25502244924),(1301,25502244956),(1302,25502122043),(1303,1387155418031472669),(1304,1711543786435739693),(1305,1261054627659587589),(1306,7859258844035449143429),(1307,12101424440460527869977),(1308,990910129817165981),(1309,954848886466486293),(1310,108312969494662),(1311,2621499),(1312,10920657160112907026437),(1313,8117535783463230546077),(1314,8265123246852728389780),(1315,579421832775745762476176982148),(1316,194065480204296),(1317,981902380337037398),(1318,26391030841352),(1319,3547196),(1320,549710364806472495737670254724),(1321,176473294143496),(1322,122060219670551),(1323,119687567288493311217205314),(1324,17614096571487847391846150224063021060),(1325,1477288984572379144),(1326,2941239),(1327,990909029500002437),(1328,1008921229187940551),(1329,50583239368729),(1330,193520556818517),(1331,193520556818461),(1332,103366442524835),(1333,154487894032464),(1334,3579091732646768836616),(1335,959366236432547868),(1336,123323420585954960334340162),(1337,572013780746444836),(1338,9076870068535266394247),(1339,74357608920976456554971303),(1340,74357498236005667501834374),(1341,2302000),(1342,1044949476249747589),(1343,828750302635253896),(1344,56628070391830),(1345,959382182505652371),(1346,56628070391816),(1347,3579091739247865643028),(1348,139654822863034),(1349,25636626535),(1350,139654017458350),(1351,10921530863939517464601),(1352,1108007568553951303),(1353,170431214927919),(1354,10330559516384411435016),(1355,193520556703823),(1356,14430052536),(1357,1148548762434330850),(1358,208915397443637),(1359,8486502191235465855176),(1360,17114661089),(1361,269902968419197943425664499758),(1362,13208364209365737611315),(1363,15772491878),(1364,5192928283521803745930055792517254),(1365,436899747228958742),(1366,127556503502957),(1367,210565000298556),(1368,436900847076139068),(1369,20805115929),(1370,7342560826347343609896),(1371,63778253305456582278062212),(1372,16510427320),(1373,609136020496080754009288392838),(1374,103374594950228147397926934),(1375,210015244574814),(1376,7932928701997742358663),(1377,828750302635262087),(1379,135805256892580),(1382,15839584452),(1383,1878128044381216828),(1384,15503507527),(1385,1108003720128938134),(1386,6678478045741919027240),(1387,120960574890132),(1388,7859128219301800099880),(1389,15973802081),(1390,1544795152240623686),(1391,1544791303614152742),(1392,120960709206212),(1393,1445703314645237782),(1394,53332421566486),(1395,208928684867629),(1397,1540278906820018201),(1399,1126035162276708530),(1400,170430141210649),(1401,2809904),(1402,169328817643540),(1404,120960574963845),(1405,17181884617),(1407,53332488675410),(1408,69824693108765),(1409,1544804497686716438),(1410,76775608134141813517041800),(1415,8523374645),(1418,135253420482713),(1420,544759511306622050728527675525),(1422,122060220833927),(1424,1040449725517054102),(1427,14020484873251814801468),(1429,1787953244006555652),(1431,29058850866),(1432,17181376681),(1435,846776247694598292),(1437,17181761737),(1438,117112082899092),(1440,8744680027829260558468),(1441,51680402161689),(1442,586853704657659565798866616452),(1445,1261048029516054545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596661,get4 s2596661 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596661 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106278804109dd 0x85e29a8531042e 0xc3253bca770a21 0x6740aa80ff01e6) (w 0x14d4298896c958b 0x257e0da895e92db 0xbc2564c5910b4d 0x2b2e14f82a30202)) (q (w 0x230a574c0791499 0x241a576c2d505c2 0x1da2483c33d026a 0x18f44514af78202) (w 0x2c1e091881e95fb 0x7e214fc581053d 0xc7c1ba4b0980f2 0x2c362a488c29617))) (q (q (w 0x14c629a853109e1 0x1ffa53bc59314ed 0x20dc4694b118b76 0x8742998a7691a7) (w 0x23ec578421d8a6a 0xae43a78b1111f7 0x29de15a87bd05ba 0xbf43418957151d)) (q (w 0x22f42d04a8f84d6 0x218c1578a8b0252 0x9ac17e867f106e 0x75c10b82b70e9e) (w 0x29dc3d4821d101a 0xadc10b4a778b52 0x23ac4334b118572 0x13344a586c30ada)))) (q (q (q (w 0x2c4e24e854507ae 0x2c0c42b86ff0b9d 0x2c5e2a2849d0252 0x2a3a58dc26b0f51) (w 0x2a3e15a87a903ae 0x27ce56489f314ed 0x27ca4d9c2dd1365 0x2e44dd49f39622)) (q (w 0x9ec21e828f0556 0xb744b580a503be 0x1c6c33586770b5a 0x2c465458713107e) (w 0x2c6e17b896d1635 0xb3c1718af7166d 0x203458887bd0b02 0x201c2f388130b26))) (q (q (w 0x2c6c3eb8a7713e6 0x1c6c3448b110f7a 0x1f5c2c9880d1516 0x27cc40385e71026) (w 0x27ec10b49f394ee 0x1ea24f9c9f31412 0x2c440eb87bd12da 0x212438d8677055e)) (q (w 0x165440687ff0252 0x204c2d685a70b26 0x27cc3a787d71592 0x27cc547874e92db) (w 0x14cc54d880d12da 0x9ec4ff49f38a6a 0x27cc3de8a8f85ba 0x20324f9c531036a))))) (q (q (q (q (w 0x9ac5394af79622 0xad410e87a9101a 0x6d44f9881312da 0x144457b421d8a62) (w 0x8743de821703f6 0x16744f988130a62 0x14d42998a7712da 0xdf43b441fb8fae)) (q (w 0x119423884750fea 0x87629181fa842f 0x108421281030919 0x7ec29187a88a63) (w 0x14d629081fa8a67 0x1bb451b84fb1385 0xbf4341868511fe 0x7ec28b880d15d2))) (q (q (w 0x1fa429983d704d6 0x24d421447d78a6a 0x1fd43b483350206 0x85c23884750ffe) (w 0x23fc44c84cf08ca 0x9ac17e86830d0e 0x14d43f483d70a66 0x145c40687d70e9e)) (q (w 0x70c4bf421783f6 0x294c17f453585fa 0x215442b86fe8ed3 0x1f5e09486ff903a) (w 0x201a3fac9410c95 0xbda10bc21711de 0x4fc43347ff859e 0x192c3fa87150ae6)))) (q (q (q (w 0x23da403c3350a8a 0x204c299885584d6 0x7ec28b880d042e 0x20dc21e8aa6842f) (w 0x2a12299c2f70cfe 0x20343f4881380f2 0x1ea413585170a42 0x8763a781fb043a)) (q (w 0x1d3e54588af05ed 0x1ef416e826b0a65 0x87415c82b70f52 0xaa20fdc1fb042e) (w 0x153c2e442178502 0xac4d5421d8942 0x129c25586a08a67 0x17264d086a08a9f))) (q (q (w 0x137a1b4c07906d1 0x7544cf47a987d2 0x166436b47bd9146 0x133423487908daf) (w 0x49c2fc47e98992 0x1841aa480d823a 0xb8413382f69283 0x11be23784ce92db)) (q (w 0x2af24d0c2611185 0x27ce094804d0096 0x17f60f085fd0c81 0x216a320c3f30735) (w 0x1a243264a378cee 0x29ce2b684fe94a7 0x1c9624f81330e49 0x1c921eac47307a9)))))) (q (q (q (q (q (w 0x2cac45147259066 0x241e0ef890694ef 0xbdc4b581ef0519 0x7be34486770cd6) (w 0x2a9e0338127028d 0xd04026805103ed 0xed41d885688683 0x2bde026860c957b)) (q (w 0x7da58dc4850319 0x1a320fac1f5118e 0x51c1d9802506ba 0xe6440f844d086a) (w 0xd761f98413082a 0x12ac2d686410701 0x845204399894e 0x8401481f8918f))) (q (q (w 0x6dc16c82929483 0x9ec0db884485b3 0x99412e88a2908b 0x11dc23586a084bb) (w 0x2c7e2b885be84cb 0x10d201cc0390c5d 0x74c27f41318262 0x74e2ba827f04fa)) (q (w 0x1f0a098c3370261 0x9ac2b5427f825a 0x5d60ba82f8866f 0x29a110c1fb0441) (w 0x7ec4ae40a783f6 0x17ee0fd85fa8ad7 0x2552175c1fb05d5 0x7ec008462f83f6)))) (q (q (q (w 0x5e0fd80168023 0x291a00dc1fb0035 0x7ec04147c383f6 0x4360fd810c8107) (w 0x9720fdc1fb0e09 0x8ac0df47058502 0x255600886d48457 0x25761f183df1241)) (q (w 0x255600d801712a9 0x291e008801b0d1d 0xbda591c2dd0b89 0x2c9614689bb0446) (w 0x1eda594c2e30ea9 0x1cf2595c74901ca 0x26a64d4873501d2 0x72596c3c10bb5))) (q (q (w 0x2cce008801b002e 0x158a227c5af089d 0x5c5234b358a92 0x2ce62a48568948f) (w 0x296259fc0bf0da9 0x38c2fc4a59862e 0xc0c3464b4781ae 0x2d262a685ca8d1b)) (q (w 0x21f239bc7370a25 0x148c2d148899112 0x2d3e0cf8156969b 0x21b2021c04309ed) (w 0x211a436c3f3022e 0x278e1f9841513c6 0x207a56fcadf15d5 0xd72581c49d1606))))) (q (q (q (q (w 0x19d4446862312ce 0x4cc3e24b518cde 0x2d4e03f86be8f8b 0x13c45aac3a70a81) (w 0x8ec5aa4b5789e6 0x1bc25aac4f309e2 0x150c2884b598d12 0x278a5aec5cb16b7)) (q (w 0x164c0bf49e381be 0x162c5aa82a682ff 0x24a25aac1c50a46 0x24a627984f1007e) (w 0x2d7e2be85810546 0x102c29181c50b4e 0x2d8e4f9814896c3 0x6225b2c47113dd))) (q (q (w 0x13cc5b3c4f1063a 0x149c466857d053e 0x77427f48cd838a 0x14ec55144ff8a92) (w 0x23364668b608a93 0x2a8e23e84850035 0x21bc2d385910f7d 0xbf2466c8cd0a46)) (q (w 0x9142e54b6196b2 0x29ee53d8148848b 0xbf25b4c07504de 0x2db632e8b6b84c2) (w 0x18ba5b7c2b51199 0x2a843df4b71865a 0x2dbc3db886f0a46 0xfcc555847116e7)))) (q (q (q (w 0x22ac39e812916e6 0x23365b781ed119a 0x148c0e28b5f11d1 0x2dce142822096df) (w 0xaaa5b7c2b516dd 0x1ae433b86dd154a 0x51a35cc87d0d7a 0xee41ac4aa580d2)) (q (w 0x1daa5bac37706f6 0x34407489e5033e 0x71c19184f693cb 0x215c1474b778a4a) (w 0x19fc0988b2496f3 0x19d441b88d912ce 0x2d437d80db0cde 0x2c92098c27b07e6))) (q (q (w 0x692592c6890cd6 0x195414784e9120e 0x19e432086dd12ce 0x12ac25388d90732) (w 0x27d433786730cea 0xb741f985ad0556 0x239c1ae439984f6 0x198433488330c46)) (q (w 0x394274c82f06bb 0x241e15c89f08cf3 0x21b43ed81310fd5 0x27d646682dd03da) (w 0x1d424f2c9e50169 0x1443689e50cf2 0x233416e811713ea 0x694184867a8cf3))))))) (q (q (q (q (q (q (w 0x2c4409a8b25034b 0xb741f980db04f6 0x269a184c5ad000a 0x2364386871b0d02) (w 0x4d4096828f164a 0x21b62d682dd04f6 0x3fc0798b5302b5 0x269e15c8b4f033e)) (q (w 0x1d44072812909d1 0x9ec1e5876b134e 0xb7433c800510de 0x2bfa274c5e7119a) (w 0x4c43f1467988e2 0x21bc4048591162a 0x4c646682dd03da 0x1d24147812906b9))) (q (q (w 0xa2c13d81311656 0x1446682dd09d2 0x82412481ea8263 0x73c1564209841a) (w 0xd761f98afe8493 0x4c61f986790261 0x230a274cb2f0d79 0x20524d3c47708d6)) (q (w 0x2b72263c3d7098e 0x201c19a88150ada 0x25f443283ec902b 0x1d4137876890cb) (w 0xb7409187d880eb 0x2d616e80b493cb 0x2cc242dc83710b5 0x2b7609889f58572)))) (q (q (q (w 0x7b43a883090731 0xe62184c005119a 0x2b743a8830910da 0xc2600288cd03da) (w 0xc242c881310df9 0xc26274886a8263 0x140948b5115e1 0x4c6466813101ca)) (q (w 0xe6619e833b13d9 0xb2e24f82cb0df5 0xb2a274c26f05f9 0x181c17b42cb8266) (w 0x9cc13882208c0f 0xf7444e84e884e3 0x77c19e899c84e7 0xc2619a83088dfb))) (q (q (w 0x2052435c6c3126d 0x6e442248158a8a 0x1bf609a86fc908b 0x2a82436c3d911b9) (w 0x1c1c53c489d8a42 0x237637689c28e0f 0x2b7619781cf0d65 0x104252cc30314b1)) (q (w 0x72c27947838f06 0x17c2894aff8646 0x4400b86a280bf 0x272c1494b2f8036) (w 0x276645789d89397 0x13c248ec91d05f2 0x9d2117c041045e 0x92e05b80af0496))))) (q (q (q (q (w 0x2cc601b803509e5 0x26e25a9c0670291 0x173c09e871b0aea 0x26e60cf84e4827b) (w 0xba3b4c0790ed1 0x1cfc30d402f862e 0x29044d1877896f7 0x151c58649a38042)) (q (w 0x27664ec898a9483 0x336066845f0811 0x1d6a204c27b0cad 0xc0c18c4307860e) (w 0xc6618289688607 0x1a2a22fc2b516a9 0x14a42a44657860a 0xc1618283988a93))) (q (q (w 0x22921ccc52b1481 0xb9c4a9468b860e 0x22960918aaa8eb7 0x1e7243ac07910e9) (w 0x151409e495395f6 0xf4403889ec827b 0x25a61f08a4687a3 0x22463a888911541)) (q (w 0xde24a0c3c11281 0xf7c0084a418102 0x29742804aab87c6 0xd7c1e8836494bb) (w 0xa460dc829087a3 0xbe2248c4b90921 0x4a458149d993b2 0x2b7c2ba899c9607)))) (q (q (q (w 0x79c3594adf8252 0x1cc53d4b0d8696 0x2d560eb89a480e7 0x7f61ee81fd09d1) (w 0x127c0998af310ad 0x155454d42cb8596 0x1d5242bc4eb0a2e 0x1aea579c73b01be)) (q (w 0xadc47746bb83ae 0x2dfe074876496fb 0x2d8a5c0ca731091 0x2d8e41b883302ce) (w 0x4c25c1c67f0d06 0x37c3b241319022 0xcbc52d4b858e96 0x206e40d814494b7))) (q (q (w 0x2e1e03c83d714d9 0xcac301803d0851 0x13ac28c892e9713 0xb4c16f88ec9717) (w 0xb7e1f4837a85a7 0x186c5c6c83715e1 0x5c00d830a971f 0xe4619583250722)) (q (w 0x6a5a9c12716a5 0x29ac0a448f591ea 0x17b430980ee94d7 0xac4d14613800a) (w 0x9ac13787209347 0x9ec16d80ca9723 0x7e449282929727 0xadc3e085a8924b)))))) (q (q (q (q (q (w 0x23644198b788b53 0x1f060a2861d0c36 0x163a392c8370e49 0x2ec5a14b7987fe) (w 0x8541794b438506 0xae42d242f38422 0x272e4e5814a972b 0x29724b9c97306cd)) (q (w 0x26764ce82ad0ae6 0x2672124c2490a25 0x22a252ecadf0aee 0x4a452e4adf8502) (w 0x29725cbc1d714bb 0x14525ccc1d7066a 0x2e6e2ac81e706a2 0x7e25cec0bf0225))) (q (q (w 0xbd25cfc26b0f5e 0x2dec42342f584d6 0x1bec2bb887c96f7 0x2e8e25c84e29743) (w 0x2e961e783c90701 0xbf2169c2d305f1 0x1bfa12dc2d304b6 0x1b0c1c442d38266)) (q (w 0x15bc40a46ff8e4a 0x29a43b94807900e 0xb4e25682d2902b 0x10a2534c51906f5) (w 0x12c4cf4ba78206 0xcbc21782489753 0x10be292892e8493 0x1d52292c011061d)))) (q (q (q (w 0x15e23a9c7970ea6 0x23043a8492f820e 0x21e61fd88789757 0x109a3d4c1a10f51) (w 0xb6c4ff4427864a 0x14bc2948860975b 0x21861fe890c8a5f 0x10fa5d7c5e71329)) (q (w 0xb744914bb187fa 0x143a5d9ca9d1247 0xe442104bb58a2e 0x252e1eb894a976f) (w 0x2ee614085490b81 0x13ac28881cf0552 0x12bc25487b90a86 0x207442485cb1692))) (q (q (w 0x2eee2f387bf0b5a 0x1e445dec4a30995 0xaa40e8865d0a92 0x28b417685710b5e) (w 0x19fc41b89890b8a 0x1a1c44c8681107e 0x2efe23a82e305f2 0x218c41f8bbb0f6e)) (q (w 0xbe433f8681106e 0x2eee3cb82e30f76 0x142ce859f0572 0x2eec3ab4bc1856e) (w 0x167c15c859d000a 0x7443de459d856e 0x2eee2d8896b0f7b 0x4bc09584af0eb1))))) (q (q (q (q (w 0x9ec2d68859103a 0x1ef412388a29787 0x6dc3ac8653076a 0x9ec14681b9133e) (w 0x2eec09781930322 0xa340db81b90256 0x184a0c8c83704f6 0x267c350826508da)) (q (w 0x194c4764193800a 0x1daa051c0a3031e 0x6620c7c7630bce 0x6440c980a302e6) (w 0x2eec54e85c30a76 0x14097812b0bea 0x19fc41b86350d0a 0x6e40db828f107e))) (q (q (w 0x1a0446c827b051a 0xafa051c26b05ee 0xabc5dd87bd02c2 0x2f0c0c780a301b2) (w 0xa3c51481b70372 0x218c46c883f051a 0xbdc33f8681106e 0xb740a0800504d6)) (q (w 0x2a72051c59d04f6 0x218c38685cb0abe 0xa3c20486610cd6 0x243a0b9c5ad04f6) (w 0x2a7429c89ff09d6 0x13c322418f8b5a 0x218c42c896b1692 0x63c38687030cee)))) (q (q (q (w 0x1e940b980d901ce 0x179c3d585ad1622 0x1405187550f46 0x9ec16e859f0572) (w 0x24bc21040a38b3a 0x1bec3d0418f8852 0x11441c68a9f177e 0x13ac18f8423148a)) (q (w 0x14e427884f70b12 0x28a42e281b501a2 0x236441f828d051e 0xbfc33f8681106e) (w 0x64613d84c305ba 0x10f42e288f90ec9 0x1a040da8837107e 0x22cc17c89ff0cfe))) (q (q (w 0xb7415c80050322 0x1bec3b0419184f6 0x19fc0688837119e 0x119423a82f91316) (w 0xa453b419384f6 0x26245d6898b0b62 0x99c13087a70eaa 0xae40c9819104d6)) (q (w 0x167c2ce827b05ba 0x14bc5df41918146 0x1e7c3ad86808327 0x170a0c9c1930ea6) (w 0x3ac41b883f1776 0xbb433f868101b6 0x1d7c17c84711316 0xadc0c987671166)))))))) (q (q (q (q (q (q (q (w 0x1415c827b05ba 0x6460c880a30b3a 0x143a074c0e91315 0x18ba0c9c51112ee) (w 0x2d642b341998afa 0xafe1a1843e848f 0x8de27882370081 0xd5a15fc4b5057d)) (q (w 0x2922236c3b9002e 0x9420c452f80f2 0x1b3c31280e30296 0x26ea329c6c5111a) (w 0x840a247538a7a 0xcf452e40218292 0x842fc475b83be 0x1a0c41b81670f8e))) (q (q (w 0x18dc48547678cfe 0x24023804b0336 0x2d0c010814914ca 0x1c945bd861b0d86) (w 0x1332023c129093e 0x186c36181490156 0x522055c1290e7e 0x1f1c15780211752)) (q (w 0xf5436786770c4a 0x1974055849b0702 0xb8416a825f1146 0x4a457282f905fa) (w 0xf5402589ec8157 0xabc24d80210292 0x1cfc0b388990f8e 0x19fc3418687106e)))) (q (q (q (w 0x2ae0948ae50156 0x97e5738a2d1145 0x71c2798037040d 0x164c2758bb4838f) (w 0x1c8c04687b087ab 0xe4424084208c6f 0x243e2c68b3c9167 0xc1a497c4690701)) (q (w 0x10642098049004a 0x10fa012c1450296 0x72183c30d061e 0x11c423a86a51486) (w 0x22d4150497788ca 0x26ee14582cf05c6 0x7e24f6c51709e5 0x24ae13480771256))) (q (q (w 0x290e2d885af0a91 0xa3a53bc2dd05ed 0xcd44c64b5985ba 0x2ea6135874e931b) (w 0x2364419887310f9 0x3740a2861d0c36 0x11e41f989ee90e7 0x6bc0d98512975b)) (q (w 0x12f425d8954976b 0x2efe18e85409777 0x6b410984f309e2 0x2b2a5e1c5210366) (w 0x87c0d681b10426 0x1b7438d8b809597 0x75c21e86730cee 0x8240458276978b))))) (q (q (q (q (w 0x6b400a8213040a 0x1772104c219035e 0x45c06542778b2a 0x8262918208978f) (w 0x6b4109851716ad 0x2f263c68b578366 0x2f2e16e88d312d5 0x13c05c80290c89)) (q (w 0x2b2e15b8aca8c8b 0xd8a104c2b90411 0x2b2c36a843d106e 0x54007801904d6) (w 0x8243b743638e72 0x82639c84f906c6 0x2f221b1c26b0d1d 0x264c34742098412))) (q (q (w 0x6bc00a87368e73 0xc942a047378366 0x1c0624287009597 0x2a425e4c3f70825) (w 0xee41ab4a918926 0xb3c16e8814979b 0x6cc0d6850c902b 0x2d865b089c28a1b)) (q (w 0x1436278850d0a81 0x9ac4e0836105f9 0xd8e1b18b6086c3 0x147c19783610d1d) (w 0x3c00c85110a2a 0x8240d981af002a 0x6428f8362835f 0x1ce21b0c015001e)))) (q (q (q (w 0x540078019056a 0xd8c40a82f886c7 0x1b3c344864d0ee6 0x6c453782a286c7) (w 0x19fa39cc1ad002a 0x2056104864d171a 0x1b0437b85f1119d 0x19343418167102a)) (q (w 0xf5c266849308ca 0xd8c4c784710d4a 0x5400c800f0412 0x20565cc868e8be3) (w 0x1ce446782b50f0a 0x11942f8877314de 0x263c23886a508ea 0x64007820906c6))) (q (q (w 0x175447145f1802a 0x1cdc5da85bb07fa 0x164c0d7854306c2 0x11c435285f10f1a) (w 0x6c400c8363131e 0x8640d98015001e 0x84c28641af86b6 0xa921b0c1b3035a)) (q (w 0x208a1b1c77314de 0x1df218ac3150a76 0x28020d7c1af1786 0x2a84471450d896e) (w 0x164c28b86b30a22 0xbc408a82a48be3 0x3c0d880190426 0x8240a0821f035a)))))) (q (q (q (q (q (w 0xb740728768822b 0x1a8c3c0826b0daa 0x82400c8015001e 0xea41cf80b6843f) (w 0xe8c05b4737865a 0x1cdc27a85410cbe 0x75c28547378342 0x281c39cc68312ae)) (q (w 0x1a8c1358b570d9a 0x87c08a87370dca 0x8240a080950d1e 0x8641b0852304ea) (w 0x6cc0d787891786 0x3c00c8213035a 0x75c2844095802a 0x25416782a501a2))) (q (q (w 0x1b340d681b1043e 0x2f0c10486a316ae 0xd84291868f04d6 0x25600a800f0032) (w 0xb3c16e82e306c5 0x4560d680150362 0x1b34104873905fd 0x9ac5e186a316ae)) (q (w 0x4541b085230d1e 0x540078019012a 0x562418a38801f 0x10fa00cc04b028d) (w 0x145436640958b2a 0x12dc1834115839e 0x6be23585c2835b 0x6b62cb800f0359)))) (q (q (q (w 0x184a0d8c08f06ed 0x45c0bc41b388e2 0x6740af81868427 0x2ccc24481970202) (w 0xb3c1718a110c72 0x13244c3813b0d9e 0x10fc2228493022e 0x1b944ea89770b2e)) (q (w 0xc34185897703fa 0xe2c0d689d5061e 0x6b60078385071e 0x1b542cb82130889) (w 0x3c187830d035a 0x8662338a70835b 0x1c3c55f85430229 0x3c18683111432))) (q (q (w 0x45617e867f10c6 0x45410fc493060d 0x1afc2ca800f04d6 0x1a456f4361835a) (w 0x52401087c70556 0x87a1b1c1670ce2 0x143a10fc595001e 0x2afc2a186cd0a3e)) (q (w 0x3c18683110b9e 0x111408b83628a2b 0x149c0d845cf8b2a 0x145438a85cf165e) (w 0x9bc13382610dca 0xd84347821f022a 0xe3c180867d0b2a 0xe141c5830d0616))))) (q (q (q (q (w 0x6b435f800f061e 0x6c623b8314822b 0xb8c36a81011665 0x68c15c815d05ba) (w 0x9ac372868f0116 0x19fc17c82fd04de 0xe141c5838f10a6 0x111408b84bf001e)) (q (w 0x6b435f830f061a 0xe2c1c281150dde 0x1654249800f071e 0x4542ca8306822b) (w 0xccc4614115801e 0x35c07185f4835b 0xc1e2a485be843f 0x144c28782530ab9))) (q (q (w 0xd8603c8a94862b 0x12fe18583110c5d 0x29e2289c4b70129 0x147453c45158a2e) (w 0x19c6290862e8b9f 0x173a351c4830841 0xc4433845cf8b26 0xe2c1c78b2f0616)) (q (w 0x5fa372c00f070a 0xe1425f417f856a 0x18ba25fc523001e 0x164c28a47378a46) (w 0xc3418888150d9a 0xc3c50686d1097e 0x45452586e50616 0x3c1c783850716)))) (q (q (q (w 0xc3418885148e73 0x14562c9800f097e 0x1afc5a781171115 0x275459988ef0202) (w 0xadc0eb847108f2 0x1a3c19a8b970dde 0x1a9428a86cd097e 0x1b9408a8a4b0e72)) (q (w 0x3c1c7838b070a 0x296434c83d08ed3 0xf461f98135025a 0x131c24d84950d76) (w 0xcd41f983010cfa 0x145436684bf0d1e 0x45452587390d4a 0xe3c1c583850dca))) (q (q (w 0xf42263c769001e 0x201c44584ab094e 0x131c4ea88ef0d7e 0x2e5c37782b70ed2) (w 0x1454366833503ae 0x12fc34787390d4a 0x45452583010cfa 0x3c1c783850716)) (q (w 0x4cc52543018dca 0xe3c1c2838b022a 0x8d447843d1801e 0x2412263c23d09ea) (w 0x1af4344851585ba 0x148c366868f10fa 0xc2c188862f0a2e 0x1b9418086d507e6))))))) (q (q (q (q (q (q (w 0xe141c581151496 0xf461e8800f071e 0x7408a82f51495 0x12fc1c586d50d1e) (w 0x1a8c1c783850602 0xc2c18783d10d4a 0x2e5c368401d801e 0x145c36683350a62)) (q (w 0xc3c18583110c5e 0x1b9408a8a4b003a 0xf4435284bf0d1e 0x3c1c7838b070a) (w 0xbd62a28866803b 0x302188c4b50181 0x15bc21a43858962 0x524299814a871f))) (q (q (w 0x12fe2db8b7887a3 0xdcc298c9150c5d 0x19f608384248a67 0x1a6603f80850d81) (w 0x1413f8af10011 0x1a96008801c8d47 0x1aee1f181fb0036 0x13843bf84e50966)) (q (w 0x179c24846cd8bce 0x120c23e87f70d2a 0x1f3c27b4491890a 0x171429c831f06f6) (w 0x1a04341883f12ae 0x26d43d5826b120a 0x11ec3b5895d05c6 0x1a56232835b0906)))) (q (q (q (w 0x1b462e2887f1209 0x2e644e446e585c6 0x27341534739917a 0x2b0c26d85e88ed3) (w 0x242a3bec4010d7e 0x9ac0f98647106e 0x13b40eb85a7117a 0x72c407877d141a)) (q (w 0x1eac15b81b513e2 0x13b42d3477d8b52 0x108c3c0c4290afe 0x23040e282b70efa) (w 0x1efa3bec7bf0fee 0x15fc4e64789838a 0x1a5634a8ad68f1b 0x255c0fc80790fd6))) (q (q (w 0x6d4482826b0d06 0x20023e7c7ab0ea2 0xfc41fe8465114a 0x20243a884250852) (w 0x169c39c87ea902b 0x1eac40a84ed063e 0xa6414e87510f9e 0x27ac423429d859e)) (q (w 0x154e2a981f88e73 0xf3c3e7c473099d 0x208e03c8a6a902b 0x8400485f504b5) (w 0x19fc30d8b43076e 0x204424f873f16f6 0x168212dc1210fb6 0xff421284ed0bd2))))) (q (q (q (q (w 0x1fdc12d8801117a 0x130c3d5877d0ea2 0x1c1212dc7bf0536 0xab445681f3133e) (w 0x1ce441b89e900da 0x3440a2861b0c42 0x75c09487db1022 0x26d42d344ed8eb6)) (q (w 0x1efc5cc84ed116e 0x13b44f8880e89db 0x124c5c344ed8f56 0x26d435f80d1163a) (w 0x178c1fe81cb0ed2 0x6d427688c91002 0xa7412d87ab0ea2 0x1fdc3df877d0f12))) (q (q (w 0x27245cc89b484b7 0x13b646285a51002 0x26d42a9c0790aa5 0x12c449047058252) (w 0x1e5415f836d0eee 0x1a14482436d87fa 0x1ce63b589e905c6 0x1da403c810f03f2)) (q (w 0x20041fe836d0fd6 0x13b42cd826b0e0a 0x9ac2a9436d8f56 0x27341fe88010252) (w 0xdb414d89b5036a 0x1a521b6c7ab036a 0x1ce40f944ed8536 0x22dc0eb810f04d6)))) (q (q (q (w 0x6d427685a71392 0xdb63a8836d0f56 0x1e4135878703f1 0x96c404836d0fd6) (w 0x1d443c487ab053a 0x1fdc0da87bf0efa 0xc7c2bc89d284b7 0xa7656b803d0a42)) (q (w 0xdb6480831f0af1 0x27fa276c26b03e5 0x9ac5b0455385ba 0x75c19a899c8b37) (w 0x1c1629189fa8d2b 0x2a3a39cc49f1319 0xf244b8475b836a 0x1d6c12d477d8936))) (q (q (w 0x11ec240846c84b7 0x5223adc4e109c6 0x29e2027c069009e 0xd34371405f80be) (w 0x31c0c146e38b32 0x10045414787817e 0x1e5616b87bc8f13 0x171232bc3b30cad)) (q (w 0x1a8a174c2e90a7a 0xd02433c06d00ce 0xd062198435157a 0xbbe0c282ef0319) (w 0x27b2445c4b10ab5 0xc8433e48ad89d6 0x19f623f84228643 0x1484480858909e5)))))) (q (q (q (q (q (w 0x3f421148c1863e 0x88c14948c98802 0x272404f4223844a 0x29a41ac409f89d6) (w 0x732112c00b010e 0x9ec4c542939042 0x20863a086d086b3 0x1954478c26305f9)) (q (w 0x133c23383cf0792 0x20fc34386cf145a 0x11c430e86230c4a 0x182e1eb860a922b) (w 0x11c441f8a2d04c6 0x133c2338ba492bb 0x17d42fc895d0d8a 0x1e6c5198951023e))) (q (q (w 0x123248ac471122a 0x1c8a4aec383071a 0xd0c0084971811e 0x25c41bd47c38f86) (w 0xeec1d0895492e3 0x2fc1bf43bb88a2 0x1a4c489843688a3 0x108a349c1291066)) (q (w 0x102c2328475116a 0x1d04557881c9227 0xb5457e81be92ef 0x171401182291526) (w 0x20fc0fb81f3163e 0x1bc437486770ca2 0x8a60eb826b066e 0x17cc27f85751525)))) (q (q (q (w 0x7cc01181bf0c76 0x19dc32888eb03ee 0x75c13586f10dce 0xf9c1f0895489ff) (w 0x27a434282c28dd3 0x1ba4391807703ee 0x11242c88afb0f62 0x1c2a283990f7e)) (q (w 0x1eec3d682d509fe 0x13fe1e381d704d6 0x7dc4f48685140d 0x229a4c6c26b00ee) (w 0x263439186e90966 0x1efc2c88afb0f62 0x14ec29e84ff0e9e 0x9ac3dd83c70452))) (q (q (w 0x8a64ca87b903ae 0x255425c813d0f7d 0x138c242847d0926 0x1ee40eb82291372) (w 0x242a114c19f132a 0x2cd42f944ff928a 0x6fc114863b0b7a 0x25b401182d50e82)) (q (w 0x19fc0fb81f305ee 0x19cc41b89e90dda 0x26543dc81d70f76 0x7ce4fa879704d6) (w 0x212c283834f04a9 0x12dc22184410b0a 0x242c15787b5022e 0x27d43cb81d703e6))))) (q (q (q (q (w 0x164429089950f72 0x7cc47b87be83e7 0x1ee44fa879704d6 0x12b409e41f3932a) (w 0x2a842ca87bf0f6a 0x1e5c0eb81f30b42 0x7ce4ca89f50f72 0x8a62a281d710b9)) (q (w 0x15f43bb831f0ce1 0xe5c4bd45f38afe 0x15a42b182bd0872 0x56c12c8271022e) (w 0x68c04580a50416 0x1c8c2b981cf03ba 0x1c7c15882f50a06 0x23343d985f30f62))) (q (q (w 0x16b43dd87ad0ee6 0x1c4c41f854509f2 0x1ed438b86ed0d6e 0x148c45585a70b2a) (w 0x1c5409f82290f2e 0x1efc545871b0cee 0x632045c1f30bce 0x1c6c04d86890ffe)) (q (w 0x124c0aa881d0126 0x68e08a869b01e6 0x27419484c705dd 0x12140d180ff013b) (w 0x13ac3b9888b12aa 0x68e0cf879704d6 0x82e1c384851631 0xec27881890319)))) (q (q (q (w 0x2554317847d147a 0x4dc0a681150416 0x20c53c834d0346 0x164c2f387bf1426) (w 0x67c28b84eb120e 0x22c3dc89f10b3a 0x8440c941a383e6 0xd5427883c10a82)) (q (w 0x1843178323147a 0x8a600684eb00be 0x13ac11484850139 0x197c0c48786813b) (w 0xa4c45684f1074e 0x18404e86d5018e 0x241c2c9805f029a 0x16740cf851709d6))) (q (q (w 0x7cc04587b913e2 0x209c196409d8346 0x282c53c836f06aa 0xde41de8314818f) (w 0x1b54586834b0326 0x55408180f3065a 0x164c2f3862f018e 0x67c28b84eb120e)) (q (w 0x22c3dc89f10b3a 0x31e04e81a303e6 0x10403182110be1 0x145c18e83a706aa) (w 0x2b32079c38309d6 0xe0c18a80f3168a 0x164c0f985e7018e 0x1ee42758517120e))))))))) (q (q (q (q (q (q (q (q (w 0x552063c1a30116 0x27406380ff1662 0x13ac4f8859d033e 0x7cc04587b90a2e) (w 0x27612b80a88117 0x1b52054c269144d 0x1b52063c139026e 0x1624200805f00c2)) (q (w 0x17c480894080c3 0x2b6c28b84eb00c2 0x164c04587b7018e 0x3ce4868061920e) (w 0xc9c52f83a106f5 0x1dc41e0895506aa 0x16241fe83ff00be 0x1edc2d3815101e6))) (q (q (w 0x2c48385930116 0xaea030c51700c2 0x13a430640f38a46 0x4843e381490042) (w 0x1eb43cb8b150e7a 0x4f20d1c5950f62 0xcbc4b941f383ae 0x165437b843f022e)) (q (w 0x2c089422987fa 0x103c02783d084e3 0x1e41b4814b0a16 0x9ac1eb87ad0e7a) (w 0x1bc432886250f2e 0x2172149c6eb11fe 0x212215ec677027e 0x3cc2d042f590c6)))) (q (q (q (w 0xc9e4ca87b881e7 0x3ca1b4c4790dc9 0x2c12079c5950116 0x1b5c0f1c1e30402) (w 0xd1c28e8a990d66 0xdbe3d8810d0f62 0xe5e3cb88550f71 0x161435485070a25)) (q (w 0xfcc23888a487a3 0x1c344fb8702881f 0x131e14087bc8873 0x8a4281ca250f65) (w 0x208c31284930d9e 0x1c52114c07912a2 0xaf62e5871b057a 0x64a114c3d70451))) (q (q (w 0x22cc4aa457391c6 0x19c640d84ce8be7 0x2cfa36bc4b10be5 0x222c1c2842315f2) (w 0xff437185f308f6 0x31c22245f38b32 0x166436a811306a6 0x1b565dd885e8227)) (q (w 0x1dc63ba816f06ad 0x267a04ec3c50139 0x20c23bbc06f00d2 0x1a5c19347879096) (w 0xf7c39187b104de 0x13641d089550dd2 0x7c234bc08b0e7a 0x11f43d987411352))))) (q (q (q (q (w 0x22c232869708f6 0x3cc2d241f18b5a 0x1ffe3da86978b2a 0x1cf20f8c4d903e2) (w 0x18943db808b108e 0x209e1f984130d62 0x7c43df859115f5 0x26a4413485d89b2)) (q (w 0x119423d847d0f66 0x2da2413c7b70116 0xf7c39187b10246 0xe8441389550dd2) (w 0x209e3db808b0e7a 0x1e1e1de83b90f0d 0x229e1ad8baf1799 0x1dd4453885d0f61))) (q (q (w 0x1ed43c3895502de 0x7c43df8591104e 0xe841dd87b709b2 0xb164ca82c483e3) (w 0x209e1dd838d08aa 0x16b40f883c712dd 0x1bfa413c8270f7e 0x2ec242ec1f108ca)) (q (w 0x21743da88a78b2a 0x7c426184890776 0xe8441389550772 0x22ce2918796904f) (w 0x24362c883ed0f7d 0xe344a0c8a70911 0xfae1d083eb14c2 0xe841c683b91281)))) (q (q (q (w 0x21741f587b48773 0xfae0f884c30776 0x23f41cdc5770735 0x23f62d685cb0556) (w 0x140c23f874105f1 0x1c3438586891132 0x52402581a28a07 0x9ac455873d13ae)) (q (w 0x68e312867705fa 0x1c2e0d186cf1449 0x1c2c34388991449 0x25061ad8a990e17) (w 0x2e7401e8aad0b89 0x178c32d87410b3a 0x140c4a087b308fe 0x156c1b8836b022e))) (q (q (w 0x255422983eb087e 0x21743da85950772 0xe840f884c3104e 0xf61e384650776) (w 0xac34641f188b6 0x13f42ba82aa8773 0xfae19784fc8777 0x2ada229c08106e9)) (q (w 0xa420a4087810e 0x7920dfc1bf062e 0x2c820f2c4eb0a36 0x165422244fd86a6) (w 0x17d2281c3fd0692 0xb8412088ed0042 0xbe417e8a3f0f8e 0x19fc30d86770c72)))))) (q (q (q (q (q (w 0x1eb440e88530e36 0x45c39e80450f76 0x165406084930a06 0x1082120c3fd0f62) (w 0x2eec18d8375007a 0x165406082410f7e 0x1ec41a4850300aa 0x7c4585424187fa)) (q (w 0x1ec41a482410102 0x90625a86d683e3 0x110c19784931285 0x41c4304503888a) (w 0x1c143cb451b818e 0x58c0b08399000e 0x20fc376817705d2 0x1b3c36286c90c66))) (q (q (w 0x1ee40f883d70996 0x3dc089830d05c6 0x34408388b50206 0x1efc36a8393167a) (w 0x111420587730f5a 0x146c37b84930b2a 0x22c3db83fd1226 0x22ac0f98326820f)) (q (w 0x1bdc24985e9118a 0x41c2e3808b0a36 0x1ec411488b2820f 0x41c39e85bb0a42) (w 0x1a5c3db86f7022e 0x16b44a589b08227 0x1edc0898493064e 0x17a2089c5bb0d2e)))) (q (q (q (w 0x5862e381130be6 0x1c5433b813f0775 0xcbc08b85cb0e36 0x16b41fe80950dee) (w 0x9040b087b90e4e 0x44c2e383fd0bd2 0x1bdc05f830c812b 0x9c2089c8a7163a)) (q (w 0x12d44aa413f8026 0x16dc12a41618962 0x119448d8bba82c7 0x7c604a87bf07fa) (w 0xff457c8113119d 0x1dcc23281f103e7 0x8a63bb86a083e3 0xc7c5ce803306f5))) (q (q (w 0x906083852106fe 0x3ce47785e701e5 0x51406889350cb5 0x1b3c363862511fe) (w 0x41c39e898f07ae 0x3cc3db811703e2 0x1efc45386f7065e 0x82a079c7b1012a)) (q (w 0x82e0cf800d01fe 0xee01d83a90659 0x1ec43ae81010e85 0x158c0e78b5a84e3) (w 0x8ec15242e983ee 0xc2a11dc1c909e2 0x72185c4f30c06 0x13d2185c30b0396))))) (q (q (q (q (w 0x604482430d8312 0x158a193c0790303 0x28621ddc73b04d6 0x12fc00b44f5895a) (w 0x42c00e44bf8aaa 0xe4427740f981f2 0x42c5a088ac8217 0x146e28b84eb0722)) (q (w 0xeb61d683a91599 0x17ce471821b0a6d 0x113e1fa846b089d 0x180e23d8481148d) (w 0x27a112c2250399 0xa1c00e409f8a2e 0xa8615381cb0542 0x267c0788019055d))) (q (q (w 0x143200cc61503b2 0x98459c450d8b2e 0x89c2e0461584be 0x25f2113c2e105ee) (w 0x1a5e17182f710fe 0x282236bc3f313cd 0x13e404f48278b2a 0xe162018384813f)) (q (w 0x2c423c3c4bd0f0d 0x13ac2f8485d961e 0x1df6198877c8be3 0x2eb2039c26900e5) (w 0x28ac12f48b381be 0x19545a488ec84bf 0xbbc11a818c8cab 0x8f417740398072)))) (q (q (q (w 0x28ac1dc42358cbe 0x8f632084110826 0x170a1dcc211142d 0x11ba225c5af0896) (w 0x4a444043cf879e 0x244e16e898688df 0x2234208802b01da 0x299454388810d8a)) (q (w 0x225a076c47107e6 0x225e2cc84eb0a32 0x1fe44018b990fc5 0x44432d88ad1182) (w 0x18ba460c1cb0656 0x13ac214891b8756 0x1f842918826926b 0x25063ef87b1119a))) (q (q (w 0x1ec44a0810908bd 0x57401a830088bf 0x9c40cf82a71586 0xb3c1718a230d3e) (w 0x9c63d882b70282 0x9c4468874f0fc9 0x1fac22f879d04d6 0x9c63d882b711de)) (q (w 0x3062cb84b70181 0x10ca22fc9af0b95 0x10ce0948aeb0cae 0x2d4c423821f11e1) (w 0x51a32bc6250d12 0x1ef234fc06d01c6 0xa0c1408571044e 0x10fc1f18356844f))))))) (q (q (q (q (q (q (w 0x15ec1c184dd0d52 0x89c15749418b0a 0x263a113c0050556 0xadc2d2452f8a5e) (w 0x25163c384e29287 0x252e2f3859515f5 0x255627083a109c5 0x2bea4b7c3ab1599)) (q (w 0xd5418a497b8bce 0x1c0638087c2931b 0x26761ff847b13a5 0x29e41c1800b16e1) (w 0x20d24d8c4eb062a 0x293209ac33d026a 0x704177426984d2 0x8d456684f10076))) (q (q (w 0x1a2416142ef89d6 0xfd41fb8a58906b 0x18421fac4190826 0x9ac30546118272) (w 0xe043c887ce8c17 0x1e463f4849b092a 0x1eca3e7c26f1279 0x1fa62328471174e)) (q (w 0x20863ab84751041 0xcdc4e381710525 0xf5c0f6826b1042 0x11c40f887b28527) (w 0x27142de818083e3 0x150c3db83d70526 0x9ac415809f0bce 0xa4e03c81410b8e)))) (q (q (q (w 0x1ee414982d30f7d 0x7b415d81291732 0x75c15e42938282 0x27c43dc87271043) (w 0x5040f682bb0b5a 0x164455c87b09057 0xaec149882b0f7e 0x1b5a149c14103da)) (q (w 0x20ae09489e115ee 0x267c3c8804b1491 0x32a4dac8a30cba 0x2b8a4dcc2d50502) (w 0x7740ed82fd0632 0x38c41589b504c2 0x27bc176849b01ae 0x11c41f988b301da))) (q (q (w 0x2ae09489b90156 0x3b644c87670f21 0xbf407d868703b6 0x1a1a0edc12904c2) (w 0x62076c12901da 0xd8c13f80210156 0x1b3c36386770c4a 0x228c32e82e30f22)) (q (w 0x26e4149896d05f2 0x1eec3d681db0252 0x1a0c5b180ec8033 0x1eb43dd80190cfe) (w 0x4a45c140198252 0x13436b80f08157 0x4a40a481450096 0x2592000c0010006))))) (q (q (q (q (w 0x20cc15782ab00a2 0x185c000861b106e 0xbe413082e3041e 0x26e4055896d05fa) (w 0x124436640018252 0x212438f87bf119a 0x68432181e109f2 0x1d0421a87231146)) (q (w 0x15c42bb826f04c2 0xaac4b682fd05f2 0x20cc4318687055e 0x1eec30d8623106e) (w 0x782001c9b90f2e 0x183c321807b066a 0x12e13782611146 0x19fc41b88cd0d45))) (q (q (w 0x26e43cb804b05fa 0xc01081450292 0x643db87bb0002 0xb8417181290526) (w 0x20cc4b282aa8097 0x25e413f404d906e 0x267c03d81e1104a 0x984451860f0c86)) (q (w 0x13433f82fd04de 0x5244dc87ad0096 0x1eec00080030042 0x4a414980190f6e) (w 0xffc374404b85c2 0x124c241842309be 0x267c10f88790f66 0x228c47689670342)))) (q (q (q (w 0x9bc13086750e46 0xb8402580fb055e 0x844dc87ad0e82 0x4001814501a2) (w 0xa4c00c87b70f76 0x112c1c040038252 0x13441f853b0766 0x1a043b389990e7e)) (q (w 0x32c17c85710cfe 0x1eb43dd80010006 0x2a2c2fe40038252 0x20dc43182af1692) (w 0x296c456404b8b5a 0x2c240e781b50d66 0x1e447f895703ee 0x22c001873c80a3))) (q (q (w 0x1ee1ed89728007 0x1efa055c9a7060d 0xc3ff40ed872e 0x3c42f380ec81e3) (w 0x3b402889dc81db 0x1cf43d8879704d6 0x29402541e18116 0x29ec4dc883f00d2)) (q (w 0xbf4090867f0d02 0x11e434b404b8b5a 0x1ec43dd804a841f 0x784045873d03da) (w 0x12e07885e70f7e 0x16fa0f0c21f11d9 0x12bc2af826f934e 0x1c2438a881d0b96)))))) (q (q (q (q (q (w 0x16b409089b906c6 0x1eec025826704c2 0x1ecc045873d0f5a 0x3c42f387bf012a) (w 0x12e3d880030f6a 0x1d040d08aa309bd 0xc7408a816105f2 0xdec1a483430646)) (q (w 0x1c8c1f4808f06f2 0x172c38d868909d2 0xdbc39380ed0a4e 0x1efc2d6804b06b6) (w 0xc3da80f10bce 0x2c540b584628007 0x122a025c4030b2a 0x22e01e80030482))) (q (q (w 0x226191808906f5 0x230c13081dd01f5 0x1c2c4dc83cd07a6 0x22c23f87b305da) (w 0x16dc08b804b08ca 0x1f0c3dc84490ab6 0x1eec3b98349068e 0x1edc54c835b0f5a)) (q (w 0x149c2d085e91776 0x68a025c0030b2a 0xc4c20886b10d12 0xfc42c484710e6e) (w 0x110421f87b3022e 0xd6c5dd804b114e 0x149c2d085e91532 0x12e00187b70b2a)))) (q (q (q (w 0x22e21f85890a65 0x1c2c0fe83c712e1 0x2fc32d87b308e2 0x149c1ad8349022a) (w 0x2fe08b80030f6e 0xdcc10183a309ed 0x2fa076c31d11ae 0xc742ca8b1503fe)) (q (w 0x2a6402580ed0692 0xe8c04440bf8a4e 0x9cc391408996ee 0xc3db83e501e3) (w 0xdec04780f082c3 0x2fc221849302c2 0xd240448115080a 0x2a64025831d01da))) (q (q (w 0x149c2ca80030f6e 0x22643188fc8097 0x11c405fc4a51105 0x1edc2d680950f66) (w 0x167c55440958006 0x1ddc5b5825e81db 0x20fc0a2814901ae 0x1b3c36286890c4a)) (q (w 0x1cf409080f1931e 0x1eb429185a70572 0x1d020b0c0030f6e 0x4ec36a82f9090e) (w 0x1ecc08383fd15f2 0x133c367868902c2 0x165400187b707ae 0x2c006804b0f62))))) (q (q (q (q (w 0x1eda006c0950f7e 0x3404ac00303e2 0x1a6c30a87b8801b 0x1bb4078811703b2) (w 0x1b243298689107e 0xf5c4c786cf0d8a 0x2543d687bb0ee6 0xae439e87b1001a)) (q (w 0x3cc3d980030f6e 0x22a2006c2770096 0x8402782430176 0x66c0cb896d028a) (w 0x18e409089d7147e 0x1b3c34486770c4a 0x1cf400684930992 0x1eb43dd82770572))) (q (q (w 0x1edc02587b1012a 0x2144367400d8006 0x1e5c04a84c90097 0x13e00187b7001a) (w 0x13a05dc2bb1531 0x234562404f8926 0x1c8c08b84410692 0x1a2433b82c3055e)) (q (w 0x13c3b9881d0e36 0x165429085a10b3a 0x2a6408687b903ae 0x31a0b0c00d0f2e) (w 0x22e220808b0646 0xc8c1bd83c70e15 0x1edc08b80c702a2 0x41c3d9835b0006)))) (q (q (q (w 0x1db20b5c5211532 0x21c18787c30646 0x217c2ad8589080a 0x1dcc045834902d6) (w 0x22e290804f0b2a 0x22c3df84a502c1 0x2ea045c0030f6e 0x24ea045c08b001a)) (q (w 0x2ee1eb852f14aa 0x254220832f1275 0xc3db808b0f62 0x2a020b0c04f00ca) (w 0x9ac0b0816b822e 0x1edc1eb800d0f2e 0x1ee404587b10006 0x3442cf815882c3))) (q (q (w 0x1efc44683f51096 0x151c39386c500d6 0x2714267893b0a86 0x1edc1eb80950f76) (w 0x58404587b10006 0x165422181070f66 0x1ee40b58441065e 0x343cb826b0a2e)) (q (w 0x1e405d4159809e 0x1e5c04a81590e7a 0x22c3d8804f001a 0x2ba05dc0030f6e) (w 0x17400b85790752 0x2b140ce800b069e 0x21b403283c70e46 0x1e5c3b9836506be)))))))) (q (q (q (q (q (q (q (w 0x104435689d1065e 0x22c3d8800d012a 0x16742ad80030f6e 0x110405d85a70b42) (w 0x13c2ca844307e2 0x1b3a02ec1070f66 0x1c8c1ec84cf106a 0x15e401a800b158a)) (q (w 0x167402e831309e6 0x11042c485a70b42 0x2542ca87730886 0x1ec4027800d0f2e) (w 0x2ec00187b70116 0xeac244405d8e7a 0x100c27984ef0072 0x246c27740958b12))) (q (q (w 0xe0c1c68488815f 0x2be05784eb06ae 0x10fc05780390085 0x22c027800d012a) (w 0x4e406381070006 0x1740a6814f02a2 0x169c39e85a10b3a 0xd5a021c0bb0b2a)) (q (w 0xe3416484610062 0xa2204ac84d030a 0xd5c0c180310582 0x12241c6845708aa) (w 0x2562ca843f012a 0x25420184891099 0x1674021803b0652 0x169c2d0814f029a)))) (q (q (q (w 0x22c02785950006 0x4dc06381070176 0x10e39e805d0272 0x10c07989150f65) (w 0x1e5c027808b0f62 0x1edc3d687bb001a 0x643da400d8006 0x6600187b7001a)) (q (w 0x2c52021c47101e1 0xf40c784210afe 0x1cf4290831f06f6 0x13e032803d8032) (w 0xfcc00186790f6d 0x17600687b50f66 0x16b405f404f809e 0x343e287b48117))) (q (q (w 0x1efa04ac0030f6e 0x241c3dc8b130bca 0x1ed400c873d0f2e 0x1ec400187b7001a) (w 0x11d436540af809e 0x22243e940bb85c6 0x31e34a85750aee 0x45c03087b90e3e)) (q (w 0x1d5c45a819d02aa 0x1dc13587230176 0x2543d983d7015e 0x1edc032804f0f62) (w 0x1cf400687b50006 0x1c7c5aa404f8032 0x1ed400187b70f72 0x1cf4455804f001a))))) (q (q (q (q (w 0x1de2030c35b0032 0x194447f81f90b72 0x150c4e186f10dd6 0x18428b84eb15b6) (w 0x9ac02780030f6e 0x18600c873d1156 0x1ed418f82cb0f65 0x22ac3db826b001a)) (q (w 0x25600180190e7a 0x14cc11c83a30449 0x2be4568acd0c5e 0x2b6c2f48555012a) (w 0xc3db899509d6 0x1cf429082b9001a 0x1fa426740958032 0x75c0fb864f1132))) (q (q (w 0x2543dc804f04d6 0xc3db80610f62 0x3ce00c873d1156 0x41e23883f30821) (w 0x1edc189831f0f66 0x18dc1bd414d8006 0x53407983c707ba 0x75c0fb8649111a)) (q (w 0x1ec429080950f72 0xc3db826b00c2 0x22ac027800d0f6a 0x2563ab80190e7a) (w 0x13fa079c5211591 0x169c3dc890d03ae 0xc3db852113e2 0x1ec404a800d0f6a)))) (q (q (q (w 0x24401e805c829b 0x1cf43d8814d0f2e 0x1b2449b403d8032 0x13c1eb836713a2) (w 0x27c438f80030f6e 0xd6c00687b5012a 0x13c49d403d807a 0xc3db803d08ea)) (q (w 0x1b142b78958809f 0x127c02ec389112a 0x226424e8a66812b 0x24342c887190f7e) (w 0x343da80030f6e 0x1c7c027414d807a 0x1edc1ad83d713e2 0x13e00687b50006))) (q (q (w 0x1ed443280f30f7d 0xf423a82e3001a 0x13c3d880030f6e 0xc5e08afa8007) (w 0x53400c873d007a 0x3403087b0801b 0x14437540038006 0xf5c56d8543000e)) (q (w 0x2dac451400784d6 0xbb432980f103b2 0x20fc51686cf0d12 0x2252006c98f0d8a) (w 0x11a00cc49507f2 0xf24266403d88ea 0x18623280be809f 0x2fe21b80210609)))))) (q (q (q (q (q (w 0x2a92078c05703d5 0xe340b1414d824a 0xe14188801682a3 0x4ac097861282ab) (w 0x154c4c580cb0052 0x9fc077415984f6 0xa40de863f0c32 0x172c1da865481df)) (q (w 0xa0c2634161903a 0x5ae25d815082c7 0x60e2cb84bb0ab5 0x1d7a0c2c6110039) (w 0xe2a0cbc47108ea 0x3943f840338066 0x68e2d68bb28337 0x13ac4568acb09e1))) (q (q (w 0x7ae0e681bd8a2e 0x40c11a803909e1 0x26c20f8c19f0906 0x238c54689751482) (w 0x13ac2c981930be2 0x7de4ca85e70a2e 0x22b414d82990319 0x197c2a083ab074e)) (q (w 0x1dec06b830283ff 0x6ac2088b531466 0x1a1c44681671132 0x11c41f986810d06) (w 0xa6c49a8acc8357 0x27c428b8b8b063e 0xd4c02f84fc844b 0x13c40e58040846b)))) (q (q (q (w 0xe0c3178541065a 0x143c10881e706aa 0x79e27581930a22 0x20b2120c24705fd) (w 0x9ac120424385a2 0xcac4b7424187ae 0x145c2758b890ad6 0x16dc2038030848f)) (q (w 0x9ce2a0804084bf 0x7341c1800b1319 0x2b34456862f0472 0x8e628b84eb0b26) (w 0x238a008c3290021 0x287451342778422 0x85429b42938e76 0x9ac51342c18062))) (q (q (w 0x1041d382728593 0xc1e4c884368607 0x17a188c3e709c9 0x12d437184410b12) (w 0xb8432e4329869a 0x15bc3ea80088657 0x22040108145103e 0x20cc43c86cf0c4a)) (q (w 0x1a82004c4c90d86 0x3540a187770efa 0x208c54889728687 0xf5c03c8503022e) (w 0x14e0298444869b 0x51a1a7c4750dc9 0x20cc311843313e6 0x19a423b846b106e))))) (q (q (q (q (w 0x39441789b70cc2 0xd5616e83f30252 0x14d2098c1311001 0x1fac1afc07904d6) (w 0x1eac4f882b70ea2 0xc21b3c8010262 0x1dac2f9818b019a 0x197c1b483870756)) (q (w 0xa6414d862f0a66 0x2b344568539052a 0x145c09887ab0816 0x27c275836713e2) (w 0x92414183188317 0x2a9c34f8aeb0766 0x1a9c31288330d26 0x13e45a884150d62))) (q (q (w 0x92609483f3000a 0x173c12980571609 0x33a02bc4eb0d66 0x24842038169015a) (w 0x15c1a58345003a 0x278c3b5824901a2 0x2bfc0c58313063a 0x20442c984eb013e)) (q (w 0x145c40081310f56 0xd6c4f882b70ea2 0x2e3c1b040ad86ce 0x13e43a883550252) (w 0x2b400188011022 0x2d62067c1310f56 0x216c330416984f6 0x84418182388317)))) (q (q (q (w 0x8e628b84eb03ee 0x92623886ff1001 0x22b42788211177d 0xa340da84eb03ee) (w 0xb740c5851d04f6 0x202411c80031002 0x4c405680cf0492 0x9dc2a040ad8816)) (q (w 0x22b427883a71362 0x164c16e828d036a 0x13ac0f6827b0816 0x1592067c09f0a2e) (w 0x2c450a873307b6 0xe8c45681cd006a 0x1041d68539074e 0x844126825704e6))) (q (q (w 0x199c37689b111c6 0x145c04f8543019e 0x1fac205859309d6 0x2652020c1ed0516) (w 0x1d439940cf8bd2 0x241c41d875080eb 0x20ba020c0410f56 0xec0594131913e)) (q (w 0x14e439981a1159a 0xac412b876b078e 0x238c49e85690ac6 0x150c34e86830dd6) (w 0x27c02889b10652 0x9ac20585930a2e 0x104001817f0f56 0x1d42059c7eb015a))))))) (q (q (w 0x10400180b311a2 0x10446880028167 0x1fac00388088317 0x2cc0c5875103ef) (w 0xc2f488e88317 0x1eac28f85930082 0x225a020c0b30316 0x27c55c810d03c6)) (q (w 0x2b4020851d068e 0x96c5c540418b26 0x7dc056c0410fee 0x1041458bab0167) (w 0x317 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,477429392746946567),(1,1474612),(2,67),(3,1040384845135814681),(4,1967626492090101564486025276997638),(6,32040113302515872644481049),(7,163),(8,119860593467525),(10,1013428127954018461),(11,119860593524871),(12,436899747497435206),(13,119860593524883),(14,9798992004),(16,153933305790469),(18,6896712543703496560642099014475796),(23,1020088284738206932730942390277),(24,137454457340082),(25,7637681711578803675270),(28,66497561663366597893660820),(29,116561655931021),(30,3579087232898183888921),(32,139653479907413),(33,3579051196404583309334),(35,3579060199754607853593),(37,2891817),(38,227054990180374),(39,1585320401457242185),(40,15533198881712761020441),(41,74357461270451127871258721),(43,76775608134158306392981672),(45,6494006103054195196039),(46,3579091739247999762492),(47,74357498236005667501834391),(48,121504558694497),(57,22541666271249),(58,76772102775315870194540564),(61,2693539900480882352136),(65,1040455773166575784),(67,7785431311701242953865),(68,567659615707269198374004474101373696573462),(69,8523620444),(74,436899747228860476),(76,7674552683927042113669),(78,16040190086),(79,15973802110),(81,1157526819530023008),(82,25502367789),(83,4422080338314117699579800034803847),(84,69824827170833),(85,63140804516225641762462313952353566764),(86,139653480521854),(87,38552297673994586739383493136085221529),(89,9371986444112133169177),(90,5838905364),(93,53331683049501),(95,465552803077886752121695516220810607116306),(96,1148541614467727495),(97,1927591222076416020),(99,3800421132488621236246),(101,4026941462),(102,117661972979867),(103,17047544032),(116,382838957232504861),(118,5172633493308353737191123330736262),(119,6287762404087919193141507394830357),(120,126455515504777),(121,17114407096),(124,99516339626118),(125,3221536790),(131,1531277205459083332),(133,8707908162163903733966),(134,127008023060648),(137,8191322759755786788996),(138,118207298977924),(140,153933305774099),(152,46733271146521),(154,3800470679781908987911),(158,69825901346854),(159,810733705035423879),(166,1261048029516038151),(168,9445881518899636977883),(169,27717001303),(170,9076811512392852275335),(172,378335357604954136),(176,7748194942241065201893242957152300),(177,32038969419713175794016260),(179,3449113),(180,20669964308),(181,9445881518899636953303),(182,14429888681),(183,1108007568822427783),(185,69823015329812),(186,175928101806101),(188,434198),(189,10478187516018175410188),(190,24092491814),(191,15503630505),(192,270238519308501000),(193,140202431144086),(194,64987179224154252015452292),(196,15906472125),(197,76775312950196838740246569),(199,70125815064415409186078873),(200,141299660587161),(201,74357719601440902301991080),(203,116558702321757),(204,135805256958148),(205,8486457093106046279701),(209,8523710517),(210,71780786478922563354044984573366018054),(211,9445881507354093740192),(212,118211795820565),(213,97019876084284192580771865),(214,487301963791058882442325576713708761366572),(215,1711434934717685820),(216,1711554781082394697),(217,240188476179795579523613900804),(221,1315079681447624741),(222,127007888605348),(223,841887481435206282696890613797),(225,2629913),(227,8560307160485383684229),(230,810742502202318980),(233,59485184138905807599756631675460984836),(236,1787965337627713540),(237,3911146640623465259033),(240,2150145887743171632728846970822662),(242,127008022798471),(243,609138438975003865063391559848),(244,8560248631284561420433),(245,8523355127742033363076),(247,1950091627557437481),(248,574472490839218872958814757017),(249,999920077985456290),(250,89471283784231328468238340),(253,1013429776953188487),(254,6510313489),(255,71637378041194280824078493),(260,1335320),(261,1013422626637553797),(263,69824693010461),(265,1237045),(267,20804231206),(268,123323420585954960334299202),(270,14093884496543895789647),(271,14942245541958624911366),(272,102266259734690),(273,1387137825576951828),(274,127007888842933),(275,114859760175771107062890500),(276,2150158270771006149771421596925961),(277,1315111018065862660),(279,8707908162161353302184),(282,609136625549358437523694878855),(283,8707908162161353228429),(285,8560307163234766790804),(286,567654133250246490980640009890334583144520),(288,4058770138307070754857),(289,1387155418434150425),(290,1720444884831559719),(291,15503892613),(293,62870489056614781230874760),(295,20737073190),(296,2550341640),(298,77380661420849021262217422),(301,139649050722388),(302,1783483730447704105),(303,1148544913270784147),(305,1819512527466668073),(306,14610298739071461736514),(308,22542538645512),(310,572013784034779161),(311,63140804521182237622882293568648888364),(312,1013419877589385268),(313,8560307175879284719784),(319,20804460563),(324,102266662445202),(328,11363433067675876753413),(329,6198790635083130396696),(334,8117526769665832190117),(335,1112492474403037348),(336,846777897163325574),(344,202317522083857),(345,99517144965267),(350,572024230268166182),(351,9076811512392852299977),(352,9371986440819236552877),(353,21475172369),(354,1153061709118423246),(356,8523538473),(357,53332153114672),(361,1040471),(364,1387137825308483604),(367,8560302670631463428232),(372,61150492008485436597378991848226627592),(373,851279847053607069),(374,753709),(375,38552297659138701583593603201269735572),(377,1564845),(378,227057674960999),(381,572013783833608233),(384,99515601305732),(386,262474421489161483201370275844),(387,3579091739247999762454),(388,463918596079820850),(389,70126036425336046155350150),(390,1017925679126651044),(391,950348591616016516),(392,9445746396615486472337),(394,76775866388575340004491462),(400,959382182840967301),(403,328795760898547734),(404,74357498236005118887190696),(405,1842030525804920878),(406,954875284611965060),(409,1612345298024783945),(411,202317387923497),(415,59485042142226403696183686003423232004),(416,500952475217239645496174066197558494306326),(417,144295842289559089481199881114190740627465),(422,74356870952060642312658969),(423,59380137795613),(427,1035941177416278150),(428,4026966036),(430,53332488675413),(431,47833655091225),(432,84627943648308485461057558),(433,1042377552306031876766913732630),(438,70125556755946384825417860),(446,990910129816969369),(447,118211795820692),(448,15053020595190753755202),(450,1108009218089869447),(455,1540298698364862486),(456,119861063303365),(460,33551491928950896100589612),(461,1878068120527675443),(462,15053034108739421585474),(470,15503827085),(475,153934379556871),(476,12685009052),(477,13577560326557894803480),(479,1108003719927685270),(481,628947897455209185317934907527),(485,46732801359901),(487,1585320400853246025),(488,631425288949317887835567218888),(490,15973802182),(501,1612398075388420194),(502,210015244525655),(503,70125962606845551457730696),(506,841831266642862133021270769670),(516,32988905996308),(519,53332153114649),(531,990909030104408212),(535,1017930627264356516),(537,56826647007790112698964401252653539334),(540,1715931938080210966),(542,170431214952489),(544,122060220711062),(547,1013428127551529110),(550,1531276106215890964),(551,1878052727767605274),(552,968391031363133587),(553,7674750867053080682631),(556,609136020754357694537387278470),(557,120960709206217),(559,69827176546364),(563,193520556793941),(566,8486484173537817460935),(567,3579091739247999860761),(583,633893310382804293647429370012),(587,122408425186410819356295234),(607,5172623587672345500868573914349703),(608,990910129817165977),(628,2621457),(630,162730472685604),(634,69826371051568),(643,1076488417469587590),(644,2693440830086247030804),(645,10920801280799883444249),(646,1148541614467752086),(649,1148541614467727558),(650,21475270697),(653,571994192466255513928947007620),(658,65894242622850079749456006),(662,15503794360),(663,3579082721600297181206),(664,127558517137604),(666,47831977238536),(667,139654822838458),(672,15906472108),(676,4021795574920528740398),(679,119688342092276803664707650),(681,3557179428),(686,139654017433774),(697,628947897455209185316324098216),(705,117111478493331),(709,1022418282630906004),(717,60479649685545),(721,140203303641272),(724,140751784026265),(729,210015244525659),(730,210015244632123),(733,17181769943),(740,5679337159514763458467752835358745),(742,17181515960),(743,8523413686083806101638),(745,141304090321071),(746,9482775003198496850098),(750,16510288041),(752,1153061708313116862),(753,15571017912),(757,1771072099553237975048),(758,1751936540138848260),(759,1477220814649761809),(760,127008693928102),(761,1144052310102196423),(762,1823994134176776196),(763,270242367599198216),(764,1842008532686258180),(765,124256962027656),(767,1878051626175340564),(768,170427859386390),(769,8302030245798761267240),(770,22065479058408467467649032),(771,59378997100592),(772,815249949046530182),(773,53332488560681),(774,178283314408939000453610389508),(778,980563372645129415903721259088),(783,139652338819167),(785,3514649),(786,3547417),(787,1044952223686361241),(788,1035946125218201747),(789,3350811),(790,3416349),(791,127558517096644),(792,3514653),(793,3547421),(794,3383583),(798,3252517),(800,1878068120661958733),(802,252559716987521837670137520149),(805,1720444884832018526),(806,2621493),(808,3547433),(809,1589821251701121029),(811,1072088113765475416817336131609),(812,26643054691),(813,118211795779732),(814,1842030525603495980),(815,1941645),(817,9371959420870940672028),(818,1531270608053313561),(821,3547445),(822,2548009),(824,3579082725447514112020),(827,3547447),(829,1945622115810689074),(830,986405430476644500),(836,3547457),(837,56494339966750295211703265134423097348),(838,32039854985043498058162180),(839,756685010740740136),(842,3800421132487279058966),(844,7895967656007152246870),(845,8523395679379461947524),(847,10330559509787341668357),(848,14610298737421724516418),(850,981897982155833478),(852,138003609215111),(853,414377898989232148),(855,46734747541533),(857,15503769766),(859,3449175),(860,4058747614811979849750),(861,1013429776953229513),(863,1143994578694602878),(864,963850593599782998),(872,59379802406953),(873,1008886589873487968),(875,391859901523345433),(877,900803498022150168),(878,3481959),(879,1878054376632254524),(881,1040455223410835663),(882,59379802251293),(886,3481969),(887,981897982155882520),(889,1860053722890649650),(890,4021795574920931483652),(891,122060220833942),(892,51177427936563469212387987540404125700),(893,20804460594),(894,463918595878305799),(895,6510313559),(896,4564091872093458728512109260570781),(898,16510165145),(899,4990064567963310287404148496597126),(903,227057674731558),(904,7859069664260307075112),(914,27716755543),(916,900799093062967305),(924,463924093772177430),(927,227055460081689),(935,69825901068336),(937,6247252048802768575124178659852294),(940,4237560835869742099448911441112741049941508102),(941,633894821650777291323883446432),(947,15090882344060360769542),(948,70427788251386837885952148),(952,631423777459952433327421112520),(954,140202431144134),(955,14647043593583743614985),(957,193520556744781),(958,436896997912944662),(959,1153045214430617760),(960,8117526775163658739860),(961,12544848946634322255954),(963,1153061706769506511),(964,117111143178387),(965,1148536116775346326),(966,1112517215360688276),(967,3394583752915957235732),(968,15054128489496455077954),(969,1108003719121903763),(970,2150098844510337037310529657520132),(973,153937332346899),(980,8302034753246343700625),(983,900803498021822473),(990,262463237744544753136515039236),(992,28412966764657727445843988),(993,8043748802220925706402),(994,6510272597),(995,20803952659),(997,50583239335956),(999,21475074065),(1001,1612345298024710185),(1002,67076719624221),(1003,69825297309721),(1004,32987026735124),(1006,990909030104211613),(1018,38387896242240905932324934),(1027,572013783833829449),(1030,15089828501747556081668),(1033,463910897015136281),(1034,193520556679241),(1035,12618036870511105556559),(1036,1108009218089869510),(1037,194065480204308),(1038,25636626526),(1040,572024230268166185),(1042,12618036865012607426579),(1043,127557778710681),(1044,3468379737509561810952),(1047,1387155418501259289),(1048,1148536116574019782),(1049,3383639),(1051,3383607),(1052,2547993),(1053,5704687641),(1054,25636626529),(1055,3416445),(1056,486442092244631612),(1057,3468379745755899019284),(1058,6287809440369762416709180925820934),(1059,153937466564628),(1060,210015244730471),(1061,1153061708313116883),(1063,31133234447846165530746900),(1065,227057674731542),(1066,8523669545),(1067,17114652879),(1068,20804182038),(1070,8523669557),(1072,118211795386501),(1073,3383679),(1075,767549121592750055984774422537),(1076,950360688592978068),(1077,226505905594448),(1079,8523538517),(1080,968391031363379333),(1081,31133049917337438513209366),(1082,10330568534579856220180),(1083,990909030104211609),(1084,1540282755445891091),(1085,140750978621593),(1086,12618036865013211799574),(1087,3121473),(1090,210562987049040),(1091,169882734526524),(1093,1108009218089869462),(1094,3416405),(1095,7859209291242790887558),(1096,1013393487498379288),(1097,1062973770363863209),(1098,3579091739247999860806),(1099,127008023060646),(1100,3514721),(1101,2892097),(1102,17114603721),(1104,1932097572764876880),(1105,1783483730447679532),(1106,436899747228958745),(1107,122060220833990),(1108,262463237744553761983627837444),(1109,101715093651496),(1110,15503753380),(1111,3137857),(1112,1148536116574019785),(1115,1112492474403037332),(1116,959379434061930644),(1117,1387155418031357977),(1118,16576921686),(1119,6198795141428650868776),(1120,67707705026619290572627993),(1121,262470492037476332793191841836),(1122,17181630648),(1123,1333088032240345093),(1124,120960574726291),(1125,8523579452),(1127,120960709206164),(1128,15503630489),(1129,20871348265),(1130,53332622835753),(1132,3416373),(1133,140751918243993),(1134,1914090321282146352),(1135,70126036204642069543354453),(1136,3137584),(1137,139654017376430),(1138,208913383972924),(1139,3514709),(1141,3383655),(1142,1819512527466643500),(1143,17114603704),(1144,1819630178432139305),(1145,3375152),(1146,75566055071188231870718099),(1147,8523669552),(1148,127558852313197),(1149,47832782774297),(1151,3449161),(1152,117112082866324),(1153,202326045212720),(1154,21475328041),(1155,15503532185),(1156,1261037034399662085),(1157,20804460582),(1159,117111747141780),(1160,572007734237872166),(1161,53332622934069),(1163,8560307186876347433160),(1164,954864831465685016),(1166,69825297088550),(1167,3407932),(1169,3121205),(1170,18135842865286575351300104),(1171,7416419867934143488133),(1172,8560307180278673342613),(1173,328795760898637841),(1174,1368117),(1175,123314344747336098625716290),(1176,1333156202632519718),(1177,230905965658222),(1179,193520556761168),(1180,1589814653826416708),(1182,21475229725),(1183,6789217058628868120709),(1184,633901168695811224612172914893),(1185,140753998618777),(1186,77380661308245835431665824),(1187,572024229193990182),(1188,7932928713543084351635),(1189,140202833797321),(1190,32988905996310),(1191,122060220211335),(1192,1261048030589820950),(1193,1153056755811942440),(1194,1153045214564819104),(1195,3449129),(1197,549492487162134588),(1198,123160135065756),(1199,169335864131637),(1200,229256362557500),(1201,1040455223679312073),(1203,3514711),(1204,68010121075103512023670824),(1205,20804182054),(1206,2621485),(1211,810733703357251676),(1213,140204243165385),(1214,208915732856892),(1215,153937466564616),(1216,17181769959),(1217,25636626519),(1218,6510157853),(1219,53332622934076),(1220,8188076061),(1221,32988906012692),(1223,193520556802121),(1225,2621481),(1226,2097383),(1227,1148555905367113890),(1228,8188166204),(1229,67077457485872),(1230,123709756711113),(1231,1787965337157812228),(1232,262470492037476332793191866412),(1233,3578997139463481761797),(1234,3578997151558109806600),(1235,262471398990104467996261335084),(1236,810733705034899477),(1237,207993875794555024665588318212),(1238,14021056770475804819476),(1239,3137596),(1240,628947897455209177619810009256),(1241,8523620405),(1243,50583239565337),(1244,483350),(1245,6789217068524472270909),(1246,120960574455941),(1247,3578997151558109700116),(1252,16576921702),(1253,2213847999418284015624),(1254,1049455825259896980),(1255,423386199433093140),(1256,3481929),(1257,120960574963913),(1258,1008926177124515936),(1259,20804059161),(1260,572008833749524500),(1261,109960827248721),(1263,756683907134595081),(1264,20892398829576),(1266,47832312782868),(1268,3481897),(1271,3394583760612538630164),(1272,1892536),(1276,8154384229017440518280),(1277,135255500857497),(1278,140753058996377),(1279,32988906012708),(1280,1108007568553975958),(1281,1035945576267300947),(1282,21475328017),(1284,135255500955801),(1285,9076843046387410083975),(1287,1022420481855627428),(1289,8560329705975069728903),(1293,8560329696077853819015),(1295,25636626542),(1296,126454307012669),(1297,109961632350269),(1298,193520556744784),(1299,8523538480),(1300,25502244924),(1301,25502244956),(1302,25502122043),(1303,1387155418031472669),(1304,1711543786435739693),(1306,7859258844035449143429),(1307,29058850869),(1309,954848886466486293),(1311,2621499),(1313,554002682785316910),(1314,8265123246852728389780),(1315,981897982156013608),(1317,981902380337037398),(1318,26391030841352),(1319,3547196),(1320,549710364806472495737670254724),(1321,3547189),(1323,119687567288493311217205314),(1326,463918595072901145),(1329,50583239368729),(1330,193520556818517),(1331,193520556818461),(1334,3579091732646768836616),(1337,1612356293946564646),(1338,9076870068535266394247),(1339,21475270704),(1340,74357498236005667501834374),(1342,1044949476249747589),(1343,828750302635253896),(1344,56628070391830),(1346,56628070391816),(1348,139654822863034),(1349,25636626535),(1350,139654017458350),(1353,170431214927919),(1355,193520556703823),(1356,14430052536),(1357,1148548762434330850),(1358,208915397443637),(1359,8486502191235465855176),(1360,17114661089),(1361,1013431426018943123),(1365,1013429776953188485),(1368,436900847076139068),(1369,20805115929),(1370,7342560826347343609896),(1372,16510427320),(1373,609136020496080754009288392838),(1374,202316515500080),(1375,210015244574814),(1376,7932928701997742358663),(1377,828750302635262087),(1379,135805256892580),(1382,15839584452),(1383,1878128044381216828),(1384,15503507527),(1385,1108003720128938134),(1386,6678478045741919027240),(1388,7859128219301800099880),(1389,15973802081),(1390,15502729255),(1392,120960709206212),(1394,53332421566486),(1395,208928684867629),(1396,328789163828887577),(1397,1540278906820018201),(1398,32039854985043497655443502),(1399,1126035162276708530),(1401,6198808653876867432469),(1402,169328817643540),(1404,120960574963845),(1405,17181884617),(1407,1044959371854258309),(1408,69824693108765),(1409,572010484829167641),(1411,1540282755446382617),(1414,127007083323527),(1417,572013784035156041),(1419,572013784035155993),(1421,68009641365157813406564492),(1422,122060220833927),(1423,208914457788467),(1425,208914457788469),(1426,1072076023511010966559896256518),(1427,14020484873251814801468),(1428,92369446215720),(1429,8264952076524132671509),(1430,77380661420849020725223623),(1435,846776247694598292),(1437,17181761737),(1438,117112082899092),(1443,15089819494548301324294),(1444,210015244730415),(1445,1261048029516054545),(1446,140202833543337),(1448,770030744179842629739735072788),(1454,945860547512266535688284921978),(1455,74659729605326637284892836),(1456,60479649685552),(1458,3579051201349634146324),(1459,8560307174231158268068),(1461,2621487),(1462,1842148176568991788),(1463,1153038066262646953),(1464,8560307180278942072964),(1465,815249950523097250),(1466,70126184003803232857030790),(1470,140202833518745),(1471,8486204891529061244949),(1472,14094924830807067254822),(1474,8486204919017993052181),(1476,1044959373129588869),(1480,11275468849),(1481,3557007382),(1482,140753998520473),(1485,9076838540037728886919),(1486,6641530511650326749316),(1487,10921373295134076379172),(1488,12618969118932506058774),(1489,9445881507353288368288),(1492,69825901068329),(1493,9371617095063800545304),(1495,17114652897),(1496,1108007568553976006),(1499,990911779084845262),(1500,940871305415152505439727804462),(1502,1585320401323032655),(1506,572017632728227881),(1507,10133930034),(1508,1531274456545263635),(1509,3557105702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596661 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9020f1c2bb13e1 0x27c27885430a72 0xc16e84eb0a2e 0x1fac020825b0316) (w 0x81a0c5c809015a 0x4a412c880100a6 0x51417f8065022e 0x236431186810296)) (q (w 0x96c16e8af50cd2 0x27ec3a8817f0006 0x1eac02085930a3e 0x1fdc068841d0316) (w 0x2602029c8090082 0x62e3d5851f0bd2 0x20cc1568add0869 0x9ac17f867f106e))) (q (q (w 0xc09982dd04f6 0x20040c5842307e2 0x1043fb8053119e 0xadc434842283ef) (w 0x81c0598750840f 0x1fdc029818b03ee 0x17da029c04104b6 0xa9403c8129059e)) (q (w 0x81c400858d0ea2 0x1fac12d88cf0846 0x5fc3d5826b015a 0xd92059c0410fee) (w 0x18840e789d115a2 0x1e413588750a12 0x62e3d580ad0fd6 0x200437183850721)))) (q (q (q (w 0xfc5d586bf0316 0x232405980d1083a 0xc4c2c9828b02fe 0xfe02087f700a6) (w 0x28a059c4b10721 0x27c44ca82bb03e2 0xb744c5418b8a2e 0xfc001827b01a2)) (q (w 0x27ec47d875083e3 0x233c40085930a3e 0x7c401f800305ba 0x16240c580410fee) (w 0x130c01f81f10846 0xfe02087f700a6 0x14e2f482e30cc5 0x1043fb87ab0da2))) (q (q (w 0x2c403a418b88ca 0x27ec100875100a6 0x157435983c50316 0x8441198a8d11c6) (w 0x13c429c865f0a82 0x13ac28b809f13e2 0x2b43f5825b0b26 0xfc1d280410fee)) (q (w 0x3743314053932a 0x5fc3a880030bd2 0x13c429c818b13f6 0x96c2c984eb0a2e) (w 0x14c01f80410fee 0x10412d88ad132a 0x1061718326807f 0x170a029c53b163d))))) (q (q (q (q (w 0x76c32e4075873a 0x28c2056c0050f22 0x1874311883f0d0e 0x1c9443540b185c2) (w 0x19dc13380ee8317 0x28b429d89a081df 0x62a0edc2670b8a 0x7c63a1818b87ae)) (q (w 0xf743a181e90e39 0x24dc3a283c707ae 0x5fc0018a530d9e 0xb740ac41e98a3e) (w 0x291408b818283ef 0x9ec4c580d10196 0x5c41fe82dd0986 0x1d1c2dd85e903ee))) (q (q (w 0x147c15c84c30e8a 0xae40f482b50006 0x73c4318b5c83d3 0x16b44be89110e06) (w 0x5d4077828c8403 0x9ec344866b05ee 0x196429d854e81df 0x1c6c33d85c1103a)) (q (w 0x162410080ef0e1a 0x9ec00284f907e2 0x3be16e81730b5a 0x19dc379842d10b1) (w 0x25dc386870309ce 0x1194241897d0402 0x16b413d80ef0846 0xc16e817301a2)))) (q (q (q (w 0x2cf423d86ee81df 0x1d1c1fe86e3119e 0xb740b980d101de 0x1d242d085e7007e) (w 0x1d343a2800303d2 0x7b42c982b9056a 0xfa077c9f10a3e 0x4cc065417590de)) (q (w 0x7a4483874683d3 0x5fc001827b05ba 0x172a0b6c16d03d3 0x11c4077420190c6) (w 0x90649680028473 0x71c26b8bc714a1 0x1444126855905de 0x13ac0f285f1112e))) (q (q (w 0x2604001827b0b26 0x5cc06882410a3e 0x119410480ef0816 0x1cd400182dd03d2) (w 0x3bc11c87490796 0x71e0b6800304f6 0x71c0f2caa1007d 0x71e28f82390e92)) (q (w 0x7a60b689230005 0x15bc52786b10f05 0x7a459185c30a72 0x5b400181c705ba) (w 0x72077c90701de 0x24c40de416d8272 0x64c2888211039e 0x218c4ab85cb0a86)))))) (q (q (q (q (q (w 0x13ac2c9867f0d06 0xfc2d682fd0a2e 0x1cec13585171542 0x2c6c5b841c781de) (w 0x13c401d81cb0536 0x7a628b84eb159a 0x7a40ff82110ae5 0x145c27585931362)) (q (w 0x64c471805683d3 0x15e28b84eb0b26 0x61c377845d09bd 0xd14551831d06d6) (w 0x3e453c8301159a 0x15c1088b0d03fe 0x3bc2c981e915fe 0x15e4f8851709d6))) (q (q (w 0x12a455e854905d1 0x20c40e8b490f5e 0x1d1c43189570dda 0xa4c33f86830d0a) (w 0x142c981a105fa 0x1cec135851709d6 0xb8c39a82d501de 0x71c2e380570b5a)) (q (w 0xb7400182cf0e92 0x1d240f282e30e6a 0x6d447c40578a2e 0x1b6c49586070107) (w 0x1d0c13581a10e3a 0xba20f2c0ef0e76 0x164c3d78b9f0106 0x1cec135851709d6)))) (q (q (q (w 0x1bb4341895701de 0x19412540838d0a 0xec196839f03f2 0x2b340da81cb0392) (w 0x9ac28b853911f2 0x1a0c4ab80ef0e76 0x150c04f403b8106 0xec2e083bb0b5a)) (q (w 0x1a04342883f0dda 0x9ac0e382f701de 0x145c0f280ef0e76 0x247a01dc0ef03c6) (w 0xec39a8479159e 0x19fa01dc1c70e8a 0x1d1c448890502a6 0x15c01d835b021a))) (q (q (w 0xee3a480ef0e76 0x141558163055d 0x8442ae819280af 0x6d448184f08107) (w 0x1a1446c86ed051a 0x150c53b82dd0d02 0x9ec2758517013e 0x9ac4f882b70006)) (q (w 0x3bc01d85c70f46 0x9ec0f7409f819e 0xb6c13d80e8819f 0x58e5d7803e81d3) (w 0x1d620b6c16d0d35 0x172c4b5854b03aa 0x14a441b88d9103a 0x1a04386871b0172))))) (q (q (q (q (w 0x33c4a6899b0cfe 0x16b4002826b0a2a 0x71e16e817304f6 0x13c4051819f0071) (w 0x11942758517132a 0x16b454e85c30a72 0xe615b800305ba 0x25ac1468b490c89)) (q (w 0x19dc335886310b2 0x71c01c870d0e06 0x9ec16e817301a2 0x16b44f882b70006) (w 0xec04f800509f2 0x2e43de403981de 0x142d8896b0556 0xe40b1403b84f6))) (q (q (w 0x28240574039813e 0x27e27585930a3a 0x28e00282e50f29 0x1a6a057c2150511) (w 0x8ba0b1c16d026e 0x2de12580b70a7e 0x5b6077828b03c5 0x71e01c81f10e8d)) (q (w 0x9ac11282cb0e89 0x71c01c80ef0e76 0x5b63a3816d0006 0x8ba0e3c3ff0cf9) (w 0x197c11b41e38466 0x145c27585931412 0x7ac05784be83cb 0xcb431385a10bd2)))) (q (q (q (w 0x130c0778593115a 0xe456d851709d6 0x218c1f640af8026 0xb74146803f0cc2) (w 0xc5b884bf04f6 0x164c10a81c90512 0xe456d851709d6 0x732009c1b50026)) (q (w 0x164c05780131412 0x1752009c51701de 0x286a057c55716e6 0x2cdc00141cd9416) (w 0xfbc0ce805a83d3 0x164c505834b0d66 0x27fa02dc51709d6 0x2c8c29c84f1036a))) (q (q (w 0x23d42328a370e1a 0x9cc0f1805b003a 0xb7404f831d0646 0x215c2eb85d104f6) (w 0x28242f481910006 0x164c59d852d03ca 0x13ac0b684c301de 0x16e01c8adb0a2e)) (q (w 0x1a0427888d912bd 0x276c2b382ff0a72 0x28dc378809f9722 0x6740cb86fe83c7) (w 0x146c16e81e3016e 0x2b6c2a180ef0006 0xe0c48b83ad070e 0x13ac28b80390986))))))) (q (q (q (q (q (q (w 0x2c50580131412 0x3bc2c9805b0e0e 0x2b6c28b84eb02da 0x164c50440138072) (w 0x266a02dc51702da 0x20dc278803b0a72 0x19fc0da81b9036e 0x9ac28a85531316)) (q (w 0x16c001827b05ba 0x1e843fe84eb0a2e 0x452009c0ef0026 0x2524080893f1586) (w 0x145c2f1405b856e 0x2de00980ef0576 0x58c04c800b0139 0x175c0c88917013e))) (q (q (w 0x27c442b89950a86 0x13ac28b8adb021a 0x26cc01f82090986 0xb7417c86850dda) (w 0xe40778003016e 0xec3a940998026 0x141768b230b86 0x9ec4c585530052)) (q (w 0x28a446c867f106e 0xb7417c8681107e 0xec23a81b28077 0x154c01480b9025e) (w 0xa613d82dd1316 0x4342a1859b0e85 0x4c077873b15b6 0x4e04c88d10072)))) (q (q (q (w 0x67401cc05b0005 0x16e0bf810c8077 0x10ca04cc40f0025 0xfec33f84731066) (w 0x14f42fc89050da2 0x14056879105c2 0x1b40948ae51372 0x219c0a2406780ce)) (q (w 0x1a2433b8625127a 0x9ac09480670d9e 0xb8436780ac80cf 0x19c0a481810c4a) (w 0x2643cf87f31372 0x5fc00984f90252 0xb32033c00306b6 0xc7411088ad0532))) (q (q (w 0x3340628a4b0476 0x155c2e885d904be 0x13ac3c2851d0baa 0x173c1e085e9050e) (w 0x14742758aff0d82 0xf1c0258a248133 0x13ac56d8099039a 0x130c03387ed0f42)) (q (w 0x14742d38b3b02fe 0x1442025c0030b26 0x218c2e585431566 0x13ac4c9867f106e) (w 0x1e84550803f0b5a 0x14740bf80130ff2 0x2aac53e40678b26 0x12c16480668133))))) (q (q (q (q (w 0x2ee204ec003007e 0x218c41f82ab1692 0xbdc33f8681106e 0x1e7a04fc5ad000a) (w 0x19c0bf809d10de 0x27601f80030096 0x186c33b869f044d 0x13435e867f0e06)) (q (w 0x2b61f9812915d6 0x255c37686910681 0x1a0c34287671066 0x1417e80010cfe) (w 0x15a05bc26b0252 0xfcc05b40578d3e 0x179c3f788050f46 0x13e40258067013a))) (q (q (w 0x2cec1ad817f0026 0x12e001805b0006 0x117a02dcb9101f5 0x7ec292406785c6) (w 0x12a04ec3e307be 0x26f2025c003044a 0x2de464801d0222 0x108c14b85d50bd1)) (q (w 0x13ac2c985a71302 0x10a414d88ac8173 0xc9425f85e8818b 0xf5405c858d018a) (w 0x145c2d3898109d6 0x312066c0b70b26 0xd441ff89f10722 0x1442077c0b7019a)))) (q (q (q (w 0x3bc27585170172 0x164c05b80cd00c6 0x108c14d81bc816f 0xe442f883ff0422) (w 0x13ac185835100c6 0x27c4062800f1192 0xb040de40638a2e 0x27c4211829b052e)) (q (w 0x16b403387608173 0x19c094805a80cf 0x48402d40a7814e 0x8ec13a80a70342) (w 0x137c05c858d083a 0x2e6c1de8543039e 0xf5435983c3071a 0x2a8401f8063062a))) (q (q (w 0x3141928a131416 0x13ac28b830b13e2 0x5fc46480130b26 0x27a02dc0b7001e) (w 0xb8c3b0406384d6 0x16e02d8002813f 0x64c018821b1511 0x164c00e8707050e)) (q (w 0x29a05bc51709d6 0x150c505801304ea 0x164c28b84eb14ea 0x19dc38d8982814f) (w 0x9e40338121055a 0x150c0e780a70476 0x2dc5cd8a750be2 0x106c20f83910dc6)))))) (q (q (q (q (q (w 0x13ac28b82470c5e 0x164c2f384d9007e 0x120423d817f0026 0x5c35240678906) (w 0x19e0338994802f 0x17a414385d51535 0x164c1fe82350da6 0x4a402040a782fe)) (q (w 0x1d8c46080a70ff2 0x13ac00980670fc6 0x42a020c9950a2e 0x2bc25f83ff0756) (w 0x29e27581c9052a 0x4c003834f0eb9 0x1c1c05384f10a72 0x145c275800f0b26))) (q (q (w 0xa1c57740a795b6 0x29c58e83fd003a 0x10456d85d70ba2 0x17a44ae817f0b26) (w 0x1064ca824700ce 0x1e8c3ce89850ea9 0x27c40bf80670082 0x106001804b00b6)) (q (w 0x18bc2f488570721 0x29e2758517132a 0x2be3d1835f0fc5 0x212c2c389cd0549) (w 0x121c05340b78bb6 0x16c033804108fe 0x5a020c04b0006 0x16e2428aa308fa)))) (q (q (q (w 0xc4200bc01b002d 0x2a840ba40678342 0x32053c79f0f42 0x29c3d1800d88e2) (w 0x143d3879d0f3e 0x10c05740a78026 0x12c0098129000a 0x1fba021c00302fe)) (q (w 0x29c0098043000e 0x5fc02580410a2e 0x1c3fc40438006 0x145c05380130086) (w 0xc0bf804b0082 0x9ac0d582fc800f 0x1c3f187e10fbe 0x10428b80a70026))) (q (q (w 0x1e001817f0096 0x79c02885431265 0x9ac2d680130b26 0x2b419789b08087) (w 0x10402180a680a3 0x2a8401f817f0096 0xfe28b8003000e 0x1f9c3f080510fbd)) (q (w 0x29c0038aa1007e 0x4c020804b0b26 0x1e001851702fe 0x175201fc05f0881) (w 0x22b2021c43b0c12 0x1a6c008c1cb0022 0x10a028c8570306 0x175c01f805106a6))))) (q (q (q (q (w 0x3c0a085931536 0x13ac4c0817f0026 0x174c2f98192807f 0x294414384050062) (w 0x3c4458011003a 0x164c0bf83291302 0x64a021c4eb1426 0xc42f985370436)) (q (w 0x745b88287070e 0xc62c989b109d6 0x13c41c380830a81 0x10ec01881cb0022) (w 0x26c41948a130086 0x164c275803f0bd2 0x104025898102fe 0x1e00380030a2e))) (q (q (w 0x1d2008c1210291 0x1cfc41f89990662 0x1a043b38571009a 0x417c80cb0cfe) (w 0x6094800505c6 0x1522006c0050019 0x38c34540318a96 0x188c0a3403f81ae)) (q (w 0xb444c540418cea 0xab441c83608087 0x1445187bd03b2 0x206c512404b84f6) (w 0x14616e8172809b 0x1c02fc12102f1 0x1ddc0a440078026 0x1dfc25980168027)))) (q (q (q (w 0x952033c06709c2 0xf442f04075965a 0x12dc2f385910bbe 0xe0c1de848e8107) (w 0x29e0a882550bb6 0x2b6003885d0fc9 0xd62057c2b50005 0x31600180b985ba)) (q (w 0x33617c88af1515 0x1eaa077c1d709d9 0xdb2085c7a31542 0x21c5048b750016) (w 0x148400384250afe 0x22fa005c583063e 0x1dbc00580d1016a 0x206205ac42b0f3e))) (q (q (w 0xc243d2410d8b2a 0x1e9208ac27b000e 0x1c642d680071092 0x1eac08b843512ce) (w 0x22ac08088ef02ae 0xfcc0cf81150006 0x45600387a5066a 0xfcc2d684ad0fe9)) (q (w 0x51e00387a5066a 0x250c0abc6af0005 0xfcc0a387ab0b22 0x1d520a3c1150eaa) (w 0xfcc08a894302ae 0x58e3018bb682af 0x5b6003875b114d 0x1c2c884b302a1)))))))) (q (q (q (q (q (q (q (w 0x5d6403879c82e7 0x114a0bfc5a90005 0x108438883a10692 0x60618d83fd148a) (w 0x8f20c9c1031201 0x6ae1f9883f111a 0x6ce0ee81df03c1 0xa040d989a7109d)) (q (w 0x25b435c82ab0a8e 0x1af433b8a5d03ba 0x4a419a83f3086a 0xdec5c48ab4836b) (w 0x1084200858906e6 0x71c4b441b7863e 0x63e18f818e837b 0x2cf451a87930d1d))) (q (q (w 0x1544fc41c787fa 0x2b4c18d81c70842 0xff44588597148e 0x2ca458041c78eea) (w 0x21743d241c98eaa 0x4843ec41cb800e 0x11ac41b808883c3 0x1f2c170861d0c36)) (q (w 0x4840f089b9028a 0xc0e481010e76 0x1e9406887990396 0x2ca43ec4089800e) (w 0x4840bc8003021e 0x2e445f41cb81a2 0x3440e5c1cb0e76 0x5400141e18f3e)))) (q (q (q (w 0x22604481e0802b 0x171411680271151 0x4ac549817b082e 0x20dc316888d107e) (w 0x16c433f86810196 0x262417c85710ade 0x23bc34787a3008a 0xc45580f5020a)) (q (w 0x1eac06887a70f32 0x22459480070f4a 0x2ca41ac875508f2 0x404062402781a2) (w 0x1f2a013c0d1004e 0x22f44bd404588e2 0x2b5435482c4818b 0x13743c3883b0006))) (q (q (w 0x254a07ac4b70bce 0x3d43d287a11742 0x20cc00385910bce 0x1f2c30d8465106e) (w 0x1e8c09087ab028a 0x224013873b008a 0x11e43e5404581a2 0x9c39d80450eaa)) (q (w 0x2ca417c402781a2 0x3d60878002808b 0x1e7a082cb2905ba 0x9e06880270396) (w 0x45c0c183bf148d 0xff42cb8b3d0556 0x72e01386fb0f42 0x119426087250f41))))) (q (q (q (q (w 0x20dc0e585710b86 0xc431883d0f56 0x11c44d641cb8e76 0x20fc44681cb0f3e) (w 0x250a0f0c8d915ea 0xc2cb81e38bce 0xbe434088d915ea 0x79e00387a483cb)) (q (w 0x172c0f5c7ab0a8a 0x218c0f287ab0b5a 0x1eaa0f2c2f90cfe 0x7943d0815316fa) (w 0x236457a80030cfe 0x7843d182f90d02 0x1cec17c867f0d02 0x7643cd801282a7))) (q (q (w 0x189441f86ed0c2a 0x1b1436486530d12 0x1e641eb898f0d9e 0x11c400387a50f4e) (w 0x1f2c0d989d68027 0x19dc41f8a2d03c3 0x1e6426786cf0d8a 0xbb400387a50f4e)) (q (w 0x18320f2c79f08e2 0x52c05e8049003e 0x18cc0bd8177028a 0x239433240498c4a) (w 0x2bcc02486b10e1a 0x11c43cc87551652 0x1a1c5b540498282 0x9422686231186)))) (q (q (q (w 0x862012c47105da 0x28b436782ed16da 0x65205ec4710e1a 0x594050811f0c6a) (w 0x18ac32e8b470cfe 0x35c10c8467017a 0x1c345328a2d004a 0x11c417686b10d9e)) (q (w 0x19dc51f81e08143 0x5c4050c0a10d12 0x7941e683dd0092 0x1e943d387990026) (w 0x11c41768393000e 0x11c404540498f3e 0xe645b086f4817b 0x28b42e281db0056))) (q (q (w 0x128c24c883f0dbe 0x54c17c89870d02 0x1c3d287a70f32 0xea015c47105da) (w 0x1c840158b2905ba 0x1e7c39d847103fa 0x12602483930057 0x5e208fc8ab1531)) (q (w 0xf5c45040298052 0x124c23a879d0186 0x40c58e87550302 0xe1c26188bf0e22) (w 0x2cf408280d10816 0x1be20a9c04907fa 0x19ac17f822304c2 0x1b3c03780690d12)))))) (q (q (q (q (q (w 0xf5c24984cd14da 0x1e9c3cc879d153e 0x1a043264069800e 0x2b84232806f8bfe) (w 0x3441c180690636 0x1a61fe8b3d020a 0x1eac3ce8349038d 0x218c44c8abf131e)) (q (w 0x11d417c867f0d0e 0x2b6408987550926 0x1a40018111021e 0x2cf408281530e76) (w 0x1e943b7804907fa 0x59c4234049800e 0x1cec17c87a10d06 0x102c0688105117e))) (q (q (w 0x299c3cc804680d3 0x21e405f40478f42 0x1b3c36186251066 0x4a457287a7008e) (w 0x1e8400387a50726 0x11e02487a1093e 0x22ac48789bb05f1 0xc20580470e76)) (q (w 0x72a023c04900d2 0x1cec455890f1376 0x12403480030816 0x11c340883f0cfe) (w 0xc141c785c2817f 0x1d54594847501a6 0x1e9457283930f4e 0x34e02487a1000e)))) (q (q (q (w 0x1e743be88250451 0x52401080d31172 0x2fc0948ae5028a 0x1a0c419883f02ce) (w 0x1a4023867f0d02 0x1e841c987a70f32 0x8600387a50092 0x21f4023c3f1084d)) (q (w 0xb44e8836480d3 0x38448489cb0c42 0xe04350880d0eee 0xb741c987a70f32) (w 0xb40238816805b 0x209419a848700d2 0x1c3d288b90f3a 0x662348018808f))) (q (q (w 0x11a027c49b009d 0x22e43ce83350032 0x522023c0070f4a 0xb2034c1450686) (w 0x1b0c0278069023a 0x11c35e88330c4a 0x22e43ce83350032 0x1e941c987a70f32)) (q (w 0x7c4cf4019800e 0x5ec093811d14ae 0x18c40a2814b14ce 0x17fc061861d0d8a) (w 0x279200fc47501ba 0x7c3aa801901a2 0xb741c987a70f32 0xb7423a806e8033))))) (q (q (q (q (w 0x121c1928428803f 0x7c3aa8103005b 0x25200cc0190e76 0x12543ea401f85ba) (w 0x39c00f83050b5e 0x1e943d3847501b2 0xb43aa401f800e 0x641c980d1003e)) (q (w 0x6602480210f42 0x1e8400c87c50f3d 0x40400140198092 0x1f0c009879c803f) (w 0x60c52384bd0882 0xec401240218ede 0x20fc3678a2d0992 0x18743128395111a))) (q (q (w 0x45c3c78145009a 0x11c43d387990042 0x9404587aa804b 0x223441f81b0805b) (w 0xaa2023c3cf0d8a 0xab2024c5ad0736 0x1eac010811700a6 0x2b9c51681b30092)) (q (w 0x1b143448677107e 0x1e943d387990d9e 0xb43bd8471000e 0x14ec420402d88e2) (w 0x11c408f82dd07a6 0xb600c802d0e76 0xb601680470f39 0x504015c79f0056)))) (q (q (q (w 0x2c441b81e0808f 0x12609089b90c36 0x11c39d80130f3d 0x2f43cf40138f3a) (w 0x1b742738504808f 0x6cc06486730b1e 0x26e409d81e10732 0xcbc08b814105da)) (q (w 0x12ec2db877502de 0x1e644588a470892 0x165400387a50f4e 0x291c1d780a0809b) (w 0x9406f804d0806 0x1eac176802b0042 0x11c40168013008e 0x1e943d387990f3e))) (q (q (w 0x1dc2009c019000e 0x24e2010c38d0976 0xcbc3ce898f07ae 0xdfc0108a471062) (w 0xff42ca8019000e 0x233c232865b0626 0x282200cc0270026 0x119404540258ed2)) (q (w 0x1eac0138013119e 0x22dc01240138032 0x17439d82cf1156 0x225418383f10252) (w 0x1c3d2879d066a 0x1e0443b40198006 0x9600188ab040e 0xae3e083431051))))))) (q (q (q (q (q (q (w 0xb62d7846912b5 0x62023c4711225 0x127c0128465016a 0x2200cc7c50f3e) (w 0xf424f8307067a 0x1e6400c873b0252 0x2c9a004c0070f4a 0x1ad43ce883f053a)) (q (w 0x11cc18284370056 0x1e943d3879908ca 0x354016828b000e 0x6616e87c101c2) (w 0x48c00c8ab11149 0x127c023879f05ba 0x6405a873a8033 0xae24f8009008e))) (q (q (w 0xac3ce83350129 0x2416e80070f4a 0xac23a81588057 0x2416e80470032) (w 0x9c00987a1093e 0x15a410086e68013 0x1c3d285ad0a8a 0x1ac438689ac8033)) (q (w 0xb61718a4e8057 0xa01ec2b70005 0x42400140478546 0x13e1538002809b) (w 0xa029c0fd0005 0xa6c001405d8222 0x1be142800280d3 0xaea045c1c50005)))) (q (q (q (w 0x17ec00140958516 0x2c617580028143 0xa05aca090005 0x162c00140bd941e) (w 0x32646d8002817f 0xa069c8710005 0x223c00140d58566 0x39e14f800281b3)) (q (w 0x26a207ec28b1655 0x2d7c00141018516 0x43e5b780028213 0x2e72088c9bb0005) (w 0x209c001411d8516 0x49e3b48002823f 0xa09dc7890005 0x3e400141458616))) (q (q (w 0x4fe145813e81f3 0xa0a4c2a10005 0x2dc00141539286 0x5663ee8002816f) (w 0xa0b2c28b031d 0x1c3f8400383c6 0x5be099817882cf 0x5c623f8487002d)) (q (w 0xa42020c0410559 0xf7c35d40e181c2 0x1e7c57989ce82ef 0x484540417b8f42) (w 0x60e3b2818184d6 0x1fb413581231501 0x210a0cac167031f 0x5ec0c1819501be))))) (q (q (q (q (w 0x6543cf417b8246 0x37c0c18af2832b 0x11940ca83f313de 0x48c0bd849309ba) (w 0x5142c4890081bf 0xdcc1bd805901b2 0xb5419540598276 0x4ee17185c281b3)) (q (w 0x11ec00d8451088d 0xca00dc45b0902 0xc7c4808375129e 0x5dc3e184b507fa) (w 0x120423d800f002e 0x1f4a00dc01b08b6 0xce47582a90aea 0x25120a2c581008d))) (q (q (w 0x19dc300417b896e 0x5140a9418383ae 0x93c5174195807a 0x29ca0d8c1d704f6) (w 0x151415e857102fa 0x1fec0eb88ef1002 0x19fc28a417d800e 0x1fec0e2c43d106e)) (q (w 0x5f401e81c7800e 0x1514410417d8f42 0x35434c80a08397 0x20042d3857d10ba) (w 0x5f415c8b4d0a46 0x17a4050c0070ff6 0x26cc3fc40d58b8e 0x1e340ca417d8142)))) (q (q (q (w 0x43c0268b9513fa 0x35606a887b02fa 0x35606a88bd0e09 0xcda087c0d10289) (w 0x18fc21e80ef0456 0x17d441b89570dda 0x4ac33f86830d0a 0x3ec17e807100d6)) (q (w 0xf5c13581d7149a 0x1ac55c87e080d7 0x1fe400387fb0f92 0x164406a87a10142) (w 0x1ac014803c80d7 0xa605087f90282 0x2474396819d013d 0x20f438d86890586))) (q (q (w 0xa4400861f03ae 0x2843fc80070ff6 0x1e82014c0d50f42 0x3ea035c0d5038e) (w 0x194526409f822e 0x1ac01e802902b6 0x1fec3d081d704d6 0x9ac04f80d5000e)) (q (w 0x1c3fd87a103ae 0x15145e2402981aa 0x1ae561814880cb 0x57204fc4990a91) (w 0x14841bd40a1803e 0x3c043831f01ab 0xe8424640878b06 0x5142908164828b)))))) (q (q (q (q (q (w 0x160c1ff8087013a 0xe8c2a0409d801e 0xc7c21788930382 0x2a043c0870b12) (w 0xff4007809d0206 0x134005409d810e 0x3c1fe8087013a 0x2ae40c88afa8017)) (q (w 0xc7c0c983710332 0x21e00589d30742 0x204043852106ed 0x2c1908583003a) (w 0x7404080d5063e 0x2c190831f0b06 0x2064318a8a8017 0xdfc06980530039))) (q (q (w 0x6844ef897e80a7 0xbc401380b6810f 0x53c16382f3012a 0x5b428380ed0906) (w 0x179c286808303e6 0x30425b851311de 0xff43b787ab0216 0x4c3d1801b0b2a)) (q (w 0x1c06687a48107 0x7cc2418b290106 0x20e00987a30ede 0x20c25a84b102c5) (w 0x4e00987a307fa 0x17ba012c04d0049 0x23fc290879d066a 0x1c3d287cf0d06)))) (q (q (q (w 0x20e39080130f42 0x1ee39089df00f5 0x6843aa88730001 0x1e9c3ce833500f6) (w 0x1e8409180070f4a 0x179c3d540018026 0xfa459484dd019a 0x1ee00387a50f52)) (q (w 0x179c0a8817709b9 0x2e4451387ab0b22 0x1e84003800100f6 0x4cc5c9409d8026) (w 0x1cec012819f0eaa 0x9600987a1013a 0x41459483e70379 0x1a2427a82f91722))) (q (q (w 0x4c3d089830e36 0x13842f381eb0f56 0x260a012c02509be 0x5bc001409d935e) (w 0x34e2c880130f42 0x180c27183e10105 0x1cec2f384c30216 0x2ca404e87ab01a6)) (q (w 0x120c3aa80130f42 0x14840004083804a 0x34c39d84c30216 0x4c3d0809d0f56) (w 0x942418b290106 0x9600487a28003 0x1f5c3d040018002 0x424987ab0026))))) (q (q (q (q (w 0x19dc13f8b248107 0x20744a3871b03be 0x1cec0bf82dd04f6 0x1e643d585ad0106) (w 0x4c3d080070f4a 0x10a2041c0010926 0x12cc3018391004e 0x1e8c00080830972)) (q (w 0x14840db40278012 0x1e8c01384d309aa 0x1eac0ba80010012 0x243d180270bce) (w 0x4c3d080010926 0xe2000c0070f4a 0x7c035401390ba 0xba013c19f1156))) (q (q (w 0xebc055402f8eee 0x1e743d4845d148e 0x18f44cf81bb005e 0x7740d9809b1146) (w 0x13a409e872103be 0x25c0af844f0f8e 0x1e643d3818d030e 0x1c6c33b868910c6)) (q (w 0x16b4389883f014a 0xb74013873b05aa 0x1e8c06682cf1652 0x43cf8abf0012) (w 0x2e4417e402f8112 0x1e8c594802f0342 0x1c6c3448009019a 0x2504523402f957e)))) (q (q (q (w 0x5ac26e878704aa 0x4ea01cc4b70b2e 0x13e401c406b88f2 0x1e8c01787ab0bce) (w 0x55c3cf40838012 0x19c39040898002 0x1d5404381291696 0x2234044873b0cca)) (q (w 0x10c435e86b50c4a 0x179c57d879d066a 0x20c3d083f30b22 0xbc3d580090f46) (w 0x29e2017c0010f3e 0x13ac4b18177039a 0x20e1a385990a32 0x1e8a017c02f03cd))) (q (q (w 0xe141ab4097894a 0x152204dc595021a 0x2763cc85610952 0x332040c0810dcd) (w 0xf1c26f81a11652 0x204158809d0e42 0x124c25287a3095e 0x1c3d28545005e)) (q (w 0x137c0d080448103 0xf8404d8a46808b 0xac4390804507ce 0x1c6c38b86890dda) (w 0x1e942a2835b0b6a 0x23da022c493012e 0x20400387a504c2 0x1160178007008a))))))))) (q (q (q (q (q (q (q (q (w 0x10fc26e894108d9 0x2e4447b40818b0a 0xbc24985e900f6 0x2bec2e380070f4a) (w 0x1162ca80450f3a 0x1eac00385e70071 0xe600487a3008a 0x2ca423c8a4f0055)) (q (w 0x43cf875515e6 0x189404384e0808b 0x1cec0228aeb0d7a 0x2bec3ce83350112) (w 0xbc24985910bce 0x1e943cf87a107e6 0xe400487a3000e 0x12b43d540458002))) (q (q (w 0xbc01c87a1008a 0x40e4879e805f 0x291c0bd87a08073 0x179c4aa81510112) (w 0x1e7401c87ab0b22 0x5ec5234039800e 0x1c2f3816b12aa 0xe3404d40458b2a)) (q (w 0xb4015407b800e 0x43cf87551652 0x43cf803915e6 0x1cea016c02f08ca) (w 0x1e7c3d0814701be 0x232a01cc0070002 0xe425b87ab1652 0xbc23284d309a2)))) (q (q (q (w 0x4531879e8073 0x22616d8358810f 0x21c39d80e90191 0x11943aa80010f3e) (w 0x2bcc427408789b6 0x21c3d081470e76 0x1e7423280010f3e 0xb426d80070f4a)) (q (w 0xb63ce802f0072 0x1c845c883db0031 0x1e7400387a50026 0x1e7a009c02d033e) (w 0x5ea00cc001022a 0x1e8400987ab0bce 0x291c3ce819f0032 0xbc016848508fa))) (q (q (w 0x1af434481b48027 0x1e8419a83f315d6 0x1c3d287990f4e 0x1e7c3ce80130e76) (w 0x28b40d940198002 0x223441f896d07ea 0x1c6c38981df0d12 0x16b42a28a8b057a)) (q (w 0x1e7c3cc87a70f56 0x12400840398002 0xe402281a113be 0x43cf87990f4e) (w 0x6425a80070f4a 0x1e7423280130e76 0x121423e8a47075e 0x4e012802f005a))))) (q (q (q (q (w 0x104c1ca80e30d19 0x148408f40198822 0x9c583873a804b 0x25f41678b2905ba) (w 0x1c4c38a883f0d6e 0x1e9401784650c96 0x148408585ad000e 0x1e7c00487a30026)) (q (w 0x1c4c42440278002 0xd6c01784650356 0x129c00387a50b5a 0x148408580270956) (w 0x24000879f0026 0x101403e830e8003 0x1c0415f809906f2 0x1c84594847d00b6))) (q (q (w 0x1a2441f84e912fa 0x136c2e5871b0e26 0x165457d84d309b2 0x1dbc2d685450a42) (w 0x20c3d2802f08ca 0x243d180010f42 0x22743d540018026 0x243d180130002)) (q (w 0x26032874a8003 0x20dc431824512d5 0x23ac4318b808027 0x16bc0d740278a8a) (w 0xbe03b8268805b 0xe608d81250bd9 0x1fec135802711e5 0x22c0004027800e)))) (q (q (q (w 0x13ec46e8620808b 0x1e44df85090296 0x834000404984d6 0x1a042b8896080ef) (w 0x203ec2f90196 0xd400e40838bba 0x202201acac302ba 0x1fc000408785a6)) (q (w 0x1c09b862880ff 0x25e2e687de8117 0x254204cc5230001 0x1fea04dc2ff0386) (w 0x12f400b409d800e 0x179c0b940ab8976 0x3360038a9e8193 0x5b2010c5970041))) (q (q (w 0xb7408840d38036 0x37e0ef813481ab 0xc2033c1a100cd 0x15ec04040318a9a) (w 0x3a615c80008103 0x2076c5270001 0x244000408f811e 0x21604280008123)) (q (w 0x2081c2030001 0x81400040af815e 0x24e0f680928003 0x58204ac1ed0129) (w 0x3a42d341058a52 0x232a086c5950217 0xe54182411185ba 0x1b3c0838aeb144a)))))) (q (q (q (q (q (w 0x35c07186b10d7a 0xfcc4dc8b650cae 0x17d206bc12915ca 0x202a071c21f1792) (w 0xf345de4107800e 0x43604c810c822b 0x2eda08fc0951531 0x843c589d5090e)) (q (w 0x48e10983fd000e 0x49603c826b1509 0x49405780990bc5 0x48c3f187491006) (w 0x234c4854123800e 0x1634093413583ae 0x35609a82cf01aa 0x49e00381c51005))) (q (q (w 0x45c09bc26b1501 0x75c41b80328277 0x2642c8810a8067 0x4f655d8ad28217) (w 0x1561a4805515a5 0x2ae402c857d0a61 0x200a0a2c31f0a42 0x2bea0a3c00710ba)) (q (w 0x23842e541518bd2 0x4f61fe813c82af 0x42e169810b1011 0x57e55c8591010d) (w 0x57c0eb8bcb0079 0x57e00388030216 0x13406ac0d50169 0x16440038803007a)))) (q (q (q (w 0x42c093840b0216 0x6fc2b680a482c3 0x27a436e80ef0a02 0x19bc339888d107e) (w 0x17d431f82a903ae 0x4b41f981d7066a 0x1c4302412d8d2a 0x2940df4071862e)) (q (w 0x1944446883f01de 0x17d437086d90c7e 0x15c42ba82830fa6 0x9ac03883f3025a) (w 0x1bf2038c33503ae 0x49c03880df0aea 0x1f340b087ef07e6 0x200c085815f0fc6))) (q (q (w 0x21e0438071800e 0x287a06fc21704c5 0x6e4492410b8aa2 0x30422c406d80da) (w 0x17841e08597096e 0x30625b83fd1762 0x1fe03f80850039 0x5a042c0870ff1)) (q (w 0x2043c3e707c2 0x29fc0c2412d839e 0xf3454b415f924e 0x1a8429d85c482c3) (w 0x2820b1c265005a 0x2143a440a1833e 0x11041978032810b 0x46c0514033822e))))) (q (q (q (q (w 0x972051c3610a16 0x141b080a303b2 0x58423385c88147 0x24a20b0c8990ef6) (w 0x3e40a44165817a 0x50c31d81f481f3 0x46201cc8c70072 0x46600285f5043e)) (q (w 0x50e1fe804d1679 0x4f2021c27d0085 0x47608e813f08b6 0x4f613d81210195) (w 0x11c423a805f03ed 0x233c57c811c827f 0x4762ca800707fa 0x276204ac0951189))) (q (q (w 0x20220a4c49305ba 0x5260a4845b0246 0x524059c4b50165 0x233c0688ae103e6) (w 0x2041624149801e 0x12dc26e81770f0e 0x1fdc040c5e70192 0x5240b387ef10ba)) (q (w 0x179c0d34149800e 0x67c42e87f702d7 0x5241be81670fde 0x1d220a4c13f08ca) (w 0x5b609f81491076 0x4fc0b681270219 0x14f44318104824f 0x68c021c0430cfe)))) (q (q (q (w 0x1d2c072826b05fa 0x16b400380650fa2 0xa3c1cc81d2820b 0x23ac46c824305b2) (w 0xbfc036867f0d02 0x3943ed881104d6 0x206003808080db 0xb74040806d0ea1)) (q (w 0x1b4040880e80db 0x11ac0038465020a 0x1b6093814908ee 0x10240ea840d0349) (w 0x9ac13d8bcb019e 0x1416e85ad00ca 0x5ac0e2880e819f 0x1194036819f019e))) (q (q (w 0x1b60938149000e 0xbe2067c1310ea1 0x1d2c07281a30086 0x1c2d6885d0fa2) (w 0x204067404385ba 0x57a021c2dd0086 0x3fc00e40918122 0x1fc0ad815d0272)) (q (w 0x67c07480910116 0x11dc093806d0086 0x10e232814908d6 0x1d7c3a28a3b0111) (w 0x2243b1406d823a 0x21743b540898202 0x22404084790eca 0x1c09f846500da))))))) (q (q (q (q (q (q (w 0xbec404406d8086 0x1c40183250156 0x2b84086849305ba 0x22600787ef03e6) (w 0x7cc048c0b315c1 0xb745d487f10167 0x33e0078089000e 0x20406780b30fed)) (q (w 0x2b02059c00f0112 0x3dc00e84d700fe 0x7cc4678af90b4a 0x3c074859507fa) (w 0x59c42e87f680ff 0x22404080b300fe 0x22623c876280ff 0x2dfc13582db0811))) (q (q (w 0x2ce00380650eca 0x2cc3b581b1101d 0x11940448081000e 0x10c036807f021a) (w 0x1fc2021c13f08ca 0x484020406d88e2 0xf24442821c8083 0x2264438af480ff)) (q (w 0x23b420c831701c5 0x1984334801311ce 0xfdc02540b381ca 0x223400980e10826) (w 0x39430e861b11b2 0x19b4051401384f6 0x2cc45d80e1108a 0x4c1b0814d0236)))) (q (q (q (w 0x1aac17282d704f6 0x265a009c5ad01ca 0x3c058404b801e 0x2c600781128147) (w 0x162059c00f03e5 0x3c0a24059801e 0x16b417a8702801f 0x133c52986ce819f)) (q (w 0x267a070c04307ae 0x1452071c12f0256 0x3de16e897d10fe 0x10613d81d70081) (w 0x3f407fc0071006 0x40604c85a081fb 0x1d0a082c5950bd2 0x38607082dd027a))) (q (q (w 0x2a4c1998a431645 0x15b433786d90e1a 0x5a404485ff0cd6 0x233a089c2dd04f6) (w 0x44c06880dd0cc6 0x140038111101e 0x165408085e90223 0xb74067897c8237)) (q (w 0x1c08d874b0ea2 0x1d8c06e8112819f 0x1c02188030246 0x2645504113800a) (w 0x10c07080cf0226 0x1d24109850c8227 0x10c07080cf0226 0x44e4db87f0819f))))) (q (q (q (q (w 0x44c42e89b70fed 0x21743a84113800e 0x1c02181130e96 0x26dc3f74113819e) (w 0x40208dc0991542 0x46c3a4811d8bce 0x10c06781130b2a 0x2b43f540cf81c2)) (q (w 0x165406787e3023a 0x51c40440ad81c2 0x2442408016819f 0x10c0884017896a) (w 0x1c32048c0e1019e 0xb9c2d685c30306 0x1bdc24181170e6a 0x1d2c3a480170166))) (q (q (w 0x1d243a8807b000e 0x2b407080430122 0x203c00987f08123 0x102009c0051016) (w 0x4c42e87f701ca 0x2b40218079000e 0x1c00440138122 0x260098751015a)) (q (w 0x1c3f280650fd5 0x1fba004c009015a 0x37407f401381fa 0x1d2403c81230ec6) (w 0x4c07080ad0012 0x2b4070874900f2 0x1062f380948027 0x2402080130fc5)))) (q (q (q (w 0x434004c0e1015a 0x1c07b880e8027 0x1060218013038a 0x1c0e2860b1005) (w 0x14340a780d280cb 0x5ea048c5e7096e 0x16ac05382c5033e 0x1454340883f0b86)) (q (w 0x179c462809105ba 0x16540038065096e 0x4c00480430082 0x1c0e287e48013) (w 0x542004c0130012 0x1d2a009c0090b2a 0x10642e80510336 0x1ccc189808f05bd))) (q (q (w 0x1a042b78a05082e 0x19a446c808911ce 0x1d443fb882f01ca 0x4c00d82dd0082) (w 0x2407680070086 0x6e0d480b88027 0x13dc08183eb06ed 0x15bc2a384170626)) (q (w 0x170c52185390ada 0x239c3868a931646 0x30c335866f0db2 0x1413d81690bfe) (w 0x4540b1404185ba 0x1452786cf0e1a 0x3ac0bc80e305ba 0x1d340028a990082)))))) (q (q (q (q (q (w 0x1d140768aa10e92 0x1c02f874b0036 0x47c00480130086 0x1ef45e540138012) (w 0x36c075883f145a 0xbf41ac82ed0d02 0x202c3f8826b05ba 0x14086800b038a)) (q (w 0x10c0048013000e 0x407880768013 0xcec25587f48003 0x6e005874a8027) (w 0x132a014c0290e8d 0x5bc01440419136 0x16a004c00900be 0x68403380871746))) (q (q (w 0x14606288008087 0x7202dc4a100fd 0x11cc497405f82aa 0x19e445801680cb) (w 0x1de00480af0105 0xd24290805506ed 0x242ca831f00a6 0x1562ca807680a7)) (q (w 0x166a02ec05d10c1 0x164403b407f8a8a 0x26740bb80588107 0x2260998738810f) (w 0x2bb202ec00900b9 0x42c2d982f9102a 0x189443186870d9e 0x16b402d861b0c46)))) (q (q (q (w 0x19e0338a0080b7 0x226406f8815092d 0x191c32788370e1e 0x16c4f0814b0072) (w 0x1e400281d7150a 0x9c42f440398012 0x16e004874302a6 0x50c0558b1d0039)) (q (w 0x1d0c02d808f8116 0x24029859500ba 0x1d442f4815280b7 0x2404740918012) (w 0x5c409d878a811f 0x2402a83fd02b2 0x124c0208904812b 0x1cd405882e308ea))) (q (q (w 0x1d2a020c3fd148a 0x17c2f440a78396 0x29c0a9808b0286 0x17400385c70b5a) (w 0x154029859507fa 0x254020405f8012 0x23c3a5874907ae 0x17400380910042)) (q (w 0x16c02a80530b2a 0x4dc3a5402180be 0x45c58e801d0116 0x8403d8067002e) (w 0x1742ca805300aa 0x1f8a00ec0070052 0x2082010c7e504da 0xe62d680390a56))))) (q (q (q (q (w 0x241fe806102b1 0x1044c487648083 0x94201cc5ad0072 0x1e401c880303ae) (w 0x15402980070042 0x288c0928a208043 0x5c05984651196 0x1c010807b002a)) (q (w 0x86004805500a6 0x6043f2834d1005 0xe6003859507fa 0xbcc05b83b90095) (w 0x179c06085a100ea 0xf0400380150b2a 0x5600480cd114e 0x543f58125101d))) (q (q (w 0xe403d80170162 0x14c02a805d0042 0xc940c44015800e 0x39c2be8ac709e2) (w 0x114057809900ee 0x14e437240178012 0x11943b0802189ee 0x240421080f500d2)) (q (w 0x3c02c85310b12 0xe6004831f0a42 0x17ac4d183391355 0xf5c02489a50176) (w 0x102c01c87e100f2 0x2400387fb04d6 0x14457487e08073 0x9c13580390ff2)))) (q (q (q (w 0x1fec002801703ae 0x56003801d002a 0xee405d82590001 0x9e1698014803b) (w 0x2418f8521010d 0x119401087348073 0x240421080f500d2 0x3c02c85310b12)) (q (w 0x24005831f0a42 0xf42c880d48017 0x102c3a187eb009a 0xcd4063400f8012) (w 0x2c00780218266 0x2e00a8017004e 0xf4477818b00e1 0x6c3a5880f0fca))) (q (q (w 0x9c00a80070016 0x1194338400b8012 0x1624480842101a2 0x148402c83c70a62) (w 0x181a007c009063e 0x6e262806501b2 0x9e00b81810015 0x23542de81d10035)) (q (w 0xf5c04d877d0bd6 0x3c3f280790a5e 0x540058129000a 0x9c00b826b020e) (w 0x1e429a400f800e 0x3c40180390fca 0x5c13580150016 0xcfa005c007004e)))))))) (q (q (q (q (q (q (w 0xaa407785750046 0x4ac41b88eb12ae 0x293433f8683025e 0x75c13582fd1502) (w 0x13c05e88de801f 0x28b447840158012 0x189441f83b70232 0x1b3c36286530d12)) (q (w 0x6e3118160802f 0x13a011c35d0051 0xb3c00a402782ca 0x43200ac5ad1196) (w 0x59c58987ed00fe 0x17a404b40398016 0x130c00585c70072 0x43404480288073))) (q (q (w 0x164455c87df02ce 0x2400587451232 0xbc01d872a8083 0x59c0eb818b0fda) (w 0x9ac05d875f0012 0x2ae43ef83d70082 0x1d1401c87f70b22 0xe6004800b1232)) (q (w 0x9e004800b004d 0x2a643a5800f015d 0xd6c003842b004a 0x11c400280230012) (w 0x42403b40238072 0x2c02280af0132 0x3c3f240418012 0x12e238860a8093)))) (q (q (q (w 0x12c238835d0091 0x140118041000e 0x26401340238072 0x9e0048045015e) (w 0xd6c005800f02cd 0x2454c80af0856 0x10ac1ad800e8073 0x1260048a99015e)) (q (w 0x41c00d86871325 0x2a6405780390092 0x3cc3fb401b8012 0x6c00587ed162e) (w 0x2405780050046 0x5623880148073 0xfcc080810f16c9 0x130c40085e90252))) (q (q (w 0x3cc00480af008a 0x1140578039002a 0x14011801b0a42 0x2c0c740158012) (w 0x10e451540398036 0x75c09480d70a56 0x5401c800f08e2 0x3e002802306b6)) (q (w 0x195c51286b10031 0x272424d8077002e 0x2c0c572846f1372 0x1fec501806d0252) (w 0x6c00781070fe2 0x1c002800b06b6 0x14f41b1400f8046 0x48417c807d0d06))))) (q (q (q (q (w 0x9c16780a3047e 0x2400587df0fe6 0x5400e875e802b 0x1c00287df07ae) (w 0x2bc022800b0046 0x2400780270132 0x26e4251809e802b 0x14090807d130e)) (q (w 0x8c051823f08e2 0x540078027059e 0x34401540178012 0xbc4344806f008e) (w 0x412c823105fe 0x5400b81970772 0x2bc04c8027059e 0x2c0078007008a))) (q (q (w 0x601181810012 0x41c3f8800d0fc9 0x1c005800f0002 0x2405a40018046) (w 0x3e00480be801b 0x39a00ac00903d1 0x2408440178012 0x6e00482708033)) (q (w 0xa00ec0090075 0x2401e40038012 0x7e004801e8047 0x2ba012c0090049) (w 0x24022402b8012 0xee00480a08073 0x2b1a004c00901f1 0x6400bc01716ce)))) (q (q (q (w 0x2c04c800d0afa 0x1fe2006c0e90072 0x190401f401990de 0xcf43378b51111a) (w 0xf609486d7055e 0x200a01fc5c70209 0x16b401f80070396 0x2c3f780190002)) (q (w 0x6c3a140198002 0x294018826e807f 0x214c41f854b0952 0x1a044dc815703a2) (w 0x4844c980fb0cfe 0x1d2c018c26b0b5a 0x41c00287e5004a 0x16b40e5800b02ce))) (q (q (w 0xc32022c00700aa 0xdc004800f0416 0x57456180350126 0x8c045819f003a) (w 0x14018874b003e 0x1d94022835b020e 0x9ac0058167041e 0x642d680550396)) (q (w 0x15f400b4009800e 0x3b4007c02b00ee 0x5e01c800b0fbe 0x3e0768039001d) (w 0x4b2018c019007e 0x4c3a7803d04b2 0x9c3f283f3059e 0xac00787e10fce)))))) (q (q (w 0xc42d680070132 0x240028039002e 0x2c42a81668027 0x19bc30e8056802f) (w 0x18c23282e10356 0x23405487308063 0xd600380230076 0x12ac39880310f51)) (q (w 0x1f5c0398493094e 0x1d9401a874b0252 0x41c135820f000e 0x5c2d681cb013a) (w 0x5e00480190026 0x72c00b80070fc9 0x9c0130b5a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,97),(1,140204243165337),(2,67),(3,231),(4,1761407),(5,213),(6,1253416),(7,1646632),(8,18790686728),(9,1040456),(10,103366039642260),(13,123708481151048),(14,118208037331089),(15,10537345173),(16,56630687899689),(17,1515673),(18,14430052505),(19,13423312936),(20,14362001432),(21,1515560),(22,208913316880444),(23,40134926188561),(25,15238010522205778419735),(31,123708480487448),(32,1638440),(33,9445881507353959047313),(42,1761320),(53,208915397255197),(64,140202833838295),(65,2089000),(66,123159664394264),(76,1908776),(78,14362132566),(100,17114603739),(101,4026941462),(154,56630687793193),(155,6912548886),(179,14227914836),(192,6912548889),(214,487301963791058882442325576713708761366572),(225,2629913),(296,2550341640),(361,1040471),(374,753709),(721,140203303641272),(916,900799093062967305),(997,50583239335956),(1033,463910897015136281),(1051,3383607),(1055,3416445),(1066,8523669545),(1086,12618036865013211799574),(1141,3383655),(1189,140202833797321),(1225,2621481),(1302,25502122043),(1319,3547196),(1353,170431214927919),(1372,16510427320),(1405,17181884617),(1474,8486204919017993052181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596661 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x4e009835b0081 0x4c16988550139 0x20fc03540098012 0xbe406586810ae2) (w 0x14ec54981ac8027 0x28b401685710ada 0x23ac41f806b0b8a 0x19fc34082ed106e)) (q (w 0x5e171847905f2 0x2142d1800d0ea1 0xac04c800100aa 0x40418808801b) (w 0x293c35e40198012 0x1fac013887d059e 0x203c09483f3001e 0x1542d188010fee))) (q (q (w 0x264015800d0032 0x36004800b000e 0x3e17181330025 0x464c981c30021) (w 0x74397401380f2 0x1f8c00b802f0ec6 0x2c3f78005004a 0x440181d7100a)) (q (w 0x200a00cc00d000e 0x3400380278302 0x6600080190e92 0x75c00e802f0e65) (w 0x1daa00ec007101e 0x9400d801d002e 0x1fdc4088751101e 0x1c00480050016)))) (q (q (q (w 0x19fa002c019001a 0x9ac17e81370066 0x12dc003874b002f 0x16540028003001a) (w 0x60440740058032 0x3400280070037 0x1ca4008401d8012 0x4606485e70086)) (q (w 0x963ef881302cd 0x12dc00380170fc9 0x3400c801d1296 0xae03c8250802f) (w 0xac0eb8b850f95 0x5040038025002e 0x44135808108ca 0x64002801d1296))) (q (q (w 0x52002c00b001a 0x3c167876b003e 0x1604003880f026a 0x8c00587f71572) (w 0x2c01087ea8017 0x1c0048751101e 0x2e00680050052 0x2bec3a58021007d)) (q (w 0x2c2f385910006 0x3400080850052 0x9a001c005000e 0x3400180070002) (w 0x1c004801a8003 0x1f92002c00d0006 0x2bec00181810026 0x400285e70b22))))) (w 0x7001a 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h62 h64 h91 h108 h114 h120 h122 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1023,(R u121 Z2100 121),Z3333⟩,⟨Z176,(R u57 (R u27 Z1248 27) 57),Z2366,Z3615⟩,⟨Z497,Z1659,(R (R Z2618 u52 52) u59 59),Z3868⟩,⟨Z712,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z3996⟩⟩,⟨⟨(R u1 Z37 1),(R u85 (R Z1075 u69 69) 85),(R (R Z2164 u108 108) u122 122),Z3436⟩,⟨(R u15 Z317 15),(R Z1337 u122 122),Z2390,Z3665⟩,⟨(R u27 (R u15 Z518 15) 27),Z1753,(R u124 (R u114 Z2687 114) 124),Z3900⟩,⟨Z818,(R u101 Z1933 101),(R u124 (R (R Z3099 u108 108) u122 122) 124),Z4024⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1132 21),(R Z2218 u108 108),Z3500⟩,⟨(R u65 Z437 65),(R u85 Z1478 85),(R Z2434 u79 79),Z3756⟩,⟨Z565,Z1788,(R (R Z2803 u120 120) u126 126),Z3927⟩,⟨(R u114 Z922 114),(R u101 Z1996 101),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4079⟩⟩,⟨⟨(R u65 Z129 65),(R u56 (R u32 Z1191 32) 56),(R u101 Z2322 101),Z3563⟩,⟨Z473,(R u62 (R u32 Z1515 32) 62),(R Z2484 u108 108),Z3792⟩,⟨(R u15 Z621 15),(R Z1840 u44 44),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3951⟩,⟨Z959,Z2046,Z3261,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4140,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,Z2112,Z3340⟩,⟨Z183,(R Z1282 u91 91),(R Z2376 u126 126),Z3619⟩,⟨Z501,(R u37 (R u1 Z1678 1) 37),Z2630,Z3876⟩,⟨Z721,(R u101 Z1892 101),(R u121 Z2942 121),Z4000⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1081 21),(R (R Z2169 u108 108) u122 122),Z3447⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u15 Z2398 15),Z3708⟩,⟨(R u27 Z522 27),(R u114 Z1757 114),(R u37 (R u21 Z2710 21) 37),Z3906⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),(R u124 (R (R Z3104 u108 108) u122 122) 124),Z4029⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1156 85),Z2276,Z3509⟩,⟨(R u65 Z446 65),(R u85 Z1490 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3761⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1800,(R u56 Z2813 56),Z3931⟩,⟨(R u114 Z927 114),Z2016,(R (R Z3232 u59 59) u64 64),Z4083⟩⟩,⟨⟨Z150,(R u32 Z1199 32),(R u62 Z2332 62),Z3569⟩,⟨Z478,(R u62 Z1520 62),(R Z2511 u50 50),Z3827⟩,⟨Z651,(R (R Z1844 u44 44) u52 52),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3956⟩,⟨(R Z983 u91 91),Z2055,(R (R (R Z3314 u96 96) u120 120) u126 126),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R (R Z2138 u44 44) u58 58),Z3384⟩,⟨Z187,(R (R Z1312 u28 28) u58 58),(R Z2381 u126 126),Z3651⟩,⟨Z505,(R u101 (R u65 Z1704 65) 101),Z2642,Z3881⟩,⟨(R u15 Z737 15),(R u101 (R Z1904 u69 69) 101),(R u124 (R u121 Z3026 121) 124),Z4008⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1104 85),(R (R Z2191 u44 44) u59 59),Z3456⟩,⟨Z402,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2409,Z3715⟩,⟨(R u15 Z530 15),Z1770,(R u101 (R u85 Z2736 85) 101),Z3911⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1960 37),(R u62 (R u57 Z3112 57) 62),Z4038⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),(R u101 Z2304 101),Z3515⟩,⟨Z459,(R u32 Z1501 32),Z2463,Z3769⟩,⟨Z599,Z1810,Z2824,Z3939⟩,⟨(R u27 Z941 27),(R u56 Z2023 56),Z3239,Z4089⟩⟩,⟨⟨Z157,Z1214,(R u62 Z2341 62),Z3575⟩,⟨Z484,(R (R Z1550 u96 96) u126 126),(R (R u114 Z2589 114) u122 122),Z3832⟩,⟨Z671,Z1850,(R u57 Z2925 57),Z3983⟩,⟨(R Z1010 u28 28),Z2064,Z3322,Z4117⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1065 85),(R (R Z2143 u44 44) u58 58),Z3418⟩,⟨Z284,Z1325,(R u15 Z2386 15),Z3656⟩,⟨(R u15 Z513 15),(R Z1735 u50 50),(R u114 Z2676 114),Z3885⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u37 Z1910 37),(R u121 Z3039 121),Z4020⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1109 85),(R Z2196 u59 59),Z3467⟩,⟨(R u1 Z408 1),(R u124 Z1440 124),Z2416,Z3721⟩,⟨Z547,Z1775,Z2753,Z3921⟩,⟨Z897,(R u101 Z1985 101),(R u121 Z3144 121),Z4043⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R u101 Z2313 101),Z3522⟩,⟨Z465,(R u32 Z1511 32),Z2475,Z3786⟩,⟨(R Z615 u108 108),Z1817,Z2851,Z3947⟩,⟨Z946,Z2029,Z3246,Z4093⟩⟩,⟨⟨Z161,Z1235,(R u62 Z2348 62),Z3589⟩,⟨Z491,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2594,Z3841⟩,⟨(R Z695 u16 16),(R Z1869 u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3992⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2076 57),Z3327,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4134,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1029,(R u121 Z2102 121),Z3335⟩,⟨Z178,(R u57 (R u27 Z1251 27) 57),Z2368,Z3616⟩,⟨Z498,(R u37 (R u1 Z1666 1) 37),(R (R Z2619 u52 52) u59 59),Z3873⟩,⟨Z718,(R u101 Z1889 101),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1077 21),(R (R Z2166 u108 108) u122 122),Z3437⟩,⟨(R u15 Z320 15),(R Z1338 u122 122),(R u15 Z2391 15),Z3668⟩,⟨(R u15 Z519 15),(R u114 Z1754 114),(R u124 (R u114 Z2688 114) 124),Z3901⟩,⟨Z821,(R u101 Z1934 101),(R u124 (R Z3100 u122 122) 124),Z4025⟩⟩,⟨⟨Z87,(R u21 Z1141 21),(R Z2219 u108 108),Z3501⟩,⟨(R u65 Z440 65),(R u85 Z1481 85),Z2435,Z3758⟩,⟨Z567,Z1796,Z2806,Z3928⟩,⟨Z923,(R u101 Z1998 101),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4080⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1193 32),Z2325,Z3564⟩,⟨Z474,(R u62 (R u32 Z1516 32) 62),(R Z2486 u108 108),Z3820⟩,⟨(R u15 Z622 15),(R Z1841 u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3952⟩,⟨Z969,Z2048,Z3262,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1040,Z2117,Z3341⟩,⟨Z184,Z1288,(R Z2378 u126 126),Z3620⟩,⟨Z502,(R u101 (R u65 Z1692 65) 101),Z2636,Z3878⟩,⟨Z722,(R u101 Z1894 101),(R u121 Z2943 121),Z4003⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1083 21),Z2170,Z3449⟩,⟨Z372,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2399,Z3710⟩,⟨(R u27 (R u15 Z524 15) 27),(R u114 Z1758 114),(R u37 (R u21 Z2716 21) 37),Z3907⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1939 101),Z3105,Z4033⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1158 85),(R u37 Z2278 37),Z3510⟩,⟨(R u65 Z449 65),(R u85 Z1493 85),(R (R Z2459 u16 16) u64 64),Z3762⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1801,(R u56 Z2814 56),Z3933⟩,⟨(R u114 Z929 114),(R u56 Z2017 56),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4084⟩⟩,⟨⟨Z151,(R u56 (R u32 Z1200 32) 56),(R u62 Z2335 62),Z3570⟩,⟨Z479,Z1532,(R u121 (R u114 Z2516 114) 121),Z3828⟩,⟨(R (R Z665 u69 69) u79 79),Z1845,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3960⟩,⟨(R Z988 u91 91),(R Z2058 u120 120),Z3317,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R (R Z2140 u44 44) u58 58),Z3412⟩,⟨Z190,(R (R Z1314 u28 28) u58 58),Z2382,Z3652⟩,⟨Z506,Z1712,Z2644,Z3882⟩,⟨(R u15 Z742 15),Z1905,(R u124 (R u121 Z3027 121) 124),Z4015⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1106 85),(R (R Z2193 u44 44) u59 59),Z3458⟩,⟨Z403,Z1434,Z2411,Z3716⟩,⟨(R u27 (R u15 Z531 15) 27),Z1771,(R u101 (R u85 Z2742 85) 101),Z3917⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1969 37),(R u57 Z3117 57),Z4039⟩⟩,⟨⟨Z113,(R u85 Z1168 85),(R u101 Z2307 101),Z3517⟩,⟨Z460,(R u32 Z1503 32),Z2464,Z3773⟩,⟨Z603,Z1811,Z2832,Z3942⟩,⟨Z943,(R u56 Z2025 56),Z3240,Z4090⟩⟩,⟨⟨Z158,Z1220,(R u62 Z2343 62),Z3577⟩,⟨Z486,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R u114 Z2591 114) u122 122),Z3833⟩,⟨Z678,(R Z1865 u108 108),(R u57 Z2926 57),Z3984⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2067 57),Z3323,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1066 85),Z2148,Z3432⟩,⟨Z288,Z1328,Z2387,Z3658⟩,⟨(R u27 Z515 27),Z1749,(R u114 Z2677 114),Z3886⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u37 Z1911 37),(R u124 Z3083 124),Z4021⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1111 85),Z2211,Z3488⟩,⟨(R u1 Z411 1),(R (R Z1441 u91 91) u96 96),Z2420,Z3722⟩,⟨(R (R Z559 u79 79) u91 91),Z1782,(R u62 (R u56 Z2767 56) 62),Z3922⟩,⟨(R Z905 u50 50),(R u101 Z1986 101),(R Z3155 u126 126),Z4044⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1187 32),(R u101 Z2316 101),Z3524⟩,⟨Z469,(R u32 Z1512 32),Z2477,Z3787⟩,⟨(R Z616 u108 108),Z1818,(R Z2855 u120 120),Z3948⟩,⟨(R u27 Z953 27),(R u56 Z2030 56),Z3258,Z4101⟩⟩,⟨⟨Z164,(R u57 (R u27 Z1239 27) 57),Z2356,Z3591⟩,⟨Z492,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2613,Z3854⟩,⟨(R Z697 u16 16),(R Z1870 u108 108),(R u121 Z2935 121),Z3993⟩,⟨Z1017,(R u57 Z2080 57),Z3328,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4135,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1037,(R u121 Z2106 121),Z3337⟩,⟨Z181,(R u121 Z1268 121),Z2370,Z3617⟩,⟨Z499,(R u37 (R u1 Z1672 1) 37),(R Z2620 u59 59),Z3874⟩,⟨Z719,(R u101 Z1890 101),(R u121 Z2940 121),Z3998⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1078 21),(R (R Z2167 u108 108) u122 122),Z3439⟩,⟨(R Z323 u5 5),(R Z1339 u122 122),(R u15 Z2392 15),Z3670⟩,⟨(R u27 Z520 27),(R u114 Z1755 114),(R u114 Z2689 114),Z3904⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1936 101),(R u124 (R (R Z3101 u108 108) u122 122) 124),Z4027⟩⟩,⟨⟨Z88,(R u21 Z1142 21),(R Z2220 u108 108),Z3505⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2437,Z3759⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1797,(R u56 Z2811 56),Z3929⟩,⟨(R u114 Z924 114),(R u101 Z2000 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4081⟩⟩,⟨⟨Z141,(R u56 Z1195 56),Z2329,Z3566⟩,⟨Z475,(R u62 Z1518 62),(R Z2487 u108 108),Z3823⟩,⟨(R Z643 u5 5),(R (R Z1842 u44 44) u52 52),(R u56 (R Z2882 u52 52) 56),Z3954⟩,⟨Z972,Z2050,Z3263,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4149,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,Z2124,Z3351⟩,⟨Z185,(R (R Z1310 u28 28) u58 58),(R Z2379 u126 126),Z3632⟩,⟨Z503,(R u101 (R u65 Z1698 65) 101),Z2639,Z3879⟩,⟨Z723,(R u101 Z1895 101),(R u121 Z2944 121),Z4004⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1086 21),Z2183,Z3452⟩,⟨Z400,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u15 Z2401 15),Z3712⟩,⟨(R u27 Z528 27),Z1760,(R u37 (R u21 Z2719 21) 37),Z3908⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),(R u62 (R u57 Z3106 57) 62),Z4036⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),(R u37 Z2287 37),Z3512⟩,⟨(R u65 Z450 65),Z1496,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3763⟩,⟨Z594,Z1808,(R u56 Z2815 56),Z3934⟩,⟨Z930,(R u56 Z2019 56),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4085⟩⟩,⟨⟨Z155,(R u56 Z1201 56),(R u62 Z2339 62),Z3572⟩,⟨Z480,Z1543,(R u114 Z2583 114),Z3829⟩,⟨(R (R Z666 u69 69) u79 79),Z1847,(R u57 Z2923 57),Z3981⟩,⟨Z989,(R Z2060 u120 120),Z3318,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1062 85),(R (R Z2141 u44 44) u58 58),Z3415⟩,⟨Z191,Z1316,Z2383,Z3653⟩,⟨Z507,Z1723,Z2646,Z3883⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u37 Z1906 37),(R u124 (R u121 Z3028 121) 124),Z4016⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1107 85),(R (R Z2194 u44 44) u59 59),Z3460⟩,⟨Z404,(R u124 Z1435 124),Z2413,Z3718⟩,⟨(R u27 Z532 27),Z1773,(R u101 (R u85 Z2745 85) 101),Z3918⟩,⟨Z883,(R u37 Z1972 37),(R u57 Z3118 57),Z4040⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R u101 Z2310 101),Z3519⟩,⟨Z462,(R u62 (R u32 Z1504 32) 62),Z2469,Z3774⟩,⟨(R Z613 u108 108),Z1813,Z2849,Z3943⟩,⟨(R u27 Z944 27),Z2026,Z3242,Z4091⟩⟩,⟨⟨Z159,(R (R Z1230 u96 96) u120 120),(R u62 Z2345 62),Z3578⟩,⟨Z488,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R (R u114 Z2592 114) u122 122),Z3835⟩,⟨Z690,(R Z1866 u108 108),(R u57 Z2927 57),Z3989⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2070 57),Z3325,Z4119⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1068 85),Z2152,Z3433⟩,⟨Z291,Z1331,Z2388,Z3660⟩,⟨Z516,(R u114 Z1750 114),(R u124 Z2681 124),Z3895⟩,⟨Z814,(R u37 Z1913 37),(R u124 Z3085 124),Z4022⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1112 85),Z2214,Z3491⟩,⟨(R u1 Z417 1),Z1447,Z2425,Z3724⟩,⟨(R (R Z561 u79 79) u91 91),Z1785,(R u62 (R u56 Z2768 56) 62),Z3923⟩,⟨(R Z906 u50 50),(R u101 Z1987 101),(R u62 Z3178 62),Z4045⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1189 56),(R u101 Z2317 101),Z3525⟩,⟨Z471,(R u62 (R u32 Z1513 32) 62),(R Z2482 u108 108),Z3789⟩,⟨(R Z617 u108 108),Z1822,(R Z2856 u120 120),Z3949⟩,⟨(R u27 Z954 27),(R u56 Z2031 56),Z3259,Z4102⟩⟩,⟨⟨Z174,(R u57 Z1242 57),Z2359,Z3613⟩,⟨Z495,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3861⟩,⟨Z701,(R u37 Z1878 37),(R u121 Z2936 121),Z3994⟩,⟨Z1018,(R u121 Z2093 121),Z3329,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4136,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1038,(R u121 Z2109 121),Z3339⟩,⟨Z182,(R u121 Z1271 121),Z2373,Z3618⟩,⟨Z500,(R u37 (R u1 Z1677 1) 37),Z2626,Z3875⟩,⟨Z720,(R u101 Z1891 101),(R u121 Z2941 121),Z3999⟩⟩,⟨⟨(R u1 Z42 1),(R u21 Z1080 21),(R Z2168 u122 122),Z3446⟩,⟨Z333,(R Z1340 u122 122),Z2394,Z3707⟩,⟨Z521,Z1756,(R u124 Z2693 124),Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),(R u124 (R (R Z3102 u108 108) u122 122) 124),Z4028⟩⟩,⟨⟨(R u1 Z89 1),(R Z1154 u31 31),(R Z2221 u108 108),Z3508⟩,⟨(R u65 Z443 65),(R u85 Z1488 85),(R (R Z2456 u44 44) u64 64),Z3760⟩,⟨(R (R Z589 u28 28) u44 44),Z1799,(R u56 Z2812 56),Z3930⟩,⟨(R u114 Z925 114),Z2011,Z3211,Z4082⟩⟩,⟨⟨Z149,(R u56 (R u32 Z1197 32) 56),Z2330,Z3568⟩,⟨Z476,(R u62 Z1519 62),Z2488,Z3826⟩,⟨Z650,(R (R Z1843 u44 44) u52 52),(R (R u56 Z2883 56) u64 64),Z3955⟩,⟨Z981,Z2052,(R u124 Z3296 124),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4153,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2135,Z3353⟩,⟨Z186,(R (R Z1311 u28 28) u58 58),(R Z2380 u126 126),Z3645⟩,⟨Z504,(R u101 (R u65 Z1703 65) 101),Z2641,Z3880⟩,⟨(R u15 Z735 15),(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122),Z4007⟩⟩,⟨⟨Z61,(R u85 Z1103 85),Z2188,Z3454⟩,⟨Z401,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u15 Z2402 15),Z3713⟩,⟨(R u27 (R u15 Z529 15) 27),Z1765,(R u37 (R u21 Z2720 21) 37),Z3909⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,(R u62 (R u57 Z3111 57) 62),Z4037⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1166 85),Z2299,Z3514⟩,⟨Z455,Z1500,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3764⟩,⟨Z597,Z1809,Z2823,Z3935⟩,⟨Z936,Z2022,(R (R (R Z3236 u31 31) u59 59) u64 64),Z4086⟩⟩,⟨⟨Z156,(R u56 (R u32 Z1202 32) 56),Z2340,Z3574⟩,⟨Z481,(R (R Z1548 u96 96) u126 126),(R (R u114 Z2588 114) u122 122),Z3830⟩,⟨(R (R Z670 u69 69) u79 79),Z1848,(R u57 Z2924 57),Z3982⟩,⟨Z990,(R Z2061 u120 120),Z3321,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1064 85),(R Z2142 u58 58),Z3417⟩,⟨Z247,Z1317,Z2385,Z3654⟩,⟨Z512,Z1727,(R u124 (R u114 Z2675 114) 124),Z3884⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u37 Z1908 37),(R u121 Z3037 121),Z4017⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1108 85),(R (R Z2195 u44 44) u59 59),Z3465⟩,⟨Z405,(R u124 Z1436 124),Z2414,Z3719⟩,⟨Z542,Z1774,(R u101 (R u85 Z2746 85) 101),Z3920⟩,⟨Z894,(R u37 Z1973 37),(R u121 Z3143 121),Z4041⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),(R u101 Z2311 101),Z3521⟩,⟨Z463,(R u62 Z1507 62),Z2471,Z3784⟩,⟨(R Z614 u108 108),Z1814,Z2850,Z3944⟩,⟨(R u27 Z945 27),(R u56 Z2028 56),Z3245,Z4092⟩⟩,⟨⟨Z160,(R (R Z1232 u96 96) u120 120),(R u62 Z2346 62),Z3579⟩,⟨Z489,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u114 Z2593 114) u122 122),Z3840⟩,⟨(R Z694 u16 16),(R Z1868 u108 108),(R u57 Z2928 57),Z3991⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2074 57),Z3326,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1069 85),Z2161,Z3434⟩,⟨(R Z298 u69 69),(R Z1336 u122 122),(R u15 Z2389 15),Z3661⟩,⟨(R u15 Z517 15),(R u114 Z1752 114),(R u124 Z2682 124),Z3899⟩,⟨Z816,(R u101 Z1932 101),(R u124 Z3096 124),Z4023⟩⟩,⟨⟨(R u65 Z70 65),Z1129,(R Z2217 u108 108),Z3495⟩,⟨(R u65 Z434 65),(R Z1470 u31 31),(R Z2432 u79 79),Z3735⟩,⟨(R (R Z563 u79 79) u91 91),Z1787,(R u114 Z2798 114),Z3926⟩,⟨(R Z908 u50 50),(R u101 Z1995 101),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4049⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1190 32),(R u101 Z2320 101),Z3540⟩,⟨Z472,(R u32 Z1514 32),(R Z2483 u108 108),Z3791⟩,⟨Z618,(R (R Z1839 u44 44) u52 52),(R u56 Z2863 56),Z3950⟩,⟨(R u27 Z956 27),Z2042,Z3260,Z4103⟩⟩,⟨⟨Z175,(R u57 Z1245 57),Z2362,Z3614⟩,⟨Z496,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3866⟩,⟨Z707,(R u37 Z1882 37),(R u121 Z2937 121),Z3995⟩,⟨Z1020,(R u121 Z2096 121),Z3331,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
