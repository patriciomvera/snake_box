import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2696086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138554572243056) (lf 57349) (lf 57349)) (lf 12416606375) (lf 139103053717709) (lf 3490073)) (node (lf 10134659219) (lf 117111747289221) (lf 1062977070777794724) (lf 3424597)) (node (lf 8191210140627843072142) (lf 7449731143) (lf 62129856897103) (lf 3359103)) (node (lf 15906250925) (lf 990909030104334484) (lf 8389615675) (lf 136351522422836))) (node (node (lf 2483200005) (lf 12685107355) (lf 6376054815) (lf 3424553)) (node (lf 5704425477) (lf 118211393151111) (lf 1071984270166999206) (lf 3514795)) (node (lf 3557138469) (lf 6510223439) (lf 1657386792661942320) (lf 136349106503696)) (node (lf 16040452263) (lf 999917878962176150) (lf 139105067180253) (lf 16107044931))) (node (node (lf 4764917767) (lf 4228243487) (lf 1585320401457348688) (lf 3375425)) (node (lf 14429642899) (lf 12175328519692063703106) (lf 1007723) (lf 3342701)) (node (lf 6912598055) (lf 132506252353681) (lf 1007715) (lf 12080021539)) (node (lf 132503030849681) (lf 6376087635) (lf 141304224751857) (lf 125358687682646))) (node (node (lf 112161729912964) (lf 811075) (lf 15504023779) (lf 3424585)) (node (lf 120409073901723) (lf 7315497029) (lf 110016824868412175078228012) (lf 3375481)) (node (lf 1417379) (lf 1744981) (lf 3080313) (lf 16107044899)) (node (lf 29140480991253) (lf 53332555767885) (lf 3350935) (lf 15772450916)))) (node (node (node (lf 1106053) (lf 12416508055) (lf 53332690034775) (lf 3490077)) (node (lf 14161207443) (lf 1026932878448541828) (lf 1612349146651181094) (lf 3359063)) (node (lf 15033704606) (lf 100949364644900102929432590) (lf 7449927759) (lf 3473791)) (node (lf 12684992653) (lf 1540282755446358086) (lf 16980598971) (lf 14362001475))) (node (node (lf 10000343173) (lf 12550824091) (lf 123710025195679) (lf 3162411)) (node (lf 117110136283283) (lf 1035941177349128326) (lf 132506789404901) (lf 3424613)) (node (lf 6778429477) (lf 7583965261) (lf 132507192107185) (lf 10603749406)) (node (lf 1450033) (lf 123709622509781) (lf 141304224522429) (lf 16912449603))) (node (node (lf 13355786375) (lf 12819226783) (lf 123709890961617) (lf 3506497)) (node (lf 14429642887) (lf 1925325) (lf 2056427) (lf 3309935)) (node (lf 15503581351) (lf 5839167571) (lf 811059) (lf 1597603)) (node (lf 131953275027600) (lf 14967070931) (lf 141304157634784) (lf 131955757547606))) (node (node (lf 113810124972175) (lf 1859779) (lf 59930162274341) (lf 3162443)) (node (lf 6241345557) (lf 15906513101) (lf 139104396091597) (lf 3473785)) (node (lf 1532079) (lf 1531270608053633044) (lf 3080313) (lf 16912449571)) (node (lf 1387137825643986964) (lf 6510321741) (lf 3514795) (lf 15435915366)))) (node (node (node (lf 1204359) (lf 101167016493206) (lf 53332690001951) (lf 3309861)) (node (lf 172051) (lf 6912860231) (lf 131407277777095) (lf 3539287)) (node (lf 319523) (lf 14027448463) (lf 132507192058031) (lf 98965710602256)) (node (lf 4228259887) (lf 119311441748167) (lf 1711436586065690716) (lf 15301640259))) (node (node (lf 11074117765) (lf 139100905971885) (lf 122610245099679) (lf 3227955)) (node (lf 1237015) (lf 22012280900) (lf 131957033582820) (lf 3359079)) (node (lf 88255274414894044026257412) (lf 7583965201) (lf 141303419314353) (lf 123155906297886)) (node (lf 401453) (lf 123159866687700) (lf 1153060609606779068) (lf 125358553464916))) (node (node (lf 13355901063) (lf 2621502) (lf 123709622460577) (lf 3227973)) (node (lf 18790662164) (lf 1794243) (lf 62129722662957) (lf 3441009)) (node (lf 162730942447652) (lf 5839151123) (lf 2056403) (lf 14362632278)) (node (lf 3557187603) (lf 9224371956933029675162) (lf 3187075) (lf 126458870415456))) (node (node (lf 1225023082331250700) (lf 5167947781) (lf 1603340847750348836) (lf 3342667)) (node (lf 1302559) (lf 15906611405) (lf 139104127590573) (lf 3219847)) (node (lf 1053944579064430754) (lf 119311307530389) (lf 136904835801273) (lf 116560312827956)) (node (lf 103916265447589) (lf 8389369941) (lf 3162391) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 16644513972) (lf 6376087639) (lf 3309863)) (node (lf 172037) (lf 56630687948871) (lf 131407143526567) (lf 3408225)) (node (lf 1368227) (lf 16040845519) (lf 1076488969238724782) (lf 123154966773776)) (node (lf 11879702695) (lf 119311441649815) (lf 208915598770268) (lf 876611))) (node (node (lf 13221798021) (lf 138551150149804) (lf 53332690051153) (lf 3473717)) (node (lf 5838725143) (lf 745549) (lf 1925227) (lf 3506535)) (node (lf 810742502000967812) (lf 132505178595473) (lf 8892402629997261095088) (lf 15771877406)) (node (lf 401425) (lf 1794139) (lf 210014909087838) (lf 131955623329876))) (node (node (lf 1155085) (lf 1597507) (lf 9445746397715736690848) (lf 3293511)) (node (lf 3959676955) (lf 5436448837) (lf 68726792429645) (lf 3539313)) (node (lf 19864616996) (lf 14698602707) (lf 1728691) (lf 15436374118)) (node (lf 12148170899) (lf 6510321755) (lf 3260675) (lf 136354475212896))) (node (node (lf 7674638256168252850312) (lf 55531042086981) (lf 1062977070778040516) (lf 3244369)) (node (lf 88521357615255) (lf 5436465223) (lf 9298240007368015970476) (lf 3441021)) (node (lf 7315234853) (lf 119311307415701) (lf 136904768684216) (lf 126455917625396)) (node (lf 846777897163571364) (lf 139103053766869) (lf 3375385) (lf 16644923512))))) (node (node (node (node (node (lf 548871) (lf 138555109113976) (lf 548871) (lf 548871)) (lf 12416606359) (lf 1135030266232520908) (lf 3522841)) (node (lf 10403094675) (lf 125907840311429) (lf 1892455) (lf 3473749)) (node (lf 8191210140077751713934) (lf 5302181903) (lf 62129856897071) (lf 3383707)) (node (lf 12684992677) (lf 990910679573102740) (lf 1007707) (lf 138550545711156))) (node (node (lf 4630683653) (lf 16845873339) (lf 6375989279) (lf 3457321)) (node (lf 5704687637) (lf 127007486173319) (lf 1044962122311188646) (lf 3539297)) (node (lf 3020201989) (lf 7583965263) (lf 1657386792527724592) (lf 10603487262)) (node (lf 16040583343) (lf 972895731106496662) (lf 139105067180221) (lf 16107724912))) (node (node (lf 4765048839) (lf 516143) (lf 193520556818512) (lf 3408193)) (node (lf 10671546503) (lf 1695949) (lf 1941739) (lf 3211631)) (node (lf 6912532487) (lf 1080987069898670284) (lf 1007699) (lf 12080930868)) (node (lf 132503030833297) (lf 14967087323) (lf 141304224751841) (lf 126458199326806))) (node (node (lf 87420906365063) (lf 1614019) (lf 8634112179769926238370) (lf 3457353)) (node (lf 102265185853586) (lf 7315628109) (lf 139104396091621) (lf 3408249)) (node (lf 1532077) (lf 51132995510293) (lf 3080313) (lf 16107462768)) (node (lf 169328347856932) (lf 68725987057749) (lf 3416479) (lf 131956697071716)))) (node (node (node (lf 1204357) (lf 12819259559) (lf 6510338139) (lf 3359007)) (node (lf 14161240211) (lf 1026937276495052932) (lf 1612345298024710182) (lf 3424599)) (node (lf 15033704592) (lf 14027448519) (lf 7449927727) (lf 3506559)) (node (lf 15906349229) (lf 1540282755446358038) (lf 16846119099) (lf 14362894422))) (node (node (lf 11074084997) (lf 16845856923) (lf 123710025162959) (lf 3244331)) (node (lf 117110136283269) (lf 5436399685) (lf 136904835916005) (lf 3457381)) (node (lf 6778298373) (lf 5436448785) (lf 132507057856721) (lf 13087522846)) (node (lf 401455) (lf 136903762043093) (lf 139104127525053) (lf 16913031292))) (node (node (lf 11208351879) (lf 105015844126878) (lf 123709890961569) (lf 3522881)) (node (lf 963857191810515078) (lf 1695939) (lf 1941613) (lf 3342703)) (node (lf 15503515783) (lf 6107603027) (lf 679987) (lf 14227767331)) (node (lf 131953275011216) (lf 16846151899) (lf 141304157569248) (lf 136353804124246))) (node (node (lf 113811198713999) (lf 1613893) (lf 1603340847750594628) (lf 3195211)) (node (lf 156132396138508) (lf 14832738501) (lf 139104396091565) (lf 3506553)) (node (lf 1925295) (lf 1531274456545656852) (lf 141303956185305) (lf 16912769148)) (node (lf 169328347742228) (lf 8389402717) (lf 3547567) (lf 15772467302)))) (node (node (node (lf 1335431) (lf 104465954029718) (lf 6510338127) (lf 3326245)) (node (lf 3556941843) (lf 6912925767) (lf 131407277777063) (lf 3211615)) (node (lf 417827) (lf 14966972615) (lf 132507191861423) (lf 13087408144)) (node (lf 7449485359) (lf 119311441748119) (lf 208915598884972) (lf 15302418532))) (node (node (lf 13221601413) (lf 103916332548268) (lf 122609976598687) (lf 3375413)) (node (lf 2080563219) (lf 22012362822) (lf 136355080093924) (lf 3408231)) (node (lf 125906229502117) (lf 101553901350691461298487312) (lf 132506789224625) (lf 125354929586206)) (node (lf 7583703085) (lf 136354006221012) (lf 1139548160517701820) (lf 126458065109076))) (node (node (lf 13356032135) (lf 21475344432) (lf 9445746397716005191888) (lf 3293509)) (node (lf 18790662164) (lf 1925339) (lf 68727060930637) (lf 3457393)) (node (lf 162730942447652) (lf 14430150867) (lf 2056371) (lf 15033720928)) (node (lf 11289668610479358230546) (lf 1810525) (lf 3195139) (lf 15033262176))) (node (node (lf 7674566190327676371080) (lf 6778691653) (lf 130307766132933) (lf 3359055)) (node (lf 52231030431767) (lf 14832738445) (lf 130307497500845) (lf 3375485)) (node (lf 1417261) (lf 121510330785989) (lf 140754200363224) (lf 117659824472116)) (node (lf 103916265447573) (lf 8389369933) (lf 3277079) (lf 16107044971)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 52232909938719) (lf 3326247)) (node (lf 434197) (lf 56630687883271) (lf 127008828350631) (lf 3440993)) (node (lf 1466531) (lf 14966972559) (lf 1974385) (lf 9664552976)) (node (lf 16040468655) (lf 122609976631495) (lf 141304224768237) (lf 1925187))) (node (node (lf 1105927) (lf 1564735) (lf 1585320401457348688) (lf 3506485)) (node (lf 5838659591) (lf 876621) (lf 893035) (lf 3539303)) (node (lf 1026919682631049378) (lf 132506252353741) (lf 9445818464107209818288) (lf 131951999451166)) (node (lf 925745) (lf 6376104027) (lf 210014909087806) (lf 136353669906516))) (node (node (lf 5167521805) (lf 565315) (lf 9445746396616225063072) (lf 3342663)) (node (lf 6107160603) (lf 6241787981) (lf 68726792429613) (lf 3359091)) (node (lf 385069) (lf 14430134419) (lf 137454121795762) (lf 1925155)) (node (lf 1532083) (lf 68725718605909) (lf 3293443) (lf 138553498501216))) (node (node (lf 7674638256168252833928) (lf 55531042021381) (lf 1062977070778040484) (lf 3293521)) (node (lf 122606352326799) (lf 6376005711) (lf 9298226494919463764140) (lf 3473789)) (node (lf 11879686309) (lf 990910679573217476) (lf 2056315) (lf 12080472116)) (node (lf 846777897163571348) (lf 123709890928845) (lf 3408153) (lf 16912449643))))) (node (node (node (node (lf 548883) (lf 12819308711) (lf 1135028616763703500) (lf 3293467)) (node (lf 14161191059) (lf 125908377182341) (lf 61029808136231) (lf 3490133)) (node (lf 123705863954577) (lf 7449862223) (lf 7584211023) (lf 3408255)) (node (lf 11611185293) (lf 1761367) (lf 1007675) (lf 14227767363))) (node (node (lf 4630814725) (lf 12819325107) (lf 105784551419033653416149022) (lf 3506473)) (node (lf 3556941829) (lf 127008023044231) (lf 1071984270166769830) (lf 3375461)) (node (lf 6778363941) (lf 62128917192783) (lf 141303419363565) (lf 10940039198)) (node (lf 16040452239) (lf 999917878962077846) (lf 139105067049149) (lf 16643981379))) (node (node (lf 10134560903) (lf 516127) (lf 193520556802128) (lf 3440961)) (node (lf 118208171532423) (lf 1679555) (lf 1958123) (lf 3244399)) (node (lf 10847144907794593103878) (lf 1080978823360118928) (lf 1007667) (lf 548899)) (node (lf 97318457409680) (lf 14832853203) (lf 141304224686305) (lf 14362173526))) (node (node (lf 96216999387271) (lf 1630403) (lf 1876069) (lf 3490121)) (node (lf 119859250970779) (lf 14027432133) (lf 132507057823949) (lf 3424633)) (node (lf 1925293) (lf 1531274456545771588) (lf 3080313) (lf 16643981347)) (node (lf 169328347856916) (lf 6510321749) (lf 3449251) (lf 136354743648356)))) (node (node (node (lf 1335429) (lf 104465954128038) (lf 53332690034719) (lf 3178789)) (node (lf 7748434236364146507923) (lf 1630279) (lf 1612349146650951718) (lf 3473751)) (node (lf 1335331) (lf 14966989007) (lf 110620845065368920025317422) (lf 3539327)) (node (lf 1433647) (lf 1540278906820018198) (lf 1135045110511911098) (lf 15033172035))) (node (node (lf 13221568645) (lf 9224227824150620029082) (lf 123710025162911) (lf 3309867)) (node (lf 98966046916740) (lf 180325276237892) (lf 136905372803303) (lf 3506533)) (node (lf 55528894341157) (lf 7584096337) (lf 132507057856689) (lf 116558836432926)) (node (lf 7583703087) (lf 136904298930391) (lf 1153060609606910172) (lf 117661971955796))) (node (node (lf 13355835527) (lf 21475344432) (lf 141302345474257) (lf 3547567)) (node (lf 18790662164) (lf 1794255) (lf 68727060930661) (lf 3375473)) (node (lf 1035923583015338118) (lf 5704933395) (lf 1666398938913718322) (lf 14228414548)) (node (lf 1466419) (lf 14698569883) (lf 141303889133792) (lf 138552827412566))) (node (node (lf 927837191354310790) (lf 5704884293) (lf 1603340847750594596) (lf 3244363)) (node (lf 156136825372692) (lf 15906480325) (lf 132507057627309) (lf 3539321)) (node (lf 1532067) (lf 121510599237843) (lf 141303956185273) (lf 12080144436)) (node (lf 101716973740181) (lf 68725718556749) (lf 3383707) (lf 131956831289446)))) (node (node (node (lf 1597575) (lf 104465551376534) (lf 53332689936415) (lf 3211559)) (node (lf 5704425491) (lf 5839052807) (lf 128108608413863) (lf 3318163)) (node (lf 811043) (lf 16040714439) (lf 131407143362735) (lf 116557896908816)) (node (lf 7449468967) (lf 122610110881991) (lf 208915598884956) (lf 15435874371))) (node (node (lf 11074183301) (lf 138551150198964) (lf 1008928926708908190) (lf 3391797)) (node (lf 5838659603) (lf 22012362820) (lf 136355549880550) (lf 3424615)) (node (lf 125905692565637) (lf 132506252353743) (lf 9445818464107210014928) (lf 126454441230366)) (node (lf 3288702993) (lf 136354476007638) (lf 1153060608667254972) (lf 14227955796))) (node (node (lf 7305658333200028598407) (lf 21475344432) (lf 9445746397716005191840) (lf 3342661)) (node (lf 2293782) (lf 1053962173398220994) (lf 68727060930605) (lf 3482023)) (node (lf 19864535076) (lf 14698586323) (lf 1859795) (lf 15301640227)) (node (lf 1482931) (lf 53332555817045) (lf 3227907) (lf 15772418144))) (node (node (lf 7674638247921714299016) (lf 5704818693) (lf 130307766132901) (lf 3178833)) (node (lf 10551960982613777399830) (lf 8707854109071898083468) (lf 139104127393965) (lf 3391869)) (node (lf 3288703013) (lf 121510599237829) (lf 140754200363192) (lf 123157382692916)) (node (lf 101716973625493) (lf 123709890978005) (lf 3293463) (lf 16108052592)))) (node (node (node (lf 1089541) (lf 4228341811) (lf 6376087583) (lf 3375401)) (node (lf 696341) (lf 98531217821735768159698950) (lf 131407143297191) (lf 3473761)) (node (lf 1859747) (lf 16040714383) (lf 1657386792662171728) (lf 15771762704)) (node (lf 12819226791) (lf 122609976533143) (lf 141304224768221) (lf 1597547))) (node (node (lf 1543626759) (lf 4228341791) (lf 1585320401457348688) (lf 3522869)) (node (lf 10256777031044682629126) (lf 876623) (lf 909419) (lf 3178861)) (node (lf 1026915284114751620) (lf 123709085556881) (lf 9445818464106941382832) (lf 136350046027806)) (node (lf 7583703057) (lf 6241869907) (lf 210014908956734) (lf 138552693194836))) (node (node (lf 112709673787525) (lf 581699) (lf 1859683) (lf 3375433)) (node (lf 10404369013426501148690) (lf 7315529805) (lf 110016382146554406048989228) (lf 3391859)) (node (lf 10994736881380318609442) (lf 14698569875) (lf 2039929) (lf 1335403)) (node (lf 1466515) (lf 6241869909) (lf 3318163) (lf 126459138850916))) (node (node (lf 1543675923) (lf 97926681115943859833552900) (lf 1044961022799544484) (lf 3375445)) (node (lf 8191210140627843104918) (lf 7449747535) (lf 1957999) (lf 3506557)) (node (lf 12685025453) (lf 990910679573217428) (lf 1024123) (lf 15772057652)) (node (lf 828761849185206420) (lf 139103322218709) (lf 3424537) (lf 16913358972))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819308695) (lf 1826911) (lf 3391773)) (node (lf 10403111059) (lf 954875284410613892) (lf 1612349146651181126) (lf 3539285)) (node (lf 10805821584) (lf 7449731087) (lf 7584210991) (lf 3441023)) (node (lf 15906218149) (lf 52232641372183) (lf 16980599003) (lf 14228676692))) (node (node (lf 9463472261) (lf 16845889723) (lf 123710025195735) (lf 3522857)) (node (lf 5704687637) (lf 963883583311200390) (lf 1071983720075411622) (lf 3391845)) (node (lf 3557072901) (lf 6510223437) (lf 132507192107217) (lf 98966650126366)) (node (lf 8781505959783715618958) (lf 999917328870719638) (lf 141304224653533) (lf 16644595832))) (node (node (lf 11208302727) (lf 12819325087) (lf 123710025212121) (lf 3473729)) (node (lf 14429708439) (lf 1794253) (lf 1925347) (lf 3285391)) (node (lf 11745419399) (lf 1728595) (lf 811091) (lf 1335363)) (node (lf 131953275027628) (lf 16846135515) (lf 141303956250849) (lf 15772336214))) (node (node (lf 96217938927759) (lf 1728707) (lf 55531981545509) (lf 3539273)) (node (lf 119859250946194) (lf 14832771277) (lf 132507057823917) (lf 3449251)) (node (lf 1433763) (lf 1531274456545771540) (lf 3080313) (lf 16644333688)) (node (lf 1387137825643986964) (lf 68725987057741) (lf 3482023) (lf 138553766936676)))) (node (node (node (lf 1597573) (lf 104465954128022) (lf 6510338135) (lf 3227941)) (node (lf 1220629) (lf 5839118407) (lf 13208364209366475784230) (lf 3490135)) (node (lf 303139) (lf 16040730831) (lf 132507192058063) (lf 10939924496)) (node (lf 3288719399) (lf 1540282755446259734) (lf 2072701) (lf 15033983072))) (node (node (lf 10000375941) (lf 139100906021045) (lf 123710025097375) (lf 3326251)) (node (lf 116558232961156) (lf 180325276237892) (lf 136905372803301) (lf 3539301)) (node (lf 55528894275589) (lf 6510223377) (lf 141303419347121) (lf 117658348077086)) (node (lf 7583703087) (lf 136904298930389) (lf 1153060609606910140) (lf 123159530176596))) (node (node (lf 11208417415) (lf 21475344432) (lf 123709890896033) (lf 3178821)) (node (lf 18790662164) (lf 1925327) (lf 62129722662989) (lf 3408241)) (node (lf 3288653861) (lf 6107619411) (lf 2056419) (lf 14362001443)) (node (lf 3959857203) (lf 16846119067) (lf 3162371) (lf 125359358771296))) (node (node (lf 1187857) (lf 6778626117) (lf 1603336999258325028) (lf 3293515)) (node (lf 156136825323532) (lf 13758931085) (lf 139104127590605) (lf 3187075)) (node (lf 1925307) (lf 119311307530437) (lf 141303956054201) (lf 13087703092)) (node (lf 103915996995749) (lf 6241820749) (lf 3522833) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 16711622837) (lf 6510338079) (lf 3227943)) (node (lf 3556941843) (lf 6912794631) (lf 131407143526599) (lf 3375457)) (node (lf 1351843) (lf 13893165199) (lf 1080995317913600174) (lf 117657408552976)) (node (lf 7449600047) (lf 122610110881943) (lf 1711436586065690716) (lf 15436636262))) (node (node (lf 13221666949) (lf 138551150198956) (lf 1843297) (lf 3424565)) (node (lf 2080563207) (lf 630851) (lf 136355549880548) (lf 3457383)) (node (lf 125906229436549) (lf 123709085573265) (lf 9445818464107210014896) (lf 10604077086)) (node (lf 7583703085) (lf 136354476007636) (lf 7449862207) (lf 15772319828))) (node (node (lf 9195012228) (lf 2621488) (lf 9445746397716005126304) (lf 3227975)) (node (lf 2293780) (lf 1679437) (lf 62129722466349) (lf 3506545)) (node (lf 19864616998) (lf 14295916691) (lf 1859763) (lf 15302156388)) (node (lf 12550840499) (lf 68725987057755) (lf 3252619) (lf 131956428636256))) (node (node (lf 7674638256168252850316) (lf 6778560517) (lf 128108474179749) (lf 3211601)) (node (lf 10551960982613777399822) (lf 1695823) (lf 8855504637150434525356) (lf 3416479)) (node (lf 7315267629) (lf 121510599237781) (lf 140754200232120) (lf 125356405981236)) (node (lf 103915996881045) (lf 139103322218715) (lf 3326231) (lf 16643981419)))) (node (node (node (lf 2483134469) (lf 12819341499) (lf 6376054863) (lf 3408169)) (node (lf 3556941829) (lf 127008023109831) (lf 1071984270166999238) (lf 3490145)) (node (lf 1351717) (lf 1712209) (lf 1657386792662171696) (lf 131951059927056)) (node (lf 11745419407) (lf 999917878962176198) (lf 141304224768189) (lf 1925315))) (node (node (lf 2617434119) (lf 516155) (lf 193520556818524) (lf 3350935)) (node (lf 10671546515) (lf 876635) (lf 876643) (lf 3309933)) (node (lf 1368103) (lf 132505178579089) (lf 9445818463007429755056) (lf 138549069316126)) (node (lf 7583703057) (lf 8255152219) (lf 210014103650366) (lf 123159664394326))) (node (node (lf 112711552868493) (lf 680003) (lf 6913040483) (lf 3408201)) (node (lf 102815008776339) (lf 6241755205) (lf 110016824881924623630434348) (lf 3252619)) (node (lf 1433773) (lf 8043744303020015894674) (lf 3080313) (lf 1925283)) (node (lf 1482805) (lf 8389369947) (lf 3326211) (lf 15301697636))) (node (node (lf 5570224147) (lf 125908377247941) (lf 1062975421309026468) (lf 3391829)) (node (lf 8191210140627843104910) (lf 6375989319) (lf 7584211047) (lf 3539325)) (node (lf 11879686285) (lf 972894631594852500) (lf 8389615707) (lf 131953475846196)) (node (lf 846776247694688404) (lf 139103322218701) (lf 3473689) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6a402c2930711 0x20262fe88078dce 0x754107480b887e 0x203e2be85bc901b) (w 0xd92408c3490715 0x16f2409c5910a86 0x1bdc35348158a86 0x17b4344838e902f)) (q (w 0x104440cc0d50bf2 0x2076208838e9037 0x1a2240fc0a303c9 0x208e32e88218e06) (w 0x1a64412c6f70de9 0x10fc414c591104f 0x20b626c83e71057 0x16ea417c5570941))) (q (q (w 0xdc144483189fe 0x16b41bd837d09c6 0x38a419c3550b0e 0x20842fc48358106) (w 0xb5241cc38b106f 0xdf241dc42f0852 0xd9a41ec5ad0aa2 0x1c0c380483f8692)) (q (w 0x16542de86f31083 0x332421c57d0842 0x20943674845813a 0x152c04d81e4908f) (w 0x7740ed80e69093 0x207605c881c9097 0x21362f687010b7d 0x1dfc3c184e30eed)))) (q (q (q (w 0x214622f8486909f 0x1b82303c6f70c0d 0x214e2b187010e06 0x2136126884d0c81) (w 0x21562f286e50ac9 0x1bdc32148578d36 0x216e378866a90b3 0x217638087030d2d)) (q (w 0x1b6c2a6485f8886 0x1c042de46db8bda 0x218e32088618bda 0x1a32432c6e70c6d) (w 0x11ba433c6b70daa 0x1bdc33f48698a8e 0x1a7a436c69910d7 0x21c6324886f8d42))) (q (q (w 0x216431a48738886 0x21de2be85b890eb 0x79a43cc6e70d01 0x21ee34285e90c76) (w 0x16e243ec42d0741 0x22061c4887f8a86 0x1112441c5e90e15 0x221633f85e30d32)) (q (w 0x16ea443c85f0b79 0x190c12b48898afa 0x223638186409117 0x95442ac8550c89) (w 0x22463208254911f 0x16ec449c7010bda 0x225e38186f2912b 0x934322886503d5))))) (q (q (q (q (w 0x226e20784409133 0x1b3244ec23b04a9 0x16d244fc6b10e06 0x17742fa48a189c6) (w 0x18262f486088beb 0x19ba451c8570885 0x574160862d0d2a 0x2a40ec81fa914b)) (q (w 0x22a6054801a914f 0xc0e18183071101 0xc1e0ae85e10c5d 0x18be31a86f70dc5) (w 0x11ba440c35306f9 0x21cc12a48ab8a92 0x22b627f85be90e7 0x18d22fbc5e10bed))) (q (q (w 0x1e9c00d48af8dee 0x13a42da47a78ece 0x1a14350863a9163 0x21ee43d83689167) (w 0x22d635586d50d05 0x1c0245bc46f06d2 0x224c407488d911a 0x22ee43a82569173)) (q (w 0x1a12442c88506d5 0x1b9c37248bd8d42 0x1ac2460c645117f 0x231635288c38e06) (w 0x14d2463c5830b79 0x156410848c989c6 0x23362a285bc9197 0x114a467c58707a1)))) (q (q (q (w 0x152c1b448d187fe 0x2356316815c91a7 0x1b4c2b085e70dd1 0xf0c17582d491af) (w 0x116422d831311b3 0x2376449883091b7 0x1cae392872b0035 0x237e08c811b0421)) (q (w 0x794432c8650df1 0x238604d83eb0b2a 0x1652471c6e70df1 0x239e0f588e590ca) (w 0x7aa454c0ab1151 0x22ee09481bb1176 0x1652474c3eb0b29 0x15f42ca48eb8df2))) (q (q (w 0x23be2be859291db 0x23641be48f18996 0x11ec3d848d986fe 0x23d62ce855a91e7) (w 0x23de2f68701101d 0x94442cc8590de9 0x23ee37b861e91f3 0x1b9c32248fd8c6a)) (q (w 0x240612b88ff8c42 0xdf2481c2450e59 0x156a482c55b0b3a 0x23940f149078b16) (w 0xe22472c57d07d6 0x17b43448909881e 0x24362a581e49217 0xe8401b80810035)))))) (q (q (q (q (q (w 0xf1c1e5837b06fa 0x216c361490f86a6 0x244e28689118582 0x1b9c34549158486) (w 0xe2448bc7070d17 0x246e12282549233 0x1a6c48ec6e70cc1 0x248622182b3123f)) (q (w 0x18ac491c6df0ba9 0x61c27c4925800e 0x5c2493c47908fa 0x152c0f349298462) (w 0x178c34486350712 0x54c30e861f0bda 0x1b9c310492b8252 0x24be1e98380925b))) (q (q (w 0x7ec494c22f1251 0x1c491866c9263 0x212c08149238582 0x89c2c6484b841e) (w 0x24ce0ee855b041e 0x10ea49ac22b0b19 0x134c1f388299052 0x209c2ca49378a86)) (q (w 0x249a49cc445104f 0x1504236493b850a 0x24fe0ea81fc927b 0x197a485c90b0cf9) (w 0x11ea4a0c67f0dee 0x4a4237494389de 0x251e42e85bc928b 0x221e1228417110d)))) (q (q (q (w 0x2322efc5e10bbd 0x151c23541d983b2 0x19fc35383650bc3 0x60c0b846a78bc6) (w 0x20340fe81fb048e 0x76c2ad494983aa 0x253609a847c9297 0x1a3a4a7c8210de5)) (q (w 0x103c21f49518d42 0x2556094815292a7 0x10fa4abc1db02e1 0xe2434485ed0d2e) (w 0x256e1f1834912b3 0x156a4aec57d0b21 0x21c4128495f8b0e 0x23e42ca4961887e))) (q (q (w 0x21d643a825092c7 0xcb4222496583ca 0xc2c27682d492cf 0x25a6132853d0a6e) (w 0x1f22413c827087d 0x14d24b5c73b103a 0x15ca4b6c53d0302 0x21642c9496f8756)) (q (w 0x132c4b9c25712e3 0x14f429a81a912eb 0x6ec480815692ef 0x15f409f89770f92) (w 0x14c13282a70616 0x24824bbc495093a 0x13542c94979865a 0x40a391c72302ba))))) (q (q (q (q (w 0x17743168723062e 0xb042c6866f0456 0x8fc12184bd0ab6 0x97c1a3834f126e) (w 0x1bd41c4880f0b72 0x17b42f186890e02 0xbdc18986970d32 0x221c22182cd059e)) (q (w 0xa34132832d054e 0x1776207857d0b1e 0x10fa316c0b91035 0x206e34b872387d6) (w 0xd1c49ac9350ab5 0x206c2f686890712 0xb3416783130206 0x163c1468265054e))) (q (q (w 0x24de31687269037 0x14d42f6868912d5 0x25cc12b84cb0c82 0x14f4316873a92d7) (w 0x206a4b5c96b0352 0xa9c185896b062e 0x81410482010bba 0xa34132857d081e)) (q (w 0x12744bb849b00a6 0x20942fd45dd892a 0x25ae35086649037 0x25ee15989778c4a) (w 0x25f60dd832d02ae 0x78c08f812911e5 0x132c32185e30c6a 0x180a4bfc97304ae)))) (q (q (q (w 0x260606b86038bd6 0x164c04d89838dfe 0x15f429b89858996 0x35c0f08150930f) (w 0x19142f285fd0c42 0x23844c381a904ae 0x25f43dc82170ee2 0x127424a813f051a)) (q (w 0x12542ee896f0afa 0x1776266897283c3 0x2c406a48e18376 0x26261968522930f) (w 0x15d24bdc97b02a9 0xdaa0f0c1e1092a 0x9cc1b2498b84e6 0x262e04e898a931b))) (q (q (w 0xdac43cc8790df1 0x11f4265826b0b22 0x150c1b3498f88f6 0x17a437c86850b2a) (w 0x18de31b863b0bca 0x1a162eb85d5000d 0x152c2f2868106cd 0x18dc2ca81e50df2)) (q (w 0x264e2fd80d69323 0x242e1a4890b06cd 0x55447dc8fb0cfd 0x5c24cac27306d6) (w 0xba427382d50b16 0x5524cbc53d0a6e 0x15f44c84999827e 0x7844cdc0a307c6))))))) (q (q (q (q (q (q (w 0x202e40580d6933b 0x5424cfc3cf0119 0x265c2f381a90c46 0x25f406b877f0bfe) (w 0x80410b855b0efa 0xec41c8829f0292 0xa3413285730aea 0x125409f8119086e)) (q (w 0x7841b0849b093a 0x26543bb4997933a 0x250415849a1842e 0x26964be87e29347) (w 0x4fc4cb89a10ae9 0x26740f083e3092a 0xf8c2be898e932f 0x268613982b0931f))) (q (q (w 0x264a4d3c2170eed 0xdac4d4c67f0bc6 0x15d44d382731357 0x12544cb811f131e) (w 0x26740f083e30936 0x265e18f853c931f 0x7860f0809d131d 0x25624c7c46902a9)) (q (w 0x105c397499d881e 0xb9414349a7881e 0x26b623d85390072 0xb544d7c359120d) (w 0x130c27384e502e2 0x26b64d684789363 0x4640a482011362 0xe409c49b386c2)))) (q (q (q (w 0x11ec23c821702f6 0x172c08c89b30a5e 0x23aa4d9c4370b1e 0xd94475c6810bca) (w 0x26de1398776936b 0x10fa4dcc0a31321 0xe842f284070d36 0x26d415883470cc2)) (q (w 0x26e414689b70412 0xc1c36549b587c6 0xc7c26585389377 0x26fe2228591137b) (w 0x178c2f286990df2 0x1a061f1867f0d02 0x9944d982171369 0x15f424d849d092a))) (q (q (w 0x26ce0f0856f053e 0x16524dac2e10b21 0x190c4e0c5e30dea 0x270e1f1857d04aa) (w 0x26fa4e2c31f0a71 0x178c2f486f50d3e 0x9441f186430c92 0x163c2e589c30352)) (q (w 0x83a34fc57d086e 0x255e08c814912ae 0x139c2bc84c30732 0x9ac24d849508f2) (w 0x20341cc8578937f 0x1a7c11d89bf136e 0x15f424e84951372 0x10dc2c785cb07c6))))) (q (q (q (q (w 0x255c10589b08d3f 0x130c27381190292 0xb1c1648932937f 0x11ec01c801b050e) (w 0xe44499c9bf08f2 0x46413285790732 0xa7c24d849500a6 0x10dc2c785cb06c2)) (q (w 0x271e01c828a9387 0x1a6c2f286610559 0x14e418f89c9888a 0x89c0b849cb87c6) (w 0x7542ad880d0992 0x7e24e6c17b0276 0x23ac1b549cf83aa 0x201c31049d187c6))) (q (q (w 0xcbc0ab8807888a 0x273c4e880a30e22 0x6a41f181c302fa 0x76c113855a93a3) (w 0x52408c817112ae 0x26e40ea877c93a7 0x27444e984c90ab6 0xe641c889cb139a)) (q (w 0x125409f8119051a 0x5241f1849b093a 0x189e2f586269397 0x15f424a89cb0af1) (w 0x1a7c21b858f0b96 0x89c12549cb9386 0x75440689490ab6 0x4642bc83990292)))) (q (q (q (w 0x1dda4e6c49b092a 0x23c35489cd08d6 0xdac2f283470a8e 0x164434086f906ca) (w 0x272c26184cb0a5e 0x26cc34f89c31372 0x127424a84370b96 0xf8c2be81e10b1e)) (q (w 0x179434d84448a5f 0x1a7e15986818cc2 0x18f24d9c32d0565 0x24940ae45eb8bd6) (w 0x249604e80d68c7b 0x54249fc217127d 0x1c7c0dc832f100e 0x25f43bf480792fa))) (q (q (w 0x47c135847c9387 0x151431b81e49397 0x57231bc9b90146 0x21e41b349b98c56) (w 0x150c2c849cd8b22 0x19f437989d186ce 0x275e2a0846a93ab 0x1662336c66d0581)) (q (w 0x150c2ca49d990b2 0x178c33f86f506ca 0x1b4e36a86d293b7 0x9cc4e449dd8d3a) (w 0x9cc15649c9865a 0x5c42c4894a93bf 0x46429e896d0332 0x18d437b85fa93c3)))))) (q (q (q (q (q (w 0x7c40c1813893c7 0xe414382eb0b6a 0x1d440349e588f2 0x16d429b83d305ce) (w 0x279e40b865e900f 0x9cc15889e988e2 0x201c26584e90fc6 0x47c09e802b0062)) (q (w 0x13bc4f2480792fa 0x67c0cc880693cb 0x46427a85a302e2 0x201e2c484c9027e) (w 0x26944cac09d1329 0xa341e982e70a6a 0x7c40c1813a93d7 0x201c4f585b50277))) (q (q (w 0x161c26482d513ca 0xa3413282010ab6 0x47c1b0813f0232 0x12542b983910aea) (w 0x201e14f849b093a 0x179433089df1349 0x5524f2c4430d36 0x27ae15886670c4e)) (q (w 0x271c17a831f13c9 0x271e1b0828d04ca 0x18d433f88d303cd 0x28c06b85fb0bc6) (w 0x11e413589c39386 0xe840c28407138e 0x52410b820902e2 0x47c24d84950232)))) (q (q (q (w 0xa7c16a828d027e 0x25ac15649c784ca 0x161c2c489c693cb 0x126c2ad84c90b3a) (w 0x201c2e082010ade 0x27b604e8366938f 0x54c30f86f70cfe 0x1f8a33fc3d30376)) (q (w 0x16cc1e9867f132a 0x6c01c84790276 0x271c1a3855106b6 0x1254029811904ca) (w 0x47c40385c10936 0x205c30f413b827e 0x9cc0aa84710cff 0x27a44ef49958fc6))) (q (q (w 0x26544d2832d04e6 0x156c1ac82d509de 0x4ec26184cb0b36 0x4fc14682650402) (w 0x170408f829f0936 0x9ac23c413b900e 0x271e01a81fa932b 0x4fc4efc28d12f9)) (q (w 0x27be0c181fa93d3 0x27ae4d2827313d5 0x26524f8c13513a5 0x27ac09c89c3030e) (w 0x4cc4e94995823e 0x1fd44f589f1132a 0x4fc08c828d13d2 0x201c2e0811f0936))))) (q (q (q (q (w 0x4ec2bc83910732 0x28c0f3413b892a 0x7e42cf855a900f 0x265636a86628b3f) (w 0x89408149c38bfe 0x8962c4855b0452 0xda24f8c9c301ad 0x85c4e749f39282)) (q (w 0x27de322825493eb 0x20324fcc9f11365 0x13c423d49fb842e 0x27fe1f2843e93fb) (w 0xb9c4b4817d0b69 0x27aa27ac4f513c2 0x1dfc4b4c9a50252 0xb540b8894309ea))) (q (q (w 0x156c26485870b12 0x9942b782170402 0x280609f8119051a 0x4a43bf81d50b3d) (w 0x274c4fe89a513d6 0x28042ba85c10fea 0x125409f828d0742 0x52414f849b093a)) (q (w 0xb544a189688b3f 0x170410b87f50efe 0xd641c885730af2 0x25a24a1c28d04ca) (w 0x1dfc2ad859b08f6 0x15e42e082170402 0x167a4b4c13f0ae6 0x250c4b483950732)))) (q (q (q (w 0x126c24a813f051a 0x4ee09d89e9053e 0xda41cac86b0bf5 0x17442e780068b3f) (w 0x17461f2836a8b9f 0x11e24a1c28d0561 0x9ac13987e71362 0x17fc2f386631286)) (q (w 0x8043c180a301ae 0x250e08c8265042e 0x1e0a499c1191265 0x23c051811f127e) (w 0x17fc31280d702aa 0x198c33285e70bd2 0x24cc3f382730562 0x250c2bc83990722))) (q (q (w 0x4fc14682650292 0xd8424d849500a6 0x4ec4be8801053e 0x4ee09f828d0a5e) (w 0x242a297c3e506cd 0x17a604e83e5051a 0x188a331c13b0f9a 0x24ce2ff890b8daa)) (q (w 0x16e24a1c8370719 0x1f9a347c68f1106 0x220e08f812908fa 0x256a4b4c3491211) (w 0x2c41c7495b881e 0x256e146895a93a7 0x27ea403c5eb100d 0x3424f5c0b10476)))))))) (q (q (q (q (q (q (q (w 0x28061b38395872a 0x10dc10b83b10af1 0x266c3b98361092a 0x198e09d866312b6) (w 0x256e2f186f511d9 0x1914501c6e70bf9 0x954503c0d1140b 0x282e04780d09413)) (q (w 0x17a4506c9e90f91 0x17a633185c10276 0x17a4331c3b10ae5 0x10dc1b0813b092a) (w 0x17a613282a68277 0x14f4507c97d0f91 0x2846146830b053e 0x884509c18b0465))) (q (q (w 0x156c1b685b10b5a 0x143411f89ba942b 0x26ee2dc85bd032e 0x17e450bc09b01ad) (w 0x26ec38085ed1433 0x15ec2c4817102e6 0x18b439d8103142a 0x1fcc3b0877f081e)) (q (w 0xc5c18583130a7a 0xec415382cf05ee 0x10dc241828d04ca 0x85c1c285730936) (w 0x52410282010412 0x12542ba80530232 0x278c0f34a1b893a 0x27a450d4a1d81ae)))) (q (q (q (w 0x103c04d892a9437 0x5ec4fe89a51257 0x26960d481c70efe 0x24dc316892b0e65) (w 0x24de04d88989257 0x154450a81031255 0x269429a89e109c6 0x8141008209027e)) (q (w 0x190412b492b8352 0x24aa4d2c6890bda 0xb3c18b830b0626 0xa3413283b1054e) (w 0x126c0298385086e 0x15d40a482170ae6 0x27a450d849d092a 0x18d442483889257))) (q (q (w 0x286e2f685e30d12 0x162416a84f502e1 0x25f42ad87b90b0e 0x1edc1d8829f0722) (w 0x4fc21b828d04ca 0x80424d849d092a 0x91449b43918232 0x1f0408181290e5e)) (q (w 0x14d42a884e3142a 0x25f40d487c913c2 0xc5c18583131422 0xeac2f487c70ee6) (w 0x82410282010722 0xa340a4892b042e 0x126c24e8053027e 0x12542ba85730276))))) (q (q (q (q (w 0x13d6094897a8723 0x24241c789eb1029 0x24ae20786890e02 0xe442e089e90f71) (w 0x105c39649378276 0x23c1e9837c92f7 0x27ae1a983a093c3 0x12542bc8209141a)) (q (w 0x28341d58a0e941b 0x4fc1468407081e 0x21244844a118b82 0x17b42f186890c6a) (w 0x242441b80d4942b 0x156c4ab83470162 0x5c42c481db048e 0x26ea50fc1490232))) (q (q (w 0x1a2438089090a86 0x28660b98a190bda 0x1dfc316873b143e 0x283c4f487f30ec2) (w 0xeac15382cf05ee 0x120c14682650ade 0x170424d8053027e 0x27a61c889371422)) (q (w 0x1d863b087f31431 0x242404d89810d21 0x1d840b88225068e 0x277c3bf862d0e76) (w 0xb3c17b83170626 0xa341328385054e 0x27c415842258906 0x1674047837b04d6)))) (q (q (q (w 0x283c1cd855b120a 0x4641468225141a 0x170424d8053027e 0x5241c889371422) (w 0x27a42bc82010412 0x85c2bc4225892a 0x4640ea89308737 0x12541cd856f0292)) (q (w 0x99408c80531152 0x8961c88937044a 0xa34112897d0fe9 0x8961c885c1027e) (w 0xe4634b87031255 0x3522cec28508f9 0x241612b8761940a 0x4dc27d85390352))) (q (q (w 0x172c1ab80b10036 0x88c10f855b13f6 0xb0c167830b02e2 0x7ec0c183ab054e) (w 0x75449f85750af2 0x9944548149042e 0x12540298119086e 0x13ee112849b093a)) (q (w 0x22a60c58223046d 0xfac2078391087d 0x27ec11d89628723 0x125410b85790732) (w 0xe443d687bd0afa 0x13ec3de83eb051a 0x23ca1c8c2250276 0x10dc2e544fb823e)))))) (q (q (q (q (q (w 0x4ec11287bd03c2 0x27c06b48f38a36 0x179400385fd1257 0x110c2eb869b0baa) (w 0x26ec0ae82fd0c56 0x8fc121897f0362 0x1d2c241880f0b72 0x17562be87b50f0a)) (q (w 0x110c2c981a91379 0x190434b86f304ae 0xd4405d85d48baf 0x1c041c4838f0a96) (w 0x103c2eb85ed0d12 0xa3447987b90afa 0x1dc424d849d092a 0x89409d87bd0722))) (q (q (w 0xc7c27a87b08bab 0xa341328539135a 0x175e094815489eb 0x1ec44df82011361) (w 0x187c06a80b10bae 0x164c37a85e30bf6 0x15f409f81190996 0x13ec0a845fd8292)) (q (w 0x19142f286210bae 0x17f427a81a904ae 0x4fc13289df0f72 0x1dc424d849d092a) (w 0xa7c11287bd0722 0x4ee09d85d50f5a 0x79427ac5450b29 0x13ee2f186350dea)))) (q (q (q (w 0x25e22eac9c301a9 0x25343f345e5881e 0x1a242f6861d0bae 0xd5c1b789090036) (w 0x16340b8855b068e 0x15e4425820b048e 0x4fc08c828d04ca 0x82e3e687fd00a6)) (q (w 0x23c3f382850705 0x17e430e80d70bae 0x6c34483d30bda 0xd1c1ab8909133a) (w 0x40c49a828d04ca 0x82c2b782050402 0x103c39f88190162 0xb3418b83130c5a))) (q (q (w 0x14c09f8119051a 0x52409d849b092a 0x82e11287cd0ffa 0x17b62fc8a150bf5) (w 0x14c132820b054d 0x220c13f87e68417 0x18d431181eb0bae 0x17fc16a85e30bce)) (q (w 0x156c06b890f0bf6 0xd4c2bc82010136 0x1ff4105829f0756 0x14c09f811904ca) (w 0x4ec112849b092a 0x178e1f588268417 0xe842ad84070af6 0xd4c2bc82090402))))) (q (q (q (q (w 0x4ec24d84950756 0x23c429c45e78416 0x190437982570352 0x79404783808bfb) (w 0x6a44c285388c47 0x10dc11285cb092a 0x82c2be849d0616 0xd1c311462b84ae)) (q (w 0x175c3e047018a96 0xf4c23c87011212 0x18842c985950996 0x1bdc37386350dea) (w 0x15f431586430c8a 0x172c2fe87030d12 0x126c24a828d027e 0x4ec1128437093a))) (q (q (w 0x126e105829f0616 0x9ac146865f0561 0x126e105895b0936 0x17f61ab81dd0ab5) (w 0x82e10583eb0935 0x126e1eb834f1339 0x103c310c57d104d 0x1e0c31ac3eb0c57)) (q (w 0xe44112820b0ee6 0x17b406b420b853e 0x7843c187cd0136 0x894146829f0416) (w 0x25bc15341e18722 0x2604351420b84ca 0x10fc37ac08f0bdb 0xe8420388d90e03)))) (q (q (q (w 0xa9c1d583530412 0xfac3be805304ca 0xeac2bc85e70f06 0xe441128265054e) (w 0x125409d81e10416 0x21c4222413b80a6 0x896381861c83c3 0x178a153c87503c5)) (q (w 0x8a42ad43918afa 0xcb43dc42298456 0xb0442d86928457 0x1a4e0dc82568bcf) (w 0x8da3a5c183046d 0xd7a425c15f02d2 0x58c11c485b8112 0x85c2ba4235846a))) (q (q (w 0x11f4176847a8473 0x21d64bb82b090e3 0x95a441c26b0705 0xd4c1bf48d9940e) (w 0x24c638186a491e7 0x91c05f80df0205 0x108412285bc81bf 0x24de1f88990926b)) (q (w 0x25360f3854908d9 0xfc44bcc8eb107d 0xeac2bc497f814e 0x55c49980d6930b) (w 0x1e7c42d855a9323 0x1e7e26482d3098e 0x216e1c68547090d 0x267604e83f1107d))))))) (q (q (q (q (q (q (w 0x15da4d6c081015d 0xf4c22b49b1875a 0x33e41b80ce937b 0x15f41f888eb06cd) (w 0x270e0338078937f 0xd9a4efc4ff0b71 0x36c45249e987e2 0x1b9c38340db81b2)) (q (w 0x281e1d7857693e3 0x283625685c70ae9 0x283e0af81630495 0x12ac508c4610945) (w 0x2c00480ca942b 0xe561ca83689433 0x8da50fc8e30d51 0xd44e78a21843e))) (q (q (w 0x2896215839e9447 0x271e0ea89c713e9 0x289e1ac8427073d 0x28a6060835b0745) (w 0x21a6139886906d1 0x1642515c0c10f4d 0x26fa516c46b0a82 0x8943444a2f813a)) (q (w 0x28ce135847e9463 0x7e244bc8970d61 0x28d60b181d7027a 0x84244bc897090d) (w 0x1e9a51bc05100a6 0x7ec4e78081006a 0xc5428b4a3983aa 0x279e4f382b09477)))) (q (q (q (w 0x28f6284850b1149 0x121a51fc5470915 0xac244fc51f113e 0x118425048239046) (w 0x290e1d685789483 0x147c522c6e70da1 0x1b342904a478d6a 0x133452384889493)) (q (w 0x121a523c45f09fe 0x13fc28f4a4b89fe 0x165e43c8596949b 0x1ab2354c6e70d51) (w 0x27c435a46ad8d42 0x1df441d872693e3 0x1b5435b483b8ede 0xd244db83688d6f))) (q (q (w 0x29462168458949f 0x294e19a842b08b1 0x164a112c2250d61 0x108439f46b1899a) (w 0x12541084a558f9a 0x2c41084a578746 0x1b543554a59827e 0x1b5625585788d57)) (q (w 0x7f40fd821f0e95 0x198652286608e97 0x291619882b50a46 0x296e11d80b1041d) (w 0x1b9252ec1490419 0x1b962af859511c6 0x208437048e38afa 0x29861f888e294bf))))) (q (q (q (q (w 0x27aa531c853101d 0x138c2d749eb8752 0x1ee427f87b294cb 0x29a614987c894cf) (w 0x128a344c9310d11 0x1bac2af49318092 0xacc332c6650d42 0x297e52f855e94d7)) (q (w 0x29b62c888470a45 0x128a2efc5df000d 0x842537c4610952 0x87c1254a718296) (w 0x210e122884294e7 0x83253ac13703f9 0x6741084a778342 0x213253cc1d5101a))) (q (q (w 0x29e40b84a7b89fe 0x19841594a7d8b12 0x29fe19884ff0a42 0x29ca540c45f0911) (w 0x7f2541c80d14f2 0x27cc15849ef93de 0x10841228a7a93e7 0x4fc11d821294f7)) (q (w 0x6ec0dc871e950b 0x2a1e111855a8e3f 0x192a421c3f11085 0x94e129864b8c9a) (w 0x122a544c23b0419 0x2a361498a8b88be 0x108449a89170715 0x71a547c57d122f)))) (q (q (q (w 0x25245414a9182f6 0x2a4e0ea81fb14f2 0x180254ac1b90e41 0xd244df46ad8d5a) (w 0x2405749bf813a 0x83254cc011152f 0x1b9c35a4a9b809e 0x1b9e1fe837c8d6b)) (q (w 0x127a4f4c0a713d1 0x15f44bf4a9d88c2 0x2a7e23985ac92ff 0x223a550c57d1269) (w 0x9144494aa3848a 0x153c23f48939542 0x1f9a553c5ad154b 0x10844074aa984e6))) (q (q (w 0xc40c2813c9557 0x13242c64aad822e 0x146626285188b1b 0x118a154c2650551) (w 0x99c1af446384d2 0xa1e131828686bf 0xa2a144c2630511 0x4640a6428b84c6)) (q (w 0x145e2628516829b 0x13e227bc4c309ed 0x45c09e44f98986 0x4e608b8138827b) (w 0x28ea454c5a31151 0x12ec2704a3b898a 0x137e25d84de89c3 0x51226ec4bb09b9)))))) (q (q (q (q (q (w 0x44c0e941458222 0x9f612d827c83a7 0x143214ec25d0539 0x43c098450d897a) (w 0x271e10b89c68263 0x24da46dc26311b5 0x5b451a4937814e 0x20ce1688832946b)) (q (w 0x243a181c41f0605 0x6f4522490f85a2 0x28f625e8a3c837b 0x1a4a4ca791291) (w 0x174c00345db8bb6 0x1e2ec80068ba7 0x74a0aec62902b9 0x19a416041d38c62))) (q (q (w 0x18a633582c08bb3 0xb02318c66f0581 0x19cc18442c18ce2 0x153636e854c8613) (w 0xc22305c7030c15 0x1bdc2a643098e06 0x180635086008a9b 0x17c22f7c64d0bdd)) (q (w 0x1bbc0ae45f18dde 0x176637785d882bb 0x18a22e9c6f10ba5 0x1b7c30746298de2) (w 0x185e36f86168c1f 0x195a326c6df0ca1 0x1b7c0e946518dbe 0x1e363800683a7)))) (q (q (q (w 0x194a302c6950c09 0x1a5432c46538d2a 0x196634a867a8caf 0x18c22edc6950bb5) (w 0x18fc30946318d2a 0x186e31f861a8c27 0x6a165c2cb0035 0x98c00d426784ce)) (q (w 0x18fe3ce801a84c7 0x6a12cc2590035 0x9a400d426584ca 0xb16162801a84d3) (w 0x6a168c2d10035 0x1e1c00d46698f26 0x19be3d5801a8cd7 0x6a338c7a30035))) (q (q (w 0x1e5c00d46738f16 0x1a563c7801a8cf7 0x6a350c76f0035 0x6416a401b8e26) (w 0x1b1e3a482d48033 0xb52007c00f05a9 0x1d7c3634015802a 0x118e08e846285ab)) (q (w 0x96231fc75d0c7d 0x47413442598e8e 0x19a63ab866884d3 0x19ba335c74d0cd5) (w 0x1d8c338466f8ed6 0x19ce3a886728ce3 0x1a5233dc7590cf5 0x1d0c35046958ea6))))) (q (q (q (q (w 0x6e387801a8d43 0x20ca363c9570425 0x4a44a646dd858e 0x1664265847e8dbf) (w 0x1bc642a82568ddf 0x1bde09488ab03c5 0x1c0e0e881cf0c79 0x1c3e0f581e5024e)) (q (w 0x7f44f7802b0279 0x1bde40b86f68e27 0x643d34749915e 0x1d7e3fc800f002a) (w 0x1504321881708d9 0x1dbe26688e104ae 0x62c2d847878252 0xbb42a8878b89ee))) (q (q (w 0xff441e837d0706 0x158431781e48f1f 0x158c46082508c5f 0x1de23cbc2450f27) (w 0xa54342479d8526 0x1e8e1c5838f06a2 0x1eae3bf84ff0ef1 0x16b2419c1bf111d)) (q (w 0xcd4229478b8f16 0x23061e9843e9157 0x1e1a470c26b0701 0x2c41d147878376) (w 0x255e01a81f8929b 0x262251aca3503ae 0x133412b86470da6 0xd2c49149898376)))) (q (q (q (w 0xcb415a4a45869a 0xf9404e8884955f 0x2ace04e89aa9563 0x1a0415a4ab587ca) (w 0x21ac46981e48d03 0xeac2bb48d3915e 0x5040a1863c956f 0x132c27e851e9573)) (q (w 0xd40c3813c9577 0x16c42a981f903f6 0x28d40fd4abd8b6a 0x145c25341d783ae) (w 0x231e20588c6957f 0x35a560c5510745 0x103421f4ac38132 0x14842db8442881b))) (q (q (w 0x2b1e0dd8256958b 0x2b2625d84bd0a3d 0x2b2e088810f02a5 0x2b1635186d91589) (w 0x2f4003c0070be5 0x254566c03f0be7 0x35c06a81570142 0x2b3e3138acb0c06)) (q (w 0x138631886bf09c1 0x15a4568c90b0dd1 0x21ac04783688ad3 0x2b561ea836495a7) (w 0xf5456bc40b087d 0x10361ea840c95b3 0x2b6e04a80b301a1 0x21ac420881506cd))))))))) (q (q (q (q (q (q (q (q (w 0x2b7621f86990d2e 0x2b7e047811f03fd 0x2b5a570c5890b61 0xbbc0304ad787b2) (w 0x24404c8acc95c7 0x180c06b80d502ae 0x10c43af4acd8c4e 0x192c48d4ae58866)) (q (w 0x2b9e20b84430d46 0x292a574c0910bb5 0x11a42914aeb88be 0xcb415a8aed82b2) (w 0x2bc6325825695df 0x24743698aef0fc9 0x95c3228647125a 0xf844524af38de2))) (q (q (w 0x16f421d85050b0a 0xad257ac8c70b7e 0xf4c1b34af784e6 0x2bee05b80d495f3) (w 0x43c08a846d0ea9 0x2bce0dd8af2822b 0x24ba57ec11f139d 0xf8c222492f811e)) (q (w 0x13042c987fa95ff 0x192c5634b018976 0x159c582c6ed1607 0x2c26047837c960f) (w 0x1652585c4c10b21 0x3245154b0d8b02 0x6440c985ba9457 0x97c12d8364961f)))) (q (q (q (w 0x2c4e04780d69623 0x55258ac1d503fd 0x189c30180d5007e 0x176435e84de962f) (w 0x12ec0bb82dd1633 0x2c6c1a5898c9637 0x111421f82fb1622 0x2c4413986a69623)) (q (w 0x1b8c43586eb10de 0x2c62588caf30ace 0x2c760bb8b198976 0x11c258fc11f02a9) (w 0x176433a4b218046 0x137e0bb84de8ceb 0xac2591c02301ad 0xb02592c25d04b6))) (q (q (w 0x11b405e84bf0bee 0x1b8c40b86ed162e 0x1fa40a489288bef 0x2a0408c88a50972) (w 0x8ec2db823f042a 0x2c540ea81ab04a2 0x17dc08f8175029e 0x23c03e80b1022a)) (q (w 0x2c9406b80d51636 0x180c3258af3064e 0x230c37188170dda 0x159c375896b0dc2) (w 0x17de205841705f6 0x1a593c4bf08d9 0x2c5c23880bd04ee 0x25ac59286e3102e))))) (q (q (q (q (w 0x35406b807d0dd6 0x26e2003c6ed0c06 0x10fa10ec21d03a6 0x1bac43784450bee) (w 0x14342dd45f78ace 0x1b0c11f85851653 0x18a4452814f0916 0xac4193800708ce)) (q (w 0x230c06383a7051a 0x1bac4b586e11082 0x1cfc1a987690ff6 0x6c40d587a91636) (w 0x101c2b384170816 0x10fc2fb87bd05f6 0x21bc5798b11088a 0x2c2a003c5670dd6))) (q (q (w 0x43c0aa45f78976 0x9e435347698222 0xb64516427989b2 0x238c0034a2d89b2) (w 0x2c2e08f8b14800f 0x35a588c0410915 0x1aac3744b2b8142 0x2cb622f856508da)) (q (w 0x2cbe17f8305090d 0x1bb2588c03f1621 0x159406a8b318c06 0x2cd622f846a9667) (w 0x19b2590c12b1641 0xb8c2384b378642 0x244342447185be 0xb8c58e4b398cda)))) (q (q (q (w 0x17cc02082b2963b 0x4ac06a80d700fa 0x2ca259dc4170872 0x2294314823f0d86) (w 0x11b45968541097e 0x2104371881708e2 0x45459d85670dc2 0x2bcc1dd8413163a)) (q (w 0x205c3768603000e 0x159c375896b0dc6 0x1b0208ac1b10356 0x11c625d84df060e) (w 0x2ca626084bd0b71 0x8fc1ec83211149 0x1bb4325810f04a2 0x110c16d81b10356))) (q (q (w 0x210459486eb10de 0x231a59dc5670dc2 0x2c762388b1d047e 0x11b459685411375) (w 0x2ca43718817163a 0x2c762b386e11082 0x8fc2a0847108d9 0x2c7417e85bf0b72)) (q (w 0x1b8442086e3102e 0x2cec3b482db0ace 0x1c57981150886 0x1bac43786ed0c4e) (w 0x4560d881ab0ace 0x2c7611f85850b79 0x2c742f884170179 0x137c23880d50d7a)))))) (q (q (q (q (q (w 0x96c13082b708d6 0x4543a28003000a 0x205c42081ab0362 0x1bb437186e10c06) (w 0x11aa001caf30ace 0x2cc42b3411585c6 0x11c622f8b10856f 0x94226fc3530701)) (q (w 0x1a144dc85f1847a 0x16e23a2c5f315f6 0x2cb6209844305fa 0x164a593c4bb164d) (w 0x8fc1284b3b89b6 0x275e4eb8592967b 0x2cea59fc03904c5 0xa49ec4db127a))) (q (q (w 0x1d12001c00707d6 0x1f7c06b807d0132 0x1762003c7910eaa 0x4c4159860d0642) (w 0x1c0008041162e 0x25ac1ec83e901aa 0x1bb4375864b0c06 0x77c0d581b10ace)) (q (w 0x35a003c7910fbe 0x1d163018b1715be 0x9f2003c003000d 0xa3419382b11646) (w 0x2b7e3d88353074e 0x1f40988b170bbd 0x184c06a80d71646 0x2b7c14686550562)))) (q (q (q (w 0x1d540ef8987074e 0x1ec41a986030f22 0x2c8e010815495bf 0x25ac37681b115bd) (w 0xd9a56fc5670dd6 0x249203fc09500fe 0x101c56f89258c06 0x1bac437843f088a)) (q (w 0x10fa56fc5670dda 0x543344b41882e 0x2b7a5a1c00f0032 0x1662001c003000e) (w 0x4ac0ac400782ee 0x2d16121825495bf 0x342001c0030de1 0x2ac3374b478c02))) (q (q (w 0xade15b80d09693 0x2d2e09f856902ad 0x2c45994b4d842a 0x159c5688158969f) (w 0x35c499815896a3 0x2d564b586ea96a7 0x2cb25abc567056a 0x45c59f4b598a82)) (q (w 0x2d6e0638214967f 0x2c9421f80f31599 0x21bc12a80d51596 0x192c301862712d6) (w 0x2b2e2b386ed0dd6 0x2d7616c82dd0d4d 0x9525afc6c50a19 0x12fc2354b618482))))) (q (q (q (q (w 0x16142dd4b638976 0x2d9e35b86e896cb 0x8525b4c1d702e1 0x204a5b5c0b1027e) (w 0x248a409c2d905ba 0x2cac2068afb15b6 0x18c435f84dc9247 0x2db6365850c8d7f)) (q (w 0x2cac57d8adb0c79 0x6ac32586030be2 0xbec452463d8362 0x10fc2068b0d1026) (w 0x1a1c35186ff088a 0xf8c0d881ab0c7a 0x2dbe265853e8c7b 0x10fc5b8caf10d45))) (q (q (w 0x202406a4b7387c6 0x17ca5bbc43f16eb 0xc9c15889230082 0x2cac57b82730642) (w 0x1f4375886f12d6 0x1bb430180d501ae 0x2b5c16049238ace 0x2c6a5bcc07d0bbe)) (q (w 0x26ec21c88e30816 0x11bc0d8854108be 0x2de40958adf1642 0xad402082f9064e) (w 0x1eb41c1826b0562 0x35406b808f1246 0x1d3c5798437076a 0x189c30187c50f12)))) (q (q (q (w 0x210437188170dda 0x1bac437896b0dc2 0x248e00187c10ace 0x2c6e0d581b111a9) (w 0x2dee28881490941 0x8fc5b284710a19 0x1f404c86850d92 0x35c3368631114a)) (q (w 0x1bb4301832701aa 0x159c37088411186 0x1e243a781b10356 0x102c22282fb0f8a) (w 0x1bac43783d3087e 0x248c1e98acb0ace 0xe00187c115e6 0x6400780150ce5))) (q (q (w 0x247c15a46c98f8e 0x192c59e491f8886 0x192c59e88a49247 0x111434086a304de) (w 0x2cf2565c40b0826 0x2b2a579cb0d10b2 0x6ac0d888a5064e 0x2bcc3d287f70eca)) (q (w 0x55a565c40b0826 0x1a8a579c25511fe 0x190a5bec445159a 0x209c565825712b6) (w 0xc3f283eb0afa 0x2dfe51583a09597 0x199a5c0c64b04a1 0xfa415988a51246))))))) (q (q (q (q (q (q (w 0x1d941a983a7051a 0x1eea5c1c7a50fee 0x6c45c18b8587ca 0xd4c1d34b838356) (w 0xacc57b828d0f76 0x10e45c18af10cce 0x102c20984070fca 0x2e1e0a1848a9707)) (q (w 0x1fbc04c85df08be 0x10041fc875f053e 0x23c03e826b09be 0x247406a80d70562) (w 0x190432288c31406 0xb04452823f04a2 0xe9c146869f064e 0x1e943fb876506a6))) (q (q (w 0x2e260d881ab0fca 0xd1c14689a306c9 0xedc13983a1074a 0xfc5bc49a38f76) (w 0x24b406a80d702ae 0x9dc12b86451406 0xc9c33386a30562 0xe9c5be8af1051a)) (q (w 0x2e0c4d183531712 0x102c20b873d018e 0x1d9421b84070826 0x2b2c40187a50fee) (w 0x268e00187cb0fca 0x16145bcc86304a1 0xf64452823f16fb 0x137a5c1c2db0642)))) (q (q (q (w 0x1a8c13586031626 0x1d945c18443123e 0x6c41e987a50fee 0x2ce25c1cb850356) (w 0x35c56f8157007e 0x1914501892d01aa 0x1fdc3b283d904ae 0xb6c19087e50f4a)) (q (w 0x2e0c57886a30886 0x2e1658e88a49707 0x524233848b0fdd 0x1d1402089290562) (w 0x8542f9813f162e 0x1d943b3823b048a 0x2c40ea87a50ff2 0x180c06a80d700fa))) (q (q (w 0x230c325809904a2 0xd92233c60301ae 0x247423347458696 0x10fc35186970d36) (w 0x200c3e589a31706 0xe00187e51596 0x942233c92916d1 0x35a4d1ca030c8a)) (q (w 0x27456e4acb940a 0x2c5e13b82b095bb 0x5625b4c2731569 0xa341d24b839216) (w 0x105c31e8b729713 0x163411189c68c7b 0x324060890f04ca 0x17041d0839f0ab6))))) (q (q (q (q (w 0x75455b83530756 0x88c0eb490f842e 0xf2c5b9c58d03af 0x170425684630ab6) (w 0x2e2e55b8353130a 0xdf41bf82eb0511 0x2e3e00580a9171b 0x23b25c8c2cd0805)) (q (w 0x16242d748f991f2 0x12b4231890e9727 0x75410b89851716 0x2e5e4d180d6972b) (w 0x59c0b6824b0419 0x131c4874b998232 0x2e644bd890f972a 0x25ee5b4821703aa))) (q (q (w 0x2e5605889a301a9 0x2a4c5418a350495 0x2e54125c9fb14f2 0x243c3db872d048a) (w 0x28d610b81d51732 0x6ac0d883d51709 0x1da40ab8b25087e 0x242c4ca869b16c6)) (q (w 0x17fc50188171082 0x4fc06a85fb0bf2 0x754406820d0162 0x247c1938321042e) (w 0x271c09e4b9984e6 0x1d825cdc217139e 0x2e545414b9d8162 0x2e6411d8a0f1736)))) (q (q (q (w 0x25ec51a8b99842e 0x170431e87e692f7 0x18f63c887550fbe 0x218251acacb04a9) (w 0x3542ad85f90af6 0x91412580b10726 0x15dc2568463082e 0x243c3d8863d0472)) (q (w 0x25ec3ab87e10e66 0x2e5a125c21703aa 0x1edc1c9c949011e 0x218610b89fb0476) (w 0x16ba4bdc93302a9 0x2e7e0b8892909d6 0x31c4878b6910c1 0x243c3f08392921f))) (q (q (w 0x31c4fd88df0476 0x1a12125c2170496 0xe4e57d8adb1656 0xdfc487c26b0561) (w 0x9942ff80ab132a 0x2c4062828d01aa 0xeac5c783a1073e 0x92c0014afb86a6)) (q (w 0x188620b86208497 0x2e2c26484c70ab5 0x2e2e10b81d506a6 0x27ec5418a0f1735) (w 0x2e861228b951507 0x2e8e5c582170e5a 0x1d345d180c710c1 0x101c5cc48619716)))))) (q (q (q (q (q (w 0xe5c5414b8b90c2 0x2e2c399863d0aee 0x2e121cbc861042e 0x2b6417e81ab064e) (w 0x1a6c2df82550886 0x17e450188410c8a 0x5c4047817301ae 0x1f7c3aa87911292)) (q (w 0x8ec1238b690fc2 0x31c4fd88df14f2 0x218410b8407072e 0x18f600a8b3e872f) (w 0xbac3aac00f0511 0x92a430c37d06fe 0x258a125c003072e 0x25c4128439787d6))) (q (q (w 0x104c205863092c7 0x2e2e2be839692e3 0x2e66209840b0cd9 0x2b725d1c3d31355) (w 0xd2c56a4add87ca 0x2e9642085ba95ab 0x1c024bdc97b01a9 0xeac1bd837f07a6)) (q (w 0xeac1be470186a6 0xa344a64ba786a6 0x1d8c57d873a929b 0x3542ff89951366) (w 0xe7c1d0828d0162 0x35257dc3530756 0x2ea60ab89339266 0x20345d5c13f0162)))) (q (q (q (w 0x8425d6c1d5041a 0x2e545d7caf3027e 0x85c5d6823b172b 0x2eb63dc81bb03aa) (w 0x17fc3808995121d 0xa3405880d5082e 0xeac57d839f0742 0x199a57dcbad06a6)) (q (w 0x1f8a5d8caf715e2 0x2b145d74b6996d2 0x2b3c0ea8217018e 0xcb45d887910e66) (w 0x2b3e0018b690376 0x2da40dd832d10e5 0x2b3c20b8b69848a 0x2bee001824b15f6))) (q (q (w 0xcb4380826b123d 0x2ec6055893e975f 0x295c0648671167e 0x85c4c284b10e02) (w 0xeac5c78baf03aa 0x2b3a380cbad06a6 0x2bec203870116d2 0x2bba125c24b0006)) (q (w 0x191c496891d0da6 0x280c06647018c8a 0x2bbe1f1843e959f 0x7e257dc9990421) (w 0x110a0fcc11b022e 0x19c25b4c0d71012 0x2eb63fa8019002a 0x9925c5c2451715))))) (q (q (q (q (w 0x276412b4baf8152 0x2ece42c825693b3 0x99408d895f05a9 0x280c4fb4bb584d2) (w 0x118e263846293ef 0x2ede12284171099 0x91456e4bb989fe 0x21b41b34add882e)) (q (w 0x255e4ab81fa9777 0x163246ec57d11b9 0xd6c1334bbd878e 0x2f0630186ba977f) (w 0x2f0e21f885d0b71 0x261a5e2c24914b9 0x1bfc4fd8bc78c06 0xfac1cb88ed0476))) (q (q (w 0x1cba5e4c0030afa 0xc10b824b1742 0x83448589989743 0x266606a82490bfe) (w 0x27bc058811f08ce 0x85c0ea8949127e 0x30c53c892888cf 0x2ac1bb8673157a)) (q (w 0xec45d084670152 0x2f243e685c10aee 0x1f1c0018437042e 0x2b12001c24b0ea2) (w 0x1c0412a8245159a 0xc3e4832d0376 0x92c3e087890e9e 0x92e122884c8007)))) (q (q (q (w 0x145a233c85d101d 0x196c14e4701861e 0x1d3e146839e8cb7 0xaba42ec2ed0511) (w 0x2cbc22142af851a 0xbf417c8486959b 0x1da566cacd165f 0x95a5d0c079004e)) (q (w 0x105422141b5836a 0x2f2621b85c8882b 0xaa242bc857087d 0x9925e5c491062a) (w 0xfec1fa8081001e 0x2f36028837b06fe 0x144189839d0bd1 0x2f3e113858c873b))) (q (q (w 0x20aa5e8c86f0dd5 0x9c0304bd387d6 0x15da013c07700f2 0xbcc0304bd58b86) (w 0x1cc03c817f005e 0x1e62e285ac805f 0x16b20bfc3fd0705 0xa4c53f42f389c6)) (q (w 0x11e023893094ff 0xe2a498c2931241 0xe2a5ebc6971042 0x2f5c21f4bd98a86) (w 0x228e19688a297af 0x8425edc5c10aed 0xa344904bdd8276 0xc4c1544bdf8746)))))))) (q (q (q (q (q (q (q (w 0xd6c1d18be18742 0x14844ee844497c7 0x7f44f7813c97cb 0x28fe51f880497cf) (w 0x2fa6273813308f5 0x2fae24f813b0941 0x15d25f6c46108f5 0x118423c4bef895e)) (q (w 0x68c53b4bf18956 0x2fce1a983a294ef 0x27ea5fac14b1429 0x2fba54dc1d51536) (w 0xc7c29d4bf78b82 0x13c0a64bf98996 0x251e4a3843e97f7 0x2ff6255846117d5))) (q (q (w 0x2c625ffc4ab0ae9 0x2ec2ef4c0182f2 0x19b416087a3016a 0xc0e18183089807) (w 0x21044108505051e 0x301643384868613 0x9ac1bd4c07871e 0x302e5d286f29813)) (q (w 0x216e41088c310b5 0x2fca606c3fd0b69 0x117c2364c0f8192 0x10241a78bd69823) (w 0x1c12b4c1387ae 0x15f442985ba800f 0xeec1e08366982b 0x305e230855a8783)))) (q (q (q (w 0x153260ccb470c75 0x180c068454d8afa 0xdec01b837c9837 0x174604e85d0983b) (w 0x27fa60fc4fd17f9 0x22cc0f249ff881e 0x158c2a686e29843 0x115a2a6c26104be)) (q (w 0x23e2611c5c50682 0x2d541584c2587e2 0x297c1c64b558ac6 0x98412d8944984f) (w 0x30ae0c381389853 0x96c12f80a706d1 0x19963328b24985b 0x1aba617c2850701))) (q (q (w 0xc4c1d14c318bd6 0xeac1d04c338742 0x21f61d6887c986b 0x1b9a61bc401174d) (w 0xbac1bf4c39875e 0x6e412a4c3b86fa 0x27c64f88486987b 0x30fe35c896b0561)) (q (w 0x15ca620c4ad0ae5 0xfec1c14c438956 0x311e0828458988b 0x31261cf80510741) (w 0x15ca625c3530756 0x11ea626c3ad0b8e 0xa1c23e4c4f89c6 0x98412e8a4a98a3))))) (q (q (q (q (w 0x314e0f8847a9497 0x2b262ac40708a5 0x15ca62bc0090022 0x316641e817f08e6) (w 0x316e27184e90511 0x317612f825d1211 0x2e4a150c2a1074d 0x109c4674b9389c6)) (q (w 0x317e45781e4919f 0x1482630c5510b59 0x13e2631c1bf0662 0x15f449b4c658316) (w 0x319e48e8644926f 0x16fa634c1bb0a41 0xaa41cf4c6b90be 0x31be1ac83a098db))) (q (q (w 0x30ae23e8c2b08f1 0x115a44ec89d0429 0x17144504c71863e 0x31d62e0857498e7) (w 0x10d263bc3fd06f5 0x10441c44c79858e 0x31d263dc25f04ba 0x185c0a24c75895a)) (q (w 0x6160c2813898fb 0x5400780190cd5 0xa945df4c7f8f6e 0x309a5dfc3a50742) (w 0xa4c1584c278692 0xb8c1dd82c09903 0x32161d785729907 0x321e1f1857d1055)))) (q (q (q (w 0x60c644c0390271 0x153c23d8c8b88f2 0x170427188a10b5a 0xf8c2be8bc2991b) (w 0xd5c05481d8991f 0xfdc1ac88ce9923 0x62c10f8170919f 0x2eb2649c5b10b5a)) (q (w 0x7925d6c7f5001e 0x15f447447038e06 0x13ce279847e91d3 0x44e087811303c5) (w 0x4363ad810d1525 0x297c1c588531029 0xe3a3adc421048a 0x214e1498a8d10ce))) (q (q (w 0x35404780b10219 0x554312860101ae 0x43610b810f0222 0x342087c3af17a9) (w 0xa4c31641119346 0x219e0dc8a348c5b 0x1da252fc27308dd 0x27415b45698ad2)) (q (w 0x4342b48764992b 0x15845b38488821b 0x158c59880d68ad3 0x2cc605882b68ecb) (w 0x29023adc0b90eb5 0x132c2364a418292 0x21fe43f838a96cf 0xab264bc13313f9)))))) (q (q (q (q (q (w 0xbb41434c9985c2 0x15f420785b89937 0x158c5688154993b 0x434089874095a3) (w 0xc542f4410d915e 0x79a3a0c4a10227 0x1da264fc8af0136 0x78a086c10d0c3e)) (q (w 0x170c64247698bd6 0x328e1ba8bf09943 0xe0264fcc9f0c3d 0x23c4414ca58aa2) (w 0x329e186845a9107 0x2422654c24504a1 0x32ae59682f90a86 0x952656c8b306cd))) (q (q (w 0xd045284caf958a 0x32ce01c82869963 0x32d6274833b0a7d 0x32de1a983a90dcd) (w 0x271265cc4cb0a69 0x85c54d49c589fa 0x30d61a98c349537 0x1b72641c4bb1905)) (q (w 0xfb413c46dd87f2 0x2f8e0088be284f3 0x24f2270c4bb09c1 0xb0c5c8493d82ea) (w 0xc2620f83089723 0x72a541c2171505 0x2e3a0e4c1c902be 0xb6c5ae41cb86ae)))) (q (q (q (w 0x2e3e2578c8c96bb 0x204a516c2db1459 0xc8c184481387da 0x323622f89448613) (w 0x2ba6086809915d1 0x55231ec0190c79 0x22cc0f54cbb8286 0x16b41e983671167)) (q (w 0x32fe4ca8c80997b 0x33061a4898d0d06 0x15da661c2ed0b69 0x13f44cb4cc5842e) (w 0x331e1758cb2932f 0x2d41c64cc988f6 0x2fe2665c29306a2 0x564159846d0352))) (q (q (w 0x2fe648589950d56 0x33360f38c3108dd 0x333e06888371021 0x117c668c293090d) (w 0x2d0e3f08b4299a7 0x335627582310b69 0x111266bc0b50715 0xe3266cc55f17a2)) (q (w 0x133c2354cdb8526 0x2eba66ec54704de 0x26d41b24baf8156 0x337e412886b07da) (w 0x1152670c1750261 0x6542904ca7994e 0xea463b4195831e 0x339640b86de99c7))))) (q (q (q (q (w 0x1474290817709c1 0x33a642f89de99cf 0x13e02780530749 0x33ae2c184190b71) (w 0x106e05c841b0715 0x43420c841f1149 0x158c4f286ea99db 0x33be12986fe93cb)) (q (w 0xe02678c1cf103d 0x2e406a4cf38aaa 0x110c16d843e99eb 0x33e62e0857299ef) (w 0x26ea353c6a70dc5 0x43406d49bb821a 0x28f60868a3c81b7 0x1c3a57ac10d15e9))) (q (q (w 0x43455c470f821a 0x173e08685ce9573 0x29122e9c10d0ba5 0x4342ef4a45821a) (w 0x1a1608686848bbf 0x23522edc10d0bb5 0x43418348d5821a 0x26e608689b8860f)) (q (w 0x1e8a0aec10d02b9 0x4342f947a3821a 0x2e160868b848be7 0x872452c10d1149) (w 0x43458d421d821a 0xe4e08683929637 0x300a59cc10d1671 0x4343814c03821a)))) (q (q (q (w 0x1c0e19088a4821b 0x33ee3de85c10f71 0x91420b88cd12c9 0x3dc01e85de99fb) (w 0x294074809701ea 0x110c67b82fd0582 0x190430584bd087e 0x1e9401ec64910de)) (q (w 0x94432288bf0ac6 0x91420b88c70b7e 0xa5c245409799fa 0x143434286c481d3) (w 0x20144848301052a 0x1e141e98ba681ef 0x31ec616843f0f12 0xf4410886b10de))) (q (q (w 0x94432086430c92 0x231c67e808f012e 0xf620b82450b7e 0x1c3204bc1290f81) (w 0xf6122803d1702 0x1482362c3ad17a9 0x5434a4b81865a 0x31ee3ea8019001e)) (q (w 0xe8267ec5df0581 0x330a67fc35b0182 0x154c2d64cc385d6 0x279e4f3846a9a03) (w 0x340e20f828f0711 0x8ca682c0b9199d 0x1432683c15f02d2 0x9b467e41938326))))))) (q (q (q (q (q (q (w 0x342e05583809a13 0x343626184c90b5d 0xb2423c8cb308f5 0x1f82164c4c70986) (w 0x4a40ac4d0f8902 0x127a689c6271a23 0x131c26284a100a6 0x345e27f8b809a2b)) (q (w 0x3466420857d1061 0x28ca68dc9b10fa9 0x28c0694a33823e 0x347e09f820c9a3b) (w 0x31b2690c9850591 0x1232691cc4b06a6 0x103c6474b899712 0x349626a88a4991f))) (q (q (w 0x1234693c22502ad 0x15246684d2989fe 0x34ae2f588c303ca 0x4a43be81d51a3d) (w 0x83a696c15902ae 0xab25fdc20d17f6 0xd4c2ad4d2f8526 0x1282698c4c70992)) (q (w 0x34ce26384c51696 0x274e10a828d13a5 0xa1a69ac13f02ad 0x133428f4d37806e) (w 0x130c26485ac9a73 0x11ec64484789a77 0x131c26181651913 0x171c1a085349a7b)))) (q (q (q (w 0x13145f58d3f8faa 0x156a6a0c4c70986 0x6a43784d43868e 0x131c2648d429a8b) (w 0x9ac1398d0e9a87 0x6a46994d0f8986 0x7140e38d410ff2 0x1bb2699c16b02ca)) (q (w 0xc2b3877d1a26 0x1ce2689c7e10352 0x6a42168d419546 0x11640828d409a8f) (w 0x6a468987d51a8e 0x12a42998531038a 0x71c69984ad0ff2 0x35061c2816b02ca))) (q (q (w 0x35261d489a10f6d 0x25ac6a48d130fa9 0xa346a085670dd6 0x12b43fc84a90fc2) (w 0x5ac0b281c71a66 0x2d2c2534d13870a 0x6a426384c51a26 0x71c69984ad0ff2)) (q (w 0x33f2689c16b02ca 0xbec1378419016a 0xac401d8389071a 0x17a40ea8d430566) (w 0x4a4253877d051a 0x2b7c0ab8159027e 0x131c25c82cf098a 0x1bb431381a90f36))))) (q (q (q (q (w 0x1bac4b586e11042 0x1f8468987c70aca 0x34cc25687f90952 0x344e0b58165038e) (w 0x338a699c3ad0bd1 0xd4c60e4ce386a6 0x232c1d04d4187fa 0x20c42a08cd09a87)) (q (w 0x7543cf82109063 0x352e06382128f3f 0x84c05889a5071d 0x205440249a58352) (w 0x1ff26a6c8211082 0x74455c4d4f9a76 0x2b7c0a98d51839e 0x136c457892d03c6))) (q (q (w 0x95c4b986430c8a 0x1ff43f0857d0252 0x1e6c25c85c11a7a 0x71c68987eb0352) (w 0x354e3be816b02ca 0x35562bc82170ae6 0x24c6abc6851731 0x24ac221826f1622)) (q (w 0x21bc23780d501ae 0x189440b88c30c02 0x4a40ac861f0c3a 0x1df469e87e108be) (w 0x6a43cd84b9042e 0xd043ea8d130fd6 0x13142b78535063e 0x5940e381c50986)))) (q (q (q (w 0x103c498492b82d6 0x1df43a4865e9263 0x1f840018af704e6 0x1f1c1d58d210f6e) (w 0x356668987eb1262 0xc1f186370ef9 0x1f1c1d58d210f6e 0x269411d88b89ab7)) (q (w 0x1ff46ad840f0526 0x356418f85350b82 0x1fac0d484c3098a 0x71c6aa892b1a26) (w 0x131469f816b02ca 0x5940e381c50986 0x117c59749a582d6 0x120433c87e10666))) (q (q (w 0x9413582d90d0a 0x5641588143023e 0x130c66582b302ae 0x1fac14981a90f36) (w 0x1bb431386799a26 0x25ac37088c31042 0x165269fc5610dd6 0x19dc3148d5587b6)) (q (w 0xad414888130666 0x56408f8d0f0562 0x34fc3e383a90f6e 0x1f540d4879b0972) (w 0x21ac37686270afa 0x1bac4b586e3104a 0x204e68987eb0ac2 0x305406382450e71)))))) (q (q (q (q (q (w 0x1fac1468485074a 0x31246364d3f9a26 0xac468787b706a6 0x55c0ac811f1a7e) (w 0x189c0d482cf1a8e 0x1584375896b0dda 0x238a636c7f91a26 0x19e43e34d3f87a6)) (q (w 0x2084376862718da 0x1bac4b586e11186 0x17143fe88130ac2 0x131426183410a6a) (w 0x146c4d287f90faa 0x5940e2806f038e 0x8ec3c9467982d6 0x1f401085f29027))) (q (q (w 0x56406a80d70286 0x9cc6464c6d82ae 0x1e6c1c28c6c9a8f 0x192c48d86270c06) (w 0x344c3f585670dda 0x35660d489a50ff2 0x300a6aec12702b1 0x33dc06b81590042)) (q (w 0x150c1a785b90a12 0x35643e3840f100a 0x189c410884110de 0x1bb437086eb0c06) (w 0x26943fc86790ace 0x1fac0d4879b0972 0x2c410a46799a26 0xa4c51f49a58476)))) (q (q (q (w 0xf4c1f18d4e947f 0x15fc1ed85909a9f 0xe243448d469ab3 0x1edc3cf83490efa) (w 0x1a263e38293140e 0x300a6afc0b91031 0xd3c13b826f0a12 0x230c1c4846f19a6)) (q (w 0x187c30e868d102e 0x1df4094815917f2 0x1e6c25c84c5042e 0x1f8422f85310352) (w 0x5940e38293095e 0x344c3f5867902d6 0x1164082873897f3 0x15c45fc84070842))) (q (q (w 0x71c2998531038a 0x358633c816b02ca 0x9cc08289bd1981 0x101c21087b70e72) (w 0x35841c28689140e 0x1f842998531038a 0x5ac0b281c7095e 0x14ce68987eb0cf2)) (q (w 0x242440a87690e19 0x94c3484689881e 0x7543be81290d12 0x84c108823b039a) (w 0x344c3f582930352 0x1a2405888188d13 0x344c3f58293081e 0x14cc3ea84af0fc2))))) (q (q (q (q (w 0x19e40b58165038e 0x14cc3ea840f17f2 0x1a2632382568a67 0x4a4348c90102b1) (w 0x6a43b4c2170efa 0x1df405189aa937b 0x353c3f082730006 0x26f455b87b717f3)) (q (w 0x71c25787e10a62 0x1f1c33c816b02ca 0x7340f149bd8a66 0x205c6a387b71a62) (w 0x4a40ac861f115e 0x1f8468987eb0352 0x71c29987c7095e 0x330633c816b02ca))) (q (q (w 0xeb46608cc50ef9 0x14cc3e389bd0faa 0x5ac0b281c70a62 0x94c36c45338cf2) (w 0x352c39c42539702 0x1fe233cc23b048a 0x303a299c5331a8a 0x28fa4dec14d00a6)) (q (w 0xaa251fc8211186 0x261c1d24cc180a6 0x352e05188d29a63 0x25526b0caf10d75) (w 0x12bc3f08d470cfe 0x4fc68987eb0352 0x71c6a287f90a66 0x221233fc16b02ca)))) (q (q (w 0xd043ea8d4f1a1e 0x130c2628535063e 0x77c09c81c7038a 0x14cc0b5814d0012) (w 0x28c33f81651a26 0x1f544cd87fc8cff 0x1fe433f85c70b82 0x5ac0b281c71a8a)) (w 0x4fc0d48af28cff 0x19fc3be8a9b0476 0x5ac0a68d450ff2 0x33fcd130a66))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,125356473065558),(3,1711543788650594349),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(19,62871669684270893737582734),(23,66800826099900788803485832),(30,6509994015),(35,1044962122310688903),(39,999917878961823879),(60,9335178533710866424028),(63,1531274456545288211),(75,1026938368556441637),(103,23018520596),(109,262466865186185465618499887131),(111,999901932284960910),(116,1612345298024448007),(123,465524889391372461626040760841045643771908),(134,6247244621162274576897000062631940),(135,1139547610023633080),(136,4160929812),(137,131406002446470),(138,13134536697925876686916),(152,10773348927599370608644),(156,98967590576260),(157,1121523314164293729),(158,125355869642884),(162,1324114368627269638),(166,126455515504774),(174,1751958533056086060),(191,9335065929974743072916),(194,98967120617604),(201,13503521126143398363185),(202,1657386790648406055),(218,21475205137),(222,62129655283729),(228,16107577488),(229,1026939476591943827),(233,1787960941393371154),(235,1130528863346426037),(236,7748447747163028619411),(240,176478126571600),(252,103366442524835),(261,77380439978837199902269574),(270,32038858743756181790359570),(274,2941225),(276,124258908332187),(277,1080980465311711313),(282,16912982196),(284,140754200363189),(293,60479448154143),(297,508967237542461488),(300,80273342496835),(305,887298196832829572),(306,896305396087570564),(307,950348591616016516),(308,124804368744580),(316,1878069770868924493),(318,11953940565911115702276),(323,116561924366468),(324,125358017388676),(325,125358554259588),(334,12027736550504854511622),(336,8191322758109539254407),(339,34088417640484),(340,126457663250566),(343,180333262274628),(347,8120352788),(352,15053020595190753755202),(354,923326993851793540),(356,129208187396308),(357,932334193106534532),(360,986377388634980484),(362,119860593524899),(377,9445872513900143747292),(385,8377581055865370199753447348756550),(387,1842030525603495980),(388,227056735150159),(431,981902380739747986),(456,8389402718),(457,1788082989398769695),(458,382851052866813972),(459,68727664812094),(461,136904768684213),(462,14966907031),(480,1531276106215890964),(518,1585320401255964703),(522,1585320400517718047),(525,1540281106178916383),(561,15436906723),(563,194072191680574),(568,1612345298225651719),(589,563003285842878534),(622,13429734148748914294828),(623,990910129817288852),(624,307042076661112988414421516332),(633,8449626711987856973988),(634,208915598639155),(635,1080994217999302828),(636,1135039063399170220),(637,1878069770264682516),(646,13503521126143398363182),(651,131957436039342),(652,131407076245678),(663,1531277205324840980),(665,15772033190),(678,68727597457458),(692,544996034964373542),(710,138555311210682),(715,1535796200598241372),(718,8560320698775009263749),(719,1265558230038773780),(743,1751936540138848260),(744,186923486978116),(745,1769950938648330244),(746,2695190),(747,162734499340326),(748,14352044320389790793794),(749,1823994134176776196),(750,563017031214735408),(751,1842008532686258180),(752,1603340847750471748),(753,68727664812126),(754,62128917241926),(755,12950091770787864870978),(756,117661570228358),(757,3547445),(758,2891796),(759,3547409),(760,21475319839),(761,25994340227052891329839108),(762,3318039),(763,208915598762076),(766,137454121820307),(768,3514649),(769,3547417),(770,3318043),(771,3416349),(772,3514653),(773,3383583),(775,3252517),(777,3350821),(779,3252519),(781,3350823),(784,68725987049503),(785,93095405637101061159690290),(787,3547433),(788,14499618272979467206722),(789,68725987049559),(790,56631359103007),(791,66524010659860),(792,14942340130748496445506),(794,8389402711),(795,68725651447861),(798,8634058124478226407589),(799,80273342496875),(805,3547457),(806,3252549),(808,3252551),(809,3318085),(811,3318087),(812,3318097),(813,15053002578593220976646),(816,3023177),(817,9445854489604888641748),(818,991299),(820,1026900988382969956),(821,954843394345042004),(822,14610298737421724516418),(823,1134987379439861884),(824,1080944183911415920),(825,963850593599782998),(826,12433582936723997425730),(828,1058464122281443391),(829,1035908187637710950),(831,15772033109),(832,53332488618052),(834,1787965337157812228),(836,3473456),(837,3449175),(839,188574432346206),(840,393252),(841,2621457),(842,1008886589873487968),(847,53332488618054),(848,810728206269186100),(851,13909331475868269846596),(852,3449189),(853,3481957),(854,2924825),(856,1711436586065731685),(858,3449191),(859,3481959),(863,2271899778577775274351287710793772),(866,1139547610023649464),(867,8634116662475946819734),(868,981902380337037398),(873,3481969),(874,1121523316177961144),(877,1860053722890649650),(878,9445872508950864920789),(879,13135468948546837192724),(882,68727665008732),(883,9335065929974743187604),(887,114856402490096809503858780),(888,991280),(890,2891925),(891,1878170376182726709),(896,131957436063918),(897,2150175605558518084890695901233196),(903,762603103169222970812622077958),(905,8412544059460740612233),(911,16107307057),(913,193522435891294),(917,711649014467035166),(928,70126220951341722831732870),(930,1531274456948449348),(932,229254952943669),(933,9298019301845659697300),(935,999917878962176071),(938,8634103167071704154309),(941,8120885279),(943,1117012568181407864),(944,2629654),(946,991252),(948,1121525512247484464),(951,563012082606669860),(963,68727060865077),(965,77380587633869427754893516),(967,633901773527669425848832401556),(969,991294),(971,991263),(974,1035926876180766772),(975,8670933601524328603814),(977,119998505593084561080893444),(979,1116972980930379896),(981,1080990366486618164),(1026,1540287703718486098),(1027,1950105371452784676),(1028,2892057),(1029,53332622934036),(1030,104465954152598),(1031,210015110283326),(1032,1540282755446382614),(1033,1564793),(1034,210013029818430),(1035,3416421),(1036,51682885550102),(1037,3121433),(1038,1540284404713701407),(1039,169330495365170),(1040,3383639),(1041,23018913860),(1042,3416445),(1043,563017030140936284),(1044,37783433354953239219109968),(1045,4612235516962065334364),(1046,4612235513113774637133),(1047,1071984270166614182),(1048,115465624150921100168716350),(1049,66528037290001),(1050,102265185853589),(1051,2810137),(1052,1265563178176757782),(1053,8302039248048467902494),(1054,77380587570808037050065044),(1055,1531274456680013844),(1056,3383679),(1057,68725315903519),(1058,18791178262),(1059,3121521),(1060,20670210101),(1061,16912982191),(1062,60479448268848),(1063,8744567407048492089396),(1064,1612349146651205702),(1065,3800484194429417340950),(1066,2629753),(1067,66526963810396),(1068,3121473),(1069,15237506057473788264470),(1070,130307430326404),(1071,210562987049040),(1072,579424855201029313284707827860),(1073,176479804309566),(1074,3121461),(1075,4160913425),(1076,13135613059885548470292),(1077,3416405),(1078,2892117),(1079,3514721),(1080,1044961022799618212),(1081,436900846270660656),(1082,19931906116),(1083,210015110414430),(1084,3121493),(1085,25692699239112873404039188),(1086,9187491976835109216406),(1087,14094852763866106617878),(1088,990910679707459732),(1089,990910679572062229),(1091,67076719509535),(1092,210015110414398),(1093,3407920),(1094,3137857),(1095,8120680496),(1096,27649359920),(1097,68725315600415),(1098,67077591777328),(1099,1715931938080702534),(1100,279252317176627220),(1101,1585320401323090000),(1102,1441249748434731056),(1103,34156213174254881468891184),(1104,9445872508951536042172),(1105,66528037576798),(1106,262470492037476332793191841836),(1107,959370087072440467),(1108,16846266557),(1109,77380144799411771899838671),(1110,1720437186975481918),(1111,3416373),(1112,9445872508950931939516),(1113,187470289600532),(1114,2924885),(1115,30528992889958886600376340),(1116,68725785477168),(1117,62129185398804),(1118,3514709),(1119,3449209),(1120,193528878342238),(1121,3383655),(1122,2941285),(1123,210013231210558),(1124,77380587593335931865440464),(1125,116010826121366),(1126,210013029646387),(1127,1139534415481462938),(1128,77380587521269540660576461),(1129,1878047778421514260),(1130,1819512527466643500),(1131,3022969),(1132,3221405716),(1133,633896030576569881606447734944),(1134,563012082741002288),(1135,12349366422),(1136,990909030103941189),(1137,8389599324),(1138,563003283292438564),(1139,4612235508163019046932),(1140,25502392417),(1141,187475122143324),(1142,25502392412),(1143,25502392428),(1144,25503309949),(1145,972895731307806868),(1146,9482765988852080984242),(1147,227057540513854),(1148,8389361726),(1149,2793769),(1150,2531625),(1151,2629929),(1152,2433072),(1153,116558836432959),(1154,393238),(1155,1017933926403367090),(1156,1540284404713799750),(1157,3481897),(1158,169330361147412),(1159,22013321286),(1160,13540387581146570522690),(1161,2271904730338006202848682145497134),(1162,2271904730338006202848682145497151),(1163,549486988798189590),(1164,1724930340168548422),(1165,21475229727),(1166,3449161),(1167,53332622835780),(1168,53332622835782),(1169,3547195),(1170,3547221),(1171,623994323983129723818510745796),(1172,9335106447525834768546),(1173,9187537022177701732529),(1174,3449129),(1175,959382182504931349),(1176,56631359103056),(1177,2433046),(1178,210014908899359),(1179,8389304373),(1180,563017030140919888),(1181,5111761502069798697521240633606277),(1182,14021128846212858257453),(1183,136901345706132),(1184,2793801),(1185,1265559329550417942),(1186,1603336999258325045),(1187,549492487162134590),(1188,70728949664515535502753940),(1189,137454121795771),(1190,972895731105456151),(1191,3121495),(1192,3514711),(1193,193520556802135),(1195,846777897163571333),(1196,3579091739247999860806),(1197,27985420380),(1198,208915598770268),(1199,1139534965237235890),(1200,53332622934078),(1201,68727664902206),(1202,34088417640468),(1203,193521630584924),(1204,1540284404713824326),(1205,3514697),(1206,9445818464106941382829),(1207,1153058409375523029),(1208,14942340134597927993410),(1209,68727664902192),(1210,130300517498928),(1211,2695465),(1212,4612235508165301149716),(1213,2550431766),(1214,62128917102630),(1215,68725315903541),(1216,3547156),(1217,3121172),(1218,1121523864994226360),(1219,2293911),(1220,68727060865121),(1221,186923755470933),(1222,1531279404817883218),(1223,1333125419863941158),(1224,3221536788),(1225,3407892),(1226,3481929),(1227,9445818460804647608401),(1228,6789203556076724977686),(1229,68725986992181),(1230,186925366042709),(1231,75868175800576053846638739),(1232,180326685646918),(1233,2302014),(1234,97867675459607),(1235,117658348167263),(1236,2793492),(1237,50583239688212),(1238,116558367203460),(1239,1017933926738911410),(1240,1153058408905760952),(1241,180327491051590),(1242,14020088513049064480837),(1243,1026919676791791668),(1244,1783483730447679532),(1245,945823066384076886365602168876),(1246,8486475169637701370023),(1247,8389320789),(1248,229256563998812),(1249,62870636662092569238446216),(1250,8892393620595224207441),(1251,136901815607429),(1252,4169419077553211744326),(1253,1044961022798503973),(1254,37783433354950489835978772),(1255,103366442524836),(1256,114860497212369227316109332),(1257,103370500236973927715029079),(1258,15200680126069894455316),(1259,14021128846213328445508),(1260,68726725247024),(1261,1878069770264944708),(1262,3023201),(1263,1720442135448969310),(1264,972894631594008597),(1265,2531609),(1266,66525822763076),(1267,486444291670458436),(1268,1531292598487629877),(1269,1013431976379195542),(1270,186923151433810),(1271,828761849185280148),(1272,1724939137335443526),(1273,382851053001408532),(1274,136901815607460),(1275,18858098736),(1276,62128917102612),(1277,136901949825174),(1278,9335097462319832473764),(1279,193520556761173),(1280,414377900465373204),(1281,3449113),(1282,2629913),(1283,1153058408905744568),(1284,34088081866772),(1285,18791702550),(1286,1121528813870391480),(1287,12819210398),(1288,1044962122512515238),(1289,130304812990644),(1290,1121523316177813670),(1291,2293813),(1292,117658348609669),(1293,15386444595802755612725),(1294,29140413874196),(1295,3121509),(1296,138551284441260),(1297,76169374120719643837636741),(1298,8302007728900404797638),(1299,1013430327178879174),(1300,118761685827731),(1301,1117010915222388856),(1302,14021128846212858519629),(1303,8389304402),(1304,2810153),(1305,1062975421307985957),(1306,4161142804),(1307,109413756452999),(1308,74960337620640570996211832),(1309,131957435981998),(1310,33551491928950896100589612),(1311,1860043277261791270),(1312,1071984270167023791),(1313,1121523865665331384),(1314,262468981064678267941168398340),(1315,4612194981816907989030),(1316,1855545176266244144),(1317,196820165517379),(1318,1657386792527913008),(1319,102767107193236858792738836),(1320,77379554463065167451390111),(1321,77380144799408473029337248),(1322,1135024764445753439),(1323,576949881743031782161312530582),(1324,101167015452695),(1325,101167015649303),(1326,1040435979876712623),(1327,1603336999258464292),(1328,8389599317),(1329,68727597678654),(1330,9445872513900143747260),(1331,1080990368634101844),(1332,1080981565830127687),(1333,8120827974),(1334,37783433377477284535599152),(1335,1085494519158849702),(1336,1040432680938946695),(1337,105016045453470),(1338,8449437547608159715461),(1339,131403989008559),(1340,101167217893526),(1341,508963388580560927),(1342,626473528607488225424522363030),(1343,508963388580560913),(1344,1612349146651205670),(1345,1121521663688818838),(1346,101165136601127),(1347,1017928977191755954),(1348,101167016493119),(1349,1612345298226036774),(1350,1612345298226176038),(1351,562997787680301078),(1352,131953275027621),(1353,8633904988344181506196),(1354,136349106503729),(1355,116558232961159),(1356,14228299911),(1357,136901949825159),(1358,1071984270167023814),(1359,77380587633865579531305157),(1360,210015110225951),(1361,8120565791),(1362,1130533264211607716),(1363,77380587570812985120686244),(1364,1135032458745126981),(1365,1720443782971244575),(1366,15302172813),(1367,180327491051588),(1368,53332018856004),(1369,6174711876),(1370,6510256196),(1371,1153058408234655928),(1372,262474420603587145679784525828),(1373,1657456070417588272),(1374,77380587534779238151815349),(1375,72544072590566583067590822),(1376,1130522268155822230),(1377,2293765),(1378,15938495839774628634672),(1379,2621553),(1380,202317723689008),(1381,2629652),(1382,13209454080476299665487),(1383,28253011988),(1384,8120483876),(1385,1878082963934691396),(1386,1531277205727518788),(1387,23623114843),(1388,193520556793941),(1389,153937332396051),(1390,6510256159),(1391,162734499299333),(1392,1153060607593251003),(1393,108313439215748),(1394,9150589481488032718968),(1395,53331683049503),(1396,222655533981702),(1397,1612350795918647366),(1398,111232096385999808726868016),(1399,1585335794821480533),(1400,3547184),(1401,4161142822),(1402,4259921469269469317458582917785848017274126380),(1403,180326685646928),(1404,1531345375045763092),(1405,1333166656718028836),(1406,103366442524709),(1407,1585335794821406800),(1408,25503432811),(1409,3547249),(1410,3088497),(1411,991345),(1412,990910679573217301),(1413,103366240927781),(1414,208915598639163),(1415,210014908588079),(1416,1612345298024325127),(1417,2293909),(1418,103366241058964),(1419,180326685523973),(1420,307042983687519092713074475052),(1421,222108462825521),(1422,25636356155),(1423,19865575462),(1424,1603340847749963781),(1425,162730271219717),(1426,2687043),(1427,195720251220004),(1428,25636462686),(1429,18791178245),(1430,1720568579890094159),(1431,1612345298024800335),(1432,10134429716),(1433,991254),(1434,1603340847884836932),(1435,119687567288490562035482690),(1436,262470492037476332790708486148),(1437,1711436586065633325),(1438,2621499),(1439,108312969494662),(1440,193520556802079),(1441,1026940575633997924),(1442,21475229743),(1443,28789882900),(1444,76170185763930494244798588),(1445,11208171568),(1446,855781795802587184),(1447,1237113),(1448,8120565796),(1449,3221520404),(1450,8120746052),(1451,8120827972),(1452,1720568578346590287),(1453,968378385436033183),(1454,1878056575655616589),(1455,14610325770565971460142),(1456,175925082054687),(1457,195720251220036),(1458,210014103388219),(1459,1603411766250586148),(1460,53332622835732),(1461,104465550336023),(1462,15053047628335000698926),(1463,9445818460806795624557),(1464,2891824),(1465,9298289542015040815285),(1466,2891798),(1467,53332622934038),(1468,8188051518),(1469,1085495069049110703),(1470,6308741179),(1471,74961592143371466978656376),(1472,1657386792662081584),(1473,28521660452),(1474,7748142940296344128765738736795692),(1475,1612345298024710151),(1476,886432171481282684980134993958),(1477,8389402655),(1478,8412688192243149996164),(1479,9335174030110769250484),(1480,138553499295951),(1481,9445872508951535780027),(1482,101167015641136),(1483,507924),(1484,14610298741271156064322),(1485,1121521664158769324),(1486,2629783),(1487,5192923331761462141452026243301538),(1488,7674638256168252850309),(1489,121501739679764),(1490,227057339318334),(1491,1121517267924459668),(1492,3221536790),(1493,11208417328),(1494,1080983771162443888),(1495,7859209291242790887558),(1496,1121513417351659653),(1497,3121200),(1498,626461136084909589234153734276),(1499,60479649480735),(1500,508963389251649567),(1501,1589821251701587988),(1502,138555311235258),(1503,69823657410009289765077124),(1504,2941209),(1505,549499634189058140),(1506,1040432680939151519),(1507,3547287),(1508,141304157634657),(1509,131407277514886),(1510,38884482953724090928020864300525830295),(1511,138555311210687),(1512,3088737),(1513,563017030879158366),(1514,1139547610023657656),(1515,3579091739247999860758),(1516,1540298698834763798),(1517,1139547611097399480),(1518,75264155563090212801396833),(1519,65289927304980062171545680),(1520,69521204589670402033369222),(1521,1035946675980648595),(1522,4169459609949858037808),(1523,8412544059460740612228),(1524,8892375604550803300525),(1525,9187550532977523703905),(1526,1062977070912282788),(1527,1153058409979617464),(1528,1121526065091354820),(1529,972895731307823254),(1530,1121523316177813639),(1531,1139547611097505976),(1532,9445791437002558324821),(1533,1035932380249342126),(1534,1121527164602982497),(1535,1153058409308528824),(1536,307042983687519092713074475045),(1537,6936846556150277352341345514569732),(1538,1544795152240623686),(1539,33249260510085932839911446),(1540,990910679573217349),(1541,209465153273918),(1542,9445872506202488479932),(1543,972895731307823239),(1544,1603340847884836900),(1545,563003285842878486),(1546,68727597809726),(1547,1126026915805282482),(1548,20736819220),(1549,29058318356),(1550,990910679573217413),(1551,1121523316177100897),(1552,187470289715220),(1553,76473450434700800018350225),(1554,8389304382),(1555,544983389372465174),(1556,195719848288309),(1557,8560320698773868544132),(1558,186922681524277),(1559,8449599694789078581381),(1560,2924853),(1561,972895731106570390),(1562,1121518367436087446),(1563,9335174015816044224660),(1564,9335174021313602404500),(1565,972894631594926228),(1566,21475344401),(1567,24092655684),(1568,1153058409979633880),(1569,1153058409308528856),(1570,8302007727800557535380),(1571,77379554490087314971418769),(1572,999917878962176135),(1573,1121518367436087431),(1574,1121528813937500375),(1575,9335137996365948010660),(1576,70126147164364328817426564),(1577,71335183677961894706487477),(1578,9445746396616225063007),(1579,12080816263),(1580,5192923331458787924176897320853652),(1581,1139543212782297220),(1582,188022998622275),(1583,229251731570708),(1584,1153060608667254995),(1585,202317723713553),(1586,1135039063399170237),(1587,2695489),(1588,202317723713616),(1589,495449291633590334),(1590,89470841292081881325895710),(1591,999919528296767638),(1592,9445746397716004733009),(1593,9335137994716412084412),(1594,1139547611097522360),(1595,9335065929974743187652),(1596,1008928925903593630),(1597,1008926177124515936),(1598,1787985130246430726),(1599,981901280825409620),(1600,180326819881028),(1601,15053034108739421585474),(1602,1153058409375604949),(1603,563009333559541845),(1604,8707908163813707776172),(1605,71335183677961894706446501),(1606,1603338098971279413),(1607,563010433071112277),(1608,959366236768223379),(1609,633901773896631326170330546338),(1610,8120868886),(1611,9335097462319832539309),(1612,1477240606530576454),(1613,130306356584580),(1614,1720443784515035223),(1615,163281033904164),(1616,1139547610493493461),(1617,75264340174670879870623957),(1618,1130524467044843668),(1619,9445746396616225054880),(1620,2621471),(1621,115465403821309382422569039),(1622,1391662868097286164),(1623,15939428093694728339504),(1624,633898146196754211053176610961),(1625,116561924366501),(1626,77380587593332632860598448),(1627,1139534415213011092),(1628,9445818464106941382765),(1629,162734633418759),(1630,5192923331761277002917761473871892),(1631,233653133828164),(1632,126457663250599),(1633,1153060606586691772),(1634,140754200232117),(1635,121510263562405),(1636,71335183677961896854192325),(1637,188023401275411),(1638,30528992813381748808515604),(1639,423386199433068564),(1640,1612349146651181143),(1641,1612349146651205719),(1642,9445872508950931742893),(1643,1540282755446358035),(1644,66526963794000),(1645,1540287703248683030),(1646,1603343596529541197),(1647,15385147574503101579341),(1648,10773348927599706152964),(1649,1139534415213011140),(1650,15385971725539402489876),(1651,61147003104704680988997221355635703874),(1652,4501514517374382620752),(1653,210014103625815),(1654,262472003526792244406432153644),(1655,25568985136),(1656,169330495414325),(1657,1022438075987951764),(1658,18791194655),(1659,193520556818509),(1660,1139547611097530584),(1661,9482747966750479745108),(1662,262470492037476332790507159556),(1663,122060287959187),(1664,1153060608667254963),(1665,188022327492687),(1666,423386199433142292),(1667,12685050031),(1668,2150158272886700103058918511525892),(1669,8117526774614708363397),(1670,140754468823228),(1672,162734499340336),(1673,15772475569),(1674,129208187412615),(1675,1657386792192319536),(1676,1860055373164896318),(1677,9445854491253551857760),(1678,153937332576278),(1679,104465954127911),(1680,9187537022178507284664),(1681,75264118773202451481403598),(1682,20771479616327491572077834781940203566),(1683,24092475430),(1684,508963387439710246),(1685,130881457479341081950068756),(1686,10921530942014440120368),(1687,1477237308465479748),(1688,1261129955951698118),(1689,9187491977934352736390),(1690,19865591856),(1691,116561924366485),(1692,13577366650333441073200),(1693,140754468823260),(1694,129208187396276),(1695,14832083065),(1696,9335065929974877429893),(1697,8191327264456402321558),(1698,1450105),(1699,1603338098971418677),(1700,99140588191543463414374470),(1701,229253879201845),(1702,1860043277261791294),(1704,262474420603564631530274086916),(1705,9482747979402111778993),(1706,1711436586065551445),(1707,262472608284849956897687650308),(1708,1711436585126027349),(1709,616565172516288368847608356950),(1710,162731278073861),(1711,51682885550111),(1712,2940976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696086,get4 s2696086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c0ab8a3f0c39 0x4fc0d485791ab6 0x17043fe85c70faa 0x5940e385310fd6) (w 0x1fe4689853302d6 0x85c6a948859a8a 0x35143fc8531110a 0x14c60b58165038e)) (q (w 0x1fe42ba892b0ae5 0x26f2298c5311a8a 0x349c54645758756 0x12bc3f085750f8e) (w 0x6a433f87b70a62 0x5940e3813f0fd6 0x1fe4689853302d6 0x6ec48045319a8a))) (q (q (w 0x131429885370fea 0x1fd40dd81590986 0x130c26285310a6e 0x14ce11c877d0252) (w 0x8e42998d3d0fc1 0x19fe43789fe8a67 0x1a5c2a088c319a1 0x13fc196844319d2)) (q (w 0x2fac3f58885881e 0x17043fa84c7098a 0x24ae29985c30faa 0xcb43f082731561) (w 0x1f1c4c287b71a42 0x1f542e087f51256 0x1a8a4aac5330b86 0x1fd419684431606)))) (q (q (q (w 0x1f1c69184070b82 0x2fac4aa856f1256 0x131429985c30faa 0x1f82495c2cf098e) (w 0x1df469e80a31176 0x255449587b7042e 0x24ae29985c10fea 0x14e43f5831f1261)) (q (w 0x1f542e587c717d6 0x130c26283af130a 0x24ac2998531098e 0x11144ad869892ab) (w 0x172c29c831f137b 0x130c262843707c6 0x24ac3fe85330a62 0x2ac62bc89550f6e))) (q (q (w 0x131468a8d33093d 0x11aa687c4c7059e 0x13fc22f8cd3118a 0x13341398d0f0fd6) (w 0x171c1d687f50f8e 0x25543db8ab10faa 0x15e449587fd0a66 0x103c18f891e92ab)) (q (w 0x1f542e587c70a72 0x130c26283af130a 0xb2449585330a62 0x25543f0847904d6) (w 0xb262bc84c70986 0x28f464e4955842e 0x210459e8257127a 0xf5c3258817104a))))) (q (q (q (q (w 0x209c35186990d2e 0x1e6c2078443105a 0x131c5f587eb0afa 0x10dc2e58539063e) (w 0x130c26285310a66 0x28f249ec92b0ffa 0x110459d84d907ae 0x21bc37f848708da)) (q (w 0x17ac11f88c30d56 0xa9c31986390c76 0x4a4203828d03c6 0x7340638c350746) (w 0x24f43e383530ab6 0x266c01e87b70e72 0x132422f89550efa 0x15f4164856f0f36))) (q (q (w 0x131c5f587eb0ffa 0x10dc2e58539063e 0x131429885331256 0x255469e42c98986) (w 0xb26164846d8fc2 0x1ff44aa87870ef9 0x1f542e387f51256 0xb2623685330592)) (q (w 0x1eda236c3d312cd 0x11b43ea83af1316 0x11b61e988bd10de 0x2baa299c11f03d5) (w 0x441af46398526 0x7543cf855b029a 0x131c169816b0992 0x226a169c2c90956)))) (q (q (q (w 0x2094358489b865a 0x2482495c57d0d66 0x131429d831f081e 0x1f1c14985310986) (w 0xb243fa84ad0fd6 0x4fc3cf877c927b 0x189c40b81571a8e 0x9cc15686670cbe)) (q (w 0x1c740dc8a070f6e 0xa4c49e87d50682 0x1f8425687eb0f8e 0x14ec18f82c9095e) (w 0x14c426187f5098a 0x1edc1c28bf88f3f 0x1fd4257879f156e 0x1e7e3cf8d1b0592))) (q (q (w 0x1f542e083eb0ff9 0x209c3fa879f0b8e 0x15f42e387d5081e 0x1fd43cf85c10ffa) (w 0x19e40e682a6927b 0x1edc1a985750ab6 0xc3be81291336 0x12b4263816b0992)) (q (w 0x17043fe85c70faa 0x1fd425787e10f3e 0x1e7e49e87c70592 0x8ec56286271a59) (w 0xcb40dd840f10e6 0x189c3238cae90e7 0x21cc001493d9216 0x56423281290efa)))))) (q (q (q (q (q (w 0x21ce0dd832d127a 0x13fc15a86611701 0x12ac23f87eb04d6 0x56408f88730fc2) (w 0xb2426384c3127a 0x19863cf832d0376 0x133e26884cf1149 0x17763fe857d0bb9)) (q (w 0x19843ea81bb17aa 0x1922439c79f0fc2 0x13242d6825708da 0x15ac3cf81bb0986) (w 0x6ec43985dd0592 0x277a236c79f0fc2 0x13262be8257111a 0x1e7c0dd8bd50ffa))) (q (q (w 0x15ae3f586610faa 0x13fc6948a851099 0x1f1c14988190162 0x1e7c0dd856b075a) (w 0x12ac3f586610faa 0x17e22b5c2c908da 0x84c05880d510b6 0x2f543fe88dd0476)) (q (w 0x6ec1498d29027e 0x1e7c27f86610faa 0xb2423684ab0fd6 0x19e4027814c8bbb) (w 0x1f1c36287fd11ba 0x1e7c0dd816b0bba 0x12ac3f586610faa 0x15ac20382c908da)))) (q (q (q (w 0x15ae565825682d7 0xb4c3be85dd8146 0x5ac1d783ad0f6e 0x1f543cf81bb08da) (w 0x21e44c6416b8cc2 0x24644ef42d38b22 0x19864958aea88db 0x151c33cc6b519a1)) (q (w 0x13fc4ef846d0e0e 0x4a40f1446d8526 0x5941198d0c8d6b 0xc164856d02de) (w 0x101c5ef479f82d6 0x266c3db8d2306a6 0x1ce4063879f0ffa 0x1f1c001877d007a))) (q (q (w 0xc7c2b882cf1262 0x5ac2b684c50a76 0x1fac25785310986 0xb3e16487f5095a) (w 0xd0438e81b90ed1 0x14ec3f082cf0faa 0x130c26287f5095e 0xb240b5856d0a62)) (q (w 0x1ce62f68966859f 0x59468682170465 0xb240b5856d02de 0x5be67786b082cb) (w 0x1f843c382170ef9 0x1ff4164816b0956 0x2b120b5c2cf02ca 0xcb412b88dd0c96))))) (q (q (q (q (w 0x14841918c828593 0x209436989df11da 0x190c32383071082 0x25cc12b84d50c82) (w 0x13fc2be879b0972 0x1fac46e8243047e 0x5943fe81bb02d6 0x1341544165859e)) (q (w 0x5ae1398368809b 0x29aa167c0350271 0x209447444d5851a 0x78a3b4c55f0dc6) (w 0x14242dc479f839e 0x163c5e4485b8826 0xf6c3a2487382ca 0x10641c4487984e6))) (q (q (w 0x1c7248cc293069e 0x1bb432583410d26 0x1c760b287f90ac6 0x2c3c495c15d0d79) (w 0x95c171817709ba 0x15f425c88e30b26 0x1b8442086e3104a 0x158c376864b167a)) (q (w 0x24c623281650ff2 0x12ca49ecab90915 0x14e40b284831262 0x1fd429887d50e3a) (w 0x2c6a498c4c3098a 0x2c6c12b49558bb6 0x9dc558c5db14d7 0x12e415982b50082)))) (q (q (q (w 0x55a55bc07d0f36 0x129c32b813f1636 0x12e42628385053a 0x131e14687eb098e) (w 0x195e09281b102b1 0x131c4dd83870f8d 0x131e25c804105f2 0x2ac2565cd4911e5)) (q (w 0x1edc56587c70176 0xac4135827304ee 0x1f40478ab7098e 0x12e459e80d501ae) (w 0x180c325857d0f36 0x1bac4b586e11082 0x1fac25487e10cae 0x1fd4298871d0a72))) (q (q (w 0x1bb431384c3098a 0x131e0b287f90ac6 0x131a33ac6750665 0x131e43987d51262) (w 0x21ce05a809501a5 0x24c60a1829b1515 0x131438ec71d0a75 0x19b2558c5310986)) (q (w 0x110c1eb83e705fe 0x1a1455887d5088a 0x35c020807d0046 0x21bc15982b501aa) (w 0x1bb4375860312d6 0x1fe43cd84b90ace 0x131429d831f02ca 0x131c3fa85310986))))))) (q (q (q (q (q (q (w 0xd1c47087b6898f 0x20144b482b107a6 0x25a6207829312a6 0x24962b389250dd9) (w 0x1112558c1650ff2 0x2ade19382b505be 0x105c4b88b1b18d9 0x2f2565c79b0972)) (q (w 0xac458d82970bea 0xe041358ca904ae 0x2cf4565843f07a6 0x1f1c55887b706a6) (w 0x189c32584b912d2 0x1f404786e11042 0x1bb430180d501ae 0x1bac4b5886f156e))) (q (q (w 0x1f540b287f90ace 0x1fd426387fd0b8a 0x1a1401f85d68f6f 0x2c640018b210efa) (w 0x102c209840f1732 0x1f8403e879b0972 0x2e1458d8b448efb 0xc844dd85830c62)) (q (w 0x195c3be8b1d0886 0x1edc3f584a90fc2 0x189c325879b0972 0x1b8442086e3102e) (w 0x1bb430180d701aa 0x1bac4b5886f156e 0x1f540b287f90ace 0x1fd426387fd0b8a)))) (q (q (q (w 0x1040118d568efb 0xc7c15982b50886 0x1f455b877d0a72 0x25ac43780d501ae) (w 0x159c37686eb0c06 0x12e426285c50faa 0x1fd4298879b0986 0x131c3fe81650ff2)) (q (w 0x59437887f88973 0x131425c871c8a73 0x1c763fa85310986 0x21bc22283d31a75) (w 0x1c743ea85670dd6 0x131425c853b063e 0x1fe43fa85310986 0x59626387fd02ca))) (q (q (w 0xc9c13781150889 0x12e611f8b64822b 0x5960b281bb0a71 0xbec261c5050a41) (w 0x2d405d85de898b 0x14c62c08592898f 0x17a229cc5071371 0x15f44ef458180a2)) (q (w 0x1df61f084448e3b 0x1e6e121823f11a9 0x1c3a3dbc34919bd 0x12323e3c1eb0242) (w 0x1504244448d827e 0x1f8627f89df0fab 0xada3f5c0bb01a5 0xa6c1c647f58172))))) (q (q (q (q (w 0x2c723fcc4c70bbe 0x1b6a3fec2c10832 0xc0443b43bf877e 0x25a620f83890db7) (w 0x14ba17fc2ff0db5 0x1594371886b0692 0x1b6e1a4816a8a5f 0x5aa558c4190581)) (q (w 0x63c0a24acb90d6 0x5520c7c15502b2 0x2bae05d838d0086 0x1fca590c15b0289) (w 0x6ec0ab4b458a3a 0x55467081569793 0x12ec260859297bf 0x31b658d86f097f3))) (q (q (w 0x7aa657c12903d5 0x195c3cd412d825a 0x9d41478cfc99bf 0x2b260dd8ac899df) (w 0x22b2686cc7d1371 0x29f23f0c7e1150a 0x52c2514a7d82ca 0x185630a818e9a1f)) (q (w 0x344e25d895d0ff5 0xb0268ac12103d5 0x16f41808d1b8b06 0x141c2df4d218b7e) (w 0x6cc0d689b89a4f 0xfb41ed866c835b 0x8f412089b88367 0xb0430d8144847b)))) (q (q (q (w 0x11fa694c28f0526 0x14cc55345ab8b56 0xa54677453389c6 0xc40c24cef84da) (w 0x46c08c820c8063 0x34b614a82b0830b 0x4e269dc4a908f1 0x118469d4d3d89e2)) (q (w 0x1de4427877f1a77 0x5940b84d458eee 0x236e0b288da82e3 0x1b1a49dc1651275) (w 0x5944a446c782ca 0x249e0b289269293 0x2a4a494c1651251 0x5940074a9382ca))) (q (q (w 0x560b28014801f 0x2e7a00cc1650031 0x5944304b9f82ca 0x1d560b2875490c3) (w 0x324a5e6c1651799 0x59431e4c9382ca 0x18f600786a082cb 0x344a6a3c1bb0a45)) (q (w 0xfc42b286e3104a 0x353e0dd88009a93 0x18f600c80150c79 0x16b2170c2e10a39) (w 0x15140f14d5385d2 0x358e05187749ab7 0x7f26adcd5b0b29 0x11ba6b2c11b022e)))))) (q (q (q (q (q (w 0x28c3bf4d6788be 0x35ae05187769ad3 0x35b6124824702e1 0xb026b7c1830b69) (w 0x2b6467b84c705f2 0x97420780a10886 0x35ce04086a09ae3 0x1a52684c2751a11)) (q (w 0x177a6bac0bf0186 0x16ea6bbc0950142 0x10bc31e4d798a0e 0x64c1274d7b8852) (w 0xcd422b4d7d8b76 0x2c3c1274d7f8b8a 0x360e283851e9b03 0xa4c411c8230711))) (q (q (w 0xb6e16d82ac9b0b 0x165e4f483f10b2d 0x361e06180bf0f4d 0x12823a0c7410945) (w 0x27742904d899476 0x20446b883889b17 0x20461a4895110de 0x2eea4a8c0b9151d)) (q (w 0x27fe1a489ff07ca 0x1de2547c081152d 0x277e4ef85b9183e 0x273254bc8470d61) (w 0x144425049cd813a 0x2eee1a0845a8a23 0x35fa60fc42f0ebd 0x2745004d71885e)))) (q (q (q (w 0x363e2e282f29b1b 0x3612175c2eb050d 0x326c23d4d85880e 0x192c36c4d9188fa) (w 0x2634436889a9b27 0x11ec01b8c9a90db 0x134c6924c9b88fa 0x27de4fb80d49a4b)) (q (w 0x36561a483f11b19 0x249a6cbc41f1a11 0x26541594d99850e 0x2c453c89289b37) (w 0xfdc1ff863c9b3b 0x36061218d809b3f 0x301a6c1c1af1b05 0x33f2603c41f0532))) (q (q (w 0x19e43834da1852a 0x368e11d8ba48cf3 0x9925b8cb710889 0x29c4ff4da5946e) (w 0x369e1c3848a93ff 0x36a605f80c30cdd 0x36ae1f683db1149 0x3012495c92b09b9)) (q (w 0x11b414988050a82 0x36b627f840f180b 0x8f26d7c33b050d 0x92410a4db18d0a) (w 0x36d619d845a9b67 0x33f22cbc57d0b2d 0x1f626dbc29b0532 0x13bc3af49ff93fe))))) (q (q (q (q (w 0x34244f94db98b66 0x1cf26ddc0b50692 0x9144564dbd8842 0x29c656881e915b) (w 0x10846824cad87a6 0xcec1d9845a9a0b 0x76c288817088b7 0x36fe6b682150aae)) (q (w 0x29fa6e0caf10db1 0x13fc6024dc3837e 0x37160678cda980b 0x21ea6e3c0b901a1) (w 0x1f3a43dc12904e6 0x115a5ffc7d117fe 0x1f726e4c3130616 0x21b26e5c4ad095e))) (q (q (w 0x36b43bf486d8692 0x28526d6c7790eea 0x373628b85e90342 0x2e026e7ca3b17e9) (w 0x2041084dd18da6 0x2a640af80af029a 0x21ec2a488b69ba7 0x28526eac12910f7)) (q (w 0x21ea6ebc28d027e 0x342243dc12904e6 0xf4c6c64d0984b6 0x376627e8bea9b1b) (w 0x11f243dc0a710f5 0x290269ec4791a7a 0x3624251419b8336 0x278e4f181ea9bb7)))) (q (q (q (w 0x333a299c3d30a65 0x20443754ddd813a 0x270e0e089c29bbf 0x14da4ffc9ff0f01) (w 0x66429e4de18332 0x5c46b682150342 0x37860d08de09bc7 0x14fa466c88d1199)) (q (w 0x33245f84de582f6 0x11ea664c4af08c2 0x11ea6f2cc891bca 0x28f20bdcc8902f6) (w 0x379e2de85b9047e 0x5c243dc34910f5 0x37a62a7858916f6 0xe341c480bb1b2d))) (q (q (w 0x744677ccef0692 0x17e4457882103ca 0x365e1ee80d70bf6 0x35ac4d4836706d2) (w 0xd2443d87df0f22 0x2744d48a4e9bd7 0x107c6bb8c829bdb 0x37ac6f64def8176)) (q (w 0x11ec6618cb29bd7 0x1704532854f08f2 0x1ca659c4af09c6 0xcc016800f063a) (w 0x71408f8481050e 0x14d429f8cbd02fa 0x1124225809d1a0e 0xe1433183ff07ee)))))))) (q (q (q (q (q (q (q (w 0x12bc2b984e30692 0xd8465985a50b82 0x35b40804073971e 0xc740be80b10e4e) (w 0x14d429f8dc51a0a 0x11242258447013a 0xe141b086631b3e 0x1d0c2e085730692)) (q (w 0x332465980730ef2 0x37ac27184af171e 0x111e4ff807386c2 0x1fbc387850b19a1) (w 0x11ec13584a91a5a 0x34540f5811f08fe 0x1a0c2f588c3132a 0x29c1b386870cfa))) (q (q (w 0x153c1e98cad0a92 0x1fdc1a48a651142 0x21ec3f284e30f4a 0x12a45f645358b8a) (w 0x1fbc149893c8cc7 0x48409388c30cc6 0x73c65e867d023e 0x16941b3854903a2)) (q (w 0x1fdc1a483d3195a 0x21ec3f284e30f4a 0x27ca49ec5350b8a 0x9ac3f789ff8526) (w 0x8cc0c18aa70cc6 0xd2449e82f30b12 0x171443d87e509c6 0x111c3c080a70a6a)))) (q (q (q (w 0x10bc229407380e6 0x14d66b686c6888f 0x9ec56f88fb06d1 0x21ee318879a8d8f) (w 0x95a47dc2dd09c1 0x103c0dd88110c92 0x13f45fe87769023 0x16b4174878a927b)) (q (w 0x2fb61968b688f17 0x3732656c1491b65 0x290410a85150186 0x32f625581490492) (w 0x15aa69ec2871a79 0x365c41f4dcd8376 0x35c2fd886b11a6 0x17a241fc7f30f42))) (q (q (w 0x145c250849f0296 0xd7c0058d3c91a7 0x8cc4a588d3059a 0x16c427884ef1a0e) (w 0x27f269ec4610b5a 0x36ea4fec4f11ade 0x60c23f4d6f8176 0x29c6e6883e8307)) (q (w 0x162465e8170907f 0x12ac69e89fd0aa6 0x14145244cbd88c2 0x293a282c3230612) (w 0x1e6c57a4a4988ca 0x2e046a3850709a2 0x18c442086d30d32 0xf5433e868310d6))))) (q (q (q (q (w 0x1dec4368a4907c2 0x103c0dd85050eda 0x19fc36b43d5865a 0x1ddc5fe84fd1702) (w 0x10dc6d681bb07aa 0x1dec40883490efe 0x1e6c69043d58efe 0x176c1c384c70652)) (q (w 0x2bdc158865710e6 0x6ec1a486c7072a 0x26541f0c2731a5a 0x1a0c30186271082) (w 0x2924283c6870cfa 0x26aa33fc76d0ef6 0x32f41e98b531396 0x1dfc0dd874306c2))) (q (q (w 0x341439384610956 0x1dfc1c2867f0eee 0x20fc1ea87750b86 0x35bc6e243d5813a) (w 0x1de43b6877b0692 0x301420c809d0f3a 0x6ec28283d50ef2 0x1cc1a4883f0efe)) (q (w 0x90463e823c87ab 0x19fe46689648483 0x22e04583cd06bd 0x8b21e6c67f049d) (w 0x1b1e0ed894b0116 0x1cc36bcdcd0ffd 0xcc571407387aa 0x20fe1d48d409023)))) (q (q (q (w 0x2912436c5c51969 0xd3c20d487384be 0x23361d58d228837 0x25224e5c58f1a89) (w 0x12ec69249499aca 0x133e25d84ce948b 0x2a4a524c25d1b6d 0x26c3fa4ae39aca)) (q (w 0x2bd614a8d288feb 0x2bd24ddcb291375 0x28dc5fa4af584ba 0x35b4040820e98fb) (w 0x271c0fd8133015e 0x32d60ea8217139e 0x236465ec0b114f1 0x374c5cd4d219252))) (q (q (w 0x75410b89c703f6 0x6ec6908cb49a47 0x2fdc3a987d70e62 0x32f41ca4d21842e) (w 0x372c3ac82731252 0x85c63a85c10472 0x84408c8928997b 0x32f46e280b114f2)) (q (w 0x75463a8bf71a46 0x32f61a48361042e 0x1f8a691c9a902d5 0x35c19685fb1596) (w 0x2b2e1a4840f16d2 0x1e343e7850702d5 0xd2456587d30fae 0x1fb409f8a3e8a0f)))))) (q (q (q (q (q (w 0x2c419685f90422 0x103c6678b6901ae 0x15e428384ab1a42 0xd841d8821703aa) (w 0x1f8a283cd05070a 0x2ca41f04a3f9a46 0x180c3138841132a 0x19f4341825d070e)) (q (w 0x5ac1ca89f30d0e 0x2bf21cac34904e6 0x1ccc5e28b531252 0x6ec1ca81d50eae) (w 0x34141a484ab147e 0x141c2e18239042e 0x367465a4395997a 0x1fb43b1873b1b8a))) (q (q (w 0xe542588dcd042e 0x34141a483610472 0xe5665e85070b86 0x11ec3698abb0941) (w 0x264408f85ff027e 0x12ac2308b5301ae 0x23ec29043e18376 0xe561ca83d48a0f)) (q (w 0x8521eac4211159 0x10a460f45538aa6 0x35b436381708cfb 0x32b464b89291bd2) (w 0x12a447dc1d508c2 0xd2469149f38fde 0x201405889f2947f 0xd241b083850716)))) (q (q (q (w 0x33bc15849f38ece 0x23ea55dc2931996 0x198c09b84a91b0e 0x27cc20c8abb0fde) (w 0x17fc39e8821132a 0xe1406b8d050bf2 0x1d9c3d287f706c2 0x28fc3f284e300e6)) (q (w 0x1e6c12a4073872a 0x227609f889c91f7 0x1ce1ca80730dad 0x1ca1cac67f04a1) (w 0x2c6c0a84073813a 0x19fe05c891682a3 0xa1a48bc5c11881 0x249403949f385ca))) (q (q (w 0x28fe2ab820e80e7 0x2aee2308c8b0cc5 0x13f410a823b0b7d 0x2c425184a50aae) (w 0x2104484838b051a 0x5c2565c40f1042 0x9a2570c92915c2 0x2bf600a8019001e)) (q (w 0x85260fc54f0b61 0x2cb448a4c8b9ada 0x33dc59488150b72 0x26ea48ac6a30e1a) (w 0x7ac12b854502ea 0x1924484828f03ca 0x180445788211082 0x120c06b85fb0bf2))))) (q (q (q (q (w 0x2e1265ac40f0a36 0x195c0ab8ad70356 0x2b2c48586a3027e 0x17e42ff86031082) (w 0x2da406b8321064e 0x32d43bd87770eda 0x150c48a4cb5881e 0xd3c4c0891584be)) (q (w 0x146c2078483196a 0xd045b786de996b 0x17ec38a88af102e 0x2d4c06b81a90372) (w 0x1ec43b887af0252 0x2bac0e78d0c8dbf 0x208448581e70bae 0x17fc0d581b1115e))) (q (q (w 0x35c5a985fb0bf2 0x2bae3e787d30252 0x2dbe09488af03d5 0x32f606b87e50bf6) (w 0x120c5758ccf990a 0x1e04642877495d7 0x2bae03986df15d6 0x1dd450ec1291439)) (q (w 0x333c3c04cef8f9e 0x2bac2a58cef190a 0x1f6236fc0730dbe 0x32d436f85c10b8a) (w 0x12b465e87808dbf 0x20e406846df8dbe 0x2d460c81e69073 0x2d441c4aeb83a2)))) (q (q (q (w 0x4bc086483986a2 0x3392086c12d03d6 0x1e6c128412d915e 0x1ee465087d6825f) (w 0x2dbc4c94c198ffe 0x32f66e687e3196b 0x1b7c65e8dcd0efd 0x2e3c65183b08dbf)) (q (w 0x21ea651c91709c6 0x16fc67b887b8642 0x21042078ceb16d2 0x35c30186a30bf2) (w 0x333e0d588a4997b 0x17ec4578d151979 0x13f43d087f301ae 0x375c4c84ce597fa))) (q (q (w 0x3394677c1bb13f2 0x33961c284371946 0x2e3c6518c851991 0x328e25585c109c6) (w 0x3062664c28d121d 0xe146728ca307c2 0xf8636f84ab00e6 0x103c65e89c516d1)) (q (w 0x118425484e302f6 0x2bd24e2c7a50fee 0x2adc5b481950776 0x27e4196899112ce) (w 0x34544e287ff0376 0x22bc4ca86d30d46 0x35c2fd85ff0c06 0x2aec63941958fee))))))) (q (q (q (q (q (q (w 0xff436b84a909c6 0x1cc3dd81950fb2 0x1dfa0cac6df07c2 0x3284651877519de) (w 0x6543c087710956 0x65636f8073070a 0x23021f0cd8b0885 0xd41c146d78d46)) (q (w 0x2716142859d0dbf 0x2bd658d879b111d 0x5c260cccab0885 0x1d940ca4ca38292) (w 0x14d646f8534832b 0x32ae21780690201 0x32f61fb83ff18fd 0x3396277827f08fd))) (q (q (w 0x24d649a842117b1 0x1d7a347c68f0711 0x24525ecc3f90802 0xe2c221834f065a) (w 0x180c41086a3081e 0x192465449158bf2 0x34166e38cef8c02 0x17fa690c2450729)) (q (w 0x35c1988d239b36 0x215e1e988568663 0x274a692c1b70f35 0x8ec27e84a5105e) (w 0x2b2c2a188150b72 0x20be4208821081e 0x274e1288d2504ad 0x1e8c1a78cdd0cd9)))) (q (q (q (w 0x208420783090716 0x337617282889597 0x2852692c1cf03c9 0x5d412b4d299b12) (w 0x4146114d3d83d6 0x5400c82629847 0x3506142827f05aa 0x1d5400c82670701)) (q (w 0x351616a8015001e 0xad4159826f1b41 0x97412f83889a8f 0x1e8c1808b5e84bf) (w 0x84a180c38f10fe 0xa5440c4b5f80a2 0x231c12180f69acb 0xc84601834f19d6))) (q (q (w 0x174c30a40f7881e 0x35be04d81948c2b 0x2a126c4cae913a5 0x35412a81570162) (w 0x1bb432586030c4e 0x1dfc10c85630376 0xb641584a858f02 0x2ec6c44d8b8582)) (q (w 0x365e05d80d49b13 0x35926cdcb070efd 0x5cc3cd4d658176 0x2ec128853515d2) (w 0x192c30180d50162 0x65410c85630dda 0x1d6c393876d0ef6 0x20526cecd6f0f02))))) (q (q (q (q (w 0xc0443f838b032e 0xebc621878e8603 0x6ec482438b8b86 0x2adc07b8442902b) (w 0x103c594896b10de 0x208442083009b43 0xebc48b838a8603 0x2b2c49e887e8717)) (q (w 0x2084207876d0ef6 0x192c40b8d891082 0x110c35186990d2e 0x103c3b6877b065a) (w 0x1dc41c587750132 0x35249ec08f00e6 0x2c6a180c3010bf2 0x36261288acb847e))) (q (q (w 0x4fc324862502ae 0x2084420882f1b42 0x36266c48256905f 0x2ec574882f0c82) (w 0x103c3b6877b0602 0x24f43bf8483095a 0xe2c3ba80990122 0x23c6ce80730ee2)) (q (w 0x110a0cacd6f032a 0x199c35189b3070e 0xcb40dd881515e2 0x157c5e88966905f) (w 0xfe4200863c927b 0x148426b853897a3 0x19b40d683290a46 0x110c56b8b36835b)))) (q (q (q (w 0x76c50944d799ee 0x154c10a85b10b5a 0x129c18e80548a73 0x23c47040558546) (w 0x7aa2a9cb6f0e92 0x2db2441c7491106 0x2942ed48e1860e 0x2cde1448c769427)) (q (w 0xdea47ec8fd03d5 0x2aea5b6c3f906aa 0xe2255dc4e30952 0x5f429d4d6f8a8e) (w 0x2b41c04d9d89d6 0x64007801504ce 0x36b62778d4105aa 0x208435a854b1211))) (q (q (w 0x36de35786a50bd6 0x83c09f80b110a5 0x348c06b4853841a 0x2a3411285d69a47) (w 0x278e4f180d69b77 0xdd423c4dc58136 0x17562ea82b29b8f 0xdd46a0858705e5)) (q (w 0x138c5fe8bf10a1e 0x2d9c03c4dd3922e 0x154c35a85510a92 0x154e094881707fa) (w 0x15943768603142d 0x334c4cb82b296cf 0x1ddc25987790f3a 0x37ae2a8837a932f)))))) (q (q (q (q (q (w 0x14ea618cc3103d5 0xcd46bf8ded8632 0x11fc16783809be3 0x154e4578552859f) (w 0x1e8c32b80d91371 0x182c410890b01ea 0x2e467a85f90bfe 0x1fdc3d28421048a)) (q (w 0x4ac13b846e81b3 0xe3c52c8a8c81eb 0x11be14988211186 0x182e1fc840118f5) (w 0x1b7441e84e91a89 0xff460e8b368f47 0x2cde04d8b6e94b3 0x37126a2c0810159))) (q (q (w 0x16942ad4df38252 0x153c62945a583f6 0xbcc5fb88a1171e 0x2962450c4af09c6) (w 0x154463b4c538aa2 0x30342d8885d1beb 0x114a6fbc1f30156 0xd1c19a826b1b0a)) (q (w 0xff461c87a302fe 0xcd42234c39875e 0xb418d8074888f 0x21744088453020e) (w 0xcd465384470a5a 0xff43d1883d02fe 0xc6e1fe8df682ff 0x20120bfccd502fd)))) (q (q (q (w 0x114c63b8407068e 0xacc158831f04d6 0x17e42ff8821132a 0xa4c61c808f01ae) (w 0xebc1fe85731b96 0x1e8e2578ca08a5b 0x20f61d783fd18b1 0x2a7e2c38a9f16d9)) (q (w 0x30342d884731be9 0x318463b447387fa 0x2db61fe8d411b5a 0x328262cc2d504cd) (w 0x2b82239c3af08e6 0x10846af4ae199aa 0xc9c19082c098c3 0x357e0ef8194994f))) (q (q (w 0x1de26c2c09901a1 0x7040134dad832a 0x23c3b24df582be 0xc9c1f484449bef) (w 0x37ee0d582549bf3 0x37f656b863118d9 0x2ec32b8ae915e9 0x189c301876501aa)) (q (w 0x1f4c3c685630dda 0x37fe0588cac95eb 0x365c700cae901ad 0x1bb43018b1d18da) (w 0x31b62b186e11082 0x9a6fdc2431bf5 0xe0203bc0770312 0x5c2553caa703ee))))) (q (q (q (q (w 0x9ac6404e038382 0x8ec6ba82149c0b 0x274c56b86309c0f 0x5f40e34e0999ee) (w 0x11b42a18c04838f 0x2c26584876488db 0x16c2602c14b0419 0x7e43a14deb9bd6)) (q (w 0x21044108c1883f3 0x1bac43786e11833 0x21045948b1d1bfa 0x1bac4378cf70dc2) (w 0x2b243f94dfd8ac6 0x208412f8dfc9593 0x37d212fc5630dc2 0x103c12f4df580ce))) (q (q (w 0x1c1c345890884bf 0x103c2218b2d05f2 0x2cb60d882569213 0x14362dc81970a19) (w 0x5c22dcc5cf0c9d 0x30241584dfd8312 0x30264028293068e 0x102620483d9087d)) (q (w 0x2ce61ec83e91671 0x33aa705c01504cd 0x334c3f44e0d89fe 0x12f45a24e0f897a) (w 0x21244024b458976 0xb9423c4e119042 0x2b2709c34305d2 0x35c46a040838106)))) (q (q (q (w 0x9f40dc8d5c9c2b 0x19b433b864d0666 0xac415982d90c52 0x19de20f84190c53) (w 0x106405d8ac319f9 0xd1c681880519b6 0xb641358df706fe 0xed466582b30562)) (q (w 0x1bac301882112d6 0x159c14986ed0dc2 0x1f4c3c6855d070a 0x2ba45654d0384be) (w 0x192c06b879304ae 0x2b2e2b386ed0c06 0x2ba42ed80b501a1 0x1e4c12b823f1636))) (q (q (w 0x159c37686030c96 0x97c68187d09abb 0xd3c59786289a07 0xacc33b88050a8e) (w 0x154c3c887df0526 0x1b8c28d825f00e6 0x230c41086ed0c4e 0x159c375896b0dc2)) (q (w 0x93c11f8ab88c53 0x195c15881a904ee 0x1ddc4cb8ccb1516 0x18a43b6877b0f3a) (w 0x189c32585c50aba 0x1b8446188210dda 0x340c2b386eb12d6 0x1de42a987dc8c53))))))))) (q (q (q (q (q (q (q (q (w 0x340c2b386e30c52 0x60e0c182ce8c53 0x1e543f48d2d1595 0x60c167c26b1c0a) (w 0x31cc6c7854f0aa2 0x1bac4b5862909c6 0x60e68183fd0ace 0x2cbc55c85df0ff9)) (q (w 0x2a34707865704ee 0x18a616c845f1262 0x35413e80bb0b71 0xacc16c86291586) (w 0x19941498ccb1902 0x208437686270c06 0x25ac37088411186 0x19de03985670dd6))) (q (q (w 0xe1c2638d8b1a8d 0x35403e841f0832 0x1f74561876518da 0x180c33b87950fd2) (w 0x159c375896b0dda 0x15441678aa68cef 0x19dc2718c731b1e 0x60c2b386eb12d6)) (q (w 0x60e68185c507fa 0x9f4167c4c70ca9 0xb6433bcac301aa 0xaca3fecc810566) (w 0x1f8c6658c810c52 0x210441086ed0c4e 0x230c33286eb12d6 0x18a614985670dc2)))) (q (q (q (w 0x13844cbc17902b1 0x29346348ceb05ba 0x6ec27f86390612 0x210436986650c52) (w 0x1b8437486271186 0x60c2c785670dda 0x119403987fc8613 0x25ac37686030526)) (q (w 0xc242b386650dd6 0xc2458387ec8613 0x30c10a41838306 0x18a62db8cd28613) (w 0x20c21a8c35119ad 0x1ff627f88c31082 0x56c0d785071b05 0x6be700861882b7))) (q (q (w 0x1e4a283c1950305 0x97c3e78af5047e 0x2b2e6cb8aca9063 0x1e4c11d89870429) (w 0x159c376860315eb 0x7540c18ae10292 0x141c41883fd0b8a 0x31b43ae8aca98db)) (q (w 0x31b62b386ed0c06 0x154427b8cc30701 0x6ec0ac4cd7830e 0x1bb43018aca9a07) (w 0x1b4c6c1cac90ace 0x2c9463685670dd2 0x31b62b386eb12d6 0x2b82184c14b0611))))) (q (q (q (q (w 0x2c2a6c5c16d02d2 0x6bc656818f1252 0x120c06a80b10176 0x159c37686270c06) (w 0x33d43988b0b83aa 0x141c3a9878d0306 0x97c2b386ed0c06 0xa1423f425f9bee)) (q (w 0x138c6f085109c0b 0x360a6f0c4610952 0x159c37486d30cca 0x60c6368de11b07) (w 0x38126f0c5071252 0x17146c14e05826e 0x1cea6c1c25f1bc2 0x33d40ac81bb1616))) (q (q (w 0x1bb430186270cca 0x31cc58a811f0ace 0x97c28383fd1b06 0x97e6fb818318da) (w 0x63c3088ce104ad 0x35405d81af1c02 0x192c30186271586 0x97c3a385670dda)) (q (w 0x141c0ef84650906 0xac20c1c18318da 0x19546a6827d0cba 0x48426385db0f36) (w 0x2d405d8293024e 0x248440c83271b8a 0x37cc3c887df081e 0x1f7212fc0730526)))) (q (q (q (w 0x97e12f85079be6 0x562585c82f0fd9 0x8960dd8639044a 0x97c636cdf30f9d) (w 0x33866f987e484bf 0x2562585c5c11615 0x131c160834f07b2 0x2b5c51e49598132)) (q (w 0x1a8c669823f0cae 0x180c4618d4d1216 0x256406b85f90bfe 0x248440c8321064e) (w 0x1e743b6877b081e 0x97c3bc87770eea 0x154c047899284bf 0x33842e2852d1872))) (q (q (w 0x1aca296c25f0306 0x1f943ff8639166e 0x2cde64281830aa7 0x12c459b85c30aa5) (w 0x141c12f81830a5a 0xcec62a8c088a5b 0x17fc31e8821132a 0x1c9c06b84470bf2)) (q (w 0x1b7461c8c61011e 0x170c1d78ca10962 0x14b43c087790f3a 0x97e0c1825f07fa) (w 0x208442080f501ed 0x17ec2fc881701ef 0x206405a895901ae 0x103c4908321064e)))))) (q (q (q (q (q (w 0x1e943fb87e508be 0x146c14981830fb2 0x3545e08a8c888f 0x29e410680b1027e) (w 0x75466a8ae11ada 0xddc1b685a48a5b 0xddc549436d8a5a 0x331446f8a830a5a)) (q (w 0x103c40c80b1042e 0x1cc2296c25f0526 0x33140ea8c6106da 0x118c2968753042e) (w 0xdb612f84470526 0x29e4549837715c1 0x331420788190162 0xdb43e78757042e))) (q (q (w 0xdb6149825f088e 0x60c3ec85e50ffd 0xdb425882390526 0x2654604436d84be) (w 0x1b5c2fc85ff1042 0xc9c4ac80d70c06 0xed440c89210642 0x1f643d287f7081e)) (q (w 0xdb414983850b82 0x17341b643778306 0x256406b436d86ee 0x17e43d087f3088f) (w 0x11bc1908327065a 0x14b614989211032 0x2484296832d0fc5 0xa4c10b81d5081e)))) (q (q (q (w 0x6ec6b086388a5b 0xdb429687cf0fae 0xc021b6c25f06ee 0x23c04c8a930162) (w 0x14b61908b8486ef 0x1a8c32b8dfb15ae 0xc9c420890b0c92 0x17e42ff86010c06)) (q (w 0x103c1bb80d716d2 0x1fa43ca851b042e 0x1fbc3e887dd0eb2 0x12c411c43778306) (w 0x60c3f7825f06ee 0x1fbc3e88b0b06da 0x2a4a1b6c18306da 0x1a8c0478603130e))) (q (q (w 0x22921bbc44316d2 0x380466f4553847e 0x197430186271a9a 0xa4c40c80bb0cce) (w 0xacc18f8de28b4b 0x1e9440c80b10b4a 0x1d9c66a8d8b0fee 0xa4c630873d03aa)) (q (w 0x18a412a45a58306 0x199c32e864b1186 0xb0426389048bcb 0x1794640826f04ee) (w 0x106461187210372 0x1cf42d28407083e 0x1e941b683fd18c2 0x1f9412f84b30fee))))) (q (q (q (q (w 0x16960c187ef0526 0x1c84159810518e1 0x29fc20385e50e7a 0x1ffc0dd846d18c2) (w 0x1f943f782930b4a 0x16961b683fd0306 0xc6c3c7817f1941 0x97c2d283af021e)) (q (w 0x23ea0bfc36d07fa 0xca419184d10c62 0x1c24634851f19d6 0x230c35b864b0d9a) (w 0x6ec27f86390d76 0x1fdc3f287ef0ffe 0x5fc2e185c50f4a 0x6540bfc18306da))) (q (q (w 0x341404c830084bf 0x245406a436d8172 0x195c3cd89608b4b 0x1a8c30186271c02) (w 0x32b457083d3087e 0x1cf42d280b10176 0x120c20781d506da 0x1f943b387f70f4a)) (q (w 0x5fc12f81830a36 0x60c41787fe84bf 0x17340c187d904be 0x26ec2c18b8484bf) (w 0x1e6c0e782a686db 0xdb22f2c1b11636 0xdb632588411bf6 0x1a8c34b826f051e)))) (q (q (q (w 0x103c221891f1242 0x1a8c1b686968c53 0x2b5c0d5852c86db 0x56432b8df90886) (w 0x1924420892d10de 0x4ba296c6410c8a 0xc9c1b68ad70c62 0x4be20786290642)) (q (w 0x4ac6d0436d965a 0x192429688211082 0xdb4296c40f0c82 0x5fc24185a5016a) (w 0x60c3f287f70f4a 0x60c3ec825f0a36 0x12b411c819484bf 0xdb612f85c102fe))) (q (q (w 0xcb40dd8aed155d 0x1ade36989951216 0x35d40a48929138d 0x914107820d0e62) (w 0x85c0ea8b950476 0x1d4c3eb81bb032a 0x1b5e12f836d02fe 0x75410780b10b49)) (q (w 0x8ec0ca8483042e 0x14b4097470982fe 0x2d43d087f30fc6 0x2e542d281bb0362) (w 0x65438481d5042e 0x222a097c17f0906 0x4bc36b452d8e92 0x652097c25f06da))))))) (q (q (q (q (q (q (w 0xebc087838b0636 0x97e097817f0b86 0x234a18dc31b0f1d 0x52c6c38cad00aa) (w 0x307c0238d050e7a 0x2ac0f981ed0f4e 0xff41c2808f0152 0x2c52023c183032a)) (q (w 0xff460685b119ae 0x2ec0d7814480ab 0x24b450180d502ae 0x24a412b818d0c8a) (w 0x120c02381bb00aa 0x1ffc3b387a5025e 0x60c0bf8195096e 0x2c429a404784be))) (q (q (w 0x280c67a80d50e7a 0x8c40dd82570c8a 0x5fc0ca8047157a 0x60c3ff812f07fa) (w 0x33bc67a404784be 0x95c6118a9480ab 0x18041808649080e 0x2c46c380d5003a)) (q (w 0x1e9424181d5195a 0xff43b38ae10a36 0x15439e81950306 0x4bc0c1825f02fe) (w 0x24a451c4047808e 0x20341068c050292 0x7543b38b950476 0x3546ff873c83db)))) (q (q (q (w 0x191404c8a0301b2 0x24a412b856b031a 0x2c5206cc1d50ece 0x1cf408f8d870156) (w 0x2104485893502b2 0x3542fc85ff1042 0x22740ab436d8162 0x17fc300890b0c92)) (q (w 0x191c4e9438b8376 0x2ba408f81591216 0x35404780bb162a 0x3641b6838b01ae) (w 0x6ec0ea87f70f4a 0x1ffc3f281950306 0x97c02381830b8a 0x2d12023c17f025e))) (q (q (w 0x22da06cc7f3065a 0x4a41398ccd0a96 0x5fe0558a74825f 0x18fa1b6c8b51669) (w 0x14d600a800f0032 0xe7a2d2c12f0fbd 0x16fa36bc3530752 0x84c6a1823b080e)) (q (w 0x12fc25e85688427 0x1c2644685ba8ad3 0x1ed22d2c5a50ef5 0x22761fe888b924a) (w 0x33e466284af0b49 0x1fda2d2c5c5097e 0x2742d2889d913a 0x112e1fe844b0f6a))))) (q (q (q (q (w 0xeb41d4888b0fed 0x17143e2844b08a6 0xeb444e444b866a 0x17142258a531afe) (w 0x2746e6444b8f8a 0x222e1fe87b50b4b 0xc7c3fb88d70a39 0x222c22a8457075a)) (q (w 0x32aa44ec4bd0976 0x91438d8737018e 0x1b4c2dd8c630476 0x157c37086e91082) (w 0x130444e85c30fee 0x2f1c36c489d897a 0x6ec185851f074a 0xeb42e1888b08a6))) (q (q (w 0x1cda445c4bd0976 0x318c122871b020a 0x1ba442086d30b76 0x12f4260855f0dc2) (w 0x1fcc44e888b0fee 0x2d8a225c7c50896 0x143c54e471b84e6 0xa7c24387e89117)) (q (w 0xfc43da86d7051a 0x1b8441288c31a26 0x12fc25e855f0dc6 0x20942c9489d8ff6) (w 0x6ec28f86cf116b 0x22de25e84c10976 0x1c6e38d8a1f1601 0x1c1245bc8b70ff5)))) (q (q (q (w 0x101245ac5bb116a 0x91439b80c713d6 0x164437988410b76 0xcd42e3845307a6) (w 0x130425d88b70fe6 0x1fec16682c3097a 0x112c44e87f7075a 0xfd43aa44058f8a)) (q (w 0x18fc60e8281050a 0x27ac36b8c4b179a 0x112e1d6875d06a6 0x130425d824512c5) (w 0x8ec45a47558ff6 0x13c6248559042a 0x130425d863f0192 0x114a027ccff097a))) (q (q (w 0x11f417882e90ada 0x28c0f5811f08fe 0x3302174c2170ef6 0xeb41d28d430daa) (w 0x1bfc2f582e8913b 0x14d4141889d0b26 0x31c43e8c6f0aaa 0x1f7c02787550e6e)) (q (w 0x33fc22587b50e36 0x1fec26084bb075a 0x125458f847c809f 0x85409f848f0fd2) (w 0xe941d0828d0ab2 0x1fda174c4bf097a 0x112e3fd804f1a92 0x1cdc12284bd1829)))))) (q (q (q (q (q (w 0x112c3da89eb018e 0x13e3fd804f0fee 0x1f12225c0f301a1 0x14d2027c405009e) (w 0x2b82247c3f707fe 0x8540a48ac90b8a 0x210436985bb0476 0x1d742b186e10dd2)) (q (w 0x1c6e0ea84bd0982 0x158c1228ba50dc1 0x12f426080c70e6e 0x1b846d182148eab) (w 0x1fa42b48563027e 0x75425e84c10e36 0x83a2b4c48f0eaa 0x8642e284e31a02))) (q (q (w 0x12ec09687df1592 0x16ec11d877b0aba 0x1b8437488410da6 0x26c59885630dc6) (w 0x12f426085690ef6 0x1014027848f0f8a 0x14d66a98534825b 0x15a61d08c6f0aa2)) (q (w 0x14d62a883590a69 0xe7c38dc28d0ba9 0xc7c2b480b10a6a 0x1fdc1d685c308a6) (w 0x1014027848f025a 0x192c654404f8f8a 0x16fc202c70d025b 0x1cdc25e848f848a)))) (q (q (q (w 0x1f140278407085a 0x304064863e809f 0x1cdc063820e8a6b 0x2ca42dd84170476) (w 0x156a2b4c4bd0982 0x11842548c971bd2 0x1b4c24380d90fd2 0x158c37086e91186)) (q (w 0x75425f84bd0eba 0x84436a8574890f 0x75410b83ab14f2 0xe9c2038b288aeb) (w 0x121c370828d1082 0xd4c2ba87f70ac6 0xa3448782e8890f 0x8ec1d083a50aaa))) (q (q (w 0x25ac59485bb080e 0x1bac31388c31082 0xedc2b186ed0dc2 0x121c25e84c10fee) (w 0x6ec5db42e98fa6 0x27d40998d6d0e6e 0x27ec53c87f31252 0x1d74174821717ee)) (q (w 0x123a174c7d3097a 0xba40638737082e 0x1f4c00187d3097a 0xa1468542e98f8a) (w 0x20ac3da83d306a6 0x14d439b8417190e 0x121e26084bb018e 0x23c42083e313a9))))) (q (q (q (q (w 0x15d454985690f6a 0x7543ae84bb042e 0x1b8c4128b00891f 0x121c24787f70ac6) (w 0x1f4c17487fb0006 0x2d9c3bd42e98f8a 0x2dda243c04f05d2 0x2c42038c1d07a6)) (q (w 0x303c1d1839f0c7e 0x123e1a983ab1452 0x21ac5c783d306d5 0x1fec2fd87f30556) (w 0x321c06b8bed16d2 0x28c09787df0976 0x14d63fb84bf0ef6 0x1fcc4358af9171d))) (q (q (w 0x35c1c587fb0bf6 0xe9c2ac83471336 0x101c20b8737018e 0x28c09787df0a6a) (w 0x1dec25f848f0f6a 0xcb467445358fee 0x1fec1e98b8e8ad3 0x15d625d8c87087e)) (q (w 0xf4c1f18b8f0ff5 0x31c1d3834706ce 0x15d420384170e6e 0x265435189b30fe6) (w 0x17ec2ff860310d6 0x28c09787df01ae 0x12fc29a848f0f6a 0xd9a247c7f70ef6)))) (q (q (q (w 0x21ac1e98535921a 0x1f7c2fd8b8f115e 0x28c25f812f01ae 0x339a2bac77b0f6a) (w 0x259c4e4869d0da6 0x12f415f82bb057a 0xf943f9832d0f32 0x1ed44cd87fb0aea)) (q (w 0x105c39b80c7186a 0xaee146877b080e 0x2ca215ec5c11ba5 0x12ec5e942bf93e2) (w 0x12f415f47378982 0xeac48b42bf897e 0x277406c45758aea 0x15d43f9832d0886))) (q (q (w 0x1cdc3fd82bf0fd2 0x1fdc247828d0576 0x21444628b2681b3 0x227a15dc4bd0252) (w 0x121c06c42bf8376 0x1f1402787d305d2 0xba62668c86809f 0x121e3ed85c71001)) (q (w 0x123e59782fb1add 0x15d60538c2113d1 0x3e4043822101c5 0xb3436e8344810f) (w 0x1cde3dd80e3858e 0x1f2c46780f918dd 0x414229873700e6 0x33e239bc3f708aa)))))))) (q (q (q (q (q (q (w 0xb1c16683450a56 0x161c1fb87558b5a 0x161c3aa87368f33 0xfdc22a810508a6) (w 0xacc1478d468e6f 0x1bac048809912d6 0x363c3d885630eca 0x60c3da8785068a)) (q (w 0xb1c1dc82cd00e6 0xd1618f83f70b0e 0x233c07c84d50749 0xd1418f80e30f5a) (w 0x114c22a81050e6e 0x249439b40e387ee 0x82425040e381c6 0xd1609686ec81f3))) (q (q (w 0x135603987970e5d 0x21e63780870b61 0x11542c384d5119e 0x21a26ac0e307ee) (w 0x233c1fb84550b0e 0x1cde1a08798810f 0x13fc28e812d0db1 0x13dc3e48c430f86)) (q (w 0x16b4265818b0e6e 0x21c3e5872f0b62 0x114c18f8587058e 0x135403980e307ee) (w 0xf44117883489ab 0x60c1aa86e70ee6 0x1eb227bc3f70b0e 0x16c427b872d0eb6)))) (q (q (q (w 0x21c1fb80e30b0e 0x1fd43d644f789aa 0x20c1e847378e5a 0x1cdc1aa86e7183a) (w 0xfdc2c384f703be 0x20e04384d501c6 0x1b9c1e882211069 0x8861fb858706aa)) (q (w 0x310c3d981bb14f5 0x15cc295878b0f72 0x1eb43dd85ad08a6 0x20c2d882210e5a) (w 0x38c1fb8587010e 0x2c464a408389aa 0x46c08e855a810f 0x886029821481c7))) (q (q (w 0xf463b880730ee5 0x13560c180730cd5 0x5c00680130ea2 0x14ae039874c89ef) (w 0x2b437347378ea2 0x1d561a983a9107e 0x16ea3c5c2731669 0xc5429d47998faa)) (q (w 0xda426585e08fab 0x178643588170b6a 0x118425381191945 0x1b240398c7e8feb) (w 0x20d621380829057 0x227635186031655 0x227e06480c104c5 0x852348c1b10d21))))) (q (q (q (q (w 0x26e245ac1d51b0e 0x127a45bc007161a 0xdea462c4610956 0x30ea467cd4107f6) (w 0xfcc45248d38ab2 0x11c623880d491af 0xd6c0ee80c10119 0x994133839e91bf)) (q (w 0x24360828cb0920b 0x21da48ac4ab08f9 0x6ec46e491f9bb2 0x1ad407a8d50926b) (w 0x187431986a50cae 0x36dc07b46a588be 0xc9c442845f0d4a 0xa4c40c80b51242))) (q (q (w 0x2c44fd8771081e 0x1ec43da87851032 0x1dc46dd8293081e 0x206405887b113f6) (w 0x111a07bc293081e 0x3dc11d8d4d0bf2 0x248440c8321064e 0xa4c20787b50f0a)) (q (w 0x1c342f28af081ef 0x18a419089bb0c62 0x1e1409489890d22 0x209c1eb882d0f6a) (w 0x6543de840f0afa 0x8aa223c7b303be 0x85c2bc8377095a 0x103c3a684470ee2)))) (q (q (q (w 0xe1421b83b10f66 0x83207bc7b101ee 0x2e5411d89fb1756 0x85c50687b90376) (w 0x1ebc6f9877103aa 0xb02115c7b101ee 0x9bc2ef85091232 0x323407a8ccb19a6)) (q (w 0x187440b88211186 0x1ad21bbc45f0c3e 0x9dc3578d510bd6 0xa4c22f89e71822) (w 0x1a92223cdbb0252 0x14ec27e8cd31186 0x1c541a084470996 0x195c0ac81a90372))) (q (q (w 0x8943dc85c706ee 0x1e140948dbb0286 0x23c4a442258f6a 0xdde06a80d70162) (w 0x192466985b704a1 0x17e430088c308de 0x1dc40ea821706ee 0xa4c630872d044a)) (q (w 0x1ebc3d8822b0f66 0x212466d40f781ee 0x17ec2fc88af1042 0xad2112c09b01a2) (w 0x5aa115c771136e 0x128a223c12f0a8e 0xf42237c119023a 0x3102314c7730306)))))) (q (q (q (q (q (w 0x12bc61546a58b8e 0x43c36287369093 0x30440bb81528e6f 0x205c3768627024a) (w 0x12ac69449898dc6 0x275627186629393 0x47408c80130e81 0x27761e988ec8e83)) (q (w 0x109216dc2df05b5 0xf4c4ae44258bce 0x45c23d45e78706 0x209447749e9823a) (w 0x179a4f8c55f0dc6 0xab22f3c26b08d2 0x1f1a156cb2f0522 0x287e3ae8747014e))) (q (q (w 0xb5251cc4ef08fd 0x138c23f4a7b86b2 0xb52549c11d022e 0x23a254ac4310866) (w 0x101c3a748e990ca 0x2a7618582a88e9f 0x21c608e811710e1 0x13e2557c0430be5)) (q (w 0x95255ec47b10e2 0x6ec4d98ac998ce 0x2bc64b8879a95db 0x6dc171875d0e8e) (w 0xcb42db8b810a3a 0x1ba4369893d1146 0x5c00687a70ace 0x29ec5da41b78026)))) (q (q (q (w 0x3400b84a7053e 0x147608e81190026 0x13fc129c1bb04a5 0x4c00b800d0cf6) (w 0x129c1468aec8ebb 0x94a49ec11d0232 0x1d763ae893d09fa 0x1c9249ecd190c81)) (q (w 0x46408d824516b6 0x2bb63ae8a7b8476 0x19a40dd86b70d11 0x1d6457687410956) (w 0x6dc009800d002e 0x19ca0dbc8850eba 0x5c00681b714f6 0x19ea0dbc75d0026))) (q (q (w 0x97c2954689910a 0x45c0b08abc84bf 0xb342c6452b823a 0xd4c0b688cd01c6) (w 0x111e05184468eb3 0x27423aec9250f4d 0x158c371886b104a 0x2af60dd8b5293a3)) (q (w 0x5b43ac84270b19 0x376a3acc35301c6 0x59c08e81190a36 0x29ec2be816e95db) (w 0x2b24158416f8376 0x2be60dd82731593 0x19ac61b831b0159 0x170c28e8a7b15f2))))) (q (q (q (w 0x2f2c0b7876b0e6e 0x27243348aed051a 0x59c0db8753075a 0x5c28d8119023a) (w 0x36320b7c013001a 0x114c3a680b1068e 0x10ac36b83a5073e 0x170c0b385170e02)) (q (w 0x46408e84a7075a 0x13f46e08d388a3b 0x129c28e876b0376 0x146c4e4866902de) (w 0x1d4c0b3811d0232 0x4c0068017036e 0x1ac44238d3882df 0x170c3b5857d0376))) (q (q (w 0x147627e81b70ea6 0x1e1c2bb82170e85 0x59c4e486690a3a 0x5c28d8119023a) (w 0x1daa28ec013001a 0x146c4e4851d04be 0x1d440b3811d0232 0x2b4c0fe451d82de)) (q (w 0x1e1c28f87430d9e 0x19a43b58273099a 0x15c403983490376 0xebc3a0874d0956) (w 0x45c08d84fd0a3a 0x3400b81b70ea6 0x7f60b787510026 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,125356473065558),(3,1711543788650594349),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(19,62871669684270893737582734),(23,66800826099900788803485832),(24,12080947341),(30,6509994015),(35,139103523479639),(38,126457663250575),(39,876630),(42,712735),(57,16979255381),(59,62871669742819887916654734),(60,9335178533710866424028),(63,1531274456545288211),(65,9445872500154973249752),(67,10134429781),(69,117661972979867),(75,1026938368556441637),(103,23018520596),(108,968372883985096801),(109,262466865186185465618499887131),(111,999901932284960910),(113,16778936483),(116,1612345298024448007),(122,195719848542213),(123,1121521665768611924),(124,8781695141208057651351),(134,762603104460553606615871422470),(135,1139547610023633080),(136,4160929812),(137,131406002446470),(138,13135667103081949831245),(150,3547167),(151,454917444138868756),(152,10773348927599370608644),(156,98967590576260),(157,1121523314164293729),(158,125355869642884),(162,1324114368627269638),(166,126455515504774),(168,14906302335325028270116),(173,7464233777429770628539699738198063),(174,1751958533056086060),(178,981897982156251301),(181,1531279404348096532),(183,1121523315238002801),(184,102266259734690),(189,8707908163813707776177),(191,8449568153646822473861),(193,139102516093015),(194,12752191651),(199,1333227124756348934),(201,13503521126143398363185),(202,139103724535895),(205,1044962122512343215),(214,980559736458867315306297573434),(215,162196756119558),(217,119688268305299409180672066),(218,21475205137),(219,10939670625),(222,62129655283729),(227,131954080358574),(228,16107577488),(229,1026939476591943827),(233,1787960941393371154),(235,1130528863346426037),(236,7748447747163028619411),(240,176478126571600),(246,76473708716118536377794608),(252,103366442377268),(254,1121527714358255729),(261,77380439978837199902269574),(265,115460385735012014806450286),(270,32038858743756181790359570),(272,896320791397974151),(274,56630687735830),(276,124258908332187),(277,12102091049628819128372),(282,16912982196),(284,140754200363189),(286,1783483730783207455),(288,32040297639329678275895302),(293,60479448154143),(297,62129789739070),(300,80273342496835),(303,1139547610224549975),(305,887298196832829572),(306,896305396087570564),(307,950348591616016516),(308,124804368744580),(316,1878069770868924493),(318,11953940565911115702276),(323,116561924366468),(324,125358017388676),(325,125358554259588),(334,12027736550504854511622),(336,8191322758109539254407),(339,34088417640484),(340,126457663250566),(342,13209345994085242626116),(343,180333262274628),(347,8120352788),(349,481941791756042293),(350,76473745654668521815842913),(351,4169459615997910335558),(352,15053020595190753755202),(354,923326993851793540),(356,563012082741289008),(357,932334193106534532),(359,1463717712080592900),(360,986377388634980484),(361,37783433354955438108090450),(362,119860593524899),(365,180326148710470),(368,13577312605486631723077),(372,4612194980717128302677),(373,121510263562372),(377,9445872513900143747292),(383,210015110160455),(384,33853686508386851798302724),(385,8377581055865370199753447348756550),(387,1842030525603495980),(388,1040435979473903751),(397,5192923328738667936553635033850037),(408,62127104753681),(418,3088415),(424,188022797295635),(431,981902380739747986),(438,1535786853474279492),(443,153943977402527),(453,154493330309233),(456,8389402718),(457,1788082989398769695),(458,51681207689236),(459,68727664812094),(461,136904768684213),(462,14966907031),(479,15237452008780970213426),(480,1531276106215890964),(486,423372453390450708),(488,1139528367697461300),(490,1720437186975424543),(496,4169459609949992255536),(514,3137567),(516,193520556793943),(518,1585320401255964703),(522,1585320400517718047),(525,188022595969055),(530,2150173131189928875084353894891550),(547,186923755413557),(549,1261060126694170644),(557,5192910949640395834671003363549344),(561,15436906723),(563,194072191680574),(566,62129319952471),(567,127558852591779),(568,1612442605139566599),(569,77380587629359780612186300),(579,9482761497890326970464),(582,1612380483202375750),(583,108211478892374324280942662),(589,563003285842878534),(604,25636487227),(609,1657386790648668208),(610,1657386791655301168),(611,1842020080779714564),(612,563012082741264432),(615,279807395833728110513388732462),(618,9334710100518767632471),(619,14611406631727425896514),(622,13429734148748914294828),(623,990910129817288852),(624,307042076661112988414421516332),(633,8449626711987856973988),(634,208915598639155),(635,139102583545977),(636,1135039063399170220),(637,1878069770264682516),(642,62128246087728),(643,126459138850869),(646,945896811228035281817214500927),(648,8892375605650314879142),(651,131957436039342),(652,131407076245678),(661,1135039063063830691),(662,55529901039664),(663,544988887064944660),(664,208915598770235),(665,6247616059698279057977398100664340),(666,12545173129390964776980),(668,77380587498733947921416342),(678,68727597457458),(681,262470492037476332793527386156),(692,549501283859177566),(693,393236),(698,562996688168853554),(704,117661570228375),(710,138555311210682),(715,563009332754137141),(718,8560320698775009263749),(719,1265558230038773780),(722,925781),(725,76473007717346079250292900),(732,1463706163987136516),(743,1751936540138848260),(744,186923486978116),(745,1769950938648330244),(746,5369282582),(747,162734499340326),(748,14352044320389790793794),(749,1823994134176776196),(750,5704687664),(751,1842008532686258180),(752,8458398706495536186236740628414484),(753,68727664812126),(754,1819512527131123748),(755,940899719710127775770143662117),(756,117661570228358),(757,3547445),(758,2891796),(759,3547409),(760,21475319839),(761,25994340227052891329839108),(762,3318039),(763,208915598762076),(766,137454121820307),(768,3514649),(769,3547417),(770,3318043),(771,3416349),(772,3514653),(773,9335061429123894853728),(775,3252517),(777,3350821),(778,89464274084530963500548100),(779,3252519),(781,3350823),(784,68725987049503),(785,93095405637101061159690290),(787,3547433),(788,1139528365549494324),(789,68725987049559),(790,56631359103007),(791,66524010659860),(792,14942340130748496445506),(794,8389402711),(795,68725651447861),(796,1612350795918647383),(798,981897982156111924),(799,80273342496875),(805,3547457),(806,3252549),(808,3252551),(809,3318085),(811,19865051181),(812,3318097),(813,15053002578593220976646),(816,563012082741321798),(817,1085497268072390820),(818,991299),(820,1026900988382969956),(821,954843394345042004),(822,14610298737421724516418),(823,1134987379439861884),(824,1080944183911415920),(825,963850593599782998),(826,2271892347914856037619194541916176),(827,84628497113698136310194242),(828,1724939137335443543),(829,1035908187637710950),(830,9150598493085333971064),(831,67076048437279),(832,53332488618052),(834,1787965337157812228),(836,69518621680665626153853015),(837,3449175),(839,4501501001627026997318),(840,368676),(841,2621457),(842,1008886589873487968),(847,53332488618054),(848,810728206269186100),(850,1121528813870391512),(851,13909331475868269846596),(852,3449189),(853,3481957),(854,2924825),(858,169331569106994),(859,233653805031521),(863,2271899778577775274351287710793772),(866,1139547610023649464),(867,75566202618122521378521275),(868,981902380337037398),(873,3481969),(874,1121523316177961144),(875,1013431976379195590),(877,1531279404482338836),(878,9445872508950864920789),(879,8117540287062857785477),(882,68727665008732),(883,9335065929974743187604),(887,114856402490096809503858780),(888,991280),(890,2891925),(891,1878170376182726709),(896,131957436063918),(897,2150175605558518084890695901233196),(900,176479804440638),(903,762603103169222970812622077958),(905,8412544059460740612233),(909,13355319318),(910,1720443784716410974),(911,16107307057),(913,193522435891294),(917,711649014467035166),(923,1139547610023395491),(924,62128917282836),(928,127558852722851),(930,1531274456948449348),(932,229254952943669),(933,9298019301845659697300),(935,972895731105652807),(938,9335065929424987127954),(940,76171514150221969146683555),(941,8120885279),(942,1116972980930379861),(943,1117012568181407864),(944,2629654),(946,991252),(948,8389599329),(951,563012082606669860),(958,1585320400853270605),(963,68727060865077),(965,1603340847884836949),(967,633901773527669425848832401556),(969,991294),(971,991263),(972,14094924821460748320806),(973,222108462866476),(974,1035926876180766772),(975,169328750534692),(977,9335174030110769291477),(979,1116972980930379896),(981,1080990366486618164),(987,15385147574503235821645),(995,93091199117336788429078534),(1002,77380144848943670346965168),(1008,115465624470698664615796830),(1013,153937466523655),(1018,8781690636507039613100),(1020,1012738319093439253098075930628),(1022,1860048775423909950),(1026,1540287703718486098),(1027,1950105371452784676),(1028,2892057),(1029,53332622934036),(1030,104465954152598),(1031,210015110283326),(1032,13221855373),(1033,1564793),(1034,925718),(1035,3416421),(1036,51682885550102),(1037,3121433),(1038,1540284404713701407),(1039,169330495365170),(1040,3383639),(1041,423386199232135236),(1042,3416445),(1043,563017030140936284),(1044,37783433354953239219109968),(1045,9335034403677772824780),(1046,4612235513113774637133),(1047,7584096343),(1048,125359358943319),(1049,66528037290001),(1050,9445872500154771898583),(1051,2810137),(1052,51682885140499),(1053,8302039248048467902494),(1054,77380587629359780612186260),(1055,1139534415213011077),(1056,3383679),(1057,68725315903519),(1058,18791178262),(1060,75264524633102766765932676),(1061,16912982191),(1062,60479448268848),(1063,8744567407048492089396),(1064,1612349146651205702),(1065,57430765635211376213082199),(1066,2629753),(1067,121504155836510),(1068,3121473),(1069,1720442134777831503),(1070,130307430326404),(1071,210562987049040),(1072,68916815471344631917691028),(1073,176479804309566),(1074,3121461),(1075,4160913425),(1076,13135613059885548470292),(1077,3416405),(1078,9335137996365679403184),(1079,3514721),(1080,127558718431395),(1081,32039670540121858879045636),(1082,19931906116),(1083,210015110414430),(1084,1531292599561445461),(1085,262472608100405039659508817964),(1086,9187491976835109216406),(1087,14094852763866106617878),(1088,990910679707459732),(1089,1032535088169657762768803504164),(1090,62129319977047),(1091,67076719509535),(1092,210015110414398),(1093,8892375605650516467910),(1094,3137857),(1095,8120680496),(1096,27649359920),(1097,68725315600415),(1098,67077591777328),(1099,1715931938080702534),(1100,279252317176627220),(1101,1585329197751697495),(1102,23690125317),(1103,968382232652865668),(1104,9445872513350387933404),(1105,66528037576798),(1106,262470492037476332793191841836),(1107,959370087072440467),(1108,16846266557),(1109,77380144799411771899838671),(1110,1720437186975481887),(1111,3416373),(1112,9445872508950931939516),(1113,187470289600532),(1114,74960411394097821151953016),(1115,119697677108564914904727598),(1116,68725785477168),(1117,62129185398804),(1118,3514709),(1119,3449209),(1120,193528878342238),(1121,3383655),(1122,1121527164602982598),(1123,210013231210558),(1124,77380587593335931865440464),(1125,116010826121366),(1126,9187514498681872752846),(1127,567044548113810799563835556045),(1128,77380587521269540660576461),(1129,972894631259168916),(1130,1819512527466643500),(1131,2535563671855633374902139767603244),(1132,3221405716),(1133,77379554463061318557016224),(1134,563012082741002288),(1135,118207835963539),(1136,277332120402588641210264829996),(1137,8389599324),(1138,563003283292438564),(1139,4612235508163019046932),(1140,20737663073),(1141,187475122143324),(1142,25502392412),(1143,25502392428),(1144,25503309949),(1145,972895731307806868),(1146,9482765988852080984242),(1147,227057540513854),(1148,8389361726),(1149,1819630178432057388),(1150,163281033789460),(1151,2629929),(1152,2433072),(1153,116558836432959),(1154,67103352950414751847989380),(1155,1017933926403367090),(1156,12987057320378216628303),(1157,3481897),(1158,77380144799408473028944017),(1159,22013321286),(1160,13540387581146570522690),(1161,2271904730338006202848682145497134),(1162,9187519006130528878756),(1163,1139547611097522392),(1164,188023401308247),(1165,21475229727),(1166,3449161),(1167,945861454206631246657414242398),(1168,53332622835782),(1169,3547195),(1170,991317),(1171,76171182117838041390874820),(1172,1139514621721690274),(1173,277331515939669825596911108140),(1174,3449129),(1175,959382182504931349),(1176,1612345298226176007),(1177,2433046),(1178,68727060881470),(1179,8389304373),(1180,563017030140919888),(1181,623994323909329235074650570885),(1182,1445724207446810686),(1183,136901345706132),(1184,2793801),(1185,1265559329550417942),(1186,1603336999258325045),(1187,549492487162134590),(1188,828761847910023316),(1189,137454121795771),(1190,972895731105456151),(1191,3121495),(1192,68725315878943),(1193,193520556802135),(1194,32038969451241120420904964),(1195,846777897163571333),(1196,17614238570640713928269063855381078037),(1197,27985420380),(1198,208915598770268),(1199,1139534965237235890),(1200,53332622934078),(1201,68727664902206),(1202,34088417640468),(1203,193521630584924),(1204,14094852772111974023247),(1205,3514697),(1206,9445818464106941382829),(1207,1153058409375523029),(1208,14942340134597927993410),(1209,68727664902192),(1210,130300517498928),(1211,2695465),(1212,4612235508165301149716),(1213,2550431766),(1214,62128917102630),(1215,68725315903541),(1216,3547156),(1217,3121172),(1218,1121523864994226360),(1219,2293911),(1220,1697913691145871398),(1221,186923755470933),(1222,1531279404817883218),(1223,1333125419863941158),(1224,3221536788),(1225,3407892),(1226,3481929),(1227,162735036170285),(1228,6789203556076724977686),(1229,68725986992181),(1230,186925366042709),(1231,75868175800576053846638739),(1232,180326685646918),(1233,2302014),(1234,97867675459607),(1235,117658348167263),(1236,2793492),(1237,50583239688212),(1238,116558367203460),(1239,1017933926738911410),(1240,1153058408905760952),(1241,180327491051590),(1242,14020088513049064480837),(1243,1026919676791791668),(1244,1783483730447679532),(1245,115456917283210310982418476),(1246,68725987049552),(1247,8389320789),(1248,229256563998812),(1249,72845455265533977341075592),(1250,70126147164368727669645445),(1251,136901815607429),(1252,75264487748623469882228902),(1253,76471790025011701868167220),(1254,4612235516961729716306),(1255,103366442524836),(1256,4612231013362102345748),(1257,222122824573034),(1258,1139543212379906212),(1259,14021128846213328445508),(1260,68726725247024),(1261,1878069770264944708),(1262,25503178877),(1263,7748497031952146771630088902131764),(1264,972894631594008597),(1265,3557064724),(1266,66525822763076),(1267,486444291670458436),(1268,129757943210147),(1269,1013431976379195542),(1270,186923151433810),(1271,828761849185280148),(1272,8389599340),(1273,116562259910788),(1274,136901815607460),(1275,4161142806),(1276,62128917102612),(1277,136901949825174),(1278,77380587552798587014054061),(1279,3800421139086496530452),(1280,414377900465373204),(1281,3449113),(1282,2629913),(1283,1153058408905744568),(1284,34088081866772),(1285,18791702550),(1286,1121528813870391480),(1287,12819210398),(1288,1044962122512515238),(1289,14942159966418610831366),(1290,1121523316177813670),(1291,2293813),(1292,117658348609669),(1293,15386444595802755612725),(1294,55528894382100),(1295,11363928482877146513414),(1296,138551284441260),(1297,76169374120719643837636741),(1298,8302007728900404797638),(1299,1013430327178879174),(1300,118761685827731),(1301,1117010915222388856),(1302,14021128846212858519629),(1303,8389304402),(1304,2810153),(1305,1062975421307985957),(1306,4161142804),(1307,109413756452999),(1308,9335083949870273822884),(1309,131957435981998),(1310,33551491928950896100589612),(1311,124807321944214),(1312,1071984270167023791),(1313,1121523865665331384),(1314,309519165997544756919495245870),(1315,4612194981816907989030),(1316,262474421489161483201370275844),(1317,196820165517379),(1318,1657386792527913008),(1319,102767107193236858792738836),(1320,77379554463065167451390111),(1321,77380144799408473029337248),(1322,1135024764445753439),(1323,576949881743031782161312530582),(1324,76472970819351584565772492),(1325,101167015649303),(1326,1040435979876712623),(1327,1603336999258464292),(1328,8389599317),(1329,68727597678654),(1330,9445872513900143747260),(1331,1080990368634101844),(1332,1080981565830127687),(1333,222122824515642),(1334,37783433377477284535599152),(1335,1085494519158849702),(1336,1040432680938946695),(1337,105016045453470),(1338,8449437547608159715461),(1339,131403989008559),(1340,101167217893526),(1341,14429741119),(1342,76473819184912146277613718),(1343,508963388580560913),(1344,1612349146651205670),(1345,1121521663688818838),(1346,136355549446196),(1347,1017928977191755954),(1348,101167016493119),(1349,1612345298226036774),(1350,1612345298226176038),(1351,116558367203463),(1352,131953275027621),(1353,1139543212245418147),(1354,1004420928095150239),(1355,1661896990164656229),(1356,14228299911),(1357,136901949825159),(1358,126457864577158),(1359,633901773269419509667948331221),(1360,210015110225951),(1361,8120565791),(1362,1130533264211607716),(1363,42540427899123949468938286470893379765),(1364,1135032458745126981),(1365,1720443782971244575),(1366,15302172813),(1367,212947147625529441559846731780),(1368,123314344738325600836091970),(1369,6174711876),(1370,6510256196),(1371,193536058990669),(1372,262474420603587145679784525828),(1373,9335137995816191893684),(1374,7583596564),(1375,72544072590566583067590822),(1376,1130522268155822230),(1377,2293765),(1378,15938495839774628634672),(1379,2621553),(1380,38487470882864),(1381,1261074423231471682),(1382,13209454080476299665487),(1383,28253011988),(1384,8120483876),(1386,1531277205727518788),(1387,23623114843),(1388,193520556793941),(1389,153937332396051),(1390,6510256159),(1391,162734499299333),(1392,77380587593326032837787810),(1393,101167217688724),(1394,9150589481488032718968),(1395,53331683049503),(1396,222655533981702),(1397,391842307055452179),(1399,1585335794821480533),(1400,32040113316021723254480940),(1401,4161142822),(1402,153943574626425),(1403,180326685646928),(1405,1333166656718028836),(1406,124809201172684),(1407,1585335794821406800),(1408,25503432811),(1409,3547249),(1410,3088497),(1411,991345),(1412,990910679573217401),(1414,208915598639163),(1415,210014908588079),(1416,1612345298024325127),(1417,2293909),(1418,103366241058964),(1419,180326685523973),(1420,307042983687519092713074475052),(1421,222108462825521),(1422,25636356155),(1424,1324114368560160774),(1425,162730271219717),(1426,2687043),(1428,25636462686),(1429,18791178245),(1430,2621485),(1433,991254),(1434,1603340847884836932),(1436,262472608211071987802305511428),(1437,1711436586065633325),(1438,2621499),(1439,108312969494662),(1440,193520556802079),(1441,1026940575633997924),(1443,28789882900),(1444,76170185763930494244798588),(1445,11208171568),(1446,855781795802587184),(1447,1237113),(1448,8120565796),(1449,3221520404),(1450,8120746052),(1451,8120827972),(1452,1720568578346590287),(1453,968378385436033183),(1454,1878056575655616589),(1455,896320791800758407),(1456,175925082054687),(1458,210014103388219),(1460,53332622835732),(1461,104465550336023),(1462,5192923325414011220623765154676916),(1463,229254952820756),(1464,53332488618032),(1465,9298289542015040815285),(1466,2891798),(1468,8188051518),(1469,1085495069049110703),(1470,6308741179),(1471,74961592143371466978656376),(1473,28521660452),(1474,7748142940296344128765738736795692),(1475,1612345298024710151),(1476,886432171481282684980134993958),(1477,8389402655),(1478,8412688192243149996164),(1480,138553499295951),(1481,9445872508951535780027),(1483,507924),(1484,14610298741271156064322),(1485,1121521664158769324),(1486,2629783),(1487,633901773896662832675353378978),(1488,7674638256168252850309),(1489,121501739679764),(1491,1121517267924459668),(1492,3221536790),(1494,1080983771162443888),(1495,7859209291242790887558),(1496,1121513417351659653),(1497,3121200),(1499,60479649480735),(1500,508963389251649567),(1501,77380144799410672119316625),(1502,138555311235258),(1503,69823657410009289765077124),(1505,549499634189058140),(1506,1040432680939151519),(1508,19865149478),(1511,138555311210687),(1512,9335047913926496256052),(1514,1139547610023657656),(1515,3579091739247999860758),(1516,9335169515514951745656),(1517,1139547611097399480),(1518,75264155563090212801396833),(1519,10921787597706318102532),(1520,69521204589670402033369222),(1521,1035946675980648595),(1522,4169459609949858037808),(1523,8412544059460740612228),(1524,8892375604550803300525),(1525,9187550532977523703905),(1526,62128917299220),(1527,1153058409979617464),(1528,1121526065091354820),(1529,972895731307823254),(1530,1121523316177813639),(1531,1139547611097505976),(1532,25502392427),(1533,1035932380249342126),(1534,1121527164602982497),(1535,77380439942792452984569952),(1536,307042983687519092713074475045),(1537,6936846556150277352341345514569732),(1539,4058747620859629395990),(1541,209465153273918),(1542,9445872506202488479932),(1543,972895731307823239),(1545,563003285842878486),(1546,68727597809726),(1547,1126026915805282482),(1548,15238595925285546942543),(1549,29058318356),(1550,990910679573217413),(1554,8389304382),(1555,544983389372465174),(1556,195719848288309),(1558,186922681524277),(1559,8449599694789078581381),(1560,196266382622740),(1561,972895731106570390),(1562,1121518367436087446),(1565,972894631594926228),(1566,21475344401),(1567,24092655684),(1568,1153058409979633880),(1569,1153058409308528856),(1570,8302007727800557535380),(1571,77379554490087314971418769),(1572,999917878962176135),(1573,1121518367436087431),(1574,1121528813937500375),(1575,9335137996365948010660),(1576,70126147164364328817426564),(1577,76473819383094722090934476),(1579,12080816263),(1580,65894242622850078675615876),(1581,1139543212782297220),(1582,188022998622275),(1583,229251731570708),(1584,5839044639),(1585,202317723713553),(1586,1135039063399170237),(1588,202317723713616),(1589,495449291633590334),(1590,125359358738485),(1591,999919528296767638),(1593,9335137994716412084412),(1594,1139547611097522360),(1595,9335065929974743187652),(1596,1008928925903593630),(1597,1008926177124515936),(1598,9187519006127710158983),(1600,180326819881028),(1601,15053034108739421585474),(1602,1153058409375604949),(1603,563009333559541845),(1604,8707908163813707776172),(1605,6567815600646846144662),(1606,1603338098971279413),(1607,563010433071112277),(1608,959366236768223379),(1609,77380587633858430155210914),(1610,8120868886),(1611,9335097462319832539309),(1612,1477240606530576454),(1613,8560320698774942154901),(1614,1720443784515035223),(1615,163281033904164),(1616,1139547610493493461),(1618,1130524467044843668),(1619,15053020599039849799746),(1620,2621471),(1621,68009715161141307633746065),(1622,1040429382202810518),(1623,169331569106964),(1625,9335174030110769184956),(1626,6778429460),(1627,1139534415213011092),(1628,9445818464106941382765),(1629,162734633418759),(1630,9335065932723455115348),(1631,233653133828164),(1633,1153060606586691772),(1634,140754200232117),(1635,121510263562405),(1636,22013337797),(1637,188023401275411),(1639,262470492037476332793191866412),(1640,1612349146651181143),(1644,66526963794000),(1645,1540287703248683030),(1646,125358352932996),(1649,1139534415213011140),(1650,9335083949870810767524),(1653,210014103625815),(1654,262472003526792244406432153644),(1655,2301983),(1656,169330495414325),(1657,1022438075987951764),(1658,18791194655),(1659,193520556818509),(1660,1139547611097530584),(1661,9482747966750479745108),(1662,262470492037476332790507159556),(1664,1153060608667254963),(1665,19865149476),(1667,12685050031),(1668,32039855016569794759639046),(1670,32040297616812779986280454),(1671,1044962122311188615),(1672,162734499340336),(1674,169328347815956),(1675,1657386792192319536),(1677,15053097165180512075842),(1678,153937332576278),(1679,104465954127911),(1680,51680603529236),(1681,5369282580),(1682,169328750534676),(1683,1720437186371239983),(1685,130881457479341081950068756),(1686,180325745983495),(1687,1477237308465479748),(1688,1261129955951698118),(1689,9187491977934352736390),(1690,19865591856),(1691,116561924366485),(1693,1085497268072390852),(1694,1441321209106374676),(1695,14832083065),(1696,1031444175731146949),(1698,98966181159044),(1699,54500498012690629842802972247218864132),(1701,229253879201845),(1702,1860043277261791294),(1703,138554572242993),(1704,262474420603564631530274086916),(1706,1711436586065551445),(1707,262472608284849956897687650308),(1708,1711436585126027349),(1709,14020912673430140526628),(1710,4464589495231397806084),(1711,139103723774005),(1713,1008905279020638229),(1714,6308945927),(1715,1603338098971279396),(1716,1080962874132307989),(1717,1026919677798555669),(1718,105014904504479),(1720,76473450434699699634307231),(1721,6641507992001781465140),(1722,1008893737839919200),(1723,1842018981268070406),(1724,1720442135448633391),(1725,8302039248048468779060),(1726,945896818532990976500565655614),(1728,210028196741167),(1730,18790662149),(1731,1116980128896811128),(1732,27114602602),(1735,9335178533710396661980),(1736,8560320698774942154884),(1737,3023169),(1738,68725315903510),(1739,18791194631),(1740,623994323909329235074583462020),(1741,131953475919924),(1742,77380587593335930254500013),(1743,9335065932723052249140),(1746,7342632901535245418628),(1747,108202661326193491427246103),(1748,1134994527406293116),(1749,2535563671855448907461402672087084),(1750,1139509668617052212),(1751,8892344070006422151300),(1752,262463237929012188374643032068),(1753,801736952080752790),(1754,77380144799410672119685280),(1756,5132068674705365723200650558799992),(1758,1116979577060319319),(1759,596757225156261413453569450134),(1761,62129319895057),(1762,434212),(1763,71335183677961896854233301),(1764,9445746396615621009568),(1765,1121528814003601508),(1766,925716),(1767,75264487784653366614147207),(1768,1914091971422199856),(1770,3726625153942196494356),(1771,1121523316176773159),(1773,8855482117502895767718),(1774,51682885672982),(1775,113945169645323272881610773),(1778,633898146602654645969835655348),(1779,945823066051981443245023969324),(1780,76473819441645366543745186),(1781,77380587498748243787415740),(1782,77380144848951916751347888),(1783,269899643983915004982139740181),(1784,5192923329041194539364670300881056),(1785,827445),(1786,72845455396146612939251857),(1787,1220729),(1788,23623114829),(1789,2621487),(1790,851282595832676493),(1792,222669895647238),(1793,8892168410377017901201),(1794,8707894651364685815941),(1795,67706413686994432560988223),(1796,871606505891918479414442704962),(1797,65894242622850079749456004),(1798,1720437186975457367),(1800,15238397770200477524021),(1801,72544109497576526230200526),(1802,42041723994456992720761852625981538463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c40fcc23703f1 0x1dac3c3816102da 0x19a40b7875104be 0x4740fe84a10956) (w 0x5c009800d0232 0x5b40b081f88a3b 0x15c61e989d883f3 0x14740fc856d08a6)) (q (w 0x1dac0dd84cd0f0e 0xc2c334825f0626 0x128425384ab0bd2 0x4640b7875103fa) (w 0x5c0db8753023a 0x7e20b7c013001a 0x7fa0fec1df042e 0x5c0b08237015e))) (q (q (w 0x5b408b800d0236 0x15f454b851e82c3 0x1a820b6c4cd09fe 0x5c3b581fd0f0e) (w 0x1a820fec013001a 0x343a681bb0bba 0x5860b080170026 0x4142b6857108a9)) (q (w 0x10643928a45030a 0x90c00d8505080e 0x11b411d823f048a 0x1d643a888dd14fe) (w 0x14ac0dd8161075e 0x146c3b581fd0eae 0x19ec0db87530e8e 0x4c006801702de)))) (q (q (q (w 0x20f40f984728037 0x5861d785c30636 0x3400b80ad1079 0x6c39b81610b86) (w 0x61628d81b70ea6 0x5840c280ad0f1d 0x1cdc00680170a36 0x1d4c1d7801b0b86)) (q (w 0x22bc50f4161836e 0x35c0a081430bf6 0x2740b7867b1322 0x5843a681bb0d42) (w 0x331400b8013001a 0x1d340398673075a 0x5c00d85c302c2 0x6dc3a98013001a))) (q (q (w 0x58616185168037 0x109c0b7c3f508a9 0x6c58387a6830b 0x6e0098017001a) (w 0xe7a0dbcdc90bd1 0x129c33d41fd875a 0xc6e06383a684bf 0x9941d384071145)) (q (w 0x19a228ec01b04ce 0x19ec27e88c515ee 0x210448e88ad0b7e 0xcb422186970d36) (w 0x10d448283ab0cd6 0x9941688437082e 0x1cac122801b0596 0x13f427f825e8a57))))) (q (q (q (q (w 0x1b1410481bb109a 0xe8c395824504d2 0x99c0fe8407075a 0x129a12fc01b04ca) (w 0x19ec27e892d1a6a 0x95446e884d0c8a 0x6c13282690376 0x7f4203825f0cde)) (q (w 0x1cac122852b18f6 0xb14165826505a2 0x2aba0fec01b04ce 0x26cc0ab80d5012a) (w 0x24740dd8b2b17da 0x1a8c34d86030c4e 0x31ec335832d0886 0xe8c43e84070756))) (q (q (w 0x7f407880c7074e 0xb2c13282d104b2 0xe1400d8267058a 0x97e0dd888e83fb) (w 0xe9c216851d18f5 0x97c122872b018e 0xb14165826505a2 0x7f43d3801b04ce)) (q (w 0x25405085da83fb 0x127c0d085168a3b 0xeac1bf452b8946 0x15c61d4837a8adb) (w 0x156a2bbc1df0159 0x23d466245bf96e6 0x5a45fd45dd83aa 0x156c358cbcf0b1a)))) (q (q (q (w 0x9a4241821703aa 0x75436a85be8d9f 0x31dc367867b042e 0x98c1338269075e) (w 0xe022dfc01b05a2 0xfac20189670dea 0x12ac29546cf8b1e 0x1b3c33746f5808e)) (q (w 0x994134851b0dea 0x7f4364826304ce 0xb1416585bf18f6 0x31ec344801b05a2) (w 0xb2c0fe86c90b7e 0x16fe00d82d1058a 0x7f42df882b0d61 0x85c16582c505a2))) (q (q (w 0x6c13381d50ab6 0x2fc45a1468984d2 0x75a358c4cb099a 0x1a24295858d0956) (w 0x146c10b81d50ab6 0x20ac133826504d2 0xb1416881fd0b7e 0x1a820ebc01b0596)) (q (w 0x1cc33781d712fe 0xb1416581fd0d92 0x1bca2dfc01b05a2 0x13fc2ca86ff1a56) (w 0x249c255867b0afa 0x23c33787871686 0xdec1bf8c7707a6 0x98c134851b075e)))))) (q (q (q (q (q (w 0xb2c0fe86c904ce 0x1a8400d82d1058a 0x75e2df866b03ae 0xf4c1c0808f17d9) (w 0x19bc2be86b11052 0x19ec29584ab008e 0x9a428d8885081e 0x19ac133826504c6)) (q (w 0xcb40fe86c90b7e 0xb1416581d718f6 0x1b920ebc01b05a2 0xe022dfc62f0a8a) (w 0x99c1318df71a7e 0x135433789250cd6 0x7f436481d70f4e 0x6c16882c50596))) (q (q (w 0x18be2138c4883af 0xa7c2ad83cf0031 0x12a4632468988c2 0x4dc7028b1508fa) (w 0x11fa358c461050a 0x36e2367c1f11152 0x2f641c0855106aa 0x6543dd81f503e2)) (q (w 0xd5c11446f580e6 0x350437a47379922 0x161c0b887f50a2a 0x173237ac7670b12) (w 0x11d42d985af07fa 0x1e9c0a584a30952 0x4dc23086f50bfa 0x22d22e6c1f10266)))) (q (q (q (w 0x2e0a37ac7671ada 0x33d43ff85ff0376 0x31843e547478952 0x2c840984829851a) (w 0x173c2ed860d0c32 0x35401f8021016a 0x6ec0ab815901ae 0x174e04985d28b9f)) (q (w 0x18364ae8859158d 0x22bc41284f50d69 0x22bc4128d5a89eb 0xebc41e878e8c33) (w 0x1e3e49981588d6b 0x1b7a423c29f1115 0x139423c46df8072 0x31ba445c4af10fb))) (q (q (w 0x78434948a98862 0x6ec12741e1865e 0x23d61a9856c916b 0xd4c01c80350ad9) (w 0x15b60af8516806b 0x241624f8319073d 0x24ce18a83190749 0x28924b3c03f01a9)) (q (w 0xfd400749b3853e 0x1ea36fc6df07f6 0x36d207dc07501f6 0x5dc3784a1f87f6) (w 0x2a5e04d81ea944b 0x351213ec2d904f9 0x2abe1a986e7107e 0x44036805700e9))))) (q (q (q (q (w 0x1d54683810702fa 0x16d446d85890466 0x20fc42e83fd0b5a 0x296417782e50586) (w 0xe8421683a319c6 0x9ac299406d86a6 0x31ba0bec36906ce 0x171c2294533884e)) (q (w 0x118448a48db866a 0x85c52185ca922b 0x10c46a04a438472 0x2bb62578cf895a7) (w 0x2d82465c13f1195 0xc8431888a51636 0x1c222840d064e 0x209432486a3161a))) (q (q (w 0xf8c2fd86010c06 0x19b42bf859495f3 0x20941f183270642 0x1c11e82549617) (w 0x2c2c22286a30c96 0xf8c4128b0d1636 0x11142068ca6847b 0x176c2ef823d0d32)) (q (w 0x2b6c59580d5016e 0x8f61f18af90726 0x1e0256dc77b0eda 0x1a6c45f8af98ac6) (w 0x1044be84dc917f 0x57434286bd007e 0x15f46fd8591116e 0x1c586877b0eda)))) (q (q (q (w 0x104439415d87c6 0x263457b82b10642 0x35403f815d04e6 0x22743258603123a) (w 0xf8c3bd86a30d36 0x235203fc82510d6 0x1e020aecdfb12e2 0xb9c31e45918eca)) (q (w 0x110a186c3c3061a 0x9fc62246bd96ea 0xcf419b863c913b 0x25f612288f8916f) (w 0x2d9428f8141099d 0x230c42086d31502 0x1904323841d0846 0x6ec1228255109a))) (q (q (w 0xc9c4ac85ec899f 0xbdc4908819087e 0x170445083d317a2 0x1db444282930efe) (w 0xf44023840f0ef6 0x1e0c6d68783070a 0x256606387268bdb 0x213c4db836d1315)) (q (w 0x1dfc3c184cb09c6 0x213e683851886db 0x17444c5826b1395 0x262e3c189a907ca) (w 0x14dc29f830f109d 0x120408f8b530352 0x9ac4db8cb3095e 0x120c1b689a90ba2))))))) (q (q (q (q (q (q (w 0x1e0c28d85c11316 0xdb61f2809d06c2 0xf941b687390efd 0x2c438d436d813a) (w 0xd4c1d58c35073e 0x1af44a689208a6f 0x1dfc1968537080e 0x17b43b983ab06a6)) (q (w 0x218400480ac8a6f 0xe8c6198be30552 0xba2e8c3530756 0x351401480c70212) (w 0xc5c38888f506f6 0xac4154832f04d6 0xa340288a9d0566 0x17fc4ca8353086e))) (q (q (w 0x1b742e880b101aa 0x14dc48b8aed0b82 0x1dcc1b687710756 0x3072014c7830bda) (w 0x1dcc1a983ab1182 0x35145c6402f8bda 0xa41cf8407005e 0x2c406a86030d46)) (q (w 0x245c57686dd0ba2 0xeac1a985370b82 0x1dcc3c1836d0ee2 0x30fc24540298bda) (w 0xcec31e402f88be 0x2745d1436d866a 0x8cc28c8d9c8a6f 0x1e42da85891a0e)))) (q (q (q (w 0x114c215863d09d2 0x15cc258836d0a6e 0x26dc1e883ad106a 0x120c3c185c306c2) (w 0x8ce014877508ca 0x20fc06480c10d41 0x11c1d7877300da 0x1dd42e182330ee2)) (q (w 0x8ce23287830052 0x20fc0368d450d69 0x2942036c3ad0b86 0x370c3884537820a) (w 0x101c0418453116e 0xff43d1877f08da 0x170c3b983d1075e 0x1ddc01487750f06))) (q (q (w 0x2abc61940838466 0xf4641a835316da 0x1dfa2e8c09d0ad5 0x1dc425785ed8b4a) (w 0x20c1d6857307a2 0x1dd42e182330eee 0x1dc2041c7830052 0x245c621806d0bda)) (q (w 0x1de40ca8773075a 0xa43ba85c30106 0xfc430640298f06 0x25ca119c4cd0107) (w 0xf4626681bb0afa 0x1b76014860d8eee 0x10b418f8c470e21 0x1b4c3938c6918c6))))) (q (q (q (q (w 0x95c46e8647048a 0x310c3bc87ab0376 0x1b76014851b0dba 0x1a940568d4517c5) (w 0x1dc41a98ba7183a 0x2b601483d307e2 0x6e41b685370e21 0x1c9c06382570a66)) (q (w 0x23e437f82450c96 0x1b743bf80ad11da 0x132401440ad8052 0x23b2264c1bb0ef2) (w 0x1314269842507be 0x191c41286d30a3e 0x1dec3b682570c86 0x1eac1c28029086e))) (q (q (w 0x131626481bb0a36 0x6ec262824511b9 0x27aa262c7790052 0xc5c02644c9818e) (w 0xd4c1d48b08809b 0x21044ef44d387fa 0xba421d87770d2e 0xcb4014857d07c6)) (q (w 0x10ee1528c0e85d3 0x15ca045c08b0451 0x21ac43c451f895e 0xba617487708a6f) (w 0x23142508053036d 0x21da029c4ab08c2 0x18f2079cc1501e6 0x139469d41b7919e)))) (q (q (q (w 0x2c4c1c046dd9a82 0xdf460e8d728e37 0x6dc1fa85330c5e 0x6de1d483531366) (w 0x25ac158828d1a61 0x159c37686eb0c06 0x91453147a384d6 0xf4c18f8cd88f57)) (q (w 0xe940438770909f 0x213c3ba844907fa 0x2306314830b061a 0x23046cf8cd90ee9) (w 0xd0a460c3d3063e 0xd0e46082e71722 0xe92460c0c70741 0x18f418588c5969e))) (q (q (w 0xd0c22488c106b2 0x20ca460c2e7061a 0x35405881010476 0x18f445b83110e22) (w 0xb9c186844f07ea 0x1bb430189250ee2 0x1dd2188c77f0abe 0x1bac43783111136)) (q (w 0xf4c46087730abe 0x1d6c3b943118efe 0x1c9c186830b118a 0xc461a184490622) (w 0x113e1fa89250ee1 0xb9c1a183110c7a 0xc44227836c8623 0xc4442787748623)))))) (q (q (q (q (q (w 0x1ddc2668a6c8623 0x6fc53f87791886 0xdb445b877f0e22 0x112422683d3063e) (w 0xc443c080290afa 0x1dc404e8978837f 0x15f41e981bf07ea 0x6fe18887810052)) (q (w 0xd0e2ca8c1b0dfd 0x1e040df80ad0ee5 0x1dd4224844d0622 0x9b4157831a837f) (w 0x247456d807f0e4e 0x11143b886990d36 0xc341e9831f0756 0x1e040df8029078a))) (q (q (w 0x119c220407f8622 0x31bc4ac8417048a 0xc341e9831f00fe 0xc440df87810052) (w 0x1a6441289dc80ff 0x1fc3b9840f0882 0xa40df83d3063e 0xe7a03fc3110f02)) (q (w 0x100a186c3ab06a6 0x10dc2c782e700fe 0xc443c08029037e 0x6fe2738d3a80ff) (w 0x16c2173c3eb0ee9 0x18f2188c5b30a4a 0x31e21b6c4310866 0x21c1d3439f8586)))) (q (q (q (w 0x11062548846810f 0x2cca226c50d0b79 0x1fc22a444f8082 0x21cc1b2407f88b2) (w 0xa941d143658142 0x774060821088ab 0xa34203892088cf 0x23da286c3a30742)) (q (w 0x1c9c2fc8245082e 0x30d405880c701aa 0x20ce05687750052 0x195c21f83d71bcd) (w 0x180c420890b0d46 0x15f441685f90bfe 0xdf41e18860908f 0x35c058808f1866))) (q (q (w 0x1de43bb884701aa 0xd4c3b68c41095e 0x2b43ba896f0052 0x15a2423c833080e) (w 0x1a722b4c0290afa 0x1ddc19684430d6e 0x1dfc2b487791886 0x1dd44198407108e)) (q (w 0x6dc3064569815a 0x163c2b485cb0052 0x1dfa0dbc0290efe 0x163c2b485cb098a) (w 0xa20dbc1b70052 0x13163ba84070e46 0x1c9c1b68b131875 0x180c42085bd048a))))) (q (q (q (q (w 0xd4c26286a30d2e 0x6dc2e380290afa 0x18f2262c4070ad2 0x171c014858f1722) (w 0xdf461d8569036e 0xb34466460d86a6 0x2332306c4c50c1a 0x18346a28c1d1722)) (q (w 0x163c1a984c5186a 0x15a40db85c70052 0x30d40408264898b 0x202a306c30d1896) (w 0x171c3ba802907d6 0x101c04781b70ad2 0x44412289588d3b 0x23c34e8c350162))) (q (q (w 0x31c31087268223 0x1a761e98029186a 0xc4c28782090949 0x1a741e1863d1866) (w 0x15e40888c3b06fa 0x171c3ba84c5095a 0x4461a98569036e 0x101c08888570f01)) (q (w 0x10ac1fd863c836f 0xdf41e181b70eea 0x1e8c3c041b786a6 0xd4c1bf81b70222) (w 0x23c0888590836f 0xeac2c84111836e 0x180c06a41b78222 0xeac59987808787)))) (q (q (q (w 0x2f4426f44a58222 0x554234895d0f06 0x9f45458779053e 0xac418d843904d6) (w 0x1a144b380410566 0x105c5cc87270c9a 0xd4c1b0877b0eda 0x1bb43138603011e)) (q (w 0x1b8446186e3104a 0x21bc2528ab700fa 0x6dc2b386eb12d6 0xeac3c083a90eea) (w 0x243c26f44698222 0x135c1e986850082 0x1dd43bd876d087e 0x26423481110752))) (q (q (w 0x21bc252807d011e 0x6dc2b386eb12d6 0x6de08883ab0f02 0x11a608883ab117d) (w 0x4441d587970f01 0x192c3188a6a894b 0x1b844208b1d0dda 0xdb416b83210ace)) (q (w 0x6dc20384a50e4e 0xeac3c083a90eea 0x2b5c3b6877b0222 0x4441d4877508d2) (w 0x6dc20384690886 0x44608883a90eea 0x2e9a0dbc28509bd 0xd4c1d58c1d0c1a)))))))) (q (q (q (q (q (q (q (w 0x1056190841486db 0x11a640b882513ad 0xa1a252c1a30a2d 0x174a019c03305de) (w 0xbe424744c5813e 0x15a62078c18891f 0x1dca2c8c0f70f59 0x12345ad45d38136)) (q (w 0xe841d28559051a 0x17417a448d818e 0x2dc6d8405d8502 0x95c06a81b10166) (w 0x1e4c376864b0c06 0x60c3c240b38aca 0xd7448342818f52 0x7ec10481d886bb))) (q (q (w 0x4cc6c8464d83aa 0x68c10a469d88c2 0x20ce0a48a410f47 0x4423081130945) (w 0x8140fd411386b6 0x3642423c1d5043e 0x1184363880d03e2 0xd6c1ab85510016)) (q (w 0x44c25040898112 0x11840428089108e 0x22606085e8810b 0x128c2508215062a) (w 0x2142ad82270022 0x326a089c46103aa 0x2a4040880d03ea 0x88c11381130c9a)))) (q (q (q (w 0x1184042855b0452 0x2a434e408583aa 0x4cc23d818b03fe 0x754230814902e2) (w 0x44e04280170016 0x7d423d84e70949 0x20cc10a821102e2 0x21400b81d50102)) (q (w 0x44c25084a3062a 0x62c0ff464d88c2 0x20ca34ec13308f6 0x193434e81710112) (w 0x44c25184a1062a 0x11840088017010a 0x326c53a408583aa 0xd7c5434089826e))) (q (q (w 0x139c16681ff02e2 0x4dc23d85e91936 0xbac23c41138012 0x24a42718de90622) (w 0x14415188330a2e 0x7540a584a30942 0x19ca151c461192e 0x214151866b00e6)) (q (w 0x6c4ea87628547 0x24943d742eb822e 0x158c3708841193a 0x1eec64787d88623) (w 0xf8c37243118622 0xc443e587ad0f7e 0xbac3b543118afa 0x14542f484a285d7))))) (q (q (q (q (w 0x7fc49481491482 0xa8c00481371936 0x14ba151c1d508c2 0x103c3fd85631bbe) (w 0x200c3de87cd0fb6 0xc4618882eb0546 0x7fc27c822f02e1 0x11ec64d82830d3a)) (q (w 0x99409b811308fa 0x127c52081190296 0x2140ea84610942 0x4cc64d869c8227) (w 0x114a18ac1d508c2 0xa1c23c85250a4e 0xd7c1e483c5058e 0xecc18882270ab6))) (q (q (w 0x14451d8217042a 0x11840a584a3146e 0x44c27e808503aa 0x149411c875c8a5f) (w 0x19ac131852b08f2 0x118429782650596 0xc540b88113010a 0xf241e284528a5f)) (q (w 0x1494293855b001e 0xecc27c82230a1e 0x85c14181ff0622 0x22423e847b1936) (w 0x11840b8852f026e 0xa8c08984fd03aa 0x16042514089862a 0x2240a485151066)))) (q (q (q (w 0x22608981d508c2 0x1d9c60a89a5184d 0x11ec292828d0472 0x1d443a6846f05d6) (w 0x45c08c801b0ec6 0x118408984fd0112 0x21f400a408983aa 0x89c2ad83551a82)) (q (w 0x12742f48051042a 0x2dec5f4817103aa 0x143c044874108c2 0xa8e56887a68227) (w 0x52c09f811f026e 0x11f42ce826285d7 0x149411c82ea8623 0x44c251814b0622))) (q (q (w 0x2243a08461010a 0x52c1888b3f08f2 0x21423081130946 0xc42089c0890e82) (w 0x127c0a58265026e 0x1d0404284610942 0x75c33842eb8112 0xc441e4c1370767)) (q (w 0x1444198a3a8a5f 0x1184297814b0946 0x2243a0808503aa 0x226175811305d6) (w 0x4fc089c2390545 0x11e4537849f0a4a 0x47c09b8b3f04ca 0x118404283110a5e)))))) (q (q (q (q (q (w 0x8e45aa87668547 0x1284292828d04d6 0x1d8c4f4846f08fa 0xa8c08b81190036) (w 0xa9468742a388c2 0x8bc28784f885d7 0xa0c0ff847b001e 0x11841318037167e)) (q (w 0x19c42928112806f 0x11e408f813703fa 0x5c44d7803708fa 0x11bc09f8149062a) (w 0x2140ea84a3093e 0x118404482eb0546 0x14442d184f8806f 0xd640b8855b0292))) (q (q (w 0xa0c0ff800f135e 0x4dc23e847b1936 0x2140ea831504ca 0xa7c23082eb0546) (w 0x314201bc089006e 0xdc006811710e2 0x118404482eb0546 0x6e00d8762806f)) (q (w 0x132c40083f113a1 0x237c23f8587011e 0xa7c3448287175a 0x156c3dc84ab0ffe) (w 0x6c152826506b6 0x11840ea80370952 0x89c277858c810b 0x3940ec4089858e)))) (q (q (q (w 0x11fc09981f51ada 0x6c2c380190112 0x44e1ad82270182 0xf3c04281f511bd) (w 0x156c24a8467058e 0x6c152826506b6 0x11840ea80370952 0x2d5413581130b1a)) (q (w 0xd6c10a855b044e 0x118413284670182 0x1254146801b03aa 0x12ac3ff829f054a) (w 0x2572042c0370952 0x209423f84cb07e2 0x158c5aa86e304d6 0x4dc14684611002))) (q (q (w 0xdc25484ab0ffe 0x7661ac895e8227 0xa8e00782831471 0x21409b811303b2) (w 0x12a40ea84610f72 0xa8a042c29f006e 0x6ec5644113826e 0x23fc0ac42a384d6)) (q (w 0xc562d280848623 0x30410a823b04bd 0x23bc3de446f83aa 0x193c2ec83b90226) (w 0xacc13e83290646 0x11fc412896b0996 0x159c13586e30dd6 0x1e14230846516aa))))) (q (q (q (q (w 0x11bc1328137003a 0x13c04283150f76 0x12ac1c282a5053e 0x125414684a90036) (w 0xd3c1c64085806e 0x193c32a85d9098e 0x9413e83290646 0x20844b581590566)) (q (w 0x1bb437086eb0c4e 0xa340dd8b550ace 0x1eec3d687850f6a 0x21401b84ab08ca) (w 0x1f2c3a3873c810b 0x169404243158956 0xee65aa87ca810b 0x1ffa237c8290e79))) (q (q (w 0x12a404287b9124a 0x992042c0370956 0x35b410a8051017e 0x11f60ea81370266) (w 0x1e841b084650ced 0xacc16c86ed0c06 0x1594375896b0562 0x12ac3ff828d010a)) (q (w 0x12a43e480370952 0x318439e4511806e 0x97e11d824904be 0xdc25586f108dd) (w 0x3fc08283b48a5f 0x1ac42d580e70706 0x14bc05f8265050a 0xc5c0d381a90392)))) (q (q (q (w 0x1442f482c3059a 0x8540f981f1073a 0x11840b4825f041a 0x124414684ab03aa) (w 0x12a400d8495010a 0x14ba073c511006e 0x1ac413280bf0376 0x7cc02885e90586)) (q (w 0x14440ea820d042a 0x39c4948495010a 0x3fe01b84a90036 0x4cc0c582a308fd) (w 0x3fc11d821f02e2 0x6c146846101ce 0x39e28880370952 0x3fe37881bb0a21))) (q (q (w 0x125408f847d0629 0x69e01b84a90036 0x361c0e4c38b01ad 0x7fc237808f0156) (w 0x75407380ff034e 0x144401b80850956 0x9f432989d281cf 0x25ac0ac82b3004a)) (q (w 0x1bb4375864b0c4e 0x1f2c1dc81bb0ace 0x12ac23280e70f8a 0xdc0428361051a) (w 0x29d46d240e78a22 0x3a07fc1d508ce 0x6dc70283c705e2 0x11fc23e80e4834f))))))) (q (q (q (q (q (q (w 0x1a241e7827f0112 0x3046488737042a 0x2ebc2ad81a704ca 0x39c152829f06a6) (w 0x7542308495010a 0x21601b84a90036 0x9fc1c084010b19 0x392044c3cf06a6)) (q (w 0xf3c04480190866 0x3046488737074e 0x7541a9855b010a 0x7f4338408988c2) (w 0x16841788c6481cb 0x6dc09b8e0503fe 0x85418c84a481cf 0x3240a583a7094e))) (q (q (w 0x39e05580e6834f 0x39c07280a90111 0x11841a9855b034e 0x21401b84a903aa) (w 0x4cc11881fe8113 0x1fd40a487a281cb 0x12a400d81d502e2 0x1632073c085006e)) (q (w 0x1cdc1e780e701ca 0x17f405481d51922 0x281467a41a788c2 0x1f2c3ff873d158e) (w 0xf0c3768567036f 0x5c453b87f483fb 0x2fc0fe421f8446 0x12ac04481a70162)))) (q (q (q (w 0x145a0d3c0370952 0x129c0fec58d059a 0x1b3c70282630296 0x58c09981ff0316) (w 0x6c0ea846102be 0x69c04280370952 0x11dc11b81fe8317 0x7542ad8bbd0702)) (q (w 0x85212fc03708c2 0x156c12f8227169e 0x7fa113c46103aa 0x52c3fa82230792) (w 0x12a40c582270926 0x156c0d38085006e 0xe02113c46103aa 0x14546a086c90802))) (q (q (w 0x3940c187f502e2 0x6c11385870b12 0x22404280370952 0x89e23081d50ab6) (w 0x5c467285150ebd 0x162407285cd0fea 0x6c0ea84610b0e 0x2243e580850952)) (q (w 0x1bd212fc0370956 0x224c163873d0d62 0x2143fa84930b1a 0x1ffc0dd80890f96) (w 0xdc25588030952 0x1e9c0a586f48547 0x7fc08f8137062a 0x97c0c582a30446))))) (q (q (q (q (w 0x22401b84ab044e 0x11840ea855b034e 0x27bc10f81fa8317 0x754230855b0316) (w 0x21401b84a90036 0x44c6728e0a8317 0xd5400d81f1046e 0x7c620085b28227)) (q (w 0x91460a875b0f99 0x87c681873a843f 0x7c42b386ed0c4e 0x99c0618015062a) (w 0x7fc08f813708ea 0x13f453b85150226 0x11843fa80e702e2 0xdc254801b03aa))) (q (q (w 0x15440d38089010a 0x1cea089c18b06aa 0x33d43e441f1960e 0x1bb4301864b158e) (w 0x22401b84a90ace 0x6dc01b84a903e2 0x22401b84ab0952 0x24b450185ce836f)) (q (w 0x119412b821f8c8a 0x6ec3d281df0906 0xdc25484ab0ffe 0x22401b84ab0f96) (w 0x89e2e788008447 0x11fc265866511de 0x77c230848308ca 0x1bb4313860304fe)))) (q (q (q (w 0x60c2b386e3104a 0x97e5e487c8846f 0x4dc10a813f046e 0x159c37686270112) (w 0x69c0ea830904ce 0xdc254801b0316 0xa8e0b48516846f 0x118425382c30952)) (q (w 0x44a152c037010a 0xdc25482a50ada 0x21423084a70586 0xc5609984f2854b) (w 0xdc254814b157d 0x44c0b482c3010a 0xc66230827f062a 0x35b411b82090549))) (q (q (w 0x99c53a81b70446 0x6c0ea818b0632 0xc540d380370952 0x200a0c5c46104fe) (w 0xadc3e5873d12a2 0x33942c6855b068e 0x2c40618a7703ea 0x129c15180e702e2)) (q (w 0x23c05582c50296 0x6c25581d50316 0x22404280370952 0xc5416382c3034e) (w 0x1f32073c46104fe 0x189c30187a9044e 0x62e2b38c150dda 0x56c30b814504bd)))))) (q (q (q (q (q (w 0x60c3c487c9035a 0x16ec26085830316 0x21043698c150972 0x1bb437086e90c4e) (w 0x23c0e4415b8ace 0x24a410381ff0317 0x2140ea81ed0b9a 0x6ec04487cb0036)) (q (w 0xdc25584a90ffe 0x6de2be8894835b 0x1ffc0dd81ad1006 0x68c25282f702b6) (w 0x77c24184650476 0x129c27e803b0952 0x22404284610296 0x21320d1c0370956))) (q (q (w 0x1cf40dd82450842 0x7c20d6c7cb0ffe 0x145c17b815b048a 0x56e27e81ad03be) (w 0x57c0b48a0b0225 0x159c376860302b6 0x12a42418465035a 0x118425384fd0076)) (q (w 0xdc2558089010a 0x68c10a80b10612 0x44a042c1d50296 0x1ac40ff84f1045e) (w 0xecc05581371c0a 0x75423080e7010a 0x2160d380370952 0x12a404289250f71)))) (q (q (q (w 0x852044cb07006e 0x7d457d40e79a6a 0x1eea089c1d5023e 0x12a43ff80850b4a) (w 0xde01b84ab0112 0x1d2042c7611235 0x11e2044c069066e 0x24943c0415b9a82)) (q (w 0x1eec03987ca8347 0x6b662b88d2834f 0x7b613986a70acd 0x16640c882dd1149) (w 0x1c586825704a2 0x2b0c6cb86848323 0x34ec66389d483e3 0xb8c48841f589c6))) (q (q (w 0x15f447185931afa 0x192c2be85950776 0x210437188250dda 0x298c18285610dc2) (w 0xd8c3774207982a 0x476135811d022e 0x10fc22183d70e05 0xd941b5422399ee)) (q (w 0x93c0bb8592844f 0x257416e8c98846f 0x25ac371882505b6 0xaca127c55f0dd6) (w 0xe241a788a505fa 0x21044108ced10ee 0x203c0cb88768547 0xa964598368832f))))) (q (q (q (q (w 0xade1fa83fb0ebd 0x32f216dca930035 0xff4305431587fa 0xcde21684c88633) (w 0x20f21b1c1051955 0x170c23943658b86 0xe761ac862e8717 0x2a7a1dac5c30d69)) (q (w 0xa7c48243b987f2 0xf1e25e88e08787 0x37c21e4c509180d 0x11844e443cf8b8a) (w 0x11be0dc8b5287eb 0x2baa239c1b913ed 0x2a9c2da44778126 0x124612d867688fb))) (q (q (w 0x23520c8c5f70321 0x1e0a249c6311af2 0x2fe416044a58146 0x3c1d944a7898e) (w 0xb0420c844c8983 0x1652226cd1b0d96 0x1ec2264c57f0776 0x2a82278c7c100e6)) (q (w 0x171c5dd4405880a 0x1446193877c89e7 0x313228ac5c51819 0x60c3d9452f895e) (w 0x218c654456d80e6 0xbec43b457f848a 0x9f4158458185fa 0x10a40b7427d8566)))) (q (q (q (w 0x10a668482b082df 0x283409f8d4f02ad 0x320405887f10422 0x180c313899501a6) (w 0x27436d86870d06 0xeb43e687e71552 0x75410b83af0f7a 0x2a644a445998052)) (q (w 0x29e4108873f029a 0xdc0ea80b10172 0x20842fc88448b3b 0xdc3f8859d19b6) (w 0xd2401482170b32 0xebc3de83ad0f9a 0x336c41b8d1c8b33 0xbec684459d8692))) (q (q (w 0xda440282b30782 0x17fc4358821132a 0xa4c1a485fb0bf2 0x16861a489fe8783) (w 0x2d405d83c101ad 0x1f343fd87f10b3a 0xebc3de80a3075a 0x167608f8dc48783)) (q (w 0xda413585a3922a 0xf0406b85fb10d6 0x28c1d687cd0692 0xf061d787bd0b32) (w 0xf043f38aa91ba9 0x1ef41a485990146 0xf061d683af0f9a 0x4bc3438549100d))))))))) (q (q (q (q (q (q (q (q (w 0x4be0518129088e 0x111e435881710d1 0x121a2ccc0850e7d 0x4bc0148cc50b4a) (w 0x16ae3f383c1086e 0x173608f80b10f1d 0x173e10b893f15c6 0x173c2ecc09b0f05)) (q (w 0x17622fbc08f0376 0xf0421b8487198a 0x37cc3c145d98bee 0x17de1e087e7198a) (w 0x29c405880c30b31 0x15e405584b10cde 0x85c0ea81cb0b9e 0x146c0dd88bb0052))) (q (q (w 0xf042d587bd0fce 0x121c2fb45998bb2 0x3fa2ccc4370b32 0x101c09f830d0c1a) (w 0x1cfc122884d15e6 0x5fc0dd876b066e 0x1fc427f81d5042e 0x55a07fc599006e)) (q (w 0x8ec09f87fd0c3a 0x29546d4880d0422 0x1fc407f87cd08da 0x85c0ea803702fe) (w 0x15aa07fc5990376 0x1e0c186c1bb0136 0x4fc4c840ff81fe 0x16e62dc827c8b57)))) (q (q (q (w 0x1ef22e7c0b90109 0x2b8a07fc0ff0b4a 0x129604784a5042e 0x147a2d2c5e90a55) (w 0x166407f8801090e 0x15a207fc4370782 0xf062fc86030d46 0x200a2ccc3210885)) (q (w 0x17de07f85d9924a 0x35a305c1b915e5 0x1a8c0588603094a 0x17641a4843f17ae) (w 0x103c1f285f70fb6 0x1fc2252c5f70fb6 0x10c418d45d9910a 0xd3468445f786b2))) (q (q (w 0xd2e1b583670696 0x2c62317c1d50421 0xbe4235863113a6 0x195c57b82b10a8e) (w 0x242c4ca864902d6 0xfbc1ee886b102e 0x26ac2fd85ff0c02 0x9cc3e2878901ae)) (q (w 0x11ac1f889aa88d7 0x2604357446b84e6 0x11ae04e846a8c9b 0x2762327cd770cb5) (w 0x1dc232dc1b109b6 0x136c47746718222 0x103c0cb4677904a 0xa45838780832f))))) (q (q (q (q (w 0x504244468987a2 0xf8c33845038a06 0x2540508ab88ce3 0x16844f384db005e) (w 0x11943b6877b136e 0x179c0ac469d88be 0x2474496808f0562 0x190c322856b104a)) (q (w 0x41438886930372 0x1fc50f8d7a8bcf 0x1c9c3b883af0bce 0x171c3ce8c610d3a) (w 0x120c344877f0f02 0x2b61d680ac8d3b 0x1e042e3869d0ee6 0x2b234ec6890efe))) (q (q (w 0x21e466740ad8b8e 0x189c43581570cae 0x195a353c70d0e0a 0x90c4528b470c4a) (w 0x16ec67583871aee 0x4fc3538877089a 0x15f424f84a309fa 0x34a1c3c295051a)) (q (w 0x1a1c07a8603098e 0x1db46bb8a4f0c9a 0x14dc38246a788ca 0x1174353844d0582) (w 0x1a243b6877b070e 0xb4a1c3c2950ef2 0x129a169c4d907da 0x21e4527838d0142)))) (q (q (q (w 0x197443588251042 0x1db41c382b10cbe 0xd241698465136e 0x107c41143878afa) (w 0x1dcc1a48387051e 0x32143b889b7015a 0x171c34e8779095a 0x1a243bf84650f02)) (q (w 0x2ae21c6c925070f 0x332c5468b170cee 0x1db43bd87790f3a 0x113426380d4894f) (w 0x93e3b6877b049e 0x113415c8a2d1a8d 0x28b45ab42b98bbe 0x244069453784de))) (q (q (w 0x9dc069c2b9098e 0x180c15982b5052a 0x1134375896b0dda 0x1b8c40b88250a6e) (w 0xa562b286e11082 0x93e1558277049d 0x1dec29b80d30899 0xc1a069c76d1082)) (q (w 0x34c56f8b0f1676 0x113414a824f1a5a 0x1dec2be84a70906 0x230c41086270eda) (w 0x1bac4b586e11082 0x1dc408887730a6e 0x1a243768603071a 0x15943718817104a)))))) (q (q (q (q (q (w 0x160415940d3870e 0x4443b980d3051e 0x21044b5838d0ee2 0xe1c2b286e10dd6) (w 0x95446e821e81a7 0xa43b686890376 0x93e5178028843f 0x47c50a8cc91229)) (q (w 0x24b40ab8159027e 0xd241274295923a 0x191412b424f8ee2 0x29144b942b9852a) (w 0x1db4282846d0832 0x90c014857d0376 0x87e3bc821f047e 0x1a243bb81bb0571))) (q (q (w 0x23e210fc21f0573 0x219c45c89631bde 0x8fc2be81b908e6 0xe360e18e02870f) (w 0x132c27e8c0b0a61 0xd041c6853f0a7a 0x86c11f83870e22 0x1dfc2e3876d0e86)) (q (w 0x86e014857d043e 0x20ec22b83d31399 0x1c9c08284cb09ca 0x32143b883490cfe) (w 0x12b4014857d0b8e 0x379410f877f0682 0x1dfc25685c70682 0x17421c3c461043e)))) (q (q (q (w 0x1ddc1c387110372 0x32143b8821b01a6 0x1dfc2e38029095a 0x321412740d3843e) (w 0x86e10f877f0b8e 0x1de44db809d0b41 0x1dfc10d84af01a6 0x318441d424f843e)) (q (w 0x179c3934387943e 0xe1c40c80b9094f 0x1e742e38029080e 0x86c257877701a6) (w 0x1dc41d7821f0efe 0x31842534387849e 0x1ddc069879d0052 0xe1c03f821b095e))) (q (q (w 0x171c1278771075e 0x1dca03fc21f0efe 0x1dc42f6807f015a 0x1fe03f87730222) (w 0x1fc3ba86710051 0x1fc2f18774815b 0x34e014857d080e 0x1444586800702b9)) (q (w 0x192c34c86fd15de 0x2b4343886b117a 0x1db43bd81110ee2 0x27b4014807f0eea) (w 0x1c9c06383a1068e 0x34c0888771047a 0x1dd43b6877b015a 0x2e12069c02900fe))))) (q (q (q (q (w 0x21046fd8b3b12d2 0x1a5c32588251042 0x86e2be86a30d32 0x2e1445289230e19) (w 0x6c45d98b3a849f 0x203c4468dfa870f 0x2424318879b049e 0x1dec31583d70436)) (q (w 0xe1c207882d0eda 0xa403f87750afa 0x37ec44681968437 0x19244378568894f) (w 0x48c34845318c82 0x179e1f58b708247 0x1dca2f6c5cb1885 0xa41f580d30c56))) (q (q (w 0x178a069c07f0eea 0xa543684671881e 0xcb45fe84fd18d2 0x5140a846778376) (w 0x35c2538b3d0042 0x18c460180010c36 0x21bc22183210582 0x192c30186270d16)) (q (w 0x1c1c38583d707ce 0x13f464e8bc30e1a 0x87c3bf84ad17d6 0x1dec3b9857d081e) (w 0x1fc3ba80290eda 0x210448f40018906 0x2bbc3bf8697095a 0x1dc403f877505d2)))) (q (q (q (w 0x1e6c47c40218052 0x196c340832712e2 0x1dc43b6877b04e6 0xeac05680210052) (w 0x54603f877501a6 0x87e2be89c10e09 0x87c25c8b1b0ba1 0x2b43b6877b12e2)) (q (w 0xa406983ab0ee2 0xaba10fc07f0eea 0x18f434d85f7123a 0xb5c193826d0a22) (w 0xeac3b8807f0eea 0x105c393821f01a6 0x13f406983ab0042 0x110403f877517fa))) (q (q (w 0x1dfa010c1510eee 0x5443bb80210cee 0x6000807f0eea 0x86190828f1241) (w 0xe1c416834f049e 0x15f4207821b094e 0x1dd4014876d0ef6 0x5463b9877700fe)) (q (w 0x2b403f89470ee9 0x1a6210dc0290afa 0xeac3b880ad13b6 0x35b2127c02901a6) (w 0xc6a157c74312da 0x2bfc18f82af092e 0x101c20b8727049e 0x1fc3ba823b0436))))))) (q (q (q (q (q (q (w 0xeac3b884ad0aaa 0x23e2127c02901a6 0x321a157c029015a 0x1a04203831f1972) (w 0x2d6c09d8499074e 0xabc1228727018e 0x155c03f8775049e 0x1dc405684ad0aaa)) (q (w 0x93e01480d30756 0x91439380c7147d 0xabe01480ad11f2 0x1c9c0638bdd0635) (w 0x8ec10d8407082e 0x1dd4127856f055e 0x34c2aa855700fe 0x5441d58771136e))) (q (q (w 0x423082b90efe 0xb9c014400181a6 0x1dd4014862b00fe 0x16dc47c415180fe) (w 0x1a7c1938391043e 0x1dcc056807f0eea 0x89a10dc02902a2 0xa5c19382ab11d6)) (q (w 0x87e4de857d0522 0x1b0416084dd1ab1 0xeac10f8770844f 0x1fc3ba80d3015a) (w 0x1dcc10d877b0052 0x6000877902a2 0x1dec565402995f2 0x158c37686030eda)))) (q (q (q (w 0xe8a03fc0010f02 0x2cca056c42d076e 0x6fc6df40d381e6 0x1e0c0698727018e) (w 0x25ac158826b1396 0x159437086eb1082 0x120c3a18a11051a 0x12a428d80010f02)) (q (w 0x4d433140d38eee 0xd6c27286a11912 0x11042fb831b0c7a 0x3ce23084a905d6) (w 0x3cc393809d0895 0x180c4208877080e 0x1dc42b186ed0dc2 0x3ce00087810222))) (q (q (w 0x2cfc63983b71451 0x272c4ea8abb03ea 0xbac28d84830002 0x4d63bb84610952) (w 0x4d43c180f31829 0x1e0408880d3093a 0x366c27e87770002 0x43c0807f0ee6)) (q (w 0x3ce0008a8481a7 0x1e0c3098581044d 0x9b413a89d50262 0xacc158811f02ea) (w 0x4fc146815502ae 0x146c25484a1093e 0x2094420896b01e6 0x1b8c37086eb0c4e))))) (q (q (q (q (w 0x118406985650dda 0x1dc43b6877b0eee 0x1e0403f87730222 0x113c14e40d38002) (w 0xbe4079c66d0ca2 0x9cc57b88790562 0x9e4375896b10d6 0x1db43bd85650dc6)) (q (w 0x1dcc08887710906 0x3ca09ac0010f02 0x2d7417c886b15aa 0x26ea079c5650dc6) (w 0x30f20a8c5830776 0x54431886750f36 0x7b43a28b1882a3 0x2d74079865702a2))) (q (q (w 0x26dc11582b105f2 0x21ac420896b026a 0x1b84375864b0c4e 0x1a242b286ed0dc6) (w 0x4443b880d308ca 0x1db43bd807f0ee6 0x1fe00087810906 0x35c06a80b71aed)) (q (w 0x103428884150582 0x3ce0988cba81a7 0x379a09ac0010345 0x8fc121817719da) (w 0x1db43bd825104ae 0x23bc1ef83f30afa 0x192c412884111da 0xa437686e30dc2)))) (q (q (q (w 0x1e0c3b9807f0ef2 0x4d43b881110c52 0x1112000c0010f02 0x361452440298322) (w 0x104440e80b906a2 0x34e43780d280ff 0x1b22088c5c51191 0x26d209ac3f707fe)) (q (w 0x11ac3d6415185be 0x6460548b4882eb 0x6120d1c3850005 0x104435e41858752) (w 0x7b649287b0837f 0x1714468421b8306 0x89e2f78666843f 0x1ef2115c4550765))) (q (q (w 0x5ea127c7cd094a 0x23a454b429d8a52 0x60c03987b8855f 0x10cc18d42b99002) (w 0x32406083b285bf 0xba604d800085cf 0x21dbc9250f59 0x2e7c00043bb926e)) (q (w 0x10462b687c2881b 0x13e210dc21b0f81 0x118448a847b04fe 0x2bca20ac1390956) (w 0x7d4450444b848a 0x113e01c8dae83eb 0x7d21b5c94106d5 0xc845b441f5857a)))))) (q (q (q (q (q (w 0x33c46fd815d114a 0x1a8c68a851115b2 0x180430188af0c92 0x57605180d70bf6) (w 0x345425c8dfb060d 0x22bc4208649089a 0x17e430083c1064e 0x103c06b8b690bf6)) (q (w 0x21bc67b844c857b 0x190432485311082 0x24c2ed85df1b12 0x103c6b282bd013e) (w 0x5743de83ab0f9a 0x310c22ac7fb0f52 0x13f401b80010906 0x118428d84ab17d6))) (q (q (w 0x125e2ce847a88d7 0x2fac23584998a4a 0xdc00084ab08c2 0x52c5af8bf488d7) (w 0x7741538b3f0476 0x47c01b8001039a 0x2fc4d385e2854f 0x1c24128449d8182)) (q (w 0x98c24e820f0476 0xe42be82a718fa 0x14942b7847908f6 0x12ac2308beb09fa) (w 0xdbc4cf85fc854f 0x1274143816506f2 0xe459f82e50afa 0xa74287847b0a7e)))) (q (q (q (w 0x12ac2308beb006e 0xa761ae801882cb 0xa1400789af0761 0x13940b8829d04c6) (w 0x2dec21b816509ce 0x12ac2308beb0a1e 0x305c2bd839682cb 0x8541d8823b06de)) (q (w 0x52c1758bf500a2 0x12ac230843702ca 0x32743d64165854e 0x156c37983551082) (w 0x15f44d7858b0b26 0x132c273800f02e2 0x5945f888491116 0x2fac2878b7b09fa))) (q (q (w 0x44cd84ab08c2 0x47c4724165806e 0x76c0b884e708f6 0x11845bd8165039a) (w 0x59601b80010956 0x5943a683ab0e81 0xdc00084ab1336 0xf2c2c6416588d6)) (q (w 0x59424c8c42853b 0x11845f580370002 0xbc45f841658956 0x11844e2893b050a) (w 0x11842fe83b30956 0x59421b85ec854f 0x11840fe85fc85cb 0xdc20a816302be))))) (q (q (q (q (w 0xbc46e783b285e3 0xdc1d8841502be 0x12ac2308beb086e 0x3222178c2e502ca) (w 0x5846cc435d89f2 0xb9c1d981dd1066 0x2fac17883ab05d6 0xb940b284ab08c2)) (q (w 0x20044cd87b882c3 0xb941d582f18cee 0x169401b800102ca 0x59425584610586) (w 0xbc2172c1610012 0x12ac23082e51276 0xdc000816102ca 0x43d0815c82c3))) (q (q (w 0x8244994165806e 0x19dc0b287b885cb 0x58401b8195009e 0x17f44e283b282cb) (w 0x57c644859b0b4e 0xbac1a983c30a2e 0x12ac01b83ab12de 0x19dc3e442f188c2)) (q (w 0xbc401b8161032a 0x12ac2308beb02ca 0x17040fa416582c2 0x32ca0b0c16102ca) (w 0x305a0b2c0371576 0xbac59f81dd06b6 0xe8a0fac4ab08c2 0x6f438a42f18412)))) (q (q (q (w 0x242d241bd8f72 0x249c0c381390586 0x12ac2308bf1122a 0xe8e49b87ae872f) (w 0x6ec2c982950df1 0x1f5c3ed857d052b 0x151464f43c3875a 0x40dd829502b2)) (q (w 0x7ac4328592852b 0x43dc8d690afa 0xf2c14a80fe8797 0x61c09c803501fe) (w 0x2fc42658915023e 0xf0c62185cb006e 0x20d214acbf10996 0x1c621e1c5c3075a))) (q (q (w 0x28c03a83318662 0xf0c3eb87af1c26 0x5c40cd8a41034a 0x3c2c383591296) (w 0x400d846109de 0x4e401580350062 0x245401b8bf1030e 0xa5414f828d0956)) (q (w 0x1c64051846e8337 0x1b520d2c3ad0f5e 0xc7403a81a505ca 0x524548852b0e02) (w 0xac0cd84a3093e 0xc40c38139006a 0x11845f88915023e 0xae25580370002)))))))) (q (q (q (q (q (w 0x76451d815f06b9 0x82450a829f001e 0x12ac23086d50406 0x16aa018c2e7006e) (w 0x1ebc25181bb0146 0x61e1d683990fae 0x61c36a803101f1 0x118417382850506)) (q (w 0xac25580370002 0x76429985ca8063 0x61e141800e81f3 0x10d405180fb0661) (w 0x16342e187d70f5e 0x156c0bd8c8902c6 0x27cc5df835b05da 0x61c1d9828700ae))) (q (q (w 0x80407c8d410066 0xbac00d8c430daa 0xc401580370002 0x127c14f828d0942) (w 0x55a07cc4610956 0xeb43eb81bb10ea 0x127c09f828d01f2 0x9ac25584610942)) (q (w 0x352c32f40f98056 0xa342d584a281f7 0x6ec05180fb0562 0xeb41d587d70f5e) (w 0x2b0207dc4ab08c2 0x32240fa815f1476 0xdc255846108f6 0x66e125873082f7)))) (q (q (q (w 0x31ec63788a9080e 0x28ea0d2c7d70376 0x170c1ae852b02be 0x24cc0bd82ed034a) (w 0x3e427e80fb1886 0x1184015826b0062 0x58401b80010956 0x1f2404187ac8057)) (q (w 0x190c2a28c5e8063 0x20e0dd8ac712e6 0xba404185970f71 0xa9c2ad83470002) (w 0xfd40fe8bf50402 0xd740af81631476 0x1b5423085c301fe 0x132c62180370956))) (q (q (w 0x1efc0ca85ca8107 0x20e176808281f3 0x2fd416182a71b31 0x58c51d851703fa) (w 0x11ec644803902be 0x118407c85c30106 0x20e01b84ab1886 0x132c07cc5450b25)) (q (w 0x17ac37e847b03ca 0xa9434388bd023e 0x3ee051834906d2 0x1efa0bdc037072d) (w 0x36620d2c1950b86 0x156c153835f0016 0xb341ae81630b1a 0x52c10085e90586))))) (q (q (q (w 0x5ec04184a1093e 0x118462186d5034a 0x6f2041c0370956 0x132c0c08075126e) (w 0xb601c802d08f6 0x9ac143803306ba 0xe5c161830b062e 0xdc00083af1a66)) (q (w 0x12ac250814b093e 0x58c2c6417b88c2 0xb341b7835d182e 0x118410583970586) (w 0x2ffc10083a30956 0x1194241817b0b96 0x127c01b80010106 0x118425584a10296))) (q (q (w 0x60607f87da82f7 0xc741ae802d1b31 0x118429582c3061e 0xcc13580010956) (w 0xb61d78037072e 0x57c64482ed06b9 0x11841cb802d1476 0x3222016c0370956)) (w 0x118451d815f12ea 0x15f43eb81bb0956 0x338302 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,125356473065558),(3,1711543788650594349),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(16,53332622893135),(19,62871669684270893737582734),(20,7708187255893969360901993266790466),(21,1121528264114610391),(22,41875732781499619960537201387272585341),(23,463926291654541350),(24,8855401042257464098902),(25,41875732781499619960537200836308533344),(26,1121514519010779269),(27,15504023733),(30,6509994015),(35,139103523479639),(38,15436669071),(39,876630),(41,5192913424614001442187910292619424),(42,712735),(46,71334740884036637108084869),(54,626472924366137529570195841204),(57,16979255381),(59,62871669742819887916654734),(60,9335178533710866424028),(63,6937277362911205783909408464011295),(65,75264487748623469211467872),(66,3221479446),(67,8191322758108935037013),(68,68009715098090362155139208),(69,1017931177758515355),(75,1026938368556441637),(86,614085665033046962204574998678),(89,544993833457541124),(103,23018520596),(105,129667624807785148856156191),(108,968372883985096801),(109,262466865186185465618499887131),(111,999901932284960910),(113,16778936483),(114,9335083925129450070164),(115,1333169955252912176),(116,1612345298024448007),(121,732948758642256658407194943492),(122,195719848542213),(123,1121521665768611924),(124,208915598770227),(125,574473397570080704178044829749),(127,138555177050236),(134,762603104460553606615871422470),(135,1139547610023633080),(136,76473450493253093336817872),(137,1333165006578172053),(138,13135667103081949831245),(142,114856402206330995014672405),(145,368645),(150,3547167),(151,6778691637),(152,10773348927599370608644),(154,9335065932723589333078),(156,98967590576260),(157,1121523314164293729),(158,125355869642884),(162,1324114368627269638),(166,126455515504774),(168,1711436586065436741),(173,71335183677961896652873934),(174,477434892520013877),(176,136904701681761),(178,9335174030110903541972),(181,1531279404348096532),(182,563012082741321776),(183,77379554476576516424859807),(184,102266259734690),(186,117661972078678),(189,5111783786804115933725865683165280),(190,56498437436918622877469716436381769748),(191,8449568153646822473861),(192,138555176222816),(193,139102516093015),(194,9445746396066402181280),(195,1031444175261311109),(197,97866602422385),(199,1333227124756348934),(200,9298118379386046562428),(201,13503521126143398363185),(202,139103724535895),(203,1720443783642538031),(205,8264852974242586411056),(209,125358755455073),(211,1139547059529613432),(214,7969952819275179122823),(215,162196756119558),(217,119688268305299409180672066),(218,21475205137),(219,68726859218992),(223,436896997979709462),(227,131954080358574),(228,97866602127380),(229,1026939476591943827),(233,1787960941393371154),(235,80273342496881),(240,6510313489),(246,125358553636964),(248,1788082989532987410),(250,75567051244920453209825445),(252,138550814466100),(254,9298289548613519884462),(259,37783396479484438648471614),(265,115460385735012014806450286),(269,1139536064412590180),(270,32038858743756181790359570),(271,76473450434700799750308045),(272,896320791397974151),(273,7139717697535322645810782765695020),(274,56630687735830),(275,2695441),(276,124258908332187),(277,594281042293027106007618306180),(281,68727060865109),(282,16912982196),(283,14020966716627682312237),(284,140754200363189),(286,4612163453319907917855),(288,32040297639329678275895302),(295,138552828133500),(297,62129789739070),(300,80273342496835),(303,1333197445459001382),(305,887298196832829572),(306,896305396087570564),(307,950348591616016516),(308,124804368744580),(316,1878069770868924493),(318,12102523333613953007620),(320,558512880086581315),(323,116561924366468),(324,125358017388676),(325,125358554259588),(334,138555311251642),(336,8191322758109539254407),(337,562200971036781193234012008184087698587692),(340,126457663250566),(342,13209345994085242626116),(343,68725986730020),(347,9150598491986426708088),(348,1080932088410931287),(349,481941791756042293),(350,2271902254457927663618276869971988),(351,4169459615997910335558),(352,15053020595190753755202),(354,923326993851793540),(356,563012082741289008),(357,932334193106534532),(359,1463717712080592900),(360,986377388634980484),(361,4612235513112969232461),(362,119860593524899),(365,139103590449315),(367,968389382498730143),(368,13577312605486631723077),(371,131955824976004),(376,7969961829224420941991),(377,9445872513900143747292),(383,210015110160455),(384,33853686508386851798302724),(385,8377581055865370199753447348756550),(387,1842030525603495980),(388,1040435979473903751),(390,925749),(392,21542338596),(394,1139534415615606868),(396,1139532216055480416),(397,999917328870719647),(411,123709488275615),(417,563017029804802068),(418,3088415),(421,102762605791365006471888902),(424,188022797295635),(430,623994323909329235074046394540),(431,981902380739747986),(433,8301967182756440096913),(434,9335174023513430990996),(437,1481734860644581396),(438,9187478468785342161058),(443,153943977402527),(451,68727664844845),(453,9335174023513430991036),(454,1085469776657268881),(456,8389402718),(457,1788082989398769695),(458,51681207689236),(459,623997044287580282018235711668),(461,136904768684213),(462,1013430327178879111),(463,123160269267102),(465,1008922873152929845),(473,131951194325124),(474,9335174029560744943764),(475,117661972242518),(476,77380587557302186171629781),(477,12080619605),(479,15237452008780970213426),(480,154487893975119),(481,1139547610023682263),(483,33854018585804027250196524),(484,463924643528040470),(486,423372453390450708),(487,626470506366910834173971660960),(488,8389533797),(490,1720437186975424543),(496,4169459609949992255536),(514,8389320735),(516,193520556793943),(518,633901773896662832674883518516),(520,1139537163924217958),(525,188022595969055),(530,2150173131189928875084353894891550),(532,812120705626226030128652238854),(541,1040450275608535175),(544,1085494519158989007),(547,1878056575655247892),(549,3221536799),(550,8276168938333729681868740755030082),(551,8892344070006422151333),(554,5111783779848586077299158035472437),(557,5192910949640395834671003363549344),(561,15436906723),(563,118209849376915),(564,1878069771338817604),(566,62129319952471),(567,2416082961),(568,1612442605139566599),(569,4160929809),(571,47832312872979),(574,5192923327529778987907505672716469),(579,9482761497890326970464),(582,886432171481282706973655941223),(583,13209409044479287631951),(584,10330627089074479530053),(585,519971729674304447843774417452243958054956),(587,1062977070778040373),(589,563003285842878534),(594,138546787311701),(604,25636487227),(608,8855419053362740609158),(609,1657386790648668208),(610,1769950940997263366),(611,1842020080779714564),(612,208915598663771),(615,4169459613248996786207),(617,1139534415213011065),(618,9334710100518767632471),(619,14611406631727425896514),(622,13429734148748914294828),(623,990910129817288852),(624,307042076661112988414421516332),(632,1139536064413335652),(633,75264524615085071063580817),(634,1878069770868981813),(635,139102583545977),(637,1878069770264682516),(641,1612350795918622767),(642,62128246087728),(643,126459138850869),(646,7969961829221198995536),(650,9335137998564702724284),(652,131407076245678),(654,1824004582758588422),(655,1153058409979617496),(661,8855482117502896029894),(662,55529901039664),(663,1121528813736173783),(664,176478126530639),(665,1013430327178879126),(666,12545173129390964776980),(667,14021128846214200860749),(668,77380587498733947921416342),(678,68727597457458),(681,262470492037476332793527386156),(692,1860180166660776015),(693,393236),(696,8302025743299115630788),(698,562996688168853554),(699,81923415244853),(703,8188051487),(704,210015110176847),(710,138555311210682),(712,1121521665903853652),(716,193520556818511),(719,1265558230038773780),(720,463918596079779860),(721,1121523316177797173),(732,812118892016068118705405476868),(735,563016480049242132),(742,11074199600),(743,5838864415),(745,117659824472085),(746,5369282582),(747,162734499340326),(748,9298194909241214246999),(749,1823994134176776196),(750,76473745587109028974706869),(751,1842008532686258180),(752,8458398706495536186236740628414484),(753,68727664812126),(754,1819512527131123748),(755,68725986951216),(757,3547445),(760,21475319839),(761,25994340227052891329839108),(762,3318039),(768,3514649),(769,3547417),(770,3318043),(771,3416349),(772,3514653),(773,4161060881),(774,75263823593770421912248452),(775,3252517),(777,3350821),(778,89464274084530963500548100),(779,3252519),(780,1878069770264682532),(784,68725987049503),(785,93095405637101061159690290),(787,3547433),(789,68725987049559),(790,56631359103007),(791,101167217819798),(792,14942340130748496445506),(794,8389402711),(795,68725651447861),(796,1612350795918647383),(799,80273342496875),(805,3547457),(806,2924564),(807,252565763055637102945328340998),(809,3318085),(811,19865051181),(812,3318097),(816,563012082741321798),(818,991299),(820,1026900988382969956),(821,954843394345042004),(822,14610298737421724516418),(823,1134987379439861884),(824,68727664812119),(825,963850593599782998),(826,2271892347914856037619194541916176),(828,1724939137335443543),(829,1035908187637710950),(830,9150598493085333971064),(831,67076048437279),(834,1787965337157812228),(837,3449175),(839,4501501001627026997318),(840,368676),(841,2621457),(842,1008886589873487968),(847,53332488618054),(850,1121528813870391512),(852,3449189),(853,3481957),(854,2924825),(859,233653805031521),(862,53332622835734),(863,2271899778577775274351287710793772),(866,1139547610023649464),(868,981902380337037398),(873,3481969),(874,1121523316177961144),(875,1013431976379195590),(878,72846304058987637320040653),(879,8302007727800624390277),(883,9335065929974743187604),(888,991280),(891,1878170376182726709),(903,762603103169222970812622077958),(905,8412544059460740612233),(909,1261128856238702788),(910,1720443784716410974),(911,16107307057),(913,193522435891294),(917,711649014467035166),(924,62128917282836),(928,127558852722851),(932,229254952943669),(933,9298019301845659697300),(935,972895731105652807),(938,9335065929424987127954),(940,76171514150221969146683555),(941,8120885279),(943,1117012568181407864),(946,991252),(948,8389599329),(951,563012082606669860),(963,68727060865077),(965,1603340847884836949),(967,3221520406),(969,991294),(971,991263),(972,14094924821460748320806),(973,222108462866476),(975,169328750534692),(979,1116972980930379896),(981,68727597678623),(987,15385147574503235821645),(995,93091199117336788429078534),(1002,77380144848943670346965168),(1008,115465624470698664615796830),(1013,153937466523655),(1020,1012738319093439253098075930628),(1026,1540287703718486098),(1028,2892057),(1029,53332622934036),(1030,104465954152598),(1031,210015110283326),(1032,13221855373),(1033,1564793),(1034,925718),(1035,3416421),(1036,51682885550102),(1037,3121433),(1039,169330495365170),(1040,3383639),(1042,3416445),(1043,563017030140936284),(1045,9335034403677772824780),(1047,7584096343),(1048,125359358943319),(1050,9445872500154771898583),(1052,51682885140499),(1055,1139534415213011077),(1056,3383679),(1057,68725315903519),(1060,75264524633102766765932676),(1061,16912982191),(1062,60479448268848),(1064,1612349146651205702),(1065,57430765635211376213082199),(1066,2629753),(1068,3121473),(1069,1720442134777831503),(1070,130307430326404),(1071,210562987049040),(1072,68916815471344631917691028),(1075,4160913425),(1077,3416405),(1078,9335137996365679403184),(1079,3514721),(1080,127558718431395),(1084,1531292599561445461),(1085,262472608100405039659508817964),(1087,14094852763866106617878),(1088,990910679707459732),(1089,1032535088169657762768803504164),(1090,62129319977047),(1091,67076719509535),(1092,210015110414398),(1094,3137857),(1095,8120680496),(1096,27649359920),(1097,68725315600415),(1098,67077591777328),(1099,1715931938080702534),(1100,279252317176627220),(1102,8449622214436684669076),(1103,968382232652865668),(1104,9445872513350387933404),(1105,66528037576798),(1106,262470492037476332793191841836),(1107,959370087072440467),(1108,986407080079646870),(1109,77380144799411771899838671),(1110,1720437186975481887),(1111,3416373),(1112,9445872508950931939516),(1114,21475762238),(1117,62129185398804),(1118,3514709),(1121,3383655),(1123,210013231210558),(1125,116010825990183),(1130,1819512527466643500),(1131,2535563671855633374902139767603244),(1132,3221405716),(1133,75264524615086170844102863),(1134,563012082741002288),(1137,8389599324),(1139,4612235508163019046932),(1142,25502392412),(1143,25502392428),(1144,25503309949),(1145,972895731307806868),(1146,1121514519011033236),(1148,8389361726),(1149,1819630178432057388),(1150,163281033789460),(1151,2629929),(1152,2433072),(1153,116558836432959),(1157,3481897),(1158,77380144799408473028944017),(1161,2271904730338006202848682145497134),(1163,1139547611097522392),(1164,188023401308247),(1165,21475229727),(1166,3449161),(1170,991317),(1171,76171182117838041390874820),(1172,1139514621721690274),(1173,277331515939669825596911108140),(1174,3449129),(1175,959382182504931349),(1176,1612345298226176007),(1178,68727060881470),(1179,8389304373),(1180,563017030140919888),(1182,1445724207446810686),(1183,136901345706132),(1185,1265559329550417942),(1186,1603336999258325045),(1187,549492487162134590),(1188,828761847910023316),(1191,3121495),(1192,68725315878943),(1193,193520556802135),(1194,32038969451241120420904964),(1195,846777897163571333),(1197,27985420380),(1198,208915598770268),(1200,53332622934078),(1201,68727664902206),(1202,34088417640468),(1203,18790801415),(1204,14094852772111974023247),(1205,3514697),(1207,1153058409375523029),(1208,14942340134597927993410),(1209,68727664902192),(1211,2695465),(1213,2550431766),(1214,8389361695),(1215,68725315903541),(1217,3121172),(1218,1121523864994226360),(1219,2293911),(1220,1697913691145871398),(1223,1333125419863941158),(1224,3221536788),(1225,3407892),(1226,3481929),(1227,162735036170285),(1228,6789203556076724977686),(1229,68725986992181),(1230,186925366042709),(1232,180326685646918),(1233,2302014),(1237,50583239688212),(1238,116558367203460),(1239,1017933926738911410),(1240,1153058408905760952),(1244,1783483730447679532),(1245,115456917283210310982418476),(1247,8389320789),(1249,72845455265533977341075592),(1250,70126147164368727669645445),(1251,136901815607429),(1255,103366442524836),(1258,1139543212379906212),(1259,14021128846213328445508),(1261,1878069770264944708),(1264,972894631594008597),(1265,3557064724),(1266,66525822763076),(1268,129757943210147),(1269,1013431976379195542),(1271,828761849185280148),(1272,8389599340),(1274,136901815607460),(1276,62128917102612),(1277,136901949825174),(1278,77380587552798587014054061),(1280,414377900465373204),(1281,3449113),(1282,2629913),(1283,1153058408905744568),(1284,34088081866772),(1286,1121528813870391480),(1287,12819210398),(1289,14942159966418610831366),(1290,1121523316177813670),(1291,2293813),(1292,117658348609669),(1293,15386444595802755612725),(1294,55528894382100),(1295,77380144799408472895103136),(1296,138551284441260),(1297,76169374120719643837636741),(1298,8121065517),(1299,1013430327178879174),(1301,1117010915222388856),(1304,2810153),(1305,1062975421307985957),(1306,4161142804),(1310,33551491928950896100589612),(1313,9298280541413795618997),(1314,309519165997544756919495245870),(1315,4612194981816907989030),(1317,196820165517379),(1318,1657386792527913008),(1321,77380144799408473029337248),(1323,576949881743031782161312530582),(1324,76472970819351584565772492),(1325,101167015649303),(1326,1040435979876712623),(1327,1603336999258464292),(1328,8389599317),(1329,68727597678654),(1330,9445872513900143747260),(1331,1080990368634101844),(1332,1080981565830127687),(1335,1085494519158849702),(1336,1040432680938946695),(1337,105016045453470),(1338,8449437547608159715461),(1340,101167217893526),(1341,14429741119),(1342,76473819184912146277613718),(1345,1121521663688818838),(1348,101167016493119),(1351,116558367203463),(1354,1004420928095150239),(1356,14228299911),(1357,136901949825159),(1358,126457864577158),(1361,8120565791),(1362,1130533264211607716),(1364,1135032458745126981),(1365,1720443782971244575),(1366,15302172813),(1368,123314344738325600836091970),(1369,6174711876),(1370,6510256196),(1371,193536058990669),(1372,262474420603587145679784525828),(1374,7583596564),(1377,2293765),(1378,15938495839774628634672),(1379,2621553),(1382,13209454080476299665487),(1383,28253011988),(1385,69219231389185426411004063),(1387,23623114843),(1390,6510256159),(1391,162734499299333),(1392,77380587593326032837787810),(1393,101167217688724),(1394,9150589481488032718968),(1395,53331683049503),(1396,222655533981702),(1400,32040113316021723254480940),(1401,4161142822),(1402,153943574626425),(1403,180326685646928),(1406,124809201172684),(1408,25503432811),(1409,3547249),(1410,3088497),(1411,991345),(1415,210014908588079),(1416,1612345298024325127),(1421,222108462825521),(1422,25636356155),(1425,162730271219717),(1426,2687043),(1428,25636462686),(1429,18791178245),(1430,2621485),(1433,991254),(1434,1603340847884836932),(1436,262472608211071987802305511428),(1437,1711436586065633325),(1438,2621499),(1439,108312969494662),(1440,193520556802079),(1441,1026940575633997924),(1445,11208171568),(1446,855781795802587184),(1448,8120565796),(1449,3221520404),(1450,8120746052),(1452,1720568578346590287),(1453,968378385436033183),(1460,53332622835732),(1461,104465550336023),(1463,229254952820756),(1466,2891798),(1468,8188051518),(1469,1085495069049110703),(1470,6308741179),(1471,74961592143371466978656376),(1474,7748142940296344128765738736795692),(1475,1612345298024710151),(1476,886432171481282684980134993958),(1477,8389402655),(1478,8412688192243149996164),(1481,9445872508951535780027),(1483,507924),(1485,1121521664158769324),(1486,2629783),(1488,7674638256168252850309),(1491,1121517267924459668),(1492,3221536790),(1496,1121513417351659653),(1499,60479649480735),(1500,508963389251649567),(1502,138555311235258),(1503,69823657410009289765077124),(1506,1040432680939151519),(1511,138555311210687),(1514,1139547610023657656),(1515,3579091739247999860758),(1517,1139547611097399480),(1519,10921787597706318102532),(1520,69521204589670402033369222),(1521,1035946675980648595),(1522,4169459609949858037808),(1523,8412544059460740612228),(1525,9187550532977523703905),(1527,1153058409979617464),(1529,972895731307823254),(1531,1139547611097505976),(1535,77380439942792452984569952),(1536,307042983687519092713074475045),(1543,972895731307823239),(1545,563003285842878486),(1546,68727597809726),(1547,1126026915805282482),(1550,990910679573217413),(1554,8389304382),(1556,195719848288309),(1558,186922681524277),(1559,8449599694789078581381),(1560,196266382622740),(1561,972895731106570390),(1562,1121518367436087446),(1565,972894631594926228),(1568,1153058409979633880),(1569,1153058409308528856),(1574,1121528813937500375),(1575,9335137996365948010660),(1577,76473819383094722090934476),(1579,12080816263),(1580,65894242622850078675615876),(1581,1139543212782297220),(1582,188022998622275),(1584,5839044639),(1588,202317723713616),(1589,495449291633590334),(1590,125359358738485),(1593,9335137994716412084412),(1594,1139547611097522360),(1597,1008926177124515936),(1600,180326819881028),(1601,15053034108739421585474),(1602,1153058409375604949),(1604,8707908163813707776172),(1605,6567815600646846144662),(1606,1603338098971279413),(1609,77380587633858430155210914),(1610,8120868886),(1616,1139547610493493461),(1618,1130524467044843668),(1620,2621471),(1622,1040429382202810518),(1623,169331569106964),(1625,9335174030110769184956),(1626,6778429460),(1627,1139534415213011092),(1629,162734633418759),(1631,233653133828164),(1633,1153060606586691772),(1634,140754200232117),(1637,188023401275411),(1640,1612349146651181143),(1645,1540287703248683030),(1646,125358352932996),(1649,1139534415213011140),(1653,210014103625815),(1654,262472003526792244406432153644),(1655,2301983),(1656,169330495414325),(1657,1022438075987951764),(1658,18791194655),(1659,193520556818509),(1660,1139547611097530584),(1661,9482747966750479745108),(1662,262470492037476332790507159556),(1664,1153060608667254963),(1667,12685050031),(1670,32040297616812779986280454),(1672,162734499340336),(1674,169328347815956),(1675,1657386792192319536),(1679,104465954127911),(1680,51680603529236),(1681,5369282580),(1682,169328750534676),(1683,1720437186371239983),(1687,1477237308465479748),(1689,9187491977934352736390),(1691,116561924366485),(1693,1085497268072390852),(1694,1441321209106374676),(1696,1031444175731146949),(1698,98966181159044),(1701,229253879201845),(1702,1860043277261791294),(1704,262474420603564631530274086916),(1706,1711436586065551445),(1707,262472608284849956897687650308),(1710,4464589495231397806084),(1711,139103723774005),(1713,1008905279020638229),(1714,6308945927),(1715,1603338098971279396),(1717,1026919677798555669),(1718,105014904504479),(1720,76473450434699699634307231),(1722,1008893737839919200),(1723,1842018981268070406),(1728,210028196741167),(1732,27114602602),(1735,9335178533710396661980),(1737,3023169),(1738,68725315903510),(1739,18791194631),(1742,77380587593335930254500013),(1746,7342632901535245418628),(1747,108202661326193491427246103),(1749,2535563671855448907461402672087084),(1753,801736952080752790),(1758,1116979577060319319),(1759,596757225156261413453569450134),(1762,434212),(1763,71335183677961896854233301),(1765,1121528814003601508),(1766,925716),(1768,1914091971422199856),(1771,1121523316176773159),(1773,8855482117502895767718),(1774,51682885672982),(1778,633898146602654645969835655348),(1779,945823066051981443245023969324),(1781,77380587498748243787415740),(1782,77380144848951916751347888),(1785,827445),(1786,72845455396146612939251857),(1788,23623114829),(1789,2621487),(1790,851282595832676493),(1792,222669895647238),(1795,67706413686994432560988223),(1796,871606505891918479414442704962),(1798,1720437186975457367),(1800,15238397770200477524021),(1802,42041723994456992720761852625981538463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f43d7836f0ab5 0xd74135816301f6 0x52410082c3124e 0x2ffc01984a30a56) (w 0x120c0bd802d0b96 0x20c255846108ca 0xac01b80010302 0x375c158402d82c2)) (q (w 0x352c30f865f04be 0xcc13583968067 0xb43df83af0f5a 0xac04180370002) (w 0x1cc3df402d82c2 0x1eb413580328293 0x6543df83af0b46 0x40158083005a))) (q (q (w 0x592015c161006e 0x138c48b88a11b8e 0xb625584610b82 0xce0008461092d) (w 0x8a40a5808d04c5 0x2dec0b88dbf03b6 0x20c27380328107 0xde41b782851aea)) (q (w 0x118420287310ea6 0xb40c083ab0f7e 0x168c1d780370956 0x2019c0370002) (w 0x3792041c0370b46 0x14a046c47b089e 0xeb422484510a4e 0x6a44b940538b8e)))) (q (q (q (w 0x162c0c3850f0a7a 0x28520b2c4ab0af6 0xd7c10282cd1a66 0x8d40b28c17045a) (w 0x76c2658a0d005a 0x139414380090016 0x139c0b8808b00a6 0x2dec01b85c7011a)) (q (w 0x11841d684ab0e82 0x162c1e28c168017 0x20c00583a280a7 0x60401b80010066) (w 0xa745df400b805a 0x11ec01c81f5113e 0x12ac0b184e708f2 0x26bc63d403388c2))) (q (q (w 0x32240b884e503b6 0x2dec01b84410066 0x1d4c01684610956 0x8b2019c00b0d4a) (w 0x35b4070858b046a 0x2714045408383b6 0xc5c06f81030d2a 0x8240418c7b0626)) (q (w 0x76c250849f0612 0x5c46b684e50a4a 0x1d4c2308b7b1912 0x139c24b4083806e) (w 0x1cc462186d50106 0x118401987bf080a 0x4255802d0302 0x20e00586a5006e))))) (q (q (q (q (w 0x1ebc0e683730ab5 0x9ac08f80fb03c6 0x139c5de847908f6 0x23b437f85eb02c6) (w 0x100a045c18107a6 0x5c427281db00a6 0x1efc041808b1912 0x2c35287530066)) (q (w 0x11840158b7b005a 0x58401b80010956 0x1f044df87b08017 0xb63f5810c8057) (w 0x1782019c35103e1 0x35c4d585fb07a6 0x1cc11984a480a7 0x42ff8a168107))) (q (q (w 0x275a045c0030d6e 0x1a0c45e86ab0dfa 0x37e08f893e811b 0x1334139808d02d5) (w 0x3e607c81e4811b 0x30c5078a211735 0x75410b8a9b14e2 0x2b8c058881481f7)) (q (w 0x72c07d81d70156 0x40e10b858f075e 0x83409f890102a5 0x163c49f874b023e) (w 0x4360dd81d5042e 0xc407b83490119 0x18ba015c02b099a 0x10b406383a5092a)))) (q (q (q (w 0x236225872c8063 0x234119844b0e65 0x283c511408d8376 0xc4046813f041a) (w 0x163c01583ad1486 0x40c086808f03aa 0x2bca015c00b042e 0x27ec108823b027e)) (q (w 0x43401580af0102 0x75400581bb0206 0xc34000402b842e 0xdda015c02b0063) (w 0x2a0c08986250c02 0x271c0fd80af0102 0x23610b81d5139e 0x2f1450c89ad17cd))) (q (q (w 0x1b14046892914f2 0x1eb2046c21703aa 0xc207bc7c1025e 0x3fc00d800b011a) (w 0x3314036408d8056 0x562036c5c3075e 0x25c5b781bb0c3e 0x23c000806d0f82)) (q (w 0xebc1da8047198a 0xac07f85c3011a 0x22bc441402b8016 0xf4c27a406d8252) (w 0x37cc000408d80da 0x2ea2086c7e30207 0x834044813f0e3e 0xd436f80b10196)))))) (q (q (q (q (q (w 0x2b8c3a58713155a 0x2ac42581c7127e 0x72c07d83b3138e 0x85c0ea83af021e) (w 0xfc45594089821a 0x2f54089c0ff0197 0x43410b87e304e6 0x44a0a9c0890f72)) (q (w 0x54c1d687c900e6 0x2243dc87e304e6 0x178a015c00b0056 0x1f5a044cbd70a86) (w 0xe443eb41138006 0x1cc02387b882a7 0x5840a9880082c3 0x44e3eb8113081e))) (q (q (w 0x4320a9c2e70455 0x436005802b0226 0xb9c0a981dd14ad 0x1e1c41787c08227) (w 0x58441787cc82c3 0x25c2e98abc82c3 0x5860008161032a 0x58e14f8433074d)) (q (w 0xc610b80310219 0x2c435e874f0ba9 0xd4c19681658a1a 0x40e001810282f7) (w 0x20c3c3850115 0x5ec3d841a58006 0x15640e44187830e 0xc1968d6b02ca)))) (q (q (q (w 0xd1c0b541bd870a 0x15e44358a57011e 0x432f81d515c6 0x6f4196812f15ee) (w 0x2c018810d030e 0xe1409781a48063 0x574000416b8016 0x2c0b587910006)) (q (w 0x1ec20b5c385009e 0xc41d5816b0116 0xc61c2810d0016 0x592045c1bb0f1d) (w 0x22a0b5c3ab06a6 0x2ec20c3c0b10252 0x5ac3d841bd806a 0x68c000832d030e))) (q (q (w 0x5ae0058031021a 0x2ea409080430481 0x6ec04589f91412 0x694051812f0e66) (w 0x13c086848302d6 0xc406380b1070a 0x2e40df40318016 0x77c01881608087)) (q (w 0x75a018c00b021a 0x7545f380a901f6 0x441780028117 0x6ec19685e682c3) (w 0x2c018816082d7 0x6ec3b74031821a 0xec404580ab01be 0x172c662858f0f9e))))) (q (q (q (q (w 0x11c3d7408b8b1e 0x22c06fc7db00e6 0x6f4089408b8f7e 0x44e1d58353130a) (w 0x2c411d809d1411 0x24a453c8a5d0376 0x1ebc0ea801b138e 0x62c5f3401b8226)) (q (w 0x22c0ea801b05ce 0x60411987ce8037 0x22c08987af0036 0x22e09787ce8037) (w 0x4089c09b1175 0x2c3e7810d0036 0x1eba00dc02b0062 0x23c6b1826b11ea))) (q (q (w 0x6ec00088bb0a5a 0x1e1c3ed81950f7e 0x1f3c00d82170002 0x2c015810d0062) (w 0xae0058c6c8037 0x1a52018c12f0f5d 0x2c5f3808101f6 0x410b8c7503aa)) (q (w 0xd0a086c01b0056 0x23c05587af07e2 0x4fc058897a82c3 0x85c63a874b041a) (w 0x58449f811f03aa 0x121c2be80b1021a 0x31d428d84ad0472 0x6c0158001042e)))) (q (q (q (w 0x58661287ae821b 0x2a40b041878156 0x29c411d81870d2a 0x75410b880d15c6) (w 0x8e463a8487021a 0x146c0158001042e 0x1642015c01b095a 0x65407b410d8776)) (q (w 0x43407f41618002 0x171c642823902c2 0xac005801b095a 0x6c256802b189a) (w 0x88c55b89708057 0x1a446c48dfb021b 0xac09d82f082c3 0x4bc3c8815c8277))) (q (q (w 0x40158385009e 0x2c00d84ad0472 0x5746f987b082bb 0x8e40008c410756) (w 0x576005801b095a 0x2c0ca8df30f81 0x6c25682390002 0x177c08a844c830f)) (q (w 0x27c40b884110de 0x2d4c30f861d0c4a 0x3594094847702b2 0x2da208ac40f0042) (w 0x14f4361831f098a 0x117408a81a90326 0x359401084fd17d6 0x146c241840f08aa))))))) (q (q (q (q (q (q (w 0x1f343fd87a90002 0x8e40c3800b0fce 0x6c0ae8c41095a 0x1e7c0b0415d8056) (w 0x265432486a3030f 0x17fc3008603115e 0x259c30a418b8bf6 0x191c0c341958bae)) (q (w 0x242c457896b10de 0x62c0ca861f0c4a 0x61e4f18093013e 0x120c3e08789012e) (w 0x40ae802b0016 0x13c00d84ad0472 0x1e1409481868347 0x68c1d5899b0f62))) (q (q (w 0x3104015800b0906 0x12b411c800102ba 0xa8a0c3c04f0036 0x61a0d1c9bb051e) (w 0x576015815d0c6a 0x2c015899b0349 0x197c5928194830f 0x6f609485fb0c3e)) (q (w 0x25ac437864702c1 0x62c0ca86251216 0x22bc40b879f1852 0x278c049809f037a) (w 0xf5c43d41618252 0x23c4138b69072a 0x2184203817305ae 0x30cc1d08dbf1686)))) (q (q (q (w 0xd4c063813b1152 0x1ec439989850756 0xf40b087910eae 0x2c24180030002) (w 0x15f4027801b095a 0x692001c02b030e 0x120c00187c102c2 0xe027802b0016)) (q (w 0x170400581030fcd 0xc015801b02ba 0x2c400e83008007 0x3ec0c88ae317ce) (w 0x146c005848303aa 0x93c01587a9081e 0x5742e08003070a 0x13144b240fb8036))) (q (q (w 0xf1c36181cf047e 0x4540d881ab0326 0x115427e8beb08ba 0x120c2bc80fb0002) (w 0x35943fd87a90a36 0x12b400587e70042 0x5742e08003081e 0xf1a07dc02b0036)) (q (w 0x8415e8a1d039e 0x860d581b1081e 0xdfc0de826b0e91 0x454010808f013e) (w 0x4a423b855508ba 0x185447f8d888043 0x13f415e809f0bb6 0x4a423b802117d6))))) (q (q (q (q (w 0x3ec10b856f0002 0x1ea43fd824f1aca 0x146c00584830fce 0x6c0ae85c1095a) (w 0xac001840f070a 0xac33880028017 0x203a001c00b0afa 0xdea005c251111a)) (q (w 0x1a00dc3530756 0x17ec30088250c92 0x860a487ae800f 0xae03980470e59) (w 0x188207dcb230bb5 0x7bc2d9411587c6 0x161c1fc8355182e 0x5260078c588277))) (q (q (w 0x1f020aec0150981 0x640ae416182ea 0x1cc4df84a482bb 0x52600a814882e7) (w 0x5761fc840102b9 0x33ca0bac1a91a21 0x24f46544187811e 0x170c2b9418b848a)) (q (w 0x64e6a0837a8323 0x5760ae8d410035 0x236a0cac9570001 0xcec10f41bd8856) (w 0x138c6a08d3a837f 0x7261f1862a838f 0x20e6c9fb0001 0x60c3da41d9938e)))) (q (q (q (w 0x26c69e41e38ff6 0x7d6406800083df 0x20fdc1fb0001 0x7fc00041fd842e) (w 0x2a6054800083ff 0x20f9c1f30001 0x75400040ab8156 0x806117800083ab)) (q (w 0x2099c1330001 0x77c10c4137826e 0x4e60ef81388407 0x20fbc1f70001) (w 0x273c00042058462 0x85e4fa80008417 0x210cc9490001 0x8e4000421f927e))) (q (q (w 0x8a64f780008447 0x2115c9290001 0x29e4000422d95c6 0x8c653a8000845f) (w 0x20e5c1cb0001 0x77c68342339536 0x8e653e8000846b 0x2120c1df0a71)) (q (w 0x2b84000424b88fa 0xa0e1bb800084bf 0x2122147ccc50001 0x77c06c429583be) (w 0xa760ef8d4481b3 0x214fc1df0ea9 0x177400042a5914e 0x6b60ef81ac854f)))))) (q (q (q (q (q (w 0x315a072c0e50001 0x5fc00041df83be 0xde01b800082ff 0x215ec62f0001) (w 0x4ec00042e58736 0x1eec00187b28003 0x203c18284248277 0xaca174c57d0b76)) (q (w 0x19ca175c58105fe 0x9f2176c0c3017e 0x1cc39642f1890a 0x1cc39743018306) (w 0x1cc3e1430f8e5a 0xd4c0c943178276 0x280c01941938752 0xce32086451042))) (q (q (w 0x103c318866d1b12 0x20e218ec3e907b2 0x26e46cb868515d2 0x37ec561823f0f36) (w 0x14c41e08251165a 0x2e1218ec40f063a 0x1a8c56b833199ee 0x17e430183c11082)) (q (w 0x20e21a1cdfb165a 0xd0c0f843598122 0xd643d287f70066 0x22bc41280f88067) (w 0xd0e690873c81f3 0x216c1f383d70d7d 0xd6e2be85950b26 0x145441f8c5b19c5)))) (q (q (q (w 0x1cfc19b87cc86bb 0x12921afc7bd0fb6 0x14cc6a0436980e6 0xd4c1d48ce31866) (w 0xdce01b81a486df 0x14d21bbc97f06d1 0x9f21c8c8af10d6 0x176c14b8cbb12ee)) (q (w 0x179418843958ca6 0x27c04983951b12 0x20941ad431193c6 0xd6e32086431082) (w 0x16542c982e309b9 0x2474437810c872b 0x1b041ca86f90dfa 0x37ec6c48b3d060e))) (q (q (w 0x15f4188812106b6 0xc460dd8d16821b 0x9446fd8b2d0aa5 0x1c3c2a4850286b7) (w 0x56a1cacd1503ca 0xe5e2018afd09c6 0x5261ab83550291 0x1202028c0510441)) (q (w 0x148a110c4e70266 0x24406b435589c2 0xe6e501839983e2 0x1fa1d1c1410f8d) (w 0x7c0f5407f8836 0x7e30388af01d6 0x2104410840f10fd 0x15f442081a281d7))))) (q (q (q (q (w 0xeee1d7851e8347 0x8ac0b88133042d 0x228210bc1fd045e 0x90c69343c58b82) (w 0xf5e2e284568797 0xeb4513839d0551 0x207c2a5817c873b 0xb341ce40a7814e)) (q (w 0x7f45fb417d8006 0xe76122880e859b 0xbfe17f858113c9 0x7fa1fac3ff1161) (w 0xb2c057811b022e 0x9c0358170815f 0x27432640278586 0x16c46618c5280d7))) (q (q (w 0xaca08bc3fd1bd6 0x107c18144038cea 0x210441085810a12 0x3240a38db28607) (w 0xe5455c80e8828f 0x15240e781d1024e 0x4ea074c1e503d6 0x2a3c057439587ca)) (q (w 0x16d411c81350102 0xa3c23a83b10b5e 0x7ec0ec87510446 0x7f4105813303aa) (w 0xbb46b6820e8103 0x170c0108bb7061e 0x82c0ec81330102 0x1f243a884ff03aa)))) (q (q (q (w 0xc18b81fd17ee 0x2c446c40218aba 0x84115822f013a 0x7f45fb87c90376) (w 0x264a010c7510f5a 0xf141e980818722 0x32843d680a301ee 0x902057c5c10446)) (q (w 0x41406680b114e6 0x1c5c27982350136 0x175c688813f0372 0x45c03685fb0c3e) (w 0x43c1d783fd03fa 0x2bc25787c102c2 0x1042f9406d8b82 0x12bc08187c08083))) (q (q (w 0x278a057c06d0f7e 0xdd41d8409f813e 0x25c27183c50902 0x17042b98dc5023e) (w 0x2bc11180af00da 0x26c39c406d8b82 0x94c5818ac4812f 0x1f0c27f81bb065a)) (q (w 0x2be03687c90006 0x13fc0dd832d07c1 0x12146e885fe819b 0x6ec4fc899101ae) (w 0x22bc68a80e881ef 0x2b1c32086431186 0xc3e187890f8a 0x82e03687c90146)))))))) (q (q (q (q (q (q (q (w 0x293411ccd93158d 0x1f240dd80030f86 0xa7410a424180da 0x16ec0ab823b027e) (w 0x13fc60e8841125a 0x15442bd86410c8a 0x132c2d68d01158e 0xed41d783fd0482)) (q (w 0xc3e1820b0f5a 0x170c03687c90376 0x12c2105c0af0f7e 0x88c0fe810f0042) (w 0x1efc2e1806d0006 0x1a4a010c20b015e 0x1cbc082871710aa 0x116c364406d8f2e))) (q (q (w 0x16f4122872f1ae2 0x2104179857b0b0e 0x1f2c2e285630dc2 0x144c11540af8042) (w 0x17ac435853b014e 0x1bc437686e30352 0x1d4409a83350ac6 0x843e585c509c6)) (q (w 0x6a4551872e826b 0x843e583cf1ae2 0x101c057420b89c6 0x82c364833b07ae) (w 0x1eb409a82f30b0e 0x385465240af8b8a 0x1d943cb808f0e5e 0x2bc1fe82f30b0e)))) (q (q (q (w 0x2be2e280210f96 0x2bc010806d0f95 0x1b428a83b680db 0x1b601087cb09c6) (w 0x2094376864b0051 0xa6375886f0dc6 0x2be2ca89e103d1 0x4d609488fd1a21)) (q (w 0x31ea0f4c4e70a75 0x1f0a105c4330862 0x325439642238006 0x90605882e7107e) (w 0x189c12a823b01ce 0x7542b186ed0c96 0x1cf40dd851b0e7e 0x8ec45a40e783fa))) (q (q (w 0x192c28d824103ea 0x1b1439e85630dda 0x8b2073c73f01ce 0x2b140478603130e) (w 0x6ec19680f704a6 0x1cf4001873509fe 0x2c1c39e41f5960e 0x39c39881f503fa)) (q (w 0x1cd4442873081cf 0x1cf400181fd021e 0x39c397830f0602 0x1b1439840e78e7e) (w 0x2fdc01581a50e5e 0x32dc396402b83fa 0x28ca0fac08f013a 0x2c4465d8b5508ba))))) (q (q (q (q (w 0x24406a85f3052e 0x180c31388c31586 0x159c39a86ed0dc2 0x1cc40d2837309c6) (w 0xc04397872903ea 0x1cf43b2802b0e7a 0x1cfc073873b0056 0x1d9404c80b28057)) (q (w 0x39e2e283f48167 0x7d6213842b05a9 0xc29787590515 0x2d5414686d68483) (w 0x98c135827f03ea 0x7d61d9852f0f4e 0x1e9c0fa89250cd5 0x1c920fac3b30a5e))) (q (q (w 0x1bb43258ca9066e 0x163c12087a70ace 0xecc0fa828b04c6 0x2f6c3c987a68483) (w 0x32dc14f8a7b03e6 0x9043b585c5022e 0xecc0fa828b0752 0xa4c0d141f584c6)) (q (w 0x68e4208b1d0546 0x36040d18b3d19d9 0x1bb4325857d1676 0x1b8442086e3104a) (w 0x68e2af86eb12d6 0xa3c640808d0cbd 0xc2e383af0cf6 0x18fc0eb81a30ece)))) (q (q (q (w 0x19a416b826b04b2 0x19cc13f80470cde 0x68e1d9826303ea 0x2d52120c65f1901) (w 0x12a43d3867b0526 0x94e13583b3095e 0xeea0d1c1a30511 0x68c1d9829f8b8e)) (q (w 0x27a441288f08547 0x19bc2b182530dc6 0x1d9a129c26309aa 0x7d433982530546) (w 0xa1a0d1c1a304c6 0xecc25781f590e2 0x68c33589250ece 0x68e0d1828b04c6))) (q (q (w 0x1bb437185eb0ded 0x19a41358565034a 0x2c6a129c1a30d2a 0x14b40f581d11426) (w 0x1bec65d879f015e 0x1abc35586270bd6 0x18fc0d28c8d0252 0x68c34a826b04b2)) (q (w 0xc33d83ab0cd2 0xa2c1a980e30af6 0x98c33982530ece 0x14ec30f8174815f) (w 0xb0c0f985190e92 0x337442e8b8d1986 0x1dac2e08bdb0512 0x59c13583b3015e)))))) (q (q (q (q (q (w 0xeac00183530cd2 0xa2c13182530ece 0x7f40fc40af8ce6 0x197c40b8c8d01c7) (w 0x9ac001867b1902 0x59e057866904c6 0x180c08c811b15e9 0x59c3d385630dda)) (q (w 0x2bc1458263008e 0x2bc0fa8262815f 0x18fc0eb810c8237 0x11940d1869504b2) (w 0x313c33780030cf6 0x2cfc13483b3095e 0x313c07180af06c2 0x2bc2578269167e))) (q (q (w 0x12bc08d83b304c6 0x2ad2071c0af0766 0x19ac0d1869504d6 0x68c1f586948237) (w 0x59e07187a711c6 0x1e5c3928a950635 0x13dc1a98b55051a 0x9fc13581670ed6)) (q (w 0x1e9c05782630236 0x40c34a40af81c6 0xb6c334838519c6 0x11c33940e3815e) (w 0x38e07180af05b6 0x1d943b381fd0d89 0x19a409781a50d2a 0x19cc04e80af05b6)))) (q (q (q (w 0x19bc071866b06d2 0xf14257839681c7 0x60c3af83af008e 0x38c16282cb05a2) (w 0xdea081c66f0766 0x2bc1348103054e 0x19bc0c1875f04ce 0x38c16582d1058a)) (q (w 0x11e14a80468207 0x40a08dc57706fd 0xecc0c1875f008e 0xb4416580af04d2) (w 0x11e33780e3058a 0xeac257811b0349 0xe9a081c5c112de 0x1e9a0b3c26704ca))) (q (q (w 0x38c13381030eca 0x2bc67186950766 0x5d602386730cde 0x10fc203898702cd) (w 0x1bb4375860310de 0xecc08187a70ace 0x11c3398ce30d2a 0x5d4047838107a6)) (q (w 0x2bc07182670cde 0x40e0518764808f 0x19aa0b3c0470cd6 0xa543348047025e) (w 0x9a41d981670ebe 0xb2c16282d1015e 0x69434a416781c6 0x20ac33583690d8a))))) (q (q (q (q (w 0xb2c16282d1008e 0x7f4337816701c6 0xda4140417582ce 0x78e1b481e28347) (w 0xbb2071c01701c5 0x26741b441f5818e 0x82e216820a84a7 0x1b72131c00317c5)) (q (w 0x1edc1b442818586 0xa2e25d892a850f 0x244a151c25d0c9d 0x12ec35f42a7897a) (w 0xb6e6ca836885ab 0x360200fc0a5003d 0xa6418140a58afa 0xc0627f84ce85db))) (q (q (w 0x336c181ccbf0d19 0x19aa187c2730692 0xb444158265010e 0x99c16280470596) (w 0x5d43d3866f01c6 0x1cac0d2820a810f 0x21c20385bd048a 0x1cc2b186e11082)) (q (w 0x20ac2ad857b0cd6 0xb1402382cb05a2 0x38c133826903aa 0x5d43d3866f02ce) (w 0x7d4056831a810f 0x2b43cb872a815b 0x138c23c84af0f4e 0xecc0578269010e)))) (q (q (q (w 0x19ac039826704ca 0x11c16582d11056 0x11e33780e3058a 0x18d402340738ed2) (w 0x186449781ea810f 0xf4c2a28622815b 0x11fc265895d0b26 0x2b641280ad023e)) (q (w 0x19a414a81030f4d 0x2bc1d980e3825e 0x15dc47a410384d2 0x59e081866b015e) (w 0x5d60b380730f4d 0xe0c04d83d309f5 0x1b8c1d480af0aee 0x19ac0ba86950aca))) (q (q (w 0x59c3d380470206 0x12bc6f986688207 0x16fc3d385c70ae6 0x15dc1c1809b07a6) (w 0x59e05783b3008e 0x73c052802d0515 0x7940f5817905c6 0x180c2f580f91082)) (q (w 0x1bb437186e10c96 0x18fc12c85bf0ac6 0x40c339804703ae 0x26c0b383af0f4e) (w 0x40c0438672805b 0x19aa016c02d0d2a 0x2bc1d9802d01c6 0x171c503402d84d2))))))) (q (q (q (q (q (q (w 0x8340b4814c810f 0xb442ad8bcf0b1a 0x7540fe81f904ce 0xc023858f04d2) (w 0x26c2057c02d0f4e 0x1eac39540e38b8e 0x11c0578407085a 0x464409821481f3)) (q (w 0x2bc07c83a704ce 0x2ba081c02d03aa 0x4745aa41198ace 0x99433589a10cd2) (w 0x3e408189eb051a 0x25ac06b80d50162 0x1b8c3758603104a 0x2bc02381190dda))) (q (q (w 0x2094264802881f3 0x21bc22282fb0dc6 0x1cc05740298dd6 0x2352039c0f90d2a) (w 0x2cf459d8d0d01f6 0x1d9406a80b51bf6 0x192c31f82591b2e 0x209437686270c06)) (q (w 0x1cc33985650dc6 0x120c023857d015e 0x246407a8cfc81f7 0x117c4988ccb05da) (w 0x96429b80fb0cf6 0x1b8c41288170c7e 0x159437088c31042 0x2bc0398673008e)))) (q (q (q (w 0x7c433640478cd2 0xb64247891901f7 0xa4c6408ccb0566 0x18fc12c80370cf6) (w 0x230c41086ed0c06 0x1594375896b0dc2 0x1cc339802d008e 0x28c040402d815e)) (q (w 0x1fdc00187e8808f 0x40e284885080e7 0x1cb208cc3ad0379 0x15c208ec7ad085a) (w 0x18c0a6416786a6 0x56c0c38b5282d3 0xb0c3ff84b50376 0x100a0adc27f058e))) (q (q (w 0x3bc15983df091e 0x181c41088c3132a 0x17ec2fc85ff1006 0x23c0fb80d701ce) (w 0x1e943fb843705ae 0x100a0bac51b0526 0x201415983df05f6 0x181c410899501de)) (q (w 0x35c2fd85f90bfe 0x4fc64540ef8526 0x3540aa873d0162 0x199c301862719ea) (w 0x2442ef865504fa 0x200c01d80ef0132 0x1e41a3835704ce 0x146c0ba8ca50702))))) (q (q (q (q (w 0x47c09c81d502b6 0x11941b0843705ae 0xa4c3d287670fee 0x9fc0b387cb0fde) (w 0x100a0adc3af07f6 0xd3c66882b305fa 0x17fc07788c3132a 0x23c40180d70bf2)) (q (w 0x117467980790a36 0x120423f8aa5096a 0xbd402c805f02b6 0x1fdc21b82d700ba) (w 0x1f2c3f782930f4a 0xebc1fd827f02ce 0x16e202cc33d00de 0x55c0ac8143004a))) (q (q (w 0xa4c345892d1996 0x29343f740259902 0x2474012405d8ffe 0x94368805c804b) (w 0x132c27287ff0376 0x1e94232836100b2 0x9fc0b387cb0fde 0x1a4a02cc3af07f6)) (q (w 0x1760dc80250c8a 0x11941b080590e42 0x59c3e587ef0f4a 0x1661d783fb04fe) (w 0x24b405688cb02ad 0x190c32280b1115e 0x357c4018ac7102a 0xdc0dd84610406)))) (q (q (q (w 0xfec13f81670f96 0xb1c02c82810ffe 0x7440f34059875e 0x36c076405f8126) (w 0x24e5f08bf280df 0xb0c61d81df0551 0x36e14288f2815b 0x84c203813f1711)) (q (w 0x13fc46188410fc2 0x369460780ae81db 0x2ac01a821e815f 0x3b411d8890806b) (w 0x3b60fe80c7039a 0xd4c00481df1719 0x24a077ccf9095e 0x1245f9409386a6))) (q (q (w 0x6740a64045808a 0x7740608467041e 0x90c28588888093 0xa6c4a187ea82b7) (w 0xc2c3ea41678176 0x5e66f683a682eb 0x1e2c6b382ad1801 0x5d40bc418788be)) (q (w 0x5400c80f882f3 0x3e61ff83f7001e 0x14ea0cec42b1155 0x6f628c8d9d038a) (w 0xb201cc0390271 0x3e00c8015001e 0x5619d84ed0a75 0x5a200cca1f001d)))))) (q (q (q (q (q (w 0x61400c413980ce 0x3a00cc3a914a6 0xefa0b4c16f085e 0x21ac053416f877a) (w 0x12c0cf814c814f 0x6164358c2c8097 0x16542c983ed0515 0x7161c989b8833f)) (q (w 0xa820e8c1b10de1 0xfe400740c5818a 0x1c8c1f5802883af 0xb2014c6eb10de) (w 0x3600b800d0026 0x4e205832706b5 0x34a00bc1cf12c9 0x34e32286491406))) (q (q (w 0x104c190850918d5 0x1c345ac8acc839f 0x24a0eec6a30d76 0x2e9c60e829d03be) (w 0x83a0efc3530756 0x346b6817103b6 0x4a46188c8c83b7 0x79e2198ad283cb)) (q (w 0x27543248ac70ffd 0x35c08f87e50c02 0x7ae04d89e31be6 0x180c32481dd06b5) (w 0x1e943fb80d70c02 0xf6404d81eb0fde 0x7ae1f5880307d2 0x22bc3698d1506a9)))) (q (q (q (w 0x7de0dd86430c8e 0x7dc369850118d1 0x79c39a41f78c8e 0x9ac29687dd007a) (w 0x6ec001836d0036 0x1fb41e98395001a 0x24a01ec1eb0006 0xa241cf80c701de)) (q (w 0xeac60e896f095e 0x17041a9836d0036 0xf41ca800d0006 0xfac21b83d30fe2) (w 0x77a00dc1eb0006 0x7e61e9803d8006 0xf2c25c8d151149 0x210445783250872))) (q (q (w 0x22ec320864303ee 0x6ec1f483d904ae 0x1ed43c287b914ce 0xc1f5809b03f2) (w 0x6e1f2801b03d6 0x153c627803908f1 0x27f40b8403985e6 0xbcc11a854f0b12)) (q (w 0xf43d88cb3095e 0x1ef20fbc00d0b82 0x77e00181f703be 0x7ac1f583d31be6) (w 0x138c01c401b8036 0x6a01cc5c1095e 0xc4c607401b87ca 0x25bc25883b902ba))))) (q (q (q (q (w 0x66a0aec3ab0006 0x1f5c0f381bb09fe 0x66e20385c30f9e 0x31a201cc0390115) (w 0x22e229831f0472 0x4600180110091 0x8d417a85891bf9 0xcec073826b00f2)) (q (w 0x77c00781e509d2 0x3404d83c30232 0x47442088ac8093 0x2b1c0458641080e) (w 0xe1402487b914ce 0xeb401e85c30006 0xf409d87af0093 0xe7408e41df8302))) (q (q (w 0x18cc2298841080e 0x1ec40078caf0676 0x14bc08c85c702fa 0x1cb20f5c3ad070a) (w 0x8ec461811d091a 0x23743208a670316 0x7ac3dc81bb158e 0x26c1d68003070a)) (q (w 0xf40ef813b0f5e 0x12bc2a789fc807b 0x4bc27587cf0b5a 0x1f5a01cc5c10072) (w 0xfc40c080391b9a 0x5201cc09d07a6 0x16240b88519071a 0x39c03c8235037a)))) (q (q (q (w 0x46400784e90676 0x341e185c30006 0x1440a38c92802b 0xe942a88559153a) (w 0x10b406384530742 0x342e183ad0006 0x354451e848880f3 0x230c40f8cf10a92)) (q (w 0x49c2fd85f9115e 0x4666e280d70242 0x1fb43d083dd07de 0xe14027809d0006) (w 0x46209dc3d3002a 0x91416b872907ba 0x101c215884d001e 0x170c1e984ff0116))) (q (q (w 0x22e0dd83ad0786 0x4842a288410925 0x5c4b286410846 0xf741f783cd1132) (w 0x1e5439a82451236 0x4ec0dd80030116 0x1e41c2804f013a 0xfc401c818107a6)) (q (w 0x5e00d83d3007a 0x26c203842d0685 0xfc419b87ba8073 0xf600b801b0fb2) (w 0x1f942e288af014d 0x35c09788030bf6 0x1f641d487bb07e2 0x1e600b809b0036))))))))) (q (q (q (q (q (q (q (q (w 0x6fc41a819d001d 0x2c4567408b8b8a 0x1cf465483a10c8a 0x1f6401c809b007a) (w 0xfc43dd83530036 0x1e40458803002e 0x5c00d87d90072 0xc343ff401b87a6)) (q (w 0x216a00bc0170036 0x64a00dc32110be 0xad201ec4270856 0x37e4578407984ea) (w 0x1a8c0f78251087e 0x180430188af0c92 0x26c06b80a78bf6 0x1e943fb80170233))) (q (q (w 0x28c39c413b8fb2 0x11141908012828f 0x180430186490d46 0x2d020c9c80b01ae) (w 0x192c009419d96ea 0x24e441386ff0642 0x1e20dec57d11da 0x85203cc27506d6)) (q (w 0x13418d85590096 0x13600681708097 0x10320b8c00d0455 0x346b641bf801a) (w 0x7ae006825e83bf 0x18320fbc00d113d 0x341b641f9801a 0x84e006838c8407)))) (q (q (q (w 0x9a10ac00d042d 0x340574027801a 0xff401e808a801b 0xcdc39e40af8752) (w 0x200c09d801712fa 0x8ae04087ba842f 0xd4c41f803916fd 0x8ac10b813b0752)) (q (w 0x40201cc0170136 0x216445a413b8096 0x1ee210bc24511da 0x8ae0238097812e) (w 0x26c11580810f5d 0xe41d683ab002e 0x25e0a380968103 0x4a09dc0c70275))) (q (q (w 0x202c06b8321140a 0xd3414b8d568027 0x1a8c1b382b3087a 0x17fc301886b132a) (w 0x26ac06b826d0bf6 0x151c5c3407980f2 0x21ac46183670696 0xaac2fd85f90642)) (q (w 0x1e64d580d700f2 0x59204bc17b012d 0xd4c3f987a10026 0x1e43f641478136) (w 0x28c3f987a10006 0x5c04b81470f72 0x1cca04bc0810072 0xa343308147866e))))) (q (q (q (q (w 0x210438e84070dae 0x5ee476818b0de6 0x2c406380850e61 0x5740cd811a810b) (w 0x30d413180930012 0x1f443eb81bb010a 0x46e23283530006 0x20fc1fe803d03f1)) (q (w 0x46e1a9811b0dce 0x24c02881ad0415 0x1cc411d8bf3186a 0x6ec10b88dd010a) (w 0x60400187d10fae 0xfec007415d8236 0x1cd201ec42b007a 0x17ac074418b842e))) (q (q (w 0x1acc37f81211496 0x15f427d859511ce 0x25f439d40e98316 0x36c04780e90243) (w 0x30d4027833705ce 0x6040ae817d007a 0x20400b83850236 0x3a601c8003012e)) (q (w 0x44e3eb81130f9d 0xcdc090817b0315 0x12c408981910302 0x25c040801701d2) (w 0x1ee2040c0390006 0x5c040830d008e 0x1f7409787b28103 0xc601887ce812f)))) (q (q (q (w 0x3a63ca81bd0fe1 0x13c3d4809b0025 0x16dc44b4013870a 0x23b412e8261104e) (w 0x44e0de857d11f2 0xc07481650026 0x12bc1d58cf906a6 0x82a009c385009e)) (q (w 0x31c61a8bf3015a 0x1bfc3258ca90e62 0x4c0c0857d0b2a 0xc1a983ab19f2) (w 0x1e12009c4af0a5e 0x35c0c985fb030a 0xe14009804f0136 0x14bc02387ae815b))) (q (q (w 0x29a009c013015a 0x31c06a819d0e52 0x3bc06c80930162 0xeac00b80810006) (w 0x37cc3f340938072 0x5c06c80e90226 0x4c04980390006 0x24e00b80390102)) (q (w 0x4643c2812f0f21 0x24c00b801301b2 0x122049c0810072 0x163c1b087cf07fa) (w 0xe400185071be6 0x1f4419b87348093 0x2b60a387ce814f 0x17c07a8c291571)))))) (q (q (q (q (q (w 0x117c2eb86570f3e 0x32a405380ad0252 0x192c31385eb0d52 0x23b437f86f9009e) (w 0x5c1c280490302 0x20400980390006 0x12604980170072 0x1cb2023c0470f61)) (q (w 0x1c54304810500de 0x6e431d82f714a6 0xc5413781ab0362 0x540f28135195e) (w 0x11c09787850136 0xc41d6804f012e 0x17040098003070a 0x1c54486872c802b))) (q (q (w 0xc41d685c70c6e 0x1bfc32586931952 0x12400a818111da 0xe404080130126) (w 0x4a41574013802e 0x82409c8100802b 0x1b341708d2e802f 0xca435c88c312d6)) (q (w 0xe602c889c8063 0x1acc2f583a30915 0x15d41c886870a92 0xd2405183f104a6) (w 0x65c153404786d2 0x17e41e0884101d6 0x17e44578e108093 0x26c20780d70bf6)))) (q (q (q (w 0x176c06e801e80b3 0x1e6c20c823f0c0a 0x1804457864903de 0x2e5c05d80b50bf6) (w 0x1e9404d8225142e 0x1f2c6af87ef0fee 0x200c6de801301e2 0x17e200fc0130f96)) (q (w 0x26c06b85fb1436 0xa4c00f80130f96 0x1f2c4018d5f0fde 0x7bc46b401f8026) (w 0x106420f88ed014a 0x19242fc8841104a 0x22bc04d8d250c02 0x5dc183405f8bf6))) (q (q (w 0x56c59e82571906 0x210432488ed0b26 0x17ec2fc8601104a 0x17c06b406f8afa) (w 0x1f2c3fb87a50136 0x255202fc01f0026 0x15ac0938081847e 0x37141ac8d6516f2)) (q (w 0x17c3fb87a50136 0x7c2be80130f96 0xcbc0dc8ae6803f 0x24e1fe81a680bf) (w 0xc3e685d91001 0x27e093809e812f 0x1642051c41f1489 0x265413e40d9821e))))) (q (q (q (q (w 0x35c26385ff0caa 0x2ec65a809f008e 0x1fcc3e48a69044a 0x26c18687ed0f42) (w 0x11e00f80030026 0x236206ec0210f99 0xc9c34f40e9811e 0x9432240eb87ce)) (q (w 0x38340518a4c81df 0x1bec42086d30e3a 0x104c00d40a38de6 0x11c28d810c8037) (w 0xc3e187c50f12 0x54009801f01ba 0x56009801f01ba 0x41422c8a1f02d1))) (q (q (w 0x32a438b872f0682 0x1f0404686430d26 0x3741d78c85095e 0x1eb400a87bf0b8e) (w 0x560098047003e 0x7c009893701b9 0x296c0684013802a 0x5632185fb04a2)) (q (w 0x1fa404d831d0325 0x7c00180130f2a 0x32146f98dca811b 0xc04687d10b8e) (w 0x3172046c01f008e 0x2ca2068c25b0606 0x3c625e84bf0cf2 0x32046c482d90c61)))) (q (q (q (w 0x17fc30089950c92 0x106414985d501aa 0x2045cb40f5883e 0x20604d856b013e) (w 0x27e07a80b50176 0x20207ac013011a 0x2066b28819016a 0x4c046829301ea)) (q (w 0x3e19f800e81eb 0x206149809f0101 0x12bc40b89450f21 0x32042e38c850cbe) (w 0x11c12d82610f1a 0x1f7a04fc01f0026 0x3d43e982bb053e 0x11c1498059013e))) (q (q (w 0x11e0468013003e 0xc3d980810025 0x11c00f87850f6a 0x1a3a009c01306ee) (w 0x7e20f85090532 0x1fc2023c2970565 0xb3c13e40598822 0x4e3b280128103)) (q (w 0x338c41f81f706dd 0x35402082b0811b 0x4fc1468a6e8083 0x47c135815516aa) (w 0x189c27189d51a76 0x22a04fc5650dda 0x9f2045c3a907fa 0x194c2ed829708e2))))))) (q (q (q (q (q (q (w 0x9bc081833281eb 0xa5c02382b104fa 0x11e32986590bb6 0x1bb430180f511a9) (w 0x1bac4b586e11186 0x194c13e40f58abe 0x10b409d41018c22 0x4e04d80128207)) (q (w 0x2b5c4b885990c61 0x11040e3409b9bf2 0x44e20081d6821b 0xfb41ed842305a9) (w 0x46e0ef8b5a8233 0x13a090cdfb0389 0x90c3cc412783c6 0x1f22094c50b0282))) (q (q (w 0x29c3d9406d80da 0x136459a412f8f86 0x2104175413582a2 0x4e6375896b0dc2) (w 0x26c2f9861101e5 0x35403e8ac3165a 0x192c301862710de 0x1d9437686eb068a)) (q (w 0x119401b87f10ace 0x3ce00987fb0f52 0x21bc6408cf70921 0x1bb4375860312d6) (w 0xe1402c840f0abe 0x3cc1b08465006e 0x4b41af40f38026 0x3cc1b085670dda)))) (q (q (q (w 0x354011808081e7 0x180c64087650526 0x159c375896b0dda 0xe1401b80590047) (w 0x1ea41b0846501e6 0x44ea40598026 0x600984e3021a 0x66440880750215)) (q (w 0x14454e8057029a 0x79c18d813b0096 0x77c0638353050a 0x14600981d50236) (w 0x26c596879b0f25 0x192c375886f0cca 0x49c040c5670dda 0x2cb459e80f48137))) (q (q (w 0x1d9406a807d1586 0x180c325866506c2 0x27c3e885670dda 0x27c3e88129015e) (w 0x26c02788c3015e 0x60c2b386e11082 0x2b1c3eb409f80b2 0x159c376864b011a)) (q (w 0x27e04f80590136 0x26c3df8b0700d9 0x16602c8183013e 0xd4036c0110019) (w 0x26e1d581d503fa 0x27e00980591006 0x9a057c0ab01b5 0x221c3af8213063e))))) (q (q (q (q (w 0x15ec2c3858904fe 0x9e27185b309be 0x1c8401383d312c1 0x42420b824500be) (w 0x75407284370e7a 0x9e009809f00b2 0x53408581c100e9 0x4ec0258a9d00ae)) (q (w 0x2b9403082df018a 0x77c1c084010226 0x28ac01380510236 0xd4c0ff80e5026e) (w 0x75404f8001086e 0xd6a013c01300b2 0x1a8c0ee8ad71bf2 0x12e30086030c92))) (q (q (w 0x2dc4b081cf1671 0xb7a02fc417048a 0x66408985a902ea 0x1cf4028811b0702) (w 0x394013817100be 0x2b0c06b80d5011e 0x43f781d50096 0x1fdc04f835309c6)) (q (w 0x4c02c84370f4a 0xfa4325835a8003 0x104c2058be50db2 0x6ec06684ff0622) (w 0xdc3f74027865a 0x1ffc3d287f7004e 0x602c80010026 0x164000808d0fb1)))) (q (q (q (w 0x4c02c809b013e 0x26e43cd8b7c8003 0x180c5968dfb1c02 0xcc26b86a30c96) (w 0x1e943fb840f1aca 0x16400087cb004f 0x1fbc07782568067 0x44429d84a90352)) (q (w 0x92c6a083350a26 0x363c0f585510b0e 0xd8423284e30b8a 0xff400087cb0f4a) (w 0x16440180330fb2 0x191456340338026 0xdc3f78025804a 0x4c0dd87a508ca))) (q (q (w 0x1ffc00087cb06c2 0x882019c0590066 0x1660ed805186f2 0x1cfc058822f045a) (w 0xb94149862d1032 0x3740fe840f095e 0x60400187f10002 0x404b80130066)) (q (w 0xe2a02fc0330302 0x4c1b2810f03e6 0x4c1008b9280c3 0x25e00982cc811b) (w 0x1cec0fe804b0505 0x11b431680d101e2 0xa0a04dc013081e 0x1cd40fe84431012)))))) (q (q (q (q (q (w 0x26c3f6832d0086 0x10e0098003081e 0x35d40e682470429 0x1cc40ea81fd02fe) (w 0x1f5c3e8846d0842 0x37400180970086 0x17c01980610002 0x4c05740018026)) (q (w 0x27ac299803c8067 0x18445ef403d8752 0xfcc512828a80bf 0x27c41f9828a80c3) (w 0x4045ef409b91c6 0x4bc2f98967052e 0x1f401480b31586 0x1994027876501aa))) (q (q (w 0x25ac37686270c06 0xa600985650dd6 0xcc06080c90059 0xa2019c3a9007a) (w 0xdc000836108ca 0x51402f40298026 0x6bc5618ae90356 0x1d946cb80230de2)) (q (w 0x158437686270c06 0x11941b080130cca 0x105c2bf40298052 0x7a40bc8518807b) (w 0x53408d84e70386 0x17e00981d5006e 0x68429e84750a75 0x212c0e0811b03fe)))) (q (q (q (w 0x1a7c18f805f02be 0x17cc058803b052e 0x1cf4390808f0122 0x78406b8ac301aa) (w 0x17241f5804b007a 0x1e943fb858f0afa 0xd4c01b87ef03aa 0xa43e580330fb2)) (q (w 0xa43ff80130002 0x17c0dd82c880bf 0x1f6401b87ef0002 0x4c01487cb0066) (w 0x27e014802700bf 0x3f41b180e10ebd 0x2572057c67d020a 0x19d441283f305ba))) (q (q (w 0x17542fd841f0832 0x132059c0d51032 0x15a026c1df015e 0x1ec15b8149185e) (w 0x1dc0c4806300d2 0x13409981c303fe 0xa40ea80391bea 0xe600981050682)) (q (w 0x123c20182711901 0x230c4ca85db1232 0x17fc11f8b1b1042 0x2e5c2b58d230bf2) (w 0x2ec01c808f01ae 0x1c8405980b1016a 0x1194630873d00ba 0x1e943fb800106c2))))) (q (q (q (q (w 0xdc3f7805f0526 0x146c014809f0fb2 0x6ec01240398026 0xd8423280390ffe) (w 0x17c01b87ef0f4a 0x1e6a014c0130052 0xb042638b790246 0x126c07588190c62)) (q (w 0x15f4149840f0036 0xe60fa872e8037 0x12c01e82830e5d 0x1e2402787c30afa) (w 0x3c400d403d8026 0xf400dc40f01a2 0xc0fe84af130a 0x13600980010052))) (q (q (w 0x35435e83270091 0x1cd2024c40f1826 0x2e4117822d00b2 0x1343ca80490162) (w 0x146c0018001007a 0x12bc17281fd130a 0xa3a01ec0130052 0x10dc000858f0b96)) (q (w 0x1260098029007a 0x23c10f85cd0459 0x1f0c3e481bb01ee 0xf400180490756) (w 0x126009802903fa 0x5ac001801b0fd9 0xa401e80490002 0x8b402881de807b)))) (q (q (q (w 0x31843988d75039a 0x26143df87d10526 0xc257808705ca 0xa40fe81d502fe) (w 0x1f22024c013007a 0x12401e87d70066 0x91401c81cc8067 0xc3e188dd0476)) (q (w 0xeac03640398026 0x4c0fe81d50aba 0xcc0dd8038809b 0x7540bf804d0002) (w 0xce009802903fa 0xb6433a81b51149 0xacc1588b3d091e 0x2654324891902b6))) (q (q (w 0x180441088c31082 0x1cec14185f90bfe 0x1fcc3d08a6918c2 0x4c00181fd0fda) (w 0x1460dd88928073 0x6ec39a87290049 0x95409f8a88804b 0x1804485864902ae)) (q (w 0x14401282830bfe 0x6ec001836108ca 0x5fc02680330072 0xf402481fd03aa) (w 0x600980010052 0x354003879b1345 0x6c11e85f30a3a 0x1e03c80950142)))))))) (q (q (q (q (q (q (w 0x7ea00dc36901b9 0x4c0ff40258026 0xce00980a88053 0x2aa01cc01303e5) (w 0x4c0ea403d8026 0x13600981308093 0x732028c0130409 0x4c10c40598026)) (q (w 0x17e009821e80bb 0x8a2031c01303b1 0x4c0b840698026 0x1de009822e80db) (w 0x74a03dc0130461 0x4c0df409f8026 0x2ae00981ca8153 0x692057c0130439))) (q (q (w 0x4c11940b38026 0x2e60098194816f 0x8b2060c01317bd 0x4c0f540c58026) (w 0x33600982828193 0xa92068c013051d 0x4c07240db8026 0xde009803681c3)) (q (w 0xb92072c0130579 0x4c0fe40eb8026 0xae009802a81df 0xd2076c01301d9) (w 0x17c409040138026 0x192c1228237006b 0x1b8c41286ed0c06 0x302078c57d0ac6)))) (q (q (q (w 0x30630985df0286 0x302079cd550581 0x332a07ec0a1012a 0x33e2ef84c7019e) (w 0xb04079894f1231 0x168413a826d019e 0xd242be801f02ce 0xa1c0a88240819f)) (q (w 0x3f451887f88203 0x3f604a80a10692 0x200a079c10101e5 0xc8c26141018302) (w 0x42e11187ca8213 0x246a086c09d1321 0x28c2c941118376 0x24d4121823f148a))) (q (q (w 0x15f423685050832 0x2043d740a38376 0x2060008385009e 0x19540aa82f10971) (w 0x2cb4060811f01ea 0x21044b580291bf6 0x264048864b0c4e 0x1bb437086eb011e)) (q (w 0x12423285650eca 0x1ecc3c28385009e 0x5a060c001006e 0x1c5403b8017820a) (w 0x47434980c70236 0x8ec122864b0e5a 0x1b42b387930dda 0x12404080c100a2))))) (q (q (q (q (w 0x43de8037070a 0x20404b87ba8103 0x20600087bd0f72 0x40408b070f75) (w 0x23c063805c812f 0x1ebc5dc80f70e5a 0x6ec04b80ef0d8a 0x43d987bd0102)) (q (w 0x74404d4081806e 0x192c59e8dfb08ca 0x1eec04085610dda 0x1bb43258ac70002) (w 0x25e00087bb0ac2 0x33402c823b1345 0x1ebc5c5872d018e 0x25c07780810a5e))) (q (q (w 0xb9c062409b8002 0x2372060c04900f6 0x1ebc1d680ed1206 0x6ec060808f01ee) (w 0x25c077809b0f72 0xdc00087b30102 0x20204bc9250103 0x12c06b409b95ba)) (q (w 0x3b63d2809d0097 0x4fc04780e10235 0x44e0248af3146a 0x1fbc1c2804f01d9) (w 0x25c04087d9006e 0x40e0ef810281db 0x3e42a8833502f1 0x138c2e28c7314ca)))) (q (q (q (w 0x47667780d681f3 0x2a92090c081013a 0x41408141239a6e 0x6e407c872100a2) (w 0x3e606380370352 0x38405480e70245 0x47c08d815f00a2 0x3e40ab8159027e)) (q (w 0x17fc48581210e7a 0x138c04e808d01ae 0x25c3ff88030b8a 0x3b404080490002) (w 0xb744cb88a480a3 0x1b4c2818a4d0a42 0x161421188c3125a 0x191432385410b06))) (q (q (w 0x246c44a884d0c82 0x23627f81bb048a 0x8ec5ad813f0219 0x200c046873d0226) (w 0x12458387a50fde 0x2041c2804f006e 0x67a028c0510376 0x20940e8857d08ca)) (q (w 0x192c6fd8b3d0dc6 0x25e04085630dda 0x67a054c51d0ec9 0x1532070cdfb03a2) (w 0x2d4204fc005013e 0x183c02680970376 0x2cf46fd8b2b1372 0x1bb40e8864b0c06)))))) (q (q (q (w 0xe1402784650ac6 0x14204bc0510102 0x5a028c081184a 0x6e40864017806e) (w 0x83c09f80170e42 0x1cf4063842d16b6 0x3b4028823b048a 0x5e04b80810092)) (q (w 0x3e03a8339001d 0x1ea40c080d31951 0x3bc1c2804f17ee 0x12a028c081002e) (w 0x1fb43eb80c1011e 0x13c01b80510f42 0x12e00b80ef070a 0x258a028c1150f19))) (q (q (w 0x91447c8b790232 0x14423281b10afa 0x6da03ac0810096 0xf8c0d987d10a12) (w 0x1914501839312b6 0x1d4122891b0c86 0xe14027803700a2 0x532025c04b0102)) (w 0x394028c0771532 0xdc00080c700ba 0x7581de 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1876181),(1,2040039),(3,309517050156031035329173012486),(5,8389378110),(6,534855084593230300672601129080),(7,72845824204910803681378440),(8,136903627571347),(9,136903627808901),(10,228710768066580),(11,16644874455),(12,9445818456958974992544),(13,136903559970901),(15,549495785227173967),(16,139104932773974),(17,4464575991580751200322),(18,103366442500244),(19,136347495702615),(20,103366039732372),(21,10604216350),(22,9798992004),(23,463926291654541350),(24,13245271212161403379789),(25,14295408787),(26,96724396223279905500397599),(27,1892581),(28,12685090965),(30,14295408773),(32,812173293751728746114656124932),(33,136905304580183),(34,972895731307323527),(35,551316924017639365495909141919195147141124),(36,179),(37,1031447474399477791),(38,1315106069726666756),(39,876630),(40,8486457138193674453141),(41,77380587354569825201979412),(42,712735),(44,16711663766),(46,101165741293716),(47,16711450772),(48,309521583959950031109461852206),(49,16711647365),(52,101167016550548),(53,2924629),(54,16980091054),(55,84931650991384318637097026),(57,8053940326),(58,136904567349407),(60,32040334685966604391956500),(61,1031425481684189317),(63,846835615589746799793427546143),(64,15369691220),(65,62129185677397),(66,1008924524165201968),(67,1121528813467639992),(68,4612122919274464075798),(69,9335137992517187461333),(70,508965038921891871),(73,9335169517714511937656),(77,125908510580767),(79,1787997779663544378),(81,563012082741207106),(82,210028196765743),(83,8486470664931112648734),(84,1824024375243325446),(85,125358822826131),(86,8412683688636140224542),(87,3910993498443583160338),(89,15301615702),(91,16711663751),(92,103366442500229),(96,1080989819080212628),(98,12349259924),(100,1153060609002799278),(101,8389304388),(102,18791989407),(103,37782843036619384214274068),(104,17181909208),(108,76473745596118427118272596),(109,117110606332051),(110,136903559970902),(111,1026943868665069655),(112,7708107968796210817984172042919994),(113,1121528813467656376),(114,12349390998),(116,9999613974),(117,16712007896),(119,2039993),(120,4612231012262120800287),(121,67798335410201983122872237166900658242),(122,20106723626705877624966715837033627652),(123,62129319976980),(125,693278461854838530937994100754),(126,123616465535282814478991381),(127,138555177050236),(128,138546787582048),(132,202317723459632),(133,117655798071382),(135,1139547610023633080),(136,21475762207),(139,77380587534781988810170556),(142,253972),(144,15369691167),(154,114861087508187283341484109),(156,25301065807),(158,125355869642884),(166,126455515504774),(169,72544072545535535401287812),(176,125358688600150),(177,8523364151436311257238),(182,563012082741321776),(183,1860040528415645746),(185,712789),(193,139102516093015),(195,3992318007128340082008971378861630346947493954),(199,1333227124756348934),(200,1139547610493493464),(209,68177841807427),(211,1139547059529613432),(228,68725987008597),(232,991277),(241,68177841971287),(246,125358553636964),(248,1788082989532987410),(250,87421308928086),(257,1121518367771648213),(259,37783396479484438648471614),(269,1139536064412590180),(275,2695441),(286,4612163453319907917855),(295,138552828133500),(316,1878069770868924493),(323,1878068120661958733),(337,30830781623002576042762246),(348,1080932088410931287),(351,4169459615997910335558),(352,15053020595190753755202),(361,4612235513112969232461),(365,5839167510),(372,63473172362402495258932434535149191198),(383,1720443785253085252),(384,508963389520232479),(387,1842030525603495980),(388,1040435979473903751),(391,463926292795531286),(396,1139532216055480416),(408,63477776469382826567165542306182185004),(411,123709488275615),(424,188022797295635),(428,6308945939),(430,9335137992516717682876),(431,9297717512285738139678),(436,8322211925),(451,68727664844845),(460,218271849308226),(461,231473840578626),(474,9335174029560744943764),(483,33854018585804027250196524),(484,463924643528040470),(488,8389533797),(490,1720437186975424543),(516,193520556793943),(532,812120705626226030128652238854),(541,1040450275608535175),(547,1878056575655247892),(561,15436906723),(564,1878069771338817604),(566,62129319952471),(567,2416082961),(568,1612442605139566599),(569,4160929809),(604,25636487227),(617,1139534415213011065),(623,990910129817288852),(632,1139536064413335652),(642,62128246087728),(654,1824004582758588422),(663,1121528813736173783),(678,68727597457458),(692,1860180166660776015),(712,1121521665903853652),(719,1265558230038773780),(743,5838864415),(749,1823994134176776196),(751,1842008532686258180),(760,21475319839),(761,25994340227052891329839108),(762,3318039),(768,3514649),(769,3547417),(773,4161060881),(775,3252517),(779,3252519),(787,3547433),(790,56631359103007),(792,14942340130748496445506),(794,8389402711),(796,1612350795918647383),(805,3547457),(811,19865051181),(822,14610298737421724516418),(826,2271892347914856037619194541916176),(831,67076048437279),(834,1787965337157812228),(837,3449175),(841,2621457),(854,2924825),(866,1139547610023649464),(873,3481969),(888,991280),(909,1261128856238702788),(941,8120885279),(946,991252),(967,3221520406),(969,991294),(971,991263),(973,222108462866476),(1031,210015110283326),(1035,3416421),(1037,3121433),(1040,3383639),(1042,3416445),(1048,125359358943319),(1050,9445872500154771898583),(1055,1139534415213011077),(1056,3383679),(1057,68725315903519),(1061,16912982191),(1065,57430765635211376213082199),(1066,2629753),(1070,130307430326404),(1075,4160913425),(1077,3416405),(1078,9335137996365679403184),(1079,3514721),(1084,1531292599561445461),(1088,990910679707459732),(1095,8120680496),(1097,68725315600415),(1105,66528037576798),(1106,262470492037476332793191841836),(1121,3383655),(1123,210013231210558),(1130,1819512527466643500),(1134,563012082741002288),(1137,8389599324),(1142,25502392412),(1143,25502392428),(1149,1819630178432057388),(1151,2629929),(1157,3481897),(1164,188023401308247),(1165,21475229727),(1166,3449161),(1170,991317),(1174,3449129),(1187,549492487162134590),(1192,68725315878943),(1193,193520556802135),(1197,27985420380),(1201,68727664902206),(1203,18790801415),(1204,14094852772111974023247),(1205,3514697),(1214,8389361695),(1217,3121172),(1220,1697913691145871398),(1223,1333125419863941158),(1224,3221536788),(1226,3481929),(1228,6789203556076724977686),(1237,50583239688212),(1244,1783483730447679532),(1245,115456917283210310982418476),(1249,72845455265533977341075592),(1261,1878069770264944708),(1272,8389599340),(1280,414377900465373204),(1281,3449113),(1283,1153058408905744568),(1292,117658348609669),(1315,4612194981816907989030),(1324,76472970819351584565772492),(1327,1603336999258464292),(1328,8389599317),(1329,68727597678654),(1361,8120565791),(1364,1135032458745126981),(1365,1720443782971244575),(1368,123314344738325600836091970),(1372,262474420603587145679784525828),(1377,2293765),(1379,2621553),(1391,162734499299333),(1396,222655533981702),(1403,180326685646928),(1408,25503432811),(1410,3088497),(1411,991345),(1415,210014908588079),(1422,25636356155),(1429,18791178245),(1430,2621485),(1433,991254),(1437,1711436586065633325),(1438,2621499),(1445,11208171568),(1446,855781795802587184),(1449,3221520404),(1453,968378385436033183),(1461,104465550336023),(1468,8188051518),(1471,74961592143371466978656376),(1483,507924),(1486,2629783),(1488,7674638256168252850309),(1527,1153058409979617464),(1546,68727597809726),(1550,990910679573217413),(1584,5839044639),(1600,180326819881028),(1601,15053034108739421585474),(1622,1040429382202810518),(1627,1139534415213011092),(1629,162734633418759),(1649,1139534415213011140),(1653,210014103625815),(1654,262472003526792244406432153644),(1659,193520556818509),(1661,9482747966750479745108),(1679,104465954127911),(1702,1860043277261791294),(1710,4464589495231397806084),(1714,6308945927),(1715,1603338098971279396),(1723,1842018981268070406),(1739,18791194631),(1747,108202661326193491427246103),(1749,2535563671855448907461402672087084),(1766,925716),(1773,8855482117502895767718),(1774,51682885672982),(1779,945823066051981443245023969324),(1786,72845455396146612939251857),(1789,2621487),(1795,67706413686994432560988223),(1796,871606505891918479414442704962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696086 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x23c01d807b0059 0x1cd41f18079000e 0x1d401587290e62 0x13c01b80490096) (w 0x3bc0088081070a 0x23c08e4007802e 0x1c077852f0182 0x1d439d403b802e)) (q (w 0x5c003852f0076 0x1e3404687d0800f 0xe1402780370136 0x3dc39a403b800e) (w 0xdc01d80750e62 0x1c28d80c1011e 0x264201dc01701de 0x1cd446e823b1a3e))) (q (q (w 0x1b1407f80750242 0x6ec060808f0076 0x5c07780070a36 0x69a003c0370092) (w 0x1c000824f0f2e 0x13c07887ca802f 0x1d6c3dd403b800e 0x1e2401d404b8f5a)) (q (w 0x210c00080070096 0x1c00080170096 0x180c345807e802f 0x251c386870707ce) (w 0x171c2be8aab0f5e 0x1ee42108bef19f6 0x43da87b30f5a 0x5c0778007006e)))) (q (q (q (w 0x8f43df403b848a 0x1f243c48bef0b8e 0xec00d80ef009e 0x6c4218017000e) (w 0xee00b80070076 0x43d983d50f59 0x19044208007006e 0x12e01d81bb1236)) (q (w 0x6c46e88930215 0x91401d81bb0096 0x5e00b855d000e 0x183c0268cbb0151) (w 0x74459e89b911aa 0x180c3138dfb1656 0x1f2c2b186ed0c96 0x13c00087ad08ca))) (q (q (w 0x1c01b87c30f12 0x844028805c8077 0xdc02480010097 0x23c00a404d81de) (w 0x1340fa807b12b6 0x2fbc2e387bf07c6 0x1cbc01d80ef01ba 0x12400087ad0f92)) (q (w 0xcc200ac017000e 0x210420785690812 0x1760e4836880a3 0x8a03ac84b0299) (w 0xdc3d984650f0a 0x8e00a80010f76 0x24746cb89190851 0x1bcc37c86031042))))) (q (q (q (q (w 0x25407e80f30dfe 0x7c2328293019e 0x1de1b4857d0692 0x8e01181730029) (w 0x1ebc20783eb0111 0x13467d85c70162 0x43dc872d17de 0x8c0778015002e)) (q (w 0x13405882da80f3 0x2fbc2e3805d0e62 0x1e401180ef002e 0x1dc3f64023802a) (w 0xdc01187f30f42 0x2c1400ac01500f2 0x8e00087bb0ace 0x1fbc3d280a306d1))) (q (q (w 0xdc01d8023124a 0x3a403d4023802a 0x1cbc02680b103ea 0x6ec00b80070092) (w 0x1e01180ef002a 0x1ec0478dcd0029 0x13406180bf005a 0x12400080170e5a)) (q (w 0x1c0b9802301de 0x36c05c802c8003 0x5600080b2800f 0x5e019803d0059) (w 0x29c0148cad00d9 0x2f40aa8471023e 0x1e6c70385f5027e 0x180c027804904a2)))) (q (q (q (w 0x23c32586e11186 0x158c37686270cae 0x1d94599807d0162 0x439887bf0f9e) (w 0x29c0b183188047 0x17cc135847109be 0x1e34011801d0082 0x230c376860306a6)) (q (w 0x158c375896b0dc2 0x2ccc03e80b1011e 0x1cc43df87cf0eca 0x320c4dd401d8002) (w 0x11c47189f10047 0x235418386931586 0xd7c2be8b3d0272 0x195c03e8797003a))) (q (q (w 0x25ac3b28dfb1666 0x180c31388c31082 0x1bb437086eb0c96 0x1ebc3ec878d0ac6) (w 0x402780150f9e 0x21411d8b4c803b 0xce0248015111e 0xcc01bc0b30fb1)) (q (w 0x76000801d0376 0x74019c0b30f7d 0x9e4174401d8002 0x7201dc86b10f2) (w 0x760008037124a 0xde4618995030d 0x3201ec6ad14bd 0xeac2ae80490026)))))) (q (q (q (q (q (w 0x3540a7803c801b 0x4fc07280b1010a 0x2e5a009c0010f9e 0xfb41ed82c11aee) (w 0x190c2fd8034807b 0xe1c122803d13b6 0x210401d40358afa 0x1642fd85f90476)) (q (w 0xd439880c7019a 0x4c0178291052e 0x1f4422f87d30f1a 0x1f3c139801d0006) (w 0xfbc01b40138002 0x26ac2fc85ff07ba 0x9cc035801301ae 0x4400687af013a))) (q (q (w 0x1f443c687cf01de 0x400e8003002a 0x4fc0478990801b 0x1cc406380e5018a) (w 0x340dd80ef011a 0x543e887d30f1a 0x4019801d0006 0x2ba008c635001b)) (q (w 0x5bc1c484851312 0x103c1a788c719d6 0x117c37088411042 0x5667b80fa8027) (w 0x33ac0098657078d 0x2c742b48953002a 0x21044378dfb06a2 0x192c30186271042)))) (q (q (q (w 0x158c37686e10dd6 0x200c3f387fb0f52 0x9a009c001081e 0x3400980158306) (w 0x2cb46fd80508027 0x1b84375864b10de 0x1ed43c285610dda 0x341b480130f76)) (q (w 0x35342fc40138022 0xac42980cd0476 0x1fc4316804901de 0x4001840f0fce) (w 0x1b44cc8a18803b 0x9408f80b1027a 0xe1402f80c500d2 0x9600080ef0092))) (q (q (w 0x156c11d857b16f1 0x34400b8371016e 0x103c2e08049004a 0x10c000800308c6) (w 0x44009800d003a 0xe1400d8590803b 0x4c00e86350002 0xae43ff4013801a)) (q (w 0x1f9410d87e68037 0x228c401401d8002 0x340098015081e 0x21bc2b48e08802b) (w 0x1bb437086eb0c96 0x1eec3da87850ace 0x342078369002a 0x32008c0110026))))) (q (q (q (q (w 0x44009851b0086 0x4406f800c8023 0x20c400640138002 0x369c40740158002) (w 0x164108823b027e 0x230c07780490162 0x1bc06a40259082 0x208401283c9071e)) (q (w 0x1f3c22f87d30f1a 0xc3e8800d0526 0x1cc2013c0010022 0x9c63085f9019a) (w 0xc3e880ef0526 0x4c00680150fb2 0x134c0f6400d8022 0x43f387c1001a))) (q (q (w 0x4e07780e28023 0x1f0400880158fca 0x4600087e3001a 0x7427880ef021d) (w 0x343f38011070a 0x1e5c05640118002 0x76000800d086e 0x2cf400e80e10f61)) (q (w 0x2094376864b0afa 0x443e085630dc6 0x343e080150002 0x23ba00ac0010fc6) (w 0x1b8c41288e300c2 0x158c376864b167a 0x1bb432580a50022 0x442b186e11082)))) (q (q (q (w 0x3cc40d80cc803b 0x3f433f801f0e66 0x281c3d880cf0692 0x15f43ef879101de) (w 0xc3ee800d0b8e 0x4400a801d0fca 0x2292008c0010fc6 0xc1420e8207026a)) (q (w 0x2a8c60a8a63161e 0x1b844208817048a 0x2cec376864b167a 0x15f42b086e3104a) (w 0x25402040158022 0xd7c5548b2b0eca 0x25ac37686030f52 0x7600085610dd6))) (q (q (w 0x32b408f806d0051 0x11c44b387b302aa 0x2ccc04780910be6 0x31c3c287651586) (w 0x180c024802b066e 0x1b8446186ed0c4e 0x249421b801d0ac2 0x76008800d0f2e)) (q (w 0x54587809f1371 0x1bb43258aa30be2 0x209459d86e11082 0x442be85610dc6) (w 0x90c17f88a4802b 0x238c1e98880803f 0x1cb41d48765011e 0x3d40114027801a))))))) (q (q (q (q (q (q (w 0x2b0c04888e313e2 0xcdc3c287650272 0x2cf46fd8307004e 0x1bb4301864b001a) (w 0x209459d86e11082 0x442be85610dc6 0x74530804f002a 0x32b423887c2803b)) (q (w 0x1cbc06480b10be6 0xff459980990122 0x230c0b087650f2e 0x158437686e10c06) (w 0x4400687cd0b8a 0x400e80490f12 0x1044c789f08047 0x2640488ae9007e))) (q (q (w 0x37ec3b28b3311aa 0x20944b58b3d1676 0x1bac32586030c4e 0x158400a86ed0dc6) (w 0x1e2400880230afa 0x10200ec01d0f8a 0x1ee413987971656 0x2ccc047807d196e)) (q (w 0x1f2400688010eca 0x25ac37686030f42 0x4400e85610dd6 0x9cc13c801e8047) (w 0x2cf43dc803b10f2 0x2cec00a873b066e 0x3421b80230afa 0x192c3f987a10f92)))) (q (q (q (w 0x1b8c412886b0dda 0x742b086e11082 0x70400740158022 0x5c083804500ca) (w 0x6452c806d05de 0xd4c1ae8ce3196e 0xea400085c5106a 0xbe40dc8674801f)) (q (w 0xfbc1588af7049a 0x26ac4ca864907ba 0x35c13985ff0c02 0x91400cc7f7013a) (w 0x10dc3d2873d0f76 0x34200ec011001a 0x3c00e801f875a 0x3421b81010b8a))) (q (q (w 0x1fbc14888a4801f 0x265465681250562 0x90c11f806d088e 0x17ec2ff83dd07de) (w 0x35c4d5801900a6 0x124063809d04e6 0x3421b87a50f76 0x10b4045801f0022)) (q (w 0x10dc08085c5001e 0x3e00a804f001a 0x40400780210f95 0x3e00a800d086e) (w 0x1fba00cc2730195 0x2dfc21d84071bce 0xea41be8c1d002e 0x19043dd884106a6))))) (q (q (q (q (w 0xfcc1ef83f109b6 0x25f44b1825107a6 0x1e942be800d048a 0x6600c87ba803b) (w 0x54008801d0e79 0x7e0068013001e 0x2741f8898311d9 0x4c00683370f76)) (q (w 0x3c00a800d003e 0x3bc5038160801f 0x543e580010b8e 0x642007c00f001a) (w 0xc3e483ad0962 0x80c3dc40138002 0x2de41e983f1080e 0x4c07f857d12fa))) (q (q (w 0x1f24006873b048a 0x4e00780150ffe 0x3bc19b80c70095 0x1ffc00180130092) (w 0x3c3e4800d002a 0x78c5618d5c801f 0x1bb43018d970346 0x1532009c00f0ac2)) (q (w 0x2c046ae8005015e 0x1b8c41287931586 0x37ec3018d970b1e 0x2cec2b086ed0c96) (w 0x1b8c41280058afa 0x5600780110ac2 0x1b8c41280050025 0x1600780110ac2)))) (q (q (q (w 0x1400780550e79 0x19141cd866c8027 0x94420f841909b2 0x15f40078b7912c6) (w 0x2dac239401f8022 0x8612480490c16 0x21b402b83090965 0x19c6fa89c31742)) (q (w 0x1241a081050382 0x11ba011c0010492 0x1e6c3428ae90256 0x2cb2013c23f1372) (w 0x9a017c65711fe 0x4400783591aca 0xad41138070804f 0x33b4195826f00b6))) (q (q (w 0x8411f802f004e 0x63401187210372 0xe142e280930192 0x4c3d287f7001e) (w 0x4e0028011001a 0x205c4858d67031d 0x17ec2ff812b04ee 0xd646b281f10d0a)) (q (w 0x17ec1cc40218c2e 0x33b426c826f08d2 0x90c11f89b90042 0x200c2be8387003e) (w 0x1fdc00780110026 0x2ac2002c0050f4a 0x2104143880f12d2 0x190432185df1042)))))) (q (q (q (q (q (w 0x95405080950176 0xd240dc886708e6 0xda2009c3690afa 0x167c595400b8016) (w 0x2d428e85db04f6 0x1472010c3490176 0xa1c50085fb1b2e 0x377420f8ced1b56)) (q (w 0x90c11f879b0042 0xda42be83870692 0x1972010c011001e 0x117c1878c81004a) (w 0x44139800f06d2 0x19d44ca8af68047 0x4c20f84190bfe 0x1cd4010800b019a))) (q (q (w 0xb4c01180730f2a 0xc008843712a2 0xda42be83490aba 0x3407780870b22) (w 0x40078005070a 0x1ffc00a801a800b 0x45a005c005001e 0x170c08783b50072)) (q (w 0x14006800b075e 0x1d400340118002 0x12400180b7041a 0x8ec00f400781de) (w 0x3fc3f987a1000e 0x14005800d0022 0x2c0b987b88017 0x2d6a002c00f000a)))) (q (q (q (w 0x954015823b1696 0x12400281bb0222 0x25ac020400b90aa 0x189405080950c02) (w 0x4fc0ab82731322 0x8ec19b8b5b0f76 0x6ec08882550e7a 0x1e943f28049000a)) (q (w 0x3e000800d0016 0xea4055883f02a5 0x1428d800d06a6 0xa8c15840118002) (w 0x1eec06b827312ce 0x43f287ef0022 0x35c04a87ba8023 0x12e439e8ab9066e))) (q (q (w 0x195c00884ff0602 0x6ec56f81570212 0x24744968a030da6 0x190432286471082) (w 0x1f943d28101001e 0x1400684370016 0x12005c001009e 0x743f2400f960e)) (q (w 0xcdc00c40118002 0x3c3f280110e7a 0x2e000800d0016 0xeb4075851b0961) (w 0x2c0018005001a 0x8ec4b1400b8002 0x37437887ca8023 0x4e00580050376))))) (q (q (q (q (w 0x4c007816d0215 0x1400587c10376 0x134447d400b8002 0xc415f86310c96) (w 0x18e414984190d76 0x1fdc27f845f08da 0x6ec28287e50f4a 0x4005800f000a)) (q (w 0x562e7800a8027 0x16cc501885d0e35 0x9542a785550c8a 0x32b411d806d1bb6) (w 0x24061814b0612 0xff402480050a36 0x32b2004c001001a 0x140368ac7173a))) (q (q (w 0x191c47d40198092 0x2d4c05d890b15d2 0x47c017878f02b2 0x2400b80190052) (w 0x4c3f780150056 0x4043dd81bb096e 0x146c006843706d2 0x1fdc024800b000a)) (q (w 0x400787e50f4a 0x3c1e887e48013 0x2600080050012 0x10dc1b480d90201) (w 0x3c0058385001a 0x36000800901de 0x2fc016884b00c5 0x4fc0a68a470e66)))) (q (q (w 0x8ec02c80b7041a 0x3bc001804911ba 0x6ec449858f0012 0x4006800b000a) (w 0x163c0088006801f 0x3c3ee84cd0afa 0x3400280090006 0x20c3d940078002)) (q (w 0x2c00787dd000e 0x400280090006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h14 h16 h20 h27 h28 h30 h32 h36 h44 h52 h58 h59 h63 h64 h91 h96 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4163,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1369 91),Z2372,Z3437⟩,⟨(R u65 Z434 65),Z1756,(R Z2593 u122 122),Z3710⟩,⟨Z775,(R u37 Z1970 37),Z2812,Z3880⟩,⟨(R u85 Z1106 85),(R Z2168 u122 122),(R u57 Z3112 57),Z4047⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1481 85),(R u63 Z2401 63),Z3510⟩,⟨(R u12 Z474 12),Z1809,(R Z2642 u123 123),Z3763⟩,⟨(R u20 Z894 20),(R u36 Z2016 36),(R (R Z2884 u52 52) u64 64),Z3915⟩,⟨(R u85 Z1168 85),(R Z2219 u123 123),Z3192,Z4095⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1561 32),(R (R Z2459 u16 16) u64 64),Z3614⟩,⟨(R u91 Z554 91),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37),Z3817⟩,⟨(R u20 Z943 20),Z2057,(R u57 Z2923 57),Z3983⟩,⟨Z1218,(R u37 Z2287 37),Z3301,Z4125⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3654⟩,⟨Z660,(R u37 Z1911 37),Z2778,Z3858⟩,⟨(R u85 Z1061 85),Z2117,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4009⟩,⟨Z1296,Z2340,Z3328,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1375 91),Z2383,Z3456⟩,⟨(R u65 Z447 65),(R Z1761 u100 100),(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z1983,(R u63 Z2823 63),Z3884⟩,⟨(R u85 Z1110 85),(R (R Z2191 u44 44) u59 59),(R u121 Z3138 121),Z4083⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1490 85),Z2412,Z3517⟩,⟨Z495,(R Z1814 u100 100),Z2674,Z3778⟩,⟨(R u20 Z898 20),(R u36 Z2023 36),Z2889,Z3967⟩,⟨Z1182,Z2250,Z3200,Z4099⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1596 91),Z2472,Z3618⟩,⟨(R u91 Z558 91),(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3824⟩,⟨(R u91 Z980 91),(R u57 Z2067 57),(R u57 Z2927 57),Z3992⟩,⟨(R (R Z1233 u84 84) u96 96),(R u101 Z2313 101),(R (R Z3313 u96 96) u127 127),Z4129⟩⟩,⟨⟨Z335,(R u101 (R u65 Z1704 65) 101),Z2560,Z3661⟩,⟨(R u14 Z678 14),(R u101 Z1934 101),Z2793,Z3862⟩,⟨(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4013⟩,⟨(R (R Z1313 u30 30) u58 58),(R u14 Z2344 14),Z3337,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u91 Z1391 91) u123 123),Z2389,Z3495⟩,⟨(R u14 (R u12 Z460 12) 14),(R u36 Z1771 36),Z2626,Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1988 101),Z2839,Z3901⟩,⟨(R u21 Z1131 21),Z2198,(R (R Z3179 u58 58) u64 64),Z4087⟩⟩,⟨⟨(R u65 Z67 65),Z1544,Z2421,Z3557⟩,⟨Z512,(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),(R (R Z2696 u84 84) u100 100),Z3784⟩,⟨Z908,(R u36 Z2030 36),Z2903,Z3972⟩,⟨(R u32 (R u20 Z1193 20) 32),(R (R Z2271 u76 76) u100 100),(R Z3207 u122 122),Z4116⟩⟩,⟨⟨(R u65 Z129 65),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2479,Z3635⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u101 Z1898 101),Z2766,Z3828⟩,⟨(R (R u20 (R Z1010 u4 4) 20) u28 28),(R u57 Z2080 57),(R u121 Z2940 121),Z3998⟩,⟨(R u57 Z1245 57),Z2325,Z3318,Z4134⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R u36 Z1725 36),(R (R Z2567 u52 52) u58 58),Z3670⟩,⟨Z724,(R u101 Z1939 101),Z2797,Z3868⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2147,Z3098,Z4039⟩,⟨Z1325,(R u14 Z2348 14),Z3422,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1446 u76 76) u84 84) u96 96),(R u63 Z2394 63),Z3505⟩,⟨(R u14 (R u12 Z470 12) 14),Z1782,Z2633,Z3759⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1998 101),(R Z2858 u127 127),Z3909⟩,⟨(R u85 Z1156 85),Z2205,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4091⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1552 u78 78) u96 96),Z2437,Z3568⟩,⟨(R u12 Z519 12),(R u37 Z1875 37),Z2700,Z3791⟩,⟨(R Z930 u84 84),Z2047,Z2908,Z3976⟩,⟨(R u32 (R u20 Z1199 20) 32),Z2276,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4120⟩⟩,⟨⟨Z247,Z1659,Z2486,Z3649⟩,⟨(R u14 Z621 14),(R u37 Z1906 37),Z2770,Z3832⟩,⟨(R (R (R u20 (R Z1015 u4 4) 20) u28 28) u52 52),(R u121 Z2102 121),(R u121 Z2944 121),Z4004⟩,⟨(R u121 Z1271 121),(R u14 Z2333 14),Z3323,Z4138⟩⟩,⟨⟨Z404,Z1729,(R Z2588 u122 122),Z3691⟩,⟨Z751,(R u37 Z1959 37),Z2803,Z3876⟩,⟨(R u21 Z1083 21),Z2158,(R (R Z3102 u122 122) u123 123),Z4043⟩,⟨(R Z1336 u122 122),Z2361,Z3432,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4165,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1370 91),(R Z2379 u78 78),Z3439⟩,⟨(R u65 Z437 65),Z1757,Z2594,Z3712⟩,⟨Z776,(R u37 Z1971 37),Z2813,Z3881⟩,⟨(R u85 Z1107 85),(R Z2169 u122 122),(R u63 (R u57 Z3117 57) 63),Z4048⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1482 85),(R u63 Z2402 63),Z3512⟩,⟨(R u12 Z475 12),Z1810,(R Z2644 u123 123),Z3764⟩,⟨(R u20 Z895 20),(R u36 Z2017 36),(R (R Z2885 u52 52) u64 64),Z3961⟩,⟨(R u85 Z1170 85),(R Z2220 u123 123),Z3193,Z4096⟩⟩,⟨⟨(R u1 Z104 1),(R u63 (R u32 Z1562 32) 63),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3615⟩,⟨(R u91 Z555 91),(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3820⟩,⟨(R u20 Z946 20),(R Z2058 u100 100),(R u57 Z2924 57),Z3984⟩,⟨Z1224,(R u101 Z2304 101),Z3302,Z4126⟩⟩,⟨⟨Z331,(R u101 (R u65 Z1692 65) 101),Z2537,Z3656⟩,⟨(R (R Z665 u69 69) u78 78),(R u37 Z1913 37),Z2790,Z3859⟩,⟨(R u85 Z1062 85),Z2135,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4010⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2341,Z3331,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1378 91),(R u63 Z2385 63),Z3460⟩,⟨(R u65 Z450 65),(R Z1762 u100 100),(R (R Z2618 u52 52) u59 59),Z3719⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u101 Z1985 101),(R u63 Z2824 63),Z3885⟩,⟨(R u85 Z1111 85),(R (R Z2193 u44 44) u59 59),(R u121 Z3150 121),Z4084⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1493 85),Z2413,Z3521⟩,⟨Z505,(R u36 Z1819 36),Z2675,Z3780⟩,⟨(R u20 Z899 20),(R u36 Z2024 36),Z2897,Z3968⟩,⟨(R u32 (R u20 Z1187 20) 32),Z2252,Z3204,Z4100⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1603 u96 96) u127 127),Z2474,Z3619⟩,⟨(R Z560 u76 76),(R u101 Z1894 101),Z2753,Z3825⟩,⟨(R u91 Z982 91),(R u57 Z2070 57),(R u57 Z2928 57),Z3995⟩,⟨(R (R Z1234 u84 84) u96 96),(R u101 Z2316 101),(R (R Z3314 u96 96) u127 127),Z4130⟩⟩,⟨⟨Z336,Z1712,(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R u101 Z1936 101),Z2794,Z3863⟩,⟨(R u85 Z1068 85),(R (R Z2143 u44 44) u58 58),Z3095,Z4014⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u14 Z2345 14),Z3339,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u91 Z1392 91) u123 123),(R u63 Z2390 63),Z3496⟩,⟨(R u12 Z462 12),(R u36 Z1773 36),Z2627,Z3752⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),Z2842,Z3905⟩,⟨(R u21 Z1133 21),Z2200,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4088⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1547 u78 78) u96 96),Z2426,Z3563⟩,⟨(R u12 Z513 12),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),(R (R Z2697 u84 84) u100 100),Z3786⟩,⟨Z927,Z2035,Z2904,Z3973⟩,⟨(R u20 Z1195 20),(R (R Z2273 u76 76) u100 100),(R Z3209 u122 122),Z4117⟩⟩,⟨⟨(R u65 Z130 65),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2482,Z3639⟩,⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R u101 Z1901 101),Z2767,Z3829⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u121 Z2093 121),(R u121 Z2941 121),Z4000⟩,⟨(R Z1256 u27 27),Z2329,Z3319,Z4135⟩⟩,⟨⟨Z401,(R u36 Z1726 36),Z2579,Z3680⟩,⟨Z743,(R u101 Z1940 101),Z2798,Z3873⟩,⟨Z1076,Z2148,(R (R Z3099 u122 122) u123 123),Z4040⟩,⟨Z1326,(R u14 Z2349 14),Z3427,Z4154⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1447,Z2395,Z3506⟩,⟨(R u14 (R u12 Z471 12) 14),Z1785,Z2636,Z3760⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1999 101),Z2859,Z3912⟩,⟨(R u85 Z1159 85),Z2207,Z3186,Z4092⟩⟩,⟨⟨Z88,Z1553,(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨(R u12 Z521 12),(R u37 Z1876 37),(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨(R Z931 u84 84),Z2051,Z2909,Z3977⟩,⟨(R u32 (R u20 Z1200 20) 32),(R u37 Z2278 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4121⟩⟩,⟨⟨(R u14 Z262 14),(R u37 (R u1 Z1666 1) 37),Z2487,Z3651⟩,⟨(R u14 Z622 14),(R u37 Z1907 37),Z2771,Z3833⟩,⟨(R u21 Z1044 21),(R u121 Z2106 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4006⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2335,Z3325,Z4139⟩⟩,⟨⟨Z405,Z1732,(R Z2589 u122 122),Z3694⟩,⟨Z759,(R u37 Z1960 37),Z2804,Z3877⟩,⟨(R u85 Z1103 85),(R Z2164 u122 122),Z3105,Z4044⟩,⟨(R Z1337 u122 122),Z2366,Z3433,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u91 Z1372 91),(R Z2380 u78 78),Z3447⟩,⟨(R u65 Z441 65),Z1758,Z2613,Z3713⟩,⟨Z812,(R u37 Z1972 37),(R u63 Z2814 63),Z3882⟩,⟨(R u85 Z1108 85),Z2170,(R u63 (R u57 Z3118 57) 63),Z4081⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1484 85),Z2404,Z3514⟩,⟨(R u14 Z476 14),Z1811,(R Z2645 u123 123),Z3775⟩,⟨(R u20 Z896 20),Z2019,Z2887,Z3962⟩,⟨(R u85 Z1171 85),(R Z2221 u123 123),Z3194,Z4097⟩⟩,⟨⟨(R u65 Z116 65),(R u63 (R u32 Z1563 32) 63),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3616⟩,⟨Z556,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3821⟩,⟨(R Z962 u27 27),(R Z2060 u100 100),(R u57 Z2925 57),Z3989⟩,⟨(R (R Z1229 u84 84) u96 96),(R u101 Z2307 101),Z3304,Z4127⟩⟩,⟨⟨Z332,(R u101 (R u65 Z1698 65) 101),Z2541,Z3658⟩,⟨(R (R Z668 u69 69) u78 78),(R u101 Z1932 101),Z2791,Z3860⟩,⟨(R u85 Z1064 85),(R (R Z2138 u44 44) u58 58),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4011⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u14 Z2342 14),Z3333,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u91 Z1389 91) u123 123),Z2386,Z3488⟩,⟨Z455,Z1765,(R (R Z2619 u52 52) u59 59),Z3721⟩,⟨Z830,(R u101 Z1986 101),Z2829,Z3886⟩,⟨Z1129,(R (R Z2194 u44 44) u59 59),(R Z3155 u127 127),Z4085⟩⟩,⟨⟨(R u65 Z65 65),Z1496,Z2415,Z3524⟩,⟨(R (R Z506 u76 76) u78 78),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2678,Z3782⟩,⟨Z901,(R u36 Z2028 36),Z2898,Z3970⟩,⟨(R u20 Z1189 20),Z2255,(R Z3205 u122 122),Z4114⟩⟩,⟨⟨(R u65 Z127 65),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2475,Z3620⟩,⟨(R (R (R u12 (R Z586 u4 4) 12) u16 16) u28 28),(R u101 Z1895 101),Z2764,Z3826⟩,⟨(R Z985 u84 84),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3996⟩,⟨Z1235,(R u101 Z2320 101),(R (R Z3315 u96 96) u127 127),Z4131⟩⟩,⟨⟨(R Z352 u69 69),(R u36 Z1723 36),(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R u101 Z1937 101),Z2795,Z3864⟩,⟨(R u85 Z1069 85),Z2144,Z3096,Z4036⟩,⟨Z1317,Z2346,Z3341,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u91 Z1393 91) u123 123),Z2391,Z3500⟩,⟨(R u12 Z463 12),(R u36 Z1774 36),Z2630,Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),Z2851,Z3907⟩,⟨(R u21 Z1142 21),Z2201,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4089⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1549 u78 78) u96 96),(R Z2432 u127 127),Z3564⟩,⟨(R u12 Z516 12),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),(R (R Z2698 u84 84) u100 100),Z3787⟩,⟨Z928,Z2045,Z2906,Z3974⟩,⟨(R u32 Z1196 32),(R (R Z2274 u76 76) u100 100),(R Z3210 u122 122),Z4118⟩⟩,⟨⟨Z139,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2484,Z3641⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u16 16) u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z2768,Z3830⟩,⟨(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u52 52),(R u121 Z2096 121),(R u121 Z2942 121),Z4001⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2330,Z3321,Z4136⟩⟩,⟨⟨Z402,(R u36 Z1727 36),Z2580,Z3689⟩,⟨(R Z747 u16 16),Z1957,Z2799,Z3874⟩,⟨(R u21 Z1077 21),Z2154,(R (R Z3100 u122 122) u123 123),Z4041⟩,⟨Z1328,Z2356,Z3428,Z4155⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1458 21),(R u63 Z2398 63),Z3508⟩,⟨(R u14 (R u12 Z472 12) 14),Z1791,Z2639,Z3761⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2000 101),(R (R Z2880 u52 52) u64 64),Z3913⟩,⟨(R u85 Z1166 85),Z2214,Z3187,Z4093⟩⟩,⟨⟨(R u1 Z99 1),(R u32 Z1556 32),(R (R Z2457 u16 16) u44 44),Z3570⟩,⟨(R Z538 u27 27),(R u37 Z1880 37),(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨(R Z932 u84 84),Z2052,Z2910,Z3978⟩,⟨(R u20 Z1201 20),(R u37 Z2281 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4122⟩⟩,⟨⟨Z286,(R u37 (R u1 Z1672 1) 37),Z2488,Z3652⟩,⟨(R Z644 u5 5),(R u37 Z1908 37),Z2776,Z3835⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2109 121),Z3052,Z4007⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u14 Z2336 14),Z3326,Z4141⟩⟩,⟨⟨(R u1 Z408 1),Z1737,(R Z2591 u122 122),Z3707⟩,⟨Z773,(R u37 Z1961 37),Z2806,Z3878⟩,⟨(R u85 Z1104 85),(R Z2166 u122 122),(R u63 (R u57 Z3106 57) 63),Z4045⟩,⟨(R Z1338 u122 122),Z2367,Z3434,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1373 91),Z2382,Z3452⟩,⟨(R u65 Z443 65),(R Z1760 u100 100),(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R u37 Z1974 37),(R u63 Z2815 63),Z3883⟩,⟨(R u85 Z1109 85),Z2188,(R u121 Z3137 121),Z4082⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1488 85),Z2409,Z3515⟩,⟨(R u14 Z478 14),(R Z1813 u100 100),(R Z2646 u123 123),Z3776⟩,⟨(R u20 Z897 20),(R u36 Z2022 36),Z2888,Z3964⟩,⟨Z1180,(R Z2222 u123 123),Z3198,Z4098⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1591 91),Z2462,Z3617⟩,⟨(R u91 Z557 91),(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨(R u91 Z979 91),Z2064,(R u57 Z2926 57),Z3991⟩,⟨(R (R Z1230 u84 84) u96 96),(R u101 Z2310 101),Z3307,Z4128⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1703 65) 101),Z2551,Z3660⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1933 101),Z2792,Z3861⟩,⟨(R u85 Z1065 85),(R (R Z2140 u44 44) u58 58),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4012⟩,⟨(R (R Z1312 u28 28) u58 58),Z2343,Z3335,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u91 Z1390 91) u123 123),(R u63 Z2388 63),Z3491⟩,⟨Z459,(R u36 Z1770 36),(R Z2620 u59 59),Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1987 101),Z2838,Z3899⟩,⟨(R u21 Z1130 21),(R (R Z2195 u44 44) u59 59),Z3158,Z4086⟩⟩,⟨⟨(R u65 Z66 65),Z1533,Z2417,Z3525⟩,⟨(R (R Z507 u76 76) u78 78),(R (R u36 (R Z1840 u4 4) 36) u44 44),Z2684,Z3783⟩,⟨Z903,(R u36 Z2029 36),Z2900,Z3971⟩,⟨(R u32 Z1191 32),Z2261,(R Z3206 u122 122),Z4115⟩⟩,⟨⟨(R u65 Z128 65),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2476,Z3632⟩,⟨(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R u101 Z1896 101),Z2765,Z3827⟩,⟨(R u20 Z990 20),(R u57 Z2076 57),(R u121 Z2939 121),Z3997⟩,⟨(R u57 Z1242 57),(R u101 Z2322 101),Z3317,Z4133⟩⟩,⟨⟨Z353,(R u36 Z1724 36),(R (R Z2565 u52 52) u58 58),Z3668⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R u101 Z1938 101),Z2796,Z3866⟩,⟨(R u85 Z1073 85),Z2145,Z3097,Z4037⟩,⟨Z1319,(R u14 Z2347 14),Z3399,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1424 91),(R u63 Z2392 63),Z3501⟩,⟨(R u14 Z465 14),(R u36 Z1775 36),Z2632,Z3758⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1997 101),(R Z2856 u127 127),Z3908⟩,⟨(R u21 Z1144 21),Z2203,(R (R Z3183 u30 30) u58 58),Z4090⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1550 u78 78) u96 96),Z2435,Z3566⟩,⟨(R u12 Z517 12),(R u37 Z1874 37),(R (R Z2699 u84 84) u100 100),Z3789⟩,⟨Z929,Z2046,Z2907,Z3975⟩,⟨(R u32 Z1197 32),(R (R Z2275 u76 76) u100 100),(R u63 Z3231 63),Z4119⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2485,Z3645⟩,⟨(R (R (R (R u12 (R Z591 u4 4) 12) u16 16) u28 28) u44 44),Z1905,Z2769,Z3831⟩,⟨(R (R (R u20 (R Z1014 u4 4) 20) u28 28) u52 52),(R u121 Z2100 121),(R u121 Z2943 121),Z4002⟩,⟨(R u121 Z1268 121),Z2332,Z3322,Z4137⟩⟩,⟨⟨Z403,(R u36 Z1728 36),Z2583,Z3690⟩,⟨(R Z748 u16 16),Z1958,Z2802,Z3875⟩,⟨(R u21 Z1080 21),Z2156,(R (R Z3101 u122 122) u123 123),Z4042⟩,⟨Z1331,Z2358,Z3430,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1475 85),(R u63 Z2399 63),Z3509⟩,⟨(R u12 Z473 12),Z1808,(R Z2641 u123 123),Z3762⟩,⟨Z883,Z2011,(R (R Z2881 u52 52) u64 64),Z3914⟩,⟨(R u85 Z1167 85),(R Z2217 u123 123),Z3188,Z4094⟩⟩,⟨⟨(R u1 Z102 1),(R u63 (R u32 Z1557 32) 63),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3613⟩,⟨(R u91 Z550 91),(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37),Z3816⟩,⟨Z936,Z2053,Z2911,Z3979⟩,⟨(R u32 Z1202 32),(R u37 Z2284 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4124⟩⟩,⟨⟨Z289,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3653⟩,⟨Z656,(R u37 Z1910 37),Z2777,Z3854⟩,⟨(R u85 Z1060 85),Z2112,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4008⟩,⟨Z1288,(R u14 Z2339 14),Z3327,Z4142⟩⟩,⟨⟨(R u1 Z421 1),Z1755,(R Z2592 u122 122),Z3708⟩,⟨Z774,(R u37 Z1969 37),(R u63 Z2811 63),Z3879⟩,⟨(R u85 Z1105 85),(R Z2167 u122 122),(R u57 Z3111 57),Z4046⟩,⟨(R Z1339 u122 122),Z2369,Z3436,Z4162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
