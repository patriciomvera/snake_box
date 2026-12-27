import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2703091 : Store4 := (node (node (node (node (node (lf 57349) (lf 68723570810925) (lf 1071984270166769830) (lf 138551887888456)) (node (lf 3422740499) (lf 43985364615176) (lf 62129856716849) (lf 3422740499)) (node (lf 53328528744465) (lf 132505178595529) (lf 69826371108926) (lf 53328528744465)) (node (lf 11879702695) (lf 53332690001999) (lf 3293515) (lf 11879702695))) (node (node (lf 11074183301) (lf 4228358177) (lf 16712016073) (lf 139653278580836)) (node (lf 12147957909) (lf 5436448837) (lf 9445818463007429755056) (lf 12147957909)) (node (lf 15369281669) (lf 1522266157846519826) (lf 1157564759124410608) (lf 15369281669)) (node (lf 16174686353) (lf 140202699612375) (lf 3309933) (lf 16174686353))) (node (node (lf 7305658333200028598407) (lf 125907571875973) (lf 139104396091597) (lf 7305658333200028598407)) (node (lf 14429659287) (lf 7449747535) (lf 17181909224) (lf 14429659287)) (node (lf 828759099600830600) (lf 51682885648454) (lf 3244303) (lf 828759099600830600)) (node (lf 29140413874196) (lf 1013431976714698912) (lf 139647641436176) (lf 29140413874196))) (node (node (lf 13490004101) (lf 127007486189767) (lf 13503584177088541343790) (lf 13490004101)) (node (lf 828750302635278484) (lf 1712209) (lf 68727664902236) (lf 828750302635278484)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3244331) (lf 7315365933)) (node (lf 2039993) (lf 1062977070778040516) (lf 1966192) (lf 2039993)))) (node (node (node (lf 1204359) (lf 1564735) (lf 15638257893) (lf 126458199326806)) (node (lf 10403094675) (lf 8560226109437932765320) (lf 62129789599792) (lf 10403094675)) (node (lf 15100813465) (lf 123709085556937) (lf 1153061708313116862) (lf 15100813465)) (node (lf 16040583343) (lf 69825364418639) (lf 3260753) (lf 16040583343))) (node (node (lf 2617319431) (lf 34088887386144) (lf 62129722662957) (lf 138554572243056)) (node (lf 47830433718291) (lf 7315497029) (lf 811091) (lf 47830433718291)) (node (lf 161631296610310) (lf 14698602707) (lf 1157563659344281824) (lf 161631296610310)) (node (lf 1482931) (lf 14967038159) (lf 3285391) (lf 1482931))) (node (node (lf 40133852209157) (lf 1026932878649892996) (lf 139104127590573) (lf 40133852209157)) (node (lf 1761431) (lf 7449862223) (lf 8523849851) (lf 1761431)) (node (lf 1044936280432214152) (lf 122060220809414) (lf 3293463) (lf 1044936280432214152)) (node (lf 846777897163571348) (lf 1153045214430625952) (lf 123155503644696) (lf 846777897163571348))) (node (node (lf 1216014781417381894) (lf 127007083520135) (lf 132507192058031) (lf 1216014781417381894)) (node (lf 155037179789339) (lf 53331750412305) (lf 1153060609606910172) (lf 155037179789339)) (node (lf 12684992677) (lf 1567305453124927564) (lf 3211569) (lf 12684992677)) (node (lf 4228358203) (lf 1062977070777794724) (lf 109963242962996) (lf 4228358203)))) (node (node (node (lf 2483101701) (lf 1564859) (lf 15638257865) (lf 126458870415456)) (node (lf 1220629) (lf 647245) (lf 132507191877809) (lf 1220629)) (node (lf 55528894341157) (lf 132506252353737) (lf 141304359002337) (lf 55528894341157)) (node (lf 3288702993) (lf 140202833862875) (lf 3195229) (lf 3288702993))) (node (node (lf 4765048839) (lf 55530505183301) (lf 68726792429645) (lf 4765048839)) (node (lf 10268893331) (lf 15906513101) (lf 2056419) (lf 10268893331)) (node (lf 15503581351) (lf 14094467220) (lf 3227907) (lf 15503581351)) (node (lf 1466515) (lf 53332690051153) (lf 3219847) (lf 1466515))) (node (node (lf 9731907719) (lf 56630687899719) (lf 69826572574823) (lf 9731907719)) (node (lf 13745439023113) (lf 14966989007) (lf 8523833403) (lf 13745439023113)) (node (lf 1433773) (lf 6376104027) (lf 3309861) (lf 1433773)) (node (lf 12819308695) (lf 1876069) (lf 138548666662936) (lf 12819308695))) (node (node (lf 11745222791) (lf 1035941177416278150) (lf 140203773452495) (lf 11745222791)) (node (lf 14966841505) (lf 62128917192777) (lf 1153060608667254972) (lf 14966841505)) (node (lf 1433647) (lf 16980353243) (lf 3293509) (lf 1433647)) (node (lf 9224227824150620029082) (lf 61029808136231) (lf 131953475846196) (lf 9224227824150620029082)))) (node (node (node (lf 4630814725) (lf 17114325167) (lf 15638241481) (lf 139653010145376)) (node (lf 99516071190675) (lf 1695949) (lf 9445818464107210014896) (lf 99516071190675)) (node (lf 11611185285) (lf 8855446076609906966672) (lf 141304224751857) (lf 11611185285)) (node (lf 11879702673) (lf 15101321431) (lf 3342685) (lf 11879702673))) (node (node (lf 13355786375) (lf 13758963909) (lf 13429788191944442740780) (lf 13355786375)) (node (lf 1253527) (lf 15906480269) (lf 1859763) (lf 1253527)) (node (lf 15503581351) (lf 52232641470535) (lf 3318163) (lf 15503581351)) (node (lf 29140480991253) (lf 53332622835744) (lf 117657408552976) (lf 29140480991253))) (node (node (lf 84122371432581) (lf 56630687883271) (lf 69826572574767) (lf 84122371432581)) (node (lf 17593863946248) (lf 16040714439) (lf 17114816731) (lf 17593863946248)) (node (lf 3288703013) (lf 14967087323) (lf 3309863) (lf 3288703013)) (node (lf 104465954029718) (lf 59380406698020) (lf 1753174) (lf 104465954029718))) (node (node (lf 7674638256168252850312) (lf 44535120453641) (lf 1144045712428351662) (lf 7674638256168252850312)) (node (lf 999903581619536014) (lf 101553310987325458780586000) (lf 69826438225983) (lf 999903581619536014)) (node (lf 4228243495) (lf 1135030266232520908) (lf 3162443) (lf 4228243495)) (node (lf 68723570860085) (lf 60480052314150) (lf 123158724870216) (lf 68723570860085))))) (node (node (node (node (lf 155653) (lf 139100906021045) (lf 1071983720075411622) (lf 139651399532616)) (node (lf 5570224147) (lf 114912455614601) (lf 62129722499121) (lf 5570224147)) (node (lf 6509830169) (lf 132506252353743) (lf 1153061709118554334) (lf 6509830169)) (node (lf 16040468655) (lf 69825498701911) (lf 3342667) (lf 16040468655))) (node (node (lf 13221666949) (lf 4094042145) (lf 1941613) (lf 131956831289446)) (node (lf 12147925125) (lf 6241787981) (lf 1007715) (lf 12147925125)) (node (lf 125906229436549) (lf 1761491) (lf 1157564759124410592) (lf 125906229436549)) (node (lf 1466419) (lf 14967070935) (lf 3342701) (lf 1466419))) (node (node (lf 1122313) (lf 15369609413) (lf 139104396091565) (lf 1122313)) (node (lf 1237139) (lf 6375989319) (lf 17181909176) (lf 1237139)) (node (lf 1044931881714614408) (lf 51682885648406) (lf 3326229) (lf 1044931881714614408)) (node (lf 32988905898004) (lf 1153045214564941984) (lf 1245208) (lf 32988905898004))) (node (node (lf 10268844169) (lf 113812943986823) (lf 13503584176538181550126) (lf 10268844169)) (node (lf 828746454143238280) (lf 53331750412361) (lf 68727664902204) (lf 828746454143238280)) (node (lf 11879686309) (lf 1810525) (lf 3260715) (lf 11879686309)) (node (lf 16711622809) (lf 1062977070778040484) (lf 2031736) (lf 16711622809)))) (node (node (node (lf 9798992004) (lf 8523341883) (lf 132506789404873) (lf 138552827412566)) (node (lf 12013707411) (lf 1044945627757707400) (lf 62129655382064) (lf 12013707411)) (node (lf 15100813457) (lf 132505178579145) (lf 1148555359906676926) (lf 15100813457)) (node (lf 16040452239) (lf 12913153249393756520526) (lf 3293521) (lf 16040452239))) (node (node (lf 4764803079) (lf 4161142816) (lf 68727060930637) (lf 139654083887216)) (node (lf 47830433718279) (lf 7315628109) (lf 811059) (lf 47830433718279)) (node (lf 161635054706694) (lf 14430134419) (lf 3162371) (lf 161635054706694)) (node (lf 12550840499) (lf 17114587351) (lf 3342703) (lf 12550840499))) (node (node (lf 40133852274697) (lf 1630279) (lf 1080994217999302828) (lf 40133852274697)) (node (lf 14429642887) (lf 7449731087) (lf 8389615707) (lf 14429642887)) (node (lf 385069) (lf 122060220809366) (lf 3162395) (lf 385069)) (node (lf 828761849185206420) (lf 6913040483) (lf 125354526933016) (lf 828761849185206420))) (node (node (lf 9731956871) (lf 127008023109831) (lf 140203907735759) (lf 9731956871)) (node (lf 12550627475) (lf 53331750395977) (lf 1153060609606910140) (lf 12550627475)) (node (lf 11611185293) (lf 1567320846287716428) (lf 3277119) (lf 11611185293)) (node (lf 4094124059) (lf 1892455) (lf 123157382692916) (lf 4094124059)))) (node (node (node (lf 4630585349) (lf 17114325179) (lf 132506789388489) (lf 131956428636256)) (node (lf 29138736029715) (lf 745549) (lf 141303419347153) (lf 29138736029715)) (node (lf 55528894275589) (lf 123709085524113) (lf 141304358969585) (lf 55528894275589)) (node (lf 7583703085) (lf 15101321435) (lf 3244381) (lf 7583703085))) (node (node (lf 9597689991) (lf 55530236715013) (lf 68726792429613) (lf 9597689991)) (node (lf 10268893331) (lf 14832738501) (lf 2056403) (lf 10268893331)) (node (lf 1368199) (lf 120960373522580) (lf 3252619) (lf 1368199)) (node (lf 1482805) (lf 53332690051105) (lf 83572547584016) (lf 1482805))) (node (node (lf 10268778631) (lf 47833655336967) (lf 62129856897103) (lf 10268778631)) (node (lf 18143619751945) (lf 16040730831) (lf 17114833147) (lf 18143619751945)) (node (lf 1532079) (lf 6241869907) (lf 3326245) (lf 1532079)) (node (lf 104465954128038) (lf 59930162520101) (lf 139648178307096) (lf 104465954128038))) (node (node (lf 114910844690577) (lf 1035945575865442438) (lf 140203773452463) (lf 114910844690577)) (node (lf 10403111055) (lf 53331750363153) (lf 2089087) (lf 10403111055)) (node (lf 3288719399) (lf 15101305037) (lf 3342661) (lf 3288719399)) (node (lf 1548349) (lf 60480052543558) (lf 138550545711156) (lf 1548349)))) (node (node (node (lf 10000343173) (lf 2089151) (lf 136905372803273) (lf 126459138850916)) (node (lf 10268876947) (lf 1794253) (lf 8892402629997261095088) (lf 10268876947)) (node (lf 15369347237) (lf 1728595) (lf 141304224751841) (lf 15369347237)) (node (lf 16174686383) (lf 140202833862863) (lf 3211615) (lf 16174686383))) (node (node (lf 13355835527) (lf 125907840344261) (lf 139104396091621) (lf 13355835527)) (node (lf 14429659287) (lf 1695823) (lf 1728691) (lf 14429659287)) (node (lf 15503515783) (lf 52232641470487) (lf 3326211) (lf 15503515783)) (node (lf 33538661720085) (lf 53332488618016) (lf 123154966773776) (lf 33538661720085))) (node (node (lf 9731907717) (lf 12027736546106405347334) (lf 69826438291535) (lf 9731907717)) (node (lf 17593863929864) (lf 13893165199) (lf 17114816699) (lf 17593863929864)) (node (lf 4094042157) (lf 16846135515) (lf 3326247) (lf 4094042157)) (node (lf 104465551376534) (lf 55531914428452) (lf 1835104) (lf 104465551376534))) (node (node (lf 7674638256168252833928) (lf 43985364631620) (lf 1974385) (lf 7674638256168252833928)) (node (lf 999903581216882830) (lf 101553901283135817486237712) (lf 69827176546398) (lf 999903581216882830)) (node (lf 7449468967) (lf 1826911) (lf 3195211) (lf 7449468967)) (node (lf 4094074925) (lf 1071984270166999238) (lf 125357748158536) (lf 4094074925))))) (node (node (node (node (lf 141838207991812) (lf 139100905971885) (lf 132506789404901) (lf 123159664394326)) (node (lf 3025491222364862709779) (lf 1044949476249747652) (lf 62129789829200) (lf 3025491222364862709779)) (node (lf 6509830161) (lf 123709085573265) (lf 1153061709118554302) (lf 6509830161)) (node (lf 12819226791) (lf 69825498701903) (lf 3178833) (lf 12819226791))) (node (node (lf 13221798021) (lf 4161241136) (lf 68727060930661) (lf 138553901154406)) (node (lf 810731505810817156) (lf 7315529805) (lf 1007699) (lf 810731505810817156)) (node (lf 1026919682631049348) (lf 1794259) (lf 1157564759124345056) (lf 1026919682631049348)) (node (lf 3959857203) (lf 17114587355) (lf 3211631) (lf 3959857203))) (node (node (lf 40133852209159) (lf 13758931077) (lf 132507057627309) (lf 40133852209159)) (node (lf 14429642899) (lf 7449731143) (lf 16712007864) (lf 14429642899)) (node (lf 1044936279761125512) (lf 47834259308566) (lf 3211543) (lf 1044936279761125512)) (node (lf 101716973625493) (lf 9445746397716005126304) (lf 98966247473176) (lf 101716973625493))) (node (node (lf 13490069641) (lf 127008023060679) (lf 140203907735783) (lf 13490069641)) (node (lf 828750302635278472) (lf 62127843434569) (lf 68727664771132) (lf 828750302635278472)) (node (lf 12685025453) (lf 68725987057755) (lf 3309867) (lf 12685025453)) (node (lf 12416622745) (lf 1044961022799544484) (lf 2064508) (lf 12416622745)))) (node (node (node (lf 1089541) (lf 8523341871) (lf 16175145191) (lf 139652339056726)) (node (lf 14161191059) (lf 1044949476249747592) (lf 132507192107217) (lf 14161191059)) (node (lf 123705863905425) (lf 132506252353741) (lf 141304359002361) (lf 123705863905425)) (node (lf 1450033) (lf 12913288357932669026382) (lf 3277139) (lf 1450033))) (node (node (lf 2617434119) (lf 4026925088) (lf 68727060930605) (lf 139654889193596)) (node (lf 1252013892092182534) (lf 14027432133) (lf 679987) (lf 1252013892092182534)) (node (lf 1433767) (lf 14765670596) (lf 3187075) (lf 1433767)) (node (lf 12148170899) (lf 17114587343) (lf 3252619) (lf 12148170899))) (node (node (lf 9740205138888510980100) (lf 47834058006599) (lf 1135037413527748780) (lf 9740205138888510980100)) (node (lf 1253401) (lf 4058707078566841466894) (lf 8389615675) (lf 1253401)) (node (lf 483373) (lf 118211594469526) (lf 3178789) (lf 483373)) (node (lf 846777897163456660) (lf 15504023779) (lf 126454038577176) (lf 846777897163456660))) (node (node (lf 11745239183) (lf 127008023044231) (lf 140203907735727) (lf 11745239183)) (node (lf 14698373275) (lf 62127843418185) (lf 1153060609606779068) (lf 14698373275)) (node (lf 15906218149) (lf 15101305051) (lf 3350935) (lf 15906218149)) (node (lf 12819341499) (lf 61029808365639) (lf 125356405981236) (lf 12819341499)))) (node (node (node (lf 2483200005) (lf 17114325179) (lf 16175145189) (lf 136354475212896)) (node (lf 29138736029701) (lf 745551) (lf 132507057660081) (lf 29138736029701)) (node (lf 1315106069726666756) (lf 132505178546321) (lf 141304358969569) (lf 1315106069726666756)) (node (lf 7583703057) (lf 123710025162959) (lf 3277149) (lf 7583703057))) (node (node (lf 10134560903) (lf 1459208065542299652) (lf 13429734148748914294828) (lf 10134560903)) (node (lf 118207768879251) (lf 15906480325) (lf 2056371) (lf 118207768879251)) (node (lf 1892519) (lf 14765555860) (lf 3260675) (lf 1892519)) (node (lf 33538661834789) (lf 53332622934096) (lf 1179664) (lf 33538661834789))) (node (node (lf 110511187370119) (lf 56629748359175) (lf 62129856897071) (lf 110511187370119)) (node (lf 17593863946260) (lf 14027448463) (lf 16980599003) (lf 17593863946260)) (node (lf 12483674284) (lf 8255152219) (lf 3211559) (lf 12483674284)) (node (lf 104465954128022) (lf 59930162274341) (lf 1474612) (lf 104465954128022))) (node (node (lf 6493974569610265067656) (lf 1646665) (lf 1080995317645164718) (lf 6493974569610265067656)) (node (lf 855771900466610318) (lf 62127843385361) (lf 69827243663423) (lf 855771900466610318)) (node (lf 4228259887) (lf 16980386013) (lf 3293511) (lf 4228259887)) (node (lf 4094124085) (lf 60480052543526) (lf 139650057355316) (lf 4094124085)))) (node (node (node (lf 13221568645) (lf 17114325167) (lf 16712081641) (lf 131956697071716)) (node (lf 12147925139) (lf 1794255) (lf 9445818464107209818288) (lf 12147925139)) (node (lf 12148056197) (lf 6107619411) (lf 141304224686305) (lf 12148056197)) (node (lf 11879686289) (lf 15101321423) (lf 3318163) (lf 11879686289))) (node (node (lf 13355901063) (lf 15369576645) (lf 132507057823949) (lf 13355901063)) (node (lf 10268893319) (lf 5436465223) (lf 137454121795762) (lf 10268893319)) (node (lf 11208532105) (lf 47834326425623) (lf 3350935) (lf 11208532105)) (node (lf 32988906012708) (lf 141302345474209) (lf 125353990062096) (lf 32988906012708))) (node (node (lf 10268778629) (lf 12027736550504854511622) (lf 69826438291503) (lf 10268778629)) (node (lf 101715631349909) (lf 16040845519) (lf 2072701) (lf 101715631349909)) (node (lf 7315267629) (lf 14832853147) (lf 3162411) (lf 7315267629)) (node (lf 1515701) (lf 59380406452260) (lf 1867876) (lf 1515701))) (node (node (lf 1204243) (lf 40136872591368) (lf 62129856946257) (lf 1204243)) (node (lf 1318945) (lf 101553901350691461298487312) (lf 69827176546366) (lf 1318945)) (node (lf 7449600047) (lf 53332690034775) (lf 3244363) (lf 7449600047)) (node (lf 8389107765) (lf 1071984270166999206) (lf 126457259802696) (lf 8389107765))))) (node (node (node (node (lf 1106053) (lf 103916332548268) (lf 128108608659657) (lf 125358687682646)) (node (lf 10134659219) (lf 936859236700815496) (lf 62129789829168) (lf 10134659219)) (node (lf 10805780625) (lf 132505178595473) (lf 1153061709118423230) (lf 10805780625)) (node (lf 16040452263) (lf 69825364451415) (lf 3211601) (lf 16040452263))) (node (node (lf 1543577607) (lf 4161241120) (lf 62129722662989) (lf 139653412798566)) (node (lf 1237015) (lf 6241755205) (lf 1007667) (lf 1237015)) (node (lf 1368103) (lf 1728659) (lf 1157564758855909600) (lf 1368103)) (node (lf 3557187603) (lf 140202699579599) (lf 3244399) (lf 3557187603))) (node (node (lf 13745036271621) (lf 15369543813) (lf 139104127590605) (lf 13745036271621)) (node (lf 1237127) (lf 5302181903) (lf 2056315) (lf 1237127)) (node (lf 1044936280432230536) (lf 51682885550102) (lf 3277079) (lf 1044936280432230536)) (node (lf 846777897163571364) (lf 1153045214564843680) (lf 109961363914776) (lf 846777897163571364))) (node (node (lf 13490135177) (lf 118210990497927) (lf 132507192058063) (lf 13490135177)) (node (lf 828750302635262088) (lf 62128917192783) (lf 68726725247036) (lf 828750302635262088)) (node (lf 15906250925) (lf 68725987057741) (lf 3326251) (lf 15906250925)) (node (lf 16711622809) (lf 1062975421309026468) (lf 2080894) (lf 16711622809)))) (node (node (node (lf 1409359877) (lf 1432213954964701230) (lf 16712016103) (lf 125359358771296)) (node (lf 7748434236364146507923) (lf 1044949476249731208) (lf 141303419363561) (lf 7748434236364146507923)) (node (lf 1351717) (lf 123709085556881) (lf 141304359002353) (lf 1351717)) (node (lf 7583703087) (lf 123710025195735) (lf 3178845) (lf 7583703087))) (node (node (lf 4764917767) (lf 1613893) (lf 62129722466349) (lf 4764917767)) (node (lf 1252047976952643590) (lf 14832771277) (lf 67076786634802) (lf 1252047976952643590)) (node (lf 11745419399) (lf 14765670548) (lf 3195139) (lf 11745419399)) (node (lf 1532083) (lf 1843297) (lf 3187075) (lf 1532083))) (node (node (lf 84122371432583) (lf 56630151028807) (lf 1957999) (lf 84122371432583)) (node (lf 18143619768341) (lf 14027448519) (lf 8523833435) (lf 18143619768341)) (node (lf 163831125229612) (lf 1794139) (lf 3227941) (lf 163831125229612)) (node (lf 12819308723) (lf 15436906723) (lf 131951596797976) (lf 12819308723))) (node (node (lf 13892722831) (lf 963883583378350214) (lf 132507191861423) (lf 13892722831)) (node (lf 119859250946194) (lf 62128917192781) (lf 1139548160517701820) (lf 119859250946194)) (node (lf 15906349229) (lf 139103322218715) (lf 3227973) (lf 15906349229)) (node (lf 12685107355) (lf 56631493189671) (lf 126455917625396) (lf 12685107355)))) (node (node (node (lf 4630683653) (lf 1564847) (lf 16712016101) (lf 138553498501216)) (node (lf 1243006692703223812) (lf 181425459019852) (lf 9445818464107210014928) (lf 1243006692703223812)) (node (lf 12148121765) (lf 132506252353681) (lf 141304358904033) (lf 12148121765)) (node (lf 11216124826914795126800) (lf 140202833862871) (lf 3293533) (lf 11216124826914795126800))) (node (node (lf 11208302727) (lf 1459221259950268420) (lf 13429788193594314162220) (lf 11208302727)) (node (lf 10268893319) (lf 15906611405) (lf 1859795) (lf 10268893319)) (node (lf 15503515783) (lf 1761367) (lf 3293443) (lf 15503515783)) (node (lf 33538661834773) (lf 53332622934048) (lf 98965710602256) (lf 33538661834773))) (node (node (lf 13490004103) (lf 56630687948871) (lf 69826572574799) (lf 13490004103)) (node (lf 13745371906056) (lf 14966972615) (lf 16980598971) (lf 13745371906056)) (node (lf 1417261) (lf 6376087635) (lf 3227943) (lf 1417261)) (node (lf 101167016493206) (lf 59380406698052) (lf 1638472) (lf 101167016493206))) (node (node (lf 7674566190327676371080) (lf 44535120453701) (lf 1144046262788145326) (lf 7674566190327676371080)) (node (lf 999887088542466190) (lf 62128917192721) (lf 69827243532351) (lf 999887088542466190)) (node (lf 7449485359) (lf 16980353229) (lf 3342663) (lf 7449485359)) (node (lf 8389107771) (lf 56631426072614) (lf 117661166649416) (lf 8389107771)))) (node (node (node (lf 11074117765) (lf 4228358193) (lf 16175145161) (lf 138553766936676)) (node (lf 10268876933) (lf 14631420108) (lf 9445818464106941382832) (lf 10268876933)) (node (lf 15369412773) (lf 5839151123) (lf 141303956250849) (lf 15369412773)) (node (lf 16174686381) (lf 17114603743) (lf 3178861) (lf 16174686381))) (node (node (lf 13356032135) (lf 13490495621) (lf 132507057823917) (lf 13356032135)) (node (lf 118207768879239) (lf 6376005711) (lf 2039929) (lf 118207768879239)) (node (lf 12416491657) (lf 52232641372183) (lf 3178761) (lf 12416491657)) (node (lf 32988906012692) (lf 1153045214564942032) (lf 126453501706256) (lf 32988906012692))) (node (node (lf 110511187370117) (lf 118211393167559) (lf 13503521126143398363182) (lf 110511187370117)) (node (lf 6789122479188201341064) (lf 16040714383) (lf 68727732019293) (lf 6789122479188201341064)) (node (lf 7315234853) (lf 16846151899) (lf 3195179) (lf 7315234853)) (node (lf 1515673) (lf 130307766132933) (lf 1884262) (lf 1515673))) (node (node (lf 1543675923) (lf 43985364631560) (lf 62129856946225) (lf 1543675923)) (node (lf 2214797329) (lf 123709085573321) (lf 69827176415294) (lf 2214797329)) (node (lf 4058562945784431820814) (lf 69825498701915) (lf 3260747) (lf 4058562945784431820814)) (node (lf 8389107757) (lf 1044962122311188646) (lf 131954818023496) (lf 8389107757))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd02317c2510681 0x752318c2570702 0x132427f46338352 0x18de25284fe8c6b) (w 0xd1a31cc3a70691 0x12e41fe463b84a2 0x18fe22884fc8c7b 0x922320c4b30a05)) (q (w 0xcb4197843b0046 0x190e19284d509d2 0xd0a322c04b01b1 0x12cc1974647895a) (w 0x13a2325c4e90c93 0x2ec1a5464d89a6 0x2c405b800a8c9f 0x28c11f83308163))) (q (q (w 0x6c40d780ee8ca3 0x19561e583f28ca7 0x15ea32bc0a1065d 0x134c27646598b62) (w 0x197610e81548cb7 0x75232fc21b03b1 0x10641f046618436 0x199609a83fe8cc7)) (q (w 0xd2a333c2650699 0x129427d46698732 0xcb2336c3410cd7 0x134c275466f8472) (w 0x19ce288865a8ce3 0x175233ac5450159 0x8e419a46778142 0x19ee18883c88cf3)))) (q (q (q (w 0x152233ec4210989 0x16742c045398a72 0x15260a782970aca 0x19b233fc09d0015) (w 0x2a163c2c70596 0x14f42b342cb84ce 0xc8c1974567829e 0x1a0e31b83408d03)) (q (w 0xf6a342c13303b1 0xeac32746878956 0x1a260d8800a8c9f 0x552345c12d03b1) (w 0x133c27f42138426 0x1a3e25d81d68d1b 0x14022b2c565029d 0x4dc0a3469188a2))) (q (q (w 0x1a240eb46938822 0x1282344c13504d2 0xd0a34ac443033e 0x28c33f46978c6e) (w 0x1a6e21284e68d33 0x139234ec3230695 0x8f41f2469f8992 0x1a8e25384e48d43)) (q (w 0xee2352c3830681 0x19642d246a785e2 0x834354c45f052e 0x1ab626985028d57) (w 0x142b085ad0a61 0x80c10281548d5f 0x1ac6125827a8407 0x3ea359c1fd09c5))))) (q (q (q (q (w 0x128c1ec40ef81de 0x1ad60d481ca81f7 0x14ea35bc44707c1 0x5a40aa453b8a7a) (w 0x18cc0e581c90422 0x6bc25e453d8352 0x1aee0d781548d73 0xa7a35ec2f10775)) (q (w 0x127c24c82cf088a 0x127c0b38496888b 0x1b060fe82268d7f 0x113624b86bf0899) (w 0x55235fc1030d81 0x7f411646c189b6 0x1b1621684e28d87 0x12363c18d0459))) (q (q (w 0x17fa298c5330a62 0x16aa299c5fb084a 0x29c06a46c98ace 0x4e435d81d48d97) (w 0x1b3e0d481c68d9b 0x53a098c13102a9 0x15840a746af8d5e 0x1b4625183d68ac3)) (q (w 0xa5a369c0fd01b5 0x40c1dc457d8afa 0x1b5e22483e28dab 0x1236cc4a709fd) (w 0xd1a295c52d0a56 0x134c282452d814e 0x117c10586c88db7 0x1b2627d84ff02fa)))) (q (q (q (w 0xeda36ec09501b5 0x91c1f246df8206 0x1b1e363849a8dc3 0x8b2371c21b0a15) (w 0x1a8c0df46e5832a 0x1b9e0d181be8d47 0x14b22a5c5af0a95 0xe0c1db452d8496)) (q (w 0xc9c0d884bc8dd3 0x85610a850a8dd7 0x1e2376c1e30989 0x80427146ef80c6) (w 0x19642cd46f1885a 0x136c10a4659852e 0x136e0d086ee842b 0xcc2377c3990781))) (q (q (w 0x3f411346f38646 0x78c05c81d48deb 0x1be625483f28def 0x1b403c46fb868a) (w 0x1bf622884fa80f3 0xe3e194838f0691 0xfd237fc3230699 0xb6423b47018796)) (q (w 0x116c22e85488e07 0x1c1e25483f68e0b 0x13ea384c3cd07f9 0x1094271470b8992) (w 0x1c3e12584028e1b 0x1c46072801b01c1 0xf6a389c37509e1 0xe41ff4715845e)))))) (q (q (q (q (q (w 0x1c66228870a8e2f 0x1238dc4b9038d 0x1324270453b8a76 0x84e10c82128e3b) (w 0x6a4319818503ad 0x18ce2288486830b 0x94438fc3cb07ed 0x6160c2853c8e43)) (q (w 0xf0a29ec375065d 0x132427e472386f6 0x141c23686c08e4b 0x85432ec65d0a12) (w 0x15c349472788ca 0x1ca60f0867c8d27 0x12163c389058d 0x14bc00245378a6e))) (q (q (w 0x1629a80048a5f 0x53a29ac55d029d 0x158c0a7455d8abe 0x157e2bc8296829f) (w 0xa5a2b1c57b052d 0x160414b45798afe 0xa5e2c182968af7 0x14d2190c58d0641)) (q (w 0x16bc2af45358b5e 0x15fe2d885908abf 0x1572297c5b10a5d 0x16c42b1455d8b62) (w 0x153e2d6854e8ac7 0x15ba2abc5ad0aad 0x16a42c4456f8b5a 0x162d480048b03)))) (q (q (q (w 0x15e20a7c5a9029d 0x16742b845798b52 0x15d62ce85748ae3 0x165a2c1c59d0b15) (w 0x167429b45898b3a 0x15ee2ce857a8a6f 0x156a2a9c56d0aa5 0x15b42a1455b8ada)) (q (w 0x15b636681d88a87 0x70214dc29b0c85 0x8fc005458b8956 0xdd41978335064e) (w 0x69c0d286ae8b1b 0x104c11e828e8b23 0x67c10345978622 0x13c427484a109ae))) (q (q (w 0x13b22cec4150876 0x16b622585a982de 0xcbc19a82b50966 0x4922d7c3750c96) (w 0x1044349814502c6 0x84c0ea4163826e 0x57415485488b63 0x17ba321c3d907b6)) (q (w 0x14c2349c5e904a2 0xd0c1a3831f04a6 0x1cae0ca822a8d9b 0x2a396c11d0395) (w 0x1a3e347872f8266 0xad42d6c5ad09d1 0x8bc1994731865a 0x100c22784fc8e67))))) (q (q (q (q (w 0x1af239ac4b1098e 0x134c28347378206 0x1a361bf868c8e73 0xbbe17382ef052d) (w 0x12ba39dc427052d 0x13e41dc473d89ea 0x2bc00285468e7f 0x15ec2d08438800b)) (q (w 0x1d0626b84ec815f 0xc8c1d580c90695 0xa1e13182868e87 0xfca337c3770cdd) (w 0x12123a2c3cb08a2 0x1324386474788a2 0x1d2e26684e48e93 0x1d360ba817709f9))) (q (q (w 0x1d3e2af859f086d 0xd222c2c55f0b09 0x57421b475184ca 0x1d5610d87388ea7) (w 0x1d2a3abc15b09cd 0x1b44270475983ee 0x12ba3adc4310542 0xbc1fb43d387a6)) (q (w 0x5dc0b987008ebb 0x1d861e583d88ebf 0x1d8e16182c907e5 0xf6a3aec02d0eb9) (w 0xa8411a4765802e 0x1d9e1e583d6846b 0xa4e14a829305f5 0xbee15382ab07b9)))) (q (q (q (w 0x1da62bc859506d5 0x168a3b5c0c903b5 0x1d4e3a9876d8ace 0x1dbe10584d109fd) (w 0x1d723b8c2ab07ad 0x7cc11347738796 0xee416084fa8eeb 0x82c1134777870a)) (q (w 0xf4e26f83d28ef3 0x2a26fc6d109c5 0x5743ab4025804a 0x142c23285288eaf) (w 0x82427f45298a0e 0x134626884fc8ef7 0x1df619882b306f1 0x10d232dc50f0cb5))) (q (q (w 0x1de22d0c57b0b42 0x834115477983ee 0x11a409c83fc8eff 0x83e2b5820e8f03) (w 0xa7a2b5c23304f9 0xc8c3a8478386ee 0x1e1622784fa8ea3 0xa7a3c3c29d06f1)) (q (w 0x1e2619783310566 0x1e2e28184b107f5 0x1e361c2837f0af5 0xdfe1c2837f0af9) (w 0x9f23c7c2e30771 0xb6428547918496 0x1e5612f829e8f27 0x11323cbc09d0661))))))) (q (q (q (q (q (q (w 0xddc326444d88d6 0xb4c23b47998882 0x9ec16183b88f37 0x11406c479d85c6) (w 0x8c421883d68f3f 0x1e8615a82488863 0x50a3b1c7630771 0xaf41f947a38086)) (q (w 0x1d8e3b187a58582 0x11823d3c1a3095d 0x64411647a98b4a 0x1eae09681d28323) (w 0x13923d6c3a10691 0xb6413847af894a 0x1ece28a84c28f63 0x13a23dac2d704e5))) (q (q (w 0xdd419a47b78a3a 0x1eee21d84e88f73 0x19a23dec42509bd 0xdc38b40bb8176) (w 0x19a60fe87bc806f 0x2a34dc1fd0d35 0xb5c138471780aa 0xcac3dec34d0696)) (q (w 0x41c05b80e48657 0x93c1f9404f809e 0xd407340b788a6 0x1c1c317424f81c2) (w 0x29c0ec81270e0f 0x94431a863b0412 0x1f061e683e28f7f 0x1f0e05480ab0a75)))) (q (q (q (w 0x934163c2c70599 0xc8c19642cd88ae 0x7e00f807488af 0xeda03ac23d0659) (w 0x1af23e2c36506fa 0x1d5c11646bd86ce 0xf3425e475783fe 0xcb4011832e8f8f)) (q (w 0x1f2608180d48047 0x3e2236c46d0a11 0xc5c1e247cb8316 0x9841fd43178a3a) (w 0x140e232850287f7 0x9f2327c3230c9d 0x8f419847cd8086 0x1f4611e83e88f9f))) (q (q (w 0x1f4e1a582d70699 0x37e083806301bd 0x1f5619782b30661 0x6f23bec77d065d) (w 0xc8c05d47d783fa 0x1f6619183488177 0x1f6e1a4803d0695 0xe741df47dd8646)) (q (w 0x1ee41ef84c08fbf 0xc8c33743df8c96 0x1f86134828a8c97 0xcd23f1c4b30fb5) (w 0xc8c33347e5847a 0x1f9e19387ce8ccf 0xd823f4c3cd07c9 0x1b123f5c39109b2))))) (q (q (q (q (w 0xbd424446c583fe 0xca43ed42f5832a 0x104c11e82848fdb 0x126212fc25f0602) (w 0x9c41a447ef88de 0x1fce11e84568fe3 0x38a3fac3290695 0x30434e47f7813e)) (q (w 0x1fee25b83e08ff3 0x1f9a3fec1350289 0x86c0ed47ff8136 0x10ec28784e89003) (w 0x5ec230480389a6 0x201e28684c2900b 0x1932404c3750659 0x75a405c3750a22))) (q (q (w 0x424070480d826a 0x204625c81d6901f 0x72a373c6e703a9 0x39204cc11f0132) (w 0x7740e4481380ce 0x77408f86b4902b 0xa64181844c8d6b 0x60c23b444d8a2e)) (q (w 0x47c0d581c6902f 0xaac1a88296838f 0x206e23284009033 0xfcc1fb817b0251) (w 0x207e1e68664903b 0xbb427082a704f5 0xc2414f48218856 0x7b40aa430985fe)))) (q (q (q (w 0x208e27684e902de 0x6fa412c0b903b1 0xca43d645918b22 0x1eb610084e48653) (w 0x16c08c819d0285 0x207e204881e80b7 0x11d2413c15f09cd 0x6f20c5c18b05be)) (q (w 0x96a16fc201104e 0x28c3964827857a 0x1c5638a83328e5b 0x20a60ee81a90e59) (w 0xd0a384c1390e11 0xc4c147466b8cd6 0x20b619187ce9057 0x13ba417c4650db5))) (q (q (w 0xd8c418c42303e6 0x4141dd848b045a 0x9ea17bc19505ee 0x15e419048338552) (w 0xff416c826e8643 0x78426248358cca 0xc9c075808e906f 0x1e60cc8078811f)) (q (w 0xdaa075c2d10791 0xe0c36f42d18546 0xaf425286a486d7 0x40c11646df8eee) (w 0x110418684a09073 0x14f6191853c9077 0x262417c50f105d 0xdc414d409983ca)))))) (q (q (q (q (q (w 0xcae004832a8537 0x1e1a0b1c00702c5 0xe2416647878532 0x2660d68098859b) (w 0x1d6a0b1c05702c5 0xb9416641ad8546 0x1d6e08981c0859b 0x13c241ec5110d59)) (q (w 0x2a41a2483f856a 0xfca420c251063e 0x21161e5884384a2 0x1e6a399c31b0e65) (w 0x81427841838306 0xc441df48478886 0x212e01481289093 0x213605f80b50015))) (q (q (w 0xe362b1859b0719 0xf5a2cdc2510689 0x213e2548231084e 0x1c32428c3830c75) (w 0x1d1a07dc42501f6 0x57c21b4747884a 0xf0a21bc3db07ae 0x5ec24440eb81d6)) (q (w 0x6a440a43c382e6 0xaa42148548902b 0x13ea429c3db07b2 0x96a42ac4cf070e) (w 0xe242a448578aee 0xc1414f4859870e 0x14443aa430f861e 0x217625b833290b7)))) (q (q (q (w 0x217e1dc82a3076d 0x1652430c417106d 0x4a22cac2d10af2 0x1fc3ae85370ab2) (w 0x2196207883690c7 0xf3409a840907f9 0x134295853e90cf 0x45429b8550809b)) (q (w 0x15842ab81288a7f 0x21ae1c4850090d3 0x9ea436c53b052d 0x20fa437c2e3049a) (w 0x12d427442b38566 0x157c2c78368907f 0x6fc00a853e8abf 0x9341a0453f837a))) (q (q (w 0x14bc33a458f8712 0x5440a982068ceb 0x53e0a7820e82a7 0x1b3a107c1110379) (w 0xdf42be487183ba 0x4b435d48738702 0x16c60ec85b10d77 0xcd243ac2130a15)) (q (w 0x18fa43bc23f013e 0xe413748798992 0x1f7419187f090f7 0x21fe125874490fb) (w 0x215a080c1010775 0x14b40ed48578a76 0x38a440c4030a5b 0x392441c0b50136))))) (q (q (q (q (w 0xdec37148858182 0x20261918808910f 0x22261ba83230045 0x21a4107c1fb041d) (w 0x20960ef88249117 0x18ba446c1fd0449 0xe0c36a488f8c6e 0x2246081822a8dab)) (q (w 0x138a383c2510e0d 0x14dc2ac48938992 0x70a44bc81d112b 0x9443a24899821e) (w 0x18bc25488429137 0x227e256862e913b 0x152236ac2f10da9 0x1efa450c429084e))) (q (q (w 0x2543ad47bf8706 0x22960d281bc9147 0x229e1c2845b09f5 0x94418e83870681) (w 0x22ae0d380049153 0xeea17ec58505f9 0x16161758281054e 0xbac11887710775)) (q (w 0x11429785688ee3 0x1342456c1970092 0xd9417748af8416 0x138a458c3b70772) (w 0x10e2459c4cd03f2 0xe6434e4439854a 0x9ba45bc0c9116b 0xa8c24248b9807a)))) (q (q (q (w 0x1592270c42b09c2 0xfd245dc20d0416 0x114437e88bd8946 0x5e40be83f4917f) (w 0x230e01d80f69183 0x216a462c0ff0e55 0x9641a2485b873e 0x1c2a463c7c30a76)) (q (w 0x86c41742c5858a 0x232e21984e29193 0x17d2266c4cd09c5 0x17ce2f985eb10b6) (w 0x23360fd81110385 0xa7a0ffc1ff1195 0x7dc26648cb8722 0x1336035804083ef))) (q (q (w 0x1d52452c1f91149 0x12c41f048cf8a1e 0x20f6239883c91a3 0x234e1e6840507c1) (w 0x1214245817708c5 0x235603f867488c7 0xa0246bc0c703b1 0x92c1a248d98902)) (q (w 0x46c21f83e891b7 0x86c2d848dd882a 0x141a46fc0b90b63 0x2e410d8661096a) (w 0x80c10e846c91c3 0x238e3ae881c88db 0x6f2472c1fd09cd 0x10243f448e7894e)))))))) (q (q (q (q (q (q (q (w 0x7d40fd85648fd3 0x23ae061800a91d3 0x176a476c8e709c9 0x41c2da48ef8212) (w 0x23ce0fd854891e3 0x3f4086872b0b69 0x143c236865a821b 0x1cae10987aa88db)) (q (w 0x552342c0bd0d09 0x3ba3d5c19b033e 0x3be0c58475053a 0x55247ac11f10e1) (w 0x207247bc2170422 0x207c31348f98796 0x23e62aa88f891f7 0x1c609780710081))) (q (q (w 0xa7a097c16909e1 0x127a47ec3a5075a 0x199247fc311083e 0x1044480c80d0972) (w 0x241620886649207 0x50246bc13311ad 0x31c00549078086 0x24142ef49098186)) (q (w 0x23ac34549058bae 0x116427e490b91ae 0xd14013827c921b 0x23dc412490f84a6) (w 0x21c408b88f69223 0x1c0c43348718406 0x12342004913903e 0x245e0af81bc922b)))) (q (q (q (w 0x22ec27e847f0449 0x13240fe84e30de2 0x147418183c49233 0x24763a682249237) (w 0x1f2a48fc459090d 0x19941fe8703042e 0x240620689008f97 0x1eec20a843b11a1)) (q (w 0x1a26344890291a3 0x15f2481c0530015 0x9ea490c1290aae 0x2e440742a38546) (w 0x248e43d8146901f 0xff2492c11b0dad 0xe9414f446988d2 0x24a628e87ba924f))) (q (q (w 0x24ae21d841507c5 0x71c38d86d702a9 0x5140a481810406 0x60602e8902828b) (w 0x5520a2c11f0289 0x7240e681ab022e 0x49600381248357 0x1ac20e3c03d1185)) (q (w 0x6040a241c985c2 0xfa204cc099082a 0x248a0a2c43d0476 0x6bc31e82d90f56) (w 0x73609a880d1202 0x247a358c20d1239 0xb3c139471b831e 0x1002461c28b051e))))) (q (q (q (q (w 0x11c41374901889e 0x3e40c5850a923b 0x247e129886c8317 0x1312491c02907ed) (w 0x1db421a492d882e 0x1b9607f86e4886b 0x244c3b6c21703b5 0x86c37b492f826a)) (q (w 0x24c62ab88728def 0x24ce12c825710d9 0x502480c24b1201 0x18c488811b033a) (w 0x3a42a5854c8283 0x7040fd811481d3 0x14dc45d454b837e 0x24d613784029223))) (q (q (w 0x876239821d0db5 0x552023c0470db9 0x76c25c81af08d2 0xc3414f446991ee) (w 0x167426a8303126f 0x88c245459d9252 0x130e0f084c29273 0x24ee05582590df5)) (q (w 0x1ce249ec19310d1 0xb76269850505ba 0xf920c3c18703b1 0xff2091c2410246) (w 0x984200424188e6 0x3d41c9865284c3 0x128c37e40f581f2 0x554098824087cb)))) (q (q (q (w 0x141611d86b68483 0x1e04278844302a9 0x13c627684b109ae 0x59622181650931) (w 0x1f021fdc46707f5 0x11d436d4405880a 0xbfe17f87de88eb 0x39224cc8f70ad9)) (q (w 0xa94057456d8172 0x194e0d28548815f 0x11d235bc2b10b59 0x7b4103447585ba) (w 0x1b6e16e88ca83db 0x1db235bc6b709d1 0x4bc36b41398272 0x63c474412f8892))) (q (q (w 0x11ce23987088daf 0x62e10d80b90315 0x512342c1df0d09 0x147441d41458826) (w 0xfee20583fa8e13 0x237a205c15d0ea5 0x79404c475383be 0x5060ef81408133)) (q (w 0x208a0e6c40d0399 0xefa3b6c739107a 0x1c1a1b7c39306de 0x2bc24443bf824e) (w 0x3fc02580da815f 0x1f0609a87ca8f03 0x11da3e5c4b503b5 0x1c4146840105aa)))))) (q (q (q (q (q (w 0x10613481370082 0x207c0e682d91171 0x584243407190ce 0xa361cf846c826f) (w 0x178216ac1030b85 0xc141e2446d85e2 0x6ae10181aa860b 0x84c221816509d5)) (q (w 0x134c287882f08ca 0xdbe1b7829e82cb 0x2a275c4b903a9 0x824280426984d2) (w 0x100425c844f03b6 0xd0c12580a707fe 0x732352c3830d4a 0x77c27547df83be))) (q (q (w 0x1d040aa482f8172 0x12c427647418406 0x5340fa853e9077 0x13ec3bb86aa907b) (w 0x69c0e046ab8c6e 0x70c08985909173 0xd4c1a048cb919a 0x209e2ba857b104e)) (q (w 0xd4c46fc0ab0685 0xb9c1a9c57b104e 0x24fe28d84c0904f 0x91c37080210669) (w 0x134c2d4864c9283 0x86c238850a8b53 0xdac1db85e706f6 0x1b7c1dc450b853e)))) (q (q (q (w 0x89c36b822a8c9b 0x216c2f346d79176 0x83448646df8bb6 0xe7403780f89287) (w 0xf3420386a081f3 0x251e43285e2928b 0x50a3c1c3710f05 0x1b2c4004817902e)) (q (w 0x252e0c788ca9293 0xff433281390e05 0x4d4276883b096a 0x20d609a8834929b) (w 0x9a24a7c2ed0909 0x12ec0d886650046 0x1e6c1fe42698972 0x1ddc10688f28f37))) (q (q (w 0x129418e8637037e 0x1a943b7885f095a 0xdac2f348f38706 0x13c44a8c3630bb6) (w 0x6343d149539192 0x176a3d1c22d01b6 0x43c3d189558206 0x256609a89578386)) (q (w 0xb8434a86cb08d1 0x17d408183830772 0x232409a89590bd6 0x186234ac95303e6) (w 0x354081822109fa 0x1c0c0c487cb014e 0x131c1fe8665089e 0x4d44a884ed1076))))) (q (q (q (q (w 0x176c081850a92a7 0xadc1b183710a17 0x254c269867109da 0x255a4a9c13512ae) (w 0x254e09a895303e6 0xdac1b186cb1299 0x23f24a6c1030bea 0x19c43aa84ed056e)) (q (w 0x22ea15bc94d09a6 0x89c1a986718326 0x217c17882e7045a 0xfac1c1836b0772) (w 0x6bc4a443538206 0xa7c1bb85a902aa 0x1d5410e83ad074a 0xadc0f983530bea))) (q (q (w 0x254c2f585f10206 0x179a10ec695026a 0xade09a810311e6 0x176a1a9c8990f45) (w 0x1aaa15bc50f056e 0x217c35284a5063a 0x17ac2fa81030706 0xfac23d850f056e)) (q (w 0x1e0c27742b7826a 0x11c4087814302ce 0x6bc31e81c10482 0x134c09a81a30972) (w 0xd4a0b3c1351002 0x29c021816703e6 0x4d408180d501b6 0xdc427741678bb6)))) (q (q (q (w 0x2940a1816d0f12 0x10c2db805b033a 0x90423880db05ee 0x12ec0d781b10c7a) (w 0x17c426981350972 0x1b821d2c5eb0206 0xe92090c3cd0242 0x16dc0ce814302d2)) (q (w 0x90406d82f70086 0x1b2c40084b9035e 0x59c2f585f10206 0x12fc15b852709a6) (w 0x59e4a3821d026a 0x113c200863d0a59 0x129431b84fb0412 0x13c20b4c3830d4a))) (q (q (w 0x19940c4870306ea 0x13b441d87cb07fa 0x205a0c4c375026a 0x704332810f05b2) (w 0x4d40d184b90c7a 0x4c2c583da843b 0x178436b85370022 0x87449785dd0bce)) (q (w 0x7ec0c4851d0086 0x2a4055835303e6 0x4d406a80db014e 0x92c39183468483) (w 0x62441d80a70cca 0x12c4411418986ea 0x1c0c33d887a856f 0xadc1fe866505b2))))))) (q (q (q (q (q (q (w 0x824112818d0286 0xade09a81db0272 0xf1420084910305 0x10c1bd824b0286) (w 0x12b406b8647068a 0x60c05382b68307 0x6fc0e181a3021e 0xdd419b818903e6)) (q (w 0xaa442c4183826a 0x1b6448683db07b2 0x62625384ab036a 0x1c6c43588550e75) (w 0x1f0c298856108b2 0x23340fa81890eb6 0x89215bc0ab0152 0xade05582b71296))) (q (q (w 0x13bc03d84b10f35 0x4d40a1816d02d6 0xadc2ee407b833a 0x179c104816b8bc2) (w 0x5b609a81db125e 0x10c47b807b0b69 0x76c09c816d01ae 0x2a03dc13506ea)) (q (w 0x87401b883500c2 0x179a01bc4b90362 0x50c02180d702d6 0x70c112810f031a) (w 0x24bc03d820903e6 0xcdc01b813503b6 0xc3c15c807680f7 0x13bc07680f30896)))) (q (q (q (w 0x50a03bc4d703e2 0x5540cc806d003e 0x4842da805b00ee 0x30c06381350016) (w 0x23dc08c87fc803f 0x31c061800b03a2 0x16c1ba801e80b7 0x113c24485e0803f)) (q (w 0x215c13c818d0802 0x50c12582c30056 0x69c323810f068a 0x7cc0df81c3095a) (w 0x10c005800d003e 0x29c06380c301ae 0xdc09a83eb00f6 0x3fc0c1851d066e))) (q (q (w 0x175442d824101fa 0x7040d28188803f 0x7c0b340378386 0x9ec1188872803f) (w 0x2ac19f80490a62 0x1a9c06a80db0152 0x1dd202dc10305e2 0x92415985db0206)) (q (w 0x208c259832d0046 0x1de0ed81390412 0x12d425d8731107d 0x12fc4a8852700ee) (w 0xdc41bb850a80ef 0x1e84277407b86c6 0x7cc03d832d0046 0x20040d184bb037e))))) (q (q (q (q (w 0x35203bc07709a6 0x4d403b80a712aa 0x17a402d85ec80ef 0x16e03b85eb0be2) (w 0x1de3c088c50bfd 0x5fa03dc8e91195 0x1a403d818f08b2 0x14c42ac85410256)) (q (w 0x20c424540698a6e 0x92c13c82230e6a 0xc7c0d38345037e 0x44022806980d2) (w 0xadc01b80d501ae 0x17842ee85d7059a 0x23dc0ab80770bce 0x10341f581db0412))) (q (q (w 0x4d41ba84090822 0x241c06b403790b6 0x73c47b82b7033a 0x11dc49a40778412) (w 0x3e407a806d00d6 0x1e042da810b00ee 0x179c2f085dd0bae 0x43c25c8135066e)) (q (w 0x103401b81a30382 0xde42d84090822 0x1ae10682211195 0xb34024804500d2) (w 0xfac2f085dd0bae 0x179c06a80ff01ae 0x103442d8037014e 0x4d420483750822)))) (q (q (q (w 0x89c338822c806f 0x16c01b85d480d3 0x7c2048411081a 0x109c4a7401f928e) (w 0x15f201bc855052e 0xd0c366831d109e 0x1b600983da80b7 0x110433784b30f6d)) (q (w 0x14441cf876c80ef 0x52c47440ed89a6 0x14dc034c6d700d2 0x31c02b804081e7) (w 0x7c2e140418822 0x14602884cc803f 0x3d610981af03b5 0x74a07cc1a5037d))) (q (q (w 0x113c10484030972 0xd1c33586370496 0x1c3c1a0412b8686 0x4e62808637089e) (w 0x20aa076c37501d9 0x24043354167847a 0x70c0ac822c82d7 0x34c46c416d83f6)) (q (w 0xf740dd8227044a 0x5fe11787130846 0x89c39a80d30f21 0x8bc0bf81f3026a) (w 0x12cc263833309fa 0xf120bfc3750122 0x16b40f982b10dea 0xdd40bf84ed09d2)))))) (q (q (q (q (q (w 0x159c01b417f87a2 0x5fc10684f90416 0x83c2f0838906f6 0x50c43d8400806f) (w 0xf1448d8495091a 0x1eac384417f881a 0x13541fe8467053e 0x60e20684b109ae)) (q (w 0x11a42da80a70c89 0x5fc0c4c0fd0216 0x7cc0b781bd021e 0x4d40c184ed09d2) (w 0xdec19b8037081a 0x1c5201bc27506ea 0x6661ba80910966 0x89c10688530bc1))) (q (q (w 0x66435b83c501fa 0xdd41c4838706f6 0x494137419987a2 0xf1448a891b02fe) (w 0x13a40b78189081a 0x103409a818309da 0x6940db81b90332 0xdec19b80370956)) (q (w 0xde13a83d106ea 0xdc2d788490bad 0xdd41bd809107a2 0x4960a98912806f) (w 0x207c41a803d0f81 0x13b20bfc409079a 0xb6414f4125824a 0x4c412183ff07fa)))) (q (q (q (w 0x12cc26b84d50666 0x4bc0928409079a 0x13cc2ee83cd0812 0x16742ee412586ea) (w 0xdd400f8091024a 0xde2ed801f006e 0x12d426387851101 0x6bc440412f8962)) (q (w 0xad4103847710ba 0x16b40b781530532 0x13cc09784ed09d2 0x13fc26388228263) (w 0x4d40988209042e 0x131c3bd812e8263 0x2441e88130825f 0x113c336413186ea))) (q (q (w 0x5be40f88670496 0x7c04881310249 0x29c0b58346824b 0x4bc274844308d2) (w 0xdd4092840d026a 0xc5a01bc0370bb6 0x90c14f41258216 0x1a43538826825f)) (q (w 0x17841b583b910be 0x4c61f583830206 0x10340b4c13502d1 0xde01b813102d7) (w 0x1632098c103044d 0x33c07940418082 0x3ce04980950156 0x16e0b7805b0bb9))))) (q (q (q (q (w 0xa0413f8231123d 0xd14399827c82df 0xbb414b853b04a6 0x34c0bf85dd02de) (w 0x13cc048833701fa 0x175c2f08093012a 0x364022853682df 0xdec1c3816f00d2)) (q (w 0x175c16680f300b6 0x13cc04885e10082 0x149c1ba8093012a 0x10600f803709e6) (w 0x176a02dc2470015 0x10601b80410a3a 0x13cc1d7816b0a4d 0xde2ea80370082))) (q (q (w 0x1e7a020c2a104f9 0x5a42ed40f38156 0xdc207893f02d3 0x179c07685da806f) (w 0x9a440040ed806e 0x118a0b7c1350822 0x179a0bfc5a51032 0x14ec0bf4183806e)) (q (w 0x8bc18d890f0a5e 0x1a9c1c08335065e 0x24120bfc2f10e6e 0xccc42e831b11b6) (w 0x30c063800b047e 0x175c1f5816f014e 0x2441f5810302fe 0x30e2f08093012a)))) (q (q (q (w 0xa7c23883ad0dc5 0x134c061837106ee 0x3b400f80370306 0xdc46485e6803f) (w 0x113c371401f803e 0x7e00f85d4806f 0x170a061c1ef040d 0xc741a1401f803e)) (q (w 0x82408640c7870e 0x77c029868501ca 0x26c00585e1017a 0x14e00f85db013e) (w 0x7c2ed81df101d 0x27c005405380a6 0xa6c49b40ed8136 0xdd433d83c901d6))) (q (q (w 0x392075c1090a3a 0x77c0e6868900be 0x43600f80b9066e 0x4320b7c1351049) (w 0x14e029801f11de 0x8f420987fb0f9d 0xc94196410d8876 0x2e432f417f86e2)) (q (w 0x62625483408307 0x6662df82f30bf9 0x4ba0dbc41b0981 0x7363dd88d109aa) (w 0x140a0e7c84711ed 0xdd414641d18722 0x1eac3f7815483a7 0x10ec25884d7124a))))))))) (q (q (q (q (q (q (q (q (w 0x7bc32e41f1882a 0x19cc19283910fd6 0x1e6414f83750b52 0xe4c0618360843b) (w 0xc943db84ed0886 0x189a061c37509aa 0x1274206844f108a 0x1edc26b87ab0e12)) (q (w 0x30c14f8441061a 0xdd410e86210c06 0x74e0e985e68187 0x16a41cd81ed0a11) (w 0x179c1ba867308d6 0x12ec396824883db 0x195c05081e50f72 0xd5c36640a186ea))) (q (q (w 0x169c2b187c3118e 0x8c423085a50b56 0xf5c42086550466 0x174c31383cb04a2) (w 0x103414686210c06 0x11bc24e849f0846 0x11ec3a081710336 0x28442383030576)) (q (w 0xbfc14c837503da 0x110c10340a186ea 0xd843db84ed03de 0x5c61ba84d5064a) (w 0x2920cdc1f10399 0xdd41ef41cd810e 0x1dcc256888a83cb 0xeb43aa85e683db)))) (q (q (q (w 0x1d820f7c7830bce 0x8b4465840b0372 0x1bf4252862e8373 0x18cc21c848883e3) (w 0x1a1c107420788a2 0x87613b86c90222 0x14dc31780470525 0x7ec47486c90b06)) (q (w 0x1a3410684cf0206 0x11e18e83430152 0x88e22982570ca9 0x90627d817d08bd) (w 0xee2121c4a50c6e 0x238c1a3424988da 0x94e31782510952 0x2b2134c16b0c35))) (q (q (w 0xb418f85590a72 0x1c1c31782530c76 0x15542bf82d0851b 0xa6e3178253063a) (w 0x143c0f785a90ea5 0xd0215ac5e70567 0xc742678269043a 0xedc42f85950536)) (q (w 0x87623d864d0772 0xc742ab88a70af9 0x94e3178253094a 0x444255876511a9) (w 0x1b24017820f119a 0xc7426783430682 0x13fc3a786d0856f 0x2b403f806b119a))))) (q (q (q (q (w 0xd0c1a0802f04ee 0x151c1da85a50486 0xadc2bc87690ac6 0xc7c01386748487) (w 0x163c1a3827f0466 0x90c171824d10de 0x87423d825304d2 0x44425186c8843b)) (q (w 0x94413482fb07ae 0xed415582a704f6 0x33410e829105d6 0x5ac0cc421d88f6) (w 0xc741a180a701be 0x217c12986770b2a 0x9d432683b9076e 0x5ac2df419983be))) (q (q (w 0xa3405c81df01be 0x8740cc81050cee 0x5ae06684dd056a 0x160447481910525) (w 0x15142a385390aba 0x12bc1f686c88323 0x2b403f808102da 0xd04106802f0322)) (q (w 0x133c34688550686 0x3343b78769063a 0xedc1dc864d08f6 0x29c345408190be) (w 0x1a340d583430412 0x19dc3b485d5063a 0xedc42f808103be 0xad40b584dd0c9a)))) (q (q (q (w 0x2e440985d68103 0x64607e80ad83be 0x924040c16b0102 0x2c605880e282d7) (w 0x175c03381df01c5 0x1da418e8343014e 0x58c3b385de8333 0x120c33b85dd0366)) (q (w 0x824196822b045e 0x77c34280bd0d1e 0x27c04d800b0bae 0xee42f082e70332) (w 0x58e1db836310be 0x58a06fc0b901bd 0x20604084dd02d6 0x41406fc0df0b69))) (q (q (w 0x1a0c2f3416383be 0x14432f82090496 0x16d40998685017a 0x27c04d800b03be) (w 0x146040810502c6 0x136c03c806f08f1 0x18e24d810700c6 0x127a037c8030bcd)) (q (w 0xc1c23581a10a1e 0x1bc3c185b50bce 0x1c42f7406f882a 0x1f7c313407983be) (w 0x113c0fd86c68103 0x29c04088550d92 0x1da418e83550686 0xa6c1b180791006)))))) (q (q (q (q (q (w 0xedc42f82e105c6 0x9d419b84dd0772 0x11ec04c843b082a 0x5041df85de80f3) (w 0x10541d785b502d2 0x14403c810500de 0x27c04d872e80df 0x77c2da80df0282)) (q (w 0x1440378249020a 0x19c20c828e80df 0xb842eb8079847a 0x64403780510772) (w 0x684031405180de 0x158c0bd87a880c7 0x8da037c8450e42 0x4e13f827b0026))) (q (q (w 0x9fc3b889311095 0x211439083cb08aa 0x188a04cc2f104a2 0x20942278135108a) (w 0x2f630e821b0dc6 0x134c21380370909 0xdec26e876905e2 0xeec028837d0702)) (q (w 0x4d40c5403785e2 0x16f410d8107104a 0x233c05e82f7006e 0xde269805106f6) (w 0x20403783cb0ee1 0x2f613a833708f6 0x20940a884b51045 0xd8c09a8499101a)))) (q (q (q (w 0xbc404c83bb0c4e 0x2e405e862b0a4e 0x12fc01b862103be 0xdf41c08383075e) (w 0x15bc439403780a2 0x9ec15380998026 0xf9c375805a817b 0x46c2248685105e)) (q (w 0x16e26987530436 0x2f41dd40df806e 0xbcc03185c0817b 0x20412880bd05c2) (w 0x9d420a843b00e2 0xe0c05c81df07a2 0x94447d4063866e 0xbc431540718496))) (q (q (w 0x1c41e88063017a 0x14401b80df0706 0xdec1f5818a806f 0x177c10d816e80c7) (w 0x3f41c182b300c6 0x179c01b805109a6 0x141201bc0510706 0x23c40564063896e)) (q (w 0x134c46785e105ee 0x179c028837b006e 0x1da201bc0510706 0x14ea028c4850556) (w 0xeea038c0950126 0x1e9c0ed405180a2 0xa22040c12707de 0x1d82056c419047a))))) (q (q (q (q (w 0x120423e822d036a 0x8143958202817b 0x6aa06fc1a903ba 0x76434581330cfe) (w 0x23aa083c82903ba 0x20a40ee810711ae 0x58e01b85c2820f 0x5a6254833907e5)) (q (w 0x36418f80950099 0xd1c12c834301aa 0xd0c18e8768809b 0x249a0b5c85f076e) (w 0x4c4104873905ba 0x143c3cc865b03e6 0xba40b5416f82c6 0x16520b5c3b9009a))) (q (q (w 0x62e254831d0ec6 0xedc1b1816f0bc1 0xd0418e85948323 0x1c0405e84ae8333) (w 0x1942da40bd8796 0x175c05e85dd015a 0x86c2ca83550102 0xb8426e824b067a)) (q (w 0x29c17384d305ee 0x134173885f0332 0xee41db829b05ee 0x64426984dd02c6) (w 0x10ec24d404d8baa 0x6340dc85fb082a 0x113c1f6822d095e 0x1a3442a8047041a)))) (q (q (q (w 0x2ac17086030ede 0x5ac2ca8355067a 0x137412b83b910be 0x44c0364047876e) (w 0x8d421b406d8dba 0x1b429d85730b46 0x4f440840818796 0x2b41f483e1027e)) (q (w 0x107c2ee843b047a 0x20405382e1008e 0x5ac054824b0156 0xedc1dc885f0536) (w 0x11e2f084dd02c6 0x16541aa86fd0bcd 0x62c3188341008e 0xedc1dc885f09ba))) (q (q (w 0x7c2ef804d0baa 0x162c4714047806e 0x36c19f87c30022 0xe04028401181aa) (w 0x156c008404d86fa 0x25404988c68023 0xbbc02640118022 0x460b4801106fa)) (q (w 0xe0c28781ef02dd 0x179a026c5e1008e 0x13402380518706 0x113c2698886809b) (w 0x58c023804d0022 0x1754023805109ba 0x11e32981be8023 0xdc00f80110bbd))))))) (q (q (q (q (q (q (w 0x82434582028023 0x7e0ee81f30262 0x235a01bc4190d41 0x45c026c00b11ee) (w 0x7c40a86cf013a 0x58c0ee88291212 0x460b181030022 0xb3c14f80630cdd)) (q (w 0x19c03c817f0516 0xdd403b401f847a 0x161c46282f880a3 0x109c2bd85631176) (w 0x18e24384890852 0xa1203bc4ab1181 0x18ea040c28f0072 0x14ba05ec84509f2))) (q (q (w 0x4a42578555034e 0x248208bc8c109ee 0x4f624283c3084e 0x1bd20b1c0110bb5) (w 0xbfc1b7416b8412 0x2f20b7c0510622 0x62e1e5825111c6 0x41a0b8c51d02e1)) (q (w 0xdd40b74191839e 0x3ac2e1416f8a3a 0x26c48140eb82c6 0x203c0ccc71101ca) (w 0x4260ef81090172 0x37c0a941a182c6 0x19cc2d4821308ea 0xdd40d085d30a22)))) (q (q (q (w 0x171206fc0eb02c6 0x41c43488530222 0x686104820b041a 0x65411488310c65) (w 0xf0407e810b0b66 0x18fc34884c706f6 0x96409e82e10342 0x1d14111870110aa)) (q (w 0x4f622883cb06ea 0x21a445081930c65 0x88c380885504b2 0x83410584510e8a) (w 0x172c09e85ce832b 0x58c07580df0212 0x964253888a81bf 0x82c380865509f6))) (q (q (w 0x7b41a040eb841a 0x233209ec3f1068e 0x96408b8869012a 0x13e4380865502d2) (w 0x45e106820b0796 0x83c3b980a90d5d 0x1dbc36c869708ba 0x5a636c88a30a02)) (q (w 0x41e083821710e1 0x30c028831106dd 0x17cc28e80a10366 0x58c00884dd03a6) (w 0xc7c107891080a3 0x6e2050c3430c8e 0x33c1ed87610552 0x22ec474807b0222))))) (q (q (q (q (w 0x2a419e8537095e 0x4f41fb82590142 0x82c1e580eb09ea 0x254035407b841a) (w 0x45c03d800100da 0x1b623d806b8796 0x12c3c0886301b1 0xcec06a407b81fe)) (q (w 0x131c0da81bb095e 0x7cc0fa84ed0c86 0xf2c11582270ebe 0xc340b8829e8143) (w 0x28407e891b078a 0x5a41bd8389070e 0x1b40d9851d06ea 0x1dcc44a406d89ba))) (q (q (w 0x28642080bd0316 0x774414890b0e81 0x30e024856a817b 0x2f2050c2510142) (w 0x2840b785e9108e 0x2f61ba851d0412 0x1e0403d801704f9 0xdec09285b70096)) (q (w 0x2114447872108ba 0x6441e585e90d26 0x1b405e83750a3a 0x5e06f816300a2) (w 0x8ac227818d11fd 0x19ec1bd80fd0a02 0x1b405e80171092 0x1440b1851d06ea)))) (q (q (q (w 0xd1a00bc5dd01be 0x225a028c0ab04b2 0x1b7a036c2511082 0x654035407b8022) (w 0x18c3af886880d7 0x134412c84a7041e 0x1d1444d863f0e02 0xe241c385e108a2)) (q (w 0x4426e806b02d2 0x2c04e858c80d7 0x17fc0ee882911ae 0x2840ca86130be2) (w 0x24f2050c0110412 0x134412c80630ebe 0x1d1444d88550e02 0x2842f084510446))) (q (q (w 0x1ec2ee801100d6 0x24a200bc0df002e 0x7a031c3750336 0x16c30c406b8832) (w 0x16e00b80110b92 0x144422386db0a0d 0x112410984d31016 0x4242e940a19016)) (q (w 0x16e00b805b0142 0x114427e84a31085 0x940d7808e8143 0x24ac49283e102aa) (w 0x1a14417868b01da 0x960ef843b082a 0x46c11787cd0291 0x84447b87ab11ba)))))) (q (q (q (q (q (w 0x10540ef80b9004a 0x49c0a0402584a2 0x114417a83f90b76 0x17e412880250c26) (w 0x5c00885c900d6 0x1474031402580b6 0x1ae084802480c7 0x64c2b1842f0c65)) (q (w 0x23e09488690aaa 0xb3437d83f9005a 0x82c228885504a2 0x250405240bd841a) (w 0x1d43f284b7064e 0x18fa06fc3750832 0x171c42184a3017a 0x1ac2e7845101be))) (q (q (w 0x6cc00b802500c6 0x2f4050402580b6 0x1d425b803680b7 0x274102804c806f) (w 0x1ad441488f503ba 0x5c012806b0b8a 0x1360d2883c804b 0x81a035c13f051d)) (q (w 0x14d429f859f043e 0x245c319409d809a 0x18fc04e819303f6 0x23c1fa84ab0946) (w 0x3a204ec451009a 0x2140df854b03d6 0xe00181a70126 0x52c0c780af0e35)))) (q (q (q (w 0xc04ec09d010b 0x1bec33582570672 0x114442a893b07a2 0x215412b809c8007) (w 0x834047409d88a2 0xf9431f83890143 0x2741fc83f30946 0x215400180a9009a)) (q (w 0x1ec2f084511276 0x58c03183d109ba 0x17a2001c025002e 0x2b2026c7e50d6a) (w 0x2762f485b70626 0x27408f80370bad 0x354125804301fe 0xde04886fb01ae))) (q (q (w 0x21445f876f011d 0x114442a8257067e 0xe2410580a0810b 0xfcc25183e50c7e) (w 0x13401b808507f2 0x114402d893b10aa 0x1374001807b0bc2 0x58c031837507a2)) (q (w 0x177c001c025002e 0x46083801100a6 0x16d200bc38303e1 0x17c3fb4025820a) (w 0x13621186b2806f 0x14e1c9836d0781 0x16e3d282bf0311 0x6fc01380491155))))) (q (q (q (q (w 0x76a031c0d501b6 0x314005407b807e 0xa5a047c0cb010b 0xac1fb409d86ca) (w 0xa63b980d90052 0xfa2050c41d106d 0x6fc08784a7009a 0xa7a026c1fd0386)) (q (w 0xd02056c3a70742 0xa8a057c31d06a2 0x120c00940bd854e 0xaac2af4013884a) (w 0x37e32c838a8197 0xf5419a836309cd 0xe1c46f40e9845e 0x24c1b48537063a))) (q (q (w 0x1f62075c589012a 0x114442141058732 0x45e2528344820f 0x14ba04fc09f0661) (w 0x7942d741258126 0x124022806c827b 0x4fe1b383ba80db 0xe8c3fa414185d6)) (q (w 0x58e1c083468297 0x5860b0815d0459 0x8da0b4c3270f2d 0x8fc04f416f8542) (w 0x56c0ac81c2813f 0x84045800a82e3 0x201c3d986168313 0x64620b86ec8317)))) (q (q (q (w 0xd320c9c4170981 0x192c34e83a30f2a 0x1ef20cac0c90646 0x1c052419b91ae) (w 0x22d40e6813c800f 0x121209ec51b1112 0xd7c25e41a185e2 0x22e043808b0696)) (q (w 0x9c20d5c43d11a5 0x14c20dac3290fda 0x18e20dcc049008a 0x6ee16982cf0c82) (w 0x13fa02fc05f0e2d 0xac12e41cf8482 0xd320e9c27b0502 0x3140eb41db84da))) (q (q (w 0x21c00540c58362 0x1a0f2c7dd0d3a 0x56c11540078012 0x8c0f2868083d7) (w 0xa435741e58646 0x4920f6c3cb0ebe 0xaf402d4125812a 0x9bc16b879280b7)) (q (w 0x7c609783e083df 0x11cc08d80f502a9 0xf409784090fd2 0xcc207ac00b0276) (w 0x1aa209dc325000e 0x5dc23f82c906a2 0xaac11284ff09fa 0x7f434f84c90d66)))))))) (q (q (q (q (q (q (q (w 0x5d4152854883e7 0x1d64116822709ce 0x201432a42038eae 0xa9441942058e3e) (w 0x482103c0bd0e3a 0xfac00141218812 0x6ee1d381ba8007 0x22e20b1c24d02c5)) (q (w 0x8ec0d5420f8126 0x145c26c81d08357 0x132c1a884e483a3 0x84e1cb87da8423) (w 0x1c2a10bc2c30589 0x179210ec2c1057e 0x5f41fc40038006 0x5bc13e417982f2))) (q (q (w 0x6ec1e3416f84fe 0x62c44d862c82fb 0x18a4300861f075e 0x103c20b841d0c4a) (w 0x22dc30588370842 0x91c379418b83c2 0xc941b680748377 0xa5c177813e843f)) (q (w 0x4fe458838106fa 0x158c0dc804104fd 0x10623085a50b4e 0xa02111c5171091) (w 0xcd20d6c231035a 0x6e406c4225848a 0x8ae079853a8453 0x224a119c3810f1d)))) (q (q (q (w 0x50a065c69f0196 0x1b0435c42358236 0x80c1dd423f82aa 0x10ac49c84e28407) (w 0x133c0e7424185da 0x8961b98224839f 0x1d2a0edc0bf03b5 0xdcc33c424383f2)) (q (w 0x91e1318284848b 0x224c124c15f0385 0x4430442538402 0x976008860484b3) (w 0x185a131c4a70d65 0x24c115418b8316 0x58c14b80d5012a 0x9a63c680688457))) (q (q (w 0x1f4a131c263037d 0x164005426f8192 0x384073824f0166 0x119c135840080b3) (w 0x93e34d85ca81cf 0x109426f80e901f5 0x37e26780de81d3 0x3ee100891709c5)) (q (w 0x512135c1fd0d3d 0x1ae185823b00d6 0x115a0a2c1c704e5 0x1ab20e3c783025e) (w 0x9de1d3863905b2 0x6d614e83a10369 0x8b40ba816d008d 0xd941db4047844e))))) (q (q (q (q (w 0x11643a684888513 0x57e0af8632851b 0x8b4359815911cd 0x51a148c1fb02c2) (w 0x17520e2c143038a 0x6cc05241cb8396 0x28e05185d4814b 0x175208ec11d0ba9)) (q (w 0x6a42ea41dd83ba 0x47e08f85d48353 0x17520c2c1850ba9 0x1a642ea42938ca2) (w 0x54e0d981528537 0x732091c1230ba9 0x5a42ea41cd8366 0x4f60d9813c82d3))) (q (q (w 0x1a09dc1b30275 0x7142ea40078366 0xf3420481f08367 0x1c6421186070c12) (w 0x15f20e2c8930e92 0x254067853110be 0x185c45b860a83e3 0x5f61cb817c853b)) (q (w 0x8ec21e841307c1 0xa8e3bb85488477 0x47e20c811f07d1 0xa7a152c2af06f1) (w 0x198c14582b1059e 0xc9425b823d0832 0x17e03c87ff00be 0xdcc1848287053d)))) (q (q (q (w 0x15403a823d043e 0x17c04f87ff0016 0xac620387e0850f 0x1ce0728073028d) (w 0xd7403980dd01ed 0xfc01d831906b2 0x1e1c15782a5007a 0x106400f80790516)) (q (w 0x2c14380550f9e 0x17c03a809f0ffe 0x1c5c147401f847a 0xeec07e81448077) (w 0xd641ae82670bb6 0x15414f82b10516 0x1d415782e106c6 0x104c01d83010622))) (q (q (w 0x17c00f87ff013e 0x17c04f800b047a 0x4042da401f8ffe 0xc4418a85db0b86) (w 0x7c11e828505c2 0x1f1a01dc3630826 0xc941ad87cf0312 0x9cc4a281ab06f2)) (q (w 0xec19b80110f0e 0x1342f24055875e 0x97c209823d0f06 0xa7a02fc82d0122) (w 0x97c11e864b02fe 0x15402f85d880e7 0x17e1ba825c80ab 0x3da03ac0550bb5)))))) (q (q (q (q (q (w 0xfec14f4079877a 0x1b4c1e3409f879a 0x244021831100f2 0x2c3f38089010e) (w 0x27c13982db0f6a 0x1d42cb821f06e6 0x24402640798076 0x2c03c87e70ba2)) (q (w 0x17c03a859700c2 0x154209801f047a 0x17e45b85da809b 0x178a026c055009a) (w 0xa3c1f484930982 0x104c11e801b0042 0x7341a5401b905a 0xc8c416801f0036))) (q (q (w 0x104c03584c48037 0x6c1ac83790bc6 0x6e02688b700e6 0x6da010c04d0bc5) (w 0x146424b404d8a3e 0xb6402687870876 0x219446182730506 0x8f401d801b0042)) (q (w 0x165c1bc401b8826 0x43425b80570476 0x6c003813b0f9e 0x29200dc01f047a) (w 0xcd425b83271282 0x7c11e801b065a 0xc04123401b8826 0x5a40054021853e)))) (q (q (q (w 0x20201dc23d0036 0xa4a010c0210616 0xea026c123096e 0x6c026823d0042) (w 0x12540d940218826 0x20401c803f023e 0x1f3c0b4804d0016 0x104c00d8021064a)) (q (w 0x3f407b4039847a 0xd401985c301b6 0x7c01c828b0086 0xd741ac87cf0122) (w 0x840058325065a 0x104c00d8169009a 0xf403d401b847a 0x860fe8262803f))) (q (q (w 0x114c12b86f90681 0xe7c11140338702 0xe6015853a806b 0xd940ae87790545) (w 0x40c358822d06ce 0x13240fe869f0d66 0xf613b81c68077 0x3e2018c03110d1)) (q (w 0xf0c45e403f83ea 0x89a026c451051a 0x5cc45e405583d6 0x117439240578e9a) (w 0x1ce25382de80d7 0x13b203ac39d0609 0x1e6269847502a6 0x1384457820d10b1))))) (q (q (q (q (w 0x1b1422888790e32 0xe24163407b8992 0x22ea040c21d08b6 0x3c01c408783fe) (w 0xffa007c28104f6 0x1201cc3fd123a 0x2d41954089805e 0x1cc4274409f90ca)) (q (w 0x3760f484d0816b 0x235207bc2f10e8d 0xb542ed4101802a 0x47e00885d8821b) (w 0x48e04887830665 0x1d209dc86510f9 0x219429440758216 0x22e046808a828b))) (q (q (w 0x1ac202bc17700ad 0x95c040408d8992 0x4e21580128103 0x1a8a014c3cb0051) (w 0x231c2d5414783fa 0x9440378205063a 0x10340a141539082 0x3140054143826a)) (q (w 0x101202ec1df00ba 0x1bac39740c5887e 0x5760f084eb03b2 0x4e20b4c57302dd) (w 0x7640eb82090972 0x4ae09a812b014e 0x66a00ac0150229 0xbc06b41398646)))) (q (q (q (w 0x30409c402b8056 0xf6191803c805f 0xa643ea800704e1 0x4e643f86fe81af) (w 0x1720b9c3230f79 0x664070405d826a 0x197c0d8872e81c3 0xa8417e41778cc2)) (q (w 0x3e60fc80f882ff 0xf62035c20d00d5 0x142088c4330222 0x29c37341898706) (w 0xe5c10987f08333 0x9fc02d81528337 0x94403684310186 0x46c062406d8796))) (q (q (w 0x1f8c3d883488187 0x31628385090966 0x21a20a9c1df1109 0x1dc0a741ab82f6) (w 0x5203bc0f9037e 0x7dc45280f9084a 0xa440c785530ace 0x7f40818839027e)) (q (w 0x1e2c3d58444802b 0x11941cf82150e4e 0x4fe28b81d1081a 0x54410c818710e9) (w 0x61e3ae800482a3 0xba025c04b1159 0x220c165402f83be 0x3040338037069a))))))) (q (q (q (q (q (q (w 0x22ca01bc32303be 0x15ca0a6c14d0b42 0x73419741b38a86 0xa2c1428061055e) (w 0x8e419182650cce 0x14c403f854a80c3 0x7640ab86ba836f 0x1f400541c783aa)) (q (w 0x54e078815280fb 0x22e14f83cf0115 0x5cc3e9864b0fe6 0xc8c0e68007014a) (w 0x394078802e83a3 0x19f40c0800b017e 0x8c0e881e70136 0x219419181e50d02))) (q (q (w 0xf8a005c3630bc6 0x1494261409b8812 0xd8c0f283af0756 0x22ea005c5e30016) (w 0x178a05fc209038e 0x22a005c00b0142 0x5cc3e987f30472 0x8c00381cd014a)) (q (w 0x219419184570d02 0x1842045c363000f 0x64430788650272 0x79c262841d0c26) (w 0x28432786188143 0x2ec1918023109a 0x8e00583630116 0x8c00588b70c29)))) (q (q (q (w 0x8e07b85ca8017 0x1e0a045c019046d 0x1cda050c0b504ee 0x2d62f080a58016) (w 0xc8c003826f0f05 0x64c01140bb8bc6 0x174c05d85250ba2 0x219405a85cd0b9e)) (q (w 0x282011c3af0bc6 0x64c050c4d30646 0x8c2f180b58a1a 0x1a8c048877c8177) (w 0x294314832303fa 0x6d41d7800b0176 0x2962f188650046 0x2b43e987dd0109))) (q (q (w 0x6ec19887d5025e 0x174419181470122 0x219401181b50016 0x93c05280bb0bc6) (w 0x2942e780bb0ba2 0x143401e40238016 0x21606b829e807b 0x17ec052c0c90271)) (q (w 0x21942fe81e1125a 0x180c01185e30bfe 0x1a6c2fd40ad8046 0x2d430085ff10c2) (w 0x8c2f1800b015a 0x184405286188047 0x2194430813d0c1e 0x282052c13d0c26))))) (q (q (q (q (w 0x2940da850d007a 0xf601185e310ca 0x286135869b0c41 0x282052c8b70c21) (w 0x18aa050c18b10c2 0x2860c580a104d6 0x1c3c383ab0275 0x7f40b540078bc6)) (q (w 0xe5c28a817d018a 0x62c43280070336 0x8c01e80a10646 0x1fe2003c5e30016) (w 0x604432802f02a6 0x178c003800b813e 0x212003c5e30e52 0x32437f814b0fa6))) (q (q (w 0x1ca42f188650646 0x106c37640238bc6 0x178c00380230016 0xecc1148872800f) (w 0x8e03880d48017 0x2540498933068d 0x2161e6809a807b 0x9fc14b80450045)) (q (w 0x94408187c502c6 0x7c25881ee8047 0x86c40d83fd0c7a 0x11a204dc135003f) (w 0x12dc197409f826a 0x107c232813507fa 0x2b60ef812a8143 0x3bc0cf848f0291)))) (q (q (q (w 0x12d42d888e10dc6 0x86c0ea81b1035e 0x77c32f812d026a 0x11c413040b58172) (w 0x2ce05981808177 0x177c2f380170bad 0x1c2ec88650bc2 0x1e0a00bc5db0bc6)) (q (w 0x219410d807905ba 0x1e62f180170a1a 0x5dc006803310d9 0x8c05380a90156) (w 0xbc43e286bd03c2 0x1c2ec88650bbe 0x17942f081030bc6 0x54407786e28047))) (q (q (w 0x2e425a81af0362 0x21941bd86f70436 0x13c076403383c6 0x1a9c07e802500b2) (w 0x8c2e181e30066 0x1e400b85e30bc2 0x178a00bc5db0bae 0x178a00bc0170e52)) (q (w 0x1d142f340238986 0x78443087b30bba 0x176412888650bbe 0x178c43285df000e) (w 0x9439485d6804b 0x5e2f080170bc6 0x1762012c053053d 0x14642f24007800e)))))) (q (q (q (q (q (w 0xce2f180170046 0x14dc25a800d02b9 0x2a4006c0bf03aa 0xd9c104822b014e) (w 0x1ba435f828901e6 0x78443286110706 0x14e0cc80d4809f 0x55408c801d0291)) (q (w 0x4b40ae83330f56 0x76425a84bb035e 0x24442880a703aa 0x1afc1b1820900a6) (w 0x7f40f0841d0dd2 0x5c28f8033009e 0x176c00385e30046 0x178c00b80230a3e))) (q (q (w 0x219439485fc803b 0xa2401e87c8809f 0xf61c186e906ce 0x29c05480ab0019) (w 0x7402781e1007a 0xcc35f82090bc6 0x1ca42fc4007800e 0x8c28f801d000e)) (q (w 0x33408680170bc6 0x178c00b80230a3e 0x5c01185130bce 0x1f0c0b440078bc6) (w 0x760bd83f6801b 0x5c20e86ed0b85 0x262003c0070bc6 0xe0403740178762)))) (q (q (q (w 0x56c09b402386fa 0x15d415381d28067 0x1a9c0348269070a 0x40c17887370daa) (w 0x9a201ec5e70bc2 0x1cdc35381a10556 0x179c2f0810308a2 0xf62e185db007a)) (q (w 0x3e0e9800f0aed 0x17940038743023d 0x1d0c2ec404f807a 0x13c01e801500a7) (w 0x964312403d8bc2 0x16608f85e4809f 0xf62e1803d0bb5 0x3540488225011d))) (q (q (w 0x1bfc1ca80a7053e 0x1792034c38f0fb2 0x9b403e406f8a7a 0x11402480a5000a) (w 0x222404880db01aa 0x1a414e83af0a7a 0x92c0824069875e 0xa74404822f04f6)) (q (w 0x1bba03cc03d075e 0x1e4170829d06ea 0x1a407e803d075e 0x1c2a034c5d9007a) (w 0x11fc2b382171032 0x23434f85710026 0x246435986c30ef2 0x4e26486f103fa))))) (q (q (q (q (w 0x71203cc8b70c1a 0xd8c1a7821100ea 0x1a7c2dc858906d2 0x3fc48c82410a42) (w 0x1834264807903fa 0x1c1d784bf116e 0x1a6034803d09ba 0x4a40d38701036d)) (q (w 0x15842a785570372 0x18c022804901ba 0x1d622880db01aa 0x1e6048853d0539) (w 0x18a03ac3af00ea 0xebc03a803300f2 0x37c348406388a2 0x8344a182e505da))) (q (q (w 0xebc031804d809a 0x114024859080c7 0x57c0e1407581b6 0x244037407d82e2) (w 0xce228803300fa 0x1a401e80630bb1 0xfcc01883f480c7 0x6fc110863e8063)) (q (w 0x22bc01884ab0946 0xebc026806f88a2 0xce01983af00f2 0x14dc12a874502dd) (w 0x1bc04a809301a6 0x114445785650ae2 0xf401985d8809b 0xce2f3806300d2)))) (q (q (q (w 0x1324378806b0099 0x1a401985e70026 0x13609089088067 0xc2019c0530065) (w 0x1dc446818f08fe 0xc60df842d0956 0xcc029c0110bc9 0x11f41404063800e)) (q (w 0x22c1b488550372 0x2342b885890ac2 0x109421681fd1232 0x21431040698856) (w 0x69c08780690c4e 0x6fc0e18423084a 0xebc0fe8021028e 0xe34317406981f2))) (q (w 0x12ac25680b7020e 0x51c0df842b015e 0x1be12881fd0042 0xf41d7806300d2) (w 0x3440b440698066 0x904075869e80ef 0x13240fe89190026 0x27)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,68177841938519),(2,387322213545590788),(3,983093),(5,1967628968272411635197773514719250),(6,247614304687192573645324091396),(7,252565762871169663307878670354),(8,16979533911),(9,2576175538829280059738755426361365),(10,4612194978517433622553),(11,247617327813501966341328412742),(13,16175112393),(14,499956190064197679),(15,631422266597870862813581869222),(16,68726724927508),(17,2555860939762476932879918140325961),(18,1013424279193747616),(20,463926289104052231),(21,39034340671495),(23,1035946125218529433),(24,2555893129226108076711172171538452),(25,72541157496030199978303513),(26,1148550411231920329),(27,14430052505),(28,631419546256495281921452195974),(29,572025878662783001),(30,1080987066072375349),(31,3959857172),(32,20937612838337926415639070233078210578),(35,27203708975711215706963988),(37,277320633504121257557170995209),(38,15504023703),(39,1035945570361876582),(40,463922444504342535),(41,8322490455),(42,4161118240),(43,69825900978223),(44,14362312825),(45,56630687965263),(46,1040449721691349126),(47,1761376),(48,70126220901797179262435381),(49,72541157545584639286353945),(52,628946081114469202700565422100),(53,69827377815599),(54,311998672964313385240023867417),(55,309519165776210854581016895508),(56,1842001386330562566),(57,563017579560869933),(58,180757381578521801160367742996),(59,1010189297895900570528002514948),(61,572025879736934487),(64,572025879065714767),(66,129757876101284),(67,14905541237437658603583),(68,387348602160300036),(70,69827377463343),(77,77077913403060408058298568),(78,15053106167432971141196),(79,1085495069048668310),(80,9408924972110426218644),(81,10000310324),(86,1040415635085705303),(88,828746454008922244),(89,10268893321),(90,1148539961777266824),(93,9408884439712907468966),(94,51132458672198),(97,132506655170733),(99,69825095983126),(101,4686035997458245992508),(112,101165808427158),(115,8892375605649576943782),(116,666601471911698492),(117,8214690355266556165292223898001429),(118,10268876934),(122,631419243951217368774187565188),(124,68723436593172),(125,563017027187785773),(128,166646381895917574),(132,1843353),(136,563005485335617581),(139,67625804152854),(142,11074052148),(144,15504023685),(145,1139526168271683605),(146,1769943792292634630),(152,53330475188249),(159,140203907670241),(160,563003284903239712),(161,1085494515601801352),(162,77078319285472674971369662),(163,68725651185684),(166,309518863434048459936100737077),(167,567488191557648428),(176,7315234848),(178,1148557009375527143),(179,8560320698224447987848),(182,29140078297108),(183,11953940559863398596612),(188,56629546967087),(191,33853465129440271045009424),(192,10268852361),(193,140200081932441),(194,101165137297460),(195,3800470679228193587204),(196,4685936918815997894663),(202,16980304073),(212,1466420),(213,499931447428440070),(214,563005483926495240),(217,2662677),(220,1787969185918369801),(228,114912320364612),(229,828760198978109492),(231,110621398472192531379216462),(237,1040449725516685447),(238,1515572),(246,2089338270595290063989420543066116),(248,16118796218247631296296920847959080966),(249,572025878998401077),(255,68727664844845),(257,37782510945688110338900000),(259,572025877320769606),(263,29139474259987),(264,68725852823612),(273,9408924968812025708745),(281,436896997912944672),(282,8560320671284534231176),(287,1148542163887702188),(289,68725651234869),(290,123708817088660),(292,490925348289355796),(297,572025875709927444),(305,563009331076177940),(328,68723033874464),(331,224306412503116),(333,10000318516),(400,3320801288470640820242),(447,1783495277937418316),(489,37782953708079925550268453),(536,563005485335814217),(538,33853944789819433645621292),(550,77078319244940828349309135),(564,8892375605646690926742),(569,1148545463832322223),(661,213856219611140),(665,8855464086055177527368),(667,222652312633348),(671,30225359338372845508116486),(676,3320765255823988736044),(677,10773348928149528936452),(679,3252517),(686,216057927548972),(687,432396697558696012),(688,217707194990636),(690,222105241501740),(691,224854020571180),(694,101165808427144),(696,3318085),(698,3318087),(702,217709342736460),(706,436891499951816712),(708,3318109),(711,572004986935435337),(712,18135842856281024290144260),(717,463918595878494230),(728,140200081981590),(794,69827377741886),(797,463922444504735766),(804,16846127252),(816,140200082030742),(818,127558852821190),(820,563012082606833717),(847,69827377725500),(849,563000534983155732),(857,68727664902197),(863,563003283896442905),(868,38387896282777701094899756),(870,14647138180724011745284),(882,62126433706001),(893,495452589698629654),(896,60480052568102),(898,38387490413869084560539692),(899,463922444504735782),(902,563017031214735420),(912,463926292795432998),(914,69827377872958),(926,4685972948162437439538),(927,4685972947612547407904),(929,2089175),(936,127008492937417),(942,56631425687559),(944,59380540940324),(945,463924644199129120),(949,118210252128422),(959,69822209974304),(960,40133852299281),(974,436892599463739424),(982,563017029805056045),(983,68725651431484),(991,55615273738274249043009609),(993,1842020078028251140),(994,563003285842878496),(1000,1062977070777835684),(1003,68723033915428),(1010,125908846977172),(1020,14899929241),(1038,1324114921872998406),(1039,15504023750),(1040,4612235519709502054470),(1052,53330340872217),(1056,463918595274121235),(1057,495452590436966473),(1058,495452590638293065),(1075,15973802213),(1076,261234070108037126),(1083,120959769190533),(1085,963883583378350217),(1096,53330475089945),(1097,69827377856572),(1102,495452590168531017),(1103,463922444504735795),(1106,68723436593188),(1108,572013783632502857),(1113,68726724976693),(1115,1843415),(1117,222109872152620),(1123,123616465476733266517180420),(1125,3726512548007116963846),(1138,68726725247029),(1140,222105442885678),(1142,563000534983155748),(1144,10805780496),(1148,1765467685556633606),(1150,17114587340),(1156,1237124),(1164,1819524076835577909),(1169,463924642386616327),(1177,31133160660864922755940356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703091,get4 s2703091 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703091 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x157c12682e504fd 0x6e42c94079835a 0x2394265836900f2 0x19a4212870d0462) (w 0x4c2f3407983fa 0x1a4031803d075e 0x2142ee40138066 0x1c3427184230bbe)) (q (w 0x6fc0e184a7021e 0x67411a406983fa 0x2407a8325047e 0xe4239847110f6) (w 0x4842048867103e 0x18a004c135079a 0x1b942da403980d2 0x1e42ee407d83fa))) (q (q (w 0xcdc13a85df0012 0xebc01c809300fa 0x18c0198013007a 0x114c410855e8013) (w 0x1bec08b82110f5e 0x4e128863b0b36 0x1da006c0d10019 0x1e40378071012a)) (q (w 0x21040fe80130156 0xcc01e83af04a2 0x262f0800900c6 0x1c142a481790e49) (w 0x204454820704a6 0x170a009c0f904a2 0x1d0c30440098012 0x67c04f40338c4e)))) (q (q (q (w 0x14107810f0286 0x10c0228049014e 0xe620680db01aa 0xf606c808904f9) (w 0x169c2be837f039d 0x3c175803d0372 0x24c091822f0f3a 0x11ec0818039012a)) (q (w 0x4d407383230bb6 0x242f285df081a 0xe602c8006801f 0x3e2ec88b7001e) (w 0x1832021c7430bcd 0x1034021860b02ca 0x14c004800f0066 0xc841e9400f800e))) (q (q (w 0x12841ea81c880b3 0x67c3eb8665086a 0x27c0d184b902ae 0x108c15580c90ed6) (w 0x82c359869f0412 0x148c0fe81f3041a 0x1844302840d026a 0x2423d84bf0076)) (q (w 0x3c26484f309ba 0xac13e4063800e 0x69c1ea81b91196 0x6fc0e18561086a) (w 0x1acc155808d04a6 0xae0fe869f0992 0x30c0908909013d 0x844364406f881a))))) (q (q (q (q (w 0x159c2cc8369052a 0x82c037860703fe 0xaac45b860903e6 0x7f4359869f011a) (w 0x3c264800908f6 0xaa031c063075e 0x134307406f81f2 0x4d40ab81ff08d2)) (q (w 0x3ac30888bb081a 0x1a7c15581f30076 0x1bc26486b303fa 0x163c065404d88f6) (w 0x3ec06784ad018e 0xac07588bb0522 0x1a7c15581f30416 0xebc26486b303fa))) (q (q (w 0x24031847b009a 0x119400f402b801e 0x9d409a80430c1a 0xac0048033081a) (w 0x1f0c00586cc803f 0x80c2be80950126 0x8cc0a08047052e 0x7f430881030f8a)) (q (w 0x179c232809a8017 0x2413a800b081a 0x7c19b802b001e 0x4fc01585e68017) (w 0x2e004800b0bbe 0x90c1b280590299 0x3e0d288a51166 0xf2c380873d1121)))) (q (q (q (w 0x153c2b4854b032e 0x7e2b0855d10d2 0xae02b820d1121 0x7d40d38083003d) (w 0x3543c08075000a 0x36c024804502da 0x11ec02f802b0206 0x162ec800b0012)) (q (w 0xf40f68571046d 0x12c10588bb0b0a 0x24c04a88390262 0x5ba00fc02b0206) (w 0x14dc0dc82550052 0x23a4014c5610ae2 0x24c04a801f03ea 0x1cfa00fc02b0206))) (q (q (w 0x4a440e83f504f2 0xce02281250aaa 0x12ac019818701b1 0x15441c8159037a) (w 0x24c04a801f03f6 0x5ba00fc02b0206 0x7b42b8853704aa 0x83410588bb0096)) (q (w 0x1592015c227045a 0x15c3bf40298052 0x1762014c1f50052 0x2c002801f00be) (w 0x1762002c00908f6 0x16002801f8086 0x227431d845b03e1 0x22a442083830312)))))) (q (q (q (q (q (w 0x1c00980028067 0xa6014802a8027 0x1d84256800d0b35 0x5841168159037a) (w 0x254420802903f6 0xe240bf402984a2 0x34c31d827d04fe 0xcc01480ff019e)) (q (w 0x94423d88a90026 0x15c4022816e8027 0xa62a685510a56 0xfdc2cd802d0355) (w 0x70425584ad1086 0xfda015c251022a 0x80425588430356 0x9f400c81c30382))) (q (q (w 0x3e412880010092 0x80412482628033 0x64014802b005b 0x210412880f900da) (w 0x4c003847b0006 0xb2400e80408007 0x166c37d84a9063a 0x6642082510c76)) (q (w 0x2ac006812511f1 0x4c00180950032 0x24002825108f6 0x5a001c5c30016) (w 0x18ec2cd87af017a 0x5c44f400584a2 0x94435181bf0013 0x14fc00488ec8017)))) (q (q (q (w 0x2c03f82510202 0xaa4273400d800a 0x4e175836704f6 0x5e31087430c0d) (w 0xea41d18061053d 0x175a00cc4110ea2 0x179401c8003032a 0x177c00c85d8803b)) (q (w 0x7200cc0030bae 0x1d0c30140298076 0xab447e402b8bee 0x514232840d0936) (w 0x21419a86490a66 0x108c26e85fd0c06 0x5405085e08067 0xd8c01985df0bce))) (q (q (w 0x22cc07c80910486 0x229408783af0412 0xa4435f8175029e 0x7f441c818d0206) (w 0x7401480190006 0x6620c87d0802b 0xf2c2128763001d 0x43c2118019002e)) (q (w 0x2294459809306ce 0xac0a780f90486 0x20e414881750076 0xc0fe81030d7e) (w 0x272007c015003a 0x16c1dc401786ce 0x248c06c40198702 0x1c446387c30952))))) (q (q (q (q (w 0xd9c1b280171266 0x5e00c8093012a 0x5a00cc0730f59 0x53c07c82430206) (w 0x1afc41c829102ea 0x3c01d81fd0206 0x1762007c01d002a 0x2ac12d4015916e)) (q (w 0xe1c18e80c70682 0x162400bc369052a 0x224c48c842b0aea 0x92014c1fd0d3e) (w 0x4d405d83130216 0x179c2ef807d0822 0x2440344025848a 0xa42ed85d7004a))) (q (q (w 0x19420c8166804b 0x244074807d0bba 0x8401f80308053 0xa42eb402183fa) (w 0x9403d80210bb6 0x3ac043402183fa 0x13243f285dd03e6 0x1a7c44982ab06c6)) (q (w 0x962eb809103fa 0x159c2bb8599002d 0x234012803f005a 0x7f434f88930556) (w 0x177c09f85e0802f 0x8400b85db0bce 0x5e001801d001e 0x18d406782911175)))) (q (q (q (w 0x32c0758387018e 0x1a7c44982ab0102 0x1442c8402583fa 0x10d40898549070e) (w 0x1ac01f802d0386 0x1a7c44982ab0102 0x96010802503fa 0xe7c14f836d0445)) (q (w 0x107c00d85e7089a 0x2442eb82450bc2 0xd42f0401b89ba 0x51c1b185d70bce) (w 0x5c01285db0036 0x7400780030042 0x170c00785db002a 0x3e2ed81090007))) (q (q (w 0x38a00ac0e10005 0x3b40ef80c100ba 0xc2ec832303b6 0x77c0c185e6802f) (w 0x7609a801b8006 0xc00e83830159 0x6fa00bc017001e 0xc06681bd0202)) (q (w 0x15b40598014803b 0x5c2ef40218006 0x45c3868022804b 0x21a2011c2510c76) (w 0x8c3ae801d034a 0x2114390843102f6 0x7f42eb83cb0222 0x5bc0d980968047))))))) (q (q (q (q (w 0x603f8001004e 0x3400e80090031 0x14009800b0002 0x175c00180cd04a2) (w 0x3c01281fd0046 0x1c84093801a8003 0x6041bd80b4800b 0x49c0d8811b0e0e)) (q (w 0x2e400d86610b62 0x1430f800303be 0x180400380110c5a 0x4400b8001009e) (w 0x2440584001800e 0xd8c1b38877008e 0x160fe80030406 0xe041dc82e911e1))) (q (q (w 0x3f403387c5000a 0x3c00181df0042 0x1a000c001000b 0x7c000800780a6) (w 0x77c3df85d68003 0x4012800f0006 0x62ec8007000a 0x1600080370005)) (q (w 0x5401780f10ff1 0xc06081df002e 0x72c000c0050002 0x1600080a28007) (w 0x612003c0010351 0x414d40098002 0x36000811c8017 0xa000c00103b9)))) (q (w 0x2a001c005001a 0x1c00481d70266 0x400189090002 0xe) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h27 h28 h32 h44 h52 h58 h59 h64 h78 h79 h91 h96 h106 h108 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u84 := (R (R (R Z3943 u14 14) u20 20) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2703091 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1518,(R Z2645 u123 123),Z4112⟩,⟨(R u1 Z420 1),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2869,(R u1 Z420 1)⟩,⟨Z795,Z2043,(R (R (R Z3236 u59 59) u64 64) u191 191),Z795⟩,⟨(R u85 Z1156 85),Z2387,Z3668,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1609 32),(R u84 Z2693 84),Z4147⟩,⟨(R u106 Z501 106),(R u37 Z1906 37),Z2911,(R u106 Z501 106)⟩,⟨(R u84 Z925 84),(R (R Z2086 u33 33) u42 42),(R Z3312 u96 96),(R u84 Z925 84)⟩,⟨(R u84 Z1227 84),Z2420,Z3816,(R u84 Z1227 84)⟩⟩,⟨⟨Z139,Z1754,Z2793,Z139⟩,⟨(R u91 Z548 91),(R u37 Z1961 37),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u91 Z548 91)⟩,⟨(R u84 Z1036 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3385,(R u84 Z1036 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2483 u108 108),Z3917,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u84 Z183 84),Z1797,(R Z2830 u53 53),(R u84 Z183 84)⟩,⟨(R Z614 u108 108),Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z614 u108 108)⟩,⟨(R u21 Z1085 21),Z2325,Z3521,(R u21 Z1085 21)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z2588 u122 122),(R (R Z3957 u14 14) u78 78),(R u91 (R u84 Z1429 84) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1553,(R u84 Z2677 84),Z4126⟩,⟨(R u65 Z437 65),Z1867,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z437 65)⟩,⟨(R u79 Z810 79),Z2048,(R Z3262 u123 123),(R u79 Z810 79)⟩,⟨(R u85 Z1170 85),Z2399,Z3692,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2766,Z4163⟩,⟨Z516,(R u37 Z1911 37),(R u57 Z2926 57),Z516⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R u121 Z2102 121),(R Z3316 u96 96),(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u79 Z2426 79),Z3823,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z156,(R Z1761 u97 97),Z2797,Z156⟩,⟨(R u91 (R u79 Z557 79) 91),(R u37 Z1972 37),(R u57 Z3106 57),(R u91 (R u79 Z557 79) 91)⟩,⟨(R u84 Z1041 84),(R (R Z2217 u108 108) u123 123),Z3428,(R u84 Z1041 84)⟩,⟨(R Z1337 u122 122),(R Z2487 u108 108),Z3931,(R Z1337 u122 122)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1801,Z2839,(R (R Z322 u5 5) u15 15)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z2020,(R Z3205 u122 122),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1107 85),(R (R Z2351 u14 14) u42 42),Z3546,(R u85 Z1107 85)⟩,⟨(R u21 Z1449 21),(R Z2593 u122 122),Z4038,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u91 (R u79 Z1591 79) 91),(R u84 Z2683 84),Z4134⟩,⟨Z459,(R u37 Z1873 37),Z2895,Z459⟩,⟨Z901,Z2054,Z3293,Z901⟩,⟨(R u32 Z1196 32),Z2411,Z3743,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z104 1),Z1724,Z2770,(R u1 Z104 1)⟩,⟨(R u79 Z539 79),(R u101 Z1934 101),(R u121 Z2939 121),(R u79 Z539 79)⟩,⟨(R u84 Z969 84),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3321,(R u84 Z969 84)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2437,Z3868,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u84 Z173 84),Z1773,Z2811,(R u84 Z173 84)⟩,⟨Z567,(R u101 Z1986 101),(R u57 Z3118 57),Z567⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z3495,(R u85 Z1060 85)⟩,⟨(R u91 Z1373 91),Z2541,Z3938,(R u91 Z1373 91)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1814 u97 97),Z2849,(R u79 Z343 79)⟩,⟨(R u79 Z760 79),Z2028,(R Z3210 u122 122),(R u79 Z760 79)⟩,⟨Z1129,(R u106 Z2361 106),Z3639,Z1129⟩,⟨Z1496,Z2613,Z4046,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1597 91),(R u84 Z2689 84),Z4140⟩,⟨Z488,(R u101 Z1889 101),Z2907,Z488⟩,⟨(R u84 Z921 84),Z2061,Z3301,(R u84 Z921 84)⟩,⟨(R u84 Z1214 84),(R u79 Z2415 79),Z3749,(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z118 65),(R u106 Z1749 106),(R Z2778 u53 53),(R u65 Z118 65)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u101 Z1941 101),(R u121 Z2943 121),(R u91 (R u79 Z544 79) 91)⟩,⟨(R u91 Z980 91),Z2181,Z3326,(R u91 Z980 91)⟩,⟨Z1296,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908,Z1296⟩⟩,⟨⟨Z178,Z1785,Z2815,Z178⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1996 101),(R u121 Z3143 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3505,(R u21 Z1077 21)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3951 u14 14) u78 78),(R (R u91 Z1392 91) u123 123)⟩⟩,⟨⟨Z404,Z1825,(R Z2858 u117 117),Z404⟩,⟨(R u79 Z775 79),Z2033,Z3231,(R u79 Z775 79)⟩,⟨(R u21 Z1140 21),(R Z2379 u78 78),Z3661,(R u21 Z1140 21)⟩,⟨Z1507,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4105,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1533,(R Z2646 u123 123),Z4113⟩,⟨(R u1 Z421 1),Z1851,Z2875,(R u1 Z421 1)⟩,⟨(R u32 Z796 32),Z2045,(R Z3258 u123 123),(R u32 Z796 32)⟩,⟨(R u85 Z1159 85),Z2388,Z3670,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1620 32),Z2753,Z4150⟩,⟨(R u106 Z505 106),(R u37 Z1907 37),(R u57 Z2923 57),(R u106 Z505 106)⟩,⟨Z929,(R u121 (R u106 Z2093 106) 121),(R Z3313 u96 96),Z929⟩,⟨Z1235,(R u79 Z2421 79),Z3817,Z1235⟩⟩,⟨⟨Z141,(R u106 Z1755 106),Z2794,Z141⟩,⟨(R u91 (R u79 Z550 79) 91),(R u37 Z1969 37),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u91 (R u79 Z550 79) 91)⟩,⟨(R u84 Z1038 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3420,(R u84 Z1038 84)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2484 u108 108),(R (R Z3918 u14 14) u78 78),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u84 Z184 84),Z1798,(R Z2832 u53 53),(R u84 Z184 84)⟩,⟨(R Z615 u108 108),Z2016,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z615 u108 108)⟩,⟨(R u85 Z1103 85),Z2329,Z3522,(R u85 Z1103 85)⟩,⟨(R u91 Z1430 91),(R Z2589 u122 122),(R (R Z3958 u14 14) u78 78),(R u91 Z1430 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1557 32),Z2679,Z4131⟩,⟨(R u65 Z440 65),(R Z1868 u108 108),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z440 65)⟩,⟨(R u79 Z812 79),Z2049,(R Z3263 u123 123),(R u79 Z812 79)⟩,⟨(R u85 Z1171 85),(R Z2404 u15 15),Z3694,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2767,Z4164⟩,⟨Z521,(R u37 Z1913 37),(R u57 Z2927 57),Z521⟩,⟨(R (R (R Z960 u17 17) u20 20) u27 27),(R u121 Z2106 121),Z3317,(R (R (R Z960 u17 17) u20 20) u27 27)⟩,⟨(R u121 Z1268 121),(R u79 Z2427 79),Z3825,(R u121 Z1268 121)⟩⟩,⟨⟨Z159,Z1765,(R Z2802 u117 117),Z159⟩,⟨(R u91 Z558 91),(R u37 Z1974 37),(R u57 Z3111 57),(R u91 Z558 91)⟩,⟨(R u21 Z1044 21),(R (R Z2219 u108 108) u123 123),Z3441,(R u21 Z1044 21)⟩,⟨(R Z1338 u122 122),(R u57 Z2490 57),Z3932,(R Z1338 u122 122)⟩⟩,⟨⟨(R u79 Z331 79),Z1808,Z2840,(R u79 Z331 79)⟩,⟨(R u79 Z656 79),Z2022,(R Z3206 u122 122),(R u79 Z656 79)⟩,⟨(R u85 Z1108 85),(R (R Z2354 u14 14) u42 42),Z3610,(R u85 Z1108 85)⟩,⟨(R u21 Z1455 21),Z2594,Z4041,(R u21 Z1455 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u91 Z1592 91),Z2685,Z4137⟩,⟨Z462,(R u37 Z1875 37),Z2899,Z462⟩,⟨Z903,Z2055,Z3295,Z903⟩,⟨(R u32 Z1197 32),(R u79 Z2412 79),Z3745,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z115 65),Z1728,Z2771,(R u65 Z115 65)⟩,⟨(R u91 Z541 91),(R u101 Z1936 101),(R u121 Z2940 121),(R u91 Z541 91)⟩,⟨(R u91 (R u84 Z970 84) 91),(R (R u106 Z2168 106) u122 122),Z3322,(R u91 (R u84 Z970 84) 91)⟩,⟨Z1288,Z2439,Z3895,Z1288⟩⟩,⟨⟨(R u84 Z175 84),Z1774,Z2812,(R u84 Z175 84)⟩,⟨Z576,(R u101 Z1987 101),(R u121 Z3132 121),Z576⟩,⟨(R u85 Z1066 85),(R u37 Z2281 37),Z3496,(R u85 Z1066 85)⟩,⟨(R (R u91 Z1389 91) u123 123),Z2548,Z3939,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨Z399,(R Z1817 u97 97),Z2850,Z399⟩,⟨(R u79 Z761 79),Z2029,Z3211,(R u79 Z761 79)⟩,⟨(R u21 Z1130 21),(R u106 Z2366 106),Z3641,(R u21 Z1130 21)⟩,⟨Z1500,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4048,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 (R u79 Z1598 79) 91),Z2690,Z4141⟩,⟨(R u106 Z489 106),(R u101 Z1891 101),Z2908,(R u106 Z489 106)⟩,⟨(R u84 Z922 84),Z2064,Z3302,(R u84 Z922 84)⟩,⟨(R u84 Z1215 84),Z2416,Z3752,(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z127 65),Z1750,Z2790,(R u65 Z127 65)⟩,⟨(R u79 Z545 79),Z1958,(R u121 Z2944 121),(R u79 Z545 79)⟩,⟨(R u91 Z982 91),Z2183,Z3327,(R u91 Z982 91)⟩,⟨Z1305,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3909,Z1305⟩⟩,⟨⟨(R u84 Z179 84),(R Z1788 u33 33),Z2823,(R u84 Z179 84)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1997 101),(R u121 Z3144 121),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),(R u101 Z2310 101),Z3506,(R u21 Z1078 21)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3952 u14 14) u78 78),(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨Z405,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2859,Z405⟩,⟨(R u79 Z776 79),Z2034,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z776 79)⟩,⟨(R u21 Z1142 21),Z2382,Z3663,(R u21 Z1142 21)⟩,⟨(R u32 Z1511 32),(R Z2641 u123 123),Z4106,(R u32 Z1511 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1544,Z2674,Z4124⟩,⟨(R Z429 u137 137),(R Z1865 u108 108),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z429 u137 137)⟩,⟨(R u32 Z797 32),Z2046,(R Z3259 u123 123),(R u32 Z797 32)⟩,⟨(R u85 Z1166 85),Z2390,Z3689,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2764,Z4152⟩,⟨(R Z506 u78 78),(R u37 Z1908 37),(R u57 Z2924 57),(R Z506 u78 78)⟩,⟨(R Z934 u81 81),(R u121 (R u106 Z2096 106) 121),(R Z3314 u96 96),(R Z934 u81 81)⟩,⟨(R u57 Z1242 57),(R u79 Z2424 79),Z3820,(R u57 Z1242 57)⟩⟩,⟨⟨Z150,(R u106 Z1756 106),Z2795,Z150⟩,⟨(R u91 Z554 91),(R u37 Z1970 37),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u91 Z554 91)⟩,⟨(R u84 Z1039 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3424,(R u84 Z1039 84)⟩,⟨Z1328,Z2485,Z3923,Z1328⟩⟩,⟨⟨(R u84 Z186 84),Z1799,Z2837,(R u84 Z186 84)⟩,⟨(R Z616 u108 108),Z2017,(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z616 u108 108)⟩,⟨(R u85 Z1104 85),Z2332,Z3524,(R u85 Z1104 85)⟩,⟨(R u84 Z1434 84),(R Z2591 u122 122),(R (R Z3959 u14 14) u78 78),(R u84 Z1434 84)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1562 32),(R u84 Z2680 84),Z4132⟩,⟨(R u65 Z441 65),(R Z1869 u108 108),Z2888,(R u65 Z441 65)⟩,⟨Z821,Z2051,Z3291,Z821⟩,⟨Z1182,(R Z2406 u15 15),Z3703,Z1182⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2768,Z4167⟩,⟨(R (R Z533 u15 15) u27 27),(R u101 Z1932 101),(R u57 Z2928 57),(R (R Z533 u15 15) u27 27)⟩,⟨(R u91 (R u84 Z967 84) 91),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3318,(R u91 (R u84 Z967 84) 91)⟩,⟨(R u121 Z1271 121),(R u79 Z2428 79),Z3854,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z164 u20 20),Z1770,(R Z2804 u117 117),(R Z164 u20 20)⟩,⟨Z565,(R Z1983 u167 167),(R u57 Z3112 57),Z565⟩,⟨(R u21 Z1046 21),(R (R Z2220 u108 108) u123 123),Z3488,(R u21 Z1046 21)⟩,⟨(R Z1340 u122 122),(R u121 Z2516 121),Z3933,(R Z1340 u122 122)⟩⟩,⟨⟨(R u79 Z334 79),Z1811,Z2841,(R u79 Z334 79)⟩,⟨(R u79 Z660 79),Z2023,(R Z3207 u122 122),(R u79 Z660 79)⟩,⟨(R u85 Z1109 85),(R u106 Z2356 106),Z3613,(R u85 Z1109 85)⟩,⟨(R u85 Z1475 85),Z2606,Z4042,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u79 Z1595 79),(R u84 Z2686 84),Z4138⟩,⟨Z473,(R u37 Z1879 37),Z2901,Z473⟩,⟨(R (R Z906 u17 17) u20 20),Z2056,Z3296,(R (R Z906 u17 17) u20 20)⟩,⟨(R u32 Z1202 32),Z2413,Z3746,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1734 u33 33) u42 42),(R Z2776 u53 53),(R u65 Z116 65)⟩,⟨Z542,(R u101 Z1937 101),(R u121 Z2941 121),Z542⟩,⟨(R u91 (R u84 Z971 84) 91),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3323,(R u91 (R u84 Z971 84) 91)⟩,⟨Z1293,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3896 u14 14) u78 78),Z1293⟩⟩,⟨⟨Z176,Z1775,Z2813,Z176⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1988 101),(R u121 Z3137 121),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2284 37),Z3500,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u91 Z1390 91) u123 123),Z2560,(R (R Z3944 u14 14) u78 78),(R (R u91 Z1390 91) u123 123)⟩⟩,⟨⟨Z400,Z1818,(R Z2855 u117 117),Z400⟩,⟨(R u79 Z771 79),Z2030,Z3226,(R u79 Z771 79)⟩,⟨(R u21 Z1131 21),(R u106 Z2367 106),Z3649,(R u21 Z1131 21)⟩,⟨(R u32 Z1501 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4049,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1599 79),(R u84 Z2691 84),Z4144⟩,⟨(R u106 Z495 106),(R u101 Z1895 101),Z2909,(R u106 Z495 106)⟩,⟨(R u84 Z923 84),(R u57 Z2076 57),Z3304,(R u84 Z923 84)⟩,⟨(R u84 Z1220 84),(R u79 Z2417 79),Z3756,(R u84 Z1220 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u106 Z1752 106),Z2791,(R u65 Z129 65)⟩,⟨(R u91 Z546 91),(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u91 Z546 91)⟩,⟨(R u84 Z1018 84),Z2185,Z3328,(R u84 Z1018 84)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2477,Z3910,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1791 u33 33),Z2824,(R u84 Z181 84)⟩,⟨Z603,(R u101 Z1998 101),Z3158,Z603⟩,⟨(R u21 Z1080 21),(R u101 Z2311 101),Z3517,(R u21 Z1080 21)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3953 u14 14) u78 78),(R u91 (R u84 Z1422 84) 91)⟩⟩,⟨⟨Z406,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2862,Z406⟩,⟨Z777,Z2035,(R (R (R Z3233 u59 59) u64 64) u191 191),Z777⟩,⟨(R u21 Z1144 21),Z2383,Z3665,(R u21 Z1144 21)⟩,⟨(R u32 Z1513 32),(R Z2642 u123 123),Z4107,(R u32 Z1513 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1547 u78 78) u96 96),Z2676,Z4125⟩,⟨(R u65 Z434 65),(R Z1866 u108 108),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z434 65)⟩,⟨(R u79 Z808 79),Z2047,(R Z3260 u123 123),(R u79 Z808 79)⟩,⟨(R u85 Z1168 85),Z2394,Z3690,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2765,Z4153⟩,⟨Z512,(R u37 Z1910 37),(R u57 Z2925 57),Z512⟩,⟨Z936,(R u121 (R u106 Z2100 106) 121),(R Z3315 u96 96),Z936⟩,⟨(R u57 Z1245 57),Z2425,Z3821,(R u57 Z1245 57)⟩⟩,⟨⟨Z152,(R u106 Z1758 106),Z2796,Z152⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 Z1971 37),Z3105,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u84 Z1040 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427,(R u84 Z1040 84)⟩,⟨(R Z1336 u122 122),(R Z2486 u108 108),Z3928,(R Z1336 u122 122)⟩⟩,⟨⟨(R u84 Z187 84),Z1800,Z2838,(R u84 Z187 84)⟩,⟨(R Z617 u108 108),Z2019,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z617 u108 108)⟩,⟨(R u85 Z1106 85),Z2343,Z3525,(R u85 Z1106 85)⟩,⟨(R u84 Z1440 84),(R Z2592 u122 122),(R (R Z3960 u14 14) u78 78),(R u84 Z1440 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1579 u15 15) u27 27),(R u84 Z2682 84),Z4133⟩,⟨Z455,(R Z1870 u108 108),Z2890,Z455⟩,⟨Z883,Z2052,Z3292,Z883⟩,⟨(R u32 Z1191 32),Z2409,Z3742,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z103 1),Z1712,Z2769,(R u1 Z103 1)⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 Z1933 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z538 u15 15) u27 27)⟩,⟨(R u84 Z968 84),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3319,(R u84 Z968 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2435,Z3866,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z172,Z1771,Z2806,Z172⟩,⟨Z566,(R u101 Z1985 101),(R u57 Z3117 57),Z566⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2276,Z3491,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u91 Z1368 91),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3936,(R u91 Z1368 91)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1813 u97 97),Z2842,(R u79 Z335 79)⟩,⟨(R (R Z669 u69 69) u78 78),Z2025,(R Z3209 u122 122),(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1111 85),Z2358,Z3635,(R u85 Z1111 85)⟩,⟨(R u85 Z1481 85),Z2610,Z4043,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 (R u79 Z1596 79) 91),(R u84 Z2688 84),Z4139⟩,⟨(R (R Z481 u14 14) u42 42),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2906,(R (R Z481 u14 14) u42 42)⟩,⟨(R u84 Z920 84),Z2057,Z3298,(R u84 Z920 84)⟩,⟨(R Z1205 u20 20),Z2414,Z3747,(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1737 u33 33) u42 42),(R Z2777 u53 53),(R u65 Z117 65)⟩,⟨(R u79 Z543 79),(R u101 Z1939 101),(R u121 Z2942 121),(R u79 Z543 79)⟩,⟨(R u84 Z972 84),Z2170,Z3325,(R u84 Z972 84)⟩,⟨Z1294,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901,Z1294⟩⟩,⟨⟨(R u84 Z177 84),Z1782,Z2814,(R u84 Z177 84)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1995 101),(R u121 Z3138 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1076,(R u37 Z2287 37),Z3501,Z1076⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z3949 u14 14) u78 78),(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨Z401,Z1819,(R Z2856 u117 117),Z401⟩,⟨(R u79 Z772 79),Z2031,Z3227,(R u79 Z772 79)⟩,⟨(R u21 Z1133 21),(R u106 Z2372 106),Z3651,(R u21 Z1133 21)⟩,⟨(R u32 Z1504 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4104,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u32 Z1608 32),(R u84 Z2692 84),Z4146⟩,⟨(R u106 Z500 106),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2910,(R u106 Z500 106)⟩,⟨(R u84 Z924 84),(R u57 Z2080 57),Z3307,(R u84 Z924 84)⟩,⟨(R u84 Z1221 84),(R u79 Z2418 79),Z3810,(R u84 Z1221 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u106 Z1753 106),Z2792,(R u65 Z130 65)⟩,⟨Z547,(R u37 Z1960 37),Z3052,Z547⟩,⟨(R u84 Z1029 84),Z2188,Z3351,(R u84 Z1029 84)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2482 u108 108),Z3911,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z182,Z1796,(R Z2829 u53 53),Z182⟩,⟨Z612,(R u101 Z2000 101),Z3166,Z612⟩,⟨(R u21 Z1083 21),(R u101 Z2316 101),Z3519,(R u21 Z1083 21)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z2579,(R (R Z3954 u14 14) u78 78),(R u91 (R u84 Z1428 84) 91)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2863,(R u1 Z408 1)⟩,⟨(R u32 Z794 32),Z2042,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u32 Z794 32)⟩,⟨(R Z1154 u151 151),Z2385,Z3666,(R Z1154 u151 151)⟩,⟨(R u32 Z1515 32),(R Z2644 u123 123),Z4110,(R u32 Z1515 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
