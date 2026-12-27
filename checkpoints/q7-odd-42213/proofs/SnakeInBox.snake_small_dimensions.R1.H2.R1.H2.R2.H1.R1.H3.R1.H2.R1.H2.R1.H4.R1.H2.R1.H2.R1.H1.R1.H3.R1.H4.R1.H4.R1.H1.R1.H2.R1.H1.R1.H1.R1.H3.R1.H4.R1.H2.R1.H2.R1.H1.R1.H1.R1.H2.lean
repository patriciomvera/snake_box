import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2749052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 14564335815) (lf 15638241449)) (node (node (lf 9731907717) (lf 13087801408) (lf 9731907717) (lf 9731907717)) (lf 15906218125) (lf 14966972615) (lf 2056439)) (node (lf 117108257235091) (lf 1098979476296319140) (lf 123709622509721) (lf 2105569)) (node (lf 122058542629006) (lf 35738356260913) (lf 17114587343) (lf 3277117))) (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 97318121824421) (lf 1044953874766004360) (lf 15906676941)) (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 15101206733) (lf 16443416757)) (node (lf 1252013892092182534) (lf 12416622745) (lf 14698569883) (lf 3227913)) (node (lf 15101075617) (lf 869299194036617376) (lf 1859683) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 14227767331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118005452542083208) (lf 1794243) (lf 17114718415)) (node (node (lf 97316511015049) (lf 123159664394326) (lf 97316511015049) (lf 97316511015049)) (lf 11879702673) (lf 8043744303020015894674) (lf 16846119099)) (node (lf 972865490711117960) (lf 3959840795) (lf 15101305037) (lf 3326235)) (node (lf 55528357437477) (lf 46734412128261) (lf 9003074085041039229092) (lf 3244381))) (node (node (node (lf 13745036271623) (lf 126455112319016) (lf 13745036271623) (lf 13745036271623)) (lf 1925295) (lf 15906480325) (lf 17248690353)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 6308945990) (lf 69827176546366)) (node (lf 14832328853) (lf 12953575611) (lf 12913288357932669026382) (lf 3260715)) (node (lf 99517413499013) (lf 56630687883271) (lf 9076870068535266394310) (lf 3342701)))) (node (node (node (node (lf 155655) (lf 13087408144) (lf 155655) (lf 155655)) (lf 1035923583082487942) (lf 15637995657) (lf 893035)) (node (node (lf 10268844169) (lf 125357211287616) (lf 10268844169) (lf 10268844169)) (lf 4228259887) (lf 14966972559) (lf 2056419)) (node (lf 10268876933) (lf 1098979476296204436) (lf 14564368537) (lf 3162371)) (node (lf 53330676293657) (lf 292768064666468384) (lf 53332690051105) (lf 3277119))) (node (node (node (lf 4630618117) (lf 117657945423896) (lf 4630618117) (lf 4630618117)) (lf 101716705222823) (lf 876621) (lf 15906676941)) (node (node (lf 11745239183) (lf 1925187) (lf 11745239183) (lf 11745239183)) (lf 35737416622121) (lf 123709085556881) (lf 16577781975)) (node (lf 13745439023113) (lf 106115288703145) (lf 53332555767885) (lf 3211535)) (node (lf 12953329809) (lf 9445602264933327044768) (lf 1053968771944571074) (lf 3244363))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 368675) (lf 5436448837) (lf 131407143362735)) (node (node (lf 6493974569610265067656) (lf 15772336214) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 6174711828) (lf 1153058959936815324)) (node (lf 7969822190145161560200) (lf 12550824091) (lf 14832804045) (lf 3260709)) (node (lf 29140078338053) (lf 14295867589) (lf 9003074085041038983332) (lf 3162463))) (node (node (node (lf 22541129293829) (lf 105565196386356) (lf 22541129293829) (lf 22541129293829)) (lf 3288703013) (lf 8707854109071898083468) (lf 1153052362329948336)) (node (lf 29138736029715) (lf 12550824083) (lf 119311441748167) (lf 9445881521099734106334)) (node (lf 120957017735308) (lf 17114341567) (lf 15101321435) (lf 3211569)) (node (lf 1026919682631073957) (lf 15503843527) (lf 1908841) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 125353990062096) (lf 548883) (lf 548883)) (lf 26940786663433) (lf 15638143185) (lf 1941739)) (node (node (lf 9731940485) (lf 139650862661696) (lf 9731940485) (lf 9731940485)) (lf 7449600047) (lf 53331750412305) (lf 1859763)) (node (lf 117108257235077) (lf 104465954128038) (lf 6376104027) (lf 3252619)) (node (lf 1319057) (lf 35738289045536) (lf 53332622835744) (lf 3195205))) (node (node (node (lf 9463472261) (lf 10201423896) (lf 9463472261) (lf 9463472261)) (lf 128105521160359) (lf 876635) (lf 69826438291535)) (node (node (lf 927837190414786694) (lf 17047249022) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605713) (lf 1712273) (lf 8523833435)) (node (lf 13745371906056) (lf 864792845361676440) (lf 15101305051) (lf 3227925)) (node (lf 123708011454617) (lf 581699) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 4764917767) (lf 98967321215016) (lf 4764917767) (lf 4764917767)) (lf 483375) (lf 7315497029) (lf 16040960177)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 9003002018649834406084) (lf 137455329968348)) (node (lf 1269907) (lf 35738221977645) (lf 53332690034775) (lf 3211559)) (node (lf 88255274378863047984037892) (lf 14295801989) (lf 61029808365607) (lf 3342687))) (node (node (node (lf 9740061023700435124228) (lf 117659824472116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315234853) (lf 7449747535) (lf 1007667)) (node (lf 46730922074117) (lf 29140480991253) (lf 1108007568621101266) (lf 9445881518900173848766)) (node (lf 12819112091) (lf 1564859) (lf 140202833862863) (lf 3195187)) (node (lf 56628003282983) (lf 15503777927) (lf 7047258153) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 139647641436176) (lf 1597575) (lf 1597575)) (lf 468400752277372964) (lf 972891882010476680) (lf 1941613)) (node (node (lf 13758505101) (lf 14362894422) (lf 13758505101) (lf 13758505101)) (lf 12819226791) (lf 1712335) (lf 2007253)) (node (lf 14295670933) (lf 135252682408102) (lf 14967087323) (lf 3326211)) (node (lf 12953329817) (lf 106115691323553) (lf 9445746397716005191840) (lf 3342661))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 128105521225897) (lf 1925325) (lf 13503584176538449985582)) (node (node (lf 2951623176328392572936) (lf 126458065109076) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 97318524493969) (lf 14295916691) (lf 2056411)) (node (lf 101715094446217) (lf 8254890043) (lf 1810651) (lf 3293463)) (node (lf 417827) (lf 1728707) (lf 486444291670442020) (lf 3293521))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 14027432133) (lf 17248919761)) (node (node (lf 3422724115) (lf 15301697636) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 9003002017000365523092) (lf 69827243663423)) (node (lf 14698373275) (lf 69823350956091) (lf 69825498701903) (lf 3326247)) (node (lf 125905692598437) (lf 125908377182341) (lf 495453140528414758) (lf 3178861))) (node (node (node (lf 10268778631) (lf 12080472116) (lf 10268778631) (lf 10268778631)) (lf 11879686309) (lf 14027448519) (lf 2056437)) (node (lf 10182981044251920580612) (lf 29140413874196) (lf 123709622509781) (lf 17249067201)) (node (lf 104464343318670) (lf 17114325167) (lf 17114587355) (lf 3326259)) (node (lf 11745435815) (lf 8486466157489704943750) (lf 1908967) (lf 3309947))))) (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (lf 11745419399) (lf 15638077639) (lf 15638241449)) (node (node (lf 92919001325701) (lf 116561118134336) (lf 92919001325701) (lf 92919001325701)) (lf 1062946280693858444) (lf 16040714439) (lf 2023651)) (node (lf 12147925139) (lf 1098979476296319124) (lf 14564384921) (lf 2105537)) (node (lf 1318945) (lf 35738356260897) (lf 9371954918371161194702) (lf 3309885))) (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 101716168335525) (lf 647245) (lf 15906676909)) (node (node (lf 1216014783430647814) (lf 15435874371) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040452239) (lf 1712333) (lf 17114783975)) (node (lf 1252047976952643590) (lf 12953526441) (lf 9224371956933029675162) (lf 3293449)) (node (lf 10805780625) (lf 1153027620231119024) (lf 6913040483) (lf 3342663))) (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 1925339) (lf 17114718383)) (node (node (lf 97316510998665) (lf 125358687682646) (lf 97316510998665) (lf 97316510998665)) (lf 106114751766697) (lf 1744981) (lf 17249034477)) (node (lf 972878685320454292) (lf 4501284810151336230938) (lf 15101305037) (lf 3326241)) (node (lf 29139809902597) (lf 55531042021381) (lf 8707908163813707907236) (lf 3277149))) (node (node (node (lf 22541129293831) (lf 11275165736) (lf 22541129293831) (lf 22541129293831)) (lf 1925307) (lf 13758931085) (lf 1153052362330144976)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 6308945942) (lf 69827176415294)) (node (lf 14832328845) (lf 12953575611) (lf 12913288357382577635406) (lf 3309867)) (node (lf 125906229502117) (lf 12027664488512300269574) (lf 9076870068535266394278) (lf 3162479)))) (node (node (node (node (lf 286727) (lf 116557896908816) (lf 286727) (lf 286727)) (lf 1384489) (lf 14564335813) (lf 909419)) (node (node (lf 11342585993) (lf 126456722931776) (lf 11342585993) (lf 11342585993)) (lf 7449485359) (lf 16040714383) (lf 2056403)) (node (lf 12147957909) (lf 12416606375) (lf 15101272217) (lf 3187075)) (node (lf 53330676293649) (lf 35738289143856) (lf 53332622934096) (lf 3326271))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 745551) (lf 15906676909)) (node (node (lf 13892722831) (lf 1597547) (lf 13892722831) (lf 13892722831)) (lf 35737416622097) (lf 14027432081) (lf 2023655)) (node (lf 18143619768329) (lf 106115288703129) (lf 1567305453124927564) (lf 3326223)) (node (lf 15100813457) (lf 1153027619828400288) (lf 1876069) (lf 3260747))) (node (node (node (lf 1543626759) (lf 876579) (lf 1543626759) (lf 1543626759)) (lf 483373) (lf 6241787981) (lf 9372022478413690945710)) (node (node (lf 7674566190327676371080) (lf 139652339056726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460909) (lf 5704810516) (lf 140754267570412)) (node (lf 155035032051730) (lf 16845856923) (lf 1810645) (lf 3309861)) (node (lf 55528894341157) (lf 15369609413) (lf 1892455) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 12080144436) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 1695823) (lf 1153052362061512880)) (node (lf 46730922074131) (lf 1482805) (lf 122610110881991) (lf 9445881521099734106302)) (node (lf 120956615032972) (lf 12953575599) (lf 123710025162959) (lf 3309873)) (node (lf 1026915284316102788) (lf 13893165191) (lf 7047274597) (lf 3309935)))) (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 14564335753) (lf 1958123)) (node (node (lf 95117487743109) (lf 14227767363) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 53331750395921) (lf 1728691)) (node (lf 117110136316053) (lf 1107989974287270054) (lf 8255152219) (lf 3260675)) (node (lf 1581217) (lf 35738154827808) (lf 53332488618016) (lf 3227973))) (node (node (node (lf 11074084997) (lf 15771828248) (lf 11074084997) (lf 11074084997)) (lf 101716705222821) (lf 12175328519692063703106) (lf 69826438291503)) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 15101206673) (lf 8523833403)) (node (lf 17593863946248) (lf 1531963) (lf 15101305051) (lf 3162391)) (node (lf 123708011454609) (lf 811075) (lf 486445941139456068) (lf 3211601))) (node (node (node (lf 4765048839) (lf 105564391079976) (lf 4765048839) (lf 4765048839)) (lf 876591) (lf 5167947789) (lf 17248936145)) (node (node (lf 7674638256168252833928) (lf 15772418144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 8117540287063797563540) (lf 140753864851676)) (node (lf 1532059) (lf 1423172670715281452) (lf 69825498701915) (lf 3227943)) (node (lf 88255274414894044026257412) (lf 15369543813) (lf 56631493189671) (lf 3162467))) (node (node (node (lf 92918464454791) (lf 123157382692916) (lf 92918464454791) (lf 92918464454791)) (lf 4094009357) (lf 6375989319) (lf 811059)) (node (lf 46732801155093) (lf 33538661720085) (lf 1108004270019068102) (lf 9408965512754617893054)) (node (lf 14966595739) (lf 17114325179) (lf 15101321423) (lf 3227955)) (node (lf 56627600613383) (lf 127008023109831) (lf 15638257893) (lf 3195259)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 468396903785332744) (lf 1044949476048404616) (lf 1639370194860933196)) (node (node (lf 11610988677) (lf 15033172035) (lf 11610988677) (lf 11610988677)) (lf 11745419407) (lf 14027448465) (lf 2007221)) (node (lf 117110136283269) (lf 135252682358950) (lf 16846135515) (lf 3350935)) (node (lf 15100813465) (lf 141300197744801) (lf 9445746397716005126304) (lf 3162439))) (node (node (node (lf 11074183301) (lf 12885426211) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 1695939) (lf 17114718439)) (node (node (lf 2951695242168969052172) (lf 14227955796) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879702697) (lf 14698602707) (lf 2056379)) (node (lf 119309428007061) (lf 4228341811) (lf 123709890928845) (lf 3326231)) (node (lf 811043) (lf 1859779) (lf 486445941139210276) (lf 3342673))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 14832771277) (lf 17248886993)) (node (node (lf 3422740499) (lf 15772450916) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 9003002018649834291348) (lf 69827243532351)) (node (lf 12550627475) (lf 69823350956079) (lf 69825364451415) (lf 3162411)) (node (lf 99517145063557) (lf 8412670172895966150788) (lf 468430992672604198) (lf 3195245))) (node (node (node (lf 11342520455) (lf 15772057652) (lf 11342520455) (lf 11342520455)) (lf 15906250925) (lf 14966989007) (lf 2007267)) (node (lf 10182981059645083369476) (lf 32988905898004) (lf 14564384981) (lf 17249067233)) (node (lf 122056529363086) (lf 2089151) (lf 140202699579599) (lf 3178813)) (node (lf 127005338443943) (lf 14564253893) (lf 15638257833) (lf 3342715))))) (node (node (node (node (node (lf 286725) (lf 105562780467216) (lf 286725) (lf 286725)) (lf 15503581351) (lf 15638143175) (lf 1908905)) (node (node (lf 10268778629) (lf 117660629778496) (lf 10268778629) (lf 10268778629)) (lf 1433647) (lf 13893165199) (lf 2023635)) (node (lf 14295408787) (lf 9002839869819446395028) (lf 15101272277) (lf 17248821441)) (node (lf 35736342700049) (lf 35738356162593) (lf 1843297) (lf 3326269))) (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 630851) (lf 1941709)) (node (node (lf 9731956871) (lf 15436636262) (lf 9731956871) (lf 9731956871)) (lf 8781505959783715618958) (lf 14027432081) (lf 17114783959)) (node (lf 1253401) (lf 12953526425) (lf 1810525) (lf 3326217)) (node (lf 12953329817) (lf 1153027620231119008) (lf 106993846205060452603936802) (lf 3162443))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034107016) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 114908697043081) (lf 126458199326806) (lf 114908697043081) (lf 114908697043081)) (lf 97318390276241) (lf 51132995510293) (lf 17248985309)) (node (lf 972878684850651272) (lf 12819325083) (lf 1843421) (lf 3178789)) (node (lf 55528894308389) (lf 11953868503918561476612) (lf 9003056068993060733092) (lf 3293533))) (node (node (node (lf 22541666164743) (lf 15771959336) (lf 22541666164743) (lf 22541666164743)) (lf 128655344124076) (lf 15906611405) (lf 1153052362330144944)) (node (node (lf 945853788618653843) (lf 17046683755) (lf 945853788618653843) (lf 945853788618653843)) (lf 1532083) (lf 5839044630) (lf 69826371108926)) (node (lf 87971266199692) (lf 140200686117051) (lf 123710025195735) (lf 3326251)) (node (lf 125906229436549) (lf 12027736546106338197510) (lf 9076843046387410583718) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 117657408552976) (lf 548871) (lf 548871)) (lf 26940786663461) (lf 14027366537) (lf 876643)) (node (node (lf 11342651529) (lf 12885778496) (lf 11342651529) (lf 11342651529)) (lf 4228243495) (lf 8781650092566125265038) (lf 2056371)) (node (lf 14295441557) (lf 12819308711) (lf 1008925627905638552) (lf 3195139)) (node (lf 1297089473536073744) (lf 35738289143840) (lf 436900847076114464) (lf 3350935))) (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 876623) (lf 15906480301)) (node (node (lf 13892706439) (lf 1925315) (lf 13892706439) (lf 13892706439)) (lf 35737416605737) (lf 1843409) (lf 2023639)) (node (lf 18143619751945) (lf 101716973658265) (lf 1567303803656110156) (lf 3178773)) (node (lf 15101075617) (lf 1597507) (lf 55531981545509) (lf 3293515))) (node (node (node (lf 2617368583) (lf 1925155) (lf 2617368583) (lf 2617368583)) (lf 876589) (lf 7315529805) (lf 17248936173)) (node (node (lf 7674638247921714299016) (lf 125359358771296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686289) (lf 50583239688212) (lf 140754267570396)) (node (lf 155037179535378) (lf 1126004372998078618) (lf 1810637) (lf 3326245)) (node (lf 55528894275589) (lf 13758931077) (lf 61029942616135) (lf 3244383))) (node (node (node (lf 22541666230281) (lf 13087703092) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 5436465223) (lf 1153051262549885104)) (node (lf 46732801122323) (lf 33538661834789) (lf 9076798002144061571270) (lf 9445881521099733975230)) (node (lf 120957017686156) (lf 140200686117039) (lf 140202833862871) (lf 3326257)) (node (lf 1026919682631049348) (lf 15503909063) (lf 57731273498665) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 9664552976) (lf 1106053) (lf 1106053)) (lf 57727649128457) (lf 15638143113) (lf 1925347)) (node (node (lf 112709673787525) (lf 14228676692) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 1513254010252525584) (lf 9224480056518695862450)) (node (lf 12147925125) (lf 135252682408114) (lf 8255168603) (lf 3293443)) (node (lf 1843361) (lf 106115691389105) (lf 9445746397716005191888) (lf 3260741))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 101716168319113) (lf 1695949) (lf 69826438094895)) (node (node (lf 44533509398537) (lf 123159530176596) (lf 44533509398537) (lf 44533509398537)) (lf 11215908654132681342992) (lf 14430150867) (lf 13946306040904549089338)) (node (lf 17593863929864) (lf 4228358203) (lf 14832853205) (lf 3211543)) (node (lf 303139) (lf 1614019) (lf 486445941139456036) (lf 3244369))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 483363) (lf 7315628109) (lf 17248936113)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 2089087)) (node (lf 1794203) (lf 1423171021246464044) (lf 53332690001999) (lf 3260711)) (node (lf 99517413531813) (lf 125908377247941) (lf 61029808136231) (lf 3309923))) (node (node (node (lf 9731907719) (lf 125356405981236) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 7449731143) (lf 8188084274)) (node (lf 46732801122309) (lf 32988906012708) (lf 1108007568621101254) (lf 2105599)) (node (lf 14966595727) (lf 17114325179) (lf 17114603743) (lf 3277107)) (node (lf 10846892702916925472774) (lf 118211393151111) (lf 15638257893) (lf 3219847)))) (node (node (node (node (lf 106662426886276) (lf 92369177608216) (lf 106662426886276) (lf 106662426886276)) (lf 468400752277372936) (lf 1044953874094915720) (lf 1639370194860736556)) (node (node (lf 13758472325) (lf 15033983072) (lf 13758472325) (lf 13758472325)) (lf 16040452263) (lf 15101206735) (lf 16443547861)) (node (lf 47830433718291) (lf 12953526453) (lf 14967070931) (lf 3178761)) (node (lf 12953329809) (lf 141300197695665) (lf 9445746397715736690848) (lf 3211591))) (node (node (node (lf 13221666949) (lf 548899) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123428) (lf 1794255) (lf 16040911055)) (node (node (lf 2951695242168969052168) (lf 15772319828) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 106114751783057) (lf 14430134419) (lf 17114816731)) (node (lf 119309428007049) (lf 4228341787) (lf 15101305045) (lf 3195163)) (node (lf 1351717) (lf 1613893) (lf 130307497435301) (lf 3178845))) (node (node (node (lf 891803995215036551) (lf 123156577386536) (lf 891803995215036551) (lf 891803995215036551)) (lf 1532077) (lf 15906513101) (lf 17248886961)) (node (node (lf 225194276496244755) (lf 139653278580836) (lf 225194276496244755) (lf 225194276496244755)) (lf 11289668610479358230546) (lf 1761367) (lf 69826438225983)) (node (lf 14698373275) (lf 1432179870104240174) (lf 69825364418639) (lf 3195179)) (node (lf 125906229469349) (lf 1630279) (lf 495453140528185382) (lf 3244397))) (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 16040730831) (lf 2007251)) (node (lf 10268876947) (lf 101716973625493) (lf 119311441764505) (lf 17249067201)) (node (lf 122058542678170) (lf 17114325167) (lf 14967038159) (lf 3195197)) (node (lf 11342766215) (lf 15637995717) (lf 15638257833) (lf 83572547584016))))) (node (node (node (node (node (lf 548869) (lf 9664225296) (lf 548869) (lf 548869)) (lf 15503515783) (lf 14564253833) (lf 1925227)) (node (node (lf 11342520453) (lf 123158187999296) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 16040845519) (lf 2023603)) (node (lf 117110136283283) (lf 1098977826827436180) (lf 123709622493337) (lf 17248821441)) (node (lf 53328528744465) (lf 35738221944865) (lf 53332690051153) (lf 3211583))) (node (node (node (lf 1409392645) (lf 116558433779736) (lf 1409392645) (lf 1409392645)) (lf 128104447402149) (lf 745549) (lf 1941677)) (node (node (lf 96216999387271) (lf 876611) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 15101206733) (lf 2089207)) (node (lf 18143619768341) (lf 12416524441) (lf 53332555817045) (lf 3178765)) (node (lf 15100813465) (lf 1153027620231053472) (lf 15504023779) (lf 3195211))) (node (node (node (lf 2617319431) (lf 15301640227) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 1679437) (lf 140203773452463)) (node (node (lf 97317584773257) (lf 14362173526) (lf 97317584773257) (lf 97317584773257)) (lf 11879686313) (lf 6174711876) (lf 17248919773)) (node (lf 972878685320454280) (lf 16845889723) (lf 14832804045) (lf 3227941)) (node (lf 55528088969221) (lf 11953940561512599404548) (lf 9003074083391570215076) (lf 3342685))) (node (node (node (lf 13745036271621) (lf 139649252048936) (lf 13745036271621) (lf 13745036271621)) (lf 1417261) (lf 15906480269) (lf 1071986469257216176)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 1466515) (lf 51682885550102) (lf 572024230268092478)) (node (lf 120957017735316) (lf 1581247) (lf 140202833862875) (lf 3178801)) (node (lf 810742502202318980) (lf 14430101703) (lf 9076870068535266164902) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 123154966773776) (lf 286739) (lf 286739)) (lf 22542605918217) (lf 14564237449) (lf 1007723)) (node (node (lf 1207006484530044932) (lf 15772155968) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449468967) (lf 1712209) (lf 1859795)) (node (lf 99516071190661) (lf 16577454247) (lf 1794139) (lf 3227907)) (node (lf 1319065) (lf 292768064666468384) (lf 53332622934048) (lf 3178821))) (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 101716168335497) (lf 745539) (lf 1957999)) (node (node (lf 13892968591) (lf 17046683715) (lf 13892968591) (lf 13892968591)) (lf 26941055115281) (lf 15101206673) (lf 2056315)) (node (lf 17593863946260) (lf 106115288604825) (lf 123709890978005) (lf 3195157)) (node (lf 123705863905425) (lf 565315) (lf 57731139018789) (lf 3342667))) (node (node (node (lf 2617434119) (lf 17046683683) (lf 2617434119) (lf 2617434119)) (lf 385059) (lf 6241755205) (lf 16040960209)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460905) (lf 119311307415701) (lf 140754267504860)) (node (lf 155037179789339) (lf 35738222026805) (lf 1826911) (lf 3162407)) (node (lf 88253503491431971867082756) (lf 15369674949) (lf 61029808365639) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 116560312827956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094009381) (lf 6376005711) (lf 1007715)) (node (lf 29138736029701) (lf 33538661834773) (lf 999917878962176198) (lf 9445881521099197104318)) (node (lf 10805797007) (lf 17114341567) (lf 15101321431) (lf 3162419)) (node (lf 1368103) (lf 14430036103) (lf 7047274537) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 15771762704) (lf 1597573) (lf 1597573)) (lf 216195324652584968) (lf 1044953874766020804) (lf 2056427)) (node (node (lf 11611021453) (lf 14362001475) (lf 11611021453) (lf 11611021453)) (lf 16040468655) (lf 15101206735) (lf 2007269)) (node (lf 14295408773) (lf 135252279705766) (lf 549490837760466970) (lf 3318163)) (node (lf 10805780625) (lf 141300197744825) (lf 8302034753247350751392) (lf 3293509))) (node (node (node (lf 11074117765) (lf 11274616867) (lf 11074117765) (lf 11074117765)) (lf 128105521160357) (lf 1679555) (lf 13503516619794991923246)) (node (node (lf 1771031555610981269512) (lf 125358553464916) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751783081) (lf 14698586323) (lf 2089211)) (node (lf 101715631349909) (lf 4094124083) (lf 14832853205) (lf 3277079)) (node (lf 319523) (lf 1630403) (lf 468429893160960036) (lf 3260753))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 876603) (lf 6241755149) (lf 17248919785)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 9002984002601856041108) (lf 69827243663455)) (node (lf 14698111123) (lf 1564735) (lf 69825498701911) (lf 3309863)) (node (lf 95119098552453) (lf 125907840311429) (lf 495453140528414790) (lf 3342691))) (node (node (node (lf 92919001325703) (lf 126455917625396) (lf 92919001325703) (lf 92919001325703)) (lf 3984766962290204639244) (lf 7449862223) (lf 2023669)) (node (lf 10182836929063844724740) (lf 32988906012692) (lf 1108007568553951430) (lf 17249067233)) (node (lf 12819062927) (lf 1564847) (lf 14967070935) (lf 3309875)) (node (lf 10847144907794593103878) (lf 127008023044231) (lf 128108608659625) (lf 3277179)))) (node (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (lf 468400752277356552) (lf 1044953874766020744) (lf 1941733)) (node (node (lf 13758734477) (lf 15301640259) (lf 13758734477) (lf 13758734477)) (lf 12819226767) (lf 14027448465) (lf 16443547829)) (node (lf 47830433718279) (lf 12416622761) (lf 14967070875) (lf 3211529)) (node (lf 15100813457) (lf 141300197695649) (lf 9445746396616225063072) (lf 3227975))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 1925327) (lf 16040911023)) (node (node (lf 2951695242168969035784) (lf 139652204838996) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12953460911) (lf 14698569875) (lf 17114816699)) (node (lf 828750302635262088) (lf 8254906427) (lf 15101305045) (lf 3244315)) (node (lf 29140078370853) (lf 55531042086981) (lf 9003074085041039229124) (lf 3195229))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 14832738501) (lf 15638077617)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 1482931) (lf 52232641372183) (lf 69827176546398)) (node (lf 10403094669) (lf 1432213954964701230) (lf 12913153249393756520526) (lf 3244331)) (node (lf 125905424130181) (lf 56630687948871) (lf 495452590436827174) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 12885450816) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 14027448463) (lf 2007219)) (node (lf 99516071190675) (lf 828761849185206420) (lf 15101272279) (lf 141304358772929)) (node (lf 122058542678158) (lf 1581121) (lf 17114587351) (lf 3244349)) (node (lf 15503532199) (lf 13356277897) (lf 1908965) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x138235ac60f0d69 0xc62474c3df0aaa 0x4ba188c3110d0e 0x19fc184431981e6) (w 0x4540f082ff85fe 0x23b616f831491d7 0x23be08a81db05fd 0xd961b2836d04c9)) (q (w 0x1b3a1b6c4630141 0xbda367c6d30cf2 0xcac18146d381e6 0x118c22f816a91e3) (w 0x170c33d85c891e7 0x8bc11583a08b87 0x23d615180b08b93 0x23de34386910bc5))) (q (q (w 0x23e62b985690889 0x134e26d867d09a5 0x136e34c86b70d91 0x23ee0a8810302c9) (w 0x13be277868509e9 0x23f62b584f587ce 0x46c47fc3d109ad 0x1d563f487549203)) (q (w 0x22da481c61f10e9 0x1a0436449058c3e 0x24260cd8146920f 0x242e196832b10a5) (w 0xd8e1b1836b04c9 0x175a486c199028d 0x1be4366490f8b46 0x1fd43d349118d6e)))) (q (q (q (w 0x28c21987291227 0x1b3248ac0070002 0x1a6c48849178d6e 0x15d437f85989233) (w 0x247637b89169237 0x247e28585091169 0xc42490c3ef00b9 0x24960ff892386f6)) (q (w 0x249e353837b0629 0x24a642986031111 0x16fa495c6031059 0x24be1e7892d8c3e) (w 0x24c6192832710a5 0x24c440e83231041 0x24d649388909267 0x13c249bc3ed09e5))) (q (q (w 0x155c2c849398ade 0x207419488209277 0xf24268493d9216 0x25062858886927f) (w 0x1b2a4a1c50b11a9 0x236c13249458d6e 0x13ba4a3c1d503ba 0x1aec1a6494987de)) (q (w 0x25362f588cc9297 0x48239ec7f50e79 0x63c0bc494f8e6a 0x254e085813e92a3) (w 0x42c4aac18f027d 0x2566161826492af 0xeaa4adc3c909a5 0x69409f495d859e))))) (q (q (q (q (w 0x2586256859e92bf 0x1ce24b1c61f0d9d 0x9fc13247178e2e 0x21a419788508e73) (w 0x1a64437490b9216 0x1abc37149658d36 0x1d8c3e787ac92cf 0xc5a4b4c2590866)) (q (w 0xb8c181496b83fa 0xb3c1d1496d820e 0x25c61f7801c92df 0x1b324b9c3570629) (w 0xdbc1d449758d36 0x149436649778332 0x96438d876492f3 0x25ee35383148ecb))) (q (q (w 0xd9c4bec1fd0621 0x26061b7817e92ff 0x16da4c1c2e70629 0x1aec13249858ce6) (w 0x26260c78140930f 0x262e085810d10dd 0x26362a5869909a9 0x263e190832710a1)) (q (w 0x116620e8459083d 0x48439dc71b0e75 0x264e13c82649323 0x1b3a4cac32710c5) (w 0x26662a689978c4a 0x3924cdc3ef09e5 0x267e173899d82a2 0xb9c00e49a1820a)))) (q (q (q (w 0x269635585e69347 0xc0a4d3c1f90621 0x1a6408c89a985be 0xdce1b982649357) (w 0x21a24d6c3670629 0x25c24d7c8730362 0x168c2db4971876e 0x26ce30c86ce9363)) (q (w 0xb3c4dac7030755 0x26e62b784ee936f 0xc5a4ddc6b10dc5 0x90a4dec6850d26) (w 0x1a9c18b49bf858e 0x1d8e3b182589383 0x270e2fe82010485 0x192a4e2c54512e9))) (q (q (w 0x268c18b49c78906 0x268e0ff86ab07e2 0x120428c845f0889 0x1b224e4c59d0b3e) (w 0xb3c1d449cb8cfe 0x189c163866c939b 0x6842ba8980939f 0x69408581489303)) (q (w 0x274e356831693a3 0x275616f869b0605 0x275e30282cf0485 0x1a524ecc1a50755) (w 0x15244ad451b8a36 0x2776044814093b7 0x160a0a4c1090291 0x5e424089df8a3e)))))) (q (q (q (q (q (w 0xf3c2e249e182fe 0x2796360869493c7 0x18dc21989130fc9 0x27a60de821893cf) (w 0x1c3a4f5c6b70dd1 0x4c3af89ed8fde 0x27c629284d893df 0x10cc00989ed0f51)) (q (w 0x27ce227858a93db 0x1ea24fac68d0de5 0x155c27049f78fde 0x27ee0c5859293f3) (w 0x27f60aa85390a45 0x1c624ffc0990195 0xb8c07247198e36 0x1c9c3f887a48e37))) (q (q (w 0x1a52047c08f0866 0xef42df472785ca 0x40c4ea4a01898e 0x28160e282189407) (w 0x2752503c2e504c9 0x1ae434a4a09822a 0x28360de82f89417 0x198a507c3610749)) (q (w 0x992508c66b04f6 0x64c1d54a138d7e 0x1c443878012942b 0xa6414983a68e1f) (w 0x285e0a9817c8e23 0x279250cc06d0265 0x1d943f649e58976 0x81450383149437)))) (q (q (q (w 0x287e07384cc943b 0x1a52510c2df0601 0x99450e82e5068e 0xb7c43d4a23840a) (w 0x289e0fd8264944b 0x992514c3570dc1 0x27bc12c4a2b82a6 0x28b60f18a2093df)) (q (w 0x962517c67105ed 0x1ea4219475f8ebe 0x28c60aa85228f53 0x34a519c6bd0af2) (w 0x3cc17c4a358322 0x28e604b8282946f 0xc1a51dc09102d9 0x18ac2e04a3d85ae))) (q (q (w 0x29061de84ca947f 0x131a521c6710dc5 0x1c240094a458a52 0xda437547098e16) (w 0x284e30b8a128e17 0x291e0da81b9146d 0x131a524c54f0b1d 0x6741d04a4b877a)) (q (w 0x293e0aa8444949b 0x1baa528c2e50699 0xd6450d4a538d6e 0x1b7c37182910c6e) (w 0x29563f887449437 0x1bca52bc3d90b89 0x3bc09a4a5986f6 0x29760a8816694b7))))) (q (q (q (q (w 0x33a52fc097019d 0xf642694a61859a 0x216c2ab886694c7 0x268625c89a094cb) (w 0x1642533c1ff10a5 0x152c26a4a698306 0x29b60aa816694d7 0x5ea537c18f0285)) (q (w 0x12d42784a7181be 0xd2c1a4869494e7 0x10cc48987ca8693 0x2c2489c5630697) (w 0xacc1c94a758536 0xdec4fa892694ef 0x29ee036880e94f3 0x5fc0be8485149d))) (q (q (w 0x165a527c3b711f2 0x2142104a7d8ade 0xbe433985b494ff 0x1a3413c83009503) (w 0x342541c27b0d96 0x15ac2764a858152 0x74c52a875a950f 0x15942764a5584b2)) (q (w 0x12f42794a898976 0x15d43764a8b8d5a 0x2a3e2d185d8951b 0x1ecc3c8c7f50f21) (w 0x2a4e0f583009523 0xc5a12ec25d05c2 0x9f40b64a9580b6 0x18c43198968952f)))) (q (q (q (w 0x2a6e2d385e29533 0xc5454a82990411 0x99254ec4f3062e 0xeac16582bf141e) (w 0x1504250859e941f 0x21b443d88f8953f 0x2a862b7859c91f3 0xc5a0a4c0850291)) (q (w 0x2a41524aa383de 0x1b343468302954b 0x132c29280e7154f 0x8141894aa9898e) (w 0x2ab61de84689557 0x992557c5450d99 0x54c1a64ab186c2 0x2ad627c8a729567))) (q (q (w 0x264a55bc61f0d95 0x15c2f24993852a 0xc2417089929573 0x4a184c3ab0606) (w 0x1aa42f247198e32 0xc5a55dc5a70be6 0x81c18b4abd80aa 0x2b06054817e957f)) (q (w 0xdca561c0a501a1 0xa6418b437386f2 0x994562c2df11da 0x23b2563c6810d76) (w 0x14942644ac98d56 0x2b361ab83109597 0x168c2ed4acf83de 0x2b4e35786d095a3))))))) (q (q (q (q (q (q (w 0x2b561b486a711d9 0x1baa56bc0ab0919 0x17e420f4ad99426 0x1640644adb895a) (w 0x14f426a4add80aa 0x18841e585be95bf 0x2b8e2d385e095c3 0x284a572c3670621)) (q (w 0x2b9e37886ed0c86 0x1e4a574c8a50889 0x27de1e3843313ee 0x1bb2575c2df124d) (w 0xdd6509826506ea 0xc2434686110d95 0x1bc2184c3a50606 0x7aa377c6ef0d02))) (q (q (w 0x23d2378c03704fa 0xe41b648f58916 0x29d602c8a7486db 0xfe2325c6130c95) (w 0xeec2d443f9876e 0x13061dc84c08b53 0x23f21edc3b507b5 0x184c4e348fd89fe)) (q (w 0x2b5618e8ad4938f 0x23c2576c32115d5 0x182430d48f18216 0x1876304861c8c37) (w 0x7da0fac1b703e9 0x6e416e41f7836e 0xf1e1d783c685bb 0xf921f1c3b107c5)))) (q (q (q (w 0x6d40e743e58762 0x18e63058638839f 0x18da1e2c3af0789 0x18342d246378c16) (w 0x7460da81d08b4b 0x24720e9c1b503a5 0xcac4e84aef8d36 0x270e03d89c293a3)) (q (w 0x28fa4f1c69d13c5 0x1a7452b4af18d2e 0x27261da89c894af 0x293a50ec6ab1439) (w 0xedc4d14a4f832a 0x2a663058a989347 0x2aa2511c6ab1445 0x1c540094aa98d36))) (q (q (w 0x1c3638680128e2b 0x962009c7130025 0x1d7412c47138eb6 0x9663b082588eb7) (w 0xb723aec77305b9 0x1dc416e47618eea 0x1dce3bb82dc8ee3 0xb723b7c76f05b9)) (q (w 0x1e9421942dd8ef2 0x1dde3d384328eeb 0x10ca3bcc7ab0865 0x1ebc21947a58f5a) (w 0x1e9e3eb85a48867 0x16923d5c7d50b49 0x1fdc35a45a58fa6 0x1ebe3fd86b48f5b))))) (q (q (q (q (w 0x1ad23e9c7f30d69 0x1fc439946b58ff2 0x1d3e3f8874e8e67 0x1f223cdc7f10f35) (w 0x1fc43f147c98fe2 0x1c4e3f887128fab 0x1dd23b7c7f10edd 0x1fc42d247758fe2)) (q (w 0x1cbe3fa872e8b4b 0x1efa3bec7f50ef9 0x1fd43ed47bf8fea 0x1c363fa870c8faf) (w 0x1dc23adc7f50eb5 0x1fd43bb47718fea 0x1f4e3fa87d28eef 0x1cc2390c7ef0e41))) (q (q (w 0x1fbc3a347318fde 0x1d4e3f787528e8f 0x1e7a3c9c7ef0f25 0x1fbc3ae479f8fde) (w 0x1d263f487488ebb 0x1eda3cac7e90f29 0x1fa400947b78fd2 0x9663f482588027)) (q (w 0x1c8a3bcc7e90ef1 0x1f3c3cb47238f9e 0x1e863e787a08f2f 0x1f123dcc7cf0f71) (w 0x1f3c38a47c58f9e 0x1e963e787a48e2b 0x1caa3c5c78d0f15 0x1e343a6472b8f1a)))) (q (q (q (w 0x1d063c687408e9b 0x1c923acc78d0eb1 0x1e343c247258f1a 0x1d0e3c687428f0b) (w 0xb723b6c78d0ed9 0x22b400e42dd8f1a 0x10ee21d801c8f1b 0x721dcc3b90039)) (q (w 0x20fc00e43b5876a 0x1f6e455801c8f9f 0x721d6c3ad0039 0xeec00e43b7876e) (w 0x10de21b801c8777 0x72220c4410039 0x228400e47e390ae 0x1fbe44a801c8fd3))) (q (q (w 0x723f8c8810039 0x226400e47f39162 0x1fde452801c8feb 0x723fcc8250039) (w 0x21b400e47fb913a 0x76404801c904b 0x111200dc01b0889 0x642224017802e)) (q (w 0x1116191897e8033 0x1eaa3d3c1bb0f4d 0x6ec2d247ab8376 0x202634d8a828b4b) (w 0x2a7241fca1d0621 0x19cc17c48578d5a 0x22060e28a8090db 0xbd244ac1c50b75)))))) (q (q (q (q (q (w 0xee244cc1c5130a 0x135426984b907a2 0x27ba44ec6990a7a 0x1792450c2db05b2) (w 0x22ae0ff88a58d56 0x270c120827903d9 0x25ea456c2010bfa 0x181420f48b186e6)) (q (w 0x11444b4497f895a 0x16d42db860904da 0x28760ed8304930b 0x26f64de81fd0771) (w 0x23da540c49d0b29 0x178a47bc63b0bf6 0x2a7631d8a8383fe 0xbd2579c06d043d))) (q (q (w 0xb245584af5838a 0x2ac61d583a5057a 0x2bde3568add062d 0xc0257cc62f0dc1) (w 0x9741708afb8076 0x202414a826504bb 0xc2618483ab074a 0xbfc57ec6f102d9)) (q (w 0x2c060de85b695ff 0x1b3c366827b130d 0x7c40f989ee930f 0x2c0e35b86ec93df) (w 0x7aa184c69b0611 0xc0c01d8b0584fe 0x1b3c366868d0602 0x2c260f78218960f)))) (q (q (q (w 0x1dec1aa4b0b837a 0x9741814b0d8e26 0xaf4132425d85c2 0x25c13242c98592) (w 0x29403a80c8961f 0x26ee2a989ba9623 0x13ca589c1030fdd 0x1cdc0914b158d16)) (q (w 0xb845594b178026 0x2c661d382c90d76 0x2c6e0db81b50431 0x1ae42bb84bb13f9) (w 0xb8c25e80e493fb 0x2c7e0818151163b 0x3c4075804f162d 0x2c6c09a8133043a))) (q (q (w 0xb7c18e89ac9643 0x39c26549ad8d5a 0x2c960c189b49647 0x163a593c527098d) (w 0x862594c5270aa6 0x1a945814aa39546 0x2cb62bf86f29657 0x39c597c1bd060d)) (q (w 0x16dc599c2df1663 0xebc1d9889f0996 0x2cde293858e966b 0x135259cc6bb0d99) (w 0x2cf608c8b3b89f6 0x2cfe25a869b0a96 0xf125a0c27903d5 0x2d0e2d985b5038e))))) (q (q (q (q (w 0xc7451081bd1545 0x1dd43de852c9547 0x1ab416f8aa2968b 0x2d1e0c888049547) (w 0x1b425a4c2751619 0x46c1d64b4b8a96 0x151c49f4b4d820e 0x6400d87f0969f)) (q (w 0x643f94b51802e 0x34a5a9c8e7002e 0x2b0a5aac0910102 0x2b2c3684ac380ea) (w 0x2d661b783a696af 0x1acc1ae4b5b8df2 0xc741d04b5d8f16 0x29404b80c896bf))) (q (q (w 0x2d8e18e831496c3 0x2c925b2c9ad1111 0xd9c5af4b25863a 0x6ec2da884696bf) (w 0x64c5a34b67836a 0x12d427d84f096d3 0x12d43508b3c96d7 0x16ec03583c496db)) (q (w 0x15f42774b6f843e 0x2406350890096e3 0x2dce144828b0dc1 0x1b925bac3af098d) (w 0x2b725bbc2890516 0x1d40528921012e 0x2d5458c87f306c6 0x239c40c87030962)))) (q (q (q (w 0x1be44a24b79963e 0x2c7c56187f096f7 0x26b440284b116aa 0x6240c182a716fb) (w 0x1abc57c4b7f830e 0x6dc027870895f3 0x3ac2d881330436 0x1324263806d01e2)) (q (w 0x1f643ef87b9092a 0x163c226846f0c3a 0x9b45bf8b750b26 0x2dfe31383628b63) (w 0x1c0c3348b818c22 0x1c0c1d34b838962 0x2de65ad8b78970b 0x61c0c4818316f9))) (q (q (w 0x183c30586e096fb 0x2e260738134970f 0xb7c0de8213060e 0x94c30689851717) (w 0x2e363d9877704ae 0x86c597c2df165d 0x3ac2198719009e 0x4d4099888d01ce)) (q (w 0x2e3424a806d0566 0x2e3e16f8306971b 0x194099804f0435 0x1b409181329723) (w 0x1c6439b87bb092a 0x2e3c0de8b910026 0x2dd426480e701d6 0x131c1e183bf16ce)))))))) (q (q (q (q (q (q (q (w 0x163c237869b0b62 0x16c61538b7d0b26 0x2d6637e819316b1 0xad430e87d70ed1) (w 0x2e56136844d1727 0x2e5e3ba87d90c39 0x2e66304826d089a 0x2e5a5cdc06b0435)) (q (w 0x2be45c14b978c12 0xe9c365880b06ae 0x2de434d8703167e 0xe9a57cc1870306) (w 0x1844381862706c6 0x220a57cc18315f2 0x2be657c8189167e 0x1b7a5c1c26d172d))) (q (q (w 0x2e7633785a30c6e 0xad41258269130a 0x2e7e3bb87690fca 0x2e8615a87130ecd) (w 0x2be25d1c02d0b75 0x1ec257cc5b1054e 0x2d0a5d2c4950eea 0x1ecc3c887770766)) (q (w 0x9b430e4ba7892a 0xf1438c87989753 0xc0a5d5c3af005a 0x3ea5d6c2df063a) (w 0x2d0a5d7c7090e5a 0x1f5c5d48ba70c1a 0x2e9e24a87b30f22 0x16ea552c3771549)))) (q (q (q (w 0x11242268bb19716 0x2daa5d9c69b174e 0xacc4418bb58d5a 0x11bc2a785531766) (w 0x2ede37a89ea9767 0x1bd45dcc37b1605 0x153c3568b6b117e 0x2ef601681349777)) (q (w 0x16c44d68bb31775 0x16c657c858f0b26 0x28f633a81bd1479 0x48c306873b0865) (w 0x16d257ccb910b6a 0x1bd45954bb38c1a 0x2efe3ae875e9777 0x18dc3704bc18676))) (q (q (w 0xc741b483a29787 0xcdc33a4bc58dfa 0x18dc2d18674978f 0x6dc0da821a9793) (w 0x2f361df84c69797 0x2d6a5e7c7b90929 0x2a4424a4b5b833a 0x2f463548b6a9523)) (q (w 0x2a3a5e9c0510bb5 0x2de25eac28b050e 0x4d25bcc819033a 0x16d25ebc06b01e2) (w 0xc7417f4bd98b46 0x2f7623b85d697b7 0x1e641e24bdf88e6 0x2ef60358bbc97c3))))) (q (q (q (q (w 0x4d409980d70e31 0x2eb25f1c213038e 0xec0f54be58d36 0x2f4e0278bd297cf) (w 0xdec352857f0dd9 0x16da5f4c8910d6e 0xf125f5c1c7005a 0x2e545b34bed8892)) (q (w 0x168c2d94bef849e 0x2e8e0e38ba297e3 0x1f843848be31735 0x1a6c1834b9b8fb2) (w 0x1a6c5104be385be 0x2fd64468bf3863a 0x4d45fbc0e717c5 0x10ac213849497f3))) (q (q (w 0x190c1bc8a5297f7 0x6f41098bf886f3 0x92c22a8b9697fb 0x16ea5ffc9850b6a) (w 0x14b2600c44f08aa 0x1c3c3e18c0381d6 0x1b82602c7a90ef2 0xad431b824b06ba)) (q (w 0x1e243b687eb16e6 0x1de421987a50cde 0x2e0c5ec85b50c1a 0x14442c48bfd1802) (w 0x1c0c43f476d8ab2 0x2e422b808e97fb 0x71c5fa8b170096 0x2be2047c0d7037a)))) (q (q (q (w 0x35c0478c011706 0xabc09981351796 0x14442ac876d00da 0x2b72047c5890b0e) (w 0x4543f88203161e 0x201434d8b1f171e 0x23b418d831d111e 0xccc35986e306ae)) (q (w 0x6d41348bf51742 0xb7c35682a7037a 0x9b45c942af96ee 0x2b76356831a8edb) (w 0x3743864af985be 0xad45d08769067a 0x374293814e867b 0x1cf43c8870d078a))) (q (q (w 0xcf4125835d0f0e 0x194096812b16ce 0x2be40f7821b00d6 0x19bc30686e306ae) (w 0x1db42da85bb0ce6 0x60c0c382af1802 0x11c45e440dd96ee 0x1f5437186df1782)) (q (w 0x4d43b386b301ae 0x2fd415a8ba10266 0xbac0de82690426 0x1e445f6414f96ee) (w 0x18dc5cf87e50a4e 0x18345de86df08e2 0x2f642da85bb0cde 0x2ddc5ca8bef029e)))))) (q (q (q (q (q (w 0x2fe20a7c5910896 0x19bc5ff42af80da 0xc6c1ab89bb0dc6 0xabc0de821b03de) (w 0x53c03684911796 0x23c5bb80dd0b22 0x23e2d886ad05be 0x1e541e240dd97fa)) (q (w 0x16ca0a7c52d0f86 0x1b32157cb43098a 0x1cf6183833d8d1a 0x1d9e3ec87330245) (w 0xebc1d989b30b65 0x16c429280dd011e 0x37622a8b82811f 0x1a6c3b4c1891715))) (q (q (w 0xd643f28bc28edb 0x19bc30689690eee 0x1f5660085b517b2 0x156406e8b670eda) (w 0xab415485b10a22 0x1d943f04af9811e 0x1b7a587c6091752 0x3ea5a1c60f0c16)) (q (w 0xd644dd40fb8a4e 0x286a06ecb0f01ba 0x3742da8bd90cde 0x2c3c2da40dd9686) (w 0x1b9436f83590cde 0x37622580dd08e2 0xf142628123025d 0x1f643ef87330f2e)))) (q (q (q (w 0x6ec5b385b71752 0x2e4406e8005001e 0x2be42c8844b0ed2 0xaa40c485b10d36) (w 0xaba57cc08f055a 0x1acc37086370b46 0x25a43f2879306b2 0x1b8a5c5c7770f52)) (q (w 0x4ca5c9c3590d66 0x16cc1098ba90ece 0xebc1d984250b6e 0x62457c800d0022) (w 0x1c0c448408f811e 0x144448947678dea 0x2be65b688829227 0x2e7e3b389ad17d1))) (q (q (w 0x1cf25e1c4550b65 0x13140a7473d8d36 0x2e7e0478b9e829f 0x17e45e4c3ed0bc1) (w 0x168c5e94bef8c76 0x1ddc30682ae97eb 0x1e443eb80fb1752 0x3ee24a87b30e5e)) (q (w 0x2e7a157c1bd17ed 0x18345ff472f8eda 0x1db660085111226 0x1f5c1e28ba90b75) (w 0x125407587b30f22 0x30043b6859101f6 0x3ee099806b025e 0x1f7c5cd87c51805))))) (q (q (q (q (w 0x10ac0a785bb1752 0x4bc035821101f6 0x3ee6008b910266 0x2fb430685270eed) (w 0x1f5c5d485bb0b6a 0x300424a87b30f22 0x1e465ec81f6829f 0x1c343f087511752)) (q (w 0x86c09a80d70e32 0x1db40a785909227 0x1db6258841a829f 0x238c40c85f907da) (w 0x2e6c35b86d09737 0x1a6c29284cb077a 0x2ea43ef87c50a5a 0x1bd45cd4bf78c32))) (q (q (w 0x30045fb85bb077a 0xef448b8b9a97ef 0x1a6c36786190b76 0x11cc5fbcad117ee) (w 0x2fda5fcc42b0a4a 0x10ac5fc859108da 0x17c1088129029e 0x30045c885251226)) (q (w 0x62415982a901f6 0x1d3c0fb40fb85d6 0x2ea42d1814f8fb2 0x2ef410d85bb0b6e) (w 0x2e4460080fb00d6 0x62404785b10e5e 0x1b2207dcb9f0552 0x1a6c37a86b70c32)))) (q (q (q (w 0x1cbe4278b670423 0xecc45782110b65 0x23c39780fb075e 0x1b7a047c5b10a4a) (w 0x3ee2ac859108e2 0x2cf2108c6091765 0x2db444945b1896a 0x244e16f8b628e5f)) (q (w 0xed259ec0d7175d 0x26b457c4b63807e 0x2c1658286ce96db 0x2d5406880a50fd1) (w 0x3ac09a805f0322 0x2cc409a4b9f81aa 0x2e7a598c0651722 0x227c4238b170962))) (q (q (w 0x1bc451a4b9f97ae 0x17c07383070962 0x2cc45cf8133025e 0xa9c10582b31022) (w 0x2c125cfc2df0d36 0x2c165f987031412 0x2e7c4448bb3863a 0x2cfc45b85250416)) (q (w 0x1b3c5bf8b18967f 0x61c44488110e06 0x149459f81830312 0x22da58cc08f11b6) (w 0x3ac2644b3f976a 0x1a6c5988b16973f 0x2f5c44f8847173e 0x131a5cfc2df0312))))))) (q (q (q (q (q (q (w 0x1ed424a8bb58892 0x4bc03280eb0e1e 0x227c4238b9f0266 0x6245eb846f0566) (w 0x163c2c9854f167e 0x643f44b3f8312 0x2d925cfc0170036 0x23e0478b19167e)) (q (w 0x1e4258cc0fb06bd 0x70413a82191722 0x1e1c3c4875b0eaa 0x2c6c58647919636) (w 0x2cfe1c88393066a 0x2dbc0fb87590f31 0x8646008b9117b2 0xe4c59f81c104ea))) (q (q (w 0x71c035821e967f 0xef427d84d096df 0x22ec2d9869b096a 0x16425dec6090c1a) (w 0x16425fbc51117f6 0x14b4211844b0ac6 0x1f243db87c517ee 0xd543bd87810f06)) (q (w 0x12d427d893697ef 0x8740368bf697f3 0xbac123835b051a 0x2cfc1c98391066a) (w 0x2ef629282eb177a 0x7dc3a88b190eed 0x2f642da866f1722 0x2c340e082750432)))) (q (q (q (w 0x14a419a8b1b0f22 0x36c33a47918a4e 0x13145988709025e 0x16cc34d82df0ef6) (w 0x183c126860d06aa 0x2c6c17587910c12 0x2cd23c8cb6f066a 0x17e420d4b198d36)) (q (w 0x1b3259ac4b11663 0x2fde35b8b918dea 0xef45cd8bff8d36 0x1b438480eb0996) (w 0x2a3c3bd805f00ca 0xd6c14683551642 0x2c643c882470522 0xcd458d852505d6))) (q (q (w 0x2ef45b783930722 0x13c59e4b19811e 0x2c6c10e8133026a 0x2cf62928b6c9643) (w 0x8725b6c6ad1225 0x2cf25dec31b03de 0x2943f74b3d9632 0x3445aa8c03963e)) (q (w 0x5b2603c4b105a6 0x82c5c786f1168e 0x3026036869b0a4a 0x106c101865d130d) (w 0x2941de892101a2 0x12c444784cb168e 0x40c3f883ef100a 0x1b460480e7022a))))) (q (q (q (q (w 0x3026292869b00be 0x2cce09a8b33043d 0x3026047869b1812 0x3024551c69b1545) (w 0x2c6659e8b19011e 0x2be259ec2bf04c9 0x301c4054c098312 0x301a605c5b1180f)) (q (w 0x301e02f8c0b0d42 0x1494604c9ad1811 0x2bf45c74c0b9632 0xf6c32e841a981b) (w 0x3441498099130e 0xfbc25889210196 0x4543f880a500ea 0x201458f869b181a))) (q (q (w 0x61c0c48183111e 0x30461ab86e2981f 0x1aec59e8b79074e 0x25d430886270d5e) (w 0x24440c187030d9e 0x130c607869b030e 0x149458c85891816 0x16c44054b198416)) (q (w 0x2c84036819116f3 0x302e1758b6f0e5e 0x46408a8c0302fd 0x153c1ab8c0d16f2) (w 0x163c590806d1816 0x2be41c88b6f0e5e 0x2c64047820b05d6 0x2be64478b508e5f)))) (q (q (q (w 0x301a397c69b0e5d 0x2c84036880b0352 0x6a644982eb16de 0x16c6397808f0b62) (w 0x1cbc2d886a10351 0x1c3c3da41a9811e 0x1b4264849501d6 0x2f5c5998b7500ca)) (q (w 0x164c2c7846f176a 0x2c6404785b19636 0x30240d4c69b0352 0x130c1058c0e8e5f) (w 0x2d462ac86e29643 0x6a439789ad1641 0x2fb42248a908353 0x16ec1468b488e5f))) (q (q (w 0xcd458d82190422 0x10a41ad8b0c9523 0x1edc5fd84950ac6 0xd543bd87810f92) (w 0x11bc58d8a910382 0x2ccc036872f066a 0x2dbc17583930722 0x1a6c2c9858f08de)) (q (w 0x13ec27a8af88ac7 0x158c44185470a6a 0x6a4047858f0a9e 0x1acc37044f59632) (w 0x13d64d684f48e5f 0x16c23e4c64113d5 0x189c4a245b18d36 0x23c2d84a918d36)))))) (q (q (q (q (q (w 0x5fa27ac4f51632 0x9942be80ab06e2 0x14e416682c115f2 0x223c0c18b7d0a9a) (w 0x6a40c38189100a 0x127c06741a989ea 0x18bc51444f58156 0x18f41f9848c9633)) (q (w 0x2c862be80ab093e 0xc6a0d4c9ad0351 0x87433f8b4983de 0xeda599c3571666) (w 0x153c5dd4b798036 0xd5c5ff85250b1e 0x222404781890722 0x9bc52a4b7d8352))) (q (q (w 0xc6c03581ef0432 0xd6c35682df1666 0xd5c19a8b7d11ba 0x22240c483930722) (w 0x211c46c808f05d6 0xb2c1d341a98352 0x1bf41b7819315ce 0x2cce3f6863694ab)) (q (w 0x12c45aa8ac30fd1 0x204458f82d31587 0x23c55181a896fb 0x1a6c0c88c0c811f) (w 0xacc408813501ce 0x17c4444820b042a 0x2a8e35d8ab28353 0x236c586826704ca)))) (q (q (q (w 0xc6c102884711b2 0xd641ad839305be 0x300e46e839106ae 0x1aa417581a917fe) (w 0x17c444485ef11ae 0x64456141a9811e 0xacc4088b1f1587 0x13da603c5f1054e)) (q (w 0x17843478a499492 0x301c60186a90c76 0xbac44481a90a4a 0x235c1f686a90bd2) (w 0x6a604785f10bde 0x19b25b2c37f16c9 0x6a25bfc3a716fe 0x6a604785f116ca))) (q (q (w 0x6240c38b7d1111 0x23c2f881a90306 0xaa41568762811f 0x16443b480dc8353) (w 0x37615682a90be2 0x1f541098b8b0269 0xab415485f11706 0x1f5608c8b8e8ed3)) (q (w 0x2d963508c01037a 0x37428885590ed1 0xe441ad8b3e81bb 0x210c1758b6501ba) (w 0x17c444288c7112e 0xe423b4c6a10986 0x8142f14b3f86b6 0x11245d84b658c7e))))) (q (q (q (q (w 0x158c1598b99174e 0x163c2c9846f0aa6 0x1a845ff88cb0ed2 0x17c444288970986) (w 0x1e422b1c08f1186 0x3741c9839106b6 0x225c42185290d36 0x2e9206ec5f1118e)) (q (w 0x164c5da82b308de 0x2ca406e85b10b1e 0x158c4598bff1196 0x17c444288c7112e) (w 0x2c0a06ec08f1186 0x1a9c37a88c906e6 0x163c2a786f51522 0x158e04780dd0a4a))) (q (q (w 0x2e323b4c6f51521 0x22cc5eb85b1176a 0x232c2a9869b0a96 0x163c2c9846f0ac6) (w 0x225c42180dd0a4a 0x37604788c30be2 0xda45e282cb15cd 0x1fd22b1c6fd0d4e)) (q (w 0x232400d80170032 0x1e4618e8a148b63 0x2fcc3c8880917cd 0x374381831d17ca) (w 0xb4c59240dd8416 0x6244428187101a 0x266a047c08f01ba 0xdcc37640dd8d5a)))) (q (q (q (w 0x1e4635b86f51522 0x25a2581c1ef0435 0x1aec3684b259726 0x9cc02580b696fb) (w 0x1bf41b28ae68097 0xafc1b28ad8816f 0x18da56cc6fd0596 0x6745bf4ae78fd6)) (q (w 0x2dfe38182d30962 0x9925c5c3dd09dd 0x1aec2f285e1053a 0x1b3c36686270d12) (w 0x2e6635d86ca971b 0x2cac4f582a106e9 0x645b149eb9522 0x15642a987a49657))) (q (q (w 0x15642a987a8974f 0x18f41f485e69763 0x239c00d8b52978b 0x2f9e34784f696a7) (w 0x300e2bb857d15f1 0x164a603c5250b1d 0x2cf2604c5290926 0x2c0c18b4b3d8596)) (q (w 0x185c37488e69817 0x2a441b24c0f8c26 0x13dc34785e49827 0xf9c1f78b78982b) (w 0x240625a890096f3 0x107260bc3cd0841 0x107a60cc45907b6 0x107a60dc4b10102))))))))) (q (q (q (q (q (q (q (q (w 0x16a260ec0750962 0xd420b45a98c2a 0xf6c20b4035883e 0x2bee57d8302983f) (w 0x136e312854709b5 0x308616080a9019d 0xdf6321837d0dd5 0xc0a555c3771555)) (q (w 0xb8c1834c238232 0x309e5ea8390984b 0x1642614cb751125 0x14c1f14bdf97be) (w 0x11c423685d69857 0x2443f84bdf97be 0x30b606880d3014a 0x1fe039807f0fe1))) (q (q (w 0x18e2617c2d70ce9 0xac41c94c318fca 0x2fbe3528bee9867 0x133254ec5fb1539) (w 0x176261ac3c301e2 0x1cdc0904c378c5e 0x125c2ce4c398026 0xa7c0584c3b8ae6)) (q (w 0x294a14fc17d02f6 0x1c043644c3d8d4e 0x310629e84d2987f 0x1f8a621c3690749) (w 0x1aac55f4c4582a2 0x1a8c31d8ad8957f 0x24e6280893895b3 0x19b255cc0551571)))) (q (q (q (w 0x5c3f14c478c42 0x310e37c8c429893 0x283a625c6f914a5 0x1e41dc4c4d8e06) (w 0x314617187e2989f 0x312600d80191891 0x314e384878f078d 0x170262ac1830b1d)) (q (w 0x1f8a62bc62303c6 0x170262cc0fd0212 0x1f409f4c5b8b4e 0x40c3f14c5d8212) (w 0x31860f7831098bf 0x1322631c54b1221 0x9c45cb4c6581e6 0x12d42684c678b6e))) (q (q (w 0x14141e784d098d3 0x31b629e86ce98d7 0x5fa637c4ad0cd9 0x2ac2638c31100b2) (w 0x45462f4ab18366 0x31ce256859c98bf 0x14442644c7589fe 0x132c09484e498ef)) (q (w 0x132a63cc3af0762 0x31f61d78c7b81e6 0xebc18e87031551 0x2572554cc7d10d6) (w 0xd144c94c7f8652 0x31d2640c3ab074a 0x1c1c0d68c758ade 0x134401e84d49907))))) (q (q (q (q (w 0xa8e151817e807b 0x1652642c9f9115d 0x134a643c4ad09fe 0x227a644c11707a2) (w 0x9643d64c8b879e 0x1c04259859a84b3 0x5040448806991b 0x32461f485e0991f)) (q (w 0x1ba2649c5f10b6d 0x27e2374c6a30c76 0x1aa45e44c958762 0x32661d884e4992f) (w 0x326e00d80170759 0x11fc0bf4c9d893a 0x714649447f8b3a 0x135a649c3b3075e))) (q (q (w 0x79a64fc69d079e 0xb3c4bb4ca184fe 0x328e0cc814292ef 0x24da652c08d0289) (w 0x1a5c36649378d52 0x3272654c6f9194f 0x320417f4c9d894e 0x16f62de84d89903)) (q (w 0x224a655cad11145 0x16043774cad8996 0x1a645a54caf8c82 0x307e01a8c1e9697) (w 0x12b427f8cb18c4a 0x12b42cb4cb398de 0x32de35b89c4996b 0x50265cc69915bd)))) (q (q (q (w 0xc6084816d0062 0x277265dc1890b1d 0xb241d34cbd832e 0x33061598390997f) (w 0x13ba64ec8a91939 0x187c2e04cc387ea 0x331e0ca8598998b 0x16fa664c54f0b29)) (q (w 0x1a645a74ccb879e 0x333625a84fb169f 0x29ae34c810d14d5 0x502667c4b509fa) (w 0x512668c3af1646 0x5021cfc141073e 0x149462a4cd380f2 0x33562be894898ab))) (q (q (w 0x1a6c4498c7d10d5 0x18645a54cd78d32 0x336e34586cc99b3 0x252266ec0e7193d) (w 0x224a66fc56f09fe 0x338607384cb021a 0x338e292853f1851 0x19b2672c4ad0b35)) (q (w 0x1b409a4ce7859e 0x2e265c484d499d3 0x129c24e80191939 0x187c364859f0d72) (w 0x2c7264ec8a90e02 0x12e426a4b1d81fe 0x326e00c8c9a99d7 0x326a5ccc61f1731)))))) (q (q (q (q (q (w 0x169c2e24c9b9152 0x33be2b9859699db 0x502678c7050d99 0x1a5c55b4cf380be) (w 0x318e34c8c62956f 0x153c270856f112d 0x23420f4cf58762 0x1aa41f685e699ef)) (q (w 0x33e625d84f08bcf 0x24da67dc1010759 0x44467d4cfd897a 0x12ac04c80d299f7) (w 0x340635b8ab699ff 0x340e336847d0cc9 0x27aa1bcc6f506f1 0x152c26849eb8dea))) (q (q (w 0x17fc1e784169a0b 0x170a683c3e70932 0x1e421d4d09837a 0xebc2f585b29a17) (w 0xf3c6344d0d8766 0x2a2c685841c98d3 0x342e4548b791936 0xeb417380fd01c9)) (q (w 0x12ec27880dd0a3e 0x1082685c6ad1a16 0x2ef2685cd0b0946 0xacc0c5839106ae) (w 0x2ef449c889a977b 0x215c2f7832510fe 0xb9c25e89371146 0x1e442a8807075a)))) (q (q (q (w 0x342c02f808d0112 0x15dc27848578d5a 0x342e3568bbd8976 0x11e468584a31935) (w 0x215c0428421083a 0x32b60898cac90af 0x135e34e810d09ad 0xeb2685c6970b7d)) (q (w 0xb9c02a85c50066 0xc54188867f0d22 0x344617383169a1f 0x32862e28ca10b7d) (w 0x2674689c67d0d1e 0x21403c83ad05ce 0x4e619083270272 0x26224cec4ad0841))) (q (q (w 0x34561d784cb01ce 0x4e468a84d71125 0x344c088898889af 0x4e468a889309ae) (w 0x283209cc321064e 0x1a440a285c501ce 0x249c68782d70cfe 0x27e445786a706f6)) (q (w 0x215c44b81390762 0x155c57688ae89af 0xec426b886b09c2 0x135e44d8857112e) (w 0xebc0cd8ce10285 0x32b209cc13909ae 0x90226bc3af01ce 0x1e40a3485783fe))))) (q (q (q (q (w 0x32b60d381429313 0xc6a09cc5ff0271 0x62c1c94ce186f6 0x22a41b9883e9a1f) (w 0x342e13f8d0a9a27 0x28aa68ac503112d 0x1bcc0be8d0b0c8e 0x1a5c35b818f0b8a)) (q (w 0x169c35588a906f6 0x4e2323c54f0bea 0x191c2704a2b8a06 0x191e1d88a2b112e) (w 0x22bc09c8c951a29 0x142c44d46478c8e 0x191e09c86471457 0x2b72685c70112c5))) (q (q (w 0x19d444b8d1785ae 0xd5c36e86d909c2 0x313268cc3b30762 0x1bd43644d1b864a) (w 0x347634b86b70c3e 0x1adc68fc6a714b1 0x175c457854f0c5e 0xecc1d889f909c2)) (q (w 0x1bcc32685be9a43 0x1a3433f86910dda 0x153c353837b124e 0xec44fc84e1115e) (w 0x17a42f78855064e 0x140c44d88971a42 0x191c45181390a16 0x7bc0ff8caa8273)))) (q (q (q (w 0x22bc31d8a788c8f 0x1384355854f0aae 0x248a53cc3b11146 0x27e456888af03de) (w 0x29e4655c5eb0762 0x215253cc139113e 0xc9c4358d239926 0x227c53c8d258642)) (q (w 0x152464d4a798272 0x13cc24084d30a32 0x13f435684b509e2 0x1342240ca79112e) (w 0x15c33f814718aa 0x153c2408cfb152a 0x13f425a84f109e6 0x29e444b8d250d5a))) (q (q (w 0x348a240c139113e 0x27544358c55811a 0xebc26580e7028a 0x215267dc8931a4a) (w 0x17ac2f888a303fe 0x12042818cfa9a4f 0x4e444f8a79112e 0x12b404684208903)) (q (w 0x4e444f85f110aa 0x227a53cc4811136 0x28aa62ac13918aa 0x31544844a2b8902) (w 0x28ae51584811136 0x28ac62ac3271a45 0x29e2515c139113e 0x1a642684a798bd2))))))) (q (q (q (q (q (q (w 0x7fc18b4cfb8a7a 0x44c35083049a47 0x226c2858a789a53 0x6f417f44818902) (w 0xebc26b85b714f3 0xc8409c889f0766 0x4e62408a2b10d6 0x120608986a11351)) (q (w 0xc5a26bc3b10c8d 0x1ab453946478d22 0x227c62a81469457 0x66c2cb83cf081a) (w 0x33d429e85090272 0x1206190848094e7 0x29ce2408a7310d5 0x215419384d70621))) (q (q (w 0x4e41e7889f1926 0x333c44b44d786f6 0xec426b88af13f2 0x26a226bca731136) (w 0x135c43583210226 0x268c2f244d78d32 0xc5c45188550d22 0x227c69385eb0be2)) (q (w 0x17a409c83cf07a2 0x17ac6454a7389ae 0x4e453986ab1146 0x17c46454a7389ae) (w 0x135c539832710aa 0x149436844d78272 0xb7c34f830494e7 0x50c207813e860b)))) (q (q (q (w 0x51a62ac18f0272 0x322e2858147811a 0x3152656c50b1959 0x135c44983af1646) (w 0x1f22667cd2518ab 0x48464c45718ae2 0x3464e8501112e 0x131c29281250022)) (q (w 0x135c44983af034e 0x1f26667889f0d2e 0x1f2264ec33f0715 0x109429587bd0e66) (w 0xebc44d84c7085e 0x7da212c4d71126 0x149468e47c98ea6 0xebc26b8893098e))) (q (q (w 0x323a667cccf113e 0xc9443f81830316 0x31541d784cb01ce 0x323e26b8893084a) (w 0xbcc10f818f19e5 0xc9443f8c8f0726 0x132c073832710aa 0x21ac26b8893075e)) (q (w 0x225c2818c550642 0xec466788af13f2 0x27e468a4c8f884a 0x10941d88ccf115e) (w 0xacc40381a313ba 0xebc26580e7191e 0xc9c42a832510fe 0x109626b889318aa))))) (q (q (q (q (w 0x326c25f815701c9 0x5041ff85e10c7a 0xc2c10383ad01fa 0x169c35583cb0bd2) (w 0x227c1e985ef1146 0xc9c42a84250be2 0x3342072c13918aa 0x135c44985e507fe)) (q (w 0x228c2d386ab0bd2 0x10942f8889f0bde 0x4e462a832710aa 0x3212072c18f01ca) (w 0x226c44b85e10c76 0x394285850307f6 0x227c45186ab0b4e 0x10942f485f10bde))) (q (q (w 0x4e462a832710aa 0xb9c1d640e58762 0x22ac0ef831b07e2 0x9fc68983310446) (w 0x169c2fa85c50b7e 0x96209cc6a701ca 0x99419c8351050a 0xb5c172867505ea)) (q (w 0xecc453883d1152 0x88c1984157885e 0x9fc0ab897b0636 0x3942e285bf037a) (w 0x22bc35382eb06fe 0x18bc0f785de82af 0x1a2434886f30636 0x96635383b30762)))) (q (q (q (w 0x180c2ed833118c1 0x228c12c81570bd2 0x22bc1e7837b0272 0xbac1bf83b313f2) (w 0x3941d884e10a9e 0x226a09cc69d112e 0x224c09c81578a0a 0x4e6072882318fa)) (q (w 0x22bc1bd88f70635 0x7fc282889b13f2 0xec463e88930d56 0x324c42a80e51046) (w 0x49c19f838c8617 0xd3c16c82f70cea 0x72c0fa87510eb6 0x2b442eb85b7051e))) (q (q (w 0x324c18588a30bd6 0xec42728139113e 0xebc00688a7107a 0x225c07288230766) (w 0x1b5c68f88ae8273 0xc2e317854f0d5e 0x2f041c68337177d 0xcfe00888a7107a)) (q (w 0xab41c88d1906bd 0x1dc43aa878703ea 0x3419f824b0ec2 0x3614781ef0022) (w 0x226c26585051125 0x19d40068189024e 0xec42eb85db0616 0x39441183b3075e)))))) (q (q (q (q (q (w 0x155c0ab8892801b 0x249c07388af0996 0x227c18f81dd060a 0x342f785eb10aa) (w 0xebc1d884e509c2 0x4e443582df112e 0x463538ce0801b 0xacc0b68097100d)) (q (w 0x39c093839119c6 0x141444984cb032a 0x215464a82651136 0xc7c1ab837706e2) (w 0xebc45483170636 0xb7c44b80e51046 0x228c355813910d6 0x26c1324157801a))) (q (q (w 0x5b40a88153075a 0x6540738ce302ce 0x22a4449850d0996 0x226a185c0e5075e) (w 0x81c185850513f2 0x225c1d88157040a 0xd320abc00d1146 0x284c1d683ff82b6)) (q (w 0x278c0f181e504ca 0xb7c45485a70bea 0x2cbc2db442586f6 0x2d34212889f0be2) (w 0x81c42a830b0d42 0x25ec008831f040a 0xebc0ab88af06f6 0x4e443582df0766)))) (q (q (q (w 0xec4272800d1146 0x4e627d800d912e 0x55e18f81dd0609 0xb0410f806d100d) (w 0x102c19f8667055a 0x1aec2df867504ca 0x187c36886890d5e 0x14941d988a90bfe)) (q (w 0x78c0de81891852 0x215427f889b060e 0x132c073800d02ae 0x21ac34f82df075e) (w 0x208c09c889318fa 0x175c0f8862f01ca 0x55c42a85ef0bb6 0x31f443583b30762))) (q (q (w 0x39441184cb01ce 0xc1609c8893075e 0x3944118cd7060d 0x16dc0de830b85be) (w 0xc1444f85eb067f 0x39c63e886b0766 0x39441183af0996 0xcfa182c1391126)) (q (w 0x31f4435833f8766 0x208c1d784cb01ce 0x109609c889301ca 0x2154217c31f13a9) (w 0x31f443584250be2 0x208c1d784cb01ce 0x109609c889301ca 0x9941d686bb07fd))))) (q (q (q (q (w 0xc2c18681e303ca 0x1794102820713aa 0x227c2d385f507da 0x39c18288a3084a) (w 0x31f443582df0996 0x3435681391126 0x39441183af1152 0x169c12c88a2801b)) (q (w 0x16fc13f80b68273 0xf3c34e88a913c6 0x27d400842598d4e 0x176c2eb81ef0c5e) (w 0x9642f485f51146 0x22bc1b386a70272 0x226c27089f90a9e 0xec427d8505112e))) (q (q (w 0x4e6006887f0766 0x96616f80e70605 0x1a7c2658305863a 0x4e44498c7d10d6) (w 0x21fc0728823075e 0x2aa44114139801a 0xebc2db430b81ca 0x2d3418143ff8766)) (q (w 0x349c42a89d700f6 0xc7435082df0be2 0xffc0de8a20884b 0x227c350831d084a) (w 0x22ba1ffc30b1126 0x32ac4fc88a3124a 0x13ec28288971136 0x21ac64988550646)))) (q (q (q (w 0x227c185889307fe 0xec4006887f0272 0x5c00d87ee801b 0x27e209cc8bd0032) (w 0xadc4ac43ff87be 0x7ec15d8242884b 0x135e355831283f7 0x1084241805707f1)) (q (w 0x1a8c2f046d7882e 0x1154288843291ef 0x25663548bf8924b 0x79a393c6ab0e4d) (w 0xa3c0fa497b807e 0x22aa4fac5d70bb6 0x126c56b4a138b4e 0x2b5e09585909553))) (q (q (w 0x992597c7030d9d 0x3d438c4b4d96fa 0x6c3fc4b7d81da 0x2efe41980170032) (w 0x2fe624b84a10031 0xc42614c3731879 0xbda61eca75064a 0x1a7463448a19142)) (q (w 0x31a6044813e98ab 0xbec16d802f1871 0x284a61cc4c505ee 0x1a243654a138bee) (w 0x14ec49f4c858cf6 0xda437f83a4927f 0xf9264dc325191f 0x1e9435a4cab88da)))))))) (q (q (q (q (q (q (q (w 0x20dc0ab8846999f 0x1f3a0abc5ef0bd6 0x140c4214cd1822a 0x1a8408d8a1c99af) (w 0x240627d8900943b 0x26aa670c605106d 0x1f5c38f49ab863e 0x16dc228806f0c3a)) (q (w 0xacc2ff884716ce 0x140db8b1b0436 0x9240dd81b50016 0x17a430288370faf) (w 0x338c478883a99c7 0x338e40d869b05be 0x2a446148c371091 0x21340db86f50bf2))) (q (q (w 0x1252548c5e90376 0x1f7c42487b917be 0x6242c8861d0bf2 0x86c03682490376) (w 0x33ce2f481b5036e 0x21346268b9514d1 0x2b4a534c83b049e 0xc745344b958a4a)) (q (w 0x1b42288cf31076 0x86c2db85b50aae 0x17fc423808f1636 0x20dc6718a91109e) (w 0x6ec0da81b70c0a 0x6c440d4a698bd2 0x6dc10d806d189a 0x1c1455887ff036a)))) (q (q (q (w 0x30dc3344a91909a 0x16d42fc86191092 0x6d40db85ff108e 0x12b438085e90376) (w 0x21142f48b1b054e 0x2aaa534cce114d2 0x18645b34aab8d56 0x3fc08787ce986f)) (q (w 0x338e1b3883a99c3 0xc5c0fe810319a1 0xc02668c31f05be 0xc7c16f8cd10cee) (w 0x33d61bb831099e7 0x37c3e74d1383f2 0xdc4188834d03fa 0xec0ea8d1304ca))) (q (q (w 0x2134668868119e6 0x3346217831f05be 0x33ce16f86770605 0x81454d4d13958a) (w 0x345616f8aaa9537 0xef41ee876d0ffd 0x176c02f806d0edb 0x6d40db821b0996)) (q (w 0x1f3a68cc5ef0376 0x3464420811b020e 0x33d41018ce11036 0x344c0738d151092) (w 0x46e668883714d2 0x176c159805f0ed9 0x210458d821b0996 0x6d40db85ef0232))))) (q (q (q (q (w 0x334441b8a690376 0x46c073831d1076 0x211c30c85b48edb 0x18fc2588a9b0cce) (w 0x2c6c15382b30ffe 0x338635581bb036a 0x17c4423863f1535 0x338642486ab19c2)) (q (w 0x334441b8a690eda 0x1db608d831d1076 0x211c67ac3ed1575 0x187c4234d138be2) (w 0x12c4333861917b2 0xacc3178d158ffe 0x6dc58d85d9054e 0x55c68cc1bb036a))) (q (q (w 0x1db4668883714d2 0x338408d831d1076 0x29a408d831d1076 0x6a08dccd1106e) (w 0x2d8c1e584bd1416 0x55e30f85c10b7e 0xfb410385e10c7a 0x169c355884d1a26)) (q (w 0x17bc42485f1108e 0x282e53984c68edb 0xf3c13288410d76 0x17042df81e3077a) (w 0x1a7c08d884d0c3e 0x17c442385a714d2 0x334441b85ef1092 0x1ffc1598ce28237)))) (q (q (q (w 0x23b4085813f0346 0x6dc10d805f1636 0x334441b811b036a 0xb7c4784ce18642) (w 0x3452671cce10cee 0x18bc671883b0566 0x338435588490bb2 0x2c6c1538a690376)) (q (w 0x20dc08d81b5036e 0x2e542c74ce199a2 0x155c0c4869b0dbe 0x18ec427862f108a) (w 0x1b43ff84b10cce 0xa9c0da81b70436 0x20ec68c88491636 0x20dc670811b1036))) (q (q (w 0x19b43808a6919a2 0x2c6c1538a690962 0x338440d806d0ffe 0x46c0da81b70436) (w 0x29325caccd1106e 0x2c6c15386e306ae 0x338440d806d0ffe 0x46c0da81b70436)) (q (w 0x213c18e8cd1106e 0x301c3684a4d95aa 0x1a6c271812b19c7 0x21142ab8a4d0d5e) (w 0xc7456a884f1522 0x86c670881b172a 0x20dc08d81b5036e 0x187c5b34a4d99a2)))))) (q (q (q (q (q (w 0x1ee43f54a918c32 0x1b7c07d8637092a 0x6242c8858f0896 0x2a445264ad58aae) (w 0x46c5484a4d8236 0x2aec10381569523 0x1ab41f685a70c7a 0x55c2ec884882af)) (q (w 0x6dc25886670c5e 0x1a7c15381bb109a 0x55e08d8a6905be 0xef425784ff0841) (w 0x211c04785b7108a 0x29344218a9102ae 0x338440d806d0ffe 0x6dc58d821b00be))) (q (q (w 0x20dc53481bb036a 0x212208dc11b19a2 0x6dc1ee83ed15a2 0x6400d87ce82af) (w 0x78c5784a4d802e 0x2a460cc83a494d3 0x2aee25a84fb193d 0x294e31d86a314a5)) (q (w 0xacc3f6872500dd 0xf7c10d8b1b0c72 0x6dc2f785d90bb6 0x6ec0da800b000a) (w 0x62c3ff424f849e 0x2c6e24784b10b22 0x29325b3c5a71791 0x293642685770afa)))) (q (q (q (w 0x1bb25cac08d12a9 0x17bc2ec4bc98d46 0x334627f84f0993f 0x62670c4ff09dd) (w 0xda44e64d13890e 0x8041f885e4939b 0x46c52388389a2b 0x292e2928a4a9a33)) (q (w 0x69c4b0c50b12c1 0x1514692c7011a3f 0x3464695c81b1a4f 0x34be046813e9a5b) (w 0x169c2df840f0285 0x211c42486970c3e 0x86c2f485f10bde 0x4fc0da81b700be))) (q (q (w 0xf92698cd2f106e 0x15443e9824f0f3a 0x1394271855708e6 0x1eba127c2550016) (w 0x2c2ab85511322 0x1b423e9c255001e 0xf6c699c6970c3e 0x14940b6803908c6)) (q (w 0xe626183bd098e 0xf7420d85e90fad 0x93c3e984e11636 0x2243ff424f908a) (w 0x93c02f82170566 0x6dc192883b0072 0x6d40dd86750d5e 0x346440d8d2d1a62))))) (q (q (q (q (w 0x34c419388370372 0xbe2127cd191036 0x46c41c81b50372 0x63c12780e707b7) (w 0x1e02127cd191036 0x118e1a983c70f2a 0x13623c0c54b0d99 0xcbc54847d38d16)) (q (w 0x1e0634c87808faf 0x2b7a542c2b91509 0x1a64283853d19b6 0x1a2c2848a6a8a0f) (w 0x206c12788410f02 0x2a462ab858e94d7 0x6ec0dc86b10ce9 0x2c09084e29637))) (q (q (w 0x14b2005c557001e 0x2c427452d8896 0x3e439687330dea 0x29ac695884507b6) (w 0x16127800f000a 0x1e02005c5571975 0x6ec33a86af0e02 0x3e0dc824f1082)) (q (w 0x29c07cc37702fd 0x3e0078844814f 0xdb2399c0050016 0xa041b384d9197e) (w 0x1b3436781530d16 0xf6c073816d02ce 0x14f43828699109a 0x29ae0d0824f1082)))) (q (q (q (w 0x167e25685050b3d 0x163c65dc12709c5 0x29ac422855707b6 0x1cce00287331076) (w 0x1f142968cbb0b21 0x95412483530f06 0x27e2124c557049e 0x1ef43ba825588da)) (q (w 0x6242c8852d0896 0xf6c58d82f50492 0x20f40da81b90aae 0x46c41c824f1096) (w 0x2a6a002c733000a 0x1400742498d56 0x3e1728ab2800b 0x153c399c48f0b21))) (q (q (w 0x1adc2a58b90907b 0x1a64002884f108b 0xe4a002c24f1082 0x24dc424424f8312) (w 0x17c45e5484b8bd6 0x504193805f106e 0x55c421484f8286 0x210c279884b000a)) (q (w 0x211c33e8677000a 0x17ac56841578d2e 0xf4c042841c9097 0x116425d8d1294d7) (w 0x1f3c55c893709de 0xfb42f08a6b19fa 0x210c42686a90b4e 0x11f432547cf800a))))))) (q (q (q (q (q (q (w 0x17c43e78846909b 0x86c346876c8f9f 0xc9c4238837156e 0x5040a1884f00be) (w 0x55c0028843036e 0x63c0da83db01ce 0x1db600288430a06 0x152c427ca471081)) (q (w 0x258c535c11b1072 0x16e254dc76d1036 0x12d434c84d9077a 0xf6c07380f31082) (w 0x1442181bb036a 0x1b3c30c811b1072 0x206c5358a9b108e 0x129c33645b98eda))) (q (q (w 0xa9c4ec476d8c4a 0x2a6e281893694d7 0x2c6e25a86991675 0x30dc3654b3b8a96) (w 0x55c278868b156e 0x16e42f480051086 0x21245c585da82af 0x6ec0db81570d52)) (q (w 0x16e42f480051086 0x55c0028cd682af 0x6bc259859c82af 0x1a6427c8ade8377) (w 0x258c61b459d896a 0x291c420854b0d9e 0x55c40d85b90bd2 0x29320abc11b1072)))) (q (q (q (w 0x55c00288431332 0x16e619183aa82af 0xc945074a47859e 0x2b7e1f68a12949b) (w 0x140c27d884f1035 0x46c41c80051086 0x2e2e1938ca4909f 0x12d44c64b91909e)) (q (w 0x30de40d8d191082 0x1442180e71722 0x6d40dc82f9109e 0x21225c8c11b1072) (w 0x213c2f485ef0f9e 0x1ffa3e7cb91106e 0x50441d82b30346 0x6dc10c884f073e))) (q (q (w 0xbe40738bcb00be 0x6e45c8883702ae 0x30dc0da811b1072 0x6d40dc82f901ce) (w 0x20e442780051086 0x12d466e411b8236 0x206c68c884107b6 0x46c2f887cf108e)) (q (w 0x210c4278b91106e 0x3944114005800a 0x46e1d987aa81cb 0x16920abc3b30f4d) (w 0x31f407241b58766 0x6e637a8a52836f 0x26621cfc4fb18a9 0x17ac5fa43db8e06))))) (q (q (q (q (w 0x1e9e1698b5a8b4b 0x3923d5c6a31539 0x1a7c51647cf98f2 0x206e34e8c6a8fff) (w 0x33c2411c6971731 0x1ab44b548378d36 0x20ee37a8d009073 0x341a0fdc5fb03f5)) (q (w 0x1824492484189f6 0x211e282889c9087 0x283a424c5eb17b1 0x54456484f863a) (w 0x1e463538790802b 0x2c1a44ec6a11845 0x1bf460948ad8d36 0x25ae3828ab0924b))) (q (q (w 0x30b2507c1a51935 0x1c046594a2d8322 0x5603d801494a7 0x27aa54ec44b1769) (w 0x17c446b49eb8d4a 0x1d44004ab18bde 0x7545f94b0798be 0x149c294843296b7)) (q (w 0x168c0e285b69723 0x2ed62a289629733 0x1b3c39e868b0b79 0x16f608c854b0d9a) (w 0x1914595c01b1655 0x8dc119840b0cd6 0x99401f846103d6 0x9fc26a84d90606)))) (q (q (q (w 0x1a2c34686bb0d72 0x25d439e86cf0c2e 0xfe34c854b0232 0xbe2119c5eb1731) (w 0x19410d4237839a 0x146294bcb83e6 0x189c166866c97eb 0x1ae429c89749827)) (q (w 0x30b623086ce9847 0x2f225dcc6a71771 0x2e7a5e4c6b70df2 0x1a9c34a4b9f91b6) (w 0x189c3674c378d6e 0x12b4282859498a7 0x31ae37c86ce98ab 0x4d409980d71755))) (q (q (w 0x4742714c79800a 0x1dc0fe824098fb 0x32ce2f888669937 0x138408e83df13d9) (w 0x164a4f6c00509c6 0xfec26a4cbb8a4a 0x1c2439680f6997f 0xcb4697472d800a)) (q (w 0x336e13481d299af 0x16dc2d982710c39 0x5c00d801c84e3 0x1b4266ec8170032) (w 0x150c2cd4cf18a8a 0xc8c1884cfd894e 0x13e467d4d0186ce 0x344e07988809a0f)))))) (q (q (q (q (q (w 0x2a2268cc1851865 0x1b7a544c6a907da 0xf92695c6b10ab6 0x15744b44d2d8f46) (w 0x1b4a698c0050ab6 0x1bdc5dc46d385b2 0x19ec34784d89a6b 0x1644225858e9a6f)) (q (w 0x286e0028a1a8897 0x27ba54cc0051531 0x144c249ef800a 0x1c260028708930b) (w 0x1c32009c0050025 0x1438c470d800a 0x1c3e002870e8e33 0x1d8a38ac0050e29))) (q (q (w 0x143b24763800a 0x1d7e002875e8ecb 0x1d6a389c0050e25 0x1458b475b800a) (w 0x2c960028b24962f 0x2f024b4c00512d1 0x140d44bc1800a 0x2e860028ba08353)) (q (w 0x3012586c0051619 0x145d74c05800a 0x2eae0028baa975f 0x30e2587c005161d) (w 0x144504c39800a 0x160028b7c9143 0x1f8a5bec0190fc5 0x7f41214d39820a)))) (q (q (q (w 0x1de43e14d3b80ee 0x17d45b34d3d8a5a 0x34fe38a876296cf 0x35065d282b112d1) (w 0x18726a1c5910896 0x168c5cc85b508a2 0x7e418b4d45838a 0x1b445a686810d1a)) (q (w 0xc5c0fc82649a8f 0x3526340868d0d76 0x1c438ec7090e39 0x74438a874a9a97) (w 0x1d7c3a981f49a9b 0x35462ae86e49a9f 0x19d42648513199d 0x1eb42ab86e4999f))) (q (q (w 0x643fd47ad8cea 0x354e469801b002e 0x355631284a30cc5 0x355e2a68539177d) (w 0x312c28c8487177d 0x2dec48c8465016e 0x1da441989250d36 0x1ab427840b78d4e)) (q (w 0x19b2492c4bd08cb 0x5cc0b64b7b8c3e 0x117c616417382d6 0x35660e282f8985b) (w 0x356e12180330479 0x5b24e5c68d1395 0xc845624d5d8502 0x358619283149abf))))) (q (q (q (q (w 0x253a6b1c6930d0a 0x72c17a494f8e1a 0x359e18f8a209acb 0x1cb24eec50313b9) (w 0x15443d44d6981ae 0xa2c31b4d6b8aaa 0x22c40fc8a069adb 0x1aac69148b18622)) (q (w 0x44428484d2940f 0xc7c50e44d387a2 0x17c41678864943b 0x184c25686629a47) (w 0x1a5c3654d6f8c22 0x1b3a6b8c6110c2e 0x332a6b9c6110a4a 0x1854308869d0bea))) (q (q (w 0x35d616988169997 0xf926bbc10b1065 0x2bea6bcc7a90f3e 0x1b2a6bdc6770d0e) (w 0x35f630886170d36 0x50a6bfc1c5173d 0x17046bf4d8181fa 0x10e416b867f05f2)) (q (w 0x18543088443087e 0x35d60368d749aff 0x18441e7869d0b7d 0x61c2c94d838c2a) (w 0x354c4e88bbf1ae6 0x123c6b7840b081a 0x16fc2e0866312f6 0x1854308861304be)))) (q (q (q (w 0x110c21f82d319ba 0x102e38185ff0872 0x4c2206c5ff0b7d 0x140c27849d181e6) (w 0x361e0f783129b0b 0x102e46d86970815 0x2a4a6c4cd7510c9 0xb7c48986771af6)) (q (w 0x102c2d5836704be 0xa9c63082189527 0x102c0e285ed06ce 0x2a4e549887b10ca) (w 0x87c1928d89177d 0x10fc21c82a7038a 0x2a4c43285ed0886 0xc7443d440b8816))) (q (q (w 0x102e1678a930816 0x7bc0e28a2509ad 0x1baa26bc21d043e 0xf744fc4a258d46) (w 0x239c35585e11527 0x232430b8367144a 0x23843098615192e 0x110c6b78d530816)) (q (w 0x2382512c439087e 0x28946b7c40b0bf2 0x34b638c8d2c944b 0x178a6bdc6ab0635) (w 0x1aac4704d898d56 0x6f42e04d8b8816 0x21ec16b867f146e 0x332c45e8913062a)))))))))) (q (w 0x135a665c6150c22 0x332c5cf8d231aea 0xe7415388651b16 0x23846b78367144a) (w 0x10fc2218bbf0816 0x39d8872 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,4685909894469454929945),(6,1777731),(7,16778772667),(8,17114218662),(9,1805979735667294212),(10,8523422683936004055175),(11,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(24,990910676015980677),(26,1044953874766020741),(28,1126008219476590677),(30,9003002018649834406021),(31,140752790921397),(37,151043193563002863555249766407),(63,7084310912915574169664),(71,8412530502476195242009),(83,999895335282286727),(91,1148524019999506456),(110,118761685926023),(114,548888),(124,122057536045198),(125,572024229395554336),(141,222108194734179),(156,981901280825409620),(163,972878685924491417),(164,972878685320454277),(167,1643869942170574854),(171,224307217989731),(185,122610311659660),(212,14905446628855839596585),(218,213861857525859),(219,5704802357),(220,17114652862),(221,9445746397715736240273),(231,10773132750418941878276),(232,10773348923201055662084),(233,10773348927599370608644),(250,1324083581899038726),(251,1324114368627269638),(253,1040432680737775752),(264,58830852235300),(281,463926291520200745),(283,454892702778163205),(292,1071984270167023791),(295,436884902009765913),(298,572010484829134927),(300,134152768102421),(302,9003038031501988372648),(312,13429698115553714602052),(335,8191282198221545406598),(337,1076482369484349600),(343,12147007509),(356,1053948428160475281),(366,1842004136921817106),(383,101167217803412),(386,134153372082197),(388,633896030687146750061927792800),(389,12952707139),(392,12752191654),(396,382835107532316694),(414,140753864720563),(415,6678387944609091715139),(420,9076897086833086128283),(421,12950091770787864870978),(433,128655814025388),(434,1148546560793501868),(438,108313439240333),(441,140203437580460),(442,77380661402828025145704620),(444,17114775727),(446,1153061709118619823),(462,1058452027183792280),(463,125908847091925),(470,80273342496835),(474,108311694327940),(475,109411205955716),(476,116008275722372),(477,124804368744580),(482,1459212463857246212),(483,1459221259950268420),(493,1679553),(497,1468220762757849094),(498,1468229558850871302),(508,1035945575865442438),(511,572013784035156047),(517,129205569724519),(518,1099008066820260036),(530,1053948428160475305),(535,12148088980),(537,15053020595190753755202),(539,112709740839044),(541,113809252466820),(544,120406322233476),(546,12953395335),(549,53332622811168),(556,1044953874564694152),(561,247610979993587679021211418628),(562,122060287959250),(575,77379554490087314904563872),(576,14295670937),(608,981902380739747986),(617,120960574496901),(621,140754602860749),(631,122060287959238),(634,932341890627543180),(643,1153045213960413332),(653,74357940935342691024781490),(662,1567303803656110161),(689,140202632290485),(696,1153061708850012367),(718,123709488275604),(719,1153045214430666912),(722,56631627014151),(724,15436906723),(728,981902380337037398),(732,1153027619291472032),(734,1153055660395110581),(737,1062977070777794724),(740,7121298989301028356233),(755,1071984270166909094),(781,200118431940684),(782,200118431744044),(795,1648378493358686254),(796,1648386740299874350),(803,135255165436070),(805,1144045712428351662),(858,1819523526945357882),(871,17181802716),(873,382838957635182617),(875,72241878047170970334658756),(884,1153061709118496990),(887,1153061708313116862),(888,125355601207437),(900,1751936540138848260),(901,9445881521099734106305),(902,1769950938648330244),(903,1787965337157812228),(904,1153027619224346784),(905,1751958533056086060),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(909,945855437886095507),(910,1193490186344906756),(912,3252489),(913,3318025),(914,3350793),(915,9224471042172615540923),(917,3350799),(918,19949194593122984313012228),(919,69826370846779),(920,3252501),(921,114905475432480),(924,1067481767030931621),(925,3350807),(926,1153042463033950356),(928,3350811),(929,3350817),(931,3252517),(932,3285285),(934,3350821),(935,3186983),(937,3252519),(938,3285287),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,1801471740275482642),(945,1819512527466643500),(946,1842030525603495980),(947,17248010304),(948,17114243245),(950,1153049063056842928),(951,1751932144374407186),(952,1769946542883889170),(953,1819486138784964626),(954,14352044320389790793794),(955,14499618272979467206722),(956,14794766178158820032578),(958,3219773),(960,17181917397),(962,3350845),(965,3350847),(966,129202415255684),(968,140203437834421),(969,3252549),(970,3285317),(971,3318085),(973,3187015),(975,3252551),(976,3318087),(978,14942340130748496445506),(979,17114341521),(980,14610298737421724516418),(981,140203236540585),(982,8113236217891572607519892135428146),(983,1837537925454839866),(987,3285329),(988,3318097),(991,3219805),(994,3318109),(996,1787985130246430726),(999,47834460610569),(1001,9261364524271848161428),(1002,134154714259620),(1003,1153027620230996121),(1005,80273342496875),(1009,756685010740740136),(1012,1026900988382969956),(1015,954843394345042004),(1016,864771401797632064),(1017,1143994578694602878),(1018,963850593599782998),(1019,1035908187637710950),(1020,684627416702812184),(1021,1008886589873487968),(1023,125906430894253),(1028,1153022671824756909),(1037,1031448024491663570),(1041,17181745339),(1042,810728206269186100),(1051,1126023616666280117),(1052,968375086901174407),(1053,2089189),(1054,122609573044256),(1055,1053969319149895852),(1056,125908511531215),(1057,15053034108739421585474),(1058,17114759381),(1059,123709353525382),(1060,59380540940324),(1061,56631627399206),(1062,1144045712428376238),(1063,1153050160420790432),(1067,8560329682881567031432),(1078,54429382639636),(1088,3984965149811403989012),(1098,3984965149812410720297),(1100,3837377668281373466665),(1102,117110337872050),(1104,2150098844208105591415719610859524),(1106,1044962122311188646),(1109,1044962122311188649),(1110,9445759907412959469736),(1112,9408893424370630099113),(1140,56631359103055),(1141,101167217877125),(1142,135252682408117),(1143,101167217844357),(1144,1098984424098644121),(1145,112713163554964),(1146,131401304367238),(1147,9408911461862038323398),(1148,1013432525396541492),(1149,99516540936332),(1150,15101255887),(1151,9002984002601855647877),(1152,118211795656837),(1153,130304208306228),(1154,130306355789908),(1155,1153057310669373660),(1156,1013428675763445896),(1157,833250047998459944),(1158,972883634733392008),(1159,495453140528439366),(1160,140204108906689),(1161,135252883783861),(1162,32039854985043496312889349),(1163,140754603114716),(1164,140202498072757),(1165,9408852908468805836960),(1166,140204108947676),(1167,119307280056404),(1168,968365188880334983),(1169,17114267814),(1170,122060287959187),(1171,17114267826),(1172,1049444273005002792),(1173,1049431632111239192),(1174,1099005867797004484),(1175,1099005867797004501),(1176,101715093749800),(1177,101709120864280),(1178,864792295471300672),(1179,127008090284242),(1180,1108009217821393049),(1181,572010484829126688),(1182,833265441161150488),(1183,9003024536647971258573),(1184,977386682524106816),(1185,1144033612632408160),(1186,140754603114732),(1187,6863004042621361627236),(1188,122060287959175),(1189,104466155454618),(1190,1026943867390058592),(1191,2435078316766309433348),(1192,104463940657294),(1193,828761847977156744),(1194,101165338624136),(1195,101167217713288),(1196,15503909077),(1197,990910679573176468),(1198,1153027619828342944),(1199,869295893421129864),(1200,1153045214430232729),(1201,17181745372),(1202,16442359860),(1203,137997232881726),(1204,262470492037476332793191841836),(1205,1053966020816339089),(1206,1098995419416273043),(1207,1153027620231119017),(1208,118210855846020),(1209,135252279705663),(1210,140754267373749),(1211,9445881489759491399833),(1212,140754267570269),(1213,887308094182588581),(1214,104465954054279),(1215,1013428676703101064),(1216,140202833617038),(1217,135252682408083),(1218,17282012711237326575327518455906025508),(1219,9445831972705994678446),(1220,972878685320454279),(1221,84122639433780),(1222,118761551708308),(1223,101715093651496),(1224,1841985443277717510),(1225,1053947328648847525),(1226,101715094102056),(1227,17181671629),(1228,2097357),(1229,1108004270019068039),(1230,1044958823105200264),(1231,14094074003),(1232,1745043),(1233,1040440927678963844),(1234,1071984270166769830),(1235,104465954103465),(1236,134152768102548),(1237,14295670953),(1238,14429986997),(1239,6641553030194527731764),(1240,468430992873914404),(1241,17181671533),(1242,106115221553312),(1243,106115221495968),(1244,123709555400902),(1245,69825498669118),(1246,950360687787524228),(1247,8560118007651766681736),(1248,140200082030758),(1249,1040432680804884615),(1250,140754267414709),(1251,1144045712428294318),(1252,633896030576569881606447734944),(1253,140753327849651),(1254,9445881489759491399840),(1255,1153049061915730089),(1256,382835107062530056),(1257,118209849475238),(1258,12349513876),(1259,869295894495019144),(1260,1153027619828400281),(1261,118761551667348),(1262,968361891083747473),(1263,9371954918370892693659),(1264,76775054650753708889211022),(1265,1044961022799683748),(1266,74357940935341591244529842),(1267,274854729019115366590001463342),(1268,743151116342337574),(1269,1148546562739855541),(1270,17614360265099242864697709635766894596),(1271,2150190453584585897409895756611588),(1272,9002970490152766570589),(1273,436900846270783557),(1274,88859885128367218314510342),(1275,262473514794756239832709087236),(1276,69825498636358),(1277,436899746759057425),(1278,1794263),(1279,7674768860557446594696),(1280,73753182904656193364131925),(1281,12349513875),(1282,3837377660034230853670),(1283,127005942497449),(1284,12349513861),(1285,1126034063099600964),(1286,90713266470932),(1287,140202833617049),(1288,1153052362061512877),(1289,127008962560169),(1290,140750441873584),(1291,122058542899360),(1292,184665178586136593),(1293,314473646127153998484904353836),(1294,959366238378991749),(1295,81919790981188),(1296,134152768102564),(1297,604185469855126720988161867943),(1299,8634116660276118233255),(1300,105011884277870),(1301,122060287959253),(1302,62871226962398830050476096),(1303,67623992074260),(1304,1126021967399051474),(1305,140202498285778),(1306,936845489248239752),(1307,382835108740366361),(1308,1062946280693858449),(1309,990879888885031045),(1310,9002826340874863788069),(1311,9003056068993060544676),(1312,13221142548),(1313,69825297104947),(1314,53332018831428),(1315,140750441750688),(1316,74356870952116169260892192),(1317,14832672853),(1318,1153050160420618393),(1319,1053966021554659518),(1320,137451705688218),(1321,70126110266374231575543984),(1322,140204243140801),(1323,8560320698775009263749),(1324,1148555360443678942),(1325,238708374114467845),(1326,120957017686163),(1327,7674638263316085088398),(1328,7674624745369370738828),(1329,8449599696438547349637),(1330,9371909852130196578344),(1331,1040437078246555688),(1332,1044961022799421613),(1333,1153027619828211761),(1334,120960977207444),(1335,118759605084308),(1336,999887088206897294),(1337,137455329968221),(1338,113260906021007),(1339,292766963879641105),(1340,101167217672229),(1341,8264789916147530276873),(1342,8302025743849005645984),(1343,8560262142083107856517),(1344,9445746397716005191887),(1345,9076870068535266394281),(1346,7674633757517434462344),(1347,74357239914028594649227462),(1348,1040455223679320279),(1349,118761685827731),(1350,9445881521099733999806),(1351,495453140528439334),(1352,572010485164728352),(1353,109409930584151),(1354,1107994922089595015),(1355,990887036851585172),(1356,314470321470415540720478142508),(1357,127008023134361),(1358,5704917069),(1359,1153045214162165920),(1360,9445746394417134698656),(1361,12752216242),(1362,1071953480082833553),(1363,9445831965006997397652),(1364,1071978770998018193),(1365,127005942497455),(1366,8707854109071897624645),(1367,140754267570401),(1368,126459138875433),(1369,137451705688242),(1370,1108009218291196117),(1371,17181917413),(1372,9076843046387410083975),(1373,125908511531156),(1374,1107986675349397639),(1375,127005942497415),(1376,999903582626250897),(1377,1026917481862799460),(1378,135252279730351),(1379,1130532161679958188),(1380,127006345199797),(1381,14831755284),(1382,12349390911),(1383,12348547111),(1384,468430992873930790),(1385,134156258082939),(1386,2576168107864535237000624704004112),(1387,3579091732646768861193),(1388,1148546563343655089),(1389,1040455223477846152),(1390,118210252128422),(1391,127008962699433),(1392,1099005867797004493),(1393,9076870068535266418886),(1394,12953518246),(1395,1819515279198765102),(1396,8634112174270958895206),(1397,17114267829),(1398,17114243225),(1399,140202833838261),(1400,1044961022799356068),(1401,3837138962656105013265),(1402,454896551270432809),(1403,532369834048249402894339637383),(1404,981897982156210240),(1405,1098979476296319109),(1406,8412706181899628052628),(1407,68916889114188143675048084),(1408,743151119899574340),(1409,752158315127275528),(1410,8412706195644798640296),(1411,6678478041343066439696),(1412,752158315597078564),(1413,752191854459879465),(1414,3910984495093021786156),(1415,4021732513529488326700),(1416,792721505079361671),(1417,7822234720708013883476),(1418,1130538760897487046),(1419,3173137230899041058820),(1420,131404458352762),(1421,120960709206164),(1422,968373436022988947),(1423,14429888659),(1424,127008023109777),(1425,9999917124),(1426,21103644601263457654040081686669410348),(1427,53332421550148),(1428,572010485097603104),(1429,8634058124478226407589),(1430,9408965512754617835710),(1431,15839494337),(1432,1040445876421034120),(1433,1837529677708247086),(1434,1040440378728259720),(1435,436900847009046560),(1436,140753864720571),(1437,14430150804),(1438,128655813984433),(1439,571992890025566240),(1440,1026918033095172228),(1441,8523702366),(1442,32039965719555534293139522),(1443,105563921317904),(1444,135252682358823),(1445,16779149525),(1446,9003074086139946451116),(1447,118761551708365),(1448,572024229395554366),(1449,1144034165945630846),(1450,936845490254913669),(1451,1126034063099600916),(1452,17114341552),(1453,106115020202153),(1454,15090008677071349866542),(1455,106115020226720),(1456,6494033124651959386247),(1457,108312969494662),(1458,1108013067185963183),(1459,1108016365720871127),(1460,10805051408),(1461,135254830145749),(1462,118210453553333),(1463,3837377657284981891077),(1464,118761685901510),(1465,69827176046639),(1466,6174711875),(1467,69825296998447),(1468,8634058129426028748932),(1469,1153049063325302960),(1470,579421832443704351003906179112),(1471,128658431287441),(1472,15906382015),(1473,4021795574921199894577),(1474,106115624206496),(1475,8523702334),(1476,604181238061297200769406279688),(1477,118758598451348),(1478,633899658055086078284514689222),(1479,134152566636692),(1480,123314344747336099095494722),(1481,69825297129531),(1482,101166412406932),(1483,4021795574921199894572),(1484,3837386693623106936873),(1485,76774722528260949912895504),(1486,110621398422651286210592814),(1487,1026940575633997924),(1488,32038895664264827462058000),(1489,3984965149810598518789),(1490,32039854998555396720312336),(1491,122408425186410819356295234),(1492,200118431744049),(1493,3099395315889445421062),(1494,134153372082324),(1495,25389877416323669033009156),(1496,119688342092277903713206338),(1497,1026941674273022120),(1498,17181745377),(1499,140204243271902),(1500,17181958366),(1501,140202632470718),(1502,135254628827351),(1503,981897982155882520),(1504,32038858743756181790359570),(1505,3837377684776262672452),(1506,1108013067185807526),(1507,67076786462779),(1508,1148544913472233662),(1509,3837386660635610390535),(1510,55531511914573),(1511,1824002384541089808),(1512,127008492937429),(1513,468430992672219143),(1514,468430992873758767),(1515,382828510462550021),(1516,486445941273698340),(1517,106115020128404),(1518,3837386691975651647558),(1519,3837386691975785865248),(1520,1837514832556367876),(1521,12148048020),(1522,12953493652),(1523,1108010317802823878),(1524,1153039714992767040),(1525,3837377684772772552709),(1526,1459212464192790532),(1527,140203236540631),(1528,486445941273698372),(1529,12953493668),(1530,30225949706249592599789572),(1531,17114759388),(1532,1053966022494265479),(1533,184724061036560),(1534,17247526976),(1535,17114562741),(1536,468429892825489444),(1537,1004420928095387712),(1538,17614157431096058850378155918396276740),(1539,121502545199136),(1540,436895898266763281),(1541,74355727109816730387775496),(1542,73752887702681426312036500),(1543,1153056760309465214),(1544,105011884277854),(1545,1153049061915730065),(1546,74357498236003469619675302),(1547,8560262142083711697029),(1548,70126110225840184721735812),(1549,1044953874094497925),(1550,1044953874094497927),(1551,70126110225840185393381574),(1552,936844940499099788),(1553,17181663413),(1554,1098977825887781011),(1555,31435871794158843363450912),(1556,1153061708313215148),(1557,1468220762757849127),(1558,17181548741),(1559,12013486178),(1560,1765480330611507246),(1561,292766964148076561),(1562,454914145603756037),(1563,1148552060566388914),(1564,1886474563802689492889026456379398),(1565,1153045214162182304),(1566,7600927857560291246223),(1567,1126034063100747996),(1568,1013428677709955220),(1569,140200686059680),(1570,756689958543065128),(1571,9445777926760882086064),(1572,8634058124478226169896),(1573,1148553160883183806),(1574,128655813968032),(1575,950343643813716100),(1576,6678527591384127406120),(1577,17181671597),(1578,1153045214564942037),(1579,9003056068993060610221),(1580,756688860038086696),(1581,9003074085041173471396),(1582,828750302635237509),(1583,815243901531111464),(1584,12752191527),(1585,17114505409),(1586,50583239565337),(1587,2211040168855196347782115659120706),(1588,828750302635262097),(1589,140203572035777),(1590,140753327890645),(1591,1153051262550024368),(1592,999903583230230663),(1593,1153045214564909216),(1594,140752589611168),(1595,52232909922324),(1596,25390246427772384673071110),(1597,46733808017433),(1598,51682885181459),(1599,1153027619627016352),(1600,633896029395834130854936010900),(1601,15101255873),(1602,17181802723),(1603,1153045214564942039),(1604,120960776315013),(1605,1013411082570825881),(1606,1013431976714305681),(1607,1148541612991119520),(1608,9076870068535266394319),(1609,55529833930793),(1610,69825498636355),(1611,1071984270166999255),(1612,5839020054),(1613,8560118005452407775367),(1614,553978492321488944),(1615,495452590436589606),(1616,604184865318429929681886445700),(1617,972883634733392020),(1618,972878685924434068),(1619,140754267447516),(1620,1148555359302680769),(1621,1468229559052197894),(1622,123707407409300),(1623,140754602811582),(1624,71637415128356456358346950),(1625,1144006672785416293),(1626,1013431976714764448),(1627,140754602959029),(1628,1013428677710069908),(1629,121502545084448),(1630,118757524668561),(1631,73752592523266994566897812),(1632,292768063391268881),(1633,999917878962151559),(1634,1099005867797004452),(1635,1153045214564942040),(1636,9445746396616225063007),(1638,14430150861),(1639,20937491111692352326935629716389249044),(1640,1108009218291196114),(1641,972865490711117959),(1642,118761685901447),(1643,815244452025278612),(1644,16778961005),(1645,10773348927599706152964),(1646,981897982155816976),(1647,15101255815),(1648,123709958054086),(1649,9224471044912736616480),(1650,1153045214564941984),(1651,9445795942808658911401),(1652,184665178586120209),(1653,9003002018649833898131),(1654,9003056070092773687460),(1655,8302025743848535875744),(1656,137455329968353),(1657,135802035544212),(1658,127008962699430),(1659,8560262142083242205337),(1660,1108007568822436055),(1661,1013428677710069956),(1662,1153045214564819104),(1663,923334691372802184),(1664,12953395366),(1665,1153051262549876912),(1666,1098997070630109380),(1667,1013428127954256068),(1668,1062977070777794597),(1669,15369773276),(1670,59380540940355),(1671,436884902009765905),(1672,135252279607443),(1673,32644834507272614469509145),(1674,9076843046387410346119),(1675,118210252030003),(1676,292766964148019217),(1677,128655813771417),(1678,17114636508),(1679,140752589652121),(1680,468430992605634627),(1681,1058452027183276133),(1682,15101296793),(1683,1843353),(1684,7859141737249454194841),(1685,69826371084375),(1686,30830486412040401280090116),(1687,828755250907390100),(1688,2576128491667288936085707345477676),(1689,16779092188),(1690,17114603742),(1691,1022438075987951764),(1692,7859069662060277170216),(1693,8560118009301034016903),(1694,262471399174598938578800705602),(1695,262463237744553761983627837444),(1696,17614096561584327188230061121174118446),(1697,144295842370696156140246925981062556663840),(1698,110016086971624876998492201),(1699,73753182913658441998631081),(1700,1130532161679884457),(1701,19948751844240868136501252),(1702,247607956756593339174915981316),(1703,32038674249289998237229062),(1704,572017631654699070),(1705,1008926177124515936),(1706,140753462165709),(1707,121509860540440),(1708,454892702778335252),(1709,8560118009301034123397),(1710,1067474069577007252),(1711,135252078354585),(1712,1107991623957364889),(1713,116011430297753),(1714,454896551270432813),(1715,134152566677668),(1716,19949194593124084025966596),(1717,119687567288493311217205314),(1718,1648378493358686257),(1719,129208254210225),(1720,17181794533),(1721,17181794397),(1723,129204764188696),(1724,262474119257666047147430658054),(1725,127006345150630),(1726,17181794485),(1727,71032951997844162055839764),(1728,972878685320454291),(1729,129208187396309),(1730,1108007568553951385),(1731,1107989974287269927),(1732,1071984270166999206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749052,get4 s2749052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aac30986151505 0x23846b7839d0873 0x25ec2df439d8816 0x184412f84d78b82) (w 0x18546c44a258c2a 0x2a0e20588e10c26 0x332e33b867f1ac1 0x6f40e288db0b82)) (q (w 0xa9c54181ef0432 0xb3c43283670c22 0x2892541c615073a 0x2a0c69188db1996) (w 0xe741758367059e 0x42409f439d9ade 0x260e4c1878c9507 0xd9c665c6ab1225))) (q (q (w 0xe7443d840b11c2 0x102e27088c8873b 0x184c30a86ab0bc1 0x12cc38086629a47) (w 0xb5430886131ac3 0x35be1ce826104be 0x35d61ee89f91191 0x35bc46988e707da)) (q (w 0x185c2a78a589b13 0x325c2054a598c26 0x362452c86130c2a 0x35d4473440b87ba) (w 0x234c20586a30d52 0x3f41db440b9ade 0x35be0d181410212 0x102e2fc840b1a45)))) (q (q (q (w 0x98446d89470b81 0x98e30a861104c6 0xf24a3c4b51a0d 0x341e29e8699096a) (w 0x102e20585f90871 0x348e046850b1211 0x353c6b2c3511ac9 0x62c16888169aeb)) (q (w 0xe7444788d31b13 0x184430b8cf09b17 0x155c6714d8d8cee 0x185c6c688d31b16) (w 0x1ab446486770c22 0x3636193831099c7 0x1b4446985250015 0x363e308861719e2))) (q (q (w 0x2d2a6c8c08d12a5 0x239a6c9c6110c2e 0x1b42671cce30d4e 0x1a5c6cac5bf1496) (w 0x184430b8d93117a 0x140c0a24d978c2a 0x23433084209b33 0x22f407988330a06)) (q (w 0x185c30886cb1b26 0x364c45e84c9077a 0x185c30886d10a4a 0x16dc17984cc9b37) (w 0x185c36885251b36 0x236c2d185eb0c22 0x364c45e840b11c2 0x36764548b969b37))))) (q (q (q (q (w 0x367e2db82f30995 0x102c47085a30bd6 0x1b3a6d0cd93117a 0x18442a28da38e02) (w 0xf7454c85d69b4b 0x239c20b818b1652 0xb4437a8661102e 0x223c45486110d9e)) (q (w 0x23842d185eb073a 0x369e1df83bd0816 0x198c40b848f13f5 0x223c308861305a2) (w 0x149436289fb873a 0xd5c18d46c59b4e 0x20cc0c483911b53 0x369446986c50a06))) (q (q (w 0x22f46cd867f1b42 0xa9c1a8834f1b26 0x236c1ce888f19c6 0x363441946c59b2e) (w 0x36861ab8d9b8312 0xc6c668c69319a1 0xd5c6d088d30ade 0xa9c362838b0726)) (q (w 0x1b161ce888f19c6 0xd5c6c7867f0635 0xe744478d8d1066 0x36241c84d8f86ae) (w 0x234c1ce888f054e 0x369c2654da19b4a 0x20cc286811f000a 0x363427185251722)))) (q (q (q (w 0xe0c45e8bdf0b1e 0x181c1a8834f1b26 0x17ac1ce888f1152 0x234c20588e10b46) (w 0x363c47386f30a9e 0x184c30b8da106ae 0x365c46d88c91b4a 0xe4a362c6c519c6)) (q (w 0x36841ab86c51b36 0x223c1538da511a6 0x1a7c13146c5873a 0xcb46c8426391b6) (w 0xc7c16f83168de7 0x1b16362887b19c6 0x338e13782750b69 0x363e2f58d8311b5))) (q (q (w 0x36461a783510ec9 0x50a6cbc089083d 0xed26cdc10b0642 0x105c60d8a8b183a) (w 0x184c6b088d29837 0x98412f82d50c22 0x17260ec39d0d8a 0x368603a8d61814a)) (q (w 0x1c3c54786330ebd 0xf843c680d513de 0x71c4fc83dd1b42 0x236c2d185b70382) (w 0x22a43038d8307a2 0x2e4c130825f05aa 0x238443285ef0aae 0x223c60e86c50816)))))) (q (q (q (q (q (w 0xe26d3c3bd073a 0x22f426580e70322 0xb5430b83bd1b4e 0xe74362826104be) (w 0x12e453889f08073 0x14343c6800b0d32 0x30406380811066 0x106c6d084170112)) (q (w 0x98412f82d50962 0x110c21f86d50b06 0x223c60e86c50b0a 0x2a4c4648039073a) (w 0x35fa01ccc1d1192 0x28940f489dd01ce 0x19fc16f887b0662 0x219412f8add0622))) (q (q (w 0x306c1f7878c8183 0x277428180fd0212 0xd5c1c881891066 0x223c15381910182) (w 0x1b1416a84b1183a 0xe4130839d04be 0x3062818d968073 0x1ba063c1c3043d)) (q (w 0x9bc1c941e98e3a 0x12c437a86628887 0xe447386110c26 0x97c1ce86c505aa) (w 0x6241c8403984c2 0x1a9c1bd86ea8b07 0x1e32362c6130c2e 0x1974362471d81fa)))) (q (q (q (w 0x26243c646c58072 0x1d7a4f8c0ff021e 0x6244194a718e8e 0xe4427f850311a6) (w 0x2a4e1ce888f054e 0x37427984091add 0x62441986cb0cfa 0x185c5498aa111a6)) (q (w 0x197416a86ad0c22 0xe4130825f0cbe 0x223c15383910306 0x185c365425f873a) (w 0x39c4ee42d58c22 0x19fc16a465f85ee 0x197412f83570636 0x362a12fc6ad0072))) (q (q (w 0x184430b867f19e2 0x8e45668391062e 0x223c01c82a704be 0x35f212fc6ad073a) (w 0x1dd2549c0390cba 0x1f641df89bb07fe 0x15146a28b9911a6 0x1a5c367886511b6)) (q (w 0xb5418b88bd0472 0xd5c1c583511b26 0xa9c45486110c0e 0x2a4c43d825f1192) (w 0x223c20588e10bd2 0x197436288e7073a 0x253a11cc31b0072 0x19dc365425f81da))))) (q (q (q (q (w 0x184430b865d0472 0x197416a42398072 0xe611c867f0072 0x8ae02a822b0411) (w 0x170202dc05b09e5 0x1854308822d0442 0x1bd437542398072 0x1a9c309861706f6)) (q (w 0x1b166d288d285ab 0x1a7c43289e90b81 0xa9c30a861104c6 0x1bae2d5803903de) (w 0x1bac34b82391449 0x1a5c11c46eb8bfe 0x238437585ef10ca 0x367c45e42398816))) (q (q (w 0x236c2f585a31b26 0x1bae20588e10472 0x1b143308d7313f5 0x1bac330c3bd0836) (w 0x212c1ee82610456 0x7bc20588e111b6 0xe4a375c2390072 0x1b1415386eb1b12)) (q (w 0x260a375c39d111e 0x8b437549e998ba 0x7bc1538a0510ca 0x8e446d85eb0072) (w 0x1982375c40b11c2 0x212c1ee82610456 0x102c470823911b6 0x132c01c822d03de)))) (q (q (q (w 0xbfc0738d93117a 0x8a411086eb10f6 0xc844a946618072 0x223c0c181891066) (w 0x102c01c822b073a 0x1b742c7422b84c2 0x1d943f68b910c72 0xe4c1c88291066a)) (q (w 0x219410c81c10456 0x181c375887b0cc2 0x364c45e82a71152 0x17ac4258a8f08ea) (w 0x236c1ce888f0d8a 0x7bc20588e10472 0x6246bb40398072 0x27d438a87568457))) (q (q (w 0x1a9c3854239823a 0x19921cec6130c2e 0x1bf41ce440b8c0a 0x155c27788c8873b) (w 0x205c0c385910a9e 0x199420184110962 0x18443098669091e 0x239c46984038072)) (q (w 0x19a4256888f073a 0x20cc01c86110c26 0x354052878c873b 0x156431886de8823) (w 0x223c381839c8cc3 0x1bae38a81a8873b 0x1c2e0e082ad043d 0x19406884110e31))))))) (q (q (q (q (q (q (w 0xe4454805f00d6 0x27bc0d4821c8823 0x2fac45486070e2a 0x4d438585a501ae) (w 0x4c24a9c5a30266 0x16da4f7c11d01d6 0x212a4fdc1c70786 0x10ca549c1f307c2)) (q (w 0x12cc40b4b998aba 0x2fae0c4818511a6 0x1eec0c88b550821 0x254c0368817092a) (w 0x155c5c985910896 0x17fc46d85a317be 0xe433385f911c2 0x10460c486110c26))) (q (q (w 0x1ea409780db0e1d 0x2f5c59480f3146e 0x22f24a9c8a90c0e 0x2f2c22889531b26) (w 0x21ec0e282331092 0x168c5ef8411011e 0x17fc2fc88db11c2 0xe430886130cce)) (q (w 0x62437a88e710ca 0x20cc38088d3073a 0x9c22b8c048823 0x2fc10e8135009a) (w 0x1564159806d017a 0x164c2c888170a22 0x181c208848f0962 0x1bd447388651152)))) (q (q (q (w 0x1c04469839d0312 0x24ec46440279066 0x199c470848f192e 0x184c01385e90bde) (w 0x219401c86150c22 0xe740c486f511ce 0x9e419870111a6 0x184c01384ad0cd1)) (q (w 0x303a026c0390c22 0x153c36486770806 0x234c2c985910a4a 0x19a42478beb009a) (w 0x18443098617004e 0x9e419839d0072 0x21ec60285a504c5 0x22a430380f301e2))) (q (q (w 0x39c58d88bd0a52 0x23842928133026a 0x1363098615192e 0xf1c5b584cb1179) (w 0xf8c4fa85a30d5a 0x30143a987930f3e 0x144445486071762 0x155c46485590a9e)) (q (w 0x360c5f888da817b 0x14a42278455117a 0x1340338061017a 0x155c4648c9711c2) (w 0x164440b85110ab2 0x199c24784b10b26 0x185430886130c0a 0x1bd4473820b0072))))) (q (q (q (q (w 0x2f638088d30312 0x2e4400289f70995 0x98c45e887b0a52 0x18447085eb1b1e) (w 0x13464b881700ce 0x22a430a86070962 0x184c01c85e90cce 0x15642ab88c90c22)) (q (w 0x123c2c985910a22 0x62405e85e90cce 0x1bd438088e711a6 0x102c01c86110c26) (w 0x1844309839d004e 0x1cba013c8330072 0x13fc53e404d86b2 0x2fe3548b66817b))) (q (q (w 0x63621987430319 0x1322131c28d0439 0x1c621cec4e3024e 0x14aa201c11d023e) (w 0x1574205c7790f86 0x115e227840a8823 0x155c47386a714b1 0x20ce3568ab48e87)) (q (w 0x234e1ad83590ec5 0x10ca49dc109004d 0x1514367495388ea 0x45c5314a598e0a) (w 0x29f63ac81f494c7 0x1056013841512ad 0xc8420a89f10605 0x205a20ac02705be)))) (q (q (q (w 0x123c25885910316 0x63c20a49578d8a 0x184430989570cce 0x9c36285570072) (w 0x35f220ac8e70d36 0x105620a888f0e06 0x7a24f8c9570ccd 0xbec10f82db005a)) (q (w 0x62c1c1838505ea 0x1b1401381251152 0x22f45948b9683d3 0x1b144548d9306a2) (w 0xe4c1568b0e9153 0xd6c0f48bdf1152 0x114454985a31726 0x236c11981c51092))) (q (q (w 0x199c2fc88e10bfe 0x184c01c855712ae 0x36720f4c6c50c22 0x26ec47482f506a2) (w 0x212422881e91486 0x238446d81c50466 0x255c33385f90bfe 0x155c01c86110c26)) (q (w 0x105443d88e70d8a 0x63c01341e990ca 0x22a633785d8882b 0x1844309860513e1) (w 0x7a436285570072 0x1aac4f441e991ce 0xc4461e80590412 0x984192836702fe)))))) (q (q (q (q (q (w 0x27a60138199087e 0x27c6389877b06a5 0xc9401c87030751 0x9c0cc8367004e) (w 0x7a455ac88f0753 0x289634b8a2483d3 0xe820f4c2d503d1 0xa442ec42d5834a)) (q (w 0x2c7c3c64b55851a 0x4fc40b805500fa 0x9c0c1818b0456 0xc5c1ab838d0d8a) (w 0x9c16f832111da 0x1f60f488c90d5a 0xbd410c82d71691 0x39c0418d988457))) (q (q (w 0xb9c0fe82f70f1a 0xc9c18a831105ae 0x236c2ff8a2496cf 0x219403e887b038a) (w 0x112c5e74a25911e 0xacc0d480fb0b22 0xbd41158671070a 0x181c4738b93144a)) (q (w 0xd5c0f488c90d5a 0x223c03e887b0d8a 0x184c30b8b2d10ca 0xd5c0f488c90d5a) (w 0x2324356802716ce 0xd5c03e887b03d2 0x185c59640fb911e 0x290c32f46078c26)))) (q (q (q (w 0x9c303865f91ce 0x60c0f488c90d5a 0x1b141c6818b102e 0x223c03e887b01f6) (w 0x181c1bd865e8c0f 0xe340c1818b102e 0x7a446480270d8a 0x3ec447807d10f6)) (q (w 0x140c1fe84f280fb 0x71446d85c70b82 0x185430882f5037a 0x19fc0f488c9004e) (w 0x2db418a887b05ae 0x9c3568d63064a 0x219403e81e91192 0xe40c183a081f7))) (q (q (w 0x19a2303c0270656 0x181c2c8848f0e06 0x1b1401c86110c26 0x197e1ab80fa8c0f) (w 0x181e03e83570c0d 0x20c17b80e712bd 0xc540fe82d71306 0x23241ab86ad0622)) (q (w 0x9c32f832f03d2 0x181e303887b00fa 0x328a32fc5031949 0x42c01385030656) (w 0x1f40f488c9004e 0x9c2818142944b 0x2cb41cd8d70965b 0xbd407381c511b6))))) (q (q (q (q (w 0xda44738a4305ee 0x2324013832501f6 0x2194303807d03d2 0x260a07dca2510f6) (w 0xcbc18881fd0212 0xe6e1b386ad004e 0x7f44c1808312bd 0x9c19786ad0622)) (q (w 0x7a4464839b06ce 0x275203ec07d01f6 0x9c041c3210216 0x62c4ee881681f7) (w 0xe6e36280270306 0x2d5a07dc0fb10f5 0x181e30886170cfa 0x181c013850301b9))) (q (q (w 0x39c49d80fd0f1a 0x239e45e8607804e 0x168c4248bdf1b39 0x2a6c46d88e1038a) (w 0x149c368867d0d2e 0xe6c2c7844b0a4a 0x232401386110c2e 0x364c45e835103d2)) (q (w 0x239c07d86c500fa 0x21946c981e91192 0xb5c506407d911e 0xc9c0fe88390476) (w 0x1de01380770072 0x22f40f486071191 0x140c5c540fb9b26 0x12f44cf423b804e)))) (q (q (q (w 0x232407d823a8c0f 0x1f61d4807d03d2 0x32f207dc48f0831 0x25243c680b10212) (w 0x9c21f82610a06 0x1f42a781e91192 0x10540be817f02a2 0x2c603e854f06ae)) (q (w 0x35bc1cd8cc1102d 0x13bc3c680850212 0x9c28189251292 0x1f42a781e91192) (w 0x9c084871c8477 0xe6e0c58cc084c3 0x223c43280b10475 0x2c42a789e88163))) (q (q (w 0x42c32f407d80fa 0x7a44648027065a 0x1dc13040b180fa 0x9c193865f01ce) (w 0x1de03e81e91192 0x21ea03ec6970b81 0x255a03bc0b100ee 0x199c64b88c90e86)) (q (w 0x184c43285ef11c2 0x17a401c86150c22 0x2322058c6c500ee 0x1e343a180fd0cbe) (w 0x205c0ef818b0b22 0x23424784b1048a 0x23842f588db0cce 0x184c19384391a76)))))))) (q (q (q (q (q (q (q (w 0x17a401380390c22 0x2ad405886c500ee 0x19408f8130804f 0x1de029821c8073) (w 0x35a2058c3e50092 0x138c27081e980a2 0x71c10f423b81ca 0xdc41a642458042)) (q (w 0x99400d81510d82 0x29405480ab0fc6 0x34d2130c02705be 0x9bc3b143a98aea) (w 0x87c38a828d066a 0x47c1c88393043a 0x74a20ac1270252 0x87410c812d0886))) (q (q (w 0x10fe1f084e48873 0x131a221c4030e32 0x1e6421983c70a22 0x87402284e48c23) (w 0x35420f9c1f307c2 0xf1c4fb879711a6 0xcdc1c54613875e 0x16ca30ac7730676)) (q (w 0x1ea41df84c71086 0x138c27284730a2a 0x183c07580f1082a 0x1c5438786150cea) (w 0x7cc07580f10886 0xcd458646178b46 0x1c2c0f883910726 0x32643e7884b024e)))) (q (q (q (w 0x185e30b83b1114e 0x145a32fc701155d 0x2f0c26343418682 0x1e4446a46c5877e) (w 0x95c3b086748e3b 0x11d431c47438c1e 0x21241068a8f1096 0x2f543f087ed1752)) (q (w 0x343429289b28ec3 0x156c5c9478d96ea 0x182c31887630866 0x2ea4424820d151e) (w 0x110c38a87e10ec2 0x1f3e54982a9055a 0x1f3c44d87010f19 0x168c36280eb01e2))) (q (q (w 0x1c042a2873c8f1b 0x205e28986748e7b 0x1c543e386150a56 0x83c54748438886) (w 0x1dd4107c60b0422 0x31dc239852b0f7a 0x4744f784e309ca 0x113c1d782eb1086)) (q (w 0x168c26583c30992 0xf7c5ee48439526 0x70454c486593da 0x2ba243dca8f0432) (w 0x308c67289990ae6 0x149401381950e02 0x26642b98c48911f 0x6543808c2319ca))))) (q (q (q (q (w 0x61403848bd804e 0x236e29288bc9193 0x2e0c42448e18992 0x13941098c7708e6) (w 0x1f3c08e89ef09c6 0xf0c264844f075e 0x21943d448e78996 0x2196009870f0e86)) (q (w 0x210c467888f0991 0x47c5c986ea9087 0x15d427188e3023a 0xfe2375c8df0a9e) (w 0x106c0688485014a 0x67c3758c8c890b 0xacc4738813119e 0x13241d785251086))) (q (q (w 0x14aa375c4cb0786 0x13842018c770f8e 0x132c22783af09ca 0x12b428648438992) (w 0x14aa447c41d0836 0x10ac1f2493b8856 0x1e8c3e389578a56 0x17c098811f0806)) (q (w 0x49426e83dd111e 0xef4261884312bf 0xf0c264844f075e 0x1bac2fc85cb0996) (w 0x19bc2d18ad48dd7 0xd541238ce306be 0x6242c18393066a 0x277665584e09307)))) (q (q (q (w 0x8446b589e98b22 0x113c4c188e70426 0x1c3c09a806d0992 0x1c343c384030f46) (w 0xebc08e87150f06 0xf0c0c4812f023e 0xbac37588e78996 0x1bac42e88e10dd7)) (q (w 0x35ac47489e891c3 0x100c38787a30866 0x149c097811d023e 0x1bac43188e10312) (w 0x132c1d7844f0786 0xbac30b86eb8992 0x1da3c6c6eb0f1a 0x100c38c84e500ca))) (q (q (w 0x139423983e480ef 0x139423980b091c3 0x94c20a498389c6 0x874386875103ee) (w 0x1e8c4c18129023e 0x260e07580f100ee 0x6544f4c00d0b2d 0x138429284ad0a9e)) (q (w 0x260c1d88b751136 0x28961bd81b8941b 0x2e4c39e88d5119e 0x86c21681bd0ebe) (w 0x138c270812907ca 0x35b43974a9b81ce 0x2ad6469855d155f 0x1c76013873d0e39)))))) (q (q (q (q (q (w 0x1d0a56acab50ebd 0x6f438e4ae98c1a 0x238407381290436 0x2a6c2a78ae915aa) (w 0x1e8c3f6875103ee 0x1c3c38687150026 0x3ac07882eb0e32 0x1d7a470c2a9055a)) (q (w 0x1b8254dc7e7155e 0x10cc6b686c50cde 0x1b143bb4aaf8fda 0x18dc1a187e50ce6) (w 0x1d940a6872f0d66 0x156c5c38aaf0e82 0xe1c10d81bd0e3a 0x153c2398053070a))) (q (q (w 0x19427184e50266 0x3ac07388e1023e 0x53650682a9055a 0x12b40d5854f13d1) (w 0x226c40384e10a4a 0xacc0a683b116ea 0x536375878d141a 0x168c30b86c50f9d)) (q (w 0xd0e07580f11a42 0x163c23685270f51 0x185e2c884e10896 0x1c765c88a9d0b25) (w 0x1d0630b85551ad6 0x100c387801315d2 0x34b23c6c189023e 0x1394099855500ca)))) (q (q (q (w 0x1f3e0c4878d09c6 0xd0c3e783af067d 0x3c407382eb029a 0x30320a6c6eb01d6) (w 0x65419fc69b0a8a 0x39c2d5885d0687 0x10ca3e7c14d0dd6 0x201e38c8b91179a)) (q (w 0x139402485550aa2 0x6243c6813309c6 0x53442a88630f9e 0xbac37580f101d6) (w 0x3c42398d2c829b 0xc7444846eb81d6 0x17540de86e70602 0x2be2373c21d043e))) (q (q (w 0x1e3667289990ae6 0x24743738a430ec1 0x2d02373c69b05ae 0x2f945f98b5f022a) (w 0x4d40c186e7110e 0xc743c646e78b56 0x22423e7c195115a 0x24743e787050dc6)) (q (w 0x2d7a3e7c5ab0d36 0x203c44382c90322 0x1b9c03680270f9e 0x19d43b9833b0666) (w 0x132429285270a26 0x138c08e814d05d6 0x143c2d186c509c2 0x144c51e85b68dcf))))) (q (q (q (q (w 0x1dca3e7c0e7098a 0x421a0c6710682 0x224416f81bd1606 0x1ac45f288e1971e) (w 0x1a6c3e783410cea 0x1b9c09480e705d6 0x1b14201871510ca 0x53417585a313f6)) (q (w 0xd06271811f023a 0x238a373cbff1121 0x1f3e1b389111996 0x98a373c69b0dce) (w 0x1acc1ae812b16ee 0x1b7c372812b8b22 0x98e292852b0dce 0x1b9e44383a91121))) (q (q (w 0x1dca3e7c69b0f9e 0x53413149e98676 0x100c3e384c9089e 0x11b4215870d0f0e) (w 0x132c1e18d2d08ea 0xd04271811d023e 0x2fe447a426389c2 0x166c3778155095e)) (q (w 0x15d437f898102fa 0x7da377c0270342 0x1bfe10d821f050e 0x3c43868751055e) (w 0xd041318129023a 0x632131c4e3023e 0x1b42398589041e 0x4744f784e5025e)))) (q (q (q (w 0xbac2648c7710ca 0x27ec5498263029a 0x1b9a0c6c5a30d8a 0x15442ad869b175a) (w 0x63407380eb10ca 0x168c54989fb0d8a 0x636131814d05d6 0x210c3de84730ee9)) (q (w 0x132c2278c770a56 0x100c5c8420f8992 0x16242aa812f0683 0x19409848658992) (w 0x1b9a47ac4030e32 0x241f246e78aba 0x100c47a879d09ca 0x1b9c4c0c4330eee))) (q (q (w 0x113c63b888d10ca 0x2fca4f7c4c90996 0x1f3a506c211037a 0x28344c088650aba) (w 0x113c2928c7713de 0x1f3e26583c30992 0x13944c0c0530435 0x1bfa4f7c11f00ca)) (q (w 0x1c3427287510252 0x3ac07889ef0dd6 0x6340a687cf055e 0x39c53c418d84c6) (w 0x21fc18e84cb0b6e 0x5340c683af0766 0x2e4441b885c831b 0x132c29283c30806))))))) (q (q (q (q (q (q (w 0x1a0443188550992 0xf7c18283671226 0x244c33b86ab10c2 0x214c27184e106ce) (w 0x31c2131c18d029a 0x6b457f8c5f06ce 0x534429831d0b56 0x217426485250a9e)) (q (w 0x218c26583c310ca 0xabe0c6885504c6 0x3202182c7051159 0x1bc40d681650e0e) (w 0x1f3e01385ab05fe 0x1f3c42e856314c9 0x98c2a782af01ce 0x53442984dd063a))) (q (q (w 0x1514672414d831a 0x2f220c6c1ad0e0a 0x34ac205426386de 0x1d451642af911a) (w 0x2d7437245638fe2 0x22441578b910dbe 0x7bc0f885d50022 0x2fd4012802f0436)) (q (w 0xec408f811d07be 0x1324265844f09c2 0x1dca157c4e3111a 0x2fd23e7c1d30496) (w 0x244e1d8811f023a 0x1792506c44f09c2 0xbc10d85f503de 0x1aac2d38a0d004a)))) (q (q (q (w 0x222427083dd1116 0x28f416f82ae947b 0xabe27184c90996 0x28f636886af0dbd) (w 0x29e62ff870116f5 0x2354557c7011769 0x2b5616f801111ba 0x7bc2ea83850dca)) (q (w 0x2f5c10d821f0312 0xec45fa8025005e 0x1d4c156875e9607 0x86c37f821f050e) (w 0x2e4c5068025005e 0x255a596c11f1686 0x1d443ab87bf0f42 0xbc5eb86ff0312))) (q (q (w 0x13845818a0d004a 0xabc227811f023a 0xabe27184c90996 0x1efe292861f1479) (w 0x12bc0b381510ac5 0x221c4028b470a8a 0x1124229858d0172 0x28c3df84c717ea)) (q (w 0x7c42ea83df054e 0x238410d86ff043e 0x1ca45f181bd03ca 0x13841d8870d0ea2) (w 0x7da229c8890d3e 0x336c0e9821d048e 0x6a420a45638dfe 0x47408f87151726))))) (q (q (q (q (w 0x9bc1af83888e53 0x336c0e9824b048e 0x86c0f78ad486bf 0x114c30b872906be) (w 0x1c3c3c3874b15d2 0x4a438687150026 0xabc07380f1024e 0x47c08e814d05d6)) (q (w 0xabe27083b109c6 0x86c0f7831d15c9 0x2834012802f06bf 0xe2627184c90996) (w 0x2f6a229cb910b1d 0x4a43dfc35f037a 0x138c157838901ce 0xebc5fa42af829a))) (q (q (w 0x1b9c3ba4389823a 0x2e1c3ba46e7911a 0x1b9c1c28ad50aba 0x1b9e2c4852b0f7a) (w 0xcdc39785d10ce9 0xebc0f786e68ba3 0x94017821f0436 0xe4227838917ae)) (q (w 0x13240a684cb18ee 0x94017835f055e 0x113c01c814d0712 0x106a1afc4c90996) (w 0x234440a84af0bfe 0x1b42c489f711b2 0xf74239805f00d6 0xd7c2728131025e)))) (q (q (q (w 0x31dc1de83af089e 0xabc0a684c90996 0x1c3c6b5852a86bf 0x4c57487090f7a) (w 0xbac08f80f101d6 0x29c05046e78a22 0x5440a987f104ca 0x2f8c0b3803704fa)) (q (w 0x9c443819502da 0x1acc2e8838c806f 0x336c0d4821b06b2 0x158401b80a7882a) (w 0x1b9c21184470a52 0xabc2a785250a22 0x2ba43e5812701ce 0x1c543a585630026))) (q (q (w 0x4a4075870d0ea2 0x53408f835f01e2 0x47c1c445d185d6 0x221c2a280368dcf) (w 0x153c2b080a7006f 0x2ba43e5812701ce 0x1c543a585630026 0x47c094870d0ea2)) (q (w 0x2ee444840a785d6 0x11242c980a68e13 0x1b9c2118427088e 0xabc0a685d1098e) (w 0xd7c09380eb01e2 0xd7c09480e70f7e 0x6540068cb4814f 0x22ba2e8c54f1136)))))) (q (q (q (q (q (w 0x14942e885571076 0x5340538b75113e 0x336c4f740a7855e 0x17463a680770e32) (w 0xde2198447006d 0x74c4f746e7911a 0x93457487490026 0x1acc2ea86e08f7f)) (q (w 0x6a41c2821b11c3 0xe2a4abc74b19b6 0x74c33a826f0db6 0x87410f86150ba6) (w 0x1c54696874b12ae 0x1d1c54d495788e6 0x9a41548cdb070a 0x255c1f089ef0162))) (q (q (w 0x1e8c27284730266 0x2f1a058c7bf0ba2 0x1acc397838d0b9e 0x255e15681a911a6) (w 0x185436d85d30ce9 0x1d2c4ab83910872 0x19409687151a5a 0x1584373812d8162)) (q (w 0x1efc3e880e70a9e 0x3c40758c990ba2 0x139423982eb029a 0xd7c1578511014e) (w 0x139423987bf1722 0x29c64c85d1055e 0x5341af80f101d6 0x156c01b443985d6)))) (q (q (q (w 0x184201bc88d0a9e 0xdc213c561084e 0xabc272847301ce 0x29c64c85d10fa2) (w 0xbac1af80f101d6 0x4b201bc88d029a 0x32643df84e508e6 0x1efc21380f101d6)) (q (w 0x17443e884e508e6 0xdc07880eb1932 0x5341af80a7055e 0x9c3c8403785d6) (w 0x155c448854f025b 0xf1a157c037055e 0xabc0c485930892 0x32642e88799006e))) (q (q (w 0xd7c07880eb014e 0x10e426382eb029a 0x29e34f8bac806f 0x237418e81ad191d) (w 0x336c10e42af919a 0x39c5f244278436 0xde1af80370873 0x4741afc44f17e9)) (q (w 0x27fc00c46e7823e 0x200462f8b07014a 0x2645be47bf804e 0x1efc0b3816d02a2) (w 0x12bc0ca85690ae6 0x32a3dfc0271002 0x2c1c052817b02be 0x3e24abc80118be))))) (q (q (q (q (w 0x54c04c826504c2 0xc1c0b3816d03c6 0x12bc3df895701f3 0x9409a81851002) (w 0x1a7c42a86e7003e 0x65416f852510be 0x132c0a6802710ba 0xdc27182618992)) (q (w 0x1efe0128bf48dcf 0x1efc09a81890dcd 0x534271811d023e 0x1324265844f10aa) (w 0x1a7c07c46e7806e 0x27da07cc02705be 0x13940988473004a 0x27be012813492af))) (q (q (w 0x132c26488650b12 0x31dc4ab826110cb 0x218c42a814d0dce 0xdc26484cb089e) (w 0x9940a9817884c3 0x1ffc62f829300b2 0x2eb41b38b5f0622 0x1b9e013869f063a)) (q (w 0x113c2718c7712ad 0x1b9a4ffc4c90996 0x217c13088530326 0x22f2130c037029a) (w 0x282373c85d0a8a 0x5b40f281e301f2 0x1a7c2238545060e 0x153c42e819505be)))) (q (q (q (w 0x1c3c3a086e681f3 0x215408f81270806 0x98407580f110c6 0x81439c46e7806e) (w 0x17942df85c50666 0x1aac2d385f505ba 0x14540da88610cea 0x18444fb878f07c2)) (q (w 0x218c42a83c717ea 0xef423983dd10be 0x217c34f82eb004e 0x1394271885f01f2) (w 0x3ac07880e7029a 0x3e601b86e704c2 0x217407c88db098d 0x1c7421940f9806e))) (q (q (w 0x154409980490e32 0x215442980f90312 0x98407580f110c6 0x1b9c27184e508e6) (w 0x9840738bad006e 0x53401b885f0d3e 0x3e66718352806f 0x21a40e282fb05b2)) (q (w 0x9862ea8a04829b 0x2e4c0d487731a56 0xd446a242dd8862 0x21f228ac1c505f6) (w 0xb7428a8611924e 0x168c33a82d7029a 0x14ac21585131a5a 0x5361d887150f06))))))))) (q (q (q (q (q (q (q (q (w 0xb7637d857519c9 0x132c227811f0299 0x23d43f087c70992 0x138c08e84e10762) (w 0x132426584e3141a 0x21cc1d4887c829b 0xb6413589f08a2b 0x22344348a3705f6)) (q (w 0x1ce62ea86e48dcf 0xe1c17d8515165a 0x138c37384e1070a 0x87c14384cb0992) (w 0x940178bd70436 0x536265814d0786 0x1a341bd86fb1519 0x1ca4308887d0d0e))) (q (q (w 0x3c443c886910e6 0x138c198814d01e6 0x49401b84e10762 0x1dcc1998b3c829b) (w 0x34b41d385a30cea 0x1c54295842b0a26 0x1c140d083670762 0x100c3e3802710e6)) (q (w 0xec4271811d023e 0x132c264844f09c2 0x9d416c83528d0f 0x344c0e28a3705f6) (w 0x1c543c1837f0d0e 0x47c27083b1023a 0x132c2718a0d09c6 0x54c59e46878992)))) (q (q (q (w 0x1c142a283a702ce 0x9c1b3819310e6 0x1a1e34380e701e6 0x21cc1b38705074d) (w 0x10c429546e78306 0x1e0c38987c50e53 0xb6413583530ef6 0xdfc3738a3705f6)) (q (w 0xf7c4b44741854e 0x87c1438740917b 0x132c227802f0436 0x3c40358bd70992) (w 0x53601b814d0d0e 0x132c1d78879041d 0x344c304820e8d0f 0x1a1e34384cb075e))) (q (q (w 0xe443c838912ad 0x137c4214389875e 0x183416d86748e83 0x4c44ff87bf0c1e) (w 0xe434383890e82 0x132c22783af18ee 0xe2601b814d0992 0x21e42018b990a29)) (q (w 0xaa42d18a9a8d0f 0x234c34384150d8a 0x1454385855b0aba 0x47c09487150e1e) (w 0x3cc43c886b01d6 0x1d062ad85148d0f 0xab40d48ab50a29 0x1e9422180770fca))))) (q (q (q (q (w 0x21e443584330eee 0x60c64640778e82 0x19415981331006 0x1b142d186eb1306) (w 0x1a1c272847300ee 0x21ac075854f0a8a 0x1dca03bc0f310e6 0x63443446878e2a)) (q (w 0x3cc439854f00ee 0x1bae646880280ef 0x21ac0ca84150566 0x1056439854510f2) (w 0x654058806d0dd5 0x151443580770a2a 0x3ac2a7841510e6 0xdc0a6886901e6))) (q (q (w 0x282058c38901e6 0x1ae424b84af002e 0x166c0b682810c52 0x151452c86970d9a) (w 0x28601381ad0e0a 0x21cc03b88750162 0xdc1c480e701e6 0x21f203bc14d0a9e)) (q (w 0x49419889230822 0x31dc00386e710f2 0x1324227814d17ae 0x86c10f82a703de) (w 0xdc07884cb005e 0x34c2058c07700d6 0x4941988935111a 0x1d442eb86fe8503)))) (q (q (q (w 0xa1c4b4875b08ee 0x237a1c4c21b043e 0x182c2eb83671af6 0xe1c13582810712) (w 0xbec16b867305b2 0x7bc14380b1146e 0xbc26f821b043e 0x132c63b8131089e)) (q (w 0x3c40358bd70992 0x53403b80070002 0x4ac6a84007806e 0x6e443e40778dbe) (w 0x11d4434836700ee 0x1e1c47388771956 0x28344f687a31722 0x47c08e84030e1a))) (q (q (w 0x138c43c84e10762 0x132429485270996 0xa9c1b38b8480ef 0x60c0c4821f10d2) (w 0x1dc0358bd7005e 0x11b42c840778996 0x49c20184330163 0xec403b80f110f2)) (q (w 0x2912095c4e309c2 0x2cdc095814d877e 0x4ae2718077024e 0x131c2c6844917e9) (w 0x4ac2b183df1722 0x1c3438a87510e96 0x3c409381290806 0x47c08e887900ee)))))) (q (q (q (q (q (w 0x1de27083b109c6 0x27b42368ad70dfd 0x1c343048b910ea2 0xf0c68981c50806) (w 0xec4271811f023a 0x14a429384cb09c2 0x2392095c0f30992 0x22345a188150f4e)) (q (w 0x9ac14389f08503 0xbec10d821f05b2 0x244c0178a370713 0x4d40c481870502) (w 0x132c294812b0f7e 0xec403b80f30992 0x138c270811d023e 0x62452a886880ef))) (q (q (w 0x19443b81330d46 0x10cc38784030886 0x15442aa854f1ad6 0x3ac078855710fa) (w 0x21ac03b887910ca 0x6242c9412b829a 0xa0637c8bb8829b 0x131c224814d10d2)) (q (w 0x4ac2e884331722 0x21f443280f101d6 0x15542a7886b10f2 0xdc03b85510aae) (w 0xcc4493412b800e 0x239433a828105ae 0x3cc432860f0c1a 0x153c2ab812b036e)))) (q (q (q (w 0x49401b800700ee 0xd440e582fa800f 0x1b94289895280ef 0x4ae38a88d30dc6) (w 0x3cc1e180770806 0x53608f811d089e 0x290a20ac44f1225 0xbc51b82fb0706)) (q (w 0x5343df8135082a 0x215442983a910ce 0x1324265844f10c6 0x474270885101e6) (w 0x1c01b84e3023e 0xb5c5518b3c8b1b 0x168c3828675074e 0x215421585131a5a))) (q (q (w 0x47c08e84e10992 0x138c2c683670342 0x214407984cb0786 0x17460138037000e) (w 0x14aa373c5f9111d 0x2174264844f0ba2 0x132c1e184030f8e 0xdc271885101e6)) (q (w 0xc6a2e8c00710aa 0xe9c34089870e22 0x9c34b87050d9a 0xbc51b82d70dd7) (w 0xd9c2e8885f082a 0x138c270858d0342 0x3cc26484cb0a4a 0x1c42e803710a2))))) (q (q (q (q (w 0x4bc02488c8882b 0x1c9420184e50262 0xea420888668b1b 0x132c227886310aa) (w 0x105463b885d0992 0xdc003885101e6 0x17460c48616882b 0xd7417b824706a5)) (q (w 0x1b7c6a886710d66 0x1c440dc88668e23 0x11d42e8885306ce 0x2e443c3878310c2) (w 0x1c3438a870f13da 0x132c22783c30806 0x47426484e10a4e 0x105443284e3023e))) (q (q (w 0x2154431885101e6 0xd722e8c007006e 0x11d414884330f16 0x244443386df1486) (w 0x28dc429867105b2 0x1a5c09a802f0312 0x174442f87bf1226 0x138c270811d023e)) (q (w 0x113c20a88650a4e 0x3cc26484cb0a4a 0x1c428885510c6 0x81c6bd4037806e) (w 0x168c3fc882f082b 0x36c19f8675022a 0x253c16f819501aa 0x207c41586e306ae)))) (q (q (q (w 0x16ac270805101ca 0x1bc461287f0867f 0xc40a0816d00f2 0x25040d3810b0d36) (w 0x1e845734031910e 0x36c33a85a307ca 0x1b8c695835b129e 0x10ac270805101ca)) (q (w 0x174401888688ba3 0x138c01b8513067e 0xc61e185ab0a4a 0x11d436f86af0cbd) (w 0x39429587bd0eea 0x1a6c41584e1089e 0xcfe40f84cb0992 0x1fda2e8c0e50815))) (q (q (w 0x66c28581491312 0xc8416f83150d56 0x1d0638089608e23 0x1c4446783211591) (w 0x35441ab894f01aa 0x3942e8847507be 0x1384028844f006e 0x21ca2e8c3c309c6)) (q (w 0xc419f85d11a4a 0x132c2648525006e 0x20d437b8cb68063 0x185219fc81f1056) (w 0x36c38a87190ec2 0xe2a2e8c5a30cea 0x944123828d06aa 0x1bc159821903ee))))))) (q (q (q (q (q (q (w 0x1d6439285ad0dfe 0x1e743d186750efa 0x174469683e501b6 0xb72146c05101ca) (w 0x20ac41a82dd832a 0x13240188525006e 0x21241068a8e8ba3 0x2352106cb830c72)) (q (w 0xc84456461595da 0x17e425684168e23 0x142c0cd8d9a8ec3 0x149438087108efb) (w 0x174626485d10b56 0x1c4610380ff0ff5 0x14942e88bff11a9 0xc428a84c90062))) (q (q (w 0x20ac18e83048063 0x1c42182c5ab103e 0x2eb4355831715f6 0x2c122e8c32b05be) (w 0x1e9e2d587118656 0x1ef643989af0e81 0xdfc01b83050f4e 0x20d41b786ee860b)) (q (w 0x42c57f46ef9056 0x142c48d47a78656 0x149418280309087 0x4c3a140318992) (w 0x183c306867501b6 0xdc07283c30062 0x138c27080510996 0xf942e786748027)))) (q (q (q (w 0xc621585131a56 0x1e6c3e083058a56 0xf1c06d878f0f26 0x14422780e517ea) (w 0x19b21f2c4e309c2 0x29e2215c61f0bfe 0xa9c15987fd095e 0xf94012802f043e)) (q (w 0x132c19f882d1056 0x1c144b147438992 0x1d0c410882d0a4a 0x222a3a1c4c91056) (w 0xc5c1ab86ab0e72 0x7bc19082df0622 0x22f239cc4e110d2 0x1d7c3ae81f70062))) (q (q (w 0x6a43d0875b0ea2 0xa1c39c8b93055a 0x94017821f0436 0x113c07283e50006) (w 0xf9627184e100a2 0x145430a877d0a29 0x1e6e35b8ca68c2b 0x185245ec7170241)) (q (w 0x142c65e43e587ca 0x13241f284ca8c2b 0xf9601b80130e86 0x19d43a685d3084d) (w 0xf1c06d85130f32 0x1442278bf513ee 0x6c438383aa8ba7 0x1c0c4b148c98656))))) (q (q (q (q (w 0x1ef446488cd11b7 0x1ef6017821f054e 0xdfc27185250ba6 0x34aa2e9c4e107be) (w 0x36c28986750b9e 0x174c01287bf13ee 0x1384028844f07be 0x1d342b145d389c6)) (q (w 0xf1c3c787990e9e 0x113c292837f0f7a 0x1744467456380a2 0x24322e8c8370d36) (w 0x1744439850b064a 0x1e3c0da86750d5e 0x943df83c701b6 0x14942e9856300be))) (q (q (w 0x138c2708051089e 0x17463cb83c68ac7 0x1df446a45d38e96 0x158c29285151232) (w 0x42c053456381ca 0x21f2157c2af014f 0xabe1578873141e 0xdc3a1856307c9)) (q (w 0xf9600984c90996 0x23942b1c6fb0f35 0x236426485251686 0x4e00983e511a2) (w 0x105a095c7190255 0x29cc4ba86590cae 0x21ea1f2c69b0a4a 0x1e946bc81a90baa)))) (q (q (q (w 0xf9435786df08ea 0x149c1ee80e51726 0x2ffc41a46579042 0x130c40f850d0cae) (w 0x144292803709ba 0x195e2c284e309c2 0x11d42c883851aa1 0x2e4c154896908da)) (q (w 0xf7c0f889688e87 0x1d3e3e4875e8e9b 0x1ba3a1c2ad0e85 0x1d343928ce31a1e) (w 0x168c1ef887b1722 0xc6a037c52701ca 0x35442f283570d22 0x21dc23a86ab0bf2))) (q (q (w 0x8740f7874d1af2 0x1441ee844f0e16 0x200a392cb9309c2 0x11b42c8818b166a) (w 0x17c0378d7910ee 0x21a45c987430e4a 0x113c1de80e50106 0x138c270805107ba)) (q (w 0x832037c3c30a4e 0xaa43d28d790fd6 0x1ad419c8c9c841b 0xa3607287a5051a) (w 0x2242588b3110ed 0xacc106880311d2 0x289443b420d87ba 0x83443e828d11d2)))))) (q (q (q (q (q (w 0x195c037808310d2 0xef401b80e50786 0x138c2708051089e 0xc090406f8a4e) (w 0x8365c889f70e76 0xf9435786df08ea 0xf7422783bd01ca 0x1374286852700a2)) (q (w 0x20d2146c5850986 0x20b414686579076 0xa3627184e1103e 0x149c22780e50419) (w 0x17d448185be841b 0x1a5c47488770b4e 0xa34041820d10ea 0x1441de803700de))) (q (q (w 0x35e2037c4e309c2 0x16ac5d9428d88ea 0x261235ac525103e 0x18cc54c887b0382) (w 0xd72392c5a30baa 0x1c9454786e503e2 0x168c06d86750d66 0x2e446bc878b0e32)) (q (w 0x1e9a392c52700a2 0x1c9423685910306 0x16ac1bf852509c2 0x19fc13d8a3c8e87) (w 0xd5c18a83a1107e 0x11d443b8d510d56 0x1384392832511d2 0x9c0d2837f0a4a)))) (q (q (q (w 0xdc07286b50e86 0x2dc41a46b589c6 0xda418a40b7903e 0x19441d34725864a) (w 0x1b3433b836f1896 0x1adc37c8c6b034a 0x1ad405b871110fa 0x149401b85ab0786)) (q (w 0x20fa1b7c06f089e 0x27dc474882f06ce 0xc4235ac02701ca 0x9410d81ef06c6) (w 0x2fcc3ff81bd0d6a 0x9c40f882d063a 0xd5c38183a48d6b 0x11d42c88d510306))) (q (q (w 0x39427089f708da 0x11d42ea8d788e87 0xa9c16a83570dca 0x94017821f0436) (w 0x39435a832b0e86 0x20fa16ac4e100a2 0x21dc51e83670c56 0x13844fb88e908ea)) (q (w 0x1d0e01388750d2e 0x87c153870313b1 0xc943a18025005e 0xb5607286b505aa) (w 0x29e29280a70e21 0x21f443a86b71951 0xdbc16a80b7014e 0x1494271803700de))))) (q (q (q (q (w 0x21e2037c527089e 0x1bc053c8310106 0xdc26484cb0026 0x1be23a8a3c8027) (w 0x179216ac027158d 0x304418a436f840e 0xc5235ac6810d5e 0x86a3a1c02706c6)) (q (w 0x35a4010802b0e72 0x138c270805101ca 0x1ce601b80131042 0x1df6010802b043d) (w 0x1df43d3c8bd0351 0x1ef64a7805101ae 0x39439c8b431726 0x14400980d7006e))) (q (q (w 0x166239cc4e309c2 0x15d437d88871282 0x221c41088910336 0x20c19f45758a4a) (w 0x183c3068674867f 0xdc39c833e8df7 0x1f2604188348e73 0x10e4009483797fe)) (q (w 0x253a39cc2eb0e72 0x39427184e100a2 0x138401681e890f7 0x7a607284e3098e) (w 0xbea45ec013006e 0x290a464c1bf06a2 0xbe417d821f0702 0x20b2473c025005e)))) (q (q (q (w 0x3d412f48f59a16 0x4aa486c0e504bf 0x132c464844f11ce 0x14407287bc8257) (w 0x21e44348b9301ae 0x138439c80370026 0x9ac17d47bd89c6 0x1ac421948e7837e)) (q (w 0x244e37286e308ea 0x14448cc0e5129d 0x250668588889237 0x1b9435884750815) (w 0x174446949538dc6 0x6fc4a0895792a6 0x21ec16d82f9038a 0x14945a184e101ca))) (q (q (w 0x260e26484cb089e 0x255a506c1c517e9 0x4ac16d82f9038a 0x3944c188871192) (w 0x2d0c27184e100a2 0x255e26484cb089e 0xf0c0958941110d 0x132c29289570006)) (q (w 0x138402880e50992 0x1ef44868b4309c6 0x138c2708051006e 0x8ec535877c8f7b) (w 0x21cc382881f064a 0xdc39c87bd0026 0xbec13a861c8e73 0xcf24abc1c51102)))))))) (q (q (q (q (q (w 0x20b419ec6eb0d2e 0xbe40e283670342 0x23d24c1c70505b6 0x132c4c1887b0786) (w 0x1b9a4c1c4c90a4a 0x212441786ff00be 0x1baa373c4c3038a 0x1b3434686af1822)) (q (w 0x1b9a375c7050d2e 0x20b40e285bb077a 0x1d442a281ad0dd6 0x39407680f50e1a) (w 0x13744c18a590c32 0x138402883dd006e 0x9c52646e789c6 0x346a375c7050362))) (q (q (w 0x3d44a74983804e 0x1b9a522c051141f 0x1b9e39c87bd0dd6 0xf0c17c82db10f5) (w 0x313239cc4cb038a 0x9c41583250332 0x3b407a887a94ab 0x1ef43738a5494d7)) (q (w 0x239c4f846e7806e 0xe2417c47bd850e 0xe2626581c3004a 0x1ddc3aa88e90dfd) (w 0x1bfa52ac7350e6e 0x86c3af874d0ea6 0x14a452a81208e9b 0xb401584c7164e)))) (q (q (q (w 0x2d0c072823b0042 0x138c06b84e100a2 0x295637380370026 0x1b8a53cc8e913ed) (w 0x35e2546c6b3066a 0x2a6e29485271686 0x2a6c23a861308c5 0xb6c17b8a79151a)) (q (w 0x3940e181bf10f6 0x132c27184e100a2 0x132439c85290a4e 0xe2443d44639686) (w 0x118c17c82db0256 0x1445a180e50992 0x39412f84e309c2 0x295427184e100a2))) (q (q (w 0x2372095c6e7006e 0x253a12fc8cd0752 0xe2602880e50386 0x246c01287a7043d) (w 0x1441c482f905b2 0x3940e18a0c8713 0x3e45fa4463889e 0x132c227870f0efe)) (q (w 0x138c27080510992 0xbe416c867305f6 0x86c3de821e81f3 0xbec16c80f9004a) (w 0x3941c4846305f2 0x138402884c90996 0x187c2e340f989c6 0x16841de825f0d2e))))) (q (w 0x7140de85130cea 0x1f0c3ca83c688c7 0x714231844f0a56 0x3e400182db05f2) (w 0x236207cc4c90996 0x234447288810ac6 0x132429280f90c12 0x3e609580370026)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,6198574430962116272153),(5,4685909894469454929945),(6,1777731),(7,16778772667),(8,17114218662),(9,415979288739577498482359214100),(10,8523422683936004055175),(11,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(19,235),(24,807175292440344976820114178054),(26,1044953874766020741),(27,756661917842055193),(28,391835709247488007),(30,9003002018649834406021),(31,140752790921397),(37,151043193563002863555249766407),(38,69826370871355),(45,9076770979996205637767),(55,73753182850556913884192839),(59,454899300049461268),(62,1062977070778040484),(63,7084310912915574169664),(65,1482905),(71,8412530502476195242009),(80,1031448024625717396),(83,7181074456),(88,436900846203625504),(91,869278299422359576),(94,1013430876867526816),(95,130857387729111),(96,8560257638483614703761),(99,3837161484502867968005),(110,118761685926023),(114,548888),(124,415979288813396001076315234324),(125,972886384317628497),(141,222108194734179),(149,50779570365235191695974441),(150,17114579125),(156,981901280825409620),(163,972878685924491417),(164,972878685320454277),(166,95042366040467542734908474590808709660651551459581975),(167,1643869942170574854),(171,224307217989731),(185,122610311659660),(198,15101313217),(212,14905446628855839596585),(218,213861857525859),(219,5704802357),(220,17114652862),(221,9445746397715736240273),(231,10773132750418941878276),(232,10773348923201055662084),(233,10773348927599370608644),(244,28413151353713248478363669),(249,3837386685925183266823),(250,1324083581899038726),(251,1324114368627269638),(253,1040432680737775752),(262,17614299425298978765985462968905818118),(263,2150173131189818190109711517515780),(264,58830852235300),(277,609123927142031802585676324900),(281,463926291520200745),(283,454892702778163205),(284,141574580437447695475963824553650510938116),(285,3468379727613890043908),(290,3837377657284981858309),(292,1071984270167023791),(295,436884902009765913),(298,572010484829134927),(300,134152768102421),(302,9003038031501988372648),(303,125352782102624),(304,274854124593148583168899940393),(305,140203236507841),(312,13429698115553714602052),(320,17114579137),(326,274854729019115365490154291206),(335,8191282198221545406598),(337,1076482369484349600),(343,7121132332470818832436),(356,1053948428160475281),(362,138001058799788),(366,17114603740),(383,101167217803412),(386,57828030196640418545517407514449559558),(388,633896030687146750061927792800),(389,12952707139),(392,12752191654),(396,382835107532316694),(414,77379702077552901546819744),(415,815220808229486616),(416,17614238568164834107961725334996574212),(417,1026944422246678676),(420,9076897086833086128283),(421,12950091770787864870978),(431,30226576895548098724544516),(433,128655814025388),(434,1148546560793501868),(438,108313439240333),(439,9076843046387410583687),(441,140203437580460),(442,77380661402828025145704620),(444,17114775727),(446,1153061709118619823),(452,144297004978645049646508673891361993424914),(461,436884902143926289),(462,3468402264857574121497),(463,125908847091925),(468,2089185),(470,80273342496835),(474,108311694327940),(475,109411205955716),(476,116008275722372),(477,124804368744580),(482,1459212463857246212),(483,1459221259950268420),(493,1679553),(497,1468220762757849094),(498,9224344923239093805149),(508,1035945575865442438),(511,572013784035156047),(513,15089828501747556081668),(517,32040076413534073967444034),(518,1099008066820260036),(520,2576128491969815615468933743214658),(522,127006345150599),(530,1053948428160475305),(531,722988418703555085364703068164),(533,140752857989296),(535,12148088980),(537,15053020595190753755202),(539,112709740839044),(540,12953493525),(541,113809252466820),(543,56630687481863),(544,120406322233476),(545,123616465476724470424158212),(546,12953395335),(549,53332622811168),(553,1010191112170181827389920133152),(555,32040076413534073967386690),(556,1044953874564694152),(562,122060287959250),(575,77379554490087314904563872),(576,14295670937),(578,4706088545150464891001834642219144),(608,981902380739747986),(617,120960574496901),(619,604186074354943536044875022504),(621,140754602860749),(631,122060287959238),(634,932341890627543180),(643,1153045213960413332),(650,98964503003188),(653,74357940935342691024781490),(662,1567303803656110161),(696,1153061708850012367),(698,7084117230640316284952),(705,436884902143983641),(710,1012661248707280656749383811076),(718,123709488275604),(719,1153045214430666912),(722,56631627014151),(724,15436906723),(728,981902380337037398),(732,1153027619291472032),(734,1153055660395110581),(737,1062977070777794724),(740,7121298989301028356233),(744,1824012829767278596),(745,1319609671501783044),(755,1071984270166909094),(771,14429618323),(776,828761299429081140),(778,123705326993553),(779,980480551227332701892322541600),(781,200118431940684),(782,200118431744044),(795,1648378493358686254),(796,1648386740299874350),(803,135255165436070),(805,1144045712428351662),(811,125904282959896),(815,16779215073),(816,572024229798355023),(835,19949416080169151068422148),(858,1130504673486168158),(866,468429893161099341),(871,17181802716),(873,382838957635182617),(875,72241878047170970334658756),(884,1153061709118496990),(885,15101075609),(887,8117436670731625431064),(888,125355601207437),(889,99517145022617),(893,876594),(895,88859885123832280323784710),(900,1153043563283464256),(901,3837377666631099293704),(902,1769950938648330244),(903,1787965337157812228),(904,8412706195644597207193),(905,1751958533056086060),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(909,945855437886095507),(910,1010191112170141291144915992608),(912,3252489),(913,3318025),(914,1148553157863162009),(915,9224471042172615540923),(916,1567311500640231500),(917,3350799),(918,19949194593122984313012228),(919,69826370846779),(920,3252501),(921,114905475432480),(925,3350807),(926,123707206172820),(928,123709823385753),(929,1107991623554711724),(931,3252517),(932,3285285),(934,79328117625517378872391409611159713054468502150250502),(935,32040297616812779986280454),(937,3252519),(938,3285287),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,1040455223477846212),(945,1819512527466643500),(946,1842030525603495980),(947,17248010304),(948,17114243245),(950,1153049063056842928),(951,1751932144374407186),(952,1769946542883889170),(953,1819486138784964626),(954,14352044320389790793794),(955,14499618272979467206722),(956,14794766178158820032578),(958,468400752277233669),(960,17181917397),(962,3350845),(965,3350847),(966,77379554481081214154571840),(968,140203437834421),(969,3252549),(970,3285317),(971,3318085),(973,140754602991836),(975,3252551),(976,3318087),(978,14942340130748496445506),(980,14610298737421724516418),(981,140203236540585),(982,8113236217891572607519892135428146),(983,1837537925454839866),(987,3285329),(988,3318097),(991,30225949706249592599814150),(994,3318109),(996,139650124464152),(999,1000343807017002160010809196548),(1001,9261364524271848161428),(1002,134154714259620),(1003,1153027620230996121),(1005,80273342496875),(1009,756685010740740136),(1012,1026900988382969956),(1015,954843394345042004),(1016,864771401797632064),(1017,1143994578694602878),(1018,963850593599782998),(1019,1035908187637710950),(1020,684627416702812184),(1021,1008886589873487968),(1023,125906430894253),(1027,17614319707707675723291174294605840388),(1028,1153022671824756909),(1035,53882311630898),(1037,1031448024491663570),(1041,17181745339),(1042,810728206269186100),(1049,123709958054101),(1051,120958426791960),(1052,968375086901174407),(1053,2089189),(1054,122609573044256),(1055,1053969319149895852),(1056,125908511531215),(1057,9408852908467262062745),(1058,17114759381),(1059,123709353525382),(1060,59380540940324),(1061,56631627399206),(1062,1144045712428376238),(1063,1153050160420790432),(1067,8560329682881567031432),(1074,262472608284899506942170570772),(1078,54429382639636),(1088,3984965149811403989012),(1095,70125593698984025629327496),(1098,3984965149812410720297),(1100,3837377668281373466665),(1102,117110337872050),(1104,2150098844208105591415719610859524),(1106,1044962122311188646),(1108,554003234286264358),(1109,1044962122311188649),(1110,9445759907412959469736),(1112,9408893424370630099113),(1118,415979288739600017582222377001),(1124,292763115857453076),(1129,14905541226988472623148),(1133,15369732289),(1136,4685936904520669290535),(1139,238717721305751572),(1140,56631359103055),(1141,101167217877125),(1142,135252682408117),(1143,101167217844357),(1144,1098984424098644121),(1145,112713163554964),(1146,1013430872638783512),(1147,9408911461862038323398),(1148,1013432525396541492),(1149,99516540936332),(1150,15101255887),(1151,9002984002601855647877),(1152,118211795656837),(1153,130304208306228),(1154,130306355789908),(1155,1153057310669373660),(1156,1013428675763445896),(1157,833250047998459944),(1158,3136185196506557620230),(1159,495453140528439366),(1160,140204108906689),(1161,1010197459362776192571587182654),(1162,32039854985043496312889349),(1163,140754603114716),(1164,108099036648620036),(1166,140204108947676),(1167,119307280056404),(1168,968365188880334983),(1169,17114267814),(1170,122060287959187),(1171,17114267826),(1172,1049444273005002792),(1173,1049431632111239192),(1174,1099005867797004484),(1175,1099005867797004501),(1176,101715093749800),(1177,101709120864280),(1178,864792295471300672),(1179,127008090284242),(1180,1108009217821393049),(1181,1567305453124837452),(1182,833265441161150488),(1183,9003024536647971258573),(1184,1013430875323138112),(1185,1144033612632408160),(1186,140754603114732),(1187,123709488275652),(1188,122060287959175),(1189,104466155454618),(1190,1026943867390058592),(1191,2435078316766309433348),(1192,104463940657294),(1193,2576128491969778721973088668893246),(1194,101165338624136),(1195,110016086962603933848379412),(1196,15503909077),(1197,990910679573176468),(1198,1153027619828342944),(1199,21194137887087461830310050987996463217170375147524),(1200,1153045214430232729),(1201,17181745372),(1202,16442359860),(1203,137997232881726),(1204,262470492037476332793191841836),(1205,1053966020816339089),(1206,1098995419416273043),(1207,1153027620231119017),(1208,118210855846020),(1209,135252279705663),(1210,140754267373749),(1211,9445881489759491399833),(1212,140754267570269),(1213,887308094182588581),(1214,104465954054279),(1215,1013428676703101064),(1216,3837242545447534395399),(1217,12953321625),(1218,17282012711237326575327518455906025508),(1219,9445831972705994678446),(1220,972878685320454279),(1221,84122639433780),(1222,118761551708308),(1223,101715093651496),(1224,1841985443277717510),(1225,1053947328648847525),(1226,101715094102056),(1227,17181671629),(1228,2097357),(1229,1108004270019068039),(1230,1044958823105200264),(1231,14094074003),(1232,1745043),(1233,1040440927678963844),(1234,1071984270166769830),(1235,104465954103465),(1236,134152768102548),(1237,14295670953),(1238,14429986997),(1239,6641553030194527731764),(1240,468430992873914404),(1241,17181671533),(1242,106115221553312),(1243,106115221495968),(1244,123709555400902),(1245,69825498669118),(1246,950360687787524228),(1247,8560118007651766681736),(1248,140200082030758),(1249,1040432680804884615),(1250,140754267414709),(1251,1144045712428294318),(1252,633896030576569881606447734944),(1253,140753327849651),(1254,9445881489759491399840),(1255,1153049061915730089),(1256,382835107062530056),(1257,118209849475238),(1258,12349513876),(1259,869295894495019144),(1260,1153027619828400281),(1261,118761551667348),(1262,12027736554903505084422),(1263,9371954918370892693659),(1264,76775054650753708889211022),(1265,1044961022799683748),(1266,74357940935341591244529842),(1267,274854729019115366590001463342),(1268,1819488887564034066),(1269,1148546562739855541),(1270,17614360265099242864697709635766894596),(1271,310765968152494085),(1272,3910998007541573992492),(1273,436900846270783557),(1274,88859885128367218314510342),(1275,262473514794756239832709087236),(1276,69825498636358),(1277,3837377684775725506565),(1278,1794263),(1279,262473514684107295087332081684),(1280,73753182904656193364131925),(1281,12349513875),(1282,3837377660034230853670),(1283,127005942497449),(1284,12349513861),(1285,1126034063099600964),(1287,210469755910001258964296286214),(1288,1153052362061512877),(1289,127008962560169),(1290,140750441873584),(1291,122058542899360),(1292,184665178586136593),(1293,314473646127153998484904353836),(1294,959366238378991749),(1295,81919790981188),(1296,134152768102564),(1297,604185469855126720988161867943),(1298,2089191),(1299,8634116660276118233255),(1300,105011884277870),(1301,122060287959253),(1302,62871226962398830050476096),(1303,67623992074260),(1304,1126021967399051474),(1305,140202498285778),(1306,936845489248239752),(1307,382835108740366361),(1308,1062946280693858449),(1309,990879888885031045),(1310,9003074078437123407966),(1311,9003056068993060544676),(1312,13221142548),(1313,69825297104947),(1314,210471267547021728106296811538),(1315,140750441750688),(1316,74356870952116169260892192),(1317,14832672853),(1318,1153050160420618393),(1319,1053966021554659518),(1320,137451705688218),(1321,70126110266374231575543984),(1323,8560320698775009263749),(1324,15839535297),(1325,238708374114467845),(1326,120957017686163),(1327,7674638263316085088398),(1328,7674624745369370738828),(1329,1031445275444158597),(1330,9371909852130196578344),(1331,1040437078246555688),(1332,1044961022799421613),(1333,3468379745757778083861),(1334,120960977207444),(1335,118759605084308),(1336,1319612968828518444),(1337,137455329968221),(1338,113260906021007),(1339,292766963879641105),(1340,17614360279956639067036608074281926660),(1341,8264789916147530276873),(1342,1841997539046645766),(1343,8560262142083107856517),(1344,9445746397716005191887),(1345,828750302635163781),(1346,7674633757517434462344),(1347,74357239914028594649227462),(1348,1040455223679320279),(1349,118761685827731),(1350,69825297096763),(1351,495453140528439334),(1352,572010485164728352),(1353,463926292795170823),(1354,1107994922089595015),(1355,990887036851585172),(1356,314470321470415540720478142508),(1358,5704917069),(1359,1153045214162165920),(1360,9445746394417134698656),(1361,12752216242),(1362,1071953480082833553),(1363,9445831965006997397652),(1364,1071978770998018193),(1365,127005942497455),(1366,8707854109071897624645),(1367,1876193),(1368,126459138875433),(1369,137451705688242),(1371,17181917413),(1372,9076843046387410083975),(1373,125908511531156),(1374,1107986675349397639),(1375,127005942497415),(1376,999903582626250897),(1377,1026917481862799460),(1378,135252279730351),(1380,127006345199797),(1381,14831755284),(1382,12349390911),(1383,12348547111),(1384,468430992873930790),(1385,134156258082939),(1388,1148546563343655089),(1389,1040455223477846152),(1390,118210252128422),(1391,127008962699433),(1392,1099005867797004493),(1393,9076870068535266418886),(1395,1819515279198765102),(1396,219909506629650),(1397,17114267829),(1398,17114243225),(1399,140202833838261),(1400,1044961022799356068),(1401,3837138962656105013265),(1402,454896551270432809),(1403,532369834048249402894339637383),(1404,981897982156210240),(1405,1098979476296319109),(1406,8412706181899628052628),(1408,743151119899574340),(1412,752158315597078564),(1413,752191854459879465),(1414,3910984495093021786156),(1415,4021732513529488326700),(1416,792721505079361671),(1417,7822234720708013883476),(1418,1130538760897487046),(1419,3173137230899041058820),(1420,131404458352762),(1421,120960709206164),(1422,968373436022988947),(1423,14429888659),(1424,127008023109777),(1425,9999917124),(1426,21103644601263457654040081686669410348),(1427,53332421550148),(1428,572010485097603104),(1429,8634058124478226407589),(1431,15839494337),(1433,1837529677708247086),(1436,140753864720571),(1437,14430150804),(1438,128655813984433),(1439,571992890025566240),(1441,8523702366),(1442,32039965719555534293139522),(1444,135252682358823),(1445,16779149525),(1446,9003074086139946451116),(1447,118761551708365),(1448,572024229395554366),(1449,1144034165945630846),(1450,468430992672546863),(1451,1126034063099600916),(1452,17114341552),(1453,106115020202153),(1455,106115020226720),(1456,6494033124651959386247),(1457,108312969494662),(1458,1108013067185963183),(1460,10805051408),(1461,135254830145749),(1463,3837377657284981891077),(1464,118761685901510),(1465,69827176046639),(1466,6174711875),(1467,69825296998447),(1468,8634058129426028748932),(1469,1153049063325302960),(1471,128658431287441),(1472,15906382015),(1473,4021795574921199894577),(1476,604181238061297200769406279688),(1478,633899658055086078284514689222),(1479,134152566636692),(1480,123314344747336099095494722),(1481,69825297129531),(1482,101166412406932),(1483,4021795574921199894572),(1484,1010197459362780703868869771330),(1485,76774722528260949912895504),(1486,110621398422651286210592814),(1487,1026940575633997924),(1488,32038895664264827462058000),(1489,3984965149810598518789),(1490,32039854998555396720312336),(1491,122408425186410819356295234),(1492,200118431744049),(1493,3099395315889445421062),(1495,25389877416323669033009156),(1496,119688342092277903713206338),(1499,140204243271902),(1500,17181958366),(1501,140202632470718),(1502,135254628827351),(1503,981897982155882520),(1504,32038858743756181790359570),(1506,1108013067185807526),(1509,3837386660635610390535),(1510,55531511914573),(1511,1824002384541089808),(1512,127008492937429),(1513,468430992672219143),(1514,468430992873758767),(1515,382828510462550021),(1516,486445941273698340),(1519,3837386691975785865248),(1520,1837514832556367876),(1522,12953493652),(1523,1108010317802823878),(1524,1153039714992767040),(1526,1459212464192790532),(1527,140203236540631),(1528,486445941273698372),(1529,12953493668),(1530,30225949706249592599789572),(1531,17114759388),(1532,1053966022494265479),(1533,184724061036560),(1534,17247526976),(1535,17114562741),(1536,468429892825489444),(1537,1004420928095387712),(1538,17614157431096058850378155918396276740),(1539,121502545199136),(1540,436895898266763281),(1541,74355727109816730387775496),(1542,73752887702681426312036500),(1544,105011884277854),(1545,1153049061915730065),(1546,74357498236003469619675302),(1547,8560262142083711697029),(1548,70126110225840184721735812),(1551,70126110225840185393381574),(1552,936844940499099788),(1553,17181663413),(1555,31435871794158843363450912),(1556,1153061708313215148),(1557,1468220762757849127),(1558,17181548741),(1559,12013486178),(1560,1765480330611507246),(1561,292766964148076561),(1562,454914145603756037),(1563,1148552060566388914),(1564,1886474563802689492889026456379398),(1565,1153045214162182304),(1567,1126034063100747996),(1568,1013428677709955220),(1569,140200686059680),(1570,756689958543065128),(1571,9445777926760882086064),(1574,128655813968032),(1575,950343643813716100),(1576,6678527591384127406120),(1577,17181671597),(1578,1153045214564942037),(1579,9003056068993060610221),(1580,756688860038086696),(1581,9003074085041173471396),(1583,815243901531111464),(1584,12752191527),(1585,17114505409),(1586,50583239565337),(1587,2211040168855196347782115659120706),(1588,828750302635262097),(1590,140753327890645),(1591,1153051262550024368),(1593,1153045214564909216),(1594,140752589611168),(1595,52232909922324),(1596,25390246427772384673071110),(1597,46733808017433),(1598,51682885181459),(1599,1153027619627016352),(1601,15101255873),(1602,17181802723),(1603,1153045214564942039),(1604,120960776315013),(1605,1013411082570825881),(1606,1013431976714305681),(1608,9076870068535266394319),(1609,55529833930793),(1610,69825498636355),(1611,1071984270166999255),(1613,8560118005452407775367),(1615,495452590436589606),(1616,604184865318429929681886445700),(1618,972878685924434068),(1619,140754267447516),(1621,1468229559052197894),(1622,123707407409300),(1623,140754602811582),(1624,71637415128356456358346950),(1625,1144006672785416293),(1628,1013428677710069908),(1629,121502545084448),(1631,73752592523266994566897812),(1633,999917878962151559),(1634,1099005867797004452),(1635,1153045214564942040),(1636,9445746396616225063007),(1638,14430150861),(1639,20937491111692352326935629716389249044),(1640,1108009218291196083),(1641,972865490711117959),(1642,118761685901447),(1643,815244452025278612),(1644,16778961005),(1645,10773348927599706152964),(1646,981897982155816976),(1647,15101255815),(1648,123709958054086),(1649,468429893160902701),(1650,1153045214564941984),(1651,9445795942808658911401),(1652,184665178586120209),(1653,9003002018649833898131),(1654,9003056070092773687460),(1655,8302025743848535875744),(1657,135802035544212),(1658,127008962699430),(1659,8560262142083242205337),(1660,1108007568822436055),(1661,1013428677710069956),(1662,1153045214564819104),(1663,923334691372802184),(1664,12953395366),(1665,1153051262549876912),(1666,1098997070630109380),(1667,1013428677844312197),(1668,1062977070777794597),(1669,15369773276),(1672,135252279607443),(1674,9076843046387410346119),(1675,118210252030003),(1676,292766964148019217),(1678,17114636508),(1679,140752589652121),(1681,123707407540377),(1682,15101296793),(1683,1843353),(1684,7859141737249454194841),(1685,69826371084375),(1686,30830486412040401280090116),(1687,828755250907390100),(1689,16779092188),(1691,1022438075987951764),(1692,7859069662060277170216),(1693,8560118009301034016903),(1694,262471399174598938578800705602),(1695,262463237744553761983627837444),(1696,17614096561584327188230061121174118446),(1697,144295842370696156140246925981062556663840),(1698,110016086971624876998492201),(1699,73753182913658441998631081),(1700,1130532161679884457),(1701,19948751844240868136501252),(1702,247607956756593339174915981316),(1703,32038674249289998237229062),(1704,572017631654699070),(1705,1008926177124515936),(1706,140753462165709),(1707,121509860540440),(1708,454892702778335252),(1709,8560118009301034123397),(1710,1067474069577007252),(1711,135252078354585),(1712,891803995416363143),(1714,454899300049502253),(1715,134152566677668),(1718,1648378493358686257),(1719,7969889740290744451206),(1722,17614319628469840621752187167046950918),(1724,262474119257666047147430658054),(1725,127006345150630),(1728,972878685320454291),(1730,1108007568553951385),(1731,1107989974287269927),(1734,104464947396761),(1736,15089914069593136472110),(1738,75566866799999364458365013),(1744,108862792409223),(1745,15839535324),(1748,135251876954175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c46687411059 0x1ca2231c8cd105a 0x1a9c18d44298852 0x6c419281428a57) (w 0x20d444888d51286 0x158e0138c288287 0x23321b9c02706e5 0x17fc2e146138a8a)) (q (w 0x108c49d46e78c3e 0x1ce617783928e53 0x9da05cc0b90569 0x39450742778c36) (w 0x14407c80d7006e 0x246215ac4e309c2 0x1dfe028861b81ae 0x200a3d3c4e309c2))) (q (q (w 0xcfc439881f0c2a 0xdc3d3877d0566 0xad407c80e70256 0x21cc4d78842867f) (w 0x1bbc15785ab0e22 0x131c29285750286 0x4ac01b87a7005a 0xcfc15a80f901ce)) (q (w 0x13241af84ca81f3 0x144c19c87ae8287 0x239468e88d8855f 0xe0c0da87ac856b) (w 0x16443c78795069e 0x11b423a83c705ee 0x83400182db11d2 0x138c27080510712)))) (q (q (q (w 0xad426285290a4e 0x1efc06341b58a4a 0x29e408d40c797ea 0xd4c19c86fb0cea) (w 0x1e643cb81bf0f0a 0xb6c1e382f705f2 0xda4295411b8006 0xa1c3a688e5111a)) (q (w 0x86c16b82d903de 0x31c0e188e705f2 0x6d408d8bf50f7e 0x138402880e5098a) (w 0x46e294852709c6 0x13840dac0511219 0x46c53584ca856b 0x22244c1882c8237))) (q (q (w 0x2fd4224858a8673 0x132426380d701ea 0x138402880e50236 0xdc09580f909c6) (w 0x21f468e88748237 0x4ac01b8837067f 0x22f2095c11b0a4a 0x255a08dc12b0236)) (q (w 0xf0c16d87190fc2 0x132c17c85290257 0xd7e0e280e50992 0x9c41a81a51499) (w 0x1440da835e8713 0xdc07c84e109c6 0x53c5d441b58236 0x86c2d1828700a2))))) (q (q (q (q (w 0xac12289fb1746 0xdc294823b0042 0x6d4009811b01f2 0x8ea07cc4e109c6) (w 0xdc07c84c70786 0x4e0da80130236 0x2ee207cc2d90351 0x3e417c411b8dea)) (q (w 0xc00081c3018e 0x46a063c7a513ee 0x155406340f98a9e 0x239446e8d0b11aa) (w 0x31dc292844f01f2 0x31e07284c90996 0x31ca0a7c54511a1 0x3e400941b58a16))) (q (q (w 0x127435c8b528387 0x69c67e859b187e 0x253a0d3c5450e02 0xf7415384e503e6) (w 0x224258841b090a 0x169c0c588e31032 0x17fc22485bf0b26 0x3941de84c513ee)) (q (w 0x155446e88e5106a 0x10fa0f9c4dd0aa2 0x16842d388e317a6 0x1fcc2ff83d30b7e) (w 0x59c00281510086 0x7cc26385251722 0x69c46a8555031e 0x239446e86970c3e)))) (q (q (q (w 0x3d407681c3106a 0xdc07280c701ce 0x1ca2063c0130a9e 0x2e5c3ef85550f8a) (w 0x31dc4648c010c3a 0x69e0e284c91102 0x26020f9c5451a3d 0x153c5dc423b8092)) (q (w 0x13c022821a848b 0x201c11dc23b09ca 0x349c46a85550aa2 0x3d407681c3106a) (w 0x31c0e28211034e 0x31e009803701ca 0x102c4688d0b11b1 0x13242658525089e))) (q (q (w 0xd7e07a89f68387 0x10fe0cd87010369 0x105c02f813d1815 0x14e46a984990836) (w 0x253c27283dd0da2 0x1a0c34486910476 0x17fc37385bf037a 0x10fc46686970c3e)) (q (w 0x654672413d81ca 0x20ac3808545087f 0xef4223813d827a 0x1a04159822a8aeb) (w 0x32346538357102a 0x1c0417882ef0336 0x1bec46c814f0dc2 0x183c305883111a2)))))) (q (q (q (q (q (w 0x3942ba835e8457 0x118a177c0ed01ea 0x131c29280371a16 0x170454b81e686bf) (w 0x1a2409e85ff07a6 0x1a5c30f818f0da2 0x153c01b835f119a 0x131c29282eb0026)) (q (w 0x20ac380843e827b 0x14942058447027a 0x153c11582ef098e 0x70c07680f501ce) (w 0x4c2ab855b0aba 0x4f601b80e5018e 0x70e2198c011799 0x8ec07a80ed0e32))) (q (q (w 0x4f40e281a70422 0x394063855b0aba 0x2222063c013006e 0x20b419c88cd0362) (w 0xe24448413d92c6 0x221a0d3c76701f2 0x4f40d8c7010e06 0x2be209ec4c90a4a)) (q (w 0x129c24e86b90dd6 0x66c19c859b194e 0x233446d888683cf 0x2084050882c8457) (w 0x171a050c22b03ce 0x1411d81bd190a 0x53c34b861f0866 0x39c07280a10c26)))) (q (q (q (w 0x14942638575077a 0x3d407381b10142 0x156c2ae813d01da 0x2862a781a70aae) (w 0x4aa09ec70f0fb9 0x132426582f91802 0x31c0d3412b838a 0x70a0a7c0370026)) (q (w 0x140a7855b0aba 0x714108823b0256 0xdc07280c70142 0xea441a40a18026) (w 0x4ae5dc88d4818f 0x221a0a7c70511a9 0x22420d3c6f90dee 0x2e620a7c1a7029e))) (q (q (w 0x238427241a78ab6 0x20aa0e1c1210ac2 0x1cd40e141e799ca 0x1d5c37f87770f96) (w 0x70e10d80e50f4a 0x162448a838d0171 0x94419b81c30b0e 0x1dcc4f4821f0496)) (q (w 0xc01780250052 0x1dd43b5878f078e 0x113c63b80e50f4a 0x1bfa05cc4c90996) (w 0x1cdc01780250eaa 0x175c06d8121129e 0x2e4239847709ca 0x2e6265867301ca))))) (q (q (q (q (w 0x8ec2e8874b0f9d 0x113c05c80090002 0x21ca004c4c90996 0x2205cc88717e6) (w 0x260508013006e 0x29a0e1c79111c9 0x2600480a1006e 0x329c41a832105a9)) (q (w 0x2352053c79b18a6 0x29c115c6f50e02 0x29e292851504be 0x1cba125c70110e5) (w 0x104405342ef91a6 0x1bec050803701ca 0x113c0098c770012 0x1f22004c4c90996))) (q (q (w 0x149419f80a78236 0x242ab854f0992 0x260508013006e 0x20aa0e1c0270385) (w 0x92c0da433795da 0x21cc40f819b0a9e 0xce634485be836b 0x20b430f8ca70bfe)) (q (w 0x15141de869b0106 0xd7e19089a8867f 0x39c19f83899056 0x1c041c4433f8d36) (w 0xcfe19f869b01ce 0x131c292808311e9 0x329c62982d48713 0xe2441588cd0642)))) (q (q (q (w 0x20aa16ac4c70a4a 0xcfc16a87010106 0x2840098037036a 0x46c43e40098012) (w 0xb562ab854f036b 0x155c053c54f014d 0x4c01b800905aa 0x17cc2df40098142)) (q (w 0x9c1b242d58b4e 0x9960138264867f 0xd8a1b2c0271391 0x9c41f4363804e) (w 0x10460138a228713 0x213a231c027149d 0x9c4c94561804e 0xdd601383748aeb))) (q (q (w 0xc2200bc027002d 0x9c4c34309804e 0xb2601382c88b8f 0x6a00cc0270031) (w 0x9c5bf401b804e 0x185601389ea8ba3 0x2cf2377c0271719 0x9c56c46fb804e)) (q (w 0x1d360138c4c8e23 0x25aa3b5c02716f1 0x9c2124773804e 0x1e3e0138bf8884b) (w 0x2caa3c8c0271699 0x9c6a34795804e 0x1eb60138a268f4f 0x35223d7c0271161))))))) (q (q (q (q (q (q (w 0x98c43b4027804e 0x1cb2131c86910fa 0x684415472d81ca 0x1c1c2b047bd8332) (w 0x21cc19b88d48e0f 0x1f0e00b8824866f 0x1bfa004c20b0011 0x8401589fb0b46)) (q (w 0x1cc43a980f70002 0xae29287408043 0x28400380a70369 0x82c00985570a9e) (w 0xcdc1af80c6814f 0x29c00380a10d36 0x145410584c901ce 0x31e10580a70142))) (q (q (w 0x814160863f1549 0x207c1a1882a81ef 0x2426480e70b56 0x82c00380a1014e) (w 0x8237fc083066f 0x1e4042882501aa 0x21cc0cd850b0282 0x15743d483370dfe)) (q (w 0x39c1df80c70ab6 0x28400984c9098e 0x82c004800701ca 0x2bbc41a4021814e) (w 0x1494041881f1056 0x1c05080a70042 0x29c05085150416 0x2c8c1a140c78416)))) (q (q (q (w 0x16ac072840b077e 0x29c00480071056 0x4c2ae80210a22 0x2604180c70416) (w 0x207c439824b03e5 0x82c00380a10012 0x125c5a94009814e 0x643fb40218942)) (q (w 0x70a053c0170036 0x28443c80130a9e 0xd7a063c0090416 0x20c434d84c901ce) (w 0x155c468819b0056 0x244188879018e 0x82c00380130142 0x1c01b881c800f))) (q (q (w 0x4e07382fe8013 0xae4348c651041 0x28643e8c651069 0x2672063c6fd1399) (w 0x32920e1c08d0c0a 0x64c4e641f38a16 0x6c00c87c2866f 0x76431185c28687)) (q (w 0xdec3d746238c02 0x1bfe0c688728dfb 0xe92398c4250741 0x1f8a3a0c3670342) (w 0x10923d7c0170036 0x39c4ea436186c2 0x1f2e18f80088f87 0x1023e7cbd313e9))))) (q (q (q (q (w 0x12427240418122 0x3ac20181330e32 0xc843e547dd8312 0x201e0c78cd68f97) (w 0x106a41bc6050835 0x17dc676483f8116 0xd3c1a887628bef 0x20ac07988729087)) (q (w 0x142c046897e909f 0x22c6380859a90f7 0x22f6300861f0b85 0x236e3e587c30991) (w 0x23544a1808d1211 0x70e28581c291c3 0x20b2473c1950b35 0x2e52474c87501e6))) (q (q (w 0x242607388f5864e 0x3e443380a10992 0x1f72050c00711b6 0x2143f147dd81e2) (w 0x165c0a0878f11b7 0x5c3f145978a16 0x5542cb49158032 0x3222cbc16702a2)) (q (w 0x1f74432491b8152 0x255e03081329277 0x25ae07e81090ff5 0x260615d82c704c9) (w 0xb6c17b834f199d 0x132c1e185a30e1e 0x25c0a98264930f 0x4aa4c9c16d02ce)))) (q (q (q (w 0xa04429412b8dea 0x26be0ee8d66933b 0xdc413249c98d3e 0xc443ff89cd86ee) (w 0x177448781ef11ba 0x11cc23b8a0711c6 0x168c4fa447785be 0xc9c4a181468fff)) (q (w 0x111450187f29287 0xc8c34d82df15f6 0x25724f4c89110fa 0x283619189eb835a) (w 0x219446a814f13d5 0x224419189e901e6 0x20d4457800710ce 0x24ec5c8486581f2))) (q (q (w 0x113c265493b8aaa 0x275423b80e70816 0x1c43380a10a22 0x24ec3e580f9115e) (w 0x3e4457883510ca 0x342c46e44778142 0x2354292820f0786 0x3e405088af1276)) (q (w 0x11dc43e80f30996 0x83e07c883510ca 0x6640be81530e61 0x2244193854f06ce) (w 0xa9c3028d3a88ef 0x1fcc4be83570722 0x162447a810901fa 0x219c1078477064e)))))) (q (q (q (q (q (w 0x28605080f9000e 0x83c050819b11a9 0x2844a1447781f2 0x3e40038867041e) (w 0x2dc41040a188ee 0x1441ce894e816f 0x2dd4270858f005a 0x138c26480d7098e)) (q (w 0xda437c896e841f 0x245758869073b 0x1f2c191886888ef 0x11de00484770a23) (w 0x1f7420189ef0995 0x1f765ff881e8e63 0x1cc42c8846d1721 0xec43ee818910cb))) (q (q (w 0x149423b84e309c2 0xe72107c0a1041e 0x1c0158c651266 0x2082015c2eb0012) (w 0x32ac2c8439d873a 0x9420189ed0f46 0x138408f8183026a 0x222c01789ec88ef)) (q (w 0x248c16b81ff146e 0x132c23b80c7126a 0x3cc271811f036e 0x14a42938009073a) (w 0x31e050820f0056 0x4d42c8805f01f5 0xf0c4f6888a81f7 0x20121cec9290bfa)))) (q (q (q (w 0x17c0458135030e 0xf74191839d083a 0x6dc26584e1077a 0x24cc27180f3023e) (w 0xac2938529018e 0x143400480a1000e 0x83c2c284c309ba 0x31e48684c88057)) (q (w 0x11de27184e100a2 0x35e420b89871255 0x2e4400284cb077a 0x164430b848f08da) (w 0x161426184dd0a1a 0x149c27083dd036e 0x181420e46178a52 0x243426583bd0116))) (q (q (w 0x11dc30b818b0ffa 0x130c26e850d0012 0x138402883dd0b0a 0x284107802b09c6) (w 0x6244328c6488ef 0x138c0db84e108ee 0xae050820f0056 0x20da0f4c1e90991)) (q (w 0x123c1de83dd011a 0x4fc02a88da841f 0xb9c26480e7034a 0x1a9c1b487250622) (w 0x494003893310a6 0x163c0c18d2e88ef 0x2be230bc4c901ce 0x185c23b47258a72))))) (q (q (q (q (w 0x11de09280071266 0x24cc42981a51885 0x1bd462947dd824a 0x1f7446dc6fd10cb) (w 0x1c49984770a4a 0x11de050802b024a 0x1c642d682af0ce9 0x16b6107858a855f)) (q (w 0x1bca3eec62f121d 0x160457c46f3831e 0x189436548f58af2 0xaba491c69b0d6e) (w 0x132c17c82f7046e 0x11b43dd8494855f 0x7a40c580050892 0x163c264858b098e))) (q (q (w 0x138c270805101ca 0x1eee041885083d3 0x106c0c584b11005 0x2a3c1728b489253) (w 0x18bc321886104ca 0x217c1b985630372 0x1a9c37a879b10ca 0x1c09281e90a4a)) (q (w 0x190e01580a108ee 0x7a4292832711b5 0xac09280a108ee 0x261c106402b8c86) (w 0x4543fc41e98f52 0x149416e44778206 0xac575851485bb 0x1e6e257883e8c87)))) (q (q (q (w 0xac32187cb0a29 0x236e0a888248c87 0x24ae25686050cd5 0xc8c493867f1221) (w 0x1494003885d110e 0xbc0a1491198ca 0x250e17c82af1277 0x132c44d892705ae)) (q (w 0x233416b82ae929f 0x226c11886030a56 0x4d40c2880e855f 0xabc20e805f0116) (w 0x2332157c4cb077a 0x253a295c8cf1426 0xf741bd8911055e 0x138c08f811d09c2))) (q (q (w 0x1434415884f18ca 0xbac05084dd0986 0xac003885d0c86 0x24464b58d2e855f) (w 0x1b424a7c1251219 0x160433f8d530c5a 0x1adc09589270af2 0x4ae29283270dfa)) (q (w 0x1bf626589430991 0x1444a7812b0991 0x138c003885d09c2 0x284321802b055e) (w 0x4ae16e84c88057 0x144157c0f31219 0x190c05084e309c2 0x281a015c02b0256)))))))) (q (q (q (q (q (q (q (w 0xb1c332412b85ce 0x1eba16ec5fb0c76 0xd446a646438032 0x76c60c47af805e) (w 0x2fcc113822503ba 0x130c2708d0107ba 0x1072113c00710ce 0x64c1d085c9045a)) (q (w 0xef41ee822d9a02 0x3cc26584e106ce 0x130c286822710fa 0x28441a832309ba) (w 0x89e003802b10ce 0x89c2c2814f0e81 0x224400388670646 0x694448414f8056))) (q (q (w 0x3f422287f2844f 0xcbc1138d2f0212 0xac448800710ce 0x1cc45c8414f829e) (w 0x1e9a113c1890b1e 0x6f40ea88490c32 0x238c4e4830111ba 0x149434d82df140e)) (q (w 0x21f43e587c30992 0xc06015800710ce 0x2354286818901f5 0x13841ee84dd0986) (w 0x20d407984cb077a 0xbb430e88488743 0x1d8c5ea8b550716 0x50c38a87e100ee)))) (q (q (q (w 0x3194265844f0806 0x3cc37e82d90ce6 0x22bc271811f023a 0x53c01588350602) (w 0x20fc40c438b8142 0x4d446e81850c06 0xe2c1de80250786 0xf74205850f0042)) (q (w 0x219c2658585089e 0x13841ef80f3000e 0xc0463288af0742 0x2840158835029e) (w 0x23741e1895e8043 0x844718a130bfa 0x113c1de83a10b0a 0xc040798c650996))) (q (q (w 0x130c41a84e107ba 0x22bc00388670142 0x281a010c14f0056 0x2e54433430185be) (w 0x42c0158021000e 0x1c4338021065a 0x49415a438b8056 0xe2c43e84e30042)) (q (w 0x7a215ac0a10056 0x113c02888af07be 0x7a626485270996 0x281c1d0c6911155) (w 0x4940f445c98bfa 0xc9c2e488e3056a 0x138c27083dd0042 0x2840a7838b10fa))))) (q (q (q (q (w 0x2384015800710ce 0x840038867064e 0x1e462840218056 0x69409f88f1010a) (w 0x1c004869b0216 0x214c485800710a2 0x10ca015c0070012 0x2ca4225840308da)) (q (w 0x155c09380f10b22 0x1c0c1d140a18762 0x7542128363029f 0x1a6c18182ff05c2) (w 0x207c410893d03d3 0xac00380e70142 0x844fc855709c6 0x1ad43818974856b))) (q (q (w 0x1fc21c5c02105be 0x2824081841d00f6 0x1c1c58821073a 0x161428689d5077a) (w 0xf741d884c309ba 0x155c27189f900a2 0x149c29284cb089e 0x144401082b50992)) (q (w 0xd9c116438b8056 0xac288838b10d2 0x130c26e85850a1a 0x132c1de89f907ba) (w 0x992116c021056a 0x37c4a542b583f2 0x2d7c0ed87fb084a 0x2e4222836705be)))) (q (q (q (w 0x8b40f481930e0e 0x2a9a05cc02b0652 0xd3413241e98d36 0xc443f881f901be) (w 0x7544e6802712fa 0x1a6c16f8d6715f6 0xac05c8511085e 0x37e3828a0c8173)) (q (w 0x21a4288870513d5 0xac11680b910e6 0x1f5c1b083aa8173 0x2e4379802a845b) (w 0x6960d2886886c3 0x1c48587030459 0xac05c81a510d2 0x142c669402b86c2))) (q (q (w 0x66c2a28a5c8173 0x2e40a080850fc6 0x1c3dd40b98a16 0x3c438c41a58012) (w 0x9a41c9436181d6 0xeae21781a48717 0x102a212c3af08ad 0x156c264844f0aae)) (q (w 0x39c26583af0aba 0x6921d5c3ab0042 0x27346c64445900e 0x235a379c1f90a23) (w 0x7544e646fd9392 0x26445c847079ace 0x350c671838e8e63 0x168c37286331532)))))) (q (q (q (q (q (w 0x1b640fa8a8e871f 0x19d41c7874186b6 0x48410680db0b46 0x11121c7c527089e) (w 0x39c21744458216 0x168c36247a78996 0x1e9e3d381a48d8b 0x1f0a28bc7410a2d)) (q (w 0xc0437e47418f96 0xf0c4e4882c8dfb 0x2f043ec82768f77 0x34ac2e786750ede) (w 0xd6c1c183850d62 0x1eec09a89530816 0xbc01486fd07be 0xec45c980250786))) (q (q (w 0x1f1c1824029889e 0x2e4c38c86870f46 0x9de27080510762 0x111427080290349) (w 0x1d04264844f04ee 0x8401583ab09c6 0x197a014c7cb0f4e 0xb7c35a81a58d36)) (q (w 0xa408e882b0f96 0x841d5844509c6 0xf943e586b48053 0x143427083dd05be) (w 0xa426184dd0b0a 0x1e9c1de87410992 0xa601083ab088a 0xc16439824b19c9)))) (q (q (q (w 0xc121d5c79b1005 0x21cc2a78545032a 0xf9601480210aae 0x21dc43983ff0e61) (w 0x4944c785c903e6 0xf74003885110d6 0x35c07384e100a2 0x8426384e30996)) (q (w 0xc121ffc02907ca 0x27b4182c44711f2 0x6543948d2d0062 0x21cc34387a30f8e) (w 0x207c05080f106c2 0x131c06b852507fe 0x2e4c014886b0996 0xf9427184e100a2))) (q (q (w 0x21ca018c0210056 0x39c26281f30c2e 0xe3a0f9c00710a2 0x1445c986051252) (w 0x1cec3ac808d024a 0xef443d88731722 0xf742e4887707be 0x7cc264886b09c6)) (q (w 0x1c42884e1131e 0xac01483e50062 0x180c1d541f38042 0xf0c09a8875030a) (w 0xf744398277004a 0x47442884e1077a 0x2c213bc44f098a 0x2c627082270312))))) (q (q (q (q (w 0x1d4469685170865 0xe8418d42278e1a 0x21dc35581ff0bfa 0x244c1ab822707be) (w 0x52c1b083dd077e 0x144016870f0e7e 0x21ac05882770992 0x1c018885109c2)) (q (w 0xa40f9881f023a 0xac1f28b9309c6 0xc141e3414b8042 0x15140ca87990296) (w 0x9dc264802d06c2 0x7cc40f80b110e6 0x138c27080510062 0x21ac010802b07ca))) (q (q (w 0x1d32014c0070052 0x6540f3402b8332 0xc617580f3109e 0x23426580e712a9) (w 0x1c04018414b864e 0x153c01484cb0063 0x52c29280210aae 0xbac42784ca83e7)) (q (w 0x89c0f984c6844f 0x842ab80290296 0x1c0424e859a8297 0x39c292859683e7) (w 0x21740cd84cb098e 0x153c003814b0012 0x9920a5c0210aae 0x322a113c9cd142e)))) (q (q (q (w 0x115a13bc19b064e 0x155c1d7855d0ab6 0x39c5ca43058042 0x52c19383050992) (w 0xe86182814a871f 0x20ac26485450061 0x153c01483a118ca 0xc61c780210aae)) (q (w 0xc1426480e70171 0xc4004885d0336 0x8400385570296 0x3cc0768a448063) (w 0x6dc27184cb09c2 0xce205cc0310052 0x329c300861f0d2e 0xbc1c182fa8297))) (q (q (w 0x4743df8143026a 0x113c26283af029a 0x15cc5df414d80a2 0x6540f389990ad2) (w 0x14944a9814d0e02 0x842c2844f075e 0xc427184e10052 0x33942b4878c83cf)) (q (w 0x149406f8701032a 0x1d6c3c3835c860b 0x2e40f38304871f 0x7b411e41e784ee) (w 0x268c2e443059ab6 0xeae2c888ce8743 0xf964698a990dc9 0x1e941f283511871))))))) (q (q (q (q (q (q (w 0x24421f2c44f075e 0x254c1ab818f12fa 0xf921ffc3270a4e 0xeaa1f2c05107be) (w 0xbdc188838303fe 0x1b7c372867106ae 0xf946bc846d08ea 0x13141d78b9307fe)) (q (w 0x1441938125089e 0xffe1b885748757 0x11044be8c9b1a76 0x34bc57c810901fa) (w 0x106c0c184990946 0x221c10786050b22 0xc9c04683dd077a 0x13841d583270056))) (q (q (w 0xc4014802109c6 0x254a107c1e70172 0x113c1d7882b029a 0x1b941c18c38829b) (w 0x35e423684750b22 0x149c05883ab87ca 0x113c1d78b93029a 0x2c627184e100a2)) (q (w 0xc8c1b382cf029d 0x22c402414d910e 0xe7407d888f030e 0xef426e84c31042) (w 0x138402883dd075e 0x60c399414f89c6 0x18143a6861f1962 0x149c0a78525165e)))) (q (q (q (w 0x2c427083dd029a 0x130c26e850d0042 0x1314227820f03ce 0x1c01480310172) (w 0x1314003814f0646 0x130c26e850d089e 0x2e4058814d0a4e 0xc40f3820f0052)) (q (w 0x2e4c1d540b18042 0x144293844f075e 0x31940188a6a829b 0x2c601480b10992) (w 0x2c42928d250011 0x14401b8029018e 0xc405884e309c2 0xbdc13781d0829f))) (q (q (w 0x214c498802a83cf 0xdc01080b9029a 0xc427184e10012 0x2c4014814f10ba) (w 0xdc01480c7000e 0x2c427184e100a2 0x1bec1d340098062 0x176418088de8043)) (q (w 0x94c574875503ea 0x21e4431860d0c16 0x35447787da8053 0x236450988de8057) (w 0x139410883dd07c2 0x1d24000811f039e 0x218c1268ae90052 0x25f469188310056))))) (q (q (q (q (w 0x1b842ab835711a2 0x218c305860f0dbe 0x2443c87cb000e 0x7fc2ec88de8053) (w 0xae306860b03de 0x218c015837b0625 0xc647286a7000e 0x21e43e582df0052)) (q (w 0x2b3437040298012 0x182c30783a911ca 0x239201bc8630056 0x2342058c5571382) (w 0x218c01580b1006e 0x183c33a82d7000e 0xc201bc0090c1a 0xb5c30580370dbe))) (q (q (w 0x24306860f0cea 0x16343e384288063 0xde4538131004a 0xc6c2eb86ab11bd) (w 0x1b841ab803709be 0x182c46883a911ca 0x132c632802b05ae 0x22344ca883101e6)) (q (w 0x183433a80310646 0x183c014800710c6 0x4447240298012 0xb5c01485570063) (w 0x19d400388630056 0xa6004860d0c1e 0xac01486df0061 0x182c307867505ae)))) (q (q (q (w 0x1c00488630c1a 0x138c05084e0800f 0xa60ec8af08013 0x7ca018c63f0bc5) (w 0x1cc5b040378ae6 0x2863808ca680e7 0x2c630f86010b81 0xbfa05cc62b04c9)) (q (w 0x75413240c78216 0x53618182ff05c2 0x331a039c2c500e5 0xf2c2e1414f8a8a) (w 0x169c05841cf8c42 0x14c42a08342841f 0x77c1e985c2849b 0xbc26542c58c06))) (q (q (w 0xc4e54a83b685c3 0x12b443d83650385 0xd964ee858a8387 0x50a1cec3770635) (w 0x27da1d5c2f905c2 0x132400183e58a52 0x742205c3ab0996 0x10a617b82f906a2)) (q (w 0x7421f2c00107c9 0x1ebc51b444594e2 0xd0222bc0f305ee 0xd0626584c90786) (w 0x215a07dc3dd01f5 0x664116449d8bfa 0x145e0338a5a845b 0x9922baca750635)))))) (q (q (q (q (q (w 0xc6c34882e50062 0xbea018c6ab139a 0x1b222c6c4cb1276 0x1a5c31483cb0672) (w 0x172633e85228b2f 0xcd430bc26f13e1 0x189c1b183a28cbf 0xcda37ec323059e)) (q (w 0x15345a943378646 0x189c2c083748e63 0xdf436686cb1aae 0x153439243758d6e) (w 0x1c961b183a486fb 0x225239dc19312b9 0x16d239fc6cf0c32 0x61c50c4741838a))) (q (q (w 0x1d560c38ce88e93 0x22023b7c363074d 0x684392478d9366 0x1e9e31e89a48f37) (w 0x99219fc627067d 0x16bc26547af9566 0x1f1e0458a848f77 0x1bea3e5c63d0cd5)) (q (w 0x2a0a3ebc3a71566 0x1a5c6504807810a 0x6e419f8664907f 0x171219fc7110c76) (w 0x1e52388c3d303ca 0x2adc33286b90c7a 0x16fc1e5897b0596 0x1a5c2d3861f0b82)))) (q (q (q (w 0x17a440e85f1105a 0x189c3178664909f 0xe9c1ab83630dca 0x1dba42bc5570326) (w 0x20ac3de84ad139e 0xbac42782cf10ae 0x1dbe00385e9105e 0x20bc3b7833f1069)) (q (w 0x1e8a3b7c0070bd2 0x162648365000a 0x194433b867b0bc1 0x1abc0c183a70d9a) (w 0x354436f859106ae 0x1b3c6bc847508da 0x1429285290a4e 0x27e427183dd00a2))) (q (q (w 0x151442e43658aae 0x171c309c6130be2 0x189c6374651857e 0x215e466884f86c6) (w 0x215c2f8884f10b9 0x2e7a427c5e9074e 0x142c4b085411876 0x245242bc8cd02ba)) (q (w 0x142c4b085411876 0x17c442e815b02ba 0x1aec33f834d10ae 0x213c1ca86fb0ca2) (w 0xf2c681879482b7 0x17042df86b90df6 0x187c55b88230ca3 0x17a40ad86970b4e))))) (q (q (q (q (w 0x17a407283650f7a 0x23320adc0070ede 0x23323dec85d0be2 0x1e6c42e484f8f36) (w 0x1bec411884f0be2 0x1a5c662479b8596 0xd943cd89d8909f 0x56c3b785e901ca)) (q (w 0xcbc116415b800e 0x56e3b7815b0f37 0x2adc41186890ca1 0x2ac4328c61f0d2e) (w 0x223e2f4886110af 0x1dbc003815b0f36 0x229e65988dc82b7 0xcfe2f48651067e))) (q (q (w 0x2adc55848e18f36 0xcbc4bb48ef8d6e 0x238447188ef10c2 0x1c3b7815b11c3) (w 0x1dbe2f8882c82b7 0x23c62f4881d0ca2 0xcac48585f110e9 0x21d42f888509217)) (q (w 0x97437d89d8921b 0x1944485890d0d36 0x56c00385e911e2 0x242e3cd881e91e3) (w 0x2a44292847703d1 0x1aec298897483d3 0x18f431f8265177e 0x12b43b6892b139e)))) (q (q (q (w 0x60c4e181e91056 0x24f411682cf18fe 0x56c00385e91216 0x83a0f4c8f10416) (w 0x215a107c69f03ba 0x8b443048578bd2 0x20bc43b832b10ae 0x7a60ad800703d2)) (q (w 0x8b647188ef10c1 0x56c0f488e1016d 0x3f469740b7800e 0x2de38180b682b7) (w 0x17a42f8865111b1 0x7a43cd886283d3 0xcae05b80071062 0x234447285571685))) (q (q (w 0x2dc19587050df2 0xcae0738a40816f 0x217a470c6511059 0x23843cd88ef8ca2) (w 0x17ac38180070bd2 0x2de05b80070bde 0x2adc29286891401 0x1e6e34b861f12c6)) (q (w 0x23860a986bb14a1 0x1aac18d82050f5d 0x19462ff86508f5f 0x10aa478cb5b06c5) (w 0xb6c0a1442b895a 0xa3436f490b836e 0x19c44fc83c10a4e 0x132c1d581430992))))))))) (q (q (q (q (q (q (q (q (w 0x19444664143836e 0x1aec17287ae8783 0xd9c1d386fb0596 0x1382165c8570342) (w 0xb2c1e047af8762 0x215c0f4833f0286 0x3cc271811f023a 0x1c2f785f10416)) (q (w 0x82c328890c83d3 0x1c0f484390597 0x1a3418e86b48873 0xb2c264852512ea) (w 0x8b20f4c00703d2 0x10e40f482cb867e 0x7a600385ef0416 0x10e62f8818d0781))) (q (q (w 0x82c21c85570595 0xb2e2a780070bde 0x10e60d08acb19c9 0x220f4c2cb03d1) (w 0x223a165c0f310f2 0x1c2f483650dfa 0x17ac37e88ee86cb 0xc2c00385e906ca)) (q (w 0xd96191873a8617 0x2d0c292830b0d9d 0x64c2dc430b8992 0xc2c42882cf10a2) (w 0x189432142cb8596 0x57456586cf006e 0x1bec35d82e5069a 0x21740d08367074e)))) (q (q (q (w 0x5761b280f303d2 0xc2e16786fd18dd 0xb2c0ae885110e6 0x5760f480070bd2) (w 0xf7429286ab0ddd 0x218400489f90992 0x17a443188ef0bd6 0x259c4ba42cb800e)) (q (w 0x31fc0c1858f0a4a 0xb3c19483a306ae 0x1cf2165c69b0596 0x39c30981ad15fa) (w 0x6842b045b990ba 0x7a40ae82cb10ba 0xb3c47883a28597 0x57416585618652))) (q (q (w 0x132c4f78bf482bb 0xcfc2f5822c8597 0x1c1b285e911de 0x1bfa0aec1e902ba) (w 0x10e442e422d81e6 0xd9419fc5570a9e 0x153c2ab822d03d2 0xc2c1e0422d82ba)) (q (w 0x16e419f430b91de 0x8b42b08557000e 0x1c2f4830b0b56 0x8b60ae855703d2) (w 0x153c0f4899d10cd 0xd9405b822d02ba 0xc8c0fc8304816f 0xef4565814a82bb))))) (q (q (q (q (w 0x50c29541e98996 0xeac33886df0b9a 0x2d0c08f811d07ba 0x6dc00384e309c2) (w 0x2de38180b68287 0x1bea116c57308fd 0x18f457c43059046 0x30b455b86650d72)) (q (w 0x170426b85bf04f2 0x222c34b861f0b4e 0x82c2f885ef1112 0xb1c288430b8bd2) (w 0x17ac44581ff0486 0xcfe04680070bd2 0x2604336849906f9 0x2224411861f12c6))) (q (q (w 0x208442985e9067e 0x2dc003830b1266 0xb5c6d48a4286fb 0x155c26585af146e) (w 0xc21d5c0f3000e 0x17ac44580070bd2 0x1e9a1e0c0b7000e 0x273c1e0443987d2)) (q (w 0x1aac1d58887095a 0x17a42f5888b14ce 0x1c185885310d2 0x22221e0c37d016e) (w 0xc2c42983c103d2 0x21a41be80f3000e 0x273c01841e9816e 0x355447a437d895a)))) (q (q (q (w 0x1adc2f486e90c76 0x2dc00381e91122 0x17ac55b88888783 0x224435b83c11116) (w 0x7a605b800703d2 0x4a16ec62705b9 0x10e433582290442 0x266457c84990c7a)) (q (w 0x12643e540139846 0x128c312866c8443 0x1aec4c0822115f2 0x2b2c36643c18d72) (w 0x222c1e0869b0026 0x17a42f888530bd6 0x4e05b800703d2 0x2be431f84990cc5))) (q (q (w 0x2adc41186b904ca 0x29a42df83cb0c3e 0x17a42f7888b0b4e 0x2ada1e0c61f0d36) (w 0x214c0ee85c10d12 0x4c444861f0782 0x1a6c05b80070bd2 0x19242f1401383d2)) (q (w 0x1aec57c82650f5a 0xcfa0f4c6810d72 0x17c442988211266 0x1aac1d5433f800e) (w 0x17ac44585f114ce 0x1d9c0d8833f000e 0xcfe05b88690026 0x14a4028828d1479)))))) (q (q (q (q (q (w 0x2c9c4fc84e30a4a 0x169c2df83bd098e 0x223443f85ef1116 0x187c34b80070bd2) (w 0x155c05b833f1112 0xa3600987670362 0xef41e581e91415 0x17a42d380290b7e)) (q (w 0x222430f8697000e 0x131a0f4c0b710a6 0x173451e85250b5a 0x6c42ab800713f2) (w 0x187c34b80130ece 0x7a444588531112 0x7a605b833f051a 0x20820a1c0f30285))) (q (q (w 0x1c04434814303d2 0x1d9c0d88557067e 0x2dc14688530026 0x7a615d86668287) (w 0xc5c07f82070fe1 0x1aac16f83210606 0x155c00484ca851b 0xcfc1468820867f)) (q (w 0x169c2df8711077a 0x1d9c44581b10c3e 0x22342f885ef1112 0x4c05b80070bd2) (w 0xc02009c1430d36 0x222c429828d863e 0x50c00388890bd6 0x1a6c4d780b70026)))) (q (q (q (w 0x2dc00988530286 0x18ec31e8b528027 0x50e3138264816f 0x1a2435d8b650d9e) (w 0x1a245b243018d9a 0xcfe35586d10f22 0x19f433c81590a45 0xeae31e8c9082b3)) (q (w 0xde4007c00f04c9 0xd0a1bcc6b706f6 0x17b45ec43c18932 0x8644e68c6088ff) (w 0x135c13c85c08a57 0x1ae429c86d08ac3 0x1aec5b282648b5b 0x27340bf45b98d12))) (q (q (w 0x1bfe2f98c5a8c93 0x165239dc49b0195 0xe2239ec4970ae6 0x12442c847a7939a) (w 0x1f2e0c281348f5b 0x1c54421485780da 0x2e635d80b8911f 0x1b4431589cd001d)) (q (w 0x13241f284ca801f 0x153436443e58816 0x15e4321440b8c52 0x23d6032813291df) (w 0x9342cc8a9f11f1 0xb644b445999876 0x1b3405c86ce9223 0xe76102839c8173))))) (q (q (q (q (w 0x2e2489c62b0d9d 0x26423449158a8a 0x18a41e5854d094a 0x24c60848a3a9253) (w 0x13021cec6ab0739 0x1c9c1a680e30a42 0x13fc544434d85ca 0x148616f8a1c8983)) (q (w 0x341a27ec4fd1455 0xc9c4be472789f2 0x73e2ff81ce9267 0x326a21cc5f90871) (w 0x1bdc2b8493b864e 0x16f634f85bc8ae3 0x34ea37bc7010ed9 0x1a5c058476d864e))) (q (q (w 0x1c4634f87108163 0x2d92215c7010855 0x17e41d5493d8d56 0x102e34b840a8757) (w 0x2c3a30ac57f0c29 0x1aa460a494384da 0x253e1d88d2c9297 0x248a3dfc3b10f7d)) (q (w 0x142c0e149238dea 0x2e634b80b88387 0x27da48ac6971229 0xec46bc43af875e) (w 0x1bf638186fc92a7 0x35124aec42b14a5 0x1a3435a49678bda 0xcde37c83368d6b)))) (q (q (q (w 0x56a1bac6f506e9 0x1a5c007415b864e 0x1be65a18a1a801f 0xfa377c5fb0ddd) (w 0x1243df403f8b7a 0x1ce0c880728b7b 0x22b23dfc0fd14b9 0x14c42ca48ad8a8a)) (q (w 0x66c61d496b8ad2 0x1b3c35d814292df 0xa413249778d9a 0x25ee00786890d76) (w 0xa8a36bc6d70cc5 0x1a3418d42a38542 0x1a2436849878d02 0x1b424cec5251323))) (q (q (w 0x14941de83398672 0x26be2ff892c9347 0x2adc132868914d1 0xa5e33182971046) (w 0x198e4e68ac1044d 0x97214bc2970855 0x2ac39d425d8d36 0x1f1e25887c68e77)) (q (w 0xeac57085ad0f29 0x187c2d386ff0b7e 0x17c447188dd0d56 0x1c2f488670bde) (w 0x4c1bf83310d36 0x1f8c2f887e88f2b 0xe74103826503c2 0x5c40a881530636))))))) (q (q (q (q (q (q (w 0x1aac16f816b02da 0x1dfc27148238de2 0x155c4fc800b005a 0x149430984c9098e) (w 0x2e3c00980071046 0x292c19f477f8d36 0x187c2d381e30b7e 0x2e3c00385e90efe)) (q (w 0x17ac430433f8d36 0x13223bfcab110be 0x1c2f484cb1346 0x21742f788ce9047) (w 0x20742f7882e9347 0x268c2ab8b430012 0xcfc3bf861f1046 0x3ea19fc69b000e))) (q (q (w 0x3ee2ab89f90312 0x4c1bf833f0661 0x6e441d877e867f 0x20724d9c76906e6) (w 0x3ee3de80fb0ede 0xef407d861f1045 0x1e5419f80e70996 0xcc434d80071366)) (q (w 0x1374286801306fe 0x2d0c004433f8986 0xa5418d40098aae 0x17a4102863f0cd6) (w 0x184a31fc6ab000e 0x1aac18086138b0a 0x1c34d85e90efe 0x17bc471476f8e02)))) (q (q (q (w 0x12b414b479590ce 0x17a4380876f0c3e 0x4c1bf8331000e 0x19ec3654297867e) (w 0xdcc18686270bc6 0x1adc37a81b90c76 0xe0c517433f8d56 0x164436f86e5055e)) (q (w 0x27e4028846d08ea 0x254a3b7c55709c6 0x14400285290a4e 0x27e43b789b389c6) (w 0x349c3de49c18aae 0x49407288d91382 0x1c486877f0b96 0x349c42e49c38026))) (q (q (w 0x17c443189c113d3 0x243419f88a71386 0x39400985e90642 0x1dfc2e58297024a) (w 0x25ac5cf433f800e 0x28f423a86f89387 0x1abc009855713f2 0x2b846a949eb8da2)) (q (w 0x27b62d386970756 0x131c292818f02d9 0x135c13e84cb01ce 0xef437f82970642) (w 0x187c34b85a70b7e 0x9f600385e9067e 0x1a0435c83ab16a5 0x187c34b8a0a93ef))))) (q (q (q (q (w 0x283641d833e9417 0x237c4e08d271345 0x1c09280e510ee 0xabc1f24a0f8026) (w 0x173469586df0ce2 0x27e43b784e300a2 0x27a41f2c0070aae 0x283c2f78863131e)) (q (w 0x4c1908a0d0f2a 0x16ac14b812501ca 0x9f6003827d067e 0xa5e2ab8b431381) (w 0x1a5c29286c71401 0x263e24b8cee867f 0xb406b81270e59 0x131c26480050b1e))) (q (q (w 0x23dc33d86cd0a4a 0x13841d883dd00a2 0x18ec2e585e909c6 0x1adc37a86e90a9e) (w 0x190a002c0070efe 0x15c42b38b9f0be2 0x1a8c6aa80050f7a 0x1adc37a863b0dd2)) (q (w 0x16003877f0bd2 0x39c10383b501f5 0x2754504850d062e 0x20c3558a0305be) (w 0x2d0c1d889c1121a 0x13743de855713f2 0x1dfc2e5827d0986 0x204207dc013000e)))) (q (q (q (w 0xb2c3d381851826 0x132c264811d089e 0x2364416803913fe 0x9f42f485f111d2) (w 0x3ec25687010efe 0x14453890d036e 0x89a31dc013000e 0x18fc2a78627032a)) (q (w 0x257c16b84e10d9e 0xf0c2d783bf05f2 0x3cc26584c9077a 0x184c31d881d10be) (w 0x1dfc2e585e90986 0x3ec25687010b0a 0x14453890d036e 0x229c07d8d27000e))) (q (q (w 0x19b22d7c007000a 0x18fc13286271012 0x17a42d7825d05be 0x12b4380877f04fa) (w 0x1c00288a701f6 0x29a42dc8a0a800b 0x187c34b85bf077a 0x27da07dc5a70d56)) (q (w 0x1e6c37a8a0b15c2 0x17a42d385bf077a 0x1430f8697000e 0x97441d879484bb) (w 0x27b212ec005000e 0x282c4f586810d72 0x131c29285cb04ce 0x1a5c2d385bf077a)))))) (q (q (q (q (q (w 0x1c2f480050c3e 0x1bc4a945af84ba 0x14a45a184e300a2 0x172c2ab89f9164e) (w 0x27b2037c4c70a4a 0x9f403785ad19e6 0x16fc1de84cb01ce 0x169c2d784d704ba)) (q (w 0x17a4002861f0d2e 0x26cc43b406f800e 0xec400384750b9a 0x1a0c348831489af) (w 0x184e1de8a0a8b5f 0x1a5c35a85af1b29 0x135c37283570c3e 0x27e4002827d0bd2))) (q (q (w 0x1bc4d185571686 0x208a037c25d000e 0x1a5c13e89a901ce 0x1be03780050c3e) (w 0x1403787010f35 0xa5a002c0070bd2 0x39c479406f836e 0x10dc1de81510996)) (q (w 0x153404f8469079a 0x16b212ec6270946 0x2dc29c81550b92 0xc4313825d13ee) (w 0xf741f884e10a9e 0x17a43d588ab0bc6 0x140ff86ab000e 0xa5e0ff803084bb)))) (q (q (q (w 0x189c2d687310da1 0x1400385e9052e 0x140ff8439144a 0x6e416e837289af) (w 0x19ec26b41b98dea 0xa5a12ec25d0d12 0x273c14bc0070bd2 0x1400385e9095a)) (q (w 0x17ac47142dd8e02 0x21941bc437391ba 0x1a9c15784c90a4a 0x153c27184e100a2) (w 0x21da1bcc6f51772 0xdca26bc8750bd6 0x1c12e84d706f2 0xde64a688ce84bb))) (q (q (w 0x69a0e1c19b0385 0x257c27284e10806 0x13241de844f0786 0x17a426180f30996) (w 0x26fa0d3c1b7000e 0x20ac0468511064e 0x17a403788d1034e 0x1be00381ff0b96)) (q (w 0x172618d83570dc9 0x17944d286910c5e 0x155c35589f907ba 0x1c2f488730c77) (w 0x18ec466463f83fe 0x17a40ff863f00de 0x4c12e8005000e 0x2704467406f85ba))))) (q (q (q (q (w 0x135c0db85eb11be 0x4c12e800700de 0x23641f288cc85bb 0x135c16e81b711ae) (w 0x4c12e800700de 0x69c13b882e85bb 0x97400285eb11be 0x1614003806f09ae)) (q (w 0x153c52141a785ba 0x16340c1838319ca 0x47c08e82cb08ae 0x13244ff844f0a4a) (w 0x70c474882d0996 0x1410581a711b2 0x1c03784d7036e 0xb74380801304ba))) (q (q (w 0x169c014829680df 0x1c2f4806f000a 0x70e19383a0834f 0x347441a86f312f5) (w 0x132c26380f30a4a 0x17a401485bf077a 0x1430f8697000e 0x1a5c079882284bb)) (q (w 0xa5e19385ae84ef 0xa5c4e686130c45 0x97434482770cae 0x251212ec0050c3e) (w 0x97403742978dea 0x97414b887c84bb 0x976037861f0d2e 0xabc264820d0995)))) (q (q (q (w 0x1dbc5a184e300a2 0x16ac2ab827713f2 0x1a5c411420d8026 0x173427042978c3e) (w 0x9dc484882a855f 0x187c14b8005041a 0xb2a106c25d00de 0x624004811d0896)) (q (w 0x155c27189f900a2 0x63c0ad88248013 0xd5c004881f1266 0x21ac4fc85cd0dca) (w 0x16ac4398557000e 0x21dc162801304ba 0x1bc30f820d034e 0xaec48a4009800a))) (q (q (w 0x1bc00487010856 0x14740534009800a 0x4b44918563090e 0x2e7a037c7690dea) (w 0x248c2b184870a3a 0x1da403785eb025a 0x16a41b98c370dea 0x1be34d82df051a)) (q (w 0x20ba096c69b0299 0x1a0a6c82d0bd6 0x1be004800500de 0x120adc47713a9) (w 0x7ea0d3c009051a 0xd020fdc12d011a 0x2d0c2c885bd08da 0x474294813513f2)))))))) (q (q (q (q (q (q (w 0x624265812f0b1e 0x532106c5570f5e 0xde4009820d0106 0x1418f87c3000e) (w 0x4e0d3806f0012 0x2c445e86890c25 0x24002801303ba 0x1a6c59c82648027)) (q (w 0xc7c01389c480df 0x1324292870118a6 0x2418f80130f86 0x19ec3664005800a) (w 0x2e942c840098d12 0x9e1a789428027 0x203c2a580f712ed 0x69e16d82f881ef))) (q (q (w 0x4ba0eec8d30721 0x734450420d823a 0x277212ec07705f6 0x47c27142778f42) (w 0x11c0fb429784ee 0xb2e35c86c883ef 0xb7608284b91319 0xd0610383f11b41)) (q (w 0x98e2a7855704c5 0xe862a7828114c9 0xf962a785570e11 0xaf61d382bd0b8d) (w 0x1e9a22bca25117d 0x151c05b85f91422 0x164c24784570a6a 0x2de00285250016)))) (q (q (q (w 0x2e4c0eec1a903b9 0x22ec22b87150aae 0xbea28ec0051126 0xc022b1c3930426) (w 0x1ad22c6c6ab0bf2 0x1a642c645a98aae 0x47405b851d0b7b 0x4d409788c900d6)) (q (w 0x304c3d340b78072 0x17e43aa88030962 0x91443340b7816e 0x245a122c00b0b1e) (w 0x16a436646138d32 0x914292861310ce 0xcc405b88590d32 0x163a05bc00506fe))) (q (q (w 0x17e42e8424587ca 0x153c2ab82811032 0x91612287550b1e 0x1e3444489130f4d) (w 0x21a4198830b0503 0x17e42e8880a87cb 0xf943aa80050b7a 0x91605b82450a4a)) (q (w 0xe842c785250b19 0x91442c88530d32 0x2de05b800509ba 0xcc4185854b0501) (w 0x624002888310d2 0xe9c47082c8848b 0x152c140c3671016 0xafc1d343a1800a))))) (q (q (q (q (w 0x1a641b382bf92ee 0x9141d080050502 0xaf2122c1870306 0x200434c83670a96) (w 0x14122885910a6 0x2dc0c381890306 0x220c0058456816f 0x916292854b000a)) (q (w 0x21bc44188c90a39 0x47409a806b0072 0x2d2a1d0c005025e 0xc5434683e58c4e) (w 0x18fe19886ab0712 0x160c38a834f0351 0x184447288af071a 0xd5c34685a9126a))) (q (q (w 0x189c368461186f6 0x1844364c7a70caf 0x4d403580390c7e 0x9141d08699023a) (w 0x216201cc12f0662 0x1b22122c0050a96 0x16a436443a18d1a 0xe8449388670de7)) (q (w 0x91400288590d32 0x2dc38183310072 0xdec37988908073 0x1a642a583310c7e) (w 0x9160c480051106 0x9121d0c475129d 0xe605b80390e06 0x2c9205bc70310a5)))) (q (q (q (w 0x26ec37282a908e2 0x195c1c483570722 0x163c2c8844b0a4a 0x39441a85570b52) (w 0x1441386991062 0x184a122c8211192 0x1adc374854f180e 0x91437a8005104e)) (q (w 0xd043fc4245903a 0x152c4d0816d022e 0x62c3d387fd012e 0x1441382450306) (w 0x91640f83311042 0x1a641c4c54b0b19 0x1636002882708eb 0x16322d4c23b1231))) (q (q (w 0xe601c82450e06 0x22fc122c2a9167d 0x1c542b183a91086 0x224c45d88b51106) (w 0xc5c31384108553 0x1b34367868b0d1a 0xea62a586ab0012 0x1403582a90d32)) (q (w 0x4d408f811d0662 0x1e9c3138c6c8553 0xaa442c885d0823 0x772154c331000a) (w 0x23242b18715069e 0x1c040d888d11136 0x47c08e806b0456 0x21720eec2a9026a)))))) (q (q (q (q (q (w 0xe415481dd0e02 0x67c125859883bb 0x141409a806d1006 0x774437885110e6) (w 0x7760978039000a 0x1864154c5f11101 0x151405c86cf116e 0x158e45a87a704b6)) (q (w 0x614208869901ed 0x14f43c6894081ef 0x158c07b88870616 0x1c0445a40f78662) (w 0x1a2432d8ab88617 0xb343fd80c9019e 0x5a408b81770d92 0x18fc4d0809702da))) (q (q (w 0xcc440787a70a96 0x61438086990d56 0x3dc18581b10306 0x33e0ee80050072) (w 0x5b408b83411049 0x1e9c40189a1012e 0x21a443981850a7a 0x1401c80cf10de)) (q (w 0x33e0ee81830662 0x3de048811702d9 0x5b408b83410fc5 0x14f43d389a1012e) (w 0x214c42e81851002 0x1401c80cf10b2 0x33e0ee81830662 0x5de2b980ab02fd)))) (q (q (q (w 0x18641548d0b116d 0x2164437854514b2 0x77600288b5000a 0x3de4d080f70ff5) (w 0xc2e2d385f513c5 0x2ac0bf847b01a1 0x171c10289868823 0x1c0c2b1c3a70d9a)) (q (w 0x77434c83670a96 0x4d22c6c039019e 0x16340c1819d14f6 0x163601c80cf10ba) (w 0x14f434c83670ac5 0x7742c681a10e0a 0x16f2067c0cf0072 0x1c0400288270a7a))) (q (q (w 0xe606780391056 0x8f2067c1ff06f9 0xe641b186cb04fe 0xc8c50383110d1a) (w 0x163a0eeca4703fe 0x1adc5dc854f12f2 0x220c0c4863b117e 0x7fc1c48005116a)) (q (w 0x22d431d845684ff 0xfc4455437d800a 0x1b440eb86890fe6 0x26841638627047e) (w 0xdf42a581ff0062 0x62431d813500be 0x2c642f1438983fe 0x1b4434486af130e))))) (q (q (q (w 0xe6635580310c4e 0x8ac0ff837d0a96 0x295a1bec6f50712 0x9fa0efc5a703be) (w 0x1d9a1bec03906fa 0xdf444381ff0c76 0x22fa13fc03904fe 0x1a6445a863b0022)) (q (w 0x7fc002827f0cfe 0x15a467240118072 0xedc455427f8272 0x1c04067437d8776) (w 0xe26024894e819f 0x4600880cf0071 0x33e367862504fd 0x97213fc84304b9))) (w 0x2b1c35b0706 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(3,6980034645),(4,17181728988),(5,4685909894469454929945),(6,1777731),(7,137454323204270),(8,574474000778859648194149818388),(9,2150175606767775954911349197504528),(10,8523422683936004055175),(11,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(16,1153027620231135392),(19,32946032782365363303489582),(20,1044961022799356073),(21,92919940604008),(24,127558852378790),(26,1044953874766020741),(27,123709823770784),(28,8523206502355917529108),(30,9003002018649834406021),(31,17181614261),(32,7231862348606625349765),(37,151043193563002863555249766407),(38,69826370871355),(45,9076770979996205637767),(55,1153042463034032300),(57,95119098388615),(59,454899300049461268),(62,1062977070778040484),(63,7084310912915574169664),(65,1482905),(71,8412530502476195242009),(80,137454323245276),(83,1035947774888738918),(88,125909249368228),(91,141298518982696),(92,140752858087598),(94,1013430876867526816),(95,130857387729111),(96,8560257638483614703761),(99,101167217803417),(103,77379554481077916559212628),(110,118761685926023),(111,15101075625),(114,548888),(123,67707963425166357278277728),(124,2089055),(125,1044962122512375893),(141,2089182),(149,127005942423699),(150,828761848916811924),(156,981901280825409620),(158,1643850149081956356),(161,15906324654),(163,972878685924491417),(164,972878685320454277),(165,1153047413453783209),(166,1035953268822188056),(167,140752589668568),(171,224307217989731),(172,1103503969262198971),(173,828761847440130072),(174,574473094121388438569734209705),(185,122610311659660),(187,1013423728363831441),(198,15101313217),(210,16779059381),(211,29139474219027),(212,14905446628855839596585),(216,17247764544),(218,122057871310900),(219,5704802357),(220,17114652841),(221,9445746397715736240273),(225,127004935659652),(231,15369609380),(232,10773348923201055662084),(233,10773348927599370608644),(238,9445831971607221379241),(239,8560329707623531487365),(243,722987208043732520057752944644),(244,8781713156155114905769),(249,1013431976714690720),(250,1324083581899038726),(251,1324114368627269641),(253,8523224523902393983124),(262,391830761445163027),(263,127008962420905),(264,58830852235300),(272,1153049063459512496),(275,122057469034656),(277,17248010336),(278,9445746394416597680288),(281,463926291520200745),(283,454892702778163205),(284,141574580437447695475963824553650510938116),(285,468422192754098183),(290,571992889958408224),(292,1071984270167023791),(293,141299324551220),(294,1013431426019131444),(295,436884902009765913),(298,572010484829134927),(300,134152768102421),(302,2150185501824687082370019671310342),(303,125352782102624),(304,274854124593148583168899940393),(305,54405425455350746106560564),(306,12483674284),(312,13429698115553714602052),(315,14942322118549614239750),(318,101716100571221),(319,8194355953691415560143200380420102),(320,9445687834973903159312),(326,15503630505),(331,14942322118549614239769),(335,8191282198221545406598),(337,131406539120800),(340,486444288650321940),(343,499957289911566423),(346,102266125492391),(350,77380255457342271087968401),(351,9445831965007601451168),(354,129757741392005),(356,106115355779217),(357,1153055660864930011),(362,1099008066954502340),(366,14497259667),(368,46731727372293),(375,122106193749526506361020460),(383,101167217803412),(384,9445840985403613307100),(386,140752857866417),(388,77379665039929774037074080),(389,127008962683044),(392,12752191654),(393,9076694401757962453124),(396,382835107532316694),(405,13221666901),(411,17114341545),(412,9003074085041039179972),(414,77379702077552901546819744),(415,9482671414909509279829),(416,15503335559),(417,981897982156111924),(420,9076897086833086128283),(421,12950091770787864870978),(422,619043772641100323060790575291),(431,134152566546580),(432,15089819494548301324294),(433,12953575596),(434,17181450409),(438,108313439240333),(439,9076843046387410583687),(441,1144040764491153513),(442,1148553161285500952),(444,1035953273654026336),(446,8560329674633686073476),(452,3763487110841554247684),(453,292766964148117536),(455,3910998008641085620268),(460,9003056070092169461887),(461,436884902143926289),(462,15503605935),(463,125908847091925),(464,4095636590559383044100),(468,1153055660529328312),(469,135255434215631),(470,80273342496835),(471,32040223973969267557703684),(474,108311694327940),(475,109411205955716),(476,116008275722372),(477,124804368744580),(480,981899631423553588),(482,1459212463857246212),(483,1459221259950268420),(493,1679553),(497,1468220762757849094),(498,16778961069),(508,1035945575865442438),(511,12819243173),(513,15089828501747556081668),(517,140754267447501),(518,1099008066820260036),(520,7637807827212716613768),(522,127006345150599),(530,3911142140323983638597),(531,722988418703555085364703068164),(532,722987208486467894123423760388),(533,15369773232),(535,12148088980),(537,15053020595190753755202),(539,112709740839044),(540,15503843494),(541,113809252466820),(543,140752589668572),(544,120406322233476),(545,123616465476724470424158212),(546,262473513614020486333089488900),(549,53332622811168),(553,1010191112170181827389920133152),(555,127007821119572),(556,1044953874564694152),(561,123708749963454),(562,122060287959250),(570,17181761749),(571,815235105438089240),(575,486445391383175204),(576,14295670937),(578,4706088545150464891001834642219144),(590,1040432680335081608),(608,127008694296791),(617,120960574496901),(619,1035953270701236276),(621,140754602860749),(631,122060287959238),(634,932341890627543180),(638,122060220833945),(643,1153045213960413332),(648,94569342746777),(650,98964503003188),(651,238708374114541573),(653,74357940935342691024781490),(654,314456133544444593278505842326155724636164),(656,117110136447109),(661,6789176495438848925732),(662,1567303803656110161),(688,604186074354943536044875063464),(689,21103644618587364169443817899631476742),(696,140204243165391),(698,9076725930253888913551),(705,436884902143983641),(715,1153049063325401293),(718,123709488275604),(719,1153045214430666912),(722,56631627014151),(724,257517823820730872190019452932),(726,16376496347),(727,15235268792),(728,981902380337037398),(732,1130538761971359916),(737,1062977070777794724),(740,9076599816266760175710),(744,15570837649),(745,1319609671501783044),(755,1071984270166909094),(763,9003051565391419875492),(771,14429618323),(776,22929448067173902691715847713857245598811951251460),(777,140754602918101),(778,17114521781),(779,3910998007541573992485),(781,108099036849946628),(782,200118431744044),(785,125907236135081),(795,1648378493358686254),(796,1648386740299874350),(797,8560329672983143260247),(801,981897982156013608),(803,135255165436070),(804,122057334718606),(805,1144045712428351662),(808,17181745345),(815,3910998008641286946853),(816,572024229798355023),(817,122057334718609),(835,19949416080169151068422148),(858,138001058357342),(866,468430992874053709),(868,1126034062765162680),(871,17181802716),(873,382838957635182617),(875,633896635297797160746805231812),(883,15369535652),(884,1153061709118496990),(885,15101075609),(887,77380329352425849717571753),(888,125355601207437),(889,73752998383147515084808279),(891,127558449995952),(892,38387896237737305700835372),(893,12953534641),(894,15906381993),(895,1099008066954502308),(899,134153237864617),(901,3837377666631099293704),(902,1769950938648330244),(903,1787965337157812228),(904,1044961022799421573),(905,1751958533056086060),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(909,945855437886095507),(910,1010191112170141291144915992608),(912,3252489),(913,3318025),(914,1153027619828367520),(915,123709488275589),(916,191321466445903),(917,3350799),(919,69826370846779),(921,114905475432480),(924,2398315448403260342293),(925,932333093527847048),(926,1153045214430691535),(927,77379369491158590531477545),(928,3984965149814423986217),(929,1107991623554711724),(931,3252517),(932,436871705521209361),(934,12953518240),(935,32040297616812779986280454),(937,3252519),(938,436871705521192977),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,1040455223477846212),(945,1819512527466643500),(946,1842030525603495980),(947,17248010304),(949,981902929958592644),(950,1044931881915850887),(952,1769946542883889170),(953,123708011643025),(954,14352044320389790793794),(955,14499618272979467206722),(956,14794766178158820032578),(958,468400752277233669),(959,126459139391593),(960,17181917397),(962,3350845),(965,3350847),(966,77379369491158589524746260),(967,123709689569415),(968,1099008066215854252),(969,3252549),(971,3318085),(975,3252551),(976,3318087),(978,14942340130748496445506),(979,15503655084),(980,14610298737421724516418),(982,436900846203306001),(983,6308945987),(987,3285329),(988,3318097),(989,472933491915661332),(990,1026943871617933408),(991,120957017727123),(994,3318109),(995,96218610139281),(996,139650124464152),(997,292747721016745992),(999,88859885128367218314510359),(1001,9261364524271848161428),(1002,134154714259620),(1003,9445858971761757274272),(1005,80273342496875),(1006,1076417492459233350),(1009,756685010740740136),(1012,1026900988382969956),(1015,954843394345042004),(1016,864771401797632064),(1017,1143994578694602878),(1018,963850593599782998),(1019,1035908187637710950),(1020,684627416702812184),(1021,1008886589873487968),(1023,88859885128368867581952006),(1027,101165808427141),(1035,53882311630898),(1037,1031448024491663570),(1042,810728206269186100),(1049,123709958054101),(1051,936857587298934920),(1052,968375086901174407),(1053,2089189),(1054,122609573044256),(1055,70126147164355531113824388),(1056,125908511531215),(1057,14905446628856040955950),(1058,17114759381),(1059,123709353525382),(1060,59380540940324),(1061,56631627399206),(1062,1144045712428376238),(1063,127558718603428),(1067,292756517445337105),(1078,54429382639636),(1085,123708347064473),(1088,3984965149811403989012),(1095,2150098845719558045365482201071620),(1098,3984965149812410720297),(1100,3837377668281373466665),(1102,117110337872050),(1104,2150098844208105591415719610859524),(1106,1044962122311188646),(1108,554003234286264358),(1109,1044962122311188649),(1110,9445759910161738539176),(1112,1013431976714698912),(1124,292763115857453076),(1129,14905541226988472623148),(1133,810733154071511092),(1136,1556667),(1139,1153045214564942032),(1141,101167217877125),(1142,135252682408117),(1143,9408843893572164190248),(1144,106115691356329),(1146,184665178586136583),(1148,1013432525396541492),(1149,99516540936332),(1150,15101255887),(1151,9002984002601855647877),(1152,118211795656837),(1153,130304208306228),(1154,130306355789908),(1155,1153057310669373660),(1157,30226281675577079130800132),(1158,1026919682362122292),(1159,495453140528439366),(1160,2150158270771006118239079124811820),(1162,140752858128558),(1165,6494042131851214160008),(1166,140204108947676),(1167,119307280056404),(1168,968365188880334983),(1170,122060287959187),(1172,15369609361),(1173,1153052361591488681),(1174,1099005867797004484),(1175,1099005867797004501),(1176,990879889220575365),(1179,127008090284242),(1180,1108009217821393049),(1181,1044928033289609351),(1182,127558852821167),(1183,9003024536647971258573),(1185,490934144717955118),(1187,123709488275652),(1188,122060287959175),(1189,8560329703775375245478),(1191,3763487110841554223108),(1192,104463940657294),(1194,101165338624136),(1195,144128933447737351),(1196,15503909077),(1197,990910679573176468),(1198,8560302678329118998704),(1200,1153045214430232729),(1201,17181745372),(1202,16442359860),(1203,13429693611951067070505),(1204,262470492037476332793191841836),(1205,1153045214363582672),(1206,1098995419416273043),(1207,1153045214162182297),(1208,118210855846020),(1209,135252279705663),(1210,140754267373749),(1211,140753864720558),(1213,1044961022396711081),(1214,104465954054279),(1215,1013428676703101064),(1216,12483698857),(1217,12953321625),(1218,17282012711237326575327518455906025508),(1219,16845881510),(1220,972878685320454279),(1221,84122639433780),(1222,118761551708308),(1223,1013430876934627488),(1224,134156258140380),(1225,990887586271756433),(1226,101715094102056),(1227,17181671629),(1228,2097357),(1229,1108004270019068039),(1230,134156258140253),(1231,14094074003),(1232,1745043),(1233,1035951070872674400),(1234,1071984270166769830),(1235,104465954103465),(1236,134152768102548),(1237,14295670953),(1238,14429986997),(1239,134155788370116),(1240,468430992873914404),(1242,106115221553312),(1243,106115221495968),(1244,123709555400902),(1245,69825498669118),(1246,950360687787524228),(1249,633894217187840459663155495012),(1251,1144045712428294318),(1252,15369412777),(1253,140753327849651),(1254,1564844),(1255,1153049061915730089),(1256,382835107062530056),(1257,118209849475238),(1258,12349513876),(1259,869295894495019144),(1260,1153027619828400281),(1261,118761551667348),(1263,9371954918370892693659),(1264,76775054650753708889211022),(1266,74357940935341591244529842),(1267,274854729019115366590001463342),(1271,310765968152494085),(1272,3910998007541573992492),(1273,436900846270783557),(1274,88859885128367218314510342),(1276,69825498636358),(1277,3837377684775725506565),(1278,1794263),(1281,12349513875),(1282,3837377660034230853670),(1283,127005942497449),(1284,12349513861),(1290,140750441873584),(1295,81919790981188),(1296,134152768102564),(1298,2089191),(1300,105011884277870),(1301,122060287959253),(1302,62871226962398830050476096),(1304,1126021967399051474),(1305,140202498285778),(1306,936845489248239752),(1307,382835108740366361),(1308,1062946280693858449),(1310,9003074078437123407966),(1311,9003056068993060544676),(1312,13221142548),(1313,69825297104947),(1315,140750441750688),(1316,74356870952116169260892192),(1324,15839535297),(1325,238708374114467845),(1326,120957017686163),(1327,7674638263316085088398),(1328,7674624745369370738828),(1329,1031445275444158597),(1330,9371909852130196578344),(1332,1044961022799421613),(1334,120960977207444),(1335,118759605084308),(1336,1319612968828518444),(1337,137455329968221),(1339,292766963879641105),(1342,1841997539046645766),(1343,8560262142083107856517),(1344,9445746397716005191887),(1347,74357239914028594649227462),(1349,118761685827731),(1350,69825297096763),(1351,495453140528439334),(1353,463926292795170823),(1356,314470321470415540720478142508),(1358,5704917069),(1360,9445746394417134698656),(1361,12752216242),(1362,1071953480082833553),(1364,1071978770998018193),(1365,127005942497455),(1366,8707854109071897624645),(1367,1876193),(1369,137451705688242),(1371,17181917413),(1373,125908511531156),(1374,1107986675349397639),(1375,127005942497415),(1377,1026917481862799460),(1378,135252279730351),(1380,127006345199797),(1381,14831755284),(1383,12348547111),(1384,468430992873930790),(1385,134156258082939),(1389,1040455223477846152),(1390,118210252128422),(1391,127008962699433),(1392,1099005867797004493),(1393,9076870068535266418886),(1395,1819515279198765102),(1398,17114243225),(1401,3837138962656105013265),(1402,454896551270432809),(1403,532369834048249402894339637383),(1404,981897982156210240),(1405,1098979476296319109),(1408,743151119899574340),(1412,752158315597078564),(1413,752191854459879465),(1414,3910984495093021786156),(1416,792721505079361671),(1417,7822234720708013883476),(1418,1130538760897487046),(1419,3173137230899041058820),(1421,120960709206164),(1422,968373436022988947),(1423,14429888659),(1424,127008023109777),(1426,21103644601263457654040081686669410348),(1427,53332421550148),(1428,572010485097603104),(1431,15839494337),(1433,1837529677708247086),(1437,14430150804),(1441,8523702366),(1442,32039965719555534293139522),(1445,16779149525),(1447,118761551708365),(1448,572024229395554366),(1449,1144034165945630846),(1450,468430992672546863),(1451,1126034063099600916),(1452,17114341552),(1457,108312969494662),(1460,10805051408),(1461,135254830145749),(1463,3837377657284981891077),(1464,118761685901510),(1465,69827176046639),(1467,69825296998447),(1469,1153049063325302960),(1472,15906382015),(1473,4021795574921199894577),(1476,604181238061297200769406279688),(1479,134152566636692),(1480,123314344747336099095494722),(1481,69825297129531),(1483,4021795574921199894572),(1485,76774722528260949912895504),(1486,110621398422651286210592814),(1487,1026940575633997924),(1488,32038895664264827462058000),(1489,3984965149810598518789),(1490,32039854998555396720312336),(1491,122408425186410819356295234),(1493,3099395315889445421062),(1495,25389877416323669033009156),(1496,119688342092277903713206338),(1499,140204243271902),(1500,17181958366),(1501,140202632470718),(1502,135254628827351),(1503,981897982155882520),(1504,32038858743756181790359570),(1506,1108013067185807526),(1509,3837386660635610390535),(1510,55531511914573),(1511,1824002384541089808),(1512,127008492937429),(1513,468430992672219143),(1514,468430992873758767),(1515,382828510462550021),(1519,3837386691975785865248),(1520,1837514832556367876),(1522,12953493652),(1523,1108010317802823878),(1524,1153039714992767040),(1526,1459212464192790532),(1527,140203236540631),(1528,486445941273698372),(1529,12953493668),(1531,17114759388),(1533,184724061036560),(1534,17247526976),(1536,468429892825489444),(1537,1004420928095387712),(1538,17614157431096058850378155918396276740),(1540,436895898266763281),(1542,73752887702681426312036500),(1544,105011884277854),(1547,8560262142083711697029),(1548,70126110225840184721735812),(1551,70126110225840185393381574),(1552,936844940499099788),(1553,17181663413),(1555,31435871794158843363450912),(1557,1468220762757849127),(1558,17181548741),(1559,12013486178),(1560,1765480330611507246),(1561,292766964148076561),(1562,454914145603756037),(1563,1148552060566388914),(1567,1126034063100747996),(1568,1013428677709955220),(1570,756689958543065128),(1571,9445777926760882086064),(1575,950343643813716100),(1577,17181671597),(1578,1153045214564942037),(1579,9003056068993060610221),(1580,756688860038086696),(1583,815243901531111464),(1585,17114505409),(1586,50583239565337),(1587,2211040168855196347782115659120706),(1588,828750302635262097),(1590,140753327890645),(1594,140752589611168),(1595,52232909922324),(1596,25390246427772384673071110),(1597,46733808017433),(1598,51682885181459),(1601,15101255873),(1603,1153045214564942039),(1604,120960776315013),(1606,1013431976714305681),(1609,55529833930793),(1610,69825498636355),(1611,1071984270166999255),(1615,495452590436589606),(1619,140754267447516),(1622,123707407409300),(1623,140754602811582),(1628,1013428677710069908),(1629,121502545084448),(1631,73752592523266994566897812),(1633,999917878962151559),(1635,1153045214564942040),(1636,9445746396616225063007),(1638,14430150861),(1640,1108009218291196083),(1642,118761685901447),(1644,16778961005),(1645,10773348927599706152964),(1646,981897982155816976),(1647,15101255815),(1648,123709958054086),(1649,468429893160902701),(1651,9445795942808658911401),(1652,184665178586120209),(1653,9003002018649833898131),(1658,127008962699430),(1659,8560262142083242205337),(1660,1108007568822436055),(1661,1013428677710069956),(1663,923334691372802184),(1666,1098997070630109380),(1668,1062977070777794597),(1672,135252279607443),(1674,9076843046387410346119),(1675,118210252030003),(1676,292766964148019217),(1678,17114636508),(1682,15101296793),(1683,1843353),(1684,7859141737249454194841),(1685,69826371084375),(1689,16779092188),(1691,1022438075987951764),(1692,7859069662060277170216),(1694,262471399174598938578800705602),(1695,262463237744553761983627837444),(1696,17614096561584327188230061121174118446),(1701,19948751844240868136501252),(1703,32038674249289998237229062),(1705,1008926177124515936),(1707,121509860540440),(1708,454892702778335252),(1710,1067474069577007252),(1711,135252078354585),(1712,891803995416363143),(1714,454899300049502253),(1718,1648378493358686257),(1719,7969889740290744451206),(1722,17614319628469840621752187167046950918),(1725,127006345150630),(1728,972878685320454291),(1730,1108007568553951385),(1731,1107989974287269927),(1736,15089914069593136472110),(1745,15839535324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4601c85fd0021 0xc8c503867f03b9 0xe400885fd0e06 0x77601285b68023) (w 0x18945a7868b187d 0x166615585828b1b 0x1aac38085fb0601 0x14413853d0d32)) (q (w 0x18ea180c0390022 0xbda2dec1ff0bfa 0x6e441a45c785b2 0xe4180882b0b7a) (w 0x41452e40118022 0xd441c582fa8073 0xc2e185882c8603 0x24f43478cbf1a6d))) (q (q (w 0x1a642fd86ef12ee 0x35ea1c5c54b0d56 0x18fe3578c110d1a 0x195e29e81950b3d) (w 0x196e00880e70715 0xf5400c801b0769 0x8144bb43d587b2 0x196c19883a887b3)) (q (w 0xdc06743a98d32 0xea445a8545032a 0x7fc31d40cf800a 0xf6431f86cc8753) (w 0x152c32dc5570c7f 0x2aca365c0cf0d32 0x1b3c3138265139a 0x196c33c867f1556)))) (q (q (q (w 0x163c29285bd0662 0x155c36588830312 0xe62067c005019e 0x152c34c81ff0bf6) (w 0x3da1ccc005116a 0x152c40781910682 0xd6c08f888e81ef 0x6141c883930266)) (q (w 0x217407b806d0566 0x226c45a88d10732 0x3bc00281b10e02 0x3de067801101d2) (w 0x1a3c2f1864d0da1 0x4a427143998d16 0x1a6437946cb8aae 0x99c28e46ef8a96))) (q (q (w 0x1b2c099811f0f4e 0x1bbc44188590312 0x1407b85bd0662 0x3de00880e901de) (w 0x4e228ec19503e5 0x5b428f84670756 0x29640c6800902ce 0xe82004c545035a)) (q (w 0x19bc36f89f90476 0x24140e285f10b6a 0x6362ab80050c32 0x163c0c181870501) (w 0x21640c68b2f0a4a 0x2445a855706ca 0x172c00284750d56 0x4407480ef01ce))))) (q (q (q (q (w 0xd8c15e400981ee 0x6360b68d5d06da 0x2607b87030011 0x1bca140c11f11e9) (w 0x92c2a585bd0662 0x144b2886f019e 0x6343e940cf8012 0x1c140d68a590d9a)) (q (w 0x21bc0c6c0e70a96 0x18fa15ec00512ca 0xaf443982630a96 0x2594067837f0e06) (w 0x172c002800910de 0x12dc51840098022 0x6a2067c54b0d72 0x98e1c9838d06b2))) (q (q (w 0x235415ec6b70f01 0x24115865706cb 0xe864cc813886db 0x1a8c37485710ace) (w 0xdb445f88b50d6e 0xdb600480050456 0x138c27285550711 0x2d4c32685ac8713)) (q (w 0xfec1e48439134a 0xe2c1cc898d09b2 0x1aac34c85fb03fe 0x4ca1c5c54b144a) (w 0xc521c4c5cb0712 0x47c364868d0c22 0x224419881890712 0x1aac34c80e901de)))) (q (q (q (w 0xdb41c588670a96 0x24512801101ce 0xd9c0c982be86db 0xdb41c5c7030713) (w 0x1422b86990a96 0x151c1a1436d8012 0x1b342bc85810733 0x21bc35b86f50dd2)) (q (w 0x2443e800512ca 0x14d41cc436d86da 0x640ca898e8733 0x135462084b70792) (w 0x440738505108e 0x209c415853d0d32 0xafa22bc00506da 0x71418542bf86d6))) (q (q (w 0x6444c9430b837a 0x210c031827686d7 0x16441ad8393042e 0x1ff40c5839b0566) (w 0xf64381882106d6 0x1a6441885cb0a96 0x16f440e830b0aae 0x8140f78005104e)) (q (w 0x4407385f90c76 0x20d422b836d103e 0x186c271401186da 0x209c34c83748617) (w 0x44351800506da 0x4ae193812a86db 0x44608081110ff5 0x1362065c0a50195)))))) (q (q (q (q (q (w 0x14f44b043758972 0xdb41ecc19b0e02 0x187c3a088cc88af 0x1d9459944758c32) (w 0x6660cc89828acf 0x19b22b8c6970dfd 0x2eaa2dac3a31702 0x13422dec2fb05b6)) (q (w 0x134634c8535096e 0xcbe197808d13ad 0xe2634c854b0711 0x10440bc89df02fd) (w 0xca41d144118152 0xfc43e4329859e 0x52c35c83d48c23 0x1ae4653414b994e))) (q (q (w 0x13641de88948c37 0x1b3c31dc68b0c32 0x1a643c680e70d9a 0x31b431d86cc8c7f) (w 0x14f434c878d01ce 0x2e7c32185f10c77 0x181424c85b48d47 0x126420f45b5859e)) (q (w 0xde448f83e9011a 0x151c6a946b78bd2 0x68415f46c98a6a 0xafe34c853d12ee) (w 0x1b2e29e86991239 0x2be2374c96b16a5 0x1414256896b0b1a 0x1472377c53d0d32)))) (q (q (q (w 0x1cf228ec53d0ae6 0x14245a746f38a0a 0x1bce29e86f28dff 0x102c384c0190771) (w 0x33ec16e8a630d16 0x1ba1eac53d07aa 0x2b4246440b98a6 0x1cc601f88728e5b)) (q (w 0xb40d4823b0e29 0x226417d82d905b6 0x17c40e2821115ea 0x1da601f88508e83) (w 0x22223b7c38910a5 0x152c31f47958712 0x21d23cdc85d0f7a 0x12e462747ab807e))) (q (q (w 0x1cfa26ac4d50282 0x112c2c78bab0a4a 0xe24448473f800a 0x35c39f47c3857a) (w 0x14943c684e30476 0x1cfe0e285f10b1e 0x135628484d309a9 0x39c27181271042)) (q (w 0x60c2f886990f1a 0x155c39f83890a96 0xe2401f88689013 0x1e543e1876f1012) (w 0x1dbc3cd88cc8edf 0x23ba3b7c76f0e62 0x136c1bd8bb9195e 0x63c26a44db90ce))))) (q (q (q (q (w 0x1e5634c878d01ce 0x8cc23f84510f51 0x3a4471823b0e1e 0x1e5441a801101de) (w 0x15442a586130f1a 0x84464982eb0aaa 0x20d2108c5f1038a 0x6242a586130f2a)) (q (w 0x136c2f882110e7e 0xaf430842118ede 0xbc442442118422 0xbc61c9825d1286) (w 0xbb436786191091 0x138c33a805105e2 0x2f7c69e86b113f2 0x2d0c64a80050b46))) (q (q (w 0x112c2c785911726 0x196c3bf88610aae 0x136e34c8977050a 0x2074308c10d09a9) (w 0x1a6426d81830312 0xe1c3a044db8a96 0xc2e3be830a870f 0xc2c6ac85631485)) (q (w 0xe1c502821f008e 0x17c40e2873f0312 0x155c5a18c9509b6 0xe1e035870a8617) (w 0x1c2a26dcbc10d0e 0x2f0434381c103ba 0x21dc2d1867501b6 0xd6c028803f0cb6)))) (q (q (q (w 0x1ac44dd89f909c6 0x112c29282551a7a 0x1a6400285910b1e 0x155c5c98b43192a) (w 0x158e18587690be2 0xfc40f898b09a9 0x60c0c4854b0d32 0x14108830b0ac6)) (q (w 0x152c26a42118ede 0x60c0c4882d021a 0x63c308410d8d32 0x135635a86cc8617) (w 0x163c292830b0662 0x4341bf869905d6 0xaf446e87ab0aae 0x1cc2108c76f0422))) (q (q (w 0x23343de885d0c7e 0x17e411042118422 0x8462a58210857b 0x846108854b12c5) (w 0x8622b1c2c104c9 0xb42d4461183ee 0xbec16d84e3024e 0x16a644c81c515ea)) (q (w 0xc2e34c854b0615 0x112c4698255179d 0xab4159838d0b22 0x842309c5570726) (w 0x2fea05bc585016e 0x1ee438a85178a2e 0x26ec1ad81891086 0x253a31fc4e3023a))))))) (q (q (q (q (q (q (w 0x9d40f58849003e 0x4645c7826704de 0x215431f8851161a 0x164412a8b9310c6) (w 0x1444dd835b0312 0x217c271811d13f2 0x31e45f841eb903a 0x974004812910c2)) (q (w 0x218c42a800505d6 0x253a004c81d0312 0x16ec4248c79004a 0x214408c8b8f037a) (w 0x7ac1c989430012 0x26ec1ad8b930d32 0x138c08e89f900a2 0x112c2c882551a7a))) (q (q (w 0x2dc00588630312 0x2994002885510ce 0x13742c282110dea 0x26185881d10be) (w 0x242f5827715cd 0x27e4271835b00a2 0x95469e89bb1a56 0x624005844b0b22)) (q (w 0x219c532830b103a 0x84400284dd0dea 0x217c43188550b0a 0x30045a24009816e) (w 0x4a61e48468816f 0x2ebc5d18af90c32 0x2da40b78755091a 0x1bc40b6816b02e6)))) (q (q (q (w 0x1a644348119171e 0x7ae2a588211112 0x222c35a8cd91091 0xbac0e280f70662) (w 0x14408e81eb01ef 0x27e4271862f07ba 0x9545a2850f1a56 0x112c2c78591091e)) (q (w 0x20842f88557000a 0x1d9c44688890616 0x844381800917fa 0x46460641eb8b0a) (w 0x152c34c886904bb 0x20840f5818301ee 0x1d9c44485570616 0x242c282110e06))) (q (q (w 0x2bd42de889881ef 0x19460241eb838a 0x16f6201812f0266 0x243a32dc06b14b5) (w 0x9542c8473187be 0x162c0c58ba48e7f 0x3dc0028b450b1e 0x8643ac81f68e83)) (q (w 0x18dc0e0870b0fda 0x71c34341f78df2 0x175433a821901b6 0xe0c2d481f70b46) (w 0x138c2708051070a 0x98413b40db86b6 0x17c430988430702 0x23920e3c59106b6))))) (q (q (q (q (w 0x168c37c41f79686 0x113c2d981c10cde 0x2202130c4551802 0x16f4219427781ce) (w 0x164c3a484948703 0x10cc1c087b10806 0x1ebc3a043818eea 0x161410886f503ee)) (q (w 0x1b8c5c980da870b 0x62428988350dbe 0x1ebc2f885910b16 0x2efc3128128892b) (w 0x5cc0b5816f091a 0x4645c786f102da 0x34ac31781c7103e 0x7dc34c88351376))) (q (q (w 0x138c02883dd0a1e 0x1bd424a848f09c2 0x2418585850422 0xe1407b858f0a4a) (w 0x31e4012813c8253 0x44471823312ce 0x1417581eb06a2 0x5be1598af2827b)) (q (w 0x1bc40b681911032 0x21f408c8b8f037a 0x2b9a09ec699027a 0x19d42d185a9852e) (w 0x34ac12281c709b6 0x47409e8b931376 0x163c29285130252 0x1440fb87af0be2)))) (q (q (q (w 0xe1424a84e109c6 0xc2c2c282110dea 0x34aa094c00901ee 0x2e4c35889bb01b6) (w 0xe140948189106a 0xc2c00485f101ee 0x1ebc2c282110dea 0x47c08e813c81b7)) (q (w 0x1494236883509ce 0x3dc2c7859104aa 0x1bd418580090be2 0x36c3d785850422) (w 0x152c34c825c8253 0x20bc3188730827b 0x62441a813d0022 0x3dc06d81290306))) (q (q (w 0x1bd418580090be2 0x2252008c5850422 0x162c40f844d0892 0x62441a8261027a) (w 0x44211844b0306 0xc2c00485f101ee 0x462c282110dea 0x2dbc09a8b831745)) (q (w 0x1ae2f8838100d6 0x6f40e287d510f9 0x11242dd40db8d32 0x36c05b8593089a) (w 0x22bc472818900d6 0x155c2aa8551106a 0x84400286f50022 0x242f880f70b0a)))))) (q (q (q (q (q (w 0x155c39f40118616 0x62431f861280d7 0x2de2ab84e3023e 0x6440de816f1021) (w 0x21d408c813d171e 0x163c2c88b45016e 0x1ac2ab8699000a 0x2374185882d0312)) (q (w 0x227c2c282110dea 0x4400480f711b2 0x81c0f087e88013 0x54418d839d04ca) (w 0x1bc40b5817102a6 0x4f45c786ab05be 0x243bf836d0232 0x4434c830b0a96))) (q (q (w 0x24086844a8013 0x84437a88dd0aae 0x2600880f70b0a 0x4636f82910c6d) (w 0xce205bc2db0241 0xf3c34c861f0bfe 0x2600480db8a96 0x17fc2df86891695)) (q (w 0x104207bc61f079e 0x30cc5fd410d8582 0x1c5c3ad87b71086 0x10ba090c7350e6e) (w 0x14240a341298226 0x339a0b8c327028f 0x180c21041c78e06 0x81e1e78509011a)))) (q (q (q (w 0x52a12ac54b1a39 0x1994247847d1976 0x180438182cf038e 0x60c0a3414b8c3e) (w 0x9762a38af8828f 0x2b82130c6f50f85 0x63c0b843398d1e 0x1b5413041718012)) (q (w 0x2084381838884c3 0x1d9c1c4438182e2 0x338c68c43859122 0x25dc4e7815c8847) (w 0x52c38182cf0c0a 0x123c292814b8d32 0x2fda0aec5910b1e 0xf3c20d442f8d32))) (q (q (w 0x1494217446d8c06 0x2dc33a447d8b1e 0x173c0288121016f 0x34ac27184e106b6) (w 0x39469e85131376 0x1cfc225858f0b22 0x20bc23e88351726 0x20c400282eb06da)) (q (w 0x22090c38102e2 0x5c4090881f1356 0x155c07c88348243 0x10ba090c1710242) (w 0x133c1b544958a96 0x1f1c258841b083e 0x152c1ee86050116 0x1ff40c1800909c2))))) (q (q (q (q (w 0x5c41c081210316 0x155c21788348243 0x4860b8854b0242 0x1e2438687b70a2d) (w 0x19d416c835d0f0e 0xa442e7811f023a 0x26ec69584e309c2 0xe1439f8d3d0a26)) (q (w 0x7dc2c8858f0896 0x48413080050f5e 0x21a40ae800884c3 0x52c445415d84c2) (w 0x14942c8848f0012 0x5740b8836d0b1e 0x57600b87088297 0x73652d81cd03b9))) (q (q (w 0x1e643f08bed04e1 0x7762d181cd0e32 0x234c130ca5b0e29 0x2b0c4088d19016a) (w 0x18fc4d08393054e 0x16443d788dd1376 0x1a0c323427183ee 0x170c2df8235044a)) (q (w 0x9c430f83cf08da 0x77424786990c0a 0x47469e83dd023e 0x7dc3d7800909c6) (w 0x4842c785910896 0x776270800507be 0x1ed46718d1917f5 0x89633a875d1782)))) (q (q (q (w 0x21d448181e912f5 0x7a42d1822483d3 0x26ec695835b0c5e 0x123c3028d3d0a26) (w 0x1ac2c785250b22 0x14271811d1726 0x77443e87af0896 0x52c004847d03ee)) (q (w 0xd6c31b41dd8242 0x1fac69e89bb1a56 0x11f4471806b052e 0x163c22581dd11be) (w 0x140a587af0b22 0x52e0b8836d0242 0x100c011886d0f9d 0x1d64097813509be))) (q (q (w 0x3bc074844283bb 0x3e40a541dd83ba 0x7a60ee843281f3 0xddc32280af0549) (w 0x23744bd81f90576 0x33c5a9860517e2 0x164c292844f08aa 0x52c2ab854f0012)) (q (w 0xf3c24240af888e 0xb44045819111ba 0x112440c8bf10c0a 0x2bc2478493089a) (w 0x3e447288af03d2 0xdb4004820b09ba 0x15442aa855702e2 0x153c0da81210296)))))))) (q (q (q (q (q (q (q (w 0x238a057c14b0aae 0x153c2ab80af0236 0x2be0b8836d0296 0x3e647887030651) (w 0x2be00489ab015d 0x52e0c18323136d 0x1e420b8c1830f8d 0x1fc51680730cb2)) (q (w 0x25dc08b81050fe2 0x152c16881711326 0x2434c814b100a 0x2bc0c381890306) (w 0x18bc695407f8242 0x112c2478b450cd6 0x1cfc0fb85910b1e 0x34dc2df40af8aae))) (q (q (w 0x34ac2e689f88243 0x5c61e786e68297 0x44e196811303f5 0x6d644585eb1111) (w 0xfe400c83390dfd 0x81c268841d08f2 0xf3c34c8509011a 0x16d4325866483d3)) (q (w 0x1c0c63181f90dfa 0x6d404689d7059e 0x24193807f0bd2 0x17a400484dd03d2) (w 0x1ebc05741e980fe 0x1d341b981830aae 0xc8c167870318c6 0x17a40048005036a)))) (q (q (q (w 0x1c0c32840af80fe 0x8961578d2a83f7 0x9c62c7844b1689 0x3a148c5570e7e) (w 0x61c402854b0f8e 0x155c11282910306 0x222c41082551122 0x1a240fd887f111a)) (q (w 0x2bc30f83cf0b7e 0x2434c800503d2 0x972007c07f0bd2 0x1fc45b184d309a2) (w 0x10e4197849d002a 0x4ac284808d0226 0x2242057c1ff064e 0x2bc1b680f90752))) (q (q (w 0x3c0dc807f0bd2 0x70c1b640af8012 0x2bc07cc1df041e 0x1fc2f48009001e) (w 0x24ec16381ec801f 0x108408083b50eda 0x149424784d3028a 0xdcc2ab858f0b22)) (q (w 0x23428485e9092a 0x2403f8327028e 0xee2057c0090252 0xd6c2d44101802e) (w 0xa444dd8d2b044a 0x1ac5a18c950b22 0x1424a83730aae 0x1fc057814d0312))))) (q (q (q (q (w 0x88c18d400f801e 0x2be34886830b5e 0x188c37385bf139a 0x1fc2f48699079e) (w 0x3e004800f0c3e 0xdf424e81d70a21 0xc9c0958015011a 0x7fc03f85e906da)) (q (w 0x244d58009001e 0x17a4004800f01f2 0x18ec434400980fe 0x1c0401f400f9112) (w 0xd6c31986e0802b 0x2d2c3ec86af0e26 0x7ac1a7835112ce 0x2a4c23a847f08a2))) (q (q (w 0x142d181c50466 0x233203fc00911a2 0x1a64439807f01ee 0x8440d8822b10ba) (w 0x17fc090407f8012 0x3de34c861f079e 0x60c23f845118f1 0x4f40de85a30b6e)) (q (w 0x46407b8b8f119a 0x20ac42e8699000a 0x3dc09e40f98012 0x1b440781190322) (w 0x24415885d01f2 0x23340de817081ef 0x3dc0048a931796 0x152c004885d1056)))) (q (q (q (w 0x233c4d1807f0902 0x1c04007407f8012 0x3de5fb8866801f 0x1c04401863b1021) (w 0x44e0d0885281f3 0x1dfc08981a1001d 0x1fc29e87010b3e 0xf3c2ff86d6801f)) (q (w 0xfc00741138c3e 0x1c0428284ad0226 0x3da007c4dd00fe 0x1a8a07bc53d0d32) (w 0x1cf44b58c3f0c4a 0x3dc0cd83310d6a 0x12b4282869910a2 0x1c0462a854f0b3e))) (q (q (w 0xc5207bc37f0a7a 0x141c340868d026e 0xacc1c883570d9a 0x14f434c81af01f2) (w 0x97a07cc1830e02 0x135438085150c76 0x1a6407b80f90662 0x31542a7859f0012)) (q (w 0x3de1bf853d0e02 0x141429e86990b19 0x4864b58bbe81f3 0x1dfc007803f01ed) (w 0x1c0428284ad0226 0x1f52007c4dd00fe 0x12dc519407f8d32 0x44e0c18ce881ef)))))) (q (q (q (q (q (w 0x240d8851d0ddd 0x6c41c488868253 0x6c415f812b8012 0x4a409541378012) (w 0xb6c3864129826e 0x1b6c0fa86750ea2 0xc2c415413796aa 0x51e1ec81458012)) (q (w 0x1414256873d0241 0x51c380853d01f2 0x8ac1b24121828a 0x346440741458012) (w 0x106c46988430962 0x169408e83dd0e2a 0x234444d84e309c2 0xf8409b414786b6))) (q (q (w 0x51c36e8a8f121e 0x21c1e885a31136 0x5c61058605003e 0x1b7c1f086711ae9) (w 0xd6c1ac8a8f121e 0x6e62ea84e0835f 0x73438a80e90419 0x7f46b0880f030a)) (q (w 0x70e44d89a10ff6 0x3bc2db83bd028d 0x70c469827f0396 0xf841ee86051136) (w 0xd6c0d781b90bb6 0x51e2d1820b11a2 0x1ec20783750ff5 0x353c07780768387)))) (q (q (q (w 0x2a3c48783e1026e 0xd6c1ac85a30dba 0x203c07387ca826f 0x51c02f808b0386) (w 0x234444d8171026e 0x41c09641c38416 0x14844be87fb134e 0x6145c44107863e)) (q (w 0x22c3fd880f0972 0x70c0a3805f00f6 0x226c468813702e2 0x41c439854b0416) (w 0x4b6004869906ae 0x35942d2811d1a7d 0x2e4c52184e30c66 0x128c00b41378dca))) (q (q (w 0x169411c41478932 0x51c20d83dd09ca 0xf4400f85a3096e 0x21c1e8811709b2) (w 0x8da00fc6050416 0x4de521813701de 0x640ee84470865 0x17440780ad030a)) (q (w 0x234444d83dd1ac2 0xfac24c872c815b 0x1d443bb84471aa6 0x2b448789f50c5e) (w 0x153c2ae855b019e 0x10c03d81fd026e 0x1a6400f89a10ff6 0x168c468889b0416))))) (q (q (q (q (w 0x41a00fc12d0012 0x7a056c6990e0e 0x51405688730a96 0x1ba200fc009119a) (w 0x141407c84ad0d96 0x48400f87010a3a 0xbc2056c00f0252 0x49c2db884908a2)) (q (w 0x234c421827f0396 0x138c08e87150cea 0x1b640dc85db07c2 0xd642d18b43035e) (w 0x33243d7410786b6 0x41a006c4ad001a 0x153c0c187af039a 0x41e2d18c550b3e))) (q (q (w 0x19d2093cb43026d 0x1b344c286af05da 0xe441c68bd5069e 0x33c66e412d8b46) (w 0x32340f9859b094e 0x156c0968183030a 0x1a64093854f0aba 0x3408387010a7a)) (q (w 0x1ba006c53d0e02 0x273c47c831f134e 0x181407c84ad18aa 0x1be1ab87010a7a) (w 0xe4431782a71255 0x167c2a781830dca 0x82c006806f18aa 0x3c00f87010a7a)))) (q (q (q (w 0x360948121015a 0x3e4256873d1385 0x1be380853d0a0a 0x484007801f001a) (w 0x17ac037400d8252 0x36004800d06f2 0x7e08f83e109cd 0x180c2df80af0b85)) (q (w 0x180c4bd83770c3e 0x3434c854b079e 0x1c0432b400d801e 0x3400488cf001f) (w 0x44467587fa801b 0x2b66718b0c80df 0x6440de816f101d 0x20ac1b6813d00fe))) (q (q (w 0x24006885d0616 0xc2c1b6407f8256 0x1fe03f89ab001a 0x354c329864f0595) (w 0x80422c841f134a 0x1b24269806f07e2 0x1a6435b891f011a 0xdb2037c7bd0bd2)) (q (w 0x1fc3de806f051a 0x260068009000a 0x1be00484570019 0x1a3c34285fd1a29) (w 0x1bc00a800880ff 0x17d434c892e8013 0x26004800d0b4e 0x362b684ff09d9))))))) (q (q (q (q (q (q (w 0x1f6a00ac5ef0bad 0x1be00c80170036 0x231c472857f0235 0x1a4c2a78d84815f) (w 0x1b540fb86ad062a 0x33e305860f1452 0x1a4c116857502fd 0x24e438081bb0336)) (q (w 0x132207cc6ad0a02 0x62c15986750e72 0x153400b8b21102a 0x26c084816d0a4a) (w 0x16411382090fb6 0x22ec306860f0536 0x41e0c789fd09fa 0x3612088c18b14ed))) (q (q (w 0x5440838add0d26 0x23440c7817d02fe 0x1b842a7835701f2 0xc9c43c888d1686) (w 0x33c1908325132a 0x33e356860b0c1e 0x327a07cc54f1685 0x22ea083c60d0c16)) (q (w 0x46e07380f30b3a 0x2b8a090c8fd118d 0xfb446f41278c7a 0xd743c587d08253) (w 0x94c12b842d0abe 0x13fc492412b8862 0x4b457d87da825b 0x1a6c16f831f1072)))) (q (q (q (w 0x14c42a0806e825b 0x814380840a80df 0x183c37083570636 0x4de16f86ad0c16) (w 0x41c0f78a2915b9 0x182c307813711be 0x1bc096886305be 0x187c4e58314825b)) (q (w 0xaa446c83310e02 0xdfc43c86090416 0x231c3568cd0826f 0xf7427f897e827b) (w 0x7bc0ff88df0bbe 0x4f418a831b045e 0xd5c095813710c6 0x21e408d86e103ee))) (q (q (w 0x1834305860f025a 0x20c42c286d50d5a 0x1bc46380af019e 0x1be05780f90242) (w 0x182c30789730dc1 0x1dac27940f98d5a 0x240466684fb0a6a 0x46e25a86ad073e)) (q (w 0x7bc08380fb11bd 0x46c2ff831b1176 0xc7c1ab8863011e 0x182c30780f90dc2) (w 0x20c416f88c70d5a 0x41c09440fb91a2 0xc4434981ef09ee 0x1b841ab86ad01f2))))) (q (q (q (q (w 0x7dc2a7860b0c1e 0x24c06941078daa 0xb2413284070802 0xb9427b84f10fb6) (w 0x24e356869305ce 0xc6c10485f50ba1 0x5fc05280a90126 0x23640838331033a)) (q (w 0x218c3aa82a9102a 0x183c37083570c12 0x2dac45d80f30c16 0x1b540fb854f0d5a) (w 0x2c2049c83110f2 0x177c46c83dd17ce 0xac11188df0bd6 0x183430581ef03fe))) (q (q (w 0x30bc56e402b8d5a 0x1b841ab860d0056 0x7dc2a7860b0c1e 0x234407d80930daa) (w 0x231c05780cf00de 0x237c1ee85de8057 0x1a4c0f781ff09ee 0x24c01580f90622)) (q (w 0x1b841ab86ad0c1a 0x7dc2a7860b0c1e 0x2bc06786d501f6 0xae463806f11a2) (w 0x17640de85a10b81 0x14c4663406f8432 0x220c00488848127 0x3e6298843e819f)))) (q (q (q (w 0x3e207dc0450269 0x46e38281078aca 0x486437800510e1 0x27641d2827b06c5) (w 0xaa442d4129864a 0x230c4148a4701e6 0x25d40908619000a 0x14c436686970252)) (q (w 0x29640d686b90f02 0x2162095c7050236 0x291c0b3877f04ee 0x22cc45b851f06da) (w 0x1a5c094812b01f2 0x1e0436686190242 0x25d408d8a59035a 0x3e638286b90a62))) (q (q (w 0x714424861914b1 0xc74184411b9172 0x244374129948e 0x4b630f8a588257) (w 0x291c42c811b116d 0x4b4094812b06da 0x46e0d080090e0a 0x78c1b183050745)) (q (w 0x4a618e8bf30e0a 0x4ae382831d115a 0x4b60e285f10435 0xed209bc3e709d9) (w 0x333406e876b1516 0x12d427c89470e4e 0x1a640c6413d81f2 0x216c46185f10f1a)))))) (q (q (q (q (q (w 0x1c1429e813d10e2 0x4e42b581f2827b 0x29640d6816d08ce 0x17c4382878d01ce) (w 0x21644378545116e 0x46c095813d1166 0x18a4367412b81f2 0x15ac540413d8e0a)) (q (w 0x1c1409e8139028b 0x22cc07c854509fe 0x13c209ec12b0236 0x12d427c83d50ad6) (w 0x1c14379416f8d5a 0x16c43148c6c82e3 0x4ac09e816f02e2 0x37c08d80f90e0a))) (q (q (w 0x4ae45486e08237 0x39c0798be510e1 0x44c406413d800a 0xc7409487730612) (w 0x4f406f885b0e0a 0x44e08d80051052 0x17c446182d316f5 0x5dc2d841298bd2)) (q (w 0x2964315862906c6 0x1b440681b301f2 0x216c414813d026a 0x3e608d800501be) (w 0x14414813d1595 0x3e4461878d0236 0x1b440684af0252 0x37c42d8705026a)))) (q (q (q (w 0x44c4388829027a 0xcf207cc11b000a 0x230c31583630a8a 0x60c438885b0552) (w 0x44c52c861901f2 0x37c0028829027a 0x4da06fc7050236 0xee207cc56b09fe)) (q (w 0x3e44a48925006a 0x1ab427f849707ce 0x320c06f40358ad6 0xed43b5876081bf) (w 0x6400d8017014e 0x1ab4279411389fe 0x37e37580de8237 0x4a62d880050271))) (q (q (w 0x24a09bc677120d 0x1a9400640938aca 0x4f63408b14801b 0x34a07bc53701ed) (w 0xc520b7c4b1059a 0x1ab44e68add0452 0x636044880282e3 0x49e35483e9024d)) (q (w 0x4cc02380490bb5 0xaac5d2419b8b4a 0x6860038884833b 0x4d20d6c18514ed) (w 0x2445a41af84b2 0x2409041b3800a 0x9b410c412190e2 0x15c20dcc1c108fe))))) (q (q (q (q (w 0xd2c2af41bb8c3e 0x7361908d288387 0x7762ec8c2b0bad 0x2f20efc0470261) (w 0x1a6c61b41e9895e 0x11cc1f141ed85be 0x3ac078871483e7 0x806074870c83ef)) (q (w 0x8362d18b55184d 0x2f7a107c0750195 0x992108c5a30bda 0x1fca10dc74305ca) (w 0x13ec25a80dd020a 0xee45f8abb0076 0x8962a48537002d 0x8a635483f3150d))) (q (q (w 0x24dc47183731361 0xef446e84b5037a 0x3340ba80d28457 0xec27d822a819b) (w 0x1a64682403b917e 0x13ec45f803b096a 0x24465403b917e 0x1efa01dc03b117e)) (q (w 0x159467c4175831e 0x8b61f687608457 0x278420882931ac1 0x9a417d422f814a) (w 0x63440f423784d6 0x5a11cc18b0312 0xd0a12ac76b07ce 0x95e28c847b08b6)))) (q (q (q (w 0x50212cc52f0685 0x14e41a1425d8212 0x15dc12a84f284bf 0x9b625a8ccd16d6) (w 0xd0c04c84ab1841 0x290a13bc1910c8a 0x9ac1c6427b8b12 0xa360c3880284ff)) (q (w 0x592148c4a3188d 0xf241a1429782a6 0x12d4114822d0982 0x210449f82588453) (w 0x8a426b869d073e 0xb52114c4f9096a 0x95c20b42598c42 0xd0a152cbd107da))) (q (q (w 0xe7c42084a30a6e 0x200c0c381348553 0x81c02f808b103e 0x2aec07382a90842) (w 0x21dc2f78851079e 0x17a41e7839f054a 0x135c25a8936840f 0x21ca103c4fb040e)) (q (w 0x13da103c2070452 0x140c27742298d5a 0x32ec152c187103e 0x125c24d88731006) (w 0x11e40908257091e 0xaa62a2887284af 0x95e22d825704bd 0x13ba12fc50308c9))))))))) (q (q (q (q (q (q (q (q (w 0x251c43942af8a9e 0x11241df858b10de 0xafe1de8121089e 0xf9c1a1824d0b2d) (w 0x8b420b809309ae 0x17a425684ff0e02 0x27f4090422d8242 0x16442a78a308593)) (q (w 0xb2c2bb82a48597 0x51c40184bb0d72 0x21cc24782570962 0x21ec046841f1832) (w 0x243410385e90a06 0xb5626b812107da 0xd0c25d86b90595 0x123c12b84a30932))) (q (q (w 0x193436642ed8242 0x325c34582f18da2 0x106a184c67d0d1e 0xd0c178808708be) (w 0x1fc1d58c97104a 0x19f434784bd0976 0x1aa448685e90d16 0x1fe09084d707da)) (q (w 0xc760c48a490241 0x7fc34482f11349 0xc7429288ab0cf6 0x17a40c482ed00fe) (w 0x207c1f686a9121a 0x1fe26b812105aa 0x13fc1168c2d183d 0x1fc439824b095a)))) (q (q (q (w 0x135c1f682070bd2 0x27f41a1407f8242 0x8840e38625045b 0x1fc43482cf0e06) (w 0x135c09085e9121a 0x12c414682ec838f 0x21cc16a881f038e 0x1fc43482cf12ba)) (q (w 0xfb448682070bd2 0xd0a03fc4d70242 0x19b412b84990c36 0x1fc30f85e90522) (w 0x81e1648342838f 0x2482110c4a30932 0x2c44128223046a 0x8a434784bd137a))) (q (q (w 0x1fc090861f058a 0x122c43b85ef10a2 0x9541a18487024e 0x187c11086670592) (w 0x2c62f4812100fe 0xa74146c2a10635 0x1a0c34885a70c96 0x199c058843515c2)) (q (w 0x17a40e386f50442 0x2c603f861f0d2e 0x71e2bb857d0685 0x15842f785a710ed) (w 0x41a110c5e910a2 0x41e09088730496 0xb1c4c082e502e1 0x187c058822102e3))))) (q (q (q (q (w 0x1fe090807f0d2e 0x48405088fd0499 0x2c60b881208143 0xe6c401818d1add) (w 0x176c0f78add06ae 0x2841ee83ef10e6 0x484281807f09e6 0x1c0c18240a190a2)) (q (w 0xe7c420839882e3 0x28443b42218242 0x1a4434785a10b4e 0x2c42b086830d12) (w 0x21a42ff861f0d2e 0x361c03740a182e2 0x163c1ab887d0dba 0x1a5c0c485831076))) (q (q (w 0x3e4126406f8c3e 0x484292806f10e6 0x1a0c1988851054e 0x169c43b868f0d22) (w 0x187c2ff86970ac2 0x207c03f817110d2 0x158434486d10142 0x2c42ff861f0d2e)) (q (w 0x2862d0833e80df 0x7740298a7d0f45 0x1b7405085d70bb2 0x164c2c7866d08de) (w 0x1fc26e852504ae 0x10ac43985ff0c3e 0x82c110886f00de 0x2860908adf10ee)))) (q (q (q (w 0x1aec4c380290569 0x1a5c05086d10d12 0xa61ab85ff0c3e 0x1a244c38b0b0b81) (w 0x16bc12f83308143 0x163c2a7833f0d1e 0x2846998ab70a4a 0xd5c1ad802910a2)) (q (w 0x48441d839110fa 0xdfc2ff861f0d2e 0x1bc215887300fe 0x952014c22110de) (w 0x12c4060892913fa 0x62c0c48803103e 0x10ac43985ff0242 0x63c15140a180de))) (q (q (w 0x123c2a78667138e 0x29fa058c5930b1e 0x95441284a30796 0x140c2ff89fd02ea) (w 0x2c4292812107de 0x28441d812107da 0x17fc037842b10e6 0x12440c640b18c3e)) (q (w 0x2ddc2478d41083e 0xabc5c9844b0b22 0x21e443585030162 0x21f459480290242) (w 0x21cc05085ff1076 0x884437806f0856 0x200c494822c8163 0x2ddc6a0846b0922)))))) (q (q (q (q (q (w 0x21ac5c9844b0b22 0x2ca4014812110f2 0x21cc050883b10fa 0x884437806f0856) (w 0x112401683ae81f3 0x21e42c384c70992 0x27bc1d7402d8ab2 0x9dc1b54171898a)) (q (w 0x25a20bac12113fa 0x63615882ab05de 0x200c25881750ccd 0x21ac26580e7031a) (w 0x128c1e0417590f2 0x5c40ba862f0cce 0x164c2948ba713fa 0x21e4435802d1976))) (q (q (w 0x3e42ac8b290242 0xa441d887d103e 0x1bc21588730142 0x187c2ff822110de) (w 0x21a2014c0b10b56 0x26e2014c02903f6 0x26451a402d89fe 0x214627406f8116)) (q (w 0xf3404e84688143 0x35046718392813b 0x21f42938b93164a 0x153c2bf858f0b22) (w 0x2f7c2ed828f053e 0x2f4439818b121e 0xf7403f887910d6 0xfb443b85a307ce)))) (q (q (q (w 0x111c401802910ea 0xf6c4348ccd10de 0x153404e882502a2 0x27f412a84a30c4a) (w 0x30c2058c12107de 0x163c2938777164a 0x5c63528bb681f3 0x2e5c38783c317e1)) (q (w 0x5c443e8b291762 0x18bc21180f90a9e 0x66c4878bdf041a 0x6540c78873103e) (w 0x209406a80b10306 0x15344378869013a 0x128c3128ccd07b6 0x21ac4fe8255088e))) (q (q (w 0xfbc1ee807f10f2 0x4841f688770b46 0x2c6401802910ea 0x12b427f824d0b29) (w 0x35609088730496 0x95407cc6ad19f1 0x19a43358625080a 0x2c4258870305a6)) (q (w 0xa443a890f0c5e 0xfb443b807f07ba 0x33e412a41758242 0x63609086ad0c4a) (w 0x9941b882e50635 0x7ee35682c1059a 0x19a433584050319 0x7bc05884b103f6))))) (q (q (q (q (w 0x243c31785a30bb6 0x1fc1ee802910ea 0x88609083ed10ee 0xefc0c48ba50595) (w 0x13a4287886f103e 0x2fc412a84fb0a06 0x189436186c7031a 0x2cc43c886b0c32)) (q (w 0x21a411086310162 0x18bc0b8887d02ea 0x21d41f380d5121e 0x21dc03f83dd0052) (w 0x4820bac12107da 0x2ca45d240f981f2 0x34c29281830b26 0x333404a886f08d2))) (q (q (w 0x209407c8255088e 0x101420483fd124a 0x21ac0fd81750cce 0x12c405983ef10f2) (w 0x168c2ed81ef0162 0x18bc0b8887d0c62 0x21d41f380d5121e 0x21dc03f83dd0052)) (q (w 0x8fa04ac12107da 0x22c16886051602 0x2cc0f78ad08167 0x22c21083bd0b46) (w 0xa443a807f0c0a 0x12c41f6887707ba 0x48404a84eb0162 0xb0410481fa8167)))) (q (q (q (w 0x2c409083ed07de 0x1f7433540f98166 0xf74014887500fe 0x12c409083ed10ee) (w 0x2a620bac0f90162 0x9540e082bf0a1e 0x1864312884917e2 0x545c9862f0cce)) (q (w 0x1c0c37a886910fa 0x1fc43580f902ea 0xfb443b85a307ba 0x12c401488750242) (w 0x214404a854f0162 0x71c04a40b38166 0x26406641758242 0x25405884b102ea))) (q (q (w 0x25607c80b30812 0x21cc21a856f01a9 0xaa40a240b18242 0x92c08380b10686) (w 0x2c6090887309fe 0x25dc36781590285 0xa844cc83430a72 0x1bd40908bbb02e2)) (q (w 0x48443e857f10fa 0x2ca410880128167 0x60c11c80d28027 0x34e28182ae819b) (w 0x13cc18a85030661 0x1ab4368867d0cfe 0x1b9436f83570d5e 0x1534312837f012a))))))) (q (q (q (q (q (q (w 0x26ec3ba40d58242 0xd541ad86350ef6 0x207a07ccce3161a 0xe4c40181890182) (w 0x48425180950222 0x21da060c8510162 0x3e42d085a3192e 0x197432a80d50182)) (q (w 0x21d443c886b054e 0xa403f8b93088e 0x16ca06ac0b10242 0x200c4a18099155a) (w 0x19bc05681110182 0x18bc37286df06b6 0x111c43a88790cce 0x2e4c42886250946))) (q (q (w 0x2c4014807f0a9a 0x4c04c80cc8183 0x111c43c886b1006 0xe6c1ad80ac8027) (w 0x21dc2d180130222 0x2e4c06a80c10bf2 0x21bc251887510f2 0x1fc0588121199a)) (q (w 0x1842009c8510052 0x2b4137870b0b46 0xe6c1ac835b11a6 0x5a2056c7570566) (w 0x2640c8820f11b6 0x21e405680c19006 0x2b408880c0815b 0x128c43a854d013a)))) (q (q (q (w 0xa403f80b10c4a 0x21444cc8013174e 0x2c4223887910d6 0x290420d40138166) (w 0x2b6021807b06c2 0x2094060c4bd0451 0x10cc069881f015a 0x21ac2a785530ab2)) (q (w 0x2c404a812110f2 0x2e7467140cd8c0a 0x3502069c355048e 0x1f9406983930556) (w 0x1dd43bb8ba50ef6 0x1ba069c5911726 0x34c248880305a2 0x207c0c48b290b22))) (q (q (w 0x128c223887910d6 0x1bc2818cf680df 0x18142a6809d019a 0x1894666886f0026) (w 0x1fc09084470946 0x2c404a802910ea 0x21a2009c2070166 0x484116801307b6)) (q (w 0x21dc2d181dc8027 0x13745548b210c5e 0x19040b8406f88d6 0x48404a8228813b) (w 0x4c2be81208167 0x4842be80b2819b 0x319c5f840b38026 0x21c20d83bd01a7))))) (q (q (q (q (w 0x21ac21980ad104a 0x2fea056c5a310f2 0xcec06c87710f66 0x19d42c584c9030e) (w 0x149c2a989bb1652 0x35c09140d58d62 0xa943a487550336 0x2144037c06f1006)) (q (w 0x1ea405687370f3e 0x21f436280d50ef2 0x21e443580cd013a 0x11ac04a807f09ba) (w 0x12d443784bd0932 0x21dc2d180b10242 0x1a14009868f0756 0x207c01488750166))) (q (q (w 0x1e7c0e3806e813b 0x21ac3bc87a90e6e 0x10d404a84dd10f2 0x214440f85a308d6) (w 0x27430288750d8a 0x48425a886f00fe 0xeac43b80290162 0x2cc34280130d1e)) (q (w 0x19042bd817080df 0x207c06a806e813b 0x27443e88750b46 0x4c34783ab10ee) (w 0x12d443780290d0a 0x1be05881210166 0x10641de8b2701a5 0x1b1403785030142)))) (q (q (q (w 0xeac43788770b46 0x1a1434784bd096a 0x4c23584990166 0xa443a80950162) (w 0x4e090886b00fe 0x1b8a014c5f3024d 0x64433140118022 0x1fe3568d1080df)) (q (w 0xe4204ac09709e9 0x3bc10040ad84d6 0x2ce252820e8163 0xdba066c0091125) (w 0x146a069c6ab07e2 0x169c62b40d5897e 0xa3412440d78d3e 0x6a06cc6ab040a))) (q (q (w 0x169c452848315c2 0xc0a07cc4bf0d3e 0x6a083c2df061a 0x17142e084610756) (w 0x1a7c2d3834c8243 0x49e25e84b90d16 0x49c08380f90bc5 0x1a7c2d386ab01c2)) (q (w 0x2b2417e812081c3 0xd2436083470e36 0x169c35580e10d2a 0xc1a070c69f05be) (w 0x81413281e30206 0x3e6070869f05be 0xc5c13282fd147d 0x38434f82df01b2)))))) (q (q (q (q (q (w 0x3e635585a701f2 0x41e34f81e3060d 0x3e408380d904c9 0x34a06cc2df01c2) (w 0x9f43fa40e18b4e 0xc7c06c80e10fde 0x9942dc834c81c3 0x1a7c16f86ab1556)) (q (w 0x3e62d38a69139a 0x169c07c871101c1 0x38634f85a7125e 0x3e635583f706dd) (w 0xed41eb863d002d 0x35c13289e5125a 0x1aac2f285e1040a 0x3e406c869f05be))) (q (q (w 0x3841f685a701c2 0x1441440d78bea 0xb7c19840d9904e 0x1f2070c31b0622) (w 0x25b203ec61f0bfe 0x15bc41941218d42 0x50e0d18930824f 0x2b820a2c50b12dd)) (q (w 0x67c0bb41598d2e 0x5d60cf81e882e3 0x6e20bbc60b0acd 0x3a40d3418d8bda) (w 0x3504129819c834f 0x66e2f5819a833b 0x239a0dcc3cb04b1 0x20020e3c5330ad2)))) (q (q (q (w 0xf0c26541e980de 0xedc1dc811a83f7 0x233411988ce8237 0x81600288b68403) (w 0xf4c2e242079186 0x26405942118bea 0x8860828cea8167 0x8b600280091171)) (q (w 0x23120e1cc770385 0x53c2b7822d845a 0x13fc116414f8e02 0x2442c414f829e) (w 0x216042825c8473 0x148a124c53f1911 0x206a125c1550a66 0x5ba126c4b70a5e))) (q (q (w 0x15e4376416f812e 0x51c20c42538d7a 0x95e16f89d2828f 0x25212cc2cd0ac5) (w 0x21c60b4095859a 0x97e04b8a6084bb 0x92213bc67f0da1 0x1c0c01042498a0a)) (q (w 0x14c42a085b08043 0xa3633e835e84fb 0x2e7a102c0090409 0x2e7a07bc0f70b02) (w 0x2e7a147c5690ae6 0x1232148c57d0aee 0xa8402e80c5818a 0x640bf83f50532))))) (q (q (q (q (w 0xe40b387e902aa 0xa4405480910322 0x58c0bd429f8132 0x644148829f0547) (w 0x31214fc0a90132 0x11e4068405780ae 0xa8414a805700ba 0x55400c817f0532)) (q (w 0xa8c01c81670fd2 0x2a404880990322 0x64414a822e8073 0x17629b8a6c80af) (w 0x30e06180551549 0x2a4061805701a1 0x121c14780f7053e 0x64402e8b9f08f6))) (q (q (w 0x1fa201cc0390132 0xe604880391342 0x9940a989cd02f1 0x2e7c05580970072) (w 0xe604c819100ba 0x2940af819102f1 0x24401c81050fd2 0x230a01cc097139a)) (q (w 0x22dc04c8291000a 0xba455940398072 0x2e7c13287e90d82 0x25c05580a9014a) (w 0x6440bf80910132 0xe604b89cd0072 0x39c08284c9116d 0x5440b481650a4a)))) (q (q (q (w 0x11a201cc0390322 0x73202bc4ab0c4a 0x1e841f1405d85be 0x31608b88fe8187) (w 0x3de33f86790fad 0x199433682a11099 0xbcc10b4105872a 0x5562b4824a82a3)) (q (w 0x9b20b2c53b12b5 0x15f4114416789f6 0x5f4244817882d3 0xb61f6802c82fb) (w 0x105a0e6c3bd1a11 0x95400c801b076a 0x1ab427f80350456 0x59628281648457))) (q (q (w 0x13da117c9ad0025 0x6cc460424b84aa 0x59e356816684db 0xd9c0c988e10041) (w 0x81610288c28043 0x98a147c34f0da5 0x2302131c2451086 0x23c0094291800a)) (q (w 0x150c2998016811f 0x14e42a68138852b 0x18f41f989a48273 0xa8608a8b12853f) (w 0xa8e04080750fe5 0x22d2152c55109c5 0x125c57c42918522 0x1e3c08042a98942)))))))) (q (q (q (q (q (q (w 0x2212157c4a1092e 0x230a15ac883000a 0x12e415742bf8ade 0xf3c126881b0842) (w 0xabe57d8012849b 0x8e2160c6790fa5 0xb1642d8239800a 0xb261f3850316e1)) (q (w 0x179a165c3e716e1 0x11ac1f142d38bf2 0x46608c801285ab 0x2dc2085c10b0025) (w 0xba65de864304aa 0x4a176c57d0c85 0x244417b42e385c6 0xe341c982890602))) (q (q (w 0xbbe00488ba8513 0xe82179c70318a5 0x12cc3808037038e 0x4a0cfc545033e) (w 0x75400941e183c2 0xc16475801283ab 0x4a186c8ed0025 0xc1c00943038606)) (q (w 0xbfe17f8012860f 0x4a18ec8fb0025 0x40c0094115822a 0x3fe07f80128207) (w 0x4a087c10f0025 0x1a6c00942fd85fa 0xca63508012864b 0x4a196c69f0025)))) (q (q (q (w 0xc7c00941db83b6 0xc861908012863f 0x4a16fc2df0025 0x79400941e383c6) (w 0xcbe175833083cb 0x4a198c9d50025 0x26a400943399442 0xcf650480128677)) (q (w 0x4a19fcaed0025 0x2c7c0094343958a 0xd2630a8012868f 0x4a1a5cb8f0025) (w 0x317c009434d913a 0xd7e58e801286bb 0x4a1b0cc230025 0x357c009403f807e))) (q (q (w 0xd9e3e4801286cb 0x4a041c0830025 0x11dc00941a5834a 0xdc6501801286df) (w 0x4a1b9c9c90025 0xbac41f40c7818e 0xdf6534801286eb 0x4a0adc15b0025)) (q (w 0xbac1b641af835e 0x486090801285d7 0x4a0f6c1ed0025 0x35c0094107820e) (w 0x95e12b801281af 0x4a02ec05d0025 0xa84009428d851a 0x9601284ca8027))))) (q (q (q (q (w 0x17d41ba85a70421 0xbea108c5f70b4e 0xc32150c0f505c2 0x37c06742e18642) (w 0x33a1b6c4dd0366 0x33e06f8883024e 0x23041bac1671169 0x33e1b680cf0703)) (q (w 0xc54104823104b9 0x4041f6869315ba 0x13bc27883b90552 0x337c47e892519f2) (w 0x221c2b786ad09fe 0x33c2618021056a 0x33e1ab828506b6 0x4061e586210819))) (q (q (w 0x8c603c85030281 0x97608480fd086d 0x18741a987850fc1 0x1fd403c8954850b) (w 0xbfc18181e505c6 0x2aca154c32d0216 0x2d6437d82e50d7e 0x9b2171c88506d2)) (q (w 0x12dc0ae43698a7a 0xdb61d5815d8972 0x5ca082c3970209 0x15dc176409f813e) (w 0x5cc4a48d3882e7 0x2d3c2a58b1b007a 0x216c25a869909f6 0x14c6a7403d8472)))) (q (q (q (w 0x2ca42258a9880a7 0x5ce1a88383147a 0x215443184710339 0xbd4134844485db) (w 0xe4c17686df0ce2 0x218c59485910896 0x9a601e88591726 0xdac104813b00b5)) (q (w 0x80c622895080b7 0x1ad44c3805b0152 0x200436881430d16 0x5cc15082690316) (w 0xd5c1ad86ad0106 0x172c002885b1726 0x16e42a803d10b2 0x207402d8ad30dc5))) (q (q (w 0x4dc345893880b7 0x16c42e8701187e 0x1442d86970c3e 0x16ac01e8859103a) (w 0x2a62b78c8680b7 0x1e4414985ff0ccd 0x1a5c3178a9904ce 0x112c5948b930c3e)) (q (w 0x3840c48591091e 0xd5c42a803d10b2 0x4941bf82c50d5a 0x9fc2c140e180b6) (w 0x112c51e8a9901c2 0x1a5c42a81891652 0x216402d8b930c3e 0x1c04054405b807a)))))) (q (q (q (q (w 0xb1402d885d0153 0x386010885280b7 0x3474433405b80b6 0x4540b6405b80b6) (w 0x1442d41378122 0x19342d686428277 0x2fc14e80b90052 0x56434b82c519ea)) (q (w 0x16c43085a70bea 0x3cc52085be80b7 0x99c15881e88173 0x2b6056838c817f) (w 0x1ae408082550451 0x187c36886890d16 0x16e34b805b0a9e 0x1d6c337879d03b9))) (q (q (w 0x22a20a1c72f0dc2 0x321a0b9cb73050e 0x16c09d41e98e02 0xeba02dc03d10b2) (w 0x131c264844901e2 0x164c594858f0ab2 0x16c29285ab10c6 0x9a601e88590312)) (q (w 0x140c356854d05d1 0xf442c813b00b6 0x190a134c269103a 0x16c29c854d013a) (w 0xc1a134c26910ce 0x9a409d427f943e 0x386070803d10b2 0xd414a85430455)))) (q (q (q (w 0x217402d85ff095a 0x16e11c885b01c2 0x2840a0832b0831 0xfbc4cd8503097a) (w 0x181c3f140a18a06 0x128c35680a118b2 0xb2c04289fd0c86 0x63c01e88590a06)) (q (w 0x132407983488143 0x160a070c03d10b2 0x21820a0c8d3033a 0xcc20d85a50bf2) (w 0x1843f18b630266 0x2ec45d2870f0086 0x16c42f885510c6 0x8442981891652))) (q (w 0x123c2ac803d10b2 0x9541a58bcd0473 0xd1c29c854d064a 0x164c07380f301d6) (w 0x219c61a84c90b1e 0x16c42f852501c2 0x216401088530312 0x386050881d007a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,712789),(3,6980034645),(4,1744983),(5,4685909894469454929945),(6,1148541614467727558),(7,1843413),(8,13503588686185123004494),(9,954845043612090420),(10,495452590436827177),(11,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(15,463922444504342535),(16,193),(18,46730586431493),(19,32946032782365363303489582),(20,127008962699471),(21,876630),(22,15503990999),(24,127558852378790),(26,127558450077903),(27,123709823770784),(28,125354191757412),(29,139649050722388),(30,14295564328),(31,17181614132),(32,7231862348606625349765),(37,151043193563002863555249766407),(38,69826370871355),(41,32039153918680209994088487),(43,990904631117881484),(45,15369306152),(46,117108995465268),(53,572010484829118496),(55,14899576977),(57,95119098388615),(59,454899300049461268),(62,15369781412),(63,118209849376915),(65,1253428),(66,118757994471557),(71,8412152194057900466201),(73,1153045214363582679),(74,113811064619153),(78,17114521807),(79,1004423676941410452),(80,118208775528488),(83,1035947774888738918),(84,15101296855),(86,35738289020960),(87,8456593494),(88,14499438108649850052614),(89,112710680453255),(91,84024845910152614923919366),(92,604186074354943536038498705433),(94,1013430876867526816),(95,8191111009201855766568),(96,122060220711059),(97,1824005133320118278),(98,1098997070630109317),(99,101166076862516),(101,7674566190327542120583),(102,5839159363),(103,69825431330863),(105,127558852821127),(106,74357940935342691024519315),(107,15504023604),(108,117661972496408),(109,1876181),(110,118761685926023),(111,1843393),(112,995413726423949352),(114,548888),(123,1153056207734816928),(124,1044962122311327879),(125,144128933514870791),(127,84122639949876),(128,134155788370125),(129,10000425012),(130,76775497453693313842929849),(131,1031422182813761588),(133,10268876852),(134,628941247698933842577433174152),(135,84122639835188),(136,436884902009708561),(137,8302016736099391078502),(138,10000310324),(140,14295408692),(141,972895726811005060),(144,117110337593396),(147,15101255893),(148,981902380739707084),(149,4685968447862754230310),(150,454892702174330888),(155,990879888683606068),(156,121510263636052),(157,117659019157544),(158,138003206561990),(160,36904332584221247668756764349498506246516006813721),(161,21103725760616665366321801553984733228),(162,140752589545625),(163,8043753302521682133125),(164,972878685320454277),(165,4685945929314459148375),(166,1035953268822188056),(167,15436882022),(168,18438074320190232779202568),(170,137454054760658),(171,224307217989731),(172,127558718603469),(173,828745903312896024),(174,117112150016204),(178,123709353992340),(179,1761493),(180,118211594543302),(183,95118494408840),(184,123708951216273),(185,4685968447862754123823),(186,123709823836305),(187,4095636594410358423596),(190,113812205469850),(198,463926289976598566),(204,1581209),(205,3800484196624749502471),(206,2150158271677774314969489882955825),(207,123709286391892),(208,963875880353570880),(210,16779059252),(211,29139474259987),(212,14905446628855839596585),(214,292766963879583761),(215,9002839798891147370504),(216,17247764544),(217,15033172055),(218,1035953271506542656),(219,5704802357),(220,134155922612429),(221,15504023716),(225,2150173131189781296628164591108116),(227,140752589643984),(230,1062977070776754213),(231,15369609380),(232,10773348923201055662084),(233,10773348927599370608644),(234,95119098552372),(237,92919806599220),(238,98531513050719486512644174),(239,175654130839355399),(240,95118829854772),(241,125905692565556),(242,125905155432500),(243,722987208043732520057752944644),(244,123709958095063),(245,257522056647699677509469937670),(246,140202900865076),(249,1468225711097044998),(250,1324083581899038726),(251,14942245541958624911366),(253,55531041619973),(256,69521647351997886754103337),(258,15302574180),(259,125358688600164),(262,3837386693622905561120),(263,936836693155217543),(264,9003051565391419834421),(269,1107991623554678956),(272,1098999269854716051),(274,121510330744965),(275,122057469034656),(276,122060220809414),(277,8560302678328850612356),(278,15436791910),(279,14429986868),(280,968361891083747463),(281,463926291520200745),(283,29140346839060),(284,18087956249177223339963158152067078512004584062980),(285,468422192754098183),(290,571992889958408224),(292,15101239429),(293,9076798003243573199052),(294,70126147159865128042274952),(295,436884902009765913),(297,1153061708849963198),(298,119861197504711),(299,118209849376820),(300,12483698833),(302,112710210723974),(303,936843840987472014),(304,1002751381052680664796064972806),(305,122106193731489567057715232),(306,12483674284),(310,15034138720),(312,262472608248019529044683407392),(315,137454792966323),(317,4685909895017532907553),(318,1013431426556215382),(319,73751042776023542385901620),(320,391835709717291015),(322,4021732516828828614700),(324,17614096554156082120668584334258864148),(326,116008745599028),(327,382841706414252057),(328,123159665344608),(331,102815075827852),(335,1044962121573064870),(336,46733271146501),(337,1143994579432841342),(338,53332421566486),(340,8449572657244570042420),(343,1098979476094623796),(346,117661972824128),(350,140752992198832),(351,1026944425064693846),(352,1130524467044843668),(356,14430101657),(361,130857387614374),(362,1468287283748200454),(366,14497259667),(367,1466420),(368,135252682154036),(369,140202094542912),(373,127003794268213),(375,7181361236),(376,137455329992924),(377,14765531309),(382,101715899752500),(383,101166076821556),(384,292763115857379348),(385,1098979476094746676),(386,101166680678452),(387,1098976176620339252),(388,1044962121908674771),(389,1745049),(390,135252682407988),(392,12752191654),(393,9076694401757962453124),(396,382835107532316694),(398,87970796372020),(399,12416524340),(400,12416393268),(402,2007092),(404,16443416628),(406,16443547700),(407,864792844556238901),(408,12349243444),(411,17114341545),(412,134152767963188),(413,134152767832116),(414,12349120564),(415,17114013748),(416,15503335559),(417,135252279681076),(419,14429610036),(421,134151425654836),(422,117110337847348),(430,756686660007526440),(431,968358592548855860),(432,17181663284),(433,12953575596),(434,135251675521076),(435,139646432870424),(436,121510397911136),(437,120957957210257),(438,9076838540038131835084),(439,684629065969598488),(440,12349235252),(441,15369314356),(442,123159731503188),(444,1035953273654026336),(446,1044961022799355956),(448,123151745466452),(451,31435797845041965414162437),(453,16376365249),(455,3910998008641085620268),(461,436884902143926289),(462,15503605935),(469,135255434215631),(470,80273342496835),(471,32040223973969267557703684),(474,108311694327940),(475,109411205955716),(476,116008275722372),(477,124804368744580),(482,1459212463857246212),(483,1459221259950268420),(493,1679553),(497,1468220762757849094),(498,16778961069),(511,12819243173),(522,127006345150599),(530,3911142140323983638597),(531,722988418703555085364703068164),(532,722987208486467894123423760388),(533,15369773232),(539,112709740839044),(540,15503843494),(541,113809252466820),(544,120406322233476),(549,53332622811168),(553,1010191112170181827389920133152),(561,123708749963454),(575,486445391383175204),(608,127008694296791),(661,6789176495438848925732),(662,1567303803656110161),(705,436884902143983641),(716,3578961118363446878225),(722,56631627014151),(726,16376496347),(727,15235268792),(728,981902380337037398),(737,1062977070777794724),(739,32989308690452),(740,9076599816266760175710),(745,1319609671501783044),(771,14429618323),(779,3910998007541573992485),(782,200118431744044),(795,1648378493358686254),(796,1648386740299874350),(801,981897982156013608),(804,122057334718606),(813,238713322386694149),(815,3910998008641286946853),(816,572024229798355023),(858,138001058357342),(866,468430992874053709),(869,17114603733),(873,382838957635182617),(883,15369535652),(888,125355601207437),(891,127558449995952),(903,1787965337157812228),(905,1751958533056086060),(906,1823994134176776196),(907,3318039),(908,1842008532686258180),(910,1010191112170141291144915992608),(912,3252489),(913,3318025),(914,1153027619828367520),(916,191321466445903),(917,3350799),(919,69826370846779),(921,114905475432480),(925,932333093527847048),(931,3252517),(935,32040297616812779986280454),(937,3252519),(938,436871705521192977),(940,3350823),(941,1769972931565568044),(943,1783483730447679532),(945,1819512527466643500),(946,1842030525603495980),(947,17248010304),(955,14499618272979467206722),(962,3350845),(966,77379369491158589524746260),(968,1099008066215854252),(969,3252549),(971,3318085),(975,3252551),(976,3318087),(978,14942340130748496445506),(979,15503655084),(982,436900846203306001),(989,472933491915661332),(990,1026943871617933408),(994,3318109),(1005,80273342496875),(1009,756685010740740136),(1012,1026900988382969956),(1015,954843394345042004),(1016,864771401797632064),(1017,1143994578694602878),(1018,963850593599782998),(1019,1035908187637710950),(1020,684627416702812184),(1021,1008886589873487968),(1023,88859885128368867581952006),(1027,101165808427141),(1035,53882311630898),(1051,936857587298934920),(1053,2089189),(1054,122609573044256),(1057,14905446628856040955950),(1058,17114759381),(1060,59380540940324),(1061,56631627399206),(1063,127558718603428),(1067,292756517445337105),(1088,3984965149811403989012),(1100,3837377668281373466665),(1104,2150098844208105591415719610859524),(1108,554003234286264358),(1112,1013431976714698912),(1124,292763115857453076),(1129,14905541226988472623148),(1136,1556667),(1150,15101255887),(1154,130306355789908),(1157,30226281675577079130800132),(1159,495453140528439366),(1162,140752858128558),(1165,6494042131851214160008),(1166,140204108947676),(1170,122060287959187),(1172,15369609361),(1189,8560329703775375245478),(1195,144128933447737351),(1196,15503909077),(1198,8560302678329118998704),(1201,17181745372),(1204,262470492037476332793191841836),(1208,118210855846020),(1209,135252279705663),(1220,972878685320454279),(1224,134156258140380),(1227,17181671629),(1228,2097357),(1230,134156258140253),(1231,14094074003),(1232,1745043),(1233,1035951070872674400),(1234,1071984270166769830),(1239,134155788370116),(1242,106115221553312),(1244,123709555400902),(1245,69825498669118),(1254,1564844),(1256,382835107062530056),(1261,118761551667348),(1267,274854729019115366590001463342),(1272,3910998007541573992492),(1273,436900846270783557),(1274,88859885128367218314510342),(1276,69825498636358),(1277,3837377684775725506565),(1278,1794263),(1282,3837377660034230853670),(1290,140750441873584),(1298,2089191),(1301,122060287959253),(1307,382835108740366361),(1308,1062946280693858449),(1310,9003074078437123407966),(1312,13221142548),(1313,69825297104947),(1327,7674638263316085088398),(1335,118759605084308),(1336,1319612968828518444),(1337,137455329968221),(1349,118761685827731),(1350,69825297096763),(1356,314470321470415540720478142508),(1358,5704917069),(1360,9445746394417134698656),(1361,12752216242),(1367,1876193),(1374,1107986675349397639),(1375,127005942497415),(1377,1026917481862799460),(1381,14831755284),(1383,12348547111),(1389,1040455223477846152),(1390,118210252128422),(1403,532369834048249402894339637383),(1412,752158315597078564),(1414,3910984495093021786156),(1416,792721505079361671),(1419,3173137230899041058820),(1428,572010485097603104),(1437,14430150804),(1445,16779149525),(1448,572024229395554366),(1451,1126034063099600916),(1457,108312969494662),(1460,10805051408),(1463,3837377657284981891077),(1467,69825296998447),(1480,123314344747336099095494722),(1481,69825297129531),(1485,76774722528260949912895504),(1488,32038895664264827462058000),(1490,32039854998555396720312336),(1491,122408425186410819356295234),(1493,3099395315889445421062),(1496,119688342092277903713206338),(1502,135254628827351),(1503,981897982155882520),(1504,32038858743756181790359570),(1506,1108013067185807526),(1509,3837386660635610390535),(1513,468430992672219143),(1515,382828510462550021),(1519,3837386691975785865248),(1520,1837514832556367876),(1524,1153039714992767040),(1527,140203236540631),(1537,1004420928095387712),(1538,17614157431096058850378155918396276740),(1540,436895898266763281),(1562,454914145603756037),(1586,50583239565337),(1588,828750302635262097),(1594,140752589611168),(1597,46733808017433),(1598,51682885181459),(1601,15101255873),(1604,120960776315013),(1609,55529833930793),(1619,140754267447516),(1622,123707407409300),(1623,140754602811582),(1628,1013428677710069908),(1633,999917878962151559),(1638,14430150861),(1642,118761685901447),(1645,10773348927599706152964),(1648,123709958054086),(1649,468429893160902701),(1663,923334691372802184),(1666,1098997070630109380),(1675,118210252030003),(1676,292766964148019217),(1682,15101296793),(1683,1843353),(1685,69826371084375),(1701,19948751844240868136501252),(1705,1008926177124515936),(1707,121509860540440),(1708,454892702778335252),(1718,1648378493358686257),(1728,972878685320454291),(1736,15089914069593136472110),(1745,15839535324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18443085a50265 0x2ec411c870f07da 0x5b40c888010926 0xc941a3834b0de2) (w 0x164c07380f301d6 0x218c61a84c90b1e 0x62402d885f10aa 0x2074070802110a6)) (q (w 0x3ae01e88590142 0x93c099804b06a9 0x2e440ce80610f0a 0x6444008491180a) (w 0x3c41a586f102da 0x16c42a886301ce 0x14a440e88530312 0x12e01e8859064a))) (q (q (w 0x99411cc39d10c1 0xf8c13382df1096 0x1e741aa835b03ea 0x93c2c187590f0a) (w 0x124405a8b910eee 0x5ac0c881531002 0x218c1a586f102da 0x2ca402d885f10aa)) (q (w 0x161c5c985290312 0x21641928853103a 0x212443040b5807a 0xb7c1378275082a) (w 0x93c2c1835506ae 0x218c5c8819d0f0a 0x14a402d885f10aa 0x28f20cec03d10b2)))) (q (q (q (w 0x11ac23886430c4a 0x11405a835d033a 0xc94025812f026a 0x161c5c981891652) (w 0x214c01e8859103a 0x2d63d281408097 0x1b94038872311a5 0x11405a84710922)) (q (w 0xc6409a807703f6 0x161c5c9804b01e6 0x16c42f885510c6 0x207442981891652) (w 0x12e01e88590a52 0x1c446985991b21 0x1dc0fd8289008a 0x2ca40798319026a))) (q (q (w 0x212c6b640b58312 0xd54128804d03ea 0x218c4698583071a 0x1d5c0c4805b10be) (w 0x2ea0a0c7eb0f06 0x2fc400824f04e6 0x99c12380a300de 0x4d402283e30282)) (q (w 0x1cac3cf854f025e 0x2e445d88721016a 0x12c2c88559174e 0x62426e80e113fa) (w 0x8442980eb0a52 0x16c42f80a1103a 0x218c42a803d10b2 0x169416f82388147))))) (q (q (q (q (w 0x200413280610266 0x5ac0f0819102a6 0x10c37887e302da 0x39c0788c050696) (w 0x2d41a383250146 0x2e9c5d88b910e42 0x27f402585910ab2 0x218c59480eb0a52)) (q (w 0x137402d885f10aa 0x216401088530312 0x384050881d007a 0x1bd44cc864280b7) (w 0x16c43389fd013a 0x1862a280a880b7 0x7ea02dc05b10ba 0x16c09d409d81ea))) (q (q (w 0x265a01ec03d10b2 0x2445f405b8a82 0x28664188cb000a 0x202a051c00901b1) (w 0x1c645f040a9833e 0x196c38a8262816b 0x28e26e80a28177 0x2fe101837715b9)) (q (w 0x232a06cc3730079 0x2032070c8bf000a 0x2ea075c80b000a 0xc03840f59796) (w 0x4042d8413b8246 0x329c34486b9006e 0x65438086970a8a 0x54e19082a88283)))) (q (q (q (w 0x1c040a2827d1a49 0x5ae17188ca828b 0x676230845d0831 0x1cba0cfc2410079) (w 0x19cc67141f5866a 0x7ee30b89f105f2 0x80e2be85771aa5 0xe4c1ac82ad0ec9)) (q (w 0x8e61228d91071a 0x906190810b1959 0x15418b86770605 0xcc063424785be) (w 0xc840c1810f027e 0x91c4cf87fa84d3 0xc84085813f051a 0x90613482410306))) (q (q (w 0x72139c32118d1 0xa341398247133e 0x9040c5810b027e 0x7613483210306) (w 0x1fd2120c2df0699 0x20a2123c013000a 0x12a406542698146 0x5c40bc801902be)) (q (w 0x1a040aa830f00aa 0x83a052c0a50d0a 0xc444e68097095e 0x9a40c280eb014a) (w 0xcc408a8103048e 0x740c186ad0482 0x1fbc55e80ca814b 0xb7c1828097063a)))))) (q (q (q (q (q (w 0x5564e6830c8207 0xc140aa41038206 0x1fd402a80ca82ab 0xc5c4e6809706e2) (w 0x40c0028155061a 0x60c07584af05be 0x741348185014a 0x338202ac2df069a)) (q (w 0xc344e683050626 0x29402a856f068e 0x624407405585be 0x62c41540a58ffa) (w 0xb3457b40cb830a 0x55616f87f90207 0x5540c481030ff5 0xc344e68305012e))) (q (q (w 0x60c16f86ad068e 0x7402a80cb014a 0x1cc55f89a28207 0x22d41b887fb000e) (w 0xc344e6834d060a 0xd3445a407385be 0x62446082df000e 0x15400e810304d2)) (q (w 0xde41b989a282ab 0x230403986ab02aa 0x29408182690312 0x15600e80550196) (w 0x19f42a184630451 0x78404d830702da 0xa6c1b787f9044e 0xd1c2b7817f00b2)))) (q (q (q (w 0x1fe202cc2df15ba 0x355c5df81370166 0x1ce4fe83470afa 0xbf431382cd0505) (w 0x26e04b825b06d6 0x297c06484131985 0xd2c0f082790ff2 0x355c055817b02c2)) (q (w 0x1cc03780970136 0xd1c0c180cb014a 0x15400e832504d2 0x15143138da280e7) (w 0x9a40398059139a 0x83a02cc01d0306 0x15bc1144073812e 0x4a400d8019076e))) (q (q (w 0x1ae4312803f002e 0x368c38080370d16 0xfe2a28183034a 0x2c4204dc3b70451) (w 0x4dc35d87fb04b2 0x153431280990da2 0x25403740b3864a 0x27f405982031aa6)) (q (w 0x60c00388c1068e 0xfc00e8185014a 0x9b200ec0590312 0xfc00e88b502ce) (w 0x268a00ec0590312 0xfc00e87bd01ae 0x15418f80590312 0xfe380805a803b))))) (q (q (q (q (w 0x26ba02ac54b0271 0x13ec68240598d2e 0xed434c80090fea 0x31943f7405b8772) (w 0x2ce292805b012b 0x140c08d40c98ff2 0x10dc220805b0252 0x20dc02541038876)) (q (w 0xb6c2c88d59091e 0x1141258b170a9e 0x27409a84c900be 0x843f88189025e) (w 0x141dc83b7075a 0xeec1da80590fd2 0x1ab43fc87ef01e6 0x16c09481030192))) (q (q (w 0x12e21d84370882 0x1e3404ec6050079 0x44c25685eb0456 0x1fa402587fb0e02) (w 0x3cc1dd83b500b2 0xa22025c7f90fde 0x12a064c7a51086 0x110402d81290206)) (q (w 0x1fe2025c43b086e 0x25602d8103012a 0x40c3fc80b30095 0x2f7c10680c88097) (w 0xf419b87f10312 0x149429485270f1a 0x1fec2d185eb012a 0x1bd45f7800d0fee)))) (q (q (q (w 0x1fe4079804b0fe6 0x1f6c02c87e90206 0xedc1da83ad0776 0x10dc22081290772) (w 0x3602d87ef0876 0xbba025c0050199 0x4640094095800a 0x2ce2b782028027)) (q (w 0x842052c0cb0149 0xe456140c98d2e 0x32e093895c8073 0x5ca066c60b13cd) (w 0x9d414241138516 0x3de0c980f68233 0x66a012c0f10049 0xb0c01e40f18b46))) (q (q (w 0x556163803c8273 0xf20afc1d70079 0xadc01e416183aa 0x5c6167803c82db) (w 0xf20b9c6010079 0xc8c01e41798bf6 0x5fe168803c82f7 0xf20cdc2bb0079)) (q (w 0x22c01e41a58572 0x236046803c8117 0xf203dc07b0079 0xc9c01e41d583b6) (w 0x76e18f803c83af 0xf20f0c1f90079 0x76401e41f983fe 0x21e043803c83b3))))))) (q (q (q (q (q (q (w 0xf20ffc2230079 0x7f401e4203846a 0x83e11e803c83fb 0xf2108c2430079) (w 0x82c104403d847e 0x82e105832e8413 0x10ec220809b0251 0x26e1dc843700b6)) (q (w 0x2cc04781db0d69 0x1fbc002809b0a9e 0x1ab434a81030ff2 0x16c21d84410252) (w 0x1fcc19282df086e 0x341dc83bb03da 0x361da83bb00b2 0x84202dc36301ed))) (q (q (w 0x7e42f2409b82e2 0x5ec4da40f78d56 0x88e11d81ea83db 0x26e2113c2810175) (w 0xbe2115c4ff076e 0x8e07781310046 0x8d60fc81790079 0x3211dc9cd15b9)) (q (w 0xce019820300fe 0xf1a04dc17b0135 0x2742101c4cb089e 0x1322023c5a5008e) (w 0xfec278423d83ee 0x18c4487423f89ee 0x90e37a89988483 0x91e26e82eb0459)))) (q (q (q (w 0x2d62f88b6f0169 0x12602480510261 0xbfa028c2251911 0x822087c10f03aa) (w 0xb9c03f83150532 0x6fc156852a80ff 0x35c46741d584ce 0x8262f885ef119a)) (q (w 0xde200fc557003d 0x169c02c422581b6 0xf60af803c80b3 0x57e25d857709ed) (w 0x5c00c801b0455 0x31ea115c5410a62 0x64006425b877a 0x170200bc0170036))) (q (q (w 0x6634b862b03b2 0x95a00dc1610671 0x6a12bc1db03fa 0x220a00dc32503b6) (w 0x94c00b41a18342 0x9ce055801684a7 0x2fa213ac5d30851 0x9d213cc6d50ece)) (q (w 0x13242658529005e 0x2f625680bc805f 0x94a020c3d30081 0xdec37a8243195e) (w 0x71c00b42438d4e 0x3c41f189f4838f 0x1a4413f42538b46 0xcb42e185c1077a))))) (q (q (q (q (w 0x9f60b985be84eb 0x133213fc7bb005d 0x24920e6c2f9039a 0x1d400680c1080e) (w 0x3b426440c18102 0x169c2fa815881db 0x5623980148507 0xa160f1862b1471)) (q (w 0x1060f280810081 0x132c6ac8529078d 0xf1c265428785b6 0x9e613c82e28513) (w 0x220a111c1c50445 0x11ac00b428b81be 0x33fc13980d08527 0x127c00b40d18322))) (q (q (w 0x5fc67f80d104e7 0x4e40b6821a82ff 0x86e1ed801682db 0x27c214aca8d0da5) (w 0x15f432441f583ea 0x64424f80ab04be 0x1ab403f87f28157 0x162411c8b9084bf)) (q (w 0x6fc1a942998ab2 0x5a0dfc2f705f2 0x197c17c429d8a9a 0x6440bf42a985ee) (w 0x9de346827682ff 0x566314899102b1 0x7e407b869115b9 0x9941728314856f)))) (q (q (q (w 0x187c05c42b9939a 0x5a15dc5a70be6 0x6e630f81b90b5a 0xb0e11880850019) (w 0xa4a162c5f90611 0x78415c42939252 0x662d783110032 0xe2a0d2c1a51235)) (q (w 0x7b202dc2f300b6 0x5ec356816d0326 0xf6043803c82db 0xf4421e83e7028d) (w 0x5a028c051010e 0x9540654147977a 0x13fc38080930dee 0xb5c4b98a428127))) (q (q (w 0x69414b82648197 0x64c09c8724834b 0x273400c4139942a 0x7b666a843a83c3) (w 0xc214bc18712ad 0x19c38a42c783f2 0xe3468c88d28597 0x4361bb810c859f)) (q (w 0x32168c1fd0621 0x221203dc08700f6 0x6dc449408781be 0x175c02985d881bf) (w 0xb5e12188e280a7 0xcc07c8691157d 0x5c40bd809b041e 0xb1a019c1f902f2)))))) (q (q (q (q (q (w 0x69c0de823502aa 0x1a5c15d409b962e 0x53e0a788ce81f3 0x463f38bb10021) (w 0x22420bdc16d1115 0x90c46a420f84f2 0x44c1ad8582846b 0xaee1a785c684f3)) (q (w 0x22ba163c037002d 0x2405442e38486 0x3ee07d812e85d3 0x22d2043c0871181) (w 0x28446a42ed8516 0x12f403d40a18486 0x12b42b784ed083e 0xfb40bc86a909fe))) (q (q (w 0x4d407d813a85df 0x2a445a413b825e 0xbe612188dc85e7 0x2212181c0211115) (w 0xc0c4ac83098042 0xaf402a805a861b 0xc3444181710e06 0x2d44066405b8606)) (q (w 0x3b435983350a52 0x228458b89f103ea 0x4d407d8b29004a 0x1322066c0f3025e) (w 0x27c41c782f704f6 0x7e44d241f581e6 0x1acc15486e10c5e 0x3cc06681f505b2)))) (q (q (q (w 0x106c5d38732819b 0x14a41a983bd0f06 0xb6c07682f70996 0x3ec02f8025162e) (w 0x7d6079812f026a 0x15dc13dc08b02fd 0x840fc88051296 0xfb40bc81f5030e)) (q (w 0xfb406682510612 0xc0c02d81790612 0xbbc019888680b7 0xce02d80870606) (w 0xaf41f6815f0435 0x1d9c10786a902e2 0xce01982d702d6 0x210c4b48ba70f59))) (q (q (w 0x16c1ad859880b7 0xb6c07682f70a52 0x940bf8b171026 0x4bc59480fb00be) (w 0x22e4079828f026a 0x624116816713fa 0x19ec02a82f0819b 0x3dc14f82d30d12)) (q (w 0x57e1f6817903f2 0xb1420d883d09ed 0x3b42658525077a 0x3ec02f8025162e) (w 0x57c0798135025e 0x57e35683ed02f2 0x2d2c006868901a5 0x5e40aa8627007a))))) (q (q (q (q (w 0x5e44d0803103f2 0x9404d403183f2 0x4d409780fb00be 0x57c01888b301e6) (w 0xc60c480cd02f2 0x1a44317854f0b91 0x7e407b82d31296 0xf61f686a902f2)) (q (w 0x26e17885390539 0x1c045e2803f038d 0x23040fc86ab095a 0xc40a78179007a) (w 0x19ec04d40318066 0x3dc14f82d30d12 0xb5c0bc83ed03f2 0xf612188ca8067))) (q (q (w 0xc601580310066 0x225c0db89591125 0x7b400b40339146 0x333427d805105ba) (w 0x9fc0d3405193fa 0x1140128b1705b6 0x26e0798319026a 0x220a018c0330061)) (q (w 0x62404d40338042 0xd401f80168137 0x9ea01ac8cd0982 0x55605280cd93fa) (w 0xc20afca251195 0x2cec45c4031848e 0x53a0b5c0e701e6 0x8dc0bd8351049e)))) (q (q (q (w 0x614054417b82d6 0x3dc348823a82ff 0xfb40bc826703f2 0x6920bcc03102f6) (w 0x26840068091022e 0x6f406440918322 0x1dc17d83bd1186 0x24445980f30996)) (q (w 0x3464406808b0682 0xbac184835104ce 0xc60bc822d0062 0x11409182870479) (w 0x4d445c87170f2e 0x59c131865b025e 0x5ac181814f0312 0x137401580311146))) (q (q (w 0x24602781508117 0x1cea064c4a504e5 0x30600b8c030182 0x15343168a4108d1) (w 0x1e9c06480970182 0x1d5440289fd16d2 0x84105888301e6 0x840168886812f)) (q (w 0x14b2016c959012e 0x1644225858f0512 0x160c33a86b10db6 0x69c6ac821302ae) (w 0x4d402280bb05b6 0x1e5c11c865b025e 0x25e0c482630f8a 0xa634b80290371)))))))) (q (q (q (q (q (q (q (w 0x13c014812d116d 0x3a405d80650266 0xac0c4809701e6 0xb44ac80df09ba) (w 0x8a2027c08b0062 0x32c292854f058a 0x17e401a8d590992 0x215c17983ed01f2)) (q (w 0x2ea01ac9590d5a 0xacc0d681330122 0x3a4179806d030a 0x37c027803501e6) (w 0xb41bf820b12b2 0x137401580310116 0x90c0108890805b 0x17c5208b9a806b))) (q (q (w 0x3cc42b8189026a 0x90c16b8959117e 0x2a2c1518ada809f 0x206402788d509fe) (w 0x256445f80f310ae 0xb416b83ed006a 0x2222016c2430062 0xbac18440358042)) (q (w 0xf92027c02d045a 0x341e887a70582 0x22cc021854b1342 0x39c07980e90e2a) (w 0x62404b82630cb6 0x22e44b88c7045a 0x3442b83411019 0x151428286990442)))) (q (q (q (w 0x1a3c1b640918492 0x2440738cb902ca 0x5a048c6ab0a0a 0x22c401b803f0ad2) (w 0x215c40684af0356 0x151404888b301e6 0xdfc105808b1182 0x8b41758031009e)) (q (w 0xbac0af4031805a 0xb6016822d0062 0x155c0c48c7d044d 0xde010887e8063) (w 0x2d5a01fc021041d 0x1a5c30f80b90d12 0x94a027c0f3006a 0x2e443bb87590f3a))) (q (q (w 0x2ca45ef84c90a52 0x342045c5a30056 0x334402409193fa 0x22c0274097830e) (w 0x267405c408b81e6 0x242c34b861f039a 0x11404585eb036a 0x25c18c8135004a)) (q (w 0xcc04e80f30042 0xb402880df0b96 0x22c0b6820e8117 0x25e06d88c28117) (w 0xca045c08b0611 0x22e04580050012 0x356408982d91741 0x2eac05a8ce30eaa))))) (q (q (q (q (w 0x69c23f845103d6 0x71411985a31796 0x17bc06d80351926 0xb4045802b0986) (w 0xfe004803f0012 0x13e02785ff0069 0xbec1df82d90231 0x7141198d591102)) (q (w 0x17bc01980f3009e 0xce016808b007e 0x94a01fc0950055 0xb6c21485a317be) (w 0x1d4c09d812300ce 0x1c8c38b87a10e8e 0x4d407d87630ebe 0x62415d8301025e))) (q (q (w 0x19e42182ce809f 0x9545b184bd02d1 0x9f4080884f002e 0x10c14b8bd30b42) (w 0x9e40c480670e2a 0x22dc4828697013a 0x202c033871501e2 0x3bc07489fd04f6)) (q (w 0x62413c804f01e6 0xfc0b380df09ba 0x5a2045c02d0066 0x73c347801704aa) (w 0x15f400b40bb909e 0x1a4c13e8101047e 0x7840ff823b0d22 0x1ab44fe80bb03b2)))) (q (q (q (w 0x26c45b89050d2e 0x37c04585e90bd6 0xb401984dd02ce 0x69c106802e8117) (w 0x26c58b804f05b6 0xc6409a8025008a 0xb8c02888bf01e6 0x1374121803f0116)) (q (w 0xbe0198189005a 0x1c7c099806700e1 0x3c40588b170e2a 0x3bc07480db1186) (w 0x225c0c48279009e 0x17ac04b40718012 0x13a038c00900e2 0x19a027c8b301e6))) (q (q (w 0x107c075805f04c2 0x27e41ee809d04f6 0x1644138848f0a1e 0x155c00f806b18fa) (w 0x62413c804f000a 0x22ca00fc07101be 0x9c2027c0df0136 0x142ab806b0296)) (q (w 0x37c286801f009e 0xcc0c4858500e2 0x7e01f802f005a 0x232a027c095118d) (w 0x17e0048699108a 0x17c038c24301c1 0x7e017801f00bf 0xbe2f781a701e9)))))) (q (q (q (q (q (w 0x1f440882590071 0xd5c18a85af05ca 0x215c09a82130722 0x1ab40e281bd0312) (w 0x17fc4fe80ba8073 0x59c01c80f3116e 0x82c01781bd038a 0xb401f818906fe)) (q (w 0x37a01cc01f0066 0x22ca01cc03902ce 0x81406d86e704b6 0xc401781bd038a) (w 0x225a017c03f0312 0xb401c802f0096 0x97a017c01f0066 0x12d427d80c501ba))) (q (q (w 0xa4c1d740318d32 0x132c294852705f2 0xb6c07689fd1ab2 0x215c07d8b171032) (w 0xc445f80f30632 0x172c26e8243015e 0xb8c02f81890cb6 0xdfc00f820b005e)) (q (w 0x28aa00fc02d0066 0xbe66684fb0166 0x3cc48581e7146d 0x6c463a88868063) (w 0x2b2c65340338042 0x1a5c30f80b90d12 0x17a42f580350362 0x80c11e403581e6)))) (q (q (q (w 0x3cc018874b0f2e 0x185c06786e48063 0x1acc54c824108e6 0x19d40e58817084a) (w 0x3b417b84cb0d8a 0x168c07982db034e 0x3ec0128031162e 0xe6079812f026a)) (q (w 0x3cc02480471095 0xce0c18032808f 0xbb426e80350072 0xd626e802b005e) (w 0x21c00280090515 0x6dc176403984da 0xbe01c802f006a 0x6fc39481c30529))) (q (q (w 0x1e643c987850f82 0x3b4265844f078e 0x3cc485803f162e 0x3cc09780fb0cb6) (w 0xbc0b382ed0066 0x4aa019c03909ba 0x17bc31981f1019e 0xbec16c81fa806b)) (q (w 0xfc01981c51ab2 0xe40b382ed01e6 0xdc01785ef006a 0xbc050820e805f) (w 0xf8a017c03909ba 0xce02989f50c62 0x409180230ce6 0x1d8c3d087170006))))) (q (q (q (q (w 0xac15d875b0ea2 0x2f4c0ef85da8003 0xb6c38a80038092 0x1d1400084290ce6) (w 0xaec01587630e26 0x2c5c6a581308003 0x19cc16d81c90006 0xd440c282f705f6)) (q (w 0xca000c0010602 0x1d6c3a887630f42 0x7c03083748007 0x157c3cf87cc8047) (w 0x1ac42eb847303ba 0xd6c37086e50cde 0x1dc00140338c66 0x42d180470007))) (q (q (w 0x8c0798001851e 0xbc26e802b0066 0x932011c02d003e 0xa01bc50502e6) (w 0x1ffa001c5a30576 0x1d443ce815d05aa 0x39c0588cb913b6 0x10c01b88c30006)) (q (w 0xb74124807b001a 0x13c45985450a0a 0xb2a001c02f04da 0x4bc09a80fb023a) (w 0x1c5408f8956806f 0x19c01b80ef01d2 0xc00480a902fe 0xe136804f005e)))) (q (q (q (w 0xcc1c8800902fd 0xbc001811306b6 0xcc000400384da 0x13c001800501e6) (w 0xb400f802f0046 0xe11288b48003 0x24c011c19b1229 0xc3808127116e)) (q (w 0x17ac2f4801f0b96 0xc2001c02d0002 0x4bc09a8025008a 0x12b4550402581e6) (w 0x60c0aa84ff0e02 0x7c0178003004a 0xe01680010bd6 0x81438080230855))) (q (q (w 0x42f5800304da 0x224a000c02d003e 0x6dc44d8897024e 0x1fc00640038096) (w 0x12d435680dd018a 0x172c45a84fb0d32 0x2ac00b402380c2 0x8041de80568063)) (q (w 0xc42a689290132 0xafa018c80f13fa 0x23f411581e912c6 0x215c01884dd0e02) (w 0x172c017802301e6 0x11c0d387148063 0xce0e285a313f6 0xa3c46487630062))))))) (q (q (q (q (q (q (w 0xd4001802301e6 0x8e01785ef007e 0x81413682e90281 0x87456783908063) (w 0xc403681850566 0xc601785ef0046 0x11440f580270169 0x8cc5e581a708fe)) (q (w 0xc0178031038a 0x812013c5ef006a 0x1d8c019826d0282 0x14079828f1192) (w 0xd401f8023004e 0xdfc00085ef0416 0xb400f8003005e 0x235409388be8003))) (q (q (w 0x247446540238486 0x9b4004869906d2 0x2f2011c02300e2 0x18e2013c5450306) (w 0x8f43e287ed0e52 0x8343b1876500a6 0xc042f585a3008e 0x38446a8027004a)) (q (w 0x2bc00184c30486 0x8c07982bb000a 0x5d440c4003805e 0x38442b88d50a8a) (w 0x130c07980030486 0x7c01780010046 0x22a436f4001805a 0xa22001c63303e2)))) (q (q (q (w 0x90c45f401f8a52 0x961f682b68047 0x14c5ef86dd08a5 0x394416814d0b46) (w 0x9e41788310eca 0x7440ff8d1705e9 0x9c2d580bb0032 0xd643898745004a)) (q (w 0xaac1c686ad06ae 0x29415083930562 0x27f4413827b0ffa 0x90c41a883100a2) (w 0x20a4030882b013a 0x189c08240198002 0x5c1d382bd06c6 0xf6c4fe81930272))) (q (q (w 0x5c404e88290486 0x400c88210e06 0x19ec6ab82f08033 0x3dc21c82d30d12) (w 0x9604e83ed03f2 0x2f7c3b2871d12d1 0x20b40a685a3041a 0x20bc413883101ca)) (q (w 0x15f46ab40278002 0x1a4c13b81010496 0x7840ff8add0d22 0x187c05d81d9139a) (w 0x1ab401280270d2e 0x20d459489fd013a 0x402888270486 0x641a8834f014a))))) (q (q (q (q (w 0x18441589fd04f6 0x208200cc0011052 0x6600080190042 0x1a5c6ab8159002d) (w 0x209c0048018804b 0x6600c8001000a 0x9a400080611055 0xa6406540278002)) (q (w 0x20c40728d590992 0xb600c80270002 0x1a3c16283ab1aad 0x355c04f8016805f) (w 0x1e9c017816909ee 0x5e4fe86ad07da 0x2e9c5c980030e25 0xefc30e87d90fbe))) (q (q (w 0x5c41782331092 0x82c0ea802d01ce 0x39435680211042 0x20d42f881c51062) (w 0x9c0b388270486 0x20a441680010032 0x2ac01240038002 0x86200bc9fd0bfe)) (q (w 0x1ff4159839b159e 0xa441785ef002e 0x82c4fe80bb037a 0xc2ff80211042) (w 0x44148019004e 0x9b2000c0010146 0xb240a34003828a 0xffc10840198a06)))) (q (q (q (w 0x7f404e8311033e 0x201c09f80fd0206 0x40eb818f011a 0x9e69388b4804b) (w 0x46a014c35100b5 0x63c04282310c0e 0x154368402d8002 0xef42518418805f)) (q (w 0x67433e802f0996 0x25c403c80dd027a 0xb2407e810904ba 0x39c00086ad0032) (w 0x660008503005a 0x2016c30b0001 0x22ca001c0190006 0xa2017c019005a))) (q (q (w 0x2ca4122834f1812 0x494072818b0222 0x64000826d004a 0x5f40b1873a8053) (w 0x5bc09489cd0f22 0x24a4044810d0b5a 0x187c34b82430032 0x3ac018c001031e)) (q (w 0x130c03888c70052 0x273447040338032 0x224086816f04ca 0x63c01ac0010032) (w 0x6640d0802901d6 0x41218071118e 0xa600c802f0986 0xa601485850005)))))) (q (q (q (q (q (w 0x173c05b402f8012 0x1ac44fc863707c2 0x1c5c3f68d2b054a 0x1ac131823904e2) (w 0xc4075818b048a 0x22fc13680250aae 0x49407288bb0486 0x1c01780190002)) (q (w 0xf1411940318052 0x1a4031874f0f2e 0x281412282630896 0x3ac159818b043e) (w 0x155c5c98351006a 0x90c45f826d031e 0x714000802f1176 0xa40038019004a))) (q (q (w 0x88c22489f2806b 0x155c01280351132 0x90c45f801904da 0x22dc0148007005e) (w 0xa4003802f0062 0x161401380008063 0xc40148007005e 0x40cc81a0804f)) (q (w 0x601780270032 0x8415a80331165 0x9e00c802d0b0a 0xb9c35c80d50da1) (w 0x6ec1d58b630252 0x17c4002890500b2 0x1aac01682830d2e 0x6411685a701a6)))) (q (q (q (w 0x42f480250bde 0xa401380028053 0x42f8802d040e 0x20a2000c0250032) (w 0x9d2001c00102a6 0x66000832d14e6 0x9630f884f0d12 0x42c0c783470585)) (q (w 0x29ba013c0010a06 0xa600085030216 0x32016c0010081 0xc12017c0750102) (w 0x418340318002 0xd600082fe8067 0xbf201bc00101fd 0x419440398002))) (q (q (w 0x106000832c807f 0x74a022c00105bd 0x40f140478002 0x12e00081e48093) (w 0xcea027c0010671 0x419e40538002 0x15e000833e80ab 0xd1a02cc0010685)) (q (w 0x45e0405b8002 0x18e0008b0c80bf 0xaba033c001011d 0x41af40698002) (w 0x1d6000836080e3 0xd9203bc00119b5 0x41b340798002 0x1fe000808280f7))))) (q (q (q (q (w 0x31a040c001084d 0x41be40838002 0x21e0008370810b 0x6ba044c00102b5) (w 0x4090408b8002 0x23e0008106811b 0x172049c00101ad 0x4146405d8002)) (q (w 0x4e0008012812b 0xc8204bc001045d 0x408540998002 0x27600081148137) (w 0x7204fc001026d 0x40ed401d8002 0x28e00081608143 0x43a052c00101b1))) (q (q (w 0x400d40a98002 0x2be00082568037 0xa12058c0010411 0x417040b38002) (w 0x5246c0800c8003 0x9bc03140b59312 0x13c02482b8816f 0x104027c09900f2)) (q (w 0x16b405d40b98d5a 0x6a205dc0410bfe 0x1342ee86610186 0x17fc333862f1152) (w 0xa9c159880b0962 0x2f2c11d81ef0432 0xac02281bd0092 0x22e405285ef09ba)))) (q (q (q (w 0x209c05d809301b6 0x20ec45f88b50172 0x16ac4828aaf01b6 0x5c3fe40bb81b6) (w 0x2f6052839b002f 0x5e05282b3002d 0xe4c05bc0b70431 0xd6456e81ef002e)) (q (w 0x2e441580bd06ae 0x91426e802b008a 0x5e05285ef003a 0x10400b804f105d) (w 0x11a00bc0930d5a 0xe4c10c826f14e2 0x34071899e809f 0x153c05f829b0302))) (q (q (w 0x8ec1998b9304ca 0xe403189cd008a 0x12c4e683150073 0xe3405680250092) (w 0x137401586ad008a 0x29400e80bb048a 0x7c11e40b98bfe 0x176a00fc79703ee)) (q (w 0x20205ec3b10766 0x1d7c00f874700ca 0x2942d582ad0352 0x30605d84dd0056) (w 0x194137801f11a5 0x3041c9821d0432 0x2b740f780bd0187 0x1142d5835706b2))))))))) (q (q (q (q (q (q (w 0x2f5c12284dd0056 0x2942f7801d0176 0x5205cc0170172 0x1b840a186e50cde) (w 0x203c25886670c5e 0xe4405682a70566 0x1b7a00ac5ef048a 0x18bc45485dd03e6)) (q (w 0x12c4040866700ca 0x1d7c40787a10e8e 0xa9c15682b30352 0x17fc01580a50b56) (w 0xd6456e81ef009e 0x16ac2ff801506ae 0x91426e802b008a 0x17bc00e80bb17ae))) (q (q (w 0x5c05c861f014a 0x18bc02680c0802b 0x12c411d866703de 0x9415388130092) (w 0x91402285830736 0x7405280bb17ae 0x17fc30f80931146 0x2b740f780c2809f)) (q (w 0x16ac027835706b2 0x91426e802b008a 0x7405280bb17ae 0x22a027c0931146) (w 0x854024804b0072 0x160c1c68025055a 0x91426e802b0082 0x17fc052801d0176)))) (q (q (q (w 0xb402d800c804b 0x4d400f80e70086 0xacc10a81a91026 0x2f5c26e802b0b56) (w 0x228c00e80bb014a 0xac031402d8126 0x29a01cc35909ba 0x1b440980ab1252)) (q (w 0xe4137821713fa 0x2b740f7802d0726 0x13c012835706b2 0x29400e8245008a) (w 0x5c00a8093119e 0x2fc5518264802b 0x5e022805b001a 0x242012c24300f5))) (q (q (w 0xb6258805b005e 0x90c15382b31032 0x7c3a5402f814a 0x864032826f008e) (w 0xd5c56e81ef043a 0x16ac01785830726 0xb5c2f782e3008a 0x29405d809317ae)) (q (w 0x5411a8025003a 0x26c029401580c2 0xca012c0410132 0x2f2a017c04b013a) (w 0x1d8c3a3801f00ee 0x199c317804d0ebe 0xab4159880d0962 0x9142f785ab054e))))) (q (q (q (q (w 0x225c01585ff17ae 0x2940018093118a 0x7406d88b3007a 0x1bc406401f802a) (w 0x87c2c7806d0a9e 0x1b4404281bd0a4a 0x10434086830032 0x22cc30f801f0bfe)) (q (w 0x24c46285ef01b6 0x5400e80a50006 0xc6c0f780b68033 0xf40158245008a) (w 0x23142f78393066a 0x7c1c883570126 0x36c30f81410522 0x6400a80a5003a))) (q (q (w 0x36c00a81410522 0x36c03f88268033 0x3aa00fc019000a 0xa9c12c821f00da) (w 0x18bc03e8667037a 0x1b4451e86890d76 0x17fc05280db0082 0x2c2c88525091e)) (q (w 0x17bc00a801d0aae 0x29404980db1172 0x5455788b4802b 0x36c01185ab120a) (w 0x64002801f0032 0x114020802e802b 0x222c2f781a08033 0x36c26e8021003f)))) (q (q (q (w 0xbe00a80a50126 0xc04b80251041 0x5a001c015005e 0xb340594017939a) (w 0x23c0738755100a 0x2940228019002e 0x221c4428003002a 0x544428061002a)) (q (w 0x36c00f40038042 0x137400a80a50126 0x32001c0210006 0x5601f808d00d2) (w 0x20a00cc0a90019 0x2d200fc0990146 0xe6c40581970a06 0x41ab89cd003e))) (q (q (w 0xd200fc6ad0132 0x16415c80a30026 0x209c03380a1015e 0xc3568167003e) (w 0xc440fe80148027 0x284022801b139a 0x22cc185882900ce 0x4e1c080030026)) (q (w 0xc2c02880671041 0x4c4418887110a 0x9ac03140138006 0x2bc0508088802b) (w 0x2544cf8018803f 0x2bc050801f0136 0x2e4c5bb80148033 0xc541ab8391071a)))))) (q (q (q (q (q (w 0x5600e86ad008a 0xd41a280a304c9 0x2a4006803700e2 0x2b740e08b08803f) (w 0xe6c088835700c6 0x32012c0450566 0x27c00b802f80e6 0x16c01287fd0322)) (q (w 0x1494247882d0be2 0x2e4c2c785910132 0xc00e8245002a 0xe6c1ac8024802b) (w 0xba00bc01d048a 0x64404f806f0192 0x16c4fe80170ffa 0x149403f882d0be2))) (q (q (w 0x9c41640258006 0x5c5d2402f8006 0x164c01785f1153a 0x542a78559004a) (w 0x6400e8b2901ca 0x3401889cc802b 0x1ab4022805b062a 0x19c00bc0af0142)) (q (w 0x4c01580150033 0x2bc00f40138006 0x20ac03c80010132 0x68c63440158d5a) (w 0xacc40780990136 0x41ab80150722 0x600e86ad1056 0x3604380550019)))) (q (q (q (w 0xab40e08b090475 0xb200ac04504ce 0x6b41c9880f054e 0x203a00fc01d00c6) (w 0xe4415382b3005a 0x74122801f06b2 0x2c4466802b002a 0xc0098001002e)) (q (w 0x26401488208003 0x444380191042 0x1fc41440018006 0x344e682d08027) (w 0x19c006c0a10036 0xc00088c10026 0x4e00480018042 0x13842ea818d00bd))) (q (q (w 0x155c4dd8d2b102e 0xe1c38740158b46 0x34ac00a801102ee 0x1ac22582710d62) (w 0xa0463e800b048a 0x2e4c03f88270312 0x220c45d88930be2 0x13740028013040e)) (q (w 0xc000800d0aae 0x6cc00040058042 0x6541634001800a 0x1c042a280751332) (w 0x90c41a40018002 0xec02e40058002 0x2e0008835117e 0x1600580570009))))) (q (q (w 0xc006800900cd 0x3c46a4005800a 0x8d2004c001000a 0x243658001000a) (w 0x8d2002c0010046 0x4006800300ce 0x401388348013 0x17c4003803d0012)) (q (w 0x34000800511ba 0x1c01e80610006 0x1400688dd0be2 0x12180030002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h59 h60 h62 h64 h75 h78 h79 h81 h91 h94 h100 h120 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3900,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,(R u100 Z1849 100),(R u120 Z2686 120)⟩,⟨⟨(R u100 Z180 100),Z4066,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨Z489,(R Z1336 u94 94),Z2256,(R u126 (R u120 Z3304 120) 126)⟩,⟨(R u79 (R Z776 u75 75) 79),Z1608,(R u79 Z2428 79),Z3602⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3925,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1016,(R u100 Z1870 100),(R u120 Z2791 120)⟩,⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R u100 Z2048 100),(R u121 Z2982 121)⟩,⟨(R (R Z533 u15 15) u27 27),(R u91 Z1423 91),(R u101 Z2320 101),Z3353⟩,⟨(R u79 Z813 79),(R Z1653 u94 94),Z2488,Z3649⟩⟩,⟨⟨⟨Z87,Z3995,Z87,Z87⟩,Z1039,(R u101 Z1898 101),(R u120 Z2840 120)⟩,⟨⟨Z385,Z4124,Z385,Z385⟩,(R u120 Z1218 120),Z2112,(R u121 Z3150 121)⟩,⟨(R Z613 u75 75),(R u21 Z1464 21),(R u126 Z2369 126),Z3449⟩,⟨Z896,Z1730,Z2589,Z3745⟩⟩,⟨⟨⟨Z146,Z4027,Z146,Z146⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R u120 Z2905 120)⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z704 78),(R u91 Z1580 91),(R Z2406 u15 15),Z3522⟩,⟨Z926,Z1785,Z2641,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3905,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z985 u81 81),(R u100 Z1854 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z185 100),Z4071,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1131 21),(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨(R u78 Z496 78),(R Z1340 u94 94),(R u100 Z2264 100),Z3317⟩,⟨Z796,(R (R Z1627 u28 28) u160 160),Z2439,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3930,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1020,(R u37 Z1876 37),(R u126 Z2796 126)⟩,⟨⟨(R u79 Z334 79),Z4092,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1187,Z2052,(R u121 Z3039 121)⟩,⟨Z567,Z1431,Z2340,Z3384⟩,⟨(R u78 Z817 78),Z1657,(R Z2537 u81 81),Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1045 21),(R u37 Z1906 37),Z2851⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,Z1222,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u126 Z3205 126)⟩,⟨Z617,(R u85 Z1490 85),(R u78 Z2373 78),Z3493⟩,⟨Z900,(R u100 Z1749 100),Z2593,Z3750⟩⟩,⟨⟨⟨Z153,Z4035,Z153,Z153⟩,(R u21 Z1077 21),Z1957,(R u120 Z2909 120)⟩,⟨Z462,(R u121 Z1280 121),Z2198,Z3258⟩,⟨(R (R u78 Z721 78) u94 94),(R u91 Z1586 91),(R u79 Z2412 79),Z3546⟩,⟨(R Z931 u81 81),(R u100 Z1797 100),Z2647,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3910,(R u1 Z16 1),(R u1 Z16 1)⟩,Z995,(R u100 Z1861 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u78 Z284 78),Z4078,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1144 21),Z2020,(R u121 Z2943 121)⟩,⟨Z500,(R u91 (R Z1388 u75 75) 91),(R u37 Z2278 37),Z3322⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1024,(R u37 Z1885 37),Z2823⟩,⟨⟨(R Z349 u69 69),Z4102,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1196,(R u120 (R u100 Z2056 100) 120),(R u57 Z3117 57)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1446 u124 124),(R u126 Z2358 126),Z3415⟩,⟨Z822,(R u37 (R u1 Z1672 1) 37),Z2560,Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1050 21),(R u37 Z1911 37),(R u120 Z2889 120)⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,(R u120 Z1227 120),Z2164,(R u126 (R Z3209 u94 94) 126)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1511,Z2383,Z3500⟩,⟨Z906,(R u100 Z1753 100),Z2607,Z3757⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4040,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨Z474,Z1296,(R Z2219 u75 75),Z3262⟩,⟨(R u79 Z753 79),(R u91 (R u79 Z1591 79) 91),Z2416,Z3555⟩,⟨Z943,(R u100 Z1801 100),(R u60 Z2662 60),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1866 100),Z2753⟩,⟨⟨(R u78 Z288 78),Z4084,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1166 85),(R u120 (R u100 Z2043 100) 120),(R u126 (R u121 Z2978 121) 126)⟩,⟨(R u78 Z504 78),(R u91 (R Z1392 u75 75) 91),(R u101 Z2304 101),Z3327⟩,⟨(R u79 Z809 79),Z1640,Z2484,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1033,(R u101 Z1892 101),(R Z2830 u56 56)⟩,⟨⟨(R Z375 u136 136),Z4117,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1214,(R u121 Z2100 121),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z605,(R u21 Z1456 21),(R u126 (R u78 Z2365 78) 126),Z3428⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R Z2566 u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u120 Z2899 120)⟩,⟨⟨(R u1 Z414 1),Z4142,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1242 57),Z2168,Z3226⟩,⟨(R u78 Z654 78),Z1557,Z2390,Z3506⟩,⟨Z922,Z1758,(R (R Z2616 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4044,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z2931 121)⟩,⟨(R Z481 u14 14),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,(R u126 Z3294 126)⟩,⟨(R u79 (R Z771 u75 75) 79),(R u91 Z1597 91),(R u79 Z2424 79),Z3561⟩,⟨(R u91 Z967 91),Z1817,(R u120 (R u100 Z2679 100) 120),Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z979 91),(R u100 Z1850 100),(R u100 Z2689 100)⟩,⟨⟨Z181,Z4068,Z181,Z181⟩,(R Z1128 u94 94),(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨(R u78 Z491 78),(R Z1337 u94 94),(R u100 Z2258 100),(R u126 (R u120 Z3305 120) 126)⟩,⟨Z777,Z1609,Z2429,Z3603⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,(R u37 Z1873 37),(R u120 Z2792 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4089,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1171 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z3036 121)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1425 91),Z2325,Z3357⟩,⟨(R u78 Z814 78),(R Z1654 u94 94),(R u57 Z2490 57),Z3651⟩⟩,⟨⟨⟨Z88,Z3997,Z88,Z88⟩,Z1040,(R u101 Z1901 101),(R u120 Z2841 120)⟩,⟨⟨Z391,Z4125,Z391,Z391⟩,Z1219,Z2117,(R u126 Z3186 126)⟩,⟨(R Z614 u75 75),(R Z1470 u157 157),(R u78 Z2370 78),Z3475⟩,⟨Z897,Z1732,Z2590,Z3746⟩⟩,⟨⟨⟨Z147,Z4028,Z147,Z147⟩,(R u85 Z1073 85),(R u101 Z1938 101),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z706 78),(R u79 Z1582 79),(R Z2408 u15 15),Z3524⟩,⟨Z927,(R Z1787 u36 36),Z2642,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3907,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,(R u100 Z1855 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z186 100),Z4072,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨(R u78 Z497 78),(R u91 Z1369 91),(R u100 Z2267 100),Z3318⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R u37 Z1879 37),(R u126 Z2797 126)⟩,⟨⟨(R u79 Z335 79),Z4093,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1190,(R u120 Z2053 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z570,Z1432,(R (R Z2353 u14 14) u62 62),Z3390⟩,⟨(R u78 Z818 78),(R Z1658 u94 94),Z2541,Z3666⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1046 21),(R u37 Z1907 37),Z2858⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,(R u120 Z1223 120),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u126 (R Z3206 u94 94) 126)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u85 Z1493 85),(R u126 (R u78 Z2374 78) 126),Z3495⟩,⟨Z901,(R u100 Z1750 100),Z2594,Z3752⟩⟩,⟨⟨⟨Z155,Z4036,Z155,Z155⟩,(R u21 Z1078 21),Z1958,(R u120 Z2910 120)⟩,⟨Z463,Z1288,Z2201,Z3259⟩,⟨(R (R u78 Z722 78) u94 94),(R u79 Z1587 79),Z2413,Z3550⟩,⟨(R Z932 u81 81),(R u100 Z1798 100),(R u60 Z2649 60),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,(R u100 Z1862 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z285,Z4081,Z285,Z285⟩,(R u85 Z1156 85),Z2026,(R u121 Z2944 121)⟩,⟨Z501,(R u91 Z1389 91),(R u37 Z2284 37),Z3323⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3935,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1026,(R u37 (R Z1888 u5 5) 37),Z2824⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,Z1199,(R u120 Z2057 120),(R u57 Z3118 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1447,(R u78 Z2359 78),Z3422⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4019,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1052 21),(R u37 Z1912 37),(R u120 Z2893 120)⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,(R u120 Z1228 120),Z2165,(R u126 (R Z3210 u94 94) 126)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1524 u14 14) u62 62),Z2385,Z3501⟩,⟨Z908,(R u100 Z1754 100),Z2610,Z3765⟩⟩,⟨⟨⟨Z173,Z4041,Z173,Z173⟩,(R u21 Z1084 21),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨Z475,Z1305,(R Z2220 u75 75),Z3263⟩,⟨(R u79 Z754 79),(R u91 Z1592 91),(R u79 Z2417 79),Z3557⟩,⟨Z946,Z1808,(R u120 Z2674 120),Z3867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1867 100),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R u78 Z290 78),Z4085,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1167 85),(R u100 Z2044 100),(R u126 (R u121 Z2979 121) 126)⟩,⟨Z505,(R u91 (R Z1393 u75 75) 91),(R u101 Z2310 101),Z3328⟩,⟨(R u79 Z810 79),Z1642,Z2485,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3987,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1036,(R u101 Z1894 101),(R u120 Z2837 120)⟩,⟨⟨(R Z377 u136 136),Z4118,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z607,(R u21 Z1458 21),Z2366,Z3430⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R u120 Z2902 120)⟩,⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1245 57),Z2169,Z3227⟩,⟨(R u79 Z656 79),Z1562,Z2394,Z3517⟩,⟨Z923,Z1763,(R (R Z2618 u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4045,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u121 Z2932 121)⟩,⟨(R Z484 u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2251 100),(R u120 Z3298 120)⟩,⟨(R u79 (R Z772 u75 75) 79),(R u91 (R u79 Z1598 79) 91),Z2425,Z3598⟩,⟨Z969,(R u100 Z1846 100),(R u120 Z2680 120),Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3903,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z980 91),(R u100 Z1852 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u100 Z182 100),Z4069,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1129,(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨(R u78 Z492 78),Z1338,(R u100 Z2260 100),(R u126 Z3306 126)⟩,⟨Z794,Z1614,Z2435,Z3604⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R u37 Z1874 37),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u79 Z331 79),Z4090,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1180,(R u100 Z2050 100),(R u121 Z3037 121)⟩,⟨Z565,(R u91 Z1426 91),Z2329,Z3359⟩,⟨(R u78 Z815 78),(R Z1655 u94 94),Z2511,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1041,(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120)⟩,⟨⟨Z392,Z4126,Z392,Z392⟩,Z1220,Z2135,(R u126 Z3196 126)⟩,⟨(R Z615 u75 75),(R u85 Z1487 85),(R u126 (R u78 Z2371 78) 126),Z3488⟩,⟨Z898,(R Z1734 u36 36),Z2591,Z3747⟩⟩,⟨⟨⟨Z149,Z4029,Z149,Z149⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1939 101),(R u120 Z2907 120)⟩,⟨⟨(R Z455 u75 75),Z4160,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z718 78) u94 94),Z1583,Z2409,Z3525⟩,⟨Z929,(R Z1788 u36 36),Z2644,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3908,(R u1 Z11 1),(R u1 Z11 1)⟩,Z990,(R u100 Z1857 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u100 Z187 100),Z4073,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1140 21),Z2009,(R u121 Z2941 121)⟩,⟨(R u78 Z498 78),(R u91 Z1372 91),(R Z2272 u124 124),Z3319⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u37 Z1880 37),(R u126 Z2799 126)⟩,⟨⟨(R u79 Z344 79),Z4094,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1193,(R u120 (R u100 Z2054 100) 120),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z576,Z1434,(R (R Z2354 u14 14) u62 62),Z3412⟩,⟨(R u78 Z819 78),Z1659,Z2551,Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1048 21),(R u37 Z1908 37),(R u120 Z2887 120)⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,(R u120 Z1224 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 (R Z3207 u94 94) 126)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1496 u94 94),(R u126 (R u78 Z2375 78) 126),Z3496⟩,⟨Z903,(R u100 Z1751 100),Z2600,Z3753⟩⟩,⟨⟨⟨Z158,Z4037,Z158,Z158⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u120 Z2911 120)⟩,⟨Z469,Z1293,Z2217,Z3260⟩,⟨(R (R u78 Z723 78) u94 94),Z1588,Z2414,Z3551⟩,⟨(R Z934 u81 81),(R u100 Z1799 100),Z2651,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3912,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1008,(R u100 Z1864 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z286,Z4082,Z286,Z286⟩,(R u85 Z1157 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2945 121)⟩,⟨(R u78 Z502 78),(R u91 (R Z1390 u75 75) 91),(R u37 Z2290 37),Z3325⟩,⟨(R u79 (R u78 Z807 78) 79),Z1637,Z2482,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1029,(R u101 Z1889 101),Z2826⟩,⟨⟨Z372,Z4115,Z372,Z372⟩,(R Z1206 u56 56),(R u121 Z2093 121),(R Z3129 u62 62)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1449 21),(R u126 Z2361 126),Z3424⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1053 21),(R u37 Z1913 37),(R u120 Z2894 120)⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,Z1229,Z2166,Z3211⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1525 u14 14) u62 62),Z2387,Z3503⟩,⟨Z920,Z1755,Z2613,Z3773⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4042,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z479,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2221 u75 75),(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u79 Z759 79),(R u79 Z1595 79),(R u79 Z2418 79),Z3559⟩,⟨(R Z957 u27 27),Z1809,(R u100 Z2676 100),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3922,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1868 100),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u78 Z291 78),Z4086,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1168 85),(R u120 Z2045 120),(R u121 Z2980 121)⟩,⟨Z516,(R u91 Z1421 91),(R u101 Z2313 101),Z3351⟩,⟨(R u79 Z811 79),Z1650,Z2486,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1037,(R u101 Z1895 101),(R u120 Z2838 120)⟩,⟨⟨(R Z378 u136 136),Z4119,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1216,(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨Z611,(R u21 Z1461 21),(R u126 Z2367 126),Z3443⟩,⟨Z883,Z1712,Z2586,Z3742⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4025,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u120 Z2903 120)⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4147,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,(R Z1256 u27 27),Z2170,Z3231⟩,⟨(R u79 Z660 79),(R (R Z1574 u15 15) u27 27),Z2399,Z3519⟩,⟨Z924,Z1765,(R (R Z2619 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R u121 Z2933 121)⟩,⟨(R u78 Z486 78),Z1328,Z2253,(R u120 Z3299 120)⟩,⟨(R u79 (R Z773 u75 75) 79),(R u79 Z1599 79),(R u79 Z2426 79),Z3599⟩,⟨(R u91 Z970 91),(R u100 Z1847 100),(R u100 Z2683 100),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3904,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z982 91),(R u100 Z1853 100),Z2700⟩,⟨⟨(R u100 Z183 100),Z4070,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨Z495,(R Z1339 u94 94),Z2262,(R u120 Z3310 120)⟩,⟨Z795,Z1620,Z2437,Z3608⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3929,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1019,(R u37 Z1875 37),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z332,Z4091,Z332,Z332⟩,Z1182,(R u120 Z2051 120),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z566,(R u91 Z1428 91),Z2330,Z3372⟩,⟨(R u78 Z816 78),(R Z1656 u94 94),(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4001,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),Z1905,Z2850⟩,⟨⟨Z396,Z4127,Z396,Z396⟩,(R u120 Z1221 120),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u126 Z3198 126)⟩,⟨(R Z616 u75 75),(R u85 Z1488 85),(R u126 Z2372 126),Z3491⟩,⟨Z899,(R Z1735 u36 36),Z2592,Z3749⟩⟩,⟨⟨⟨Z152,Z4033,Z152,Z152⟩,Z1076,(R u101 Z1941 101),(R u120 Z2908 120)⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R u78 Z720 78) u94 94),(R u91 (R u79 Z1585 79) 91),Z2411,Z3545⟩,⟨(R Z930 u81 81),(R u100 Z1796 100),Z2645,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3909,(R u1 Z15 1),(R u1 Z15 1)⟩,Z992,(R u100 Z1859 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4074,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1142 21),Z2011,(R u121 Z2942 121)⟩,⟨Z499,(R u91 Z1385 91),Z2276,Z3321⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1630 u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3933,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u37 Z1882 37),Z2806⟩,⟨⟨(R u79 Z346 79),Z4101,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1194,(R u100 Z2055 100),Z3105⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1437,Z2356,Z3413⟩,⟨Z821,(R u37 (R u1 Z1666 1) 37),Z2557,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4015,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1049 21),(R u37 Z1910 37),(R u120 Z2888 120)⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R u120 Z1226 120),Z2158,(R u126 (R Z3208 u94 94) 126)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1501,Z2382,Z3498⟩,⟨Z904,(R u100 Z1752 100),Z2606,Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4039,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u57 Z2923 57)⟩,⟨Z473,Z1294,(R Z2218 u75 75),Z3261⟩,⟨(R u79 Z752 79),(R u79 Z1589 79),(R u79 Z2415 79),Z3553⟩,⟨Z936,(R u100 Z1800 100),(R u60 Z2656 60),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3913,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1865 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u78 Z287 78),Z4083,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1159 85),(R u100 Z2042 100),(R u126 (R u121 Z2977 121) 126)⟩,⟨(R u78 Z503 78),(R u91 (R Z1391 u75 75) 91),(R (R Z2299 u41 41) u173 173),Z3326⟩,⟨(R u79 Z808 79),Z1639,Z2483,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3981,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1030,(R u101 Z1890 101),(R Z2829 u56 56)⟩,⟨⟨(R Z374 u136 136),Z4116,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1213,(R u121 Z2096 121),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z603,(R u21 Z1452 21),(R u78 Z2362 78),Z3427⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3692⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1057 21),(R u37 Z1914 37),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z408 1),Z4141,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,Z2167,Z3225⟩,⟨(R u78 Z651 78),Z1553,Z2388,Z3505⟩,⟨Z921,Z1757,(R (R Z2615 u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨Z175,Z4043,Z175,Z175⟩,(R Z1102 u150 150),(R u37 Z1972 37),(R u121 Z2930 121)⟩,⟨(R Z480 u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2222 u75 75),(R u126 Z3293 126)⟩,⟨(R u79 Z764 79),(R u91 (R u79 Z1596 79) 91),(R u79 Z2421 79),Z3560⟩,⟨(R Z962 u27 27),Z1811,Z2677,Z3870⟩⟩⟩,⟨⟨⟨⟨Z35,Z3923,Z35,Z35⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1869 100),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R u78 Z293 78),Z4087,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1169 85),(R u120 Z2047 120),(R u121 Z2981 121)⟩,⟨Z521,(R u91 Z1422 91),(R u101 Z2317 101),Z3352⟩,⟨(R u79 Z812 79),Z1651,Z2487,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,(R u101 Z1896 101),(R u120 Z2839 120)⟩,⟨⟨(R Z379 u136 136),Z4123,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨(R Z612 u75 75),(R u21 Z1462 21),(R u78 Z2368 78),Z3445⟩,⟨Z894,Z1729,Z2588,Z3743⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z702 78),(R (R Z1579 u15 15) u27 27),(R Z2404 u15 15),Z3521⟩,⟨Z925,Z1782,(R (R Z2620 u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨Z179,Z4065,Z179,Z179⟩,(R u85 Z1109 85),(R u101 Z1988 101),(R u121 Z2934 121)⟩,⟨Z488,(R Z1335 u94 94),(R u100 Z2254 100),Z3300⟩,⟨(R u79 (R Z775 u75 75) 79),Z1606,(R u79 Z2427 79),Z3601⟩,⟨(R u91 Z971 91),(R u100 Z1848 100),(R u120 (R u100 Z2685 100) 120),Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
