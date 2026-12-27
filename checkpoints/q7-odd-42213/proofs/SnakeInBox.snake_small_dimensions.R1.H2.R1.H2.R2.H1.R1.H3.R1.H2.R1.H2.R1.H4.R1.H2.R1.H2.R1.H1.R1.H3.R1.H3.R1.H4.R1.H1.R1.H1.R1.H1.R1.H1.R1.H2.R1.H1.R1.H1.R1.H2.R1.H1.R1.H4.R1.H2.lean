import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2733144 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033983072) (lf 155653) (lf 155653)) (lf 88858040197222780681601030) (lf 53331750412305) (lf 3293453)) (node (lf 92919001325703) (lf 11215841098488869093392) (lf 1679517) (lf 3178821)) (node (lf 10268876933) (lf 1116994424494424216) (lf 1892553) (lf 3441021)) (node (lf 156132597514252) (lf 56630687948871) (lf 1859795) (lf 1597603))) (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (lf 1333088032240467976) (lf 15101206729) (lf 3522841)) (node (lf 95117487743109) (lf 12550856883) (lf 123710025162959) (lf 3391821)) (node (lf 10256777027746147745798) (lf 4228341815) (lf 1007723) (lf 109960827043856)) (node (lf 999903581216882830) (lf 1477224663142154308) (lf 9372081034554964132026) (lf 16912449571))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 52232641372183) (lf 3457321)) (node (lf 13892968591) (lf 846776247694688404) (lf 193520556818512) (lf 3490145)) (node (lf 14429905047) (lf 2621502) (lf 9298226494919463764140) (lf 13087473688)) (node (lf 811043) (lf 1794243) (lf 1153061709118554334) (lf 138549740404776))) (node (node (node (lf 22541129293831) (lf 139653412798566) (lf 22541129293831) (lf 22541129293831)) (lf 4228243495) (lf 1827035) (lf 3359031)) (node (lf 15944596496403) (lf 828762948696850582) (lf 15369543845) (lf 3309933)) (node (lf 828746454143238280) (lf 55530236715013) (lf 17248936145) (lf 13087506460)) (node (lf 95119098552453) (lf 6376005711) (lf 3195139) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 53331750363153) (lf 3178773)) (node (lf 110510650499205) (lf 11879686313) (lf 1826911) (lf 3227975)) (node (lf 12147990677) (lf 16845873339) (lf 2040037) (lf 3359103)) (node (lf 12684894365) (lf 118211393167559) (lf 17181909176) (lf 14362632278))) (node (node (node (lf 4630814725) (lf 16644636744) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 1728595) (lf 3490077)) (node (lf 112711552868493) (lf 169328347856932) (lf 15101321423) (lf 3408215)) (node (lf 118207768879251) (lf 8523341871) (lf 2056427) (lf 126453501706256)) (node (lf 10805780625) (lf 13490512069) (lf 25502392442) (lf 98967321215016))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 1540282755446259734) (lf 3195179)) (node (lf 7674566190327676371080) (lf 34638307581975) (lf 17248821409) (lf 3391845)) (node (lf 13745439023113) (lf 1597507) (lf 13503516619794991923246) (lf 125354526933016)) (node (lf 1859747) (lf 5436448837) (lf 1148555359906676926) (lf 13087703092))) (node (node (node (lf 13745036271621) (lf 16913358972) (lf 13745036271621) (lf 13745036271621)) (lf 11879702695) (lf 16846151899) (lf 3506487)) (node (lf 29139004497941) (lf 101717107974297) (lf 61029808136231) (lf 3309935)) (node (lf 1270046982634954770) (lf 15369576645) (lf 2105521) (lf 125354795368476)) (node (lf 125906229502117) (lf 7449862223) (lf 3293443) (lf 125356540198966)))) (node (node (node (node (lf 1335431) (lf 2031683) (lf 1335431) (lf 1335431)) (lf 8486322024707362447522) (lf 14027448521) (lf 3211543)) (node (lf 110511187435657) (lf 3691421747) (lf 69825498701911) (lf 3457353)) (node (lf 30238247673875) (lf 103916399665309) (lf 2040009) (lf 3473791)) (node (lf 12819112087) (lf 118211393151111) (lf 8389615675) (lf 15302156388))) (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 1761491) (lf 3309861)) (node (lf 1171471) (lf 103916265447603) (lf 17114587355) (lf 3539287)) (node (lf 100615582834823) (lf 17114325179) (lf 68726792233005) (lf 139647641436176)) (node (lf 123705863938201) (lf 745549) (lf 17249050813) (lf 109962437656616))) (node (node (node (lf 11208351879) (lf 15772450916) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 122060220809366) (lf 3326251)) (node (lf 7674638256168252833928) (lf 1396149973036613654) (lf 1876069) (lf 3539301)) (node (lf 153933305790472) (lf 811075) (lf 17114718383) (lf 16644243480)) (node (lf 29139809902597) (lf 7315496973) (lf 141304358969569) (lf 125356405981236))) (node (node (node (lf 22541666230281) (lf 17047683198) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 1794205) (lf 3350935)) (node (lf 10182836931262867980292) (lf 136901614297241) (lf 1612349146650951718) (lf 3539315)) (node (lf 14698127515) (lf 15369543813) (lf 1007667) (lf 139648446742556)) (node (lf 1368103) (lf 14966972615) (lf 3416479) (lf 16644489270)))) (node (node (node (node (lf 873787397950718084) (lf 17046683715) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 123709085556937) (lf 3408153)) (node (lf 1155085) (lf 3691405331) (lf 12913288357382577635406) (lf 3195211)) (node (lf 47832447000599) (lf 1135011022429913244) (lf 1117019166727536808) (lf 92368640737296)) (node (lf 855771900466610318) (lf 8486466157489704943750) (lf 17114833147) (lf 1335403))) (node (node (node (lf 11074183301) (lf 16644751446) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 14430134419) (lf 3326247)) (node (lf 11745239183) (lf 103915996881045) (lf 17114587343) (lf 3318163)) (node (lf 14429642899) (lf 17114325167) (lf 15906676909) (lf 92369177608216)) (node (lf 1335331) (lf 1794253) (lf 1720444884832075870) (lf 126455112319016))) (node (node (node (lf 13356032135) (lf 15435915366) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 1794139) (lf 3424565)) (node (lf 10134659219) (lf 105015642841255) (lf 1603340847750594596) (lf 3457383)) (node (lf 101715094462601) (lf 1859779) (lf 1958125) (lf 92369446043676)) (node (lf 55528894275589) (lf 1941709) (lf 17249018081) (lf 16644472884))) (node (node (lf 79791760605864921497911300) (lf 3288719377) (lf 1843357) (lf 3473729)) (node (lf 12147925139) (lf 136901614182553) (lf 1071983720075411622) (lf 3219847)) (node (lf 981886983818403986) (lf 56630151028807) (lf 1666398938913718322) (lf 12080930868)) (node (lf 56628540153895) (lf 14966972559) (lf 3514795) (lf 13423370312))))) (node (node (node (node (node (lf 155655) (lf 15301640259) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 53331750395977) (lf 3293455)) (node (lf 110511187370119) (lf 11879702697) (lf 2072733) (lf 3227973)) (node (lf 12147957909) (lf 4228341787) (lf 1892521) (lf 3473789)) (node (lf 156132597465100) (lf 56630687883271) (lf 1728691) (lf 13422362659))) (node (node (node (lf 2483134469) (lf 126457259802696) (lf 2483134469) (lf 2483134469)) (lf 1333091880732508168) (lf 123709085524113) (lf 3293467)) (node (lf 112709673787525) (lf 12282388627) (lf 140202833862871) (lf 3178833)) (node (lf 10256777044238822162438) (lf 8523341883) (lf 1941739) (lf 117657408552976)) (node (lf 10805813401) (lf 1477220814650114056) (lf 2072701) (lf 16912769148))) (node (node (node (lf 1543577607) (lf 15033262176) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 1540282755446358086) (lf 3506473)) (node (lf 44533509398537) (lf 846777897163456660) (lf 193520556818512) (lf 3514795)) (node (lf 118209782145159) (lf 21475344432) (lf 1957999) (lf 109961363914776)) (node (lf 1351843) (lf 1925339) (lf 1153061709118554302) (lf 139649252048936))) (node (node (node (lf 22541666164743) (lf 2031723) (lf 22541666164743) (lf 22541666164743)) (lf 7449468967) (lf 1794259) (lf 3408183)) (node (lf 29138736029715) (lf 855785096552431766) (lf 1062975421309026468) (lf 3211631)) (node (lf 828750302635278472) (lf 11953832472922519257092) (lf 17248936113) (lf 109961632350236)) (node (lf 99517145063557) (lf 7449747535) (lf 3227907) (lf 109963377180726)))) (node (node (node (node (lf 1335429) (lf 1925187) (lf 1335429) (lf 1335429)) (lf 100617059360903) (lf 12396576851988690042896) (lf 3227925)) (node (lf 92919001325701) (lf 11879686289) (lf 53332690034775) (lf 3375433)) (node (lf 12147925125) (lf 12819325083) (lf 1876169) (lf 3383707)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 2056315) (lf 15033172003))) (node (node (node (lf 78582687194285503361908741) (lf 138551887888456) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736881380318609442) (lf 6107619411) (lf 3522845)) (node (lf 95118293049477) (lf 169328347856916) (lf 17114603743) (lf 3424599)) (node (lf 10268893319) (lf 11732696719070832541742) (lf 1941613) (lf 15771762704)) (node (lf 15100813465) (lf 13490495625) (lf 208915598884972) (lf 100066832859176))) (node (node (node (lf 10134560903) (lf 139653010145376) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 118211661586583) (lf 3244331)) (node (lf 7674638247921714299016) (lf 1396149973036711974) (lf 1153045214564843680) (lf 3424613)) (node (lf 1261021641035644936) (lf 565315) (lf 13503584176538449985582) (lf 126454038577176)) (node (lf 1351717) (lf 7315529805) (lf 141304359002361) (lf 109963242962996))) (node (node (node (lf 22541666164741) (lf 17046683755) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 14967070875) (lf 3522871)) (node (lf 29138736029701) (lf 136901614297269) (lf 1612349146651181126) (lf 3342703)) (node (lf 1270064576834265106) (lf 13490495621) (lf 1153052362329948336) (lf 126454307012636)) (node (lf 125906229436549) (lf 14027448519) (lf 3318163) (lf 126456051843126)))) (node (node (node (node (lf 1597575) (lf 2031811) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 114912858284177) (lf 3277079)) (node (lf 110512261177481) (lf 3959857203) (lf 69825498701903) (lf 3490121)) (node (lf 47830433718291) (lf 139100906021045) (lf 2039977) (lf 3506559)) (node (lf 12819112079) (lf 7896134315035445444742) (lf 8523833435) (lf 15435874339))) (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 1794259) (lf 3211559)) (node (lf 1216014783430647814) (lf 103915996995749) (lf 140202699579599) (lf 3391835)) (node (lf 118207768879239) (lf 12819292335) (lf 13429720636300764741676) (lf 85772107743256)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 1153060609606910140) (lf 117659019165736))) (node (node (node (lf 13355835527) (lf 16644866148) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 118211594469526) (lf 3178801)) (node (lf 1204243) (lf 101717107957911) (lf 55531981545509) (lf 3359079)) (node (lf 153933305774088) (lf 1614019) (lf 140203773452463) (lf 138548666662936)) (node (lf 55528894308389) (lf 12249124497688531337228) (lf 17249067233) (lf 126455917625396))) (node (node (node (lf 40133852274697) (lf 139654889193596) (lf 40133852274697) (lf 40133852274697)) (lf 8781505959783715618958) (lf 16980336797) (lf 3375425)) (node (lf 10268876947) (lf 101716973658265) (lf 15504007367) (lf 3252619)) (node (lf 12550627475) (lf 8412634141899923931268) (lf 811091) (lf 11274616867)) (node (lf 30239724216359) (lf 16040714439) (lf 3449251) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 14027432137) (lf 3424537)) (node (lf 42333143965709) (lf 12282405043) (lf 123710025195735) (lf 3244363)) (node (lf 47832446984211) (lf 1135011022429847708) (lf 893035) (lf 98965710602256)) (node (lf 999887088542466190) (lf 1646665) (lf 16980598971) (lf 1925283))) (node (node (node (lf 13221666949) (lf 138552827412566) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 14698569875) (lf 3375401)) (node (lf 13892722831) (lf 846777897163571364) (lf 1843297) (lf 3375457)) (node (lf 118209782145171) (lf 1144019321196298414) (lf 16980484301) (lf 98966247473176)) (node (lf 303139) (lf 1695939) (lf 1720444884832075838) (lf 11275165736))) (node (node (node (lf 7305658333200028598407) (lf 15772467302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 6376087635) (lf 3473717)) (node (lf 12013723795) (lf 105015642742935) (lf 1603336999258325028) (lf 3506535)) (node (lf 6789122479188201341064) (lf 1613893) (lf 2105583) (lf 98966515908636)) (node (lf 88255274378863047984037892) (lf 1679501) (lf 1157564759124410592) (lf 138550545711156))) (node (node (lf 84122371432583) (lf 3288703017) (lf 15101173917) (lf 3506497)) (node (lf 99516339658901) (lf 833265998702641304) (lf 1892581) (lf 3375485)) (node (lf 1286173) (lf 56630687899719) (lf 2056419) (lf 12214255651)) (node (lf 56627600613383) (lf 8781650092566125265038) (lf 3547567) (lf 14362001475))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 44535388905489) (lf 3457297)) (node (lf 84122371432581) (lf 11879702673) (lf 16980222109) (lf 3293509)) (node (lf 99516339626117) (lf 11585104751532957909018) (lf 16711999689) (lf 3506557)) (node (lf 88521223397525) (lf 98531217785703672605851654) (lf 137454121795762) (lf 13423108168))) (node (node (node (lf 2483200005) (lf 13422649416) (lf 2483200005) (lf 2483200005)) (lf 1333091880732491784) (lf 14027399313) (lf 3391773)) (node (lf 95118293082253) (lf 6863008549520194945170) (lf 15101321431) (lf 3211601)) (node (lf 10268893331) (lf 4228309039) (lf 1958123) (lf 123154966773776)) (node (lf 10805813393) (lf 1477224663142154248) (lf 208915598884972) (lf 17046683683))) (node (node (node (lf 4764803079) (lf 15772418144) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 1540282755446358038) (lf 3522857)) (node (lf 10035389090457605750792) (lf 1499191) (lf 23623114832) (lf 3539297)) (node (lf 7896026202252887867526) (lf 21475344432) (lf 69826438291535) (lf 117657945423896)) (node (lf 1368227) (lf 1053962173398220994) (lf 1153061709118423230) (lf 100067638165556))) (node (node (node (lf 40133852209159) (lf 2031851) (lf 40133852209159) (lf 40133852209159)) (lf 4228243471) (lf 2056411) (lf 3424567)) (node (lf 29139004465171) (lf 855784546461073558) (lf 1892455) (lf 3244399)) (node (lf 828750302635262088) (lf 11953940561512599404548) (lf 1941681) (lf 117658213859356)) (node (lf 125906229469349) (lf 6375989319) (lf 3252619) (lf 117659958689846)))) (node (node (node (node (lf 1597573) (lf 1597547) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 12396644407632502292496) (lf 3277077)) (node (lf 110511187370117) (lf 11879653521) (lf 69825498701915) (lf 3408201)) (node (lf 6641530511650192507012) (lf 16845856923) (lf 1876137) (lf 3408255)) (node (lf 12819112091) (lf 118210990497927) (lf 8523849851) (lf 15033720928))) (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 5839151123) (lf 3178789)) (node (lf 112711552835717) (lf 1387137825643986964) (lf 140202699612375) (lf 3473751)) (node (lf 12282175639) (lf 12819325111) (lf 68726792429645) (lf 16644177936)) (node (lf 15100813457) (lf 936859236700815496) (lf 25502392428) (lf 11274838056))) (node (node (node (lf 11208302727) (lf 126459138850916) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 122609976533143) (lf 3260715)) (node (lf 7674638256168252850316) (lf 1396149973036711958) (lf 6913040483) (lf 3457381)) (node (lf 153933305790484) (lf 581699) (lf 17114718439) (lf 10201423896)) (node (lf 29140078370853) (lf 5436448781) (lf 17249067261) (lf 117659824472116))) (node (node (node (lf 40133852209157) (lf 17047576702) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 1843419) (lf 3522875)) (node (lf 29139004465157) (lf 101717107875993) (lf 1612349146651181094) (lf 3482023)) (node (lf 10537361555) (lf 15369609413) (lf 1007715) (lf 16644276252)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 3326211) (lf 12214689846)))) (node (node (node (node (lf 1335443) (lf 16912449603) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 15101206735) (lf 3293463)) (node (lf 110512261243017) (lf 3557187603) (lf 69825364451415) (lf 3539273)) (node (lf 30238247673863) (lf 103915996946589) (lf 1646761) (lf 3539327)) (node (lf 14966841505) (lf 8486430125394151096454) (lf 8523833403) (lf 15436374118))) (node (node (node (lf 11074117765) (lf 14362173526) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 1728659) (lf 3227943)) (node (lf 9731956871) (lf 103916265447589) (lf 14967038159) (lf 3211615)) (node (lf 118209782161559) (lf 140200551833775) (lf 13429788191944845393964) (lf 10200834072)) (node (lf 123705863905425) (lf 1695949) (lf 2089087) (lf 123156577386536))) (node (node (node (lf 11208417415) (lf 138553766936676) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 122060220711062) (lf 3375413)) (node (lf 1543675923) (lf 105015777091735) (lf 59930162274341) (lf 3408231)) (node (lf 101715094462613) (lf 1630403) (lf 140203773255855) (lf 139648178307096)) (node (lf 55528088969221) (lf 1712333) (lf 17249050873) (lf 12080472116))) (node (node (lf 40134926016521) (lf 1450033) (lf 1843405) (lf 3408193)) (node (lf 99516339626131) (lf 136901614280873) (lf 15504007335) (lf 3449251)) (node (lf 14698111123) (lf 1630279) (lf 811059) (lf 11275624488)) (node (lf 56628003282983) (lf 13893165199) (lf 3457285) (lf 139650191573046)))) (node (node (node (node (lf 872488965) (lf 117661166649416) (lf 872488965) (lf 872488965)) (lf 10920688686960707141640) (lf 15101206733) (lf 3473689)) (node (lf 9887797121270329483268) (lf 12550840499) (lf 140202833862875) (lf 3293515)) (node (lf 47832446984199) (lf 1135011022027194524) (lf 909419) (lf 100065222246416)) (node (lf 999903581619568790) (lf 44535120453701) (lf 17114816731) (lf 2031651))) (node (node (node (lf 13221798021) (lf 139652339056726) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 14094467220) (lf 3408169)) (node (lf 11745222791) (lf 846777897163571348) (lf 193520556818512) (lf 3408225)) (node (lf 12282159239) (lf 21475344432) (lf 16980484269) (lf 100065759117336)) (node (lf 319523) (lf 1794255) (lf 1720444884831944766) (lf 15771959336))) (node (node (node (lf 1122313) (lf 16644882534) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 6376087579) (lf 3506485)) (node (lf 7748434236364146507923) (lf 855785096552530086) (lf 1603340847750348836) (lf 3539303)) (node (lf 720660063086346376) (lf 55530505183301) (lf 1958097) (lf 100066027552796)) (node (lf 88255274414894044026257412) (lf 1695823) (lf 3162371) (lf 139650057355316))) (node (node (lf 92918464454791) (lf 3288702993) (lf 16980385949) (lf 3522881)) (node (lf 10537345173) (lf 1116994424628740264) (lf 16711999717) (lf 3391869)) (node (lf 1279038238836817932) (lf 47833655336967) (lf 2056403) (lf 12215148598)) (node (lf 56628540203047) (lf 1712209) (lf 3383707) (lf 14362894422))))) (node (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 53331750395921) (lf 3522833)) (node (lf 92918464454789) (lf 97318390276241) (lf 1135030266031079580) (lf 3342661)) (node (lf 10537312389) (lf 12819341499) (lf 16711999657) (lf 3539325)) (node (lf 12684861595) (lf 98531217821735768159698950) (lf 17249018041) (lf 14362001443))) (node (node (node (lf 4630683653) (lf 15772221512) (lf 4630683653) (lf 4630683653)) (lf 6789194545579406164104) (lf 15101206673) (lf 3440925)) (node (lf 112710479126669) (lf 1482805) (lf 140202833862863) (lf 3359063)) (node (lf 100615582834835) (lf 8523341879) (lf 1925347) (lf 125353990062096)) (node (lf 15100813469) (lf 1477224663142137864) (lf 208915598884972) (lf 17046986878))) (node (node (node (lf 2617434119) (lf 16644833376) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 1540278906820018198) (lf 3162411)) (node (lf 6493974569610265067656) (lf 30239992635415) (lf 15101321377) (lf 3375461)) (node (lf 1253401) (lf 2621488) (lf 69826438291503) (lf 123155503644696)) (node (lf 1466531) (lf 1679437) (lf 1153061708313116862) (lf 12080144436))) (node (node (node (lf 40134925950983) (lf 16912449643) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 1794203) (lf 3473719)) (node (lf 15944596496389) (lf 101717107974313) (lf 61029808365607) (lf 3285391)) (node (lf 1269787) (lf 13758963909) (lf 2105553) (lf 123155772080156)) (node (lf 99517413499013) (lf 7449731143) (lf 3260675) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 1925315) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 123709085573321) (lf 3293461)) (node (lf 92919001391241) (lf 1466419) (lf 53332690001999) (lf 3424585)) (node (lf 1237015) (lf 9224227824150620029082) (lf 16711983305) (lf 3441023)) (node (lf 10805764239) (lf 127008023109831) (lf 8389615707) (lf 15301640227))) (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 1417379) (lf 6107586579) (lf 3227941)) (node (lf 918828892453707908) (lf 169328347742228) (lf 14967070935) (lf 3490135)) (node (lf 14429659287) (lf 140200551866551) (lf 68726792429613) (lf 138548129792016)) (node (lf 88521223381137) (lf 647245) (lf 16980599021) (lf 13087604776))) (node (node (node (lf 13355786375) (lf 15301697636) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 122060220809414) (lf 3309867)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 8634112179769926238370) (lf 3506533)) (node (lf 1261021641035644936) (lf 680003) (lf 17114718415) (lf 15771828248)) (node (lf 55528357437477) (lf 7315497029) (lf 17249067257) (lf 123157382692916))) (node (node (node (lf 40134925950981) (lf 16913465468) (lf 40134925950981) (lf 40134925950981)) (lf 11745419407) (lf 2072795) (lf 3277119)) (node (lf 10182728842672787832836) (lf 136901614297257) (lf 1612345298024710182) (lf 3391859)) (node (lf 12550643867) (lf 13758931077) (lf 1007699) (lf 138548935098396)) (node (lf 8412526037914533249156) (lf 16040730831) (lf 3350935) (lf 15772074038)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 14027448465) (lf 3375385)) (node (lf 7379454317793297612932) (lf 3959873587) (lf 69825364418639) (lf 3162443)) (node (lf 47830433718279) (lf 139100905971885) (lf 16711753897) (lf 83572547584016)) (node (lf 12819062935) (lf 8486466154191170060422) (lf 8255135803) (lf 1925155))) (node (node (node (lf 13221601413) (lf 15772336214) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 14698602707) (lf 3309863)) (node (lf 96216999387271) (lf 101716973625493) (lf 17114587351) (lf 3293535)) (node (lf 12282159251) (lf 17114325175) (lf 16980484325) (lf 10939990040)) (node (lf 1008894837687255184) (lf 1679555) (lf 69826438225983) (lf 125355600674856))) (node (node (node (lf 13355901063) (lf 139653278580836) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 999917328870719638) (lf 3391797)) (node (lf 1812127763) (lf 101717107859607) (lf 1603340847750594628) (lf 3424615)) (node (lf 88520954929289) (lf 1728707) (lf 9372022478413690945710) (lf 10940022812)) (node (lf 55528894341157) (lf 1679557) (lf 141304224751841) (lf 15772057652))) (node (node (lf 40134926082057) (lf 3288719401) (lf 2072801) (lf 3440961)) (node (lf 10537312403) (lf 136901614280857) (lf 16040911047) (lf 3187075)) (node (lf 14698373275) (lf 47834058006599) (lf 679987) (lf 12080021539)) (node (lf 30239321546759) (lf 16040845519) (lf 3482023) (lf 13422362691)))) (node (node (node (node (lf 1409359877) (lf 123158724870216) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508196) (lf 14027432081) (lf 3490073)) (node (lf 86321394720901) (lf 12148170899) (lf 15101321435) (lf 3342667)) (node (lf 10256632912558071889926) (lf 1564735) (lf 876643) (lf 9664225296)) (node (lf 999903581619536014) (lf 40136939708425) (lf 17114816699) (lf 2031779))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 1761367) (lf 3424553)) (node (lf 13892706439) (lf 828761849185206420) (lf 23623114846) (lf 3440993)) (node (lf 14429642887) (lf 21475344432) (lf 15906480301) (lf 10201096216)) (node (lf 417827) (lf 1925327) (lf 1720444884026638398) (lf 16644374568))) (node (node (node (lf 13745036271623) (lf 138553901154406) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 12765696389844703002650) (lf 3522869)) (node (lf 1220629) (lf 855785096552530070) (lf 15906676901) (lf 3178861)) (node (lf 828750302635278484) (lf 42336097181701) (lf 1958065) (lf 10469531676)) (node (lf 99517413531813) (lf 5436465223) (lf 3187075) (lf 12214362166))) (node (node (lf 110510650499207) (lf 3288670225) (lf 2072781) (lf 3547567)) (node (lf 99516071190661) (lf 1116994424628641944) (lf 2040039) (lf 3416479)) (node (lf 156132597514260) (lf 56629748359175) (lf 2056371) (lf 1335363)) (node (lf 56628540137479) (lf 53331750412361) (lf 3178761) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1afa43ac37b0885 0x21e630d88778dea 0xc54161487b897e 0xb7a43ec10503ce) (w 0x16342de487f8536 0x220e2b785bc9103 0x1122364c6ff0d91 0x221630b85fd0d4e)) (q (w 0x12cc227488782a2 0x222e38586a69113 0x15d4167488d8d16 0x17e436c866909de) (w 0x112435686af0bee 0x19822fbc37b03f2 0x224630b888f8e16 0x1af4449c6ff0df9))) (q (q (w 0x18c0358004912b 0x22662be85c0912f 0x226e222888b0c2d 0x22762de85710599) (w 0x17cc2fc870f0cd2 0xf1244fc6ab0d5e 0x1112450c4a9093e 0x4bc22848a38aee)) (q (w 0x229e3858708914b 0xdac21e48a98df6 0x3a415548ab8216 0x5e2457c577115b) (w 0x13aa458c2a30542 0x1bfc31248b3899a 0x196437a8626916b 0x22de37f86748c4f)))) (q (q (q (w 0x1be434c46258c4a 0x22ee38586ba9173 0xbdc3df48bd8e12 0x1bd432c42f385e6) (w 0x10c425b84508cb3 0x1b6437686ac917f 0x230e19b82e29183 0xb7a462c57309b5)) (q (w 0x22ec35348c7866e 0x1b0245dc4430d4f 0x232633d86c18d86 0x1142465c8b70cad) (w 0x15bc2dc48cd894a 0x23462fc8712919f 0xbcc3d482f90fb1 0x234e2cc85b285e7))) (q (q (w 0x115246ac29b118d 0x236625b88d7871a 0x19ca46dc3270b79 0x1c2c37d48dd8e16) (w 0x1846308811e91bf 0x1d6a470c88f0ce5 0x198416548e38206 0x239e08187a891cb)) (q (w 0x1852474c1030fb1 0x17e431445eb8bd6 0x18a608187dc8c2b 0xecc32786b90d39) (w 0x154411d48eb8456 0xa7c15e48ed8a4a 0x17bc32848ef81f2 0x220c22146518456))))) (q (q (q (q (w 0x23ce2ba84da91e3 0x238a452c4b71149 0x1bfc32b48e381fa 0x1e7c409801891eb) (w 0x23de361865c9027 0x8ea47cc38d08a5 0x2374384432f865e 0x23ee465834691bb)) (q (w 0x1b4a47ec4a508a9 0x240636388ff8e16 0xb82481c5930b79 0x240427749058b06) (w 0x193e327822a920f 0x6ac484c4ab0995 0x243644184449217 0x7140e382e10ef9))) (q (q (w 0x24464708340921f 0x244e2fe8661059d 0xaac32cc6590e01 0x20b248ac0e90b52) (w 0x1bd43804917896e 0x246e32c85a89233 0x16342d4491d855e 0x24862328584923f)) (q (w 0x1142491c09102b9 0xbac39e49258862 0xbdc3e249278e76 0xb2a493c92705e2) (w 0x19cc1a04929864e 0xc9c48882ca9257 0x22de45b86fc925b 0x37c0b0492f8682)))) (q (q (q (w 0x18fc37a86769263 0x1c1a49ac3471267 0xaa249bc5a90bf6 0x1abc47849399236) (w 0x19a42f985f90e1e 0xc9c24882cb0cca 0x17e637a86aa8be7 0x15dc46d84430e1e)) (q (w 0x17ce24885f30ae2 0x1afc347c6f50d1d 0x130c478c3a50d57 0x24f62cc85c09277) (w 0x199638786f50cc9 0x1c5a49fc5bd0596 0x1bcc2f1494180ea 0x8ea4a1c0050c96))) (q (q (w 0x1bd431f4945862e 0xc4e1898944928f 0x16a24a2c57f0b91 0x16a24a4c5f10dfa) (w 0x2536262894b912a 0x13624a7c2910551 0xa6c15f49518ada 0x2556248844292a7)) (q (w 0xb2a4abc3270689 0x74c26d49598522 0x257645e85bc92b7 0x3722f6c5ef0bd9) (w 0x93411d45ef853e 0x21fc15f82bd065a 0x1b0c357495f8536 0x25624b1c66912c3)))))) (q (q (q (q (q (w 0x22542624965864e 0x259e4648340912b 0x22ec25f4969897e 0x25ae49785a89177) (w 0xaac465c8cb0681 0x252e4a584be92db 0x8ea4b7c6a7097d 0x258c16749718b3e)) (q (w 0x1a4e361869292c7 0x25ce11183a50c86 0x54c310c5fb0c41 0x25de087815092eb) (w 0x25e62f285e30009 0x54a472c5fd11c9 0x5bc0ce497b90f6 0x25fe038815092fb))) (q (q (w 0x1baa4c0c0770745 0xa6c15d49838ca2 0x18fe43b863e930b 0x19aa322c5fb0c89) (w 0x17ec32f466b8bf6 0x197e4a1822a8bf7 0x131243bc2eb12a5 0x192c11549438d56)) (q (w 0x261e2b684d68c97 0x8ea34dc69b0765 0x16b2188c3150622 0x17544394989916e) (w 0x1bfc30c498b8b9e 0x1b2431e498d8cae 0x264601c82bc931f 0x1a424c9c24d0579)))) (q (q (q (w 0x265630e86918dda 0x15c446d499782a6 0x198633087091252 0x266626186bb0bfa) (w 0xd124cdc2eb1309 0x1cc38c499d8cee 0x21e4262499f80ee 0x21fa4d1c1531343)) (q (w 0x15c42de49a585d6 0x5424d4c929134f 0x177400248919122 0x1bb432045dd8bbe) (w 0x111a320c61d0bbf 0x14a44b8496392c6 0x167425885c892e3 0x26b608a81509357))) (q (q (w 0x17942f18897000a 0x179637a861a8bc7 0x25bc4aa461b8cee 0x16642e148978922) (w 0x1524191898292df 0x260e2dc85bd04ce 0x26be0a9898d0559 0x24aa4d8c06d02a5)) (q (w 0x17f619386610bfa 0x10f41eb846f0789 0xe4e1aa83930862 0x111a330c5cf0f85) (w 0x1dc0a849b38aee 0x24de49b867c936b 0x26de2c6832712d5 0x54a4dcc3370b91))))) (q (q (q (q (w 0x74c11049bb81d6 0x26fe4888958937b 0x16a24e0c0a50199 0x271615589c38ae2) (w 0x17c62f886570dfa 0x23dc15546578d7a 0x1a9c26146fd8c3e 0x26540a848f78892)) (q (w 0x271e14580cc932b 0x1f0a4e4c0771379 0x16124e5c7b30922 0x252a4e6c4350546) (w 0x274624889cf8b1a 0x3dc4e9c16d01b9 0x275e19885c893ab 0x12fc06f89750d89))) (q (q (w 0x1c1432e89c492eb 0x276646484c4938b 0x21406449db868a 0x277e385863a93bb) (w 0x1ad2465c8cb0551 0x1ad624c83b31172 0x275a45cc09f13b9 0x9fc1a349d78b3e)) (q (w 0x2786126831a93bb 0xc6618c82310639 0xc761a288e105a1 0x2352470c4a51249) (w 0x10c421e48d585d6 0x1c2e38586c693c7 0x2796178812d05bd 0x13aa4f3c0770445)))) (q (q (q (w 0x33a4f4c4470ae6 0x1c2c38449eb8172 0x1c2e37a870e8e13 0x1b2a468c8d11101) (w 0x27b62d389199232 0x266a4f7c4a1089d 0x114a4c8c29b1322 0x27ce09d89f18872)) (q (w 0x204a4fac43108a5 0x43c0a549f78276 0x1dc03887208297 0x27ee25585c493f3) (w 0xaea46fc8df0da5 0x27f6118829d03da 0xb8246fc8df09d5 0x23aa4ffc05700b2))) (q (q (w 0x13ba500c5450a8e 0xc415f4a038ae6 0xafa502c0ff02ca 0x1bd43654a078206) (w 0x16ac48c84d88d97 0x209a2d5c52f039e 0x1c2c36b4a098a22 0x1f243eb88a08e17)) (q (w 0x1b6637686d89143 0x132a505c4150995 0x12842654a0d894a 0x277c3694a0f882a) (w 0x277e1ba84f88da7 0x28460f8810f05c1 0x57a366c6ed0d99 0x10f2509c163005e))))))) (q (q (q (q (q (q (w 0xc1c4f04a158066 0xaf24f0c2bf057a 0x83416e4a178206 0x286e1ba84ee9433) (w 0x16ca187c16f061d 0x40c21e4a1d8a6e 0x12510c431143f 0x128c22a45ed8bda)) (q (w 0x289605c819e9447 0xcba513c0b5019d 0x8cc18d432f866a 0x28ae0f582be9453) (w 0xcd42e1827105b9 0x9b41704a2d8b32 0x13b2517c29b10fe 0x264c15f4a31899a))) (q (q (w 0x28ce25184509327 0x19f251ac4c902c9 0xcbc43f467d8cfe 0x28de21380d090ff) (w 0x28e61bd84cd09dd 0xc4a4afca2f12bd 0x7b2517c29b145a 0x28ee15f843d06d2)) (q (w 0xb72357c8d10d5d 0x1bd436b48d180aa 0x1bd6096815e8daf 0x25c251ec58d0b75) (w 0x28fe2e385c50aa2 0x231a520c31f0b89 0x138a521c29b025a 0xcc42e24a458af6)))) (q (q (q (w 0x7b2523c9710476 0x93e0e18035049e 0x84210ac1c50429 0x71c1524211838a) (w 0x168629485a0854b 0xe622abc5250aad 0xd541ca439986aa 0x133e1ac84ce872b)) (q (w 0x84a1b9c35306e5 0xd541cb4213838a 0x15062918540872f 0x7ba0f6c1c303d9) (w 0xba452141ef8386 0x14d628d85349487 0x802299c51b0a65 0x6f41024201837a))) (q (q (w 0x80e0de8202840b 0xe1a1b2c34b06c9 0xd341c24387869a 0x152e28e854a870b) (w 0x15221b1c34b06c5 0x6ec0ed45498a3a 0x7760dd81dc83b7 0x264246cc13f11b1)) (q (w 0x6bc45c499185d6 0x175e2eb85889173 0x28024fec23713f9 0x17a40024a018a3a) (w 0x17862f080048bd3 0xaa002c5e70009 0x191c115402b8bea 0x17d6324822a8bcf))))) (q (q (q (q (w 0xc12115c64d0455 0x1a5c1d943058cda 0x192634c83b28c8f 0xeca326c69d0765) (w 0x1a841e943b38d3e 0x117e359845e87a7 0x15e2336c6ef0af1 0x1bfc1e945798de2)) (q (w 0x117e37f845e87a7 0x1812336c6ff0cd9 0x1bb401546058dda 0x187e361861e8057) (w 0x181a315c67f0c55 0x19fc18246078cfe 0x179e37b85e6860b 0x1782323c6f70c8d))) (q (q (w 0x1be42fa45e18df2 0x192637c86488beb 0x18ba305c6f30c15 0x1bcc31a462f8de6) (w 0x19fe37986828c6b 0x12341c6f30d11 0x1b9c11540058dce 0x180635c86008457)) (q (w 0x183a301c6b90c05 0x1ae4311460f8d72 0x1a1635c86848c47 0x17a2344c6b90d6d) (w 0x1ae432645e98d72 0x18e633886388c9b 0x62338c80f0031 0xd5c00c43bb8776)))) (q (q (q (w 0xd4e1a9801886af 0x6234bc80d0031 0xd5400c43498692 0xd661ac801886ab) (w 0x621dbc3b70031 0x1ebc00c43c18782 0x1a7640280188d33 0x6234fc7f90031)) (q (w 0x206c00c46a1902e 0x1ade3fe80188d67 0x6235cc7e10031 0x1d0400c46c39012) (w 0x1bb640080188dcf 0x62377c7c90031 0x5c1e240198ec2 0x1bc63c083c4802f))) (q (q (w 0xf12006c00d0789 0x1e6c37840138026 0x19c63cd8670878b 0x1a5a267c1c9099d) (w 0x1dfc1a446978f32 0xd660e483588693 0x1a7234cc7750d31 0x1e1434f469d8f22)) (q (w 0x1a863d186a08d3f 0x1ada359c7a70d65 0x1df435c46b78f12 0x1b0e3ca86c28d73) (w 0x1bb2373c7370dcd 0x1de437746ed8f1a 0x663ab80188ddf 0x153c009800d06ad)))))) (q (q (q (q (q (w 0xaa2378c4351132 0x197a379c1d311e6 0x74437bc2950526 0x7b237cc2af0556) (w 0x1bfe15f89930062 0x1bce47a86c90de5 0x3400980171025 0x49c1a9474190ca)) (q (w 0x49c40947618262 0x19ac16647818262 0xc6c15e479b8e2a 0x1ebe2bf859f1326) (w 0x1a623e4c32f05bd 0x23aa3f0c0f30202 0x136c28d8243079e 0xdec3e947f989b2))) (q (q (w 0xdf44bc47fd8f96 0x20062228449085a 0xd7404d840507a5 0x23ec154409b8a5a) (w 0x1016087845287a7 0xa74402c0390575 0x250c1d3480993fa 0x7d40fd865e901b)) (q (w 0x205e2cc85c4901f 0x202614e88090579 0x240a40dc11112f1 0x39c0a948f3891a) (w 0x250e0fc8a309207 0x197a187c29d061d 0x88416581d5052e 0x6f40dd821e93fb)))) (q (q (q (w 0x10e409c80dc9493 0x3d607a816d053e 0x48e09180050c25 0x4542f64a4b808e) (w 0x1ac03185ec949b 0x22f645e84be949f 0x17b414b81110599 0x73c0fb81f30ca2)) (q (w 0x2946112822303aa 0x444529c2990599 0x29545278a5094ab 0x294624684be949f) (w 0x88c16384d30cd9 0x1d02163c151044a 0x205c1fb8a57895a 0x72c1604a5992de))) (q (q (w 0x143064a5b81be 0x3840738a4a8c1b 0x18840a981510446 0xf41b94a4b8c8a) (w 0x297e25b844e94bb 0x298608880e10299 0x13ba531c67d068d 0x19145274a6583f2)) (q (w 0x43c44e4a678cd6 0x29a622784530912 0x1db2535c3d70e81 0xf6452c4a6d8906) (w 0xe244444a5991a6 0x12d4257874094df 0x504539c45114e3 0x17a253ac43108fe))))) (q (q (q (q (w 0x7dc1674a7781c2 0x3400986b294f3 0x2240684a7b90da 0x1fc5134a7d813e) (w 0x206e08a881a944f 0x204c46bc13f11ad 0x5440738a4c94ff 0x2272526c15314c2)) (q (w 0x1aec335889d914e 0x169c4334a818d8a 0x1692541c51b0a42 0x163c35a4a858a42) (w 0x4fc47c4a878b52 0x2a2625a845491f3 0x204a545c5910b51 0x1d02513ca7d144e))) (q (q (w 0x29bc2388a8d8902 0x4fc4094a8f8862 0x50c4fb4a918272 0x97412f85ba93ef) (w 0x2a5606f81529527 0x18c0a880470441 0x114a54bc6450c42 0x1b7c29a4a998282)) (q (w 0x90c1e585358c8e 0x146c29a4a9b8a36 0x72c11045358486 0x2a7e01384dc953b) (w 0x102c351c6470d45 0xd8c2f686869543 0x2a962e6893c9547 0x2492553c337102d)))) (q (q (q (w 0x9c0a94aa98282 0x2ab628f84d89557 0x882557c57509dd 0x146c5424ab183aa) (w 0x6f40dd8220950b 0x2ad629785ac9567 0xf244c3c9870b49 0x18340784ab78a5a)) (q (w 0x2ae602484ee8c1b 0x97e12f825b1461 0xfa61f283e909d5 0x17b2555c06b1555) (w 0x7540a9815101aa 0x11c55c4abb8436 0x2af601384da9573 0x2a7a55fc4cd09ad))) (q (q (w 0x5041724a9f83aa 0x148428e85b89583 0xc8c2ca85bc9587 0x2b1e2668ab8958b) (w 0x16e2564c31f0681 0x2b2e24984c307c6 0x169a556c51b1559 0xc8c1a04acd8a5e)) (q (w 0x2b4625b87f4959f 0x1832569c3ff0749 0xf41a9460d81aa 0x2b5e03b815295ab) (w 0x18c54b8a5b02a5 0x18c4d64a5b8c42 0x2b660128220935b 0x3400b80130d39)))))))) (q (q (q (q (q (q (q (w 0x2b7612185ac95b7 0x183256fc54d0b91 0x88c0a88153008e 0x19041124a499492) (w 0x15b45654ae182a6 0x2b9618f85bc95c7 0x152256ac1c315a9 0xf5c2434ae78dca)) (q (w 0x14f44694ae9887a 0x8ea576c31715d7 0x105c0664aef9012 0x5c1aa4af18176) (w 0x1934370853295e7 0x2bde375854895eb 0x3542f68a510765 0x2bee2a8831295f3))) (q (q (w 0x2bf613b827b0c9d 0x1ada57fc5cd15d9 0x20dc00b800d0026 0x130c35583a69603) (w 0x19cc45385bc8d57 0x289e0d28a269607 0x54c55580d501e1 0x20a403b880d02a2)) (q (w 0x1884153817b151e 0x2a2c57e860f0d8a 0x218c26286bd1126 0x2aa441c40f18f3a) (w 0x1a2457e4b058912 0xd040c083030932 0x16b4383867d0c56 0xf841d8852d079a)))) (q (q (q (w 0x1a2658287f08933 0x25da195c66f0655 0x13d441482e500ee 0x10c42c284cf0a02) (w 0x252c1a0858b063e 0x19f43f8829b10ca 0x20e425f86c50c42 0x22dc56744f58d12)) (q (w 0x24cc111466f9516 0x292c5244689868a 0x1b141b086210c8a 0x292603b84c5101a) (w 0x17a40b580e702fd 0x16a457e858f0c46 0x224c4d68a611516 0x1b1435e86210c56))) (q (q (w 0xc8414b83049497 0x1a942d485f50e0e 0x1ad4205858f08ba 0x292c26283e10932) (w 0x1e744148a8f0eda 0x21c441c881110c6 0x102e13d827704fe 0x13140788a4b0ed9)) (q (w 0x3c640888630f3a 0xb243258ab112f1 0x26b40a883210222 0x19f431086450682) (w 0x163c22ec5a90e0e 0x3c41f084030d6a 0x9dc13d840b00ee 0x21c440888630f3a))))) (q (q (q (q (w 0x102e429883909ea 0x2a1a24cca630d89 0x19d43648893156e 0x126426283e1068e) (w 0x1312352c81110c6 0xc943444a618932 0x102c3524a8783e6 0x231422f440b90a6)) (q (w 0x25e40b481d51556 0x54432681110b1e 0x2a3c414807707fe 0x192c55b86230eda) (w 0x9ec0788afd1496 0x2044431879d04ee 0x1b1431089ad0d92 0x12fc35e88931516))) (q (q (w 0x21c420584bf0932 0x3c627a883910a6 0x7540358a9f0055 0x13144bc83c9079a) (w 0x1b2c3608a55135a 0x1c0c382866b0c42 0x14b42d287070e02 0x9dc13d864b11d6)) (q (w 0x293c29683b28057 0x223c44989470b4a 0xd1433986750cee 0x1634249848d0056) (w 0x236a015c66f064e 0x3c42c6802b117a 0x2044431879d09ea 0x15ec2e4402b90a6)))) (q (q (q (w 0x5a64fb845081e3 0xa7c07c89931475 0xbfc53f840b9156 0x22ac3cf848902d2) (w 0x50c229445f8862 0xe245354499871a 0x3744f9843d08d6 0x1264409813b01f2)) (q (w 0x10c4455829b02d2 0x106c1b383ac81bb 0x114c256804b0e82 0xe342188a6f089e) (w 0x2bb419785c482d3 0xd02235c5990b9a 0x10c422b44f58cfa 0x1a9647884c48cdf))) (q (q (w 0x17b426681fb09dd 0x1d041c7885d01ce 0x54c06a847f08de 0x19dc47f85e502a2) (w 0x120c3b683410ce6 0x100c1d988eb0646 0x10c422b83750d4a 0x214c40888630f3a)) (q (w 0xe3e13d827700ee 0x54c111804715f1 0x19dc2f2894702a2 0x1b141d18361068e) (w 0x298c1ba84030d2a 0x10c41c784571492 0x21c4249848d0282 0x1e7c153848908d6)))))) (q (q (q (q (q (w 0x204443288630f3a 0x1dc429802b10de 0xe3e41c87f11052 0xcbc4b78afb14b1) (w 0x21943cf85cd15da 0x2c0c1a0446b90de 0x23aa45ec5950e07 0x13bc42e48c5958a)) (q (w 0xc4c1d1820d09a6 0x7c454b8a5b0092 0x1e7c18f82e50246 0xa6c40888650f3a) (w 0x54c06a810f0fe2 0xd0403b862102a2 0x54c47f867d01ce 0x1a3c53680770c42))) (q (q (w 0x12fc36286bb0d7e 0x214c015886f071e 0xc4c577438f9052 0x14ec1ea856a89a7) (w 0x12b4259826b0e82 0x134c2a8893d0b86 0x1e7c2cc85cd15da 0xd02269c86f10ca)) (q (w 0x2934478c5e50cee 0x265e06f899693e7 0x188434d8a550bc5 0x1b141b0835d0cd6) (w 0x178e03b84c5101a 0x1dc3ce89f314d9 0x100c40888630766 0x1e74249848d0bc6)))) (q (q (q (w 0x214c437881110c6 0x21c41938969064e 0xe3c16282ff09a6 0x20e410b81471052) (w 0xbfc269438f8056 0x186c0a9446b88d6 0x20e406e87f089a7 0x51c22f40dd871e)) (q (w 0x229c534445f842e 0x12fc36286bb0cd6 0x102c4558813071a 0xc9c3cf82170862) (w 0x37416282ff08be 0xac2358871071e 0xae0a382171072 0x88a06ec88f1139))) (q (q (w 0x1a441d3438f8da6 0x117e0a884090c3a 0x882235c3610745 0x13340fc84db131e) (w 0xe1a44ec3a3070e 0x23fc4a18683135a 0x1aec2db869b0c42 0x13142f1835d0d8a)) (q (w 0x124c03b86a5101a 0x11fc3a045e3891a 0x224644882d093e7 0x13344a183e709dd) (w 0x63c0654a3b83f2 0x106c3a0418f81a2 0xc244c8441b8822 0x4ec23283550b42))))) (q (q (q (q (w 0x114422785850286 0x162421885d50b9e 0x133c524c2eb0536 0x209c3c28a4d89fe) (w 0xc244044a4f80ee 0x133c2c284690b42 0x10c42ea85cf09fe 0xbac52783098b12)) (q (w 0x1dc41382170536 0x20261eb837288d3 0x2407c8a4f887a 0x121c0d280c894b3) (w 0x296e1de80bb082e 0xe52497c92f123d 0x12ec2d18a5b09fe 0xc4c2cd85b294d7))) (q (q (w 0xa2c14285650476 0xe4c05d84170196 0xdc535882b0baa 0x1a7c085843d07ae) (w 0x1144227805714b2 0xac41387850862 0xe4e03b89f900ba 0x23fc4538a1b14d1)) (q (w 0x12fc36286bb0cd6 0x13fc41184cd03f2 0x20b403b83270862 0x1f8c1c98489096e) (w 0x1dc410802b08d2 0xbac1848a4c8727 0x209c3f184698536 0x2922413c2170f0a)))) (q (q (q (w 0x7b2234c4690a4e 0x286e17589851322 0x16ca524c4d30689 0x293611d83130a7a) (w 0x504487821708d1 0xd6c1d1446985d6 0x18740858691087a 0x4fc1ba815106aa)) (q (w 0x2964228844f021e 0x11a43be8a698862 0x11a60158393104e 0x209e2ef8a9d10ed) (w 0xc2429485270b09 0x85c175829b0862 0x25d64ba843c8613 0x1fca535c00d06e5))) (q (q (w 0xf5c52e4a7f9296 0xf5c5354a8f8582 0x1fcc2c68a7e952f 0x2a5e54b843c94ff) (w 0x42c35c847f0025 0x12d45688a7f152e 0x12242188a59095e 0xac23483090fde)) (q (w 0x208c3ca8a688613 0x171c18f82d103f2 0x173c27f83950a9e 0x185c447813f089e) (w 0x10c4228810f02a2 0x20b43d38a6888d3 0x136c1a587f894ff 0xa5c0f982191596))))))) (q (q (q (q (q (q (w 0xd140df85710aea 0xc9c16682d111e6 0x223c30c86c914fe 0x1afc33b8617114e) (w 0x114408781510bca 0x29a441047f98862 0x11a623487f90f22 0xb2c3fcc66b0db9)) (q (w 0x16142a1828f1462 0xce451f4a318b82 0x29fe18a831114d3 0x2a76249848d0c99) (w 0x299c4d68abb0441 0x2a1a533c6210c8a 0x123434d4a8784ee 0x2bf41634a9f8926))) (q (q (w 0x15dc14b86210c8a 0x23cc49f87150e1a 0x26641ff869b0b26 0xd7440d85e9153e) (w 0x224408a811106c2 0x100c2f142c7864e 0x75434a889c8bc7 0xecc341881b14ce)) (q (w 0x124c24685e3153e 0xb1c1938891022a 0x136c0e789fc8bc7 0x15d433586450d92) (w 0x16f449f87150e1a 0x22742b8892c913b 0x44408a82c70bc6 0xb1e54383271122)))) (q (q (q (w 0xc241c984690055 0x178e472863a88d3 0x29ea44ec98f09b5 0x25d24c7c86d002e) (w 0xd6c24489758862 0x1a441ba83a29333 0x54c09f861d08a6 0x29ac06f810b076e)) (q (w 0x21b425784b5152e 0x296448b84b70f4e 0x1224193843112ea 0x26044cb8a96922f) (w 0x21b41ba83f1095e 0x10c425b8453105a 0x223c45389a8932f 0x27f635d84be9353))) (q (q (w 0x224408789971352 0x26664cc8489122e 0x245a202c3750809 0x245e244897506b6) (w 0x12d4359810b152d 0x29644cb813f095e 0x12244ba835b0862 0x208a4cbc4b710da)) (q (w 0x1c542df49a989fe 0x1b940a886210a92 0xe1c2298683021e 0x13d434a438786ea) (w 0x1aac1ff83871302 0x10c44ba89a906b6 0x7dc4cb84890056 0x26640fc891703e6))))) (q (q (q (q (w 0xc2623483090726 0x13ba1c3c8c9097d 0xe3e26681f9071e 0x5421c9c5cb11a5) (w 0x13d611184698c82 0x21b2320c4070989 0x245e29285290b82 0x130a4bac57f057d)) (q (w 0x265e0a9887990f2 0x26661c4838d15e5 0x26a6339888f0599 0xd1a533c4311155) (w 0x22dc1a349899312 0xe2425a844e94d7 0xd5423883c494f7 0xc9c06e4aab8032))) (q (q (w 0x26762f2899c81bb 0x88a267c527099d 0x3e421e463f8c7e 0x2ade0fc86889563) (w 0xd52402c8050579 0x10c41c683a91562 0xf641c943a994ce 0xac28883089577)) (q (w 0x28c65208a308613 0x117654385ab08b9 0x16ae3628a4b14c5 0x13141ff84030d69) (w 0x11742c785ab097e 0x42c413445d80ee 0x7c40a886b70c3a 0xb74087813d026e)))) (q (q (q (w 0xa6c1758337118e 0xac184881d00ee 0x154419c85c28b57 0x10f42bf8a8e904f) (w 0x12043784a319462 0x7e453f8a310866 0x120458046f18212 0x20dc37884b90962)) (q (w 0x11743b288310f12 0x1e1c41d85ab0fca 0x173c2da88350ff6 0x20cc26684cf103a) (w 0xc24418802b09fe 0xbac5178a1a88bb 0xe4c2ac85c28b57 0x209c52683130662))) (q (q (w 0x1e2441b845d0b32 0xe4e01583090b9e 0xaf222ec3331431 0x25da2acc1090622) (w 0xc7c38389a50c42 0x1dc2c6896b123e 0x1f941c9883d103a 0x1622378c02b0612)) (q (w 0x1bc441d89778baa 0xc2401587e505d6 0x1bc40fc82c68de3 0x1e1c01584ff1066) (w 0x207403b88350ff6 0xc241c9883d1062 0xc2605a80c6858f 0x16ac2d982511335)))))) (q (q (q (q (q (w 0xbac2e58599145e 0xb1c288802a84a3 0x10c41d4844e8057 0xd7429684d6858f) (w 0xea61f484c28727 0x1b821f4c54b09d5 0x7f416544d78d0a 0x7fc16745ab864a)) (q (w 0x193c32585e91036 0xf8c1ef84ea8dc3 0x152a1d4c3a907c7 0xb406646f18dc6) (w 0x9f41a3499b819e 0x286e256844e9433 0x13de27b83f30729 0x2ba517c4090985))) (q (q (w 0xb606680cf005a 0x28c6046810102c9 0x57a520c5d10b11 0x160c50f4a4b81e6) (w 0x170253fca050066 0x4bc4664a8789ee 0x2b161bd893a951f 0x1112567c56f0889)) (q (w 0xb8a353c4bf0d4e 0x114c2288059032a 0x4d42284ad18862 0x16344a4870c95db) (w 0x252a579c88115df 0x24142294af98ade 0xdd449d4905826a 0xfc41ca4afb88a6)))) (q (q (q (w 0x10e4580c45308a2 0x2c0e09581628873 0x7b2582c07b0352 0x592583c03d09c2) (w 0x1a9a584c15f0096 0x16b2585c94b0ade 0x264c0f64895912a 0x342587c2bf161b)) (q (w 0x280c43a4b11814a 0x2c4e19989e49407 0x2c5608580f90d31 0x234614d88d11349) (w 0x84a58bc37b0891 0x7c41714b1980aa 0x25764ae84be9637 0x200408981170bd9))) (q (q (w 0x13aa58ec69b0766 0x13ba58fc4491182 0x7c42248b219182 0x2c8e16f82dd021e) (w 0x27a644588ff13d1 0x1362592c14313e9 0x10ac3534b27899a 0x2b741a34b298916)) (q (w 0x2cae21084ca95bb 0xe52596c119088d 0x2b52597c5170a0e 0x2cc616182bd053e) (w 0x2cce2488327113d 0x170259ac5510b8d 0x10c44524b378a9a 0x153c25385c6914b))))) (q (q (q (q (w 0x5c00683489673 0x242e2e9890a9677 0x2cf61a8834b12b5 0x299259fc09502c1) (w 0x10f25a0c351069a 0x12ac2e3436986d2 0x153c25c85c69687 0x2d1e2cc8826968b)) (q (w 0x2d2622883f108a5 0xaf2491c1a91245 0x189c0bf4b4b85ee 0x172c40b46278556) (w 0xf5e1eb843c969b 0x2d3e32d86cd09b5 0x11425a8c6c91679 0x26a41a04b538966))) (q (q (w 0x2d5613f83449353 0x17125abc54309d5 0x236a186c30d0616 0x10c454748db8b1a) (w 0x2d6638584ea951f 0x26025adc5d90b11 0x201a5aec6db0d26 0xc9c2dd4b5f89fe)) (q (w 0x2d8628987ac8b77 0x109c5b1c1ad0995 0xd341c7827f0e3e 0x10c42274b659006) (w 0x113c02b845096cf 0x2dae5a08b5e96d3 0x1dc1d1868b11fe 0x4fc1c8845496db)))) (q (q (q (w 0x2dc62188b6896df 0xaa25b9c05508a5 0x1cc0a84b758bf6 0x2de628887f696ef) (w 0x20645bdc49111b5 0xa441554b7d8b9e 0x160c2d882bc96ff 0xe4422b4b81943e)) (q (w 0x2e162be8b689707 0x202e40580131675 0x171a59dc26b0ad5 0x202a5c3c3ed07de) (w 0x27ba405c4a9093e 0xc9c16649ef8862 0x12ac5b14b898522 0x2d9403b87f69717))) (q (q (w 0x1eb439f85110a12 0x256a5b2c2f505ee 0x200c3d68b411202 0x2d943e385090a26) (w 0x201c1a8834b1016 0x1f7c408847509fe 0x20442ec88110b12 0x2d0621b8b689017)) (q (w 0x20425b2c0f30691 0x2e3e3d68b8d8a26 0x2d925c8c2f70b11 0x2e443e34b658202) (w 0x2dac36a86c912b6 0x144c3d683510fbe 0x2e4e1a585091006 0x12243fd812f1249))))))))) (q (q (q (q (q (q (q (q (w 0x205440c88db16fa 0x1c445c985d50b9e 0x144c3d68b6b0db2 0x202e40587ff0fbe) (w 0x3425b5c1f90be5 0x2db25bec41f014e 0x1cfc3ef834b069a 0x2d8428887f71016)) (q (w 0x202e2e68b468fbf 0x14623efc7df1021 0xe542274b6d842e 0x2e5621b84509727) (w 0x24925cbc10102c1 0xbc44084b99826a 0x58a5cec7df1737 0x4c4592804f15a2))) (q (q (w 0x2e7e19b82e495a3 0x2c8a5d0c5cf0b11 0x163418f866d051e 0x16242ea88151102) (w 0x255435489610e26 0xd345d088190922 0x2d7c3ef8351069e 0x2c8e3ef8b9b1022)) (q (w 0x13422a819502c5 0xb6409a821313fe 0x2b445b242d984da 0x2e743ef8431087a) (w 0x1ffa568cb230ff6 0x1f7c1788ad116b6 0x200c59e8b6095a3 0x2b4656888109647)))) (q (q (q (w 0x5825afc1ab02bd 0xaba01dc0330076 0xe8c2fd805d1262 0x1bcc3fb86d10d1a) (w 0x74c40885111646 0x2e74268834b069a 0x2e340f64931971e 0x40c5038993007a)) (q (w 0x1f7c49887c70536 0x24c65ce84d115a2 0x24c440185091021 0x2c8e17889769263) (w 0xe8c0d480750e3d 0x1eb459e86cf0d26 0x21dc0b287c7171a 0x200c3fb8b9d1022))) (q (q (w 0x2d941b8803306d6 0x4c4093876115aa 0xd2c3bf834d1262 0x2e7a093cad10fbe) (w 0x13ac0f88543128a 0x2241d6413189de 0xc3e198830e8e3f 0xa1411d89710622)) (q (w 0x35432f47618516 0xb2c2d582cf0642 0x13bc13182008cbf 0x5c373420189d6) (w 0x1dfe3a7800d0026 0x17be21a80f90bdd 0x4a498c30b02f1 0x25ba4a2c40f0832))))) (q (q (q (q (w 0x228c1664ad1865e 0x2b56445888f0232 0x286a37bc6f70555 0x24c40cd4a1b886e) (w 0x47453c81da9263 0x193c32585e90c5e 0xaa412285ac96c3 0x24325b2c89311ea)) (q (w 0x56a5c6c3270922 0x6e44af4b8f8352 0x23042244b9b8f2e 0x2e6a5cec37b1472) (w 0x54c0a880df021e 0x1dc11086430c3e 0x6ec0de85130ee6 0x14443c1464385d6))) (q (q (w 0x1cd4321c6431737 0xccc18982bd0206 0xbac14d81b90f2e 0x190c09687348373) (w 0x16220dcc1b9134a 0x17643c5479785d6 0x9fc5244ba38b12 0xdec2774a4980e2)) (q (w 0x1cd25d2c1c1037a 0x287a5d3c6431486 0x19b426d842906b6 0x7040dd81bf0d92) (w 0x241416c89a48cdb 0x13bc3c38375026a 0x1e0c33686d5174a 0x144c28485110f1e)))) (q (q (q (w 0x1cd417581c1037a 0x6e43d0858d0c86 0x13fc5d387a50f26 0xccc17141b98f3a) (w 0x109c0da80ce85b3 0x233e46784448c87 0xafa482c07102a5 0xbd42c44ba78b06)) (q (w 0x2e6e03b8b9a9753 0x199c2ef8bab8442 0x6fc0de8119059e 0x1dec5d487730376) (w 0x2e943c14bad8372 0x2ebe27f85110f26 0x2eb45d8cb910e69 0x2ece284802a975b))) (q (q (w 0x2eb42c482f70e6a 0x11dc3c58ba90ee6 0xda621883689753 0x1e725d6c54d12dd) (w 0x17543ce4ba99752 0xdd45114ba99752 0x24a4277810f0f4a 0x6f444788ff059e)) (q (w 0x2eaa511c1c1037e 0x13fc3c98a230c76 0x6e43bd81bb037a 0xbdc39a82f50ee6) (w 0x1e2c21f8bb29447 0x1dcc17b87351446 0x2eae5d08a2385ea 0x1e3c015866d0e69)))))) (q (q (q (q (q (w 0x10fc28985090ee6 0x2ea43d087a50b1a 0x2eac3d289290cc6 0x6f40df81b90ef6) (w 0x1e92336ca231746 0x6fc0de8a411252 0x2eba3d0c1b90ef6 0x1e1c3d086670db2)) (q (w 0x2e6c55947a18cda 0x46416786670bbe 0xbd417b87730e6a 0x1dec0df81bd0f42) (w 0x1cd633687870372 0xb3c2e781191761 0x1b742f9866b0f4a 0x13fc3c98ba506f6))) (q (q (w 0x6e43bd81bf037a 0x1cd43c585110f06 0x16e20dcc66d0f0e 0x1e722f9c58d0922) (w 0x102449d41b98372 0x1cd620484c48cdb 0xaa2205c4350815 0x25523bdc66311ea)) (q (w 0x1e1e56583df0ade 0x88426d839f09dd 0x196c47f85df0d9a 0x7040dd81bd0caa) (w 0x1e3c3c187930552 0x6fc284851109fe 0x6e60dc87770376 0x1e740dc85130ee5)))) (q (q (q (w 0x49e093873e8373 0x2eb20ddc2eb11a1 0x10c45a941bd8b9a 0x7062cc87ae837f) (w 0x10e2205c0150815 0xed452d4439801e 0x1dce21a8a588e7f 0x24e3df80930e59)) (q (w 0x256a3bbc0d913e1 0x39c53b4783899a 0x25043a1478b8372 0xa445ba478f93f2) (w 0x99c2f1821e8f27 0x97e4a181f904be 0x9c55c80d50bd1 0x223c15684db059e))) (q (q (w 0x18f431d88f50d92 0x133416287df0522 0x178e0dc81f903a6 0x841cf83cf06c5) (w 0x1e4c36884db09b2 0x193c34285e30442 0x97c26681f909de 0x250c28e81d30522)) (q (w 0x10bc2bc425f8372 0x19fc1b1442f8b2e 0x2a8a1b1c3cf0d36 0x90c12f8363085e) (w 0x136c26c839f079e 0xb143ef87930da2 0x87c4a1851d1476 0x7e42778221008a))))) (q (q (q (q (w 0xab2022c1b9099a 0x18c110436383b2 0x133c2c2439f83f6 0x10b40898446885f) (w 0xab22cbc37b0af3 0x13841b945e3969e 0xdec2754685807a 0x2b6a3cec4cd0f27)) (q (w 0x16642c247a190a2 0x1ebe08984448f4b 0xb3a468c37b088d 0x5e24a0ca390ff2) (w 0x27c60cf81a10346 0xa6608d8299059d 0x281a0eec23f03b9 0x2e72511c103161a))) (q (q (w 0x12c43a04a3b821e 0x172c49e4a598972 0xb2c023812094b7 0xdac38f4121859a) (w 0x164c24a85b88e3f 0x125424b88ea94ef 0x6e44c14aa38372 0x28060dc8a009307)) (q (w 0x203a37cc1b90df1 0x6e42ee480f8372 0x160dc80048bbb 0x17b22f0c1b90bc1) (w 0x6e44bc45ed8372 0x17a60dc85e892f3 0x1942327c1b90c9d 0x6e432546518372)))) (q (q (q (w 0x179e0dc85e68c97 0x8aa2fac1b90be9 0x6e4400422b8372 0x48e0dc81229003) (w 0x23aa462c1b91189 0x6e457e48eb8372 0x18360dc860c9567 0x1b8240dc1b91035)) (q (w 0x6e458e46e18372 0x197e0dc865e9597 0x2d8237bc1b90ded 0x17a432741b98372) (w 0x15244bc86e495b7 0x21d44aa83e706fa 0x20c40e987b28a93 0x20ac204872e95fb))) (q (q (w 0x1e42ee85fe961b 0x76c2f4863080f3 0x3400986ec8bff 0xeca58ec845002e) (w 0xc845594b4f8bda 0x1dfa5a9c341068e 0x15d42764b6188de 0xab2276c8ff059e)) (q (w 0xf541d64b7583a6 0xd9c1eb802f075b 0xaac01285fe805f 0x178430845ff8552) (w 0x8ae115832a8c23 0xcae247848b0d35 0x28ae07f82e91455 0xb325cdc1f113bd))))))) (q (q (q (q (q (q (w 0x5925d1c2910232 0x25625d2c16301b2 0x4cc3384ba983f2 0x2e4a338cba502c6) (w 0x1e4a5d2cb710862 0x4043384bab8aea 0x4a40af467182ca 0x23d44a74bad81e6)) (q (w 0xb7a5d7c1d30c7a 0xb8a58cc2dd1632 0x87a5d8c7ef0282 0x46c2224baf975e) (w 0x2ede03a8222976b 0x3c02b805313e1 0x1244599844893e3 0x2d8e2528b629773))) (q (q (w 0x2eee14d82e9140d 0x2ef614d82e91445 0x21d25dfc4ff10c9 0x2f0644588a71106) (w 0xaec15f80fb0635 0x7e40e98bae81f7 0xa4c14a880e8577 0x1a2603b8688975f)) (q (w 0x280a5e1c4911589 0x12dc41b4a0386f6 0x12243f781f91406 0x23fc4458bbf10b6) (w 0x9d41a28673066e 0x14a42e185c1063e 0x28244324bc58a4a 0x144c4324bc5978a)))) (q (q (q (w 0x2f162b48bc50f7a 0x2d0a5e3c33713f5 0x2abc1654bc9863e 0x2f2e25585c0955f) (w 0x74c49ac9350449 0x1d3c3eb8077179b 0x162413a82f105d6 0x214450485690f7a)) (q (w 0x2e443a74bcf8a12 0xc9c15d86890fae 0x9d45e787ef03f2 0x15a43de8bbf10b6) (w 0x21b428488511412 0x2ec215dc513178a 0x892344c31f064e 0xaec4324bb180ee))) (q (q (w 0x84402c8b248577 0x1645b942118426 0x222c47f8a0296e7 0x2efe02c83949407) (w 0x2e8a5e2c2f10b11 0x14a45e54ba39222 0x1e6c2df4bcb8a4a 0x4641938b331146)) (q (w 0x17a431b4bcf8922 0x13a449f46378402 0x12445998bb91146 0x24fe08c8327179e) (w 0x1b5c43a85730f25 0x12442f9870f0bf2 0x10f407e84868be7 0x2f4628987bc979f))))) (q (q (q (q (w 0x176442284911295 0x21a42e7886d0b1a 0x232a5e9c5890baa 0x8442c28689051e) (w 0xac3eb81d30862 0x85c29382350a52 0x173c43684ff17a2 0x21442c485d9108a)) (q (w 0x149e5e988370a12 0xe544ff833b13e1 0x4bc22884550b06 0xefc11c82350912) (w 0xb8c3f742398786 0x13bc33881f9032a 0x1b5c1ba8395009e 0x16f4097870f08a6))) (q (q (w 0x10c41088ba50d12 0x20dc293874f0472 0x21b4434858d17a6 0x13342c485cf0baa) (w 0x1424288885b10a2 0x85c1df823509fe 0xe1c1a3423597a2 0xcee0e983d28473)) (q (w 0x2f2a1e1c4d3068d 0x228c3cd45278ba2 0xc9c08c88db113e 0x12244b384c28b7b) (w 0x15ac1fe831f122e 0x21b42e182bb0a46 0x149429482350b0e 0x14a429388448a53)))) (q (q (q (w 0x1dec5d4452790da 0xaa2294c1d30522 0x122457d467183a6 0xbec0a08ba50862) (w 0xefc5e188370056 0x14942b583fd0a22 0xaec29182350b0e 0x216c284874f00ee)) (q (w 0x282428987bd09fe 0xc9c55b43bf8a4e 0xbac5e687d68d13 0x1cac13f86890fde) (w 0x1dc1df8845084e 0x15ac3de885b10a2 0x282428984ff0a12 0x161c15d85230a4a))) (q (q (w 0xaee3a78527046a 0x1dea1dfc0530729 0x216c4288ba903a6 0xbe43de84ff0a12) (w 0x1f5c1488527064e 0xaec17887ef05ee 0x38c5a74235846a 0x148e14982a88577)) (q (w 0x16e2292c2970595 0x1832249c4930a8a 0x12542214527804e 0x1b7a2dcc37b0856) (w 0x203c27746d78bce 0x1c3e2f48ab28dbf 0x73e0e7827b0449 0x2752206c6a30819)))))) (q (q (q (q (q (w 0x1a8e21a82a3026e 0x17a2395c4030989 0xe9a3a7c15300d6 0x7dc4bc477b80ee) (w 0x45c2f6479b8c96 0x16442d347bd8226 0x1fbe0a088e08faf 0x193a41bc35d0741)) (q (w 0x2192422c3290646 0xcc0b24235846a 0x216e1e585ac90a3 0x192a432c11d12f1) (w 0x182407748698642 0x86415446098bba 0x19ac2fd833f12b2 0x1430942198cfa))) (q (q (w 0xe0c22340058242 0x171a090c7bd0bda 0x153425583370ba6 0x89412d82048c27) (w 0x774111486d8442 0x75c15741dd8442 0x245e04186a0913f 0x21b24eac01f15b1)) (q (w 0x73415746338c66 0xecc31c820493e3 0x2ca102c37706f6 0x19c1d140b384ca) (w 0x46c529426586fa 0xe160fc83848c73 0x257a11dc2350475 0x8d4188495f846a)))) (q (q (q (w 0xcbe11a832e8623 0x291a189c2350625 0x8d443f4a09846a 0x1f2611a87c890ff) (w 0x4a006c2350019 0x8d400b4013846a 0x291e11a8a4c802f 0x1562526c235152d)) (q (w 0x8d41284559846a 0x266611a899884a3 0x1d82529c23515a1 0x8d44a24761846a) (w 0x49c06a8610846b 0x2a5e09286a0928b 0x1bba55bcb1b0441 0x4f41714ad1801a))) (q (q (w 0x2bee192864e95b3 0x2f0e00680170d71 0x345e5c0170d41 0x8d620c840f046a) (w 0x3400b80130d85 0x5c0098ad0881f 0x231c2bf85c48833 0x1a62568c12d066e)) (q (w 0x28225e6c00d002e 0xce459a4827904e 0x166457f8826966b 0x2f4e19c823a97a3) (w 0x4ac05f8931033d 0xa7447685c89263 0x2ae410048ed8afe 0x2f562b882a88403))))) (q (q (q (q (w 0x2f2e00680131795 0xc4a5eacbd50b51 0x17345e84bd78aa2 0x71c0e182be97a3) (w 0x2f6e26684da97b3 0x8ea5eec62d03b5 0x1702196c333065a 0x4c00c433387e6)) (q (w 0xaa25efc00d002e 0x4c5e64be183ae 0x2f0e0098bc2979b 0xa6431c82610405) (w 0x4dc09e86ec8407 0xcb44be823a84c3 0x2a4e549833e97c7 0x204a5afc12d16bd))) (q (q (w 0x28e25f2c13d026e 0x23425f3c8d11182 0x1e0443f48c19182 0x2ae055818a90ff) (w 0x204a0c5c2971545 0xc3a5f4c1250256 0x2cb2187c23b12e2 0x4640a64b2d9642)) (q (w 0x7f60fe88ea97d7 0x23425f6c4a90e81 0x49435c4bef8d52 0x26764ce815097e3) (w 0xe922aac5550b91 0x29a45044bf38d22 0x1b645d582cc94d3 0x234435886ad0cd6)))) (q (q (q (w 0x2d3452d831f0a86 0x2a4e1948a929757 0x2fc254bc12b152d 0x4943594bf18256) (w 0x26340a64bf58256 0x27fe4ff835497ef 0x14ca220c44109dd 0xcc44be46d78dae)) (q (w 0x2fe620a874092fb 0x22a648f88a916f5 0x27925fdc4d30681 0xe045a74bfd866e) (w 0x2ec0674bff8706 0x7fc1c189629803 0xc841928ada9807 0x2bee1908afa95b7))) (q (q (w 0x154e2a9833912dd 0x12242488aa710e1 0x301e20483a4980b 0x302625884b91785) (w 0x300a605c8ff0089 0x14244264c03823a 0x14243f44c0d89fe 0x1b1c3228c0a981f)) (q (w 0x13340e984d90da2 0xfdc40b4c0b8522 0x1be2608c5990b86 0x26340a746f993e2) (w 0x304e28887ca829f 0x1d0205ec0bd0475 0x20c4094c1588c2 0x34009869e982f)))))))) (q (q (q (q (q (q (q (w 0x26341574c19802e 0x3076198823a9837 0x307e27f85011051 0x305a4f5c28513d5) (w 0x269c1564c17811a 0x237646e89a69843 0xcbc2a78c150b89 0x234c29e853b14a6)) (q (w 0x14f62e685990f3e 0x1b7a4d3ca59154d 0x2b9236fc2950526 0xcc45e94ae5914e) (w 0x30561bd8b6a97a7 0x20b2611c32d033d 0x10042614c258a0a 0x2b0c3848aac8803))) (q (q (w 0x309e09681628e13 0xbc437a4c2985e2 0x12c425c8c188deb 0x30b603181509857) (w 0xf0a617c4b1081d 0x73415443c380ee 0x237646e896c9863 0x28aa619c07b1025)) (q (w 0x4b45f84a2b8536 0x1846093861097e3 0x257a187c311061d 0x3c498431197b2) (w 0x2f661a68bfe9263 0x112101c0030405 0xdf4102404583a6 0x260e5618982840b)))) (q (q (q (w 0x24c2476c1c711d9 0xd341024931877a 0x28b419b8b18840b 0x28b614d82eb0b96) (w 0x209a5ffc98b0b11 0xcc45234c099812 0x279614d89e4986b 0x1f4a61bc07302a5)) (q (w 0x143c42b4c3989fe 0x177c0224c3b905a 0x15fc1724c3d91fe 0x2fb624f8bec987f) (w 0x2f8a56bcad70f7d 0x13ba512c32d144a 0x2f5c5294be38ff2 0x2bfc2e6879f0a7a))) (q (q (w 0x154c61a81bc8a7b 0x234a2a9c5cd0b32 0x244c30b43d987b2 0x244e020881291a7) (w 0x30820b8c1710339 0x19cc33a88a711ea 0x237646e834094a7 0x464596857512c5)) (q (w 0x2676038899c965b 0x153c2a883c51411 0x282624485cb127a 0x209c1898abb1855) (w 0x2bfc2e585991016 0x12e419c85548b97 0x28ac4c9887e8673 0x15563cf82e90536))))) (q (q (q (q (w 0x1ab433586d9155d 0x4f435946ad8d62 0x154e3be85529017 0x54a43fc8f5055d) (w 0x1dc0e98aaf9836 0x2f5e36284be9577 0x186443fc1d310fd 0x2b5e56b87bf10a6)) (q (w 0x26be03b81d3135d 0x13fc60f8ad70fb1 0x2b5c27f875095af 0x226e44d814c95af) (w 0xab2529ca530689 0x2fde14a811317ee 0x17a442288fb13e1 0x18c2488bf714a6))) (q (q (w 0x44c44d48fb80d6 0x10d44e9489b885a 0x2216442814c93a7 0x227c15781d90ded) (w 0x306e42288dc94a7 0x2b5a610c8450681 0x11fc5e64ad789f6 0x120c3ab4c3588de)) (q (w 0x71c0e282e08eaf 0x1e1e3c384c2838b 0x31061a6834f12a9 0x12a4621c0bb033d) (w 0x22c64588198988b 0x2ec0cf83ed019d 0x27ce23789f2988f 0x2b5a135c26b0475)))) (q (q (q (w 0x12445eb4ad78a06 0x222c45182aa9893 0x53430c861711ea 0xd0402e84d29897) (w 0x2fce5f9861c89a7 0x2f7e237847f17bd 0x1bba626c2790689 0x8fc1a34c4f81ee)) (q (w 0x23d45bf4c51855e 0x2dd2629cbeb0c32 0x9fc1124c558bf6 0x2b5c0748a6c98af) (w 0xd341a7844295af 0x20041f38ae6869f 0x221a1f3c449119e 0x1522400c06506fa))) (q (q (w 0x10ac53b88f30652 0x152624883ff1596 0x30b22f0c5e10c65 0x45c4004633822e) (w 0x1114133888294ef 0x1f62133c3e7119e 0x7340dc43e795ae 0x11a411241b983a6)) (q (w 0x1cac2a484c29107 0x233e2488ac30d82 0x24321f3c4ff07cd 0xc9c5c48b330cca) (w 0x229c13346658922 0xd6c4c042679116 0x99c30b8150921b 0xd041918ab29597)))))) (q (q (q (q (q (w 0xa440dc4ad7868e 0x5420dcc2c50fbe 0x12e452d487990f2 0x11bc23f841895cf) (w 0x182609386089713 0x1d425dac42d1769 0x3221f3c4ff07ce 0x47453c4c2d816a)) (q (w 0x2bde3288af694f3 0x211a62cc0ed0bd1 0x317627f8c5b88ee 0x53262fc2910ce1) (w 0x46437ec0e90dfa 0x23d437c4c618522 0x3a403b81530c32 0x31960748c4a98c7))) (q (q (w 0x20da633c5730885 0xcc45a248378806 0x1cb4039882898d3 0x27cc634823a98d7) (w 0x11fc57f8a59166a 0x10cc2c24c698f3e 0x31be288869e98db 0x19c432a88ff0f26)) (q (w 0x1e82638c543099a 0x16141478c710a12 0x103c5e6835706b2 0xf1400b800d0026) (w 0x16640de8b4512de 0x2b9a207c46f08fe 0xcdc15247a18a9e 0x144c20742a58662)))) (q (q (q (w 0xf141ab8585054a 0x1664006801306b2 0x11fc23787a1002e 0x17ec4ea8b74854b) (w 0x302c59386d10c8a 0xcc60fc829103a6 0x222c338857712a9 0xd6636886c70bf6)) (q (w 0xb7416f81f11475 0x103e5f98152878b 0x3a4631827715c1 0xdec443811703a6) (w 0x1b4c4de46c780ee 0x120c3b84a3b9472 0x1b1e40c886b0d8e 0xe92570c0e9155d))) (q (q (w 0xa4437e4995932a 0xb3c2b98be28dfb 0x15dc5d5496392c6 0x7e42fb89630912) (w 0x1e845b045f786f6 0x2e443aa8b9108fe 0xa3c6368bcc95cf 0xc7c2a582cd07ba)) (q (w 0x1e2c335896f0dd2 0x2e74358854304c6 0x20042248b1f110a 0xb143ef81190b32) (w 0x133427284cf06f6 0x122441346e98f6e 0x142437448018eea 0x16642fb87591002))))) (q (q (q (q (w 0x4642418aff08fe 0x1e142e545f795ce 0x1ee22fbc5110bee 0x304461746e989fe) (w 0x10ba0decb4d037a 0x282414784ff0866 0x6f418f8ad5059a 0x1dc0a88617111e)) (q (w 0x2bfc23f85990dd2 0x13fc3ca41bd8232 0x14440de85ca8867 0x2b9c2fb81bd8866) (w 0x1df460445cb8a12 0x2bfc2cc84e5145a 0x9442a987ea8bef 0x14242e585f70866))) (q (q (w 0x15dc4b1455388fe 0xfdc2b545cb965a 0x17de0fc8a3887ef 0x136a374c4b91669) (w 0x28e23bec1d506c2 0x222c47f84491422 0x4642e5480186f6 0x172a413c1f90b97)) (q (w 0x2d3a2e5c1f906f6 0x74c57048858856 0x1b742fd8c5e92df 0x28462bb88d09413) (w 0x1ba65a286e91839 0xcaa516c4b9185d 0x192256ac4bf0806 0xa140164b1f8806)))) (q (q (q (w 0x9dc1a24b2d845a 0x315a5a6c325166b 0x2a6c1124b6180ea 0x75403784dd074e) (w 0x19341ae82650bd2 0xe9e05d802c84cb 0x12e43b88aa70eb9 0x13762418bdf0ee2)) (q (w 0x1d3e3c5889b0e9d 0xb254dc3291669 0x8ea016c0cd04a6 0x4b44af40cd850a) (w 0x56a129c10305d2 0x1ac3de4b3580f6 0x240e0358902973b 0x1e1a5d5c06b1375))) (q (q (w 0x2cb23c3c8a71116 0x9ec1a34b2d8172 0x2f8e2ee868097bf 0xdec2b982010891) (w 0x94304420190ea 0x18d4249869a8ae7 0x21d4100856f0856 0x229c56188ff1116)) (q (w 0x15d455e89448403 0x1245f0889f03ae 0x164c22284431306 0x46c43240498856) (w 0x14743ce88588887 0x192413186f08927 0x124e249879d1472 0xe941d0802106c9))))))) (q (q (q (q (q (q (w 0x3ac07185ec8c93 0x104e2098c008de3 0x1062405c1371015 0xdec4c0486588de) (w 0x24361bd890c913f 0x1d5255ec5431791 0x4f41724bc98c52 0x300608586e697e7)) (q (w 0x1eba235c06d08d5 0x165c31b47af885a 0xb24278463786f6 0x1e4a278c8ff13d2) (w 0x26c42f4470b8e16 0x83c5f947938f16 0x35606a8608841f 0x25a2304ca090bed))) (q (q (w 0x1ed44e587c3064e 0x20fc60a88569363 0xc9c29449e98c12 0x1ec43e5882d1413) (w 0x269a604c8231042 0xdec1ac49a788fe 0x2c6e58d8a0286b3 0xa92605c37b112d)) (q (w 0x1e8420c4c118baa 0x1464237847f1822 0x26c621f89b0983b 0xc9c617c49112d1) (w 0x27a64f4886118af 0x7e42fb87f912c9 0x27a4420883f1096 0x2dac3ee49b19362)))) (q (q (q (w 0x1f4c3e787a90ffa 0x30746048c1d1362 0x8e421585349363 0x2f0c29acc0b07ba) (w 0x1e0c593835d08fe 0x30443fa849106b2 0x1f143d587e303a6 0x26c460787e70fd6)) (q (w 0x11bc0a381270b46 0x146628c85d5178a 0x1aec44588ff0c6d 0x24ec261806500da) (w 0x269c3f8463786f6 0x194a4f4c9b1054a 0x27f2140c2810bce 0x133431b84030402))) (q (q (w 0x1eb439c89cb0f86 0x80621f87b90f6e 0x11bc23f85350efd 0xd6459384db06ba) (w 0x1d5426681d30922 0xd662d181270e92 0x221226dcbc11255 0x1c2424188970ebe)) (q (w 0x24ec1ff84030d8e 0x38c4b781d306f6 0x28ec0fd8abb01d6 0x124426e453580ee) (w 0x137603b896f0a6a 0x2f041b2868b0745 0x1ef42f488450d0e 0x1dc1bd81d1039a))))) (q (q (q (q (w 0x1da229ac113022e 0x14d457086378906 0x124449d88870806 0x1374401884f10ae) (w 0xd661bd835900ee 0x2b8426ec4830ed5 0x21343a581d300ee 0x1d9a100c20106b2)) (q (w 0x1dc4b783598906 0x80441f87b50e8e 0x8064d8851913d2 0x29b229ac5d50ea1) (w 0x1efc0e9807715c2 0x146429a85d510a6 0x120c3b142018402 0x14d2329c96f0a6b))) (q (q (w 0x17a460d453581d2 0x14d447d8bf704f6 0x1fdc412865300d6 0x20b4248874303a6) (w 0xe0c4434535903e 0x124429a811700c6 0x1d0c41482a5105a 0x20843d88823103e)) (q (w 0x20a42ea82010a32 0x1e8443240638402 0x10ac45d420188fe 0x39c3de83b3054b) (w 0x73c5288a008a6b 0x177c362879d0646 0x187431088ff1782 0x194e29a81530c2e)))) (q (q (q (w 0xffc20184830eb6 0x1f74248893b110e 0x1f1c3ea87d90402 0x1cec3e587a900ee) (w 0x1f4c3e887cf0ffa 0x18e23b851900c6 0x8063df8b910e71 0xf14400831f1255)) (q (w 0xba4363c29b0a33 0x21c42488b6b0fe2 0x211c429875118d2 0x1c26031820106f6) (w 0x1cf414d880113f9 0x2b9c2488b6b124e 0x1c245c887470e92 0x18c1bd82a70402))) (q (q (w 0x229c3be85488403 0x186430b86c91116 0x221c089853502a6 0x21c449d83ff0806) (w 0x209c3f8853d180a 0x1efc3b684cd00ee 0x211c408886310a6 0x804031848306f6)) (q (w 0x15262a987c28a7b 0x1b1a384c1191771 0x124438487ab05d6 0xdec3da87b70a92) (w 0x154c3cb87f48a93 0x1d72363c37b104e 0x209c3ef87ed0ca6 0x24ec20183ff110e)))))) (q (q (q (q (q (w 0x1e5c03b837b0922 0x194e03184830d8e 0x209c32987970fcd 0x14f4100854906f6) (w 0x1e5c3f4465380c6 0x14f42a488270ca6 0x8061bd80630402 0xa6c42982e90a31)) (q (w 0x1db429a897a8a33 0x24ec1ff84030906 0x14643a88077110e 0x21c42488b6b0fe2) (w 0x211c40888630f7e 0xdec03185d50b9a 0x229c5c642018402 0x54443086171666))) (q (q (w 0x2e443a58119037a 0x43c56541bd90ba 0x146606f80e712be 0x294429ec3ff1189) (w 0x19ec36281cf1536 0x188420188a70bbe 0x265c30b861d0c3e 0x2184248851902a6)) (q (w 0x6f43f582eb04a2 0x21343ca8859100e 0x1dc241876b1082 0x1ee442e8b910e96) (w 0x21742ea820100c6 0x16d42a941bd8402 0x24fc5998ace8403 0x23aa128c4910232)))) (q (q (q (w 0x1e5c3f145198646 0x1d0c100882d04a2 0x18c40f88291722 0x20a42ea81bd1046) (w 0x2962031c477037a 0x166459b81bd88fe 0xa4419388ca8403 0xd7402488c48a93)) (q (w 0x1b24379888b114e 0x1b1435e86bb0bf6 0x12fc1ee827704f6 0x218c40889f30472) (w 0x15240a384e50922 0x214c1f387d903a6 0x18c10088711052 0xc9c4b340498f7e))) (q (q (w 0x2d4c47982648403 0x1b24453868f0236 0x1afc540867d0c8a 0xf7436286bd0d76) (w 0x168c19389f3097e 0x99624888631022 0x31222a9c79f04a5 0x25a2329c1510c42)) (q (w 0x19143a781cf108a 0x45c25f86c50c42 0x154c3a880770ca6 0x21c424882650fe2) (w 0x214c431881118d2 0x124241876d0f7e 0xaba024c8471052 0x1bc0338267128a))))) (q (q (q (q (w 0x17ec35d81d30922 0x164c4c142658d8a 0x26f41ae8377040a 0x9ec13286ab1276) (w 0x19f42488a9b14c6 0x1aec45386c50c8a 0x2312102c4910986 0x9ec132c9830b26)) (q (w 0x19f453188a71536 0x100c25f86c50d76 0xb140a3820507fe 0x1244272881110c6) (w 0xa9c1f3882910a6 0x8142a487f0840b 0x1efc429806303a6 0x229c54d8264840b))) (q (q (w 0xd741bb82658cfa 0x1aac49d86c50d76 0x1aea133c4910986 0x14f2132c6c504ca) (w 0x1cac2618a5104ee 0x251c3608225039e 0x19cc33b867b114e 0x29443268c208a7b)) (q (w 0x99c1ff840304ca 0x1fc2132cbdf0922 0x21c43cf832704a6 0x152636084be84cf) (w 0x21c4248826712d1 0x229c0ea88ce84cf 0x19cc33d853d1116 0x44c13280770922)))) (q (q (q (w 0x99c3a880770ca6 0x218c408806309ca 0x21c43df88531052 0x173443882050fb2) (w 0x18a024c8470092 0x130a024c04909fe 0xf5c52e40638402 0xb0c5a58583143e)) (q (w 0x1eaa100c5b10206 0x802102c7c3064e 0x11dc024420185ee 0x4c00b8aaa8093) (w 0xf5c2568453001a 0x3a449281bf0862 0x13fc431426581be 0x27b4556426790b2))) (q (q (w 0x1486290851b03a6 0x2e5a29ecbbf05c5 0x5045194553811a 0x218c5d0886a8ca7) (w 0x1b441328c548d57 0x1e94556828f05a6 0x1eec42784cf03a6 0x99617587d505de)) (q (w 0x213c132852110cd 0x1eec3ea84310a12 0x1aac43182ef05d6 0x1fb441a886b09ca) (w 0x2e62132c74d04ce 0x1fb44358265096e 0x43c4af4265906a 0x1aae2188a9885a7)))))))))) (q (q (q (q (q (w 0x2b0a363c4891551 0x1bce28f851d16b2 0x1b1c37984ff10b1 0x1aae43186ab06ea) (w 0x74c45989011559 0x1aac13246c78a3a 0x1e6a132c7ed106a 0x176442446f383e6)) (q (w 0x173c4db884a8e13 0xaa23a7c7090bb2 0xa4433585fb0372 0x1d3c2ec87e68373) (w 0xf4404e474f85e2 0xf461e78532813b 0xf8e1f183e118cd 0x190c185828b0475))) (q (q (w 0x27ac62280bb0336 0xe52185c1b5082a 0xb92299c453096a 0x96c112405980b2) (w 0x96e0e98077137a 0x113c2c284f3099d 0x190e1f9856a89e7 0xe5227cc58109f1)) (q (w 0x5322c0c3eb0026 0x24d200fc151003e 0x118c243475b84f6 0x160c1eb4463887a) (w 0x1d9e0b9831a8ebf 0xe4c468845b0925 0xf84364888b11fe 0x5444ca86190c2e)))) (q (q (q (w 0xdec26684e5110e 0x43c06f831088b7 0x23423bfc15102a6 0x185c47a888b115e) (w 0x1e56074814d0c32 0x1e6e14881d31195 0x70c0e3822f01f5 0xbc448740fb846e)) (q (w 0x4400580150d72 0x2c00a86b9026a 0x282434c422f8022 0x5428485130d3a) (w 0x8de21980110016 0x8dc3bc82f701f5 0x8bc45287a70b46 0x71c17b8a0681f7))) (q (q (w 0x14a434e41c78386 0x1a6427f85090d86 0x71c377897705f2 0x8bc19380fb0f46) (w 0x2c00a88a50f4e 0x1fe42fb40fb8022 0x144c3ba422f9752 0x71211bc327045e)) (q (w 0x5435c82f117e2 0x1e120e2c0110016 0x1e9c0e282370a22 0x71c37780fb0f12) (w 0x71600a800b0022 0x1b7408d806f0371 0x250451d83250642 0x144434f822f0bee))))) (q (q (q (w 0x1a6435c829103f2 0x7145d082f905e2 0x1bbc07d87890f32 0x540058011038e) (w 0x24b207dc79f0866 0x1e420e2c29103f2 0x1cdc3cf80fb0a12 0x4d42998b9881f7)) (q (w 0x13542d641c78862 0x8de1eb8372845f 0xdce2cc85cd1439 0x7240e1853709c5) (w 0x72620188ea8387 0x115a219c659123d 0x171c2be854f072a 0xfac1ca44e38b8a))) (q (q (w 0x196654e88448a67 0xa4432a8c3d0cb5 0x1e460a08a248e6f 0x26a23ccc12f11f9) (w 0xd5452f47a58522 0x128c22747f986ae 0x12a40d5893090cb 0x225e2508b68910b)) (w 0x54a2b7c56f088d 0x293c1510a4e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51509329287318229683920247373133037572),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,153933305790469),(21,8412530502476195242009),(22,515044718533180521813973803150),(23,945868635180155013),(29,887310291930628229),(34,7261835529744121302002566739337220),(36,1139536063473451095),(44,7342659925882862485639),(49,572010485298888759),(60,178283314408939000453610389508),(73,1117003217700716560),(77,126035128835749417312296977),(78,9887945740058032709636),(85,56825896815999337094086789),(89,1216014784571498502),(94,837764099563708551),(102,837766849014022289),(106,1033125767164584837124),(110,1860056471401062422),(120,1148548762098712766),(122,118209647976595),(125,1335320),(144,8296352310013454361379438493581316),(145,25994340335139282386731012),(147,548888),(152,7261734054629727131314445433454662),(165,1261090910469521416),(167,1391626030229389320),(180,1148554258851373191),(184,8191340761509778399382),(197,21103644603738430964414112925221240876),(199,7674638251220450508936),(220,71946615422695656987404639681611186180),(221,1121500773102297223),(222,140204713115871),(223,140202162643094),(224,9408969982265559056532),(225,139103590449315),(226,572013781216305193),(227,8486470657789723353222),(228,17614238560735380225243086713983975468),(231,1333121018059104264),(237,10773348923201055662084),(238,732948758531360015135107252228),(246,1026915284316102788),(247,1026919682362613892),(254,17614360255192095367082413535133007911),(256,77682819084262886472065177),(257,93702598165064096694992915),(258,1144014372185038888),(263,1040435979809603719),(264,1035946123473518759),(265,1035923583082487942),(266,1035927981128999046),(268,15975159621249495613481),(277,38085074311363111413989420),(279,1711436584656085029),(282,9298172442926567202940),(283,8412661163497687777412),(284,6510329904),(285,102266259734690),(295,125355601207437),(296,4685936918815998140441),(297,100617461973145),(301,89464237222577361268318233),(303,886396201694690895436865437737),(304,1008906931979452512),(306,7181353014),(307,876646),(309,860289795288826018),(320,32038674262801896899411984),(332,1396163716931960851),(338,436900847009062982),(349,17614096554156082120614521895129235460),(355,999917328266600610),(361,6789226077373598957591),(364,828762948495523990),(377,101715093651496),(386,15975429841075831193626),(388,6493974569610130817159),(389,557140120699091449401897525384),(390,1153061707239088283),(391,9408654724793481052317),(392,828762948898046100),(393,1139514621721690274),(396,138551150149788),(398,279253416688271382),(405,119687567288493311217205314),(406,105015642783906),(407,1148522920622260386),(408,3984960646211910934569),(409,9445881521098123239623),(412,140204511453359),(413,454892702778392617),(420,80273342496835),(423,188022797295683),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,139103254085660),(433,11363649242107861958661),(434,1459221259950268420),(436,125908511432852),(441,140204712960188),(450,807160482324201356930176049158),(451,21542740062),(455,31133566412661804285370376),(457,13134644785966536564809),(458,1035941177416278150),(459,1035945575462789254),(460,1035945575865442438),(463,10920936384940078211079),(467,515045625780947561594479673489),(468,13209454080476299665487),(470,923348437818704008),(473,15053020595190753755202),(475,923326993851793540),(477,932334193106534532),(479,1035941177416278159),(480,986377388634980484),(481,328789163828781076),(482,3854113441943198152676959230550089),(488,1639370194458026028),(489,29140413972516),(491,14094540948),(492,1153061709319610556),(497,108211478892374324280942662),(499,139103724535960),(500,906280312266797301755026128942),(507,9445795937860856701104),(512,1585320401457242129),(514,118211593429015),(517,905324692319305875),(518,262472305868950137102397882384),(519,2951807853050911162376),(521,7637857366808617689224),(524,981897982156111924),(525,136354073288905),(535,1126026365982359730),(537,20737679485),(540,1035946125218201747),(544,108202661326193491427246103),(545,14647106643980540108804),(557,20937876489859058136833828505528745992),(558,1040432681274720431),(559,29319144656548039114235912),(561,9298167931629485654164),(564,163279154626568),(565,12101519016052702519301),(585,487322567291501352247799435107966036549698),(588,968389382095954055),(615,15436906723),(617,75320707457044),(619,2990405),(621,4685936917166730846270),(622,139103656787996),(625,5192928277476289123064483268444294),(630,124833028351988749761298454),(632,124825649622825273462874167),(633,9224398979630037090482),(634,1771072099553237975048),(635,131405062922374),(636,1071983719068778662),(652,2576128490155799620174094440710188),(656,563008784071827497),(657,169328750534692),(658,1396149973305188390),(659,693267278405405726601897902086),(660,3800484176835083935785),(665,1035942826683719814),(666,1182071540700682063875114361678087732961927189),(670,569514685130579030131716055190),(672,1135037413527748780),(676,28790497374),(677,1648386740299874350),(681,905324690440110213),(682,77078171616918101954863252),(683,1144045712428351662),(684,6789217068525882196125),(695,1540298698364862486),(697,1365185175439622160390),(700,1540278906014343187),(704,8486484173537817460935),(715,12618036865012607426579),(720,1144052860663316666),(725,1396172513025081391),(732,12618144960200965808201),(733,1720444884832075831),(734,4686035996358532849689),(741,3800421132487614603289),(747,139104932864184),(750,1751936540138848260),(751,3481897),(752,49183504813245866964854251157456994308),(753,30528992813381748808515604),(754,3449113),(755,1751958533056086060),(756,1823994134176776196),(757,3318039),(758,1842008532686258180),(759,99516138307731),(760,229256563433492),(761,38388006954235494054682697),(762,1769972931565568044),(763,108202661339699891323461673),(764,3449175),(765,3547445),(766,69825297047590),(767,6247229765881803170348101124898822),(768,3318029),(769,3318031),(770,3481873),(771,3547409),(772,31133566489232894025179177),(773,3252501),(774,19949194611138482535448580),(775,3318037),(776,1992356458997280194564),(777,140203236532407),(778,3514653),(781,2629913),(783,3514649),(784,3547417),(785,3318043),(786,2629917),(787,238718269987700756),(788,1143998427991883828),(789,3547421),(791,3252517),(793,1261055727171215367),(794,3252519),(795,139103522553884),(796,1396163717401862163),(799,1589797059492626440),(800,193520556679185),(801,9445795929614452318384),(802,3547433),(803,14352044320389790793794),(804,99143871148963304418385990),(805,1783483730447679532),(806,14942340130748496445506),(807,1819512527466643500),(808,1842030525603495980),(809,1148541614467727543),(811,194072191344660),(812,314468810091802611547632033836),(815,421967749342159458715783104809592705564676),(816,1157562004707196968),(818,4685909891718528278550),(821,3547447),(822,3579091728801498013704),(823,122060220711062),(824,1387164214124494889),(830,3547457),(831,3252549),(833,3252551),(834,112163609419941),(836,4685936895723636596744),(839,3449161),(840,3481929),(841,3514697),(843,80273342496875),(844,756685010740740136),(845,14610298737421724516418),(846,1026900988382969956),(847,900800198816596040),(848,1134987379439861884),(849,12282208403),(850,436893149219569672),(851,436900846740586518),(853,118209781948523),(854,12654930343813439741990),(855,1544804499565822014),(857,1143994578694602878),(858,311992929939422362203222278210),(859,963850593599782998),(860,819735405523927094),(864,3514721),(865,1035908187637710950),(867,3948067158065498464297),(868,3416421),(869,3449189),(870,3481957),(873,2941225),(875,32947139744644019507281964),(876,3481959),(879,487301963791058876397327453678848872620036),(880,3456759802610970293228846808983953707041439748),(883,684627416702812184),(884,1153061706232332450),(886,1008886589873487968),(887,810728206269186100),(888,15089733919008555704326),(889,2150098843603716459575852614696964),(890,1121496923267866772),(891,6247244621162274576897000062631940),(892,762603103169222970812420751366),(894,247727118509875222),(895,68915560935102388437680265),(897,69827176415294),(900,1157563659410440288),(901,14130701413051953504329),(903,262463237744567271133242507268),(911,936859236700397701),(917,193520556679241),(922,193520556646417),(923,93393320049403090404974596),(927,9298167933275330412680),(928,136354073264332),(935,9482761497894420947040),(939,16979877916),(941,24741763383304),(943,13758783636),(944,9408654726442077364369),(947,9298010288047657279635),(953,125357748822163),(955,118210788761747),(957,12101424440460393652249),(958,13134536697924534214661),(959,10331005444226245926920),(960,1116993323170717828),(961,13134545706772720951337),(963,124834577955048839111696463),(965,14942159953224739758086),(967,900803498021822473),(968,549710363957796167558135783569),(969,1002816059322052934992117514246),(970,31133049917337438513209366),(971,140754199961781),(972,123709488152729),(973,454897650916302889),(974,13208364209366677250121),(976,140204713124047),(978,34088551882774),(983,1540282755445891091),(990,15089828501747556081668),(996,77075810226508334890238102),(1003,208915598770235),(1007,1491011),(1008,756688860038086696),(1015,15101255863),(1020,9408807840581996822660),(1022,8486403092793753395252),(1024,8377090783557520657217196267331657),(1026,846777897163571333),(1028,125357748953220),(1029,1144014920800567422),(1030,436893149219553288),(1031,2150190453584585897409895756611588),(1033,136349240836228),(1035,1153061709319749822),(1037,14647012062339038109700),(1043,3800421130838347161625),(1051,12101519029247312207942),(1058,1819524075560099884),(1064,7268845915344198598789),(1069,208915598549069),(1074,1148541614467727558),(1076,14610298722576773791788),(1078,732949363068065805943653335046),(1082,12618036868861838114889),(1083,1121496924677243028),(1084,3579091732646768853000),(1085,18858385502),(1086,828761848849604741),(1087,1878056573507805204),(1088,1720444885033271358),(1089,1771072098453726347272),(1090,1013423726082072711),(1091,3468379737509561810952),(1092,1148536116574019782),(1093,3383639),(1094,2810185),(1095,3383607),(1096,2287643984011888607240),(1097,3416445),(1098,68726725288016),(1099,1013428127752904839),(1100,1153061708313116883),(1101,423386195406520339),(1102,1337624621243465764),(1103,99135717629532080812924953),(1104,1013432525396541492),(1105,1540282755446104086),(1106,17114521753),(1107,3383679),(1108,572025878663061559),(1109,115462211281029),(1110,1387137825643929625),(1111,1387154318519672857),(1112,539799287857172058024212349070),(1113,1612349146651205702),(1114,3416349),(1115,3121473),(1116,7674552683927042113669),(1117,436900846740586566),(1118,69825297104955),(1119,17114521750),(1120,13245226163519336554518),(1121,1148519072331514006),(1123,1148519072331612310),(1124,2892097),(1125,34088417640484),(1126,123709488251030),(1128,12618036865013211799574),(1129,1265541735216627734),(1130,1148554806459539606),(1131,122060220735623),(1132,140202162593927),(1133,1720444885033271351),(1134,572008833883742228),(1135,1715931938080702534),(1136,15101255830),(1137,84122639171612),(1138,1860020734655873062),(1139,756688860037414952),(1140,136349710721076),(1141,262470492037476332793191841836),(1142,9408839381174900383916),(1143,103366442524819),(1144,2302014),(1146,3416373),(1147,3579091736498750930966),(1148,118211594494087),(1151,3383655),(1153,1261030437598470149),(1154,1261030437329993745),(1155,1607841698397339686),(1156,1153061707440586912),(1157,140202833739929),(1158,99139185689483229163495449),(1160,2547774),(1161,136349240819719),(1162,4612235486722340921369),(1163,76169742915970285777748092),(1164,3121509),(1165,20737663098),(1166,563017027187671060),(1167,25502408829),(1168,124259512500402),(1169,905307647808536721),(1170,14899929238),(1171,1121498015665127448),(1172,1396185707164614694),(1173,3375166),(1174,69822679760934),(1175,8523849790),(1177,2629929),(1179,21542969466),(1180,563017027187785764),(1181,3579091732649990471688),(1182,1153061709319880926),(1185,13208364209366676987945),(1186,1992356458997481521156),(1187,3449129),(1188,27985420410),(1189,68727664812126),(1190,68727664812112),(1191,169328482099236),(1192,1603349094557589540),(1193,828762948898160788),(1194,12618144956902162448454),(1195,175930383720496),(1196,1396149973036736550),(1197,13134536697924198768681),(1198,572024229395677246),(1200,3514711),(1201,31133049903827740552118294),(1202,1396185707164639270),(1204,6510329918),(1205,8389607486),(1206,34088417640468),(1207,3726481016211514793992),(1208,1148555905367113890),(1209,24181209932205710035435528),(1210,1130504673687797908),(1211,16980582584),(1212,1787965337157812228),(1213,436900842579329032),(1214,9408839379524223475862),(1215,1261030437330010129),(1216,12101392913613734617113),(1218,846777897297813668),(1219,14021128846213328445508),(1220,8389492784),(1221,141303955308668),(1222,2531609),(1223,1144034165945630846),(1224,1121499673590669445),(1225,828761849185280148),(1226,2951807853050911178760),(1228,65894390187793823386845316),(1229,7674638256168252850309),(1230,2287612460463764455441),(1231,756683907134595081),(1232,18858385488),(1233,436893145997934600),(1234,1121500773102297238),(1235,1153061709319962807),(1236,34088551858198),(1237,140203706245310),(1238,1261038134985170951),(1239,30528070408622419048865812),(1241,1540278906014556182),(1242,1261048030589820950),(1243,8523849783),(1244,1148555359906676919),(1245,1261037034399662085),(1246,10920927384338228887560),(1247,34088551882790),(1248,62870636653085369849487502),(1249,25502392371),(1250,235303877386260),(1251,7674624745369370738828),(1252,89464237222577360865640473),(1253,9371909852130196578344),(1254,137454121574547),(1255,69827377766494),(1256,69827377766487),(1257,801727055402270867),(1258,1333088032240345093),(1259,140203706269883),(1260,21542740048),(1261,53331683164208),(1262,21475172369),(1263,1071983720075149383),(1264,76169374120719644240347284),(1265,14430011540),(1266,1121500773102297241),(1267,10920801280799883444249),(1269,936844940499099784),(1270,196271215165548),(1271,123709488226502),(1272,1387137825308483604),(1273,16980574414),(1274,14430027926),(1275,1117010917370028164),(1276,900799093062967305),(1277,1153061709118447806),(1278,27649646686),(1279,60150848751903525773131908),(1281,15237474527328594370598),(1282,6789217068524942598277),(1283,828761849185206425),(1284,4685936921012873895977),(1285,1153045214564835488),(1286,1153045214095081632),(1287,1153045214095073440),(1288,12618036865012607639574),(1289,828750302635278469),(1290,115458654150789),(1291,846777897163571353),(1292,21475205137),(1293,140202431144134),(1295,115461875736729),(1296,118210654806169),(1297,68915560935102388437721220),(1298,549700692145365843807141281937),(1299,74961075566961964667256977),(1300,1135011021691650204),(1301,1031424932129742981),(1302,1148544363783618662),(1303,1585320401457192977),(1304,905324690909896837),(1305,1148541614467727510),(1306,9482639864968206516360),(1307,8301827554674377588872),(1308,13208332683068834390054),(1309,255046176679795866753950859272),(1310,1720444885033402430),(1311,9445881505702812680354),(1312,140204444491960),(1313,140200014946457),(1314,1130533264211607716),(1315,77380587633839737786450082),(1316,279245718563225617),(1317,828750302635278483),(1318,8412697197792869286036),(1319,1026936177184374916),(1320,193522570109019),(1321,762603104460553606615871422470),(1322,1396149973036507155),(1323,9408956492909435797708),(1324,140204377366732),(1325,1148557009912447198),(1328,6510215216),(1330,13208332681418425950249),(1331,118210990350469),(1332,1153061707238965410),(1333,3121200),(1334,16980574236),(1335,1148536116574019785),(1336,136354408882380),(1337,1117010919182401686),(1338,139104865673399),(1339,423386198627786759),(1340,11437373169107428777991),(1341,118211594543305),(1342,62871559003799854209179781),(1343,6789217058628868055173),(1345,25503432811),(1346,25502392427),(1347,77380661420835825109229702),(1348,118211393142934),(1349,25502392379),(1350,136354073264285),(1351,15101255833),(1352,136353871487108),(1353,1720550988039798831),(1354,153941627314184),(1355,1134991228871409788),(1357,175930383654953),(1358,122408425186410819356295234),(1359,119688342092277903713206338),(1360,262470492148165809933201719312),(1361,2576128491667288936085707345477676),(1362,140204713033950),(1363,1153061709319749815),(1367,238710573137821704),(1368,115461875736723),(1369,1819512527466668073),(1370,208915598712877),(1371,732917934022602877949127720968),(1372,1612345298024325127),(1373,3726571094801937276948),(1374,1153061707439792191),(1375,1603340847884836932),(1376,968378385771675814),(1377,210015244607582),(1378,31133418946813199999639560),(1379,1612345298225651719),(1380,2621631),(1382,1711436586065633325),(1384,9445881505702410117273),(1385,12101501004952929615880),(1386,980554900497293905711952633922),(1387,1819630179841818665),(1388,855785096552431751),(1389,262463237929061735117369688068),(1390,208928685137965),(1391,1148555359436914878),(1392,238710573406298120),(1393,14094897809208564785231),(1394,1860091657988292702),(1396,9298167939327006572692),(1397,1153061709319471277),(1398,999917328870596761),(1399,25703735421),(1400,932341890627543180),(1401,69827377741886),(1402,269902968788186869195566759980),(1403,33551602663459632861003820),(1404,68725987065939),(1405,1819512527802261548),(1406,8412679160296561352741),(1407,140204712566957),(1408,8486470663288422318214),(1409,828750302635163783),(1410,101165338599559),(1411,108313439436965),(1412,828750302635262087),(1413,563003286044205078),(1414,9298059812248247607377),(1415,68915560935102388437680260),(1416,62870636653085369849487496),(1417,1121496924476006553),(1418,815243901531111464),(1419,12618036868861838041110),(1420,69520245219352135872135336),(1421,8377105639140408215795171444056137),(1422,1008926177124515936),(1423,973052910991602402545413726274),(1424,1544791303614152742),(1425,139104932520089),(1426,118210789040263),(1428,53332421566486),(1429,1153045214564786336),(1430,7674764365205163180177),(1431,1121509570268962950),(1432,7268863942938726662278),(1434,55616491349509745386070151),(1435,1153061709118496990),(1436,1153061707440578750),(1437,9445804952206936891567),(1438,1603336997177827369),(1439,7416419872881677353108),(1440,122060489285767),(1441,1153061708313141438),(1442,140754602811582),(1443,140754603188399),(1444,118211594543254),(1446,175925551816745),(1447,262470492037476332790507159556),(1448,1878056574447427625),(1449,1819630178432114729),(1450,175926021529617),(1451,1612420065151172678),(1453,16711950520),(1454,13245091046183726817305),(1455,1013411083510292628),(1456,1333105624627838993),(1457,1153045214095081617),(1458,1878069767647412269),(1459,14899929286),(1460,122060220809351),(1462,1117019166727536681),(1463,122060220784775),(1464,14899929223),(1465,118211594215559),(1466,11363649242107862130708),(1467,1261048029516054545),(1468,16710697027),(1469,14093884498192760496183),(1470,7563957791726800871560),(1471,169328482099220),(1472,77682818845547915690320020),(1473,8191322758109539254407),(1474,138003609215111),(1475,1153061706366836926),(1476,139102046814260),(1477,1153061707440586897),(1479,6789090952341408063624),(1480,140754199945369),(1481,69521425950599287018160262),(1482,122060489285782),(1484,122060220588185),(1485,1071983720074371111),(1486,123615875086324775648419849),(1487,1148518522240155798),(1488,17114800312),(1489,391847256133115929),(1490,1035949974515990728),(1491,950360688592978068),(1493,1261037035473543173),(1494,968375085693083795),(1495,2150190453584401461496005454520324),(1496,10920801280799883427865),(1497,9187293753571996409881),(1498,1540282755446136851),(1499,10920801280799883444241),(1501,100617461989529),(1502,8412539555860442194052),(1503,1035941177416278183),(1504,124826276812127629019258942),(1506,140754199961753),(1507,1153061709118447799),(1508,1143996227424518168),(1509,1135026966690889852),(1510,981897982156013608),(1511,76170591758966841065111705),(1512,1148557008100040866),(1513,140200551743650),(1514,1711537191580508196),(1515,28991823966),(1516,262474421489161483201370275844),(1517,1603338098971279396),(1518,14315123785353289572356),(1519,21475205161),(1520,1387164214124494893),(1521,1463706163987136516),(1522,136351724003460),(1523,31133566489237843035340822),(1524,136349710737540),(1525,1261055728110739476),(1526,136354543165644),(1527,15348154987922225438742),(1529,855784546461073543),(1530,1143998428126150782),(1531,3209972179398599802899),(1532,1117016417277452492),(1533,34086538346504),(1534,1148554806459515033),(1535,136901546721404),(1536,6678405983749633261592),(1537,3800421137435417001991),(1539,12101501001654192971784),(1542,16710942820),(1545,136901277843508),(1546,38387195238940657974698025),(1547,1117003218775326857),(1548,981897982156275784),(1551,1892424),(1553,67102135271651103980306574),(1554,1144051210052943944),(1555,828762947488784520),(1556,1121496923267866760),(1557,1148540514217820232),(1558,7674566190327542120583),(1559,69825498636350),(1560,1387137825644060713),(1561,9150274191577006022788),(1562,139102046715944),(1563,1261048029516038161),(1564,136901278089268),(1565,1144051203006300232),(1567,1130507972356915350),(1568,1540300898059345987),(1569,8191286718314249896081),(1570,8301967182756507205777),(1571,62568921720526574835605640),(1573,3468379728163712974868),(1574,175926021578769),(1575,6641535013599545688116),(1576,1441321209106374676),(1577,391843407707971604),(1579,69825498636343),(1580,122406174444905658178486278),(1581,16980574304),(1582,16980435040),(1583,1387164214258737193),(1584,391843407708004377),(1586,3468379728163981434902),(1589,1117002668414541833),(1591,1121476580557750344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733144,get4 s2733144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f2462c1010879 0xb0c342c3d70d0a 0x224c4e18670919f 0x224c5ea48f391ea) (w 0x15b42d448fb91ea 0xeac5fa816091fb 0x2e0401e84e10402 0x233a100c2f71722)) (q (w 0x285c270c5830a22 0x7e45f348cf85ee 0x2c6428887f5105a 0x20f427f823310c2) (w 0x43c4f0831b0852 0x5840c4843d1442 0x2c3c37f8a05007a 0x1f0c10082f710ae))) (q (q (w 0x142446782b3049a 0x8de11b8a1e8403 0x1f7431485130401 0xace40582e08403) (w 0x185c24588ff0925 0x54444383ff0806 0xc6e1bd84e5132a 0x21c2314c51310e1)) (q (w 0xb4c3fa46ff89fe 0x20b403b85cb0636 0x1e9c284851110ae 0x10c441e884b1032) (w 0x1f0c5838755087a 0x93415a82b916b6 0x93643886ff10c2 0x221a15ac58b12d5)))) (q (q (q (w 0x21e215cc48f06ee 0x2c1c21e42d380ee 0x20f4015843103d2 0x172c416431b8f86) (w 0x13fc28887a790c2 0xbac3fa87c31017 0x20b218dc2b70636 0xc6c3aa48798a22)) (q (w 0xaf218dc7dd0402 0x13fc43044e189c2 0xb3c4e18bfe919f 0x224c44788cf03f2) (w 0x37c0a686190c2e 0x1f74438811909c2 0x14406544e18f86 0x29241598731009a))) (q (q (w 0x14242b38569049e 0x1acc06f81bb063e 0xa6c4c88797057a 0x1d545d984e10fea) (w 0x93418d88ef0f86 0x21c43ee82010c52 0x10c4405883c849b 0x1fd443c839b0d0a)) (q (w 0x1f0c5ad82eb056e 0x1d54314824d1096 0x80643887dd0402 0x1dc2126c50903dd) (w 0x72c03b847915c2 0x93e3aa88790f86 0x114c49283f1131d 0x1dc408784710902))))) (q (q (q (q (w 0x18642188ae102a2 0x23ec43942b380ee 0xade57087710906 0x1f0c03b81cb0566) (w 0x21c43aa8511105a 0x1dc0e582b68567 0x1d54288882d0f86 0x2b5426242b790e2)) (q (w 0x38c08b89790637 0x1af40a981511376 0xacc41e82b70c32 0x1f0c03b881910d6) (w 0x212c3aa8511105a 0x322127c871049e 0x1af2159c0bb082e 0x23ec5f742b791f6))) (q (q (w 0x262c28888cf105a 0x10c40878589107a 0xf421e81610852 0x9340e581010062) (w 0xa9c12644e1854e 0x18a62578b94849b 0x202e20489d913b9 0x317a480c1a90e62)) (q (w 0x309461d88610e6e 0x7e41bd8962921f 0x57408788cf1263 0xa443e1890f1202) (w 0x20f400d82f10fea 0xf4080843d0862 0x6e270824d0062 0x138600d84771095)))) (q (q (q (w 0xc40b2874f1415 0x263c254824d0202 0x13840d5847508da 0x28d200dc01b1096) (w 0x93a126c1010062 0x2bea00dc8710036 0xffc47b424f84fa 0x234c0a844e1891e)) (q (w 0x10f2467c06503fe 0xe6218803d0072 0x21c410085130035 0x11b423a85808037) (w 0x11a44de403d8996 0x11c4006420180ee 0x3a415744698902 0x234e21a8ab08b03))) (q (q (w 0xd1c1a0825d0455 0xd961e483649203 0x2312487c49b1729 0x7e448348c586d6) (w 0x1cda483c4cd0f06 0xa44338890706c2 0xa44074896c920f 0x10f42648850926b)) (q (w 0x12ec384858890a3 0x6ac0b2493f8bae 0x36c3428a069283 0x2c240b283530756) (w 0xeae50f84c902be 0x10d41ab84c91611 0x2e9c42843ab8756 0x194a126c3ab049a)))))) (q (q (q (q (q (w 0xb5449243ab8afa 0x174452083ab0b8a 0xef424343ab8946 0xe240064653876a) (w 0xf5420c48519332 0x10624afc46107da 0x2284265841508da 0x258e2ec81ab08ea)) (q (w 0x249c4b3caef11b5 0x2d9c3e64983828e 0x1b244498986931f 0x26461cc83ac930f) (w 0x1b3a4cbc3370f89 0x142402446cf8d82 0x304c1cd85131333 0x268461b49b18fb6))) (q (q (w 0xdd44ca49a18812 0x10c4492844f021e 0xb4c202893a937b 0x432169c9bd0912) (w 0x10e41ca8a4d000e 0x101621884531692 0x13bc0fc81410f89 0x1f4c3e884cd06ea)) (q (w 0x43c4da861711fe 0x13fc284846f080a 0x1ea4609839b028e 0x1f6c4d887cd0a26) (w 0x26f624484be8873 0x18843628439089e 0x11bc202810f136a 0x51c21884ff0a12)))) (q (q (q (w 0x1f34609839b0fb6 0x101628987a91362 0x1f34202812f0e75 0x2d245c444059362) (w 0x1f343ed8431080a 0x50417d44059362 0x120c2024439825e 0x2d7427744058fb6)) (q (w 0x107420c49b1899a 0x11dc3e749c3882a 0x1ea2202c7db080a 0x14243e849d98a26) (w 0x113c29984ca93d3 0xbea44bc4a1112e 0x258c1d58a018a26 0x270c5b1871a8757))) (q (q (w 0xd1c3d4890f04fe 0x1f1433e82ef0282 0x1f7448f89b70e0e 0x21921d5c4050756) (w 0x243e2be8b8509ee 0x5ec4714a078946 0x287606d858491c7 0x28d650d8b410729)) (q (w 0x25e2524c14108ad 0x2e5252ec06d00ca 0x22644444a5f825e 0xeae1d5858894c7) (w 0x265a540c46d0f9d 0x2a044e149978232 0xfac53149c38f9e 0x15742e043ef87de))))) (q (q (q (q (w 0x1f122aec95f08ca 0x257c5ca8141136e 0x1f64202855d0fba 0x2a06449891e94c7) (w 0x124454cc4c10d7a 0x270c1fe8a630f9a 0x1f64202855d0fba 0x2dec5e287c48abb)) (q (w 0x1aec453873b080a 0x157420b841894c7 0x2d541794aa987aa 0x1f745c38589063e) (w 0x10643628a630cfa 0x1f641ea89c30aba 0x270c1fe84c50e76 0x298c554871a94c7))) (q (q (w 0x10641f5895f131e 0x1dea4c7c3d50aba 0x149e03b86330a4e 0x5ec3e387cb13b2) (w 0x1a3c3628621090e 0x2d9c3e684c50d7e 0x12ec2ae841907d6 0xff44af85a307aa)) (q (w 0x1f6420289c3131e 0xf542ae84190822 0xfac5b344118ace 0x192633f86488abb) (w 0x126e1de849b1749 0x19fe25784b50831 0x2a92211c4231715 0x30b23bdc54f0966)))) (q (q (q (w 0x6943c8495f80f6 0x263e2b380d08f23 0xb82208c4110995 0x28524e1c2a30276) (w 0x22943ee4a158202 0x13bc29781fc94c7 0x23fc55f83931516 0x1af435d86c91126)) (q (w 0x9fc1c741fd899a 0x1bec57282e2871f 0x2efc4b3891f0f8a 0x10142c684ff0a22) (w 0x2d242448a631306 0x1f64202892508a6 0x10e24c1c431025e 0x10e62c489250a26))) (q (q (w 0x37c5a484611499 0x21ec4da8153021e 0x14243e587a900ee 0x1f3c21885110a26) (w 0x12244c1873b0756 0x26f43e744398872 0x1dc54a83d6937b 0x188428987a90cfe)) (q (w 0x10c43e589bd0d8a 0x260c39d84390bb2 0x41c627467f8a22 0x1c6c0fe8734937b) (w 0x12340a0873f0f8a 0x293c0198037139e 0x106442883dd0f96 0x168c3bc87d50f8e))))))) (q (q (q (q (q (q (w 0x10e42ec87cf080a 0xd6c1eb83750fa2 0x1bba0fec431087a 0x2e942c2836b01b6) (w 0x10f40fe83bd08ca 0x2d9c26787d30862 0x7f633f892516e2 0x26f432985111749)) (q (w 0x168c33f8b7103fa 0x7f621c85d9080a 0xd5212bc2570a81 0x2d9c5b8892501b2) (w 0x13fc28481fc81b3 0x98e131864e83fb 0x12fa0fec1fd0fb1 0x12dc3ee4419953e))) (q (q (w 0x4fc5c1443983fa 0x171c16a8a0088cb 0x24945d084f70b0e 0x260c3ec8b6716e2) (w 0x1d4a0fec1fd0fba 0xf8a17cc7c105f2 0x12443c343df87be 0xc1c124826a87c7)) (q (w 0xf4426b83648493 0x916014824509aa 0x2482135c4e50925 0xc5c16043078876) (w 0x9dc11543d183d2 0x10ee2e8879684ef 0x124e23684751799 0x19c226ac0f91801)))) (q (q (q (w 0xf2c47544d791ea 0xd1c1a085ad04ba 0x54a33fcadd1516 0x18cc4bc46ef81d2) (w 0x4ac59a47799206 0x15b45ab85c88f0f 0x90c2d349218b16 0x11d43a04983867e)) (q (w 0x22dc48f49bd88da 0xcfe193833f116f 0x297a04ec2470139 0x40c26a4247895e) (w 0x28060d68c4489ab 0xfba52fc5cd15d5 0xfb42ae43ef8966 0x157628e8af687db))) (q (q (w 0x2892022c2910089 0x40c11b4a25834a 0x13861bb84e0846f 0x2fda4cec27f1339) (w 0x12a41854a6381c6 0x233e08a88ce8617 0x28fa33fca850cfd 0x10541fd4a85865e)) (q (w 0x28a61168a28952b 0x1362552c58f0b51 0x17645c84aa9847e 0x128c5b44aab8f96) (w 0x2ac61ea8a0c955b 0xd961d283650745 0x5c625881a302e1 0x1012565c36f007d))))) (q (q (q (q (w 0x145c17d4acf9722 0xe245b34ad59482 0x2b9e08789a895cb 0x1dbc23d8bcb0c52) (w 0xc9c1488ae5126a 0x2b544394935894a 0xa9c0a382c5126a 0x171c0c88896926b)) (q (w 0x113c5b484f7165e 0x141c25185d11466 0xb1452082fb0862 0x1d4a44bc147054e) (w 0x24d444b4ad5914a 0xfbc0c884ca912f 0x11b427b8bcb0b8e 0x24945b882c708ea))) (q (q (w 0x128c2e887a316ce 0x1fcc56a8897080a 0x281c428844e858f 0x17142e3857d0b3a) (w 0x128c2e88a4105aa 0x1e8c2518925058e 0xb561ea84ca858f 0x2492163c475058d)) (q (w 0x1f6c252829115ce 0xb1c439832705ea 0x1f0449f82ef0fe6 0x225e23c876e87df) (w 0x20ac283885f0f2a 0x46417a87db0a2e 0x1fcc1f7883b05f2 0xbbe3e0893f05de)))) (q (q (q (w 0x2f2a17cc4ff10bd 0xfbe24f84a908ea 0xbe63a985cb05f1 0x132c23a84151795) (w 0x12ec3a781ab08da 0x24fc17782f907de 0x28341f58bca85f3 0x6ac3cc82471562)) (q (w 0xbc417c87f28a0f 0x20ec11a882b127e 0x132a11ac46d0a0e 0x1c240d5823507de) (w 0x43c46642358976 0x144424d8bca87df 0x1c2427f8475141e 0x144441545078976))) (q (q (w 0x141c41d82f90a2f 0x217c2e5882a8a0f 0xb1c41d84ff0a22 0x131c5b342c790e6) (w 0x199c36c84ef06ea 0x21540fc84cd05a2 0xfbc27f850910be 0xc9c17c883b0862)) (q (w 0xbbc16382ef0a0e 0xb1e28b82350ea6 0x11217cc07109e9 0x198c47a8b7501d6) (w 0xb3c33386d90bbe 0x2f1c2bf88c6808b 0x1f6c4b7889687df 0x20ac03b87090f2e)))))) (q (q (q (q (q (w 0x215411a875305de 0x8d625d82c70fe6 0xc42163cbe306c9 0x142411a42ef85d6) (w 0x23448b42358a22 0xa9c4c58ace811b 0x167425885c489eb 0x1c26289886e8a0f)) (q (w 0x2a5a1ccc5010731 0x57c0b2874f94fe 0x8dc2c18a228f33 0x21ba27ec50509fa) (w 0x1d3c0af47db85ee 0x212408181ab1282 0x40c3cc474f8fb6 0x102c04647998fb6))) (q (q (w 0x2360818161167e 0x2d4c06286030165 0x1b1433e860716aa 0x9fc47b84c306fa) (w 0x262a059c07509c2 0x20ac58680b30922 0x118a059c72f10ce 0xdac28286531322)) (q (w 0x1d3c25d8b910166 0x55c095810f0352 0x1f0409687f3152e 0x40c097883b0e12) (w 0x2ce43787990346 0x40c50a8031174d 0x217c60a84f48817 0x20ac437840b09fa)))) (q (q (q (w 0x2cc3a78161011a 0x1f6c08187090f82 0x23412987f2811b 0x91c574408d8f46) (w 0x68c046883b0862 0x1d3c25d81030f32 0x2ce0d48786811b 0x25ea205c29b05c1)) (q (w 0x2e740a9446380ee 0x14443ec44f5829a 0x2622282c7cb09fb 0x242a301c27b0a5e) (w 0x162c4dc46078842 0x26041178bb08e13 0x19dc449868f128e 0x1c6c4ee827f0cea))) (q (q (w 0x11d4450422f835a 0x15343ce87d28e37 0xddc569474f8a86 0x1f142e58c388f0f) (w 0xa5c4d447999826 0x222c4d982cc852f 0xa2c06642cd911e 0x1cec1178404819b)) (q (w 0x1ff428987a912c6 0x14243e8839b09fe 0x304c2ec871b0822 0x1f342ec83aa845f) (w 0x161c543422f845e 0x10c406c8a4e8757 0x13f421c81fc8823 0x3843c98ab283fb))))) (q (q (q (q (w 0x149c0a98a8b068e 0x19f431088930d1e 0x131436286bd0d7e 0x1f1c3ea837d073a) (w 0x1dc11787cf080a 0x44c3bc832a873b 0x54c4da860d0a6a 0x1f3c3e387d50c66)) (q (w 0x28e221cc077045e 0x23fc5458597101e 0x186430b88931116 0x1f4c30183610872) (w 0xffc28484ff0fa2 0x1f541ce86a50806 0x10140fe87cd0f8e 0x304c03b822f0f9e))) (q (q (w 0x29ac566439d93b2 0x27443e7443984f6 0xf8a27ec405045e 0xf8e339867b0d82) (w 0x13f60fe84fd0f99 0x23fc61f874f0b85 0x1a2c0f8810f132e 0x1dc4c089b108b6)) (q (w 0x144428287d30ffa 0x13f43ee85cf09fe 0x1f343cc839d0f8e 0x10140fe85130f52) (w 0xcac25f439d93d2 0xa641c984fd92f2 0x1b6c33586c90d82 0x7e42fb86dd0daa)))) (q (q (q (w 0x1f3420287c70faa 0x1bc11787cf03fa 0x133428887cb00ce 0x173c4e887dc80cf) (w 0x19c3e28bc50a0b 0x142427f87d10fa6 0x1f341ce873b080a 0x276411787cf03fa)) (q (w 0x15dc4608a6480cf 0x27a2293c9310aea 0x1f3434588ff1472 0x13fc3e981f903fa) (w 0xe7439d82f3124e 0x1f3428285888a6b 0x8bc3e7840503fa 0x14161938340845f))) (q (q (w 0x224c11082450b59 0x17dc36e86d50c8a 0xe941d185090fa2 0x13fc3e987fd03f2) (w 0x249c28887cb0a6a 0x1cec033822f05e6 0x10140fe87cd073a 0xffc1bb893a80cf)) (q (w 0x8be24582a483fb 0x271a122c919157d 0xffc26142a5814a 0xe7633f84c486ef) (w 0xe965458add1201 0x1016224801f17b1 0xf2e25e83cb0b49 0x266a25ec3250bcd)))))))) (q (q (q (q (q (q (q (w 0x1f6229ac34704ea 0xfd41df406780ce 0x161e2538a0a877f 0x21a22d2c2e90621) (w 0x183c0778639064a 0x940ed86310c5e 0x179e2598a5683b7 0x29fa307c1c100cd)) (q (w 0x2e44033415782ae 0x20e0418b028c5f 0x1bba022c1f90089 0x30c2318c8ad131a) (w 0x14443a146399236 0x1c6e21985808d7f 0x2e52022c2910089 0x2cc44f1473b895a))) (q (q (w 0x1e6625a8a488e9f 0x6660ce83f90331 0x19a1fcc38913dd 0x2dc139425384a6) (w 0x2343a940b78416 0xaee07582ba8f47 0x212215bc2b7097d 0x40c12647a9846a)) (q (w 0x1cac4dd84fc849b 0x23cc30c86bd0c66 0x13f60e98a6300ee 0xb4a3e2c8f30ce9) (w 0xac03342d380ee 0x1f1e28887e28057 0x1f2e25f872b1539 0xd0411587cd95ae)))) (q (q (q (w 0x19ec362852304b6 0x187c31088f50bbe 0x1dc3ad86190c3a 0x1f3e47a852284b7) (w 0x23aa12ac2550a81 0x2bec4d443038606 0x1f462348a4e8a83 0x187c449867b15b9)) (q (w 0xc8414b47d38c32 0x4741be8448852f 0x25b4012844286fb 0xb143ef88cb1352) (w 0x942f447d58522 0xaac5f08afb023a 0x256416782990552 0xb143ef866b0bf6))) (q (q (w 0xa4410c47d98522 0x1f6e383891e8433 0x9345c847dd8432 0x19a126c06705ee) (w 0x13427c474f8e9e 0x13e60978a88809b 0x3423fec1a912bd 0xc9c3ee45638ac6)) (q (w 0x17be2f780668fbb 0x169a081c10300cd 0x92c057486992a2 0x185a064c0cf0192) (w 0x1a1416040dd81ba 0x92e2e088990afe 0x2b2244bc10900cd 0x26341b148a18cfa))))) (q (q (q (q (w 0xd8e075806d1376 0x7de08a81f70401 0x25e4460c35d0d35 0x23de193896c919b) (w 0x2b6a480c4891249 0x1e6c0fb80e30eb6 0x1f7c03b89af03a6 0x7de1488363058a)) (q (w 0x17ec366870710d1 0x171a154c2a90cb6 0x128c2e885c5121e 0xbd617a80668f37) (w 0x23da434c3270f49 0xc8425e48f78522 0x243e2ea87c0897b 0x266a48bc12f0e71))) (q (q (w 0x1cd413987190322 0xac452385b30aca 0x16243ba84f3053a 0xac628887b10a12) (w 0x301a279c0cd1335 0x15aa2b2c719133e 0x166c2b280cd0b5e 0x14cc1df84f70562)) (q (w 0xdd43ba85110f62 0x243c48b844b09fe 0x1b1434a844d0b46 0xac602b81390d32) (w 0x112e38c899f08bd 0x2d9a10ac0550429 0x178a01ec4ff007a 0xfcc49e444d83b2)))) (q (q (q (w 0x1ce222fc4b31112 0x13de06f88e717d6 0x310a2b2c80500cd 0x15f421e459b8972) (w 0x132c25384928b5f 0x16cc20a84928b67 0xe261c484f88b67 0x14ca22ac13908a9)) (q (w 0x2944e080c7009e 0x2a9433f40c7877e 0x32c284825689f3 0x1a6212bc0cd0ad6) (w 0x10c41eb802f0eee 0xbc02583ac805f 0x29bc5e689f506ce 0x267a017ca1b0862))) (q (q (w 0x1eb408c845b035a 0xeb627f87b90f82 0x178e19b8b450925 0x19fe2a88b3b0b85) (w 0x29a22d5c5ab0c95 0x12dc5d24777896e 0x20161da84ff0a22 0x8cc28585a1085d)) (q (w 0xa3c1728211177e 0xc7c3ed85fb0556 0x27d4492848911ba 0x13fc47b87ab0282) (w 0x20143e183b9076a 0x10c41eb80df0f82 0xc7c4d282048423 0x122458a813f12ba)))))) (q (q (q (q (q (w 0xed42188ba507ae 0x20143e1858d09fe 0x234c34c423380ce 0x10c41b38a6711f2) (w 0x1f0410880670466 0x10c00e80788423 0x5fc0a6815301ae 0x1e6310862b0306)) (q (w 0x1eac08788d51395 0x1b045f5814d097e 0x1ecc33b867b0bca 0x1b1424784be8467) (w 0x2ca431087d311d6 0x1eac08c832109ee 0xd1c18f825d0376 0x2c5439c82330682))) (q (q (w 0x1eec3d680df11ce 0x1d621b3c0670f66 0xbbc3d543b98902 0x1012177c10f0232) (w 0x1aec310888b0f5e 0x2ca43dd84bf0d8a 0x19c1e3836705de 0x10163d984ff0f72)) (q (w 0x1712217c5110f61 0x7041a0831f0b9e 0x101424489cb0902 0x19c3e083c706ce) (w 0x8f451f41c18422 0xd0418f8afb0b9e 0x19340e082eb0f56 0x101424489cb091e)))) (q (q (q (w 0x1eec3d682ef1652 0xd9c03387b30eea 0x7063e083c70422 0xd0458c85cf0409) (w 0x285c24089e11452 0x1ce41798b910ebe 0xd9c03384ff0382 0x7063e083c70422)) (q (w 0x2c643d58b7b0cc1 0x285c24089e11452 0x1ce41798b910ebe 0xd9c03387b309fe) (w 0x229c3e083c70422 0x16a2202c1c10ce6 0x1d640708bd90ade 0x1ee459483c70f76))) (q (q (w 0x8443d987c109fe 0xbbc0a6801f0902 0x222c44985e5080a 0x70433986750cee) (w 0xf1c3e0806706ce 0xdda0e0c2110f66 0x744bc4377891e 0x60c08b81130656)) (q (w 0x18540a68153097e 0x17c44e286190d7a 0x17c430c401d81d2 0x1eb400e83b8880b) (w 0xc0a27bc3c70f76 0x974245848f0482 0xd1c25f818302fe 0x19d435e86150682))))) (q (q (q (q (w 0x2f12120c5f1138a 0x9041dc43038b9e 0x16861e387bb0f5a 0x2ff43d582911805) (w 0x1eb445d832b12f2 0x1f0c27f87b90f76 0x122c4a5462b93a2 0x18ac5ec86618b1e)) (q (w 0x1ee43dd80e501da 0xf5c21483b909fe 0x1ce41e380df0ebe 0x7043d985a109ee) (w 0x60a0e0c2110f82 0x1af430a84c5079a 0x1d6412085f1138a 0x1eec3d688e701fa))) (q (q (w 0x2f32108c0df0f82 0x4cc120cb49095e 0x1ecc21887e116d2 0x2492108c1c10422) (w 0x19a120c4310482 0x50458a87ab10d2 0x4fe120810f027e 0x245418f86d51241)) (q (w 0x1d6414889a90be2 0xdd408387ab00ce 0x3640878141162a 0x12dc4928b7116ce) (w 0x37c27f87b90eea 0x70409f87c30e72 0x19a09fc7c10422 0x173c2834241934a)))) (q (q (q (w 0x19c1198341063e 0x1e438343b981be 0x1af41ce872b0c82 0x17c41d780798cea) (w 0x11c43ac83b9003a 0x1ecc3dd87ad08b2 0xec403c43b981be 0x67a00ec01d0be2)) (q (w 0x1eaa03cc1a1030a 0x1e418f83371746 0x41c07b8699017e 0x1eec3d6801d0eb2) (w 0x1e625c83dd01be 0x6840bc85cf0619 0x2fc1198341063e 0x19c0848b1501f2))) (q (q (w 0xee45e684b900f2 0xd9a03cc0df0f66 0x740c184c5079a 0x37c3d987bb0f5a) (w 0x18843628619116a 0xd9c08483af0eb2 0x7606f840500ce 0x1e407bc9d10f85)) (q (w 0x1ecc00e814d021e 0x84439c813f01be 0x255a00ec1c10f82 0x264c542407984ea) (w 0x4262e782eb0536 0x4fe5a285071799 0x167439d8a1d0d31 0xbc2678bcd071a))))))) (q (q (q (q (q (q (w 0x10c41b48a6f06d6 0xef42568a34805f 0x1dd42848410830b 0x95c2cf85c08423) (w 0xfb43ba844b0b9e 0xcc1fa83f3021e 0x12cc21888890422 0xd6c0c28bcd037e)) (q (w 0x744f1802f0f62 0x2e42108c4ff0382 0x95e03382338b9e 0x2f340df8211122d) (w 0x70427f802f030a 0x1eaa017c01d13c6 0x10c457681bf936e 0x118425a8bcc8423))) (q (q (w 0x7043e08211061b 0x112a017c02f0f86 0x1a6401980370e7e 0x2dc45d2810f0272) (w 0xbc39c830d124a 0x70425d84ff0f62 0xbe00e89e306b6 0x1a6442880db060d)) (q (w 0x1dd44928b7116ce 0xda41b584cf061a 0x70427f89e3005e 0x12e407b402f803a) (w 0x84614f806681b7 0xbc3d980db0f81 0x36e0e08461179a 0x54a14fcaf91175)))) (q (q (q (w 0x163c4a5430d880a 0x14b4203889486cf 0xe362e78b4486d3 0xe342e0831f0569) (w 0x2c2c4e5854f0b9e 0xb3433942b58f66 0xc7c1bd83af8682 0x14442e287ab0f62)) (q (w 0x1dd42ce85cf0212 0x2f3407b84ff0f72 0x4263d982ef056a 0x2bcc18f89e50409) (w 0x1ce411987c31396 0x16aa084c0670212 0x15c42c887d5111e 0x25ac3d5823d0ce6))) (q (q (w 0xc7c19b8bd30682 0x1dd43dd85cf027e 0x42407b84ff0f72 0x7401780db0f66) (w 0x25b200ec7c10382 0x141a06dc96b0ae2 0x3a462840f7866e 0x4fe18a80668213)) (q (w 0x19a0e0c1e700cd 0xbdc03341df83be 0x81615f806683cf 0x19a119c87d00cd) (w 0xbac03342b5857a 0xafe1608066857b 0x432160c2c300cd 0x414033410d854e))))) (q (q (q (q (w 0x3e607c8066820b 0x19a07fc0ff00cd 0x78c033410b8216 0xb0e173806683c7) (w 0x19a173c2e900cd 0xa74033429b8536 0x7960f28066853b 0x19a0f4c1e900cd)) (q (w 0xa9c18041eb83d6 0xbae15382fa85d3 0x7ba177c2a705f9 0xa9c18c41ef854e) (w 0xbee18b806685ef 0x19a17ec98500cd 0x21dc03343018622 0xc5652180668623))) (q (q (w 0x19a18bca1f00cd 0x264c03343199442 0xee64f080668763 0x19a189c31300cd) (w 0x3d403343bd940a 0xfb657f806681eb 0x19a1fac77300cd 0x156403344079156)) (q (w 0x6ee0dd80668823 0x19a22ccb3100cd 0x254c033446194ce 0x13de3b080668967) (w 0x19a2accbbd00cd 0x23b403345a19456 0x18ae5e880668b57 0x19a187c30f00cd)))) (q (q (q (w 0x1dfc03345558aaa 0x1d7e3cb80668e77 0x19a153c2a707cd 0x8dc03343e7942e) (w 0x1d864778066846f 0x19a21dc43b00cd 0x135403343d187a2 0x102e205806689ab)) (q (w 0x19a046c08d00cd 0x2e9c033477392ea 0x1dfe5dd80668eeb 0x19a3cbc7a300cd) (w 0x55c03345a58b4a 0x92e125806682af 0x342033c2b100cd 0x1cc37742b1883e))) (q (q (w 0x167c14e85848ddf 0x16162188a6e853b 0x1de22cfc0e11135 0x1e8e2cf881110f6) (w 0x22b42fd87070b59 0x144440947ad8ae2 0x14441fc89bc8f5f 0x1a2613f868887f3)) (q (w 0x23fc165857514c9 0x1ee61218aa88597 0x12b62ce84ad0b81 0x196c39b86cd0ef9) (w 0x19d435e87cc8f77 0x1f2a3e6c8f3103a 0x2b5c2d487050d82 0x1f32382c58d116e)))))) (q (q (q (q (q (w 0x1f363fd88350a22 0x1f343eac5091061 0x20e23e6c8390f66 0x253a3edc83309fe) (w 0x843c147e18e6e 0x177c36680218442 0x7e462f865b0e6e 0x196c5e287e48cb7)) (q (w 0x20cc3d98afd0bb2 0x20e4289883109fe 0x196c3c4824c8cb7 0x93641c85091072) (w 0x293a32dc5131071 0x12f45ee4435886a 0x1b362ea862e897b 0x20e43c1c5111039))) (q (q (w 0x13042048782900b 0x20e41a3867b0d82 0x1ecc0d4872304fe 0x1306126882f0cb6) (w 0x196c3c487cd04a5 0x2b423c1c24d105e 0xbc43c1883d0b9e 0x130626084891072)) (q (w 0x20e44db8ba11079 0x2ae23c1c4c10fca 0x2d94167865f0ada 0x17c447d81d10b52) (w 0x224c3c181e70522 0x19cc33a888f11fe 0x13043f281f9068e 0x13fc41987fb106a)))) (q (q (q (w 0x6a4391827f1072 0x2072167c65b0f66 0x20c44a3850f176e 0x9fc4ee833b0cee) (w 0x13fc41981f90522 0x20e417881e70fca 0x196c3d981a90e46 0x20e4167883b12ee)) (q (w 0x13065918838859f 0x20c426687bb18bd 0x13fc41988050a12 0x1f9432d87b31072) (w 0xc0c41c44c18982 0x2564190825e8a1f 0x14bc32a888f11fe 0x1f940fc833118be))) (q (q (w 0x13fc41988310a1e 0x1f3441e87b31072 0x93441784c11076 0x93641c85090cb6) (w 0xd0454d8bdf0a31 0x934366883a84bf 0x95c41e43319072 0xa6c3f281f9125a)) (q (w 0x196c3d9824d051e 0x130641c84ff1066 0x143e41c824d04ad 0x79c16783bd0ab1) (w 0x142441c865b049a 0x1f92167c4c11072 0x143c41e82cf136e 0x8444e942cf8662))))) (q (q (q (q (w 0xef647181648663 0x13d202bc05700b1 0x1bc202cc77901c2 0xe7a260c4f50c66) (w 0x13042f6861d0bbe 0x5f401182ae89eb 0x2ce2011c8b511ea 0x70415f417d8ba6)) (q (w 0x7a415f450f827e 0x13dc04f8af08a33 0x196e28887be8ab3 0x2d9c32fc4b51869) (w 0x19f403c80ca8f07 0xdc01980670896 0x1f0c08589e306b6 0x1a643d582eb0f6a))) (q (q (w 0x85423b858908be 0x243c48b81390282 0x2e94299810f025e 0xefc32f8b6908a2) (w 0x13fc32d87b10f06 0x19e2d187bf0862 0xf63cd81910079 0x1e625185d1117e)) (q (w 0xbc3da83f90f86 0x1eaa10ac7bf00ce 0x8543e089b70fde 0x19c3df802f0f6a) (w 0x19e3af81be805f 0x30dc21741bf8be2 0x1efc2ec81bf0c32 0x6fc0748066837f)))) (q (q (q (w 0x6ac0d687390e32 0x11e420a87590996 0x19e3df85d90926 0x1ec43d583ad0f6d) (w 0x1ce428885e30a12 0x168c01787b30356 0x16cc3df87c30ba2 0x1efc03387c30ba2)) (q (w 0x19c23b823480cf 0x14444cc40678f7e 0xbe01787b3037f 0x1efc03387b5003a) (w 0xbe01787be80cf 0x1ed403384a90925 0x763df802f003a 0x16a017c4ff0935))) (q (q (w 0xf8427c405b817e 0x2fe061834680cf 0x30e4148b171071 0x85604780910091) (w 0xeb65d585e915ad 0x74043807d1025 0x1a6c206864887c3 0xc161498304885f)) (q (w 0x112e08881150bb9 0x48c1cf86d31571 0x20cc26687fb058a 0x38c075883109fe) (w 0x144440e8077155e 0x1424015821715fa 0x11dc41782cf0e8a 0x2abc07587e10fca))))))))) (q (q (q (q (q (q (q (q (w 0x2bf4288881d00ee 0x11dc417802b042e 0xb3c3a285091062 0x135a22fc4ff1066) (w 0x26d413d8619175e 0x3ac22f82011106 0x20cc3fd8835155e 0xac57e883109fe)) (q (w 0x207403b82170a12 0x1d1423b882f0a22 0x1ac5574201859e 0xe7c1d6406b81d6) (w 0x117e33e86210c8a 0x1cac036881b0831 0x187c3608153029a 0x126e289801c8927))) (q (q (w 0x6a462142018402 0x7960f2801c89af 0x204a27cc5830569 0x114a2d9c1290266) (w 0x4cc0b0804f09f2 0x13dc588830e89f3 0x20400e45d193d6 0x17760fc89728103)) (q (w 0x178e35c89070d39 0x4a324c5390ad5 0x194232dc47f08de 0xd041a3832304f6) (w 0x9406a46519536 0x72c1968ab681ab 0x197e14d84b30762 0x204a34cc5110f3d)))) (q (q (q (w 0x144c3cf46d38a12 0x1e7c28888088e33 0xd4e409850906a6 0xac03b896f0ead) (w 0x3ec21f84770dda 0x1ce61a981c30d3a 0x7439c87af0f09 0x1adc34c80488e73)) (q (w 0x1a8439c83530386 0xac00e40498e32 0x16240aa84528387 0xd4c4f188130baa) (w 0x1a84024835706aa 0x1d0428981be82ab 0xeec0aa86b7037f 0x1a8402483b70782))) (q (q (w 0xedc0df86a082ab 0x6fe02483bb0782 0x43621e84830219 0x204c28485130386) (w 0x1241ab81550dce 0x1a841a984770dda 0x145400e4049837e 0x6fe25a8b6e82ab)) (q (w 0x55a0e1c4ff1749 0x2c279415782b2 0x114e28d86d682b3 0x7f2279c51b15e9) (w 0x3b401141fd891e 0x144e2c68a928047 0x7228ac00b0ab1 0xa2400e4287850e))))) (q (q (q (q (w 0x7860f0801c8513 0x720efc1df0039 0x140c00e450d8a1a 0xa36146801c8a07) (w 0x72141c2830039 0x25400e408f811e 0x22e045801c812b 0x72043c0870039)) (q (w 0x78c00e407d80fa 0xbb6176801c83c7 0x72161c2c30039 0x82400e4207840e) (w 0xbd617a801c8413 0x84a00ec2270039 0x85c0f64213842e 0x7be10b81ee83db))) (q (q (w 0x25a113c21705fd 0x85c1744097842e 0xbae10b82ea85d3 0x19ba10bc21705dd) (w 0x126c40942ef896e 0xa6c17383e685ff 0xd5c1a9831687cf 0x2f3a28dc14701f6)) (q (w 0x282435c82f116b6 0xd5c36185a306a6 0x13fc07d83c1076e 0x124284869d028e) (w 0x156640982ff0a36 0x1b0c1bd8bc50bc5 0x146c288869f09fe 0x1acc2e7850905fe)))) (q (q (q (w 0x2f3a2f1c8130ab2 0x1acc2f1824d10ca 0xedc1e0851b0ab2 0x51c07d835706aa) (w 0x3ee02485a306a6 0x144434f8077155d 0x126c284869d03a6 0x1b9c1a989e301be)) (q (w 0x2b82126c81301f6 0x1a7c34e81d300ee 0x204c28885090936 0x11e407d86e70032) (w 0x2ebc29682a88033 0x1d6c51d81fd0766 0x13d41bd8077045e 0x31bc0e9806b14c6))) (q (q (w 0x1a5c1a485090d3a 0x64376824d0d6e 0x1b0c02480fb0dce 0x225200cc49b09fe) (w 0xecc57d84030a62 0x18cc1d6424d8bd2 0x204a154c6750c32 0x172c63740198032)) (q (w 0x1b0c07d86e70936 0x1244135435589fe 0x185c20188ff1002 0x8bc0fe873b0d4a) (w 0x2d6c376829b0692 0x1b0c1bd85090d3a 0x144434f807709fe 0xd5435c849b057a)))))) (q (q (q (q (q (w 0x204c07d86e70032 0x2d6c01586ec8693 0x204c07d86e7057a 0x1b4c17f83490032) (w 0x128c01e8a3286ab 0x12421889b70d66 0xac37685d90a22 0x1b4c17f83550d72)) (q (w 0xd2435b80fb0dce 0x28da01ec0191026 0x12604f828d0366 0x284143808701a1) (w 0xbfe104803c8367 0x1db2158c28d0561 0x143a1a4c7510dfa 0x2aa1aac57f020a))) (q (q (w 0x6445e98197027e 0xce418740ab820a 0x41608282330ee6 0x8ea0cbc5451165) (w 0xf2141c2890506 0x3600b8013001a 0xb545078b2b005e 0x2d410940178bb2)) (q (w 0x7ec01482c6805f 0x251c2cb89e7044a 0x227c03b837b0bf2 0x2c5c3f142258d1e) (w 0xf2163c7e50fd6 0x2d2429e42d58102 0xab21abc43113ea 0xf2156c0e3052a)))) (q (q (q (w 0x4c2092c12b024a 0x362098c4e709d2 0x11424d40d9820e 0x1fe43f38371107e) (w 0x3644f181390282 0x21043c684b716d2 0x43c21884ff0e8e 0x2ac1c640d9917e)) (q (w 0x22fc3c684d1149e 0x3642408b1d112e 0x2ae27f81850862 0x20fc1b881390079) (w 0x225c4f188bf0156 0x120458e88890722 0x211c27f818501b2 0x4d41ab40ab8862))) (q (q (w 0x1c1c47e8a6481b3 0x41e32a85fb11fe 0x278a022c1190089 0xdc418c413986e2) (w 0x27fc592803c86af 0x42c01c83108723 0x25dc175849a8073 0x1c404810c876f)) (q (w 0x4362848431001e 0x27d21e0c4311601 0x13fc2188b01009e 0xb7c136821289cf) (w 0x9b6151813b1386 0x8ea27ac08b02c9 0xcbc15082e3040e 0xa8c17f42a18f92))))) (q (q (q (q (w 0xf217fc8c71186 0x67c0b6816f017a 0xc0c3f340bd833a 0x126c288881f0c12) (w 0x5b612b84ff1082 0x5b4181c509107d 0x94e3c6825282db 0x6a402e86890e49)) (q (w 0x24c2287c15f02c2 0x40c287810f1422 0x1f9c0fc83270d5a 0xdec24d81e704a6) (w 0x13fc4208511103e 0xd92129c16d1096 0x1a1c1a2894f0436 0x19cc5bf89d50bda))) (q (q (w 0x46c47a85df0d22 0x198c333888f023a 0xc9c14889651262 0xdec3ff81f90c12) (w 0xc0a10dc4ff1082 0xc0e24d82530ce2 0x28ec020806f1289 0xb840f8821317ce)) (q (w 0x13fc420812d1626 0x94c10d87e705e2 0x144440f816d1096 0x15dc14781470936) (w 0x1f9a1a2c509107e 0x212c129821b1646 0x126c288881f02da 0x143c48f88488a1f)))) (q (q (q (w 0xd1418185fb0e0e 0x1b52181c16d1096 0x74440784ef0be2 0xabc2ba82950526) (w 0x210c3ff89f10556 0x207c27f884106f6 0x94c181849b0a22 0xa4e0b6884b0866)) (q (w 0x1f9c1498b231091 0x5b442582530436 0x5b624d8511103e 0x211a0f2c1e50965) (w 0xf94222416d82da 0x15a42e1421b888e 0x3c44ef42538abe 0x2bec29240f1863e))) (q (q (w 0xc22149c27b1566 0x151c51e407d80fa 0x38c37b42af8652 0x11a401e40038006) (w 0xc2605a80bb0607 0x27b429781d709b1 0xfac32143458a5e 0xfae1fb845687cb)) (q (w 0xf6418983d50cfd 0xfaa1eac5990a76 0xf9422743d987ca 0x128c5568b9287d7) (w 0x217c2e587f287ef 0x171c1f983f68867 0x1116251843116ce 0x3220ac4150019))))))) (q (q (q (q (q (q (w 0x111e558846d141e 0x32017c0b9005d 0x11d4227c46d0952 0x129c24e800c8967) (w 0x6224ec4751656 0xbf200cc0810116 0x50c205408183be 0x202205c2c30412)) (q (w 0x20ba040c2c305f6 0x2df4006416d82da 0x5f4283800c85f7 0x2ec00644a78ba6) (w 0x2c008803c89b3 0x82461f400b802a 0x1214239800c8023 0x166c00640158ef6))) (q (q (w 0xef20b8c1a902e2 0x92400e43bd8362 0x5b43a3424985b6 0xf54256800c85b7) (w 0x3421eac77b0b9a 0xa1e0d280a5050e 0x1462137c26f0425 0x18b40ee413f827e)) (q (w 0x5264ea844b0292 0x30c2028c05104dd 0x167400641dd8522 0x128c2e9817d0b8a) (w 0xf542a8831284df 0x1fc01e43d586e6 0x5c609681708897 0xbee28a808505f5)))) (q (q (q (w 0x1d3a200c48f0801 0x121608185b109f2 0x1dec256c46f0019 0x29c03e44f988fe) (w 0x141e234800d007a 0x1565df805508ad 0x1f5a22bc1a50a0d 0x1112114c22909e6)) (q (w 0x111c45f83f90322 0x2932222c5030ba6 0x31c52445078b3a 0x3ee08080fa818f) (w 0xf5a0d7c1af16f9 0x33a287c4310206 0x13660d28b7d09b2 0x14660478515851a))) (q (q (w 0x136428dc4170019 0x308a292c28d16fa 0x105c05d82a5096a 0x14ee00581a50282) (w 0x14f6246840304bd 0x114a2a8c16f0331 0x2f2229cc310ce2 0x2c04f80a517a6)) (q (w 0x19f42fd8c50813f 0x14960d28524814b 0x30dc0a9872d00ba 0x1c5457183a88ab3) (w 0x1cb22afc6c50dba 0x14661fe84090a32 0x106c04985150e59 0x145628688528127))))) (q (q (q (q (w 0x115a2ccc50310b9 0x115e351828d0a76 0x178e28284930cf5 0x1562011c0230ce9) (w 0x1fca2fccb7f131a 0x7343ad462d91ee 0x15f402a8c3e8c87 0x5041c685c509c6)) (q (w 0x1562e784ff066e 0x48c22f86dd1571 0x2abc03589b501c6 0x32271c4cd04b6) (w 0x18841d645c5895e 0x13ec42946638cfa 0x15625b80548ccf 0x2772337c477107d))) (q (q (w 0x3c136467f8c36 0x31c3c8400f89fe 0x2c0d28437095e 0x9b63f787f0818f) (w 0x21c221bc3271255 0x26dc1364445888a 0x1a3e45288708d13 0xde61bc837f0575)) (q (w 0x54234bc8d70079 0x19b234cca5d1036 0x19b6414872d18d6 0x2d2234ec08b0b65) (w 0x246c5bf469f8b66 0x1204238800c8d43 0x1ace240800c8d5b 0x2bea35bc5850d59)))) (q (q (q (w 0x1eb43c983470486 0x45408886750c32 0xd2406d85f10d42 0x178c43884f910de) (w 0x1db4074881110c6 0x1dec4f941118ea2 0x12fc3958658822b 0x19ec36281090682)) (q (w 0x186430f862111ea 0xa5406b86268213 0x54c021806d0246 0x90e0748109029a) (w 0x18642f884f910dd 0x21bc30a89c48693 0x48c06b84f902fe 0x10c0368811087e))) (q (q (w 0x21c41a4814d02a6 0x2044431843f0486 0x1d443b6811101d2 0x23c2021c829108e) (w 0x1b0439540d7864e 0x25a440d867b153e 0x44619389a90682 0x21bc239855901d6)) (q (w 0x204443180d7136e 0x11c42ac40d78522 0x1312121c5f10c32 0x19ec36284bf00ce) (w 0x186430f86211126 0x2a4404f8af080cf 0x13642408087001a 0xff41468471034a)))))) (q (q (q (q (q (w 0x12fc262872d0912 0x2b7c42e40878e6a 0xc942c586e1096e 0xd0454585a9063e) (w 0x19f4335889316ca 0x38c04386c50d7a 0x120c437824301d6 0x204443180d710e2)) (q (w 0x35e4148291108e 0x1024396847108ad 0x120c437858d129a 0x35c3f88829108e) (w 0x19f444983a48487 0x218c04386c50d7a 0x90c438801510de 0x10c06b8829108e))) (q (q (w 0x12244e740158ea2 0x50453a892510de 0x560aa80148087 0x54c1a4810910e1) (w 0x2044431882900ee 0x1d440748847002a 0x23dc53a87f0810f 0x1d44074811510e2)) (q (w 0x40b540d78eda 0x2acc3008623013a 0x16a42c789dd068e 0x5fc0c18a8b0b5a) (w 0x19d42fd86150e0e 0x21bc2f88581138a 0x142c42981d301ae 0x218c3b680e9010e)))) (q (q (q (w 0xc0a000c0150ea2 0x10c4351849914f6 0x276241886e810f 0x21c404387f1136e) (w 0x2bc435940878d6e 0x12dc04f897d019a 0x694382887108e2 0x26d4405810f0e5a)) (q (w 0x218c241886f00ce 0x21c00588291022 0x5442387510002 0x56314800c8003) (w 0x21e074814f16fd 0x29242c1805105c9 0x2c11d4051877e 0x35e0058970813f))) (q (q (w 0xc4a084c00b065d 0x2c51f414f8016 0x5fe00583ba82d7 0x214211dc00b0821) (w 0x2c27b42438016 0xc4e005862a8607 0xc3a196c00b0659 0x2c512430f8016)) (q (w 0xc2e005830a865f 0x2a121a4c00b17a5 0x2c06643a58016 0xeee0058776819b) (w 0x1ba21dfc00b0ba1 0x2c32f44118016 0x2f600580bc88af 0x9221c8c00b0721))))) (q (q (q (q (w 0x2c14142498016 0x41600581048507 0xf52150c00b0541 0x11dc000400b8016) (w 0x11ce344800087ab 0xf544378001088a 0x126623c8000888b 0x21c13783370fe1)) (q (w 0x21c445f810f08ea 0x1db41ea886f08e6 0x20a422280770002 0x41fc84990ea2) (w 0x21e028819e8003 0x21eac0f30031 0x2222c871114a 0x4bc5394473951e))) (q (q (w 0x3b400244998862 0x223c47b829101ca 0x1414496867303fe 0x10fc08a8871064e) (w 0xa4400081471022 0x26dc34740058eda 0x1443741ff8002 0x7fe42e800583fe)) (q (w 0x1cb456081a91161 0x2bcc2048629063e 0x14c5b988291532 0x196c437848913ea) (w 0x2e6409a84311692 0x7fc3f88001038e 0x14e42380010d1e 0x141434741c78a06)))) (q (q (q (w 0x214c62f88f50cea 0x71c029800109f6 0x27d41f889f280a7 0x14c3f881351732) (w 0x204438240538002 0x211c0e3882910c6 0x11cc222805310de 0x1402187f080a7)) (q (w 0x14a021c85d10e2 0x74c15b41c782aa 0x214c244886f03ff 0x42858b99022a) (w 0x71c00287f100a6 0x1404423885d0086 0x1602983f900a6 0x18a42188b491519))) (q (q (w 0x6000812f000a 0x14f2002c141010d 0x5041e040438c36 0x43c48084be80a7) (w 0x21e2f8814d0d7a 0x54a08ac1bf02fd 0x1fbc3f5417f80ce 0x1fbc17541c79082)) (q (w 0x11161b0844c87e3 0x1974492861f0295 0x1fac4db885e8297 0x1c1442f444d90c2) (w 0x54a239c80710c2 0xffc03b84630086 0x252c2db88de8087 0x24bc48f834d06a2)))))))) (q (q (q (q (q (q (q (w 0x268a1a6c7050b1a 0xcba27bc0770086 0x31e25780c70516 0x219c14883630221) (w 0x4463ef88550fe6 0x16dc47f83791165 0x1bec2018087091a 0x19c4a582650fd2)) (q (w 0x163448f894d125e 0x1f7c21f8111136e 0x14a043c4ff089a 0x427f83b7021a) (w 0x1dbc29d87d080a7 0x2c34021896f01be 0xd341698855102a 0x1dc04386ab08e6))) (q (q (w 0x10e000843109fe 0x211431e839f0bd1 0x24bc47d80eb01c6 0x74c301858d123a) (w 0x209441188211056 0x13fc02980430fee 0x10e000849b0a12 0x43c043c0671369)) (q (w 0x1f442418b4910e6 0x2aec4b780df0ee2 0x2064416885700ee 0x126c28484310086) (w 0x11dc1ac40438002 0x1f9a086c66f12de 0x20fa088c2eb16b6 0x2cf440742d38fde)))) (q (q (q (w 0x73c29182ad0efa 0xb4c0e984cd1392 0x17ec36581c70222 0x1c1c38082650c8a) (w 0x4343d4891f0fba 0x427f843f00ee 0x207c1f88b5a821b 0x424d8509021a)) (q (w 0x52c2c0410d8086 0x11e43b884c701d2 0x1dc2ec844703a6 0x434416884b10ae) (w 0x10c000849b0a12 0x18a45a48a4c8087 0x1cf448e814101be 0x14c3a981c50b1a))) (q (q (w 0x74c3aa84ff0e96 0x142402187490936 0xbaa021c0010862 0x173c2c4849b00aa) (w 0x428880010086 0x30a40ca80d88087 0x18b4439405385e2 0x107c04c87fc80ab)) (q (w 0x3663ae871d0306 0x259c5bf810710c1 0x19d430a89dd01b2 0x14c02a85f1138a) (w 0xf5c06f80fd0cb6 0x2d2424483750026 0x24944fa83c109ce 0x4bc24d84ff0862))))) (q (q (q (q (w 0x1f7442f4013848e 0x1444452801280a7 0x67a000c0010086 0x27a009c2d7005e) (w 0x11e4423402f82de 0x53202ac4910087 0x1bc418640d9880a 0x123c19583b314ba)) (q (w 0xba086c37b045e 0x2f944098199016e 0x105c05d82a51336 0x73447f86de805f) (w 0x2abc30b857503a2 0x3a403b86ef0c62 0x222c4578874816f 0x44630c861711ea))) (q (q (w 0x1aec05288451781 0x4443c984bf0d8a 0x44c08b80e90922 0x17344d341118f2a) (w 0x4440b7c8710297 0x4643f888631022 0x20e43a888290f2a 0x297418d41118002)) (q (w 0x10142f881530d7a 0x1e54089811110de 0x20e4431881101d2 0x4463a880011052) (w 0x38c37884e10499 0x4643d288cf01d6 0x8bc23882910bf2 0x441c882906f6)))) (q (q (q (w 0x1db43a8881110c6 0x420cac85d0222 0x16bc1b8835317ca 0x12043a0854f1372) (w 0x46351833708e2 0x66602e852518d5 0x37c42984890021 0x204406c845b110e)) (q (w 0x664414883906f6 0x404e887108e2 0x1d4442381110eda 0x25342a787088023) (w 0x4341e384030e82 0x20e443188110912 0x1d4423880011052 0x149206cc1110eda))) (q (q (w 0x44c06c866d07c2 0x1fc43518011022e 0x27444388471032a 0x211c088876d013a) (w 0x20e442e837b0ea2 0x542008c8290002 0x20443f8811900ce 0x4363a880011072)) (q (w 0x118a008c5030021 0x65620183b30de2 0x6542dc86630d61 0x29dc443893b0226) (w 0x1dc0fe837b0922 0x21740888a6c832b 0x446423886f054e 0x21c08b811301b1)))))) (q (q (q (q (q (w 0x1c1443885cb0fe2 0x441c884710c6 0x20a400887510222 0xaec18640d99022) (w 0x36453b893b0806 0x21741bd822f03fa 0x441c88631022 0x1d44414801100ee)) (q (w 0x5fa06cc8470222 0x13ec06c417f81d2 0x20e443184fd10a6 0x211c41480110222) (w 0x4640887510002 0x4206cc3710b5d 0x1862088c86f08ee 0x1e7442941999502))) (q (q (w 0x21742e385430a1a 0x21c428185d3066e 0x20a430b88ff0332 0x314c3f884890022) (w 0x441c876d01d2 0x60a0e3c1110ea2 0x34404c89c50c2a 0x1740d68427051a)) (q (w 0x71c37781530e5a 0x1db407480111052 0x420e3c1110ea2 0x11ec253424788f2) (w 0x91c0e3424d866e 0x3a40cc8152838f 0x71c03b81110eda 0x99612387511052)))) (q (q (q (w 0x14e442e890d1489 0xe943098bc70d22 0x214c0e587f10c3a 0x25bc5708c5302a6) (w 0x441c876d01d2 0x20a40e380770912 0x99443885d30ea2 0x16620e3c2470022)) (q (w 0x23d444588af10ea 0x3a40a986190c2e 0x441488390eda 0x4423c81c70ea2) (w 0x2f941f080488397 0xc8c3874049826e 0x19d40e688fa826f 0x38c2f48ad7108a))) (q (q (w 0x29dc381830d01d6 0x218c40881cd8b1a 0x1d4400088291072 0x9960e581c70222) (w 0x312c3f8810f07dd 0x20e43b680e918a6 0xba40e387510002 0x99443885d30396)) (q (w 0x14520e5c2470022 0x21140528707159a 0x3a42cf87030bd2 0x71c43188110eda) (w 0x72c03b806d00ca 0x441c87511052 0xcba032c1110b1a 0x14941438049093e))))) (q (q (q (q (w 0x20e42de87f100ca 0x1740e381110002 0x31ac213882900ee 0x12600887510396) (w 0x6b419b859b1379 0x314c62587f1021e 0x441c876d01d2 0x1d440e58c6b038e)) (q (w 0x11e4008804910e2 0x74c48e40118022 0x1634285815510a6 0x1244423847710de) (w 0x3a400880011072 0x1fc2024c7510eda 0x20e42e68aa718c2 0x1db424487510002))) (q (q (w 0x2a82032c04910e2 0x60c26280bf079a 0x17c430a86c10cea 0x122c247817f138a) (w 0x25bc0aa406d81d2 0x1d44008850b10a6 0x1c4211872c814b 0x1d4400880a502aa)) (q (w 0x1b442380a58ba6 0x124438806510de 0x20e443188110eda 0x441cd87510002) (w 0x12402a88388093 0x195c32040558002 0x19603489790656 0x694513897d0199)))) (q (q (q (w 0x45c08980650e5a 0x19c0a9814d021e 0x204462987f10d46 0x11c420d848910c6) (w 0x1544388751013a 0x4400088390092 0x1a61b483b280cb 0x24c03381510f7a)) (q (w 0x123c24588631022 0x142c429883908e2 0x440008049013a 0x2fe3a8806501d6) (w 0x15fc3a0854f1371 0x43c1d988c7078e 0x43403381510982 0x218c40880bf05d2))) (q (q (w 0x11c4247848b0912 0x27441c805510e2 0x1563a880010092 0x17e02f86f100d1) (w 0x9d41a388fb0ce9 0x1cb404984d903a6 0x19402a805d00be 0x142c23888530836)) (q (w 0x218c408848b091e 0x12404e87511072 0x12402180010022 0x294c2a4865c8093) (w 0x5bc02ac8dd0652 0x218c408850b10a6 0x1fc408b80e90022 0x1db40248c6518c2))))))) (q (q (q (w 0x17e3a880011072 0x21bc032c657097d 0x1db4074804900be 0xeb40aa405f8ea2) (w 0x197447a861f0cea 0xca4285885314a6 0x218c408887111ba 0x312c08981170022)) (q (w 0x20e43b6804901d2 0x1db405287510002 0x16a02fc05f108e 0x554008405b8716) (w 0x74c22f8bd680cf 0x120c02f406981c6 0x214c0ff80668127 0x21bc02480110a16))) (q (q (w 0x4602f80430126 0x114a024c0bb0191 0x195435d85a70796 0x640ad405f8df6) (w 0x19e5f480bc8033 0x100c0768593169d 0x18c47b870307c6 0x46c19384910a0a)) (w 0x1db2031c665023a 0x20a40318093813a 0x441c881110c6 0x9d90e2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761333),(1,6247244621162274576897000398282756),(2,569519521387264314459261501481),(5,1148557008570081332),(6,14631420108),(7,9187446923794593243177),(8,16644243509),(9,4665503911648129457602633107906601),(10,118211326083222),(11,1121520017173307552),(12,455610297135183834202753114152),(13,17047003262),(14,6789194543930004275240),(15,153933305790469),(16,7221270710536817952140875106910213),(17,1445684619390435333),(21,8412152194057900466201),(22,515044718533180521813973803150),(23,41210895595382668150459099492113334417),(28,1121514516997251124),(29,887310291930628229),(30,9798992004),(33,16644284512),(34,31133566489222998286213145),(36,515045625780875495203341926532),(38,8781690626611434561671),(40,4665503919204469264050269549879337),(41,76170812710008775860723753),(42,2576128493481046681453918255480838),(43,896320791733747847),(44,1012754948353606347544638758937),(45,7637857361310388387975),(47,68457777386210313418356622619918581801),(49,2576128492271751832382222849450013),(50,563003286043926548),(51,614085361879074683386166714500),(52,172881056756119171958687387308313570123797),(53,238713322655129605),(54,20771337609746380410824308784919453721),(60,1148554809278390472),(62,6493974569610130808872),(64,1139511322648936488),(65,905324690909896839),(67,37782510860106520796012566),(69,84121834528808),(70,138548733771828),(71,84122371432488),(73,16644014108),(74,110511187370024),(75,7379382251952721133609),(77,126035128835749417312296977),(78,76775940031377614236475445),(79,12483674284),(85,77077286110161513351413856),(89,828746454008995975),(91,17614360213099715810746817313272700945),(97,103372308125991632708026390),(99,569518614692899599637344862353),(102,12483698833),(106,1365185175439756402694),(107,140204578291884),(108,138004078428293),(109,68723637919764),(110,1265581320588156950),(120,77077802691065266488008767),(122,118208037281844),(123,140754602909879),(124,10000425012),(125,84122639941766),(127,84122639835188),(129,10268876852),(130,77076658781231627568717876),(131,11400650844135471112233),(132,140200551833772),(133,10000310324),(138,118211392716932),(144,8296352310013454361379438493581316),(145,25994340335139282386731012),(146,10268893316),(147,548888),(152,7261734054629727131314445970366503),(155,2576128482901691178553171251347460),(156,125908510998661),(159,8449410521610939695156),(164,49183464248426962298819205536252354581),(165,140204713115831),(167,139100905914420),(170,1646632),(171,689133765310586932),(172,7674683292164526555269),(180,1148554258851373191),(181,1153061707239112876),(182,123159664861280),(184,77076548127799228436258961),(190,140202833731774),(194,1148544363515273416),(197,21103644603738430964414112925221240876),(199,7674638251220450508936),(202,21103644623548494313389134762993852441),(203,13208440770560342483014),(204,18858631293),(215,7563957790077264994440),(217,7674624745369370665000),(220,71946615422695656987404639681611186180),(221,1121500773101920308),(222,140204713115871),(223,14430101639),(224,95118829854772),(225,1121518367436030152),(226,572013781216305193),(228,17614238560735380225243086713983975468),(230,172884213733439055761201237510406164127752),(231,1333121018059104264),(237,421967749281364223386256700565464404918293),(238,1387138925357015081),(239,95118829191208),(240,95118829854760),(241,90718635196456),(242,8449437548705657290792),(243,136901614051380),(244,125905692565556),(245,125905155432500),(246,1026915284114505769),(247,1026911433608568873),(251,32040260790883575384055833),(254,436896997912944648),(256,139104932773974),(257,93702598165064096694992915),(258,828760198978109492),(259,100617059360808),(260,100616522227752),(263,1040435979809603719),(264,12013690932),(265,1035923583015108649),(266,9335079406134445023319),(267,1116994424627699753),(268,1950092727203307561),(269,1540278906820091926),(274,8539149489011801589452036743962649),(275,1116994424628510761),(276,940872212478506147679471943739),(277,38085074311363111413989420),(279,53332421566534),(281,828757449729155124),(282,138555177050236),(283,8412661163494734856244),(284,6510329904),(285,828760199649271860),(288,1121500773102043188),(289,981902929958609095),(290,1715930838569099332),(292,472950223541218124266982146088),(293,633902377916765221525042397236),(294,140202833535133),(295,14905446627756126642193),(296,4685936918815998140441),(297,140204511314097),(298,1135037413527748797),(299,140204443902004),(301,382494994738842535469920532197090781331481),(303,792320012448531250890679009321),(304,1008906931979452512),(305,14905469169393964777511),(307,876646),(309,59485508650031222213458178638443257922),(310,136354543099958),(311,1148541614467678398),(315,311992928758686608703602655273),(320,32038674262801896899411984),(321,12483698728),(324,11879686184),(326,11879456808),(329,122112945239815046927032358),(331,3959873558),(332,1396163716931960851),(333,12282388532),(334,1148542163887808564),(335,563003286044205126),(336,9408668240540165390376),(338,7674624745370176069774),(340,8437796863928817633475094720487442),(343,1720444885033345071),(344,7563885725885284810792),(345,932333093527847048),(346,846777896961998900),(347,563003286043926564),(348,29319661214948087363190792),(350,136901614297140),(351,846774597487591476),(352,846777896022474804),(353,101717106917416),(355,846820508001935232743575568406),(357,1022632168001088806074351689766),(358,15237402456538739040278),(359,14362550358),(362,689131016531509288),(364,828762948495523990),(365,123159664394264),(371,101717107744820),(374,101717107744808),(375,140202162569366),(377,101715093651496),(378,136901613223976),(379,138551149953077),(380,1771072099553237975057),(381,5172554243986944112202939708252212),(382,846777897297674292),(383,9408668240538688847912),(384,828762946817654836),(385,1148515222295814196),(386,15975429841075831218202),(387,124259512238227),(388,86321461862543),(389,8301967162414870962312),(390,562979092157333512),(391,1148513574035103796),(392,1121496923536261172),(393,140204712902708),(394,140200014716980),(395,115461875507252),(396,118210654576692),(398,279253416688271382),(405,119687567288493311217205314),(406,12819292332),(408,707147614802567220),(409,9445881521098123239623),(412,140204511453359),(413,454892702778392617),(415,69827377422384),(418,4612235513113841410093),(420,17114325164),(423,188022797295683),(426,1130498624762978356),(427,1031442522436575284),(434,99143871148959455724503044),(435,68725987065947),(441,140204712960188),(443,1585320400987480137),(446,12617996332615961337863),(450,807160482324201356930176049158),(451,21542740062),(452,118211393167513),(454,140204444344510),(455,31133566412661803815411720),(456,7932928714643803881604),(457,13134644785966536564809),(458,1035941177416278150),(459,1035945575462789254),(460,963883583445459078),(462,940940827135494306750597283906),(466,1153061707239055532),(467,515045625780947561594479673489),(468,13209454080476299665487),(469,631424987086748312311124402310),(470,53174799220554466331786296190658822150),(471,391851654649405462),(472,828760199582089268),(473,15053020595190753755202),(476,76169374120717993496444980),(477,140754602877100),(478,8301863581822665949236),(479,77076695566629534834950196),(481,328789163828781076),(482,3854113441943198152676959230550089),(485,114860939934234693262360653),(488,9335083923479846879284),(489,29140413972516),(490,689132665798303784),(492,633896634670517785849616531606),(495,13209409044479287631951),(498,1153051260872089776),(499,103366375186484),(500,906280312266797301755026128942),(501,77379960318456386960351408),(502,140204712501300),(506,125357748543540),(507,77077507516134644034158792),(508,15101255881),(512,1585320400987480081),(515,115462210887732),(517,968374534258720808),(518,262472305868950137102397882384),(519,2951807853050911162376),(520,140754602811564),(521,7637857366808617689224),(522,123709689569484),(524,119696643221691613122756674),(535,446468079699694086255682271519898042122256),(537,623991299749632836744430034969),(538,1026930676136566916),(539,27649892407),(540,563017030408970281),(541,1148554809278128180),(544,108202661326193491427246103),(545,14647106643980540108804),(546,30528992835899746945236997),(547,140752589611168),(549,905303799182205060),(551,15101321420),(554,122060220711059),(555,732916120596831347971469942792),(556,7268863942936511954996),(557,20937876489859058136833828505528745992),(558,1040432681274720431),(559,71947041400352655986627024470765936658),(560,118210989957172),(561,3579091728799551922196),(562,999917328870793351),(564,13825712261),(565,12101519016052702519301),(569,628949710769588612835259785257),(578,9482765982802283536436),(585,8701468188776658315400228334936084),(588,136353871921305),(589,2039848),(590,1153061707440529568),(595,140202833707198),(598,16980230348),(601,1843423),(606,262473513798528459466831339524),(615,15436906723),(617,75320707457044),(618,81922609283096),(619,8191286718313780134033),(621,4685936917166730846270),(622,139103656787996),(625,95042366062777816504306569780103033619260499594256392),(630,124833028351988749761298454),(632,124825649622825273462874167),(633,32946918338680239438708780),(634,6789122479188067000360),(635,314468810091703526856593711124),(641,1892392),(642,21475876919),(643,77078282292893789669884052),(646,1876008),(647,118211258556468),(649,1720550988039823407),(651,138555176222792),(652,614084151735684356859524358184),(653,119860794851473),(656,563008784071827497),(658,981871040161447976),(659,31133049917346786107006998),(660,3800484176835083935785),(665,1035942826683719814),(666,11806853043867268268165),(669,968387731620339857),(672,14905446623357744545814),(677,1648386740299874350),(680,7637807833260030664854),(681,905324690440110213),(682,77078171616918100075774004),(683,1144045712428351662),(686,4095636594410358423596),(687,1945624864925425743),(689,77682302390743850795761800),(690,846777896961876020),(695,1540298698364862486),(697,1365185175439622160390),(700,1540278906014343187),(706,140202162643145),(707,1153061707440578720),(715,12618036865012607426579),(716,16643833896),(717,9408771827179080302737),(719,423386195674996755),(720,1031424930250530868),(722,824242854515867700),(725,9408839381174766108724),(727,16845930644),(729,1117010915356762244),(732,12618144960200965808201),(733,1720444884832075831),(738,122609976590540),(741,3800421132487614603289),(747,139104932864184),(750,255039829302720546188015509512),(751,3481897),(752,49183504813245866964854251157456994308),(753,314468810091703526857533235220),(754,3449113),(755,1148554259388358860),(756,1823994134176776196),(757,3318039),(758,1842008532686258180),(759,84672462872628),(760,229256563433492),(761,38388006954235494054682697),(762,1769972931565568044),(763,108202661339699891323461673),(765,3547445),(766,69825297047590),(767,6247229765881803170348101124898822),(769,68726255099945),(770,3481873),(771,140202833682585),(772,31133566489232894025179177),(773,3252501),(774,19949194611138482535448580),(775,9408969982263881269300),(776,1992356458997280194564),(777,140203236532407),(783,3514649),(784,3547417),(786,2629917),(791,140754199715892),(793,1261055727171215367),(794,3252519),(795,139103522553884),(796,4612235486722341052457),(799,1589797059492626440),(801,29140078370824),(802,3547433),(803,14352044320389790793794),(804,9445804948358646071469),(805,1783483730447679532),(806,14942340130748496445506),(807,1819512527466643500),(808,1842148177978671145),(809,138553499181212),(816,68725987041367),(819,16644890724),(821,3547447),(822,74960780162308171616534553),(824,1387164214124494889),(830,3547457),(831,18857926673),(833,3252551),(834,115462144041108),(840,3481929),(841,3514697),(843,999917328266313860),(844,983009018693486864887382687748),(845,14610298737421724516418),(846,9150553418602596343848),(847,9150553449942435963012),(849,12282208403),(850,436893149219569672),(851,436900846740586518),(854,1687709),(855,1544804499565822014),(857,14631420061),(858,311992929939422362203222278210),(859,140202162593949),(863,136899398795288),(864,3514721),(867,3948067158065498464297),(868,3416421),(870,139104932274228),(871,2924897),(876,3481959),(889,2150098843603716459575852614696964),(890,1121496923267866772),(892,762603103169222970812420751366),(895,17047543934),(897,69827176415294),(898,38388006936217795399532585),(901,14130701413051953504329),(909,4686035973815121715225),(911,936859236700397701),(917,193520556679241),(922,193520556646417),(923,93393320049403090404974596),(925,10331005444217588883464),(927,9298167933275330412680),(928,136354073264332),(943,140754199961652),(944,103366442246196),(947,9298010288047657279635),(954,950360687451996212),(956,983009019209995691254937231378),(958,13134536697924534214661),(959,100616321048628),(960,1116993323170717828),(963,12101501009351378804744),(965,14942159953224739758086),(967,900803498021822473),(969,1002816059322052934992117514246),(971,138546787024920),(972,968389382498730167),(974,13208364209366677250121),(976,140204713124047),(977,982999348172499781774869766169),(978,34088551882774),(979,628943060570866151695617171481),(980,138555176222816),(988,1603336999258169389),(990,15089828501747556081668),(994,1445724206641094697),(995,136901412061238),(997,122416726315824528765820994),(999,229252134248484),(1001,18858614829),(1002,136903559774294),(1004,130870131137938629398536230),(1005,14362132566),(1007,1491011),(1022,936832844864520327),(1029,53331213230097),(1030,436893149219553288),(1033,136349240836228),(1035,1153061709319749822),(1037,14647012062339038109700),(1043,3800421130838347161625),(1051,12101519029247312207942),(1058,1819524075560099884),(1069,208915598549069),(1078,732949363068065805943653335046),(1082,12618036868861838114889),(1084,139654687866952),(1087,1878056573507805204),(1088,1720444885033271358),(1090,1013423726082072711),(1091,3468379737509561810952),(1093,3383639),(1094,2810185),(1095,3383607),(1096,2287643984011888607240),(1097,3416445),(1098,68726725288016),(1099,10537312308),(1100,1153061708313116883),(1102,1337624621243465764),(1103,99135717629532080812924953),(1104,3547327),(1105,1540282755446104086),(1106,17114521753),(1107,3383679),(1108,572025878663061559),(1115,21542985853),(1116,7674552683927042113669),(1118,69825297104955),(1119,17114521750),(1120,980480551374888635134881865794),(1122,115462211051653),(1123,1148519072331612310),(1124,2892097),(1125,34088417640484),(1126,17614319690372887953074616392818409476),(1128,12618036865013211799574),(1132,140202162593927),(1133,1720444885033271351),(1136,15101255830),(1137,86321931657268),(1138,1860020734655873062),(1140,136349710721076),(1141,262470492037476332793191841836),(1145,1878069770868662313),(1146,3416373),(1147,69822679785492),(1149,229256563433508),(1151,3383655),(1153,1261030437598470149),(1154,1261030437329993745),(1156,1153061707440586912),(1157,140202833739929),(1160,2547774),(1161,136349240819719),(1164,3121509),(1167,25502408829),(1169,905307647808536721),(1171,1121498015665127448),(1172,1396185707164614694),(1174,69822679760934),(1175,8523849790),(1176,31133049917338539434254358),(1177,2629929),(1179,21542969466),(1180,563017027187785764),(1185,13208364209366676987945),(1188,27985420410),(1189,68727664812126),(1190,68727664812112),(1191,169328482099236),(1194,12618144956902162448454),(1197,13134536697924198768681),(1200,3514711),(1204,6510329918),(1205,8389607486),(1207,3726481016211514793992),(1211,16980582584),(1212,1787965337157812228),(1215,1261030437330010129),(1217,14020966716627682312237),(1219,1878069771338817604),(1220,8389492784),(1221,141303955308668),(1223,9482419175391788892296),(1226,2951807853050911178760),(1229,7674638256168252850309),(1230,279245718563242001),(1232,436889297707237393),(1236,34088551858198),(1237,140203706245310),(1238,1261038134985170951),(1242,1261048030589820950),(1243,8523849783),(1244,1148555359906676919),(1246,16644841678),(1247,34088551882790),(1254,137454121574547),(1255,69827377766494),(1256,69827377766487),(1259,140203706269883),(1261,53331683164208),(1262,21475172369),(1267,10920801280799883444249),(1269,936844940499099784),(1273,16980574414),(1275,1117010917370028164),(1276,900799093062967305),(1277,1153061709118447806),(1278,27649646686),(1280,1013423728363749521),(1281,15237474527328594370598),(1284,4685936921012873895977),(1285,1153045214564835488),(1289,828750302635278469),(1292,21475205137),(1300,138551150108828),(1302,1148544363783618662),(1303,1585320401457192977),(1304,905324690909896837),(1308,13208332683068834390054),(1309,255046176679795866753950859272),(1310,1720444885033402430),(1314,1130533264211607716),(1317,828750302635278483),(1318,8412697197792869286036),(1319,1026936177184374916),(1320,193522570109019),(1322,1396149973036507155),(1324,140204377366732),(1325,1148557009912447198),(1327,140204712624301),(1328,6510215216),(1329,391842307055493139),(1330,13208332681418425950249),(1334,16980574236),(1336,136354408882380),(1339,423386198627786759),(1340,11437373169107428777991),(1342,62871559003799854209179781),(1344,27985436797),(1345,25503432811),(1349,25502392379),(1352,136353871487108),(1354,8781663611061588770958),(1357,175930383654953),(1360,262470492148165809933201719312),(1361,2576128491667288936085707345477676),(1362,25502392411),(1365,9187491968584946090036),(1366,1148541614467727495),(1369,1819512527466668073),(1370,208915598712877),(1373,3726571094801937276948),(1374,1153061707439792191),(1376,968378385771675814),(1377,210015244607582),(1378,31133418946813199999639560),(1379,1612345298225651719),(1381,7563903741933061734533),(1384,9445881505702410117273),(1387,1819630179841818665),(1388,855785096552431751),(1391,1148555359436914878),(1396,9298167939327006572692),(1401,69827377741886),(1405,1819512527802261548),(1410,101165338599559),(1412,828750302635262087),(1413,563003286044205078),(1421,8377105639140408215795171444056137),(1423,973052910991602402545413726274),(1424,1544791303614152742),(1428,53332421566486),(1430,7674764365205163180177),(1435,1153061709118496990),(1441,1153061708313141438),(1442,140754602811582),(1443,140754603188399),(1444,118211594543254),(1446,175925551816745),(1448,1878056574447427625),(1449,1819630178432114729),(1451,1612420065151172678),(1455,1013411083510292628),(1456,1333105624627838993),(1459,14899929286),(1462,1117019166727536681),(1467,1261048029516054545),(1468,16710697027),(1470,7563957791726800871560),(1471,169328482099220),(1479,6789090952341408063624),(1485,1071983720074371111),(1487,1148518522240155798),(1494,968375085693083795),(1495,2150190453584401461496005454520324),(1498,1540282755446136851),(1504,124826276812127629019258942),(1506,140754199961753),(1507,1153061709118447799),(1508,1143996227424518168),(1517,1603338098971279396),(1519,21475205161),(1522,136351724003460),(1524,136349710737540),(1526,136354543165644),(1529,855784546461073543),(1532,1117016417277452492),(1533,34086538346504),(1542,16710942820),(1546,38387195238940657974698025),(1547,1117003218775326857),(1548,981897982156275784),(1551,1892424),(1555,828762947488784520),(1557,1148540514217820232),(1559,69825498636350),(1561,9150274191577006022788),(1567,1130507972356915350),(1568,1540300898059345987),(1571,62568921720526574835605640),(1574,175926021578769),(1579,69825498636343),(1580,122406174444905658178486278),(1581,16980574304),(1582,16980435040),(1583,1387164214258737193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fa052c4fb0429 0x165445385e904c6 0x7640eb80e5008e 0x17f43d287030ce6) (w 0xa4428288cb11ee 0x214c5368047864e 0x2044437809d0a16 0x20e4438849110c6)) (q (w 0x12441938af30002 0x276000883910e2 0x3ea05ec49109b5 0x32605a80bf81e6) (w 0x6a404780cf02b6 0x130c13a872d07fa 0x19cc35d8343145e 0x20a443884911782))) (q (q (w 0x4b41768b1a81c7 0x23c05f815a81cb 0x1aec517872d0352 0xc7c171820901ca) (w 0x4b4281885d01c6 0x20e441488710922 0x2743f882ed0002 0x1a8c00c40e38022)) (q (w 0x3f4176812d0346 0x1d42048ac48033 0x74455983d281cb 0x10b408f86110bd6) (w 0x21d407dc1fb0aee 0x218c4458a030186 0x2742488011028e 0x20a407180bd0646)))) (q (q (q (w 0x30e43880011072 0x1cac52883770765 0x3f633986bb0ca2 0x43651788c913b9) (w 0x27ca088c491097d 0x9d44e7886f188e 0x19f41a0831f068e 0x1fc409681110d8a)) (q (w 0x43439681a9013a 0x20e4248882901c6 0x294000801110e2 0x30c42e810d0e5a) (w 0x20444e7886f01fa 0x21c4248801110c6 0x38c00088391052 0x30e0428c32814b))) (q (q (w 0x38e25d873f0d59 0x21bc104805b13e5 0x58407989cf1026 0x20e443884910aa6) (w 0x29404a82ed0002 0x2743f88011025a 0x124413f823880b7 0x40448980548223)) (q (w 0x1cb449180df01e6 0x204428588530222 0x20e4438849110c6 0x4b402d80a50002) (w 0x15604e87f10022 0x1b1202dcc1702b9 0x27cc39a8b451142 0x20a402a809d8b9a))))) (q (q (q (q (w 0xd0407684bc814b 0x19f42f888fb0136 0x1b1435e859111d6 0x1cd44a6827d04f2) (w 0x2044052886f14c2 0x123c24587f110c6 0x20a420480011072 0x29605480d08137)) (q (w 0x2ec079c02d14bd 0x11fc4f98411082e 0x5ec02a828d0b9a 0x4404d872d0352) (w 0x5be05182b08223 0xff412c852b1129 0x5fe0d980a103c2 0x1d0405c8177013d))) (q (q (w 0x6a426b819f033a 0x6ce20b83a68307 0x16740b5855b0b91 0x5fc1a481b30e82) (w 0x23c0d4817b02de 0xd020b5c28d10de 0xc7c0b381810c4a 0x1f40cf819b0132)) (q (w 0x2a4158407d816a 0x5cc0ba809f0e82 0x135c0cf819d0172 0x17fa04cc08f0352) (w 0x23d4364832b0726 0x47433a80ed12f2 0xd0406d823d0ada 0xc7c1a4896b1352)))) (q (q (q (w 0x1f401e80d30132 0xbdc146816b17d2 0x1cb40d4811110de 0x218c40884890136) (w 0xa440bd80550022 0x441c88290fe2 0x25a418f8b4480fb 0x17fa04cc5cd13e6)) (q (w 0xb2411f85fb0fb2 0xadc362811b023a 0x12fc58589690472 0x204403e809910de) (w 0x1fc4148805510c6 0x3ca03ec0011072 0x104420b80bb0516 0x27439689f30352))) (q (q (w 0x72204dc5cd08fe 0x2b7c2c5894d0c72 0xa5c42e831f064a 0x218c40889310f4a) (w 0x441c882900aa 0x2d4a04ec86f0522 0xcac32684430046 0x30c0ba8741078e)) (q (w 0x2d40b380bf02b6 0x204426b819f033a 0x123c245848910c6 0x440d480011072) (w 0x7443794023821e 0x232c4df823d0b22 0x8c18f834912d6 0x202c396809d0236)))))) (q (q (q (q (q (w 0x122c247809b10de 0x4443188110912 0x1fc4148817b00aa 0x85c00088391052) (w 0x7440dc402380fa 0x1644362811b064a 0x12fc5858969056e 0x8c04c886f1296)) (q (w 0x15443187f100fa 0x26e2011c0011072 0xb7c2bf8ad10ab6 0x1f609682ed066e) (w 0x296405681011595 0xa8404581e100fa 0x1f609682ed05fe 0x28c20f85631371))) (q (q (w 0x2e41d2818301ae 0xcdc09681a9033e 0x15844d5409d810a 0x2840bc80d101ee) (w 0x21404e82310516 0x4b40d4819d0012 0x7bc12c4009866e 0x4c054853f09f6)) (q (w 0x2e7c04f80cd0e82 0xa8c0b98175118e 0x2e405a8009007a 0x6a42cd819f033a) (w 0x26c17b880b0e5a 0x1f4096833702f6 0x20a400880550046 0x97413d822a8013)))) (q (q (q (w 0x252c4b482390b22 0x24244809910de 0x218c01182c500fa 0x2602a85b50022) (w 0xd1a009c5cd102d 0x80a011c341049e 0x110c077842d11a2 0x23d45bf894f004a)) (q (w 0x19cc33a888f1116 0x193430586350046 0x8e247848b0656 0x19ac2f881db11f5) (w 0x1b1435e852d0a62 0x1492012c72b112a 0xdf42b9407d811e 0x222c5bf894f176a))) (q (q (w 0x130c36286bb0bf6 0x9403e872d0046 0x218c40884710a32 0x1db44148011028e) (w 0x8e00088390012 0x2dfc4a780d50a81 0x223c47a8a7903ba 0xa445a986730cea)) (q (w 0xa9418f8066804b 0x105c05d82191172 0xf1c39587410d8a 0x123c405872d0c9a) (w 0x20a440884890916 0x8c01284710346 0x1fc43b6848310de 0x20e400881470012))))) (q (q (q (q (w 0x1ab2033c8630002 0x3542f8407d87ba 0x2c2c15b86bd023a 0xd9c03e864d0e56) (w 0x218c408802500ce 0x8c4148011028e 0x243b6848310de 0x8e3f880011072)) (q (w 0x44004876d0032 0x181405880c48033 0x27742448679033e 0x1d4204827f021a) (w 0x30c05380e2804b 0x1a8c012872d02e2 0x440d18337025a 0x1db401184831052))) (q (q (w 0x2600c80550012 0x23ac57d859112d5 0x55400440198c9a 0x2c1405f81648047) (w 0x1cb404881a9004b 0x8c10b833b04fe 0x214c00887f10522 0x33a033c0090a16)) (q (w 0x4b40d4815d0192 0x1c7c329839880fb 0x109403e4099884a 0xd1c39682750122) (w 0x4447d867513ba 0x142c429802303a6 0x19c0a5886f0012 0x26dc437400980aa)))) (q (q (q (w 0x11d42368bf88047 0x26dc43840559216 0x1fc423b886f00aa 0x19e0088009108e) (w 0x6ac5af83d5184d 0x24423806705da 0xdec2ee407d8022 0x8e23b80228137)) (q (w 0x21bc04ec8b713b9 0x21c4004884708ee 0x28f2053c72d00fa 0xc7c45383fb0a86) (w 0x280405d86fb072e 0x26f448f88850952 0x423b886f025a 0x19c053842710e2))) (q (q (w 0x2a60088009108e 0x277433a88f30ccd 0x3174437807d0e5a 0xc142ae40ad8012) (w 0x28f411e81670a26 0xcb40cd867d114e 0x2ec38386fb063e 0x247c1ee84a91402)) (q (w 0x2b40da812d137a 0x139462e886f0b1a 0x211c00888710152 0x42033c0670012) (w 0x24423806700aa 0x19e004884708f2 0x92054c93713b9 0x19c048807d042e))))))) (q (q (q (q (q (q (w 0x2442380a7036a 0xc2c4de40258022 0x19c0488025025a 0x440048847014e) (w 0x211c00880670c0e 0x1dc18640098012 0x744035401181d2 0x142c023884c804b)) (q (w 0x13fc3ef885910c2 0xb3c3a240478012 0x1ae100883a80cf 0x1a9203ec13d0079) (w 0x89433b40a78806 0x22056c27f13ba 0x142c40e40b18936 0x20d43fd88310e0a))) (q (q (w 0x4004806b0162 0x207403b84e28173 0x74c0e288350ff6 0x29f422580ce8187) (w 0x9d42128309034a 0x19d44ee83470e46 0x1d9435180c311e6 0x1f9405c81d30e36)) (q (w 0x2c427f8833038a 0x2e6000800900d6 0x2c441a81f70fa9 0x40048511103a) (w 0xcdc1c686ac8187 0x43f28009018b 0x207400887650186 0x2c405c883d0a22)))) (q (q (q (w 0x46000800900d6 0x109c0d684b30995 0x19d44ee87230173 0x1ac284883111e6) (w 0x4441785d90162 0x207a008c0010012 0x30ac009406b8a22 0x153c2564013863e)) (q (w 0x32061c47f14b6 0x11d4236844f1416 0x33e28888228193 0x175c03540d389fe) (w 0x28b406140d58f52 0x7dc42640c388fe 0x13fc42c87eb0a12 0x24e206dc0b10012))) (q (q (w 0x190c3278baf0b22 0x7ec2f484830866 0x298c075875d03ea 0x74c55d896f1476) (w 0x172c3f685090fd2 0x2427f87df01b6 0x36e05880770022 0x215a071c00901a6)) (q (w 0x2082077c82d0a16 0x1f1a079c5090a22 0x36c00880f3008a 0x11607180b10012) (w 0x216426e80e909ed 0x2427f80b1100e 0x21642da80b108e6 0x32206dc00909fe))))) (q (q (q (q (w 0x25bc3b580e3834e 0x36c42085d9181a 0x2405884ff00ee 0x33e00484ff019e) (w 0x2c8206dc5090011 0x15dc172895503e2 0x227a080c28f0aea 0x4361a58c41111a)) (q (w 0x147428f870b1585 0x124408681950223 0x2b5c1e4864c821b 0x187c348867b113e) (w 0x1dc4ca81510c3a 0x4b624b849506f6 0xf0c012813717f5 0x1da209bc07701d2))) (q (q (w 0x4dc06d883f08fa 0x4340968113022e 0x4f600880b1019e 0x36c41f80e30ed1) (w 0x29dc4438113026e 0x43403b837b027a 0x175400880b1019e 0x65c46041378012)) (q (w 0x1b744bc889f0b72 0x7ec07586950d62 0x28ec55d8a6308be 0x2c403b813703a6) (w 0x4de067801106f6 0xeb209ec0c9107d 0x6640898117116e 0x1ea403b81cd025a)))) (q (q (q (w 0x33c0868009026e 0x200a086c0110162 0x1a3428486c912b6 0x441a58351113e) (w 0x213a096c0090162 0x43436381378a12 0x24058837b025a 0x2082086c0cf0022)) (q (w 0x576004851101b6 0x1a4531887f0551 0x434067815d03a6 0x1a600880b10922) (w 0x142c3548b511005 0x2092067c7f71882 0x2c406780690a22 0x1a6004810d0022))) (q (q (w 0x242888477103d 0xa067c069021a 0x2a6c1a383ad04f6 0x247c383867d0bf6) (w 0x4401281990c66 0x1a406787a90162 0x3cc5bc85210012 0x43403480cf0f52)) (q (w 0x482001c0090162 0x1a0434386470856 0x222c348859706ca 0x185c30e840307fe) (w 0x2aec0128153081e 0x1a61bd807701d2 0x2aca067cc0d0011 0xd1c2f4863d0f9e)))))) (q (q (q (q (q (w 0x943e286330bc2 0x1dac241885f04b6 0x33c0e9896f14c6 0x2427f880710b2) (w 0x1dc02282c50022 0x4dc03440cf8162 0x2400880b1019e 0x36c31b885480d3)) (q (w 0x224c54183b2821b 0x1a1c1b2868d014e 0x21c01281fd0f7a 0x21e03b85a3045e) (w 0xdec04380690219 0x1a600880b1019e 0x17ec0e78baf0ce1 0x1e1c1f440878c8a))) (q (q (w 0x1bac04386950dba 0x7d40fd80eb0bda 0x28ec3638abb14c6 0xc03481d3099a) (w 0x33c1bd80b100ee 0x122409840698022 0xd3c27584ef021e 0x188444588ff136a)) (q (w 0x227c19b86950d16 0x1a41a583511032 0x2c400880cf06f6 0x1daa034c003008a) (w 0x1424426896f049a 0x11427f88611082 0x2c403b80030012 0x142442b40cf80d2)))) (q (q (q (w 0x1da405b872681d7 0x20fc09e824d035a 0x3ac2e78509109e 0x114067837b0006) (w 0x2403480110162 0x1dc42ec80e2816f 0x2d5c2e140e39096 0x43c0438c3f0dba)) (q (w 0x1b1c266845b004a 0x1dc51d81f106f6 0xe34006847f0f52 0x38c2e7833701ee) (w 0x33c05b896f008a 0x2c4001807700d2 0x33c09680090022 0x240018879004b))) (q (q (w 0x3a4036806480d3 0x1d8a032c7f7104a 0x11fc41580650d5a 0xcdc07b838d001a) (w 0x1a42e785110022 0x460128009008a 0x6b43b189f912dd 0x9405880c908f2)) (q (w 0x207c00485cf0a22 0x9407988790a22 0xe00880090006 0xa441558573129d) (w 0x184407684448023 0x11245638577085a 0x3f444588ff12aa 0xdec3a68491024e))))) (q (q (q (q (w 0x13340008067182a 0xc00484ff0e96 0x942418732804b 0x9600180db0e92) (w 0x1160e9858d1271 0x15dc4aa88f30d51 0x40018067008a 0x11244a486a880cb)) (q (w 0x19c1bd858d0922 0x24e2034c0010006 0x8a2036c61103a2 0x1bec35d805f0796) (w 0x10b403681fb1406 0x124409385b912aa 0x15142a3858d182a 0x19c1bd85f300ca))) (q (q (w 0x1b603480010006 0x17c38983231101 0x1244036888b12c2 0x19c2f985470b1a) (w 0x1aba02fc0010006 0x15dc0808955063e 0x1d4c034810f00be 0xdec60a873d004a)) (q (w 0x2c400484ff0e96 0x400180670922 0x1fac03184dc804b 0x19c09385d5178a) (w 0x216401280010006 0x217a031c00909fe 0x124427f8063139e 0x24000800300ce)))) (q (q (q (w 0xb1c07d895480c7 0x3f4191888b1406 0x49c00484ff017a 0x44460a837b0736) (w 0x400180670922 0x2c1405f86f480d3 0x1754397806d8352 0x240348bc505e2)) (q (w 0xc033849101ca 0x2a0435440698002 0x1a402f857712aa 0x19c058806306f6) (w 0x9601280010006 0x2f143fa860901d5 0x218400080671316 0x24001875509fe))) (q (q (w 0x1be462c8afa80bf 0x26fc083832503ba 0x41c008406383f2 0x46c08e801180c6) (w 0x21ac09382911262 0x2427f886106f6 0x17c000800300ce 0x1b2031c0b1004a)) (q (w 0x19d44ee873105e2 0x1fd4284885711e6 0x943aa805f00c6 0x9600180090162) (w 0x9427f80c310bd 0x123c1ce405f8012 0x403381270916 0x1c1c47986bd0cea)))))))) (q (q (q (q (q (q (q (w 0x1fac02f8c5f0bf6 0x1d2c60680b1178a 0x942e784ff0006 0x10d401e40638012) (w 0x1af403184be80d3 0x24606805f11e6 0x14243a4405f8162 0xc03380090c12)) (q (w 0x1e8400640638002 0x11fc2e780f700db 0x24031873d010f 0x23ec36a40b78006) (w 0x49c245848f04d6 0x16d4000800300ce 0x341e3829f03a6 0x173c19b80f7071a))) (q (q (w 0x4033837b0012 0x36c3a480630e7a 0x18e00180b70ea6 0x1b623f846f00d9) (w 0x474036801110a9 0x213c14889310236 0x19c1bd81270fd2 0x173c5e280010006)) (q (w 0x2c402f80630a12 0x9aa008c0250012 0x20dc14f848b091e 0x49c479868d0daa) (w 0x4001806706f6 0x2dc03687f2816f 0x18c5e280110c12 0x16d4000800300ce)))) (q (q (q (w 0x2c400480250b9e 0x124443c401180be 0x24000800300ce 0x2400186be804b) (w 0x217c02384dc80bf 0xb1400484ff1046 0x4449680ee808f 0x18e05881f90522)) (q (w 0x11c0318a0910f1 0x4405880250012 0x17545e287c6804b 0x24008802500be) (w 0x9600880090a2e 0x2427f805310c1 0x1b4431e8020808f 0x317c3ec88f30e6e))) (q (q (w 0x21ac07781d30043 0x19c02381f9038a 0x11e2d180030002 0x17ac14a811f1145) (w 0x19442280450706 0x12442c683451102 0x1334000800300ce 0x1aa438688790a42)) (q (w 0x11c06980f311e6 0x2c40088009004a 0x11fc0098528804b 0x8441540138fc6) (w 0x74c3f181f90026 0x20943a1882105e2 0x1424288858901a6 0x403380250b9e))))) (q (q (q (q (w 0x2c400180110012 0x2423b87a88023 0x4e000800305b6 0x1c5a010c1ab0191) (w 0x23cc31e8b610172 0x1764284874903a6 0x82012c0090006 0x4c01280218bb2)) (q (w 0x4416d80b10012 0x1afa009c0010006 0x4416d80130042 0x600480010006) (w 0xe16287df0925 0x1052004c20705b9 0x12841f54011883a 0x16b2009c00d04aa))) (q (q (w 0x9620183a1079e 0x12b2022c3e50f31 0xcb4560404788fe 0x17e05a803c80a7) (w 0xf2031c4b50b89 0x90c25a81bf08aa 0x10f4237804706d6 0x52032c47f0862)) (q (w 0x306200ac12f0712 0x1b623684750b0e 0x11b423a85870019 0x2e3a058c5d30356) (w 0x13a42dd408f811e 0xcb42a8809e816b 0x2de05d8417054a 0x28e205fc5d31211)))) (q (q (q (w 0x4d42d240c383ea 0x18bc0f38484819f 0x11c34f80db8002 0x4046843106ae) (w 0xdcc5a3814e81c7 0x1b3441440e98b9a 0x13ec42e40eb8002 0x142c0758c1501db)) (q (w 0x436640ef8a1a 0x18ec02e845681e7 0x7c40d48a0302b6 0xb9c05e831f05c6) (w 0x39439685a10f02 0x424884fb10ba 0x3cc07787f1017b 0x1434285810301d6))) (q (q (w 0x3a443840e58002 0xb3c00080e501e6 0x39423b816c81cb 0x38e000808d01c6) (w 0x13ec29d80c70d65 0x142443740c78282 0x3a6085813881cb 0x3ae07185090ea1)) (q (w 0x178c28289330291 0x13440fc83271122 0x3ac03b881110c6 0x13ec42e800b10e2) (w 0x1434285882901ca 0x120c07240ef8002 0x6dc14280ca81ef 0x14429980970426)))))) (q (q (q (q (q (w 0x2bc3cc8465000a 0xcb423f804714e2 0xf440f589f700a6 0x143421880e3057e) (w 0x39427d84bb0a16 0x3dc07787f10536 0x1cac12f40058002 0x19ec362855f14a2)) (q (w 0x112028c61f0c42 0x14c13480470b62 0x37c1e88005029e 0x1fc414d805102a6) (w 0x13ec438885d01de 0x39421885370016 0x143403b881110c6 0x4285882901d6))) (q (q (w 0x1628480e518b6 0x1e4c32588451179 0x19f43108bdf1536 0x1e8c2cf84bf0d8a) (w 0x2044431849114ee 0x1162e580ec8017 0x2c438814b0fe2 0x142c41484830eda)) (q (w 0x1441c80e30ea2 0x21bc62d850d10de 0x9443f140058a12 0x26d204bc823103e) (w 0x26dc00240af81ba 0x37600083308197 0x1ec1df81af0a35 0xbec09280dd007a)))) (q (q (q (w 0x11c40d181030606 0x2e6c168407b8002 0x16cc22840e3859a 0x10c428783570bce) (w 0x26a072c00100ce 0x26e204807504fe 0xd04339888f0595 0x2c7c4a640eb83f2)) (q (w 0x29942a5856d0dc6 0xb143ef88ff09e2 0x23aa077c37b045e 0x1bec3458bdf004a) (w 0xc9419080ef0ce6 0xa7c117848f01d6 0x218c16287df06f6 0x20a400280ed004b))) (q (q (w 0x154285843f02da 0x32c286887101ca 0x407440558ea2 0x21c454888be8197) (w 0xdec08c83ae81cb 0x15e410d838481d3 0x1a0c4bc842d0532 0x3ae08c82c50fbe)) (q (w 0x32c00289b701c9 0x11428640e59072 0x142c02a80e51052 0x408180ce808b) (w 0x4ec0a1803c80ab 0x2fca065c8e10196 0x33e000829b0416 0x79428580bd1051))))) (q (q (q (q (w 0x15441c887105ce 0x1143f881030aaa 0x2d7c16d40bd8002 0x40c02a82e7017a) (w 0x43a880450fe2 0x31c405872c817b 0x211c285850d1052 0x1db402287f10196)) (q (w 0x19241ec855681cb 0x84c02985390516 0x3b6000829b09f6 0xafc13884df0ad5) (w 0x8b4514828500a6 0xdfc35283fd01da 0x384091810f0082 0x240c4da872d01be))) (q (q (w 0x5ec028880b02a6 0x168c2da85db01ca 0x1dc14d881110c6 0x13ec42e88290a1a) (w 0x211c28580bd0862 0x1143f888390196 0x1a92020c001000a 0xbbc39683750812)) (q (w 0x143403b8141018e 0x211c28580bd1052 0x14e02287f10196 0xbbc02b86530729) (w 0x142d18141066e 0x32c14d84fb0a16 0x14c00080450fe2 0x10641c804110e2)))) (q (q (q (w 0xcb405b8285005d 0x225c09f80dd0d5a 0x150c3b6810f034a 0x17cc00588870cda) (w 0xdec002829b0922 0x1143f884fb10ba 0x20a428680770082 0x2e00080bd0a16)) (q (w 0x33c19c80d91025 0x11c4351830f0e82 0xa6c44b813f0902 0x402287f1066e) (w 0x224c27985ac805f 0x1db402c86190fa6 0x13440058871005e 0x29c11783b30d36))) (q (q (w 0x7f4431881106f6 0x1dc27d885d000a 0x20a402080bd0a1a 0xbe021800b8a16) (w 0x67450081770e81 0x216a021cbed035a 0x125c24a840d1126 0x54444389950c32)) (q (w 0xcb4021809e80a7 0xb405d89bc8087 0x10c0f4828b057e 0x1fc414d8475165a) (w 0x40d68427008a 0x10bc1af889e805b 0x1a442f485b907be 0xc8c559888b11fe))))))) (q (q (q (q (q (q (w 0xf0c20786170c3a 0xb406f815317f6 0x14c0878113022e 0x134401780ad0e5a) (w 0x1dc4088863000a 0x1041bd80bd0a1a 0x13ec42e850b1052 0x129a002c00b108e)) (q (w 0x2f1c19b8a4506da 0x174c1d281e90a72 0x1fc400288710956 0x40058847008a) (w 0x45435640058a12 0xb42005c00101ea 0xb608c81f91222 0x13b2017c37b0a4d))) (q (q (w 0xa41d14041911e 0x1a2c31d806f0442 0x10e3e58b528053 0x1d413f863f0e69) (w 0x19cc2b888e4808b 0xefa029c96b0682 0xf202bc001034a 0x70202cc07f0112)) (q (w 0x4102406f8002 0x226000823280ff 0xb0204fc0010569 0x444b40a78002) (w 0x2de00080f8815b 0x42a05ec00101fd 0x410840c78002 0x33e000829a8197)))) (q (q (q (w 0xbf206cc00111d1 0x412040e58002 0x3be000830081db 0xc4207ac001124d) (w 0x418a40f78002 0x3ee000831681f3 0xec207ec0010631 0x41dc40ff8002)) (q (w 0x41e000814e8203 0xfb2085c0010c1d 0x41fa410d8002 0x45600084068223) (w 0xaa08fc0010c19 0x411d402b8002 0x48e00081ba8243 0x1162096c0010ac9))) (q (q (w 0x431741318002 0x4de00085ee826b 0xc0a09cc00108c1 0x42d5413b8002) (w 0x4fe0008312827b 0x2f220a0c001061d 0x439d41438002 0x53e000875e8293)) (q (w 0x1d820a9c001046d 0x421d415b8002 0x59e00084d482bb 0x2320b5c0011555) (w 0x43ba408d8002 0x5be000877e82db 0x55a0b8c0010f2d 0x408141578002))))) (q (q (q (q (w 0x5d6000824a8207 0xaf20bbc00105cd 0x40f341798002 0x60600088e282ff) (w 0xbd20c1c0010539 0x417941958002 0x67e00081e2833b 0x77a0d3c0010585)) (q (w 0x412b41af8002 0x6d600083e68367 0x2020dbc0010779 0x408240818002) (w 0x6e6000840a820b 0xd5201cc0010071 0x428741bb8002 0x494525803c8003))) (q (q (w 0x20a2041c0831462 0x21ba0b5c74302d6 0x1a740af41bf8f52 0x6740c081b1036e) (w 0x6c618f81228303 0x1a5a0dbca290425 0x5452741c18272 0x3f4000812f0076)) (q (w 0x5600284310206 0x19c3a880010931 0x2dc03181c0825f 0x21ba031c06508fe) (w 0x1062031c063125e 0xc39580e70d32 0x179452a80930d82 0x19cc33b867b111e)))) (q (q (q (w 0x18c41489b70a0a 0x1f7c3f88863064e 0xe4238839025e 0x18e0ad812d0079) (w 0x19605b80c70079 0x24e063819f00fd 0x27dc01e80b701dd 0xac0d381b90126)) (q (w 0xc06780550ea2 0x41c0314003800a 0xcb417182070412 0x2060d380cf0102) (w 0xe42380031071 0x4c401e818909e9 0x1ab45a481330252 0x67407e81030862))) (q (q (w 0x29e0cf80a6816f 0x39e0ad8167007a 0x56c01e80c7014d 0xe4c367872a814f) (w 0x3f624d8002818f 0x3bc170820900c9 0x4a632981c281df 0xac0b889b70e79)) (q (w 0x4be002817f025b 0x1f8a098c5110005 0x36c02a808d136e 0xc098802b0e86) (w 0x4ba02ac00501fa 0xe41c8408d82f2 0x5409680cf0073 0xc08880fd011a)))))) (q (q (q (q (q (w 0x19cc021408d800a 0xb44334888f0d82 0x7e40238b49021e 0x3d43a6874b064e) (w 0x13fc0bc802b0fbe 0x25dc00280db0862 0xe6c00180fd011a 0x3c01c404380aa)) (q (w 0x3e3f380cf02f2 0x56001817f0029 0x43c2188b49008d 0x144440f80771122) (w 0xc9c0fc89b71092 0x1d1c00184ff1082 0x3c07e8043002a 0xe001804301fa))) (q (q (w 0x3f4167802b0e89 0xe0028003105e 0x1d42007c00510a5 0xe2c01e4015833a) (w 0x27ac08380e68073 0x1cb410a81a90166 0x1aec2618a2f07fa 0xc9c0aa88291782)) (q (w 0xc00a84910206 0x10e0b88751000a 0x94402188a90005 0xb62021c5990006) (w 0x2b6202ac1a7040e 0x202046c1a70412 0x69c067809317ca 0x10e021886f0fe2)))) (q (q (q (w 0x10c040c9d10005 0x307c42e40438936 0x36e62b80028167 0x154c214810f0d4d) (w 0x13945b640e7918a 0x117442e40fd800a 0x41c0f680e701fa 0x5dc0da816f01fe)) (q (w 0x36406d87f1019e 0x10c24881710ea2 0x8e206dc0050006 0x192a073c49104f6) (w 0x2a6a07ec3290646 0x124445e864b070e 0x1e8c07380fd01ce 0x21bc53688630922))) (q (q (w 0x20402180db0006 0x3f607f81ec81b7 0x27f2083c0f30e85 0x33c1e2831f1782) (w 0x1d2c60a80f50e7a 0x144408380f30e92 0x10c001849102e2 0x3ce00280db09fe)) (q (w 0xb1408c80af012d 0x185a04bc0030922 0xf140a4831f1782 0x20ac067817900ee) (w 0x124442a885f0fe6 0x30ba057c00509fe 0x39c0288793108a 0x1fac3ae8a770b3e))))) (q (q (q (q (w 0x12443ef87e30fda 0x13fc2ea8483029e 0x3cc2888097015e 0x36c27f80430006) (w 0x160c52740438102 0xc9c074806a80a3 0x13fc420843f05b6 0x1ae0218003108e)) (q (w 0x227c23581fb1199 0x165c2dc8a39032e 0x187444588ff0d22 0x1dc1bd81490c2e) (w 0x1f9c0bc849b01aa 0x10fc16d883f00d6 0x13fc42088430ffe 0x140218003108e))) (q (q (w 0xb3405a82d080d7 0xb6c08c888f114e 0xc9c001843f0086 0x10c27f8841086e) (w 0x3ba040c06b0b1a 0x10c0498261019e 0x220204bc179019e 0xb8418f81f10882)) (q (w 0x5e4067810f01da 0x542057c8a711fe 0x10fc16d80af0332 0x2104001883f099a) (w 0x2be002804309fe 0x1dc05786170291 0x5e404b8511103e 0xb6c42380810fce)))) (q (q (q (w 0x10c0358003087e 0x26b400f80ea8007 0x11dc001401f8232 0x26dc00288550087) (w 0x594045812480d7 0x6740d5808182be 0x152045c1030006 0x24c09086a300fa)) (q (w 0x53c3f44055819e 0x214c00185d900d6 0x284c16a406b800a 0x16cc0b0407d82c6) (w 0x12ec23b81be812f 0x2d64db80af8006 0x1c7206ac26d0005 0x5c0a781ad0152))) (q (q (w 0x129406a85d90936 0x2bc2c68003016a 0x3562ec814e802f 0x20e406a80b50fc9) (w 0x20200bc0170006 0x1d42040c1ab0206 0x8c001408b8116 0x36e0d380238fe2)) (q (w 0xf407f8767026d 0x29e04980a700ca 0xa2406f84d30039 0xc7c1968101035e) (w 0x2f940538209011a 0x1fc4067809300aa 0x36c05785a3016a 0x55c034401d8116))))))))) (q (q (q (q (q (q (q (w 0x594584808302be 0x5dc00281030356 0x1cb4048841280ab 0x3419f80a904ea) (w 0x6ac236858d08ea 0x11e400140838006 0x1cb405d899a8117 0x221413a827f00d2)) (q (w 0x22c00889bd067e 0x40c23681ab0106 0x7402181710006 0x20e3f880050ea2) (w 0x1d4404180550005 0x1407e807e80ab 0x2f9433e853480ff 0x247c05d8a010e0e))) (q (q (w 0x27439681ad137a 0x11dc437892f063e 0x8c001801d0842 0x73c4998bde8107) (w 0x23623c876c8117 0x1b242ef8bdb10d9 0x186430e81d506c2 0x167c53b877912f2)) (q (w 0x1de2048c63500ee 0x261c30c81510226 0x244551852d06ba 0x24bc19483230c96) (w 0x21bc2c68439011a 0x20c41480770086 0x218c00e801700d6 0xc16280551022)))) (q (q (q (w 0x8e24d801d8046 0x62a021c5110039 0x260c49488db055e 0x224c388858d0726) (w 0x8d433e866b0d92 0x11dc36e86d50db2 0x13342fb81f9064e 0x4d43a5874d0e7a)) (q (w 0x5c035804302d6 0xc00e85d909fe 0x208a02ac7df0046 0xb619384ff005a) (w 0x172c4ce80b90e51 0x13fc08c8327005a 0x1c72016c0030bb2 0xb406481ad013a))) (q (q (w 0x5c0218477046a 0x8c001801d0bb2 0xc00e80d500aa 0xb740db80628007) (w 0x5e406784ff0246 0x16cc05e84f4802f 0x5200ecbad00fa 0x5b44624015832a)) (q (w 0x6f409f4023833e 0x2fa2016c00310e2 0x67404a81610046 0x1044023402381b2) (w 0x21ba021c5cd021a 0x4e404b402d805a 0x1d4400a80950206 0x61424340479072))))) (q (q (q (q (w 0x12ec0238001016e 0x21c401685a309ca 0x11e00188390ea2 0x42c00684c90665) (w 0x128c081800116ce 0x60400e83f9030a 0x1d4441c8047108e 0xc272801510e2)) (q (w 0x2ba406583068003 0x236400ec065007a 0x4e421885850d5a 0x21c441c85a307f2) (w 0xc841a040478006 0x18e1928c4c80ab 0xb427284cf008d 0x206c5bb4047800a))) (q (q (w 0x203436280270c42 0x18c32587351342 0x20a443184091432 0x18e414807300aa) (w 0xa043dc89191569 0xd1c02a8063064a 0x218c26687df0682 0x400780470fe2)) (q (w 0xea435a4001805a 0x224c3608aa5097e 0x19cc33a867b11fe 0x1f7c06380010006) (w 0x20a4431802d099a 0x5d2000c00f008e 0xed42e982830026 0x1942518b6707e6)))) (q (q (q (w 0x6140028431155a 0x133c218818307ee 0x11c01685a309ca 0x21c441c8001108e) (w 0x211a000c0050006 0xe0414f40138102 0x1b041ce4047891e 0x1b5436d867d1126)) (q (w 0x122c063826b0dba 0xdec266829f008e 0x8c3a840558006 0x1cb4087808e8047) (w 0x1b042d487350ade 0x1b5436d889312c2 0x11c33080c704d6 0x5401684cd0fbe))) (q (q (w 0x8c414837b001e 0xc3a881030002 0x4e3a880150026 0x22542d683c90489) (w 0x14bc44a40158a5a 0x26f2011c0191542 0x211c001887102fa 0x20a4074831f00aa)) (q (w 0x400987f102aa 0x63ef800f005a 0x4e01e810b1399 0x69c06783350011) (w 0x4e03280128013 0x4240d7824901c9 0x82417082dd0096 0x33c04981210026)))))) (q (q (q (q (q (w 0x44388009034e 0x1400184e5099e 0x41452640018b32 0x6143428a4f15d2) (w 0x1427f80670862 0x624d80008013 0x21c2009c4b70251 0xb6001882d0a22)) (q (w 0x12e016804302e1 0x18e41c86b71051 0xa640ea80610bd1 0x18ec335821f0446) (w 0x152c4a180410dba 0x180c57d85f50dc6 0x7e418e8297064a 0xc000827f10c6))) (q (q (w 0x68c06e805a8083 0x1cb202dc0ad021e 0xf7402d804100f6 0x20a42388481001a) (w 0x1060078063024e 0x2ca02dc50110b9 0x72020c7510082 0x10c40b48139099e)) (q (w 0x168c41488390a02 0x26200ec005005a 0x18649181250256 0x419281f300a5) (w 0x163c20088ea80a7 0x1b042968a8b0b52 0x19d433d89891126 0x430189dd04fe)))) (q (q (q (w 0x18c030872c80c7 0x40c431882900a6 0x211c00785a3024e 0x1043a8801d087e) (w 0x3e3f8802d0096 0x7628881b30e85 0xb407c802d001e 0x109402c8056801f)) (q (w 0x7400787508083 0x181c0b5400f805a 0x1d42007c02d001e 0x3e00787430a22) (w 0x76000827f05f1 0x12e00080050055 0x19ac310888b003d 0x14b42d687070df6))) (q (q (w 0x18c325848f0046 0x2ca402986031616 0x1f7c021886f052e 0x464288885310c6) (w 0x4007802d0096 0x7e28887f1000a 0x7c025c511108d 0x14440a5886e803f)) (q (w 0x874266889c80b3 0x75401381f110ba 0x43c08f8b9f0a02 0x33c319897f120a) (w 0x1c40bd881110a6 0x144435180410e5a 0x9fc33f80050002 0xac35180410e5a))))) (q (q (q (q (w 0x40168511001e 0x5434d4027800a 0x1de402d8661008e 0x204443181130083) (w 0x4288802b10a6 0x3840204047800a 0x20444318047029a 0x4288802b10a6)) (q (w 0x9dc1a04041800a 0x224c33d8a8b068e 0x180c02086190c3e 0x218c42980270eda) (w 0x16400782c50a22 0x140018001005a 0x10619b8016804f 0x7e0258027003d))) (q (q (w 0x4ec02b8b7d0a35 0x8a013c471034a 0x20ac5948053002a 0x209c00e83810086) (w 0x20943f1811903f2 0x3c01588210fee 0xb441480d3103e 0x560028001003e)) (q (w 0x8e04380c50081 0xb400f8829002a 0x45401c40158002 0x63444c8a95026e) (w 0x5f42a781910326 0x127428884ab137a 0x7e00a802d0ba6 0x1c8201cc5d300d9)))) (q (q (q (w 0x46401c81ad003a 0x34c0fc8079103a 0x54016800f1052 0x3e000801f0fc6) (w 0x7c007815d1051 0x2007c02d002a 0x63c3984015969a 0x11401980370076)) (q (w 0x3ec0a985670ad2 0x21840b6813503f2 0x50c43884ff02fe 0x212c00d839b0eaa) (w 0x1400080030fea 0xac37f87a6803b 0x1fd4425839b003a 0x7600280010006))) (q (q (w 0x37c03281b117f5 0x1d5403b887101ee 0x74000800302de 0x76001800f0036) (w 0x1a4527804f0099 0x5cc09b401f800a 0x1ff4068803d019a 0x26ac006841f07b6)) (q (w 0x292016c1250a9a 0x66a019c28b083e 0x12c4233813700be 0xb41a48033001a) (w 0x105c024402d824a 0x40c00f802d076a 0x28c01f401f8a9a 0x2844c7402d86de))))))) (q (q (q (q (q (q (w 0x275c59b8349019a 0x34258859d1356 0x275c0ac400d8a9a 0x3420b84b90176) (w 0x40c00f8085005a 0x35c129402d8a9a 0x3420f89eb01a2 0xd403782b30692)) (q (w 0x36016801f0062 0x1a944ed81f101e1 0x9fc2048075008a 0x153435684b90002) (w 0x1fc4033809b10ba 0x6cc452872d108e 0x2d9a00fc00100f6 0x12dc0dd80070756))) (q (q (w 0x19c00483bb0016 0x1d442e780ad0086 0x17414982228013 0x19ac32280290bd2) (w 0x23fc08e811b004e 0xdec01787170dba 0x7e4004809b0bee 0x1cf43a884ff0e96)) (q (w 0x7c3a4874d0e8e 0x1400081270736 0x1cb40d4800c8013 0x19c012880b10ba) (w 0x6cc45288470fe2 0x402181710736 0x154033400b8006 0x1d4427f874b0026)))) (q (q (q (w 0x2400587490e8e 0x3c1cd804302e2 0x260028127003a 0x2407c80230ea1) (w 0x1fa004c001003a 0x2e000800500a2 0x27c06081870341 0x12e41a4813d0282)) (q (w 0x1c2348089028a 0x1408880ad0016 0x23aa003c001044e 0x1b140e7872b002a) (w 0x187c31085df0cf6 0x2ca4133884d0c3a 0x172c4da82b9052e 0x401580770232))) (q (q (w 0x1b243be400b800a 0x1a6c13589790daa 0x31c1178113022e 0x13341bd845b03fa) (w 0x2c3f687e90fd6 0x10fc00384ff0866 0x1dc0a3839b0056 0xc00084830fbe)) (q (w 0x2ac4174007800a 0x211c27f88410b96 0x51c1cd80070fce 0x4007801d0012) (w 0x1884362872a800f 0x2ca40fe89b50032 0x21bc08c808b00a6 0x1dc43188530fe2))))) (q (q (q (q (w 0x14000802b0fbe 0x1fa402a87ea801b 0x3427f84330016 0x400287df0056) (w 0x21042e5882e8017 0x1f9c42384ff0026 0xe6c00380430016 0x4004801d001e)) (q (w 0x2e043814a800f 0x23fc4bc81f10051 0x45c135869b173e 0x31c117810f0226) (w 0x2174266837b08b6 0x7f44088863019e 0xc000807710a6 0x15a4139400d800a))) (q (q (w 0x6ec06b80c1041a 0x11a425c8b451372 0x83c2a680ad00d2 0x4e0028337019e) (w 0x8e43c585911565 0x122453b894b08c6 0x1db4574857d15be 0x83c00989ab00ca)) (q (w 0x2044437800d0a9a 0x2c067839b10c6 0x14000802b066e 0x4e0628016801b) (w 0x419b800b001a 0x340098846801b 0x24003800b066e 0x1e000801d001e)))) (q (q (q (w 0x1c3aa802110e1 0x64413740098006 0x2e45f844708ea 0xe3a006c5d300ce) (w 0x3240d687170f1e 0x1d4427f874b06f6 0x3405887490e7a 0x3c1cd80090ba6)) (q (w 0x260028001000e 0xc00d816f0ea9 0xe9426380be801b 0x11b40bb80ff0022) (w 0x1d442e980cf0206 0x1c004800d02ba 0x1cc41ba838e8013 0x111c25281ad16ce))) (q (q (w 0x176443087a7107a 0xe6c3fa887109fe 0xc000885700ee 0x354438400d800a) (w 0x24003800f001a 0x174c005400d8006 0x4655e833c8017 0x177c47f86791286)) (q (w 0x1c8c13f89e70c76 0x20c40fc80c9035a 0x2c2e987e50fb6 0x38a005c0050002) (w 0x15ec30b831f111e 0x153459b81511686 0x12ac08c85d310ba 0xc7c23a84a68027)))))) (q (q (q (w 0x187c13f867b067a 0x3240d681510e52 0x4642e5801309fe 0x4e00085d300ee) (w 0x170444c83dd0a0d 0x1e7406185430a96 0x400180050736 0xd6c2d789fa802b)) (q (w 0x1a4c19e889f063e 0x5436e86db0cfa 0x24143bc80df0dca 0x56000827f0956) (w 0x23fc33d80110f39 0x9fc00a86170c3e 0x3243ae81ad0e3a 0x1fac22d811308f2))) (q (q (w 0x1fc427f8477046a 0x1dc00580130fd2 0xc00087df0ba6 0x34004800f000a) (w 0xe6c5b64003800e 0x184c002800102ba 0xc003800d001e 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h16 h28 h30 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h110 h116 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733144 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,(R u1 Z5 1),(R u1 Z5 1)⟩,Z957,Z2020,Z3378⟩,⟨Z175,(R Z1205 u56 56),(R u110 (R u106 Z2373 106) 110),Z3632⟩,⟨(R u106 Z500 106),(R Z1446 u96 96),(R u120 (R u116 Z2679 116) 120),Z3876⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z1782,(R u121 Z2942 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4106,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1013 u28 28) u52 52),(R u120 Z2054 120),Z3439⟩,⟨Z285,(R u121 Z1274 121),Z2413,Z3672⟩,⟨(R Z534 u15 15),(R u32 Z1554 32),(R u37 (R u21 Z2720 21) 37),Z3906⟩,⟨(R u79 Z776 79),(R (R Z1839 u44 44) u52 52),Z3155,Z4013⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,(R u21 Z1079 21),Z2188,Z3512⟩,⟨(R u79 Z346 79),(R Z1339 u122 122),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3762⟩,⟨(R u79 Z557 79),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2804,Z3927⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),(R Z3258 u123 123),Z4032⟩⟩,⟨⟨⟨Z147,Z4153,Z147,Z147⟩,(R u21 Z1140 21),(R u110 (R u101 Z2304 101) 110),Z3572⟩,⟨Z460,(R Z1391 u123 123),(R u116 Z2583 116),Z3816⟩,⟨(R Z615 u108 108),Z1728,(R u120 Z2893 120),Z3948⟩,⟨Z921,(R u37 Z1960 37),Z3319,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,Z2029,Z3412⟩,⟨Z180,(R u120 Z1221 120),Z2382,Z3645⟩,⟨(R u106 Z504 106),(R u85 Z1482 85),(R u120 (R u116 Z2684 116) 120),Z3880⟩,⟨(R u110 Z713 110),Z1796,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3998⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4111 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),Z2064,Z3456⟩,⟨Z289,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u79 Z2417 79),Z3718⟩,⟨Z542,(R u32 Z1562 32),(R u101 (R u85 Z2746 85) 101),Z3911⟩,⟨(R u79 Z808 79),(R u116 Z1847 116),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z4017⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3519⟩,⟨Z401,Z1358,(R u110 Z2477 110),Z3776⟩,⟨Z567,Z1659,(R Z2829 u56 56),Z3932⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),(R Z3263 u123 123),Z4037⟩⟩,⟨⟨⟨Z152,Z4159,Z152,Z152⟩,(R u85 Z1156 85),(R u101 Z2316 101),Z3578⟩,⟨Z471,Z1423,Z2613,Z3824⟩,⟨(R (R Z639 u5 5) u15 15),(R u106 Z1752 106),(R u120 (R u116 Z2903 116) 120),Z3953⟩,⟨Z927,(R u37 Z1972 37),Z3325,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4097 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,(R u120 Z2043 120),Z3424⟩,⟨Z185,(R u57 Z1239 57),Z2388,Z3656⟩,⟨Z515,Z1532,(R u120 (R u116 Z2690 116) 120),Z3884⟩,⟨(R u79 Z756 79),Z1809,(R u57 Z3112 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4125,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u121 (R u106 Z2093 106) 121),Z3495⟩,⟨Z300,Z1315,(R u79 Z2424 79),Z3724⟩,⟨Z546,(R u79 Z1595 79),Z2773,Z3917⟩,⟨Z816,(R u37 Z1875 37),(R u110 Z3200 110),Z4022⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R (R Z2219 u108 108) u123 123),Z3525⟩,⟨Z405,(R (R Z1366 u28 28) u59 59),Z2541,Z3783⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R u120 Z2841 120),(R Z3937 u60 60)⟩,⟨Z897,(R u37 Z1915 37),Z3296,Z4042⟩⟩,⟨⟨⟨Z158,(R Z4166 u60 60),Z158,Z158⟩,(R u85 Z1168 85),(R u110 (R u106 Z2362 106) 110),Z3613⟩,⟨(R Z484 u42 42),Z1430,(R (R Z2619 u52 52) u59 59),Z3841⟩,⟨(R u79 Z648 79),(R u106 Z1758 106),(R u57 Z2925 57),Z3960⟩,⟨Z936,(R u101 Z1995 101),Z3331,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4101,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,Z2048,Z3433⟩,⟨Z247,(R u57 Z1251 57),(R Z2408 u15 15),Z3663⟩,⟨Z522,(R Z1549 u96 96),(R u116 Z2697 116),Z3900⟩,⟨(R u79 Z771 79),Z1817,(R u121 Z3132 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u121 Z2106 121),Z3506⟩,⟨(R u79 Z334 79),Z1331,(R u79 Z2428 79),Z3756⟩,⟨(R u79 Z551 79),(R u79 Z1599 79),(R u120 Z2792 120),Z3922⟩,⟨Z830,(R u101 Z1891 101),(R (R Z3232 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,Z2276,Z3566⟩,⟨(R u65 Z434 65),Z1378,(R (R Z2563 u52 52) u58 58),Z3789⟩,⟨Z599,(R u101 (R u65 Z1704 65) 101),(R u120 (R u116 Z2886 116) 120),Z3943⟩,⟨Z903,(R u110 (R u101 Z1939 101) 110),(R u120 Z3307 120),(R Z4047 u60 60)⟩⟩,⟨⟨Z164,(R u32 Z1190 32),(R u110 (R u106 Z2368 106) 110),Z3617⟩,⟨(R u106 Z495 106),Z1440,(R Z2646 u123 123),Z3868⟩,⟨(R Z669 u69 69),Z1771,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3984⟩,⟨Z945,(R u101 Z1999 101),Z3337,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4087,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,Z2022,Z3388⟩,⟨Z176,(R u120 Z1215 120),(R u110 (R u106 Z2374 106) 110),Z3635⟩,⟨(R u106 Z501 106),(R u21 Z1461 21),(R u120 (R u116 Z2680 116) 120),Z3877⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z1785,(R u121 Z2944 121),Z3993⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4107,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1014 u28 28) u52 52),Z2055,Z3447⟩,⟨Z286,(R u121 Z1277 121),Z2414,Z3689⟩,⟨(R Z538 u15 15),(R u32 Z1557 32),(R u101 (R u85 Z2736 85) 101),Z3908⟩,⟨(R u79 Z804 79),(R (R Z1842 u44 44) u52 52),Z3158,Z4014⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4135,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R (R Z2191 u44 44) u59 59),Z3514⟩,⟨Z372,(R Z1340 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3763⟩,⟨Z558,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2806,Z3928⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),(R Z3259 u123 123),Z4033⟩⟩,⟨⟨⟨Z149,(R Z4156 u60 60),Z149,Z149⟩,(R u21 Z1142 21),(R u110 (R u101 Z2307 101) 110),Z3574⟩,⟨Z462,(R Z1392 u123 123),(R Z2592 u122 122),Z3820⟩,⟨(R Z616 u108 108),(R Z1734 u42 42),(R u120 Z2894 120),Z3949⟩,⟨Z923,(R u37 Z1961 37),Z3321,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,Z979,(R Z2034 u56 56),Z3415⟩,⟨Z181,(R u120 Z1224 120),Z2383,Z3652⟩,⟨(R u106 Z505 106),(R u85 Z1487 85),(R u120 (R u116 Z2685 116) 120),Z3881⟩,⟨Z718,Z1798,Z3105,Z3999⟩⟩,⟨⟨⟨Z61,Z4112,Z61,Z61⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3458⟩,⟨Z290,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u79 Z2418 79),Z3719⟩,⟨(R u79 Z543 79),(R Z1579 u15 15),Z2753,Z3913⟩,⟨(R u79 Z810 79),(R u116 Z1860 116),(R (R (R Z3183 u30 30) u46 46) u58 58),Z4018⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),Z2211,Z3521⟩,⟨Z402,(R (R Z1363 u28 28) u59 59),(R Z2486 u108 108),Z3778⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 (R u1 Z1666 1) 37),(R Z2830 u56 56),Z3933⟩,⟨Z883,(R u37 Z1908 37),Z3291,Z4038⟩⟩,⟨⟨⟨Z155,Z4160,Z155,Z155⟩,(R u85 Z1157 85),(R u101 Z2317 101),Z3579⟩,⟨Z473,Z1424,(R (R Z2615 u52 52) u59 59),Z3825⟩,⟨(R (R Z644 u5 5) u15 15),(R u106 Z1753 106),(R u120 Z2909 120),Z3954⟩,⟨Z929,(R u101 Z1985 101),Z3326,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4098 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,Z2044,Z3427⟩,⟨Z186,(R u57 Z1242 57),Z2390,Z3658⟩,⟨Z516,Z1533,(R u120 (R u116 Z2691 116) 120),Z3885⟩,⟨(R u79 Z758 79),Z1813,(R u57 Z3117 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u121 (R u106 Z2096 106) 121),Z3500⟩,⟨(R (R Z326 u5 5) u15 15),Z1319,Z2425,Z3735⟩,⟨Z547,(R u79 Z1596 79),(R Z2776 u56 56),Z3918⟩,⟨Z818,(R u37 (R Z1888 u5 5) 37),(R Z3206 u122 122),Z4024⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4145 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R (R Z2220 u108 108) u123 123),Z3545⟩,⟨Z406,Z1370,Z2551,Z3784⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2850,Z3938⟩,⟨Z898,(R Z1931 u46 46),(R u120 Z3298 120),Z4043⟩⟩,⟨⟨⟨Z159,Z4167,Z159,Z159⟩,Z1180,(R u110 Z2365 110),Z3614⟩,⟨(R u106 Z489 106),Z1434,(R u116 Z2623 116),Z3854⟩,⟨(R u79 Z656 79),Z1761,(R u57 Z2926 57),Z3981⟩,⟨Z941,(R u101 Z1996 101),Z3333,Z4063⟩⟩⟩,⟨⟨⟨⟨Z35,Z4102,Z35,Z35⟩,Z1001,(R u120 Z2049 120),Z3434⟩,⟨Z262,(R u121 Z1265 121),Z2409,Z3665⟩,⟨Z528,(R Z1550 u96 96),(R u37 (R u21 Z2710 21) 37),Z3901⟩,⟨(R u79 Z772 79),Z1818,(R u121 Z3138 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4131,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),Z3508⟩,⟨(R u79 Z335 79),(R Z1336 u122 122),Z2435,Z3758⟩,⟨Z554,(R Z1601 u96 96),(R u120 Z2793 120),Z3923⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),(R (R Z3233 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨Z139,Z4149,Z139,Z139⟩,(R u21 Z1130 21),(R u37 Z2287 37),Z3568⟩,⟨(R u65 Z446 65),Z1384,(R (R Z2565 u52 52) u58 58),Z3791⟩,⟨Z612,Z1712,(R u120 (R u116 Z2890 116) 120),Z3944⟩,⟨Z906,(R u110 (R u101 Z1940 101) 110),(R Z3313 u96 96),Z4048⟩⟩,⟨⟨Z172,(R u32 Z1193 32),(R u110 Z2370 110),Z3618⟩,⟨Z497,(R Z1441 u96 96),(R u120 (R u116 Z2674 116) 120),Z3873⟩,⟨Z671,Z1773,(R u121 Z2939 121),Z3985⟩,⟨Z946,Z2009,Z3339,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z962,Z2024,Z3395⟩,⟨Z178,(R u120 Z1218 120),(R u110 Z2375 110),Z3639⟩,⟨Z502,(R Z1470 u30 30),(R u116 Z2681 116),Z3878⟩,⟨Z698,Z1788,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3994⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4108,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1015 u28 28) u52 52),(R u120 Z2056 120),Z3452⟩,⟨Z287,Z1282,(R u79 Z2415 79),Z3690⟩,⟨(R u79 Z539 79),(R u32 Z1558 32),(R u101 (R u85 Z2742 85) 101),Z3909⟩,⟨(R u79 Z805 79),(R (R Z1843 u44 44) u52 52),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4015⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R (R Z2193 u44 44) u59 59),Z3515⟩,⟨(R Z378 u16 16),Z1341,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3764⟩,⟨Z562,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2823,Z3930⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),(R Z3260 u123 123),Z4034⟩⟩,⟨⟨⟨Z150,(R Z4157 u60 60),Z150,Z150⟩,(R u21 Z1143 21),(R u110 (R u101 Z2310 101) 110),Z3575⟩,⟨Z465,(R Z1393 u123 123),Z2594,Z3821⟩,⟨(R Z617 u108 108),(R Z1737 u42 42),(R u120 (R u116 Z2898 116) 120),Z3951⟩,⟨Z924,(R u37 Z1969 37),Z3322,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,(R Z2035 u56 56),Z3417⟩,⟨Z182,(R u120 Z1227 120),Z2385,Z3653⟩,⟨Z506,(R u85 Z1493 85),(R u120 (R u116 Z2686 116) 120),Z3882⟩,⟨(R u79 Z753 79),Z1800,(R u57 Z3106 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4113,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u57 Z2080 57),Z3488⟩,⟨Z292,(R (R Z1312 u28 28) u58 58),Z2420,Z3721⟩,⟨(R u79 Z544 79),(R u79 Z1591 79),Z2770,(R Z3915 u60 60)⟩,⟨(R u79 Z812 79),(R Z1866 u108 108),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4141,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),Z2214,Z3522⟩,⟨Z403,(R (R Z1364 u28 28) u59 59),(R u57 Z2490 57),Z3780⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z3934⟩,⟨Z894,(R u37 Z1909 37),(R u120 Z3292 120),Z4040⟩⟩,⟨⟨⟨Z156,Z4161,Z156,Z156⟩,(R u85 Z1166 85),(R u110 (R u106 Z2356 106) 110),Z3596⟩,⟨Z476,Z1428,(R (R Z2616 u52 52) u59 59),Z3830⟩,⟨(R u79 Z645 79),(R u106 Z1755 106),(R u57 Z2923 57),(R Z3958 u60 60)⟩,⟨Z932,(R u101 Z1986 101),Z3327,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,Z986,(R u120 Z2045 120),Z3428⟩,⟨Z187,(R u57 Z1245 57),Z2394,Z3660⟩,⟨Z520,Z1543,(R u120 (R u116 Z2692 116) 120),Z3886⟩,⟨(R u79 Z760 79),Z1814,(R u57 Z3118 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4127,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R u121 (R u106 Z2100 106) 121),Z3501⟩,⟨(R u79 Z331 79),Z1325,(R u79 Z2426 79),Z3752⟩,⟨Z548,Z1597,(R Z2777 u56 56),Z3920⟩,⟨Z821,(R u101 Z1889 101),Z3211,Z4025⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R (R Z2221 u108 108) u123 123),Z3563⟩,⟨(R u1 Z408 1),Z1373,Z2560,Z3786⟩,⟨Z594,(R u101 (R u65 Z1698 65) 101),Z2852,Z3939⟩,⟨Z899,(R u110 (R u101 Z1933 101) 110),(R u120 Z3301 120),Z4044⟩⟩,⟨⟨Z160,Z1182,(R u110 (R u106 Z2366 106) 110),Z3615⟩,⟨Z491,Z1435,(R u116 Z2624 116),Z3861⟩,⟨(R u79 Z657 79),Z1765,(R u57 Z2927 57),Z3982⟩,⟨Z943,(R u101 Z1997 101),Z3334,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4104,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1010 u28 28),(R u120 Z2051 120),Z3436⟩,⟨(R Z270 u5 5),(R u121 Z1268 121),Z2411,Z3668⟩,⟨Z532,(R Z1552 u96 96),(R u37 (R u21 Z2716 21) 37),Z3902⟩,⟨(R u79 Z773 79),Z1819,(R u121 Z3143 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3509⟩,⟨(R u79 Z343 79),(R Z1337 u122 122),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3759⟩,⟨(R u79 Z555 79),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u120 Z2794 120),Z3924⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),(R (R Z3234 u59 59) u64 64),Z4029⟩⟩,⟨⟨⟨Z141,(R Z4151 u60 60),Z141,Z141⟩,(R u21 Z1131 21),(R u37 Z2291 37),Z3569⟩,⟨Z455,(R Z1389 u123 123),(R (R Z2567 u52 52) u58 58),Z3792⟩,⟨(R Z613 u108 108),Z1724,(R u120 (R u116 Z2891 116) 120),Z3945⟩,⟨Z908,Z1958,Z3317,Z4049⟩⟩,⟨⟨Z173,(R u32 Z1196 32),(R u110 Z2371 110),Z3619⟩,⟨(R u106 Z498 106),(R Z1442 u96 96),(R u116 Z2675 116),Z3874⟩,⟨(R (R Z692 u16 16) u30 30),Z1774,(R u121 Z2940 121),Z3986⟩,⟨Z954,Z2011,Z3341,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,Z2026,Z3399⟩,⟨Z179,Z1220,(R u110 Z2379 110),Z3641⟩,⟨(R u106 Z503 106),(R u85 Z1475 85),(R u116 Z2682 116),Z3879⟩,⟨(R u110 Z707 110),Z1791,(R u116 Z3096 116),Z3997⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4109,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1036,(R u120 Z2057 120),Z3454⟩,⟨Z288,Z1288,Z2416,Z3716⟩,⟨Z541,(R u32 Z1560 32),(R u101 (R u85 Z2745 85) 101),Z3910⟩,⟨(R u79 Z807 79),(R (R Z1844 u44 44) u52 52),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4016⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4138 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1086 21),(R (R Z2194 u44 44) u59 59),Z3517⟩,⟨Z400,Z1355,(R u110 Z2465 110),Z3775⟩,⟨Z565,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2824,Z3931⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,(R Z3262 u123 123),Z4036⟩⟩,⟨⟨⟨Z151,Z4158,Z151,Z151⟩,(R u21 Z1144 21),(R u110 (R u101 Z2311 101) 110),Z3577⟩,⟨Z470,Z1422,Z2607,Z3823⟩,⟨Z618,(R u106 Z1749 106),(R u120 (R u116 Z2902 116) 120),Z3952⟩,⟨Z926,(R u37 Z1970 37),Z3323,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z2042,Z3418⟩,⟨Z184,Z1235,Z2387,Z3654⟩,⟨Z512,Z1496,(R u116 Z2687 116),Z3883⟩,⟨(R u79 Z755 79),Z1808,(R u57 Z3111 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1061 85),(R u57 Z2083 57),Z3491⟩,⟨(R Z298 u69 69),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u79 Z2421 79),Z3722⟩,⟨(R u79 Z545 79),Z1592,Z2771,Z3916⟩,⟨Z814,(R u37 Z1873 37),(R u110 Z3192 110),Z4021⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R (R Z2217 u108 108) u123 123),Z3524⟩,⟨Z404,(R (R Z1365 u28 28) u59 59),Z2537,Z3782⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R u120 Z2840 120),Z3935⟩,⟨Z896,(R u37 Z1911 37),(R u120 Z3295 120),Z4041⟩⟩,⟨⟨⟨Z157,(R Z4165 u60 60),Z157,Z157⟩,(R u85 Z1167 85),(R u110 (R u106 Z2361 106) 110),Z3610⟩,⟨(R Z481 u42 42),Z1429,(R (R Z2618 u52 52) u59 59),Z3835⟩,⟨(R u79 Z647 79),(R u106 Z1756 106),(R u57 Z2924 57),Z3959⟩,⟨Z933,(R u101 Z1987 101),Z3328,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u120 Z2047 120),Z3432⟩,⟨Z191,(R u57 Z1248 57),Z2399,Z3661⟩,⟨Z521,Z1544,(R u116 Z2693 116),Z3895⟩,⟨(R u79 Z762 79),Z1815,(R u57 Z3124 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4128,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),(R u121 Z2102 121),Z3505⟩,⟨Z332,Z1328,(R u79 Z2427 79),Z3755⟩,⟨(R u79 Z550 79),(R u79 Z1598 79),(R u120 Z2790 120),Z3921⟩,⟨(R Z829 u96 96),(R u101 Z1890 101),Z3231,Z4026⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4147,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R Z2222 u123 123),Z3564⟩,⟨(R u1 Z417 1),Z1375,(R (R Z2562 u52 52) u58 58),Z3787⟩,⟨Z596,(R u101 (R u65 Z1703 65) 101),Z2858,Z3942⟩,⟨Z901,(R u110 (R u101 Z1936 101) 110),Z3302,Z4045⟩⟩,⟨⟨Z161,(R u32 Z1187 32),(R u110 (R u106 Z2367 106) 110),Z3616⟩,⟨(R u106 Z492 106),Z1436,(R u116 Z2626 116),Z3866⟩,⟨(R u79 Z660 79),Z1770,(R u57 Z2928 57),Z3983⟩,⟨Z944,(R u101 Z1998 101),Z3335,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4105,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1011 u28 28) u52 52),(R u120 Z2053 120),Z3437⟩,⟨Z284,(R u121 Z1271 121),(R u79 Z2412 79),Z3670⟩,⟨(R Z533 u15 15),Z1553,(R u37 (R u21 Z2719 21) 37),Z3904⟩,⟨(R u79 Z775 79),Z1822,(R u121 Z3144 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z87,Z4133,Z87,Z87⟩,(R u21 Z1077 21),Z2170,Z3510⟩,⟨(R u79 Z344 79),(R Z1338 u122 122),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3760⟩,⟨(R u79 Z556 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u120 Z2795 120),Z3926⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),(R (R Z3236 u59 59) u64 64),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z146,Z4152,Z146,Z146⟩,(R u21 Z1133 21),(R Z2299 u46 46),Z3570⟩,⟨Z459,(R Z1390 u123 123),(R u116 Z2580 116),Z3810⟩,⟨(R Z614 u108 108),Z1725,(R u120 (R u116 Z2892 116) 120),Z3947⟩,⟨Z920,(R u37 Z1959 37),Z3318,Z4051⟩⟩,⟨⟨Z174,(R u32 Z1199 32),(R u110 (R u106 Z2372 106) 110),Z3620⟩,⟨Z499,(R Z1445 u96 96),(R u120 (R u116 Z2678 116) 120),Z3875⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z1775,(R u121 Z2941 121),Z3991⟩,⟨Z956,Z2016,Z3351,Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
