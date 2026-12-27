import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458870415456) (lf 57349) (lf 57349)) (lf 1417261) (lf 16040845519) (lf 811091)) (node (lf 9887797121270329483268) (lf 3959873587) (lf 16711885013) (lf 3260675)) (node (lf 14563844233) (lf 69823350956091) (lf 53332690051153) (lf 3342691)) (node (lf 95119098552453) (lf 118211393151111) (lf 7047274537) (lf 123157382692916))) (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 1728595) (lf 16712130775)) (node (lf 7674638256168252850316) (lf 103366241173668) (lf 14698569883) (lf 3293463)) (node (lf 6241394709) (lf 1581121) (lf 1013431976714698912) (lf 3342715)) (node (lf 56628540153895) (lf 630851) (lf 1925227) (lf 1925174))) (node (node (lf 13221666949) (lf 12819226767) (lf 46734747664404) (lf 2056411)) (node (lf 1220629) (lf 8254890043) (lf 15101305037) (lf 3195179)) (node (lf 1318945) (lf 565315) (lf 486445941139210276) (lf 12080021539)) (node (lf 26940786663461) (lf 1679437) (lf 1941709) (lf 14362001475))) (node (node (lf 7305658333200028598407) (lf 12953460911) (lf 47834259308566) (lf 69827176546366)) (node (lf 954862087049461892) (lf 4094124085) (lf 15101321435) (lf 3342663)) (node (lf 319523) (lf 97926681115943859833552900) (lf 468430992672604198) (lf 13087604776)) (node (lf 1044928033423917192) (lf 15906480269) (lf 16040714415) (lf 117661971955796)))) (node (node (node (node (lf 548871) (lf 139653010145376) (lf 548871) (lf 548871)) (lf 7315267629) (lf 6510223439) (lf 2056439)) (node (lf 113809185431687) (lf 12148170899) (lf 6376104027) (lf 3350935)) (node (lf 118757323341960) (lf 69823216705591) (lf 436900847076114464) (lf 3211631)) (node (lf 125905424130181) (lf 1035941177349128326) (lf 8121032745) (lf 15772057652))) (node (node (lf 2483200005) (lf 1433647) (lf 6107619411) (lf 2039929)) (node (lf 1543675923) (lf 103366241058964) (lf 53332555817045) (lf 3244321)) (node (lf 270233571573268492) (lf 35738221944865) (lf 6913040483) (lf 105562780467216)) (node (lf 88858040197222780681601030) (lf 876635) (lf 1007723) (lf 13087801408))) (node (node (lf 4764803079) (lf 1450033) (lf 119311307415701) (lf 15906611389)) (node (lf 3556941829) (lf 8254873627) (lf 53332690034775) (lf 3326251)) (node (lf 53330676293649) (lf 1614019) (lf 130307497435301) (lf 14227767331)) (node (lf 468400752277372964) (lf 6241755205) (lf 15906676909) (lf 15301640259))) (node (node (lf 1140924421) (lf 11879686313) (lf 9076798002144061571222) (lf 1148555360443678942)) (node (lf 1252030384766599174) (lf 4094074925) (lf 140202833862863) (lf 3260747)) (node (lf 29140078370853) (lf 954875284410613892) (lf 9076870068535266394310) (lf 125355600674856)) (node (lf 483373) (lf 6376005711) (lf 16040960233) (lf 14227955796)))) (node (node (node (node (lf 1204357) (lf 136354743648356) (lf 1204357) (lf 1204357)) (lf 4094009357) (lf 15101206735) (lf 2056419)) (node (lf 11745222791) (lf 33538661720085) (lf 8255168603) (lf 3211535)) (node (lf 1270064576834265106) (lf 12953575611) (lf 123710025212121) (lf 3309935)) (node (lf 1026915284316102788) (lf 5436399625) (lf 16712016103) (lf 548918))) (node (node (lf 9463472261) (lf 4228243495) (lf 14295916691) (lf 136905708339416)) (node (lf 3025491222364862709779) (lf 34638307581975) (lf 6510321749) (lf 3309861)) (node (lf 12819112091) (lf 35738154827808) (lf 1876069) (lf 117657408552976)) (node (lf 127005338443943) (lf 1794253) (lf 2056427) (lf 125357211287616))) (node (node (lf 10134560903) (lf 26941055115281) (lf 972894631594852500) (lf 137454792966332)) (node (lf 10182981059645083369476) (lf 12685107355) (lf 69825498701903) (lf 3309875)) (node (lf 1843361) (lf 1613893) (lf 1062975421309026468) (lf 15435874339)) (node (lf 97318121824421) (lf 14832771277) (lf 69826438094895) (lf 876611))) (node (node (lf 9731907719) (lf 12953460905) (lf 123709622509781) (lf 1148553160883421374)) (node (lf 1237127) (lf 12685107381) (lf 14967070935) (lf 3293521)) (node (lf 55528088969221) (lf 6912860231) (lf 9076870068535266164902) (lf 136350717116456)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 130857723297968) (lf 123159664394326)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 123709085556881) (lf 1728691)) (node (lf 2951623176328392572936) (lf 32988905898004) (lf 16846135515) (lf 3162391)) (node (lf 119859250946194) (lf 17114341567) (lf 123709890896033) (lf 3187075)) (node (lf 30239724216359) (lf 57179302821896) (lf 15638241449) (lf 15033172022))) (node (node (lf 10000375941) (lf 12819243183) (lf 51132995624981) (lf 8523833403)) (node (lf 10403111059) (lf 34088551759894) (lf 15101305051) (lf 3260711)) (node (lf 999903581619568790) (lf 869299194305052832) (lf 486445941139456068) (lf 15771762704)) (node (lf 1035923583082487942) (lf 1925327) (lf 1639370194860736556) (lf 136352327729216))) (node (node (lf 13355835527) (lf 11215908654132681342992) (lf 52232641470487) (lf 69827243663423)) (node (lf 12147925125) (lf 16845856923) (lf 12913288357932669026382) (lf 3326271)) (node (lf 12953329809) (lf 5704818693) (lf 56631493189671) (lf 98967321215016)) (node (lf 128104984289445) (lf 15906480325) (lf 16040911055) (lf 16643981379))) (node (node (lf 11342520453) (lf 1466419) (lf 15101272279) (lf 3195139)) (node (lf 14429642887) (lf 12685058221) (lf 17114587351) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 56630687948871) (lf 7047274597) (lf 12080144436)) (node (lf 1532079) (lf 14027448463) (lf 129757943038128) (lf 15772336214))))) (node (node (node (node (node (lf 155653) (lf 15033262176) (lf 155653) (lf 155653)) (lf 3288703013) (lf 16040714383) (lf 811059)) (node (lf 112161729912964) (lf 3691405331) (lf 16711950553) (lf 3293443)) (node (lf 87970997764232) (lf 35738356211759) (lf 53332690051105) (lf 3178861)) (node (lf 125905692598437) (lf 127008023044231) (lf 8121032805) (lf 125356405981236))) (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 5839167571) (lf 17114783975)) (node (lf 7674638256168252850312) (lf 103366241173652) (lf 16846119067) (lf 3326231)) (node (lf 6241394701) (lf 35738356260913) (lf 1013431976446263456) (lf 92368640737296)) (node (lf 56627600613383) (lf 647235) (lf 893035) (lf 16643981366))) (node (node (lf 13221798021) (lf 16040583343) (lf 414377900465750036) (lf 2056379)) (node (lf 3556941843) (lf 4228341811) (lf 14832804045) (lf 3244331)) (node (lf 4362346513) (lf 581699) (lf 130307766132933) (lf 442403)) (node (lf 22542605918217) (lf 5436448837) (lf 1941677) (lf 14362894422))) (node (node (lf 1122313) (lf 11879702673) (lf 51682885550102) (lf 69827176415294)) (node (lf 1237015) (lf 35738221977645) (lf 123710025162959) (lf 3162443)) (node (lf 417827) (lf 125908377247941) (lf 495453140528185382) (lf 116559507521576)) (node (lf 1044931881915957384) (lf 8707854109071898083468) (lf 140203773452495) (lf 123159530176596)))) (node (node (node (node (lf 548883) (lf 126459138850916) (lf 548883) (lf 548883)) (lf 4094009381) (lf 6510223437) (lf 2023651)) (node (lf 11745239183) (lf 102266662445202) (lf 6241869907) (lf 3211529)) (node (lf 118757994446984) (lf 69823216672815) (lf 53332622934048) (lf 3244399)) (node (lf 125906229502117) (lf 5436399685) (lf 15638257893) (lf 136351522422836))) (node (node (lf 4630683653) (lf 3288719399) (lf 5839151123) (lf 136905708339416)) (node (lf 3422724115) (lf 34638307680295) (lf 6510321755) (lf 3178789)) (node (lf 414348759649124364) (lf 35738289143856) (lf 106993846205060452603936802) (lf 9664225296)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 1941739) (lf 116561118134336))) (node (node (lf 2617434119) (lf 35737416622121) (lf 121510330671253) (lf 16779149532)) (node (lf 5704425477) (lf 4501284810151336230938) (lf 69825498701915) (lf 3178801)) (node (lf 1297089473536073744) (lf 1630403) (lf 1062977070778040516) (lf 14362001443)) (node (lf 468396903785332744) (lf 7315497029) (lf 1957999) (lf 15302418532))) (node (node (lf 2751537157) (lf 12953460909) (lf 9076770979996205891734) (lf 1148555360443678910)) (node (lf 1252047976952643590) (lf 11658630518499585720364) (lf 15101321423) (lf 3293515)) (node (lf 55528357437477) (lf 1026932878448541828) (lf 9076870068535266394278) (lf 126455112319016)) (node (lf 876589) (lf 7449747535) (lf 16040960177) (lf 15772319828)))) (node (node (node (node (lf 1597573) (lf 139653278580836) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 123709085573265) (lf 2056403)) (node (lf 13892706439) (lf 32988906012708) (lf 8255135771) (lf 3244303)) (node (lf 12550627475) (lf 140200686117051) (lf 123710025212113) (lf 3342703)) (node (lf 1026919682362613892) (lf 5436383241) (lf 15638257833) (lf 1597494))) (node (node (lf 10000343173) (lf 7449468967) (lf 14698602707) (lf 16712007896)) (node (lf 10134659219) (lf 34088551858214) (lf 6510321741) (lf 3326245)) (node (lf 14966595739) (lf 869299194305052832) (lf 59930162520101) (lf 123154966773776)) (node (lf 127004935774343) (lf 1925325) (lf 1941613) (lf 126456722931776))) (node (node (lf 11208302727) (lf 35737416605713) (lf 990909030104334484) (lf 15839494332)) (node (lf 12147925139) (lf 16845873339) (lf 69825364451415) (lf 3277117)) (node (lf 12953329809) (lf 5704884293) (lf 1062977070777794724) (lf 1925155)) (node (lf 92919941079177) (lf 15906513101) (lf 13503516619794991923246) (lf 1925187))) (node (node (lf 92918464454791) (lf 11879653521) (lf 136903762043093) (lf 9408965512754617893054)) (node (lf 1761431) (lf 106115557138605) (lf 17114587355) (lf 3211615)) (node (lf 29140078338053) (lf 6912925767) (lf 9076870067985174806694) (lf 139649252048936)) (node (lf 1433773) (lf 14027448519) (lf 1071986469257216176) (lf 125358687682646)))) (node (node (node (node (lf 106662426886276) (lf 139653412798566) (lf 106662426886276) (lf 106662426886276)) (lf 15906250925) (lf 14027432081) (lf 1126035161941164210)) (node (lf 2951695233922430500872) (lf 103915996995749) (lf 14832853147) (lf 3211543)) (node (lf 2214813717) (lf 17114325179) (lf 1013431976714764496) (lf 3219847)) (node (lf 25841275035655) (lf 57179973926920) (lf 136904835899561) (lf 15301640246))) (node (node (lf 11074117765) (lf 16040468655) (lf 51132995510293) (lf 8255135803)) (node (lf 12013723795) (lf 1531963) (lf 14832853205) (lf 3309863)) (node (lf 999903581619568782) (lf 106115624206496) (lf 486445941139456036) (lf 136349106503696)) (node (lf 126455112851590) (lf 1794243) (lf 1941733) (lf 139650862661696))) (node (node (lf 11208417415) (lf 106114751783081) (lf 52232641372183) (lf 69827243532351)) (node (lf 14295408773) (lf 1548349) (lf 12913288357382577635406) (lf 3350935)) (node (lf 15100813457) (lf 6778560517) (lf 61029808136231) (lf 11274731560)) (node (lf 128104447385737) (lf 13758931085) (lf 16040911023) (lf 16644595832))) (node (node (lf 11342585993) (lf 3691421747) (lf 16711885015) (lf 3219847)) (node (lf 10134659209) (lf 864795044787683500) (lf 17114587343) (lf 3162467)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 57731273498665) (lf 13087703092)) (node (lf 1925295) (lf 14966972615) (lf 1007715) (lf 136353804124246))))) (node (node (node (node (node (lf 548869) (lf 15772418144) (lf 548869) (lf 548869)) (lf 4094042157) (lf 8781650092566125265038) (lf 679987)) (node (lf 1216014783430647814) (lf 92484965266054652776169490) (lf 1117015867454570708) (lf 3318163)) (node (lf 972865490509791368) (lf 69823350956087) (lf 53332689952801) (lf 3309933)) (node (lf 99517145063557) (lf 1035945575865442498) (lf 66527500738601) (lf 126455917625396))) (node (node (node (lf 4630585349) (lf 139654620758136) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 6107603027) (lf 17114783959)) (node (lf 7674638256168252833928) (lf 99517749035156) (lf 9224371956933029675162) (lf 3244315)) (node (lf 6241624097) (lf 35738356260897) (lf 1013430876934635680) (lf 98965710602256)) (node (lf 56628540203047) (lf 745551) (lf 909419) (lf 17046683702))) (node (node (lf 1105927) (lf 16040452239) (lf 50583239688212) (lf 17114816731)) (node (lf 5704425491) (lf 4228341787) (lf 1008927827197329612) (lf 3260715)) (node (lf 6509830161) (lf 680003) (lf 130307766132901) (lf 12885426211)) (node (lf 26940786663433) (lf 6241787981) (lf 15906480301) (lf 15033172035))) (node (node (lf 22541129293831) (lf 106114751766697) (lf 9076798002144061571270) (lf 69826371108926)) (node (lf 47832446984211) (lf 4362575925) (lf 140202833862871) (lf 3195211)) (node (lf 811043) (lf 125907840311429) (lf 495452590436827174) (lf 117659019165736)) (node (lf 1044931881915941000) (lf 1695823) (lf 140203773452463) (lf 125358553464916)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301697636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201997) (lf 6510223377) (lf 2023635)) (node (lf 13892722831) (lf 1482805) (lf 8255152219) (lf 3326217)) (node (lf 118757994430600) (lf 11732417495893935570990) (lf 53332622835744) (lf 3260783)) (node (lf 125906229436549) (lf 4765294601) (lf 136904835916005) (lf 139650057355316))) (node (node (lf 4630814725) (lf 4228259887) (lf 14430150867) (lf 16712122600)) (node (lf 3422740499) (lf 34638307680279) (lf 6241869909) (lf 3195173)) (node (lf 414364153214615572) (lf 35738289143840) (lf 15504023779) (lf 13087408144)) (node (lf 88859811120685952352403462) (lf 1695949) (lf 1958123) (lf 117660629778496))) (node (node (lf 4764917767) (lf 26941189333009) (lf 990910679573217476) (lf 16779149500)) (node (lf 5704687637) (lf 12819341499) (lf 53332690001999) (lf 3244337)) (node (lf 1319057) (lf 1728707) (lf 1062977070778040484) (lf 15033172003)) (node (lf 468400752277372936) (lf 7315628109) (lf 69826438291535) (lf 15435874371))) (node (node (lf 2751602697) (lf 11879686289) (lf 9076798002144061472918) (lf 1148555360443547838)) (node (lf 1237139) (lf 106115557187765) (lf 17114603743) (lf 3342667)) (node (lf 29139809902597) (lf 1630279) (lf 8781695141208057757862) (lf 11275165736)) (node (lf 483375) (lf 6375989319) (lf 15906709681) (lf 136353669906516)))) (node (node (node (node (lf 1204359) (lf 15435915366) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 14027448465) (lf 2056371)) (node (lf 13892968591) (lf 32988906012692) (lf 4501428942933745877018) (lf 3178773)) (node (lf 14698111123) (lf 12953575599) (lf 123710025179345) (lf 3252619)) (node (lf 1026919682631049348) (lf 57179973926980) (lf 136904835915945) (lf 14227767350))) (node (node (lf 11074084997) (lf 7449600047) (lf 14430134419) (lf 2056315)) (node (lf 10403094675) (lf 34088551858198) (lf 6241820749) (lf 3211559)) (node (lf 855771900466610318) (lf 106115624304816) (lf 55531981545509) (lf 125353990062096)) (node (lf 95668787273862) (lf 1695939) (lf 1639370194860933196) (lf 12885778496))) (node (node (lf 13355786375) (lf 35737416572945) (lf 990910679573102740) (lf 2089087)) (node (lf 14295408787) (lf 12819325083) (lf 69825364418639) (lf 3211583)) (node (lf 15100813457) (lf 6778626117) (lf 1892455) (lf 16643981347)) (node (lf 128104984289447) (lf 14027432077) (lf 13503584176538449985582) (lf 1597547))) (node (node (lf 11342520455) (lf 12953460881) (lf 14564384981) (lf 3162371)) (node (lf 14429642887) (lf 12953559221) (lf 140202699579599) (lf 3277151)) (node (lf 55528894341157) (lf 5839052807) (lf 1908841) (lf 12080037940)) (node (lf 1532077) (lf 14966989007) (lf 130857723101360) (lf 126458199326806)))) (node (node (node (node (lf 1089541) (lf 16643981419) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 15101206673) (lf 17114800375)) (node (lf 6493974569610265067656) (lf 99517816152213) (lf 16846151899) (lf 3227927)) (node (lf 6241624091) (lf 17114325167) (lf 8302034753247350751392) (lf 3277179)) (node (lf 56628003282983) (lf 57179973910536) (lf 16712016041) (lf 15435874358))) (node (node (lf 13221601413) (lf 12819226791) (lf 50583239802948) (lf 13946306040904549089338)) (node (lf 14161240211) (lf 4228358203) (lf 123709890928845) (lf 3326247)) (node (lf 999903581619536014) (lf 106115489988768) (lf 468429893160960036) (lf 139647641436176)) (node (lf 126455515504774) (lf 1925339) (lf 15906676941) (lf 14227767363))) (node (node (lf 13355901063) (lf 97318524493969) (lf 51682885648454) (lf 69826438225983)) (node (lf 14295670933) (lf 35738222026805) (lf 123710025195735) (lf 3293509)) (node (lf 15101075617) (lf 55531042086981) (lf 495453140528414790) (lf 105564391079976)) (node (lf 792726454291169416) (lf 15906611405) (lf 17114718415) (lf 17046683715))) (node (node (lf 756683911430455428) (lf 3959857203) (lf 136904298930389) (lf 3227907)) (node (lf 10805747849) (lf 1564735) (lf 9371954918371161194702) (lf 3195235)) (node (lf 88255274414894044026257412) (lf 98531217821735768159698950) (lf 8121032807) (lf 116560312827956)) (node (lf 1925307) (lf 16040714439) (lf 1007699) (lf 139652339056726))))) (node (node (node (node (node (lf 155655) (lf 136354475212896) (lf 155655) (lf 155655)) (lf 3288702989) (lf 1712209) (lf 67076786634802)) (node (lf 9731956871) (lf 12550840499) (lf 1794139) (lf 3326211)) (node (lf 118757994446996) (lf 69823350956079) (lf 53332622934096) (lf 3342701)) (node (lf 125906229469349) (lf 963883583311200390) (lf 7047258153) (lf 12080472116))) (node (node (lf 4630618117) (lf 15906218125) (lf 5704933395) (lf 16577781975)) (node (lf 1204243) (lf 846776247694688404) (lf 1810525) (lf 3277083)) (node (lf 6241624085) (lf 35738356162593) (lf 1859683) (lf 9664118800)) (node (lf 56628540137479) (lf 745539) (lf 876643) (lf 12885450816))) (node (node (lf 1543577607) (lf 8781505959783715618958) (lf 121510599237829) (lf 17114816699)) (node (lf 46732801122323) (lf 8254906427) (lf 1826911) (lf 3309867)) (node (lf 6510092321) (lf 811075) (lf 128108474179749) (lf 548899)) (node (lf 26940786647049) (lf 7315529805) (lf 15906676941) (lf 15033983072))) (node (node (lf 2751537159) (lf 97318390276241) (lf 8191327264458147414166) (lf 572024230268092478)) (node (lf 47832446984199) (lf 4362575917) (lf 15101321431) (lf 3244363)) (node (lf 1351717) (lf 125908377182341) (lf 128108608413863) (lf 123156577386536)) (node (lf 385069) (lf 5436465223) (lf 9372022478413690945710) (lf 126458065109076)))) (node (node (node (node (lf 1106053) (lf 15772450916) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 12396644407632502292496) (lf 2023603)) (node (lf 113811198713999) (lf 29140480991253) (lf 6376087635) (lf 3293453)) (node (lf 1269787) (lf 11732696719070832541742) (lf 53332488618016) (lf 3285391)) (node (lf 810742502202318980) (lf 7047094343) (lf 128108608659625) (lf 12885426230))) (node (node (lf 2508919334607006007301) (lf 7449485359) (lf 14698586323) (lf 16712122584)) (node (lf 5570224147) (lf 30239992635415) (lf 53332555767885) (lf 3227941)) (node (lf 414364153214615564) (lf 35738289045536) (lf 1053968771944571074) (lf 116557896908816)) (node (lf 96218610196615) (lf 1679555) (lf 1925347) (lf 123158187999296))) (node (node (lf 4765048839) (lf 35737416605737) (lf 990910679573217428) (lf 16779018428)) (node (lf 46732801122309) (lf 12685107379) (lf 69825498701911) (lf 3309873)) (node (lf 1581217) (lf 1859779) (lf 1044961022799544484) (lf 15301640227)) (node (lf 468400752277356552) (lf 14027432133) (lf 69826438291503) (lf 15436636262))) (node (node (lf 9740061023700435124228) (lf 106114751733905) (lf 9076798001593970114710) (lf 1148555359906676926)) (node (lf 14429642899) (lf 12953559227) (lf 140202699612375) (lf 3211601)) (node (lf 55528894308389) (lf 5839118407) (lf 9076843046387410583718) (lf 15771959336)) (node (lf 876591) (lf 7449731143) (lf 130857723298000) (lf 139652204838996)))) (node (node (node (node (lf 1597575) (lf 15772467302) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 15101206733) (lf 1859763)) (node (lf 927837190414786694) (lf 29140413874196) (lf 14967087323) (lf 3277077)) (node (lf 14698373275) (lf 140200686117039) (lf 123709890961617) (lf 3162491)) (node (lf 1368103) (lf 43985163288584) (lf 16712016101) (lf 14362001462))) (node (node (lf 13221568645) (lf 11879702695) (lf 1744981) (lf 8523833435)) (node (lf 12013707411) (lf 30239925518358) (lf 123709890978005) (lf 3227943)) (node (lf 999887088542466190) (lf 106115624304800) (lf 57731139018789) (lf 126453501706256)) (node (lf 126455515512999) (lf 1794255) (lf 1639370194860933164) (lf 15772155968))) (node (node (lf 11208351879) (lf 11215841098488869093392) (lf 1761367) (lf 69827243663455)) (node (lf 117110136283283) (lf 12550824091) (lf 12913153249393756520526) (lf 3277119)) (node (lf 15101075617) (lf 6778691653) (lf 61029808365607) (lf 17046683683)) (node (lf 97318121808009) (lf 14832738501) (lf 17114718439) (lf 1925315))) (node (node (lf 9731907717) (lf 7084346957107568115856) (lf 136904298930391) (lf 3187075)) (node (lf 14429642899) (lf 12953559213) (lf 14967038159) (lf 3293535)) (node (lf 55528894275589) (lf 6912794631) (lf 66527500755045) (lf 105565196386356)) (node (lf 1925293) (lf 16040730831) (lf 130857454665904) (lf 14362173526)))) (node (node (node (node (lf 872488965) (lf 16644923512) (lf 872488965) (lf 872488965)) (lf 11611185293) (lf 1008921229322190992) (lf 16712130791)) (node (lf 7674566190327676371080) (lf 103915996881045) (lf 14967070875) (lf 3277079)) (node (lf 4093911061) (lf 1144019871287689390) (lf 1013431976714764448) (lf 3309947)) (node (lf 30239321546759) (lf 647245) (lf 1117020816129425576) (lf 876598))) (node (node (lf 11074183301) (lf 16040452263) (lf 50583239802900) (lf 2089211)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 15101305045) (lf 3162411)) (node (lf 999903581216882830) (lf 1597507) (lf 486444291670442020) (lf 11274616867)) (node (lf 1384489) (lf 1053962173398220994) (lf 15906676909) (lf 14228676692))) (node (node (lf 13356032135) (lf 11879702697) (lf 51682885648406) (lf 69827176546398)) (node (lf 117110136283269) (lf 4362575931) (lf 140202833862875) (lf 3211591)) (node (lf 303139) (lf 55531042021381) (lf 495453140528414758) (lf 11274838056)) (node (lf 1044931881915957412) (lf 14832738445) (lf 17114718383) (lf 17047249022))) (node (node (lf 3020038157) (lf 3557187603) (lf 15101272277) (lf 3252619)) (node (lf 14563942549) (lf 35738356244535) (lf 1843297) (lf 3309923)) (node (lf 99517413531813) (lf 127008023109831) (lf 66527500754985) (lf 117659824472116)) (node (lf 128655344124076) (lf 13893165199) (lf 1007667) (lf 125359358771296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117231ec5a90c79 0x108c22f482786e6 0xc4c18b81fe9053 0xc5e2fe86628627) (w 0x20ae31284f508c9 0x20b62b08603056d 0xaca417c37308c5 0x5ec0f8830b0332)) (q (w 0x19dc33f86ab0d86 0x20c600686750cfa 0x20ce30686130cd1 0x113c2dd804106d5) (w 0x10bc320864b089a 0x20de2ff82b4906b 0x20e627584e1077d 0x113a41dc60508bd))) (q (q (w 0xad241ec64b0c26 0x18fc325483f84f6 0x210e211843e9083 0x3cc422c62508d1) (w 0x3b4078801a908f 0x119c306846c9093 0x11b638786b888cf 0x1e0a35cc8410f19)) (q (w 0x16ec3f2484b8b76 0x213e304864a909b 0x7fa428c1510215 0x42a429c311062a) (w 0x14a42ae4855829e 0x216631f864e90af 0x117242dc0dd089d 0x16ec420485d8846)))) (q (q (q (w 0x21863dd87b110bf 0x218e3b9885f0ed1 0x1a44432c71b0dc9 0x1400080850756) (w 0x1d8c23f87668d23 0x21a617a885890cf 0x7fa435c1510209 0x180429e486d863a)) (q (w 0x21c62dd854a90df 0xb2624982c90221 0x197a249c4e708d1 0x18fc32648738bfa) (w 0x61c40781fe90eb 0xc14331487782fe 0x21ee2bb87fe90f3 0x3aa43ec69b01d1))) (q (q (w 0x9940ff487f8d36 0x220e138833c9103 0xc3a442c27b052d 0x221e2ff827d0cbe) (w 0x222630e86210ff9 0x222e3ba80dd0f29 0x22363c580dd0fd9 0x1a82447c5bb0ca5)) (q (w 0x185432646858d0a 0x1e3406e87ee8d43 0x1b1c37c86ea9123 0x7fa449c1f10756) (w 0xbbc17b85ad0bbe 0x35c14482a2912b 0x22661388334912f 0x4aa44dc2f50c9d))))) (q (q (q (q (w 0xc6419d489d8962 0x1a24364489f829e 0x10b422746c983e2 0x228e18b845c9143) (w 0x7fa452c6030a79 0x13e442348a78c86 0x1a7638a869c908f 0x7fa351c6890d45)) (q (w 0x1f6c00d48a9842a 0x22ae2e086528fb7 0x1dda456c4cf0a19 0x1eb2457c78102ba) (w 0x792458c7f102ba 0x194a459c18704e2 0x108c22048b58b66 0x22e6276813c916f))) (q (q (w 0x198a45dc4e708cd 0x16ec2f748bd8c6e 0x230632084a4917f 0x146a461c14f0205) (w 0x181422048c58982 0x1b1e36381f0918f 0x2122464c61d0c5d 0x2122465c0f30f86)) (q (w 0xc1415c48498f7e 0x233e1728294919b 0x9ec14a48d184f6 0x23560a0833091a7) (w 0xaca46bc305065d 0x181414a48d9860a 0x237617e82b291b7 0x1c2246fc4cf08b9)))) (q (q (q (w 0x174c470c3ab10ca 0x23960b381c891c7 0x21e2473c3510729 0x133c46c88e98bfe) (w 0x23b6172833091d7 0x19a2477c1490a19 0x1c5433e48f18c7e 0x23d600686c311e7)) (q (w 0x23de17882f903fd 0xeac00688f30dcd 0x19e433d887c91e7 0x9ec149467b801a) (w 0x23ee1ab843c91f3 0x153247ec42311bd 0x9ec15948ff8b8e 0x240e0b7853c9203))) (q (q (w 0x4f409b82d5063d 0x1a1e3448686920b 0xe5a344c289017d 0x180429c490780c6) (w 0x8740ff4909887a 0x10f41a8854a9217 0x243e0b781c8921b 0x10fa488c3051201)) (q (w 0x24562588913819a 0x14f248bc5ff0565 0x19a248cc16f0b0e 0xd5c3d8491b89f2) (w 0xfcc2e283be923b 0x17161a585f70be2 0x247e2fb821b0bdd 0x17da490c64703fd)))))) (q (q (q (q (q (w 0x13c4234492387e6 0x249e203850e924b 0x19f633f867d0019 0x111233fc605087d) (w 0x107c2f7492986ae 0x19fe33f82969257 0xae2496c3570731 0xd5c3c1492f81c6)) (q (w 0x24ce1ab879a9263 0x24d6330822f065d 0x7fa49bc249065d 0x23d40f849398362) (w 0x24ee206850e91eb 0x24f60b383510a9d 0xaca361c6c303e1 0x1b9c1d5493f8c06))) (q (q (w 0x250617681fe8dcf 0xa8a4a1c5bb0a99 0x9e41534945843a 0x25262e4854c928f) (w 0x10f24a5c5ff0cc5 0x19d4006494d895e 0x12c421f46758cee 0x253e25888428cef)) (q (w 0x24824a8c4b10a15 0x18fc33549218b62 0x2556211846092a7 0x153a4abc27b056d) (w 0x1814230495986ce 0x2576206850c92b7 0x1152477c40d11dd 0x133c3b9495f86ce)))) (q (q (q (w 0xc6c33949618eca 0x2596240863092c7 0xe524b3c0cd129d 0x11ec318496986ae) (w 0x25b603b809e92d7 0x18b24b7c0e30205 0x159e2b389718c3e 0x4f24b9c07b0145)) (q (w 0x38c15b497587f6 0x25e6066829492ef 0x10fa4bdc0630735 0x954198497d8182) (w 0xeac43286f292ff 0x258a26dc4db10cb 0x38c23046478c8e 0x26060a3850a92c7))) (q (q (w 0x25024c1c14d0145 0x9cc4b9494185e6 0x26160a6873c92e7 0x19a24c3c4830c65) (w 0x59c14c498989da 0x263624186309317 0x14ea4c7c42d08a1 0x264e14b89918c06)) (q (w 0x26562fb83d30be1 0x265e23086010ab9 0xc4a4ccc5970c59 0xbd432683370b92) (w 0x854150499b8c7e 0x267610d864d0c2a 0x28a4cfc2610675 0x11f431749a18116))))) (q (q (q (q (w 0xcf410a82a89347 0x269e1b1844c934b 0x15424d4c4ed0cd9 0x9ac19e49ab86a2) (w 0x26be48e8440935b 0x7d414381910541 0x26ce30085609363 0x15aa4dac5910c65)) (q (w 0x126c08c49b78a5a 0x43401a82a49373 0xbcc4d649bb81b2 0x26f62d9864c935b) (w 0x20e24dfc5970f35 0x214a41cc77b0f12 0x270619b833d04d6 0x270e21189310881))) (q (q (w 0x148a4e2c4110a45 0x138c29149c789ce 0xcc08349c98822 0x36c22749cb8216) (w 0x273e2538454939b 0x274630f858d0c61 0xa8a4e9c2370675 0x129c060864f0c2a)) (q (w 0x15024eac43d0882 0xa8c0b38615137a 0x26cc23049d78552 0xcc01a82a893b3) (w 0x20c050807c93b7 0x277e2dd864c93bb 0x22a24f0c37308c1 0xaa414388a98472)))) (q (q (q (w 0x11424f1c33d0546 0xc4c4cf49e581ba 0x27a630b82a093cf 0x19a24f5c3510739) (w 0x185c15249ed8bae 0x27c621689e493df 0x20a4f9c3d30a49 0x1a1c00649f587c2)) (q (w 0x27de26e84668d0f 0x98419d82430be9 0x162c313856e93f3 0x1b41ce49fb8a5a) (w 0x27fe294855e93fb 0x1eca4a2c9450549 0x14a42b04a0186e6 0x17d2502c3731407))) (q (q (w 0x1942503c64b0a2e 0x24843354a098c6a 0x55c429833a9417 0x25561b98954941b) (w 0x7fa507c4bf089d 0x15a2508c2f705de 0xdc2284a138a5a 0x19b42ef8920942b)) (q (w 0x191c4368a178ce2 0x154250cc6230bae 0x28763258a1b8c22 0x24840ff831b0cd9) (w 0x18542d5864c943f 0xcdc15189e31443 0x182433849e385ea 0x87c0c8466f8cde))))))) (q (q (q (q (q (q (w 0x16b42f346718076 0xe161a583848bcf 0x14ba1c4c34b0711 0xd2c1c3452f869e) (w 0xda61a48368870f 0x27c21b5c34906d5 0x168c2da49f188ea 0x16e62d185b88b6b)) (q (w 0xa8a2dbc5a30b6d 0x5840d44a238c1e 0x6b60b081ac8353 0xa120d5c1610355) (w 0xd041b0428582c6 0xdf61a1837c86c3 0x17520bcc15f02f1 0x16942e945d58b4a))) (q (q (w 0x14ae2d3852a8ba7 0x5f20bdc15f02f5 0x15e4502417d82be 0x267617c899c940b) (w 0x20d22e2c1f70b89 0x9ec44348358776 0x20c60af8830910f 0x32341c6830019)) (q (w 0x1a0400646798cf2 0x1a0635f81f0801b 0x7c235fc6c103e1 0x1b4414241f18d8a) (w 0x1b0637183aa850b 0xeaa362c6e50755 0x1bac1d546d18dd2 0xeae37683aa8dc7)))) (q (q (q (w 0x14aa372c7010a55 0x1bfc29546e98dfa 0x14ae37d852a8dd7 0x18f2376c71d0c79) (w 0x1c7c31e46fb8e42 0x18f638b863c8dfb 0x1a0234cc7190d31 0x1c6436046818e32)) (q (w 0x14ae38c852a8d83 0x1ab231ec7190c79 0x1c6c33c46ad8e36 0x1afe38d86be8cf3) (w 0x1ba2362c71b0d89 0x1c5435746e98e36 0x1ade38a86b68d5f 0x3237fc70f0e19))) (q (q (w 0x1c3c0f8400d8e1e 0x1b4638786d083e3 0x1b72347c6f90d1d 0x1be437846dd8df2) (w 0x1bde37c86f68de3 0x1b8a341c6f90d05 0x1b6c36c46e38df2 0x1ace36d86b28db3)) (q (w 0x1a3235ec6db0d79 0x1f5c00d468d8db6 0xed61da801a8db7 0x6a1a6c34d0035) (w 0x1f5400d43498692 0xcfe19f801a8df3 0x6a1a5c34b0035 0xebc00d434f869e))))) (q (q (q (q (w 0xeee1dd801a875f 0x6a380c7610035 0x1efc00d470d8f96 0x1c563d4801a8e1f) (w 0x6a38bc7df0035 0x1e4c00d47198f86 0x1c763e7801a8e37 0x6a38fc7c70035)) (q (w 0x1cb400d47218ef6 0x6600c83be8037 0xefa009c013077d 0x5943724017802e) (w 0x1b960b286ea877f 0x1ba2295c1650a55 0xec441a46e982ca 0x1bae0b789928763))) (q (q (w 0xa4a396c16f0a81 0x23d23b0c16f114a 0x5b43bdc27f04fa 0x6423c9c299052a) (w 0x1ea61528945006a 0x4c00b80190fb5 0x9a417d47bf903e 0x194c32585f90c86)) (q (w 0x11023e1c5990b76 0x36c38047c7819a 0xdcc3c247cb81aa 0x164c2eb85f08f9f) (w 0x10ac1ba867c8fab 0x204a3ebc45f08c6 0x61415247df86ae 0x264e2c18812906b)))) (q (q (q (w 0x1f92512c5830f35 0x104428d4a278b06 0xd22515c4e91453 0x28b622a885b0862) (w 0x14e2517c5830f05 0xd442294a3186a2 0x28d601f82a09467 0x7fc4d8c9b1050e)) (q (w 0xcf419b899d0472 0x10944794a3793c6 0x59c29e48f3884e 0x10f406086010552) (w 0x231c14a4a39888a 0x193c10d88a69477 0x68c47a421b8ca6 0x18fc33648a7833a))) (q (q (w 0x28de17a8a36947b 0xa8c01f82210321 0x193c30a8a3f8542 0x26c41514a418ca6) (w 0x132c45e49b1850e 0x290e309846a917b 0xad2522c1a113fd 0x3042204a478506)) (q (w 0x292e254843c9493 0x28f2526c4cb0a15 0x28f2527c62509f2 0x129c45a4a518c4a) (w 0x295618c87a494a7 0x1efa52bc4a70a15 0x181415a4a5989de 0x2976321864e94b7)))))) (q (q (q (q (q (w 0x297e27c831914a1 0x20a526c4ab1499 0x6842b04a6187b6 0x29961ee864e94c7) (w 0x193c1ee84bb0f7d 0x113a533c63f10ea 0x13c43df4a6981be 0x6438a4a6b89ee)) (q (w 0xada536c013002e 0x5c38b4a6f833e 0x10fa538c8230026 0x29d63288a73894e) (w 0x119a53bc2810c0d 0x3e43ed4a7989ee 0x8bc3304a7b81ee 0xd0421e4a7d845a))) (q (q (w 0x8bc3324a7f868a 0x16943304a81845a 0x1c0c2dc4a838b52 0x8241e38a858d82) (w 0x168c5424a878b46 0x29f2544c209150b 0x245e116822b122e 0x2a2e12c86810d95)) (q (w 0x16e2546c1c10565 0x175c4784a8f8412 0x251e0b389469523 0x1982549c5a70a75) (w 0x2a5e31c8a958ba6 0xaca54cc6030ac1 0x1342b04a9b845a 0x2a7e294853a953b)))) (q (q (q (w 0x2a861f683f10ab9 0x17da54ec04b1539 0x14a429c4aa38bae 0x2a9e47b82a6954b) (w 0x1502554c4090dcd 0x193a555c3c9079a 0x2a22556c2a70c2a 0x1b243834aaf879a)) (q (w 0x197a547c5a3151e 0x198a558c5a90b4a 0x2ad61808ab38c72 0x2ade3da88691041) (w 0x19ba55cc3cd0a71 0x14a454e4abb8bae 0x2afe16d832c957b 0x197a560c5b30c95))) (q (q (w 0x2b0e268850d07d6 0xd22549c5a31525 0x10341ce4ac58086 0x2b2601481ca958f) (w 0x4c00c80170e19 0x2b362eb86729597 0x119a567c2fd0cc5 0x1edc5364ad1898e)) (q (w 0x2b4e0b3854094db 0xf1e1e183c71211 0x1c9a568c36d15a1 0x1c2c2e94ad584ea) (w 0x2b6613685f495af 0x14e256dc2750e79 0x198256ec5a30b4e 0x4440974adf8c72))))) (q (q (q (q (w 0x2b8e2ee88f095c3 0xbe4572c5c310e9 0x2ba62e58ad895cf 0x10542ec837f0809) (w 0x174a202c4f7011a 0x28c42294aeb8e26 0x92c12786c69463 0x2bbe183832e95db)) (q (w 0x6400980170e31 0x102c2874af18ff2 0x2bd6181832e95e7 0x194257bc2df0659) (w 0x29ac2334af98c86 0x23a415a4a6b94f6 0x2bee1898a1691d3 0x9ac13083131415))) (q (q (w 0x2bf6294853c9417 0x54e13a81530671 0x15ec52283ef0ac1 0xdaa57fc1a10a52) (w 0x2c06227845107ae 0x1932008c01101ae 0x90c50f4b038c86 0x2c165738a5111e2)) (q (w 0x7fc47b85c30c99 0x2c261a88398960f 0x5c5624b0b88a2 0x2c3e009836a961b) (w 0x15a2588c0170e35 0x1b8a589c6690c22 0x2bd258ac4d10996 0x132c3734af58496)))) (q (q (q (w 0x17fc46c4b1789a2 0x2c6e204850c9633 0x103458ec4a70a1d 0x292e2128a4a963f) (w 0x2bca590c2810565 0x645384af3895e 0x13e43f74a719046 0x10b4239844e9647)) (q (w 0x2c9e27c87dc964b 0x2ca627884f714d9 0x9ae135826103fd 0xcd2595cae70625) (w 0xdb42374b2d84d6 0x3044944b2f81c6 0x2cce13a87389663 0x2362474c30511d1))) (q (q (w 0x14ba59ac16102c6 0x28d4151452f8b5e 0x2cde0d081c8946b 0x119a532ca6510e9) (w 0xb6c4de492f925e 0x2ce621a834c937b 0x2cee2e084c31081 0x2cf6131808b0141)) (q (w 0x2cfe2ef831d0cd5 0x18aa5a0c0870139 0x112c1534b438c3a 0x2cb64d88b2c968b) (w 0x18243078a3f0c99 0xe541f6850c947f 0x29fc3de4b478812 0x2d2e27c86729693)))))))) (q (q (q (q (q (q (q (w 0xdaa5a6c6b70355 0xdc41ca4b4f87b2 0x2d4e550850c96a3 0x2d5618181a50565) (w 0x15725abc1a7056d 0x2d4c5acc3eb07ce 0x2d6e38485d496a7 0x2d761a183410729)) (q (w 0x2d7e2c985d70be5 0x15aa5b0c4ef08c9 0x18ba2b3c5690ace 0x1da25b1c62108f6) (w 0x39c0d54b658b2e 0x28c018808296cf 0x51c4a840318142 0x4dc120809696d3))) (q (q (w 0x25e1db84e10272 0xbce18982f31349 0x11524d2c4c708b9 0x16ec3254b6b897e) (w 0x2dbe241862e96db 0x282a5b8c3f3070d 0x124a505c6230bae 0x154a249c47901e6)) (q (w 0x120c4644b738b7a 0xcf42f6864c96eb 0x2dde2d985388bdb 0x284419a85eb10e9) (w 0x194a2f5c9530bbe 0x1dc0864b798b86 0x2df6263850696f7 0x1c40a680f10215)))) (q (q (q (w 0x2e062cb863296ff 0x2e0e4d68313066d 0x6425c2c57d0ed5 0x4325c3c0430a8e) (w 0x153a5c4c10700a2 0x25140c84b8b93de 0x26cc4134b8d854a 0x16fc0c5854c9367)) (q (w 0x187c2c8862c971f 0x2e4e2f486689723 0x15325cac31d0cd9 0xdcc47e4b978a5a) (w 0x2e6e21188269733 0x28125cec42d08d5 0x101c2fa4b9f832e 0x2e8e30e89989743))) (q (q (w 0x18b25d2c2750e45 0x2a125d3c61f0b1a 0x213c4cc4ba9841e 0x1abc3734bab8b76) (w 0x2ebe30e8a3c975b 0x14f25c3c945170d 0x12fc3294bb186ae 0x2ed6264850a9767)) (q (w 0x123e244848f087d 0x2ede0b081630565 0xcf419b82d51151 0xd041a284409773) (w 0x2ef60d082b69777 0x11ec5dfc0f308d1 0x2f06310849f0942 0xcfa5e1c407072d))))) (q (q (q (q (w 0x298c3af4bc5816a 0x15d42c8859d0f9a 0x1f725e3c3470686 0xb440ff88df172a) (w 0xd0c325864f044a 0x127c25183450fa6 0x2f1c3164b958936 0x2f045ca87c09793)) (q (w 0x113c4e68bc4972b 0x126c25084811797 0x2f3e0a8851e979b 0x126c24f8b950f8a) (w 0x2f4e46f87dc97a3 0x2f442418b950f89 0x1f142418bce972b 0x2da25e8c34311fa))) (q (q (w 0x127c5e84bd5899e 0x2f343de4bd18936 0x2e5430e87dd17a2 0x19ba5cacbc10f82) (w 0x91409e4bc18bbe 0x36c5e24bcd8cde 0x2f4646f87c0978b 0xd0c5e2844f08ea)) (q (w 0x22cc3e44bd7868a 0x16242c180630ebe 0xd0c1ca83970aea 0x11fc42d48b38682) (w 0x80c0f886ec97b3 0xcc4181830505fe 0xb940a3832d0526 0x9ec1d387d10e8e)))) (q (q (q (w 0x2f762c1853897b7 0xd042d985bb0f92 0x2f863258bdf868e 0x14825f1c49b0946) (w 0x2f8c3ec4be5883a 0x188c5664b95972a 0xd0c2ea85650f9a 0x15963ee83470746)) (q (w 0x258e1a2834312c5 0x34403f82e70251 0x18f4376869503e2 0x1184156860717b6) (w 0x1f443a383450686 0xe9c1a3800b000a 0xbfc1828303021e 0x642618be080ff))) (q (q (w 0x130c327463d8fa6 0xcfc08c801305a2 0x53409e808d0c7a 0xbf43e9807f0e56) (w 0x258c18287dd0c7e 0xd0c4d281470f7a 0x1bfc2b2407f868a 0xab415886070dda)) (q (w 0x18fc42e8461098e 0xc1417f87dd00fe 0xd141a182fd0606 0x2d2203fc3a7068e) (w 0x18f63de85658962 0x46234ac5850a79 0x1de415182870512 0x2f1419682db05ca)))))) (q (q (q (q (q (w 0x2b360c382a8934b 0x237a4f6c62313d9 0x18f25f1c3450686 0x1e9c0a3807f134a) (w 0x216203fc791172a 0xb6c4d28b49094e 0x1a7436149a5865a 0x1d1c41f82dd01d6)) (q (w 0x2f9e00580090fa2 0x12c43de842d17ad 0x2f141514bd7894e 0xad413c8bd71692) (w 0x1d1c0f8869f01d6 0x1f0400580090fa2 0x245c5f3877905b6 0x2f5e196832f040a))) (q (q (w 0xd14160c2c114ed 0xcb45eb8a77868e 0x10b423a884697af 0x2f5c4d287dc908f) (w 0x1f745938a50934b 0x51c4d282fd060a 0x26963e087a70f8a 0xd14593c27b0c0d)) (q (w 0x1fc4d24bd7868e 0x1fe5ca87910f8a 0x269623c842d1795 0x2f0a5e5c60917c1) (w 0x139c082851d00c6 0xd041a1815101e6 0xd041a28a4908f2 0x11824d2c9a50f7a)))) (q (q (q (w 0x4125e1c3450686 0xd0c45b80c1120e 0xdc08249078682 0x241c3de8bc508aa) (w 0x1d7a483c51d080e 0x1e45f0c3990b12 0x2f9e1a0834300c6 0x1ef445b80c10206)) (q (w 0x1174263890708fe 0x38c1a083450686 0x26943e081511786 0x1bdc37e490780fe) (w 0xbfc15684d90c0e 0x49c090832d060a 0xd141d188b71692 0x1ef41d383470682))) (q (q (w 0xd141a182ad88ba 0x11fc08343a389fe 0x241c19f80b50746 0x26943e08bc301c6) (w 0x1e443d3807f02a2 0x129c23f8b488747 0x64009833e874f 0xf44483c4110def)) (q (w 0x12fc1d149a58fa6 0x334467407f80fe 0x29fa5f5c27b17d3 0x1fc5f6c7bd094e) (w 0x1ec5f0407f8746 0x1cac0ac810300c6 0xd041a188b3081a 0x1d7c03d872a8747))))) (q (q (q (q (w 0xe641cb8589081a 0x41c031847f0f8a 0xd041a1814f0206 0x2f9c46148b38172) (w 0x2f14459833f12c6 0x272a461c07f17da 0x230c3e0847501e6 0x2f14459833f029e)) (q (w 0x11aa459c07f17da 0x5bc34a48c38c4e 0x63a34ac3470682 0x15743e64be18442) (w 0xc6433785cb0bae 0x117446f84c70fba 0x11d43e287c10b12 0xd1c1a2834308fe))) (q (q (w 0x1f044b7846097db 0x1ef422080c10686 0x1f124b7c3450682 0x25bc5f7c4790962) (w 0x18c036872b02b2 0xd041a185890732 0x25be5f68b490f7a 0x18c1cb84070a41)) (q (w 0x57407184c70206 0x1f04242846108ba 0x18a41a083450686 0x2d2422080c117de) (w 0x2fb61a083450f7a 0x1f745f7c271113d 0x11d43e287c111be 0x25bc3af8bed08fe)))) (q (q (q (w 0x41a4b7c3450686 0x11840718bed829e 0x2fc65e283450686 0x2f145f888a10f81) (w 0x15943e24bc592de 0xcfa2b2c7bd02ba 0x41c08680b917ce 0xd1c1a18a6297cf)) (q (w 0x15944b78be697e3 0x292403f88b3178a 0xd041a28bc50f7a 0x241a03fc8b300fe) (w 0x2ee41544565882e 0x241e276866e9167 0x13ec337496f8bbe 0xbdc3264bb98bba))) (q (q (w 0x2f9e2e4863f178b 0xd1c1a286350c0d 0x299427d801297e7 0x7d40fc82d1143e) (w 0x18fc30e87d30232 0x2fd6168811894cb 0x12fc4e686130c9e 0xcb25fbc33f08fa)) (q (w 0x2b14153877905ca 0x2f425fcc33f01b6 0xc145fc8451085a 0x29940a382d10fba) (w 0x1f1406d84810232 0xcfc1a2834317ee 0xd14066844294cb 0x28d43bc44438682))))))) (q (q (q (q (q (q (w 0x46425882d10886 0x2f4603183988887 0xcaa5fbc63f167d 0x110c19f4bf9860a) (w 0x1f643d38a650f7a 0x110e3c88b9500fe 0x120c27589a50a45 0x193c260801302a2)) (q (w 0x1f145fa811905b2 0x1f645ca87d30886 0x462221c33f00fe 0x110e5ca844305ae) (w 0x14fa4d2c4130a45 0x1f241a3834102de 0x16cc44c875f13be 0x53c19b453f8c9a))) (q (q (w 0x28d429f877894cb 0xb5c16882d905aa 0x2e5419f84430232 0x11a41fd846a85af) (w 0x110e0ae810685b3 0x11cc234453f8906 0x12c453f4a358c42 0x2fd603d8102972b)) (q (w 0x18745e44bfb829a 0x120c3e28be30fba 0x2ffe5f187dc97fb 0x4cc09887c5175e) (w 0x2d45fe810702a2 0x187c31541318172 0x2d4099810697fb 0x2f4310847b08d2)))) (q (q (q (w 0x2f609887c10172 0xb5a098c3050659 0x1fc3ec8791017a 0x113c1eb845080ff) (w 0x4ce2c08bf0817b 0x159216bc255065d 0x2f0c3e045658fa6 0x119402e84689803)) (q (w 0x2f1e5e387909807 0x301607c838108cd 0x25aa603c4c1002e 0x2f1e5e3896b8c42) (w 0x302631084770c55 0x23fe47f83690a9d 0x149202dc05b08d5 0x120c3e24c0b882e))) (q (q (w 0x303e2dd8b4e981b 0x127c1fa8417002d 0x4f2608c51f0a4a 0x24c16a815101e2) (w 0x12f400b811909d6 0x129c24d8a7f0f7a 0x29fe3e280150fa6 0x29fc3e981511821)) (q (w 0x29fe03f8c0d0f8a 0x260a606c1a111d5 0x10343958273010e 0x18b24c1c075080e) (w 0x260c1ca8c138aea 0xd0c46f87dd0c3a 0x4cc3af8341068a 0x1e445e387c100fe))))) (q (q (q (q (w 0x260e53f8b910f9a 0x28c10c82d510d9 0x534043809f027a 0x101c20680630e56) (w 0x1f4c1a18b5d0732 0x6cc4db42198682 0x1f343e486230bae 0x16242be85830ebe)) (q (w 0x38c26382190aea 0xd141a18bc308ba 0x8661a2834317a6 0x128e32184a30231) (w 0x143c095840d0101 0x1de4068885b094e 0x1b1c34b868f05ca 0x245c53b820503e2))) (q (q (w 0x1f443a3832f065a 0x43c1d0800b000a 0x1ef423a842d060a 0x2fb2005c7c1172a) (w 0xcca040c47501ba 0xb444dc40d190a6 0x18d45ef864d0c96 0x54040877917ae)) (q (w 0x2a040c63d01ea 0x1f72005c457028e 0x2043d3800b108e 0x2065f9864a8017) (w 0x18f2087c77904f6 0x260c3ec807f0016 0xbf45e0400b8f22 0x129c0a0850a8d1f)))) (q (q (q (w 0x2c10c87c08d2f 0x2e4c187d900fe 0x46417d84a117b1 0x193c32582d1044a) (w 0x5419084bf0946 0x86600587c500fe 0x127c0ab89630279 0x284408c83150122)) (q (w 0x8643d3864f05a2 0x2c3e287d3097e 0x86603f80150946 0x3343bc82f51165) (w 0x1f4c0ae8bbb0182 0xd0c1568bc2893f 0x1ef424f87a7068a 0x2c3c882190f8a))) (q (q (w 0x18243098c028433 0x127e4f98652855b 0x1f4c0a88c071821 0x30446844a388f2) (w 0x126c5e58c028e8f 0x11e427384a30942 0x1f6403f82190f82 0x2e00587c51306)) (q (w 0x1fe07180f51801 0x40a10cc1510205 0x9c42fc44a181e2 0x1f4617a888e8947) (w 0x86242dc2f51105 0xe6406080e300c6 0xd141a184411786 0x1ef423c87c10682)))))) (q (q (q (q (q (w 0x61c152421988fe 0x22ce0c3894290db 0xe9c13d85bb0101 0x1e4410c85830f92) (w 0xe9c4598778874f 0x14b42c4875f0aea 0x160c3e4857d0f9a 0x5c2b242198432)) (q (w 0x149432084170822 0x5443e985bb0c96 0x101c5ae43a78432 0x1d7a2b2c1510a4a) (w 0x16643e681338266 0x10d405f48b38b16 0x234607780d30512 0x21624c1c4e50a35))) (q (q (w 0x160c2b249b791ee 0x86610c83a70f92 0x1bda1d3c64304d5 0x50c1984565802e) (w 0x26e62dd8b028def 0x86425384bf1691 0x15963e985648433 0x153a4f9c2390be9)) (q (w 0x13744604a778a5a 0xd041a1839894ff 0xfd41fb866e9607 0x2eee2ce86329693) (w 0x4ca5e3c3050569 0x26d43e686330b3a 0x8643ec81338f22 0x2fb62198c029797)))) (q (q (q (w 0x8643ec84831795 0x2f2e17e81388433 0x2f4a5e4cbc90f21 0x11ec3e08bc90c3a) (w 0x1f141a283430266 0x30446941338432 0x22cc0b385529793 0x11443bc80c1110a)) (q (w 0x10b423a879113e2 0x30062f085f097a7 0x1e9c4ef8a1104c2 0x9ec5eb8bf317b6) (w 0x16ec10c87c50fa6 0x26043d34bf38f22 0x1fc23383a3098e 0x2fcc3bc88d1076a))) (q (q (w 0x1f6410c87c50016 0x22cc3c8407f8266 0xff41f985ee8747 0xd9c22583a300fe) (w 0x11d425385bb17a6 0x1fe26184bb0aca 0x1bc5f884050f99 0x16e439587070d1a)) (q (w 0x14f45ae820f081a 0x142c185391606 0xe841a383410012 0x4cc3ec82190f8a) (w 0x159403f87c90f22 0x1e9a002c4c30976 0xb6c12482750662 0x141432685f50e56))))) (q (q (q (q (w 0x18fc2ee8407081a 0x11742d987dd16ba 0xe8c3e4853911be 0xd041a283430aea) (w 0x2610c87c5068e 0x1f7420385dd0bdd 0x2f7c03fc8df072a 0xd041a283430b06)) (q (w 0x4cc3ec82190f8a 0xd141a1807e8743 0x16ec10c87c50682 0x1de203fc3a10f92) (w 0x14b42a6818717e6 0x16242be875f0f9a 0xe843e485bb00fe 0x2600481330fb2))) (q (q (w 0x1f0203fc1470659 0x12ec2b280050012 0xe2423240058986 0xe865a485f48013) (w 0x129c002843d0f79 0x4e2002c341068a 0x2f6c3d38319029e 0x11743ee80e3098e)) (q (w 0xd0c5eb88df1786 0x1f143c8800b068a 0x9144db43a38432 0x4fc00287d30cde) (w 0xc744db400b8016 0xd0c22e84c70016 0x1de400283450fa6 0x1f145ff89630746)))) (q (q (q (w 0xd045ee400b8432 0x16cc09987d9068e 0x9ec00280808267 0x1f12040c1330f22) (w 0x2282099c219172a 0x18f4122c0dd08ea 0x1f143e480810ef2 0x2c3e080050432)) (q (w 0x91409987bc8103 0x43c00587c1000a 0x2042dd80050f22 0x2e2198924800b) (w 0x152a040c14112a1 0xcaa087c54f17c2 0x524198413385fa 0xe8e2df85528433))) (q (q (w 0x10162c5852d10e1 0x2b02225c4810c5d 0x11322b2c539094e 0x12fc420463d897e) (w 0x1c1e06e82a48d1b 0x422395c151020d 0x19423c8c0370082 0x34c15247cd894e)) (q (w 0x139433448b3830e 0x24962748ae291a3 0xada4b1c21f031d 0x6438749b79076) (w 0x2b063f580170026 0x2b8e06980d90e1d 0x119c23483831671 0x2a447a4b038c4e))))))))) (q (q (q (q (q (q (q (q (w 0xacc5aa82b705fe 0x61c14382a096bb 0x220612d8880972b 0x2f4e0d8825f03c5) (w 0xe1a5ebc6230ad1 0x2f6e2b5856d0c4e 0xf361e684890755 0x2f76184830b1125)) (q (w 0x7825efc043031d 0x6a25f0c1e5046e 0x2fc62ae85610466 0x2fce06380cf0d0d) (w 0x29fe25c843314fd 0x7fa5ffc2d50231 0x193c3258225059a 0xfc01981dc9807))) (q (q (w 0x1dee3bd8294980f 0x2d86312843316c1 0x41a5ffcbff026d 0xe2c2834c11890a) (w 0xb433d4c1588ba 0xa5414c827b04fe 0x29bc0bd467b8876 0x1b0c34186af01ce)) (q (w 0x13c23046af8d8e 0x1d5a60bc0e7056e 0x23ae0b0861d11d6 0x15d42cb8bb10e9d) (w 0x23ac316816502be 0x12043a6874b0e92 0x20a23a4c48308f6 0xdcc2b0474d899e)))) (q (q (q (w 0x306617e832c91d7 0x5960b2816111d5 0x20d2475c48113c9 0x56c051483581be) (w 0x21cc22f4c1b883a 0x30762e0887490e7 0x2e5a60fc4bf0489 0x1d3c3a881870b76)) (q (w 0x1d3e2ba85830afa 0x26a2610c6190549 0x1d243174c238c46 0x58446c87570c3a) (w 0xbd4532416182c6 0x2edc17e81610e8a 0xbf452741618e86 0x309631189528e93))) (q (q (w 0x15fc0b24c278bae 0x1cfc3a781649853 0x1d5c527874b1852 0x5860b0875505fa) (w 0xcd44ef82711659 0x2eda0b2c75305ea 0x2eda0b0c74302c2 0x1d44613873f85fa)) (q (w 0x5863a1875702c2 0x1d4c0b283a70669 0x2cd43a2873f05ea 0x19420b0c1610e86) (w 0x131c337416585b6 0x18b239fc5cb074f 0xf641b4474b8b3a 0x1d46309846e8e9f))))) (q (q (q (q (w 0x1c1a3a9c61d0c59 0x72a3aac9650c1e 0x272c581475780c6 0x11ba596c15101e6) (w 0x53c0684b3581c6 0x26b44f3894081a3 0x109430349419706 0x2e0e47085d493cf)) (q (w 0x30a630f859112c9 0x244a36cc6d90755 0xb6c45a4913894e 0x30b624086329857) (w 0x1d12617c61308a5 0xa4c16d8a6505ca 0xbf40b0874102be 0x26820afc163176e))) (q (q (w 0x57c3a1416184ba 0x58e1fa852482bf 0x237a3a0c6370c0d 0x1d0e56183e70bfa) (w 0x4323a2c4070a19 0xb6c5294ac380f2 0x2ede172829294a7 0x17e2618c04306d1)) (q (w 0x127a619c5c1082e 0x11c4507449f8982 0xb6c19e4c35885a 0x1b961a386e4986f) (w 0x14aa1dfc347077d 0xd1c374452b868e 0x1ba62168a34868f 0x280a51ac0dd15c5)))) (q (q (q (w 0x15dc55e4a038aee 0x159e30f856695c7 0xf325e9c59317a5 0x12ec1d843cd8b46) (w 0x168e2bb8a9e8763 0x2912516c0dd1459 0x15ec57e4a458af6 0x15b430585709873)) (q (w 0x15c614488b28adb 0xf1a008c4310021 0x189458243c7878a 0x1cd42bb87369167) (w 0x2c160b788848e6f 0x30ee25484af0755 0x2c32481c5291205 0x16245c24b0d8032))) (q (q (w 0x30f62bb8902970b 0x1d8447d8a530e59 0x23d261fc58314a7 0x8b415e80a9153a) (w 0xadc0e482970526 0x57c0d0827b1202 0x724102829291eb 0x23d60d0827b11ea)) (q (w 0x9ec47a8021052d 0x15ec47ac1cb000a 0x31060b785290342 0x1752621ca450b4a) (w 0xefc3034c458e16 0x31260bb8296988f 0x17e2625c42311f5 0x287a626c5c304da)))))) (q (q (q (q (q (w 0x5440864c4f97ee 0x314e30787a918a3 0x31566258b630f59 0x165c3d887ab094e) (w 0x1eec2e6855c98af 0x2a1432583710c7e 0x14f429c816b0b66 0x12b425a85290f4e)) (q (w 0x1eac48e8c5718aa 0x1ecc2ce875d0aea 0x31562cb87b10b22 0x281262bc3d90ca5) (w 0x2e1c3834c598342 0x18bc306860f13ca 0x31544f2c48101ba 0xf5c6184b878b3a))) (q (q (w 0x2eac2a5854d18ab 0x2e643d54c5b8b76 0x12043d987bb0f5e 0x1eb430f861d0906) (w 0x2e1c5b1862d0c66 0x11045f98c3a970f 0xaca62ec15f11f6 0x157a62fc2bd057e)) (q (w 0x8bc116893f927e 0x10c2a3836a98c3 0x318e1b9855c8a8f 0x10845194c658a52) (w 0x2b2a633c45d072a 0xbe43294acb901e 0x130456542f98b86 0x300c50b4c698972)))) (q (q (q (w 0x137c47885df044a 0x216432585c11596 0x18fc407892518d2 0x3d40778716942f) (w 0x5400780e098d3 0x1b1437984d898d7 0x31be3ee882118db 0x10ce312843308dd)) (q (w 0xada09fc119027d 0xe6a638c0e50506 0x31ce1b7885d07d2 0x5f263ac20302f9) (w 0x3645bd4c778d56 0x3bc069810696f7 0x31ee2f2867298f3 0xbd406e8a210545))) (q (q (w 0xaa40bf827101a2 0x772510c0dd05ea 0x83c2dc4c7d835e 0x31fe300853d0a72) (w 0x5c00980190035 0x58c28f401b8e72 0x3206238863c82c7 0x3aa641c3191351)) (q (w 0x321615a82b30096 0x146028805508cd 0x321e31b84d30cbd 0x224a41bc8370cc1) (w 0x32260af84d309aa 0x322e20c84130025 0x323628683c50a15 0x229a3c9c15f0f25))))) (q (q (q (q (w 0x57c33a48a782be 0x360af800c8ceb 0x23ca33cc15f0cf1 0x57c34348f382be) (w 0x19f60af867c8d0f 0x1b1a341c15f0d05 0x57c36446c782be 0x1b0e0af86c28d93)) (q (w 0x1afa340c15f0d01 0x57c0f846bf82be 0x1f5e0af87d683e3 0x2bb2449c15f1125) (w 0x57c5454aed82be 0x2a3e0af8a8e9517 0x2f725aec15f16b9 0x57c33d4bdd82be))) (q (q (w 0x1dee0af877a8cf7 0x1aba5f9c15f17e5 0x11d43fd415f82be 0x11ec3f046af8902) (w 0x1a0c35d81aa991f 0x324e34186c69923 0xdd42e9867d0e15 0x1c2e41388df07de)) (q (w 0x323e31486af191d 0x1d9264ac5bb06d5 0x77264bc7f302de 0x1a0c3584c99832e) (w 0x1adc0d44c9b82f6 0x187447841a98d86 0x11de23b862e993b 0x2ec264fc4cf0cc9)))) (q (q (q (w 0x187c40d4ca18a52 0x5c38f4ca38c3a 0x329640280190026 0x2bb2653c6870755) (w 0x32a6196833105fe 0x32ae15b86030abd 0x131262bc3d718ad 0x32b632686530c82)) (q (w 0x77a657c16f052d 0x1492658c1e3006a 0x15b2659c15d08f2 0x1440824cb59272) (w 0xe242334cb781ea 0xa464d4cb99606 0x150264dc293052a 0xd5c2c184410522))) (q (q (w 0x32f61b7845c9977 0x2fcc1df4cbf89aa 0x21f2660c37306ea 0x7e417d487d8cf2) (w 0x5d41494cc383e6 0x6cc1c1856e998b 0x1024479456f8c4e 0xd4c1ac850f087e)) (q (w 0x133426486e6998f 0x332e11785d29993 0x114a666c353194d 0x180c48c4ccf81be) (w 0x1b45994919852e 0x3346138876e9667 0x1932669c1b50ae5 0x153266ac5ab0b62))))))) (q (q (q (q (q (q (w 0x16ac1d9854b1862 0x16246684c318b5e 0x336602a838699af 0x221266dc553101d) (w 0x162c2b54cdd8182 0x33860b781ce99bf 0x16b42b5805f0ad1 0xd5c2204ce38b5e)) (q (w 0x339e62c87a099cb 0x732674c1a10565 0x9ec6744ceb8342 0x33b60738ca699d3) (w 0xecc2d682751255 0x3342495c5ab0772 0x11f46184cd18afe 0x24ae2cb86331256))) (q (q (w 0x1b40e681a10f41 0x9d400d876f0492 0x33441d983bd0772 0x24ae407892b103e) (w 0x33aa668c0d50db5 0x15ec12487a11666 0x243a495c92b0ede 0xbd466a4b338342)) (q (w 0x33c61b9839499df 0x19aa495c2711255 0x1b245754cf38c46 0x16ac2d8864a99eb) (w 0x2b2c0368ce099ef 0xee41d985750b16 0x15344074ce1877a 0x1b40e7816702de)))) (q (q (q (w 0x6c2d5824919ae 0x207c138876f04ea 0x16bc49588170ace 0x16b41d983b9077a) (w 0x15345ef854a8acf 0x33e606387ea99af 0x92413a8ce10035 0x205c1de83b90766)) (q (w 0x159e2b3876f1256 0x159a495c0e508bd 0x36436d456784e2 0x16409f4ce181a6) (w 0x203a02ec01500ba 0x33bc3c4413f86ae 0x35408445678ace 0x10742f74cfb81de))) (q (q (w 0x33f267fc80519fb 0x336a67ec5ad0b56 0x336e2d5835106ae 0x3352680c2fd184d) (w 0xfa46534d0385b6 0xe5405483c50912 0x110421e845d08c2 0x1f4c2d0842306ae)) (q (w 0x208c0998cf29a0b 0x9242d685b117f2 0x340c2b387a10f6e 0x524139873899e7) (w 0x203c43b854c9a0f 0x16bc2d581fd03f6 0x342e4a582b29a13 0x23c2686c147065d))))) (q (q (q (q (w 0xb941954d0f8c46 0x32062168c809a23 0x344e25f842d1399 0x1ce2668c0db19a1) (w 0x345619782730286 0x159c3db8249060a 0x108c53a4d178f42 0xa8c06080dd0fd6)) (q (w 0x29d616d85ab0b62 0x40c07880ed0db5 0x1c1c06e883503ae 0x16b41d3882883af) (w 0x50417e81d70fd6 0x1edc1248a750662 0x18943fc860f0ace 0x28120ebcd171046))) (q (q (w 0x18943fc81d70562 0x342468b88230f42 0xcaa0ebccf3102e 0x183c12481d714ea) (w 0x345c41186250ff2 0x1bb20ebc5670f6e 0x10ac22f86070922 0x1f4c15b81a70cfa)) (q (w 0x16840f886c30a52 0x39c1588b5c83e3 0xbfc0ba817703e2 0x16841958293052a) (w 0x9ec5aa82490fa6 0x159c3db8cf3102e 0x7c62b387b705ca 0x153441ac167176d)))) (q (q (q (w 0x1e2413d81f1101e 0x18943fc87a103ae 0x16bc2d58d171046 0x1eda0ebc5670f6e) (w 0x208a0f8c56705ca 0x1e825a5c3051696 0x34662b387b7060a 0xbf468c866b1045)) (q (w 0x92468885ad0b62 0xcba688c5670f6e 0x75c6884d079a0e 0x34660a383309a23) (w 0x20142b387b70492 0x16b42d8867309da 0x1edc124813303ae 0x2fe43d041338ace))) (q (q (w 0x92409988231a37 0xae2099c5670f6e 0x38c4f04d1d88b6 0x348601481789a3f) (w 0x2012691c16703c1 0x19cc26384ed0a1a 0xbf418283251046 0x782692c5ad0b62)) (q (w 0x5040718103053a 0x1edc124832f056a 0x1e8453a82790ace 0x34443c487f90266) (w 0x276c03a86da853b 0x1afc5ac8b5a93b7 0xbfc1828d250426 0x276c691829d0a76)))))) (q (q (q (q (q (w 0x9e41448b5518c6 0x4cc16d87a114ea 0x159c3db85a10ff2 0x34242bb852903ae) (w 0x33cc40b8d110f12 0x16c417e8b4a8267 0x84c29d429d8b5a 0xa7468a49db8416)) (q (w 0x1e842b387b70492 0x208a099c13303ae 0x75e14e83050c4a 0x16b42d8862511a1) (w 0x4cc3a9881e853b 0x4cc241881e91a3 0x2d2e5cc87f894eb 0x2014679881708f6))) (q (q (w 0x208c099881f0fd6 0x209a468ca7511a2 0x12044684a75862e 0x207a468c133103e) (w 0x4ce46881330c66 0x234603c818503c1 0x1faa599c57b1665 0x205c240847b1696)) (q (w 0x16b467f863319e6 0x7dc09982770b56 0x23625a5c1fb0ace 0x240a67fc1a11532) (w 0x19e443f4d1186ae 0x19c03582831a2b 0xc1467582b911b2 0x1f4c22b87a10342)))) (q (q (q (w 0x33cc40b876f0afe 0x1edc5a5881f0266 0x1e82691c2490ace 0x348c3fc837319fe) (w 0x1edc5a5881f0afe 0x1dbc67988170ace 0x28144074b4b8266 0x16ac312854d0ff2)) (q (w 0xdcc43f4d238b5e 0x180c14185610cf2 0x1f4c17e82b90566 0x21fe3d08cf3102e) (w 0x1fe24d9c3731365 0x19cc26389b309f2 0x19c0358d2310fe 0x6840e481cd02ce))) (q (q (w 0x9242d685b10f42 0x33cc40b876f0afe 0x19ce0998b4b1046 0x27661bd80e713b1) (w 0x19a2691c4a719ed 0x16b42d8861d16fa 0x16ac2f784071a46 0x2014339881f0b5a)) (q (w 0x9dc5a5882319fa 0x159c0fd81f70266 0x19c035887e8267 0x9243d081a119d6) (w 0x26ca0fbccf3102e 0x1fe43d082778342 0x19ac3378625098e 0x205c0fb85ad0b62))))) (q (q (q (q (w 0x7de099857519e6 0xcac17287070f11 0x118c42e82b10fd6 0x1fe43d083731366) (w 0x19bc3078625098e 0x9242d685b10cd6 0x159c3db8cf3102e 0x19cc17e8d068ce7)) (q (w 0x15d42b387b70492 0x4cc0fb876f03b2 0x7de2cc813283b3 0x1edc1248d030655) (w 0xbf448346738ace 0x2a6415947078b5a 0x205c3d0887f8342 0x1fe41b9870719e6))) (q (q (w 0x1dbc6798817053a 0x2014099857503ee 0x33cc2cf41f783b2 0x16ac3464a998c52) (w 0xe640348d048d1b 0x28141ab89e10096 0x108c139873906e6 0x15d454c868d0fd6)) (q (w 0x201414e87f90266 0x203c679881703b2 0x18744c4406983ee 0x7644028069103e) (w 0x119a034c5ad0b62 0x504197413381e6 0x7de30782a083b3 0x1932346c4c71a15)))) (q (q (q (w 0x31c43e498985b6 0x33fc68e8d0a9533 0x346a5a5c1a1060a 0x208c2b387b70492) (w 0x16ac2d8898900d2 0x6f402f805a80d3 0x1894679806903f6 0x153202dc475085a)) (q (w 0x203c0db81d503a2 0x16bc2d581fb140a 0x33cc40b8069032e 0x6da02dc05b0ff2) (w 0x1a40fd8b7d9a2e 0x16e679805b1046 0x7ec6798b7d00d1 0x208c383867296fb))) (q (q (w 0x1542339c80516fa 0x724007816706d2 0x7ec0ea876f0372 0x9242d785ab0766) (w 0x205c2be8069032e 0x16c618805b19e6 0x1a2c0a4806e8373 0x102c33c8331073a)) (q (w 0x5dc479842703e2 0xd5c1bb853d18ba 0x9243e985a1037e 0xfbc294805b0fd6) (w 0x19cc2bb8a0313fe 0x6e440785670f6e 0x1a40cb8cf3102e 0x65c124890f0ede)))))))) (q (q (q (q (q (q (q (w 0x6e4407857700d2 0x24a20f8ccf3102e 0x16c415480c10f9a 0x203c02d87eb0b56) (w 0x7440f887890372 0xb6c68c41f180d2 0x1edc339824903e2 0x51c3db41f18ace)) (q (w 0x197428547cd8ace 0x1b243898c3b0baa 0xcc41978235057a 0x1dbc0e4816b0f9a) (w 0x9243e985a103e2 0x27fc1f7805b0fd6 0x1edc33985771406 0x205c0dc880f0ace))) (q (q (w 0x16e034819719e6 0x348c2118cdb0879 0x120423d87eb0ff2 0x75402d881f0c66) (w 0x7ec0db806903a2 0x17c202dccf300d2 0x1a602d85ab0b5a 0x1dba0dcc16f0525)) (q (w 0x203c67380690b3a 0x164440b87f90b2e 0x348c28341d580d2 0x7565b181d483e3) (w 0x159e0b8835b0a79 0x273a339c2db0655 0x1641c447cd86a2 0x27fe01f818e939f)))) (q (q (q (w 0x1dba5bec2db0529 0x173432f4c5d9a12 0x11c428e4cdb89a2 0x2b8c341451d89ce) (w 0x339e340870295c7 0x2bb2679c8a70ac1 0x93c0e74cfd8d06 0xd7c29e4d0582d6)) (q (w 0xdec5014d0782e2 0x2ae4287437b8346 0x2b7a684c40b06aa 0x67c33e4d178602) (w 0x12fc67b4d1b8d86 0x129c16d865299ef 0xe52691c43f052a 0xf0c4494d2586aa))) (q (q (w 0x6ac35f86b49a4f 0xc1c18086c69a53 0x1ce40a1832c9a57 0x17d466a841d05b6) (w 0xc1402d85ab0b5a 0x335667787b70f42 0xe62470c8e11995 0x1a1a696c58b027e)) (q (w 0x34c60728d2f86b2 0xeaa699c03708a9 0x108c6914d3587de 0x1e22691c27b0b56) (w 0x3344c48cd511a6 0x16c467b87eb0f42 0x201466a87890b56 0x16b42d88a069313))))) (q (q (q (q (w 0x3382503c05b0b56 0x3356083810b00ea 0x188c40b837310fd 0x16c438384ed0cd2) (w 0x3352383c7a10b5a 0x1c1c4f0876f01c6 0x13b44788623102e 0x33dc3f5842302a2)) (q (w 0x208c4028a070b5a 0x33469147079312 0x20143d08cf70fd6 0x1fe2383c7070f12) (w 0x26244118707053a 0x160c62e429d900a 0x15d40ea881f0b12 0x7542c4881e8e0f))) (q (q (w 0x26261018292900b 0x1a614e857500d1 0x7c214ec40d0e71 0x16ac2d685f5080e) (w 0x1a441184cf00b6 0x281e2fd855e83e3 0x19e417181730525 0x156c0d586b50d7e)) (q (w 0xc5c33288df0466 0x244418280e501ce 0x1f4c2d0827b11d2 0x5ce03484cf156a) (w 0xe1a62ec06d0735 0x143a671c56919c6 0x192c20384a7028e 0x16ac2d685b10bea)))) (q (q (q (w 0x6f267bc06900b6 0x6f60f281dd0b26 0x227a67bccf70f6d 0x7c60f88cf700b6) (w 0x19f21d3c2fd074d 0x7044804cf781ce 0x188c6714d238656 0x16bc1dc85ad0b26)) (q (w 0x34de0d389d899c7 0x34e6196814700d1 0x33e269dc0db0211 0x19c082867d08ea) (w 0x33e606087d300c6 0x240469ec1c10525 0x1a7a69fc27b0656 0xa46a0cc85001a))) (q (q (w 0x2404149804b0152 0x350e13d88d3107e 0x7c43fc81d71a71 0x1a269cc7b70f42) (w 0x2e842864d45828a 0x16ac2d68d451743 0xcca6a2c06900b6 0x351439c815905ea)) (q (w 0x18c5844d4580b6 0x11ac082855106da 0x3343f5842d08ea 0x3040a085af0b56) (w 0x33aa584c1f10ff2 0xc2c3618a8b19f2 0x189c41188170612 0x1dbc2d08b090c4a)))))) (q (q (q (q (q (w 0x7c43fc81410f12 0x1b44d5839c9613 0x16bc2d58b09081a 0x17d24d5c76f00d2) (w 0x101c02d85ab0b5a 0xc8403489ab0a1a 0x5a440782fd1a8a 0xa4c0b3816d02de)) (q (w 0x1e2413d88d301e6 0x34e417e87a11a8a 0x26ae3b781f10ff2 0x2c2669c82fd1a89) (w 0x41c23a80cd0fd5 0x2fd267cc0c10282 0x1434206873902b2 0x2fd6060806919f2))) (q (q (w 0x1b6c0cb807903b9 0x38c07a80ef056e 0xa4c0b38bf500b6 0x1fe43d0827b11a6) (w 0x1e2469c89ab03e2 0x33bc69c49ab9612 0x15ac1b68d2c9613 0x68440b86270ae6)) (q (w 0x1fe42d785ad032e 0x24a443b4bf583e2 0x30408081dd0962 0x1a402d81fd03f6) (w 0x15c409f839c90ef 0x1d439c86db081a 0x1a4031807900f6 0x1f4c6a187a0827f)))) (q (q (q (w 0x2c243c489ab03e2 0x5bc1ab89188db7 0x1b6e68186da9233 0x19424d5c5990329) (w 0xef41d985b1098a 0xb6c03484ff0b56 0x5bc29488f48b63 0x21be1ab886e91eb)) (q (w 0xb6c03f4b0991f6 0x1fe40eb806919f3 0x7640814d0383e2 0x75c5fa8063038a) (w 0x33f20e2c1f10ff2 0xa04141806700d6 0x71415981cb0392 0x1f4c2d082a902ce))) (q (q (w 0x7160f887f903ae 0x1142588cc70889 0x7140608ce1028e 0x16843c487a11a06) (w 0x1a43db876f0fa6 0x2fa43028914838b 0x1a43db81c503af 0x56414e850e838b)) (q (w 0x7120ecc0690282 0x16c414a41c599de 0x1e8413d80cd053b 0x71621b81c50f12) (w 0xdb43d08cff0f6d 0xe222d8c823102e 0x16c40a783b9196e 0x1dbc23384690c4e))))) (q (q (q (q (w 0x1fac2168475108a 0x7c43fc84c7038a 0x16409b4bf58db6 0x2fd406a8cd10232) (w 0x211431385b1029e 0x10b423a846708d2 0x7f43b781c50fd6 0x131c0f887f9077a)) (q (w 0x52458f41c58db6 0x1804148853c8b63 0x331a58fc8fb1252 0x3046708445008a) (w 0x168603487d30b42 0x16842068bfb0e71 0x1edc0a381c50a1e 0x1e222d0c0690962))) (q (q (w 0x1a43db85a103ae 0x21dc02b81368b43 0x71436d84c719aa 0x7f4069811919c2) (w 0x15e2d0814f077a 0x15c0ec813f0205 0x1a425881c50b42 0x10dc13d829c80af)) (q (w 0x1e8402b8789019a 0x4fe1dc838880af 0x1d402e8855063d 0x11a44228627027e) (w 0x1fac216847508ce 0x7f40fd81c500ae 0x131c0f887f9077a 0x7c43fc80f30db6)))) (q (q (q (w 0x176067867c80af 0x15a09fc1671109 0x30c440741c5900a 0x10dc02b85750b06) (w 0x208a0ecc1d5103e 0x1c1c3c48ce302e6 0x205c0e2876f0f42 0x207c3fc80570afa)) (q (w 0x38c4db417383aa 0x78c06081970206 0x56403d8885099e 0x153420f882302ce) (w 0x160c40785f319c6 0x5cc3db8a210f12 0xee41d985ad0ff2 0x13fc02d85af0b56))) (q (q (w 0x7143b787a100d2 0x7643f5857d102e 0x15c2ba81d5103e 0x2b140e98cfa80b7) (w 0x160c407854b0a9a 0x16c2b7847517b6 0x15f440b81c50ede 0x15c2ba81d90fd6)) (q (w 0x16ac2d781d5103e 0x34aa02bc5ad0772 0xcaa02dc33105ce 0x1a1a034c32f023e) (w 0x716072817381ce 0x74e1ae8ab90879 0x181a0eac5d50abd 0x332c56f41d9891a))))))) (q (q (q (q (q (q (w 0x1b0c0f8cd2b09aa 0x7f61e3850e83f7 0x291463885a5194d 0xb0c142429d8342) (w 0x73c11581ac8587 0x13c0e5431f8396 0xee617a8a408767 0xa121dec3191575)) (q (w 0x6b220fc17d03d2 0x31d40be81cd03ce 0x155c30341ad863e 0x16861e1850e8aaf) (w 0x16ae31c855b0cc1 0x181a2d6c3050cc1 0x1ac40d645af8dfa 0x1b6e33c86830d6a))) (q (q (w 0x1694383c3530755 0x2f0c2698305106e 0x1ce6211846107da 0x1dbe0e58c750399) (w 0x2bb402dc05b065d 0x1e8617282988f13 0x6439047b782de 0x1fae5f287248fa7)) (q (w 0x1f4e00980170fa5 0x1fe617181750531 0x198c332848d1a69 0x254a402c6831a56) (w 0x203e31185e5063a 0x6b240bc42319c9 0x1b0437386ab0d6e 0x181c157876e903f)))) (q (q (q (w 0x1aac35e81ac9047 0x207a295c52b077e 0x2b42958607091a 0x1234411452b8db6) (w 0x1a0c1d583bf0d62 0xdcc29580e50d0e 0x14211836f071a 0x1e0a246c04d0792)) (q (w 0x3a2295c78d10be 0xd6424646858d0a 0x1236211845d1052 0x329a40fc17d0391) (w 0x1102411c35906de 0x205c211843f091a 0x211617a833c891b 0x217c410487782ba))) (q (q (w 0x108c21f84a71562 0xcdc32188a8936f 0x26dc4064ab98542 0x2012246c817091a) (w 0x16cc56948058d0e 0x329a4dbc653155a 0x2ab606584ad096a 0x2b160028abb86de)) (q (w 0x1174026848d0152 0x2b4e55888290846 0x21f2564c0211591 0xa40e74bc38196) (w 0xfbc5564bdb8042 0x2a400283050cca 0x20a4211845d009a 0x1a145764bf59562))))) (q (q (q (q (w 0x21f402680a917b6 0x2a40028bc28d0b 0x20a4211845d009a 0x16a42d386069787) (w 0x2aee4108aba9863 0xdbc5568add1019 0x2a421d84a710be 0x1340548abb009a)) (q (w 0x14414842308ba 0xa3455dc48d15a6 0x32de026887c95a7 0x33460028cc788ba) (w 0x108c22e838d0879 0x181c31b882299ab 0x68415783bf06a6 0x10f41ab8c750396))) (q (q (w 0x13434186b10d0e 0x1ed4414842308ba 0x174c3334c7599aa 0x208a1d2c3a50c6e) (w 0x14569843d0152 0x20a4211845d009a 0xd4c3da828d091a 0x33ac0cc82b1074a)) (q (w 0x1c4c66a8c75039a 0x11740268cd10d0e 0x2b4c21e802b000a 0xa3424688290152) (w 0x2bb403446678846 0x199c5588ab5060a 0xac054868319a2 0x1340028ad3087a)))) (q (q (q (w 0x1234414842308ba 0x108c6634667851a 0x1b0a569c0051052 0x4645e5424d849a) (w 0x9e414382890566 0x31d60e48167054e 0x9ac43b814f1821 0x18a417a82a3050e)) (q (w 0x12340608457086e 0x199c41480e3051a 0xac41d2466780ae 0xdcc3b788230332) (w 0x1a1c389835706a6 0x117402686830d62 0x18c663c8290846 0xb8c14c4cd18206))) (q (q (w 0xc8c4a54cd582d2 0xb414b8299039e 0x33c54c4ce1804a 0x33844024a99800a) (w 0x20162208cd50792 0x2a402680050d09 0xac6684685956a 0x1a145fa843d02a2)) (q (w 0x1e043bb80c10152 0x199c002848d0f0e 0x20a4211845d01c6 0x2fd6002887c8d0b) (w 0xb6c5f4888f0f61 0x9fc14b829502de 0x108c21f84a715a6 0x7b418483a499a3)))))) (q (q (q (q (q (w 0x1c4c1b988311046 0x2214343816f02d2 0x1174026827b01ca 0x10fc22083c91052) (w 0x1466883a58846 0xb6c44747139562 0xd7c40282990f62 0x129c389800302da)) (q (w 0x134002843f0882 0x2ac4414842308ba 0x208c66087408e27 0x31c211835706a6) (w 0x1c4c0668684900b 0xd5c36d46858d0a 0x2ab421e46db8056 0x18c1b783730db6))) (q (q (w 0x13407180050206 0x3043c3842308ba 0x1f3a389c8290152 0x331a660c5510a5a) (w 0x331e211845d071a 0x2a43c380050056 0xc8445787131052 0x1a163338685091a)) (q (w 0x108c22e804d1589 0x10f441480a90f0e 0x199c211848d0d0a 0xe960b683a48ccf) (w 0x1a1616d888f0f35 0x9fc14b829502de 0x108c21f84a715a6 0xd7c34282988e27)))) (q (q (q (w 0x129c220871302da 0xe92342c423087e 0x1a1413d88851862 0x30fa1d2c0050846) (w 0x5a4418468586ae 0x3341d2471384f6 0x5bc38943a58cce 0x1c4e04380608ccf)) (q (w 0x142588cc70879 0x20a405484231562 0xfbc47048319786 0xac40d084af0cca) (w 0x2f6c0e5843d1496 0x20c4010802b0052 0x20a4002848d1786 0xe94558842308ba))) (q (q (w 0x18e415e86629063 0x108c48a883091c3 0x217c49943a5874a 0x14b45eb48318f4a) (w 0x21f2562c58b0bae 0x20c2569c00502da 0x108c21f8441094e 0xdcc37186e497b7)) (q (w 0x1b8c2d74c3f86de 0x181a2d7c36f187e 0x217c4064cc78dca 0xe961d28bda99a3) (w 0x1b6a126c2510499 0x962128c373071a 0x2a45fa40998132 0xe9212cc45d009a))))) (q (q (q (q (w 0x1b940ec43a59786 0x11040b783c91046 0x9ec6188885087e 0x2d7236dc3730846) (w 0x19242a84bdb8342 0x33c0b6888497eb 0x338434186da99c3 0x33be383843c99c7)) (q (w 0x39407380cd19c5 0x13b450c4ce3800a 0x33f602b88131016 0x2fd43058bf711ed) (w 0x15c4ef85bb1982 0x10f46188aac9983 0x73c0e4838d055e 0x1e1c43b87b49a07))) (q (q (w 0x2b745564d2d9006 0x1e0269ac35711f6 0x181a69cc80910d2 0x350e15982c7858e) (w 0x181c0a582c9025d 0x26c15882af0656 0x10f41c6838b0ede 0x79c0f58085155a)) (q (w 0x340c0be820b041a 0x19f435486a50d26 0x21600286830d62 0x181c576863b1045) (w 0xd4c3b782af1862 0x1ac455d843d071a 0x1a0c1b986e5010a 0x338c246836f000a)))) (q (q (q (w 0x20a407280e708ba 0x4ba04dc423074a 0x93410282070296 0x181c164863b0d86) (w 0x208c3b78199055e 0x2ab421e838d06a6 0x214124809b1a5a 0x12341b783730dca)) (q (w 0x1a94211845d19c6 0x1a0c358867d0d52 0x20a4073800501ca 0x2adc3c34085874a) (w 0x108c1b78d348137 0x39c0728005010a 0x108c22e8ce3091a 0x123406583a51052))) (q (q (w 0xe94414845d19c6 0x4be25880858846 0x52e295889b10c1 0x79e2118c150879) (w 0x309a042c12f010a 0x2a9c3bb412f8632 0x4bc3c2424d80ae 0xb6c4c58a1c8593)) (q (w 0xe6a1d2c5bb111e 0xdd4411448d808e 0x1241d9463b86a6 0x108c1ab8a528767) (w 0x12c02381ca8d27 0x6a1d9c3b308c2 0x1cd42088b6d0c82 0x1a960a88be50a42)))))))))) (q (q (q (q (w 0x129c1a883a50f35 0x108c066843f0882 0xec4b146938d26 0x18c0e6403b8aa2) (w 0x208e033839a8d53 0xa620b2c1650529 0x1a1a4b1c16905d2 0x394058498b84fe)) (q (w 0xfc42b186e48163 0x1b6c1d581990c0e 0x1a1c333815f0dda 0x474058800d0d06) (w 0x305c6188ce105c2 0xf2413d8295091e 0x5a4211843f0882 0x394230400d910a))) (q (q (w 0x33a432e85628db7 0x196c62346ed8342 0x294e15b82b50342 0x1a4c04280cd0019) (w 0x334442400d800a 0x36349800d02de 0xfb41f4848d08c1 0x14b42eb8cde891b)) (q (w 0x19c1cc46938c46 0x6842b14aa786ea 0x2aee1f48394956f 0xe340d64c1587da) (w 0x2b40d6c46113c2 0x16ac2304c478d0e 0x1bcc34d80e909b2 0x1b8c35d831f0d8a)))) (w 0x2d5c1cb000a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,609136020754362200886062203014),(5,1108005919353659542),(6,4464580488033418518569),(8,1026939476591943827),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,981897982155816976),(24,62871669684270893737582734),(29,71335072983970160288530573),(40,999917878961578119),(43,235),(45,14905541226988472500256),(46,119989023840511190087385094),(52,35738289045525),(63,53330676531260),(64,88517196365909),(66,4464580491881843695657),(75,68010157747887788702957702),(76,50512286591066231371096169223242743816),(77,990861194435231796),(88,26297162090371741957390355),(94,972894631594926228),(104,1053948428294684844),(135,70126147164355531113824388),(151,17114652865),(152,571992890830938144),(153,122060287959238),(159,90713400713236),(165,9224362898048741277748),(169,106115624304785),(175,1182075622925584638699248678375628351238979588),(176,7674633757517434462344),(177,1013430876934627488),(178,9224435007316671479828),(185,123615875086332472095555588),(188,10773132750418941878276),(189,10773348923201055662084),(190,10773348927599370608644),(212,262460819745340580137078677510),(213,10847144907794660253702),(214,26858348636328408346801763805305641597357015482372),(220,454896551270432809),(222,6494037633200664150150),(226,15089828501749569347588),(233,3837377684775725842509),(234,906210193757602914019672703014),(235,53332018733109),(236,441403896880578610),(243,436900847076171861),(248,549957119701172210641203032638279221911596),(251,135802303979684),(253,4505289598187145576770025466120169486176075820),(254,31435797989182994966487072),(268,436884902009765905),(269,1053963271701668014),(290,120960709206197),(294,58035007166108946034851892),(296,1159757182711768567097407712632840324082974726),(300,28412966863737468869582852),(309,128655813984433),(315,3837386689776091324457),(322,14905230450026009223186),(334,140213118500505720982149428001397092171780),(342,1130525566757953671),(352,441397847553171511),(353,14905252968024146075666),(355,441397847687389234),(356,1148524019931988020),(363,292768063391268881),(364,9076770979996205965462),(377,77077654945958849548648596),(380,14765433005),(393,1148546560793501868),(395,69825297276990),(399,727940178934492589958258294790),(415,80273342496835),(419,216060880781411),(420,108311694327940),(421,109411205955716),(422,116008275722372),(423,124804368744580),(432,11953940565911115702276),(436,116561924366468),(437,125358017388676),(445,4464575992130506661895),(446,12027736550504854511622),(450,126458200178887),(451,117661570228358),(452,126457663250566),(464,9408911464059450671280),(465,1044961020786090148),(466,1031445274100670484),(467,140203705229375),(469,15053020595190753755202),(471,112709740839044),(472,14698610901),(473,3837314625581896466439),(474,113809252466820),(476,1026941674273022120),(477,120406322233476),(478,140203236507841),(479,224307217989731),(483,468429892288651341),(486,15053034108739421585474),(514,15504023748),(527,8194816467083355486296141260275716),(537,9408839397120100843670),(545,1013428676367401108),(549,16712122581),(563,999917878962077846),(566,3285287),(571,136905708282071),(582,3837350657130446315527),(583,52232909922324),(585,135255031472338),(591,1013428677173018784),(592,87970863448199),(593,1062977069368484009),(621,311992929939422362203222278210),(654,8302025743299115614368),(661,990890882524545076),(663,15436906723),(671,1121520015226618004),(675,128106796458149),(683,4501505510174120886311),(690,9223840466747936972868),(691,468429893160738821),(694,1071984270166769830),(695,8560329705974398263431),(696,125906229469331),(720,436899746557763616),(721,544994935452770340),(725,43611093906205185189560195470159444462237953682938810877371023366),(726,572024230267854903),(727,171519927227560951590257373392248553029682),(728,121502544961553),(730,200118431940684),(731,200118431940652),(732,200118431744044),(738,8781695134059420057773),(745,1648378493358686254),(746,1648386740299874350),(755,1144045712428351662),(757,1148553160614748350),(758,1126028012900810912),(797,262470492369558261266127536146),(798,1013428677710069956),(803,1148553160883421371),(819,172881056005563541084963187352185109266436),(823,140203706269886),(824,125355601207437),(825,103908211408944),(826,1751936540138848260),(827,53332018872340),(828,1769950938648330244),(829,230282539526695494737429979142),(830,1787965337157812228),(831,414377898519330836),(832,1751958533056086060),(833,1823994134176776196),(834,4464566976134823452713),(835,1842008532686258180),(836,7748447747163028619411),(838,1004372540053184550),(839,140202632142911),(840,32039854985043496312889349),(841,140203236565158),(842,544991084745760809),(843,121506840191070),(844,3186967),(846,3252503),(848,15839232179),(849,3350807),(850,8302034753246544560144),(852,617050326775963686),(854,3219749),(855,119311306784854),(857,3350821),(859,3252519),(860,1062970470419120180),(862,3350823),(863,1769972931565568044),(864,14352044320389790793794),(865,1783483730447679532),(866,14499618272979467206722),(867,1819512527466643500),(868,1842030525603495980),(872,14794766178158820032578),(876,11769500150070453567554),(877,391858252256043027),(878,3318085),(881,14942340130748496445506),(882,222108194734179),(883,14610298737421724516418),(884,1121518367436087446),(885,3984965149811403989012),(886,314468205850253729818286137385),(888,3318097),(891,35738154827793),(892,80273342496875),(893,1837537925454839866),(894,1819523526945357882),(895,3285359),(896,756685010740740136),(899,123314344715806503187554370),(901,21103746020740325405992512624756146180),(902,1026900988382969956),(903,954843394345042004),(905,7305658333200229924999),(906,864771401797632064),(907,1143994578694602878),(908,963850593599782998),(909,80273342496822),(910,1035908187637710950),(911,1008886589873487968),(912,810728206269186100),(917,123709554868372),(918,3984965149812410720297),(923,8486529173794392449040),(924,8275537583775058351720477103677462),(927,140200484135007),(928,572011034853392434),(929,4685909891720273322016),(930,114905475432480),(931,81917978796085),(932,17114521663),(933,16712122537),(934,572010484829167638),(935,130306356584580),(936,9261373532570748764310),(937,17114800360),(938,1121523864859746468),(939,617050326306177060),(944,3837377668281373466665),(951,722988418703555085364703068164),(957,2150098844208105591415719610859524),(964,122106193731489567393259552),(968,118760477474949),(969,2150098844208105591415721020260358),(976,35737684967444),(980,8412530547011919970441),(987,454899300049428500),(991,1117012568181407864),(993,8449599692039091814569),(995,46734747664437),(997,959359089606967336),(998,972894627433259077),(999,1035926876180766772),(1000,125908846911669),(1001,8634058124478226268212),(1002,1148547662855143593),(1003,14647138180723541983236),(1005,1116972980930379896),(1007,1144039658134085701),(1013,68010268698582502923993104),(1020,454899300049461268),(1026,172881056431560996360063363657586268348422),(1031,17114652847),(1035,55531176370196),(1039,5922721126019523290836145675747332),(1041,468418346409598983),(1043,56631157776466),(1044,51682885672982),(1045,9408812373322977894598),(1046,3837386676579804168214),(1047,56631157776406),(1048,990861192958877750),(1049,140203706269907),(1050,90714071801906),(1051,572017629976780822),(1052,1013432525396541492),(1053,51682885394454),(1054,1062970472835752084),(1055,34088551882774),(1056,17114693852),(1057,50583374045204),(1058,106115020226720),(1059,17114521813),(1060,116558367064148),(1061,130304208306228),(1062,130306355789908),(1063,16577822940),(1064,123709554868360),(1065,128655814025388),(1066,118760209039496),(1067,495453140528439366),(1068,17114562748),(1069,106115020169376),(1070,51682885673030),(1071,17114636508),(1072,990897479594311744),(1073,990884285454778408),(1074,12950091770787864870978),(1075,977373484559269928),(1076,140202498072757),(1077,1013428673481703560),(1078,1031423832416919700),(1079,468429892288667684),(1080,127558718603460),(1081,572017632124526614),(1082,17114693820),(1083,123708011618480),(1084,572024229194113079),(1085,8412724170455587283040),(1086,2435213424755130548228),(1087,3837386676580274069545),(1088,1053948428160475305),(1089,106115489931424),(1090,30240126828564),(1091,96113661366432238636785710),(1092,136905774579798),(1093,81919253856308),(1094,1116974629257904180),(1095,15369732284),(1096,1143996227424780340),(1097,262470492037476332793191841836),(1098,140203773141181),(1099,117110606307475),(1100,106115624304809),(1101,137453719003317),(1102,3579051173861910544396),(1103,17114341552),(1104,990910679707459732),(1105,572008835561603134),(1106,468429891147554852),(1107,2150190453584585897409895756611588),(1108,1053947328648847525),(1109,14765629628),(1110,572010484829126688),(1111,810736450055700532),(1112,963858837386477632),(1113,1148546562739855541),(1114,14765490285),(1115,47834460618772),(1116,9408852891972372971662),(1117,1013428677844189334),(1118,69825498669118),(1119,130857454837968),(1120,999920078253867162),(1121,8523368657784919343254),(1122,1013431976446263501),(1123,46733808001044),(1124,17114800344),(1125,10134519894),(1126,571992890495254550),(1127,35737685082132),(1128,1044934630695026821),(1129,32989040254996),(1130,88515048603696),(1131,571992890495336480),(1132,571992890495352870),(1133,45633759518740),(1134,105007051849766),(1135,572010484829143110),(1136,69825297096763),(1137,274854729019115366590001463342),(1138,743151116342337574),(1139,108308875313222),(1140,572008834085085206),(1141,1121513419298078901),(1142,35737685065760),(1143,53332622712849),(1144,140204243271902),(1145,262468981064678267941168398340),(1146,262474724200294771623815618598),(1147,128655545508014),(1148,32989040255012),(1149,55531511914578),(1150,572010484829167686),(1151,8560320698774942154884),(1152,34088551882790),(1153,3837386693623106936873),(1154,76774980764684476340158606),(1155,140203706294462),(1156,3984965149814021595204),(1157,1053946229137195173),(1158,71335183677961888196108370),(1159,3837377660034230853670),(1160,571992890495377446),(1161,121501739794485),(1162,53332018872373),(1163,69822679752751),(1164,454910295165706260),(1165,1148555360443678935),(1166,1026926273861558336),(1167,130857454665901),(1168,140204578291884),(1169,1071984268556165296),(1170,140204243165391),(1171,114905475416096),(1172,55531511914516),(1173,423386199232012307),(1174,468429892288561160),(1175,67103352950434537419497510),(1176,1026919676791791668),(1177,125350030385206),(1178,4686022469615054348320),(1179,97311141642272),(1180,8634116660276118233255),(1181,53332488224785),(1182,1044961022798503973),(1183,4058752127206357917734),(1184,1148546560793419936),(1185,127558718603428),(1186,99517749108884),(1187,846776245680496677),(1188,1044961022799356068),(1189,69825297104947),(1190,436895898602676292),(1191,53332153114644),(1192,53332622876704),(1193,140204243271870),(1194,56630687997974),(1195,30240126844950),(1196,8560320698775009263749),(1197,47833453846550),(1198,53332622442513),(1199,8449599696438547349637),(1200,9371909852130196578344),(1201,29140078370836),(1202,136905708339413),(1203,53332153114677),(1204,468429892288643142),(1205,16712007895),(1206,7674566190327676371077),(1207,140202833592495),(1208,16712007911),(1209,936841641964216462),(1210,7637848367305944383630),(1211,83016819294246),(1212,46733271146546),(1213,75323526479942),(1214,81919790981202),(1215,292766963879641105),(1216,53332622934081),(1217,9408852908468806017232),(1218,139648782286864),(1219,16712007905),(1220,270245118056210477),(1221,15089733919010300411908),(1222,136905708339425),(1223,972895731307806868),(1224,486445941139071012),(1225,1144039658134380649),(1226,130857454641328),(1227,4058752127208035762198),(1228,16712122597),(1229,9408893445811710894240),(1230,12148154541),(1231,106115624198304),(1232,7674638264415596716168),(1233,136905708282069),(1234,8302034751047723122833),(1235,8449599696438547857613),(1236,1148555360443572414),(1237,8596993480850920480900),(1238,106115020202144),(1239,8412580035474758303764),(1240,1026924081684324520),(1241,468430992404308006),(1242,16711999704),(1243,66497856869809222794911812),(1244,15369470139),(1245,972877037261029509),(1246,16778108989),(1247,136904834842678),(1248,128655814000800),(1249,8412525993378942713876),(1250,1013431976446255264),(1251,1013428677844271264),(1252,1013428677844263072),(1253,118757994446981),(1254,990910679573217413),(1255,126457663250575),(1256,136904701681880),(1257,869299193432563872),(1258,846776241452892228),(1259,6936791004618186072132),(1260,3837386685925653004295),(1261,468429893160902701),(1262,34564065937773841473789417406864605316),(1263,16779092156),(1264,56630687973398),(1265,106115020095636),(1266,1121524414615560360),(1267,549493036716564530),(1268,124807187701924),(1269,108308875313160),(1270,140204511650014),(1271,124806717800596),(1272,118211795779765),(1273,1071986467646464175),(1274,130303671771268),(1275,8302021240249378193558),(1276,1062963874222170272),(1277,1040457422433992870),(1278,468418346275381265),(1279,810742502202318997),(1280,1035933473250533440),(1281,544992186539229222),(1282,56631627538470),(1283,554003234286264358),(1284,129757137567867),(1285,1148546563343655089),(1286,1053966020816273580),(1287,1013428677710069908),(1288,128655814009006),(1289,9076870068535266418886),(1290,7969952822021810364549),(1291,1148553160212357220),(1292,1148546563343892652),(1293,1130533264211607716),(1294,1062975420906373284),(1295,9408947491757964509356),(1296,117110941851817),(1297,135802303979668),(1298,125352446599222),(1299,1026937271394050132),(1300,1013431976714764495),(1301,1148541614803321039),(1302,8117540287061850898564),(1303,1026919679208005684),(1304,544758000333760903042638323810),(1305,990909030103941189),(1306,99515802632276),(1307,8634103153326130790560),(1308,56826191711672146827321412),(1309,382843355748802580),(1310,140204243140798),(1311,1112514464904028328),(1312,1026941673937477800),(1313,9261373529272213880982),(1314,495452590638030889),(1315,34088551628819),(1316,81919321194564),(1317,53332421550148),(1318,69825498669088),(1319,17114521790),(1320,140202632470718),(1321,8275537585286510760625446454632470),(1322,106115690905654),(1323,121502545199136),(1324,77078171589914098054824056),(1325,45633893752854),(1326,14765490363),(1327,17114521793),(1328,108313439215748),(1329,3837386691973973729321),(1330,12953567420),(1331,9408956487411273531512),(1332,8117540287063797440645),(1333,74961370777932934717407352),(1334,981897982156210240),(1335,247725470047715335),(1336,1144034165945630846),(1337,121501739794452),(1338,572013783833829438),(1339,1044962122512498852),(1340,972895730905170070),(1341,1117010915222388856),(1342,69827176046639),(1343,123709756727450),(1344,69825296998447),(1345,8523702334),(1346,4021795574921199894572),(1347,4021795576570601553969),(1348,4021795574921199894577),(1349,32038895664264827462058000),(1350,2287643990610569142309),(1351,4021732513529488326700),(1352,140204243214558),(1353,58830852235300),(1354,110621398517228526578941998),(1355,110621398427143338818232366),(1356,3136189716049103593478),(1357,247725470584791078),(1358,468430992672219143),(1359,486445941273698340),(1360,468430992672809039),(1361,1148545463832150192),(1362,486445941273698372),(1363,468422194566078471),(1364,119687567288490562035482690),(1365,468429892825489444),(1366,262471398990104467993778077702),(1367,4021809092317285990449),(1368,8523702366),(1369,69825297104955),(1370,69825297129531),(1371,4058752127206894788649),(1372,621516629002998342505662390432),(1373,468426593351024708),(1374,468430992873545735),(1375,103908211408928),(1376,981901280825409620),(1377,972870438983204997),(1378,140203236565190),(1379,468427692124020744),(1380,468396903785209861),(1381,1026940575633997924),(1382,1031427680908943508),(1383,105011884277854),(1384,972895727079120967),(1385,16322454104337234301960198),(1386,106114750791696),(1387,1783486482179801134),(1388,1071986467646316689),(1389,1144020420103487504),(1390,58830852235332),(1391,69826370846779),(1392,698225990771489792647470661644),(1393,1002768005627685544232784904196),(1394,17114300589),(1395,17114243245),(1396,1062963872879747183),(1397,1837529677708247086),(1398,14905446628855839596585),(1399,571992890025566240),(1400,981902380337037398),(1401,53332018831392),(1402,292764215503298592),(1403,35738289135648),(1404,129757137567931),(1405,9408947491757964665004),(1406,468430992873914404),(1407,463926292258414633),(1408,8412688192243149996164),(1409,8523395679932774531204),(1410,454893802491289620),(1411,1126028562186805422),(1412,468429892758446116),(1413,65289853518002668291276808),(1414,8634058124478226407589),(1415,8634103167071704154309),(1416,70730204155725627308146742),(1417,77078097870501145153880262),(1418,122408425186410819356295234),(1419,119688342092277903713206338),(1420,572024777003687974),(1421,53332622827552),(1422,121502545084448),(1423,31435797966661147397955637),(1424,34088820334630),(1425,1004420928631717972),(1426,1121517267924459668),(1427,549493036112338997),(1428,1004420928095387712),(1429,1148546560793501877),(1430,1040455223880646871),(1431,9076798001593969074199),(1432,81920395018325),(1433,3800484172986658979881),(1434,9076798001593970114583),(1435,3837386668332997222436),(1436,118211661054084),(1437,17114505421),(1438,936844940499099788),(1439,140204511772847),(1440,6493974569610130817159),(1441,140204444549336),(1442,66801010733996155004666020),(1443,468427692862636064),(1444,140201759989950),(1445,38387232159450402621153321),(1446,14647174186978827886598),(1447,130307430326404),(1448,468430991464718404),(1449,3837386691975785865248),(1450,463906499438460975),(1451,463901001544548359),(1452,468430992672694351),(1453,1765480330611507246),(1454,144296838723723621971026709771024144056324),(1455,9408902454111483855017),(1456,1148538315999994054),(1457,2040023),(1458,1121524411594997800),(1459,727939573918184966781059522583),(1460,53332622876737),(1461,1013428677709955220),(1462,16779092188),(1463,16712122593),(1464,117661771554950),(1465,1044961021390258340),(1466,17114800353),(1467,1067410293070250052),(1468,14765490349),(1469,972877036052947077),(1470,103907406004244),(1471,14496702599),(1472,16711983320),(1473,311994441502525245713119985710),(1474,126455112474729),(1475,136902084042816),(1476,118757994430599),(1477,8560320682280187363476),(1478,8412530547011919970436),(1479,1044961022799421613),(1480,2040039),(1481,9408965512754550874334),(1482,1031427681311695017),(1483,1062977070912282788),(1484,572013784035156053),(1485,56631157776469),(1486,9076770979996407218326),(1487,91816133959767),(1488,8781713125361339580448),(1489,17114800357),(1490,869292046136180752),(1491,16711999717),(1492,4021795574921199894565),(1493,16711983324),(1494,10810269458237556883522),(1495,140204444467390),(1496,468429893161099300),(1497,129757473317052),(1498,436899747497435168),(1499,35737685082148),(1500,17114456254),(1501,16711876777),(1502,463901001544704022),(1503,1108007568621101266),(1504,140202632265903),(1505,423386199433330709),(1506,137454792745133),(1507,571992890495352854),(1508,81917643251765),(1509,999887088542466111),(1510,9408839381174497575062),(1511,123709958095064),(1512,75323526398020),(1513,127005338443912),(1514,572010484829167681),(1515,9408911461862038323398),(1516,1013430876733325493),(1517,144296838723723621971026709772673411497988),(1518,2576128490155799620174094440783916),(1519,887308094182588581),(1520,1044931332160127112),(1521,69825498636355),(1522,1013431976714305681),(1523,140203102052525),(1524,46733606690866),(1525,46733606707253),(1526,9076798003793396162695),(1527,17114341545),(1528,727940178971584252433408524294),(1529,15089819494550180372486),(1530,8449626720783950127268),(1531,17114775727),(1532,571992890830938160),(1533,92918800089233),(1534,136904768807128),(1535,67103426629303556386209934),(1536,1062977069301235887),(1537,1126028564468588718),(1538,999917878962151559),(1539,792726454291046533),(1540,136904768757975),(1541,1013430876934611104),(1542,38387195238940657437827113),(1543,15906414724),(1544,74961665921338909939384468),(1545,16712122473),(1546,57180980633668),(1547,391858251249369095),(1548,105007723020320),(1549,1013406682913554568),(1550,17114439868),(1551,123709488275637),(1552,116010624778388),(1553,1148555359436939454),(1554,140203706343614),(1555,17114652862),(1556,16711999701),(1557,14764843069),(1558,16712007893),(1559,1130524467044843668),(1560,7181320242),(1561,127558449995952),(1562,123709488275604),(1563,106114684551229),(1564,463926291520102436),(1565,123314344747336099095494722),(1566,4464575992129231691817),(1567,262473515126851682402793218114),(1568,3911173669917072728105),(1569,463926290647785513),(1570,1783494729120989230),(1571,2507382728448622974595432736467002515067518128286735581188),(1572,454892702778163205),(1573,55531511930965),(1574,127557308883089),(1575,1148553160614985900),(1576,123709554851976),(1577,74659582089929638655885460),(1578,121510263562405),(1579,13758931132),(1580,463926292795285545),(1581,1121523865933856980),(1582,468418346409598993),(1583,33539064520742),(1584,3837386668333064380454),(1585,495453140528414807),(1586,495453140528439383),(1587,544757998046166471821327204422),(1588,1144032512986611838),(1589,116560313360519),(1590,311992929976338370547801489474),(1591,76771438557433324471173196),(1592,47832447107091),(1593,468422195707240456),(1594,2475679474501383640320541506769735978951450662),(1595,14315123789751604518916),(1596,972895729160028307),(1597,77078245480481981489201327),(1598,6494042136800291520647),(1599,13429698115552707969092),(1600,123709488275652),(1601,1148555360443572417),(1602,10256777048639016419346),(1603,69826371084375),(1604,2576128491667288936085707345477676),(1605,8634089656273022886021),(1606,53332622811168),(1607,136903760986196),(1608,252559716987521837668862312452),(1609,262463237744553761983627837444),(1610,130305819713668),(1611,8412679160296561352741),(1612,792726454156722215),(1613,2028404386586195586886435954900998),(1614,140204444598494),(1615,572017632325853246),(1616,468430992874053668),(1617,136905774579814),(1618,1008926177124515936),(1619,262470492037476332790507159556),(1620,122105418783588137889505312),(1621,4058752127205888016406),(1622,1062972671590498492),(1623,454892702778335252),(1624,1044931881915957381),(1625,1013430876867526849),(1626,589330189420618157237992784041),(1627,2619734925730520383492),(1628,67103352950438941372235908),(1629,36573990994972750910038069),(1630,51682885648463),(1631,69824827506767),(1632,5172633488169976164857791270936628),(1633,105565801316527),(1634,454896551270432813),(1635,14905518706793661481010),(1636,119687567288493311217205314),(1637,1648378493358686257),(1638,2150158272886700103058918511525892),(1639,8117526774614708363397),(1640,140202497368164),(1641,609138438938087850119192182918),(1642,292763115857453076),(1643,71335183677961894102401192),(1644,117661570228361),(1645,572024229798355023),(1646,81917307691044),(1648,382836208453361669),(1650,55531042127892),(1651,1643872141999194156),(1652,463904850171043881),(1653,3837386668332997222408),(1654,17614096576439607659654618920056406020),(1655,1010191111985696372254583668802),(1656,468430991934488644),(1657,144297005627753958997277645950011090026500),(1658,33551602663459632861003820),(1659,119989097627488584571437060),(1660,103910358917182),(1661,972895731307405448),(1662,8412728702094170439780),(1663,38387232159441056772317225),(1664,17114652735),(1666,3837377666631099293704),(1667,3837377684775725506565),(1668,3837377684776531107872),(1669,572008833883758630),(1670,53330676531248),(1671,140203706343646),(1672,3837386693624247787561),(1673,1013428677844312197),(1674,3173137230899041058820),(1675,69826370871355),(1676,53330676514864),(1677,17613609726801645310645872814238875652),(1678,3505273226209220026406),(1679,83020040822866),(1680,10773132750418941878293),(1681,19647332235249081842475045),(1682,468429891953074246),(1683,2150158271677774283444292021501996),(1684,262474118076930293647676858374),(1685,14905541226988472623148),(1687,15089819496200320204806),(1688,1012661249408274960244520706054),(1689,8117540287059636330629),(1691,468430991934283783),(1692,8265132243051229216820),(1693,972894627567829125),(1694,2213848007116476194855),(1695,2398355985748178935849),(1696,212945636320753039272520499204),(1697,3615931166055800913958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140c348832d0131 0x7b415f85ab0a02 0xa1416181cf03d2 0xc0168025004e) (w 0x1ac435d86cf188e 0x123c00286e30756 0x108c21f84410792 0x94236831e804f)) (q (w 0x3a443e869f005a 0xfc4230855d015a 0x180c002802707da 0x107a013c4230882) (w 0xfa441140998d62 0xecc04c86e307da 0xf2401380070002 0x108c21f8441091e))) (q (q (w 0x1e7c0068085000a 0x1e6c42f87a4804f 0x242a142c4a70133 0x192c50e8cc30c86) (w 0x15c3c1884b0ca6 0x1cd412a86f6857f 0x5445208be505b6 0x104458842c38ffe)) (q (w 0x1904290818d082e 0x16ec5b68151143a 0x1e6402b8351094e 0xd4425382bf0586) (w 0x50c02d42c38642 0x29c161405b84aa 0x141e483ab0d0e 0x156c6958ade8587)))) (q (q (q (w 0x72c230824f15da 0x94074831f039e 0xe35d8003005a 0xc00684c70585) (w 0x108c37186c50d36 0xf24002808509aa 0x123c0138c31050a 0x108c21f8441010a)) (q (w 0x1dbc02584608007 0x1b8c358837500ce 0x1e3a074c001091a 0x129c3ba879b0fa2) (w 0x3a40018423087e 0x1104247843f0792 0x21400680271862 0xe4a78423000a))) (q (q (w 0x12e426089250fa5 0x15c3c0878d0a56 0x1ac435d81ac804f 0x94423041ad8152) (w 0xac002842310fa 0x2fd43058c4e84a3 0x277c12883b302ce 0xd44211863f15ce)) (q (w 0x1dd404c80c50f36 0xa1421e87a500ae 0x94204cc4c70846 0xd4c07486e3035a) (w 0x6b600284230056 0x6b2128c6110a95 0x6b626a84d30f3e 0x2a9c142c0c51559))))) (q (q (q (q (w 0x10f4002879f0587 0x26426a81ad0846 0xe001800d010a 0x1faa04cc4b10879) (w 0x14ac26a86e300b6 0x1e0425384c702a2 0x11041e4848f0f0e 0x2ada0d6c423087e)) (q (w 0x1e143e7841f8b96 0x320c18c86230cde 0x196c303446d8c7e 0x118415a8c3f091b) (w 0xeac34380e50506 0xd64236878d09aa 0x1e1c07481ad0eee 0x123c26380050f02))) (q (q (w 0x108c21f84410792 0x188c2f288f0835b 0x2db467e455d91ee 0x18fc327864b044a) (w 0x8945b687fe844b 0x162c2a542258c7e 0x204c202881a8b57 0x2adc348c225080b)) (q (w 0x31b234fc3ed07e2 0x1b3e34f8c6f19a2 0x54435284170a41 0x1f460728a468d4b) (w 0x73c12781f115d9 0x1c44343802d004a 0x135407486e30756 0x2d2c3e88a8303e3)))) (q (q (q (w 0x1b3e1a886cf060a 0x21a442c855d0f65 0x1a7c636455d80ae 0x1f4204dc0050136) (w 0x34bc246c283091a 0x72a411c4230dca 0x31c4343802d004a 0x242c0d088229217)) (q (w 0x108c07486e30756 0x21da411c4d5000a 0x54417a889b1572 0x30c440187b504f2) (w 0x6b4367809b1046 0xf241a884a7091e 0x14211843f0882 0x1a4c3c2409b80ae))) (q (q (w 0x278a0d6c7830f1a 0x20243dd86cf82ba 0x57417983369047 0x183c51e42f380ae) (w 0x2f9c17a83130546 0x253e02b87ff0f5e 0x9a179c2f505e5 0x291e3c687cf0c46)) (q (w 0x331a541c0490edd 0x1aac3b781a1055e 0x40c33a868300c6 0x291c23080e301ce) (w 0x30400284230922 0x1e040a880c50056 0x2a0c2304a478136 0x1ab433c80e7033e)))))) (q (q (q (q (q (w 0x1bcc52384d88d5b 0x26c01580c50d5a 0x1f4a523c423000a 0x130425c8a4707ca) (w 0x1f4e02b87810a56 0x1f445a5835303e1 0x108c3e984d3060a 0x2140018787000a)) (q (w 0x162c2b641f1801a 0xae441b81970b96 0x1f4e182836d08b6 0x11840718bd10205) (w 0x14ac5a587850fa6 0x5440f8843d094e 0x30421187810f06 0x21400680030136))) (q (q (w 0x1f4e4f0822483e3 0x80467e81671981 0x66457686c7039e 0x1aac303876f0502) (w 0x1a1c33a8683077e 0x18fc0158351000a 0x27841ba87d3018a 0x28623e9c38d0846)) (q (w 0x1f4c4008a4795ce 0x108c22d89e1080a 0x12441d48351098e 0x2374337440580ae) (w 0x2adc2b085cb0c06 0x2cfc50f47d38342 0x192467e85510c16 0x59c0be82a70402)))) (q (q (q (w 0xa041578aed0392 0xefc112860704f2 0x1a1c1a880c10fa6 0x2a433a86ab0d06) (w 0x15c31f802b000a 0x2bb4472855082fb 0x14b414082af0b8e 0x8944008607098a)) (q (w 0x5f43ff87d3077e 0xd4404284c7086e 0x2a400686830d0e 0x14211846101ce) (w 0x22c47b417d8056 0xbf4127813d18ea 0x1b41598bdb0e7a 0x6842b0876f0c06))) (q (q (w 0x2fd246ec0570182 0x2bb40e48c7502ce 0x14b43038281055e 0x237440d83bf0d22) (w 0x5f4409880902a2 0x1a1c33a86830d56 0x118407180a901ce 0xea42438491080a)) (q (w 0x21426380050846 0xac1a880c1001a 0x30c41a98c6c82fb 0x136437986ad0156) (w 0x214002842302fa 0x1c720bec02b001a 0x5c0098019148e 0x101602b84c10972))))) (q (q (q (q (w 0x1214399814d0209 0x12e42028a70890f 0x18c03684870982 0x118455b80e318e6) (w 0xf941f683f10d3e 0x10dc314835102fa 0x304263842308ae 0x21400680030136)) (q (w 0xc0c0ea417d83e2 0x68415b82b90c06 0x89425a8c6e83ab 0x136437a86ff03aa) (w 0x122425383ed08b6 0x1bcc06586ac83ab 0x1184054848909b2 0x108c002843d03aa))) (q (q (w 0x10f40ea8abb0136 0x34001842302fa 0x67c343417d810a 0xc143e887390572) (w 0x7ec2d4866083ab 0x1a4125824f1996 0x754073867d0d06 0x108c01586ad0e12)) (q (w 0xc143e884d5000a 0x48419641f19696 0x7c421e81fb824e 0x5f404d8423060a) (w 0x5f6042800d0006 0x1a4c0f8c2f30f65 0x6b4411894f19fa 0x65c0cc86c30402)))) (q (q (q (w 0x1aac303876f0502 0x1a1c33e8675077e 0xea42488375071a 0x108c35686f309b2) (w 0x1e320d6c4c7000a 0x3140d642259046 0x116c4f080c10056 0xb243bb41ad8846)) (q (w 0xea63118a908593 0x1b424382c903e2 0x181c157876f00c6 0xefc35584d90922) (w 0x1ab434386750de6 0x1f4c07180a901ce 0x115c21b81ad08c2 0xac26380050846))) (q (q (w 0x1dda0d6c0c1044a 0xbcc53641f188da 0x7c42ae84b90982 0x31cc031806d090e) (w 0xfb423087d301c6 0x10dc11281ad07ca 0x304263842308ae 0x7c629685aa835b)) (q (w 0xb263c187851096 0x7fa179c0570625 0x15c42941ff80ae 0x101602b899a8627) (w 0x2862236c0571381 0x15c454448780ae 0x136602b8a0c8923 0x23da2d5c0571421))))))) (q (q (q (q (q (q (w 0x15c50f469180ae 0x4e02b80128d3f 0x86a356c057146d 0x15c00b421b80ae) (w 0x6602b8018802f 0x2c1a379c0571165 0x15c57d46f580ae 0x1ce602b8b0e8dff)) (q (w 0x9aa2f5c0570bd5 0x15c4a0426b80ae 0x214e02b8b2a9047 0x300a454c0571415) (w 0x15c44048b380ae 0x237602b8c8a9103 0x2c32068c05701a1 0x15c65a48e580ae))) (q (q (w 0x15e02b893891ef 0x24e640186cf0f69 0x123437283530dc5 0x108c16489390c76) (w 0x134c1a880c1000a 0x18a404d81ad09aa 0x10f4253814a891b 0x108c11281ad0c7e)) (q (w 0x26c060817d0c52 0x6fc042800d0006 0x6b61e283948297 0x52c26a80050585) (w 0x5f449c8423087a 0x34001809b0182 0x1a92161c1bf010a 0x22bc290840713fa)))) (q (q (q (w 0x10f425382c30f02 0x5f400684c70846 0x1c1a161c1bf010a 0x1a1c06083c59272) (w 0xb24002802b0152 0xd44246846101ce 0xc04d84230586 0x1354269817d001a)) (q (w 0xb0e0df80850296 0x134c060817d0789 0x2764485814b09aa 0x26c16181a1000a) (w 0x6fc0018085001a 0xf143c38706878b 0x134c00680051216 0x2764042814b09aa))) (q (q (w 0x6fc00182c30342 0xa1449c8786878b 0x6844ec83c5087a 0x3040a584d50586) (w 0x214211809b02fa 0x6fc0018005001a 0x52e1408d428137 0x26c26484cd1999)) (q (w 0x5f6002802b010a 0x5f4073863b08c1 0x132400180050846 0x5f60df80850136) (w 0x20843da814f0809 0x26c267817d101a 0xef43c242c3810a 0x16ba1dec7770f1a))))) (q (q (q (q (w 0x30c41a98c3f058e 0x39405587d108c2 0x3421183bd0586 0x133c00184c7000a) (w 0x6fc042809b0992 0x132426687068587 0x276448580850136 0x6fc00181a1000a)) (q (w 0xef61b98ab6858f 0xb0c16383c58b4a 0x108c04c81bf0006 0x26c21186770136) (w 0x51c2d083aa8587 0xb1e01580050d0e 0x118417f83530b5d 0x5f407280ab0fa2))) (q (q (w 0x133c00180050846 0x6fc042809b0992 0xea440a417d8586 0xaac30343a99042) (w 0xb0457686fd065e 0x108c0be80988557 0x131c04d84cf0752 0xaac4854099810a)) (q (w 0x1b8c07486e51952 0x110428184af1876 0x108c1d48099087e 0xc2638005001a) (w 0x21426484cf099a 0x26604d82c3037e 0x10f428783930edd 0x19d425881470d56)))) (q (q (q (w 0xeaa074c0051592 0x1104257890b078a 0x31c44ec80e9087e 0x132416180990342) (w 0x108c001809b099a 0x6fc002800d010a 0x39c1ba84608007 0x26e68f81028133)) (q (w 0x1b1a074c0130e41 0x23ec001417d8606 0x22bc3f542ab8846 0xb0e1ab80028583) (w 0x32221d4c35715b9 0xa0415c816b0616 0x39c60b819f0766 0xf1669c87ae833f))) (q (q (w 0x343c783b90ee9 0x129c0018531037e 0x12c415544058556 0x140e1428440891b) (w 0x129c00185310771 0xb021dcc1bf0556 0x1484203893113fa 0x214263815d0772)) (q (w 0x12341e280030a62 0xb0600682ab094e 0xdec0e98d070539 0x14211852915fe) (w 0x15743dd429d8006 0x131c00682c10eee 0x1224202829d094e 0xa12006c0850556)))))) (q (q (q (q (q (w 0x13541558005033e 0xb0c2208085001a 0x12d400184050846 0x6438d400d8556) (w 0xfa44b4419f8026 0x12d40028c6d07da 0x123415580030912 0x5545f2429d810a)) (q (w 0x5445f2872682ab 0x1e6425a86e300b6 0x129c24684c7000a 0x21426a82ab0912) (w 0x1c7202dc00d053a 0xaae0098019002e 0xd7c1ae8ced03a9 0x13542698003000a))) (q (q (w 0xa7418287d1010a 0x1102042c05b001a 0xc14042843d03f6 0x108c006805b053a) (w 0x305a001c0030752 0x16e5f9800d84f6 0x2e2a042c0c11085 0x3a20eac1870b32)) (q (w 0xbca074c019002e 0x99619b833d04ca 0x1d6214ec1831291 0x60c1d142c1819a) (w 0xbbc44041838b32 0x2262132c89f04ca 0x1c02161c2f510a6 0xcea1d1c0130032)))) (q (q (q (w 0x22bc13243b99102 0x3044f182c0878b 0xc211814f087e 0x61438b42c197de) (w 0x3044154828901e2 0x10dc17a80850546 0xc3b9862908ae 0x1e32202c14f09fe)) (q (w 0x10fc202848d819a 0x33411244058846 0xb04202843f0182 0x2cfc34f42258846) (w 0x101618e8bc08583 0x183c151855d8d22 0xb0631f8ae70582 0x3343bb45a18f76))) (q (q (w 0x168642180c10b42 0x16822d7c31d03fd 0x1a7a112c225098e 0xaa4307817f17ee) (w 0x2ffc09e45a18546 0x16a049c0f10126 0x2a745f8405b8846 0x1b962c78a768d4b)) (q (w 0xa4c64d82030655 0x15662ac81aa8dfb 0x1c1e16e82e30d8d 0x1fae2cc85bb0aa5) (w 0x214e0628099058d 0x132426680030eb6 0x8944218423087a 0xd440ea879a9217))))) (q (q (q (q (w 0x10f4625890b10a6 0x133426488430182 0xb02429c2250846 0x131c3ef890b8182) (w 0x10f4211843f0a62 0xc7451e49398846 0x250615286910c1e 0x2f324a7c187159a)) (q (w 0x15744ef4969863a 0x1dcc3b4863f1337 0x202a4e0c4c70006 0x26a4071862313c2) (w 0x1a440a8831d12d2 0x18fc4a787ff0b42 0x40c203897a92d3 0xdcc0a880e30a42))) (q (q (w 0x2fd42c7881b13c2 0x61c56689ef0a9e 0x27044b488091026 0xd4406084c70846) (w 0x214c49c843f087a 0xc7463d48538846 0x75c3ba49398c46 0xeac02d893092d3)) (q (w 0x10fc21e800506ba 0x1324266842310a6 0x16c0eb878280b7 0x16e112885312d2) (w 0xb241aec0e713c1 0xd4421180c5058e 0x25a402d853103ae 0x10fc21e84cd0992)))) (q (q (q (w 0x16e211822510a6 0x10fc21e80cd1261 0x152a112c42310a6 0x9c425860b0b32) (w 0xd4400187590a62 0x16c2118853087a 0x108c21f80cd044a 0x89603d810c80b7)) (q (w 0x131c163c55d10b1 0x1b922aec05b094e 0xd4448e86e5830e 0x25a6258805a90a7) (w 0x1dda4bdc55d0f02 0x122463643c5878a 0xafa4e0c4b51353 0x270460a835106ae))) (q (q (w 0x13fc1e283210ef2 0x16c25380030eb2 0x7fa15fc55d12f6 0x5ea1e2c25f04d2) (w 0x20c43e3455d8d56 0xafc02d84a70846 0x15662ac86069063 0x1aac303853502f5)) (q (w 0x2c434386750df6 0xb4170811d05d2 0x33444282950882 0x20c4006827b000a) (w 0x12240018423057e 0x54440440b180b6 0x25a43ee89a8823b 0x16e058805b096a)))))))) (q (q (q (q (q (q (q (w 0x47215fc0b10f49 0x1faa08ec0b112d2 0xd443ef8535830e 0xc3b9805b182a) (w 0xb6c236405b8162 0x3345f482950f76 0x47402d878d04f6 0x304202dc0b1057e)) (q (w 0x30428580b18282 0x18a422b84371086 0x47641480e309fe 0x29b215fc5c31081) (w 0x17d237dc4f309f6 0xbc434883c50bbe 0x1704325864d07a2 0x24403048318c7e))) (q (q (w 0x12c40f34969835e 0x13454c41e780b6 0x214c500497b88ba 0x108c21e89a988ba) (w 0x276627682c09383 0x3292485c90b087d 0x20c4500c4f309f6 0x10fc06088318582)) (q (w 0x282e00184230ece 0x28361a881d51265 0x282c21f80c113b1 0x9a505c1e70846) (w 0x1f3c311842311f6 0x79c2118a0b08ba 0x20c43b3402780b6 0x1a4442c4a0b8006)))) (q (q (q (w 0x36438f807512d2 0x11741b68a0b01a6 0x108c3b3882901c6 0xb1a505c4a70006) (w 0x28662538a1189da 0x9c02d81e71416 0xdbc31d850283cf 0x1dd2281c4ad0846)) (q (w 0x140c22e41e783ce 0x20a40f380e501ce 0x16c2118005004e 0x79e1718cc4804f) (w 0x19ea505c0cd004d 0x5c1d14a1f85ca 0x67e00b819e8747 0x1433d82db10b1))) (q (q (w 0x110421f804d094e 0x16c414845d0846 0x9e01384231416 0x10f41a886e50fbd) (w 0xc3b983731036 0x9c02d842308ba 0x39c22e836f050a 0x1f7402d84231052)) (q (w 0x19ee01387a5004e 0xdcc3ef86e51035 0x108c220845d06a2 0xc013877300b6) (w 0x9c246867b8cf6 0x22140b3854e891b 0x206c3d2858f0a5a 0x11041a883730fbe))))) (q (q (q (q (w 0x19ec3c6845d091a 0x108c02d80270ee6 0x20408340278006 0x133c242882901c6) (w 0x18a422b843709fe 0x20611881aa80b7 0x1d9a246cc710fa2 0xc060805b0d9e)) (q (w 0x2784246405b804e 0x1d6c04c868701ca 0x134c37183ab0d76 0x394281448d8ebe) (w 0x20a422e804d0eb6 0x10fc1e48359091a 0x1d6465f805b0882 0xc211875f0eba))) (q (q (w 0xc2c2ac405b804e 0x123615a82b70cb6 0x1566142868719dd 0x19ee17a814f08d9) (w 0x1562250c0750941 0x26a2acc0cb018a 0x15c43d9871500f2 0x156422089af10a6)) (q (w 0x26e00284230132 0x1e3a367c5b30a81 0x134c250809b8136 0x133c3d7815109aa) (w 0x3944f04a0b804e 0xd6442986870f66 0x210c25a83ab0882 0x9c26a84d30846)))) (q (q (q (w 0x36438a80450f1e 0x19ec50580c101a6 0x1362429c00500b6 0x220c17b82ef1102) (w 0x1e0445787771103 0x16c01384cf10a6 0x6bc03a81dc90a7 0x28de0a7885a9417)) (q (w 0x12c408e4a4780b6 0x214c0a887af023b 0x32fc04d4a77948e 0x108c4e084ad0942) (w 0x214c5238a77004e 0x26a4220409b80b6 0x291c04d80c10846 0x22ba04dc85300b6))) (q (q (w 0x26ac0f149a9823a 0x16642f849ab83ba 0x1e024e0c7831096 0x220404d8853023a) (w 0x214c04d87771352 0x8cc0d5405b80b6 0x6ac466875a8137 0x1af423089e106ea)) (q (w 0x2f1c3ad411d8452 0x12d4421485384f2 0x1a4408e83ab0ab2 0x11841ba88530546) (w 0x1354269875f0846 0x1d6a08ec003004e 0xd4c1ac83ab038a 0x116c08180630732)))))) (q (q (q (q (q (w 0x134c3af811d01c6 0x133c3b3815109aa 0x26a08ec003004e 0xc1441b82b90ab6) (w 0x11421184610eb6 0x26c698875a8137 0x11437183ab0d76 0x210c2208701096a)) (q (w 0x47406080d301b2 0x1354269875f0846 0x2baa04dc003004e 0x13c08ec1ab0d7a) (w 0x20dc15c855b0466 0xc1426a842308c2 0xe620e2c003004e 0x1aee1ac84410042))) (q (q (w 0x16a429c3591999 0x8cc08e409b8136 0x199468583ef0ab6 0x11740268003060a) (w 0x233601388290846 0x16c001809b0eb6 0x26a610183308137 0xdd423080470731)) (q (w 0x1354211843b050a 0x26a523c005004e 0x108c523843d141a 0x40c68f879c941b) (w 0x1c6c2a780790b1e 0x12840c3857113de 0x108c3cc893302a2 0x108c506844106a2)))) (q (q (q (w 0x283604d8027099e 0x291e348823903b9 0x29de0d9858f03c1 0x11041a885351265) (w 0x283429ac4230182 0x15642204a0d8136 0xc143e8842310a6 0x714073805b004e)) (q (w 0x13540028a0d038b 0x2836013805b09a6 0x2f0a541c2350ba5 0x1e438d4a99941a) (w 0x29c0a881030942 0xd0c3cc80e310fa 0x2c4286487d809a 0xd641c5887d09fe))) (q (q (w 0x115c21b8a990882 0x38c211845d0c52 0x14d404d8a0d1052 0xefc3a0409b8136) (w 0x2834466809a8163 0x14d63ba809b80b6 0x233426984d50389 0x16c04d87790a6a)) (q (w 0x108c3e3405b804e 0x22043c7409b80b6 0x14d60a88880838b 0xe6a3a0c4110a41) (w 0x4a40238143081e 0x18ec088820d08c2 0x9fc13e817b10a6 0x108c1728be90532))))) (q (q (q (q (w 0x10ec267805b0006 0x1b4435386c50dde 0x134c1e483ab0d66 0xd641a0802709aa) (w 0x334421412986ae 0x26e094809a841b 0x832094c1510389 0x16c3cc81290136)) (q (w 0xc3ad8027099e 0x31c0678cb68137 0x14414844108ba 0x71604d805b0846) (w 0x11740268341143d 0x16ec128420d8846 0x20a21e4cb6d0b32 0x4a402d809b041a))) (q (q (w 0x12c43cc4129838a 0x25ec41441298252 0x4a4211843f0136 0x26e001875b00b6) (w 0x181c1df8cbb1989 0x196c18486bf079a 0xad435a86bd0462 0x116c1b9848d056e)) (q (w 0x1354002827b0846 0x214c0d683aa8253 0x118435d80e50d0e 0x108c00680030252) (w 0x134c02d809b000a 0x2c2094c02709aa 0xd641ab88530d0e 0x108c00685028163)))) (q (q (q (w 0x20a4072885d000a 0x4a6094809b00b6 0x9c26984d510a5 0x31c002800d087a) (w 0x26c2118129087e 0x201442e41ad80b6 0x4a421e843f035a 0x14211800d04f6)) (q (w 0x3604d805b004e 0x2032013c26b0671 0x318c40a83570dca 0x343b685a70b4a) (w 0x21b202dc3510006 0x2b74220880d0182 0x16a4303827900b6 0x108c001876d0b4e))) (q (q (w 0x1e7a001c00d0f0e 0x108c2d4860704f6 0xe00680030b4e 0x2eea006c8271031) (w 0x26e3c5805b8906 0x210a094c29f148d 0x33640f141ad894e 0x83647e8780838b)) (q (w 0x312a1dfc59512e1 0x3c43ed43cd894e 0x176c2b5443b81da 0x140e0a4893a891b) (w 0x22aa32dc41d0a49 0x138404587bf0d22 0x2f9420e897309d6 0x1af627587be8d77))))))) (q (q (q (q (q (q (w 0x1bbe5e989551031 0x176c47b8b710bed 0xa940ed89551032 0x1d43ed828901a6) (w 0xbc412f86ef00f2 0x1d02377c4570d22 0x17043df874189d6 0x1bbc32786530c82)) (q (w 0x129c377c15105f2 0x1aea3e3c003100e 0x31f43ed46bb82a2 0x40c06980d9053e) (w 0x25e08a8096900b 0xa943df81db1865 0x1f6c14480d3012e 0x97c402807900ea))) (q (q (w 0x1efa04bc1510d22 0x193c32986410b82 0x1aec0a88741012e 0x129c3e380e3012f) (w 0x17d20edc003100e 0x192412f86bb8bc2 0x24c3ed47c78d22 0x312a402c0d301b2)) (q (w 0x131c48541db83b6 0x108c28584cf104a 0x217600181470962 0x76a436c4f30f7d) (w 0x1d3441241db90ba 0x28dc3dc474d8586 0x1f6a0edc00303b6 0x2176250810300f2)))) (q (q (q (w 0x2db243ec59903c9 0x61c25382a50c2a 0x25a440c0031022 0x129c44080d90876) (w 0x16642a6443b8006 0x61c4f788818b76 0x10ec4be8811119b 0x209221dc0030846)) (q (w 0x142c26384cf129e 0x2143a687b9028e 0x204421d88070962 0x25d41c240858006) (w 0x6bc04889690252 0x8e409e40918d22 0x144440287be8253 0x185432784b90982))) (q (q (w 0x29dc42880910542 0x217406c87db00ea 0x2460c3857102a2 0x233221dc94903fd) (w 0x201c258842312fa 0xc22b80e30122 0xc0ed8811010a 0x2e544f4843a810b)) (q (w 0x7840f282370d22 0x76e4a082a88123 0x21420f0c0ed0e35 0x2f8221dc07501e2) (w 0x18743a5474d8b3a 0x23363a7854c90bb 0x23f6152860f0e95 0x18cc080874d0d21))))) (q (q (q (q (w 0x23f43a581f70b3a 0x7de3a580848203 0x1d3633085cb0ad5 0x16c47ecbd51001) (w 0x59c6508ca30f66 0x288c17a80850c3e 0x406042810103ee 0x40608080c1102d)) (q (w 0x16c0fbc8df0ffd 0x1874409890b8846 0x1d2c30f880b06e6 0x242080c0850202) (w 0xd3c47f4091830e 0x15c4048807900ea 0x40447fc59b030e 0x1d3a042c085086e))) (q (q (w 0x4062a7854d0082 0xaa4143817f03fd 0x21404d454f8546 0xefc3c2409b8006) (w 0xc3c584cf1736 0x26e042809b0f02 0x1e2c04d885d0f19 0x10f2042c0850006)) (q (w 0x182c440409b8aca 0x1d3e0c483688acb 0xde61bc84d508b9 0x1f1a42ec05b0f31) (w 0xf3437747c78822 0x1e403a834e8ddf 0x15c42cc80911102 0x178c6874091830e)))) (q (q (q (w 0x252629688809283 0x17da436c4fb10d9 0x8f4337494f84be 0x1a441e285df03c6) (w 0x13122d0c5a105e2 0x25d61ee8969892e 0xbd444180ff1445 0x25ee5dd874b170e)) (q (w 0x190c0ff80570919 0x13040744a0d8c22 0x17241894a1f8972 0x14f2523c64d066e) (w 0xa3e3038441051e 0x15b253bc27b178d 0xdd4653456d8b96 0x78607881e09533))) (q (q (w 0x2ab607880ed0e2d 0x209a55cc197056d 0x105c3df4abb899e 0x147c0b184e115bf) (w 0x104466c4aeb8a4a 0x2c1e429844095f7 0x42a586c59b0c59 0xd5c241815d17a2)) (q (w 0x25564aa80e306e6 0x18ca587c9870ffd 0x12c46254b118b36 0x2dc60d38c929657) (w 0x7fa2b6c36d0ad9 0x212133c26704ba 0x13043df4b8b819a 0x14d43dc4b958972)))))) (q (q (q (q (q (w 0x2f0e20383949783 0x324a5e3c0cd19c9 0x7fa5e6c2ff0606 0xbfc0be4bdb8b86) (w 0xbbc18983b882fb 0xee60a7888305ee 0x2145f580030f45 0x2db4308888097c3)) (q (w 0x201c5f08bc097cb 0x259c0424bc18006 0x105c4724bc19782 0x1f0c1e486410822) (w 0x1c525f0cb6d17ca 0x20025f3c0ed01e2 0x2fc61df86330906 0x1e725ffc4830a45))) (q (q (w 0x2c1a601c3bf1736 0x29dc07380e5000a 0x21421184d509a6 0x16745f84b079716) (w 0x2f0442e8b071736 0x2f042678c0290bb 0x15945864b0790ba 0x22140b383bf1016)) (q (w 0x21458388171732 0x159642e8bc11716 0x14a414786350135 0xa3e211809b86ae) (w 0x217627984fb033d 0x2002583cb6f1011 0x328c5838b75077e 0x2e2e02d8808960f)))) (q (q (q (w 0x18745ba8b0d0ffd 0x2c1e5838b8b051e 0x2c1a5c5cca30e95 0x2145e08565122a) (w 0xee43dd45658846 0x300e586861d160f 0x300c14783b90f61 0x1eca601c0851732)) (q (w 0xefc6018c178772 0xee402d87ae9807 0x5b43334c039806 0x40c12486a88ccf) (w 0x261c4aa8b648d53 0x1bb422e49558ece 0xcdc11c821a8ddb 0xb6c253821b867a))) (q (q (w 0x25525b2c295087e 0x108c1b98b990dda 0x2e9c3ff49559806 0x5745b24ba79002) (w 0x33945d3827b0846 0x2e444004b658846 0x2d960668b64974f 0x1104254863b08b9)) (q (w 0x108c26780e5087e 0x10f2254c4cf1052 0x108c65e8c3b0162 0x2fcc06384cf04f6) (w 0x12a4414800501ce 0x25540028b65099e 0x18ee1b986ec8163 0x1ec43d7858d1319))))) (q (q (q (q (w 0x187c2118ce50952 0x1d7431d80cd0f66 0x1460184230162 0x12a64b8879c8163) (w 0x202a31dc40d13f9 0x205c376c5910b2e 0x12a605880cd0952 0x26fc4c349559732)) (q (w 0x25543ad87991a22 0x2c60588c030952 0x12a6294816f0a75 0x2e4a4aac9991025) (w 0x307442c84c5092e 0x17aa4b8c63f10ea 0x34444aa45eb85e6 0x18b43b985911036))) (q (q (w 0x2dbc4b8862c92ab 0x17ae17b85ea92e3 0x25544b8c43712e2 0x2df452349559806) (w 0x344413d8813029e 0x187465187730f4a 0x300c06689550c12 0x13ec47849558162)) (q (w 0x28f24c6c61d0bba 0x291e31f866b0802 0x18740668999135d 0x108c05889550f76) (w 0x25561ab89d68163 0x26be2c886ed0f0a 0x1ab2106c3730419 0x26bc10689d7829e)))) (q (q (q (w 0x1a824d7cb6f0c5a 0x151615482a30a8a 0x204a350c999135d 0x1a843c689550a8a) (w 0x16443c245458c5a 0xbd4350c78d041a 0x15163168b6f0a8a 0x14fa4d7cc4b0f05)) (q (w 0x14c4425453f81c6 0x193432784a7135e 0x2d962a286091446 0x108c106853f13c1) (w 0x14c44258cd6841b 0x8343c2453f8b2e 0x187c5b282f50f1a 0x2674189420d8a8a))) (q (q (w 0x1a822a2c845066e 0x3fc31689990d5a 0x26ba07fc62f16de 0x193c25389df147e) (w 0x270a316c0ff0c12 0x18b417b82f50a7e 0x83406080ff0c16 0x25c207fc0b11806)) (q (w 0x1dda07fc0ff0c3a 0x2c407f820d970e 0x3fe1a088528163 0x1baa1a0c9630f25) (w 0x203229fc2991856 0x108c066899919ca 0xd5c524462d8162 0x108c4cc880d12aa))))))))) (q (q (q (q (q (q (q (q (w 0x1ed4316878705ea 0x25f4151462d8162 0x226c25382f50c1e 0x169c3cf8b270f0e) (w 0x18b430484230b52 0xbca058c0b10f6a 0x304c058462d8b86 0x87e10f80a08d43)) (q (w 0x187c2c383b90ed5 0x211617b81948dd7 0x1a8405885790dd5 0x10dc62d880a8dd7) (w 0x214e30f860b0aea 0x25562ba8c5b0ed1 0x316c4bd89670f05 0x10dc429858112aa))) (q (q (w 0x1a8430580b10aea 0x316c58748538dd6 0x15d421b86eb10a6 0x1bae350860b0162) (w 0x316a429c21d031d 0x10dc2bc87b10aea 0x187c3d9860b0162 0x315a058c6a10dd6)) (q (w 0x10c5ef836905ee 0x16ec2c5854b0a9a 0x275c3c546a18a5a 0x2c40018bc112ce) (w 0x2f1c3c546eb8a62 0x1bac403815d0d5a 0xc5e084230a62 0x26e40ff46eb8162)))) (q (q (q (w 0xcdc19e8239133a 0xa34350495585ea 0x53c4aa4971886e 0x2f044b8878b12ab) (w 0xc40c86eb1022 0x18b42f846eb8162 0x18b645485d7184e 0x1dc42c386a11021)) (q (w 0x2c421b828d0772 0x25c605888190dd6 0x2c44b8867b0f15 0x63462b836892e3) (w 0x25f617b831292f7 0x26763b385850ffd 0x30924e1c14f0679 0x17942b54a3f8bca))) (q (q (w 0x25260c389488bcb 0x25ea4bac97510e9 0x1a842a6854b05ea 0x2e143b4852d0b76) (w 0x16242c183b90aea 0xfcc0e2497b886e 0x16ac2ed85f711ee 0xbbc17b805704e2)) (q (w 0x25c44bd86ea838b 0x25c606688d28dd7 0x277c25386111219 0x201a486c5bb111e) (w 0x11b4211815d122a 0x29262c08d1092f7 0x29024bdc0b112f5 0xf360df8531079a))))) (q (q (q (q (w 0xf361e689551021 0x15e44aac0911021 0x1e2c1e68771010a 0xf3605886eb12f6) (w 0x16ac0a78313133d 0xf361e6897b85ee 0x1bac1e6857d0005 0xbdc1798a3e879b)) (q (w 0x14dc45b42f38b56 0x129c1d24537910a 0x17c42ed85aa8dd7 0x23ec25389b6933f) (w 0x26e41354a3f86ae 0x19042ec8a6c961f 0x85462b89df0be2 0x153466b854b043a))) (q (q (w 0x1ec43d985bb0a5a 0x15d40df85850afe 0xf3c1eb87c2964f 0x22042a5818906d2) (w 0x1ec43d985bb0a5a 0x1d742ba85830afa 0x2c43dc8003164e 0x17925b2c3cd086e)) (q (w 0x179631181ff00ae 0xa5bec6fb13d9 0xf343dc8b878b06 0x15f43d94b938162) (w 0x61c2a6852d1733 0x1ec42dd85890eba 0x1ee400185751726 0x2c65b280b1079a)))) (q (q (q (w 0x7fa1e6c5890005 0x17645384b658bb6 0xc6c0ff4b938bae 0x170c10b85f097bf) (w 0x268613189a097e7 0x12a2601c2370be1 0x15ec54f44a98af6 0x304e1828ce8953f)) (q (w 0x153211fc23f1805 0x182c4ef8cd7043a 0x26642cb85bb0c12 0x30960cb856c9807) (w 0x17c22d7c31b0b5d 0x12c44d74c2b96ee 0x33a45d349af92ce 0x108c5e34ba7860a))) (q (q (w 0x285e30e8a16978f 0x204c1828ce90dd9 0x30c605887ff142e 0x30c45fe8ce91015) (w 0x285c40983050906 0x2c45e3879b0ffe 0x22d429c4a17935e 0x120c5fe48b5894e)) (q (w 0x31643c245918b22 0x1e0c3c087750b22 0x26be60189af142e 0x26a50bc579051d) (w 0x1d9c2c8876b0af2 0x26e3ac842312ce 0x26bc04d8c030ed1 0x108c489888e8137)))))) (q (q (q (q (q (w 0x2e5a2c8cbc71022 0xd4451d49138b16 0x190c17d821d143a 0x2c419081ad16da) (w 0xb6c5e388110b76 0x6b63c580cd0b22 0x8a4449409b8136 0x184466b459187ca)) (q (w 0x199c14949678c96 0x28ee27982aa935f 0xbea5cbc27d1125 0x8742a84bc7859a) (w 0x30c603381cc97fb 0x10ca01ec03d14c1 0x188423b443389de 0x29862388d1288ef))) (q (q (w 0x33ea481c57b1205 0xd144794c3f88ea 0x1bce27c86f291e7 0x33aa547c209151d) (w 0x16140e44c478afe 0x2cb62738b2c989f 0x316a049c0150125 0x6946304c5b8b2e)) (q (w 0x20161db880498c3 0x18cc2a189cd06d5 0x11f4306844d07b2 0x268c30484bf0c96) (w 0x268e2bc8c648a87 0x24a596c4791659 0x1f7c2204093876e 0x182c62d4c658846)))) (q (q (q (w 0x10dc63289999332 0x319618d86f498b7 0x2cfc34889b10de9 0x31b630e8ba30c7e) (w 0x31be31f831d18c9 0x316e04d8c6d18b5 0x7da639c2550399 0x23f41b98ce50846)) (q (w 0x10dc4cc80b10846 0x205c4df48fd9722 0x31d647e84830c66 0x1c345bf8c730e69) (w 0x41c4dd806301a6 0x1184071815110a2 0x205c37681a106e6 0x120c30786330aea))) (q (q (w 0x23f4058842316de 0x1bb621b899918ea 0x1bb44cc88170ed1 0x1bb621b809b18b6) (w 0x193c329864317b5 0x23f60c388808e6b 0x204a5edc80d0ac9 0x205c21b87531332)) (q (w 0x15d42cd8bda98b7 0x1bb4058881718b6 0x2f6e5c887848b37 0x10dc5c889991015) (w 0x10dc4cc890a98b7 0x166c40b8c5b06e6 0x15e45c5459b8dda 0x204c05888210aca))))) (q (q (q (q (w 0x242e17e8ce88ddb 0x1e2a35ec4e10d79 0x26c5e087a30a6e 0x184432845378b36) (w 0x210c2dd8881094e 0xa5414b82db02ce 0x14dc2cd881104f6 0x166c3d1809b0f16)) (q (w 0xd4412886508a6f 0x2f544124251894e 0x166c40380b10b36 0x2e2e2cd87a29087) (w 0x2c44128bd5100d 0x17bc2ed869098b7 0x6341b4841718ae 0x162c29689130a96))) (q (q (w 0x27f439d4c738b76 0x153a63ac407083a 0x1f1c2ec8805129e 0x12e435e87bf0822) (w 0x20640a880970982 0x12b407f409781c6 0x11840728441087e 0x20641b9835d06f2)) (q (w 0x10dc40b881118e6 0x2e2c29b881d0846 0x12b62cd8843104a 0x201619781250655) (w 0x20442bc80970ddd 0x25e5e085750122 0x18fc4078c65184d 0x12b4211800d0ddf)))) (q (q (q (w 0x2042006c59b0a6e 0x3426388171336 0x166c29b84ad0c7e 0x12b60a38130801b) (w 0x10dc4cc8b2b1025 0x166e5ea80b08a6f 0xde414245378a6e 0x1ffc625835d050b)) (q (w 0x10dc5c889991002 0x1e6440180050846 0x316c00685371012 0x205e17889b08a6f) (w 0x187431f8bf70de9 0x31b404d4843902e 0x2cac408494f8a6e 0x8f4349499b929e))) (q (q (w 0x131c4d949b1984e 0x6842c0831d0cde 0x1a442ef89b11032 0x26c631f89df0f46) (w 0x266a595c0770209 0x26c4a787711362 0x210c403494f8a6e 0x2e8c29b809b129e)) (q (w 0x14de29b894f100e 0x210e2418c530c5d 0x210a4a7c423147d 0x26c29b800d0182) (w 0x312a421c4371332 0x3343c2499b9432 0x20444cd85369363 0x253a4cdc09b1086))))))) (q (q (q (q (q (q (w 0x26c40887710b0e 0x253e421800d0182 0x20a42fa80e30251 0x144428b8649012a) (w 0x176c29b8151172a 0x210c04d894f0d22 0x144663a85208253 0x1cec1b6806d0731)) (q (w 0x184413182370ae6 0x170432585f50c12 0x1dc429b86bd0a2a 0x4a428885db1086) (w 0x20441ab87710b0e 0x253c348853702a2 0x1562094c8430136 0x4a426a851189a6))) (q (q (w 0x2644cd8825103a 0x1f6400684230f46 0xa1462541299086 0x1e8c04c81291032) (w 0x20943ec881d0846 0x210c408800d1336 0x2e5435e89c48133 0x4a60a88aeb0982)) (q (w 0x26642185370132 0x209a142c15d0d59 0x1e8c1bc835d0a22 0x31cc40c89d9104a) (w 0x30421184370136 0x2643ec881d001a 0x1bb204cc8430a6e 0x203204dc4371332)))) (q (q (q (w 0x15d42b28815051e 0x26c30e8753161a 0x26e04c80b1077e 0xdcc50b899903ed) (w 0xefc4d88423086e 0x26e04d8099001a 0x26645ed85790f05 0x26421b809b010a)) (q (w 0x21204dc09900b6 0x2f545f887ff0af2 0x1bb421b88ff051a 0x26c21b875311fe) (w 0x2642ce80b10132 0x268c4064085930e 0x15d42b285a5102a 0x2c447f83bf010a))) (q (q (w 0x21604c809b086e 0x3204dc6910a9d 0x312c4aa400d819a 0x264006878b0962) (w 0x6b2006c085100e 0x25c00641ad810a 0x3604281ad0132 0x108c45b8251087d)) (q (w 0x21600680030aea 0x25e3b3857f1001 0x2662c485830ed1 0x6b63b9857f1035) (w 0x237c6858c250cc9 0xf3c1b441f7899e 0x22dc49e829884a3 0xc2ba80cd05ca))))) (q (q (q (q (w 0xd7618281f6851f 0xde600680990005 0x8fc5b686090919 0x243421e8691094e) (w 0x16ec296854b06a2 0xefe2c48766847f 0x14b4489821d19ad 0x16ec2ba8b850a23)) (q (w 0x14dc11f8b848a6f 0x15d42118379121a 0xa11fc00d0006 0x17142f243799326) (w 0xc6c5eb84f3078a 0x18fc61385d713da 0xc2ba83790a6f 0x1f522a7c23f001a))) (q (q (w 0xc6c1e281ff0b86 0x341bc8c2717ee 0x153e2a7860b047e 0x156640985771035) (w 0x202a2b2cb870019 0x153c2b285738afa 0x200235ec00d0006 0xd743c046ed90f6)) (q (w 0xd743cd48298eea 0x15d42118b870ffe 0x3405886bd0006 0x1e0c5f5879a8d7b) (w 0x2c22b2c0b10aca 0xa3e006852d051e 0x14dc14788290f19 0x8fc29680b10846)))) (q (q (q (w 0x3400185750aca 0x1a4c0e887d4851f 0xda20e8c5bb1226 0x6241478be10982) (w 0x10dc29689130a96 0x2c419080030aea 0x15942dd823f001a 0x92449385f8851f)) (q (w 0x59c3f545378662 0x110416d83510532 0x16ec11f8423010a 0x1f562be8784810b) (w 0x1e723f5c57d1361 0x1fac04248298afa 0xa3c2b2800d0006 0x34001828f0faa))) (q (q (w 0x1cdc03d85a0810b 0x143c2838149098e 0x97c2ef85f7080e 0x12c421f80c10136) (w 0x108c2a785590dda 0x3405880030aea 0x1ffa058c085047e 0x166c376428f8b06)) (q (w 0x1af4058800d0006 0x2c6042823f0122 0x153e3488a5d03fd 0x17da2acc5830ae5) (w 0x176c5e988f715f6 0x153c2b2c1f904be 0x108c22b8a7305f2 0x8fc04280b10aea)))))) (q (q (q (q (q (w 0x1592211c00d0006 0x108c060809b03e6 0xc2ba84570ab2 0x2c4042823f001a) (w 0x64009834e801b 0x277c3e38423802e 0x220425c84c10c22 0x2c4006818717ca)) (q (w 0x14fa006c23f010a 0x5dc3bd408582de 0x223a058c7f90532 0x8fe2c585bb0a22) (w 0x14fe25d84c30745 0x1ec222ac03f08a9 0x92c577456585ca 0x166e046813c8ae7))) (q (q (w 0x168625c84c11581 0x23409e83f50145 0x171c1b185508d7b 0x32c411081948b8f) (w 0x130c3df422183be 0x8e40ff46ed8976 0x14b40c489588473 0x1cde30888b28313)) (q (w 0x1b1a058c7070161 0x1252383c2df05ce 0x1f1e26984290c6e 0x1fae17082e90d8d) (w 0x5dc624835b1149 0x210e13e82948ff3 0xa6243dc319148d 0x9aa440c2e31352)))) (q (q (q (w 0x164c1ae48a585de 0xd7618284cf062e 0x7de267831703ed 0x39c15b804f08c5) (w 0x29dc5b38910809f 0x184431a874c916f 0x9540e7474d8c12 0x5c00c834891ef)) (q (w 0x114a47fc36706c6 0x4c39c8019069a 0xd5454c4739802e 0x1172486c39d0736) (w 0x2b5a1a1c343068a 0x118c43987d707de 0x117c11a83168faf 0x57a3ebc7d710e6))) (q (q (w 0x26d2439c16f02d2 0x10bc47f493d88fa 0x1413d8872929f 0x255626180e890e7) (w 0x2cfc45984f309f6 0x188c31f8c2713da 0x255625d895492b3 0x22da4c3c2d105f5)) (q (w 0x1f5a45bc6c30d6e 0x14269842904b2 0x245c0e081aa84b3 0x1ad417280690526) (w 0xc1413d80050cf2 0x10ac495499b9222 0x14345268aa89257 0x181414949a9991a))))) (q (q (q (q (w 0x65c2b688de9363 0x133c46c83170cca 0x47c0dc456d860a 0xc2c0cc8900936b) (w 0x19f44da89a893b3 0x9ec26787d701ce 0x27a3ebc0c30192 0x18d40b2409f810e)) (q (w 0x1faa0b2c6631296 0x8c4364494b8d06 0x31c43e8892b14a6 0x2c14333842b01ca) (w 0x2214469820b04f6 0x285e0738a6e936b 0x67a4dac27b136a 0xd2431e4a19882e))) (q (q (w 0x5c0098019069a 0x14940b183b1082e 0x54451fc47f097e 0x5bc4c881b894a7) (w 0x2db432587ff0b66 0x1d840608a3294bb 0xecc6534a6f810a 0xac1aa8259197e)) (q (w 0x1d8414c860504fe 0x1624002816f0372 0xa4c014899a84b3 0xb944cdc27b11a6) (w 0xc1453b87d101ce 0x2a663cc855514e7 0x2aa606180c90d05 0x200c17087eb136a)))) (q (q (q (w 0x26d64ec827b142e 0x1ffc56bc5bb1225 0x26d414981b902ce 0x2a643d783b90ece) (w 0x2024002879904f6 0x294c3c049b594a6 0xdac31e49b5936a 0x155453987948c7b)) (q (w 0x344da87ef0efa 0x2a6655487ea94e7 0x244c3f24aa98fd2 0x2c14575c167109a) (w 0x2bac1494aef910a 0x285c5778aa90372 0x1d8c3ca827b13b2 0x1453987ab0a6a))) (q (q (w 0x26d43be87ef0fc6 0x9ec0dc4a73801a 0xcf411e85aa9553 0xb940dc4aeb8676) (w 0x27964f2863295df 0x299a57dc0c91891 0xbce31182f310f6 0x21ee25d842f0899)) (q (w 0x299e55b873f1365 0x2cec31f886d13d9 0x2e1e13d8bbc961b 0x13cc42c88950cdd) (w 0x2cec1d1853f112b 0x2b2a5c5c3191772 0x18fc42c89df0976 0xdcc5334bc19676)))))))) (q (q (q (q (q (q (w 0x299e18c857f0342 0x299c15584bb1129 0x2ee459d83b91716 0x45c17d48958632) (w 0x12ec25282bf0c9e 0x2ee43368a6d0c1a 0x45e31f8b3b0df6 0xd44533c40719e1)) (q (w 0x30422882170bea 0x2fcc16d857511a6 0x170c2ee88751066 0xc6c25d81ff14da) (w 0x1bec20281171166 0x18fc14688950f66 0x5bc2d148959676 0x16ac42e840497ab))) (q (q (w 0x216425d819e97b7 0xc645dc8b3b17b6 0x225644a878f112a 0x27b40978b3b0df5) (w 0x14425f0c8950c7e 0x2432288c5bb0b16 0x14241ad836f0956 0x1b4206863b0736)) (q (w 0x6e440845098b0e 0x1dc43d1827b0a22 0x243614682db0772 0xfd41f9809319a5) (w 0x19342fa86090c22 0xce418983150b86 0x8825f2c5d9029e 0x164c02b85f10b76)))) (q (q (q (w 0x1cf420a85f497e3 0x280c5878812984b 0xadc17e845b0672 0x1e9413d81a119d2) (w 0x116e3b9881b029e 0x131c27982770555 0x2ee42d58bdb080a 0x2a7c1554bdb8632)) (q (w 0x2f0425d85b302de 0x2e145ed885910ea 0x2e2c18c8bb91676 0x9da629c3b917b7) (w 0x13cc2024c5b8b02 0xbdc17780e903fe 0x31b618c8bb905ea 0xb0c5c58c590e35))) (q (q (w 0xaac07480190026 0x21645e084bb002e 0x2cec0978bb918da 0x31643b942c38632) (w 0x22663c682f51132 0x26ca5e0c17f0541 0x280c68e81a10afa 0x18545e087730342)) (q (w 0xc4c18883150dea 0x1e3417a889905fa 0x1cf42068c5c8623 0x2d142a8415382a6) (w 0xc4c501c18b1133 0x185447e877302a6 0x223c4ef83730c22 0x15f418888130b76))))) (q (q (q (q (w 0x275a0a9c78d05ea 0x130c5c943118a62 0x223c58785f10976 0xc4440985bb0b16) (w 0x28dc17a81531036 0x2ee20a9c2c30f1a 0x1bd453683118636 0x1bb418881fe91fb)) (q (w 0x2b9c43682c7080a 0x3744f14a379676 0xb3c30d49e3829e 0x170c10b85f4859f) (w 0x2f06172878e968b 0x5c0ff834d059d 0x13cc29780190026 0x18fc5d78c271772))) (q (q (w 0x193c459861d17ee 0x2cec31f885f057e 0x43a167c61d17ee 0x9e40dc8acb0b2e) (w 0xd241a782e50c36 0x4c00b83a3069a 0x18fc5dc81170032 0xb3c25d8b3b0c3a)) (q (w 0xa2e18d828a821f 0xa2c087859d12c9 0xd3c30e834d0c36 0x6431f8013002e) (w 0x2cec16784bb131a 0x18fc18e88b2821f 0x9ac189833a8517 0x53c2f682f705de)))) (q (q (q (w 0x120422586330c12 0x12a44de81b8859f 0x2114326431d84f6 0x88611081df1962) (w 0x16ec5d584470a95 0x14be2408bba8953 0x2db41e4864111fd 0xadc30289e08793)) (q (w 0x12044f245ed8342 0x1ffc5ea8800908b 0x26f63c088070ece 0x29724f2c15d147d) (w 0x1cb252eca6f0c26 0x184c2d9845306a2 0x297416d864f0ca6 0x2a6252ec0850182))) (q (q (w 0x9ec4ec8885142e 0x2ebe485880094df 0x25ee4bd8b0f1385 0xe9622980c10749) (w 0x27fe2a889ff08a5 0xbbc2d5826b0d75 0x137e26f89ec85df 0x200235dc15b147d)) (q (w 0x1ffc3cc8c590dde 0x13ec2024bd58ece 0x17d420a873297ef 0x26da62ec24904aa) (w 0x226c30982f51466 0x4a623f8128936f 0x209a39ac5ab0e69 0x10bc5184a338852)))))) (q (q (q (q (q (w 0x2ee44008ca50a52 0x2cec3a3828b184e 0x1e6414788410b66 0xa3e3d787ff0f02) (w 0xa3c418c0dd1061 0x1c242ea89a2851f 0x20040d381a50cf2 0x13ec17e89ed1202)) (q (w 0x234c06480c31772 0x20241f2863f0f8a 0x1ebc3c0879905ca 0xa3c25d8ca51062) (w 0xa3e4048b3b0ffe 0x20c625d84c31949 0x30040ff4a318792 0x1844321829d078a))) (q (q (w 0x16aa636c5990b76 0x18f2600c2711802 0xf2231ec4bf139a 0x2e408c4c7598da) (w 0x114a05cc13d0276 0x184c31e413b8c1a 0x18f65d9864f0b82 0x168c1aa89db1509)) (q (w 0x160c0b789030372 0x13a44a045a38a52 0x276e2e185f49283 0x16841e281ff0822) (w 0x1014337828b0636 0x105c560431b89da 0x31ee17c854e878b 0x9c43a586090441)))) (q (q (q (w 0x31cc35042218b3a 0x23d60d088f48d43 0x31ce32985c11581 0x31125edc12f17b5) (w 0x281441382331542 0x2ac015867d1346 0xb6c0dc82990c0a 0x240c29d85b310ea)) (q (w 0x1a54294816f06f6 0x2f543c040ab8caa 0x2f565ed82c29543 0x2c9c3da88f50f1d) (w 0x2c9e3ae87b1051a 0x18fc5938b7d0f65 0x254a593cbd51676 0x14e414583510276))) (q (q (w 0x2d2209dc5b30c92 0x21042f7853f178e 0x2fcc46980c10276 0x2f7a5a4c28d05b6) (w 0x14fc5becbb917ee 0x2d2443a864f0b86 0x14a418e89a30b96 0x2d262aa8b850c7e)) (q (w 0x2adc4d982fd0e7d 0x1da41b981a119d2 0x18a42cf8bd51692 0x1d6a39fc555170a) (w 0x2ae2aa8b850156 0x13ec5a4c4f31595 0x1cfc055879a97b7 0x1cfe577876a8157))))) (q (q (q (q (w 0x13ec2798aef0745 0x2cec31f873f13da 0x202c5ed89ec97bf 0x2cec31f827b17be) (w 0x2bb41d9868297b7 0x181413e827f0056 0x2a4c0dc87610532 0x1d6c13fc58502de)) (q (w 0xbf41a18bc10656 0x1e744f68c27098e 0x2ac5ed8bd50c7e 0x2ac5ed879b164e) (w 0x1bbc3d940ab964e 0x1d743c7877718b2 0xa660558bd50f62 0x1c2436284c91465))) (q (q (w 0x51c5a98d090baa 0x1db450289a3034a 0x31921d9c529000a 0xeca519c66f080a) (w 0xece32a857718b2 0xaaa51dc4fb1475 0x101425d86f50622 0x18fc3c28a3b058e)) (q (w 0x1bbc4ac43119676 0xece1d98b278622 0x2b2c25d84f3058d 0xecc3c18c6f1772) (w 0x217451943b39676 0x172c4d1485d8c7e 0x2cec3ba885d1467 0xa640558aa10766)))) (q (q (q (w 0xecc3cd80ab164e 0x2ae0558aa10532 0x20bc41382b1062d 0x1dcc4b082999366) (w 0x2a4c47a43b388ae 0xecc3b3485d82de 0x2c1247ac57710ba 0x1dac40a881b0fae)) (q (w 0x10241d547d7800a 0x4843e385070816 0x1a1c33e89a90236 0x1446982930052) (w 0x1f1e13d804f1256 0x142c5f281451749 0xb6c10d84a70a7e 0x25840a7876d0f8e))) (q (w 0x2a8622b87730eba 0x19f4285840b1991 0x30c064811f0a1e 0x1eec0a7821b094e) (w 0xb2785b6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,67),(4,609136020754362200886062203014),(5,1108005919353659542),(6,712789),(8,1026939476591943827),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,981897982155816976),(19,869299194305134752),(24,62871669684270893737582734),(29,71335072983970160288530573),(30,13221855373),(39,423386197420032007),(40,999917878961578119),(43,1040433780048076967),(45,16711950505),(46,119989023840511190087385094),(52,35738289045525),(63,53330676531260),(64,10847144917140509089798),(66,8117035822322343550996),(72,15369412777),(73,122059683528839),(75,8486511172590022500448),(76,125355600846953),(77,99517480640660),(79,7674566190327542120583),(85,77077433724653647237685335),(88,8194355953691415560143200380420102),(92,8191336257911895883918),(94,972894631594926228),(104,106115489988780),(116,981897982156111924),(127,32039855016569794759639046),(128,8560320698774942154901),(135,9408960991009961312309),(139,9408798849878369665088),(142,33551454981403058733637638),(148,136354543083640),(151,17114652865),(152,571992890830938144),(153,122060287959238),(157,5172603780026589775521280345022562),(159,90713400713236),(165,441397847418920998),(169,527420792055492898426578198580),(170,123709958094993),(175,1182075622925584638699248678375628351238979588),(176,7674633757517434462344),(177,1013430876934627488),(178,71334740496664387394117652),(185,123615875086332472095555588),(188,10773132750418941878276),(189,10773348923201055662084),(190,14905446628856175190060),(193,125907236135081),(196,8560329707623531487365),(207,119860593524790),(212,262460819745340580137078677510),(213,10847144907794660253702),(214,9371981909726180876393),(220,454896551270432809),(222,6494037633200664150150),(226,8560329699375852265641),(232,140203236565161),(233,3837377684775725842509),(234,1031432078955454612),(235,53332018733109),(236,441403896880578610),(237,1148539962918207636),(240,10134519862),(243,454899300049502253),(248,129757876101316),(251,70126220505421030774784055),(253,51131653275669),(254,31435797989182994966487072),(255,12483674284),(262,136902083084340),(268,436884902009765905),(269,120959232606368),(271,62870636653088118829883534),(272,9187505475537350238374),(274,972870438983205009),(284,105015844151468),(287,1040457422769389736),(290,120960709206197),(294,58035007166108946034851892),(296,116562259910788),(300,21103948867121700998004175067809226793),(306,140200685936800),(307,102266461036689),(309,12953534641),(315,3837386689776091324457),(319,2454421652226359607716025924460585),(322,1026944423052091560),(325,17114562751),(327,4624944051152564912404050500911191),(332,4685941425714630418487),(334,1044961022799356073),(341,1035947774888738918),(342,1130525566757953671),(351,17114562733),(352,140202632192148),(353,1148535015920558132),(355,140202632511669),(356,882804489857040436),(359,16711852225),(363,292768063391268881),(364,9076770979996205965462),(375,1062963875161841853),(377,9408956497307347984504),(380,14765433005),(392,1148544363111694388),(393,12953575596),(395,69825297276990),(397,9408911458012472090708),(398,9223835963145423593513),(399,727940178934492589958258294790),(415,80273342496835),(416,262463237818372264576912883718),(417,6308945987),(419,216060880781411),(420,108311694327940),(421,109411205955716),(422,116008275722372),(423,124804368744580),(430,69821701654252233496731703),(432,11953940565911115702276),(436,116561924366468),(437,125358017388676),(444,9371972879436846129237),(445,4464575992130506661895),(446,12027736550504854511622),(450,126458200178887),(451,117661570228358),(452,126457663250566),(464,9408911464059450671280),(465,981897982156013608),(466,8449599694789078974517),(467,140203705229375),(468,58830852235349),(469,15053020595190753755202),(471,112709740839044),(472,14698610901),(473,628924318678783685499451531304),(474,113809252466820),(476,1581225),(477,120406322233476),(478,4058752127208035639337),(479,1008898683628757088),(482,8302016734450324979796),(483,468429892288651341),(484,1031445275242774697),(486,66526292647977),(514,17114579119),(527,8818012098223959105577),(529,124809201172684),(537,1148538315932745878),(541,123709555024007),(545,1013428676367401108),(549,16712122581),(554,8117540287062857785477),(557,42207654298281599725245584560257425461),(563,999917878962077846),(566,12953551008),(571,16711950551),(579,140203236507820),(582,9076843046387410395302),(583,52232909922324),(584,105015844151461),(585,135255031472338),(591,1013428677173018784),(592,92919471177863),(593,1062977069368484009),(596,9187523509730156421333),(598,572010483352567863),(620,123708011577516),(621,311992929939422362203222278210),(623,1148555359436939483),(641,53332488495121),(644,17614319707708884722843708280134582289),(648,1040457420689014952),(654,8302025743299115614368),(661,990890882524545076),(663,16711852201),(666,15101075625),(667,71335183083413068291997728),(671,995412629463040040),(673,16711950549),(674,106115490029728),(675,128106796458149),(679,120958427185324),(683,4501505510174120886311),(684,126459139006569),(686,14315123785353289572356),(690,1026926274868125749),(691,468429893160738821),(694,574473998380409084107232305202),(695,8560329705974398263431),(696,125906229469331),(697,571992889958408224),(712,512560070679870683213390626860),(717,8191286718314249896081),(720,1013431426421997652),(721,2454426608218642620153959381614633),(725,12953559214),(726,572024230267854903),(727,17114325164),(728,121502544961553),(730,200118431940684),(731,200118431940652),(732,200118431744044),(738,8781695134059420057773),(739,1031448573777649828),(745,1648378493358686254),(746,1648386740299874350),(754,77077581330138582339649705),(755,1144045712428351662),(757,140204242903229),(758,463918594066292758),(790,140203303690433),(797,468427692124217361),(798,8412728728488490213564),(803,1148553160883421371),(813,1013430876934242449),(819,21103644531929143198848045331077283846),(823,140203706269886),(824,125355601207437),(825,103908211408944),(826,1751936540138848260),(827,53332018872340),(828,1769950938648330244),(829,1581237),(830,1787965337157812228),(831,414377898519330836),(832,1751958533056086060),(833,1823994134176776196),(834,4464566976134823452713),(835,1842008532686258180),(836,7748447747163028619411),(838,1004372540053184550),(839,140202632142911),(840,12685058222),(841,140203236565158),(842,544991084745760809),(843,121506840191070),(844,3186967),(846,3252503),(847,1148553159809286316),(848,8523427210077767475368),(849,3350807),(850,727940178971584252433408524311),(852,53500871151672242982952998),(854,1026926830060634272),(855,119311306784854),(857,3350821),(859,3252519),(860,1062970470419120180),(861,15101239441),(862,62568921720526574835605640),(863,1769972931565568044),(864,14352044320389790793794),(865,1783483730447679532),(866,14499618272979467206722),(867,1819512527466643500),(868,1842030525603495980),(871,1067410293070004260),(872,14794766178158820032578),(876,11769500150070453567554),(877,391858252256043027),(878,3318085),(881,14942340130748496445506),(882,1040457421158785193),(883,14610298737421724516418),(884,1121518367436087446),(885,1031432073048924180),(886,1117014217918627960),(887,17114652853),(888,3318097),(889,17114521781),(890,137451437203630),(891,35738154827793),(892,80273342496875),(893,1148540514217754688),(894,16616688747296235092697038377055305734),(895,1148553159809441964),(896,756685010740740136),(899,1819512527936528430),(901,21103746020740325405992512624756146180),(902,1026900988382969956),(903,954843394345042004),(905,7305658333200229924999),(906,864771401797632064),(907,1143994578694602878),(908,963850593599782998),(909,80273342496822),(910,1035908187637710950),(911,1008886589873487968),(912,810728206269186100),(917,123709554868372),(918,3984965149812410720297),(922,14765531310),(923,124809335267502),(924,68916889267328125742186644),(927,69519433193272635646451762),(928,123709823770784),(929,4685909891720273322016),(930,114905475432480),(931,81917978796085),(932,17114521663),(933,16712122537),(934,9261310487120478986302),(935,8449563661043385049253),(936,9261373532570748764310),(937,17114800360),(938,1121523864859746468),(939,617050326306177060),(944,3837377668281373466665),(951,722988418703555085364703068164),(957,2150098844208105591415719610859524),(964,122106193731489567393259552),(968,118760477474949),(969,2150098844208105591415721020260358),(976,35737684967444),(980,8412530547011919970441),(987,454899300049428500),(991,1117012568181407864),(993,8449599692039091814569),(995,314468810091798113994915897397),(997,959359089606967336),(998,972894627433259077),(999,1035926876180766772),(1000,47832917008403),(1001,77077211823232327721869353),(1002,1035926878462746676),(1003,5152301542524243577131412027269173),(1005,1116972980930379896),(1007,1144039658134085701),(1013,1819512527668027438),(1020,468429890140667909),(1026,51131653275696),(1031,17114652847),(1035,125356876406952),(1039,5922721126019523290836145675747332),(1041,140200686035104),(1043,56631157776466),(1044,126451958226998),(1045,9408812373322977894598),(1046,3837386676579804168214),(1047,56631157776406),(1048,1008927826861736032),(1049,140203706269907),(1050,90714071801906),(1051,572017629976780822),(1052,1013432525396541492),(1053,51682885394454),(1054,1062970472835752084),(1055,34088551882774),(1056,17114693852),(1057,32989308690452),(1058,136903493329064),(1059,17114521813),(1060,116558367064148),(1061,130304208306228),(1062,130306355789908),(1063,16577822940),(1064,123709554868360),(1065,851279296895164548),(1066,118760209039496),(1067,495453140528439366),(1068,17114562748),(1069,106115020169376),(1070,3837386693622234521641),(1071,17114636508),(1072,990897479594311744),(1073,990884285454778408),(1074,12950091770787864870978),(1075,977373484559269928),(1076,140202498072757),(1077,1013428673481703560),(1078,1148554259388268664),(1079,468429892288667684),(1080,127558718603460),(1081,17614035657403322253988199937570127876),(1082,17114693820),(1083,123708011618480),(1084,572024229194113079),(1085,120411020501188),(1086,1031421083033829512),(1087,3837386676580274069545),(1088,292763115857379348),(1089,106115489931424),(1090,30240126828564),(1091,96113661366432238636785710),(1092,136905774579798),(1093,81919253856308),(1094,1116974629257904180),(1095,15369732284),(1096,1143996227424780340),(1097,262470492037476332793191841836),(1098,631418941240124554465547649077),(1099,117110606307475),(1100,4787215711312250152694669966196900),(1101,137453719003317),(1102,3579051173861910544396),(1103,17114341552),(1104,990910679707459732),(1105,572008835561603134),(1106,12953559217),(1107,2150190453584585897409895756611588),(1108,140203236270257),(1109,14765629628),(1110,572010484829126688),(1111,810736450055700532),(1112,963858837386477632),(1113,137453718986926),(1114,6936444201607952572484),(1115,172881056735802090361200954206733092618280),(1116,9408852891972372971662),(1117,1013428677844189334),(1118,69825498669118),(1119,130857454837968),(1120,999920078253867162),(1121,8523368657784919343254),(1122,1013431976446263501),(1123,46733808001044),(1124,17114800344),(1125,10134519894),(1126,70126147164364328347664516),(1127,35737685082132),(1128,1044934630695026821),(1129,32989040254996),(1130,88515048603696),(1131,571992890495336480),(1132,571992890495352870),(1133,45633759518740),(1134,1013429776952729733),(1135,572010484829143110),(1136,69825297096763),(1137,274854729019115366590001463342),(1138,981897982156251301),(1139,108308875313222),(1140,572008834085085206),(1141,1121513419298078901),(1142,35737685065760),(1143,53332622712849),(1144,140204243271902),(1145,32039670540121858879045636),(1146,5152286687244473137852312478736437),(1147,3837215523849770246152),(1148,32989040255012),(1149,55531511914578),(1150,631424985942969110548584972352),(1151,1031444175731146949),(1152,34088551882790),(1153,463926291520200745),(1154,76774980764684476340158606),(1155,140203706294462),(1156,3984965149814021595204),(1157,860244157368016937),(1158,9150625498189416824885),(1159,3837377660034230853670),(1160,571992890495377446),(1161,129757876101284),(1162,53332018872373),(1163,69822679752751),(1164,454910295165706260),(1165,1148555360443678935),(1166,1026926273861558336),(1167,130857454665901),(1168,140204578291884),(1169,1071984268556165296),(1170,140204243165391),(1171,114905475416096),(1172,55531511914516),(1173,51682885427219),(1174,468429892288561160),(1175,67103352950434537419497510),(1176,1026919676791791668),(1177,125350030385206),(1178,4686022469615054348320),(1179,97311141642272),(1180,1148555359436914863),(1181,53332488224785),(1182,136904701649109),(1183,4058752127206357917734),(1184,140203236532431),(1185,127558718603428),(1186,99517749108884),(1187,846776245680496677),(1188,127008962420905),(1189,262463237855265752722788368388),(1190,436895898602676292),(1191,1031441426817859781),(1192,53332622876704),(1193,140204243271870),(1194,995412629463138356),(1195,30240126844950),(1196,1148544912868147252),(1197,47833453846550),(1198,53332622442513),(1199,8449599696438547349637),(1200,9371909852130196578344),(1201,29140078370836),(1202,136905708339413),(1203,71335183677958595567517864),(1204,1008928926910283980),(1205,16712007895),(1206,7674566190327676371077),(1207,140202833592495),(1208,46733271162933),(1209,936841641964216462),(1210,9408848406518781608124),(1211,83016819294246),(1212,46733271146546),(1213,1876161),(1214,12953575613),(1215,292766963879641105),(1216,53332622934081),(1217,9408852908468806017232),(1218,139648782286864),(1219,864795044384964763),(1220,270245118056210477),(1221,15089733919010300411908),(1222,17114800335),(1223,972895731307806868),(1224,486445941139071012),(1225,1144039658134380649),(1226,130857454641328),(1227,4058752127208035762198),(1228,16711983316),(1229,314467599985233738668343181318),(1230,8412724196295184293984),(1231,8707908164911004885168),(1232,936844940499099784),(1233,60480052568151),(1234,8302034751047723122833),(1235,8449599696438547857613),(1236,119688342092277903646015520),(1237,54408155911284314405404804),(1238,106115020202144),(1239,172881056005568493751888534610895322628102),(1240,45633759518756),(1241,468430992404308006),(1242,9371986438068443545687),(1243,66498779261074248695611493),(1244,15369470139),(1245,972877037261029509),(1246,614087781132900660422919422048),(1247,136904834842678),(1248,8781460923787038720052),(1249,12953551024),(1250,1013431976446255264),(1251,1013428677844271264),(1252,1013428677844263072),(1253,118757994446981),(1254,990910679573217413),(1255,126457663250575),(1256,136904701681880),(1257,869299193432563872),(1258,846776241452892228),(1259,125357279060136),(1260,571987392802971689),(1261,130855843791021),(1262,34564065937773841473789417406864605316),(1263,16779092156),(1264,56630687973398),(1265,14295769269),(1266,15101239489),(1267,549493036716564530),(1268,124807187701924),(1269,108308875313160),(1270,140204511650014),(1271,124806717800596),(1272,118211795779765),(1273,1071986467646464175),(1274,130303671771268),(1275,8302021240249378193558),(1276,1062963874222170272),(1277,1040457422433992870),(1278,468418346275381265),(1279,39216871107069651019518920144064970920),(1280,1148541065248735328),(1281,4787215711312250152694669966196909),(1282,56631627538470),(1283,554003234286264358),(1284,129757137567867),(1285,792729753027379335),(1286,9261373538069380432041),(1287,1013428677710069908),(1288,140202833838261),(1289,9076870068535266418886),(1290,7969952822021810364549),(1291,391843407506776071),(1292,1013429776953229366),(1293,1130533264211607716),(1294,1062975420906373284),(1295,1013431426019131444),(1296,117110941851817),(1297,135802303979668),(1298,125352446599222),(1299,1026937271394050132),(1300,1013431976714764495),(1301,1148541614803321039),(1302,8117540287061850898564),(1303,1026919679208005684),(1304,8449617709187319799904),(1305,131398552559703),(1306,99515802632276),(1307,1148554258716991608),(1308,56826191711672146827321412),(1309,1148544363783618662),(1310,140204243140798),(1311,15101239456),(1312,1026941673937477800),(1313,9261373529272213880982),(1314,495452590638030889),(1315,140204243017918),(1316,463926292661051433),(1317,53332421550148),(1318,69825498669088),(1319,17114521790),(1320,140202632470718),(1321,1843413),(1322,106115690905654),(1323,121502545199136),(1324,77078171589914098054824056),(1325,45633893752854),(1326,554663636378710573052712099881),(1327,17114521793),(1328,123709488275589),(1329,3837386691973973729321),(1330,12953567420),(1331,941309503638003780),(1332,8117540287063797440645),(1333,74961370777932934717407352),(1334,981897982156210240),(1335,2576128489248662466045311134801956),(1336,1144034165945630846),(1337,1144041311025496151),(1338,572013783833829438),(1339,571992890495377430),(1340,972895730905170070),(1341,1117010915222388856),(1342,69827176046639),(1343,123709756727450),(1344,69825296998447),(1345,1648378493358686271),(1346,4021795574921199894572),(1347,4021795576570601553969),(1348,4021795574921199894577),(1349,32038895664264827462058000),(1350,2287643990610569142309),(1351,490934144717955118),(1352,140204243214558),(1353,58830852235300),(1354,110621398517228526578941998),(1355,110621398427143338818232366),(1356,32038969464754120205443078),(1357,247725470584791078),(1358,468430992672219143),(1359,486445391383175204),(1360,42207674630202757699619816166610346024),(1361,1148545463832150192),(1362,486445941273698372),(1363,468422194566078471),(1364,454896551404675113),(1365,468429892825489444),(1366,139648111247486),(1367,4021809092317285990449),(1368,8523702366),(1369,69825297104955),(1370,69825297129531),(1371,4058752127206894788649),(1372,91812912316438),(1373,572013784035156050),(1374,468430992873545735),(1375,103908211408928),(1376,981901280825409620),(1377,972870438983204997),(1378,140203236565190),(1379,468427692124020744),(1380,468396903785209861),(1381,1026940575633997924),(1382,1031427680908943508),(1383,105011884277854),(1384,972895727079120967),(1385,16322454104337234301960198),(1386,106114750791696),(1387,15504023716),(1388,1071986467646316689),(1389,1144020420103487504),(1390,58830852235332),(1391,9150598490336890830968),(1392,698225990771489792647470661644),(1393,1002768005627685544232784904196),(1394,17114300589),(1395,17114243245),(1396,1062963872879747183),(1397,106114684608672),(1398,14905446628855839596585),(1399,454899300049502249),(1400,981902380337037398),(1401,53332018831392),(1402,292764215503298592),(1403,35738289135648),(1404,129757137567931),(1405,55528894382085),(1406,468430992873914404),(1407,463926292258414633),(1408,8412688192243149996164),(1409,8523395679932774531204),(1410,454893802491289620),(1411,139649319157824),(1412,468429892758446116),(1413,65289853518002668291276808),(1414,1148554259925213304),(1415,125907034931377),(1416,136904567357609),(1417,77078097870501145153880262),(1418,122408425186410819356295234),(1419,119688342092277903713206338),(1420,572024777003687974),(1421,53332622827552),(1422,121502545084448),(1423,31435797966661147397955637),(1424,34088820334630),(1425,1004420928631717972),(1426,1121517267924459668),(1427,345747822282782695955057099923444008656902),(1428,1004420928095387712),(1429,7969714098256210960517),(1430,15503990999),(1431,9076798001593969074199),(1432,81920395018325),(1433,3800484172986658979881),(1434,9076798001593970114583),(1435,3837386668332997222436),(1436,118211661054084),(1437,17114505421),(1438,936844940499099788),(1439,140204511772847),(1440,6493974569610130817159),(1441,140204444549336),(1442,130855843897517),(1443,468427692862636064),(1444,9408866420916284391524),(1445,38387232159450402621153321),(1446,14647174186978827886598),(1447,130307430326404),(1448,468430991464718404),(1449,3837386691975785865248),(1450,463906499438460975),(1451,463901001544548359),(1452,468430992672694351),(1453,1765480330611507246),(1454,144296838723723621971026709771024144056324),(1455,9408902454111483855017),(1456,1148538315999994054),(1457,2040023),(1458,131407143190700),(1459,727939573918184966781059522583),(1460,53332622876737),(1461,1013428677709955220),(1462,16779092188),(1463,16712122593),(1464,17614360195764928077432756408097587204),(1465,1044961021390258340),(1466,17114800353),(1467,1067410293070250052),(1468,14765490349),(1469,972877036052947077),(1470,17114456236),(1471,14496702599),(1472,16711983320),(1473,311994441502525245713119985710),(1474,126455112474729),(1475,463901001746030614),(1476,118757994430599),(1477,1148535015921221672),(1478,8412530547011919970436),(1479,1044961022799421613),(1480,2040039),(1481,1076487319165960318),(1482,1117016417478754424),(1483,2150158270771006118239079124811820),(1484,1035933475532513344),(1485,56631157776469),(1486,9076770979996407218326),(1487,91816133959767),(1488,8781713125361339580448),(1489,17114800357),(1491,616561844095923172157820411945),(1492,4021795574921199894565),(1493,16711983324),(1494,10810269458237556883522),(1495,69521499629426508502048809),(1496,468429893161099300),(1497,129757473317052),(1498,436899747497435168),(1499,35737685082148),(1500,17114456254),(1501,16711876777),(1502,463901001544704022),(1503,1108007568621101266),(1504,105557210349621),(1505,114905944997956),(1506,137454792745133),(1507,864796144500637868),(1508,81917643251765),(1509,999887088542466111),(1510,2150098845719631841347876782391300),(1511,123709958095064),(1512,75323526398020),(1513,127005338443912),(1515,9408911461862038323398),(1516,1013430876733325493),(1518,2576128490155799620174094440783916),(1520,77076990953205699336208437),(1521,69825498636355),(1522,8523328113292168528040),(1523,105563250786368),(1524,46733606690866),(1525,46733606707253),(1526,9076798003793396162695),(1527,17114341545),(1528,71939609500600988257845417),(1529,130857454510253),(1530,8449626720783950127268),(1531,17114456239),(1532,571992890830938160),(1533,92918800089233),(1534,8707894651363545030829),(1535,1121520017173250208),(1536,8707908151716865351849),(1537,136904567062696),(1538,999917878962151559),(1539,792726454291046533),(1540,136904768757975),(1541,1013430876934611104),(1542,38387195238940657437827113),(1543,15906414724),(1544,74961665921338909939384468),(1545,4685936901221664596009),(1546,57180980633668),(1547,126455179427904),(1548,105007723020320),(1549,1013406682913554568),(1550,17114439868),(1551,123709488275637),(1552,116010624778388),(1553,1148555359436939454),(1554,76775571258671361665515536),(1555,17114652862),(1556,16711999701),(1557,71939646349011352927617092),(1558,16712007893),(1559,1130524467044843668),(1560,468400752277372935),(1561,127558449995952),(1562,123709488275604),(1563,106114684551229),(1564,463926291520102436),(1565,123314344747336099095494722),(1566,4464575992129231691817),(1567,118211795378312),(1568,3911173669917072728105),(1569,463926290647785513),(1571,4464575966839121977352),(1572,454892702778163205),(1573,55531511930965),(1574,127557308883089),(1575,4464566955791106752548),(1576,123709554851976),(1577,77077507462079347904143413),(1578,121510263562405),(1579,13758931132),(1580,463926292795285545),(1581,463922444504588329),(1582,589330793588271916898956222505),(1583,33539064520742),(1584,468430989786751023),(1585,495453140528414807),(1586,1148555356752224430),(1587,544757998046166471821327204422),(1588,1144032512986611838),(1589,116560313360519),(1590,138004078911657),(1592,47832447107091),(1593,8117549293713027989588),(1594,1130529415317069993),(1595,14315123789751604518916),(1596,972895729160028307),(1597,14765433006),(1599,13429698115552707969092),(1600,123709488275652),(1602,10256777048639016419346),(1603,69826371084375),(1606,53332622811168),(1607,136903760986196),(1608,252559716987521837668862312452),(1610,130305819713668),(1611,8412679160296561352741),(1612,792726454156722215),(1614,140204444598494),(1615,572017632325853246),(1618,1008926177124515936),(1620,122105418783588137889505312),(1621,4058752127205888016406),(1622,1062972671590498492),(1623,454892702778335252),(1625,1013430876867526849),(1628,67103352950438941372235908),(1631,69824827506767),(1636,119687567288493311217205314),(1639,8117526774614708363397),(1642,292763115857453076),(1643,71335183677961894102401192),(1645,572024229798355023),(1646,81917307691044),(1648,382836208453361669),(1650,55531042127892),(1651,1643872141999194156),(1652,463904850171043881),(1657,144297005627753958997277645950011090026500),(1658,33551602663459632861003820),(1659,119989097627488584571437060),(1660,103910358917182),(1663,38387232159441056772317225),(1664,17114652735),(1666,3837377666631099293704),(1667,3837377684775725506565),(1668,3837377684776531107872),(1669,572008833883758630),(1670,53330676531248),(1674,3173137230899041058820),(1675,69826370871355),(1676,53330676514864),(1677,17613609726801645310645872814238875652),(1680,10773132750418941878293),(1681,19647332235249081842475045),(1682,468429891953074246),(1683,2150158271677774283444292021501996),(1684,262474118076930293647676858374),(1685,14905541226988472623148),(1689,8117540287059636330629),(1691,468430991934283783),(1693,972894627567829125),(1694,2213848007116476194855),(1695,2398355985748178935849),(1696,212945636320753039272520499204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4c593800514dd 0x5bc58281b9142e 0x9ec3eb8aa10b0a 0x29cc40047d7800a) (w 0x1f5e14688f50fae 0x181421485cd0b45 0x133c550c8271346 0x1a563ad86950f4a)) (q (w 0x67c2068ad517c9 0x129c25d84c30a0e 0x53c12c82db0436 0x16140b78a930f3a) (w 0x1e3c3d284cf0eb6 0x262c2d142598d2a 0xf2c1ad84d30756 0x26f461e837b1542))) (q (q (w 0x202453983e51002 0x1d9c4ce8a5d1062 0x1f5c12c87c51006 0x96614680ab0c52) (w 0x2384174816d02bd 0x276449587c714de 0x133c3e4880d04f6 0x1ffc3b488130f36)) (q (w 0x1dca0afc0ab04b2 0x33d212cc27b15de 0x199446f83ef0466 0xc144888ab5062e) (w 0x79c12c84cf1562 0x6a212cc27b11ea 0x173c55e860503ce 0x28144d1882f104e)))) (q (q (q (w 0x6a655a8ab10aee 0x51c172827f11d9 0x2f8c55081a886f7 0xdea0d4c7a5099e) (w 0x221a1bdc7730fba 0x1b5c38481e70ba6 0x102436886c51126 0x3234526832d1502)) (q (w 0x51c17288ed0a1a 0x2f8c2678ab51562 0x10243718aec8797 0x6a41e5837a8b47) (w 0x6a60af80ab04b2 0xb9432e827f0655 0x29cc4008aa11346 0x6a43e287671012))) (q (q (w 0x6a60af828d0156 0x14346468a4d0b45 0x133c55a814711da 0x20343e487691026) (w 0x2ac0af81a90ffe 0x1eec0a987a482bf 0x1d644f1875c82a7 0x26dc34b86ac8353)) (q (w 0xc5419d425981ba 0x9fe0a7873504c2 0x2345f282f70061 0x101c206872504ea) (w 0x12ec261850701d2 0x1e140a7827f094e 0xc213fc4cf0eee 0xc5659e85f507c2))))) (q (q (q (q (w 0x1ca40a682630116 0xdee2868509080e 0x5c41ad806b005d 0xdbc1ba86e70cfa) (w 0x12cc09181210956 0xc52017c50718ce 0x98c045802f080e 0xdec0a081450e52)) (q (w 0x37417c854f0bb6 0x48e1318030805f 0x25b40c8431583e6 0x7fc143824d0ce2) (w 0x6442e18ad88323 0x1764394808d062a 0x29b4203840d0282 0x12ec26185070a16))) (q (q (w 0x9643d9802f094e 0x24ac002827f01ba 0x6a42c28c591562 0x57c0558153099e) (w 0x6462068728805f 0x16143ba82590f1d 0x54c267802f0eb6 0x1eba017c0ab02be)) (q (w 0xbc0af878113ae 0x8cc2b3870a805f 0xc5c3328d0b0bf6 0x133c18288791256) (w 0x9363ac878d0353 0x26a441382331699 0x39c18b86651a16 0x25844748305028e)))) (q (q (q (w 0x96622b876d0ee6 0x153c65482290e0d 0x129c25586e305f2 0x14342858c8d0812) (w 0x1c1c654427f828e 0x102c259850e86df 0xdbe57a836e86f7 0x1334264837b0dc6)) (q (w 0x6a4410814704fe 0x142c1824d04b2 0x293437187888353 0x9362868c8d0812) (w 0x1de42678ab50f0e 0x9663ac878d028e 0x14ec1c5860111bd 0xcc454782030a82))) (q (q (w 0x153c11488930e0e 0x102425386e305f2 0x29341bd850d0a16 0x1dcc4b08ab5028e) (w 0x160c22b875f0eda 0x133c002824c8797 0x133c5588ab5028e 0x6a412c83cb0f4a)) (q (w 0x6a6055815f005e 0x19e435f806b1a09 0x32fc11985d30e12 0x39c18b86651a16) (w 0x316447483051256 0x1b447b424d956a 0x1f14126879884b3 0x9364ce87671006)))))) (q (q (q (q (q (w 0x66446c8947189d 0x2bb45fc82db0e0e 0xe7454381ce8797 0x1a0c0b8806b0a82) (w 0x14263718355154e 0x1c441e581ed152d 0xc143e880dd0a12 0x135440187c518b2)) (q (w 0xc0457b43cb89a6 0x9341e5879889a7 0x1d9c4ce87811012 0x57c055802f0352) (w 0x6a64eb8782805f 0x2bb411487070661 0x102425386e318f6 0x3234286850b149a))) (q (q (w 0x6a43d88147156a 0x1da43c18813099e 0xbc3ff880d0f92 0x1dca017c0ab02be) (w 0x1eca055c75d1716 0x57e31f89ed18a6 0x6a60a982c30eed 0x2cec43486fb058d)) (q (w 0x1bec20288fc849b 0x2cec31f824d0976 0x30ba126c28d0586 0x216042864b0182) (w 0x31ec42085df0275 0x2fdc632413b90b2 0x1752161c63f1772 0xf2e3848a4515fe)))) (q (q (q (w 0x13561618b49058d 0x15d4284ca6705dd 0x259c3b5835111fe 0xbdc17a851113fe) (w 0x223c30886130c82 0x1daa2a0c5bb16da 0x17e45f285750766 0x9d420a875b05de)) (q (w 0x14fc28581450e46 0x19542678541094e 0xbc2dd875d0156 0xd4428488fe8157) (w 0x14444ff881b035a 0x184c32082f705ea 0x217c5b6888f0c22 0x6b62dd853110c2))) (q (q (w 0xbf45fa860b0cd9 0x57c1498ce902ce 0x16ec43a82db04f6 0x18fc4f68895088e) (w 0x314c3c743b3898e 0x18fc4f683b30a13 0x162c22d43b3898e 0x29c41778b0f0bf2)) (q (w 0x12ec2dd83b30f76 0x101c0d481ad0986 0x6b4253850b0a1e 0x17ac13b87b288b7) (w 0xa4c0b38bf50c16 0x314c3c782db04f6 0xecc2888895088e 0x206a13bc5bb10ea))))) (q (q (q (q (w 0xbbc5c983391216 0x2b6c20a85f50f4a 0x1eec53881450e7a 0x130c25d85bb04ee) (w 0x6a422d8141035a 0xa3412681528353 0x54c2c481a882a7 0x24ac18489ae82a7)) (q (w 0x2e20d4c27b142e 0xfe41fa850d0282 0x6a43c782ef080e 0x2ac45f183a511fe) (w 0x190432186130b76 0x198c17e888f05b6 0x54c2678b6d0c6a 0x17d43e78bc28173))) (q (q (w 0x14444ff826b06a2 0x223c2dd82f505ee 0x2db432186130c22 0x17d420a88fe835b) (w 0x1ca406e826308a6 0x98c0c84277828a 0x9dc28684070bea 0x2e40d6877718f6)) (q (w 0x18d4320865f0b96 0x133c2dd8b6d0c26 0x2acc33340b982a6 0x24ac0d48293142e) (w 0x16aa0d4cab104f6 0x17d20d6c14113f2 0x18d432f85cb161e 0x16ec0d6827793be)))) (q (q (q (w 0x88c01841ad899e 0x6a43c740a18142 0x2ba432f41a985b6 0x277c4dc863503fe) (w 0x1ca404683150352 0x16ec0d68a6d028a 0x130c25d8be3099e 0xbbc07441a98282)) (q (w 0x12ec2dd827705ea 0x280c0ff41ad8986 0x277c4dc86110c2a 0x1ca404683150d22) (w 0x6b43bb8a6d028a 0x141c0a084070352 0x129c25d84c30a16 0x54c26785bb0172))) (q (q (w 0xbdc17a8cd68173 0x16ec5b6888f0c22 0x2ac2c480b882a7 0x21e43ad40ab805e) (w 0x115c43189610173 0x70c4d841a98c6a 0x28a0d6c9b3104e 0xcc40a6808d0492)) (q (w 0x101c03181ad0a0a 0x18ec1ca83990e7a 0x17d20d6c81b06e6 0x143419884070492) (w 0xfd40f0813c8447 0x2d1417d41e187f2 0x172c111814103c2 0x198c32f887905fa))))))) (q (q (q (q (q (q (w 0x2e140d481ad099e 0xe941a8836711fe 0xc84298828d0a22 0x18d430985bb10be) (w 0xb6c5b686410c86 0xa7c22941a9911e 0x9546124277943a 0x23fc2f083310492)) (q (w 0x1e3463d814704ee 0x217c2dd853110c6 0xb6c5b686410c26 0x51c111429f911e) (w 0x18d42dd865f0b96 0x133c44782db16da 0x2ee20d4c1a9053e 0x1dcc29f81471832))) (q (q (w 0xdcc55b819e853f 0x53405042ef8556 0xbbc2ee84030e7a 0x95420385f50b96) (w 0xb6c198850f0492 0x101c2ba85f885df 0xcc428782ef0492 0xb6c288829f028e)) (q (w 0xa3426184bb0b76 0x154214fc1a9094e 0x6b41a8814d043e 0x17642f0857503fe) (w 0x1cf42fa85f9011a 0x143c1248255080e 0x29c40a382e50662 0x26e443a86110ee6)))) (q (q (q (w 0x12ec2dd829f13be 0x6b60d484a70986 0x6b410fc4cf1301 0xe820d6c1a9094e) (w 0xcc4196824905fa 0x16ec3c680e90bba 0xe9c111429f85b6 0x29c434885df065a)) (q (w 0x1a42111c2db0b76 0x249c2fa42ef8bc2 0xbbc1d0c3310492 0x129c2dd829f0446) (w 0x6b416d84c30976 0x102c44942238352 0xb7c285850f0992 0x1f7441083a105ce))) (q (q (w 0x62c0ff82290bc2 0x29c43c6889907ca 0x26e443a86110c2a 0x16ec0a3822313be) (w 0x6a426184bb094e 0x6a4253821f035a 0xba055c02f0156 0x2ebc5dc41a992f6)) (q (w 0x1e6416187810a22 0x16ec42f88751062 0x6b60558767005e 0x85c10fc26303fd) (w 0x1ccc046814d0146 0xe64203806300da 0xd4447f8373072a 0x14444008097074a))))) (q (q (q (q (w 0x184c0558767051a 0xbc5b686410c86 0x78459e87328447 0xcac0a0814305fa) (w 0x178462e833117f2 0x9dc01e836711fe 0x88c3c082f90d22 0x16ec5b686130c82)) (q (w 0x6a43d78767005e 0xb6c05581ad1012 0x25c5a58798807b 0x1ebc3b385111002) (w 0x1ccc20a8314812f 0x25419881410286 0x25c34885e118ba 0xb6c01e84c31062))) (q (q (w 0x1ebc3b3802f0b76 0x2ac0d688090352 0x158c3018d3c807b 0x1764400837318c6) (w 0x25e1988c5d0b96 0xe6418083071a4d 0xdcc3308c870736 0x28c40085cb00c6)) (q (w 0x3134136858b0bea 0x23418a81ff0402 0x5040a18733082a 0x1f142dd82e5012e) (w 0x1e6204bc3e51006 0x105409141e1860a 0xcbc0a081430e66 0x178462e809503c2)))) (q (q (q (w 0x1e0444c818b03fe 0x130c41883bf012e 0x223c30886150c6a 0x202401e89df1372) (w 0x1d9c0d487af035a 0xbe01785bb0156 0xf618c814f0671 0x114a04ac1a11955)) (q (w 0x26440f3409781ba 0x8b45478d2b02ea 0x2ae17288ed065a 0x5ca091c0710205) (w 0x13a0b9c3431256 0xd0c34381731076 0x1d0c28641739256 0x6a6558882082eb))) (q (q (w 0x11820d6c08b0629 0x133c0ba42238856 0xb9c127833084ef 0xb0e541865e853f) (w 0x1c44177c5fd062e 0x1a9423142f98dc6 0xc5641383730c02 0xd0e26484ab0a15)) (q (w 0x2e0a1d0c4ff005d 0x18042148c630b4a 0xe964d98827034a 0x234a1d3c3b90741) (w 0x1fe21d9c1250242 0x9042d543bf8192 0x906051833d0676 0x7bc3da825711d9)))))) (q (q (q (q (q (w 0x19f41d586cd03d6 0x1024646892b02e6 0x9ec027850d081a 0x234a0f5c50b0956) (w 0x7ac06483bf0aca 0x141d081bf03d7 0x31ec4ac41ef874e 0x5821fcc311101e)) (q (w 0x31ec201c07b029a 0x7bc1fc878d0e7a 0xe84204840d074a 0x14342038c8d000a) (w 0x45a0f7c50b094e 0xafc3278147178e 0x57a229c63f051a 0x51c0afcb3b0df6))) (q (q (w 0x141c2058409074a 0x7bc0028453094e 0x51c3dd43a5874e 0x7bc1d383a508a7) (w 0x51c1268776874b 0xe940f783a708a6 0x2f9c06e8bfa83df 0x1c1a126c7770e52)) (q (w 0xcb468586650466 0x5cc00e824d060a 0x29340f583ab0dc6 0x141d081bf081a) (w 0x32340ba8ab1074e 0x1f1a00ec1ef0a1a 0x2ac449583bf1296 0x7dc185827b009e)))) (q (q (q (w 0xe843d887b30b26 0x8cc45b41eb8532 0x244418282e30cca 0xe965588ab51336) (w 0x7aa17cc42905f1 0x9ec14c804f074a 0xe9c00283a1037e 0x932027c1ef1256)) (q (w 0x51402b859311a2 0xa640f981f90f66 0xe843bb80dd0136 0x209c65f811c80af) (w 0x199418b80e70466 0x15c18288e91a16 0xe9c1d081bf009e 0x1e3a00ec01d03de))) (q (q (w 0x1b62027c01d074e 0xbec15d830f0f3e 0x1431f82bf0c9e 0x23b4196822d0f4a) (w 0x3234146834305ca 0x142c253850d0812 0x51c027801d074e 0x4ec26a4057809e)) (q (w 0x209c3ba860101ba 0x129c3d28b3b07f2 0x13c02b81470a16 0x2ac3cd404f803a) (w 0x2ad45588a4d0dc6 0x1b9a02bcc8d02ea 0x17f421486b719b6 0x2ae5588827062a))))) (q (q (q (q (w 0x1e3c002814700ad 0x1c9c4458bfa80af 0x1c24177845f01c6 0x2ac40028a4d0d8a) (w 0x10340558c8d02ea 0x6fc002850d191a 0x13c02b878f028e 0x741d383a1001a)) (q (w 0x59418587ea803b 0x21843bb87c70192 0x1b8c1d581730946 0x16ec048885f0352) (w 0x323429880050b32 0x129c2868409080e 0xe84027c50b0956 0x3244694057803a))) (q (q (w 0x2342f340ab85ca 0x53403d897302c2 0x1e34139835d0be6 0xeac0b980ab0e4a) (w 0x16ec048885f0352 0x12ac02b80050b32 0x101c204840d094e 0xe84286850b191a)) (q (w 0x101c2fc4057803a 0x1ddc13983b30a0e 0x16ec04883a70e52 0x51c00e83a10b32) (w 0x1f0a02bc057028a 0x142c20384a70946 0x2442dd85990a1a 0x4761dc878e8157)))) (q (q (q (w 0x741d080ab028e 0x28843d8401d80ae 0x2441dc877680af 0xfdc58e83c88157) (w 0x9c425185f1080e 0x33da09dc5bb0b32 0x34245c1416181ca 0x28144d18529034a)) (q (w 0x1324266800502be 0x7426787bb0f6a 0x1e320afc3a70f62 0xb020b2ca2117de) (w 0x5943bb87bb01ba 0x133c26383a102be 0x261c252415f803a 0x2ee451e87390c1a))) (q (q (w 0xcb446982fd0182 0x2cec42c82bf05b6 0x5ce14683210c7e 0xb94371817d0659) (w 0x204c0f3817586f6 0x133c26381731042 0x57c13d84c9099a 0x20520b9c005003a)) (q (w 0x2b2c0d2c5a51346 0x208431f89ed1772 0xc0c17f82031126 0xb94196829305fa) (w 0x130c287840b11da 0x140b984a70976 0x132426684cf098e 0x5ce13d815f003a)))))))) (q (q (q (q (q (q (q (w 0x1e0a0d4c0dd0135 0x172c18889a309aa 0xb6c19682fd0cde 0x2cec31f89ed10b2) (w 0x1b141198b5a83d7 0x6960d289a3140a 0xc440d281a90f05 0x129c287840b080a)) (q (w 0x1431f89ed03d6 0x2f4c03d873c8353 0x268c0be881b04a6 0x1c1c2ea8331065a) (w 0xdec36286e30e12 0x2244409809b0452 0x340d488210f1a 0x133c26380050742))) (q (q (w 0x57c00e84c9099a 0x111c0c1415f82e6 0x45c43a8be1178e 0x133c1d088610f76) (w 0x45e2dd828d0a62 0x277c25382db0a6d 0x5ce2dd863f10be 0x23b4172898902e9)) (q (w 0x45c0b9882104f6 0x141d085990276 0x7426484cd099e 0xbfc35f413b82be) (w 0x2ac0b9878c82eb 0x76a055c5990122 0x1ddc3dd818701ba 0x57c09d80aa8307)))) (q (q (q (w 0x2ae00e84cf0742 0x18fc26389ed0a11 0x1e741bd81a48277 0x1431f89ed0f36) (w 0x132426684cf098e 0x133c3d280ab003a 0x5ca0afc0ab003a 0x5cc3c741a98b32)) (q (w 0x2ac1d083b90b32 0x133c3d2415f82be 0x2ae00e80ab02be 0x57e1b98d250349) (w 0x1ec20edc1470f65 0x314c0ed815f028e 0x133c263800513da 0x2ac28284c9099a))) (q (q (w 0x88a0afc63f003a 0xd54664867d02c2 0xdcc69b839506b6 0x7be5f787b283d7) (w 0x3740f5809b1272 0x143d887770f6a 0x59431f8505098e 0x74055815f099e)) (q (w 0x57e05581470742 0x45a0f5c42b0db5 0x7ac33c411798a6 0x45a037c06f0d16) (w 0x45e0af801d0aaa 0xe8408b81d103dd 0x27b40ed411782be 0x51c08b41db8c7e))))) (q (q (q (q (w 0x9403741178156 0xdcc69b83950736 0x60c0a481db000a 0x6fc0af811702ca) (w 0x141426784c70742 0xe82012c01d0156 0x742678025160e 0x72012c0ab028e)) (q (w 0x2ac0a380250276 0x9400e84cf0f4a 0x5940a3878e80df 0xe84055802500de) (w 0x15f400ec01d099e 0x1be2c187b0804b 0x2ae00e83a103a2 0xe842c1804f0f61))) (q (q (w 0x2ac3dd84cf003a 0x941d387b30f1e 0x15d40b98558809f 0x17da055c04f003a) (w 0x131c19782490e8a 0x175c61389ed05fa 0x13c00e85750156 0xf3c2a540ab8c7e)) (q (w 0x15b44c9411787a6 0x289400e857504f6 0x13c055801d0ab2 0x14341c788a28277) (w 0x1e7440d84cf060a 0x59613d8bb682bf 0x32341c782f908b9 0x1e9426782770a1a)))) (q (q (q (w 0x244c0b381650f3e 0x7409d85bb02be 0x94055804f000a 0x60e18281f68277) (w 0x4ec3ba878d0f0a 0x2ac027801d0aea 0x24402b40ab804a 0x1bbc18840578b06)) (q (w 0x60c4c9413b851a 0x57c4a4801d0aea 0x2ac00e83a10276 0x2892027c04f004a) (w 0x741d0804f0122 0x305c1d0404f8156 0xe9c0374025804a 0x71419e40ab803a))) (q (q (w 0x47c149413b84e2 0x4ec3bb827b110a 0x2ac2dd891302ce 0x15c0a0857508ae) (w 0x941d0801d009e 0x13c0a383a1023a 0x962be881a803b 0xa4a027ca53005d)) (q (w 0x2ff44ff405795a6 0x741dc87ae8157 0x294c09dc04f023b 0x195c22c860682bf) (w 0x60e29489a314ea 0x60a0e2ca5b13c1 0xc1450281c5055e 0xc84147801d0f32)))))) (q (q (q (q (q (w 0x2d5a0c1c01d0ffe 0x5f4361868302c2 0x60c02741c585fe 0x21820afca5302be) (w 0x12fc44783c91802 0x60e2dd85990a62 0x20245188c0110e9 0x16ec2cc81830f5e)) (q (w 0x20245dc8a308307 0x12fc63a8b6c83a3 0x17745f98bc683b7 0x202451881d110ea) (w 0x16ec0c1832103b6 0x13c00e828d0b32 0xac42b1418382be 0x76c09d41d1932e))) (q (q (w 0x7820f5c15f009e 0xb9437e41e1803a 0x6fc13d8d370fa2 0x743cc81e10a62) (w 0x60c002815f009e 0x57c02781db03d6 0x60c04887808307 0x74027815f0afa)) (q (w 0x57e0af804f03b6 0x57c00e8a531001 0x15ac02f838682bf 0x195453941838ad2) (w 0xbc190828e83c3 0x7840f5c01d0276 0xad20f0c01d02be 0x9e435b88d916ce)))) (q (q (q (w 0xb6c10282a30d86 0xc14269832d065e 0x3b40c2871e83df 0x1ec5fd825d03ba) (w 0x5040a184a10e66 0x26c11481b103de 0x200c0af855501ba 0x7ac3cc81bf003a)) (q (w 0x78400e802f0276 0xc1c195409b94a6 0x4ee31f8c2281db 0x14b42e38a010d3d) (w 0x9ec41a81f90c46 0x1e6400e809b02be 0x743c089b50bca 0x26c296858f053a))) (q (q (w 0xbc08e894902be 0x154200ec15f0136 0x13a017c18d06ce 0x7604d801d03b6) (w 0x743b882cf0eb9 0x1dc462c8818809f 0x1ec204dc01d1022 0x26a08ec7b318b2)) (q (w 0x2a640dc409b985a 0x30b43d1415f995e 0x1e3204dc01d0136 0x1e143c08759181a) (w 0x1ffc606881283c3 0x15ec04241eb98b2 0x7be2538980810b 0x167c02782cf0239))))) (q (q (q (q (w 0xb3c3c7404f8136 0x13e04d859f009e 0x2cec087898d01d1 0x26c2cf84810762) (w 0x29d208ec04f0642 0x25843b98223860a 0x93622b87670ed6 0x7ac405827b0e7d)) (q (w 0x47402781e1049a 0xcc42148a88823b 0x67c0a38abb07ca 0x16cc04284c31782) (w 0x240c54f835106aa 0x1d6c0b7810f0f4a 0x26fc3cc879d0eea 0x12041d88005023a))) (q (q (w 0x13c190809b0b3e 0x21143b8404f94a6 0x26e00e8a36810b 0x26c4128c0d0f45) (w 0x21440389e30f72 0x13c422801d009e 0x744228818810b 0x4a4027c085009e)) (q (w 0x13e0278543003a 0x21620681450a19 0x1bb45f282750e76 0x2434267814f0436) (w 0x743c582f3104a 0x47600e8b0c821f 0x5bc2c38375063d 0x1adc4d888df0722)))) (q (q (q (w 0x133c0b7850d1352 0x7440e87d905ca 0x1e2c0b781650aaa 0x20940a3801d1022) (w 0x13c08787b9023a 0x9fa087c01d0ee2 0x7440e87d9099e 0x1ee404d88250f46)) (q (w 0x43c00e877113c6 0xcb204dc01d100e 0x1b8c69585730e0e 0x22b4204840b149a) (w 0x43e0a3829f028e 0x26e0278c290135 0x4763b983050eb5 0x13e04d893d009d))) (q (q (w 0x13c04d801d0251 0x18e41848662809f 0x1afc16e82928137 0x6ac64886b502ee) (w 0x1f4415a80e703ce 0x88a094c27b1202 0x11ec4644165899e 0x5260a4897e833f)) (q (w 0x169c2d2857f0abd 0x7ae2ec8a1283c3 0xb6c126c8db087d 0x9de01181c884bb) (w 0x6d213fc1991a35 0xa3e2b5856900be 0x11b426c82ed04d5 0x8f44e9426b935a))))))) (q (q (q (q (q (q (w 0xd5c2bc8aa4855f 0xb3e25c8bce8577 0xbb63d5801d0f59 0x2d3a177cb6d144d) (w 0x6e442642f396da 0x192c16d83b910ce 0x1df43ca827b0c9e 0x12e427f87ab1136)) (q (w 0x6e6167847f0c82 0x27b43f2885d0fcd 0x28cc3f342f996da 0x2db44f6831b0fca) (w 0x1f8427f82f910ce 0xb3c23f82ef08f2 0x1df2177c4b90c82 0xb3c23f82ef058e))) (q (q (w 0x50c55f42ef8972 0xc140aa872f0c9e 0x11fc0dc82ef0fde 0x1e5432084b9059e) (w 0x2de20aac2cf08fe 0xbdc32941b985ee 0x1df4006877e85df 0x74006870e85f3)) (q (w 0x556270815485f7 0x732187c3571549 0x5ea0cdc19b14fa 0x1a845c2431185d2) (w 0x1fec2c287f2862b 0x34560431b8eca 0x1894478431f95e2 0xfcc00b83888687)))) (q (q (q (w 0x1f4079810a86ab 0x11e40ae80170026 0x5744e484b90982 0xf14659407d88f2) (w 0x11e428f84dd02c6 0xb6c4b8435b82ba 0x27f41ab8aca86bb 0x127c1d1801b0b76)) (q (w 0x101c0b1835d0ca6 0x6c18a80988037 0x58c6598b6315be 0x57423c851f09ba) (w 0x32cc0b18a1906b6 0x57423c851f09ba 0xc5620b80e88037 0x147c0b184dd0036))) (q (q (w 0x11e40ae807d1966 0x32cc074841900fb 0x11e428f84dd02c6 0x196c00d416382ba) (w 0x10dc23c815d02c6 0x5c0798cb88037 0x11e4209851311ba 0x271a0b1c4b90982)) (q (w 0x1f21bac47902ba 0xdd400d843702c6 0x138c4d2807c8037 0x11e40ae84bf0b42) (w 0x28fc1ad407d8036 0x6e0ae801b00fa 0x21dc14282f5161d 0x27dc00c401b8036))))) (q (q (q (q (w 0x31ac07080fb0712 0x11e44f289ab17e2 0xabc0fc81f310b6 0x6c12d833b0486) (w 0x105c659407d82ba 0x1c8203ec07d0982 0x38c077871b107e 0x11e403e81071712)) (q (w 0x96c19d82fd10b6 0x2b0a03ec15d0036 0x96c157807d180e 0x1f600d847902ba) (w 0x220a07dc4dd059d 0x6c0ae807d0b56 0x6e23c815d1392 0x2f5a03ec6091485))) (q (q (w 0x28f20b1c5e306fe 0x1a4a12dc62509ca 0x113202fcac500be 0x164c5064285897a) (w 0xd2c1a68464855f 0x1e5c006879486b7 0xe3e00187ac86eb 0x743f143a185da)) (q (w 0x13bc07443a5801a 0x7417c43a789ea 0x52c35f43bf8efe 0xf1623c85228297) (w 0x11721e9c8ff06d5 0x135a1fcc4290912 0x13941a1441390ca 0x10a618288368833)))) (q (q (q (w 0xdaa229cb5916a1 0x15fc67f4459817a 0x116c5688d0a88b7 0x277a22ec1a1060a) (w 0x33c6a0445f8c7e 0x3212230c27b018e 0x31c02e4463884e 0x69c1bb856280bb)) (q (w 0x1286213843e893f 0xfcc1c444a3818e 0xf1627283c48993 0x29226ac3d10a3d) (w 0x135e1b483db079e 0x22d226cc4b70a3d 0x3cc45d45058c02 0x232c237450988f2))) (q (q (w 0x144e22b834d0696 0x1132291c47308a1 0x16544b2453788e2 0x54404945418c3e) (w 0x36438c409389d6 0x374151454f81a6 0x11fc1ab87e08acb 0x1dc03887188acf)) (q (w 0x1d403c871880ef 0x2fa406688c68ad3 0x2f42a384508adb 0x10f22cac2a90a8f) (w 0x165431845a390de 0x12042b28a230c32 0x30a44f0881a8b2b 0x27c407184210ffa)))))) (q (q (q (q (q (w 0x1ea4021810908a2 0x165414d8481171a 0x2ab43ab81088537 0x16042cac7a50342) (w 0xa6c4e8818d1036 0xa6e3b9848102ce 0x18c4306845911d5 0x61c0c2859d0902)) (q (w 0x1e343f788910536 0x7ae1bf81ea8537 0x115214dc29b1049 0x8744e144558086) (w 0x151c06d818f042a 0xa342258c2d0c1a 0x183422542158902 0x36c021844b88a2))) (q (q (w 0x59c2ca44598902 0x11640c989d11036 0x1656240828d0ee6 0x1eec2d3c0c10f41) (w 0x171c2c085948b8f 0x64c4e8881b02ce 0xa343b9821508b2 0x209210ac8250902)) (q (w 0x148a10ac2150a5e 0x85414d4459885a 0x169c50742158fde 0xa14538429b88fe) (w 0x10b427184dd11fe 0x148e42a87ba850b 0x30444888850f49 0x27722e3c1670b2b)))) (q (q (q (w 0x61c0c581050922 0x1e340a8813d0226 0x2f41aa81670536 0x1c5c05f83ff1606) (w 0x113c25b88ff0702 0xa14234860f08ce 0x11d4228804318d2 0x44e3f7842d0b8e)) (q (w 0x31a408984430f75 0x10b423a84510086 0x2612089c7ef0b8e 0x4140a0850f081a) (w 0x10c634844f094e 0x171c216847508a2 0xa1608988090fde 0x119c200849711c9))) (q (q (w 0x924203836d0be6 0x1dcc0e7839d0732 0x151c05e844f02ce 0x10c634854906a2) (w 0x171c216847508a2 0xa6e14280630fde 0xa6c03d8ac70e79 0x10b423a845106a2)) (q (w 0x44c40487ef0b8e 0x23fa089c28500c6 0x2c0c235849707f6 0x44c0128627050b) (w 0x1144227804318d2 0x1fbc216821508ea 0x10b414241138b8e 0x100423342858c4e))))) (q (q (q (q (w 0x185405f429b87fa 0x224423a8b00817f 0x44c2168193051a 0x11d408441938fde) (w 0x3cc0c9803f006a 0x10b4580403f8fde 0x148a0c9c4750086 0x35438b80750b4e)) (q (w 0x64c22481671122 0xfc02187ef0226 0x302a01fc04318d2 0x16542284113897a) (w 0x1fbc01f842d02ce 0x20fa01fc7ef08ea 0x743fe419385fa 0x1fbc10a803f0703))) (q (q (w 0x8561e18360807f 0xd8656b874f03e1 0x110421f83510dd5 0x110e27888fe87f7) (w 0x35e21880d7089d 0x3a2248c0ef08d5 0x12f624b83f507a2 0x147c20884b701d1)) (q (w 0x120c089883917fe 0x105c41c452382a2 0x1dfa292c51f0a4a 0x2e045b187831896) (w 0x149425385230efa 0x241a291c48302a2 0x3bc39045258b96 0x18ec39240ef81ea)))) (q (q (q (w 0x19542f486b88a93 0x291c4aa8b4312a6 0x25522cac4810c3a 0xa2e2ca828b131a) (w 0xbe22cac5230f01 0xbe20cfc28b033e 0x2592145c4570a5e 0x30343c2861f0b1a)) (q (w 0x1e341458759009e 0x67e22b82f9033e 0x12a43c18b9f0441 0x2eec3a5859d0c16) (w 0x115c17c85410f0a 0x67e3ba819f0eee 0xbe40cf8c03009d 0x3dc1ad419f88ae))) (q (q (w 0x1dfa110cb0301f2 0x1884317819f08f6 0x3a20cfc19f0efe 0x3ec4e48a1f1816) (w 0xbe620883148517 0xefa0cfc19f0b29 0x148c18ac78b08ae 0x11ee0368c4686b7)) (q (w 0x17c4254c5b3061d 0x6c3bf45238b96 0x9d444f435b86b6 0x1636140827e8a83) (w 0x24ba2a0c5410a91 0x67c3c5454986da 0xf122d3c3cd0b2b 0xf161908781115e))))))))) (q (q (q (q (q (q (q (q (w 0x9d43c2847b0e49 0x9d62ca82491152 0xf163c084170789 0x1c9431d83570a55) (w 0x16542c483d10836 0x1254054848e8837 0x1b0433a8c3b058a 0x1acc63082030d02)) (q (w 0x1dbc62381cb0d56 0x1e1c3bc8359071a 0xb161b881a10b12 0x1b9c56480a90cf9) (w 0xacc1628a4b0882 0x180c2fd860106e2 0x157c6558563093e 0x172c2eb87850342))) (q (q (w 0x1de43c185bd0bea 0xb161e085890f0e 0x106c16283570a81 0x9d42d3877f078a) (w 0x1e343ba85950b12 0x167c2918a44858b 0x2a4429881bf0f0a 0x17c21acc5890c52)) (q (w 0xae21b8c5d70b16 0xbf43228355166a 0x19bc33488330bea 0xdb421943c58c4a) (w 0x32ac2b180e901c6 0x6841e285cb0bba 0x16242df83710f0a 0xd643c14371874e)))) (q (q (q (w 0xb141d386ff06e2 0x18942ca877504ea 0x9d62d3877f0f1a 0xb1613085ab161d) (w 0x2dc234849d0c35 0x2ec30d40b38166 0x113c2288499050a 0x14b4313842d0166)) (q (w 0x2de31381ea8167 0x2ee47f85bd03e1 0x1c8405980b701d2 0x14b43ac856f0312) (w 0x28bc2ba87d50b12 0x45405f84a48167 0x112422388ff09e2 0x15f42c182c9085a))) (q (q (w 0x62439080f7016e 0x16243ac85750ade 0x2cc51787d50a5a 0xe0c077846a8167) (w 0xe2205fc6270e42 0x194207bcb6117da 0x19043c0818999f2 0x1df20f5c1db12aa)) (q (w 0x11e423f877f0006 0x145c28c828a850b 0x12f41f9813286b3 0x11d42624371877e) (w 0x13fc1db83d106e2 0xd643c04371877e 0x32b21acc3bf06e2 0x22c18985ab0b86))))) (q (q (q (q (w 0x1ddc07981370272 0x5040a281470e4a 0x12f425384070a1e 0xf44074849b077e) (w 0xd6450f878112aa 0x16ec1b08758826f 0xd663ea8a2f0b12 0xd86562805f070d)) (q (w 0x1814213827f056d 0x4de09b859486e3 0x339a099c4c70265 0x83c54285b90ba2) (w 0x192a1c3c5390a7a 0x5441454389897e 0x67c3c583bf050a 0xf1654e8b56874f))) (q (q (w 0xfce27884f701d1 0x119a177c5c905dd 0xd0a20dc0f307e6 0x2532223c5dd09ea) (w 0x162c05b444986a6 0x10242588506816f 0x11ee3bc8a8509a2 0xdf40bc80eb1779)) (q (w 0x1b84358869b0eea 0x12434386830cf2 0x11141ce83950052 0x12bc1e38605084e) (w 0x83c23d839f03a6 0x115c3bc8bb10a72 0x1e2c2c18a4b077e 0xb0c33141d3833e)))) (q (q (q (w 0x197c1f783948587 0x23ea1cfc4d10812 0x24c40e986010962 0x1c404f41d38f06) (w 0x29340a081450e4a 0x114c29e820f150a 0xf6c3c28529154a 0x2fc39083c1079e)) (q (w 0x273406a835106d6 0x11d44aa844f089a 0x1de40e9877d085a 0x1e2c1df87830b06) (w 0xe9c3c0409f833e 0x1e2c3c18583013e 0xbe428d409f833e 0xa1450f84e5059e))) (q (q (w 0x2fe0cf878b077e 0xd0c2ef88b314a1 0x67c3c5863f077e 0x1e341df828589f2) (w 0xb3e0cf878b013e 0x1e2c3c684f9077d 0x2b9437f42f9833e 0xefc31287770bd6)) (q (w 0xdae0cf878b0f1a 0x24242d18a4b1751 0x142c28783e90816 0xbe41b58147074f) (w 0x129c4aa877d1262 0x1e3405f8781059e 0x1e0c2c18779013e 0xdf204fc19f0f16)))))) (q (q (q (q (q (w 0x2fe1ca839d0092 0xb3e26884090a0d 0x38217cc3bf0b29 0x3d4081810b08ea) (w 0x1d417c800f002a 0x189437f4015829e 0xdae1c188c281c3 0x1caa1e7c0db1429)) (q (w 0x10b41e7872101aa 0x34ca1f7c0f308ea 0xd6c3bb447b81b6 0x1d643c2877508ba) (w 0xfbc07a807506d6 0x1e321adc475085a 0x2c2a1adc35b108e 0x1441b6872101aa))) (q (q (w 0x130c1e784f70836 0x2cc031842d12aa 0x4cc04240b388ea 0x1c845bf80550e4a) (w 0x2cc23d88a101aa 0x2ce23a835b0f02 0x116405e849707a5 0x15439080d5164a)) (q (w 0x1ba41e7846b05b2 0x10b4059878b0c42 0x1dda059c0f308ea 0x269c04f413390aa) (w 0xfcc27b835b8986 0x1c921e7c475085a 0x129c3c083d39276 0x113c5078141029a)))) (q (q (q (w 0x16ec0f543ef820a 0x30141ad809f01d2 0xfbc06d80d50e42 0x4cc182845b0eb2) (w 0x211c3c687750166 0x189c3c2846706da 0x11d421683cf08d2 0x189c23440b381e6)) (q (w 0x2ce05985948267 0xcba0f5c0f906d5 0x90c4784205840a 0x90e31f866d1166) (w 0xa76296858f0539 0x8e21adc0f310a9 0xf8a10bc2cd042e 0x15540d2403b8076))) (q (q (w 0x8e62638512834b 0x1d92166c4c30ca1 0xf3e3b1836b801a 0x1df43c580030efd) (w 0x1fb400687fa87c7 0xf6c1ea803a87df 0x242201dc3df07c2 0x36c1da43f386ae)) (q (w 0xbd42a2441b81aa 0x7c462a8ad688b3 0xdec449445b8b76 0x3c4091445d89a6) (w 0xad404082b681e3 0x48e21a87208103 0x20c223dc4bf0b41 0x11e42b3448f897e))))) (q (q (q (q (w 0x10d621a8490892b 0xaba248c5831259 0x189c11042af8c12 0x12662d28cf48443) (w 0x118224ec57f156d 0xd141b84461800a 0x1e5c5fc87ac868b 0x8dc14743718ffa)) (q (w 0x137a252c5f30ad6 0x8dc2b544bd8c8a 0x134e31186111242 0x14b437281871199) (w 0x144e2c4875a89bf 0x1fcc28bc00d0fc9 0x1eac00687ac8a33 0x14ae54d81c88a47))) (q (q (w 0x277a29ec0d90551 0x12922a0c5bb1436 0x6340c3825184a2 0x7c4489852d0c4e) (w 0x165c60444a58b16 0xb5e0a182d68a8b 0x135627384d5138d 0x157e006801d0fcd)) (q (w 0x22271c4e31451 0x184c30483ad055a 0xab600e87628013 0x8561cd82150731) (w 0x8921cdc4e109b1 0x684416422582b6 0x2d540e244d98afe 0x23e454c8884838b)))) (q (q (q (w 0x10bc25b8bd889c3 0x159e124887c896f 0x3c22b7c2db11a9 0x109c07f4595829a) (w 0x167e222843f084a 0x13442b9829f08b9 0x2a9222ecb69028e 0x1a8c64245a18aee)) (q (w 0x109421383ab17ba 0x161c1ce45a38c0a 0x1fcc206835700da 0x16ae4ad82b48b4f) (w 0xb6210fc26d043d 0x165c5a145b981e6 0x13362668b1a8b7b 0xb0e37187110585))) (q (q (w 0x1e1c22e81471499 0x9d222ec77d0ef2 0x2cc17c42758caa 0x8ac117856285f3) (w 0xc560cf83148ac7 0x10f41ce840b0b45 0x80c0b38a1d06a2 0x6842c48c470396)) (q (w 0x27401d80e88b7f 0x1b4392808b0d7a 0x3cc18985bf00c6 0x1d643ba87790f0e) (w 0x115c0cf878b0efa 0x1e142588cdb05de 0x1cd430886350c82 0xb144478b6d0a22))))))) (q (q (q (q (q (q (w 0x9d43c681d30b76 0x345201dc7590efa 0x167c6558ac9018a 0x172c3c2849f0342) (w 0xb1416785f508b6 0x74c25381370b76 0x1e1c2c4814f0076 0x9d43c687750ef2)) (q (w 0x67c3c587590efa 0xf8a01dc78108ae 0x1d6401d81378b12 0x1e2a01dc19f0f16) (w 0x4de0cf8759026e 0x180415b8b2f0ac1 0x1a0213ac6050842 0x11743ac42ef8606))) (q (q (w 0x293c17e807e87c7 0xb6c4ef809e88bb 0x1e3431f844708ba 0xec3bb813707c6) (w 0x1814231403b8f02 0xee17c803a826f 0x16dc3818699026d 0x1ddc13889c085f3)) (q (w 0xbe4104821317f2 0xec2fe86610b96 0x1dd40e9853108ae 0x8263c080b30efa) (w 0x112436087030b69 0x1e1c0e985310412 0x22f4167877d0ef2 0x3fa0e9c7810166)))) (q (q (q (w 0x3fa104c0a9153a 0xae415a81a70506 0x152c2be85270412 0x212c1a885990592) (w 0x23ec21f843d0f06 0x1df401d87750f0e 0x23ca104c19f0f16 0xe541cc840b0042)) (q (w 0x156c4fd87848427 0x238a164c19706da 0x1e1c1ac857d0782 0xbe60cf878b0ef2) (w 0xfcc10982c90f05 0x12c07f859f05f2 0xacc15a86610466 0x82430285fd084e))) (q (q (w 0x22f4167877d0f0e 0x74c3ba87810166 0x74e1dc803a81ff 0x3fc3ba83050eee) (w 0x1e04059877d0962 0x3fe0cf878b077e 0x1df2104cbef0eed 0x1dfc3c080b316d2)) (q (w 0x1e3401d8209062a 0x6a404f420981fe 0x3fc3c6803b088e 0x27e3c083150efe) (w 0xffc044812308dd 0x131c07f878d0c4a 0xc543bf80ef0412 0x48e11389f48113))))) (q (q (q (q (w 0x1e3407489cf0865 0x3a618a877f01fe 0x2d7c07483df0509 0x3fc3c680890246) (w 0x2944b983150efe 0x22601d807b04e6 0x29404480390205 0x53401d827300f6)) (q (w 0x2cc3be84b107a6 0x249c3c083150efe 0x1dfc059877d0962 0x6f2044c781062a) (w 0x22407780790302 0x5413880e103e6 0x1e3401d809f0eee 0x131c18a877f01fe))) (q (q (w 0x51c3bb40158412 0x563c0801503a6 0x11e4145403b82a2 0x540cf878b077e) (w 0x152467f40158076 0xee18281a10afe 0x1c62044c3ff139d 0x2f7204fcc1101a6)) (q (w 0xc5c32f82e907d6 0x17f421283c311a6 0x141c0668915088a 0x232c04f40b38962) (w 0x1cc42428b7b16fe 0x18a42858141028a 0x27e3f884b1086e 0x14aa070c15d08b1)))) (q (q (q (w 0x13a44e240e98332 0x19bc10b85f481df 0x2bc427485dd0822 0x16ec4ef84b90982) (w 0x5207fc63f16da 0x162c14741819046 0x67e31185d70a5a 0x6a60668a3f0fc1)) (q (w 0x6f63cb82db11a6 0x116c17e8ce90fe9 0xb144478bb30672 0x74e0de87970b76) (w 0x74c3f981a9195d 0x6a63cb827b0eca 0x6a60d481bd1105 0x2bc20decc270fe9))) (q (q (w 0x520e9c4b90982 0x2c6433041f385ea 0xaa2104c3050342 0x84e18982f50316) (w 0x85e296858b171d 0x18e414083090595 0xa1600e8516844f 0x2962145c2d303fd)) (q (w 0xa0c2c6428f89ea 0x92461b8aa88593 0x8c45b842cb9666 0x8c613d883f056e) (w 0xb4e3fe800d0fdd 0xbd63fa800d0fcd 0xc3217cc6f50029 0x157c3fa430d8daa)))))) (q (q (q (q (q (w 0xd661d287f0862b 0xc321dfc2850fe5 0x116c5b6430d8d7e 0xa7614e82af0787) (w 0x1a0a157c3650025 0x79c0be80e70052 0xadc6388293052a 0xd9613d80051202)) (q (w 0xa5c1e9c04b08c1 0x9ec1828a771222 0xad41e982b287bf 0xb2415c43d384f6) (w 0x29b2164c005056a 0x285c0af43e3882e 0x5bc13d800501d2 0xfae0798a7882bf))) (q (q (w 0xcaa1ffca390029 0x13c3f244598456 0x118e3f9845d801a 0x2e3224fc3570ec5) (w 0x3082274cb010c32 0x37e53480df08aa 0x104e2d683f10825 0x17642ed847b18f5)) (q (w 0x14461a98bdc88ab 0xe8a177c2ff05dd 0x14fc32744dd89ba 0x14ae37980148a2f) (w 0x1d922a4c4ef0745 0x1586298804f16c6 0x15862b08b63079d 0x17c41fb853f1331)))) (q (q (q (w 0x2eac2dd82c50bf2 0xfde2b087690b2e 0x23c22b0c8450029 0x189427a882b07fa) (w 0xff42f5851687fb 0x743b28625085a 0x1dcc1fb87710c7e 0x3452f876487fb)) (q (w 0x1dcc1fe876309eb 0xfdc156877087fb 0x1d8c23a876509ea 0xff63b983fd09ea) (w 0xcda27ac4fb0b35 0xe8a28bc33b114a 0x2dc04c458d81f6 0x158c383459b970a))) (q (q (w 0x1d922b1c07f065e 0xb0a2dac7630006 0x1522161c4090a02 0x189422382431676) (w 0x152600182ac8813 0x16de3b58b910ee1 0x302a2dfc7cb1869 0x171e4e483a30982)) (q (w 0x7c22e4c4171189 0x19aa2e8c5bb11fe 0x2caa2e9c5df13e6 0x13bc07b45d9829a) (w 0x13dc1d140f7876e 0xa261448014876f 0x8b44408b970529 0x1fa22f1c32d0662))))) (q (q (q (q (w 0x38453945e5803a 0x145a2f3c45706b2 0x32fc24c45e9829e 0x26c68583170332) (w 0xbf42aa84cf193e 0x1fbc2f483130402 0x179c001801d025e 0xee42a44201825e)) (q (w 0x156c46f42018402 0x522a4cc9f062e 0xa8400a417f82fe 0xa9615280148543) (w 0x52151c2a30029 0xa9c00a40dd81ba 0xaa61548014854f 0x52069c0d30029))) (q (q (w 0x61400a40d981b2 0xa1e1438014830b 0x52178c2f10029 0x62c00a4187830e) (w 0x6360c680148317 0x6520c7c28d031d 0x27c400a4195851a 0x179e4ea80148ab7)) (q (w 0x52303c9450029 0x26ec00a461b8d22 0x18c64f480148c3f 0x5231cc9ef0029) (w 0x2b9c00a465b945a 0x4600880148cd7 0x52337ca410029 0x2f6400a4671959a)))) (q (q (q (w 0x1a4660f80148d17 0x5234aca350029 0x91400a46898d12 0x15c62b88014848b) (w 0x5234bca230029 0x31e400a469f8eaa 0x1a8e66780148d43 0x52163c2c70029)) (q (w 0x75400a42c18582 0x246048801483ab 0x52352ca110029 0x1bbc00a46ad902e) (w 0x15962b280148d67 0x2aa35bc28d14e5 0xbc00a40ab851a 0x1ae663d8014805f))) (q (q (w 0x52135c26b0029 0x25c00a40d781ae 0x1af64758014812f 0x52360c28d10a5) (w 0x225c00a46d5971a 0x137e26f80148daf 0x8fa25bc4b70029 0x129400a423f851a)) (q (w 0x12966108014851b 0x5229ec53d0029 0x38400a409f813e 0x19ee33d801481c3) (w 0x522a7c54f0029 0x85c00a42138426 0x13a62748014842f 0x5206fc0df0029)))))))) (q (q (q (q (q (q (w 0x231c624401588aa 0x2e443f3435f86be 0x11e407b44558fda 0x67e0cf87f481ef) (w 0x6a60ab81a90cf5 0x199a354c6a90675 0x12a432646678612 0x15ac4ca84228c9b)) (q (w 0xd940be84588847 0x9fc618868288b3 0x1b6606d895e8ad7 0x1b8c03f829f1a55) (w 0x95446b46db828e 0x2e0462c845c8dcb 0x1d8c2418b630fc2 0x298a22ec7ed00b6))) (q (q (w 0x15fc1b982b30c06 0x4ec3f746e98342 0x1eaa09dc2fd060a 0x1d8a09dc13b0402) (w 0x11545138589053a 0x1f9c3f082010fce 0x13bc334420188aa 0x3202322c6250c8a)) (q (w 0x19a65d98a61181e 0x115c1d2853505d9 0x98e13185f48dd7 0x3452377c60f0549) (w 0x181421382b7078a 0x1bd62c38b088de7 0x7fc3d6826101a1 0xaa4151818b050e)))) (q (q (q (w 0x3463d681f301ba 0x11b628b897d08d9 0x2e0237dc6ef0c5d 0x1c0e3f886ff8906) (w 0x1fd45888bbd0ec9 0x1d92385c27b1722 0x1c2c3f98b0500b6 0x3042a787970906)) (q (w 0x22c44e5810d01c6 0x436007848309fe 0x2aa2385c48318a1 0x38c435471185ca) (w 0x1fca390c27b056e 0x3042a786ff0f6e 0x43402d87650e16 0xd5c61c410d801e))) (q (q (w 0x112c37d87e1192e 0xcc2418b910fea 0x1e43b28037006a 0x13fc08687030fe6) (w 0x1d9438887968067 0xd63fd805b0fe6 0xde24180dd09d1 0x436241860f0c5d)) (q (w 0x112e325809303a5 0x1824225857b0951 0x153c31787f30eca 0xdc3f0810d0daa) (w 0x120c5c887f500b6 0xce3fd80350066 0x9ac02d82cb0ec9 0x22c43f98b910fea))))) (q (q (q (q (w 0x13fc01987ad0f2e 0xce3fd86ff0ff6 0xf4a01ac2ef0ab9 0xde13d8295060a) (w 0x182401b82db0c99 0x1fd42bc874b1112 0x10dc4cc87f31722 0x2cc434b40378ff6)) (q (w 0x1cc42038402821b 0x43430d85030a1e 0x1fcc01b84b1028e 0xcc3f8874b1332) (w 0xde3d684370ff6 0x1fec01b852f0fc1 0x19ea01bc3b90f2e 0x1d945c887f519d2))) (q (q (w 0x18ca086c7fb006e 0x9ae2cb89990d5e 0x534398825511a9 0x1fec2d38c8e8597) (w 0x1ff446b87968807 0xcc3f884031192 0x53c3d682550282 0x1d940a687310ff6)) (q (w 0x100e3fd826b006e 0xb6c5a18979191d 0x112e31f89df0b2e 0x18fc225831d0fe5) (w 0x1fec5c887f50ffa 0x1e5c13d80370eca 0x1fd43cb81a11222 0xdc3b287fb1722)))) (q (q (q (w 0x112e16d84ac863b 0xcc3f884ad0f2d 0xb6c1ff44a98ffa 0xcc3f884b10952) (w 0x2e443fa87650b02 0x1f8413587f306ae 0x1fec18e80370ac2 0x18fc59f82f88953)) (q (w 0x9ac35684a90c3a 0xde3fd831d006e 0x1d9413c8bbd0f2d 0xbe60b382a484d7) (w 0x145c3cb82fd0219 0xde01b87ad0806 0x18a42bf819f0635 0x8d4480410d8eca))) (q (q (w 0x9943fe419f8466 0x255c07186a88467 0x1fd446981a10182 0x98445482db021a) (w 0x1d9418c833b066e 0x60411987fd006e 0x2fdc30d410d8ffa 0x12ec2618af108be)) (q (w 0x9620c0c7e110be 0x1c642ca87310b12 0xaa436b8167031a 0x8ce01b80d101ba) (w 0x34406e82cb020d 0x13f2130c23305b6 0x91c09e81810bc2 0x65c17e81ff0116)))))) (q (q (q (q (q (w 0x1fc16881150492 0x10c434481cf0396 0x3c4081871900c6 0x16240a48731029a) (w 0x232c130847f0fe2 0x10dc0b3821d031a 0xb6c01b80d101ba 0x8643f840f18466)) (q (w 0x24ec3f8411588fe 0x113c0a08151094e 0x1cc412a8115020e 0x60646587190b2a) (w 0xd9c01786490d45 0x129415282890302 0x8cc16d80f10c72 0x752017c0d101ba))) (q (q (w 0x282c30d40f186ce 0x42439881150492 0x3c4465871917f6 0x19c42b882db0ad2) (w 0x3740178765030e 0x634465402f81a2 0x165412c873081a3 0x59c0c682890e32)) (q (w 0x162416d82a90546 0x49421f40f1806e 0xb2413f832f015e 0x21643fe8797060a) (w 0x2dfc242809303a6 0x724036806b0e62 0x1f043fb8167039e 0x1f842c482db0c52)))) (q (q (q (w 0xb7c2a780c1006e 0x74c32740af85ce 0x18a45bf84850126 0x2b5c3fa4115806e) (w 0x454398806d188e 0x2bc15087970c2a 0x153c01b802f05b6 0x306c24240af81e2)) (q (w 0x1dc0438b7f022b 0x2bc12482550e62 0x18a4078854f01a6 0x402057c02f006e) (w 0x61c33886310b32 0xbc16d80af0eca 0x21c45c8370815f 0x51c17e87310fe2))) (q (q (w 0xcc419581410286 0x153c46585670642 0x15a40c380af01b2 0x15a42b340f18ae2) (w 0x772080c1870ae2 0x1cc2092c2671572 0x2bc07181250dee 0x9e43cb85710ad2)) (q (w 0x61c07882a5050e 0x235408141258202 0x2bc0788101024a 0x232a078c5710ad2) (w 0x1a4c3fe4101801e 0xadc3fa8305032e 0x9e4071826b056a 0x1e5c080854f054a))))) (q (q (q (w 0xbe2068c0d101e2 0x18c03b81cb0512 0x1c408a41018206 0x4042a7808716fe) (w 0xd842c487f50342 0x1cc43fe814d09ea 0x92412a82fd060a 0xbc3148331065a)) (q (w 0x3c43b280af006e 0x1454051411581a2 0x6dc11e8237027a 0x186043838500c2) (w 0x48c041818b0aa1 0x27405184d707aa 0xdc417e88b88107 0x14b404182490656))) (w 0x51c3f8809300c2 0x3c0438b7f00e2 0x3c40578321005e 0x7c14101a2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,67),(4,9261301474976778084557),(5,1108005919353659542),(6,712789),(7,567041220874217363173473157153),(8,1026939476591665204),(9,119860593524869),(10,1076487319634739252),(11,119860593524871),(12,119860593524883),(13,15101255873),(14,14295179351),(18,1144040757646008425),(19,869299194305134752),(23,1031441976706908212),(24,62871669684270893737582734),(25,123709420404822),(26,2150183025642303247206571399487492),(27,14362280022),(29,4503229787092090940668270696914985),(30,140200686092464),(31,139649050722388),(39,125358621130839),(40,999917878961578119),(43,148569127168390504817866457094),(45,16711950505),(46,14647097636781151133702),(47,140203236565127),(52,35738289045525),(55,1026926276277772352),(59,963850594338021462),(62,1130522268155822230),(63,53330676531260),(64,88859811125191751070040070),(66,6510329873),(68,15436669071),(72,15369314356),(73,15101190279),(74,4058752127205888040982),(75,990909030104334388),(76,125355600846953),(77,69825297080375),(79,67707741649870019202031668),(80,62871669742819887916654734),(85,39216871107069651019518920144668917813),(88,8194355953691415560143200380420102),(89,314468810091798112895806922805),(91,127008962699471),(92,6198678032995603456040),(93,8523427206229543993549),(94,972894631594926228),(95,98531291680774055686422596),(104,8449572639098131718196),(105,10000425012),(107,990910679572701236),(108,10000310324),(110,14295408692),(111,990910679572586548),(112,15101075508),(116,3837170492802037260324),(118,571992890830880815),(119,1148541614534811808),(120,8449572648993736368180),(123,9408947489559142949079),(125,123709756735703),(127,1148543814162104406),(128,35560094444209831258408697191412867110),(134,7896075746245157240887),(135,38387305919405099762327593),(137,1013428677710028960),(138,69218898766746373713199136),(139,1044961022799651021),(142,1144006668691431464),(148,144296673280162957671179105701973771796520),(151,17114652865),(152,571992890830938144),(153,8523395679932775022742),(155,10256777061285279285303),(157,4685793755538747309118899263889463),(159,90713400713236),(164,436884902009708561),(165,973052911028459847600014983206),(169,1044961022396866728),(170,123709755957332),(175,32040371597466399528099881),(176,14647106643980540108804),(177,9408884439714182652111),(178,4685936918815998222391),(185,9408884438606012751904),(186,118780872779649556926545964),(188,10773132750418941878276),(189,10773348923201055662084),(190,14905446628856175190060),(191,95119098552372),(193,74357719601440902302318798),(194,92919806599220),(195,125905424130100),(196,9224435007319624392766),(197,125905692565556),(198,125905155432500),(199,774711505958502453),(200,864770299802558528),(201,105007051874326),(202,1026915284114505781),(205,38387896246718663948828679),(207,61026586763311),(210,311992023466418580665611681858),(212,123709421002838),(213,10847144907794660253702),(214,936860884424458385),(220,14765531309),(222,1148535565475168342),(226,144296839149656702550584573363150118862852),(232,33249297426088228964261943),(233,1013431426556215382),(235,53332018733109),(236,441403896880578610),(237,125909182619817),(240,544994385696464934),(243,454899300049502253),(245,1040450275608510599),(247,121502545199169),(248,129757876101316),(249,12953559092),(251,70126220505421030774784055),(253,51131653275669),(254,31435797989182994966487072),(255,12483674284),(256,7896161332778408509495),(258,292768064733552672),(260,4685968447310448222249),(262,136902083084340),(265,1031430430358929460),(266,97926828761958441661038596),(267,127008962355252),(269,120959232606368),(271,12483698833),(272,1040453574210543748),(273,4685936917166730780727),(274,1013428674756771985),(275,571990141984759834),(280,17614360195764928077464281604348329988),(284,9076766438458326548575),(287,1040457422769291317),(288,7674714826159017828488),(289,140204243140828),(290,120960709206068),(294,414377898989232148),(296,40878588668249656953003796924999204996),(301,140202833797310),(302,851230912812589076),(305,1071986467646333073),(307,102266461036689),(314,609133602643964089856338354214),(315,3837138962656239099909),(319,2150098843603716459575852614696964),(322,125352446558295),(323,12550823988),(324,12013690932),(325,138001394286764),(326,71939794170730649237487668),(327,9408956492909435781240),(332,4685941425714630418487),(333,1076479072627450006),(334,127008962674857),(335,35737148137504),(336,103366039732276),(337,103366039601204),(338,97867541938228),(339,846774597487591476),(340,103365100077108),(341,1035947774888738918),(342,756671263690883112),(343,1031444175261311109),(349,59380540940373),(351,17114562733),(352,140202631921716),(353,21103969149531304502127684517634867266),(354,15369511089),(355,140202632511540),(358,1126029663510569148),(359,69825498677327),(361,139652339761278),(363,35738288988177),(364,9076770979996205965462),(374,963875881494413376),(375,14352044306644888641580),(376,12685107252),(377,1126030213736079492),(378,126458200227942),(381,657599221734514775),(390,32038895686787773938122796),(391,486445941273698389),(392,88255274455431388676268036),(393,12953575596),(394,126458199482470),(395,69825297276990),(399,981902380739707084),(415,80273342496835),(416,262463237818372264576912883718),(417,140203706269911),(418,2150145892881106406623418683408388),(419,216060880781411),(420,108311694327940),(421,109411205955716),(422,116008275722372),(423,124804368744580),(426,1035947775090065607),(428,123159664599136),(429,118761685786760),(430,103909553528885),(431,454910295165534213),(432,1148544913942167758),(434,262473816915472123455556984870),(436,116561924366468),(437,117659019157544),(439,14905446628855638204448),(440,9371909865323597627440),(442,14363033654),(444,9371972879436846129237),(445,6510190624),(446,12027736550504854511622),(448,1144031967391498361),(451,172881887584471195191372177407473497948218),(452,137454793007317),(455,7896071221203576725568),(461,1013430327178862752),(463,4686022491057880162372),(464,963875881494577216),(465,981897982156013608),(466,123153423269975),(467,257522057127387094764858392608),(468,58830852235349),(469,15053020595190753755202),(471,112709740839044),(472,14698610901),(473,51130982113313),(474,113809252466820),(475,8228229759804418359336),(476,1581225),(477,120406322233476),(478,4058752127208035639337),(479,125358687854692),(481,137454457495764),(482,3837386691972967055367),(483,468429892288651341),(484,1031445275242774697),(485,118479379365666524575940649),(486,66526292647977),(487,117661972627496),(489,3173222820734921252885),(495,38386567995586860485615652),(497,8302016732800856096832),(501,118761685901510),(503,136353804877944),(505,486445941139406933),(507,136902151045160),(508,51133398310982),(509,1031371049415385108),(510,106114147401768),(511,56823350899569048402034740),(514,17114579119),(516,9408830387721688383528),(521,172883715272945590596384958716261238841399),(524,140203706294487),(525,117111881113734),(527,8818012098223959105577),(529,609138438975003867262011965606),(532,572017630178107414),(537,1148538315932745878),(538,1108004270018969747),(541,123709555024007),(545,8449613206687674122437),(547,17114521807),(548,53332018872397),(549,851250155071479863),(553,468430992672677956),(554,116556286443604),(556,67128163972646423129277604466977529900),(557,127008962748628),(558,8301989662267911340087),(559,17114636476),(560,25995041347460474903633926),(561,125358688239716),(563,999917878962077846),(566,1581216),(571,16711950551),(573,123709890871380),(579,140203236507820),(582,9076843046387410395302),(583,121510330744928),(584,544991085953859592),(585,135255031472338),(586,1013429219948675141),(588,4095636594410358423596),(590,4464607518426269147177),(591,954855486757838888),(592,50583239294995),(593,50583239565331),(598,572010483352567863),(603,123709756710964),(606,140203236532443),(612,126457864577158),(614,53332153065504),(617,77078282337941882249027756),(618,1013428677844246688),(620,4464575975085928947734),(621,311992929939422362203222278210),(622,68010305569566948811145256),(623,70126220964851420188672052),(624,32038969437732522441342982),(625,1013430876934693071),(641,53332488495121),(642,6936444201607616946244),(644,15101255878),(648,21103644591358426182450996003482296364),(649,92367097765942),(652,125358688600164),(654,8302025743299115614368),(657,117661972824128),(658,140202833592431),(661,17114521652),(663,16711852201),(666,15101075625),(667,8302025743299115630788),(670,103365099954228),(671,995412629463040040),(672,125907236257956),(673,16711950549),(674,136904567431383),(675,8597155632980245651604),(676,38387195238944507204976679),(679,963852242866847796),(683,4501505510174120886311),(684,126459139006569),(685,118211795779636),(687,126451958202455),(689,8194355954599475128040161968373792),(690,117110606282804),(692,963863238788849750),(693,551275048792398485342395976227019240390660),(694,46733808115765),(695,103914653884464),(697,571992889958408224),(710,68010047315149916877422632),(712,512560070679870683213390626860),(717,968387730613411945),(719,3911124121526621863942),(720,544994935452770372),(721,21103644581454906052675932435790618668),(725,391851654649405462),(726,572024230267854903),(727,17114325164),(728,121502544961553),(730,7896161319035788394536),(731,92367030632488),(732,1108004270019068111),(734,140204444524760),(735,8302003224198446628904),(738,8781695134059420057773),(739,68010121106634756729339944),(740,123709958062285),(744,1040457422635442382),(745,9408965512754483560623),(746,1648386740299874350),(748,972859992817410181),(753,17614096554156082120668584334258864148),(754,66527634841684),(755,846723464693317684),(756,1581246),(757,140204242903229),(758,463918594066292758),(771,97868145918004),(781,12685000756),(783,972875386785407028),(790,140203303690433),(792,124807187562548),(796,124805576818740),(797,468427692124217361),(798,8412728728488490213564),(802,140203706245335),(803,1148553160883421371),(813,8117540287058696765492),(819,21103644531930654356122563617545666566),(820,123709488275644),(821,17114177588),(823,1026941673937371188),(825,103908211408944),(826,1751936540138848260),(827,53332018872340),(828,1769950938648330244),(829,1581108),(830,1787965337157812228),(831,414377898519330836),(832,1751958533056086060),(833,1823994134176776196),(834,4464566976134823452713),(835,1842008532686258180),(837,1013430876733325364),(838,1004372540053184550),(839,140202632142911),(840,123709488275508),(841,140203236565158),(842,81922609545268),(844,3186967),(846,3252503),(847,1121523864859607092),(848,972895727750635572),(850,140202833838132),(854,125356876300340),(857,17114652724),(859,1144041305388277813),(860,14765375540),(861,15101239441),(862,1121513419298078772),(863,1769972931565568044),(864,851272699623800885),(865,1783483730447679532),(866,14499618272979467206722),(867,1819512527466643500),(868,1842030525603495980),(871,1067410293070004260),(872,14794766178158820032578),(876,1031445275444158597),(877,21103644608691097889752363336064270377),(878,3318085),(881,14942340130748496445506),(882,4685765758937326682129),(883,14610298737421724516418),(884,4464575984432247660585),(885,6235544485251137568832),(886,1117014217918627960),(887,135800693096500),(888,3318097),(889,17282053276055325211179734345282011140),(890,454914145603887140),(892,80273342496875),(894,16616688747296235092697038377055305734),(895,16711983329),(896,756685010740740136),(899,1819512527936528430),(902,1026900988382969956),(903,954843394345042004),(905,7305658333200229924999),(906,864771401797632064),(907,1143994578694602878),(908,963850593599782998),(909,80273342496822),(910,1035908187637710950),(911,1008886589873487968),(912,68010047013370248936464422),(918,3984965149812410720297),(922,14765531310),(923,124809335267502),(928,123709823770784),(931,81917978796085),(932,17114521663),(934,9261310487120478986302),(936,9261373532570748764310),(937,17114800360),(944,3837377668281373466665),(957,2150098844208105591415719610859524),(968,118760477474949),(969,2150098844208105591415721020260358),(976,35737684967444),(991,1117012568181407864),(997,959359089606967336),(998,972894627433259077),(1000,47832917008403),(1001,77077211823232327721869353),(1005,1116972980930379896),(1007,1144039658134085701),(1026,51131653275696),(1039,5922721126019523290836145675747332),(1043,56631157776466),(1044,126451958226998),(1047,56631157776406),(1054,1062970472835752084),(1055,34088551882774),(1056,17114693852),(1057,32989308690452),(1059,17114521813),(1060,116558367064148),(1062,130306355789908),(1063,16577822940),(1064,123709554868360),(1067,495453140528439366),(1068,17114562748),(1071,17114636508),(1078,1148554259388268664),(1080,127558718603460),(1081,17614035657403322253988199937570127876),(1084,572024229194113079),(1085,120411020501188),(1087,3837386676580274069545),(1088,292763115857379348),(1090,30240126828564),(1094,1116974629257904180),(1095,15369732284),(1096,1143996227424780340),(1097,262470492037476332793191841836),(1102,3579051173861910544396),(1107,2150190453584585897409895756611588),(1108,140203236270257),(1109,14765629628),(1113,137453718986926),(1118,69825498669118),(1119,130857454837968),(1120,999920078253867162),(1124,17114800344),(1127,35737685082132),(1129,32989040254996),(1132,571992890495352870),(1135,572010484829143110),(1139,108308875313222),(1142,35737685065760),(1143,53332622712849),(1144,140204243271902),(1148,32989040255012),(1149,55531511914578),(1151,1031444175731146949),(1152,34088551882790),(1154,76774980764684476340158606),(1155,140203706294462),(1156,3984965149814021595204),(1159,3837377660034230853670),(1160,571992890495377446),(1161,129757876101284),(1162,53332018872373),(1163,69822679752751),(1164,454910295165706260),(1165,1148555360443678935),(1166,1026926273861558336),(1167,130857454665901),(1169,1071984268556165296),(1170,140204243165391),(1172,55531511914516),(1173,51682885427219),(1177,125350030385206),(1178,4686022469615054348320),(1179,97311141642272),(1183,4058752127206357917734),(1184,140203236532431),(1185,127558718603428),(1191,1031441426817859781),(1192,53332622876704),(1198,53332622442513),(1200,9371909852130196578344),(1201,29140078370836),(1204,1008928926910283980),(1205,16712007895),(1207,140202833592495),(1208,46733271162933),(1210,9408848406518781608124),(1211,83016819294246),(1217,9408852908468806017232),(1222,17114800335),(1223,972895731307806868),(1225,1144039658134380649),(1228,16711983316),(1231,8707908164911004885168),(1232,936844940499099784),(1241,468430992404308006),(1244,15369470139),(1249,12953551024),(1251,1013428677844271264),(1252,1013428677844263072),(1253,118757994446981),(1254,990910679573217413),(1260,571987392802971689),(1261,130855843791021),(1263,16779092156),(1264,56630687973398),(1266,15101239489),(1267,549493036716564530),(1269,108308875313160),(1270,140204511650014),(1283,554003234286264358),(1284,129757137567867),(1287,1013428677710069908),(1291,391843407506776071),(1298,125352446599222),(1301,1148541614803321039),(1309,1148544363783618662),(1310,140204243140798),(1311,15101239456),(1314,495452590638030889),(1316,463926292661051433),(1317,53332421550148),(1318,69825498669088),(1319,17114521790),(1320,140202632470718),(1321,1843413),(1322,106115690905654),(1323,121502545199136),(1327,17114521793),(1329,3837386691973973729321),(1330,12953567420),(1333,74961370777932934717407352),(1334,981897982156210240),(1341,1117010915222388856),(1342,69827176046639),(1343,123709756727450),(1346,4021795574921199894572),(1349,32038895664264827462058000),(1350,2287643990610569142309),(1351,490934144717955118),(1352,140204243214558),(1354,110621398517228526578941998),(1356,32038969464754120205443078),(1361,1148545463832150192),(1362,486445941273698372),(1364,454896551404675113),(1365,468429892825489444),(1367,4021809092317285990449),(1370,69825297129531),(1371,4058752127206894788649),(1374,468430992873545735),(1375,103908211408928),(1378,140203236565190),(1383,105011884277854),(1387,15504023716),(1390,58830852235332),(1392,698225990771489792647470661644),(1393,1002768005627685544232784904196),(1394,17114300589),(1397,106114684608672),(1398,14905446628855839596585),(1400,981902380337037398),(1401,53332018831392),(1404,129757137567931),(1405,55528894382085),(1406,468430992873914404),(1407,463926292258414633),(1408,8412688192243149996164),(1410,454893802491289620),(1412,468429892758446116),(1417,77078097870501145153880262),(1418,122408425186410819356295234),(1419,119688342092277903713206338),(1421,53332622827552),(1423,31435797966661147397955637),(1424,34088820334630),(1425,1004420928631717972),(1428,1004420928095387712),(1430,15503990999),(1435,3837386668332997222436),(1436,118211661054084),(1437,17114505421),(1438,936844940499099788),(1440,6493974569610130817159),(1443,468427692862636064),(1445,38387232159450402621153321),(1449,3837386691975785865248),(1450,463906499438460975),(1454,144296838723723621971026709771024144056324),(1457,2040023),(1458,131407143190700),(1460,53332622876737),(1461,1013428677709955220),(1462,16779092188),(1463,16712122593),(1465,1044961021390258340),(1466,17114800353),(1467,1067410293070250052),(1470,17114456236),(1474,126455112474729),(1475,463901001746030614),(1480,2040039),(1482,1117016417478754424),(1484,1035933475532513344),(1485,56631157776469),(1486,9076770979996407218326),(1488,8781713125361339580448),(1489,17114800357),(1491,616561844095923172157820411945),(1492,4021795574921199894565),(1493,16711983324),(1494,10810269458237556883522),(1496,468429893161099300),(1497,129757473317052),(1498,436899747497435168),(1500,17114456254),(1502,463901001544704022),(1503,1108007568621101266),(1504,105557210349621),(1506,137454792745133),(1508,81917643251765),(1509,999887088542466111),(1510,2150098845719631841347876782391300),(1511,123709958095064),(1512,75323526398020),(1524,46733606690866),(1525,46733606707253),(1527,17114341545),(1531,17114456239),(1532,571992890830938160),(1538,999917878962151559),(1542,38387195238940657437827113),(1545,4685936901221664596009),(1546,57180980633668),(1549,1013406682913554568),(1550,17114439868),(1555,17114652862),(1557,71939646349011352927617092),(1558,16712007893),(1561,127558449995952),(1562,123709488275604),(1565,123314344747336099095494722),(1567,118211795378312),(1568,3911173669917072728105),(1569,463926290647785513),(1571,4464575966839121977352),(1579,13758931132),(1580,463926292795285545),(1581,463922444504588329),(1583,33539064520742),(1584,468430989786751023),(1588,1144032512986611838),(1590,138004078911657),(1593,8117549293713027989588),(1595,14315123789751604518916),(1599,13429698115552707969092),(1602,10256777048639016419346),(1607,136903760986196),(1608,252559716987521837668862312452),(1610,130305819713668),(1611,8412679160296561352741),(1612,792726454156722215),(1614,140204444598494),(1618,1008926177124515936),(1622,1062972671590498492),(1623,454892702778335252),(1625,1013430876867526849),(1642,292763115857453076),(1646,81917307691044),(1648,382836208453361669),(1650,55531042127892),(1652,463904850171043881),(1657,144297005627753958997277645950011090026500),(1663,38387232159441056772317225),(1664,17114652735),(1667,3837377684775725506565),(1668,3837377684776531107872),(1669,572008833883758630),(1670,53330676531248),(1674,3173137230899041058820),(1675,69826370871355),(1676,53330676514864),(1680,10773132750418941878293),(1681,19647332235249081842475045),(1684,262474118076930293647676858374),(1685,14905541226988472623148),(1691,468430991934283783),(1693,972894627567829125),(1695,2398355985748178935849),(1696,212945636320753039272520499204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4c3fe874d0785 0x73c3fa83270b16 0x4040b381970342 0x1dc1448589054a) (w 0x3c43b2810300c6 0xdc01780d10282 0xbc007854e805f 0x50c398400f822a)) (q (w 0x3e3cb8115001e 0x3c017c67b0f59 0x13414180ea801f 0x15fc43f88d90572) (w 0x1b0c24c869d0342 0x19540864061860a 0x1de3d68797029e 0xe8a041c00d0559))) (q (q (w 0x2e1404c859b0176 0x16fc0288850813b 0x14623884e701e6 0x14602880830ec9) (w 0x1982057c0490d0d 0x13c41db40bb833e 0xe641a8898e81a3 0x3c6082836d00c6)) (q (w 0x276041809d0ec9 0x1dcc20484470a7d 0x4742b1876a8203 0xfac371862706da) (w 0xd4429f8b4705b2 0x11d4216855b048a 0x51c526865506f6 0x1443b3876d01e6)))) (q (q (q (w 0x43604187650ebe 0x434172811d0659 0x1443b381470caa 0x14604187650202) (w 0x1d9423a83b10139 0xc4c09a409d8106 0x3d42358059029e 0x1824179884e80b3)) (q (w 0x1f2c06a811900b2 0x113c22689cd03f2 0xec421681b90e6a 0x274028875d08ea) (w 0x2f4202cc0830eca 0x53c1f5810506da 0x106c4c7835101e6 0x16429f84f7180a))) (q (q (w 0x11d404e80510eba 0x2e2028c0830eca 0x11341ec864b0c6a 0x13dc06887730a7e) (w 0xfdc3ae84c709f2 0x1443b88473085a 0x1884239842d177e 0x2f3a02cc0510ee2)) (q (w 0x12fc028877108fa 0x90c2ee853e8107 0x1443b8861d193a 0x13c52b8baa813b) (w 0xfdc3ae81470eca 0x2744b080510ee2 0x20e041876700b2 0x18ac04ec597009d))))) (q (q (q (q (w 0xfd420085ee8173 0x165c2dd8bab0a7e 0x13c02887710106 0x210a028c0590eca) (w 0x2da43b1405985ba 0x184c249408380a2 0x20c3b3864b109e 0x1d8c00687650b76)) (q (w 0x105c26e408380a2 0x11e4659851f1392 0x15545c285b502ba 0x1d741fb877100a2) (w 0x2cc3ad40d18106 0x1d7c3b6888f03e6 0x2ce3ae80510ec6 0x20e04180d10ece))) (q (q (w 0x20c068c85f0ee5 0x189427282428107 0x1ae2080c051079e 0x30cc45f823f0476) (w 0x1634296858b022e 0x343b280b708f2 0x20c3b580510ec6 0x1d9c5b480b28107)) (q (w 0x34402887630106 0x2ce10188f88107 0x2ce2086c5d70ee5 0xdb41be846f008a) (w 0x456313855508ae 0x1dc402384290a25 0x51c44e41179722 0x44433e801f0042)))) (q (q (q (w 0x1443b1875f014e 0x110405480ea803f 0x11bc3ad84210852 0x45c00f87010706) (w 0x155422b80bf072e 0x54c3ae8d170c4e 0x1a9c34d86e706a2 0x1b1436f81150da2)) (q (w 0x10c07983690782 0x132c2dd854b15ae 0x1443b1876d0ebe 0x20c26384d10a5a) (w 0x17f408e8660803f 0xd4400f8501087a 0x20c32a85bb0a96 0x54c3ae80510ec6))) (q (q (w 0x7e086852d0b96 0x12c422280cd0519 0x7c296854b06a2 0x7e2dd80510ec6) (w 0x152c2a6804304a1 0x189c29680510b76 0x16b431a8b6c8087 0x4063ad81010ee6)) (q (w 0x1d9c080801b0eb9 0x7e02185cb003e 0x1ad41a389e70d89 0xacc15a804b0356) (w 0x40636f80be8087 0x1cd200fc58b003d 0x8ac339410d8452 0x18d450385bb0ca2)))))) (q (q (q (q (q (w 0x4343ae83070cc2 0x43600f876b0b9e 0x47433086350311 0x102c1ca41158caa) (w 0x814196411786a6 0xdb408b8893028e 0x1d7c3b680f308de 0x1d8c3b5857d098e)) (q (w 0x197426884cb00a2 0x4663b886130c12 0xa0409b855711b1 0x2c5c34e81190eb6) (w 0x3cc237836d022e 0x1d7c3b686090c26 0x1dc42be8457098e 0x195c02887630ed6))) (q (q (w 0x45432e81890cba 0x466066824c822b 0x223c25882db03e6 0x1d8c04181150eba) (w 0x1dc42be810d00a2 0x16ec00f876b1756 0x2fa430283fa821b 0x241aa4115819a)) (q (w 0x11e430984650a36 0x1d9c5b6884f0c82 0x20c26385bb021a 0x8ac5034009803e) (w 0x24068401f94fa 0x26028876306d6 0x2425c81510b8d 0x1d8c006876508f2)))) (q (q (q (w 0xd4c5d6408380a2 0x346016817b084a 0x12e480804b107d 0x277c2dd85d30c35) (w 0x129c0a3850f080e 0x18fc04187670012 0x1d8c00687650c4a 0x19541fe875d00a2)) (q (w 0x334172824c821b 0xff43ae80510ec6 0x24253810d0caa 0x47602e859e821b) (w 0x245422282cf01a1 0x33433f824d0416 0x129c298875f0eda 0x1d8c04187670012))) (q (q (w 0x346086877300a2 0xaf462f81a70085 0xc84175875b03da 0x1443b1875f0eda) (w 0x34ac49a87068087 0x1db4021875d028e 0x4ac0a0846c8087 0x84417381110eba)) (q (w 0x344298804303d2 0x109c2fe86050b3e 0x1b4436986a70dc6 0x19dc212844506a6) (w 0x2425382cf0eda 0x1443b180830ece 0x10e3af810d0ee6 0x5040a3846d0eb9))))) (q (q (q (q (w 0x4460f48111025a 0x1d6a091cd2b00fd 0x1a9c02181110b46 0x109c21283530da2) (w 0x1d7c3b68677088a 0x2425382cf001a 0x4343b980830ece 0x4e2021c0510ec6)) (q (w 0x51c24d875d0426 0x2bcc4b484c50282 0x2407980d10782 0x343b280830ece) (w 0x11b2004c0510ec6 0x4463ae80d1829e 0x49619789170e0d 0x2da418284ad162a))) (q (q (w 0x1d6c0048111028e 0x1d7c3b680430182 0x4343b980830ece 0x402004c0510ec6) (w 0x33c1af40438d8a 0xe7402486748107 0x5e41e381170d56 0x1260148427150a)) (q (w 0x18d42fd8b770ca1 0x111402488fa819f 0x1265258909059e 0x12bc1cf82c30085) (w 0xc3c29c83f30bf6 0x3ec2e340439496 0x2642bc85b68203 0x124204cc0090ed2)))) (q (q (q (w 0x1d8a086c39d07ce 0x402088c051001a 0x4443b2847902a2 0x127c04c83a68203) (w 0x12c400487690ebe 0x1d9c0a380510ec6 0x334024412b8202 0x10c5848929041e)) (q (w 0x1d741fe849f0132 0x4043b384b10256 0x1443b1875f0eda 0x2608880090ed2) (w 0x6a2024c4c11155 0x12fc3a04051801a 0x13fc375409982ae 0x6c02881a90642))) (q (q (w 0xb4c32e88268203 0x127453187d30c02 0x13ac08080090dd2 0x6a410083730afa) (w 0x44604c801b00a2 0x6c028845d0401 0x80204cc0990222 0x4462be801b00a2)) (q (w 0x44400d81db077d 0x4462c485830012 0x4ae3df8b910555 0xfbc5ca83c902a5) (w 0x130425c812a825b 0x15d400481530b02 0x4d40ed8998826b 0x118a096c575025a))))))) (q (q (q (q (q (q (w 0x4b429a80090b0e 0x44604c81110036 0x4b6006845d08a9 0x184c32088ff0155) (w 0x16ec4478b6d0c22 0x3423d812d009e 0xfba055c0990066 0x2ac0ae805b147e)) (q (w 0xea440640ab8036 0x138433382d2826b 0x394073884d1082 0x21fc26c815f046a) (w 0x4041b98009093a 0x6a423d82010fd2 0x264002801b00a2 0x3844f280ab0222))) (q (q (w 0xc404781fe80a3 0x15ac3634031875a 0x61417d408f800a 0x1a5415182a90512) (w 0x11ec6394099801a 0x3404c81550126 0xffc28285e68133 0x2643f040ab86ae)) (q (w 0x14641f785830156 0x184c345409980b6 0x26604c84bf0c9e 0x1ff2055c5430f71) (w 0x1eb417e830512de 0x22c60d40e180a2 0x924398807b01cb 0x384196832b0286)))) (q (q (q (w 0x14430d82db0f5a 0x99c07240e18132 0xbc400e872f00f6 0x892072c00d0c36) (w 0x1cec44683ef08fe 0x10ec34a82248203 0x4042a184830e5e 0x396006814301ca)) (q (w 0x37c06b843b0699 0x35e25f847f0d16 0x54430f8849020d 0x2dbc21d860f0d2a) (w 0x3406b83ef0906 0x13b420240d781c2 0xb6c196830505a6 0x35c00e80e50c36))) (q (q (w 0x2aa04cc09901c2 0x3404c87ab05da 0xfba04cc05101c2 0x233a055ca5300b6) (w 0x12543f08b6b0182 0x20f206bc35106ae 0xf4a06fc4bf08fe 0x1f8402e86c305fe)) (q (w 0x16cc46780c101be 0x2d541e280d70b42 0x9ec0f380050a52 0x1442c183a10132) (w 0x37e05587f7077e 0x1442c18beb0741 0xa44367865081c3 0x12c64840e585b6))))) (q (q (q (q (w 0x1ff41b883050456 0xe241ec8af11282 0xc5402883a1000a 0x1ad418181748203) (w 0x1c0548081107e 0x5dc080400784f6 0x1c8407288f9000e 0x184c218842f0ad2)) (q (w 0x12fc23f8b6b141e 0x6fc06080e10fc2 0xe8406b87f703ce 0x233c13d80510b06) (w 0x160c1d0809904f6 0x37c05583bf00a2 0xac421589e08103 0x95a06bc005038a))) (q (q (w 0xcac0b086cd0286 0xdcc06b85ab065a 0x116206bc00516aa 0x4ec02581290d06) (w 0x5dc06b8315000e 0x1446988f906ca 0x160c1d0827b03ce 0x342f2801d00a2)) (q (w 0x160c1d0808105ca 0x14404c80ab077e 0x12fc31e4007837e 0xcc027812c8103) (w 0x11ec42c4033800e 0xf840d640999282 0x1cbc20e8b3d0bea 0xcac0a0824904aa)))) (q (q (q (w 0x19bc35c82db065a 0x3402883a10012 0x87c4ed80308157 0xb5c208872f02b6) (w 0x1ab400a80ab08f6 0xc5409d80510742 0x242c483bf18b2 0x57c0068033000e)) (q (w 0x242c4800d0bca 0xc60198007077e 0xb745558a8f011d 0x20c39680e9018e) (w 0x24640f38aa9163e 0x1fdc004827b192e 0x134248408386ae 0x15ac34181c7068a))) (q (q (w 0x49c1b78b0911f6 0x14173811f05be 0x2ae06580c50b12 0xe7408683c7081d) (w 0x1624378868300ce 0x2a3458440c786ae 0x2bb40be81210502 0x93c12a80c706de)) (q (w 0x32c0628589000a 0xbf45dc81d2818f 0x31c1b8832b0d4a 0x1fdc055808309fe) (w 0x242c483a1077e 0x20e0198051000e 0x201418182ff011d 0x2abc0e3810c811f)))))) (q (q (q (q (q (w 0x2ec429c816b011e 0x180421384251a0e 0xd5c0418ce5088a 0x1401887f70fc2) (w 0x242c483a1077e 0xc60288033000e 0x20e12a86bb0e61 0x11fc51f856f0101)) (q (w 0xe84018801d0106 0xcc00380090b12 0x5418a400780a2 0x2134374841d0bea) (w 0xbb400e8249064e 0xa8200ac051001a 0xcac15a82db04f2 0x311c0b383150276))) (q (q (w 0xbb400e8015039e 0xc52018c051001a 0x9ec41f8bbd0276 0xce0068589003a) (w 0xcc0a180310e5d 0xbb42c480070a62 0xc600e8051001a 0x311c0b38ad70629)) (q (w 0xce2c48007039e 0xc9c00a8d2309c1 0x14019824b0652 0xbb42f280070a62) (w 0xc40738051001a 0x540a1872e802b 0x14400682ed003a 0x162c1de8314802b)))) (q (q (q (w 0x10742fa85f90b96 0x92412a884d0e5e 0x162400e80070a62 0xc6028800d05da) (w 0xc5427683730fa5 0x74182813b05a6 0x14400682ed0b12 0xb9c0cc881e8067)) (q (w 0x1a0c35b86b10e0e 0xc5403580670132 0xcac374801505b6 0xc401987d1065e) (w 0x14c427f80050b12 0x3417685e5000e 0x14f426f401580a2 0xb6c04c86b7030e))) (q (q (w 0x13fc2c7813b0656 0x14400682ed003a 0x277c636847a8063 0xcac019c2db111e) (w 0xbb400380150012 0xb4a040c051001a 0xbf418281d10a4a 0xc541b980810107)) (q (w 0xbb400e80070062 0x540048051001a 0x15f414e83148063 0x7414e4081803a) (w 0x1413d86fc811f 0x23c18a8d370122 0xc9c3e883290a62 0x5400480810062))))) (q (q (q (q (w 0x14400682ed000e 0xbb400e80828063 0xcb2041c051001a 0xc541b980830066) (w 0x240408031011e 0x1c02882ed002a 0x1ec0274015801a 0xce18580ba8063)) (q (w 0xdec58a8b1b0755 0x13e36386c9149a 0xe741ca8021015d 0x20625887948043) (w 0x20e2aa84b108a9 0x23e00982af16e5 0x10a048c629006d 0x178430d404386ae))) (q (q (w 0xcc412485f5022a 0x6a43d681d30822 0x1e5a04cc2db0b76 0x105c29084c710f2) (w 0x19043a08af10157 0x1f8404c8b6d0c6a 0x3fc3fe81a90f5a 0x2ac3d64099947e)) (q (w 0x18d407f87fd0352 0x1d0457840ab96da 0x2ae5b686410156 0x1cc40d681190c35) (w 0x13040e984110286 0x28fc3f080ab094e 0xb6c0d487ad0132 0x454007409982a2)))) (q (q (q (w 0x2ecc3f081a90f5a 0x15b204cc5bb0132 0x1c3cb40ab86ae 0x1dc3fe40af8132) (w 0x31e0f280088177 0x22065c2710011 0x136c28540d7830e 0x185415140df95e6)) (q (w 0x2094012800281c3 0x1d603a800881cb 0x22073cbef0011 0x16c00440ff8b3a) (w 0x345b1803680b7 0x14bc04e41018c52 0x30b43148b63006e 0xee462c8008813b))) (q (q (w 0x11543ca89990fca 0x18a45b18037013a 0x22a449141018202 0x162c56285d706c2) (w 0x10e458f8760821b 0x44634283571232 0x246a08fc0090b0a 0x2f12090c63f0c4a)) (q (w 0xf7457841278b86 0x51c38f4129892e 0x1e5c00e8374825b 0xf4c025859e826f) (w 0x4ee2cc88708273 0x114208fc11f0e19 0x1c3c23a871b19ba 0xbec38c816f023e)))))))) (q (q (q (q (q (q (q (w 0x243868349069a 0x50e1a58508823f 0x24020a9c0510e35 0xcf417e80fd1932) (w 0x59c14a82db14ca 0x1f6c08f8271110a 0x30433d827b0202 0x16ec09f855082ab)) (q (w 0x1c6c4c780c102aa 0x1f6c00e871908ea 0xd241a7867b0202 0x1c6c3a3898e827f) (w 0x4fc38a834908ea 0x684488871682ab 0x2405c871b0c3a 0x1efc095852f0902))) (q (q (w 0xed40aa8719003a 0x4fc38a83af0776 0x1c6400e87da8173 0xd2405c855b0d7a) (w 0x4ec38640b9869a 0xd3c2c485830012 0x8e4567412b8692 0x53c3048635004e)) (q (w 0xeec05c831f024e 0x9e0fa83b5075e 0x1c5c01381d70e29 0x1544360818f08be) (w 0xd241a7813b0b76 0x9e08f80b90e1e 0x47e05c81d70e1d 0x9c08f83b90e29)))) (q (q (q (w 0x1c545f5871a804f 0x1c3c013871f02a6 0x9ec4bb40278172 0x9c5b187be823f) (w 0xebc1dd80b9063e 0x2d8c18f4027876a 0x2e41da83af0776 0x4ee00685e4824f)) (q (w 0x3da09fc4f71809 0x160c1f940f78c4a 0x7e117801e82a7 0x34520aac16d10e5) (w 0xa2c0704157800a 0x22070c6150c0e 0x5fc004415b84d2 0x57e137800882bb))) (q (q (w 0x220b0c5990011 0x9cc00441758b26 0x5ee12f800882ef 0x2203dc07b0011) (w 0x1cc004407980f2 0x5fe0c2800880e7 0x220c0c1af0011 0x6cc00441858362)) (q (w 0x6260ef8008830f 0x220c7c1dd0011 0x6fc0dd400983c6 0x67e0df81b48333) (w 0xc7a0d3cadd070d 0xebc1da83bb0286 0x11240d341438172 0xc5c55a86650bf6))))) (q (q (q (q (w 0x69e182835710f2 0x83c542812d15e5 0x8e4313871d15fa 0x1c6c02181a7182a) (w 0x329429587171496 0x1c541ab812b0286 0x9c19f86f90cf6 0xed41dd831f001a)) (q (w 0x2e4387870d075e 0x19ea021c1270fb6 0xa040304127804e 0xc1446c8d0b07da) (w 0x14ac38b8cff0412 0x6840e4824f18c2 0xeec18f800d0df2 0x15440b383af076a))) (q (q (w 0x1c740b081270e2a 0x1f6c05c870f03e2 0x16ec2a585750b2e 0x10c013834f0692) (w 0x3f406340278e36 0x2e611e819e8087 0xd6207ec04702ad 0x2052093c457002a)) (q (w 0x1eca095c81d1722 0x31a096cb910202 0x5ec0ff414382b6 0x1345e6419f82b6) (w 0x9a026c2b71202 0x4e00c80170026 0x1e7200cc42d0a6d 0x9a0d3c797105e)))) (q (q (q (w 0x1d41ad41ab80ea 0x6c659d8ca4835f 0x4f20d9c0791a75 0x156a044c4670112) (w 0x1a3401d413d86ce 0x6d607f86328077 0x4414480d70549 0x120400687e28023)) (q (w 0x31643cc41b5836a 0x6de0da8b911002 0x6de0db8ba30ffd 0x5040a686e50e65) (w 0x38c2f641b9820e 0x1f8c24080dd0372 0x4043d78799001a 0x20245c88801036a))) (q (q (w 0x2e9c3cc41b9836e 0x6d40db88090372 0x201a0dac1010f5e 0x22120dac1b5074a) (w 0x2c82015c02d0056 0xb61278aed02fa 0x1d4a0dbc0731681 0x13bc0d841b981fe)) (q (w 0x2a2a0d8c48f0486 0x9fc48781cb00ca 0xba417084e10186 0x2aa40b78caf01d2) (w 0x17aa032c27b15f6 0x14ac1ac40e98c4a 0x186c1e885d28377 0x18fc2e08c1d0c96)))))) (q (q (q (q (q (w 0x20046748798837f 0x13bc52889ed05fa 0x1ffa0e2c63f06b2 0x3343d0816f022a) (w 0x7146528b3b0fc6 0x1ebc0dd8359088e 0x189422381b08377 0x1f8c05587fe8363)) (q (w 0x4543d783590362 0xd640d887e30f5e 0x29b42ef86448157 0x111c31281bf0c36) (w 0x4643d5411581d2 0xb6c25384bb0233 0x117c08a80e910be 0x29b459d81188363))) (q (q (w 0x217c16d84a70362 0x117c08a80e9088e 0x334258867e822b 0x64c528411982de) (w 0x2ea20b7c4f901c6 0x14a415d8afd08a6 0x4862eb81208327 0x14c0ff815d018d)) (q (w 0x131c62d40538302 0x270a0c0c3730fa6 0x1e40ca41b185ee 0x24040cb80090312) (w 0x267c22d888e832b 0x97419a41c58b76 0x12c40e2819505fa 0x1e940ba8437019a)))) (q (q (q (w 0x65606581b10cf6 0x1e457580431601 0x31c0c4842d08ea 0x32c01f87ef15ae) (w 0x1502021c19502ea 0x111416d881306a2 0x22140b3824d1252 0x65633d80cd0962)) (q (w 0x9c0cb811f0365 0x47e23a8c3f031e 0x63e20689eb131d 0x1ec013873d01aa) (w 0x9408f806300f2 0xfc3f78475035e 0x32c02187a5032a 0x162c0e240438cf6))) (q (q (w 0x315c2a040cb858a 0x19fc16d8167195a 0x33440985bb049a 0x46621b81190962) (w 0x47e0ba81850919 0x4a0cac1a1127d 0x311a0d7c4c10972 0x30aa036c06d04aa)) (q (w 0x176c08f817b0a4e 0x1443ca411f82ea 0x16ec14640518f56 0x260c51583e28363) (w 0x154a0d9c47901ee 0x134a0e2c16101ae 0x73e2eb8aa3123e 0x622077c0ef0025))))) (q (q (q (q (w 0x2724009405380a6 0x1d403c80268313 0x1e61c787aa80eb 0x1e5a0e8c1b50fe1) (w 0xf4a0e9c7950006 0x292c0c941d585fa 0x75c295813683b7 0x5ce0b0817283bb)) (q (w 0x1fcc579835703b5 0x5cc5f5852b0fea 0x51c0ee8003000a 0x2fac295800e83b7) (w 0x7740ed8559001a 0x76624581d883b7 0x1b8c17f81fb0161 0x9ec0f381d91126))) (q (q (w 0xb745478aa48163 0x215c196832f0716 0xd0c51e85cb05fa 0x2c4287850b098e) (w 0x14a45a98d09078a 0x1ef43f481730fca 0x15f413d8b550c4a 0x1f9c2958795028e)) (q (w 0xfe45da40b183b6 0xa142948d09034a 0xdcc32a8173099a 0x1f843de81470afa) (w 0x2c60ed87e70162 0x10cc295816f0f1d 0xf0408b8a6d06da 0x24743d88a4b0326)))) (q (q (q (w 0x1e43d38447022a 0x2c43d587b30afa 0xd4571823080f3 0x14aa058c2ff02fa) (w 0x15f400187f10156 0x1e603c87e31002 0x11e407b85c90025 0x3de31284e5124a)) (q (w 0x13941218925035d 0x3dc03c41158c4a 0x1e400680af01ef 0x170c0d78652822f) (w 0xb5453f416f888e 0x5bc2ef801303fe 0x96c20c84470092 0x5be04c80068093))) (q (q (w 0x3dc3f080150f29 0x1e60738079022e 0x6ba024c0e90091 0x5740a140e9888e) (w 0x45e277801281ef 0x217a0a1c4f30025 0x48403c415d88b6 0x4a439b818282e7)) (q (w 0x5dc2fb85f1082a 0x160c08f88ef0e62 0x57426387f306ae 0x343f88c2711e2) (w 0x1e40ba85d70c46 0x47e0b9852302e6 0x73c0b184170025 0x12f427289ed0c22))))))) (q (q (q (q (q (q (w 0x4a4006816e8253 0x47c094800d0f2e 0x18b208fc07902ea 0x47e08f807902ea) (w 0x111c0df86450025 0x2c4a0aec5d70253 0x61400441638c46 0x1c4a004c17502f6)) (q (w 0xe0c0c3807301f2 0x56c0cb842280e7 0x16bc27d84f31202 0x188c61388f105fa) (w 0x1e5403c81750bae 0x67c2e240f9823e 0x13b4323848702c6 0x12f40ba85d70c46))) (q (q (w 0x1e407c86b2823f 0xdb43a8866c81f3 0x2e1c3e982fd01c6 0x1dea071c62519d2) (w 0x3cc2ec405d80ba 0x58e13b81cc82b7 0x3e20b9cc271001 0x294409b417d8b12)) (q (w 0xb6c4ba88588307 0x1e640a381830662 0x297c3c7418385fa 0x340c18077030b) (w 0x61e2c481d28307 0x2ada0c9c67b0f1d 0xe4c1c6850d07e2 0x128c19284411876)))) (q (q (q (w 0x2d740ab805d084e 0x7240b486c30d92 0x2e1c0d0804703c2 0xc0c17f8005188e) (w 0x45a023c27b19c2 0x18945288447037e 0x45e1778c7680bb 0x45a023c57f008d)) (q (w 0xc0c17f86bf0796 0x45c1058d18822f 0x6840e48023008e 0x6f43fb857f188e) (w 0x3e417e8655001a 0x1da011c7490306 0x8c023c00d0e92 0xa0c05482b68047))) (q (q (w 0x1ffc2f5845e8153 0x17462086250156 0x3e400681730fe2 0xbf40c180231006) (w 0x8c17e825a8047 0x1fca02ec00d0f2e 0xbd452280ab8132 0x96c48385cb0bae)) (q (w 0x3402e80f905fa 0x4443cd40238046 0x3e419582db08be 0x293c2d7866b0046) (w 0x195452a878e80bb 0x14aa02eca4f00ba 0x172c0ca880b0222 0x18fc07c834313da))))) (q (q (q (q (w 0x2e208bc45f09f2 0x45a02fc69300be 0x174011832b05b6 0x33a452f87b28173) (w 0x45e3128a9101f2 0x1ecc1a185cb0329 0x45c0ae80f90cf6 0x8c08bc4f90c4a)) (q (w 0x1fc202ec0b900ba 0x8c02e80771a1a 0x45c03b40238006 0xc057405d8006) (w 0x6ca05cc0230172 0x18fc02480e913da 0xc05c807709ca 0x8e07c85890046))) (q (q (w 0x1263ce8a490f35 0x3e40dd81d70a55 0x1de0e981850642 0x186a05cc0f90b12) (w 0x189422f81290bbe 0x38a0abcbeb022f 0x754582415d89f2 0xc0ae880b149e)) (q (w 0x55e0ab852b01f2 0x27c03f84c70d1d 0x117c16d8beb0c36 0x1bcc0a5409f8006) (w 0x14a42ea8d070e12 0x27c3f98aff148a 0x55c3fa87f70342 0xc84125824f0376)))) (q (q (q (w 0x2e400280230caa 0x17204fc00301f2 0x5f404f80b9008e 0x17041948ba0808f) (w 0xbf426380131a7e 0x309c09483430c8a 0x175c3118249088e 0x2c1419183d2813f)) (q (w 0x27c01140b99552 0x27e07c8077008e 0x17c28c80b90d65 0x1554011809f037a) (w 0x3e403b8003008e 0x8c680805c8047 0x6ea011c077008e 0x11c07c8023025e))) (q (q (w 0x217a011c0f90b12 0x11e3cd802301d2 0x2aa02ec5d70831 0x11e011800d008e) (w 0x3e429880490a55 0x74c011805d008e 0x454011404782fa 0x11c011800d02de)) (q (w 0x652023c7950047 0xd0c52885cb05fa 0x8c32a8b2301f2 0x12601187e7008e) (w 0x3e402381810fcd 0x12601180490fc2 0x309c17e82e51a7d 0x1acc07c80470092)))))) (q (q (q (q (q (w 0x11e07c85890092 0x15fc33d8b2301c5 0x11c3d580f90caa 0x6043f040498046) (w 0x1f9c2bf87950092 0x484024c02301f2 0x2aa408687e480bb 0x19ec454803d05b6)) (q (w 0x12407c80470f56 0x8c3ca802300ba 0x234c16d82cc8047 0x2f422680c107b2) (w 0x12ec009403d8986 0x1264238022808f 0x9a02ecc1509b5 0x37405e405f81b6))) (q (q (w 0x1fba03bc42d08ea 0x1fba04fc7bb03ae 0x10c04f40ab8962 0x12c428740438092) (w 0x19fc188824c8173 0x47400080cd1252 0x2c5c35880b90a02 0x134457980050dc6)) (q (w 0x17a205cc0430996 0x16b433087b505fa 0x2e42d485a50f3e 0x56412040438086) (w 0x10e02189508173 0x38e17284ad0101 0x3a602487ef0a1e 0x34ac061820715c1)))) (q (q (q (w 0xcb42f185010602 0x1eac17288ed01d2 0x134436886a701a2 0xdec3de87e9162a) (w 0x3a602487ef149a 0x1243f780e30a15 0x38c05c87aa81c7 0x1034397807b02ee)) (q (w 0x10c074850d080e 0x167c02280268087 0x16942d6879e8173 0xac33c40e38b52) (w 0x32141e9869b088a 0x128c13d80050096 0x3a602487a48057 0x10c0a380d10f1d))) (q (q (w 0x4360a3804281f3 0xb6c17e815f0665 0x5144b8802b0e7a 0x12422b80ab013e) (w 0xecc07c409f8282 0xba428841158086 0x25c409c8445084a 0x1ed416780cd122a)) (q (w 0xd4c2d1411d800a 0x454068811c8253 0x10c07c810d013e 0x3443d5409f88ae) (w 0x10c04f814701f3 0x19c0d181ca8087 0x43627f8118813f 0xd440b382db0a81))))) (q (q (q (q (w 0x19c0cd8892822b 0x167c2fe835305c2 0x258c48a8445049a 0xc32033c4cb019a) (w 0xc5c170865f046a 0x258c48a824d0bfa 0x1e7c1678067019a 0x43400284b103ae)) (q (w 0x1112033c0490086 0x3344b189150252 0x4542224119859e 0x4d40668971110a) (w 0x115c258810d0232 0x10c03380050092 0x33630a865080cf 0x18941218b3b051d))) (q (q (w 0x4564ae873a821b 0x4a08cc4f70885 0x4762e480fb09c6 0x1bb4086412989ce) (w 0x2fac3f6410d888e 0x4d654581cc825f 0x4a623884bf0251 0x1ee209cc0d10f71)) (q (w 0x3246a040e781ce 0x20920a5c27b0186 0x4bc172810d095a 0x4a4403410d8272) (w 0x1e8c09c812f021a 0x189c2168492821b 0x51c17281308253 0x67400f81cc825f)))) (q (q (q (w 0xed407a82d8803f 0x271c26a835481eb 0x298a098c1510a12 0x2d8c08641578a4e) (w 0x5662c089b2821b 0x576412812f0271 0x1e8a02fc0d500bd 0x10ac02b415d82ba)) (q (w 0x1fb202bc1a30c0a 0xb44460415f801a 0x18345dc81ff0f7e 0x216412188b3057e) (w 0x5ce2028b3b0c7e 0x284572417d8b62 0x21b452b81728143 0x9b405041819676))) (q (q (w 0x5345be8415011a 0x5f40b9873b0dda 0x57426387ed1676 0x4e408687fb001a) (w 0x57400687ed0302 0x4e40a3810d0ff6 0x28452988068143 0x28608687fb02be)) (q (w 0xa5a0aecbc9020d 0x1eea0b9c2931532 0x4043d5417d8202 0x90c2ee80468303) (w 0x28ec59d861d193a 0x4bc3ce41839676 0x2e44096881b030b 0x30b40c041958142))))))))) (q (q (q (q (q (q (q (q (w 0x30b20cbc0a101fe 0x676050819b81fe 0x6743f781650f29 0x43401b8195032e) (w 0x28462d812c82cb 0x1e3c0868037099e 0x2840be80a10202 0x2e440c2810182ca)) (q (w 0x15c46f412d8142 0x2e445e08159034e 0x30341b983210142 0x4b40868037099e) (w 0x1e5202bc10102ca 0x4065c887e7181a 0x16ec2a6860b0c55 0x1e9462c88130b2e))) (q (q (w 0x2e4440d810d006e 0x2843f78481007e 0x6e402bc16500ae 0x60c3f3412d8142) (w 0x56605080571722 0x2cec1d8898d0025 0x59602b80a10902 0x131c050841f1939)) (q (w 0x4b41b9858100ae 0xdc0b2879502b2 0x5943ca8c5b021a 0x43401b812d02b2) (w 0x7442a180a080af 0x1fba096c10d00ae 0x316460987e50b7a 0x2e443f387950302)))) (q (q (q (w 0x16c241810d006e 0x15c0e8812d0142 0x43401b800d021a 0x16e0258d2880af) (w 0x28602b80670fdd 0x8605f80210dc1 0xb4a05fc1a90f59 0x3392086c457003a)) (q (w 0x10c3f0412d8bfa 0x1fd20acc0570fc6 0x1e5a0b2c81b0092 0x19c3f340e981d2) (w 0x1243d6417d80ae 0x12440441818f76 0x12441041838fe2 0x229c09a41858fee))) (q (q (w 0x2c5458d86e2826b 0x51c0cac37b149a 0x48e1728123032f 0x2ce17180b317f1) (w 0x11a0cec0b70ba1 0xb8414a40478986 0x2fc3f8419f84fa 0xc1402d8910817f)) (q (w 0x204c02487f280b7 0x6960b38ad68347 0xb4a09dc13b0fed 0x7402841a78046) (w 0x1461ac80bf001a 0x74205fc0230fdd 0x3ec09841a9815e 0x52c46741af88f2))))) (q (q (q (q (w 0xc14025827b000a 0x6ce59681a88297 0x15c0b2814b0f39 0x6ec00d87b28377) (w 0x60a00dc1a90366 0x6ce02b87990296 0x6c0d980d10f5d 0x6ce32a86b70037)) (q (w 0x6d40d9811f0219 0x4da086c0570036 0x7402b411f88ae 0x15c08683148367) (w 0x41a086c01b08ae 0x6f639381bb829a 0x3cc23484c711de 0x11d421681eb00be))) (q (q (w 0x155408687970c4e 0xa4a0dfc057023e 0x6fc172827b034a 0x10b43138bbe8393) (w 0x23bc3fe84c708ea 0xbbc3658257184e 0x23b403f822d05fa 0x43413d81e7028e)) (q (w 0x15c2aa81bf030a 0x6cc0e481a305ca 0x10b409941a380ae 0x4bc086413388ea) (w 0x68e0d181bf0aaa 0x6020dfc17503ed 0x16e402341c981a2 0x189c0f5805f089e)))) (q (q (q (w 0x68c3d68475085a 0x1fca0d1c0d10366 0x16c56b8033025a 0x11841ef805902ce) (w 0x2cc0fb804b02b2 0x4ec29182d3060a 0x43427f802302ea 0x10c02b81a30aaa)) (q (w 0x15c2aa810d0346 0x10c02b813701a2 0x15c2aa810d0346 0x1fc06180b08067) (w 0xb9414a88f90052 0x5943fb827b000a 0x12e0d980570066 0xb8c47c82031a31))) (q (q (w 0x6cc3d681a90096 0x12c19080ba8097 0x44c077404b8366 0x16e23f81510736) (w 0x12e0d9804b0f2d 0x1eb2058c4cf0531 0x12e0d9804b0296 0x12a059c1450329)) (q (w 0x12e02b813701a2 0x2c2072c0e50fdd 0xc5409b81270afa 0x1e431480e500ae) (w 0x1e602b80330096 0x1f82058c5491a15 0x6a4025807903ae 0x344291407980f2)))))) (q (q (q (q (q (w 0x1a0a025c04b00f2 0x1b1c1188035157a 0x30c19882ff0406 0x2084002814700fe) (w 0xa440d827b16aa 0x60417288f911a6 0x115c07480330092 0x3c201ac0570096)) (q (w 0x60c28480f302a2 0xb9446980c1006a 0x115c07484750302 0x1ca201ac0570096) (w 0x1d403d80d5031e 0x1d6025847500c6 0xd440a681910729 0x3cc23a898f020a))) (q (q (w 0x21ec64a865080f3 0x301400b82db008e 0x30406d805f11a6 0x18241b6803d00f2) (w 0x10b423a846908ce 0xf6c0db401781e6 0x113402f8177029a 0x21402380bd0e52)) (q (w 0x5c26384f71652 0x12c216847500ea 0xd40a580178f1e 0x6f203ac04b08ae) (w 0x48c44082530182 0x3cc5e081470662 0x1400b80e300ea 0x5e01a804b08ea)))) (q (q (q (w 0x30446982db0cd1 0x1d63c787af186a 0xdb420388e70031 0x6628481510a3a) (w 0x1e602584570295 0x1e43cc84bf0031 0xd4025801700ea 0x15c021804a802f)) (q (w 0x6bc3cc4019802e 0x640198079006b 0x129c08e40438096 0x139c04482fd0056) (w 0x1ebc23c80f302a2 0xcc02187ab0f1e 0x12c22b8019002e 0x3a45f581808033))) (q (q (w 0x15c02480190fde 0x5e0258457002e 0x15c097857d0035 0x20a400b804b08ae) (w 0x2e6400b803300ae 0x9400b80570066 0x12c0248033002e 0x1eaa00bc0d100ae)) (q (w 0xd0200cc795025e 0x14071857305ca 0x2764027401b802e 0x67c00d87b50f1e) (w 0x30402f804512c6 0x1408581090282 0x304c3d5401b802e 0x5c0be80670f2a))))) (q (q (q (q (w 0xa7c091402580ae 0x5c00280e3028e 0x1f401e8b288057 0x1b7410a836d08ce) (w 0xc240b4816d0d8e 0x6846748c430396 0x1ecc3da878f003e 0x10b400d80630056)) (q (w 0x5c0798025086e 0x142c3e683988037 0x131c1b680630282 0x4cc5ce8109020e) (w 0x10b40f5805f0c4e 0x6200dc01b01e6 0x6e02b801b00ce 0x30439e80f30375))) (q (q (w 0x60417288d30292 0x12422b801b01d2 0x1eba00dc057002e 0x115c3cc81830296) (w 0x64050401f80ae 0x7c00d847500ce 0x3b200cc0570092 0x143c980170496)) (q (w 0x33ca00dc01719aa 0x1e7405380010c06 0x6c02c8cd5119e 0x304172814b004e) (w 0x214408389cb00aa 0x3cc23c8005165a 0x64284836d02a2 0x622b801701c6)))) (q (q (q (w 0xb9402b815d01d1 0x115c07981510002 0x2f2a000c01908f2 0x1540138ce9016a) (w 0x214408389cb0f66 0x423c878f165a 0x5440798509002e 0x15c2c4801909ce)) (q (w 0x15a000c0d1002e 0x85200cc00105da 0x1b740e381c1009a 0x2aa447c80c30192) (w 0x233c1b788ed053e 0x4ec002814705ca 0x4dc21b801904f6 0x6602b80170002))) (q (q (w 0x400c8a5303a1 0x24ac0aa81728033 0x1450b84cf0136 0x9ec02b80010276) (w 0x2a5200dc01713b2 0x18d438482cf19d2 0x277c35f84a705fa 0xba4170821b0672)) (q (w 0x5c4ec814f05b6 0x2cc09a401f858a 0x33a407e83090d8e 0x5a456b8315170e) (w 0x23e406180c902ce 0x1941df801f11a6 0x6c4ec813b000a 0x402b80170642))))))) (q (q (q (q (q (q (w 0x7c00e80ba803f 0xc8402b8001026e 0x27940e8401f8032 0x660008019003e) (w 0x304c1ef81a505e9 0x15c01182d3002e 0xce200fc0010fc2 0xc5467482fd06ba)) (q (w 0x148c0a782c50196 0x1f8402b8017003e 0x4441df401f8002 0x74c00b87e1003e) (w 0x6c00c800100ae 0x7440e9802305a6 0x6e02b80010032 0xbd435b80010351))) (q (q (w 0x74c00b80511826 0x8c00d82d309fe 0x600080570032 0x665b5894f141d) (w 0x5c02b85890001 0x58431c89428003 0xea00bc00101ae 0x1b6a00dc3050342)) (q (w 0x29340cb801f8e0e 0x143c205857301c6 0xf942538005028e 0x960008245008e) (w 0x1cf415382630c35 0xa6c203840d0c1e 0x31a40a3850f05b2 0x37421b8025007e)))) (q (q (q (w 0x11c253842d08ea 0x960008049048a 0xae04681ad1209 0x3cc20a8119029a) (w 0x1624012863b0e52 0x19ec06e85bb002e 0x914023813d00ee 0x4024855b06a2)) (q (w 0x4437780f4804b 0x10b423a80dd01ae 0x2002008c001027a 0x1ebc3cc88090036) (w 0x1a4423a819d004a 0x11c00880490976 0x46000867b048a 0x7ac1bf8435004d))) (q (q (w 0x24dc2f940258c4e 0xc1416d82a70a8e 0x4fc26484ad0002 0x1ee4216814714d6) (w 0x1e8c16c829b0c1e 0x45c5b1882514f6 0x1dc33d80dd0b76 0x4f41228047004a)) (q (w 0x201c0008475085a 0x440008b630d22 0x93c0b186788023 0x2b407580610d36) (w 0x236415c83770502 0x17340d08cff0b9e 0xc142c480050412 0x4400e800e804b))))) (q (q (q (q (w 0x37400b400f8002 0xb7c2c840178002 0x7fc25984ab05ce 0x190c285832d0f7e) (w 0x7bc22586510c82 0x85c0f88363028e 0x16ec26780051032 0x5c606812b060a)) (q (w 0x5e04e87a30002 0x217c30d8bf7008d 0x5c04e882508be 0x196a00bc0370002) (w 0x12fc00c86d90126 0x37400b81d108fe 0x8343dc40178002 0x19ec008800f002e))) (q (q (w 0xbc44dc400f8002 0x3cc01540118002 0x16c27587fd0e7a 0x4c208867b02a2) (w 0x9a00bc001096e 0x1040bd805301a6 0x18c431c861b05e2 0x35c2dd8943038a)) (q (w 0x2cda00cc00102c2 0x943f3402b8afe 0x92019c7ef0fd2 0x65c1b7403781c6) (w 0x3c055403b828e 0xe2c0ab8550807b 0xfa406f8a4b06a2 0xf40a38b690a1e)))) (q (q (q (w 0xf62c488210b76 0x7a020caf903fd 0x65c1bd8a4d0ae6 0xdc01e401f828e) (w 0x8c2dd89130066 0xec0b2403d801e 0x244c01e8043902a 0x2a4250403d8b76)) (q (w 0x2ac04f806b0d06 0x7840e5802d006e 0x8c01981a10056 0x102015c0430b12) (w 0x116c0d885db0c36 0xf40b3818b0056 0x400780050b76 0x204167801e8057))) (q (q (w 0x3c015879f01d2 0x207401d401f800a 0x1e8c0008117104a 0x7e00c8005003e) (w 0x1fdc011803b0ff9 0x3c00f87fb0f2e 0x1eaa00fc019000a 0x433d800f0962)) (q (w 0x281c32c82b28057 0x34c05c402d8bfe 0xce00080c101b2 0xde1a882750879) (w 0x3342a883d712d2 0x3c153860f0c2e 0x1c40cc403b8002 0x87c04589a1048e)))))) (q (q (q (q (q (w 0x5042e584070e52 0x197c283808505fa 0x6840168d0b12a2 0x42c4867b0f66) (w 0x1bbc01b8550805b 0xb426380010c72 0x68401d861b05e2 0x16ec27f89130f66)) (q (w 0x162401582cf0066 0x3c33d87ab0f6a 0xe44283402d8002 0x25415c84d90cba) (w 0x2a433c869b01d6 0x27c0e5859f00d6 0xde16785890342 0x176c30d80e10c9d))) (q (q (w 0xdc3d9828d08b6 0xb3c019802d02ce 0x19ec3d587b50056 0x72400c81930b76) (w 0xae0008005001e 0x82016c001005d 0xb2010c445018a 0x1ee2015c01f0056)) (q (w 0x400f802b0cf6 0x2d2c0fb855e803f 0x16242af858b060a 0x115c0078187181a) (w 0xac1e687ee8057 0x7c00780230032 0x7c007815e8057 0x343d5402b8056)))) (q (q (q (w 0x7c000800f0cf6 0x3c4cc401f8056 0x34048401f803e 0x5bc23c801a8057) (w 0x1f8c05f8019024e 0x3c33d87ab003e 0x54057401b8002 0x440ff85db0362)) (q (w 0x560008217001e 0x1bfc3f6801b0fce 0x6e00f800f0fc6 0x5e2016c00101a5) (w 0x4143402f8002 0xde000818c8067 0x156a01dc0011119 0x430d403d8002))) (q (q (w 0x10e00083fe8083 0x14aa022c0010cd5 0x4122404b8002 0x13e000869e809b) (w 0xb1a028c0010d41 0x416040538002 0x15e000889080ab 0x25a02cc0010ac9)) (q (w 0x4146405f8002 0x18e000821680c3 0x5fa032c00101b9 0x40d840678002) (w 0x1c600080f680d7 0xa9a03ac0011a41 0x408b40798002 0x6000807680fb))))) (q (q (q (q (w 0x6bc4018025100d 0x340d48b630aaa 0x6600c801f0036 0x6a400c81af0f5d) (w 0x342aa801f01a2 0x6bc40440198036 0x342aa81a900fa 0x6600c801b003e)) (q (w 0x176c33080411411 0x16ec035845b0b96 0x1ebc0c18305001e 0x6d45c880d1100e) (w 0x6400f880103a2 0x3ec00a8130804b 0x2d94030401588f2 0x2062030c00f00c6))) (q (q (w 0x442a28061002a 0x4600685bb0132 0x2c1108037011d 0x162c23c80f309ce) (w 0x92005c627016e 0x4600d80190022 0x5631b84890cc5 0x442aa801f0069)) (q (w 0x64005879c8033 0xdd4008801f0f32 0xfba005c011001e 0x2fc3f6400f8056) (w 0x660c188068023 0x6e3fd80230ff9 0x9a00fc1b50031 0x69c0074025805a)))) (q (q (q (w 0x65c092807e801f 0x3cc3c88b00804f 0x10b4032803d08ea 0x51c013402d8016) (w 0x1fa43ca8027860a 0x9a01ac005005a 0x1401a87970fee 0x1eac01687ac806b)) (q (w 0xb43f84035806a 0x9a01ac0350fc6 0x10f201bc00501c6 0x1b8c382893318fe) (w 0x2da428784d1078e 0x1e6c0408147149a 0x140718437006e 0x289201ec00b006a))) (q (q (w 0xde005803d006e 0x33942fe8413062d 0xc1425a801503f6 0x321434c86aa802b) (w 0x1814213820f00ea 0x10f422289091612 0x1ffc2c1801506ae 0xf600583051006)) (q (w 0x1bd43028a8d00d1 0xd5c00a843d088a 0x1e644018305007a 0xd400280370ffe) (w 0x12bc0fe40158016 0x21c01c8024806f 0x1ec05180a50206 0x101c39d8177029a)))))))) (q (q (q (q (q (q (w 0x3cc258850f0a06 0xdec5424039828e 0xd5c37a890902d6 0x12c428584d10962) (w 0x1e8c1828005117a 0x51c00580391022 0x40c03380248073 0x1ec039814d018e)) (q (w 0x3cc281873b02ee 0x161c2bc88190106 0x204421b80390aea 0x5440380350016) (w 0x65408d8226802b 0x8a435586b10d02 0x83c16d8041005e 0x242402189290052))) (q (q (w 0x1ec4037891d1612 0x2c3d784b10f6a 0x840e186f2804b 0x14cc2d183c7073a) (w 0x23ec167820f02e2 0x161448e81530dea 0x1ec400284b1004a 0x1ee43d787b50f1e)) (q (w 0x560058035002a 0x1eb43fb87c1004d 0x543cb80150fe2 0x2445b1801581a2) (w 0x88c3dc4015802a 0x8600a84cf003a 0x115c29183050161 0x860108015099e)))) (q (q (q (w 0x1040ff803300b1 0x260ba800900e2 0x51c00480310229 0x133c00e87b91032) (w 0x2600580150042 0x148c3f38305037d 0x84004801508ae 0x1e8a004c015001a)) (q (w 0x260048015023e 0x88c3d540218336 0x18a4267802108aa 0x5422b80090056) (w 0x840cd87948043 0x5400484570056 0x18640b380788013 0xd442d9805f0a76))) (q (q (w 0x18d42fd80cf0ca2 0x51c2c38305157e 0x204426781ef10f2 0x5400e800d0076) (w 0x743dc87a30016 0x1ee2010c0150012 0x1ef40874025803a 0x2400687ab0fd2)) (q (w 0x274010c0150042 0x115c0158100804f 0x540048021004e 0x1eac5cd87b28013) (w 0x845c880270012 0x260688015099e 0x8600583bf1021 0x2600481b50029))))) (q (q (q (q (w 0x14408589cb0355 0x5623c815101e6 0x5442e480fb0311 0x24013c47909ce) (w 0xa600484ff0352 0x22017c457000d 0x1c1ba403194a6 0x115c00480310016)) (q (w 0x12401040078052 0x1c00588111026 0x2cec27d81428013 0xb403287fd00aa) (w 0x2cec4364021800e 0xec003882500aa 0x8621b8021003a 0x2d4c26d87df1495))) (q (q (w 0x7c0a38b69006e 0x6142bb8023002a 0x340078529000a 0x1c01080090022) (w 0x12c41240098016 0x84008800f0012 0x13cc0294009800e 0x1145be80470026)) (q (w 0xb400840139676 0x37a010c0070ffa 0x292c0558147168e 0x1ff44108015003e) (w 0x264c3ef8007086e 0x2c00380050042 0x1c00e8010800b 0x2c0038378802b)))) (q (q (q (w 0x8a002c005002a 0x2062002c0050026 0x1fec41280090242 0x209200ac005000e) (w 0x7600380050026 0x7422a8457001d 0x1c00280150012 0x10dc01f804e800b)) (q (w 0x25ac1694009800e 0x1c00280ff0012 0x1eea002c0050372 0x1c002800981a2) (w 0x12401280ba801f 0x3440038005001e 0x1c00880050272 0x8c00280e6802b))) (q (q (w 0x3e0078015086e 0x1400781b90f75 0x1cf2002c0d1000e 0x2c04253850302b6) (w 0x1c2168475009a 0x1c40483810016 0x3c04e8824801f 0x1c004800700ae)) (q (w 0x3164647400f8026 0x1f943f780111192 0x1c00280bf08aa 0x3e00787950016) (w 0x209440d806d002d 0x1ff423b81290002 0xbc00380050f4a 0x1c00787ef0f4a)))))) (q (q (q (w 0x2dd400840018016 0x3c000805b000e 0x16c00380088003 0x6007800101f2) (w 0xdec02e4009886e 0x1f744108b69028e 0xc3dd87df1496 0x400388130b0a)) (q (w 0xc00c800b000a 0x441288130b0a 0x3e0058005000e 0x161400180270035) (w 0x1400388251026 0x3c00580090002 0x8c3fd804b0007 0x400680090006))) (w 0xc0158b630007 0xd10002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h58 h59 h62 h64 h76 h79 h81 h91 h92 h100 h120 h122 h126 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨(R Z270 u5 5),(R u57 Z1248 57),(R u76 Z2265 76),Z3323⟩,⟨(R u76 Z606 76),Z1557,Z2437,Z3774⟩,⟨Z921,Z1809,(R u36 Z2657 36),Z4041⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),Z2064,(R u121 Z3028 121)⟩,⟨Z403,(R (R Z1336 u92 92) u122 122),(R u101 Z2320 101),Z3428⟩,⟨(R u14 Z684 14),Z1606,(R Z2485 u128 128),Z3872⟩,⟨Z945,(R u37 Z1874 37),Z2700,(R Z4060 u91 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z459,(R u21 Z1456 21),(R u126 Z2369 126),Z3519⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178),Z3983⟩,⟨Z990,Z1905,(R u126 (R u120 Z2793 120) 126),Z4083⟩⟩,⟨⟨Z139,(R u120 Z1217 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z510 u78 78),(R u14 Z1506 14),(R u79 Z2412 79),Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),Z1737,(R (R Z2618 u59 59) u179 179),Z4021⟩,⟨(R Z1039 u92 92),(R u101 Z1941 101),(R u120 Z2842 120),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4140,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1080 21),(R u36 Z2016 36),(R u121 Z2935 121)⟩,⟨Z333,(R u121 Z1271 121),(R u37 Z2278 37),Z3328⟩,⟨(R (R u76 Z615 76) u92 92),Z1566,(R (R Z2457 u44 44) u176 176),Z3820⟩,⟨Z925,(R Z1814 u100 100),(R u36 Z2667 36),Z4045⟩⟩,⟨⟨(R u1 Z43 1),Z1129,(R u57 Z2076 57),Z3052⟩,⟨(R u1 Z408 1),(R (R Z1340 u92 92) u122 122),Z2330,Z3471⟩,⟨(R (R u14 Z692 14) u142 142),Z1620,(R u57 Z2490 57),Z3903⟩,⟨Z957,(R u37 Z1885 37),(R u37 (R u21 Z2720 21) 37),Z4066⟩⟩,⟨⟨(R u1 Z92 1),Z1182,Z2158,(R u126 Z3204 126)⟩,⟨(R u14 Z476 14),(R u21 Z1467 21),Z2383,Z3525⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2586,Z3995⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1910 37),(R u126 Z2797 126),Z4087⟩⟩,⟨⟨(R u36 Z154 36),(R u120 Z1221 120),Z2219,(R Z3258 u128 128)⟩,⟨(R (R Z533 u12 12) u15 15),(R u14 Z1517 14),Z2416,Z3666⟩,⟨Z894,(R Z1760 u100 100),Z2641,Z4026⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),(R u120 Z2886 120),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4145,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1084 21),(R u120 Z2045 120),(R u121 Z2939 121)⟩,⟨(R u79 Z343 79),Z1305,(R u37 Z2290 37),Z3384⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1582 79),Z2462,Z3824⟩,⟨(R Z932 u81 81),(R u36 Z1825 36),(R u120 Z2678 120),(R Z4051 u91 91)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1140 21),(R u121 Z2100 121),(R (R Z3102 u92 92) u122 122)⟩,⟨(R Z429 u137 137),Z1358,(R u14 Z2342 14),Z3495⟩,⟨(R u79 Z753 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2541,Z3908⟩,⟨Z969,(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101),Z4071⟩⟩,⟨⟨(R u65 Z116 65),Z1194,(R Z2167 u122 122),(R u126 (R Z3209 u122 122) 126)⟩,⟨(R Z483 u12 12),(R u85 Z1481 85),Z2390,Z3560⟩,⟨(R u79 (R u76 Z810 76) 79),Z1712,(R Z2592 u122 122),Z4003⟩,⟨Z1016,(R u101 Z1933 101),Z2826,Z4091⟩⟩,⟨⟨(R u76 Z172 76),(R u120 Z1226 120),Z2250,(R Z3262 u128 128)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u126 Z1533 126),(R u79 Z2421 79),Z3694⟩,⟨Z899,(R u36 Z1771 36),Z2645,Z4031⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R u120 Z2907 120) u128 128),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),Z2052,(R u121 Z2944 121)⟩,⟨(R Z375 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3422⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1589 79),Z2476,Z3866⟩,⟨Z941,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2686 120),(R Z4056 u91 91)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1157 85),Z2124,(R u57 Z3118 57)⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u126 Z2358 126),Z3503⟩,⟨(R u79 Z773 79),(R Z1656 u128 128),(R (R Z2562 u58 58) u178 178),Z3913⟩,⟨(R Z985 u81 81),(R u101 Z1896 101),(R (R Z2777 u56 56) u62 62),Z4076⟩⟩,⟨⟨(R u65 Z127 65),(R Z1206 u56 56),Z2183,Z3226⟩,⟨(R u76 Z499 76),(R u85 Z1493 85),(R Z2406 u15 15),Z3612⟩,⟨(R u76 Z820 76),(R u36 Z1727 36),Z2610,Z4017⟩,⟨Z1028,(R u101 Z1937 101),(R u120 Z2838 120),Z4097⟩⟩,⟨⟨(R u76 Z181 76),Z1235,(R u76 Z2256 76),Z3319⟩,⟨(R u79 Z556 79),(R u126 Z1544 126),(R u79 Z2427 79),Z3756⟩,⟨Z904,Z1782,(R u36 Z2650 36),Z4036⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),(R (R u120 Z2911 120) u128 128),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4135,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R u57 Z1251 57),(R u76 Z2268 76),Z3325⟩,⟨(R (R u76 Z612 76) u92 92),Z1558,Z2439,Z3810⟩,⟨Z922,Z1811,(R u36 Z2661 36),Z4042⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),(R u57 Z2067 57),(R u121 Z3036 121)⟩,⟨Z404,(R (R Z1337 u92 92) u122 122),(R u101 Z2322 101),Z3430⟩,⟨(R u14 Z686 14),Z1608,(R Z2486 u128 128),Z3900⟩,⟨Z946,(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37),(R Z4062 u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),(R (R Z2142 u58 58) u170 170),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u14 Z465 14),(R u21 Z1458 21),(R u126 Z2372 126),Z3521⟩,⟨(R u14 Z791 14),(R u37 (R u1 Z1672 1) 37),Z2579,(R Z3985 u91 91)⟩,⟨Z992,(R u37 Z1906 37),(R u126 (R u120 Z2794 120) 126),Z4084⟩⟩,⟨⟨Z141,(R u120 Z1218 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1511,Z2413,Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),Z1755,(R (R Z2619 u59 59) u179 179),Z4023⟩,⟨(R Z1040 u92 92),Z1957,Z2849,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4141,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1081 21),(R u36 Z2022 36),(R u121 Z2936 121)⟩,⟨(R u79 Z334 79),(R (R Z1282 u81 81) u91 91),(R u37 Z2281 37),Z3352⟩,⟨(R (R u76 Z616 76) u92 92),Z1571,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩,⟨Z927,(R u36 Z1819 36),(R u120 Z2674 120),Z4047⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1130 21),(R u57 Z2080 57),(R (R Z3099 u122 122) u128 128)⟩,⟨(R u1 Z414 1),Z1352,(R u14 Z2333 14),Z3488⟩,⟨(R (R u14 Z693 14) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2511,Z3904⟩,⟨Z959,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101),Z4068⟩⟩,⟨⟨(R u1 Z102 1),Z1187,Z2161,(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩,⟨(R u14 Z477 14),(R Z1470 u157 157),Z2385,Z3545⟩,⟨(R (R Z802 u12 12) u15 15),(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3997⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1911 37),Z2806,Z4088⟩⟩,⟨⟨(R u36 Z157 36),(R u120 Z1223 120),Z2220,(R Z3259 u128 128)⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1522 u62 62),(R u79 Z2417 79),Z3668⟩,⟨Z896,(R Z1761 u100 100),Z2642,Z4027⟩,⟨(R u21 Z1048 21),(R u37 Z1961 37),(R u120 Z2889 120),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4147,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),Z2046,(R u121 Z2940 121)⟩,⟨(R u79 Z344 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2296 37),Z3385⟩,⟨(R u79 Z656 79),Z1583,Z2463,Z3825⟩,⟨(R Z933 u81 81),(R u36 Z1831 36),(R u120 Z2680 120),(R Z4052 u91 91)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1142 21),(R u121 Z2102 121),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u14 Z2344 14),Z3496⟩,⟨(R u79 Z754 79),(R Z1653 u92 92),Z2548,Z3909⟩,⟨Z972,(R u101 Z1892 101),Z2753,Z4072⟩⟩,⟨⟨(R u65 Z117 65),Z1196,(R Z2168 u122 122),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨(R u76 Z488 76),(R u85 Z1482 85),Z2394,Z3602⟩,⟨(R u79 Z811 79),(R u36 Z1723 36),(R Z2593 u122 122),Z4006⟩,⟨Z1018,(R u101 Z1934 101),(R Z2829 u56 56),Z4092⟩⟩,⟨⟨Z173,(R u120 Z1227 120),Z2252,Z3263⟩,⟨(R u79 (R u76 Z545 76) 79),Z1537,(R u79 Z2424 79),Z3752⟩,⟨Z900,(R u36 Z1773 36),Z2646,Z4033⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),(R u120 Z2908 120),Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4153,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1106 85),(R u120 Z2053 120),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z376 u136 136),Z1319,(R u101 Z2311 101),Z3424⟩,⟨(R u14 Z672 14),(R u79 Z1595 79),(R Z2482 u128 128),Z3868⟩,⟨Z942,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2688,(R Z4057 u91 91)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),Z2135,(R u57 Z3124 57)⟩,⟨(R u65 Z446 65),Z1447,(R u126 Z2361 126),Z3505⟩,⟨(R u79 Z774 79),(R (R Z1657 u92 92) u128 128),(R (R Z2563 u58 58) u178 178),Z3915⟩,⟨(R (R Z986 u81 81) u91 91),(R u101 Z1898 101),(R u126 (R u120 Z2790 120) 126),Z4078⟩⟩,⟨⟨(R u65 Z128 65),Z1213,Z2188,Z3227⟩,⟨(R u76 Z500 76),Z1500,(R Z2408 u15 15),Z3613⟩,⟨(R u76 Z821 76),(R u36 Z1728 36),Z2613,(R Z4018 u91 91)⟩,⟨Z1031,(R u101 Z1938 101),(R u120 Z2839 120),Z4098⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1239 57),(R u76 Z2259 76),Z3320⟩,⟨(R u76 Z593 76),(R Z1547 u78 78),(R u79 Z2428 79),Z3765⟩,⟨Z906,Z1785,Z2651,Z4037⟩,⟨(R u85 Z1068 85),(R u101 Z1995 101),(R u57 Z2923 57),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4136,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1078 21),Z2009,(R u57 Z2928 57)⟩,⟨(R (R Z326 u5 5) u15 15),Z1256,(R Z2270 u100 100),Z3326⟩,⟨(R u76 Z613 76),Z1560,Z2444,Z3816⟩,⟨Z923,(R Z1812 u100 100),Z2662,Z4043⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4166,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),(R u57 Z2070 57),(R u121 Z3037 121)⟩,⟨Z405,(R (R Z1338 u92 92) u122 122),Z2325,Z3445⟩,⟨(R u14 Z687 14),Z1609,(R Z2487 u128 128),Z3901⟩,⟨Z954,(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37),(R Z4064 u91 91)⟩⟩,⟨⟨Z88,(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u14 Z466 14),(R u21 Z1461 21),(R Z2377 u78 78),Z3522⟩,⟨(R u14 Z792 14),(R u37 (R u1 Z1677 1) 37),Z2580,Z3987⟩,⟨Z995,(R u37 Z1907 37),(R u120 Z2795 120),Z4085⟩⟩,⟨⟨Z147,Z1219,Z2217,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,(R u14 Z1512 14),Z2414,Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,(R (R Z2620 u59 59) u179 179),Z4024⟩,⟨(R Z1041 u92 92),Z1958,Z2850,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4142,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1082 21),(R u36 Z2029 36),(R u121 Z2937 121)⟩,⟨(R u79 Z335 79),Z1288,(R u37 Z2284 37),Z3359⟩,⟨(R (R u76 Z617 76) u92 92),(R Z1574 u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3822⟩,⟨Z929,(R u36 Z1822 36),Z2675,Z4049⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1131 21),(R u121 Z2093 121),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨(R u1 Z420 1),Z1353,(R u14 Z2336 14),Z3489⟩,⟨(R (R u14 Z694 14) u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3905⟩,⟨Z962,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101),Z4069⟩⟩,⟨⟨(R u1 Z103 1),Z1188,(R Z2164 u122 122),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨(R u14 Z478 14),(R u85 Z1475 85),Z2387,Z3547⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122),Z3999⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1913 37),Z2823,Z4089⟩⟩,⟨⟨(R u36 Z160 36),(R u120 Z1224 120),Z2221,(R Z3260 u128 128)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1527,(R u79 Z2418 79),Z3670⟩,⟨Z897,Z1765,Z2643,Z4028⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),(R u120 Z2898 120),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u120 Z2047 120),(R u121 Z2941 121)⟩,⟨(R u79 Z346 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3412⟩,⟨(R u79 Z657 79),(R u79 Z1587 79),Z2466,Z3854⟩,⟨(R Z934 u81 81),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2682,(R Z4054 u91 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1144 21),(R u121 Z2106 121),Z3105⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u14 Z2347 14),Z3500⟩,⟨(R u79 Z771 79),(R (R Z1654 u92 92) u128 128),Z2551,Z3910⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1894 101),(R (R Z2774 u56 56) u62 62),Z4073⟩⟩,⟨⟨(R u65 Z118 65),Z1199,(R Z2169 u122 122),Z3211⟩,⟨(R u76 Z489 76),(R u85 Z1487 85),Z2399,Z3608⟩,⟨(R u79 Z812 79),(R u36 Z1724 36),Z2594,Z4011⟩,⟨Z1022,(R u101 Z1935 101),(R Z2830 u56 56),Z4093⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1228 120),(R u76 Z2253 76),Z3317⟩,⟨(R u76 Z547 76),(R u126 Z1539 126),Z2425,Z3754⟩,⟨Z901,(R u36 Z1774 36),Z2647,(R Z4034 u91 91)⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R (R u120 Z2909 120) u128 128),Z4126⟩⟩⟩,⟨⟨⟨⟨Z35,Z4156,Z35,Z35⟩,(R u85 Z1107 85),(R u120 Z2057 120),(R u121 Z3026 121)⟩,⟨Z400,Z1322,(R u101 Z2316 101),Z3425⟩,⟨(R u14 Z681 14),(R u79 Z1599 79),Z2483,Z3870⟩,⟨Z943,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2691 120),(R Z4058 u91 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3129 u62 62)⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2366,Z3506⟩,⟨(R u79 Z775 79),(R (R Z1658 u92 92) u128 128),(R (R Z2565 u58 58) u178 178),Z3917⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1901 101),(R u120 Z2791 120),Z4081⟩⟩,⟨⟨(R u65 Z129 65),Z1214,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3231⟩,⟨(R u76 Z501 76),Z1501,Z2409,Z3639⟩,⟨(R u76 Z822 76),Z1729,(R (R Z2615 u59 59) u179 179),Z4019⟩,⟨(R Z1036 u92 92),(R u101 Z1939 101),(R u120 Z2840 120),Z4101⟩⟩,⟨⟨(R Z190 u100 100),(R u57 Z1242 57),Z2261,Z3321⟩,⟨(R u76 Z602 76),Z1553,Z2429,Z3767⟩,⟨Z908,Z1791,(R u36 Z2655 36),Z4039⟩,⟨(R u85 Z1073 85),(R u101 Z1996 101),(R u57 Z2924 57),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1079 21),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z331 79),(R u121 Z1268 121),Z2276,Z3327⟩,⟨(R (R u76 Z614 76) u92 92),Z1562,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3817⟩,⟨Z924,(R Z1813 u100 100),(R u36 Z2663 36),Z4044⟩⟩,⟨⟨(R u1 Z42 1),(R u85 Z1112 85),(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨Z406,(R Z1339 u122 122),Z2329,Z3446⟩,⟨(R u14 Z690 14),Z1614,Z2488,(R Z3902 u91 91)⟩,⟨Z956,(R u37 Z1882 37),(R u37 (R u21 Z2719 21) 37),Z4065⟩⟩,⟨⟨(R u1 Z90 1),Z1180,Z2154,(R u121 Z3144 121)⟩,⟨Z469,(R u21 Z1462 21),Z2382,Z3524⟩,⟨(R u14 Z793 14),(R u37 (R u1 Z1678 1) 37),Z2583,Z3989⟩,⟨Z1001,(R u37 Z1908 37),(R u126 Z2796 126),Z4086⟩⟩,⟨⟨(R u36 Z151 36),Z1220,Z2218,(R (R Z3237 u59 59) u191 191)⟩,⟨Z532,(R u14 Z1514 14),(R u79 Z2415 79),Z3665⟩,⟨Z883,Z1758,Z2630,Z4025⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),Z2858,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4143,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R Z2035 u56 56),(R u121 Z2938 121)⟩,⟨Z336,Z1296,(R u37 Z2287 37),Z3378⟩,⟨Z618,(R Z1579 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨(R Z930 u81 81),(R u36 Z1824 36),Z2677,(R Z4050 u91 91)⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1133 21),(R u121 Z2096 121),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R u1 Z421 1),Z1355,Z2340,Z3491⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2537 u81 81),Z3907⟩,⟨Z968,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101),Z4070⟩⟩,⟨⟨(R u1 Z104 1),Z1193,(R Z2166 u122 122),(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨Z479,(R u85 Z1478 85),Z2388,Z3550⟩,⟨(R u79 (R u76 Z809 76) 79),(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122),Z4001⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1932 101),Z2824,Z4090⟩⟩,⟨⟨(R Z162 u12 12),Z1225,Z2222,(R Z3261 u128 128)⟩,⟨(R u76 Z542 76),(R u126 Z1530 126),Z2420,Z3690⟩,⟨Z898,(R u36 Z1770 36),Z2644,Z4029⟩,⟨(R u21 Z1052 21),(R u37 Z1970 37),(R (R u120 Z2906 120) u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R u120 Z2051 120),(R u121 Z2943 121)⟩,⟨(R Z349 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3417⟩,⟨(R u79 Z660 79),Z1588,Z2472,Z3865⟩,⟨Z936,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2684 120),(R Z4055 u91 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),Z2117,(R u57 Z3117 57)⟩,⟨(R u65 Z440 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2356,Z3501⟩,⟨(R u79 Z772 79),(R (R Z1655 u92 92) u128 128),Z2557,Z3911⟩,⟨(R (R Z984 u81 81) u91 91),(R u101 Z1895 101),(R (R Z2775 u56 56) u62 62),Z4074⟩⟩,⟨⟨(R u65 Z126 65),(R Z1205 u56 56),Z2170,Z3225⟩,⟨Z495,(R u85 Z1490 85),(R Z2404 u15 15),Z3610⟩,⟨(R u79 Z813 79),(R u36 Z1726 36),Z2607,Z4015⟩,⟨Z1027,(R u101 Z1936 101),(R u120 Z2837 120),Z4094⟩⟩,⟨⟨(R u76 Z178 76),Z1229,Z2255,Z3318⟩,⟨(R u79 Z551 79),(R u126 Z1541 126),(R u79 Z2426 79),Z3755⟩,⟨Z903,(R u36 Z1775 36),Z2649,Z4035⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R (R u120 Z2910 120) u128 128),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4157,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1108 85),(R Z2059 u100 100),(R u121 Z3027 121)⟩,⟨Z401,Z1331,(R u101 Z2317 101),Z3427⟩,⟨(R u14 Z683 14),(R Z1601 u91 91),(R Z2484 u128 128),Z3871⟩,⟨Z944,(R u37 Z1873 37),(R Z2697 u100 100),(R Z4059 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z455,(R u21 Z1452 21),(R u126 Z2367 126),Z3517⟩,⟨(R u79 Z776 79),Z1659,(R (R Z2566 u58 58) u178 178),Z3981⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),(R u120 Z2792 120),Z4082⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1215 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z505,(R u14 Z1503 14),Z2411,Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),Z1732,(R (R Z2616 u59 59) u179 179),Z4020⟩,⟨(R Z1037 u92 92),(R u101 Z1940 101),(R u120 Z2841 120),Z4102⟩⟩,⟨⟨(R u14 Z261 14),(R u57 Z1245 57),(R u76 Z2262 76),Z3322⟩,⟨(R u76 Z604 76),Z1554,Z2435,Z3773⟩,⟨Z920,Z1808,Z2656,Z4040⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1997 101),(R u57 Z2925 57),Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
