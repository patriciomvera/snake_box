import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s2749243 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 14966972615) (lf 132507192058063)) (node (node (lf 95117487743109) (lf 92369446043676) (lf 95117487743109) (lf 95117487743109)) (lf 3288719401) (lf 122610110881991) (lf 2056315)) (node (node (lf 117108525670533) (lf 123157382692916) (lf 117108525670533) (lf 117108525670533)) (lf 16845856923) (lf 123710025162959) (lf 3326211)) (node (node (lf 855771900466610318) (lf 15772418144) (lf 855771900466610318) (lf 855771900466610318)) (lf 6912925767) (lf 9076870068535266394310) (lf 3375425))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 6510223377) (lf 13577312605488510795824)) (node (node (lf 13892706439) (lf 11275624488) (lf 13892706439) (lf 13892706439)) (lf 132503030833297) (lf 15101272277) (lf 1711436586065690716)) (node (node (lf 14429905047) (lf 12214689846) (lf 14429905047) (lf 14429905047)) (lf 4228341815) (lf 53332690051105) (lf 3178773)) (node (node (lf 15100813457) (lf 138553901154406) (lf 15100813457) (lf 15100813457)) (lf 5436383241) (lf 1080992019110461608) (lf 3539273))) (node (node (node (lf 1543577607) (lf 3277179) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 6107603027) (lf 1007699)) (node (node (lf 1543675923) (lf 15435874339) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 1126021967331868826) (lf 141304358985951)) (node (node (lf 1777825) (lf 876611) (lf 1777825) (lf 1777825)) (lf 401441) (lf 9445746397715736690848) (lf 3309861)) (node (lf 29139809902597) (lf 1794243) (lf 68727060930637) (lf 3408215))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 1531274456545771540) (lf 1126035161941164210)) (node (node (lf 10182836931262867980292) (lf 116559507521576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11437260579116744491030) (lf 105180088500219139439820828) (lf 141304224686305)) (node (node (lf 6241394717) (lf 131955623329876) (lf 6241394717) (lf 6241394717)) (lf 5704818693) (lf 130307497435301) (lf 3326251)) (node (lf 125906229436549) (lf 15906480269) (lf 139104127393965) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 14966972559) (lf 140203773452495)) (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 3288703017) (lf 9076798002144061571270) (lf 8523833403)) (node (node (lf 47832446984199) (lf 15772057652) (lf 47832446984199) (lf 47832446984199)) (lf 1024059) (lf 15101321423) (lf 3482023)) (node (node (lf 999903581619536014) (lf 139653010145376) (lf 999903581619536014) (lf 999903581619536014)) (lf 56630687883271) (lf 9076870068535266164902) (lf 3506497))) (node (node (node (lf 78582687194285503361908741) (lf 3506545) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15637815465) (lf 123709085573265) (lf 141303419363537)) (node (node (lf 82209907429036952849072136) (lf 12215148598) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466419) (lf 1794139) (lf 17181942010)) (node (node (lf 12282159239) (lf 138550679928886) (lf 12282159239) (lf 12282159239)) (lf 8523341871) (lf 1585320401457348640) (lf 3277079)) (node (node (lf 15100813457) (lf 2031723) (lf 15100813457) (lf 15100813457)) (lf 180324605132808) (lf 893035) (lf 3260747))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 14430150867) (lf 679987)) (node (node (lf 10134659219) (lf 16107044899) (lf 10134659219) (lf 10134659219)) (lf 3557072917) (lf 68725718605909) (lf 9445881521099733975230)) (node (node (lf 1270046982634954770) (lf 2031683) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 581699) (lf 106993846205060452603936802) (lf 3309863)) (node (lf 55528894275589) (lf 6241787981) (lf 110016824881924623630630956) (lf 3539287))) (node (node (node (lf 9740061023700435124228) (lf 100065222246416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702695) (lf 119311307415701) (lf 17114783975)) (node (node (lf 12147925139) (lf 126455112319016) (lf 12147925139) (lf 12147925139)) (lf 1499305) (lf 69825498701915) (lf 1157564759124345056)) (node (node (lf 720662262378037388) (lf 123159664394326) (lf 720662262378037388) (lf 720662262378037388)) (lf 97926681115943859833552900) (lf 1062975421309026468) (lf 3473717)) (node (lf 30239724216359) (lf 6376005711) (lf 69826572574823) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 6510223439) (lf 8855513644349823500462)) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (lf 7583703081) (lf 9076798002144061472918) (lf 16980598971)) (node (node (lf 1237139) (lf 139650057355316) (lf 1237139) (lf 1237139)) (lf 1024053) (lf 17114587355) (lf 3383707)) (node (node (lf 6509830173) (lf 131956697071716) (lf 6509830173) (lf 6509830173)) (lf 127007486173319) (lf 128108608659625) (lf 3211591))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (lf 1433773) (lf 132505178579089) (lf 141303419314353)) (node (node (lf 114910844559501) (lf 14227767331) (lf 114910844559501) (lf 114910844559501)) (lf 3959873587) (lf 6376087635) (lf 69827243663455)) (node (node (lf 1319063) (lf 14362001475) (lf 1319063) (lf 1319063)) (lf 12819325111) (lf 141302345490649) (lf 3293467)) (node (node (lf 811043) (lf 17046683755) (lf 811043) (lf 811043)) (lf 745549) (lf 1941739) (lf 3359055))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 14430134419) (lf 2023635)) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 68725987057749) (lf 141304359002361)) (node (node (lf 14698127515) (lf 17046683715) (lf 14698127515) (lf 14698127515)) (lf 1630403) (lf 55531981545509) (lf 3457321)) (node (lf 95119098552453) (lf 7315628109) (lf 139104396091621) (lf 3490139))) (node (node (node (lf 9731907717) (lf 123154966773776) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 117112082825364) (lf 16577781943)) (node (node (lf 117110136283283) (lf 16644374568) (lf 117110136283283) (lf 117110136283283)) (lf 2039977) (lf 69825364451415) (lf 3187075)) (node (node (lf 87971467526284) (lf 15772336214) (lf 87971467526284) (lf 87971467526284)) (lf 125908377182341) (lf 1612349146651181126) (lf 3408183)) (node (lf 56627600613383) (lf 5302181903) (lf 69826572574767) (lf 3342691)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 1333091880732508196) (lf 7583965261) (lf 62129722499121)) (node (node (lf 11745239183) (lf 16644276252) (lf 11745239183) (lf 11745239183)) (lf 132503030849705) (lf 136904298930391) (lf 9372081034554964132026)) (node (node (lf 1499287) (lf 117659958689846) (lf 1499287) (lf 1499287)) (lf 8389042221) (lf 17114587343) (lf 3244303)) (node (node (lf 10805813393) (lf 15435915366) (lf 10805813393) (lf 10805813393)) (lf 1035945575395639430) (lf 136905372803301) (lf 3408201))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 1080987069898670224) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850316) (lf 15033172003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 16846151899) (lf 1720444884832075838)) (node (node (lf 14563942549) (lf 15301640259) (lf 14563942549) (lf 14563942549)) (lf 17114325167) (lf 1153045214564909264) (lf 3244321)) (node (node (lf 1859747) (lf 139654083887216) (lf 1859747) (lf 1859747)) (lf 1679555) (lf 1941613) (lf 3473749))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 51132995625029) (lf 2056371)) (node (node (lf 46732801122323) (lf 98967321215016) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973036711974) (lf 68725987057693) (lf 141304358969569)) (node (node (lf 981886983818403986) (lf 125358553464916) (lf 981886983818403986) (lf 981886983818403986)) (lf 5704884293) (lf 1603336999258325028) (lf 3195179)) (node (lf 125905424130181) (lf 15906513101) (lf 139104396091565) (lf 3211615))) (node (node (node (lf 756683911430455428) (lf 16644177936) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040583343) (lf 1540282755446358086) (lf 17249018089)) (node (node (lf 12147925125) (lf 12080144436) (lf 12147925125) (lf 12147925125)) (lf 8254906427) (lf 12913288357382577635406) (lf 3252619)) (node (node (lf 14966546575) (lf 139652339056726) (lf 14966546575) (lf 14966546575)) (lf 1026937276495052932) (lf 131407277777095) (lf 3522871)) (node (lf 88859811084653856798556166) (lf 14027448519) (lf 110620845065368920025317422) (lf 3457381))))) (node (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (lf 127004935774343) (lf 16040714439) (lf 132507192058031)) (node (node (lf 112709673787525) (lf 98966515908636) (lf 112709673787525) (lf 112709673787525)) (lf 62125695688745) (lf 122609976631495) (lf 8523849851)) (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (lf 1126004372998078618) (lf 140202833862871) (lf 3350935)) (node (node (lf 999887088542466190) (lf 131956428636256) (lf 999887088542466190) (lf 999887088542466190)) (lf 5839052807) (lf 9076870068535266394278) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (lf 11879653543) (lf 7583965201) (lf 1657386792661942320)) (node (node (lf 13892968591) (lf 12080021539) (lf 13892968591) (lf 13892968591)) (lf 132503030800529) (lf 16711885013) (lf 141304224768237)) (node (node (lf 12282159251) (lf 15772074038) (lf 12282159251) (lf 12282159251)) (lf 8523341883) (lf 53332689952801) (lf 3227925)) (node (node (lf 10805813393) (lf 139653412798566) (lf 10805813393) (lf 10805813393)) (lf 180325276237892) (lf 1117020816129425576) (lf 3162443))) (node (node (node (lf 2617319431) (lf 3309947) (lf 2617319431) (lf 2617319431)) (lf 401453) (lf 5704933395) (lf 1007667)) (node (node (lf 1812111379) (lf 15436374118) (lf 1812111379) (lf 1812111379)) (lf 3557187621) (lf 53332555817045) (lf 141304358887647)) (node (node (lf 1777801) (lf 1925187) (lf 1777801) (lf 1777801)) (lf 175926021586976) (lf 1153045214162190496) (lf 3326245)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 68727060930605) (lf 3424599))) (node (node (node (lf 2751537159) (lf 85771570872336) (lf 2751537159) (lf 2751537159)) (lf 7449468967) (lf 1531270608053633044) (lf 17114800375)) (node (node (lf 10182981046450943836164) (lf 117659019165736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 105015642742935) (lf 105181121531399715726917660) (lf 141303956250849)) (node (node (lf 1946329101) (lf 16644735060) (lf 1946329101) (lf 1946329101)) (lf 6778560517) (lf 1062977070778040516) (lf 3457327)) (node (lf 6641602578041397330052) (lf 1062963875027648652) (lf 8855504637150434525356) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 16040714383) (lf 140203773452463)) (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (lf 62125695672361) (lf 8191327264458147414166) (lf 114248139091603012690067514)) (node (node (lf 1252030384766599174) (lf 131953475846196) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 8389091381) (lf 17114603743) (lf 3514795)) (node (node (lf 999903581216882830) (lf 126459138850916) (lf 999903581216882830) (lf 999903581216882830)) (lf 98531217821735768159698950) (lf 9076870067985174806694) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (lf 15637749897) (lf 132505178595473) (lf 141303419347177)) (node (node (lf 82209907429036952849055752) (lf 548899) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691421747) (lf 6376104027) (lf 16980590828)) (node (node (lf 14429642887) (lf 139650191573046) (lf 14429642887) (lf 14429642887)) (lf 69823216705591) (lf 12986944728738600452128) (lf 3293463)) (node (node (lf 303139) (lf 2031851) (lf 303139) (lf 303139)) (lf 180325276237832) (lf 909419) (lf 3293515))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (lf 892973) (lf 14698586323) (lf 1666398938913718322)) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 51133398294557) (lf 9445881521099197104318)) (node (node (lf 1270064576834273307) (lf 2031811) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 680003) (lf 15504023779) (lf 3375401)) (node (lf 88253503491431971867082756) (lf 7315529805) (lf 110016382146554406048989228) (lf 3359067))) (node (node (node (lf 9731907719) (lf 9664225296) (lf 9731907719) (lf 9731907719)) (lf 12819243183) (lf 118761551708356) (lf 17114783959)) (node (node (lf 14295408787) (lf 11275165736) (lf 14295408787) (lf 14295408787)) (lf 2039991) (lf 53332690001999) (lf 1157564758855909600)) (node (node (lf 87971467575444) (lf 125358687682646) (lf 87971467575444) (lf 87971467575444)) (lf 125908377247941) (lf 1062977070777794724) (lf 3506485)) (node (lf 56628003282983) (lf 7449747535) (lf 62129856897103) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 7583965263) (lf 9372026984762365821102)) (node (node (lf 1171471) (lf 126454307012636) (lf 1171471) (lf 1171471)) (lf 62125695639569) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 12282159251) (lf 12214362166) (lf 12282159251) (lf 12282159251)) (lf 368669) (lf 140202699579599) (lf 3178761)) (node (node (lf 6509830161) (lf 16644866148) (lf 6509830161) (lf 6509830161)) (lf 127008023044231) (lf 136905372803303) (lf 3293511))) (node (node (node (lf 11074117765) (lf 3473779) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 132506252353681) (lf 9445818464107210014928)) (node (node (lf 6493974569610265067656) (lf 14228414548) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691405331) (lf 8255168603) (lf 69827243663423)) (node (node (lf 1237129) (lf 14362894422) (lf 1237129) (lf 1237129)) (lf 17114325179) (lf 141302345490641) (lf 3326235)) (node (node (lf 1351843) (lf 17047576702) (lf 1351843) (lf 1351843)) (lf 745551) (lf 1958123) (lf 3375445))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 14698569875) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307680279) (lf 53332555767837) (lf 141304359002353)) (node (node (lf 102814874558611) (lf 17047249022) (lf 102814874558611) (lf 102814874558611)) (lf 1728707) (lf 59930162274341) (lf 3506473)) (node (lf 125905692598437) (lf 7315496973) (lf 132507057823949) (lf 3178845))) (node (node (node (lf 92918464454789) (lf 125353990062096) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 118761551593620) (lf 16577650871)) (node (node (lf 10537312389) (lf 138549740404776) (lf 10537312389) (lf 10537312389)) (lf 136351657132200) (lf 69825364418639) (lf 3195139)) (node (node (lf 14966595739) (lf 131955757547606) (lf 14966595739) (lf 14966595739)) (lf 1026937276964839618) (lf 1612349146651181094) (lf 3424567)) (node (lf 30239724199943) (lf 7449862223) (lf 69826438291535) (lf 3375461)))) (node (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333088032240467976) (lf 62128917192781) (lf 1657386792662171728)) (node (node (lf 13892722831) (lf 138548935098396) (lf 13892722831) (lf 13892722831)) (lf 132503030849681) (lf 15101272279) (lf 2072701)) (node (node (lf 1761431) (lf 123157516910646) (lf 1761431) (lf 1761431)) (lf 8389042205) (lf 9371954918371161194702) (lf 3490065)) (node (node (lf 15100813469) (lf 15772467302) (lf 15100813469) (lf 15100813469)) (lf 5436399685) (lf 132506789388457) (lf 3424585))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 1080987069898653840) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850312) (lf 15033720928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 14967070875) (lf 1720444884831944766)) (node (node (lf 1220745) (lf 15302418532) (lf 1220745) (lf 1220745)) (lf 1144019321196298414) (lf 1013431976446263456) (lf 3293473)) (node (node (lf 1351717) (lf 16913465468) (lf 1351717) (lf 1351717)) (lf 1794253) (lf 68727060930661) (lf 3490133))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 51132995510293) (lf 1859795)) (node (node (lf 46731190509573) (lf 100066832859176) (lf 46731190509573) (lf 46731190509573)) (lf 1396149973036711958) (lf 68725718556749) (lf 141304358904033)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 6778626117) (lf 1603340847750348836) (lf 3244331)) (node (lf 99517413499013) (lf 14027432077) (lf 139104127590605) (lf 3318163))) (node (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (lf 16040452239) (lf 1540282755446358038) (lf 17249018073)) (node (node (lf 14295408773) (lf 13087703092) (lf 14295408773) (lf 14295408773)) (lf 12819325083) (lf 123710025195735) (lf 3260675)) (node (node (lf 14966841499) (lf 125359358771296) (lf 14966841499) (lf 14966841499)) (lf 1630279) (lf 128108608413863) (lf 3277117)) (node (lf 88859811120685952352403462) (lf 14966989007) (lf 110621361578709332567638062) (lf 3506533))))) (node (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (lf 127005875364007) (lf 13893165199) (lf 140203907735759)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 118211661586583) (lf 8389615707)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 483381) (lf 15101321431) (lf 3416479)) (node (node (lf 999903581619568790) (lf 16644833376) (lf 999903581619568790) (lf 999903581619568790)) (lf 6912794631) (lf 8781695141208057757862) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (lf 128104984289445) (lf 62128917192721) (lf 1657386792527724592)) (node (node (lf 927837190414786694) (lf 12080930868) (lf 927837190414786694) (lf 927837190414786694)) (lf 797232803100295312) (lf 16711950553) (lf 140754468946156)) (node (node (lf 14429642899) (lf 131953610063926) (lf 14429642899) (lf 14429642899)) (lf 4228309039) (lf 53332555735073) (lf 3162391)) (node (node (lf 15100813469) (lf 16107044971) (lf 15100813469) (lf 15100813469)) (lf 1477224662940811272) (lf 1117024664621465768) (lf 3195211))) (node (node (node (lf 4764803079) (lf 3342715) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 6107619411) (lf 811091)) (node (node (lf 5570207763) (lf 1335403) (lf 5570207763) (lf 5570207763)) (lf 3557187605) (lf 68725987057755) (lf 9445881521099734106334)) (node (node (lf 972865490509791368) (lf 16107044931) (lf 972865490509791368) (lf 972865490509791368)) (lf 1597507) (lf 1859683) (lf 3211559)) (node (lf 55528088969221) (lf 1679437) (lf 68726792429645) (lf 3473751))) (node (node (node (lf 2751537157) (lf 92368640737296) (lf 2751537157) (lf 2751537157)) (lf 7449600047) (lf 1531274456545656852) (lf 16712130791)) (node (node (lf 10182981059645553156114) (lf 123156577386536) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9076653868811560468630) (lf 1826911) (lf 1157564759124410608)) (node (node (lf 86322065875085) (lf 138552693194836) (lf 86322065875085) (lf 86322065875085)) (lf 55531042086981) (lf 1062977070778040484) (lf 3375413)) (node (lf 8412490009117514285188) (lf 1695823) (lf 9298240007368015970476) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (lf 8486322024707362447522) (lf 8781650092566125265038) (lf 131407143362735)) (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 7583703085) (lf 9076798002144061571222) (lf 17114833147)) (node (node (lf 1252047976952643590) (lf 16644472884) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 434221) (lf 140202699612375) (lf 3522821)) (node (node (lf 1318945) (lf 15301697636) (lf 1318945) (lf 1318945)) (lf 127008023109831) (lf 132506789404901) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 79724190736521) (lf 1335363) (lf 79724190736521) (lf 79724190736521)) (lf 3959857203) (lf 6241869907) (lf 17181941996)) (node (node (lf 14429905047) (lf 14227767363) (lf 14429905047) (lf 14429905047)) (lf 69823216672815) (lf 1585320401457250336) (lf 3326231)) (node (node (lf 319523) (lf 16912449643) (lf 319523) (lf 319523)) (lf 180325276221448) (lf 876643) (lf 3342667))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 14295916691) (lf 2056439)) (node (node (lf 10403111059) (lf 2031651) (lf 10403111059) (lf 10403111059)) (lf 12148056213) (lf 68725718605853) (lf 9445881518900173848766)) (node (node (lf 10537361555) (lf 16912449603) (lf 10537361555) (lf 10537361555)) (lf 811075) (lf 1876069) (lf 3408169)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 110016824881924623630434348) (lf 3391835))) (node (node (node (lf 92918464454791) (lf 116557896908816) (lf 92918464454791) (lf 92918464454791)) (lf 11879702671) (lf 118761551708308) (lf 17114783927)) (node (node (lf 99516339626131) (lf 15771959336) (lf 99516339626131) (lf 99516339626131)) (lf 1482921) (lf 69825498701911) (lf 1157563659344281824)) (node (node (lf 87971467575436) (lf 126458199326806) (lf 87971467575436) (lf 87971467575436)) (lf 117111747289221) (lf 1892455) (lf 3522869)) (node (lf 30239321546759) (lf 6375989319) (lf 62129856897071) (lf 3228003)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 62128917192783) (lf 1974385)) (node (node (lf 1216014781417381894) (lf 10469859356) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 7583703057) (lf 136903762043093) (lf 17114816699)) (node (node (lf 14429642899) (lf 13087719478) (lf 14429642899) (lf 14429642899)) (lf 1024045) (lf 14967038159) (lf 3326217)) (node (node (lf 1297089471455658000) (lf 138553766936676) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 963883583311200390) (lf 132506789404841) (lf 3342663))) (node (node (node (lf 13221601413) (lf 3506547) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 1080987069898670284) (lf 9445818464107210014896)) (node (node (lf 7674566190327676371080) (lf 14362001443) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 104576584825608357357961242) (lf 69826438225983)) (node (node (lf 1777815) (lf 15033172035) (lf 1777815) (lf 1777815)) (lf 12819292335) (lf 141302345441489) (lf 3178785)) (node (node (lf 1368227) (lf 16644964464) (lf 1368227) (lf 1368227)) (lf 12175328519692063703106) (lf 1925347) (lf 3391829))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 1220629) (lf 17046683683) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 68725987057741) (lf 141304359002337)) (node (node (lf 120407060603027) (lf 117661971955796) (lf 120407060603027) (lf 120407060603027)) (lf 1859779) (lf 1603340847750594628) (lf 3522857)) (node (lf 99517145063557) (lf 100344827939109294114897932) (lf 132507057823917) (lf 3277149))) (node (node (node (lf 11342520453) (lf 126453501706256) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 1761367) (lf 16712130793)) (node (node (lf 12147990677) (lf 139649252048936) (lf 12147990677) (lf 12147990677)) (lf 516155) (lf 12913153249393756520526) (lf 3219847)) (node (node (lf 10403111055) (lf 16644751446) (lf 10403111055) (lf 10403111055)) (lf 954875284410613892) (lf 1612345298024710182) (lf 3473719)) (node (lf 56628540203047) (lf 7449731087) (lf 69826438291503) (lf 3391845)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 1333091880732508168) (lf 62127843418129) (lf 1657386792662171696)) (node (node (lf 113811198713999) (lf 139648446742556) (lf 113811198713999) (lf 113811198713999)) (lf 97318390276241) (lf 16711885015) (lf 8389615725)) (node (node (lf 12282159239) (lf 125356540198966) (lf 12282159239) (lf 12282159239)) (lf 11658900732827557789724) (lf 1843297) (lf 3522833)) (node (node (lf 1319057) (lf 131956831289446) (lf 1319057) (lf 1319057)) (lf 4765294601) (lf 136904835899561) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 3195259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 1728595) (lf 9445818463007429755056)) (node (node (lf 7674638256168252833928) (lf 15301640227) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 14698569883) (lf 1720444884026638398)) (node (node (lf 14563844233) (lf 15435874371) (lf 14563844233) (lf 14563844233)) (lf 516145) (lf 1153045214564909216) (lf 3326241)) (node (node (lf 29140078370853) (lf 17047683198) (lf 29140078370853) (lf 29140078370853)) (lf 1695939) (lf 62129722662989) (lf 3539285))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 1531274456545771588) (lf 1859763)) (node (node (lf 46732801187861) (lf 11274838056) (lf 46732801187861) (lf 46732801187861)) (lf 1396146124410372118) (lf 51132995575837) (lf 141304224751857)) (node (node (lf 1946378261) (lf 14227955796) (lf 1946378261) (lf 1946378261)) (lf 5167947781) (lf 130307766132933) (lf 3260715)) (node (lf 125906229502117) (lf 15906480325) (lf 139104127590573) (lf 3375457))) (node (node (node (lf 9887797121271134814221) (lf 139647641436176) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 16712016089)) (node (node (lf 14295670933) (lf 116560312827956) (lf 14295670933) (lf 14295670933)) (lf 16845889723) (lf 140202833862875) (lf 3293443)) (node (node (lf 14966513807) (lf 126458870415456) (lf 14966513807) (lf 14966513807)) (lf 5839118407) (lf 127008828350631) (lf 3211583)) (node (lf 96218610196615) (lf 16040730831) (lf 110621361574202983892762670) (lf 3539301))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 16040845519) (lf 140203907735727)) (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 7583703087) (lf 122609976533143) (lf 8523833435)) (node (node (lf 47832446984211) (lf 12080472116) (lf 47832446984211) (lf 47832446984211)) (lf 483357) (lf 140202833862863) (lf 3449251)) (node (node (lf 999903581619568782) (lf 138553498501216) (lf 999903581619568782) (lf 999903581619568782)) (lf 56630687948871) (lf 9076843046387410583718) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (lf 11342749833) (lf 132506252353743) (lf 141303419363565)) (node (node (lf 18143082831881) (lf 12214255651) (lf 18143082831881) (lf 18143082831881)) (lf 1080961229026328744) (lf 1117015867454570708) (lf 140754468946156)) (node (node (lf 118209782145171) (lf 16644489270) (lf 118209782145171) (lf 118209782145171)) (lf 8523341879) (lf 1585320401457348688) (lf 3211543)) (node (node (lf 123705863938193) (lf 16108052592) (lf 123705863938193) (lf 123705863938193)) (lf 1477224662940811272) (lf 1117024664621449384) (lf 3244363))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (lf 368677) (lf 5839151123) (lf 811059)) (node (node (lf 82814444134824463330082835) (lf 1925283) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 29140480991253) (lf 53332555816989) (lf 9445881521099734106302)) (node (node (lf 50029725442067) (lf 16107724912) (lf 50029725442067) (lf 50029725442067)) (lf 565315) (lf 6913040483) (lf 3227943)) (node (lf 55528894341157) (lf 5436448837) (lf 68726792429613) (lf 3490135))) (node (node (node (lf 2751602697) (lf 98965710602256) (lf 2751602697) (lf 2751602697)) (lf 91277957943850287122137102) (lf 117112149942421) (lf 16712130775)) (node (node (lf 10537312403) (lf 125355600674856) (lf 10537312403) (lf 10537312403)) (lf 1499317) (lf 53332690034775) (lf 1157564759124410592)) (node (node (lf 720662262378037388) (lf 139652204838996) (lf 720662262378037388) (lf 720662262378037388)) (lf 55531042021381) (lf 1044961022799544484) (lf 3391797)) (node (lf 1368103) (lf 5436465223) (lf 1957999) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 1712209) (lf 140203773255855)) (node (node (lf 918828891648401540) (lf 123155772080156) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670225) (lf 9076770979996205891734) (lf 16980599003)) (node (node (lf 1252047979033059334) (lf 138550545711156) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 434205) (lf 14967070935) (lf 3547567)) (node (node (lf 2214830097) (lf 15772450916) (lf 2214830097) (lf 2214830097)) (lf 118211393151111) (lf 136904835916005) (lf 3227973))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 123709085556881) (lf 141303419314385)) (node (node (lf 114908697043081) (lf 1597603) (lf 114908697043081) (lf 114908697043081)) (lf 3557187603) (lf 8255152219) (lf 2089087)) (node (node (lf 1237141) (lf 14228676692) (lf 1237141) (lf 1237141)) (lf 11732696719070832541742) (lf 1585320401323032608) (lf 3162395)) (node (node (lf 417827) (lf 16913358972) (lf 417827) (lf 417827)) (lf 647245) (lf 1007723) (lf 3391821))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 14698602707) (lf 2023651)) (node (node (lf 12013756563) (lf 2031779) (lf 12013756563) (lf 12013756563)) (lf 99517749035156) (lf 53332555767885) (lf 9408965512754617893054)) (node (node (lf 12550643867) (lf 16913031292) (lf 12550643867) (lf 12550643867)) (lf 1614019) (lf 59930162520133) (lf 3424553)) (node (lf 88255274414894044026257412) (lf 7315497029) (lf 110016824868412175078228012) (lf 3440987))) (node (node (node (lf 11342520455) (lf 117657408552976) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 972894631594852500) (lf 16577781975)) (node (node (lf 117108525670547) (lf 131952670539816) (lf 117108525670547) (lf 117108525670547)) (lf 2039989) (lf 69825498701903) (lf 3162371)) (node (node (lf 86321998758028) (lf 14362173526) (lf 86321998758028) (lf 86321998758028)) (lf 125907840311429) (lf 61029808136231) (lf 3359031)) (node (lf 56628540153895) (lf 7449731143) (lf 69826572574799) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 6510223437) (lf 62129856946257)) (node (node (lf 9731956871) (lf 131951865233436) (lf 9731956871) (lf 9731956871)) (lf 97318524493969) (lf 14564384981) (lf 16846119099)) (node (node (lf 1237127) (lf 116560447045686) (lf 1237127) (lf 1237127)) (lf 1024029) (lf 17114587351) (lf 3293453)) (node (node (lf 1319069) (lf 139653278580836) (lf 1319069) (lf 1319069)) (lf 1035941177349128326) (lf 136904835915945) (lf 3375433))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 1433763) (lf 1080978823360118928) (lf 8892402629997261095088)) (node (node (lf 7674638247921714299016) (lf 14362632278) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 14967070931) (lf 1720444884832075870)) (node (node (lf 1319061) (lf 15033983072) (lf 1319061) (lf 1319061)) (lf 17114325175) (lf 141302345375905) (lf 3211553)) (node (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (lf 1695949) (lf 2056427) (lf 3424597))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 1062946280693858444) (lf 1744981) (lf 2056403)) (node (node (lf 46731190509587) (lf 17046986878) (lf 46731190509587) (lf 46731190509587)) (lf 34638307581975) (lf 53332555702301) (lf 141304358969585)) (node (node (lf 14698373275) (lf 123159530176596) (lf 14698373275) (lf 14698373275)) (lf 1613893) (lf 1603340847750594596) (lf 3162411)) (node (lf 125906229469349) (lf 14027432133) (lf 139104396091597) (lf 3342685))) (node (node (node (lf 11342585993) (lf 131951059927056) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 52232641372183) (lf 16712130777)) (node (node (lf 14295474325) (lf 100067638165556) (lf 14295474325) (lf 14295474325)) (lf 1007675) (lf 12913288357932669026382) (lf 3227907)) (node (node (lf 12819062927) (lf 138552827412566) (lf 12819062927) (lf 12819062927)) (lf 1026932878448541828) (lf 1612349146650951718) (lf 3506487)) (node (lf 56628540137479) (lf 100949364644900102929432590) (lf 69826438094895) (lf 3424613)))) (node (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (lf 1333091880732491784) (lf 7584096337) (lf 13577312605488510795824)) (node (node (lf 11745222791) (lf 11274616867) (lf 11745222791) (lf 11745222791)) (lf 132503030833321) (lf 136904298930389) (lf 8389501021)) (node (node (lf 14429642887) (lf 126456051843126) (lf 14429642887) (lf 14429642887)) (lf 1564735) (lf 53332690051153) (lf 3358995)) (node (node (lf 1843361) (lf 16644882534) (lf 1843361) (lf 1843361)) (lf 5436399625) (lf 136905372803241) (lf 3490121))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 5839167571) (lf 1007715)) (node (node (lf 1204243) (lf 15302156388) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 16846119067) (lf 14093884496544365527102)) (node (node (lf 1777813) (lf 15436636262) (lf 1777813) (lf 1777813)) (lf 516129) (lf 1153045214564843680) (lf 3178789)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (lf 1794255) (lf 62129722662957) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 12544200348022960848916) (lf 1728691)) (node (node (lf 46732801122309) (lf 13087604776) (lf 46732801122309) (lf 46732801122309)) (lf 1396149973036613654) (lf 68725718556701) (lf 141304224751841)) (node (node (lf 2214830101) (lf 15772319828) (lf 2214830101) (lf 2214830101)) (lf 6778691653) (lf 130307766132901) (lf 3309867)) (node (lf 125905692565637) (lf 13758931085) (lf 130307497500845) (lf 3408225))) (node (node (node (lf 86321394720901) (lf 10940022812) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 1540282755446259734) (lf 1153058410315186392)) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (lf 12550824091) (lf 15101321435) (lf 3318163)) (node (node (lf 14966841495) (lf 15033262176) (lf 14966841495) (lf 14966841495)) (lf 6912860231) (lf 131407143297191) (lf 3350935)) (node (lf 127005338443943) (lf 14027448463) (lf 140203907735783) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11e2345c5af0d15 0x13ac23c49c18702 0x1c400d49c3870e 0x20e43f049c580d6) (w 0x272634186ba938f 0x59a4e5c43f08f5 0x190422e49cd84a2 0x190435d49cf8d42)) (q (w 0x62402d840c93a3 0x274e135826f0a12 0x20844eac84b0fe9 0x27661ef808e93af) (w 0x276e33585130911 0x1e5c4eec8570f7d 0x15d432382dc93bf 0x1c2438588050eee))) (q (q (w 0x7bc23f87c50f8e 0x215c3b747098702 0x278e425884893c3 0xb624f2c6a10fbe) (w 0x734117832d03d2 0x1bc437c873f0eb6 0x279e00386ef0dee 0x1b124f4c5e90d71)) (q (w 0xdda4f5c6510cae 0x11ac23685d10072 0x27b6225868f0d4a 0x27be35d864305b5) (w 0x1c1c385885b0eee 0xf0a4f8c7c30f8e 0x11ea4f9c50909fe 0x195c23649f58c92)))) (q (q (q (w 0x1a924fcc6a513ef 0x10fc23049fb8d1a 0x27fe335848c93fb 0x19bc1cb4a018236) (w 0x2152501c48b091a 0x3b40b34a0590ae 0x45c00d4a07829a 0x19442484a098222)) (q (w 0x278c410448b8916 0xaec15c81588923 0x283636889fa9417 0x25844b285d112b1) (w 0x28462a38570941f 0x1eca509c0fd08d9 0x285e3df8a1590ae 0x1aa250cc83f0f49))) (q (q (w 0x215c3ee4a1b8d1a 0x14b450fc855143b 0x288e50b84629443 0x20b6388882d0c95) (w 0xbb4512c2ef11e1 0x28a60cf8144944f 0x1f12515c6d10cfd 0x1d92516c805104e)) (q (w 0x19142ac4a2f93c2 0x28ce42587b49463 0x28743df4a358fbe 0x1f9251bc479143b) (w 0x28e63c487e58fce 0x1d9c1654a3b8a5a 0x20e43db4a3d8e0a 0x28fe282848c8f6f))))) (q (q (q (q (w 0x11e4520c6410d6d 0x2364178890c9487 0x117a513ca27148b 0xc9c35d445f887e) (w 0x2926101805e948f 0x286a525c8570f01 0x1c9c0854a4d8daa 0x1c9e4f087808217)) (q (w 0x602527c34305b2 0xbc44404a51832e 0x3f44454a539132 0x65c0c14a559106) (w 0x29663b782d894af 0xcba52dc5b90d55 0xab632182ad0d6e 0x1ffc197c857103d))) (q (q (w 0x243407e896294bb 0x29862e886ac94bf 0x1a9a37fc6ff0e55 0x1c9c1a1472b8cb2) (w 0x299607e896694c7 0xed43af87db0f55 0x181c11e4a67845e 0xfd45214a698b66)) (q (w 0x1c0c3b043f187e2 0x112423643f5845e 0x290e4e884788ec3 0x2802535c6910479) (w 0x65c0a24a018a2e 0x3d407b88fc94db 0x28e41a14a5594aa 0x1c0c3964a6f8a5a)))) (q (q (q (w 0x29c642587668e5b 0x252e467894b0035 0x29ce17482f1124d 0x1daa53ac5d70d59) (w 0x118c16587bb0fce 0x1ee253cc2ab14ef 0x29f63fc8a7b904e 0x14ba53fc55908c6)) (q (w 0x292c42a4a81946a 0x2a0e54084649497 0x1eea542c65f08e1 0x197c24747bb8fce) (w 0x2a262dc86ac950f 0x122a545c1a50289 0x215c3ff4a8d8a0a 0x23d2548c7f3151f))) (q (q (w 0x1a1c35d4a9385e2 0x2a5e34784c0952b 0x8ba54cc64908c5 0x142c2a0475f8ebe) (w 0xcbc42a4a9b833e 0x2a7635e8623065f 0x27a254fc32f0d71 0x274423d4aa19496)) (q (w 0x22dc4998a089547 0x22cc5044aa58236 0x3ac00d4a09925e 0xa445274aa781f6) (w 0x1b744bc8973064e 0x20843124a4f8da2 0x4cc0c44aa98b76 0x6340c9886f0176)))))) (q (q (q (q (q (w 0x2a9e553846c8267 0x8e425c86c10d31 0x5344e246c18476 0x2a9e2248aa6938b) (w 0x145c50086570d9d 0x2ab617788fc9557 0x2abe17582ef11ed 0x291a558c2eb122d)) (q (w 0xc9c16c4ab389ca 0x3cc073801a956b 0x1d3c41c8784956f 0x2aee25d851a9573) (w 0x2af60c481810802 0x17e41da8a191029 0x216c3e38a42957f 0x1dcc3bb87070e16))) (q (q (w 0x290e19384ed05b2 0x216c560c8390f85 0x291c562c4791587 0x13b452186430c92) (w 0x2b1e41c879a9487 0x2b2e1d58ac98fc2 0x1a343624acd8a5a 0x216c41c8772959f)) (q (w 0x2b4e35d82d915a3 0x1d6c56ac8370ded 0x94c2f24ad7800e 0x1d3a56cc5630ace) (w 0x8644118adb9072 0x159c2dc81bb0c4a 0x2b543d34add8ac6 0x149a56ac3b5000e)))) (q (q (q (w 0x18fc2ab49e593ca 0x2b86276847895bf 0x2b8e3da884b0f31 0x1c4452c4ae58746) (w 0x1302573c79714b3 0x176c2b24ae982a2 0x2bb632382d895d7 0x1562577c2ab05b1)) (q (w 0x287c35d4af18386 0x60c17d833a95e7 0x27843cb4af58312 0x1c06381870095ef) (w 0x1552381c2b701a5 0x1ed43fa845d0c8a 0x17e435c47f58e0a 0x13bc3b9870710b6))) (q (q (w 0x3823b9cad305b2 0xacc22e846106c2 0x1c8440a87730c92 0x1d5c3ac86f10dea) (w 0x92c1848317045e 0x13443da88490d42 0x149a37ac3270d06 0x1f9c3e347738fca)) (q (w 0x11e457cc7771093 0x2bf60e1821895f7 0x272257fc4bd0cc1 0x1f7442d8529067e) (w 0x1f0c38887071603 0x134421f84790f7e 0x1f0e1938aee8e23 0x1982581c32715a5))))) (q (q (q (q (w 0x3742304b058d1e 0x28dc2944b0789a6 0x2c2621f8478946f 0x18ca585c41f0a5d) (w 0x14a2586c63b049e 0xcdc3634b0f943a 0x1b34240867e9623 0x2c4e24a867e8903)) (q (w 0x82a58ac4010729 0x1b3258bc2690446 0x1a5411e4b19962a 0x1d4c148821c9637) (w 0x107c1d5879f0e16 0x2c7657c82dc8e17 0x1e7a58fca431249 0x2c8e3a98b218fce))) (q (q (w 0x1232592c21d0756 0x10942964b278a1e 0x2cae1af84649653 0x2132596c35f08b9) (w 0x1bdc0034b2f8f6e 0x285c57046f78df2 0x61237cc43f08c2 0x13b43884b31829e)) (q (w 0x2cce01d81e28e23 0x207259ac35f1205 0xd7c48e4b3787ea 0x2cee1e786a09673) (w 0x1f84383879b0745 0x271c3a747078a5e 0x1d5638787548e9f 0x2b9a3bcc70f0ef1)))) (q (q (q (w 0x107c1d549c7864e 0x2cf60a7816c95cf 0x8ba387c70f0ed9 0x2b24297476d95ae) (w 0x6ec1ab856695af 0x2d0620f83a2967f 0x15523adc75b045d 0x1e9c1da4b438c7e)) (q (w 0x209641388248f4f 0x14bc3128b458fc6 0x107c1af8706968f 0x2d2e1af83a29693) (w 0x2d364ca86d1132d 0x2d3e36886d7136d 0x2d3c4df86dd1371 0x2d4e32c82ce96a3))) (q (q (w 0x2d56349851115d1 0x2a0a5abc4d31505 0xa4457e4b59883e 0x1ed454c82ca96b7) (w 0x1d323b3c7050ece 0x209c3ce4a9993aa 0x33e06782be96bb 0x107c5a582ab138d)) (q (w 0x2d7e5718462938f 0x11925b0c07f02e1 0xc0a382c7050f6a 0x17742b24303829e) (w 0x2d961ab846296c7 0x190c35d4b678ace 0x2dae267845c96d3 0x1bbe37886ef000d))))))) (q (q (q (q (q (q (w 0x14a2378c8270ea1 0x2c7423e475189a6 0x11fa5b7c2ab16db 0xcdc3674b71820a) (w 0x2c2e3ef8b0a96e7 0xf0a58dc5b71635 0x2c3c5704b7582a2 0x1a343634b0f89da)) (q (w 0x2c5e0da8b1696ef 0x22125bcc43f15c1 0xd441ca4b7b89a6 0x17e41918b3696fb) (w 0x2cde35b86bb04ca 0x159a5bfc41f12e5 0x70c10d4b8186e2 0x2e16272848c9707))) (q (q (w 0x2df25c3c14d02d5 0x20ec3974b8980ba 0x2dfe1c68b7e8e5f 0x2e2e23f8a1d0a59) (w 0x11ca5c6c2a10171 0x13b447a4b8f86e2 0x5340694b9191c6 0x1b3a5cac0ef1727)) (q (w 0x2a9c47f4b978666 0x243c36889111486 0x128c33f8aaf05de 0xdec33281b503ce) (w 0x2e662bd805d06a2 0x2cc05d80870869 0x28e42974b9b8346 0x134c5cec3431473)))) (q (q (q (w 0x219c5cd88830322 0x107c385806100ce 0x290c19388ff071a 0x9cc48589110522) (w 0x243c10586dd0da2 0xbc45138aad162e 0x79c1758aaf05de 0x147402e837b036a)) (q (w 0x67405d4b999732 0x184033887d173f 0x290c4884ba18e16 0x243c47f8401159e) (w 0x127455782ef072a 0x19940f38b990cfe 0x15ec02e835106f6 0x34422a4b998afe))) (q (q (w 0x2e9620f8b8a9747 0x2e9e06e84d30df1 0x1c2a5d4c7971695 0x1c405a4bab80c6) (w 0x1c2a5d7c035175b 0x25cc4378bb180ce 0x2c8c5ad4bb391c6 0x65c44d4bb59696)) (q (w 0x19840678180976f 0x2c0a5dcc2c1036a 0x107c5da4b038556 0x1a045818925176b) (w 0x2ee627281e71772 0x2cce5758b330ac5 0x2cca581cb031239 0xdd42b34b338bb6))))) (q (q (q (q (w 0x198415f800b03c6 0x2eee59983c30d1e 0x19840a280cb057d 0x2c0c385868100c2) (w 0x121c5dc8bbb1322 0xdec0f384e50906 0x8e411882c106a2 0x82c13882730476)) (q (w 0x10d2581c05d036a 0x2ee605d80b307b6 0x1c2c030806710e6 0xf0a5dec51d1322) (w 0x2cce5998bbb089e 0x622501c11b1405 0x9c45818a03090a 0x82c1398351154e))) (q (q (w 0x2d42242c05d036a 0x79c5de8485176a 0x9cc36e8b1706f6 0x8ec33f8aa71666) (w 0x17410582310472 0xd44160849d05e2 0x2ed45a64485836a 0xc3c44b4a0396a2)) (q (w 0x2eee5da81971607 0xc9c3e1829114c5 0x6345dd891d1322 0xdec0f384851406) (w 0x19fc5538b330dba 0x82c11882390476 0xb0424e82f100ba 0x1d2a242c1b506a2)))) (q (q (q (w 0x298e3b78a0390ae 0x259c3e18bbb96b6 0x12144ac8ab112c2 0x2ccc36886dd03ce) (w 0x8e411d867f154e 0xbc402e820b0462 0x6d41a882c1093a 0x23d44e388e6890b)) (q (w 0x121447088db11de 0x8e411d8aa71666 0x1b74368820b0462 0x12741c6867f05e2) (w 0xdec33281b503ce 0x15f42bd805d06a2 0x12161758b990582 0x271e46d8a4311c5))) (q (q (w 0x21a258fcb1f12e5 0x1c2c0308067173e 0x4cc5274b339486 0xdd2099c4a30cfe) (w 0x25ac05b8add006a 0x1840338bb510de 0x1c2c155813312aa 0xa44599891916fe)) (q (w 0xd441bd8665163e 0x10141fc8401076e 0x293e36e863a8267 0x271c13482710266) (w 0x6d40f382f10416 0x15fc2be857b06f6 0xe541fc82eb1732 0x4ce02e8351090a)))))) (q (q (q (q (q (w 0x82c47a82691741 0x79c3688b5105e2 0xfe4175837b036a 0x1741a88395080a) (w 0x26e45d8887c938f 0x50c47a8a4f0176 0x19fc1788b170282 0x101409989c7159e)) (q (w 0x12141ca840107f2 0xd441bd866503ce 0xbac2bf857b00ba 0x12160a8816a8267) (w 0x46c0c089c50289 0x271e0c989c590f6 0x271c1a1828f1389 0x1741a881b5156e))) (q (q (w 0xdec5218977064e 0x1f0c3b788570f02 0xa3c43d49c583ce 0x27140c681a30686) (w 0x9cc138830f1136 0x1e04178820b11e6 0x25dc3b7849d10ae 0x79c52183270f86)) (q (w 0x24a402e837b036a 0x19c5cd887a8edf 0x23cc139870b00c2 0xe341788b170416) (w 0x1741bd81b503ce 0x26fc36b8b510a3a 0x2e6417581330ede 0x18405d887a938b)))) (q (q (q (w 0xe543858bb107f2 0x2c5c10588f304e6 0xdec0da81e705e2 0x1dbc5a8805d06a2) (w 0x4cc4e28b9905d6 0x2a04583476f832e 0x19824e2c43f09a6 0x226a4e3c15901a2)) (q (w 0x4cc5cc876f061e 0x9c420081888267 0x4d4105839504e6 0x19fc178849d0282) (w 0xd4433281b50266 0x4ce175857b00ba 0x1dbe1bd81e71485 0x1a82527c0d508c1))) (q (q (w 0x2e8c3304a818b76 0x60c17d80cf0d32 0x271a55bc351157a 0x12fc57f49c78d32) (w 0x82a25fc197138e 0xd4455349c785e2 0x2b761888132954f 0xc0618082ff0cc1)) (q (w 0x2bfe1a884871629 0x33c24186c10cc1 0x8e408d81810312 0x22740cb8ab68907) (w 0x79c5b6831b020a 0xb0434d837b036a 0x259c4bc843f1366 0x149a18dc92b0556))))) (q (q (q (q (w 0x28643ec46c1943a 0x2eb227cc4f9076a 0x1a545cb4a1980fe 0x2c1e13980a4956f) (w 0xb8457ccaf908f9 0xd44202839485c3 0x82c1388aaa962b 0x12740da82eb05e2)) (q (w 0x62c25f84829557 0x1aec154810509ca 0x1dc442c8ab505be 0x9cc13886f51096) (w 0xc9c105823904b2 0x79c1758aaf05e2 0x228c484805d036a 0x18544888683120e))) (q (q (w 0xbbc28e869b0dd2 0x23f2241c05d1556 0x12741778483154e 0x174332856d036a) (w 0x2b74099857f0afa 0x219c0308b9e8907 0xe541fc8bb10e16 0x1b5c485835106f6)) (q (w 0x82c1398a431222 0xbc45138b1711fe 0x79c1758aaf05de 0x2b7402e837b036a) (w 0x6d44e344838906 0xcbc30e44bf80ba 0x17c414186f58d6e 0x2aae3418a46954f)))) (q (q (q (w 0x128c33f4add89da 0x2c7c3b78916963f 0x2cce24e867e8edf 0x1dbe58f876f12aa) (w 0x12061a884811631 0x1dbe58f876f12cd 0x50c05d87111765 0xfe431d849d0282)) (q (w 0xd441bd849d072a 0x1dbc13981e70cfe 0x7fc02e82710902 0x120c17584bf04d2) (w 0x4cc332857b0afe 0xbbc18d89108e23 0x12741ca83bf0802 0x2c7c24087110cfe))) (q (q (w 0xbac25f827304e2 0x199428e81330906 0x15f42bd805d06a2 0x129433f41338afe) (w 0xbac4e3431b9312 0x6d418d848104e2 0x1c9c16f431b80ba 0x199433f43958686)) (q (w 0x15ec332831a8903 0x2dd218dc1330afe 0x27cc0c48185080a 0xc444df448386a2) (w 0x4cc4c486df097f 0x2c8c1d4457b8636 0x15fe1fc853a8afb 0xbbc48847118802)))))))) (q (q (q (q (q (q (q (w 0x11722bdc57b0e4f 0xc44480476f965e 0x1d5410c49c7930e 0x1b4417789c69633) (w 0xc6c2bd86d90266 0x15ee224846e8637 0x155a4e3c8570fe5 0x18725bac2cb0c8e)) (q (w 0x18fc35f4a9f953e 0x19142b84b7f8ae2 0x137c4fe4b9788fa 0x2e7e21183aa9733) (w 0x1ada5d0c0990175 0x137c2304ba38bd2 0x2ece4e388549763 0x161a5dac83910b5))) (q (q (w 0x2ef6332858f0a96 0xeb25dfc08502e1 0x13ec2444bc195c6 0x285c2304bc3889e) (w 0x1f9c4034bc59396 0x2f26516847c978f 0x2f1c3cf4bcb8aee 0x20023cfc3a90aea)) (q (w 0x100c3094bc79096 0x17cc2fa8a66979b 0x2f463228574979f 0x208a5e9c9df0751) (w 0x200c30e8bd59072 0xcb42788a6697af 0xfa41e585c30656 0x188c30e86b90d6e)))) (q (q (q (w 0x215c41c881f10b6 0x7bc2bb87ff1006 0x188a5ecc5e90d06 0x2f5c2b94bdb903e) (w 0x2f764eb861c97af 0x191c3f388070ae9 0x18fc2b847c78f8e 0x11f43e382e097bf)) (q (w 0x1f1e41c87f685c3 0x15523fbc39f0c45 0x16e43534a7d94fa 0x2ed65da880297c3) (w 0x27ca42aca1510a9 0x20124f9c8fb1212 0x2f1c3da4805904e 0x10fc59a84628f6b))) (q (q (w 0x2f1e2138540942b 0x2f8e21385010a81 0x162a3ffca030ffd 0x79c2f38a0386f6) (w 0x1fe641387f897cb 0x1e6a5f3c0fb08d9 0xeb4312879b97aa 0x9f25eac0670846)) (q (w 0x2f4423e4be98132 0x2fb60a7816a97d7 0x82a5f7c7ff0aed 0xb8e13882e300b2) (w 0x1efa5f8c5d10d4d 0xd7c23e8559138e 0x22623dfc5470702 0x271e06a80f51762))))) (q (q (q (q (w 0x11ba5d8c0530b0d 0x12443124bf381fa 0x195436344918d42 0x2fde334858b17eb) (w 0x150a5fcc4230759 0x1c040034bfb87b2 0x2ff634184908e03 0x11725ffc5030915)) (q (w 0xeb23cec79d14f6 0xe041704a7b80ce 0x300e04c81889803 0xeaa525ca4b0d79) (w 0x108c2f486230f36 0x301e2a38572980b 0xea2604c50313fd 0x1e6c3114c0b96be))) (q (q (w 0xa441478876981b 0x1e2e3c6878a981f 0x5c2608c4230c49 0x151c2ba4c138066) (w 0x1a043554c158702 0x306612682a6982f 0x306e02880550165 0x200a60ecbb50d79)) (q (w 0x139429e48039072 0x30862c5899e983f 0x2f12611c54b0b01 0xbc2374bc5887e) (w 0x309e0338b9e984b 0x2c6a614c6830d71 0x30ae36686c90c0e 0x1a0416d831f0d91)))) (q (q (q (w 0x19542b44c2d8c86 0x8f419986c8985f 0x19343664c319636 0xd7c4ca46cb8d96) (w 0xcc12881e48d9b 0x276601a89d89867 0xb8a583c055160d 0x6cc61942e3836a)) (q (w 0x8360da820c9867 0x1a6215fc1b7057d 0x16cc30846998b6e 0xe5e1a883968c23) (w 0x11521b9c34f06e5 0xd3c1ba445586a6 0xdde1a7837686eb 0x82a1bcc34f06f1))) (q (q (w 0x6d4107420b836a 0xe661a88398841f 0x178a309c5b30c25 0x16c42f245e38b62) (w 0x7960d981e48bcb 0x2c4a0f1c1b303c5 0xbfc0674b138cce 0xbfe2d98bcc819f)) (q (w 0x17322e7c5a90b9d 0x16a42e545cd8b52 0x17262d485c88b97 0x7e20fdc1ad03f5) (w 0xd1c1b441f9835a 0xe2e1a4838a86d3 0x17ea0e5c1ab0395 0x16ac2fe45fb8b56)))))) (q (q (q (q (q (w 0x17e62d585f88bfb 0x7322a4c5ad0a91 0x6ac0e741cd8356 0x28660d18a18839f) (w 0x27b2241c19b0905 0x13cc1f849ed8782 0x2f361498bd487e3 0x274a5e7c5ab179d)) (q (w 0xaac156426d84da 0x274e0d589e6855b 0x1a37ec6fd000d 0x1bec00346f38de6) (w 0xa63868028800f 0x8ba063c71f018d 0x1d6411746fb8eae 0x8be3ae822e8e1b))) (q (q (w 0xed2133c76304cd 0x1e941da471f8f46 0x1d663d483b48eaf 0xed23aec7ab0769) (w 0x1ebc1ea43b58f5a 0xfde3d883f687ab 0x12d23b1c7cb0969 0x1f4425a47a38f9a)) (q (w 0x12d63e784b48f4b 0x15223d4c7ed0a91 0x1fac2a447ab8fe2 0x15263f785488f5b) (w 0x192a3d7c82f0c95 0x20d432547b19062 0x192e419864a8f97 0x1a2a3e6c8410d15)))) (q (q (q (w 0x20f434547cf908a 0x1a2e421868a8fa3 0xfda063c857018d 0x215c3b143f790ae) (w 0xf5642583d48ec7 0x1eba3d1c84b0f45 0x209c13347af9096 0x1ec641c87b084cf)) (q (w 0x1e9238dc7e70e35 0x1e3438e47a58fce 0xa63c680288e3b 0x1bea392c83b0e49) (w 0x20ec38f46fb9076 0x1e3641f880c8e3f 0x1c32379c83f0de5 0x20fc3ab470d907e))) (q (q (w 0x1eb641f87ac8eaf 0x1c8a3e8c83f0fa1 0x20dc3a34723906e 0x1e3e41b878e8e8f) (w 0x1a3d4c8370f51 0x206411740079032 0x1d6640c8758845f 0x1cc238bc7db0e2d)) (q (w 0x1f6c39d47318fb6 0x1e4e3ed87928e77 0x1d7237ec7db0df9 0x1dfc3a1475d8fb6) (w 0x1cce3bf87328e87 0x1cf238ac77f0e29 0xef400d473d8efe 0xd4e1a9801a877b))))) (q (q (q (q (w 0x6a1a7c34f0035 0xd4400d4345868a 0xd561aa801a86a3 0x6a1dcc3b90035) (w 0x237c00d43c18782 0x1f6e49d801a8eff 0x6a3f3c92f0035 0x254c00d47eb929e)) (q (w 0x1fbe4a3801a8fdb 0x6a3f8c9330035 0x24fc00d480d922a 0x209e49b801a9033) (w 0x6a417c8fb0035 0x641e1401b9112 0x20c645783c28033 0xf0a007c00f0785))) (q (q (w 0x231c4184015802a 0x33e0db80ce8787 0xd521a2c8ad0689 0x6c43d543558372) (w 0x15260d885488f57 0x1ea23d6c1b10f59 0x22843bf47a98362 0x1f6e45f87da8eff)) (q (w 0x1faa3f3c8b30fcd 0x235c3f647eb91a6 0x1fbe46587ee8fdb 0x20323f8c8b70fe1) (w 0x230c40c480d9152 0x209e45d88269033 0x6a417c8a5105d 0xeec4f6401b90fe)))) (q (q (q (w 0x20ce0e18b749063 0x226a41ac1c30ab5 0x252a41bc30f0622 0x26ac00780150032) (w 0x474089894a9073 0x80433885868227 0x20ee3bc82da8403 0x10b4319483d90c2)) (q (w 0x195c354483f8ba6 0x16ec608484188da 0xe044824843852a 0x111c1c186f6908b) (w 0x2412425c47b08fe 0x265a42bc90b0bd2 0xc5c441488986be 0x11341a748af8622))) (q (q (w 0x272a463c4731426 0x179c35c48df93e2 0x23ee32a86810b16 0x2ca48ac689148d) (w 0x2b5213bc26b04ee 0xeb2497c4430882 0x2b5c1d64933883e 0x24ee3aa821e926f)) (q (w 0x29aa49fc2530bc5 0x93e35686a9049e 0x251e0f581f10ed9 0x18724a7c68d0d91) (w 0x7bc2b949538bce 0x2a524f3c5470bd2 0x106c1da49ed89d2 0x19643554a6b882a))))))) (q (q (q (q (q (q (w 0x21c16785e3152b 0x2b560b88c33010a 0x301a56bc657091d 0x296c3124b7583de) (w 0x304615a830297ab 0x30d62f384e50d89 0x30de2d485ab0c39 0x30e60d681ab0431)) (q (w 0x1a3c287844f15d1 0x114409280d29877 0x30f6076814d056e 0x173a61fc4c30769) (w 0x14a2620c75d1022 0x13a44f68c43943e 0xacc16d4c458986 0x153e2a787ae988f))) (q (q (w 0x14a2624c4c308b9 0x145c4a74c4b89d2 0x19ac4a74c4d8cd6 0x15462a887ae989f) (w 0x31463c3882517a9 0x1a443544c538686 0xc74117877a98ab 0xc7604b8188845f)) (q (w 0x2423bdc4c71895 0xec1bb4c4b87be 0x7bc2ba4c5787ba 0x11b262dc54718b3) (w 0x143c41c4c5d8206 0x17a42b84c5f8a2a 0xb62631c54718c3 0x133c5334c658c86)))) (q (q (q (w 0x1aec29385ef0d12 0xb72633c9ed0d7a 0x543f64c6983da 0x2ca635c9b3001e) (w 0x14ba636c097010a 0x28144f74c6f8836 0x1fa43ee877913df 0x25342dd855498e3)) (q (w 0x31ce1a3834d1272 0xdda63ac0d508d9 0x5c423883df006a 0x16bc3504c778206) (w 0x31ee28a848a98f3 0x252a63ec66b0d9d 0x1ae263fc1250256 0x1172640c25d04be))) (q (q (w 0x1af2641c34b068e 0x1732642c25d04be 0x322638f8c879016 0x322e2d482450796) (w 0x3202644c5a91911 0x320612e825b18ca 0x2fa2646c2450b99 0x1b4c5674be9866a)) (q (w 0x324619b894e991f 0x15d2649c5ad0aad 0x16a463c4c958c8e 0x17141b287f498f3) (w 0xf1c5a186a0992f 0x1242ba4c998b8a 0x97c12d8c069937 0xfb41f98570993b))))) (q (q (q (q (w 0x326e0238c9a993f 0xb62650c517137d 0x17fc31d4ca3863e 0x329e2a38554994b) (w 0x156a654c4110f4d 0x1aa2655c3cd07a2 0x204a656c2cf0cb2 0x32362d48c8d07ea)) (q (w 0x32be2d785ab0d6d 0x32c619186890d75 0x326a659c3d10aa9 0xfac35b4cb58a8e) (w 0x324a65bc4ef0a5a 0xec1a74c938b52 0x32ee10282e49973 0x86a65ec5d903c9))) (q (q (w 0x543ed4cbf8046 0x1bb2660c00f0032 0x330e36486cf0bfe 0x32e2662c31f0d75) (w 0x4b41724cb98366 0x3326272848a998f 0x1fd2665c1bb0ab5 0x3322666c3c70796)) (q (w 0x205c2fc4cc986f6 0x334627786ba999f 0x27ea669c6890d71 0x10ac05c4cd58bb2) (w 0x1b4c50d4cd78136 0xf1c1e589ce99b3 0x1d7440885ca878f 0xa04144875e99b7)))) (q (q (q (w 0x337e3698cd499bb 0x6400780150fe1 0x2b241d64ce192e2 0x2ae410e4ce38a5a) (w 0x33961928ab98686 0x299a565cacb0a5d 0x110422e4ce79962 0x292e525834299d3)) (q (w 0x27ba675c6910d55 0x1f9429749ef93c2 0x33be3ff821c99db 0x7bc2ac8a990435) (w 0x1a3c41c4a998a8e 0x33ce196875e99e3 0x2ea67ac5e70d6d 0x9d411e4cf7813a))) (q (q (w 0x195434885870b02 0x33e635686a90bb2 0x272267dc6910d4d 0x9e46184c439886) (w 0x335666a8c4f159e 0x33f611e85d90d4d 0xdda518ca3108b9 0x19542c14cff801e)) (q (w 0x164c36b85ff0d8a 0x1b1432a85809a03 0x164c68085ff0266 0x1de44044d018dae) (w 0x30ae19c8c2a9a07 0x341627784e90eb9 0x341e27784e90f4d 0x1d2a624c4411891)))))) (q (q (q (q (q (w 0x646354a5994b2 0x12542364c6b9366 0x218435e4d098892 0x343628b89509a17) (w 0x151c0f78cef0ae9 0x343e20186ce99df 0x14a2688c3f90869 0x10846714d1389b2)) (q (w 0x345e26889289a2b 0x346626885bb0fe9 0x269c00c80150fdd 0x6dc58283c29a37) (w 0x27ba68ec35506a2 0x9d410549ef864e 0x14b268fc5870b02 0x123c272810518e2))) (q (q (w 0x28d42324d218912 0x34963a7821c9a47 0x2ae2078c0f108dd 0x28d42304d2783de) (w 0x1842695c5291a53 0x313c5678d2d84f2 0x1a0c5508342989f 0x301c109861c9543)) (q (w 0xd4a697c8250aae 0x9340594d3188a2 0x34d604381709a67 0x1b1a4fdc5d713f5) (w 0x2ca69bc6070672 0x197c1674d39812e 0x1b5c33f4d3b9866 0x287c4e44d3d8cc6)))) (q (q (q (w 0x35061fe86129a7f 0x350e3ad874703f1 0xe8a6a2c3dd06ed 0x14b26a3c349068e) (w 0xdec1d24c9f993e 0xc940fa82d8874b 0x352e0fb82dc9a93 0xfae1f583e70ae1)) (q (w 0x17ec6034c9f993e 0x2ec01580b89a9b 0x353e1eb88388173 0x160a6a8c50d0911) (w 0x1abc2c0831b8636 0x100c1cb4d538cc6 0x2bfa2bcc5791aab 0x10842964aff80b6))) (q (q (w 0x1d460c887509aaf 0x1bd26acc7af10b1 0x2a7a37ac5e90d06 0x1af254fc5bb0d06) (w 0x20943114d5b90be 0x30161c08c049abb 0x28fa6afc053072d 0x15aa6b0c49b0236)) (q (w 0x1445d84d638b72 0x35962e9856a9763 0x11ea6b3c3811599 0x35ae2948d69943a) (w 0x15526b6c12111b5 0x4842464d6f8b72 0xa542128b469ae3 0x123420083969ae7))))) (q (q (q (q (w 0x199c228848f1aeb 0x35e62f486bc9aef 0x188c6bdcb450a5d 0x270461a85709afb) (w 0x21405e4d7f8702 0x360e2ee86aa9b03 0xfbc2f8868914cd 0x281423c86bd0d76)) (q (w 0x29742bb4d8593ba 0x2f465e889c09b0f 0x36262ea81dd0ac9 0x1dfa4e2c1911389) (w 0x160a6c5c0e701e6 0x356a099c5810266 0x356e4e085e91092 0x15926c6ca171659))) (q (q (w 0x152c2b14d8f8a96 0x11242474d918b1e 0x2bce57985289b27 0x19942c7854b0265) (w 0xdf41f883f69b2b 0xfc650289dd0bde 0x186a1fbca2d0ae1 0x198c4a74d97865e)) (q (w 0x151c1af8a7e9b33 0x27745478b969b37 0x36765da86b8972f 0x11f26cfca7d08c5) (w 0x151c2ab4da193ba 0x36962228d6a9b47 0x12c625584b108c1 0x369e0d681af05b1)))) (q (q (q (w 0x25426d4c54b0cc1 0x46c2464dab864e 0x320e2688c829b5b 0x36ae29e86d91b55) (w 0x36be276832713e1 0x23e26d8c19f0a79 0x36d61888db385de 0x36e636f8db7929a)) (q (w 0x14f26ddc5e71b29 0x12946d84db99b72 0x1d4627687509b7b 0x622303c6070d95) (w 0x2b826dfc6cb04f6 0x12845094dc193ba 0xd1c1a48b409b87 0x14ea6e2cb211683))) (q (q (w 0x10cc29f4dc78342 0x372e05181889b93 0x373633485ff0d89 0x373e22484971401) (w 0x15fa6e8c29b0165 0x103c1d1457f8a02 0x3c1a24dd38a7e 0xffc0c443458032)) (q (w 0x375e21089369bab 0x2bc26ecc66f091d 0x78a6edc34d068e 0x18242c54ddd84a6) (w 0xd341a48c589bbf 0x378e2b084709bc3 0x1f226f2c50b0d95 0x1b443544de79076))))))))) (q (q (q (q (q (q (q (q (w 0x65c0b84de98d1a 0x37b617888dc9bd7 0x51258ccb190ff9 0xae07981710056) (w 0x150269bc68d1a6d 0x10042474def8852 0x12542464df1891a 0x126451f4df38cce)) (q (w 0x36663688d98947f 0x15626fac03502e1 0x122a6fbc7690ff2 0xa3c1a14df9893a) (w 0x37f65ae83a89bf7 0x35663418d591555 0x17a44f48bb50ae1 0x19fa6ffc34d0692))) (q (q (w 0x1ae2700c6650b26 0x163c2404e03864e 0x634207853a9c0b 0x1e2c41083430c4a) (w 0x16ec63987fd13aa 0x19fa703c94d1272 0x1232704c6d90cc6 0x178a705c48900b6)) (q (w 0xe3c2454e0d87ba 0x199c5994e0f8256 0x112424a8e0a9c23 0xc9c6ff4e138cce) (w 0x81c20386129bff 0x19fa70ac5870b02 0x385e33384990dc6 0x12645ff848b1c2a)))) (q (q (q (w 0x199c1c9858700b2 0x38662e8856497ff 0x186a70dc1a50a79 0x78a70ec55513ae) (w 0x38862b38e1f8bbe 0x24e447c8ddb11b9 0x179c6ca82ef05e2 0x388e188894c9bb7)) (q (w 0x3896155832705b5 0x2c241d1851f08b9 0x1fec4ee8b210f76 0xd2c1a48af10fe6) (w 0xe8a713c34d068e 0x251420f8291181a 0x24e46ca85e70bfe 0x24d417888dd1c4e))) (q (q (w 0xd2425184a5125a 0xbbc47c8c0d868e 0x25143418dfe9c53 0x1b7c3718951129a) (w 0xbc42d04dff8db2 0x38b62ed86ac9c57 0x19fc717c64d0d51 0x67c08b81889c63)) (q (w 0x1b1469686c89c67 0x2ad271ac6631a5b 0x38e64048e378ef2 0x7bc5214e3b8c86) (w 0x1b5c56e89509487 0x25444a68ae11586 0xd2c1a486d70dba 0x37846e288069c7b))))) (q (q (q (q (w 0x38fe07b846c9b8b 0x11b2720c449092e 0x9b405d4e43897a 0x193432b8e0a84db) (w 0x2fee5fd86ac9c8b 0x14ea723c2ab0f5d 0x67c2a14e49885a 0x3936226846c9c97)) (q (w 0x33ea1a2c0150689 0x250c1a24cfb8ba2 0x250e06a8144868b 0xd12727c2550bc9) (w 0x195c352434589fe 0xf5c1ec846b1ca3 0x39560cf853a9ca7 0x23e472586df1c45))) (q (q (w 0xa446a14e2385de 0xc4a088ab051a 0x22ae0cd853a8007 0x164c4a0cde11279) (w 0x388e71189489a87 0x24f272bc1a50a85 0x198c332895118c2 0xa54211862298c3)) (q (w 0x36ce5788db29cb3 0x36e272dc44f1c15 0x1aa26dcc949033e 0xd1272ec58b0caa) (w 0xd167118db907f6 0x201c6dccb211a8d 0x17a41a683490ae2 0x398656387849cbf)))) (q (q (q (w 0x31cc6f08d911279 0x1e643cb89d5151e 0xd1c1a48067074e 0x244c35682f111ba) (w 0xf641eb840f1292 0x10bc435842d128a 0x381a731ce23068a 0xa546ff893d1b22)) (q (w 0x1b7c29b85331b56 0x10bc4a2886b1cc6 0xd141eb842d07b2 0x12944a489131c46) (w 0xd2463043459292 0x2d0449a486b869a 0x24d25a0cb5d068a 0x318648983451b8a))) (q (q (w 0x24e45788db90ff5 0x23e4630893d0b1e 0x107c1a6834705de 0x2b3a630c345126a) (w 0x15c44a885e71a1a 0x27545478c7318c6 0x199c6a387990f2e 0x24d420f834d0692)) (q (w 0x24f42ce8939068a 0x343663088dd0b2e 0x2a3c639868d1afd 0x1e643cb866313aa) (w 0x24c45708d4712a2 0x165c2ce893d1a1a 0x1f1420f8c6111ba 0xd341a583491682)))))) (q (q (q (q (q (w 0x19fa2cec345126a 0x21ac4a8893d1c52 0x27745478ae11bc2 0x237420f8d470f2e) (w 0x244c1a5834905e2 0x21ae2ce8345126a 0x24c25a0c2910c45 0x16762ce886b1c22)) (q (w 0xe8a310c8250c41 0x15d2435c7c516ba 0x1de46854c61951e 0xa1c0018ab498e7) (w 0x1ae466986230c86 0x20a46ed8913064e 0x1de43cb8a051642 0x351c3cc89d50f42))) (q (q (w 0x24d420f8e5f127a 0x25343688951068a 0x1af2001c59d1b6a 0x13b46ac459d9442) (w 0xd1449a834d0696 0x36ca510c9130556 0x244c6a1880113aa 0x24e42cf88dd069a)) (q (w 0xd1c00189450b32 0x343607b8d089a17 0xc4a286dd1b6d 0x351e685867f1a87) (w 0x19944a88a431279 0x244c1a48d470cc6 0xbc446e8345126a 0x24c4333867e9a8f)))) (q (q (q (w 0x342e6858d431a8e 0x1ecc6068a8f1281 0x24b45108c8312a2 0x24d424e89310946) (w 0x23e44898d0b068a 0x29844a6494185de 0x23e471389391282 0x38f4251892d05de)) (q (w 0xc4a2849d1262 0x244c6858345126a 0x21c05e40039bda 0x1b4c69b43458862) (w 0x24b63698cd49227 0x12224a0c11b0289 0x41416e4a21872e 0x3f424b8760981b))) (q (q (w 0xe00189489907 0x872593c44f164d 0x113c2464cd583ce 0x159c6ee85629a17) (w 0x25226a1c65b1a6f 0xcdc1724d4785d6 0x35fe33982e49ab3 0x1a342e886d30d49)) (q (w 0x2dce3368b729b57 0x87a6d9cbe10aa9 0x1d1c0fd4db5851e 0x36e612881e29b6f) (w 0x35626a3cd470005 0x643f34d598cda 0x37164af8015001e 0x304658d83331821))))) (q (q (q (q (w 0x376e150829b047a 0x122c24683931a61 0x25c5244d318cde 0x21c0b44a498726) (w 0x378613786129bbb 0xea26f6c6690b01 0x37fe60a8381042a 0x381e2ff86690b11)) (q (w 0x3846195832d14cd 0x78a711c49f0cfd 0x1b745304e278076 0x8062a582009c53) (w 0x1c02675cceb0479 0x56271ec0d901be 0x3c68d4e5f85f6 0x113c6a84d1b934e))) (q (q (w 0x45c5364d518cd6 0x397e72f81829cc7 0x1842100c5910401 0x30e2732c27b0816) (w 0x2a8a733cab514c6 0x30e2734c32709da 0xe0414885750ffe 0x163c2cc88c11192)) (q (w 0x1562735c1b1035a 0x10f43d74e6d86be 0x13b445a8667091a 0xc9c3b88ad309ca) (w 0x6b417588a7156a 0x39be34181b1035e 0x10fc41687b11601 0x22d445884ed09a2)))) (q (q (q (w 0x1a0c737849d0946 0x399a3d8c1b1035e 0x6340a24b018522 0x1e0410b834300c2) (w 0xc9c3ba89e10de2 0x227c4538291156a 0x6bc0d682f105d6 0x19ec06a8e678356)) (q (w 0x1ec446886dd1192 0x39be18888a28f63 0x1b44738c8d105de 0x1ec63d88e7391aa) (w 0x235273ac2f1113d 0x1b8c36c88c91cce 0x3543d888b9094a 0x21247348e728f63))) (q (q (w 0xb743bc88610eee 0x39c2733c1af035a 0x22d473388b90dbe 0x41408c811b114e) (w 0x10fc3df47b18f62 0x399e1488c388f7f 0x2fca5e4cbc90ae9 0x4842474bf38946)) (q (w 0x6c40d58e6c9cd3 0x2906520847a9ce3 0x2352739ca631569 0x1f22580c8c91602) (w 0x7745b14e779c6e 0x17fc3348b769cf3 0x39f617788cc9cf7 0x292273fce671191))))))) (q (q (q (q (q (q (w 0x1b745804a4980da 0x2c060d781ad0da2 0x1ae260ecc1d0ae5 0x107c3114e8195a2) (w 0x3a161ee83749d07 0x3a1e36786570925 0x291a744c4e51745 0x10842974e8b90b2)) (q (w 0x3a3e2018b7c9d1b 0x39f47374e918b06 0x399e3788e669cdf 0x3a4e1f082550bc5) (w 0x80646082011179 0x31ba74ac4a70289 0xcf461c4c6f899e 0x1de43aa8da71d2f))) (q (q (w 0x23543b887c29b4f 0x6b4340868d0f5e 0x39f445181b1035e 0x39bc468843f0d52) (w 0x399e73387749d33 0x3a6474dc2eb114d 0x1ec41654e99919a 0x39f445181ab035e)) (q (w 0x1da43788c389d3b 0x30e646482911d3a 0xdec1af89c10401 0x1f0c5bc8463114e) (w 0x1dac4f089dd0f76 0x6b474e87b10eca 0x13b473e88a3087e 0x22e446a8c39113e)))) (q (q (q (w 0x3a6436f86d10dba 0x80673788d1119a 0x22e640487790f85 0x2c7c7378e2f11a1) (w 0x11c261cc2011162 0x28f43b84e2f8cae 0x6ac0d781ad156a 0x1ec474d8e7d1146)) (q (w 0x234461c86d111aa 0x229a3d8ce6b1cde 0xbc444f82eb1b4e 0x227c5808e50947b) (w 0x234417588a705e2 0x1ff42ab85b91cde 0x11ac0d581b1147a 0x28f43fe855906ae))) (q (q (w 0x22c40d881ab0946 0x1ec445e42018402 0x806178889f0402 0x150a3d8c2971741) (w 0x1a1c3d74a3d87f6 0x80610088cc9603 0x2bba15cc2b90605 0x1ff43bc87551d2e)) (q (w 0x166445388bd1ce2 0x6b424e867f05d6 0x227c10088b50cce 0x30e673e88a305e2) (w 0x1b74468c31111a1 0x39f44518c391b4f 0x39f46d388a29873 0x15641ce85749b4f))))) (q (q (q (q (w 0x2a3c37887f90436 0x6ac0d687650ed2 0x31d416541b18362 0x164c45e88c10362) (w 0x6bc6d38b130b32 0x112473e88a30356 0x22d461c88b1092a 0x39fc0d5ce750402)) (q (w 0x3a7473a87690de2 0x227c73387c2835f 0x6b417582f1114e 0x6ac4648e7d1146) (w 0x6ac50d88d48357 0x39f445188d1035e 0x6b601d83748357 0x6be0d484330a81))) (q (q (w 0x19820d8c3df06ed 0xc0406781510d32 0x8065da8ba2819f 0x15220d5c1ab1199) (w 0xd343d44549869a 0x1ea61a687aa8d33 0x393a1a6c34d0f59 0x11246f947ab87c2)) (q (w 0x227e3698e7a8f5b 0x4ca451c6691a01 0x199c51f41338cca 0x22c63328da8914f) (w 0x322a45ac12b1491 0x136c64b48bd8c32 0x23260088d769183 0x3102463c0fd118d)))) (q (q (q (w 0x19ac62748cd8b52 0x235632688fa91a3 0x330a1f8c4f307e1 0xedc21c48fb8cd2) (w 0x193c2c444398876 0xf24666443b8b0a 0x16261e48c988b0b 0xfc21e3c4db078d)) (q (w 0x19ac49643f18826 0x38f461f845c925b 0x105c2088063125e 0x6ac06f83a30752) (w 0x130c26783b4947f 0x30e62a38af09493 0x1ab465686571bc5 0x11c261fc1030d52))) (q (q (w 0x32b4356865718ae 0x5c2620c1030d52 0x315e3568c4f9d26 0xbd40608c9b0ed9) (w 0xb7410c82cb04ba 0x1de43aa870f15de 0x9760d581ef0556 0x1d5412e82430431)) (q (w 0x296410c424383de 0x2dd40f78c9d04ca 0x326c06086fc84bb 0xb2c2ac82dd004a) (w 0x1d2c53889d513c2 0xb4400182ab0e9a 0x6ac0f781c30a8e 0x90c00f82ca8edb)))))) (q (q (q (q (q (w 0xb4400182ab0e1e 0x1ff41ce85588487 0x1db410d8a598486 0x151c0f785750ebe) (w 0x16ac0e182ab04ba 0x296212ec1ab16ea 0x15d410d8b750b56 0x1a623b6c54703de)) (q (w 0x99417a875b179e 0x1a844e486b70496 0x1ebc3d1885f18f2 0x272c3e0884913c6) (w 0xc15981070186 0x29660d5843f05a2 0x92c13282f50eb5 0x31e435089c90d6e))) (q (q (w 0x1f0442489e310be 0x1bbc1c1810908fa 0xb4400187210e46 0xbd46794c8b8356) (w 0x31e435089c90496 0x1f0442489e310be 0x92c3ad4c978356 0x21644238caf0d42)) (q (w 0xbd419687af105a 0x1e9264cc1ab05a6 0xb141da80e102ba 0x217c4f187af18f2) (w 0x1ea464c86bb10b2 0x325c23c837d0702 0x42437b86fd0e02 0x6ac64582d10006)))) (q (q (q (w 0x12d40ae81489917 0x202c2e585ef0eba 0x92c17a832d0df6 0x31e435089c90d6e) (w 0x325c4f1885f0e62 0x272c3e088491582 0xb440018a591916 0xd641b0835f087e)) (q (w 0x1ea4416415d8356 0xe0408382d30e02 0x11e423d89c90706 0xb4400189dd140a) (w 0x57423044b58356 0xd7c1b084b50f66 0x16ec2fc415d887e 0x1f2c1fa881d0f52))) (q (q (w 0xb4c17a832d0496 0x32bc350837d0702 0x11e423d89c90d6e 0x1eec4ee8a0510a2) (w 0x10fc0ae845d0f66 0x724165415d8356 0xbd65e0845c85a7 0x2b3a25ac43f06be)) (q (w 0x1b6c6e447318daa 0x30cc0cd81708f97 0x2f06300813294b3 0x305263cc68f0d51) (w 0x37fc2ac47b58f6a 0x2a3c5ae87f91917 0x10fc59687b30f72 0xf743564c978a8e))))) (q (q (q (q (w 0x118c71e8a489933 0xb2a64ec1ab165a 0x19b46484cc39bee 0x2bb657685729923) (w 0x151c666c3810ae1 0x33064c78cc099e7 0x1fb2680c5d90d59 0x13da6bbc11f022a)) (q (w 0x11f227bc7570fb2 0x340c16e4da78702 0x113c2494da9982a 0x65c0ac4dc98cd6) (w 0xb720c5c1890316 0x11726f1c1070566 0x278c51984db1676 0x37de13185fc9be7))) (q (q (w 0x6ac377872101c1 0x37fe12081ce81c3 0x1732727c60b0d9d 0x19142ac85550492) (w 0x28f651e853c9ca3 0x382567c6d1159d 0x14fa733c1070212 0x98c3114e6b885a)) (q (w 0x9144664e6f84b6 0x432738c61b0c46 0x39d616d82d9008e 0x39ee02780530915) (w 0x299a73ec1251a61 0x15642ab83cf0b7e 0x13c435b4e7f8356 0x13cc5334e938d0e)))) (q (q (q (w 0x3a74bc1ab09e2 0x1a9274cc42f0852 0x196c2384e9b8bba 0x14b41e485289d3b) (w 0x199c36e867e9d3f 0x2cde0d58b369d43 0x2f3a5ecc1ab17b1 0x6ac6334bcf8356)) (q (w 0x251e0d5894698cf 0x1a377c1ab0ddd 0x6ac37940078356 0x24be0d5892e8de7) (w 0x1bda380c1ab0e01 0x6ac37e46f78356 0x1d7e0d5875e8dfb 0x1d6a1fac1ab07e9))) (q (q (w 0x6ac37d475b8356 0x1c360d5870c8df7 0x339a425c1ab1095 0x6ac5334ce78356) (w 0x33760d58cdc94cf 0x3232117c1ab045d 0x6ac6c24c8d8356 0x38460d58e109b0b)) (q (w 0x25d20d5c1ab1c79 0x155271ec4a3092e 0x2552751ca6706b6 0x1b744b04ea5893a) (w 0x128c4b04ea792ca 0x39c079894a9d53 0x1bf43a481f89d57 0x3abe37e875e9d5b)))))))) (q (q (q (q (q (q (q (w 0xe0c2fc86f7102d 0x205e4e08ae107de 0xed2752ce3d1d49 0x198c5674eb18356) (w 0x3ad620f8a9c9d67 0x3ade27384c31a55 0x268a75cc4ed0d79 0x209a75dc6630cca)) (q (w 0x260400c800f002a 0x3afe38083b49d7b 0xd94060804907ce 0x11e44e58527004a) (w 0x2b043f2846108ba 0x216442d885f1466 0xe8a1f3c4ed087e 0x344a760c41106fa))) (q (q (w 0x191c2b94d138322 0xcb47408aee9d87 0x5c2740c1f50bea 0xb2a0b7c16f02e6) (w 0x9540b841738386 0x34425e81589d8b 0x47c73d81449d8f 0x1c7c3e984e09d93)) (q (w 0x3b2e164855a89c3 0xe041c181ab0f51 0x42e379810a9d9b 0x1e9a767c0c101c1) (w 0x14ea768c4eb09ce 0xd6475f4ed387b2 0x280e0f38a029dab 0x3b5e2d885b70d4d)))) (q (q (q (w 0x160a76cc05316f9 0x70c10f4edb8b1a 0x160c02e85809dbb 0x3b862da85b31dbf) (w 0x57634184ed02b9 0x2bba76bced7135d 0x42475f4ee383de 0x1a0c4f44ee5820e)) (q (w 0x3ba62e18a669dcf 0x20a2775c6471999 0x92c12e47738ee6 0x2a3c4f08ee30656) (w 0x1d344ea85570e96 0x155a195c5470386 0xd7c64b4b199632 0x3bbe19582189ddb))) (q (q (w 0x2dc2778c3810745 0x19c42c582e506f6 0x1594713856296e3 0x16d42d882351c4f) (w 0x3bd6083847a9de7 0x82a41dc1051075 0x10cc3194ef780b2 0x16cc09989810dc6)) (q (w 0x2bd277cc5b50b62 0x11fa77dc05b00ae 0xd4277ec4ed1b5e 0x68c0a280f301ce) (w 0xa9477c89aa9dff 0x3be611d8235054e 0x1e9a780c3111dad 0x1bdc07084cb09ba))))) (q (q (q (q (w 0x3be42c989aa9e07 0x3be611d8235054e 0x19942cb82230b05 0x3be42da85b31356) (w 0x27a431f8ccc8447 0x3c161928a669df3 0x72a783c47705bd 0x92c2ab4f098046)) (q (w 0xbc44d54f0b848e 0x3c3e2f48e829e1b 0x3c46182830d07e9 0x277450289d11381) (w 0x7bc0e18eee9e27 0x3c5617789089ddf 0x9fc4c78f179dde 0x3c6647682231336))) (q (q (w 0x3c6678c82ef1de5 0x3c6478dc2eb1245 0xc545334f199e1a 0xd7c61c4f1d8612) (w 0x3c6678c89aa9e3f 0x16cc21986db0c65 0xe045e84f218b62 0x2f4428b897097a3)) (q (w 0xe240848bea92e3 0x3c8e2688ed697d7 0x139449181ef12e1 0x2a3c4ee82231336) (w 0x149c3ee833712e3 0x198c36284e50d8e 0x257c79185b30b6e 0x18cc2078663163e)))) (q (q (q (w 0x26ac2d985b10dae 0x3c644d98f211302 0x3c3447682a5054e 0x2c42152c23b046a) (w 0x18ce2d985b70cc6 0x1d2c10c81c31e29 0x18cc491897103de 0x263c111899b04fe)) (q (w 0x84415382a50b32 0x198c362823b046a 0x16de4d585b30b6e 0xa942db822911d9) (w 0x18c411482a68b6f 0x8d411d82a50b6e 0x1a1426486a08b6f 0x257e64a82d88c67))) (q (q (w 0x3c5a4b8c779151e 0x3c6c111899b04fe 0x263c47685b71366 0x8ec11a82a70b32) (w 0x88e1528229054a 0x1274114c11b0915 0x123c6af8144846b 0x88e11189aa854b)) (q (w 0x8622dbc9dd1b4d 0x3640854b11928e 0x357e3bc8f06992b 0x3c1e4ee8a8f17a1) (w 0x15a2786c3f51039 0x17b45334f1586ea 0x2bf43ff8c069e2f 0x160c770820a9e33)))))) (q (q (q (q (q (w 0x2a4412e4ee18cca 0x3b8212ec1c31b46 0x8ee2da823b0b66 0x16ec18c830b04b9) (w 0x23b44848ef3131e 0xbc411d899b05de 0x88c31a89a71dae 0xbac49185b10b66)) (q (w 0xa44777898e8447 0x248c4768ef31212 0x26cc17582f105de 0x266c36e89a70da2) (w 0x88c36f89810266 0x2422111c5b50b66 0x88c4d782ef0622 0x8ee37e87488447))) (q (q (w 0x213c54787c71a5d 0x9762a38847109a 0x149a185cd0515a5 0x11722d8c41f09da) (w 0xcf44f445b3887e 0x201440f885d0c3a 0x1a0c2f485bb151e 0x23b652e8ccc8b6b)) (q (w 0x248e2df85bd14cd 0x2aac4f889f51079 0x1a845978b2c907b 0x263e5628ba29303) (w 0x18924cdc5b518c5 0x200c66649a78832 0x2e8c4c7885b0c8a 0x24224c7c3810bd2)))) (q (q (q (w 0x88c33c82ef1e02 0x24261938d268447 0x118a4d7c057072d 0xac416c49b386be) (w 0x13bc2f986b693e3 0xd7c2648ce893eb 0x111427884789523 0x1bec4054b2f8702)) (q (w 0x34be37e8cdc9a4f 0x3b5e0df8289043d 0x113415d81231729 0x7141b385588247) (w 0xd6c659852e8577 0xc8c6694b95882e 0x16f42c286249dc3 0x3c0620f85269de7))) (q (q (w 0x3c6e3ad81ed0ded 0x1a82790c2910c49 0x173a791c6850956 0x1a0c5d14f258796) (w 0x3ca6535852c9e4f 0x1bda795c4cf0a5d 0xfcc27c4f2d808a 0x7e438687449e5f)) (q (w 0xca4191875e9e63 0x3cd658381889e67 0x11ca79bcbdf13d1 0x88c4d54f39805e) (w 0x26ae0808b8e8447 0x15da79dc06b1cc5 0x79c16f4f3d83ce 0x3d0631f85729e7f))))) (q (q (q (q (w 0x1bda7a1c5e91746 0x7dc5f54f458212 0xcfc6378a6697d7 0x1c3944f47864a) (w 0x7b437e40079cea 0x151c121821a8e53 0x64c6fd42438386 0x3d2606f86f69bf7)) (q (w 0x1d747a5c1bf0ebd 0xfcc1f486229e9b 0x3d4608487009e9f 0xb3a7a9c4ab19d1) (w 0x11722afc6ab0abe 0x138a659c3651966 0x138a3eac7590faa 0x10fc4d94f558766))) (q (q (w 0x1f2e28587ca9eaf 0x1ada7acc04b0435 0x29827adc6ab0d02 0x186c4d24f5d8dc2) (w 0x3d861ac83b49ebf 0x37fe10d8dff0439 0x2dda7b1c36516d5 0x3d96334860b0672)) (q (w 0x1d7a109c213180d 0xdf475f4c078562 0x36dc3ad4f6786c2 0x3da617b882c9b6f) (w 0x29227b5c6811745 0x8242c34f6d8e02 0x32b42dc8cca9edf 0x137475f4ccb8d5a)))) (q (q (q (w 0x32fa265c0db0996 0x8c10f4cbf803e 0x67c3e54023803e 0x16bc2d6882c8f97) (w 0x3dce1ce821c9ee3 0x32566a380df1929 0x1aec1f786870769 0x1a1c4164f758d7a)) (q (w 0xd7c1ac8f671d9a 0x42a7bbc0d9087e 0x17c435e410b9a8e 0xaac0de89d29ef3) (w 0x25c02f4f7b8386 0x17fc2a58dec9efb 0xdf438f4ded8b1a 0x1c7e1e684e30fa6))) (q (q (w 0x1d6a3e9c75d0a91 0x173a145c28b0506 0x13243d34f7f87a2 0xc145884f8189b6) (w 0xebc7aa4b11861a 0x3e0e060810a9eab 0x12be25782f70f9d 0x20b23e7cf6108b9)) (q (w 0x225a17cc2d905f2 0xe0c7b34f6198ae 0x102c3674f6786b2 0x1a3c6354f858312) (w 0x3d660228f589f0f 0x11f402380410435 0xf3c3124f599eb2 0xce0198db8879f))))))) (q (q (q (q (q (q (w 0xf3e53583cf0769 0xed40d582c91eb1 0xb0e161882c9f13 0x15da7c5c0610439) (w 0x3e360f78ee30d6a 0x138a7c7c35908b9 0x3b6a271ccab0956 0x3b6e334854b0bfe)) (q (w 0x3e461c180630751 0x158a7c9c1ef0aed 0x35c2654f958caa 0x3e5e2c685628997) (w 0x78a623c107188d 0xfa41d14f998bba 0x3e5e2a58f9687d3 0x2b6211ec2230479))) (q (q (w 0x88c2414ad98446 0x30c61118c308907 0x93a007c223001d 0x88c00a424f8446) (w 0x661118018802b 0x33e2496c2231259 0x88c67e4cf98446 0x33fe1118cfe99fb)) (q (w 0x33aa6edc2231bb5 0x88c74c4ceb8446 0xbe615882f88447 0x186c312825f0bf9) (w 0xd343e8882c84bf 0x1f461588f68869b 0x73e10c8249039d 0x3d9a416c1110fd5)))) (q (q (q (w 0x3c4174e999a8e 0x3e6e192875e9ed3 0x13da7ceca331659 0x3b142f14f9f9c22) (w 0x5c466c86ab07c2 0x6440645e38d1a 0x180c5f44fa1801e 0x1faa7d1c2050536)) (q (w 0x1bf47a54fa58032 0x6400a88189e97 0x65c2f14fa7801e 0xfb41f44fa981ea) (w 0x285e50b8da687d3 0x3da600c80151ed1 0x3eae00780190efd 0x8f2303c3390c0d))) (q (q (w 0x397c0c44fad8672 0x1b3a7d7c1170142 0x29a632c82b514d2 0x3e927d8c07f0079) (w 0x1d7a7d2c00f002a 0x22027d9c305061a 0xe0c23e4fb5862e 0x151c2ac4fb78212)) (q (w 0x3eee73281889f73 0x8f433483330d96 0xce46df4fbd9862 0x3efe19c86ca9b7f) (w 0x393e33483391c9d 0x3f063678ab71f59 0x1b2a7e1c29500d1 0xe6c12f4fc58bce))))) (q (q (q (q (w 0x3ef212fc47d1b4e 0x67c447439b9b7e 0x6744314fbd832e 0x65c4404fc7832e) (w 0x3f2e14b80b29f93 0x209a7e6c0990165 0x8f27e7c0e701e6 0x8f214cc299053e)) (q (w 0x5ac042829f829e 0xcc411e4fd182e2 0x2b942314331866a 0x3f4e04c8a5095cb) (w 0x7f60fe809f00bd 0x2ca27eacec50d55 0x1a143d14b298326 0x6940d488628d0b))) (q (q (w 0x37dc1928aee8f47 0xc8457748638bfa 0x6527ebc1f90ebe 0x547d54fd99cb2) (w 0x3e8600a8fa09f57 0x3afa7edc4d31139 0x2fb411e4fdd86ce 0x98613081f897db)) (q (w 0x1f3a7efcde3188e 0x36c06b84cb0e02 0x3f8613181f88f9f 0xd1c76ac3611da9) (w 0x1ae27f2c4631fc7 0x1ea45804fe78be2 0x28cc2a38cb29fd3 0x109c29f4feb93aa)))) (q (q (q (w 0x8f27f7c6e11fdb 0xcc27f8c3311662 0x195432e82e51faa 0x36406f8eae9fe7) (w 0x166c2e88f949d5f 0x130c7b34f9597e2 0xb2c12381cc9feb 0x2bbc7f086bc839b)) (q (w 0x3b543808fe89fef 0x1afa7f4c36106be 0x30527f0caef1fc2 0x161a7fccda7145a) (w 0x165e2cb8e919d22 0x369a7fdc2ff0b05 0x2d143114a2d945a 0x1d442698d28968b))) (q (q (w 0x217c7a14d29887e 0x3d0e3e28849100a 0x28527fec6df0d51 0x2c2a7ffc9030f6a) (w 0x36ec4824b0b9466 0x252a6ddcba30d6e 0x400e0889001822e 0x20e2802c6030b05)) (q (w 0x8f2803c429085e 0x64c7464c119822 0x402621985429d1b 0x1f52805c5091071) (w 0x14247f7500d86ca 0x2c2e5858b2c9fdf 0x3dd2807c5111071 0x1c0451989d51966)))))) (q (q (q (q (q (w 0x1aec06d87df0c7e 0x311427683e7161e 0x10fc1938d290ea2 0x272a587c19109a6) (w 0x2cb2659c4ed1b5e 0x1f3a50bc43f142e 0x1b4636501189e2 0x404e3708bf098db)) (q (w 0x15925efc5e917bd 0x8f280ac5d10b36 0x9ac0c450178bba 0x406e0838ed4a033) (w 0x2a0280ec1111019 0x13440ae4b439686 0x1fe44288b4282bb 0x2cb42dd87b90f76))) (q (q (w 0xed45f58700a03f 0x6445854beb9386 0x408e08887daa043 0x4082812c6f71da1) (w 0x139c80d502189a6 0x27044e18da70746 0x270e21f8fb70702 0x3c0a813c78b1055)) (q (w 0xea459683e9003e 0x277459087bb1612 0x41c08487f30ff6 0xe046cd87bf0ab2) (w 0xfa61af843f0a8e 0x2cb23dfc5e70b05 0x28d42d84d9b946a 0x2b82814cb2d1e07)))) (q (q (q (w 0xb6a50ec5b1143a 0xe4742502b8ee2 0xb8201cc5670aca 0x8f2742c38903ee) (w 0x4246b5502d84b2 0x134c06b8191161e 0x31b2587c4ed087e 0x2a3c5f54c6d853a)) (q (w 0xe1c5c54beb93ba 0x3ba220ac4eb082a 0x4444174ee98b82 0x29f653e845ca05f) (w 0x219a813d0270685 0x1e5c76050318326 0x39bc756503387e2 0x40de1088a26a06b))) (q (q (w 0xdd280fc35f203d 0xa1c1a14df59bea 0x40ee30786cea073 0x2f4e7db838317a5) (w 0x30c281ec37515b1 0x217c5bf4c2b9856 0x11e43e28849100a 0x2dfe1c384f30be6)) (q (w 0x40fe2728dcd133d 0x267c2a585910071 0x40fc4e550418702 0x2cb43d989dd142e) (w 0x14648074a17887e 0x40fe1af8a7ca01f 0xb6a821c2712009 0x1f143bc88051dd6))))) (q (q (q (q (w 0x1562775cda70f92 0x27543d78463058e 0x72453c42c79466 0x2aac5618b08a08b) (w 0x20b2561c4f306fa 0xe04631482d822e 0x29fc16187b2a08f 0x69444b42c388c6)) (q (w 0x62473286cea093 0x407608b901c9ccb 0x367a6b9c1931ae5 0x374694504b86be) (w 0x2f4c0218b6ca09b 0x277c4e5504f8706 0x1bdc5248ed11d82 0x133c06c80df0356))) (q (q (w 0x3b041908f04a0a3 0x71c3bc8b5d05b6 0x118c53c87bd0f72 0x413c26784c320a2) (w 0x3c1621f82ab06be 0x10fc1af8a231381 0x413e0f382dc9447 0x1172829c30d179d)) (q (w 0xfd482aced51492 0xc341828d4913da 0x21243bc8a3310be 0x41c08487c90f82) (w 0xc9c77e8b7916fe 0xe0481b82ab087e 0xcfc20a8a669dfb 0x1de416d8321061a)))) (q (q (q (w 0x369c5b687c903ea 0x270a20ac3810556 0x1ecc3dc89dd16ba 0x415e2f78a669387) (w 0x416626d84c914cd 0x2702693cd270b95 0xfda360c41f0d82 0x263c1c089c10c7e)) (q (w 0x416e2f484ed07ef 0x40dc82ec3111375 0x2cc61998b30a0bf 0x544830c4271071) (w 0x694735816b0a7e 0x419619a82e4a0c7 0x28d62308a350a4d 0x417a833c42d0a85))) (q (q (w 0x142c70d505f85e2 0x41ae0a88168a0d3 0x165a80fc4d1203d 0x2ed46bc45978cca) (w 0xe0c64e4bb5a08e 0x41be760906d9696 0x1cd47eccfd90685 0x3ab437782870be2)) (q (w 0x20943e18c471f6e 0xc3c3c5877913ba 0x7243de87b30f72 0xd7c21f8a7908c6) (w 0x64c68a4735864e 0x2d7e5af89329a2b 0x2d744e980210751 0x1ee418683050ef2)))))))))) (q (q (q (q (q (q (w 0xaac53c84630f7a 0x13c4343898e93a7 0x42408389d31daa 0xe042f48b7f1dd6) (w 0x3fda838c327087e 0x278450290738e8a 0xb2c1b087650de6 0x41d619382ab14f2)) (q (w 0x1f32021c0430755 0x3fac3d78759060a 0xaac82f869b087e 0x18723acc547206e) (w 0x11f4190856f1246 0x208416d8d4905ba 0x139c3ac87710f82 0x40dc155843f09d6))) (q (q (w 0x1174345854e8eb3 0x1484182875d0c4a 0x28cc1a18ef30a46 0x1dd44f088250f02) (w 0x299a2a7c2ab05b6 0x153c19083251ec6 0x254a2a7ca33061a 0xc8419286cf1246)) (q (w 0x1dc441082db063e 0x1d644cf86690a9e 0x10fc27284eb09ce 0x26f434689490d36) (w 0x1a2e81b82ab20be 0x1d660c982950685 0x118c3ea82c91955 0x252451989d5165a)))) (q (q (q (w 0xed23e6c15b06be 0x2d2c4a9c1ab0832 0x3edc82384770e6a 0x1e643e0880105b6) (w 0x13cc27887cd0ee2 0xaac4a4869b087e 0x26d45398327206e 0x84436a89bd0dc2)) (q (w 0x3f62779c98520be 0x1e2c41282870be2 0x2b4c430885d1d5a 0x1bdc39c8327148e) (w 0x1f347aa8b2c9ec7 0x3fda3e6c15b1466 0x1f347aac77110b2 0x1f5c3a28f630d0e))) (q (q (w 0x1cd406f81ab0de6 0x237c5da8109020e 0x252434d843f1de6 0x29cc19390370556) (w 0x1b544de86e1136a 0x261482f815b0422 0x2ed618788988f9b 0x186a3e6d0370f9a)) (q (w 0x1ebc7bf83c90d62 0x204c1da845d061a 0x11f40d58f671d9a 0x1ddc41288491f6e) (w 0x1a6c21f82db0eea 0x13cc19382ab20be 0x40dc06c8a3309e2 0xe8c3cd861a9de7))))) (q (q (q (q (w 0xf441e486b11fb3 0x1ea41da845d0f5e 0x42423b81ab1daa 0x13cc155843f1de6) (w 0x40dc06c8a3309e2 0xf441e48fd89de7 0x6ac76a83b508ba 0xe042f48eeb0212)) (q (w 0x40dc21f80d91de6 0x28cc27884f3064e 0x11841ac87d49dd7 0x28cc7758ef388c6) (w 0x13cc82f869b087e 0x254c4e94fd989e2 0x3edc23b8ed50746 0x1e643e082db188e))) (q (q (w 0x13cc2788fd90ee2 0xc9c81b82ab087e 0x21744128e6e92a7 0xc9c3e18ff71d5a) (w 0x18927ecc6f30e8a 0x2d7441283ad1f86 0xf441e48fd90eea 0xaac7f483b508ba)) (q (w 0x1bbc38981ab1466 0x2bec7ec4fc381be 0x10fc7e1841306fa 0x237c08381090422) (w 0x3d5481b80df064e 0x1bcc7b187450d0e 0x40dc155821101be 0x356c46f81070212)))) (q (q (q (w 0x159a57dc43f064e 0x6ec01c8aeb1bea 0x164457d907515d7 0x41c6ad899f0a96) (w 0x56c4a988df0212 0x252481b843f08ae 0x84419386e1136a 0x29cc36a89bd033e)) (q (w 0x417c3e68993130a 0x21e23e6d037176a 0x345603080771a2a 0x1de450286f320e5) (w 0x29e43de87b30392 0x51406a8a2308c6 0x2524108835f1a2a 0x10fc1878899032e))) (q (q (w 0x42408284ed064e 0x29e26adccb3020e 0x6ec11383571286 0x267c2a590150ac6) (w 0x264c77e85d10b36 0x32cc37581051ab6 0x129c4a4905f0d5e 0x11d40cb84570a3a)) (q (w 0x29cc3e6830f1132 0x3c126adc43f206e 0x10fc5968c9d0212 0x270c7eb4df586be) (w 0x11dc3a2868b050e 0x3edc5a586f30dfa 0x1de44ee8b5d061a 0x37d43de87b30f72)))))) (q (q (q (q (w 0x2524108843f09d6 0x40dc06f80d9083e 0x3c146c689ca9beb 0x37d468a8145020a) (w 0x22640cb894901aa 0xd7c21f9037061e 0x1a2c19e82da9b1b 0x1a2e81b82ab08ee)) (q (w 0x272c29381071ed9 0x3edc7608b4b0d16 0x1de44ee8b5d0fbe 0x1ecc3dc8a330392) (w 0x36342318a790f7a 0x40dc4a4843f06be 0x414422e468b883e 0x139c275843f1daa))) (q (q (w 0x2d740214d8d81b2 0x3edc1c187c516da 0x20944318e588087 0x1ee44e180690ef2) (w 0x207438982f50f7a 0x1bbc76a90511b1a 0x84421f80430356 0x139c275841f0556)) (q (w 0x1c4e81b80df01b2 0x3b540308a4905e9 0x41408481450356 0x10fc06a80d90e26) (w 0x139c275841f206e 0x1d1419281f88e27 0x1de41a682db05ba 0x1ef43d989c3060a)))) (q (q (w 0x417c34d821108c6 0x10fc81b82ab0086 0x2094424825e83f3 0x158c3ba87770b72) (w 0x206c2a585911fbe 0x3b443ae899f0e8e 0xd5c1ac8ed5082a 0x84421f804303f2)) (w 0x107c81b82ab1292 0x7e627384eb1326 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,6287759922768338584462920419164164),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,1333091880732368901),(20,130868728892618215167950853),(21,972865490979569797),(25,98967322140813),(28,8560320698774942154901),(33,26297162202964483031351303),(92,7674638256168252850309),(99,124824616366432827151122451),(103,5152356035464600899818151333830811),(112,19949194611137382822494212),(120,7969952822025031950483),(133,243207025469734916),(137,136351724003460),(145,117110270566547),(153,9187550532977523703905),(174,4686035998007800537143),(183,122606083801228),(185,11363649242107862130708),(197,67103426624814250410000526),(213,15089819494550180372486),(214,116561924366501),(215,9445818456959444779153),(216,125357547167876),(229,10773132750418941878276),(230,762659319474213650280250245124),(231,6004316232610755275095886044381188),(241,810742502202318980),(242,1026915284316102788),(252,22655159963119361493589057512432533893603127377940),(253,10847144912193109417990),(254,7305698876042572267655),(256,13245334269153927553118),(261,819750800968704134),(262,1035927981531660455),(263,1035923583082487942),(265,108202919603131817482592293),(273,1013429776952729733),(276,122060287959238),(279,37480611379034499618013212),(282,136904097587398),(285,1328598175166021636),(286,102266259734690),(289,71951727107389222510579413653704220710),(295,1153060604707455138),(302,115154353777909426801123369),(304,10847144917140509089798),(307,128452426897000134244352014),(310,4564057206446336809721012212007047),(315,7047444454062500708488),(325,14610330271413866733609),(332,1085469776657326242),(335,783720904035377307),(338,4990042280206309504228330138943636),(342,945882303675396962261567692846),(348,1126004372998119581),(349,13134536697925339521029),(351,837769598330101906),(353,302087898578522745961986826260),(355,1032478868728189097843257540661),(361,11363649242107861958661),(368,255041945254946268964603609110),(369,105014636109975),(378,3394583760616229994504),(380,124833028297934009629335590),(383,1144046262788087982),(384,1108009767241474203),(385,1126004372998078621),(389,551278538381069840603236832342015021039654),(397,616568497283720817802066059390),(398,8191210140627239051399),(405,89767428043307229095829545),(407,3137905),(408,105015642783906),(418,72845344589573134576918664),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(436,11953940565911115702276),(441,125358554316997),(442,116561924366468),(443,125358017388676),(444,125358554259588),(453,12027736550504854511622),(458,2287643989510319243286),(459,126457663250566),(460,126458200121478),(461,633902377990552182424973082774),(466,1477290084553752584),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,986377388634980484),(481,119860593524899),(483,14021056788617746849869),(487,67798091991571342324599619614803509296),(490,126034501605920164077404172),(499,63639366426696328461942222926344003650),(500,2150190464163756914855505880842276),(501,1612345298024800335),(504,1860056472676393039),(506,1842030525603495980),(507,38387564232377724824117330),(540,131956429430928),(541,1071984270166769830),(554,981902380739747986),(559,12544200349122673803284),(576,1153058409375654104),(577,8301953676907440742550),(578,120407261946004),(581,999917878962077846),(584,37783433377477284535599152),(599,1837537925522219101),(600,1531276106215890964),(602,3726656681889508229128),(607,139654889193525),(613,262471398990104467994314973190),(624,2150173130585465956269840052797468),(625,7221399462647764378350742264905756),(635,311992929976338370547801489474),(636,311992929939422362203222278210),(676,222108194734179),(679,171550178179487354260650441217420504297900824996236923778426601494),(680,126035018155287723565793317),(687,76473782512126769482842260),(700,131407277514886),(701,972895731307806868),(702,163282174902280),(703,8302007728900203405472),(706,1878056575655616589),(708,14021128846212858519629),(715,75264155684703894810968198),(718,38387453493361538668937248),(728,12987079847173117673559),(729,1531274456680013892),(730,13245334270803194994789),(731,1860043276791988246),(740,13429788193594314358828),(741,13429734148748914294828),(742,13429788193594314162220),(743,13429788191944442740780),(753,9408979013652660330644),(754,1135039063399170220),(764,13503521126143398363182),(765,13503584177088541343790),(766,13503584176538181550126),(771,1153061708514443439),(776,1080995317645164718),(777,1144046262788145326),(784,15680241429891399680048),(793,1711436585126027349),(805,1909593318791725106),(834,126035128804232467466305562),(837,337596000569496366547333799613096809635895),(844,218259904036963),(864,34155954870293305429254226),(869,1153061708313116862),(870,1135032458745126981),(887,1751936540138848260),(888,3481897),(889,1769950938648330244),(890,38388006967749042118574128),(891,1787965337157812228),(892,38386973855493776128655380),(893,1751958533056086060),(894,1823994134176776196),(895,3318039),(896,1842008532686258180),(897,7748447747163028619411),(898,1878051627853185044),(899,3579082725450534387744),(900,3800452665381587591190),(901,4169401048307872350216),(902,1769972931565568044),(903,3547445),(904,1013428677307326624),(905,19732156734738117695914191872345500682414981570581),(906,3350793),(907,3318029),(909,3514641),(910,3547409),(911,20605184107796781495978786224519790620),(913,3252501),(914,3186967),(915,139654687866932),(916,122406174453919455710953476),(917,140754468831411),(918,3350807),(919,3186971),(920,9408979023553500029150),(921,3350811),(922,1416251144686248541011434569485480117154414612),(925,3318049),(926,3350817),(929,3350821),(935,2892073),(936,12987079838376353505309),(938,3547433),(939,14499618272979467206722),(940,1441214009675595793),(941,1783483730447679532),(942,14942340130748496445506),(943,1819512527466643500),(944,118761685950612),(945,124826092304153396034289690),(947,15384967400829044949012),(950,886454532439467932373360123940),(951,1715922041267961924),(953,1661881595122647120),(956,3547447),(957,12987079838376621506589),(959,756685010740740136),(965,3547457),(966,3219821),(967,3252549),(969,3318087),(973,3023177),(974,1481734860644696132),(975,3800470670435120627720),(977,123705862881296),(978,129661795582611912733114394),(979,14610298737421724516418),(980,224307217989731),(981,138554573168781),(982,1121518367436087446),(983,1878068121400131634),(984,7674633757517434462344),(986,1535784104560877606),(987,3449173),(989,3514709),(991,9076843046387410321519),(993,1396185707164639270),(995,3449189),(997,140203907621009),(998,77682634256467101997523029),(999,56494339979131811446129343967487238150),(1000,1860040527677186103),(1001,262474119626695511910847709250),(1002,2515281263158786803703400460992540),(1005,1026900988382969956),(1010,3514721),(1011,954843394345042004),(1013,1134987379439861884),(1014,1143994578694602878),(1015,1080944183911415920),(1016,963850593599782998),(1018,15385071001765033975876),(1019,13577312605486027505673),(1020,3481957),(1023,2941225),(1025,3449191),(1026,3481959),(1030,819735405523927094),(1035,3813600311002575922585655363221319542504570884),(1036,1035908187637710950),(1042,3481969),(1043,1008886589873487968),(1046,138548599619708),(1047,810728206269186100),(1048,9445872508950864920789),(1049,107605761626495690282967060),(1050,13134568224770857803817),(1051,16912711733),(1052,136354073264332),(1053,1950141655940522034),(1054,38388006882169101574660118),(1055,77380144857964065217847501),(1056,1153060607325020308),(1057,1657393389933207569),(1058,1035926876180766772),(1060,3514711),(1061,119998505593084561080893444),(1066,3137877),(1067,8855473082259450224692),(1073,906265805156997957200971751477),(1077,188571613446212),(1092,1144039658134085701),(1103,1148557009375518910),(1105,9408961006405741690977),(1107,1121520016703504534),(1109,1013431976446263453),(1111,12080873597),(1112,9224493560170953719986),(1114,1040449722765156487),(1116,1616862088905793574),(1118,37480722203630075017445425),(1120,1878069770868924493),(1123,7969952806079831261316),(1124,9187514495383337353363),(1126,307042076661112988414421516332),(1128,633902378470248625024578281678),(1130,115461677079162465094197310),(1135,38386863152510234679238678),(1142,1661888742552256599),(1149,631425591586668718407550746814),(1156,38387195049768031000723464),(1161,1148557009711145135),(1162,1720444882952609847),(1169,2292182188181463838263381710028846),(1174,9408979020803647135906),(1175,262468981064678267941168398340),(1177,1477242806694608904),(1179,3579082725450399875080),(1181,1950085029682249736),(1183,1080994217999302821),(1184,972895727750643848),(1185,972865490509692949),(1187,2150190453584585897409895756611588),(1189,136349240836228),(1191,9445881522749001416894),(1193,1884585851495729115696156952190615006690598940),(1199,108210298300744259745538086),(1208,130881457447797740938911782),(1216,37783433354955438108090450),(1223,4686022496006085263447),(1229,4686036006804967432262),(1235,1657386792527700016),(1237,1031443076219117701),(1239,126457663250575),(1241,1531279404348096532),(1248,1540287703718486098),(1249,6916564149266967030471194399227959),(1250,3579060210201847570461),(1251,102767845067537494347259986),(1252,1720444885033271358),(1253,1540282755446382614),(1254,6383316631413488566420),(1255,114860497212369227316109380),(1256,1720444882952806462),(1257,11601851321936635515429769528364472150105564266502),(1258,3416421),(1259,3023205),(1260,108313439240333),(1261,9408812373322977894598),(1262,3383639),(1263,2810185),(1264,3383607),(1265,3416445),(1266,37783433354953239219109968),(1267,108203546837467422882455593),(1268,14093884496544566927422),(1269,1153061708313116883),(1270,1720444883154198590),(1271,1860056471401062422),(1272,1396149973305188390),(1273,1013432525396541492),(1274,14093884496543895789647),(1275,138003206545556),(1276,9445872506201884500116),(1277,1153061709319905485),(1278,1531274456680013844),(1279,9408839395470833500310),(1280,140202229817554),(1281,9076870067985173766183),(1282,3383679),(1283,815239504021577868),(1284,116558367064148),(1285,981885336094474395),(1286,140204713124076),(1287,8744711522236567945300),(1288,1612349146651205702),(1289,118761551708341),(1290,102767107193236858792738836),(1291,42540468498611221044171734610185199638),(1292,936835043887792261),(1293,17181958397),(1294,38387564173824881884545094),(1295,3137889),(1296,609136020754362200886062203014),(1297,3800484194429417725972),(1298,12148080680),(1299,426024),(1300,1013428673481703560),(1301,9408979025203304399064),(1302,1616848896913981462),(1303,2548021),(1304,107606942186586264648056868),(1305,3416405),(1306,29319919527918515348176916),(1307,29319919527919614859722784),(1308,1445708812874547232),(1309,1445708813008764960),(1310,1153045214162182304),(1311,462838519510479095907933468170666729873429),(1312,115465033918161135642271766),(1313,38387195238940657773371433),(1314,12080021544),(1315,1720444884831944759),(1316,123314344747336099095494722),(1317,4685968442362444513312),(1318,17114833121),(1319,1531305793096949842),(1320,855770251199168654),(1321,10469310492),(1322,81919253839900),(1323,999885439275024526),(1324,8412728699897764880532),(1325,16980590701),(1326,3023207),(1327,136349441753140),(1328,140754468872421),(1329,2548009),(1330,1144013821154672724),(1331,262470492037476332793191841836),(1332,5172623588276476207135381280620706),(1333,123314603042287727034376258),(1334,972863841242349704),(1335,3579091732649252093984),(1336,3416373),(1337,1384502),(1338,140754468872397),(1339,25692699239112873404039188),(1340,25692699239113973116993556),(1341,1477224662806372369),(1342,32644723813301223768604740),(1343,30528992889958886600376340),(1344,14020088513050473963612),(1345,29319845709414273399390228),(1346,117111143162004),(1347,9076770979995400429718),(1348,17181941869),(1349,8302007697010540576904),(1350,1013428677844189334),(1351,3383655),(1352,1531292599561445461),(1353,139654687866920),(1354,16980476083),(1355,1139532766213980314),(1356,31133566403654604560826376),(1357,1153061707440652496),(1358,38387564232372776082063408),(1359,38388006967750141495722032),(1360,38388006967746290587664416),(1361,115465033918152339079282710),(1362,10134519894),(1363,38387896287284599256899625),(1364,15348254081408953876528),(1365,1720444885033271351),(1366,136903425425460),(1367,16710549556),(1368,136903425425462),(1369,1720497661725851703),(1370,1396185707164614694),(1371,1148553160883421371),(1372,2287612460464636952584),(1373,9371954918370892693659),(1374,628941247698974383220416757902),(1375,2271904730338006202848682145497134),(1376,3449175),(1377,4686035992510108131383),(1378,1724930340168548422),(1379,3449161),(1380,2892105),(1381,3579082725450534092808),(1382,3579091732649788833800),(1383,9408979025203304448222),(1384,3137847),(1385,38387896201690914952200230),(1386,5132043909858179795871860836696209),(1387,9261373529272213880982),(1388,76171182117838041390874820),(1389,3449129),(1390,14093884498192760496183),(1391,1603349094557589540),(1392,12618144956902162448454),(1393,2793801),(1394,3136315831685231443988),(1395,1477242806694625288),(1396,1126021967331868829),(1397,626467786025566783424821436453),(1398,108210298332287599078989862),(1399,1396149973036736550),(1400,13134536697924198768681),(1401,38387896215219308503482400),(1402,76774980719648480066453646),(1403,2695479),(1404,1400667318371532822),(1405,1884585851495729105792031879840842668203802645),(1406,10920927384338698674214),(1407,14966907031),(1408,15385156568508619440178),(1409,131951865233461),(1410,9335160511064878760114),(1411,113260906021007),(1412,1540282755446382662),(1413,34155881083315910609616928),(1414,9445818464106941382829),(1415,21103644618596734156301656859059920917),(1416,49183586034495471698888844787342000132),(1417,1153058409375523029),(1418,117661100007558),(1419,100067437764742),(1420,32644723813277031559643172),(1421,1148555905367113890),(1422,1544764912113598486),(1423,1153058410315186389),(1424,3514697),(1425,2695465),(1426,2951794330158475034632),(1427,1108005919353659542),(1428,1585329197751713809),(1429,1531279404817883156),(1430,1531279404817883218),(1431,1540300898462031959),(1432,9408839379524223475862),(1433,1153058410315186391),(1434,1026919676791791668),(1435,7748194942241286634894017040072748),(1436,1026920776303419446),(1437,14020088513049064480837),(1438,102815075901580),(1439,1044961022798503973),(1440,1657386792661942313),(1441,940942028867029695485570678852),(1442,1589832798251384880),(1443,34156139337732942207516704),(1444,34155881083315910609518624),(1445,1477236208819634246),(1446,9482747975546707083364),(1447,1157565308677881968),(1448,1157562001888608368),(1449,138000857333908),(1450,140202431103133),(1451,29319587432472643843104788),(1452,34155733486841473364394004),(1453,10920981453922841731110),(1454,3481929),(1455,34155733455314626705260552),(1456,720662261975359621),(1457,9335097462319832473764),(1458,1531332180906229780),(1459,841869352861222924863956205588),(1460,1720444882952634419),(1461,12544222866021097775172),(1462,26297162157928486757777430),(1463,26297162157928486959104022),(1464,56829324605287432133439569433671221335),(1465,1148555359906676919),(1466,13208364209366676987945),(1467,9445881522749001547966),(1468,12618144956902162473030),(1469,6715317457704702353462),(1470,117661570228358),(1471,4685936913318104653886),(1472,8560320698775009263749),(1473,10920927384338228887560),(1474,9076770979996205498463),(1475,87971467526291),(1476,117661570228391),(1477,29319919505397767626555414),(1478,72845455256526777146785932),(1479,1031443076219043973),(1480,9371909852130196578344),(1481,7748434238013413949587),(1482,107607384908447333017559072),(1483,15237506057473788264470),(1484,12544348967910376710164),(1485,594278926303732229409510375560),(1486,3579082725449997352992),(1487,1477242804882251784),(1488,7674638264415596716168),(1489,14093884496544566927454),(1490,34155733495849772264980502),(1491,38386973832974677473402909),(1492,1855538577518755910),(1493,4169401048307872350215),(1494,7674566190327676371077),(1495,7674732831760427630725),(1496,9076843046387410083975),(1497,3137893),(1498,16644276277),(1499,138549270642716),(1500,594278926303732231058777817224),(1501,11474383776134128279590),(1502,1121523316177813670),(1503,779210707002622097),(1504,75264524646616316440600673),(1505,9076811514592278274246),(1506,3468402264857574031380),(1507,77380144799411771631329440),(1508,31133455808773400576704534),(1509,33249260460539738727956502),(1510,508966136084504593),(1511,314470321470415540720478142508),(1512,13209409044479757443110),(1513,3210102801381992759303),(1514,13577943186402492153904),(1515,34156213174254881468710950),(1516,172884213875445638383925584918761343156265),(1517,1855545176266244144),(1518,1607847196761096240),(1519,13208440781556264263750),(1520,140754468946029),(1521,77380144799408473029337248),(1522,9076838540031285583911),(1523,118761551708293),(1524,8781474434586324025489),(1525,4605248180335926218953484603356482119204487172),(1526,6420241645858012242068),(1527,1337629569381351462),(1528,1153060609606951141),(1529,1121513419298078901),(1530,9445881518900173889726),(1531,77380661366797577248817318),(1532,1477242804748034056),(1533,9445872500154570481824),(1534,38388006967749041380261936),(1535,75264192600716641195188359),(1536,31133049957874784706805782),(1537,8191210148874247389329),(1538,38387564200843728251920392),(1539,14905446623357811671084),(1540,9408852906269715611798),(1541,3136315826187538694152),(1542,1396198901304148006),(1543,131951059410985),(1544,9408654724793481052317),(1545,743181909983658117),(1546,1612345298226176038),(1547,16980476027),(1548,1080961229026295973),(1549,6494006103054195196039),(1550,38387453520385336395939878),(1551,1153045214161797215),(1552,74962477686172243348209766),(1553,9076870068535266418886),(1554,7969952822021810364549),(1555,1477242804882448401),(1556,1720444885033402430),(1557,77380661402831873436385442),(1558,767600205018338591858888204310),(1559,1130533264211607716),(1560,77380661402821424854696098),(1561,125355601207437),(1562,9445881521099733065823),(1563,202317723689008),(1564,13134545706772720951337),(1565,139102919516317),(1566,118209647976595),(1567,9445872502353392214173),(1568,9445872501803636400285),(1569,38388006895683750760792096),(1570,4685909893919564873760),(1571,1396163717401862163),(1572,1531277205727518788),(1573,887303695062114436),(1574,1153061709319692478),(1575,8855504633847335854228),(1576,11843949243473794302000),(1577,76473781971612892595093536),(1578,17181941947),(1579,77380587588826829847502996),(1580,13208332681418425950249),(1581,13208332683067693391913),(1582,972894631594729629),(1583,136354408882380),(1584,1860043277530087462),(1585,13208440776058035019846),(1586,1396183508611162150),(1587,34897276695312468453238693811207806528288683573292),(1588,11437229051169969717255),(1589,1144034165945630846),(1590,6383334645811997974663),(1591,12987016787981436035104),(1592,13023973324872827199510),(1593,1400689310483333182),(1594,118761551708181),(1595,8412674679793054384285),(1596,17181941979),(1597,972895730905170070),(1598,9408965508355497582782),(1599,136353871487108),(1600,14094708658021262041135),(1601,14430150837),(1602,1720444882952527919),(1603,14315231909132372639788),(1604,307042983687519092713074475052),(1605,7261984150550986895125064903589929),(1606,307042983687456031321362907180),(1607,9408979023553701462238),(1608,1153061709319749815),(1609,195720251220004),(1610,3136189716049103593478),(1611,31133566511758590756814889),(1612,140754468577477),(1613,1612345298024325127),(1614,462801633332184016474644802299873380966406),(1615,108211847827261846859669536),(1616,1135029716073300092),(1617,1396220891536703526),(1618,77380661380308928101482672),(1619,1603340847884836932),(1620,119687567288490562035482690),(1621,1603336998922854436),(1622,1153060604975808660),(1623,210015244607582),(1624,210015244501051),(1625,4685909891720541560854),(1626,1612345298225651719),(1627,115465402853049207104331808),(1628,108312969494662),(1629,74357461157846294518423702),(1630,76473450488747290592059524),(1631,1333088032240345093),(1632,1026940575633997924),(1633,30528992813381748808515604),(1634,1720480069539807326),(1635,9076766462650871070886),(1636,972895727079120967),(1637,107603843818177957299265604),(1638,1612349146651181143),(1639,14610325770565971460142),(1640,14093884496543492988990),(1641,1720444884026376251),(1642,1333157302144147464),(1643,8892262985418631422092),(1644,17114833137),(1645,2271899778577775274351287710793772),(1646,1819512527466668073),(1647,140204713058477),(1648,981902380337037398),(1649,3579091732649654616072),(1650,16624501118823952294346760),(1651,63473212927221098099327446318045315116),(1652,1531274456948449348),(1653,1139540459775164578),(1654,1932097572630560800),(1655,31133566412661804285370376),(1656,1139548711078707404),(1657,1612349146651205719),(1658,1720506457818873950),(1659,62871780364736985262334088),(1660,633901773749088905377800044706),(1661,1153060609002873019),(1662,77380587633869974691758242),(1663,1026940575633998021),(1664,140754468872365),(1665,2941239),(1666,122408425186410819356295234),(1667,119688342092277903713206338),(1668,136903627808916),(1669,9076798003793396162710),(1670,136903627808925),(1671,77078245480477032680317118),(1672,1080987069898653895),(1673,1585335794821480477),(1674,9150346244220020047940),(1675,9297978721614351212598),(1676,126035128889805808591347780),(1677,1080983771162443888),(1678,5132058759699407531524040141357188),(1679,609136625549358428175966994566),(1680,334873742567327700224651998179619003359264),(1681,1589821251701473300),(1682,1589797059492626440),(1683,277331515939669825596911108140),(1684,4685909891720541347860),(1685,29319919527918515347783700),(1686,633902378359595187678180262094),(1687,262463237744567271133242507268),(1688,69823657410009289765077124),(1689,52292129844532700460974216),(1690,923325895078477969),(1691,70126147164355531113824388),(1692,6493974569610130817159),(1693,8412665656650008526989),(1694,1148554810352271576),(1695,1589840495839526974),(1696,1144046262788169902),(1697,70126147096801536703266948),(1698,130307430326404),(1699,67),(1700,1396172513025081391),(1701,11437445226701466550279),(1702,7424248318089935559901143877664806),(1703,1117012568382750917),(1704,1148538315999994054),(1705,9408961004756541432034),(1706,131407076188294),(1707,1585320401456857105),(1708,1148518522240155798),(1709,77682634256478647540703317),(1710,1914091971422060592),(1711,130869725246509817381969958),(1712,135255031472338),(1713,1044961020786016365),(1714,8892375604549394137252),(1715,31133418946813199999303688),(1716,1589822351347433494),(1717,29319919527919614859411478),(1718,968366288995270696),(1719,1603411766250586180),(1720,9076798002144061571255),(1721,508966138031079441),(1722,609136020532996765652402487430),(1723,1144032512986611838),(1724,14093884491596093440062),(1725,1661881594988331040),(1726,34156213124709237045723168),(1727,7932955736241568268438),(1728,62870636653085369849487496),(1729,139105000005805),(1730,4605276765716465124106420426129301742576713772),(1731,1661888742552027174),(1732,8892375604550803300525),(1733,756691059061342248),(1735,1062977070912282788),(1736,1121526065091354820),(1737,9076770979996407218326),(1738,1121527164602982497),(1739,1724940787072729168),(1740,1148557009912316094),(1741,1589826199973699666),(1742,1616862093402554430),(1743,32644723813297375276466196),(1744,1860034480363323414),(1745,1603340847884836900),(1746,29319919527921814218211350),(1747,1540287703248683030),(1748,31133566489222998084861974),(1749,140204713058533),(1750,1108007568621101266),(1751,12655038445049581330454),(1752,140752589668568),(1753,107603843818215887296282692),(1754,1333088032106094600),(1755,262474118076966323544475885574),(1756,810740302977540228),(1757,63475687685751986537701670216299954228),(1758,140754200305886),(1759,9445881505701805949078),(1760,15237582615368918777926),(1761,123709354033333),(1762,981901280825409620),(1763,1013431976446263441),(1764,9408839397120100843670),(1765,8191286718315256610966),(1766,9445881521099398504670),(1767,17114521813),(1768,72844237712862870622011528),(1769,99141362954797304303370308),(1770,8191295734861366821014),(1771,3579082718850914066440),(1772,8523368657784919343254),(1773,77077913146324988097437841),(1774,7563885732483294199953),(1775,77078097838972647616594086),(1776,1144046262788145329),(1777,1396163716931960851),(1778,1153061708313141438),(1779,1544768760739938326),(1780,17114833145),(1781,10537304204),(1782,1148550411634647238),(1783,77379554490087314904318097),(1784,9076770979996205965462),(1785,15385147574503101579341),(1786,2765522456435468932323185228578015704852652053),(1787,13503584176538181550119),(1788,1121518367435964566),(1789,1441205211233591313),(1790,233650919079944),(1791,732948758531360015135107252228),(1792,1153058409979633880),(1793,1720444884832075831),(1794,1153058409308528856),(1795,9408924972660920205478),(1796,1148554809748234456),(1797,9076798002144061571207),(1798,1080994217999245484),(1799,999917878962151559),(1800,2576128490155799620174094440783916),(1801,1121518367436087431),(1802,5152341178370962201361577613508743),(1803,1121528813937500375),(1804,9335137996365948010660),(1805,1153045214564909213),(1806,34156213174253781957345348),(1807,71637304344289428509073540),(1808,4807505549463016331527576549130372),(1809,9445854497302006997205),(1810,1396185707164639254),(1811,71335183677961894102401192),(1812,139104932995301),(1813,1121528264248836324),(1814,140754468774093),(1815,138003005079700),(1816,1153060609539768536),(1817,1013431974700892295),(1818,633902378359608698477062373582),(1819,1950128461331185702),(1820,1616862088905768998),(1821,1616862093469212710),(1822,14564368470),(1823,118761551708317),(1824,14430150813),(1825,986407079945396372),(1826,1130525566757953671),(1827,15385134050509878386741),(1828,8892344075504450117792),(1829,140752589619408),(1830,118761551200403),(1831,1148555359436914863),(1832,901327947572999531092253442116),(1833,9445872495206566863053),(1834,123709958062288),(1835,1153045214162190493),(1836,202317723713553),(1837,9076798003793396162695),(1838,77380587615853929934930086),(1839,549711270947254737214635131022),(1840,2695489),(1841,972863841108033671),(1842,5172633493308612027649046307143830),(1843,215421516141055859897210675204),(1844,9076770979996205891767),(1845,9445818456959444689056),(1846,1603336999258464292),(1847,1657386790648406055),(1848,61147003104704680988997221355635703874),(1849,1337638912008798246),(1850,93702007797182400056147986),(1851,1544804494867841062),(1852,9335097462319832539309),(1853,999917878961578119),(1854,69823657410009289765052548),(1855,484580867991042345405566264820243863289892),(1856,4686022490505305563183),(1857,1657386792662081584),(1858,31133049957874784706674695),(1859,631423777755100336306609701014),(1860,14094316844858177626215),(1861,1873567272162541623),(1862,193520556802065),(1863,131406002446470),(1864,74357498236005668575559814),(1865,1720444884026613847),(1866,614085967227608350223437561992),(1867,2576128491667288936085707345477676),(1868,32039855025580842439712786),(1869,1153060609606852781),(1870,124808865546388),(1871,1585320401457225760),(1872,9335174030110970544343),(1873,484580037223544979833145699940831188074540),(1874,136903760986196),(1875,9482747966750479745108),(1876,1121528263174127700),(1877,136349979156614),(1878,252559716987521837668862312452),(1879,2150145887743171664255145149112326),(1880,2150158272886700134584118252052486),(1881,1148557009912447198),(1882,38387564232374426289029168),(1883,29319808824936074953621524),(1884,14093884489946423287870),(1885,136905774579814),(1886,1008926177124515936),(1887,262470492037476332790507159556),(1888,1477234009930588228),(1889,1612349146650796070),(1890,1067448230181314708),(1891,116010960257179),(1892,8191327264454791561351),(1893,13134568224770857803797),(1894,247617931981227830882779701269),(1895,19949194611138482535448580),(1896,119687567288493311217205314),(1897,8744770122914773704864),(1898,262470492295739758674184388614),(1899,1333121018059104264),(1900,117661570228361),(1901,1148550411634647206),(1902,10920927384338698674184),(1903,9076870068535266394247),(1904,210015244632123),(1905,11437445230550093045801),(1906,2150158273491163044391432973639684),(1907,14093884498193834369086),(1908,2535581007852476998544656895000622),(1909,4649935425877460087255765601451868284705497109),(1910,3800484193329906098217),(1911,38387195256937462955900969),(1912,1477237308465479748),(1913,462804624196584106184806590227570263031828),(1914,12617996332616565317651),(1915,819750800968704151),(1916,945894393560868001294238539838),(1917,76774980796214072717869191),(1919,534850247008262334054359171206),(1920,1585329197751713884),(1921,12581251477551507538007),(1922,17614319707708582491474386761200082966),(1923,1860043277261791270),(1924,10773132750418941878293),(1925,195719848542253),(1926,1652879341253935148),(1927,13577375657532226019376),(1928,224857241853998),(1929,15237582618667923464254),(1930,71335072983978957992132740),(1931,18777597050402363529304283675741339692),(1932,33249260523574189116170278),(1933,17613609726801645310645872814238875652),(1934,37782842978067640652152878),(1935,13134545706773861802025),(1936,1657386792527724585),(1937,1711436585126060123),(1938,13429788191944442781740),(1939,14093884498193834369118),(1940,8276094662233603991441755060322336),(1941,12986944723789992796192),(1942,14647034586384019038212),(1943,311994441502547770308997775426),(1944,262474118076930293647676858374),(1945,1819524075560099884),(1946,67102983902946036691419280),(1947,945894393560868001294238400574),(1948,972894627433619589),(1949,972863841108107399),(1950,1612380483202375750),(1951,1396207697866973206),(1952,1612356293946564646),(1953,12655038453846748413990),(1954,119989097627488584571437060),(1955,3925084980185476497832361012339845280783851564),(1956,119989023840511190087385094),(1957,17614319630945720442027993338986151940),(1958,17614319690372888063741565640026431525),(1959,1657386791655301168),(1960,123615875086332472095555588),(1961,1531276106215891012),(1963,1531279404482338836),(1964,103374078441400680801665031),(1965,14094452012770717974622),(1966,139104396026081),(1967,13577884562641187070032),(1968,633901773527669390110140268572),(1969,95043827675920234363354315395697680382596773920686084),(1970,1153061709319823535),(1971,262470492369558261266127536146),(1972,981897982156111924),(1973,14094442945647139938398),(1974,2150175606465360032561454028734468),(1975,74357498236005667501957255),(1976,227056332455986),(1977,10920792285145970581542),(1978,8276168942867201469388755357417534),(1979,4605276764553005239723485886665544237253304326),(1980,14093884491595489198127),(1981,3456788386828252150479121295447848218536230916),(1982,7305658333200229924999),(1983,13429788191944442880044),(1984,119688268305299409180672066),(1985,243207025671061508),(1986,631424986976067851716553605270),(1987,9372085538152712339582),(1988,31242898152532111563039309507887080898545924251669),(1989,1333140809469730854),(1990,7261870199318850177467665080557609),(1991,1531274456545771597),(1992,1477228511097069575),(1993,13208364209364596613161),(1994,9445872508951535845545),(1995,1085497268072390852),(1996,76473302878739515617616004),(1997,14905446627756328017964),(1998,1878056576125411410),(1999,17614218290707897049534109230584750124),(2000,981897982156128310),(2001,1085494516071653521),(2002,1135026966690889852),(2003,1035947774888738918),(2004,1148557008502694045),(2005,981897982156013608),(2006,1148522920823586978),(2007,67103426701361150826791047),(2008,59243416400319521383055493),(2009,222108462784558),(2010,92369446740008),(2011,1540278906819895303),(2012,1603338098971279396),(2013,72544367756494956485935254),(2014,10805313564),(2015,1153061708313116847),(2016,77078245480485829779751074),(2018,1153061707239112815),(2019,10804756496),(2020,92369781587996),(2021,52896740328292604724740232),(2022,6494042131851214160008),(2023,1008892638194090080),(2024,6420196608762025509009),(2025,7010550964266418225297),(2026,9335178496322370248852),(2029,9371648620262064889941),(2030,17614319690375003757757909580850020358),(2032,4259864331906035996931539528247902600201306118),(2033,32039855016569794759639046),(2034,6896281735733863701920082846433286),(2035,14093884496544566591535),(2036,4649878254950370722153936976326051671744593926),(2037,15385048483766427336781),(2038,9445818456959444705440),(2039,1139543211977072800),(2040,549700692219197857197966205078),(2041,42041825401540555108365906976800161940),(2042,2150175606465433851065698460647442),(2043,520002970203373528736757681221962320642054),(2044,3800484190580791099414),(2045,5152341178370962201361576002699430),(2046,139105000169697),(2047,564555063376437202751345442836),(2048,136349576478852),(2049,16644235396),(2050,74357830281905344559308966),(2051,1117016417277452433),(2052,9445818456959041667217),(2053,1117016417613070540),(2054,168797668312490710580357389383408701423644),(2055,140204377366732),(2056,3791299564806799759290253260256839179396358150),(2057,1139548160853319905),(2059,9335119980315284979874),(2060,8191151602079091572878),(2061,17614096576441723353639437664293937158),(2062,100065692647478),(2063,4612194980717128228946),(2064,4169419077552741957661),(2065,1026903737162039396),(2066,2150175607069896720337864199553028),(2067,202864056467488),(2068,314470925859569905735121412178),(2069,1873531533537984534),(2070,102266125434927),(2071,810730955048255540),(2072,810727104273874977),(2073,4685981954812272042052),(2074,61146779970955291758093282631647019012),(2075,1384500),(2076,1441214007326662688),(2077,77078245480477032680243375),(2078,623994323909329235074583462020),(2079,3984951637365872042066),(2080,614087478310902239630046453831),(2081,74357830281905344559440047),(2082,250089580634885929502739955717),(2083,13208440776058035019863),(2084,1080987616432488476),(2085,3984951637365402255380),(2086,4685909891720541544477),(2087,1396207697397170198),(2089,314470321470415540720478142517),(2090,555397317154968036855491457000188584017926),(2091,21103786620225480697436294949256937516),(2092,2535563671855448907461402672087084),(2093,4685981958111478079570),(2094,16913465397),(2095,2064553),(2096,9150670551779823460556),(2097,77380403125888047272665236),(2098,9076622340865188479126),(2099,9445818456959042035872),(2100,1153061707440652445),(2101,986376289861664908),(2102,31060567259790753079557366438130953074711166730293),(2103,3791573151829925913031905082779657357081722933),(2104,172882219891467665237624526801913298460692),(2106,11601806712279461648071055884004056576019396706310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749243,get4 s2749243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c23b8ed515c9 0x139c38981f90212 0x22640cb894909d6 0x107c21f9037061e) (w 0xcfc29641f98d16 0x27743bc87dd05b6 0x97e15589cb0f92 0x35ca1a6d037083e)) (q (w 0x21e41ab845b1ac6 0x8ac11380771a2a 0x3541a68105028a 0x29cc1878899032e) (w 0x2c22113c993206e 0x6ec0a289dd2082 0x118c53c8d150f66 0x11d428e84a7087e))) (q (q (w 0x3fd4230434d88ae 0x1dac4ee87bb1612 0x1bbc39f81cd0eca 0x424083834d06c2) (w 0x7e4113825f020a 0x26d420f868b1326 0x65c6ad89bd0da6 0x147418784a71132)) (q (w 0x417c21f84570f9a 0xaac23a82111292 0x11820fcd03714e6 0x28cc1878463201a) (w 0xd361b28fdc844f 0x118c230871f08f9 0x1ddc5198849061e 0xaac21f82db0ee2)))) (q (q (q (w 0x1c4e5808858882b 0x1dc441088630c35 0xd9453e87f50a8e 0x292453583b50b7a) (w 0xd9c822471f903a 0xb6a1b3c1ab0e02 0xc143bc87df1e8e 0x118c3de8a33061a)) (q (w 0xa5c11e47478556 0x15bc6e047cd853a 0x117435e8ff70f66 0x3b2a1f3c43f07ce) (w 0x216411689d50b9a 0x29245bf8ff71d5a 0x10fc3e183e7099e 0xc9c82f869b0422))) (q (q (w 0x1bcc3a281ab1026 0x36406f8cb30212 0x133c7ba43e7a06e 0x2124430845d16f2) (w 0x1dc43bb87791466 0x21546244863887e 0xc9c43183e713da 0x40dc65981090356)) (q (w 0x21566f389ca87cf 0x10940c98a3b0eb1 0x1af42b78ff690c7 0x1d144ee8a0516f2) (w 0x7243bc86f30f86 0x118c53c87bd0f66 0x41c0848327087e 0x3adc7944a3b9966))))) (q (q (q (q (w 0x10fc186833f07ea 0x191c32182c294fb 0x52a161c2af069a 0x29344de414b860a) (w 0x2b964c2905f069b 0x275459682c909c5 0xc9c16d87711466 0x10c0d587d715ca)) (q (w 0x103c17489270556 0x37444c81a50a7e 0x417c34d9037087e 0x261427281f91292) (w 0xc9c113902a8087 0xaac21f84f309e2 0x138e50d89bc844f 0x10c1748927044e))) (q (q (w 0x252482f869b206e 0x411c81a404383f2 0x20a44de89b50f86 0x29348318779151e) (w 0xe8c3d087971642 0x14fc493840f0212 0x22640d282e906be 0x35406c80dd01be)) (q (w 0x11dc27289490422 0x1ee45ae8dd2844f 0xd7c3ebc98508c6 0x10c23b8227033e) (w 0x417c81b843f130a 0x26d2021c4e503f2 0x25247828df5142e 0x26f464889270d1a)))) (q (q (q (w 0x13940fc905f09da 0xe245b64227a06e 0x1d1c4da4ae583ee 0x10fc1af8f05142e) (w 0x139c27582271292 0x26f464889270d1a 0x13940fc905f09da 0x35242fd4227a06e)) (q (w 0x26d46e6899f1422 0x1de4547871f137a 0xd9422e87bd0f66 0x252440e8a49076a) (w 0x42408383670556 0x3244493822708ee 0x13ac27389bd0d1a 0x10fc272804309da))) (q (q (w 0x7e44a4905f206e 0x389417489268087 0x26f44e587c90ef2 0x293481b8043044f) (w 0x162a1b3c98520be 0x89c81b45fb96fa 0x40dc06e8afa844f 0x285e53a88388e8f)) (q (w 0x2bee7f7906309fe 0xba44938747136a 0x10c0fc8949137a 0x22640d2905f01aa) (w 0x293481b898501ba 0x3f82580c98520be 0x16e46a48d9f0c7e 0x1bf4356875f0e8a)))))) (q (q (q (q (q (w 0xc143bc8a050de6 0x1ef43d981c70392 0xc9c155846314f2 0x424083894906be) (w 0x10fc4de82e9124e 0x7e482f90370422 0x293458083670086 0x22621b3c98520be)) (q (w 0x1d164de904d032e 0x315a580c1ab1491 0x1bf4572899f113e 0x10fc06a80d901be) (w 0x15425bcc2ab1292 0x2f141658463095e 0xc343af83f516f2 0xc943878a33032e))) (q (q (w 0x1f243e0831f0642 0xc3c4e588551132 0x1abc17489270556 0x1a6c81b843f044e) (w 0x10c2a681f920be 0xf9e1af83e6844f 0x218c43c80771d29 0x1d14539832707ce)) (q (w 0x252423a845701aa 0x40dc4de81050a3a 0x29cc1af8a3a87cf 0x26f44a490370422) (w 0x34540a243e787ce 0x147422b84a706be 0x15461908f9a895f 0x11d406a8105095d)))) (q (q (q (w 0x40dc06e8899032e 0x373453a900e895f 0x1a34511899f0e8b 0x288e0fc905f136a) (w 0x11d422b84a70d15 0x1abc5398a230a3a 0xd9c11384af07ce 0x3bac4da40438086)) (q (w 0x1394712877120c6 0x22644a482e9124e 0x7e402180d501ba 0x261482f834d206e) (w 0x13c41938414844f 0x40dc1138a73069a 0x261482f89490d36 0x404c2168cf0844f))) (q (q (w 0x254c4da43679fde 0x22645269063137a 0x13944a480d501ba 0x7e4021898514e6) (w 0x3a6a1f3d03720be 0x3e544de839b0d1a 0x1eec2588ed509e6 0x1bf43a081cd0ed6)) (q (w 0xf9c3eb835706c2 0xaac0848107033e 0x89c082847714e6 0x40dc108843f09ca) (w 0x264c0fc88cf1292 0x89e4c2905f0086 0xaac42a83270699 0x18f4348829887cf))))) (q (q (q (q (w 0x166c2e883672026 0x25243a34299919e 0x2baa1b3c22714e6 0x267c83a854b0b22) (w 0x84421f845720e2 0x40dc82f89931292 0x26d41b38bb5082b 0x67c08381090532)) (q (w 0x89c539898507ce 0x7e481b80431326 0x261482f834d20be 0x417c27684e2844f) (w 0x3a5214cc22703f2 0x147423a845701aa 0x4141878899032e 0x26d4431887900ee))) (q (q (w 0x10c4c98cb314c2 0x89c14c905f03f2 0x10545398327206e 0x7e482f8a61136a) (w 0x65c14c80431326 0x41c084830f1132 0x29cc11390371966 0x10e0fc905f09c6)) (q (w 0x13942768c911379 0x89e178804283f3 0x407414cc0f316c1 0x1f243bc8e2486cf) (w 0xbfc6ca43e79396 0x3b045248526882b 0x845ae87df0e02 0x29e45af87b91466)))) (q (q (q (w 0x41c084843f08c6 0x247a010c41f04be 0x10643ea425f85d6 0x1e5c1d184af88ba) (w 0x12942a044b18f66 0x150614a8c0489c7 0x41b21fbc5e907ed 0x1f043e28a3316ba)) (q (w 0x1ea22cdc35f087e 0x1a046d9468b8e02 0x2842163c9d5058e 0x1e644008b4b0c2e) (w 0xd7c2a38d9f058e 0x1d1e06e889c8c2f 0x33cc27285e7159d 0xb1c3e088011612))) (q (q (w 0x198c21f854706be 0xd7c16347d58702 0x6ec5b342c78a8e 0x254e00483748faf) (w 0x3dea511ca8f0ed9 0x2c7423d4a3b8382 0x2b960848ae494f3 0x27745478f8d08f1)) (q (w 0xd7c53b4aeb93c2 0x1f4451d4b1d8386 0x1a2c3de87b30ef2 0x1ef438782cb0382) (w 0x1d3c10f468b8556 0x1ab42dc88348e9f 0x2db251dc45b0fa3 0x2db25b3c1ed0706))))))) (q (q (q (q (q (q (w 0x160c2c081e706f6 0x2f161938ee296f3 0x2bd2602c05716f9 0x324630684070816) (w 0x9e413d8abd1779 0x149a678c61304ea 0x1f7c2d84cf39b36 0x32740d58a331492)) (q (w 0x40cc2cd8ae10706 0x34561af843f083e 0x29ea5fcc06717f1 0x3c0c2304d5b8842) (w 0x16644c54d63887e 0x16644924d8d8b26 0x1d545114d9b923a 0x70c2ab87fd0fe6))) (q (q (w 0x19c5734a238a8e 0xbe64f082f89b3f 0x1a343638407129d 0x253e21f90288d8f) (w 0x27545ae88051915 0x2b842a387c10f8a 0x23644808903166a 0x242a645c381087e)) (q (w 0x36ce482890120b6 0x325e4818b35192d 0x347a678cc9119e1 0x191c53f4dc19d1e) (w 0x70c1af8b1d1ba7 0x20ce5448832963b 0x8f25a9cc3316a5 0x7b453c4df5813e)))) (q (q (q (w 0x134c44c4e958212 0x3b2e2f88a669d37 0x3bae2b18f990acd 0x149a77ec0590b0d) (w 0x20143b64f038fbe 0x3c160e187750de2 0x332a794cffb0b0d 0x8f27a3c35f13aa)) (q (w 0x4cc30186010786 0x176432a868f0d22 0x18046354f558bae 0x176411e4f7b8bfe) (w 0x1764199823c9f1b 0x3e56506889f1eca 0x1ab47aacf550d51 0x2e8614d8ba09f33))) (q (q (w 0x5c40a8808d1071 0x2da41654f9b82d6 0xae615c823c9f87 0xc9c7ebcf051dc5) (w 0x3f767fe897c9fb3 0x3f7e36e864d17e1 0x15927f0c00903c5 0x1aaa7f7ce27049a)) (q (w 0x1eec51f4ff58d1e 0xb1c1c087fb0f32 0x268c4d888891e3e 0x3fde6a3843f132e) (w 0x1aec35b8323179d 0x1a245e78ccca01b 0x217c186900d0c7e 0x212426784c3100a))))) (q (q (q (q (w 0xe044e086f90f8a 0x10fc58e89391b1a 0x286c4cb4ccd89da 0x1b74809c43f163a) (w 0x3d5636e8f54a02b 0x1a3c53a8f7b0265 0x1b747aa86a70caa 0x3fde50d8ff69ef7)) (q (w 0x3fda7d6c3331f59 0x3dec7fbd0150dba 0x3dec2c98ff69ef7 0x27047608b369ef7) (w 0x28147b88b210d02 0x1fcc3fd86a913ba 0x70c276843f0ab6 0xb141868a8906be))) (q (q (w 0x185421f8b1d1fef 0xe0452150158dba 0x19545e08cc0a03b 0x262c7aa86a71fea) (w 0x405448e8a75203a 0x36325e0cf7b0dba 0x33347fb8d9b203a 0x3dec36e86151782)) (q (w 0x333636e8a1a9783 0x2ad42f381e70875 0x2b845b486bd06f6 0x1ecc3bc89dd140a) (w 0x3d5619384ed0f7a 0x322c48285931f31 0x147436e8ccd1222 0x3e1a5e0c2eb1782)))) (q (q (q (w 0x6947fe8a75147a 0x1b744c4889d094a 0x3dee1388abc9917 0x3af411e8405200a) (w 0x195434786910bb2 0x4d435486ad19f2 0x286c23a86650902 0x164c36e8a751176)) (q (w 0xc9c7de8fd712fa 0x1b7450d8c8b1236 0x322e21f8b1d01ba 0x322c36e84a51c61) (w 0x38c67de854299f3 0x33e425286ad0c5a 0x37417586dd1916 0x18b65e0843f163a))) (q (q (w 0x1ddc4248c1f08f1 0x3634645c3811dc6 0x265c19386dd087e 0x262a67cc97b149a) (w 0x67c67c84811916 0x29344cb8327094a 0xbac316891d12f6 0x18b65e086dd087e)) (q (w 0x322e2c984a50901 0x27543778c870aa9 0x2004084810709ba 0x3ffc60a8ff91cce) (w 0x151c0f781bf038a 0x322c4828c9707d2 0x2cd448082eb11ee 0x18b448388f91206)))))) (q (q (q (q (q (w 0x185434d843f1782 0x32640d643e98dba 0x2fc432a85630aca 0x13762cc85d10dba) (w 0xfa2316c3310311 0x3eaa1f4c45709ba 0x32741f286a90d1e 0x23d46598f550212)) (q (w 0x23ac36e8a751f2a 0x10fc1af88dd1142 0x23d25e0c2eb11b6 0xb1c3ea87c115c2) (w 0x2f023eac43f0702 0x1b743ea88e90b26 0x103c27284e28fab 0x1f041d18479033e))) (q (q (w 0x23a41c082c70f32 0xd7c3ea88e51916 0xb1e46c86dd087e 0xfa416384dd11cd) (w 0x3e4464e42c788ae 0x10fc59087bb1d82 0x2a242ad43e986be 0x25241f4835f0ff6)) (q (w 0x3b023eac1c31352 0x2cdc2fb881713be 0x1b4c4de84ed0d6e 0x3c7c31f830d0faa) (w 0xfa442f87fb15e2 0xd7c4a489a90c2a 0x10fc58e80d901be 0x1b8406a8afa8fab)))) (q (q (q (w 0x22643ea8985034a 0x1f5621f8b1d01ba 0x205e3ea8a611325 0x23c2544c1190289) (w 0x2bee163890d102e 0x3641c1837d1ed9 0x118c22e8ae101be 0x216442d8a331582)) (q (w 0xf5c31b85e71eb6 0x3fbc1ab803b06ea 0x16342a585630aca 0x13b42e8843f08ae) (w 0x133c2618ce69783 0x321e27686f9061a 0x65c0b8802b1b71 0x28fc1ab81190ad2))) (q (q (w 0x17cc2fa8c8701aa 0x17443558f5b0caa 0xe0423a8457094e 0x1f04519901d124e) (w 0x212442f87c516ba 0x22645e0899f1382 0x23c43ea8993209a 0x13b44d48949121a)) (q (w 0x261457d86d3137a 0x205a3eac43f058e 0x243447887d50dc2 0x16346c742c7858e) (w 0x1d544ee8f588fab 0xc9c64a48178356 0x2bee3088b76947f 0x324a5bbcbdd1b45))))) (q (q (q (q (w 0x3eca5d9ccaf1766 0x298c5774bc18dfa 0x298e19281e916b6 0xaac21f8e951781) (w 0x1d345ad4bdd94c6 0x6ac08481ed0a9e 0x2f7427584e70e3e 0x36406f869b087e)) (q (w 0x1f122a7c2911a8e 0x29ac23d85ef1aba 0x10fc0d58c951492 0x1c7e26184ed1a8e) (w 0x321e3a687c11eb1 0x216c3aa8ac11eb1 0x17c482b4c8b90c2 0xc1431f8c8b0d6e))) (q (q (w 0x321c4ea8559061a 0x116c26784c30e3e 0x2ecc5ee8291087e 0x3646a384ed0386) (w 0x37c5e0471f81be 0x325e6a380d91917 0x4240f68bbb1c49 0x246a5ddca63192e)) (q (w 0x9645334c9785d6 0x1a4480b4c9d87ca 0x177419882b899f3 0x176c35242b98d56) (w 0x363e2888faa9abb 0x7c41c48f4308f1 0x97c1558e9483e3 0x3dfc31041f183e2)))) (q (q (q (w 0x34ac4058a6b0fc6 0x1bec1fa8a7d1d6e 0x1a6c21f8329067e 0xc141868d4709da) (w 0x29f66788d948c43 0xfd42f78a491a55 0x10fc1868621067e 0xca41918d4709da)) (q (w 0x18741e588cc8c43 0xb42b34db99682 0x365448f4eb7805e 0xd0a7a1c5e70bd2) (w 0x1e0410b8095014e 0x1dd44f086f104ce 0x1c642f881e90f86 0xa4437e86f71f66))) (q (q (w 0xdec68f4095864e 0x25f45b6854b0cca 0xfc572810903da 0x252053c91b11ca) (w 0x191c71b42178592 0x26e2133cc1d10c2 0x246e047199436 0x28cc23183571dd6)) (q (w 0xbac2f38b411042 0x404c2c7854b1b2a 0x107c21f84750cca 0x38de50d89a2983b) (w 0x10fc40f89dd1382 0x130c18688cc9eb3 0x1a6c36085eb099e 0x3d6e6a3843f163a)))))))) (q (q (q (q (q (q (q (w 0x16e47ad8a0d1345 0x30747ac86250c46 0x307638c841f0522 0x7ea7acc2eb1249) (w 0x87c73780630476 0xfa43a9882916b6 0x265c4d881c30a9e 0x107c6a380d901be)) (q (w 0x63462b423b8522 0x15b450d823a8a9f 0x16bc72389209edb 0xe8c0d58ecd1492) (w 0x149c22d8f911d82 0x208c4148ac70fca 0xbac2f38b411042 0x10fc7b6854d1b2a))) (q (q (w 0x21aa766c41f1a8e 0x1b041c089c108b6 0x38dc435c41f087e 0x307660e87191d9a) (w 0xbac0cb813519e1 0x265c44e8e051b2a 0x14844fe4e378a3a 0x20843c58a330686)) (q (w 0x179c18f8b411056 0x38dc766cacf1b32 0x139421f8475163a 0x1c6420f89c50522) (w 0x153471b4f6d8cca 0x107c4e284750476 0x38de7b6856d0e32 0x23144c685dd1861)))) (q (q (q (w 0x283410f80631daa 0x14841648b2d08ba 0x1e2c3aa8a330686 0x3e1e5a0882b1042) (w 0x36642f3860b063e 0x3646a38e37159e 0x139421f86651eda 0xa4420f84e709d6)) (q (w 0x406c2314e378e32 0x7bc4e18ae516da 0x3db61c0843f0556 0x3db47cac2eb1255) (w 0x25444d889a31f33 0x3fde20f84e709d6 0x13947fb86631d99 0x4152766c291083e))) (q (q (w 0xaac4e18ae50356 0x3e546a380d9087e 0x13ac4d889a31387 0x9e47c34ff789ce) (w 0x2b3c6cc85e7063e 0x3646a38ff70cc6 0x107c1488e371d9a 0x139427584e70e32)) (q (w 0x41ba38cc43f183a 0x28cc20f843f06be 0x2b3e3f08ac70fbe 0x1c6638c8a1b11e9) (w 0x265c60ec4a51c09 0x315a71bc43f163a 0x227425281a51c0a 0x262471b80d501ba))))) (q (q (q (q (w 0xc3c4484e378e32 0x3e1e187888e9d9b 0x38da7fbc4a51cad 0x33e43564e379436) (w 0x41c5e04cf98d52 0x24ac38481091ff3 0x28cc231836105d6 0x254421f84790f82)) (q (w 0x15da384c3811362 0x1f142f681eb100a 0xe0421f84790e12 0x1c242728dbc8e13) (w 0x38dc4d187191312 0x1d547c547099372 0x11e408287c9028a 0xaac0f784e514f2))) (q (q (w 0xbac0d2892b0a7a 0x35406e889d094a 0x262414883810e12 0x1c6421f89b91346) (w 0x1b1c57d47099c6e 0x29e618788928d8f 0x12c257dc30f1109 0x286c3844dbd9daa)) (q (w 0x38de18788808e13 0x23d438c8a4d11c9 0xbac48e47098e12 0x41c2f78ed48e33) (w 0x32cc0108e95153a 0xbac48e82ab064e 0x358c20f82910986 0x10fc58e898d1322)))) (q (q (q (w 0x29f27c5cd4709da 0x381417581350282 0x401635784751fff 0xfdc4c84f8b9f16) (w 0x1a0435450139316 0x217c186900d202b 0x1be442484cf0986 0x10fc4ce83811382)) (q (w 0xc3453346f989da 0xd8437e500d87e2 0x8474a8fb3020e 0xbac48f82ab1966) (w 0x26644618cf904b2 0x404c6a386f920b6 0x3e2c21f8b1d09da 0x1dc41f28fe88043))) (q (q (w 0x41c3e18b7d13a6 0x2de40f3837b00ba 0x29c67885830b02 0x4d40a0891b0556) (w 0x38142c7854b05d6 0x10fc23a856d0cca 0x25ec4bf89350d5e 0x20941868db8814f)) (q (w 0x325a37cc2910f72 0x29c4e9c97d20e2 0x844c1893512fe 0x8621f8b1d0e12) (w 0x29e11e85e10d59 0x3baa5bcc20520c9 0x3e2e0048db986ea 0x1a3c809cbfb1981)))))) (q (q (q (q (q (w 0x6947028a3d0d52 0x8421f8b1d094a 0x16041048b7ca02f 0x36e280dc6130b06) (w 0x307476650298016 0x8421f8b1d202e 0x13c437c8ef2a02f 0x23b44cc46f989e6)) (q (w 0x16b62d585ad186e 0x270415581ef1ced 0x2162476c99d124a 0x1a042318a471fd2) (w 0x41c7ee85ef0d16 0xaac19388df153a 0x7c42d683f704be 0x103c27288ed0522))) (q (q (w 0x6947fb8d470a7a 0x10fc58e84a505d6 0x13946d84e778a3a 0x12945818a7907ee) (w 0x10fc01090171cee 0x65c7b040218e12 0x37406a8983200a 0x1c7e38f894e9cef)) (q (w 0x272c7bb82ab1929 0xe0c51989dd08ba 0x16c450e87df0fba 0x28762768d47087e) (w 0xe0c7c889df15c1 0x130c81983b50356 0x263450e845b099e 0x277e6a3843f0e3e)))) (q (q (q (w 0x27746438c951395 0x70c21f87b31466 0x3646a380df17ba 0x104c1f88ba8992b) (w 0x275451d4ba986fa 0x3d865dd8c969477 0x39dc4ef897f12f6 0x82c2028f7a9cef)) (q (w 0x160c2c0805d16fa 0xbac09a814119e2 0x11d4702858f0a96 0x2242678c6650d5e) (w 0x39dc44788970e3e 0x1c2401080dd19e2 0x13b417588ec99e3 0x3eca73bc43f1306))) (q (q (w 0x40cc3ae8f7784b2 0x116c26784c319f2 0x277c82d8a1d1186 0xa442d68d47087e) (w 0x36f65728dbc93bf 0xbac48d82ab15d6 0xfdc27984f11ef7 0x16b44ef897d0702)) (q (w 0x10fc6788e770522 0x36406e87090d36 0x7ea4efc0211a8e 0x1bf41cf87491cde) (w 0x321c5ad821f08f2 0x28ec3a687c11042 0x10fc5ee8c95165a 0xa446a380d901be))))) (q (q (q (q (w 0x69462b41fb8386 0x37406a88971477 0x7ea5eec4a51c0a 0x28ea0fdc1c31766) (w 0x2eec4424a3b81aa 0x2f7451d88951122 0x1c2425282eb1c0a 0x28ee4ef802101ba)) (q (w 0x225c47681a5183d 0x1bf47bb8cf891db 0x7c40fd88c31316 0x69429e84e507ee) (w 0x351c06c80df087e 0x7c614885ad094a 0x2bac27984f11b79 0x22141c083f70556))) (q (q (w 0xa442d681f11126 0x28ec25282eb11da 0x3646a389df0a3a 0x1a6c21f802101ba) (w 0xb4c03440218e12 0x1ef438a82c30e1e 0x2ca452489cb0082 0x2ea42cd8b5f08c6)) (q (w 0x13b421f835f159e 0x1a66b184c3083e 0x1a40f8cfff11cd 0x23ac357847511ca) (w 0x239a0fdc8ef11ba 0xbac70288db0e6a 0x15b40fd851d094a 0x1c2401088ef11ba)))) (q (q (q (w 0x41c417588da83f7 0x7ec47483810c2e 0x23bc46e88eb087e 0x7c20fdc7090042) (w 0x1abc23a88e51a2a 0x7c647788dd11d6 0xd7c42a804117a5 0xc9c34084e51ec6)) (q (w 0x1aa429e88e70556 0xbac0d28e0511b6 0x15b40f8851d094a 0x37c47788dd087e) (w 0x7c606e888101b2 0x239427284a51c35 0x7c4474905b07ee 0x23bc0fd80dd1102))) (q (q (w 0x8621f87090042 0x65c0f8c0f31825 0x118c1ab8eeb0ace 0x179c5a088211466) (w 0x10fc2c7854b1b2a 0x1b7c4c4869b16a2 0x3d6c31241fb8da2 0x27043e288251d06)) (q (w 0xb0e20f8291087e 0xb0c27584e71f31 0x2c744cb81fb1346 0x22744d88951087e) (w 0x1a6c5a8841f138a 0x7ee36886df1312 0x130c7c88ec11d61 0x2b9a2cdc45b099e))))))) (q (q (q (q (q (q (w 0x3b547b3861780c6 0x117429384eb09ce 0x28cc56387e50b36 0x10fc41088231052) (w 0x8ea384c0d9083e 0x270a11dc56d1b2a 0x268c43585eb09ce 0x1c2474185e70476)) (q (w 0x26c4148841f03f6 0x1a6c5a8898912a2 0x32ca0fdc6d10dbe 0x29f4492823b820a) (w 0x260c23a819705d6 0x3b045648cb68e2b 0xc3435d8b37067e 0x217c3fd85590c7e))) (q (q (w 0x26440e1835f07d2 0x225c73b856d0e2a 0x25144c184ed209a 0x7ec36886df134a) (w 0xca480643e98042 0x3a0c54e881f0646 0x1c5620f84ed0522 0x1c5440f8a05195d)) (q (w 0x1c5627682911d06 0x17bc39ac75d1f65 0x130c38a85ab0be2 0x1c566a38d63099e) (w 0x28141f88e931de5 0x10fc410881f1466 0x18449d87bc90ab 0xd5c0dd80bd08c6)))) (q (q (q (w 0x389c7f781a3010a 0x16e44388d910aca 0x2d0430e8e59081e 0x1a6c21f815b10aa) (w 0x163c4bf89350522 0x1c544bd8f870a96 0x862435c43f163a 0x1f043aa8a330fae)) (q (w 0x77c5b147d78f92 0x9c41de8af51fe2 0x3ef452b8abd029a 0x100402e88bb02b6) (w 0x4147c381df880a 0x2df40f387d708fa 0x16042c1837b00ba 0x163c2a5886b0bce))) (q (q (w 0xa4436884750cca 0x1b7c0fd871512f6 0x25fc4e9843f163a 0x10fc58e8715126a) (w 0x205a38ac1fb0dbe 0xed43d08797037a 0x130c2cd85ef119a 0x28745a08625099e)) (q (w 0xa4434d843f0e12 0x166e38f841f1a8e 0x166c657832f186d 0x3c822cdc29109da) (w 0x25fc7b0470993ae 0x2f6a38fc6df0b36 0x1f5e20983f10bde 0x16e4466823f1c4d))))) (q (q (q (q (w 0xa445a0861d0832 0x1af41c18a3e902f 0x277450284791396 0x1a6c21f8817103e) (w 0x21ae14887d71a8e 0x12c410e80631da9 0x11e43e489dd0eaa 0x16042c1837b03ce)) (q (w 0x1a6c21f886b0bce 0x166c6a380d901ba 0x12c62a582910fae 0xdec1cf8cd51779) (w 0x2b0441284791682 0x218442d885d0eaa 0x77a435c2911d26 0x1de43e1891b0232))) (q (q (w 0x79c23c8b7d0f92 0x16042c1837b00ba 0x152c258886b0bce 0xfdc4be86650b1e) (w 0x223c4bf843f08ea 0x12c62cd897b01ba 0x1d546a3843f1f11 0x21ae40f89dd1056)) (q (w 0x23b623b8e25192d 0x23b449dc4190745 0x1de4563886b06b2 0x152c40b882b1046) (w 0x25fc6a3869b0b1e 0x13c414887d712f6 0x1c542cd871f0962 0x7ec36f86d107d2)))) (q (q (q (w 0xe047bd48178042 0x36406e869b087e 0x246a435c97f1a8e 0x77c082811916de) (w 0xdec02e81e716fa 0x205c2f385810b06 0x25f4332858f0a96 0x1f5c25884f110d6)) (q (w 0x166c447871f12f6 0xfa4148871501ba 0x1b7c21f847503f6 0x29f20efc0210da2) (w 0x3f2417588db0476 0x7ee47288f508ea 0x23a211dc2871f65 0x7ee82d88e703f6))) (q (q (w 0x2374475843f00d2 0x239436888f5209a 0x77c47780210dbe 0x1a468a81fa80d3) (w 0x23bc47a88e5209a 0x1b440ef88eb11ba 0x8621f80210dbe 0x240a034c54d1429)) (q (w 0x37a448841df983a 0x319a0fdc2c70042 0x3c842f885bf1e66 0x281441287df1d06) (w 0x1ecc3dc8a330eba 0x253c03484cf0986 0xa443eb88f9120e 0x2aba1f4c41f09da)))))) (q (q (q (q (q (w 0x36542f38eb5064e 0x13b414883e91206 0x10fc485851d1b66 0x12c6591893287d3) (w 0x1c7e00f87158046 0x134c5578cb31cce 0xa4447c835f129e 0x272c1c18f82902f)) (q (w 0x1d544ee802315c2 0x3ad4415881f064e 0x240c6ca85e71d06 0x13b414883e9102e) (w 0x10fc485851d1b66 0x2fec4f9853c87d3 0x2fe443384a50352 0xd7c03487b916ba))) (q (q (w 0x1b7c48581df0dbe 0x8446c83e91202 0x3b3c3aa802280d3 0x12d41d684cb0f42) (w 0x1b7c2a1481786be 0x205a435c19f094a 0x414084814500c2 0x307c46f481781aa)) (q (w 0x67c435840f102e 0x129417588f7064e 0xa443eb88f9120e 0xfa448086df1216) (w 0x240436f806903be 0x1a601088d907d2 0x103c7c98a5d1681 0x2114175886b11ee)))) (q (q (q (w 0x24040348857120a 0x242c46c81fb07d2 0x3c5a010c2c70042 0x3eec5b940698bd6) (w 0x1aaa0efc3370232 0xfa634681fb989e 0x33aa40bc2c91621 0x23b633883311976)) (q (w 0x1be634d843f0df1 0x176c15c900f1c9d 0x253e34688cf0d56 0x23c458e899305e6) (w 0xc3c44c89bd087e 0x26124e1c021121a 0x65c0ef49c5949a 0x13ac2738f6d124e))) (q (q (w 0x26a420f82c309ca 0x26f434689b51292 0x27141878899133e 0x23c416389c3137a) (w 0x3ad2161c021121a 0x188426784c31d96 0xc343eb84ed1ac6 0x215430e4621860a)) (q (w 0x814241858b0bce 0xae42dc85db066a 0x19c42a5869b0d56 0x8240bd82e48907) (w 0x3e6c0468eab02da 0x142441c85db11da 0x4640cd8671119e 0x270e3388b7890ab))))) (q (q (q (q (w 0x23412880891e29 0x1aec1bd8ac4811b 0xb946a0831f0b16 0x3aac09f82090a76) (w 0x8f4351808d02e2 0x1a4442a89c319f2 0x120c32c86810d1e 0x233c22b819b0232)) (q (w 0xb0c31089850d5e 0x252416389b50522 0x152c18788991352 0x24344788b1d1326) (w 0x120e3388021087e 0x34606884bd08a9 0x10641a18a7b0329 0x1e2c5ae873b06b2))) (q (q (w 0x1ef43dc8fb31d2e 0x1be477985f10d6a 0xc3c3eb869b09e2 0x2c743108305061a) (w 0x3a2a22ac291087e 0x118c7798fe90d0e 0x3a5446f81070d16 0x120c49382ab064e)) (q (w 0xc3c3eb869b0ada 0xa4421f8b1d0c42 0xb1c4da82c308aa 0x26a44a4890d11e2) (w 0xfdc4cf44838042 0x26a421f84550906 0xb0c478890d1292 0xb0e1638021136a)))) (q (q (q (w 0xfa222ac0630439 0x3542a683e9832e 0x264a241c0dd1132 0x37444c8483129e) (w 0x120c01082f28907 0x84161890d137a 0x2eac4c24483858e 0x17b47d98a4d0dfa)) (q (w 0x251c3a58a8f0aee 0x120c4cf8381102e 0xa444a489a9137a 0x37c16389b511e2) (w 0xc1418682c301b2 0x161a241c021121a 0x2244a582090722 0x19644e188ed2036))) (q (q (w 0x19c446786ab0caa 0x169c6278119029a 0x5ac0b886af08ea 0x26d42cd8985034a) (w 0x37444c80d511e2 0xcd46e58838897b 0x1aa415c85db0a62 0x23215cc8cf0d56)) (q (w 0x270c67c823d0d46 0x252a298c54b0cb2 0x514047862180d6 0xae42ee85db0056) (w 0x5340a885310d56 0x5ac0b888cf0232 0x12f42a58301034a 0x6940b580d10ce2))))))))) (q (q (q (q (q (q (q (q (w 0x23c44da859b130a 0x11d406e889901aa 0x4245b342b988ae 0x1f5c21f8095097b) (w 0x251c5f745318522 0x267c1c085e9102e 0x120c29889270572 0xb14164830d060a)) (q (w 0x23c414889491352 0x36406f82c7136a 0xae6010890d0586 0x28c04f827b0bf5) (w 0xb1601a8c4a84f7 0x24ba298c50d1b91 0x145c49645fb8696 0x1be61228c8c8d47))) (q (q (w 0x3b3a070cd4701c1 0x194c534473b9a8e 0x21560088fae902f 0x3ba2476c6091921) (w 0x16a4491492d8b52 0x24be0848e849247 0x9ea034c5ab00d1 0x65c0b5427b84e6)) (q (w 0x1db60e1876c929f 0xd9a4e1c3491ee9 0x32bc59b43678332 0xf3e1a383ce93a7) (w 0x39fa4ebc64f1fe5 0xd1c7f449df9926 0x287661f8c40942b 0x205a51dc19918d9)))) (q (q (q (w 0xefc42a41b7836e 0x21560738b86902f 0xd9a4e1ccaf1385 0x30dc1e743678232) (w 0x275e0dc89d6879f 0x8251fc19916c1 0xccc67e402185de 0x29a61608aae94bb)) (q (w 0x1ed621f87b51365 0x99e2f482671af1 0x3afa53ed01d12f5 0x2672567c41900ca) (w 0x3d2a570c983203a 0x2ad415d8a7f03d2 0x2bae321863f0d12 0x156c32382151569))) (q (q (w 0x1c041da83cb2096 0xd7c60583a300ca 0x1fe45ae87bd0ef2 0x1ed2588c9b30f72) (w 0x1a447c647b583de 0x8258ec6a90d5a 0x1bc43b64b2985e2 0x19641724b37951e)) (q (w 0x13fc8054b5f8c9a 0x2dbe3038b1c96cf 0x2ca44d480430585 0x249c5b9c2e70587) (w 0x300c7f84b799652 0x2bac5234bbb8662 0x2f6e3bc8a050ff2 0x152c7aa8b650ac5))))) (q (q (q (q (w 0x2f6c3dc4b65887e 0xd7c4d987bd0f66 0x17442c68b6497b7 0x40744cf8bdb1326) (w 0x26a421f82ed11e2 0x41c27682c31292 0x26144de8cb30212 0x1882176cb791652)) (q (w 0x5ac0158145029a 0xb0c694889901ea 0x41422b8475094e 0x218c43c819d1966) (w 0x13b419382ed136a 0x2ca44de898516f2 0x1ef44b887b285db 0x10cc53d887892e3))) (q (q (w 0x9641274b65881e 0x16e437b875b0c72 0x156482582bb037e 0x25244d486470562) (w 0x2d943fc86e1119e 0xd7c4d987b916ba 0xf4c2e6424f936a 0x7140148ed70ab6)) (q (w 0x1d543c686f300ca 0x98c12782d88577 0x1afc1be85e70bf2 0x2bac50282ed1612) (w 0x3edc15d88151352 0x1de462387b313ba 0x1fe45bc89bd064e 0x10fc4d987bd0f72)))) (q (q (q (w 0x1a6c594894906be 0x13940cf853e849f 0x2d745b286e1049e 0xd7c21f89b30f72) (w 0x1ed459482ed136a 0x10c478424f96f2 0x2ca44d4824f0577 0x93c7ae8992849f)) (q (w 0x93e59489b505da 0x10ea1e9cd030ae9 0x179c1bd84771e7e 0x267c27886b91622) (w 0x3edc4f38bdb15d6 0x2a3c50287f9188e 0x23c42d3877913ba 0x40dc3de87b30f72))) (q (q (w 0x15341af8ba91366 0xb044a489a9087e 0x2c222fcc615064e 0x285456082d51ee6) (w 0x218442c885b0eaa 0x10fc7f18687148e 0xc9c46f8109020e 0x157e07a855e85ab)) (q (w 0x1bdc31cc06505e9 0x36143ad86bf8832 0x157c44c81610626 0x79c2c5843b0ca6) (w 0x1a1c16c85e70be2 0x1af4658837b0d02 0xd0c5848a4716d2 0x1e2c3bc89dd140a)))))) (q (q (q (q (q (w 0xb5423187bd0f66 0x10fc46f81070212 0x1f5c19389491352 0x264c4cf854b0522) (w 0x26f45bc824f0bf2 0xed216acb290586 0x1ee43808b5d1276 0x3f8c605846300ca)) (q (w 0x10fc083810908ee 0x3bcc0b083428f1b 0x2784519878108c2 0x106431c47b58ee2) (w 0x1d6c35f8e968c73 0x157c44c81610626 0xdec2f3843b11aa 0x28141a1847d0d72))) (q (q (w 0x1ef43d9878b13ba 0x7b40f48fe308c6 0xaa432182b103ce 0x1ed462382db05be) (w 0x267c16a84f10f1a 0x25244d4843f0d36 0x14742fc8993064e 0x1f5c1618b7905da)) (q (w 0x2ca44de824f0522 0x13c43c682e082c3 0x5841c083f703de 0xc9c4a489a9087e) (w 0x93c14887d716f2 0xea20b0cb29137a 0xaea127c3a3159e 0x58659489a902c2)))) (q (q (q (w 0x1a347b28a5d113d 0x33640b042bb8da6 0x17f216acb29136a 0xc941be82e19e1a) (w 0x3a0c790824b0642 0x20941a189c11612 0x1f743f1878b13ba 0xa4421f852d0fd2)) (q (w 0x403c52b42ed883e 0x281c0a68087015a 0x51403580711296 0x64c44c887901ea) (w 0x2f52056c18d0322 0x3f8c1278b211052 0xbb423b84eb09ce 0x147420f84a7015a))) (q (q (w 0x25244d4845708ea 0x414148868d0d5e 0x2714056c109020e 0xb0c5948b73124e) (w 0x3c822afc2d502c2 0x1f142fcc82514b6 0x1afe20f843f08f6 0x92c190832507e9)) (q (w 0x20941a1845f079e 0x1f7c3f1878b1466 0xf3e2978b470fd2 0x393c40f85b7133d) (w 0x3b142dc8c110c4a 0x233c07a81970d56 0x10fc74d845f8d1a 0x117c44c45b7883e))))) (q (q (q (q (w 0x139c2db83cf0322 0x107c35f84e509d6 0x1a3416189a9087e 0x157c16a829102c2) (w 0x27145bc8b2911e2 0x26a402181611652 0x5440c241619652 0x28145388fc28587)) (q (w 0x70c16ac74d0e96 0x2d1c3aa81ce879f 0x14b20e7c7410fd2 0x1ca47d9455f9ad2) (w 0x1c2a2dbca6316b6 0x57c1a1472983de 0xb1c2cd89b482bf 0xb1e4788161121a))) (q (q (w 0x19745d8862b0d55 0x32b44a586530cb2 0x5ac619814d059e 0x65c00e814502e2) (w 0x267c58788990e76 0x115c23a84a7203a 0x25244d4816101aa 0x237c08481050582)) (q (w 0xb9c49384ed064e 0x261447889bd058e 0x22622cdc0211326 0x21e4587819d15aa) (w 0x264c2cd89b510c6 0x25244d4816101aa 0xb9c49384ed064e 0x844c289bd058e)))) (q (q (q (w 0xc1c66e815e8b37 0x1d4437e87e90f16 0xf7c0b8462b81b6 0x152c2b183750ea3) (w 0x174480e899f0b1a 0x22640cb80d508ae 0x304315873b003a 0x42416089a91292)) (q (w 0x249c19388df02c2 0x1c523c6c2e709da 0x7c3c689b50522 0x166c315873b004a) (w 0xc9c46f80c10212 0xb1c16082e7124e 0x23c44c289bd09da 0x58401089a91292))) (q (q (w 0x1abc1778482858f 0x12c410f459b858e 0x30448078fbe8963 0x28e43ac462b919e) (w 0x40ea212c193084a 0x267a38ac5190672 0x3ea424147599dda 0x1d623c6c2c70d5e)) (q (w 0x226426988cf0576 0x1d6621f8b0a8577 0xc4c3c5855102bd 0x1bf476885290fd2) (w 0x26d23dac1910dee 0x64426982bb0eb2 0xb1c4c9878d1132 0x51215dc59b11e2))))))) (q (q (q (q (q (q (w 0x139422f475980e2 0x10fc20f80ad0d7e 0x36ac4da82910d1a 0x166c47882e7124e) (w 0xaec16386af0906 0x1b3c18f815e815b 0x13943f485e70f16 0x107c176852f1afa)) (q (w 0x1a3435781610cd2 0x134c0c882911352 0x31bc20d81ce85db 0x36c14887b50dfa) (w 0x73e269819101ae 0x2b941c486471791 0x267c0f781cf0212 0x249c056889905da))) (q (q (w 0x15346d589b505ce 0x26a44a488f10576 0x10fc24182c10b36 0x2b616386af02c2) (w 0x120c05682ef1309 0x354a056c2c70d5e 0x73e2a5858f0c12 0x2f4a15dca591959)) (q (w 0x3e743c142c780c6 0x93a176c15f0996 0x7bc60043899fc6 0x10fc80888de88bf) (w 0x2212241c2d10006 0x1afe47b859b81ba 0x224a3c6c7471221 0x2d4c35547b581ba)))) (q (q (q (w 0xaec3708c4f02e2 0x58406a819b0577 0x2b240ac2b9015a 0x1fe4665489f949a) (w 0xdf42658b2d0f72 0xb1c44c89491352 0x35415c82e7124e 0x264c1af88f1087e)) (q (w 0x132e0108161102a 0x14fa46ad01915e9 0x2d942658b0909ca 0x23c47a387990f82) (w 0x2b40cf899306be 0x840b080d50572 0xc9c16382ec8997 0x249a163c35f087e))) (q (q (w 0x2ea416382ed85ce 0xae44c989491352 0x26f40b088151132 0xb1e01088f10522) (w 0x8444f84cb136a 0x26d436a82c68997 0x8405684cb0dc2 0x66c5b3853e858f)) (q (w 0x1de4402895e8997 0xb1a40ac7c90f8a 0x20e249dc0ad1eba 0x176c04784cb0852) (w 0x32b4356817103c2 0x233c67c8c790462 0x1f3e34387ce8997 0x1aec27884770711))))) (q (q (q (q (w 0x2b1c7db84830f9e 0x1e144ee8a051466 0xc9c0af87810f06 0x35c0afc2e7124e) (w 0x26f43eb84cb1132 0x26d414882b9113e 0x35421f819f1276 0x25244d480ad02c2)) (q (w 0xe26163802111e2 0x1aec1d68687095d 0x1d4c5198a051642 0x7c011874d0e96) (w 0x10fc46f8e67004a 0x177404644838fae 0x12be4128774811b 0x108c2dc82db1e42))) (q (q (w 0xb3c43c85690552 0x78403f80351cce 0xb044a480d5003a 0x15f401144cb82b6) (w 0x399c23b8fe3003e 0x50c02f47538182 0x21e45ae8c268f9f 0x14c23e80bb0f8a)) (q (w 0x69429a87cf06f6 0x23a29ac6e1136a 0x51429d80af07b6 0x38cc13587530a6a) (w 0x252c01f809f040e 0x23411e84cb2006 0x233c21f84570a96 0x53c0a68171058e)))) (q (q (q (w 0x1f5c06a81a502d6 0xc9c24184f109ca 0xb040ad82e7124e 0x1b844da82910572) (w 0x14744d4894911e2 0x1b544de869b02c2 0x23601080ad0712 0x267c497875308bd)) (q (w 0x1f5c24184f1011a 0x56c1738927064e 0x14740b0843f0d36 0x1b544de89491352) (w 0x1b844da88f10522 0xb0401080ad0712 0x3d044f4408d8572 0x10fc3eb815e858f))) (q (q (w 0x1b544de89491352 0x1b844da88f10522 0x35c15c80ad0712 0x584010808d1132) (w 0x17d46398d488043 0x1b74700408d864e 0x57e3318a2a815b 0x586146828707e9)) (q (w 0x2ca44d480430041 0x10e1eb83748043 0x8f215cc4ff0a79 0x45c817438998aa) (w 0x120e18286f887b7 0x20ca265cfa31639 0x2e4a29aca7113aa 0xcfc1e746f9889a)))))) (q (q (q (q (q (w 0x1b7c7114753843e 0x14f472989f28f9f 0x17c46db8b5a9067 0xc3419f8eb5079e) (w 0x1d4c0318291060a 0x1d4e14881c309da 0x393244fcb450a59 0xdc23948df81de)) (q (w 0x257e1b88b811277 0x33724e2c5351325 0x285637e8a07860a 0x8ee799823b0685) (w 0x28ae03f810102e1 0x5440ba82230169 0x296604d81889473 0x62452ec3fb0175))) (q (q (w 0x9ac11e4acf8136 0x2bae20c861a95ab 0x3ecc0a780892059 0x40437e816b02e2) (w 0x66c51c4b0b803a 0xc4c3af4a3980fe 0x16f45754b0f860e 0xdda575ce93076a)) (q (w 0x8b47d94b1187ae 0xd045ea422d8476 0x3be0778b868477 0x38941a64b299296) (w 0x2d1620f8f20869b 0xfe421b822306ed 0x18342c54b5387ae 0x1a0467a8b7096cb)))) (q (q (q (w 0x281466286550cb2 0xd3a5b8c68113ba 0xdac1e180150032 0xd4c2384b7386e2) (w 0x540078cff0032 0x81458e4b798786 0xd2c23c4b87836a 0xfbc66743498692)) (q (w 0x2ea623f8a411096 0x2ae055871d0fd1 0x290423d826513a1 0x112c57442659752) (w 0x127c4204a418d1e 0xb2410f4ba98dbe 0x36bc5688aa29793 0x2f4e27683271c4a))) (q (q (w 0x9964ee8a0504c9 0x2f225edc5e10479 0x14647594bc98eaa 0x13c4222847a97bb) (w 0x1bbc39080e297df 0x111c77a40e39a8e 0x1c860cc8fd08ddf 0x3a7c296877b1951)) (q (w 0x11fc023870a97f3 0x11ea600c38300c6 0x300e0718f83088e 0x300a38fc0250e3d) (w 0x13b44ee8c01061e 0x85a601c2910e3e 0x1c7c3eb81090182 0x85e6a3829117a6))))) (q (q (q (q (w 0x302e19681e915dd 0x2ed260ec4d714cd 0x102429d4c2781ee 0xdc41118b79175a) (w 0x112c239836d006a 0x14ea111c4a108da 0x162c2078b73080e 0x2ec402983ad0b4e)) (q (w 0x474104814500c2 0x128423983570ce2 0x2a260178a88823b 0x108c2f388291681) (w 0x47443c858b1642 0x514104806b00a6 0x19c4089894b11e2 0x69454482e90cb6))) (q (q (w 0x11b4226844b1132 0x44e4da84a108e6 0x476148829510c9 0x1bf2089c30f0225) (w 0x44c4c24a8980c6 0x2d2089c90d184e 0xc3c5294c33812e 0x294e179821101ee)) (q (w 0x67c0a2822b1d21 0x194423a8353036a 0x1d4514422b8cb6 0x1bc5144c3f8942) (w 0x11b42268c3f0456 0x44c1798a530942 0x3ec800422b921a 0x8ec1a14a2981d6)))) (q (q (q (w 0x20943c082950846 0x88c3ba89e110f2 0x249c4a5834d064e 0x4140cf89bd136a) (w 0x28a4236844d0cae 0xff400a423b8942 0x45c11d434d87ae 0x44e486822b0226)) (q (w 0x2612115c10918d1 0xd3c23541138226 0x3c00c83c306a6 0x28f4418842d002a) (w 0x8ee37084a10a86 0x26140898a29833e 0x294e1bb846a8227 0x150c3548e530cae))) (q (q (w 0x1b7c07d81370b1e 0x128c3328ba90f9e 0x1ac02c8144987f 0x313c1c8808f177a) (w 0x1aac4138ebd1d8a 0x390c32b803507be 0x5c471f88df08e6 0xc3c44780f702d6)) (q (w 0x3ef2413c4a3015a 0x209e4808827061e 0x652089c113187e 0x44c4b1473d8e7a) (w 0x28f46e24c418042 0x6944454c4b97f6 0x1b7c63c830f1896 0x23f44ab8c41094a)))))))) (q (q (q (q (q (q (w 0x1fba620c0210226 0x2aec0c44c5581d6 0x2aee04c8acf0302 0x2f72567c44b0cc1) (w 0xcdc15f4bdd8c0a 0x351423543338666 0x288a634c6a517ce 0x3f7c33f4be197c2)) (q (w 0x30543ff8b8298db 0x194433b8c6898df 0x19141e946778c9a 0x161a1e9cb6d05ba) (w 0x1a3c68d4b6da09e 0x31ce0828b5e98d3 0x3052646c4fd1b99 0xd8c2ac4c9183de))) (q (q (w 0xe642064c95838a 0x294e5f38a528733 0x162a634cc690d51 0x32a630682070722) (w 0x3f12656c43d1b4d 0x195c5294caf863e 0x32c632b846a94a7 0x294e3548e5314a5)) (q (w 0x32c265bc64d0f9d 0x157635686a90aba 0x32da1e1c3c306a5 0x157624f86a90aba) (w 0x90e3aa81ef0485 0x34041c48259161d 0x3a7c20884c70eba 0xe260c8852d0a52)))) (q (q (q (w 0x105c658c4d70a5d 0x32ee1408342996f 0x20ba662cb0f064a 0x36d2665c07100d6) (w 0x3547174ccf80ce 0x327a66ac5350d4a 0xca465d4c9f8a8e 0x33c614d823c9977)) (q (w 0xfda67ac5b91689 0x32c21fbc98f0c82 0x414656498f8836 0x178e08185e2995b) (w 0x32c663b8d3b02e1 0x33f603283631265 0x33fe1a486ef1ea1 0x7ea680c4110a59))) (q (q (w 0x169268ac0f70346 0x6ec2b4856b0a96 0x189410f83570b72 0xa4e149806714f6) (w 0x40e22b5c0fb18a9 0x1d7453dcb0f064a 0x346e0838f4498ab 0x34a62d485ab1ebd)) (q (w 0x2db61bd847716d9 0x2dba4c7c98f18a9 0xf5c2b14b6f8da6 0x3a742b14d3b87b2) (w 0x42e223810a9a83 0x358e07e84a11081 0x2d526b4c63f1745 0x4a41724b558896))))) (q (q (q (q (w 0xe8c1e58c889b0b 0xb5c2bb4da7994e 0x3be216bca8f172e 0x36ce2f48a8f140a) (w 0x2e262c08b890b05 0x5126daca5b1069 0x24fc1674dbd9762 0x714014493f8d56)) (q (w 0x8261048d848053 0xb3a6c2c5190d9d 0x128c0af45618ac2 0x267c511890c9b93) (w 0x265a6e5c8f11326 0x29f2711c9a31446 0x38dc7118a791446 0x388e80e891094fb))) (q (q (w 0x38be482890111b2 0x2c7c3288e3f14fa 0x29f66e584a31b92 0x40744de868d17c1) (w 0x264c478899f121a 0x40744cb4dcb930a 0x1a9a5f0cbe112f6 0x16e46e58b1f0c9a)) (q (w 0x2d6c4da4a7d94fa 0x26f440486d30eaa 0x243480e8c9103de 0x26144c988f1133e) (w 0x23bc1fb88f49b97 0x11d447288e91722 0x32443ff8b5a9c67 0x1ffe0f7899716a2)))) (q (q (q (w 0x2b844bd832b16b5 0x1ffe0f787ff203a 0x87c04ac0650129 0x42408387d715c3) (w 0x2f4c10b829105aa 0x267427681c3064e 0x25f44cc898b1346 0x240216acd470ffe)) (q (w 0x38cc16a89051c46 0x29f46e586d10dba 0xc7c63942d58d36 0x3c4c354847f03ce) (w 0xe043f989dd1e0e 0x32d408547ff83f2 0x1f0440089c108fe 0xd5c2dc838119aa))) (q (q (w 0x156464a8da314fb 0x286c4de87ff18e7 0x70c2a3892703f2 0x368a0fcc8f1133e) (w 0x26d420f8a5b0e12 0x267c0e1868d0da6 0x1c26486899311e2 0x11fc65a80650215)) (q (w 0x3c4c19e821f1382 0x1fcc3aa89dd151e 0x13b41c081c30ffa 0x11ac09f84708217) (w 0x11c432b86aa827f 0x16e4187889901ee 0x42c2ac8da306ae 0x70c0fc8709137a)))))) (w 0x23c44cf890d0a8e 0xfcc9851326 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(3,6287759922768338584462920419164164),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,16979255381),(17,1333091880732368901),(20,1072086601907026440054445768709),(21,972865490979569797),(25,98967322140813),(28,8560320698774942154901),(33,116562259910788),(52,279808000370424893023302664236),(70,4685936917164583174191),(74,1416251145350395969196933573133678177364811782),(83,9445872489157440684194),(85,106690655276233193636855816),(86,1139547611097522392),(92,7674638256168252850309),(99,124824616366432827151122451),(103,5152356035464600899818151333830811),(104,117661972979867),(112,1918587496001439842308),(113,3099179116718851145732),(119,117108727062675),(120,7969952822025031950483),(133,7241134696407191362215579899830313),(137,76776124638478873618284631),(142,92368641335345),(145,117110270566547),(153,9187550532977523703905),(159,14295908548),(165,1270064576498728987),(174,4686035998007800537143),(175,1148557009912398040),(176,1842034377115516977),(183,122606083801228),(185,11363649242107862130708),(197,67103426624814250410000526),(213,15089819494550180372486),(214,116561924366501),(215,9445818456959444779153),(216,125357547167876),(219,77077913330979720920457388),(229,10773132750418941878276),(230,762659319474213650280250245124),(231,1148554809681158351),(239,77078245453459833969107104),(241,810742502202318980),(242,1026915284316102788),(248,90720447996037),(252,42041865973801005202941708226070765622),(253,76473782543651415709163668),(254,7305698876042572267655),(256,13245334269153927553118),(260,9076838520244908998791),(261,819750800968704134),(262,1035927981531660455),(263,1035923583082487942),(265,108202919603131817482592293),(267,2576145826152753919764808606228501),(273,8301994187860791664773),(275,92915846799445),(276,122060287959238),(277,11437373169107428777991),(278,122113314269304002955354144),(279,37480611379034499618013212),(282,136904097587398),(285,1139543211977121952),(286,102266259734690),(289,1072164276793168497290850508841),(295,446469242895869996771437017549746372493318),(302,115154353777909426801123369),(303,136904633532470),(304,10847144917140509089798),(306,8376949636931804880066890956980228),(307,38387564200847577482453030),(310,4564057206446336809721012212007047),(315,7047444454062500708488),(317,9076838540038198648975),(325,14610330271413866733609),(329,500950148459655933253255014664145278935057),(332,87971467501701),(335,783720904035377307),(338,4990042280206309504228330138943636),(342,945882303675396962261567692846),(348,1153045214363582624),(349,626466576951970530033482834068),(351,837769598330101906),(353,8191340761509778399382),(354,108313439338637),(355,945894393560868001294238335014),(361,11363649242107861958661),(362,42041541455247346776214925070050189367),(363,124825649622825273462874167),(368,311994441502579288907440308268),(369,105014636109975),(374,16644481078),(378,3394583760616229994504),(380,15237452002731508555814),(383,1144046262788087982),(384,1108009767241474203),(385,1126004372998078621),(389,551278538381069840603236832342015021039654),(397,616568497283720817802066059390),(398,8191210140627239051399),(405,89767428043307229095829545),(407,3137905),(408,105015642783906),(409,1148522920420991122),(418,72845344589573134576918664),(420,188022797295683),(422,1076480171736342663),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(435,86321797406774),(436,11953940565911115702276),(441,125358554316997),(442,116561924366468),(443,125358017388676),(444,125358554259588),(452,58491224737865336871652756430416003101),(453,12027736550504854511622),(458,2287643989510319243286),(459,126457663250566),(460,589328980125787105439928926342),(461,633902377990552182424973082774),(466,1477290084553752584),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,986377388634980484),(481,65894242622850078675615876),(483,14021056788617746849869),(487,735374770456954323109096529940),(489,31133049903827740552118294),(490,126034501605920164077404172),(493,98966181019700),(499,38386863152510234209460246),(500,9408979020254293500052),(501,1612345298024800335),(504,1860056472676393039),(506,1842030525603495980),(507,572019281996005463),(522,628948804444721803116825395297),(530,508960090381336593),(540,131956429430928),(541,1071984270166769830),(554,1333091880732508167),(559,31133049957874784706830358),(576,1153058409375654104),(577,37480832969660159737864238),(578,120407261946004),(581,999917878962077846),(584,37783433377477284535599152),(599,3023159),(600,34155733378734739530481672),(602,3726656681889508229128),(606,3210102794234831904775),(607,139654889193525),(613,77380587593332080285859985),(622,1139547611097506004),(624,2150173130585465956269840052797468),(625,9445854485756463677600),(635,311992929976338370547801489474),(636,311992929939422362203222278210),(664,1148538315932745878),(666,126039962567257065372590100),(672,4685981958110806417416),(676,222108194734179),(679,77380587588826829646102561),(680,1819512527802261548),(686,9445872513349582594261),(687,29319919505398867809271830),(688,8744788123567038808212),(693,1080981018557595760),(700,131407277514886),(701,972895731307806868),(702,163282174902280),(703,8302007728900203405472),(706,1878056575655616589),(708,14021128846212858519629),(715,75264155684703894810968198),(717,6715317451105015078933),(718,38387453493361538668937248),(726,1035890043883544624),(728,12987079847173117673559),(729,1531274456680013892),(730,13245334270803194994789),(731,49183728018800916076862599784019673092),(740,13429788193594314358828),(741,13429734148748914294828),(742,13429788193594314162220),(743,13429788191944442740780),(753,77078356079871732097482909),(754,1135039063399170220),(764,15680872010805381038121),(765,32039670540121858879045636),(766,13503584176538181550126),(771,1153061708514443439),(776,1080995317645164718),(777,1144046262788145326),(779,12101573072442370629639),(784,1116972981668618372),(789,633902378285772162791825047709),(790,67102135271651103980306574),(793,1711436585126027349),(796,279802257308662908634049880069),(805,1909593318791725106),(827,9445872513350790578389),(834,126035128804232467466305562),(837,31149669887231648398653689182141701081080587763718),(844,218259904036963),(849,1148557009375387810),(863,6715425576530815139861),(864,34155954870293305429254226),(867,633902378470275652120437309614),(869,1153061708313116862),(870,1135032458745126981),(887,1540282755446136851),(888,3481897),(889,1769950938648330244),(890,38388006967749042118574128),(891,1787965337157812228),(892,7859114702455671259283),(893,1751958533056086060),(894,1823994134176776196),(895,3318039),(896,1842008532686258180),(897,7748447747163028619411),(898,1878051627853185044),(899,3579082725450534387744),(901,4169401048307872350216),(902,1769972931565568044),(903,3547445),(904,1013428677307326624),(905,14130777971496369930290),(906,1148555360443424943),(907,3318029),(908,136904499298358),(909,3514641),(910,3547409),(911,4169401036213244305413),(912,783715406141620369),(913,3252501),(914,3186967),(915,139654687866932),(916,34155954870280108806316040),(917,140754468831411),(918,3350807),(919,3186971),(920,9408979023553500029150),(921,3350811),(922,32039854985043497655377966),(925,1918587497101152796676),(926,1842025026367488016),(929,3350821),(930,77380661434362020375699687),(931,9371648620261259255829),(935,1589797059492610056),(936,923346236244992148),(937,1416251145350882833695918938743578915466649620),(938,3547433),(939,14499618272979467206722),(940,7969714098256210960517),(941,1783483730447679532),(942,14942340130748496445506),(943,1819512527466643500),(944,118761685950612),(945,124826092304153396034289690),(947,15384967400829044949012),(950,108209781791927237838544937),(951,1715922041267961924),(953,1661881595122647120),(956,3547447),(957,12987079838376621506589),(959,756685010740740136),(965,3547457),(966,9371756723147742289941),(967,3252549),(969,3318087),(973,3023177),(974,1481734860644696132),(975,3800470670435120627720),(977,123705862881296),(978,129661795582611912733114394),(979,14610298737421724516418),(980,224307217989731),(981,138554573168781),(982,1121518367436087446),(983,1878068121400131634),(984,7674633757517434462344),(986,8486204891529061244949),(987,3449173),(989,3514709),(991,9076843046387410321519),(993,1396185707164639270),(995,3449189),(997,140203907621009),(998,837766848812695697),(999,9335174032859749687509),(1000,107603843818133971465052201),(1001,262474119626695511910847709250),(1002,1085497268072390820),(1003,572019280922140720),(1005,1026900988382969956),(1010,3514721),(1011,954843394345042004),(1013,1134987379439861884),(1014,1143994578694602878),(1015,1080944183911415920),(1016,963850593599782998),(1018,15385071001765033975876),(1019,13577312605486027505673),(1020,3481957),(1025,3449191),(1026,3481959),(1030,819735405523927094),(1034,12654930343813439741990),(1035,999912927468421255),(1036,1035908187637710950),(1042,3481969),(1043,76473745609628676177428576),(1046,138548599619708),(1047,810728206269186100),(1048,9445872508950864920789),(1049,5192923324204753337093960565522484),(1050,13134568224770857803817),(1051,16912711733),(1052,136354073264332),(1053,1950141655940522034),(1054,38388006882169101574660118),(1055,77380144857964065217847501),(1056,1153060607325020308),(1057,1657393389933207569),(1058,1035926876180766772),(1060,3514711),(1061,119998505593084561080893444),(1066,10738704531),(1067,8855473082259450224692),(1073,508960090515554321),(1077,139104932864208),(1092,1144039658134085701),(1103,34156213124710336557350944),(1105,9408961006405741690977),(1107,1121520016703504534),(1109,1013431976446263453),(1111,12080873597),(1112,9224493560170953719986),(1114,1040449722765156487),(1116,1616862088905793574),(1118,37480722203630075017445425),(1120,1878069770868924493),(1123,7969952806079831261316),(1124,9187514495383337353363),(1126,307042076661112988414421516332),(1128,633902378470248625024578281678),(1130,76774980719650129333895310),(1135,118761551274131),(1142,8818584112558756855958),(1149,631425591586668718407550746814),(1156,38387195049768031000723464),(1161,1148557009711145135),(1162,1720444882952609847),(1169,279807395833728110513388732462),(1174,309519165997544756919495245870),(1175,3800421137435886804999),(1177,1477242806694608904),(1179,3579082725450399875080),(1181,972894630655074437),(1183,626473226597592421680335437972),(1184,972895727750643848),(1185,972865490509692949),(1187,2150190453584585897409895756611588),(1189,136349240836228),(1191,10537353364),(1193,116561924366471),(1199,8560320698775210991749),(1208,12581143367518601535526),(1216,37783433354955438108090450),(1223,479170744036687511012086748975742580949021),(1229,4686036006804967432262),(1235,1657386792527700016),(1237,1031443076219117701),(1239,126457663250575),(1241,1531279404348096532),(1248,1540287703718486098),(1249,123324527485173324740878398),(1250,1032519373351632004885554470932),(1251,102767845067537494347259986),(1252,1720444885033271358),(1253,1540282755446382614),(1254,6383316631413488566420),(1255,114860497212369227316109380),(1256,1720444882952806462),(1257,945824577910313307724025806892),(1258,3416421),(1259,626466273170921565791928369300),(1260,108313439240333),(1261,9408812373322977894598),(1262,3383639),(1263,59152937974807478921969944492704645156),(1264,3383607),(1265,3416445),(1266,37783433354953239219109968),(1267,108203546837467422882455593),(1268,14093884496544566927422),(1269,1153061708313116883),(1270,1720444883154198590),(1271,1860056471401062422),(1272,1396149973305188390),(1273,1013432525396541492),(1274,14093884496543895789647),(1275,138003206545556),(1276,9445872506201884500116),(1277,1153061709319905485),(1278,1531274456680013844),(1279,9408839395470833500310),(1280,140202229817554),(1281,9076870067985173766183),(1282,3383679),(1283,1819512527131123753),(1284,116558367064148),(1285,981885336094474395),(1286,140204713124076),(1287,8744711522236567945300),(1288,1612349146651205702),(1289,118761551708341),(1290,262463237560099830396146991108),(1291,9445872512800632029390),(1292,936835043887792261),(1293,17181958397),(1294,1153060607123431581),(1295,3137889),(1296,609136020754362200886062203014),(1297,3984960646211910934569),(1298,12148080680),(1299,426024),(1300,139104395993301),(1301,959354692097417349),(1302,1616848896913981462),(1303,2548021),(1304,107606942186586264648056868),(1305,3416405),(1306,29319919527918515348176916),(1307,29319919527919614859722784),(1308,68007870329103000978653317),(1309,779215654804922503),(1310,1153045214162182304),(1311,86321596080261),(1312,1139532766214004893),(1313,38387195238940657773371433),(1314,12080021544),(1315,1720444884831944759),(1316,123314344747336099095494722),(1317,4685968442362444513312),(1318,17114833121),(1319,1531305793096949842),(1320,855770251199168654),(1321,9445872501803837989073),(1322,81919253839900),(1323,999885439275024526),(1324,8191286718314249896081),(1326,67405252188283597323616392),(1327,136349441753140),(1328,140754468872421),(1329,4169419054460850004009),(1330,1144013821154672724),(1331,262470492037476332793191841836),(1332,16711589942),(1333,123314603042287727034376258),(1334,972863841242349704),(1335,3579091732649252093984),(1336,3416373),(1337,1384502),(1338,140754468872397),(1339,25692699239112873404039188),(1340,126454307012661),(1341,122113314206249756458745885),(1342,23386847531500750252506783418410003908060495814660),(1343,30528992889958886600376340),(1344,14020088513050473963612),(1345,29319845709414273399390228),(1346,117111143162004),(1347,9076770979995400429718),(1348,14942159959821339664388),(1349,8302007697010540576904),(1350,1013428677844189334),(1351,3383655),(1352,1531292599561445461),(1353,139654687866920),(1354,16980476083),(1355,1139532766213980314),(1356,31133566403654604560826376),(1357,1153061707440652496),(1358,38387564232372776082063408),(1359,38388006967750141495722032),(1360,38388006967746290587664416),(1361,115465033918152339079282710),(1362,10134519894),(1363,38387896287284599256899625),(1364,15348254081408953876528),(1365,1720444885033271351),(1366,136903425425460),(1367,16710549556),(1368,136903425425462),(1369,1720497661725851703),(1370,1396185707164614694),(1371,1148553160883421371),(1372,2287612460464636952584),(1373,42207532655818064223487422742362464392),(1374,628941247698974383220416757902),(1375,2271904730338006202848682145497134),(1376,3449175),(1377,4686035992510108131383),(1378,1724930340168548422),(1379,3449161),(1380,2892105),(1381,3579082725450534092808),(1382,3579091732649788833800),(1383,9224480046622621474994),(1384,3137847),(1385,38387896201690914952200230),(1386,860289795288826018),(1387,9261373529272213880982),(1388,76171182117838041390874820),(1389,3449129),(1390,14093884498192760496183),(1391,1603349094557589540),(1392,27039196541767054382737366338824401069759495553030),(1393,2793801),(1394,3800421137435417001991),(1395,1477242806694625288),(1396,1126021967331868829),(1397,555404300916011507175164883964768922746946),(1398,108210298332287599078989862),(1399,1396149973036736550),(1400,13134536697924198768681),(1401,38387896215219308503482400),(1402,76774980719648480066453646),(1403,2695479),(1404,1400667318371532822),(1405,100066027552821),(1406,10920927384338698674214),(1407,14966907031),(1408,2150175606465360032561456377667590),(1409,131951865233461),(1410,9335160511064878760114),(1411,113260906021007),(1412,1540282755446382662),(1413,35393981534317444503725446052182114310),(1414,9445818464106941382829),(1415,222108462727197),(1416,125358352932996),(1417,1153058409375523029),(1418,117661100007558),(1419,100067437764742),(1420,32644723813277031559643172),(1421,1148555905367113890),(1422,1153060609002422434),(1423,1153058410315186389),(1424,3514697),(1425,2695465),(1426,2951794330158475034632),(1427,1108005919353659542),(1428,9150544415252034928772),(1429,1531279404817883156),(1430,1531279404817883218),(1431,1540300898462031959),(1432,9408839379524223475862),(1433,1153058410315186391),(1434,1026919676791791668),(1435,128463605808585524549951529),(1436,1026920776303419446),(1437,14020088513049064480837),(1438,102815075901580),(1439,1044961022798503973),(1440,1657386792661942313),(1441,940942028867029695485570678852),(1442,1657386792527863849),(1443,34156139337732942207516704),(1444,34155881083315910609518624),(1445,1477236208819634246),(1446,9482747975546707083364),(1447,1157565308677881968),(1448,1157562001888608368),(1449,72543961905605138991079621),(1450,140202431127709),(1451,29319587432472643843104788),(1452,34155733486841473364394004),(1453,10920981453922841731110),(1454,3481929),(1455,1130507972356915350),(1456,720662261975359621),(1457,9335097462319832473764),(1458,74357461319989076585472166),(1459,136354543165644),(1460,1720444882952634419),(1461,12544222866021097775172),(1462,51512574883901990418802218112551149618),(1463,1148557009375445154),(1464,1022614341068124937100999770199),(1465,1031444175731146949),(1466,13208364209366676987945),(1467,34156213174254881670037540),(1468,8412697199442136760468),(1469,6715317457704702353462),(1470,117661570228358),(1471,4685936913318104653886),(1472,8560320698775009263749),(1473,10920927384338228887560),(1474,9076770979996205498463),(1475,9445872508951669956775),(1476,74357719601440902302318798),(1477,29319919505397767626555414),(1478,72845455256526777146785932),(1479,1031443076219043973),(1480,9371909852130196578344),(1481,7748434238013413949587),(1482,107607384908447333017559072),(1483,15237506057473788264470),(1484,12544348967910376710164),(1485,594278926303732229409510375560),(1486,3579082725449997352992),(1487,1477242804882251784),(1488,8892267488468502978696),(1489,14093884496544566927454),(1490,34155733495849772264980502),(1491,38386973832974677473402909),(1492,1139547610023633044),(1493,4169401048307872350215),(1494,7674566190327676371077),(1495,7674732831760427630725),(1496,9076843046387410083975),(1497,572015983326904356),(1498,16644276277),(1499,138549270642716),(1500,594278926303732231058777817224),(1501,549700692145365843807141281937),(1502,1121523316177813670),(1503,779210707002622097),(1504,32038969428721473016610820),(1505,9076811514592278274246),(1506,11437553339481138307113),(1507,77380144799411771631329440),(1508,15975119085003753037832),(1509,33249260460539738727956502),(1510,508966136084504593),(1511,314470321470415540720478142508),(1512,13209409044479757443110),(1513,4685909891718528278550),(1514,13577943186402492153904),(1515,34156213174254881468710950),(1516,172884213875445638383925584918761343156265),(1517,9335119967121145446562),(1518,1148557009912471759),(1519,13208440781556264263750),(1520,348491351847975826326011924577877590712361),(1521,77380144799408473029337248),(1522,9076838540031285583911),(1523,118761551708293),(1524,8781474434586324025489),(1525,4605248180335926218953484603356482119204487172),(1526,6420241645858012242068),(1527,1540300897656692758),(1528,1153060609606951141),(1529,1121513419298078901),(1530,9445881518900173889726),(1531,77380661366797577248817318),(1532,8032705751221024315005588545470493),(1533,9445872500154570481824),(1534,38388006967749041380261936),(1535,75264192600716641195188359),(1536,103367326978112299536293895),(1537,68623971428219714240536278557106970645),(1538,117661570228367),(1539,14905446623357811671084),(1540,9408852906269715611798),(1541,11437553313092724973609),(1542,1396198901304148006),(1543,131951059410985),(1544,9408654724793481052317),(1545,743181909983658117),(1546,1612345298226176038),(1547,16980476027),(1548,1080961229026295973),(1549,6494006103054195196039),(1550,17614238568165740544017971682778382365),(1551,1153045214161797215),(1552,74962477686172243348209766),(1553,9076870068535266418886),(1554,7969952822021810364549),(1555,136353737252917),(1556,1720444885033402430),(1557,77380661402831873436385442),(1558,767600205018338591858888204310),(1559,1130533264211607716),(1560,77380661402821424854696098),(1561,7674566190327542120583),(1562,9445881521099733065823),(1563,202317723689008),(1564,13134545706772720951337),(1565,139102919516317),(1566,118209647976595),(1567,1139547610426384597),(1568,9372085527155850346583),(1569,38388006895683750760792096),(1570,4685909893919564873760),(1571,1396163717401862163),(1572,1531277205727518788),(1573,633901772974222062693200953428),(1574,1153061709319692478),(1575,8855504633847335854228),(1576,11843949243473794302000),(1577,76473781971612892595093536),(1578,53171412006152339592386521243599503389),(1579,77380587588826829847502996),(1580,13208332681418425950249),(1581,13208332683067693391913),(1582,972894631594729629),(1583,136354408882380),(1584,1860043277530087462),(1585,13208440776058035019846),(1586,1396183508611162150),(1587,34897276695312468453238693811207806528288683573292),(1588,9445872508400236593264),(1589,1144034165945630846),(1590,77380587629366378151846104),(1591,31133566489221897969254408),(1592,13023973324872827199510),(1593,32521266270399149958509885196136023530773292589092),(1594,118761551708181),(1595,8412674679793054384285),(1596,17181941979),(1597,972895730905170070),(1598,9408965508355497582782),(1599,136353871487108),(1600,14094708658021262041135),(1601,14430150837),(1602,1720444882952527919),(1603,15348082927576656674823),(1604,307042983687519092713074475052),(1605,262468980437376362948665163782),(1606,77380661420846272550281435),(1607,9408979023553701462238),(1608,13208332683068834242601),(1609,195720251220004),(1610,1603336999258103813),(1611,136904230830134),(1612,140754468577477),(1613,1612345298024325127),(1614,512560070679870683213390626860),(1615,108211847827263496127111200),(1616,1135029716073300092),(1617,1396220891536703526),(1618,77380661380308928101482672),(1619,1603340847884836932),(1620,9076838540037728886919),(1621,1603336998922854436),(1622,1540347081171722327),(1623,1153061707238465599),(1624,68916630846253165496737940),(1625,4685909891720541560854),(1627,1585320400316006429),(1628,108312969494662),(1629,1441221702901375008),(1630,76473450488747290592059524),(1631,1333088032240345093),(1632,1026940575633997924),(1633,30528992813381748808515604),(1634,122113314174696520581120029),(1635,9076766462650871070886),(1636,972895727079120967),(1637,810728207007424564),(1638,140204713124081),(1639,162730472669201),(1640,14093884496543492988990),(1641,1720444884026376251),(1643,8892262985418631422092),(1644,17114833137),(1645,2271899778577775274351287710793772),(1646,1819512527466668073),(1647,140204713058477),(1648,981902380337037398),(1649,3579091732649654616072),(1650,16624501118823952294346760),(1651,63473212927221098099327446318045315116),(1652,1531274456948449348),(1653,1139540459775164578),(1654,1932097572630560800),(1655,31133566412661804285370376),(1656,8892168410377017901201),(1657,30528956037008634526974032),(1658,1657454962584330281),(1659,62871780364736985262334088),(1660,1153060608197116066),(1661,1153060609002873019),(1662,12101573074643205824517),(1663,123625283051928447866822660),(1664,1585320401457242144),(1665,2941239),(1666,122408425186410819356295234),(1667,119688342092277903713206338),(1668,136903627808916),(1669,9076798003793396162710),(1670,136903627808925),(1671,77078245480477032680317118),(1672,1080987069898653895),(1673,1585335794821480477),(1674,76473782543651419265933457),(1675,9297978721614351212598),(1676,126035128889805808591347780),(1677,14647106643980540108804),(1678,5132058759699407531524040141357188),(1679,609136625549358428175966994566),(1680,334873742567327700224651998179619003359264),(1681,1589821251701473300),(1682,1589797059492626440),(1683,277331515939669825596911108140),(1684,202326246514768),(1685,29319919527918515347783700),(1686,633902378359595187678180262094),(1687,262463237744567271133242507268),(1688,69823657410009289765077124),(1689,52292129844532700460974216),(1690,923325895078477969),(1691,70126147164355531113824388),(1692,6493974569610130817159),(1693,1044961022799651021),(1694,1148554810352271576),(1695,1589840495839526974),(1696,8707908163812835491988),(1697,70126147096801536703266948),(1698,130307430326404),(1699,67),(1700,1396172513025081391),(1701,11437445226701466550279),(1702,7424248318089935559901143877664806),(1703,1117012568382750917),(1704,1148538315999994054),(1705,9408961004756541432034),(1706,131407076188294),(1707,1585320401456857105),(1708,1148518522240155798),(1709,1477234008655208465),(1710,1153060609606852813),(1711,130869725246509817381969958),(1712,135255031472338),(1713,1153060607929000117),(1714,8892375604549394137252),(1715,31133418946813199999303688),(1716,14093884491596093481054),(1717,29319919527919614859411478),(1718,968366288995270696),(1719,1603411766250586180),(1720,9076798002144061571255),(1721,508966138031079441),(1722,609136020532996765652402487430),(1723,1144032512986611838),(1724,14093884491596093440062),(1725,1661881594988331040),(1726,34156213124709237045723168),(1727,7932955736241568268438),(1728,62870636653085369849487496),(1729,139105000005805),(1730,9408965512754617770174),(1731,1661888742552027174),(1732,8892375604550803300525),(1733,756691059061342248),(1734,1121528814003601508),(1735,9408843893572164190248),(1736,1121526065091354820),(1737,9076770979996407218326),(1738,1121527164602982497),(1739,1724940787072729168),(1740,1148557009912316094),(1741,9187527987483609169974),(1742,1616862093402554430),(1743,12101573072442370629649),(1744,1860034480363323414),(1745,1603340847884836900),(1746,29319919527921814218211350),(1747,3969979116409157010045403607611708896453345324),(1748,31133566489222998084861974),(1749,140204713058533),(1750,1108007568621101266),(1751,12655038445049581330454),(1752,140752589668568),(1753,15237582624166085582910),(1754,107603733124158730325631017),(1755,262474118076966323544475885574),(1756,5132024103121443089840328007811204),(1757,63475687685751986537701670216299954228),(1758,4990047236500344324670219076403335),(1759,9445881505701805949078),(1760,4990064567963310287404147288637574),(1761,123709354033333),(1762,981901280825409620),(1763,1013431976446263441),(1764,1148557009912398037),(1766,9445881521099398504670),(1767,17114521813),(1768,72844237712862870622011528),(1769,30528513261094473547677716),(1770,8191295734861366821014),(1771,3579082718850914066440),(1772,8523368657784919343254),(1773,77077913146324988097437841),(1774,7563885732483294199953),(1775,77078097838972647616594086),(1776,1144046262788145329),(1777,1396163716931960851),(1778,1153061708313141438),(1779,1544768760739938326),(1780,17114833145),(1781,10537304204),(1782,1148550411634647238),(1783,77379554490087314904318097),(1784,9076770979996205965462),(1785,15385147574503101579341),(1786,837764099563708551),(1787,13503584176538181550119),(1788,1121518367435964566),(1789,1441205211233591313),(1790,233650919079944),(1791,732948758531360015135107252228),(1792,1153058409979633880),(1793,1720444884832075831),(1794,1153058409308528856),(1795,9408924972660920205478),(1796,1148554809748234456),(1797,9076798002144061571207),(1798,1080994217999245484),(1799,999917878962151559),(1800,2576128490155799620174094440783916),(1801,1121518367436087431),(1802,5152341178370962201361577613508743),(1803,1121528813937500375),(1804,9335137996365948010660),(1805,1153045214564909213),(1806,34156213174253781957345348),(1807,71637304344289428509073540),(1808,4807505549463016331527576549130372),(1810,1396185707164639254),(1811,71335183677961894102401192),(1812,139104932995301),(1813,1121528264248836324),(1814,140754468774093),(1815,628943061456553106145922179124),(1816,9445746394416664018972),(1818,633902378359608698477062373582),(1819,92369446150184),(1820,1616862088905768998),(1821,1616862093469212710),(1822,14564368470),(1823,118761551708317),(1824,14430150813),(1825,986407079945396372),(1826,1130525566757953671),(1827,15385134050509878386741),(1828,8892344075504450117792),(1829,140752589619408),(1830,118761551200403),(1831,1148555359436914863),(1832,901327947572999531092253442116),(1833,9445872495206566863053),(1834,123709958062288),(1835,1153045214162190493),(1836,202317723713553),(1837,9076798003793396162695),(1838,77380587615853929934930086),(1839,549711270947254737214635131022),(1840,2695489),(1841,972863841108033671),(1842,5172633493308612027649046307143830),(1843,215421516141055859897210675204),(1844,9076770979996205891767),(1845,9445818456959444689056),(1846,1603336999258464292),(1847,1657386790648406055),(1848,61147003104704680988997221355635703874),(1849,1337638912008798246),(1850,93702007797182400056147986),(1852,9335097462319832539309),(1853,999917878961578119),(1854,69823657410009289765052548),(1856,4686022490505305563183),(1857,1657386792662081584),(1859,631423777755100336306609701014),(1860,14094316844858177626215),(1862,193520556802065),(1863,131406002446470),(1865,1720444884026613847),(1866,28412966863738020437499911),(1867,2576128491667288936085707345477676),(1868,32039855025580842439712786),(1870,124808865546388),(1872,9335174030110970544343),(1873,484580037223544979833145699940831188074540),(1874,136903760986196),(1875,9482747966750479745108),(1876,1121528263174127700),(1877,136349979156614),(1878,252559716987521837668862312452),(1879,2150145887743171664255145149112326),(1881,1148557009912447198),(1882,38387564232374426289029168),(1883,1044961022799061125),(1884,14093884489946423287870),(1885,136905774579814),(1886,1008926177124515936),(1888,1477234009930588228),(1889,1612349146650796070),(1890,1067448230181314708),(1891,116010960257179),(1892,8191327264454791561351),(1894,125354795368501),(1896,119687567288493311217205314),(1897,8744770122914773704864),(1899,1333121018059104264),(1900,117661570228361),(1901,1148550411634647206),(1902,10920927384338698674184),(1903,9076870068535266394247),(1904,210015244632123),(1905,11437445230550093045801),(1906,2150158273491163044391432973639684),(1907,14093884498193834369086),(1909,626467786025566774630070681732),(1910,3800484193329906098217),(1911,38387195256937462955900969),(1912,1477237308465479748),(1913,462804624196584106184806590227570263031828),(1915,819750800968704151),(1917,76774980796214072717869191),(1918,74357498236005667501695111),(1919,534850247008262334054359171206),(1920,1585329197751713884),(1921,1873550777609060432),(1922,11474338740137988890665),(1923,1860043277261791270),(1924,10773132750418941878293),(1925,195719848542253),(1927,13577375657532226019376),(1928,224857241853998),(1929,15237582618667923464254),(1932,33249260523574189116170278),(1933,17613609726801645310645872814238875652),(1934,37782842978067640652152878),(1935,13134545706773861802025),(1936,1657386792527724585),(1937,1711436585126060123),(1938,13429788191944442781740),(1939,14093884498193834369118),(1940,628947897750361596845895303334),(1941,12986944723789992796192),(1942,14647034586384019038212),(1943,311994441502547770308997775426),(1944,262474118076930293647676858374),(1945,1819524075560099884),(1946,67102983902946036691419280),(1947,945894393560868001294238400574),(1948,972894627433619589),(1949,972863841108107399),(1950,1612380483202375750),(1952,1612356293946564646),(1953,616563357282479176532825481270),(1956,119989023840511190087385094),(1958,17614319690372888063741565640026431525),(1959,1657386791655301168),(1961,1531276106215891012),(1963,1531279404482338836),(1964,136905304703030),(1970,1153061709319823535),(1972,981897982156111924),(1973,14094442945647139938398),(1975,74357498236005667501957255),(1976,227056332455986),(1977,10920792285145970581542),(1980,14093884491595489198127),(1982,7305658333200229924999),(1983,13429788191944442880044),(1984,119688268305299409180672066),(1986,631424986976067851716553605270),(1989,5132024103121443089840328007811207),(1991,1531274456545771597),(1993,13208364209364596613161),(1994,139654687866934),(1995,1085497268072390852),(1997,9150512897201670430868),(1998,1878056576125411410),(1999,17614218290707897049534109230584750124),(2000,981897982156128310),(2001,1085494516071653521),(2002,1135026966690889852),(2003,1035947774888738918),(2004,1148557008502694045),(2005,981897982156013608),(2006,140200551743650),(2008,59243416400319521383055493),(2009,222108462784558),(2010,92369446740008),(2011,1540278906819895303),(2012,1603338098971279396),(2014,10805313564),(2016,77078245480485829779751074),(2019,10804756496),(2020,92369781587996),(2021,52896740328292604724740232),(2022,6494042131851214160008),(2023,1008892638194090080),(2025,7010550964266418225297),(2026,9335178496322370248852),(2027,3800484176835083935785),(2028,4685936921012873895977),(2029,9371648620262064889941),(2031,1139547611500257509),(2032,810742502202318983),(2033,32039855016569794759639046),(2034,6896281735733863701920082846433286),(2035,14093884496544566591535),(2037,15385048483766427336781),(2038,9445818456959444705440),(2039,71335183677961894102442152),(2042,16980476123),(2044,2150150839503218125311801078890500),(2045,5152341178370962201361576002699430),(2046,139105000169697),(2049,16644235396),(2051,1117016417277452433),(2052,9445818456959041667217),(2055,140204377366732),(2057,5192923325111779765720107390861412),(2058,17181941883),(2062,4685936918815998140457),(2063,4612194980717128228946),(2064,4169419077552741957661),(2065,1026903737162039396),(2066,2150175607069896720337864199553028),(2067,202864056467488),(2068,5132024103121443089840328007811219),(2072,810727104273874977),(2073,4685981954812272042052),(2075,1384500),(2078,623994323909329235074583462020),(2079,3984951637365872042066),(2081,74357830281905344559440047),(2083,13208440776058035019863),(2084,1080987616432488476),(2089,314470321470415540720478142517),(2092,2535563671855448907461402672087084),(2094,16913465397),(2096,9150670551779823460556),(2099,9445818456959042035872),(2100,1153061707440652445),(2101,986376289861664908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32546d186dd14f9 0xfdc08589250ab2 0x24ac2a381c309da 0x247c47b88db123a) (w 0x7e41758dc91236 0x33342d041f985aa 0x27b216ac1f90b46 0x3b92384c4450e26)) (q (w 0x3eac0e4835b07ca 0x16e42eb8557194e 0x1c24356854711d6 0xc9c5e98f130fe6) (w 0x2e4447388f50a8e 0xaac23a88e511d2 0x1bf40c88cc48e13 0x2024032889d0f16))) (q (q (w 0x41c6488c6f1c7e 0x265c4d886570212 0x7bc80e8be107a6 0x1c4e1558d470702) (w 0x28143fc8adf148d 0x31d23ffc7650ed2 0x1ffc35481730cae 0x1ffe0e182ab0b72)) (q (w 0x1a9c32b8e3f14f1 0x262c4d184ed0ffe 0x22e464847138e26 0x25f44bd898903de) (w 0x38bc6a387090e26 0x168436e84a31062 0xb5616a81f90b46 0x24ac276810b18e5)))) (q (q (q (w 0x236c2a381c3199a 0x366c48d891f11ee 0x1b74175861505aa 0x42e0fc85a30b42) (w 0x392a0fcc4ed07ed 0x2d0216ac4a114a6 0x207c10f8c390742 0x2004547875513aa)) (q (w 0x17a414890471012 0x23c44de89b50386 0x293416a86df1326 0x16821d0c10b1452) (w 0x1b7c33b87cf1452 0x42c1d0899f0b47 0xe842d1890c8743 0x290c176410b8216))) (q (q (w 0xe044c28cd9137a 0x42c177810b144a 0x168e177810a8743 0x8641d185531e41) (w 0x2a3c3aa8b21103e 0x7bc6488809100e 0xb9c49382910702 0x264c47889b5083e)) (q (w 0xbbc1d0810b130a 0x104467343a18216 0xe842d1899e8aa7 0x42e0858d630743) (w 0x1d747998c170d71 0x106420985b90b7e 0x21745a0861d1d26 0x411c5478805103e))))) (q (q (q (q (w 0x26d44de82910bd2 0x26a44c988f1133e 0x1b7c37086d51292 0x14b2085c3a10216) (w 0x1d121d0c0670e9e 0x32a44a544138d1a 0x29d40778b0b16f2 0x226407b8197163a)) (q (w 0xc3c32686550d1e 0x233c4d489490d52 0x168e5e98109020e 0x19de3ee8b710d51) (w 0x108443c829b17d1 0x2c7430186770a5a 0x249c27688cf170e 0x21e233bc90d0b46))) (q (q (w 0x249c33b81930996 0x233c20989bd0b46 0x291a209c90d0216 0x132e3ee8a05202a) (w 0x26a44a484ed0712 0xbb450e8899119e 0xe262098cd9137a 0x111c0a384c70ec5)) (q (w 0x3c8437b86b31246 0x1d6c1a18c0119fa 0x1e2c4ee8ac7104a 0x1f8c2f88313060e) (w 0x227c3f487dd0fc2 0x13b420f81910a5a 0x27120a3c2910fae 0x1f7c3ee84cb1806)))) (q (q (q (w 0x13b420f80210a5a 0x51c44c8a1d121a 0x104e4a489a91326 0x104a223cc030ea5) (w 0x51c44c80f70a9e 0x26d44c989a91292 0x26141c48a1b137a 0x17e43f1438991e2)) (q (w 0xbb2209c9bd0d1a 0x2f54415878b131e 0x104c29684eb09ce 0x107c4d489490322) (w 0x104e4de868d0522 0x22622a7c1970bc5 0x26144de854f0826 0x1abc375441391e2))) (q (q (w 0x104e4da84130a9f 0xc3c44c80f707d1 0x104c486854f137a 0x3e8c39043e98712) (w 0xa3c21083a08827 0x3dc20943a18326 0x274c3438ce68a9f 0x21e4467854e8b47)) (q (w 0x264c27681c30742 0x42c16082f3176a 0x504239454f91e2 0x10840338ce306ae) (w 0x32c40c6819910f2 0x178e27688f10206 0x1e2c5028cbb0b45 0x1f741ad837d0b47)))))) (q (q (q (q (q (w 0x14b46718acd0fd2 0x168c3ee45f989da 0x32ec58745a38fd2 0x99467f82ec8cef) (w 0xed433b878113ba 0x105c2d1877b0eba 0x7140df85f90822 0x264c478819109da)) (q (w 0x154a359c9491352 0x32dc296877b0502 0x2b6c3f2821f1dae 0x1e043c28789140a) (w 0x1d7433b45538322 0x104420b85a30ef6 0xc4c0c884ed0bf2 0x26a44a486b30aa6))) (q (q (w 0x154e27688f11326 0xbb64de832705d9 0x1d6c3778d1b1b5d 0xc4c33b86fd060e) (w 0x168e0c884ed1976 0x9943f28d1b17f1 0x249c2d187810f12 0x154c032806305ce)) (q (w 0x23c44d489490ada 0x22640c889bd09da 0x24344de810b0bc6 0x185436989bd0a9e) (w 0x9964c2838907d2 0x199436e8593163d 0x21021c4c10b04ca 0xc3c44e83e981ee)))) (q (q (q (w 0xbbc2518a1b1222 0x128c1f4454f84ca 0x4240838ae087d3 0xc9c5e98217079e) (w 0xa446a388850fae 0x85e27681c31766 0x13b40e18bb3028e 0x51c44143cf9a8e)) (q (w 0x351c1e789070aa7 0xf3c7668902879f 0xf3c581890a879f 0x644265852c879f) (w 0x23bc44088db083e 0xe241f482eb079e 0xbbc2a784ed04ca 0xc3c48043cf84ca))) (q (q (w 0xf3c1f4888f05de 0xbbc41343cf84ca 0x236a1f4c2650216 0x24fa265c8f5064e) (w 0x195c32f86ab07ba 0x40c33d8c5d08e6 0x2abc49084468a9f 0x2d0444f8327103e)) (q (w 0xbac09985e7153a 0x107c276856d0cf2 0x179c1938a9c888f 0x19e41758133123a) (w 0x13b432d841f088e 0xe8468a8876888f 0x111c4c8890b0386 0x38fc32b854f0042))))) (q (q (q (q (w 0x303a223c4ed0946 0x38fc32b84471a2a 0x2f9474144478946 0x1e644108afd0746) (w 0x36d22d1c41f0e9a 0x244414885a313aa 0xd5c2238b51169a 0x38fc23986570cb6)) (q (w 0x199434d80f70a9e 0x2442223c4a30da2 0x85a2a7c89d061e 0x70c5d9814705d6) (w 0x2c0c76684ed1a8e 0x241c2a9890a828f 0x111c2a781471206 0x132a0a3cd470da2))) (q (q (w 0x3f240fd421785d6 0x220407b8e3f0cae 0x42c0a388d9061e 0xe241f482ef0946) (w 0x42a0a3c265079e 0x51a132c147187e 0x400c6de42d585aa 0x63c43c8223118e)) (q (w 0x233c0c682bb1132 0x284c32d865101fa 0x2ec4463418f8942 0x284c32d8651005e) (w 0x13945a9853a8577 0x41408b89ef1a3e 0x1e040cf82bb028a 0x112c493818f0686)))) (q (q (q (w 0xbb423986510cb6 0x42c07e8a1305ce 0x1b544de85a7119e 0xb5437089b50522) (w 0x51c250826511e2 0x147416a86d50226 0x3462085c10b028e 0x107c694411386be)) (q (w 0x164c69e4147934a 0x330c3248a7e831f 0x248215dc1c306be 0x308a16ac9a905d6) (w 0xc5c48743898c02 0x3c6a1e7c2ef1106 0x133407143e983d2 0x351c37b87a71f02))) (q (q (w 0x261c37189b681c7 0x14246ea853a888f 0x153e41b83ce899b 0x160c2c0805d0415) (w 0x193432983028aa7 0x7041b08a768bc7 0x19de36a88d08bf3 0x23fa19dc2790675)) (q (w 0x329a359c8fd0042 0xd7c653470993aa 0x5ac018808e8e27 0x19cc734403182da) (w 0x33840108dc48e8b 0x1cc633587308e9f 0x1d4e1fc8015072d 0x36c23b1c5011bdd))))))) (q (q (q (q (q (q (w 0x193456b47cf89f6 0x1af2413c6a50fff 0x3a5a45cc4ef0bde 0x2692463c3150612) (w 0x1a3437548d1986e 0x160249fc6ad0d56 0x263e332854b0b1e 0x275440182130aad)) (q (w 0x17a437a885910b6 0x84e2dd85471e4e 0x1bd66f6805d1db5 0x8641e4824714cd) (w 0xed2123c2910c4a 0xd4c24443c9898a 0x1b8c70049c586a2 0x4bc68e848e93a7))) (q (q (w 0x28f462b8bfb0cae 0xc3c00d81a51ffa 0x1fac36f84990cce 0x8448b401b8622) (w 0x108c14949ef9232 0xfd440985ce8527 0x284e2c785668b9f 0x1e9a512cac71b3d)) (q (w 0xfc423d884b088a 0x27943ee85c113ba 0xfc620f86830b62 0x2e92222cd871d05) (w 0x30d423f49e58702 0x26fa521c9dd172e 0x19144d94a5b9146 0x163c1bb4a7d8576)))) (q (q (q (w 0x5c441783df1762 0x3dc0158473028a 0x113432d8651115e 0x2b7e2cc8d3695af) (w 0x46c75985790915 0x4c24e815f0a2e 0x2b8618888d28af3 0x5c177882f0af2)) (q (w 0x20ba2bcc013001a 0x4c585c2ef0622 0x20325a6c017001a 0x3400b8b5385d6) (w 0xbc44504b718026 0x16f41f4830a96f3 0x156c38f80d90c7e 0x29c44ea817315e2))) (q (q (w 0x3904459835f0b46 0x3ecc18288bb10fe 0x6c461830d061e 0x15340e18a631dde) (w 0x199c46288ad0372 0xbbc41782ab064e 0x1dfc465829116e2 0x5c009800d05e2)) (q (w 0x6d420a8bbc8037 0x12bc5a0430b846e 0xc2c40c85e91dc6 0x4c0068017083e) (w 0xc2e46588d7064e 0x209410e87f70aed 0x3b8c3ba86f1100a 0x381440c85e903de))))) (q (q (q (q (w 0x22fc18588bb0dbe 0x127446582910036 0xbbc41788d7064e 0x34178877f16e2) (w 0x1f6a00dc0170026 0x2b42cc88191fae 0xbc43bf801b1d42 0x2d3446982ef105e)) (q (w 0x15e446b8b71064e 0x4c0068017093a 0x3b8c6818c908037 0x20bc0108ae08617) (w 0x105600b800d0026 0x10543f3826515c1 0x153400d88b705e2 0x3400982ef105e))) (q (q (w 0x2b8220ac8cf002e 0x22fc2cc85650ba2 0x20bc0dc81b3082a 0x3400988cf05de) (w 0xbc446741b3802e 0x201443082c6882b 0x7bc77187750ef2 0x2dc419384150efe)) (q (w 0x4c177882f0bd2 0x6cc4658017001a 0x13945e84415919e 0xc444698eb30ab7) (w 0x21241c085770bce 0x3b8c3ba8777100a 0x10543f6801b116e 0x7bc46782ef105e)))) (q (q (q (w 0x15e6009800d002e 0x1b1e33186d10d8d 0x7043ad8d1b07a5 0x22b43a582190632) (w 0xc940f782ab118a 0x1b2a18cc3810642 0x2a3c2bb85e70ab6 0x12422adc38113ba)) (q (w 0x1944968beb09aa 0x107c4e0870b09ce 0x17ac31f86451176 0x378c2bb85750db2) (w 0x27844ee8a8f0ab6 0x1b1c46983810632 0x15e418f83250642 0x22b411b81ef0522))) (q (q (w 0x15b40d988cb118a 0x10543f6801b116e 0x5c46782ef105e 0x233c5bc8013001a) (w 0x3400988cf16a6 0x4c2cb4319802e 0x3fea20ac1b9036a 0x9942c78bbd02be)) (q (w 0x234c01087e70946 0x230c33284150622 0xbbc41781b30632 0x6d4467801b116e) (w 0x3400b82370372 0x17443ea40138026 0x6ce21788aa8037 0x1cc20dac0630bf5)))))) (q (q (q (q (q (w 0x10bc29d41b98a06 0xfac1bf83a2846f 0xfae2ed85688633 0x336435585db189d) (w 0x36406f8006882b 0x102c74340078556 0x156e0c4866b080a 0x3d222bbc4431ce9)) (q (w 0xfe41cb457981b2 0x1c2e8138e828b2f 0x107c26881131e05 0x1fde69185268e63) (w 0x21fe1ac85c1139d 0x22b63b28b370ed1 0x2ef42c18e0905fd 0x2eea459c6650b1e))) (q (q (w 0x46c54648b7825a 0x12744a548bb8936 0x4c1a98351091e 0x230c333894a9187) (w 0x124a461c475154a 0x136c43f48c58a2e 0x160413a861290ff 0x125423742758b0e)) (q (w 0x234e26885269197 0x93a46bc08502cd 0x4240838fe30f3a 0x2c2c3f5479d887e) (w 0xf044618ce10042 0x24b600983b9077a 0x11aa4e7c3110fd5 0x4c1a9834f093e)))) (q (q (q (w 0x273a546c92d0fce 0x199413a858f0216 0x18543f681f91032 0xbbc417835106aa) (w 0x3384178892d0fce 0xef45468ebd1186 0x206600983c10772 0x1b1c11c82eb057d)) (q (w 0x3bac330858f0666 0x2c2c3f5810b0d1a 0x1f9c17888190cc6 0xd5430a82ef125a) (w 0x230c6708353069e 0x4c1e083b9077a 0x1b1e25084728667 0x205a199c3331295))) (q (q (w 0x382a3f3c509033e 0x1a4c567481789f6 0x11745718ef09033 0x1b546d8492d887e) (w 0x3ccc7bc875e939f 0x190431f903e951b 0x9965308264954b 0x298666e85510685)) (q (w 0x3532552caa50d41 0x16240e582151e42 0x1a74341881d0e7e 0x8bc1fa86fb14ce) (w 0x1617b8001000a 0x72e51989d51461 0x3a0a117c38d0711 0x151c58c45898522))))) (q (q (q (q (w 0x1c9c4de469d83de 0x207601d893a8e4f 0xffe05e83ff0165 0x37aa49dc2910431) (w 0x28c6187889d01ee 0x1c2a567c30f1139 0x9445184ae18522 0xf4a518c2c103c6)) (q (w 0x28c2571c1ef0702 0x20764de84a3103a 0x207640e82f11379 0x28c627584111715) (w 0x232a578c4491195 0x232e224803b006e 0x1c9e4b3881d0e4d 0x122240ec2310c25))) (q (q (w 0x2c2e3378581080e 0x101e20184070915 0x2c661d18cc90a4d 0x330a59bcefd1a3d) (w 0x3340b34b4d8a8e 0x11340784b538192 0x2dc60cb885481e3 0x2d325bcc0971a65)) (q (w 0x13ec6854b4d8386 0x109c3718538970f 0x284e2a58a129717 0x22725cbc50f16e5) (w 0x38fc44e4ba581ee 0x1b746364bb3861e 0xdc47d84bd18b32 0x1b1e07b86c697ab)))) (q (q (q (w 0x2af455d82691ef9 0xc6c4c74be1812e 0x78a18dc54b1d76 0x1b6c652498f939a) (w 0x32ec682875e939b 0x28464228a1097cb 0x6c25f4c115091d 0x1e8c36381710446)) (q (w 0xc5c457886714aa 0x115c42e88251086 0xbac47b41b19206 0x6c43418a470447) (w 0x6c6272850b1222 0x21aa3d1c36b08e5 0x67c25186df1066 0x150c21689f29067))) (q (q (w 0x21ae0cf84a50a7a 0x14f24f9c5e71bc9 0x2fae252819f0a16 0x2a84133818d183d) (w 0xa445f58911064e 0x23dc17888d903de 0x1294702890505d6 0x1aca550c5991216)) (q (w 0x2a845f5c90f1066 0x138c2cb848a97f3 0x138e25285011c1e 0x30064878e2d1ed1) (w 0x14e409883f90915 0x2422098c501147a 0x6a4488886700ce 0x101c27181b9031a)))))))) (q (q (q (q (q (q (q (w 0x242c1488905094a 0x2fe43e78c010236 0x23642cc8aa1121e 0x381417588f705e2) (w 0x357c43041b9894a 0xa44773826717b2 0x241c47c886b1216 0x241417888d903de)) (q (w 0x19fc33388ff1c0a 0x23dc7048911064e 0x2fac0dc84a505d6 0x12940dc867f0cce) (w 0x7bc7618ab48373 0x216c4018a270bd2 0xc9c77388610ef2 0x1b6448886df121e))) (q (q (w 0x138e0dc86e31216 0x242638687370329 0x1e2271c4e3155d 0x230c07381451a6a) (w 0x2f6604581709543 0x2e1c7b48aa101e6 0x347c1c6811b034a 0x152c178866517fe)) (q (w 0x24141e7858f05d6 0x6e436f84a509c6 0x179411885529543 0x32e45be85650806) (w 0x152c59b805b15b2 0x2d4a5eccbd90016 0x3344c785650f56 0x4bc02d8bd9105e)))) (q (q (q (w 0xbc433286e3166e 0x6942c782eb0a96 0x1b7c2718905079e 0x2df2066caa10372) (w 0x1c465d88d1f0e22 0x1c440a280f706e9 0xbc433286e315b2 0x6942c782eb0a96)) (q (w 0x12942718905079e 0x33455081b90dbe 0x17411888b28e23 0x163c1ee8b7d1c4e) (w 0x3642459c3b70a96 0xedc13a88b31c42 0x6e436c86e30e22 0x163c25282f10cca))) (q (q (w 0x2a8427189050a96 0x3cc75b81448e23 0xf3c0d280cd0e22 0x138c482858f0a96) (w 0x33625281b90dbe 0x2a0455584ab048d 0x278c378882510c2 0xb7c3b887750ef2)) (q (w 0x17c418485bb0d06 0xc9c1488a9f0bde 0x12b41e684e08373 0x1ebc2aa8a810886) (w 0xb6c3b889d513c6 0xfa42c182b30a8a 0xac08281b903ce 0xc2418a85e70bde))))) (q (q (q (q (w 0x69454f86830b76 0xc9c148890f02b6 0x242c46c86df079e 0xbc424088f71222) (w 0x23e41758e0913a6 0x240c252851d120e 0x6e6332801d019a 0x21aa123cac7074d)) (q (w 0x12b648584ab8dc6 0x347a270c0f30289 0x129470444e396fa 0x21ae6ce8b748e23) (w 0xc9c43584ab10ad 0x3344818a27155e 0x244434181b9120a 0x2f9c35941b98e22))) (q (q (w 0x1b7c33f86510cce 0x6e625281b9121e 0x12ae47f810b0d65 0x19d4388c6571ac1) (w 0xbc425586a90372 0x19d648780cd0dbe 0x10da459c3f91175 0x28f414c81710116)) (q (w 0x6e425286790a86 0x22e07981a50c2a 0x22c44183170ce9 0x155432289808117) (w 0x1a0c540884d0f8e 0x22e04584ac8373 0x23f233ac50b1221 0x1b1c03388ff096a)))) (q (q (q (w 0x3da41bb886709f6 0x28f4207842d0866 0xbc437188d90a86 0x22c0668903094a) (w 0x28145594377834a 0xddc4858a81108e 0x240c33a8683115e 0x6c21bbcaaf019a)) (q (w 0xc5482c41b1819a 0x10ce54f85ef0612 0x12d61488aa7064e 0x10ce19382910865) (w 0x23f42dd86830969 0x19d41bb8aaf0362 0x241c066890309ca 0x6c62568a4511f2))) (q (q (w 0xdde0d88833121d 0x243c1bb85050d65 0x12946d881b18362 0x47c08a882e86ef) (w 0xdec4cd8904895b 0x2294256848b1a62 0x289c4f38aae895b 0x215c2da8a10896b)) (q (w 0x243c25688ff120a 0x6c4371890b0dbe 0x129406689030116 0x12b61bb86d91222) (w 0x23f452a8ad708d9 0x14ec2078bfd0866 0x12b42dd890711f2 0x17c42a781a502b6)))))) (q (q (q (q (q (w 0x6c45578327153e 0x240c36f890f094a 0x24445138291019a 0xddc371890b0db2) (w 0xf6a045c08b07b6 0x4ca066c4a317ce 0x196c2248b371d1e 0x22c48082eb019a)) (q (w 0xf6c00482f10cca 0x6c627683f0819b 0x220c14cc1a30531 0x241c47c81b109b2) (w 0x36843cb41b1803a 0xb8c2c5837b0746 0x6c448886091b0a 0x3da42dd8bcd10ce))) (q (q (w 0x23fc1ab836d121e 0x195c21e865b0896 0x11b468484730956 0x164c481890b083e) (w 0x23641ed80cd0b1e 0x22c480866505e2 0x21aa066c4a3020a 0x17a425a83271c76)) (q (w 0x6c65578a2703de 0x243a171c4a31c09 0xa446be43779bd2 0xfc617888d887b7) (w 0x79c1bd8a8705c9 0x21aa172c5730ae2 0x20243bc81ef18ca 0x7bc133443396ea)))) (q (q (q (w 0x128c5e844ab864e 0xddc48881f91216 0x243c23a86b30216 0x242c1488eb4895b) (w 0x179c36e8aaf064e 0x12b44828d9505c6 0x244427688d90216 0x243c23a86b306ee)) (q (w 0x3e3c53342e385e2 0x28144f48cd30c82 0xa1c3ef87dd1466 0x31146be852f051a) (w 0x107c2f4859d09de 0x4ac09289c4895b 0x46c47f44b59a62 0x1b7464c467585c6))) (q (q (w 0x1acc0d8890a8d67 0x143c7b48b731206 0x3ac4178393120a 0x37c4684846b17ce) (w 0x112433a87ad091e 0x243c24e83771222 0x19d617188ff0cce 0x162648588570b11)) (q (w 0x240c19389d11659 0x20942c48bd1155e 0x1f743f18a33140a 0xbc446c85290fbe) (w 0x12740c883771222 0x134c17188ff121e 0x1ace441867511fa 0xc9c0f789711659))))) (q (q (q (q (w 0x243c5e88aaf1206 0x220c33a88fd09a6 0x10f417888d9120a 0x122c1bd8667091a) (w 0x13941bb89110236 0xb8c47f849d0d66 0x215c20f83da8d67 0xbc446c86b31216)) (q (w 0x134c0c883771222 0xf6e441867511fa 0x16f40dac1b51265 0x240c59a902119fa) (w 0x179c2f78ac71b2a 0x14bc6be8b470fc2 0x2b4485841f0522 0x19d447e84d307b6))) (q (q (w 0x241c441849d0322 0x23fc1bb8911121e 0xf6e17888d905c6 0x241c59a81b51659) (w 0x23f20dac90319fa 0x16f40da86759c82 0x28cc5638d951206 0x1f7c3f085e70bde)) (q (w 0x24442978d7d168e 0xf6c17188ff06ee 0x242c20f82f111b2 0x1fd42de81b48d67) (w 0x107c58c87df1466 0x2e120dacb351206 0x1f8c5968527087a 0x6d43cc8b5d1466)))) (q (q (q (w 0x179c2f78d951206 0x23fc33383771222 0x107c17888d905c6 0x139401584b4836b) (w 0x2d0441487e50a4e 0x390408d88fd036a 0x2294359818d093a 0xf6c17188ff0cce)) (q (w 0x23644858291083e 0x14841a141b585e2 0xbac47b83270d7a 0x20ac40f878b140a) (w 0x107c1bb89111682 0x1ace17888d90522 0x2d2c49980630715 0x291c55747c7883e))) (q (q (w 0x20a479089230d12 0x1f1c3cb8b21140a 0x133c59a87570f22 0x148472088fd0986) (w 0xb8c47f890711f2 0x23641bb891107b6 0x20ce481841f05e2 0x1f8c29686b50685)) (q (w 0x1ad63d08b5d0f16 0x2cd43ab87910f8d 0x241c47c84c3099e 0x20cc35a86751206) (w 0x179c2f885ef1b2a 0xddc48881b50d66 0x15b41ed82e311fe 0x23644858291083e))))))) (q (q (q (q (q (q (w 0x127405641b585e2 0x243c17188ff036a 0x1de44018aec836b 0xdec7c98aae8ceb) (w 0xb8c47f811b0916 0xbc446c81b5120a 0xb8c24e88fe8d67 0x1acc27284aa8d6b)) (q (w 0x162440f8a8f155e 0x1ad45e8890b10ae 0x241448782f111b2 0x16261bb8911036a) (w 0x240c48281b11221 0x16240da83771216 0x327c5ca8c888363 0x1f8c76b8c490e26))) (q (q (w 0x1d5451989d5151e 0x1e843cc879716ba 0x39444d946b38a8e 0x1fca3abca3313aa) (w 0x17ec533855505f2 0x71420b88bd070a 0x2a6412083ad0752 0x7bc2a38ab90d66)) (q (w 0x39b478580048483 0x278c3d78805104a 0x2ad43b8877513aa 0x2a0a002c5470566) (w 0x1438080e11492 0xdec1cf8d21087a 0xc9c622890711f2 0x2c847858da6800b)))) (q (q (q (w 0x15d4400880713aa 0x9040328063000a 0x151c48388f9188a 0x10cc2f985f503de) (w 0x133c2fd4005864e 0x2da2120c9b308ca 0xe7c55a8b190a42 0x1de45028b5d0fbe)) (q (w 0x1ecc3dc8a3312e2 0x51406a82410f7a 0x7bc030806500c6 0x63419384330be6) (w 0x3da42eb88268483 0xbe661d848b0a2a 0x90417c837b0f3d 0x23f459a80050236))) (q (q (w 0x241c5578e4103de 0xddc48883db02b6 0x240c2a382f111b2 0x18540da89050b12) (w 0x199c0d886b50dba 0x1648782e311fe 0x140d8c08b1201 0x6d6282853c800b)) (q (w 0x240c3ee8a051b75 0x1a0c26887310a4e 0x3b42120c41f000a 0x2fd409942e39a36) (w 0x34418042f98cc6 0xac615883e88603 0x1ae4430867510b5 0x90612088fc86ef))))) (q (q (q (q (w 0x16042c1805d162d 0x33e06880ce80bb 0x34a068c14f02cd 0x12e433040d3857a) (w 0x32e06480cb091a 0x152c337844908da 0x8be337822e873f 0xe5a1edc5d31f2d)) (q (w 0x124a25ccd511cb6 0x35c22bac12d0ce6 0x1bd45be45898ce6 0x46c68546759bda) (w 0x1ad64f589da8d67 0x1ad2398c08b1219 0x236235ac3fd07f2 0x12743594791844e))) (q (q (w 0x112424446b38cce 0x3cda3cfc667092a 0x1f1e2f48a8f140a 0x352a413c4e50451) (w 0x14547b448339936 0xdec2b8486b8a1e 0x15c621e86450912 0x323a33bc5030ced)) (q (w 0x181428988bd8cd6 0x263e1ac8b6a8c0b 0x30ca117c58d045d 0x1141c5499b80d6) (w 0x22da4e2c3a3075a 0x104429348b78332 0x17ec22e49d189de 0x276e7f1845c93a7)))) (q (q (q (w 0x30924f3c3931bb1 0x3ec79c49e981f6 0x20bc0758d089423 0x199c4f4848f00a6) (w 0x46c24b8449121a 0x1c26384882093d3 0x29b2543c0f71515 0x115c545c88314aa)) (q (w 0x2a640ad88ae9533 0x27a408d890d000a 0x3241a849e9892e 0x3263cf8e130f5a) (w 0x22ba3cfc12b13cd 0x14c6194a998332 0x7f414f81829543 0x66409580971476))) (q (q (w 0x2ace3498d2c954f 0x34224fdc6d313f5 0x112424a8be70192 0x2b5e1938dfa8193) (w 0x24217dc2fb15a9 0x24605b80bb0346 0x1c262f487090c39 0x2b5601a83df06e9)) (q (w 0x1efa576c2f111e5 0x1efe10e861d03ce 0x389473a80c10595 0xc9c15587750ed2) (w 0xdec79e8cc6962f 0x4b4246848b0cbe 0x1bec40585c89633 0x2df42008d0e8b93)))))) (q (q (q (q (q (w 0x2d4e0ee82ce9697 0x3dba3f7c3330fdd 0x2c125b4c6710726 0xdbc1f54b05889e) (w 0x8221f5c1e1001e 0x206400a42098ce2 0x8447148198c12 0x2dcc2b14b6b91c2)) (q (w 0x258c010897496eb 0x2dd470f8a12970b 0x2dd62c7854b16e6 0xf861f083df1b21) (w 0x132622084c90d09 0xc6a342c6e31c09 0x19247db431b8b1e 0xb6c13082dc972b))) (q (q (w 0xb761b183a284c3 0x61a57ccaf905bd 0x15b418d4bd1829e 0x273e27e89ce8637) (w 0x1572359c50f0d65 0x16341c4455d8dbe 0x205e22788168713 0x1ad25ecc45117d1)) (q (w 0x128454345138a26 0x156e28c855a8d6b 0x2f522e7c5a90b9d 0xe3458541018202) (w 0x4c624d8130950f 0x172225ac66f0969 0x4c1cd45c98b52 0x2c2e0cc8bba8737)))) (q (q (q (w 0x28c220ac68d0829 0xd7c0e54a3186fa 0xd261a4884a8397 0x17e2152cdf10549) (w 0x19cc17245f981be 0x1e6a3800685cb 0x5c2149c2110525 0x1eac0b8484b8066)) (q (w 0x160c13485528f57 0x1a4c6464bbb8c6e 0x9a42c14bd58db6 0x2c6e33486551636) (w 0x1fba5f4c4270819 0x1f4c3d74beb801e 0x1d1440647af9ee2 0x25623a2c35106a6))) (q (q (w 0x40223e9c96b0042 0x105c7954bf58dc6 0x2ffe1888e6697f3 0x2eea600c32706ed) (w 0x19bc0f081d70086 0x16347cb87d50a96 0x75e2cc8e168087 0x14ea5ddc3111329)) (q (w 0x294a601c4290a02 0x267c24f86df0aba 0x395c4b6802112b6 0x256c4cf849f0dbe) (w 0x6d260bc96d0042 0x307e24c86df0336 0x19341db8e451441 0x141460b4a218cae))))) (q (q (q (q (w 0x14ec4598fa69847 0x309660b819b1876 0x309428084fb1f4d 0x391435544fb982e) (w 0x22ac76988bb0b2e 0x13ec611819b182e 0x13ec24d8c1689f7 0x305e0cb82c289f7)) (q (w 0xbbc0024c238a22 0xbbc41b890e984b 0x140c36c853c986b 0x20da61bc19f0932) (w 0x26b41134c39834a 0x123c41d8860844f 0x1924320843d1c06 0x302c7d9483b864e))) (q (q (w 0x313e4d689e1187f 0x9d4223837b173d 0x163c702854b0d0a 0x1d2c3cb8edd132a) (w 0x1474033828f189e 0x129428589bf15da 0x2e7e3328c250a12 0x6541168bf5136d)) (q (w 0x14744d68781061e 0x270c23c4bf590f6 0x2e7c5fa89dd140a 0x142c4df83271342) (w 0x3e941e2819f094a 0x1c0437e84ff0a12 0x1ce42728e95020e 0xaac2fc894d1a36)))) (q (q (q (w 0x1ce6576843f184a 0x7bc1c088151381 0x1ce41f349c1887e 0x13945768c251382) (w 0xf9e28589bf064e 0x20dc07b87510d8d 0xf9c4b282ef121e 0x67c27f85091f4a)) (q (w 0x265418589a087cf 0xfe41fe85650b02 0x1b8c33c8fa50f56 0xf5c328865b0896) (w 0x11b4425853b0a7a 0x30d40d280f70d8e 0x2bb410882ef121e 0x16064b2832707ce))) (q (q (w 0x35439ccbb11cc5 0x152c2c78ef31a3e 0x13c4279837b0cca 0x117c4e5847d1342) (w 0xb44108894d135a 0x347a3d5c89b087e 0x33c5d88a57162a 0x33e332854b0b1e)) (q (w 0x13c45ae8fe30751 0x3b8c4e08b7f0eea 0x18406789a10702 0x35406e81451136) (w 0xb4423a8211135a 0xaac25e84570d5e 0x41c082843f121e 0x25c42788fe4819f))))))))) (q (q (q (q (q (q (q (q (w 0x7bc1c089c116fe 0xf6472a484b887e 0x118c1ab8d9115b2 0x1a2c2a586850b1e) (w 0x41c067884b1342 0xaac25e894d135a 0x67c576843f121e 0xc3c3d540cf932a)) (q (w 0x1dc43bb8a331092 0x14744ca80cf1c4a 0x243c19383e715da 0x32ac2e640cf85de) (w 0x1bc418688350b6e 0x1dc43ba89d50396 0xd7c0e1894d135a 0x6ac37e8813187e))) (q (q (w 0x70c1af8a7701b2 0xaac25e85f9019e 0x26b421f82ef121e 0x12942c08aed129a) (w 0x309461c853c819f 0x26fc36c83e7094a 0x25dc1758929019e 0x67c25281b487cf)) (q (w 0x1a1617589288b03 0xe9a2c0c58107cd 0x26543668edd1646 0x19e443d856300ce) (w 0x196c769842f07ae 0x1acc453837b1f4a 0xa44252811b1176 0x103c576851d088e)))) (q (q (q (w 0x22cc2c085370a66 0x25da1f3cc2507ce 0x22ac2a740cf819e 0x33c1f384a50a0a) (w 0x1a142c086d9137e 0x3dc68480ce87cf 0x2594175854f1252 0x160436c89bf07ce)) (q (w 0xf9e2f48432819f 0x111e27884f31fc5 0x26ea299cdd314ed 0x16c55e4537819e) (w 0x100c13d827916fa 0x2481e454f85fe 0x152c13a8d1f076e 0x153c5d38bb68b03))) (q (q (w 0x36542a5858106f6 0xb4422b84750b1e 0x261c35789bb0cca 0x40cc52445818a6e) (w 0x107c53b81ab19e6 0x10fc4a689ad0d9a 0x265429b898709da 0x18542c089950386)) (q (w 0x261c2768e951342 0xaac479843f0a6e 0x254c68f4581921e 0xb4422b8b0906f6) (w 0x152c4dd858f0cca 0x6ac535861a8d17 0x1f14519882508c6 0x3e94254868b0f82))))) (q (q (q (q (w 0x179c1ab85b907ba 0x36542a58a130aca 0x70c4ca81cf0b1e 0x26ec4a689ad0376) (w 0x23cc155843f1d2a 0x187a345c537130e 0x8641f4841f0496 0x391c2f382f70516)) (q (w 0x26b44ca87a91b2a 0x1bdc2db89a1129a 0xb2c0d580df01b2 0x1f143aa870f104a) (w 0x25344d687c90f82 0xaac21f8e951376 0x1a2c29b898711e6 0x16da145c9a1137e))) (q (q (w 0x3eca17bc94d135a 0x37c37e861f94c6 0x29da3bbc94d135a 0xaac2a687770d9a) (w 0x29243b98b408eef 0x17e420f837d19fe 0x1ddc4ca8d950bce 0xa2c58489cb0dde)) (q (w 0x25344d68e950d16 0x23cc29b8987087e 0x26fc4dd89a10556 0x54456a81668517) (w 0xf140cb8fa515b2 0x6ac06e83b51136 0x25344d682cb01aa 0xb8c23e468b88ae)))) (q (q (q (w 0x27743dd8b6d131e 0x10fc3b2876b13c2 0xdd400484e285c7 0x284c2b2877387ba) (w 0x17e4171868b0376 0x73c2c7854b097a 0x115c23a894d135a 0xaac16888f3087e)) (q (w 0x139c27589bb0cca 0x2cb2171c537130e 0x278411581ab1492 0xbdc3a6874b1466) (w 0x26b40b980df01b2 0x13ac155843f129a 0xb8c4ca8537130e 0x18544d089bf0516))) (q (q (w 0x2c0453e42f791e6 0x1eec64384bd965a 0x70c17b876b14e2 0xa2c27582e3132a) (w 0x26b44d08581137e 0x14dc4c3843f129a 0xa2e30a890f11e6 0x3c1c171c98f1da1)) (q (w 0x10fc3a6874b1466 0x17e408386f71276 0x7bc4a689ad15c6 0xaac1458ae511e6) (w 0x10fc29b8987121e 0x25c417189c085ef 0x41c68d86fd0aa2 0x25344d68ae30702)))))) (q (q (q (q (q (w 0xaac57288f303de 0x6f421f8537130e 0xbdc0dec8f30382 0x243a0e0c90f0516) (w 0x37c50a41bd837a 0x29c437882cb0432 0x25344d687710eea 0xaac57288f303de)) (q (w 0xa2e0de843f121e 0x1bf44d6830d0aa1 0x3c1a171c94d01be 0x1d941b08359204a) (w 0x3b8c1718a770596 0x7bc4a689ad0516 0x243c1558ae511e6 0x6f421f8537130e))) (q (q (w 0x6f40838ae2837b 0x6f648782ab11e6 0x13b41bd8e07137d 0x378c377847d03ce) (w 0xb2c3b289e113ba 0x261c21f810701b2 0x26ec2c982ab0a6e 0x13942768a5a8517)) (q (w 0xbde4dd8537130e 0x11842618e991611 0x1d943b589dd0f76 0x10fc4d68a770596) (w 0xbdc1558537130e 0x322c2c0c9a10516 0x25344d681ed03d2 0x17e648789a10516)))) (q (q (q (w 0x1dd43788a070431 0x37c17186fd05b2 0x1604155894d135a 0x10fc74a828b0bf2) (w 0x6f44d082f70556 0x23cc48781c1136e 0x284c30087728517 0x26546ca854b0faa)) (q (w 0x164c14581bb0386 0x26dc0de89a10cca 0x115c23a890f0382 0x23cc4dd8537130e) (w 0x6f64dd82ef05a2 0x26ea0e0c28f1571 0x17fc17c428b85de 0x6f434242e38dae))) (q (q (w 0x151473641bd9376 0x1ee451987f90b46 0x6f217bc35f0386 0x1ac3f541bd844e) (w 0x4543f5422780e2 0x112c6e142f9823e 0x14de29b89868b03 0x11f47d2837b1bbd)) (q (w 0x19a421e865b0896 0x17e628c8be08b47 0x118422084431fc5 0x1144604468b88ca) (w 0x263a3b5c49b022a 0xf442fd47738886 0x1dde1af84651366 0x39d2014c07d0051))))) (q (q (q (q (w 0x110c1da8e110e5a 0x18d203ec6490882 0x27a447e47a99fde 0x1f06002890c8f57) (w 0xd5c54580611265 0x295406684a308e6 0x107c3128823158e 0xa443e085bb09b2)) (q (w 0x243448281b111fa 0x295425184728f93 0x18fc4ea855506ae 0x107c31284911042) (w 0x1cc448088af02b6 0x1f042dd88fd0f92 0x6c2248c90d0522 0x16ec31288210226))) (q (q (w 0x107c0d845558f82 0x243424882910aaa 0x22c5a289008363 0x12463e085bb121a) (w 0x2abc0f78f7318b1 0x1d544ea8a8f194e 0x12444158821103e 0x1f042dd8291121a)) (q (w 0x15ca0d8c1b10a8e 0x1eaa248c5ed03d6 0x136c4c0455589a2 0xdb423945738b8a) (w 0x1cc61508cf08b8b 0x22c48085550009 0x35466581448aab 0x46c247843d08c2)))) (q (q (q (w 0x2b5c4338a9917b2 0x218442c878b1466 0x24444f48aab11fa 0x1404589010a2e) (w 0xbc446c85550cce 0x3823d5c22309ca 0x7141d4844300c6 0x72c5638b2d1656)) (q (w 0xc5c3ef87e11466 0x22c4808b350a52 0x23642a680050aaa 0x1eac1bd84e505e2) (w 0x59a3e0c9e911fa 0x20bc0b3c14d01ce 0x2a844528eff00e2 0x219c4418431010e))) (q (q (w 0x1acc0c981911ed2 0x6c448587c1031a 0xbc446c808b1202 0x121e3d584870802) (w 0x202c061872f0291 0x1f42e587a508c2 0x1a844e883c519b6 0x1f944358309062a)) (q (w 0x217c3bc8a3313c6 0x23dc555886110b2 0x241c120831705d6 0x11d4045890111f2) (w 0x23f434184e50aaa 0x1428b891113d2 0x1e2c56b407d890e 0x40c4565414990c2))))))) (q (q (q (q (q (q (w 0x23241a9837b00e2 0x199c452848d0916 0x18404589010aaa 0x107c08d807d1cf6) (w 0x27aa120c08b1202 0x179c42b89110cf2 0x240420f85551afa 0x46c333848d0116)) (q (w 0xa440d889030b1e 0x1f417888d91216 0x38d446a8b9a890f 0x19e477f838f00ae) (w 0x644433888305d6 0x195c243818d0326 0x229408d848d0916 0x1f4333808b1202))) (q (q (w 0x6c4481858f0482 0x90648582f111b2 0x1ecc5478c59155d 0x122c21e837b165a) (w 0x27a447e811b091a 0x164c48189050a8e 0x155433382410b32 0x90603e82f111b2)) (q (w 0x105c2e3852317c9 0xe8c1848aa51556 0x28145ae88511222 0x1ee43dd8d3d0f16) (w 0x2cb448587bd0f66 0x241c4818b350362 0xbc446c855511f2 0x904002808b1202)))) (q (q (q (w 0x350c1ef80b4890f 0x241c78057002a 0x103c4338eff0346 0xea41d18d5b00c2) (w 0x2d741bd88d9114a 0xbc42aa845d0f72 0xf3c685808b1202 0x121c12080050d36)) (q (w 0x123421e848b06f6 0x27a447e807d0cce 0xb401b8a6c8aab 0x15541ab85671a86) (w 0xdec55783cf090e 0x1234245843d0cb6 0xbc433380050d36 0x27a447e824100fa))) (q (q (w 0xacc571407d8236 0x13ac2738fe30f3a 0x241442286c1125a 0x1426888f9120e) (w 0x22c480841f087e 0xe7439d847c8483 0x28cc4ee845d13fa 0x179c7418821103e)) (q (w 0x240c1208d95062e 0x19403181b10522 0x23fc268843f0446 0x14045890100fa) (w 0x1f447f89070f22 0x121e2cc8d3c879f 0x289c4828eed1206 0x24441e7890b031e))))) (q (q (q (q (w 0x14268822302ba 0x1f447f808b1202 0x19245168c588447 0x21141e7cae30c8e) (w 0x51408280cd120a 0xc5c4418a550346 0xfc40338867155e 0x14030822311fa)) (q (w 0x1ca2111c07d11fe 0x22c4808905108a 0x289c111807d11fe 0x2ec468f43f1955e) (w 0x2cfc49945559db2 0x208c3aa8ac7043e 0x36542f38e831056 0x24041f8858f0a96))) (q (q (w 0x240c14882230116 0x16ca1f8ca270362 0x52456e456789a2 0x16642ea86348293) (w 0x240c2f386071862 0x30547c984e504fe 0x1d545478f07043a 0x88c45287a10f2e)) (q (w 0x23fc42286d70cc6 0x63c48281ef00fa 0x32b22d9ca27155e 0x201c23781451092) (w 0x2cd464888fd14aa 0x34f40d185991206 0xea4210835710ce 0x241442285b30756)))) (q (q (q (w 0x23fc0458901031e 0x2abc513822300fa 0x171e44183f11216 0x24147e380cd0289) (w 0x40740a488fd14aa 0x24042e3891102ba 0x1f447f80050116 0x20ba066caaf144e)) (q (w 0x219c038806b1c9a 0x24040ae814911fa 0x1f447f80050116 0x171e09d8aaf144e) (w 0x2cd447e844d08dd 0x1c40358599105e 0x10841ab88671a7a 0x16cc42283ab0752))) (q (q (w 0x4ec2e38911031e 0x24041f8890b019a 0x88c03e88ff0116 0x2eaa03ec005062e) (w 0x2414422824103de 0x88e33e807c819b 0x23fc04580cd1201 0x1f425188fd093a)) (q (w 0xacc61687ae819b 0x399c27284eb09ce 0x3edc293802501c2 0x1f944c789fd08ba) (w 0x20a43bc8a3313ba 0x3a0c4158821103e 0x3342b68d950bce 0x23e420f8291062e)))))) (q (q (q (q (q (w 0x22c480800509a2 0x23fc25188fd087e 0x3362a6807d093a 0x1ea2120c1cf0ce9) (w 0x30c436285d50caa 0xcfc51b43f19b7e 0x11be21f84d11382 0x4240838a3313b5)) (q (w 0x179c7c98bcb1002 0x139427584e707e2 0x241442281ef08de 0x4d4066890b0482) (w 0x84448388a50282 0x128c47e84d1087e 0x240403e849d11fe 0x33611180050116))) (q (q (w 0x3eb4293840f1619 0x17fc17187df09ca 0x24144858a331146 0x240c77681b1165a) (w 0x134421f88a5019a 0x127447f84a311fa 0x14045890100fa 0x2abc03e867b0446)) (q (w 0x140ae8aae819b 0x128c47e808b1202 0x1603e849d11fe 0x1448880cd1489) (w 0x22e3ef8bf880fb 0x336208837d1599 0x1c1a045c8c10115 0x24420d8c41106fe)))) (q (q (q (w 0x1603e8663000a 0x1bb203ec0851719 0x3cc3ac42238d1a 0xdf60c98d568483) (w 0x135429383cb0d41 0xfc619286fa8797 0x24fa237c6490aed 0x1d427045778bc2)) (q (w 0x138608d84b505e6 0x24322d9c3bf1565 0x10144d74005800a 0x172e2838fec8b8f) (w 0x2d121e6c3cd1675 0x1bfc0e18b17104a 0x1756531896f1f66 0x1c3c16d80c102e5))) (q (q (w 0x248c4f688610ef2 0xc142db8e830bde 0xa4453183270556 0x39d451782d28183) (w 0x209406080010046 0x70c4988b170de2 0xa441558fb30dfe 0x1754531896f064e)) (q (w 0x152c2c68d888047 0x8ae5ca822a8183 0x408a169c4d312c9 0x17e43ed45b7822e) (w 0x5440a6823d1982 0x22fc5288189029e 0x21c04285b70332 0x247456e89968bab))))) (q (q (q (q (w 0x178645f83311f5a 0x17e627f85091981 0x181e28a850f1981 0x103231ac5b70305) (w 0x9e402f80af815e 0x540c4838f04e2 0x5ac3ed81510256 0x26403f819901de)) (q (w 0x9b233dc0870c0e 0x2c4206426d8852 0x2c64cb860f04fa 0x2ba13ec07f0b6d) (w 0xfe405d40af80a6 0x9e413580af00be 0x5413e818904e2 0x3bc0b587db02a2))) (q (q (w 0x26403f80870332 0x1fc13585d484f3 0x26403580bb0132 0x33041fd85f90cf6) (w 0x9e40438199090a 0x264c251846c84f3 0x1fc13c87db089a 0x9f60a7863484f3)) (q (w 0x1ac236844d0fb5 0x5fc4c984a3028a 0x5fc2db818082ff 0x9e411e814f04fa) (w 0x26c03f8085117e 0x21c0cc84851982 0xbac4c9417f81ee 0x53403587da84f3)))) (q (q (q (w 0x17e40cc81810baa 0x1fc2db80870c0e 0x12dc07380d284fb 0x5e4660823d0fb6) (w 0x22fc04d8099012e 0x1fc2db8087010a 0x24745ff89ca82f3 0x13940ad893904f2)) (q (w 0x1174012885b1582 0x178442c8a3308c2 0x1344042817904fa 0x25ec21f8021132a) (w 0x25ac0bf89590bf2 0xc0a012c0870c0e 0x8f43ed8697057a 0x26c04c80971982))) (q (q (w 0x1fc0438085117e 0x25ec65980b082f3 0x16448e896b04da 0x4a4095804f00b6) (w 0x8f40828cc10fb6 0x2f440c48151029a 0x66445f8179030e 0x256403f8087010a)) (q (w 0x17a027c02502fe 0x2bc05d83f90b6e 0x8f419d827104d6 0x16645f8fad0662) (w 0x16411c85b715e9 0x16645f8fad0662 0x16466081510c69 0x9403f80870332)))))))) (q (q (q (q (q (w 0x18d202cc085009e 0x66402c87db029a 0x130202cc02500fe 0x8f43ed845305fa) (w 0x26404b81771982 0x9402780590136 0x22fc042808700fe 0x299c7f38cda804b)) (q (w 0x13e4e486b907e6 0x166012819902cd 0x2be24e86eb0d59 0x2a72058c7ff0d55) (w 0xe4c4c585e9067e 0x2e6c13f80af0162 0x1454272809700d6 0x107c4cb86150256))) (q (q (w 0x14144bd80590fb6 0xd0c193891c815f 0x2e6c13f899305d6 0x185428a809700d6) (w 0x139429687e90f16 0x14144bd8997083e 0x25ac30383d9015e 0x1f6c18889950042)) (q (w 0x664012899b00b2 0xf8a057c0590fb6 0x2bc4c884310bae 0x844b5860706f2) (w 0x115c0128311132a 0x940cc899a815f 0x4a606a81708163 0x1344058840f146a)))) (q (q (q (w 0x25ac21f8021132a 0x2bc285851712f6 0x1643ed80250332 0x2f7c5d1405989ca) (w 0x2c615982b0815f 0x59e4bb81bd12c9 0x5e615588ad02e5 0x2bca0bfc5ff0635)) (q (w 0x9b62768d6b0c82 0x258213cc4ff15d1 0x1364445427d8042 0x128c4f742b189a2) (w 0x24a426887f6857b 0x385c48d8e290842 0x21a427286c30c26 0x4ec09780bd1a62))) (q (q (w 0xdd41db83d7026e 0x94c2a9856306ae 0xcc0f18231049a 0x199406a8039006e) (w 0x3814454858f0a96 0xdac2f24039922e 0x163c2a58a130aca 0xc44002413b83c6)) (q (w 0x29a4129c929049b 0xe4c59b89e685fb 0x2dcc0788b748607 0x2a1c406839f1f42) (w 0x163c17884490606 0x2e02078c6650a96 0x163c2a580f11196 0xcee188892881e3))))) (q (q (q (q (w 0x3e8444283e11bd5 0x1acc1878039080e 0x27bc55782c10236 0xbc42a5813308ae) (w 0xbf470286df1236 0x3dc39c40398b1e 0x6442a788851a3e 0x199420f889f031a)) (q (w 0x236c148854b0266 0x1b744928f4305e2 0x245c078891909da 0x381436f891b0072) (w 0x163c17e815f1256 0x2c12078c4a30073 0x8c471342fd857e 0x12744f743798c26))) (q (q (w 0x18ea01cc03901e2 0xe4129405d80ba 0x3c624e89188073 0x257a01cc2ef0071) (w 0x10d2129c58f0a96 0xbac01c43e387fa 0xb0e28882c28073 0xfce36f84990f9d)) (q (w 0x261a206c36f001d 0x3bc1994453819e 0x341411643339456 0xc440858928845b) (w 0x2bea25bc03905e2 0x2abc25b89191c82 0x3e842178542896f 0x1f42260c1a90ec6)))) (q (q (q (w 0x19c10f874d13aa 0x12741f984c110d2 0x2f243d044c18386 0x12c227fc0671ab6) (w 0x21a40d1814500c2 0x29f406a86bf09fe 0x46c260891b05ee 0x245c33286791672)) (q (w 0x70c24e82ef096e 0x249418889290522 0x247455782f111b6 0x1844a044c18072) (w 0x35435f81a30962 0x245c59c82f714fa 0x236c148891d0386 0x1b7c48d82ef0cca))) (q (w 0xc44494849d0902 0x12c217bc039155e 0xbdc4348b3900ce 0x130424086df1236) (w 0x70c18882911252 0xbc446d849d155e 0x245c01c891d124a 0x1cc919096e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,1474612),(3,767548819398283230912360652806),(7,119860593524869),(9,163),(10,119860593524871),(12,119860593524883),(13,1139543212379906212),(16,16979255381),(17,4340750126107317040627146213990441),(18,1026907036435193956),(20,4828476134962264234462901205556925385846882309),(21,972865490979569797),(24,7527046289180872360080),(25,98967322140813),(28,9187559539623733149750),(33,4888650045273899197649841059971253),(39,34894767858756870265132534910787480476180216758316),(44,564568061321507654595737460789),(46,5192905997880718362548362532225206),(52,279808000370424893023302664236),(62,72845455256526777952116878),(69,4612140935321771155488),(70,4685936917164583174191),(72,515044718053547153251739172996),(74,1416251145350395969196933573133678177364811782),(83,9445872489157440684194),(85,106690655276233193636855816),(86,1139547611097522392),(87,115465624213973144219402310),(88,262463237633895815541051154436),(92,7674638256168252850309),(96,1085494519158710445),(99,124824616366432827151122451),(100,1121518367436087458),(101,609134811717862121814629720211),(102,3579091736498683510792),(103,138555177050236),(104,842261101785809036),(105,7748474768760792842387),(112,1918587496001439842308),(113,2535563671855190644012429787316228),(119,117108727062675),(120,1121515616441385014),(128,69218862224589580804358277),(133,1139536064345866327),(137,15385147569556373119061),(142,92368641335345),(145,117110270566547),(148,87971467460629),(152,140752589611215),(153,9187550532977523703905),(157,41875732781497202035038913498015137924),(159,14295908548),(163,202326246514785),(164,38388006895679899986894865),(165,1270064576498728987),(174,4686035998007800537143),(175,1148557009912398040),(176,1842034377115516977),(179,138552828133500),(183,122606083801228),(185,11363649242107862130708),(188,3800484172986658922516),(191,9408961006405741748350),(197,67103426624814250410000526),(199,1148554810352263384),(213,15089819494550180372486),(214,116561924366501),(215,9445818456959444779153),(216,3800466178930859606048),(217,8302034751047588880529),(218,1153045214162247840),(219,77077913330979720920457388),(220,314474553079800151935713714244),(222,138546787311701),(224,2287580933617575141384),(229,1878056576125411364),(230,762659319474213650280250245124),(231,1148554809681158351),(235,1121528813736173783),(239,77078245453459833969107104),(241,810742502202318980),(242,1026915284316102788),(248,90720447996037),(252,572019281996030039),(253,76473782543651415709163668),(254,7305698876042572267655),(256,13245334269153927553118),(260,1040435979809603719),(261,819750800968704134),(262,1035927981531660455),(263,1035923583082487942),(265,38388006967746293205286953),(267,1144051205824569384),(273,9482775009797043257568),(275,1134987380178100348),(276,122060287959238),(277,12618969110134265290759),(278,53171695977222787670108087562583580704),(279,1085494519158989007),(282,136904097587398),(283,8302034751047588905105),(285,1139543211977121952),(286,102266259734690),(288,7969714102104635875461),(289,1072164276793168497290850508841),(291,1896059428286267400),(294,1474685),(295,446469242895869996771437017549746372493318),(297,9187519006129857929349),(302,115154353777909426801123369),(303,136904633532470),(304,767611684168060962188527058950),(306,77380587629366376876277847),(307,38387564200847577482453030),(310,38386973855493774584840214),(314,628947897750361596845895565510),(315,7047444454062500708488),(316,1126023616599310493),(317,9076838540038198648975),(318,1139542661348065367),(325,16912916604),(329,7464738912279247243005853398540305),(332,10537279621),(335,783720904035377307),(338,609136020532996765649785241748),(342,945882303675396962261567692846),(344,954848891298914397),(348,1153045214363582624),(349,3726683702385613021204),(350,9335174016915622772790),(351,837769598330101906),(353,9408825870374608806038),(354,108313439338637),(355,945894393560868001294238335014),(361,9298113844446847803421),(362,876598),(363,124825649622825273462874167),(366,1477236208484007941),(368,311994441502579288907440308268),(369,77078208564476386293039201),(370,7261637493191042687327402715832418),(374,139654621208639),(378,3394583760616229994504),(380,1135025313731870844),(381,860284847150874779),(382,5132058764535590474860924780314770),(383,1144046262788087982),(384,9076816015442857910427),(385,40878466961410820707946165641032302727),(389,31133566489226846711226409),(396,13209345994085242626116),(397,1121527164602982526),(398,8191210140627239051399),(405,89767428043307229095829545),(407,3137905),(408,105015642783906),(409,7859033637662042931313),(413,138550679355445),(418,72845344589573134576918664),(420,14648255077280829849604),(422,1076480171736342663),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(435,86321797406774),(436,11953940565911115702276),(441,125358554316997),(442,116561924366468),(443,38387896273771049448300582),(444,42207857236282629327687354801838260392),(446,193520556818449),(452,9076883578784258318534),(453,12027736550504854511622),(458,2287643989510319243286),(459,126457663250566),(460,589328980125787105439928926342),(461,77380661375799826956157078),(463,69823915677937673894011027),(464,436900843653201937),(466,1477290084553752584),(474,15053020595190753755202),(476,923326993851793540),(478,932334193106534532),(480,986377388634980484),(481,65894242622850078675615876),(483,14021056788617746849869),(484,1010196854899879905402200621122),(485,114860939934234693262360653),(486,1711436586065436741),(487,3800421130838347161622),(489,31133049903827740552118294),(490,126034501605920164077404172),(493,1085494519158907076),(496,1121523316177870989),(497,1080995317242536140),(499,38387564200851425773150249),(500,2150098843603716459575852614696964),(501,76473007717344430653874309),(504,14352044305545041469484),(505,1139547610023682263),(506,1842030525603495980),(507,572019281996005463),(511,7637744768020833730696),(515,1076479072627450006),(518,1031444175261311109),(521,72846303851791264376848529),(522,9408979001008276611220),(530,508960090381336593),(537,38387453520386983515840553),(540,131956429430928),(541,1071984270166769830),(546,34156213151733582917926950),(547,314468810017979611403778146310),(553,138555176222816),(554,1333091880732508167),(559,31133049957874784706830358),(567,93702007797195046319013943),(577,37480832969660159737864238),(578,120407261946004),(579,1148554810352247000),(581,999917878962077846),(584,13208377720165357707305),(597,4685981958111276490793),(598,21103786607845173868544266300253782048),(599,3023159),(600,34155733378734739530481672),(602,8523395679932774629508),(603,1121523315103940662),(604,631423777459952433327488295118),(606,462801633332184016474644802298772996825094),(607,139654889193525),(612,15385147559110341468186),(613,1144014372185038888),(614,8302007724501015724182),(622,1139547611097506004),(624,41210753655661502965773688508591112349),(625,4990047236500344315688310736748678),(635,311992929976338370547801489474),(636,311992929939422362203222278210),(637,1139537164662710374),(639,29318960121565953266982929),(649,9445881502405955821775),(664,1148538315932745878),(665,30528513261094473681895444),(666,126039962567257065372590100),(667,16912449632),(672,4685981958110806417416),(676,222108194734179),(679,42207978933217037973738369961749438624),(680,1819512527802261548),(682,4990047236500344315688310736748681),(685,9408807865323961450646),(686,1139547610292166869),(687,29319919505398867809271830),(688,8744788123567038808212),(691,12544348973408069525572),(693,1080981018557595760),(696,886439425257565840973453123667),(697,4612235513112969232461),(698,999917328870719671),(699,9335169525961050398893),(700,14647097636781151133702),(701,972895731307806868),(702,163282174902280),(703,8302007728900203405472),(704,123709756711093),(706,1878056575655616589),(708,999917878962176183),(715,126457864577158),(717,6715317451105015078933),(718,38387453493361538668937248),(721,465548652201948675012801403642116823506966),(726,1035890043883544624),(728,12987079847173117673559),(729,77380661402831324217852123),(730,13245334270803194994789),(738,972894631258914949),(739,15436669071),(740,37480832969673354212917292),(741,9445881516150522241184),(742,13429788193594314162220),(743,37480722248663321169739820),(753,135802438246557),(765,32039670540121858879045636),(766,13503584176538181550126),(770,1148557009375387855),(776,1080995317645164718),(777,1144046262788145326),(779,12101573072442370629639),(783,122105677222675294533885993),(784,1116972981668618372),(789,633902378285772162791825047709),(790,67102135271651103980306574),(793,1711436585126027349),(796,279802257308662908634049880069),(805,1909593318791725106),(826,9408924972111030304974),(827,77078356133924276428005582),(834,138555176222774),(837,102762605791365006471888902),(844,218259904036963),(846,32644797613767974040444964),(849,1148557009375387810),(857,16711901399),(858,1013427024684040328),(864,34155954870293305429254226),(867,123709353918621),(869,1153061708313116862),(870,1135032458745126981),(887,1540282755446136851),(888,3481897),(889,1769950938648330244),(890,1148550411634647175),(891,1787965337157812228),(892,7859114702455671259283),(894,1823994134176776196),(895,3318039),(896,1842008532686258180),(897,7748447747163028619411),(898,1878051627853185044),(900,38387564223370526038982704),(901,4169459609947844509728),(902,1769972931565568044),(903,3547445),(904,138005219909847),(905,1603340847884836949),(906,1148555360443424943),(907,3318029),(908,136904499298358),(909,3514641),(910,3547409),(911,4169401036213244305413),(912,783715406141620369),(913,3252501),(914,3186967),(915,139649050722388),(917,140754468831411),(918,3350807),(920,1085469776657268881),(921,3350811),(922,32039854985043497655377966),(925,1918587497101152796676),(926,1842025026367488016),(929,3350821),(930,65289927088805083517845558),(931,9371648620261259255829),(935,9335034403677772824780),(936,923346236244992148),(937,1035947775090065607),(938,3547433),(939,8458666062552179257262442413588500),(941,1783483730447679532),(942,14942340130748496445506),(943,1819512527466643500),(944,118761685950612),(947,15384967400829044949012),(949,140202833797267),(950,108209781791927237838544937),(951,1715922041267961924),(953,1531277205324800019),(955,6896289168210393001981406527668228),(956,3547447),(957,12987079838376621506589),(959,756685010740740136),(965,3547457),(966,9371756723147742289941),(967,3252549),(969,3318087),(973,3023177),(975,1040450275608510599),(977,1031443076219510932),(979,14610298737421724516418),(982,1121518367436087446),(984,7674633757517434462344),(986,8486204891529061244949),(987,3449173),(989,3514709),(991,500944830533512696605728723771656488951816),(993,1396185707164639270),(995,15237582624166085443646),(997,140203907621009),(998,837766848812695697),(1001,1139536064413335652),(1002,1085497268072390820),(1003,572019280922140720),(1005,1026900988382969956),(1010,3514721),(1011,123708950937735),(1013,1134987379439861884),(1014,1143994578694602878),(1015,131951194325124),(1016,963850593599782998),(1018,15385071001765033975876),(1019,29319919527918515213860884),(1020,3481957),(1025,3449191),(1026,3481959),(1030,819735405523927094),(1034,12654930343813439741990),(1035,9076811514592278274183),(1036,5172623587672345500868573914349703),(1038,1144046262788145325),(1042,3481969),(1043,118761685827679),(1046,138548599619708),(1048,9445872508950864920789),(1049,108210298300759652438523911),(1050,13134568224770857803817),(1051,16912711733),(1052,136354073264332),(1053,609131789255658019473500823607),(1054,38388006882169101574660118),(1055,77380144857964065217847501),(1056,1153060607325020308),(1057,1657393389933207569),(1066,10738704531),(1073,508960090515554321),(1087,14021056788619625930829),(1092,1144039658134085701),(1103,34156213124710336557350944),(1111,12080873597),(1112,9224493560170953719986),(1114,1040449722765156487),(1115,67103315912816914985099409),(1116,14093884491595690663998),(1117,15101255878),(1118,9408979020804720935127),(1121,118207298977924),(1122,9408947481311798935702),(1123,314474552821487180410968883246),(1124,9187514495383337353363),(1126,307042076661112988414421516332),(1128,202326246514736),(1129,12987070831177568526416),(1130,76774980719650129333895310),(1131,6383294111765882896529),(1135,118761551274131),(1142,8818584112558756855958),(1149,631425591586668718407550746814),(1156,262472304688200871703444946960),(1161,1148557009711145135),(1162,1720444882952609847),(1169,279807395833728110513388732462),(1174,3800443658184346435652),(1175,3800421137435886804999),(1179,3579082725450399875080),(1181,1333127614860410916),(1183,1139547061274640608),(1184,972895727750643848),(1185,972865490509692949),(1187,2150190453584585897409895756611588),(1189,136349240836228),(1191,10537353364),(1199,8560320698775210991749),(1208,12581143367518601535526),(1223,1531277205324841037),(1229,936836693155217543),(1235,1657386792527700016),(1237,1031443076219117701),(1241,1531279404348096532),(1250,99143944944950097314693188),(1251,102767845067537494347259986),(1253,1540282755446382614),(1254,77077913376038260135559344),(1255,1148557008301678808),(1256,1585336894333091919),(1257,6896281736338326593711902633803780),(1258,3416421),(1259,626466273170921565791928369300),(1260,108313439240333),(1261,6896281736338511092681136326983686),(1262,3383639),(1263,59152937974807478921969944492704645156),(1264,3383607),(1265,3416445),(1266,34155954870293305093259286),(1267,8523368657784918950023),(1270,1720444883154198590),(1271,1139528367697477686),(1272,1396149973305188390),(1273,1153061707440439407),(1274,14093884496543895789647),(1275,138003206545556),(1276,9445872506201884500116),(1277,140204713058509),(1279,9408839395470833500310),(1280,140202229817554),(1281,9076870067985173766183),(1282,3383679),(1284,116558367064148),(1285,981885336094474395),(1286,140204713124076),(1287,8744711522236567945300),(1288,118761551110277),(1289,1121523316177797284),(1291,9445872512800632029390),(1292,936835043887792261),(1293,17181958397),(1294,1153060607123431581),(1295,3137889),(1296,9261301474976778084557),(1297,3984960646211910934569),(1298,15532667470152347230225),(1299,426024),(1300,139104395993301),(1304,436896997912608790),(1305,3416405),(1306,29319919527918515348176916),(1308,68007870329103000978653317),(1309,779215654804922503),(1310,1153045214162182304),(1311,86321596080261),(1312,1139532766214004893),(1313,8377269068686499480202566817071126),(1315,1720444884831944759),(1316,123314344747336099095494722),(1317,4685968442362444513312),(1318,17114833121),(1319,1531305793096949842),(1320,855770251199168654),(1321,9445872501803837989073),(1323,999885439275024526),(1324,8191286718314249896081),(1326,67405252188283597323616392),(1327,136349441753140),(1328,1000352269719127415096804188192),(1329,4169419054460850004009),(1330,1144013821154672724),(1331,262470492037476332793191841836),(1333,123314603042287727034376258),(1335,3579091732649252093984),(1336,3416373),(1337,1384502),(1338,140754468872397),(1340,126454307012661),(1341,122113314206249756458745885),(1343,30528992889958886600376340),(1344,14020088513050473963612),(1345,29319845709414273399390228),(1346,117111143162004),(1347,70126220951342823417462991),(1348,14942159959821339664388),(1350,1000371008844342418965220769836),(1351,3383655),(1352,1531292599561445461),(1353,139654687866920),(1354,16980476083),(1355,1139532766213980314),(1357,1153061707440652496),(1358,38387564232372776082063408),(1359,38388006967750141495722032),(1361,115465033918152339079282710),(1363,4503227306075627347725015414014087),(1364,15348254081408953876528),(1365,1720444885033271351),(1366,136903425425460),(1367,16710549556),(1368,136903425425462),(1370,1396185707164614694),(1371,1148553160883421371),(1372,2287612460464636952584),(1373,42207532655818064223487422742362464392),(1374,628941247698974383220416757902),(1375,2271904730338006202848682145497134),(1376,3449175),(1377,4686035992510108131383),(1378,1724930340168548422),(1379,3449161),(1380,2892105),(1381,3579082725450534092808),(1382,3579091732649788833800),(1383,139648446742581),(1384,3137847),(1385,38387896201690914952200230),(1386,14228693133),(1387,11806488217656794357777),(1388,76171182117838041390874820),(1389,3449129),(1390,14093884498192760496183),(1391,616566985794377865346520776836),(1392,4169459609947844452384),(1393,3800421122591674408982),(1395,1477242806694625288),(1397,555404300916011507175164883964768922746946),(1398,138555176222760),(1399,1396149973036736550),(1400,1121514519011033236),(1401,38387896215219308503482400),(1402,76774980719648480066453646),(1403,2695479),(1404,26297162157932335384018966),(1405,100066027552821),(1406,10920927384338698674214),(1407,14966907031),(1409,131951865233461),(1410,9335160511064878801074),(1411,113260906021007),(1413,67102135271651103778979985),(1414,9445818464106941382829),(1415,222108462727197),(1416,125358352932996),(1417,1153058409375523029),(1420,7261711771709979369298513823121511),(1421,631425288912419899384035377314),(1422,1153060609002422434),(1423,1153058410315186389),(1424,3514697),(1426,2951794330158475034632),(1427,1108005919353659542),(1428,9150544415252034928772),(1431,1540300898462031959),(1432,9408839379524223475862),(1433,1153058410315186391),(1435,609136625549358428175966994583),(1436,1026920776303419446),(1438,102815075901580),(1440,1657386792661942313),(1441,940942028867029695485570678852),(1443,34156139337732942207516704),(1444,34155881083315910609518624),(1445,77078245480472634096861318),(1446,31133566403653505653219348),(1447,1157565308677881968),(1448,1157562001888608368),(1449,1031423832416952468),(1450,140202431127709),(1451,29319587432472643843104788),(1452,34155733486841473364394004),(1453,10920981453922841731110),(1454,3481929),(1455,1130507972356915350),(1456,720662261975359621),(1457,9335097462319832473764),(1458,74357461319989076585472166),(1459,136354543165644),(1460,8560329705974398378119),(1461,1139528367697362984),(1463,1148557009375445154),(1464,1286291),(1465,1031444175731146949),(1466,41376907172466382389112919395623305348),(1467,34156213174254881670037540),(1468,52292129844532700326723719),(1469,6715317457704702353462),(1470,117661570228358),(1472,8560320698775009263749),(1473,10920927384338228887560),(1474,139104865665236),(1475,9076811514592278274198),(1476,74357719601440902302318798),(1477,9187564039927511056591),(1479,1031443076219043973),(1480,9371909852130196578344),(1481,7748434238013413949587),(1483,8449613206687674122437),(1484,12544348967910376710164),(1485,594278926303732229409510375560),(1486,3579082725449997352992),(1488,8892267488468502978696),(1489,14093884496544566927454),(1490,1144031413340717084),(1492,1139547610023633044),(1494,7674566190327676371077),(1495,7674732831760427630725),(1496,9076843046387410083975),(1497,9371918884076046499893),(1498,16644276277),(1500,594278926303732231058777817224),(1501,138553766740021),(1502,1121523316177813670),(1503,779210707002622097),(1504,32038969428721473016610820),(1505,9076811514592278274246),(1506,11437553339481138307113),(1507,77380144799411771631329440),(1508,15975119085003753037832),(1510,508966136084504593),(1511,314470321470415540720478142508),(1513,4685909891718528278550),(1514,1148550411634614491),(1515,34156213174254881468710950),(1516,1108004270018969747),(1517,9335119967121145446562),(1518,1148557009912471759),(1520,42207532655818064186526375102639046791),(1521,77380144799408473029337248),(1523,118761551708293),(1524,72846562295392469364818062),(1525,8855419053362740609158),(1526,6420241645858012242068),(1527,1540300897656692758),(1528,1153060609606951141),(1529,1121513419298078901),(1531,77380661366797577248817318),(1532,1585320400853245984),(1533,9445872500154570481824),(1534,38388006967749041380261936),(1536,4686022494356817502246),(1537,8302007728900203085969),(1538,117661570228367),(1539,14905446623357811671084),(1541,11437553313092724973609),(1542,1396198901304148006),(1543,131951059410985),(1544,9408654724793481052317),(1545,743181909983658117),(1547,999919526551462038),(1548,1080961229026295973),(1549,6494006103054195196039),(1550,17614238568165740544017971682778382365),(1551,1139547610023649437),(1552,74962477686172243348209766),(1553,1148538314254688406),(1554,16711122996),(1555,136353737252917),(1556,1720444885033402430),(1557,77380661402831873436385442),(1559,1130533264211607716),(1561,7674566190327542120583),(1563,140204444491991),(1565,139102919516317),(1566,118209647976595),(1568,9372085527155850346583),(1569,38388006895683750760792096),(1570,4685909893919564873760),(1571,1396163717401862163),(1572,1531277205727518788),(1573,633901772974222062693200953428),(1574,1153061709319692478),(1576,11843949243473794302000),(1577,76473781971612892595093536),(1578,53171412006152339592386521243599503389),(1579,77380587588826829847502996),(1580,13208332681418425950249),(1581,13208332683067693391913),(1583,136354408882380),(1584,1860043277530087462),(1585,13208440776058035019846),(1587,34897276695312468453238693811207806528288683573292),(1588,9445872508400236593264),(1589,1144034165945630846),(1591,31133566489221897969254408),(1592,13023973324872827199510),(1595,8412674679793054384285),(1596,17181941979),(1597,972895730905170070),(1598,9408965508355497582782),(1599,136353871487108),(1600,14094708658021262041135),(1601,14430150837),(1602,1720444882952527919),(1604,307042983687519092713074475052),(1608,13208332683068834242601),(1609,195720251220004),(1611,136904230830134),(1613,1612345298024325127),(1614,512560070679870683213390626860),(1616,1135029716073300092),(1617,1396220891536703526),(1623,1153061707238465599),(1627,1585320400316006429),(1628,108312969494662),(1629,1441221702901375008),(1630,76473450488747290592059524),(1631,1333088032240345093),(1632,1026940575633997924),(1633,30528992813381748808515604),(1634,122113314174696520581120029),(1636,972895727079120967),(1638,140204713124081),(1639,162730472669201),(1640,14093884496543492988990),(1641,1720444884026376251),(1643,8892262985418631422092),(1644,17114833137),(1645,2271899778577775274351287710793772),(1646,1819512527466668073),(1647,140204713058477),(1650,16624501118823952294346760),(1652,1531274456948449348),(1653,1139540459775164578),(1654,1932097572630560800),(1655,31133566412661804285370376),(1658,1657454962584330281),(1659,62871780364736985262334088),(1660,1153060608197116066),(1661,1153060609002873019),(1662,12101573074643205824517),(1664,1585320401457242144),(1665,2941239),(1666,122408425186410819356295234),(1667,119688342092277903713206338),(1668,136903627808916),(1669,9076798003793396162710),(1670,136903627808925),(1672,1080987069898653895),(1673,1585335794821480477),(1675,9297978721614351212598),(1677,14647106643980540108804),(1679,609136625549358428175966994566),(1682,1589797059492626440),(1683,277331515939669825596911108140),(1685,29319919527918515347783700),(1686,633902378359595187678180262094),(1687,262463237744567271133242507268),(1688,69823657410009289765077124),(1690,923325895078477969),(1692,6493974569610130817159),(1693,1044961022799651021),(1695,1589840495839526974),(1696,8707908163812835491988),(1698,130307430326404),(1699,67),(1700,1396172513025081391),(1703,1117012568382750917),(1705,9408961004756541432034),(1706,131407076188294),(1708,1148518522240155798),(1709,1477234008655208465),(1710,1153060609606852813),(1712,135255031472338),(1714,8892375604549394137252),(1715,31133418946813199999303688),(1716,14093884491596093481054),(1718,968366288995270696),(1719,1603411766250586180),(1721,508966138031079441),(1722,609136020532996765652402487430),(1723,1144032512986611838),(1724,14093884491596093440062),(1725,1661881594988331040),(1726,34156213124709237045723168),(1727,7932955736241568268438),(1728,62870636653085369849487496),(1729,139105000005805),(1733,756691059061342248),(1734,1121528814003601508),(1735,9408843893572164190248),(1736,1121526065091354820),(1737,9076770979996407218326),(1738,1121527164602982497),(1739,1724940787072729168),(1740,1148557009912316094),(1741,9187527987483609169974),(1743,12101573072442370629649),(1746,29319919527921814218211350),(1748,31133566489222998084861974),(1749,140204713058533),(1750,1108007568621101266),(1751,12655038445049581330454),(1752,140752589668568),(1753,15237582624166085582910),(1755,262474118076966323544475885574),(1756,5132024103121443089840328007811204),(1759,9445881505701805949078),(1760,4990064567963310287404147288637574),(1761,123709354033333),(1762,981901280825409620),(1763,1013431976446263441),(1766,9445881521099398504670),(1767,17114521813),(1768,72844237712862870622011528),(1771,3579082718850914066440),(1773,77077913146324988097437841),(1774,7563885732483294199953),(1776,1144046262788145329),(1777,1396163716931960851),(1779,1544768760739938326),(1780,17114833145),(1782,1148550411634647238),(1784,9076770979996205965462),(1785,15385147574503101579341),(1786,837764099563708551),(1787,13503584176538181550119),(1788,1121518367435964566),(1789,1441205211233591313),(1790,233650919079944),(1791,732948758531360015135107252228),(1793,1720444884832075831),(1794,1153058409308528856),(1798,1080994217999245484),(1799,999917878962151559),(1802,5152341178370962201361577613508743),(1804,9335137996365948010660),(1805,1153045214564909213),(1806,34156213174253781957345348),(1810,1396185707164639254),(1811,71335183677961894102401192),(1812,139104932995301),(1813,1121528264248836324),(1816,9445746394416664018972),(1818,633902378359608698477062373582),(1819,92369446150184),(1820,1616862088905768998),(1822,14564368470),(1823,118761551708317),(1824,14430150813),(1825,986407079945396372),(1826,1130525566757953671),(1827,15385134050509878386741),(1828,8892344075504450117792),(1831,1148555359436914863),(1833,9445872495206566863053),(1835,1153045214162190493),(1836,202317723713553),(1838,77380587615853929934930086),(1839,549711270947254737214635131022),(1840,2695489),(1841,972863841108033671),(1842,5172633493308612027649046307143830),(1845,9445818456959444689056),(1846,1603336999258464292),(1847,1657386790648406055),(1848,61147003104704680988997221355635703874),(1849,1337638912008798246),(1850,93702007797182400056147986),(1852,9335097462319832539309),(1853,999917878961578119),(1854,69823657410009289765052548),(1856,4686022490505305563183),(1857,1657386792662081584),(1860,14094316844858177626215),(1862,193520556802065),(1867,2576128491667288936085707345477676),(1870,124808865546388),(1872,9335174030110970544343),(1873,484580037223544979833145699940831188074540),(1874,136903760986196),(1875,9482747966750479745108),(1876,1121528263174127700),(1877,136349979156614),(1878,252559716987521837668862312452),(1879,2150145887743171664255145149112326),(1881,1148557009912447198),(1882,38387564232374426289029168),(1884,14093884489946423287870),(1886,1008926177124515936),(1888,1477234009930588228),(1890,1067448230181314708),(1891,116010960257179),(1892,8191327264454791561351),(1894,125354795368501),(1897,8744770122914773704864),(1901,1148550411634647206),(1902,10920927384338698674184),(1903,9076870068535266394247),(1904,210015244632123),(1905,11437445230550093045801),(1907,14093884498193834369086),(1911,38387195256937462955900969),(1912,1477237308465479748),(1915,819750800968704151),(1917,76774980796214072717869191),(1919,534850247008262334054359171206),(1920,1585329197751713884),(1922,11474338740137988890665),(1924,10773132750418941878293),(1925,195719848542253),(1927,13577375657532226019376),(1928,224857241853998),(1929,15237582618667923464254),(1932,33249260523574189116170278),(1934,37782842978067640652152878),(1935,13134545706773861802025),(1936,1657386792527724585),(1937,1711436585126060123),(1938,13429788191944442781740),(1940,628947897750361596845895303334),(1942,14647034586384019038212),(1943,311994441502547770308997775426),(1944,262474118076930293647676858374),(1946,67102983902946036691419280),(1949,972863841108107399),(1952,1612356293946564646),(1958,17614319690372888063741565640026431525),(1959,1657386791655301168),(1961,1531276106215891012),(1963,1531279404482338836),(1964,136905304703030),(1970,1153061709319823535),(1973,14094442945647139938398),(1982,7305658333200229924999),(1983,13429788191944442880044),(1984,119688268305299409180672066),(1986,631424986976067851716553605270),(1989,5132024103121443089840328007811207),(1993,13208364209364596613161),(1994,139654687866934),(1995,1085497268072390852),(1997,9150512897201670430868),(1998,1878056576125411410),(1999,17614218290707897049534109230584750124),(2000,981897982156128310),(2002,1135026966690889852),(2003,1035947774888738918),(2004,1148557008502694045),(2005,981897982156013608),(2006,140200551743650),(2008,59243416400319521383055493),(2009,222108462784558),(2010,92369446740008),(2012,1603338098971279396),(2014,10805313564),(2016,77078245480485829779751074),(2019,10804756496),(2021,52896740328292604724740232),(2022,6494042131851214160008),(2023,1008892638194090080),(2025,7010550964266418225297),(2026,9335178496322370248852),(2028,4685936921012873895977),(2029,9371648620262064889941),(2031,1139547611500257509),(2032,810742502202318983),(2033,32039855016569794759639046),(2035,14093884496544566591535),(2037,15385048483766427336781),(2042,16980476123),(2044,2150150839503218125311801078890500),(2046,139105000169697),(2049,16644235396),(2051,1117016417277452433),(2055,140204377366732),(2057,5192923325111779765720107390861412),(2062,4685936918815998140457),(2063,4612194980717128228946),(2064,4169419077552741957661),(2068,5132024103121443089840328007811219),(2075,1384500),(2081,74357830281905344559440047),(2083,13208440776058035019863),(2084,1080987616432488476),(2089,314470321470415540720478142517),(2092,2535563671855448907461402672087084),(2094,16913465397),(2096,9150670551779823460556),(2099,9445818456959042035872),(2100,1153061707440652445),(2101,986376289861664908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749243 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x840de8311155d 0xe625b89170072 0xfd217bc43f203d 0x10bc7d54481862a) (w 0x222c010888c896f 0xe3428a84928983 0x16de18889768aa7 0xaee15d86450a65)) (q (w 0x1756010810b12ad 0x93201cc2eb0071 0xbbc002424d85de 0x2b423a82bc8bc3) (w 0x3c412689290072 0xe41268929015a 0xd7c0e182ba8073 0xe6175803881e3))) (q (q (w 0x98215dcbb10fd9 0x1d745304261820a 0x8418881bc857b 0xbbc00289790bcb) (w 0x31ac00582fc8bf3 0x183471385db1b72 0x2e2a582310472 0x184c68f83b71f15)) (q (w 0x2c714854b05fe 0xb44332858f0636 0x2e2fc84570072 0x21f417ec1a31281) (w 0x18403380d50f1a 0x70c16084b101e2 0x2fec63542ff8522 0xfcc24e81a50262)))) (q (q (q (w 0xbfc4c48acf0dbe 0x222424e80ad1372 0xc444df800b132e 0x2a4c16085f90422) (w 0x70c661400b8bc2 0xc3c00242ff8556 0x196c5d883528bf3 0x18d60058a648c0f)) (q (w 0x259c31a8bb30009 0x259c23484670016 0xbc15d44698016 0x9040358352805f) (w 0x12fc00242bb828a 0xa9c048887c8c6b 0x16e4306840b179a 0x2dcc0178dc1069a))) (q (q (w 0x2e042b2836b16c6 0x21045a8858f0636 0x18d434d80ad0216 0x11b432d844d0896) (w 0xe416886650946 0x34244bc83570e4e 0x844005896708d2 0x12fa017c2ef1526)) (q (w 0x2d0a153c2110216 0xc6e2dd89d513c6 0x11aa1a6c30f1849 0x1782234c449092a) (w 0x284c5498967054e 0xa9e0058727005e 0x3ec6bb89e70fd9 0x112424a8af101d6))))) (q (q (q (q (w 0xbc4b382a712f2 0x1714007400b8016 0x4241c1847e805f 0xe0e28b84b4854f) (w 0xb2c003c047000d 0x1de43878e250f86 0x73223fc2ab064e 0x2b4471241cd9366)) (q (w 0x123c27281050d7a 0x218231ac3270912 0x1c16c463b88fe 0x1de4003c2ab05b6) (w 0xd7c29387f70fd2 0x139431d86bc8cf7 0x47c3f7467d9a62 0xc9c19282e08d2f))) (q (q (w 0xb6c05882de8d7f 0x2a058c2d10006 0x114a37dc039064e 0x142c6cc87078622) (w 0x1ca618f82ef000a 0x31342eac5d512d1 0xbbc002831108a6 0x84383472f9c0a)) (q (w 0x128c2f0896912ae 0x1ca418f872f093a 0x1c1a394c2f10df6 0x1bec39485e10da2) (w 0xc446f484528df7 0x1cbe17780050e53 0x25a239cc69f1799 0x2b424e82ef1882)))) (q (q (q (w 0x7430381448eb3 0x41407b80ef1c7e 0x38943e1888f07d2 0x141878305061a) (w 0x311c4ab84a305de 0xb4400186650042 0x1efa303c03912fe 0x8542a585650b72)) (q (w 0x5cc165897b0376 0x1d6c72089570af2 0x1f0c605888f008e 0xc3c182830d1c4a) (w 0x25a417780050556 0xb4400186650c0e 0x1c3c3aa877912fe 0xd0c0c6885d104a))) (q (q (w 0xe4430878b0522 0x4140308942842b 0xaac7128edd02e6 0xd0c0c6849d0bc2) (w 0x25ec2ea87638522 0x1d5438782150b1e 0xe4430878b0ef2 0x163c085421591ca)) (q (w 0xc3c7de86068bab 0x2cda303c2ef000a 0x23c1a982bb00b6 0x6340b88ec5006a) (w 0x181c4f087810686 0x195c32d86ab07ba 0x3dc46f8e3f08e6 0xbbc002830f111e)))))) (q (q (q (q (q (w 0x844ab84a30baa 0xe447282d10cca 0xfc1c583a680b7 0x21c420e807906b2) (w 0xe2e03089830ada 0xd6420c83a517b1 0x1841c5806b1186 0x25a424e89830cca)) (q (w 0xe4c32d8e148717 0x5147e783a593ce 0x17bc3c98a670716 0x1af454686870be2) (w 0xac69884e50d76 0x223c72089570236 0x141878305061a 0xb44001866505de))) (q (q (w 0x25a424e821512fe 0x1dd45ae800b00b6 0x27843c08343031a 0x23943ac89830522) (w 0x248c4d3438b8072 0x17c42f78f0b14ce 0x1aec35e863f0d0e 0xe9e1688003122a)) (q (w 0x123432b86790d51 0x46c20ec49d0cca 0x163c4bd83a709ca 0x1dd44ea88250716) (w 0x85401c897f0ee2 0x260c148805b12d2 0xe2e00588e50eb2 0x17560828e250bc1)))) (q (q (q (w 0x298c0b981ed1d5d 0xaac182830d15fa 0x181e14882d10006 0x1d8a33ccf0b1d45) (w 0x1ff43c587550e1e 0x17c42f789230cf2 0x1aec35e863f0d0e 0x25ec20e84e5122a)) (q (w 0x25fc16880030b1e 0x34c220ec0390baa 0x5140158fcf074a 0x87c1a18061031a) (w 0x1da453886f10f06 0x260c14881c302e6 0xbbc00282ab0eb2 0xae01c8665093a))) (q (q (w 0x176c685800f1a61 0x8c435e8e2709ca 0x160c794838d0bce 0xac4bd854b177a) (w 0x7b472089570af2 0x302c447875b03ce 0xc3c182830d0f86 0x175420e82ef000a)) (q (w 0x16c4b4849d0716 0xb440018665042a 0xa4401c800b12fe 0x114c47287591306) (w 0x4c178872f049a 0x41245fd402b8df6 0x28f4634405b861e 0x694581405b80b6))))) (q (q (q (q (w 0x181c445405b80b6 0x23447668e37061e 0x1e1c5388adb104a 0x2ea41a187830f0a) (w 0x6a40d28137023a 0x294c2a14215831a 0x28f45fd8faa8717 0x1b7c2528b6b07e6)) (q (w 0x1c3c3039012874b 0x16ac52388610eaa 0x1aa454e86810d1e 0x14f42a184e5081e) (w 0x312a20ec291147a 0xe2c1d2841d18f2 0x2b4005805b042a 0x1a6c36f8c251c0a))) (q (q (w 0x286a02dc039094a 0x1c1c02d82158dbe 0xae01586fb05e2 0x178202dc6971a61) (w 0x4dc1c5402b8056 0xd3a1c5c4a51752 0x11a45f380eb0f3e 0xafa1d2c4491a12)) (q (w 0x177c7f042338466 0x284c56c84e305de 0x152c2c781cf1b22 0x73e01c82d10cca) (w 0x1e6202dce7d00b5 0x398a20ecd5b0396 0x4cc3008dc10aaa 0xbc401c82d10cca)))) (q (q (q (w 0x31ea2eac5930056 0x37407845df8236 0x19e60078db88c0f 0x2a1c5b980cb069d) (w 0x11a4684895f0606 0xb443328e3d0892 0x163c2a582f10072 0x7b60f6868a8197)) (q (w 0x266a34bc44b08d9 0x8cc40c46fb833a 0x189c374813b0467 0x15941ba82ef163e) (w 0xe416886651426 0x163c2a5851d05e2 0x1d66008802b1b2a 0xb443328dc11aa5))) (q (q (w 0xb8c00547638072 0xac01c831f064e 0x37a44ca42e38b26 0x46c77f478d849a) (w 0xc3c030887b1136 0xdec5638ae71b3e 0x243118d1f1046 0x1402d841f0522)) (q (w 0x179c3618aed169e 0x365470282ef02be 0x63c3c6854b0b1e 0xe41688665093a) (w 0x934009802b05e2 0xdac00882328d87 0x94c0e787630276 0x1994177815f02ce))))))) (q (q (q (q (q (q (w 0x934178803905a2 0xac6ca858f0a96 0x36e209dc6af02fe 0x1a3436882ef1aba) (w 0x128c3b181670012 0xbc42a5858f0276 0x42c4ac413b849a 0x5fe4b5815f8042)) (q (w 0xbc4361813b132a 0x414476413b849a 0x281435c864305b6 0x20ac40f818d0ef2) (w 0xc9c1688e8315c2 0x4ec005802b0522 0x177a0e7c5e70072 0x292c5c88233893a))) (q (q (w 0x23b40c6819d023a 0xac09d800b064e 0xb442a58b370bce 0x163c20186650072) (w 0x73e0e782f111ce 0x2dc048825116c5 0x25ca129c27f181e 0x63452584ed0466)) (q (w 0x144004825311da 0x163c5de8b371a3e 0x26dc47789910a96 0x102c20183fd039e) (w 0xb4433285e70c02 0xe4193824d05e2 0xedc015813b0016 0x127425187d280a3)))) (q (q (q (w 0x8ce1c685de839f 0x26540e7815f12d6 0x93417880511b2a 0x391c61240518056) (w 0x1524296846f0d62 0x1d744f087e50e5a 0x1e043c18789076a 0x2b841a18c450bde)) (q (w 0xc9c16880030ada 0x14466083c5131a 0x2b44c88291083e 0x4ec00588e7039e) (w 0x26540af802b0072 0x12d2205c2f1049a 0xbbc120800500b2 0x6440c9889110e6))) (q (q (w 0x4c08d840b031a 0x73c178815f12d6 0x166015824d132a 0x25ac02c83a512b1) (w 0xbc44ca81cf02be 0x32a02cc24d0026 0xde2065c4750026 0x25942ed81cf815a)) (q (w 0x127417780cb1b8a 0x14409d824d05e2 0x1646ca858f0a96 0x2b5c43640cb8056) (w 0x21841eb878b0df6 0x2dac2ed8eb91b22 0xc9c126816712aa 0x36542f3813b0016))))) (q (q (q (q (w 0x152c2c784e30056 0xe4168805105e2 0x2dd21bcc3e10cca 0x2400a837905de) (w 0xb4433280cb09c6 0x152c02882f10072 0x73a065c0590b1e 0x73e2c7854b05de)) (q (w 0xbbc7138e291039 0xbc40b3874f0bb6 0x152c028813b049a 0xac02c8d950b1e) (w 0x73a1bcc0cb08ae 0x6ec33e41cf8bb6 0x189c1b7856505f2 0xbc40e786e907b6))) (q (q (w 0xc9c12680130a3a 0x152c09d800b0072 0x11d40158d950bce 0xbbc002849d1c0a) (w 0x19e47d241cf8b1e 0x115c1bc82ef039e 0x1642a5858f0196 0x14612682f100a2)) (q (w 0xbc44ca817f0d66 0xafc4584059849a 0x36e4309844b0472 0xe416880ad0d1e) (w 0x163c2a583bb077e 0x2b5c37d887a8197 0x18a401988610f16 0x23cc37487591d72)))) (q (q (q (w 0x381417780cb12ee 0x2c193824d0a3a 0x36542f383bb0276 0x138c00480110056) (w 0xefc02c854b0b1e 0xe416882f100a2 0x289443740118cca 0xd0c276878512e6)) (q (w 0x6342a740339496 0x15c04882530066 0x9d46f083e306f6 0x36e46c88e790ba2) (w 0x128c0b38b6b06ea 0x138c2aa80090022 0xbc428e82d10cca 0x4ec0058327049a))) (q (q (w 0x1441dd83bf0072 0x36542f3858f0a96 0xafa008c02b00b2 0x184c11c83a52052) (w 0x4c33280ad160a 0x1441dd83bf0276 0xb440158d950a96 0x163c17782f10072)) (q (w 0xce02c8011093a 0xec65c839f06e9 0x1ba431385651b22 0x113c70283030066) (w 0x163c6ca8011093a 0x1441dd80590a96 0xe416886650276 0x46015851d05e2)))))) (q (q (q (q (q (w 0x2594736847f0ff9 0x151423680338386 0x18ec35c40518cb6 0x70c4b280330c7e) (w 0x14409985e70ec2 0xb8c0c7800b0b26 0xbc447980110072 0xce23a824d0056)) (q (w 0x35407b80f112c9 0xc3c44d803300a3 0x44479828b000a 0x11b2019c2f1049a) (w 0xcc0b385d50cb6 0x14187889b00a2 0xbc447980110516 0x11341134033849a))) (q (q (w 0x41443d814508da 0x1662768bd30742 0xd6c27584e70e69 0x18443d84b10742) (w 0xb4400181450576 0x298c14881c3135a 0x246187889b032e 0x3bdc18f8de70b45)) (q (w 0x182428c87150d9e 0x414416802f076e 0xb4432b844d0122 0x2c23682ab11e6) (w 0x25dc34b819700b2 0x70c009866502ce 0x26dc187889b00a2 0x23cc14580050066)))) (q (q (q (w 0xe4178824d0022 0x1443b0402f8056 0xa2c002830f1136 0xbc4126801111e6) (w 0xbf443d4059805e 0x3c425884ff00c2 0xbc02c896506be 0xa44187889b00a2)) (q (w 0x140e18033136e 0xbc401588f30516 0x187a017c011049a 0x12c406c80df1512) (w 0xb4400181c301e2 0x1461af88e08067 0x16660784ff10ed 0xdec23f87a10751))) (q (q (w 0x1fbc1c18bd90016 0x3c402c807100d6 0x23bc4b081c306be 0xbc4009802b0cca) (w 0xbc05680110072 0x299a02cc06108ea 0xc9c45c8c0b13da 0x16e42de8a0d0016)) (q (w 0x28144158c931e42 0xc3418289d513c2 0x3b743a6874b0eaa 0xb4400182910386) (w 0x44015841f0072 0x26cc2218eac8123 0x1c0e480471cde 0xc9c23f8e250f86))))) (q (q (q (q (w 0x32e3bc82d10006 0x32c099cde90015 0x1e645908a331052 0x238402883ad0f42) (w 0xac2b6841f0122 0x11d4008803905e2 0x514002806100b2 0xbc08d819705de)) (q (w 0x225c3038c2480b3 0x93417888ef12c2 0x32e01780ad0022 0x2254445835f0065) (w 0xa442f0813b861e 0x164065802b0072 0x1d24130417f8022 0x1fa437e848f0ef2))) (q (q (w 0x110c1bd804501b6 0x24dc2978649087a 0x134c8108b491506 0x238444080510322) (w 0x19942b6841f02fe 0xe417882d10006 0xac02c80cb0022 0x15aa02cc013074a)) (q (w 0x3092065c4490f3e 0x23bc065896101e2 0x2b4008824d05e2 0x32e02c80d5005e) (w 0x18942ab841b1e99 0x291c48a89230c7e 0x28144ea882513da 0x1e1c2d585f10bde)))) (q (q (q (w 0xd0c52587810f06 0xc9c14882d10006 0xd7c01985e082ff 0x64444a888b0067) (w 0xa44008802b02fe 0x120c7c0390196 0x139402d80f90276 0x16401c8013031e)) (q (w 0xbc05680110056 0x277a09dc0cb0522 0x27b445c8a470c7e 0x1d943b48a050ff2) (w 0xc14531817309ca 0x1402d82ab0386 0xc9c09d80f501e6 0xe400982d10006))) (q (q (w 0x44015805901aa 0x4cc065802f015a 0x6445ab413b805e 0x1f0c7378c66831f) (w 0x1de450288250fbe 0x1ef43d987b91466 0x47c4f3843d08c6 0x16c3bf830d09ca)) (q (w 0x3d407380f3000a 0x2c265818f1102 0x2384028841f1bd2 0xb44001813b11d6) (w 0x4400982f10072 0x16406a802f015a 0x1fba065c02b0196 0x112407d80eb0f3e)))))))) (q (q (q (q (q (q (q (w 0xbc05680590196 0x3f42fc888c80b3 0x32e2a6810b01ee 0x255209dc24d0699) (w 0xc9c1d3418f81e2 0x283446a800b09ca 0x25c7be83911736 0x65c312886d0b72)) (q (w 0x84504841f00ce 0x324c0f38061031e 0x1fe44128b5b043e 0x1d943b48a050de2) (w 0x1fbc15581c302e6 0x3d407380f3000a 0xb44148813b0982 0x32c5b580d50a3a))) (q (q (w 0xbc402c80390056 0x73e01780ad0022 0x32c0e7827d12e5 0xbc056801105e2) (w 0x3d9439040cb80b2 0x4145e9800b0da2 0x184033814510da 0x844b080130122)) (q (w 0x65c01c802b015a 0x8409d84c1155a 0xbc02c8b6b0196 0x208479041cf85e2) (w 0x2554148803284a7 0x2dac0e7896f12e6 0x4401c82f10056 0xce02c802f015a)))) (q (q (q (w 0x2c011c0230bc1 0x238c4b988410da2 0x16406580330216 0xbc4015802f015a) (w 0x2e008854d0072 0x12f2011c02316d5 0x18c31f864519a2 0x1ff443083ad1cda)) (q (w 0xc23f87a10f7a 0x70c1af832705a2 0x16e43fe8834805f 0x70c13f863d08fe) (w 0xfa47398afc8067 0x103c0198305061a 0x63c06c80df005e 0x1b7417780050556))) (q (q (w 0xd7c01189730b26 0xb440018ea512de 0x128c0b38b6b0022 0xbc4126800b093a) (w 0x2c72011c02b0072 0x31e46e2402f9742 0x29d40a1802f0856 0x840098ea91d4e)) (q (w 0x93424e84a302ce 0x1f5c04a8090805f 0x25741688003005e 0x3f1c4368109020e) (w 0x2f4c18784ed0742 0x2dac0e180390056 0x59c010801105e2 0xce126849d0946))))) (q (q (q (q (w 0x21b40198291005d 0x70c18783a11f8e 0x2dac01584ed0042 0x93424e84a302ce) (w 0x84556801105e2 0x127425181670046 0x59c099824d0016 0x2c251824d093a)) (q (w 0x26419c81868017 0x4446b8c108023 0x8e076814d0023 0x23ca015c00f0785) (w 0x119c2b0402f9f6a 0x545f540338cbe 0x16ec0dc40398032 0x2462f7859c80b3))) (q (q (w 0x136c1b2876f1501 0x13441af8058812b 0x2b63248ab480b3 0x3692015c0150055) (w 0x1a2a065c4e7098e 0x3cc43e141339466 0x6e62878ebc831f 0x19fa0e7c2c1115d)) (q (w 0x71c5bb42618dbe 0x24ea13ac28d0b7e 0xc841f8427d83de 0x845cc81bc857f) (w 0xbbe3338bc285c7 0x1dfa09dc13b1101 0x2f8c7d542f997ce 0x198c27e85b285fb)))) (q (q (q (w 0x1de457743038016 0xd6e28c8d8e869b 0x29621b7c5191f09 0x40c00243798a32) (w 0xe7e2808b8a8207 0x23ca1d0c5171855 0xe9e2f083a58622 0x23cc1e1c311144d)) (q (w 0xf8e2758d0087c3 0xa9207ac0f50009 0x127446483f18576 0x64c44088650236) (w 0x2c450818d0322 0x143425c440b8cce 0x14547d5441b877e 0xade15b800488cf))) (q (q (w 0x1712008c0110009 0xed2237c4a101f6 0x95435544b98e7a 0x5c432b82bb13b2) (w 0x3dc5b88e3f0d8e 0x1212ac19f0942 0x3f400241db83b6 0xb3e167800481fb)) (q (w 0x1207fc0ff0009 0x3a400240ed81da 0x3e607c800481d3 0x12166c2cd0009) (w 0xb9c00241d583aa 0xad615a800485cf 0x120eec1dd0009 0xb0417941e183c2)))))) (q (q (q (q (q (w 0x78e16081e285e7 0x1225ec9c70009 0x31dc00244c1987a 0x13f66e1800489c7) (w 0x12280cc830009 0x376c00245458e06 0x153e50e80048a93 0x120dbc1b70009)) (q (w 0x3ea400245559822 0x15ae73c80048ac3 0x31022c7c62b0009 0xbb400245938582) (w 0x168e1608ade85db 0x122d9cbf30009 0x2d4c00243eb87d6 0x16062c080048b8b))) (q (q (w 0x12021c0430009 0xb04270428b8516 0x30606080048583 0x12011c0230009) (w 0x2c4ad40058066 0x280c1d5403392c6 0x3cc7d844e1843a 0x8b63c5822c8bab)) (q (w 0x19a436782230d95 0xcc010896c8447 0x1a5415a86608bbf 0x299c1b2831a8bf3) (w 0x16ec4f1863320b2 0x181e5df85548637 0x120230fc2b5059d 0x145c11444818612)))) (q (q (q (w 0xfa422a86fc8453 0x189e07d8b8e88ab 0x3fe2314c19b1cd5 0x36a40208065064a) (w 0xaac0f78c6f0616 0x3f7c2cc82608c57 0x3f6450689668c67 0x18cc4ac8a230b72)) (q (w 0x258c17888e1094a 0x316231dc9630bc2 0x18f654782d90c8e 0xb020dec0210379) (w 0xb0624d800b0a0a 0xee2330c11b0925 0xf9a332c0f301ce 0x1b7c2db43e7864e))) (q (q (w 0x19f617589188cf3 0x25da34ac2911e1d 0x288c2dc83110d5a 0x25b447186790cfa) (w 0x25d4178896b0016 0x3d0233cc9750bc2 0xc9c1bb86431c72 0x1a5e4028f408cfb)) (q (w 0x17a41bbc77506ee 0x25e2358c3270f86 0x18cc4b986b1042a 0x2c4b688e303de) (w 0xbac48c85e10b6e 0x7bc6004215894a 0x25d410a86788c67 0x25d210ac97505e2))))) (q (q (q (q (w 0xc9c256467985e2 0xa540c9870a895b 0x1ba617589748d87 0x1c0e4ba8de912f1) (w 0x16647ef8b1f09b9 0x201436e876d12d6 0x1ac43ba89730de2 0x24640f787030f86)) (q (w 0x25d4005896d0dd2 0x17842db867911c6 0x1a5c3ba44dd92ea 0x7bc1bb8ee28b6f) (w 0x1a5e15b86f886ef 0x3072374c2b30219 0x112c01546f9898e 0x2334312402b889a))) (q (q (w 0x21942078dc68e07 0x1d2602287008e7b 0x1d662a4807f19ad 0xbe2233c50f08cd) (w 0x1124247812b024a 0x4964788667092a 0x3a0c432827f016d 0x318c547881f1cb2)) (q (w 0x2de00588e90bd2 0x23bc095c6dd0d59 0xf5c1ee88e7016e 0x11ac02983df16e6) (w 0x119c47288f5072e 0x141428b850f0a2a 0x171c1bd84950892 0x36b4478800b024a)))) (q (q (q (w 0x23c433384950892 0xbac47840b787c2 0x33c36f8db0824b 0xbe6478849f0786) (w 0x1b7433f85990215 0xf7e0fc88ee87bb 0x23d400581f911d1 0x238c47883e11bd2)) (q (w 0x119e17c88e5016e 0x238c233826511dd 0x99647883e1016e 0x23d413286dd07bd) (w 0xbe447283e11bd2 0x238c478800b11d2 0x15744724265816e 0x238c08588f503f2))) (q (q (w 0x23c400588e9016e 0x28342ed835a85f3 0x42c13288f105f2 0x23ba132c0b711c6) (w 0x42c47882651c52 0x17841d280b711c6 0x85c35e40b791e2 0x85e47885e90d5e)) (q (w 0x996146824b0c39 0x3dfc4098f110bc1 0x3a0c1a086190a56 0x16e435686df11ca) (w 0x994479854d11d6 0x1b7c0d48542851b 0x103c08e841f11ca 0x23cc146861b0c3a))))))) (q (q (q (q (q (q (w 0x23840de88e3093a 0x132c13381f5016e 0x20943f2812511b6 0x1abc10b885d10be) (w 0x4761e188f10bd2 0x23bc092ce29074d 0xf8208ec8f1023a 0x6a647a88f11bd2)) (q (w 0x3fc0b8411d823a 0x107c469421780fe 0xa36005893e84cf 0x23a417cc00b11e1) (w 0xaa455a411d823a 0xe9608f8f7c86b7 0x162a1e1cad50179 0x383c7d543df84e2))) (q (q (w 0x220424e86b31b16 0xf14256840b0322 0x23ac1fa85cf1492 0x1a6c05b88e111ba) (w 0x37e2125c24b07c2 0xdec32182db020a 0x1de450287c71c06 0x92c30d882b103e)) (q (w 0x1abc46d88f10996 0x92e20f88e90bd2 0x1194205c0d50815 0x92a233c35917f2) (w 0x139427788f105d6 0xbbc40b83968497 0x132a177c6670932 0x1f1c1cbc31f1632)))) (q (q (q (w 0x11ae2f486af151e 0x396443281a1046d 0xbbc7d5846b103e 0x17a427283e507da) (w 0x8de333849911d2 0x12a429d8c03096d 0x11d427284f50342 0x91438687d911ca)) (q (w 0x3964311861b10ca 0x686472849911d6 0x1ae447986811ff9 0x207c50285e91dce) (w 0x1abc40f8a8f072e 0x91633384990bd2 0x91472c873d0341 0x23944788499046e))) (q (q (w 0x474272854d0496 0x68617c88e90bd2 0x14e40d386df005d 0xbbc7d5402f8a76) (w 0x2194017842f0852 0x209447884991cb2 0x23a42f48cd310ba 0x133c233402f8646)) (q (w 0x28cc41287e51ce2 0x3b8442c885d10be 0x13bc47883e10d36 0xbc472841f09d2) (w 0x139405b88e111ba 0x8d2017c8e90bd2 0x3a0c40f87c706f6 0x23c42f48329050e))))) (q (q (q (q (w 0x188a11ac8e909ca 0x9141438e590e7a 0x17a427288f10932 0x68411a88e511d2) (w 0x47417c854d005e 0xd6420b83a2805f 0x14e45108752823b 0x23c20d0c6570912)) (q (w 0xbe01788ef024a 0x6a2092c6671b59 0x2dac1f0402f805e 0xbe05b802f0353) (w 0xbba11ac3170379 0x62211bc00b077e 0xfc34542458b8e 0x114409384928497))) (q (q (w 0x7cc57741278ce6 0x17844784287865a 0xbe62bc868a85df 0x15c2191c49d1d41) (w 0xca62f486411d12 0xdec24786351ad9 0x2e8c42d880318c6 0x195c340812509ca)) (q (w 0x199c01788e70d56 0x49600588e90bd2 0x199c24c8261074d 0xbc30a800b0b42) (w 0x4941f0426191e2 0x23d42f48e1d0b72 0x107c00588e90a8e 0x49624e802f11ce)))) (q (q (q (w 0xf8409286d11665 0x1684177826111ca 0x1854478800b0cce 0xbc47380b700a2) (w 0x19ac66f83a0824b 0x23bc45086d707c2 0x1aaa130c8f1024a 0xcb6340863f1ade)) (q (w 0x11d4175847f11b5 0x23a42a385590ffa 0x238401788e70016 0x2dc02882ef016e) (w 0x23d4478802f11ce 0x234788439784c2 0x173440988111a0a 0xdec413408d8556))) (q (q (w 0x133c20b811d0cf6 0xbac46d84cb011a 0x11d446e88eb093a 0x239c34d80b711c2) (w 0x23d400588e9005e 0xdec2b7883a8743 0x1f0c39a811d131e 0xbac46d82ab1a92)) (q (w 0x238446e88eb093a 0x2c4748667016e 0x2a3c3dd83191892 0x1ff43f987fb0ef2) (w 0xbbc0e383a10e26 0x2dc4708051072e 0x239c2a3812507c2 0x23c400588e9005e)))))) (q (q (q (q (q (w 0x1dda08ec26111ea 0x20cc1d78bf90816 0xbac46d82ab011a 0x3ee412482ef0392) (w 0x275454787e30e26 0x1e5c5ae87791466 0x151c08e87a10f32 0x1a6c478800b11d2)) (q (w 0x23ac13088f507c2 0x2dc02888e111ba 0xbe092802f11ce 0x14140cd862905f9) (w 0x8dc09288ef0dc6 0x23c401788e50932 0x2d62017c0b70352 0x4ea028c4d30322))) (q (q (w 0x3e9a017c8f1005e 0x1a9a046c8390016 0x1d7a05bcbf1197a 0x476168800308aa) (w 0x207c42e8f1115d5 0x36cc27981f5100a 0xfdc35890470bd2 0x26f42c98327133e)) (q (w 0x29344d482d10006 0x28a44c9851d136a 0x49681b867905e2 0x49609282f11709) (w 0xcc5c2862b0bc1 0x84085815f12ba 0xbc1688003042a 0x29cc0174125824a)))) (q (q (q (w 0x1b54420413b8522 0x11d46138b8482bf 0x2e120d4c02114be 0x1e6c77841c79452) (w 0x139429d840f0c46 0x164c4cf83f70bd2 0x147416882e70276 0x11cc1ab823b136a)) (q (w 0x11d45c281a90942 0x9543f3413b937a 0x189c5b983532006 0x233c09d8927024a) (w 0x11b4225844d08e6 0x11d45c281a90942 0x11d45c284a102be 0x28fc4a5413b8352))) (q (q (w 0x11d45c288df1e76 0xac1fc81fc82bf 0x400c238844d06a6 0x2cc03f80871622) (w 0x42c03b82970f62 0x2e1446787210132 0x121441c41c988ea 0x9ac04380bb07f2)) (q (w 0x233c390809904ee 0x62420a900e83fb 0x1c8404c81fd17c2 0x36ac5cd41fd919e) (w 0x9c41348be106f2 0x26403581fd1efa 0x72423a88cf0e42 0x36ac19989b483fb))))) (q (q (q (q (w 0x252c1fd8a18842b 0x6240a8814d0a36 0x1fc59442558302 0x85412a814304ee) (w 0x2e1446787210132 0x7f40e4815f08ea 0x64444c819310f2 0x6a40c6813b130a)) (q (w 0x226443c815f026a 0x4ec4c281910326 0x400a0afc1a9031a 0x374421a41c98532) (w 0xefc1dd82c5175e 0x8c4763815908e2 0x4d423941598472 0x61c13b81fd858a))) (q (q (w 0x8c48018071033a 0x36bc1a441878132 0xc9c13684d70f4e 0x308210ac0cb1462) (w 0x2794328826f04d2 0x26d474e84710166 0x403c4fd836d0106 0x139457f8215137a)) (q (w 0x2e144a48159030e 0x4140af81a91352 0x46449384750222 0x26148018071003a) (w 0x72444c819d0276 0xac23841598132 0x20e0408083058a 0xdc42e886311a81)))) (q (q (q (w 0xa8c348810b17e2 0xac54b41878e62 0x5d40be8431001e 0x85605980bd19ae) (w 0x20c04d842b0171 0x7f2041c187042a 0x26f2040d0030102 0x1f340ea8ab717a6)) (q (w 0x1baa05cc8cf1832 0x42c35487cd156e 0x195c05c803d06e2 0x11d45c288cf0ca2) (w 0x38343554187930a 0x42c3e6829d0d22 0xff40c3847106e2 0x26c5d680b307f6))) (q (q (w 0x67423a8b85119e 0x5f454b410b80e2 0x3c21a8bad02ea 0x5d60ce847106da) (w 0x89411085870c21 0x1aaa05ccc190172 0xf405c80bd07b2 0x261423a8b8506da)) (q (w 0xf4272855e807b 0x195c21e865b0056 0x42c5be81750ca2 0x20c4da841f0102) (w 0x4ec4c281c902b2 0x2e14467819d00e2 0x400c082815f0352 0x4644938475022e))))))))) (q (q (q (q (q (q (q (q (w 0x2061008c62807b 0x78a041c15d0379 0x25d205cc08716f2 0x10da01ec11b007a) (w 0xb1a085c3bf0776 0x4ee2f48a8f140a 0x1d220acc0670381 0x5761d683a3003e)) (q (w 0xe8c00f804501c1 0x345c48b4045875a 0x26ec268803282bf 0x226a0bac56d0016) (w 0x245a0bec2b105a6 0x844bc418796f6 0x10346b2402192ce 0x195435341a9801e))) (q (q (w 0x166436e85650383 0x8b441541c98ba2 0x7561488b41113e 0xea20fecd970d71) (w 0x3f2a100c0630096 0x67452c42158132 0x89613b823c8443 0x1072116cd0318b1)) (q (w 0x3914696425586be 0x9863358e0f00b6 0x2da029c0530451 0xc5c44c40b78da6) (w 0x2dc145819704d7 0x40dc0048657059e 0x14e08f8053028a 0x14a05bccd90515)))) (q (q (q (w 0x14e26e8a010cbe 0x3f02136c51709b9 0x16944c985e70ad6 0x6340f78b49088a) (w 0x267c32d837b0dda 0x122c1308e451d92 0xa44136805b13fe 0x240098053136a)) (q (w 0x249c5139037023e 0x147426e866b05ce 0x140c0cf8ec880a7 0x145c73d8e6284c3) (w 0x261402984d31132 0x13743b0896304c2 0x3eb4042826a80a7 0x21e404b81890166))) (q (q (w 0x14a2130c27f051e 0x112136cbf909f2 0x263c1ac80c5062e 0xaf44f18a33078e) (w 0x2b1c18a868b0612 0x1f7c3f0878b1466 0x26a46a3826d0fd2 0x31626886af007e)) (q (w 0x3124061836101c1 0x34ac3ef8a330992 0x11042688529062e 0xc940f483948187) (w 0x349c18b873b0502 0x3c8c184831506c2 0x278c3458c491522 0x30c1d884d11466))))) (q (q (q (q (w 0x2ec1508fac8187 0x103c43c80970312 0x312136c52f1d1a 0x185401f89a90186) (w 0x31613083428187 0x21e414780670151 0xc7c0c48093012e 0x1c740618411018a)) (q (w 0x9b43f487df0f16 0x134426e811f0026 0x10ac41c40c3944e 0x25c05d8151018b) (w 0x21e42a483450022 0x30c0c881931132 0x261400981410286 0x249c24b89630936))) (q (q (w 0x145c05b84dd05ce 0xd0a05bc4dd00a6 0xbc1488e83195e 0x1f8c3c59037104a) (w 0x26d420f852f0fd2 0x21e46df86068187 0x6340c881931132 0x1a6c26886ed0186)) (q (w 0x258c28b811f0026 0x306416740c3930a 0x17c042865f1836 0xe3c38a8fad0926) (w 0x1ac04b88390312 0x21e420a8c3b206e 0x6340c881931132 0x1a34335811f0026)))) (q (q (q (w 0xa4418f8c5284c3 0x40dc04b802f0312 0x130c2678f2e84db 0x9be361842510c6) (w 0x2a45a0871b1051 0x62436780930bce 0xbc033826f063e 0x40dc14a841f0d5e)) (q (w 0x26a46a3826d10f2 0x26d420f866b023e 0x30c14582610d1a 0x125c4b18517016e) (w 0x1374029849b130a 0x6f2029c0530282 0x36042aa40938ace 0xc72054cba10a92))) (q (q (w 0xba05bc94b2006 0x7bc592406f80de 0x9560e182548187 0xcac3f98a8f0ed9) (w 0x45446442619e3e 0x6e208ac49d0016 0x32ec78841b98a2a 0x534076816a84db)) (q (w 0xa563708a7481db 0x295c0c4816504ed 0x3bec02b82bb00d6 0x122c246824106a2) (w 0x68c24e8de90cce 0x3df202bcb710236 0x62c7d08271071e 0x8e404c808700d6)))))) (q (q (q (q (q (w 0x85c3908171101a 0x2dc402b82f301ea 0x46c61d81a31152 0x68c0bd816c80af) (w 0x30bc355417b810e 0x3d405c80f1123a 0xf5c1ec800901aa 0x1ac04381a31866)) (q (w 0x53c3e6816f005e 0x1ac04b80b30302 0x46c0d18e41122e 0x14547d0817b010e) (w 0x203205cc8a91876 0x19940b48299029a 0x21c0d188a90172 0x2e661d85151f42))) (q (q (w 0x28ec0a781650449 0x2e402b8a570312 0x68c45480f713de 0x59604b806b022e) (w 0x8543d880870ea5 0x2e402b88b5154e 0x1c8403581a31876 0x249a0b4c8a902ca)) (q (w 0x398c0b489ef0946 0xaea0b2c06b02ca 0x128c71f88df06ce 0x22a44f780f7124e) (w 0x85439041698346 0x203403b80f300fe 0x5a405c8b7100ae 0x15e0d188a902ca)))) (q (q (q (w 0x123a05cc013069d 0x15ec4a58667025e 0xd4c1a880b9092e 0x1f0c3f6412f8026) (w 0x1f6c33181ef1e0a 0xbc2d183dd101a 0x23417884a305d6 0x1fbc09787f11072)) (q (w 0xf041de80b906aa 0x4be3f580130772 0x2e409785b31295 0x2312097c01306a6) (w 0x30320b2c66b0236 0x7bc3ed82ab1e0a 0xbc2d18745091e 0x2e41aa82f1093a))) (q (q (w 0x1fbc046835306a2 0x4bc3a788390cce 0xef41dc87eb0782 0xc0a05cc5e10026) (w 0x1454707412f8db2 0x5be28281b882d3 0x9020bdc00b04bd 0x1b6c2e541818346)) (q (w 0x856335841a8373 0x38d210bc0710ba9 0x4c02d42258016 0x9062d582e080b7) (w 0x23ea150c5a91a4d 0x2c17642b18016 0xb162d58abe857b 0x332163c5a919b5))))) (q (q (q (q (w 0x16ac35f40cd89d6 0xb8656181bc85a7 0x88a00bc0170045 0x12f452f40238016) (w 0xaee0d182ba8447 0x1d62008c1990021 0x664303400d801a 0x68632681a085db)) (q (w 0xba177c28f09fd 0x167c01742f185e2 0xa7614e802e85fb 0xba0e8c1d1005d) (w 0x165401743038b22 0xa8e151802e8633 0xba14bc297005d 0x1d4017407780ee))) (q (q (w 0x1ce039802e80eb 0xba036c06d005d 0x7fc01742e985d2 0x80e101802e83ff) (w 0xba0e9c1d3005d 0x844106402f83b2 0x82e108820a83b3 0x792106c211041d)) (q (w 0x8440f141e58422 0x83e10885a683c7 0xbca03cc21100f1 0x185414942118422) (w 0x13e2d4804e8527 0xc4405cc0b91295 0xc76138820a85e7 0x2e2195c0631a5d)))) (q (q (q (w 0x3cd205cc94b049a 0x4b46ac83370ab6 0xce43058022849b 0x26a400589988667) (w 0x14b42778a488693 0xa44258434f8a5e 0x233c20989b486a3 0xd5430a893e86ab)) (q (w 0x16e417788790422 0x3c7c41a89bb133e 0xd7c4c289d50622 0x3c406e889901aa) (w 0x18c1318db686cf 0xd445ad8e8300d2 0x20843a681c30522 0x2bf2131c30d060a))) (q (q (w 0xd52195cb830656 0xd7c261826384c6 0x21e406e889901aa 0xfa449381c3199e) (w 0x1d341958947133e 0x26a406c8305061a 0x98a1a8c0f101be 0x37444c80d506be)) (q (w 0x249c0e18ccf10f2 0xcac4a3899f07d2 0x364182830d0e9a 0x98e07880df1352) (w 0x107c3fc85cd1069 0xecc67489c50f72 0x1e641af835104c6 0x1d3419589470622))))))) (q (q (q (q (q (q (w 0x26a406c8305061a 0x1e542bc880f01be 0x2712131c0f10356 0x1e5413183af082e) (w 0x251c3cc835f0356 0xc14186874d0656 0x3c406f89a901b2 0x26a4182832b0402)) (q (w 0x3c406f80d906be 0xd9c6a387990e9a 0x261471e896301bf 0x24fa100c4dd0936) (w 0x98e4c289b519ea 0x62432b85c70cc1 0x46c33585171cca 0x3c05c432b832e))) (q (q (w 0xe7a007c019002a 0x25c10640198932 0xd56032821c86a3 0xd9e272837b015d) (w 0x44608b81110171 0x932069c15301a5 0x38ac33f41178a2e 0x101c36241538016)) (q (w 0x198c28b811b044a 0x191c6518c7c849b 0x2a3c7c98c590bce 0x364a1b6c1ef13c2) (w 0xbc5c043719aea 0x122a017c3030a96 0x8b47714245848a 0x35e466487c6845b)))) (q (q (q (w 0x84407c4303940a 0x11241b8438f828a 0x53c6fa80b886e3 0xe5e0c28189029a) (w 0xcf4404875515f9 0xc2e0f7830b1922 0x7e00f857d197d 0xb2c4c381bb0391)) (q (w 0x2f020e4c2ab0622 0x3e4c2fa81c9197e 0x41c53886f1100a 0x2b8c3b887750212) (w 0xaac3e1897b1306 0x24d40f7830b0d62 0x2c4be838112fe 0xb2e20c88cc8393))) (q (q (w 0x26242f081c9192d 0x1720e4c2f10e5e 0x1762a5858d0856 0x11ea0e4c1c91309) (w 0x27c21cfc47d07da 0xa261448cdd0aa2 0x24221d0c1430169 0x34e21d3c3170612)) (q (w 0x7bc35843af80da 0xece078897a8763 0x78a0fbc1f70d15 0xb9c02143b98076) (w 0x163441f43bb8ba2 0x27345868b1a877b 0x2641a843bf8bfe 0xae4284800e86a3))))) (q (q (q (q (w 0x17740e985648783 0x1bc03a80b883a7 0x145c19b8e6480df 0x7244b443c78cda) (w 0x5860b083b487bb 0xf8606c845b02b9 0x195c7228d550911 0xfde33586c90d96)) (q (w 0x3a1fdc0130d45 0xb0c0074407868a 0x4a423242c38ab6 0x1344519835715aa) (w 0x19dc2898a9a8253 0x126c70d440b8daa 0x3a20cc5030db6 0x1b6c50d441b8136))) (q (q (w 0xc7c4f982d6883b 0x308c1bc800e85af 0x19146304379833a 0x95c1ec84348897) (w 0x2f604280bd07fe 0xe9212bc32105a5 0xb4e1c9820300da 0x2c1a1d2c3850c2d)) (q (w 0x156c0c48b5f06a2 0xdb21a8c12d078e 0x1234245865706f6 0xcdc1a8436d8cd6) (w 0x836139820c86a3 0x202c5a08f250c39 0x68c69a42738bce 0xf665ed86aa878f)))) (q (q (q (w 0xffe0b880d501e1 0x8f410c81bb0c3d 0x31f221ac1e704e2 0xc4c18f82bf04e6) (w 0xb3a139c2910686 0x24a207fc0ff1826 0x19642e242bf86a2 0x54400843518d8a)) (q (w 0x154106444d8a22 0x6240ef8b5f041b 0x1ac05c44558232 0x11ae0318fe288cf) (w 0xc7676d86f50639 0x3c349850d0561 0x8bc18e80430ba6 0x4641bc42b18bfe))) (q (q (w 0x34038840686f3 0x2f541de800e801b 0x1fba1dec5ff0db6 0x3a036c06d00e6) (w 0x3dc1e3407387ca 0x3ee07d80b888e3 0x223a23dc1a30689 0x259a23ec30f1c82)) (q (w 0x3cc3f644899fb6 0x106c05d40e781ce 0xa8c20dc19908f6 0x380c16a448b80ee) (w 0x3a254c5af0b56 0xd1420d84ad8856 0x15c43442a38546 0xcfc35e40579252)))))) (q (q (q (q (q (w 0x74e0e98cea867f 0x22da20dc521067d 0x177461d80390a2a 0x265a01cc0130bb6) (w 0x18b2258c9a31e3e 0x10ac04d807d0a2a 0x1f60098199025a 0x1484096c26d1491)) (q (w 0x130c82944b789de 0x9b41da44bd899e 0x9b627484170a46 0xe8e1d1846b0755) (w 0x11ae1e386fb0cc9 0x5c2218c0870862 0x3e5c5b48ad50cca 0x4c2eb854b0b1a))) (q (q (w 0x132e0e181ca8993 0x174426481ad1f2d 0x6ec10b41ad8036 0xfc02583530436) (w 0x11741ab8fe3073a 0xdec2498127087a 0x1394274826d0746 0x12e00981210ce6)) (q (w 0x30ec012846b001d 0x9600981ad00fa 0x43c157814b018d 0xd8422c83850e02) (w 0x130c0338d5b0756 0x10841f0872d0e66 0x1f4218800e818f 0x3a0a03ec0131876)))) (q (q (q (w 0x242087c5f10506 0xd0475a409189de 0x17c478841218bde 0x48452481611d6a) (w 0x49e29084cf0986 0x37a444f80691345 0x52e005830d067a 0xebc195829d05f5)) (q (w 0xa640b682f305a6 0xe5a136c01316e2 0x4c03f80851f5a 0x145c08d826d0507) (w 0x11d413788791f8e 0xbc44d489bd02b6 0xb0a136c2e90006 0xcac7278b3107b2))) (q (q (w 0xc7c28b81970236 0xbc44de868d04da 0x17c4385426d8026 0x12a20b0c16114ce) (w 0x5820a3c147065e 0x130c0488305061a 0x49a0b0c41f099e 0x9be0b08127860a)) (q (w 0x9ba157c2f1124d 0xc9c157426f8006 0xba4136814704de 0x51c17889b4828f) (w 0x5861938160828f 0xc3453a807314cd 0x9b60cc82a280e7 0x9641828c7900e5))))) (q (q (q (q (w 0xc8a039c013163a 0x96c1a6426f85fa 0x17dc35e8a4b10c2 0x63a12dc32709de) (w 0x31c456687790082 0xd3c5e783ef0fd2 0x299c68284110b3a 0xc9c1828f111f66)) (q (w 0x16dc740418f861a 0xaac5e78d4903ea 0x29c451981cc83eb 0x21e414283430f06) (w 0x4221806f0546 0xaac0cb810d017e 0x17442a581d28003 0x1dd205fc0130632))) (q (q (w 0xa1c02080491bfa 0x10461d80008083 0x61af832708ea 0x416d87570ee1) (w 0xaac30a869b06be 0x2fc4c94001864e 0x20440fa899f0002 0x29243ae87430e5a)) (q (w 0xc340c7825904b6 0x9bc4a489a9060a 0x626184cf028e 0x11fc20887e9069d) (w 0xc141868f1114ce 0xf8428f8c848093 0x1de41ca8b5d10c2 0xa1c0f980410eea)))) (q (q (q (w 0x12412d8a490356 0x11d4000845b0592 0x51c13789491352 0x619384c3099e) (w 0x21e403b8c3b0545 0x4020c18d0326 0x285a000c14704de 0x26f436986051876)) (q (w 0x51c13789270002 0x10442f9859c8003 0xba4000404989de 0x108424588788003) (w 0x39044b140bf881e 0x37a44b340018002 0x61788000821b 0x2ed20a3c2e9124d))) (q (q (w 0x3a82000c2f10002 0x390444c418f85fa 0x26ec268896309b2 0x224a000c2f10002) (w 0x14545cb41ab81ee 0x74e7208bb4839b 0x11d406f41f392c6 0x145c19940df8a3a)) (q (w 0x96e2ed828c83eb 0x62c1c6860d07bd 0x96c62f883916e2 0x46c39082390132) (w 0x4c2a5866f1876 0x21e406f89930317 0x147406a845b05de 0x134c44c83111376)))))))) (q (q (q (q (q (q (w 0x98a11cc00103e6 0x147429687e3104a 0x1c0a12dc9b5083e 0xa443c38825061a) (w 0x2cc46c1823c84c7 0x9be009868d0666 0x26f425b84ef04c5 0x26a428e84e504de)) (q (w 0x133c26189bb1292 0x264c4da84d31132 0x1bac28b826e850f 0x1ac7be820719f2) (w 0x21e40c58eab0726 0x46c143825b0326 0x8e40788993032e 0x26ec000851d083e))) (q (q (w 0x7cc26988990622 0x62e4cf8013136a 0x21e4103c07d0421 0xa1e4dd823985de) (w 0x2264188800108b6 0x249a151c1f309a6 0x21e452381a3004a 0x360c25b837d0d02)) (q (w 0x1e0c3ef88591a76 0xec3b3837503c6 0x3e5c0dd89bd06ae 0x6c2c68dab0ba2) (w 0x407889930a96 0xc444dd89491352 0x7cc269889908ae 0x964cf818b0546)))) (q (q (q (w 0x1a9201dc3390655 0xe450285211ed6 0x17a4493881f03aa 0x26f437583b10d2a) (w 0x264c43c87210076 0x35422d80df05de 0x26ec4a489a90a3a 0x134c44c84cf0622)) (q (w 0x7cc01280010ada 0xee00989b5083e 0x1a341958d831f59 0x281420d418b8026) (w 0x1a542f4881f03aa 0x3c44c9818b137a 0x25244d4841f0076 0x226426783111376))) (q (q (w 0x26d42b681f309a6 0x2d0201dc0250002 0x1e1c13188250bd6 0x26ec11c80008317) (w 0xec26988990622 0x4b20f1c1f308b6 0x2b343f4837f0f16 0x4b6210806706fa)) (q (w 0x1e145248ac7018d 0x4b425b84ef0f02 0x11d4168807d10f2 0x134c44c89491352) (w 0x264c6d589bd004a 0x40f181f301e2 0x31e18889bb0076 0xc9c1bb830520a5))))) (q (q (q (q (w 0x130c4a480c7124e 0x36ac4de8025099e 0x78c0f980f11326 0xc444dd803b0002) (w 0x2b4c34484bc818f 0xaac0f7832706ee 0x148443c807d124e 0x36ac4de80c70326)) (q (w 0x252400080f11326 0x134c44c83111376 0x78c01d802503e6 0x342418781aa804b) (w 0x46c1f8403b8016 0x45443a807d8346 0x35422d82ef093a 0x2c26988930cce))) (q (q (w 0xc9c09340c78026 0x268c175891f02c2 0x266401d80331bd2 0x267449e83111342) (w 0x97a093c0250016 0x1a9442c8681148e 0x16646c68d450a6a 0x2f9c58984e501aa)) (q (w 0x32423484951a12 0x37a44d186dd0892 0x158a096c0130016 0x2fc432a8e190772) (w 0x36340f1c5d102c3 0x8c406380f11316 0x1b740968033163a 0xc4400089a1024e)))) (q (q (q (w 0x31e00980250016 0x434093c3b11561 0x259406a8d0912c2 0xc4400080d51a12) (w 0x2592096c0c7004a 0x37a45d241f39a1a 0x8e60ad810d1a12 0x2065a686430101)) (q (w 0x8e4720812712c1 0x7ce41b812783e6 0xec404081cd0e31 0x11a41ab80c909ca) (w 0x199c08f8d9306f6 0x2f9c68480eb0172 0x2c0c00984950892 0x222a040cde9159e))) (q (q (w 0x7cc040811f861e 0xc44000812d024e 0x2502040c0c7004a 0xbbc43d81a3044e) (w 0x49e24e80d5022a 0x1f443e412d88b6 0x199c005811505de 0x37a4009849d01aa)) (q (w 0x26e203ec12d08b6 0xdfc524412d9bd2 0x281456380af02ba 0x207c4118521151e) (w 0x133c20f869503aa 0x17a46a3845b01b2 0x1f41d882d5015f 0x245482986bc81b3)))))) (q (q (q (w 0x1de43c08861096e 0x7bc19387c313c2 0x2694175892503e7 0x130c03e80d9044f) (w 0x1d1a03ecd47099e 0x225444b8de9015e 0x134c22b807d02fa 0x2d02057c0f100fb)) (q (w 0xc141a180690a4a 0x207c732830d063e 0x46c1b686570f02 0x57c6508a01032e) (w 0x25344df849d05d6 0x130c22b86670016 0x254206cc291099e 0xfb422242399bd2))) (w 0xc94034814b14ce 0xa441a1830d060a 0x34c41f03de 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,968327252440162344),(1,1491011),(2,8744788132365145251892),(3,93694924242954495960981525),(5,2040039),(6,5172611201923062654972548013400116),(7,14631420108),(8,631416521395984781813470076980),(9,163),(10,119860593524871),(11,77077212075463598836686900),(12,1121528813467656399),(13,1139543212379906212),(15,2582850437636537098245),(16,1144053407936053374),(17,77077876509571710413684926),(18,1117010911598190645),(20,4828476134962264234462901205556925385846882309),(21,117112150016204),(23,1040457422299242536),(24,7527046289180872360080),(25,14227914836),(28,626470204172367430312216731793),(29,1121514519010263093),(30,139104865149073),(32,626472622171517529873849843745),(33,4888650045273899197649841059971124),(34,99134868993724749696901138),(36,4685936918815461326880),(37,9387480521103750007831844697439187859570768742393637692769442071660797970),(39,4259615217133407014784872632749628052252082220),(40,4169401056556021424148),(41,9408956451672380063796),(43,819741452166152208),(44,4686036006804833181781),(45,8855477608954795319428),(46,5192905997880718358043662117945489),(52,1961783632130455366274024929610360819007410706224299450400),(54,1080944184649654312),(55,9799016488),(57,633901773564013400615280984117),(58,9195003944),(59,9731907624),(60,648593671881523241),(62,338961118654153362133979080979182606688277),(64,8855405482633025191989),(65,572010484829167671),(69,4612140935321771155488),(70,119860593524838),(72,38387564173818284277743648),(73,1531277205459083332),(74,37783433377473435775156301),(83,9445872489157440684194),(84,5172611198900231597101911209214004),(85,106690655276233193636855816),(86,1396185709043703846),(87,338961118654153362134126672950570986676265),(88,767554863178799545422083964932),(91,74961592026247635802398852),(92,9798992004),(94,4868332955213120127281992664490120),(95,74962293128621573775433768),(96,1085494519158644788),(97,31132791649410708484202504),(98,9150670547930928742545),(99,968330001487994933),(100,1121518367436087458),(101,3579078225696647258134),(102,436896997912608776),(103,138555177050236),(104,842261101785809036),(105,7748474770410060284051),(108,188591534550595473042858868696779356218006979104645161),(111,74961333370975598322032681),(112,1918587496001439842308),(113,2535563671855190644012429787316228),(115,1144000627015204990),(116,10000425012),(118,87971467518004),(119,117108727062675),(120,454910295165706260),(122,10537312308),(124,10000310324),(125,117107988775046),(126,14295408692),(127,801728705139351604),(128,69218862224589580804358277),(129,117108525670452),(133,131956093886608),(134,1139547609150505044),(135,13577375657531822956585),(136,1237124),(137,15385147569556373119061),(138,16711868563),(139,9408807852129016610960),(142,49183585923077543432724233529443106820),(143,116558702215221),(144,38387564173825980859138081),(145,117110270566547),(146,1139536065151549495),(147,41875732719577831068768294496907894805),(148,1032506073101184551914123829333),(149,139104932995308),(150,1139547611029553264),(151,1148554810285105371),(152,140752589611215),(153,126034427818946618084982790),(157,15237582624166085378086),(159,14295908548),(163,16643440680),(164,38388006895679899986894865),(169,9445854497302543892696),(172,279245719435739153),(174,123624766480033544593907730),(175,9298113876332685008950),(176,5192923329041194570894813144981545),(178,140202162667718),(179,138552828133500),(180,118761685901447),(183,122609976574048),(185,11363649242107862130708),(186,1135034113918247005),(188,3800484172986658922516),(189,16710942774),(190,1135023664799686749),(191,314470925859569906832485195808),(192,972863841242325125),(195,7822239228153448603702),(197,436943164452586984370200815823246491820073),(199,9335174030109896794152),(208,633901168695811224612038705367),(212,72846340952475784269037701),(213,1035945022283628572),(214,5132046386646723830472230166593693),(215,9445818456959444779153),(216,3800466178930859606048),(217,8302034751047588880529),(218,1153045214162247840),(219,77077913330979720786182196),(220,1148550411231813792),(222,8322211925),(224,140754468831459),(227,1139547061341659350),(228,15033172055),(229,1878056576125411364),(230,1031446924644491461),(231,10470006837),(232,95118829854760),(233,136353871994933),(234,172882219972604730385514261118951102947360),(235,1121528813736173783),(236,1035927981531652137),(237,95118829854772),(238,125905692565556),(239,77078245453459833969107104),(240,125905155432500),(241,633901773564580930590830141481),(242,1026915284114505769),(246,6896281736338326593700355950043156),(248,90720447996037),(249,1416241616946047117142423931125223487382659113),(250,9408920468511067398319),(251,6896281739663130883595460829044756),(252,572019281996030039),(253,76473782543651415709163668),(254,38387896287285699708321854),(255,127005338427432),(256,9150562397210185998377),(257,127004801294376),(259,626472622171517529877071175721),(260,1040435979809603719),(261,819750800901324841),(262,126455045546025),(263,1117024664621449257),(264,136351656091689),(265,38388006967746293205286953),(266,1148544363515281623),(267,882795697455374469),(272,999912929481638033),(273,12544902944752088530996),(274,77380661420850671200747726),(275,22747295493268054016427935411544346432005885829161),(276,140202229817542),(277,12618969110134265290759),(278,31133455732201210788618281),(279,1085494519158989007),(281,127008090284239),(282,5839167517),(283,136904298946775),(284,139104932053059),(285,1139543211977121952),(286,102266259734690),(288,38085258954455229361668140),(289,1072164276793168497290850508841),(290,69521425955105634350530710),(291,1896059428286267400),(293,102763675765575525170003988),(294,77380661420850671200698583),(295,446469242895869996771437017549746372493318),(297,1873559574641508393),(298,30528956027997584833716241),(299,4095636594410694041644),(301,76473708756603098429202464),(302,115154353777909426801123369),(303,136904633532470),(304,38387195256953955764576297),(306,202317723713581),(307,12987070839973862948949),(309,16644276349),(310,8892312514568165326888),(311,42374274409554960094109099619465273494),(313,275399525375771354364642852286479352022333024349978653),(314,4169459613248996679725),(315,7047444454062500708488),(316,1126023616599310493),(317,9076838540038198648975),(318,10920981455022487576612),(321,77077212075463599038013581),(323,41210956462408543918952999388757434389),(324,122112945239815046927032358),(325,16912449588),(326,1139542662959653088),(329,911223011752837792163388792849),(330,139104395993293),(331,97318524297256),(332,10537279621),(334,97318390079528),(335,783720904035377307),(336,33853944789819433645621292),(338,609136020532996765649785241748),(339,1540282755446136839),(342,945882303675396962261567692846),(344,347129889829857169580109270034115824353321),(346,12550823988),(347,12013690932),(348,1153045214363582624),(349,534853873785721177942084698257),(350,139653479391284),(351,42374254127145053952688788499063029801),(352,571996308160118705792941793333),(353,77076954019223093321638038),(354,277332120254960645426268094510),(355,277331515718263861816842534956),(357,2515298598248603967193475201908780),(358,11074183220),(359,97867541938228),(361,1040449721154461736),(362,876598),(363,8377269068685576498975337391579191),(366,1477236208484007941),(368,572004987136761911),(369,1531271707766267924),(370,7261637493191042687327402715832418),(371,1499188),(372,1499176),(374,77075441197039722041581620),(375,3578974624214123978769),(376,2039848),(378,3394583760616229994504),(379,4612194980717128245333),(380,8052958443916356020440079561826310),(383,30528992813382848521510932),(384,9076816015442857910427),(385,1022603762376758858507896021054),(389,3800484190578979282985),(397,567611759503734255396903468784800263159852),(398,77077913371533558714646569),(404,7748766908019974302307960992096339),(405,9408920467960707399837),(406,1603420563820027972),(407,3137905),(408,105015642783906),(409,9408920468511067455663),(413,138550679355445),(415,1720444884026638369),(418,72845344589573134576918664),(420,876646),(424,5192928282312582760395846943146036),(426,1333091880732508165),(429,1396214299298816038),(435,115465624646365989057732711),(436,11953940565911115702276),(438,8377266582831528379438565226373161),(439,77078245480468785201938582),(440,74357424381469331945603206),(441,125358554316997),(443,38387453520365542569320489),(444,9408758316381741752465),(446,193520556818449),(449,9408879927867479441540),(452,9076883578784258318534),(453,9445872513349515485397),(455,614083548195143307568555794473),(458,2287643989510319243286),(459,549702807765550169408197017732),(460,589328980125787105439928926342),(461,77380661375799826956157078),(463,1540278906820091926),(464,8006823764683100635276),(466,12101573075742717452295),(467,37782843005071644082577424),(471,6493974569610130808872),(472,4685981958108659228713),(473,68917036291771181866229780),(474,15053020595190753755202),(477,626470506440724837014913581108),(478,9408924972111030395086),(479,5192928283823850728894325843427490),(480,9445746398265492471968),(481,64080743172415903786737800),(483,112710479151249),(484,1010196854899879905402200621122),(485,114860939934234693262360653),(486,1711436586065436741),(487,3800421130838347161622),(489,31133049903827740552118294),(490,126034501605920164077404172),(493,1085494519158907076),(494,15034138720),(497,1585320400987480096),(499,4685981958111746252841),(500,2150098843603716459575852614696964),(501,76473007717344430653481012),(505,1139547610023682263),(506,1842030525603495980),(507,77380661330763833635692734),(509,140204713058519),(511,48362825692783790661214249),(515,596752992993573569665619337352),(517,77078356133924276428013783),(518,1031444175261311109),(521,72846303851791264376848529),(522,9408979001008276611220),(524,1148550411231879325),(526,140204713058529),(530,508960090381336593),(537,38387453520386983515840553),(538,6004066187765873646367578333249577),(540,131956429430928),(541,1071984270166769830),(546,34156213151733582917926950),(547,314468810017979611403778146310),(549,1860043276523454502),(550,77077101404006355901227060),(553,138555176222816),(554,631421964071222995438592589865),(559,31133049957874784706830358),(563,80274080735364),(564,136903627808964),(567,123709353992325),(568,117111746961553),(573,8892253978219175354504),(574,1008924528325951541),(575,130870905833634631277518884),(576,224858517356590),(577,37480832969660159737864238),(578,120407261946004),(579,1148554810352247000),(580,9371900838335818244189),(584,13208377720165357707305),(597,4685981958111276490793),(598,1085487370991141009),(599,3023159),(600,881490083247265448577141743657),(602,8523395679932774629508),(603,53171695959888906963222652252062130217),(604,2150173129678328833665702167805968),(607,139654889193525),(608,118208037281844),(613,15385039471619370033193),(614,8302007724501015724182),(622,1753174),(624,54504352029562670621589363097424175112),(625,8412674679791645073460),(635,311992929976338370547801489474),(637,1139537164662710374),(638,123709354033204),(640,14430150708),(664,1148538315932745878),(665,30528513261094473681895444),(666,126039962567257065372590100),(667,16912449632),(672,4685981958110806417416),(674,7748326147773932134452),(676,77077913128302342915104820),(679,1153060607123234868),(680,1819512527802261548),(681,9076838533990616522902),(682,9408623198495906701364),(685,9408807865323961450646),(688,1148557008502497332),(697,4612235513112969232461),(698,999917328870719671),(699,9335169525961050398893),(703,8302007728900203405472),(704,123709756710964),(706,1878056575655616589),(708,999917878962176183),(711,633902378285772162791220944948),(713,9372085527150213128245),(715,126457864577158),(717,6715317451105015078933),(726,1035890043883544624),(728,12987079847173117673559),(730,13245334270803194994789),(738,1031422182813761588),(739,15436669071),(740,37480832969673354212917292),(743,37480722248663321169739820),(751,1139537163924963430),(752,2039860),(753,135802438246557),(754,5839167541),(764,9408947487359112798260),(765,32039670540121858879045636),(766,13503584176538181550126),(770,1148557009375387855),(777,1144046262788145326),(783,102815344263220),(784,1116972981668618372),(788,9445818456959444689053),(793,4686022494356817502249),(796,279802257308662908634049880069),(797,76473450434695294607851575),(798,1022632168001088806074351689766),(805,1909593318791725106),(816,1108007568553951430),(826,9408924972111030304974),(830,572017632728244262),(834,138555176222774),(837,102762605791365006471888902),(842,13577375657532226019369),(843,7859020123015071555636),(844,218259904036963),(846,32644797613767974040444964),(856,4685981958108659228710),(857,16711901399),(858,1013427024684040328),(864,34155954870293305429254226),(867,123709353918621),(870,1135032458745126981),(884,10256777044790457065478),(887,1540282755446136851),(888,3481897),(889,1769950938648330244),(890,1148550411634647175),(891,1787965337157812228),(892,2150175606465101724096830399414301),(893,114358941220999),(894,1823994134176776196),(895,3318039),(896,1842008532686258180),(898,1878051627853185044),(899,138555175993397),(900,38387564223370526038982704),(901,4169459609947844509728),(902,1769972931565568044),(903,3547445),(904,138005219909847),(906,1148555360443424943),(907,3318029),(911,4169401036213244305413),(912,783715406141620369),(913,3252501),(914,3186967),(915,139649050722388),(916,140204443435061),(917,140754468831411),(920,1085469776657268881),(924,4612194976317135200273),(931,9371648620261259255829),(936,923346236244992148),(938,3547433),(941,1783483730447679532),(942,14942340130748496445506),(943,1819512527466643500),(949,140202833797267),(950,108209781791927237838544937),(953,1531277205324800019),(956,3547447),(957,12987079838376621506589),(965,3547457),(967,3252549),(977,1031443076219510932),(979,14610298737421724516418),(982,1121518367436087446),(986,8486204891529061244949),(987,3449173),(993,1396185707164639270),(997,140203907621009),(1002,1085497268072390820),(1010,3514721),(1015,131951194325124),(1018,15385071001765033975876),(1026,3481959),(1034,12654930343813439741990),(1042,3481969),(1048,9445872508950864920789),(1051,16912711733),(1052,136354073264332),(1054,38388006882169101574660118),(1056,1153060607325020308),(1057,1657393389933207569),(1066,10738704531),(1073,508960090515554321),(1087,14021056788619625930829),(1117,15101255878),(1118,9408979020804720935127),(1123,314474552821487180410968883246),(1130,76774980719650129333895310),(1135,118761551274131),(1142,8818584112558756855958),(1161,1148557009711145135),(1169,279807395833728110513388732462),(1174,3800443658184346435652),(1175,3800421137435886804999),(1183,1139547061274640608),(1189,136349240836228),(1191,10537353364),(1208,12581143367518601535526),(1223,1531277205324841037),(1237,1031443076219117701),(1250,99143944944950097314693188),(1253,1540282755446382614),(1255,1148557008301678808),(1256,1585336894333091919),(1257,6896281736338326593711902633803780),(1258,3416421),(1259,626466273170921565791928369300),(1261,6896281736338511092681136326983686),(1262,3383639),(1264,3383607),(1265,3416445),(1270,1720444883154198590),(1271,1139528367697477686),(1274,14093884496543895789647),(1275,138003206545556),(1276,9445872506201884500116),(1277,140204713058509),(1280,140202229817554),(1282,3383679),(1285,981885336094474395),(1286,140204713124076),(1287,8744711522236567945300),(1288,118761551110277),(1293,17181958397),(1295,3137889),(1297,3984960646211910934569),(1299,426024),(1300,139104395993301),(1304,436896997912608790),(1305,3416405),(1306,29319919527918515348176916),(1308,68007870329103000978653317),(1310,1153045214162182304),(1312,1139532766214004893),(1313,8377269068686499480202566817071126),(1315,1720444884831944759),(1316,123314344747336099095494722),(1318,17114833121),(1319,1531305793096949842),(1320,855770251199168654),(1323,999885439275024526),(1326,67405252188283597323616392),(1327,136349441753140),(1331,262470492037476332793191841836),(1333,123314603042287727034376258),(1335,3579091732649252093984),(1338,140754468872397),(1340,126454307012661),(1341,122113314206249756458745885),(1343,30528992889958886600376340),(1346,117111143162004),(1351,3383655),(1352,1531292599561445461),(1354,16980476083),(1357,1153061707440652496),(1358,38387564232372776082063408),(1359,38388006967750141495722032),(1361,115465033918152339079282710),(1364,15348254081408953876528),(1365,1720444885033271351),(1366,136903425425460),(1368,136903425425462),(1370,1396185707164614694),(1372,2287612460464636952584),(1373,42207532655818064223487422742362464392),(1374,628941247698974383220416757902),(1376,3449175),(1378,1724930340168548422),(1379,3449161),(1380,2892105),(1381,3579082725450534092808),(1383,139648446742581),(1385,38387896201690914952200230),(1387,11806488217656794357777),(1389,3449129),(1390,14093884498192760496183),(1399,1396149973036736550),(1401,38387896215219308503482400),(1402,76774980719648480066453646),(1403,2695479),(1404,26297162157932335384018966),(1405,100066027552821),(1409,131951865233461),(1413,67102135271651103778979985),(1415,222108462727197),(1421,631425288912419899384035377314),(1422,1153060609002422434),(1427,1108005919353659542),(1431,1540300898462031959),(1432,9408839379524223475862),(1436,1026920776303419446),(1438,102815075901580),(1440,1657386792661942313),(1443,34156139337732942207516704),(1444,34155881083315910609518624),(1445,77078245480472634096861318),(1446,31133566403653505653219348),(1448,1157562001888608368),(1450,140202431127709),(1454,3481929),(1456,720662261975359621),(1458,74357461319989076585472166),(1459,136354543165644),(1463,1148557009375445154),(1464,1286291),(1465,1031444175731146949),(1470,117661570228358),(1472,8560320698775009263749),(1474,139104865665236),(1475,9076811514592278274198),(1476,74357719601440902302318798),(1481,7748434238013413949587),(1485,594278926303732229409510375560),(1486,3579082725449997352992),(1488,8892267488468502978696),(1492,1139547610023633044),(1497,9371918884076046499893),(1498,16644276277),(1500,594278926303732231058777817224),(1501,138553766740021),(1504,32038969428721473016610820),(1506,11437553339481138307113),(1507,77380144799411771631329440),(1508,15975119085003753037832),(1510,508966136084504593),(1513,4685909891718528278550),(1514,1148550411634614491),(1515,34156213174254881468710950),(1518,1148557009912471759),(1524,72846562295392469364818062),(1526,6420241645858012242068),(1527,1540300897656692758),(1531,77380661366797577248817318),(1534,38388006967749041380261936),(1538,117661570228367),(1539,14905446623357811671084),(1541,11437553313092724973609),(1547,999919526551462038),(1551,1139547610023649437),(1556,1720444885033402430),(1561,7674566190327542120583),(1563,140204444491991),(1565,139102919516317),(1569,38388006895683750760792096),(1570,4685909893919564873760),(1571,1396163717401862163),(1576,11843949243473794302000),(1578,53171412006152339592386521243599503389),(1579,77380587588826829847502996),(1581,13208332683067693391913),(1583,136354408882380),(1596,17181941979),(1598,9408965508355497582782),(1599,136353871487108),(1600,14094708658021262041135),(1604,307042983687519092713074475052),(1608,13208332683068834242601),(1611,136904230830134),(1613,1612345298024325127),(1614,512560070679870683213390626860),(1627,1585320400316006429),(1628,108312969494662),(1629,1441221702901375008),(1631,1333088032240345093),(1634,122113314174696520581120029),(1638,140204713124081),(1643,8892262985418631422092),(1644,17114833137),(1646,1819512527466668073),(1650,16624501118823952294346760),(1653,1139540459775164578),(1654,1932097572630560800),(1655,31133566412661804285370376),(1659,62871780364736985262334088),(1661,1153060609002873019),(1662,12101573074643205824517),(1664,1585320401457242144),(1666,122408425186410819356295234),(1667,119688342092277903713206338),(1668,136903627808916),(1670,136903627808925),(1672,1080987069898653895),(1673,1585335794821480477),(1677,14647106643980540108804),(1682,1589797059492626440),(1688,69823657410009289765077124),(1690,923325895078477969),(1695,1589840495839526974),(1698,130307430326404),(1699,67),(1703,1117012568382750917),(1708,1148518522240155798),(1709,1477234008655208465),(1710,1153060609606852813),(1712,135255031472338),(1715,31133418946813199999303688),(1716,14093884491596093481054),(1721,508966138031079441),(1725,1661881594988331040),(1726,34156213124709237045723168),(1727,7932955736241568268438),(1729,139105000005805),(1737,9076770979996407218326),(1741,9187527987483609169974),(1749,140204713058533),(1759,9445881505701805949078),(1766,9445881521099398504670),(1767,17114521813),(1771,3579082718850914066440),(1774,7563885732483294199953),(1777,1396163716931960851),(1780,17114833145),(1782,1148550411634647238),(1784,9076770979996205965462),(1785,15385147574503101579341),(1787,13503584176538181550119),(1789,1441205211233591313),(1791,732948758531360015135107252228),(1793,1720444884832075831),(1804,9335137996365948010660),(1810,1396185707164639254),(1816,9445746394416664018972),(1822,14564368470),(1823,118761551708317),(1824,14430150813),(1825,986407079945396372),(1826,1130525566757953671),(1828,8892344075504450117792),(1831,1148555359436914863),(1833,9445872495206566863053),(1835,1153045214162190493),(1838,77380587615853929934930086),(1839,549711270947254737214635131022),(1840,2695489),(1850,93702007797182400056147986),(1862,193520556802065),(1867,2576128491667288936085707345477676),(1872,9335174030110970544343),(1875,9482747966750479745108),(1876,1121528263174127700),(1877,136349979156614),(1881,1148557009912447198),(1888,1477234009930588228),(1890,1067448230181314708),(1892,8191327264454791561351),(1894,125354795368501),(1897,8744770122914773704864),(1901,1148550411634647206),(1903,9076870068535266394247),(1905,11437445230550093045801),(1911,38387195256937462955900969),(1920,1585329197751713884),(1924,10773132750418941878293),(1928,224857241853998),(1929,15237582618667923464254),(1932,33249260523574189116170278),(1934,37782842978067640652152878),(1936,1657386792527724585),(1942,14647034586384019038212),(1944,262474118076930293647676858374),(1949,972863841108107399),(1959,1657386791655301168),(1961,1531276106215891012),(1963,1531279404482338836),(1964,136905304703030),(1982,7305658333200229924999),(1984,119688268305299409180672066),(1994,139654687866934),(1995,1085497268072390852),(1997,9150512897201670430868),(1998,1878056576125411410),(1999,17614218290707897049534109230584750124),(2006,140200551743650),(2009,222108462784558),(2019,10804756496),(2022,6494042131851214160008),(2025,7010550964266418225297),(2026,9335178496322370248852),(2028,4685936921012873895977),(2033,32039855016569794759639046),(2035,14093884496544566591535),(2037,15385048483766427336781),(2042,16980476123),(2049,16644235396),(2051,1117016417277452433),(2055,140204377366732),(2062,4685936918815998140457),(2064,4169419077552741957661),(2081,74357830281905344559440047),(2092,2535563671855448907461402672087084),(2094,16913465397),(2096,9150670551779823460556),(2099,9445818456959042035872),(2100,1153061707440652445),(2101,986376289861664908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749243 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29220a5c26903b1 0x11142f685eb1e22 0x2ee40a58f7d06f6 0x2e40358169012e) (w 0x1a40c9887d0302 0x147420f81150316 0x26c424e82910016 0x24ac08d819703de)) (q (w 0x36411c82eb1bd2 0x1a626184cf015e 0x1a6034812d136d 0x1c3c50282ad02e5) (w 0x2a745a0882b103e 0x2be1488d0514d6 0x2bc1a5834714fd 0x1d7c1fa870d0efa))) (q (q (w 0xc1413a8f1903d6 0xa442f481c30a8e 0x12dc502833e815f 0x1a540c5881f03aa) (w 0x133c05785e9083e 0xec416a80af8986 0x3666a3806900fa 0x1a406c8945044d)) (q (w 0x2272034c4cf0986 0x225444b8de9015e 0x1f4034817d110e 0x4040845709a6) (w 0x1a606380250622 0x1f6686810d12c9 0x288c77783d10905 0x2c7412c807d1562)))) (q (q (q (w 0x34244b286151d4e 0x582040c01301aa 0x2044ac8a0f0b32 0x25947538b1d0462) (w 0x4c30a80d51a12 0x245c3b88bc48103 0x259475382eb0a6a 0x20403e86151a1a)) (q (w 0xc4401280c700d2 0x734234407d8002 0x2064b289950192 0x25944ac85991d41) (w 0xc4403e849d1a1a 0x3b3203ec069004a 0x2be24e8ea10b32 0x2bea040c0130102))) (q (q (w 0x34241ab80d505fe 0xbac08f854708d2 0xc44000807d0102 0x1f603480c7004a) (w 0x20636e859903c5 0x70c5a686490a65 0x130c4c680728193 0xbbc02b40d9899e)) (q (w 0x4367ec8b3901e2 0x36408689b100e5 0x37a475082eb0b32 0x127426784c30dba) (w 0x7cc4df40739a8e 0x115c175848702be 0x351c24e84cf0986 0x32206cc073135a))))) (q (q (q (q (w 0x3644ca86cd024e 0x3f640c3407380e6 0x37a424480af05d6 0x1f422b807302fa) (w 0xc4401280c700d2 0x13ec4be40018002 0x3c2168e56804b 0x2047ec897a80d3)) (q (w 0x1274175818f1236 0x37a400580251312 0x4c36e8b1d0462 0x641f9806880e7) (w 0x1a636e80730932 0x1b405c80370179 0x1c840b683af029a 0x21414e82310332))) (q (q (w 0xec464b40378026 0x1b46f4898880db 0xbc44c1800b004a 0x1aa2034c00100d2) (w 0x307c03440738342 0x3a034c0010e0e 0x3a03ec429085e 0x2061f98019052a)) (q (w 0x2212042c47d12ad 0xe2a057c8970762 0x4c41f9846916e6 0xec401940c78dbe) (w 0x2040638ab112c2 0x30dc5678085106e 0xeca042c2f1010a 0x260a063cea10b32)))) (q (q (q (w 0x37424e80c700da 0x2c4be898908a6 0x137c2298de905e2 0x137c71840c7911e) (w 0x2040078453085a 0x127400c86e3046e 0x14140394019818e 0x127400586df07e6)) (q (w 0x137c17580ae80e7 0x64063807308a6 0x1a9200cc00b14f2 0x5e44cb85db0e22) (w 0xbac098800f1256 0x137c22986df07e6 0x6444e87471346 0x31c61b86670016))) (q (q (w 0x4034808505e2 0x1b6c314800e8033 0x9e2034c19b0372 0x2062278b870c9a) (w 0x197c08b86ab0dc9 0x4172042c5890cae 0xb042cb8e450d56 0x3c2168ed3010a)) (q (w 0x14ec2bf8081200e 0x141445d811b0a7a 0x21600981a50936 0x2ed40008019130a) (w 0xc5c4dd40018032 0x171c2cb80b48033 0x31e14b8fcc815f 0xda2064c5e903f9)))))) (q (q (q (q (q (w 0x102452e40d9804e 0x1bc45ae84e081bb 0x4c14f8030821b 0x11041ac82c68063) (w 0x278c23084650d42 0x8346bf411f9466 0x49e2e385750cbe 0x34c2096c0130479)) (q (w 0x4c2a441318026 0x5860098cea82bf 0x15520b6c0130661 0x4c05341738026) (w 0x5e60098bec814f 0x1c820bec0131615 0x4c20941878026 0x63e00984b48317))) (q (q (w 0x2c6a0d0c0131f59 0x4c39841b98026 0x7560098382839b 0x420f1c0130575) (w 0x4c17640118026 0x7ce0098b6e83d7 0xe5a054c0130151 0x4c1df41fd8026)) (q (w 0x89e0098434841b 0x43a009c0130899 0x62211bcc0b095e 0x171c52b4127824e) (w 0x46c228814d0926 0xfe47be894a8473 0x53413b80bb00fe 0x8840c18af511aa)))) (q (q (q (w 0x46c0cb85150136 0x31c59e80a68307 0x1dc0c18839010e 0x26ec0f388791876) (w 0xc9c18886b1084a 0x65c4de8001124e 0x267c4da82e9176a 0x12a11ec6eb130a)) (q (w 0x13a443c87a70ee6 0xe94746896305f2 0x424b89d10a4e 0x107c5da89a91292) (w 0x1d543c583b1124e 0x2b1c4108a331056 0x1a5441487e51046 0xb942728d688097))) (q (q (w 0x12c181831f024e 0x249c40f8a8f140a 0x46c11e83b10d2a 0x2ed44de85e9032e) (w 0x12e4c289b5133e 0x2cc7558177129d 0x21e4141829d075e 0x68411c806f084a)) (q (w 0xcac08d8517063e 0x26d45da8001032e 0x2ce4c2804b0cd6 0x2ed419583370421) (w 0x2742025c04b0166 0x20e2059c9f5143e 0x78a093cc5f182e 0x7da0bbc2a508a2))))) (q (q (q (q (w 0xc9c3e18049000e 0x8e6168821083ef 0xe141bf8bc90265 0x3a3456587e90fbe) (w 0x19c210828f0326 0x21e41038bb4847b 0x417400089a9047a 0x1de451981f6840f)) (q (w 0x2fc29787e90fbe 0xc444dd80411876 0x74c4b182e9124e 0x2ed44d4800108ea) (w 0x74c103896283ef 0x74e4cf89bd03ee 0x30ec48980a71071 0x417433586050da6))) (q (q (w 0x65c08d85171662 0x261402581d3176a 0x264c2e88ff48097 0x2160428bb4814f) (w 0x184c72e404b8096 0x80c02f80a1013e 0x19bc09e8eab0726 0x31c068812c813f)) (q (w 0xa740e880bc818f 0x20e203fc07f018e 0x145433040bd9bba 0x11440a680bd071a) (w 0x21e4169807f1296 0xba44938327084a 0x30ec4da89850cde 0x249c1938424817b)))) (q (q (q (w 0x403b82e910f2 0x12c04f80bc81a3 0x45da81970dd6 0x26144da89bd01a2) (w 0xb4c43c409fa0ba 0x249c7558327084a 0x65c06882e9028a 0x2ed400089bd013e)) (q (w 0x27e4c289b50096 0x28409685770029 0x14c40fa85171662 0xe4c101805f0726) (w 0x17e09e8eab0272 0x3e6a05ec1971769 0x61c43c40d18ab6 0x4b4068831f084a))) (q (q (w 0x40fa85171662 0x26d44c2804b176a 0x27c0258bb500be 0x51202fd05d017a) (w 0x65c0ea80f300ea 0x12c5da809f00be 0x11c798405f8236 0xd0c7128ab51902)) (q (w 0x1f743c58779140a 0xc1405f852f0fd2 0x26ec0208c3b061a 0x44de83270622) (w 0xaac2b68bb51352 0x10602582e9124e 0x4172023c771000d 0x1042ff8517117a))))))) (q (q (q (q (q (q (w 0x106025805f130a 0x28cc00381ed15dd 0x14bc3f487df0ef2 0xa4a003c41f0122) (w 0x34fc133405f904a 0x299c682812080eb 0xc147d9844106b2 0x28cc186846108ca)) (q (w 0x1f8c2f3810c8123 0x19c0c98e8d1afa 0xa3204fc291083e 0x2ed411c89270072) (w 0x264c2a5809f10f2 0x26144da84750402 0x4174000804b0cde 0xffc01c8992817b))) (q (q (w 0x4c462f80870d5a 0x258c08d81970302 0xe65da804b1c82 0x35cc04f85b90381) (w 0x844337803910f2 0xe6000804b136a 0x75432f8181022d 0x2fe08d81971402)) (q (w 0x2fc375803920b9 0x26140258bb50422 0x49a01cc041017a 0xa1c23240bd8236) (w 0x3e5c23f83570f7a 0x174449381bb137a 0x264c0d6801b1b56 0x104025800108ea)))) (q (q (q (w 0x258c34d81970072 0xe64c28bb51c82 0xe44c280df0081 0x41745da8e4112c6) (w 0x6840fe4039810a 0x26c419380c88083 0x12e2d485af05aa 0x2682042c2f10071)) (q (w 0xec45d940bf8622 0xee224849d0076 0x28146c983670f59 0x1a5440f811b151e) (w 0x199c005892b123e 0xee01d82eb093a 0xf1418285cf04a5 0x54078830d0122))) (q (q (w 0x5dc05c80d502d2 0x21d408d86b30302 0x109444980071f8e 0x8dc1938311061e) (w 0x11d44cc89a312b6 0x45424e86670016 0x1f72003c41f1a8e 0x149c51a837b0896)) (q (w 0x23540a584e51efa 0x1ac04b819d1736 0x5dc07380d502d2 0x21f40ce830f113a) (w 0x7bc4b3811b047a 0xb44003804b0762 0x107c005849d0cce 0xbe468340078076))))) (q (q (q (q (w 0xe9429389d1131e 0x281456387e50652 0x208c4148a33151e 0x107c34a8821103e) (w 0xb54558817b1f2a 0x1274333803b000e 0x1b44c440079a8e 0x1e005800712fa)) (q (w 0x46c282819f0489 0x12e0cf81b48077 0x33a036c0730071 0x1b603680918622) (w 0x1b400340c98072 0x1e0008039010a 0x60406a824b0171 0x68c4b0811b02ee))) (q (q (w 0x21dc18788971c82 0x17cc519878115ae 0x2ad41bb877113c2 0x199c15581ef064e) (w 0x2c4ce8115093a 0x26e44c18f59134a 0xe400080070192 0x1b441264007810a)) (q (w 0x5da036c49d0d1a 0x1a2c4b240c98236 0x87418882c900c6 0x1ecc2d585eb04fa) (w 0xdec1b684450e96 0xa4408d82290a2e 0xc444c340d183de 0x1b46e780bf01a2)))) (q (q (q (w 0xafa068c00b093a 0xc3c28b8fc70622 0x2fc55882d5047a 0x2c068806d1b9e) (w 0x242068c0d1192e 0x127400580d10816 0x1b418889b68123 0xe400080070122)) (q (w 0x1b7453a4007810a 0x11b407b883700db 0x11241b88df1002a 0x46c24e86670016) (w 0x11c07840158d66 0x262c4ad81c30396 0x8b431f8ad2808f 0x123424784e506f6))) (q (q (w 0x78a042c1ef0556 0x25647668873149e 0x1e0421e876d15ae 0x21451986f1100a) (w 0x3b8c3b8877513c2 0x11e23a8327008e 0x166c4348fc702ed 0x3c411e830f01aa)) (q (w 0xb5448f89171b36 0x1274333800b008e 0x20041214047822a 0x265c25884cb0ffa) (w 0x268c4d889671256 0x18540058599008e 0x11e00a811b05e2 0x2140bb843d149d)))))) (q (q (q (q (q (w 0x28cc41b8fc710f6 0x26b43b8830f047a 0x2fc1888ee312ca 0x3a8425f833b064e) (w 0x1274333800b008e 0xbac00a811b05e2 0x1274371804a802b 0x3dc0e78452808f)) (q (w 0x1eb40b7846d00da 0x5408d849d0892 0x246c130897a80db 0x127475082eb0b32) (w 0x255c383800b12fa 0x11c4c482f100da 0x1b66e78015802a 0x1ed4042c1a30191))) (q (q (w 0x954078887501aa 0x2c333895b1316 0x54178848700da 0xc7c1164091893a) (w 0x145c11483f706f6 0x2c6668bbb0a8e 0x5417884870dae 0x21a2048c091093a)) (q (w 0x95406a859b010a 0x2c333891d01e2 0x127400a82f1090e 0x1ca403680911562) (w 0xe4003801505d6 0x3641d640018002 0x208c3aa8ac7043e 0x1e8a003c6231056)))) (q (q (q (w 0x403c0f940158942 0x1014602403993f6 0x7bc1e9406d957a 0x195413d40858556) (w 0x23a048c6691c9e 0x1ada047c5db0bba 0xa6405b40c9958a 0x19641b740b796e2)) (q (w 0x3df45b887ee81a3 0x7fc05d8bb907f2 0x67403b807f052e 0x3dc10881870132) (w 0x41443c830f1132 0x7e45e98863133e 0x26f419382d109da 0x44ba89bb170a))) (q (q (w 0x3cc203fc51d136a 0x3c4c1a187c3050a 0x1fa43ee878b0ef2 0x9b443c819306fa) (w 0xc14077848500de 0x1fc19384ed061a 0x2e1407b8bd30212 0xc3c44c81971376)) (q (w 0x26f400089751352 0x1fe18882d10422 0x294425d8b650a35 0x81404c817d13ae) (w 0x5b40bc887900da 0x1ab412d8ec50326 0x267c33886eb09da 0x26f40cb811903f2))))) (q (q (q (q (w 0x3dc28e8975136a 0xba418889bb170a 0x1fc493830f1132 0x3ac07d406d8002) (w 0x37e03f814681b3 0x39e03384211acd 0x2aa038c0710c41 0x10840c9837d051e)) (q (w 0x5c443c807b00ce 0x26f427681970316 0x37c036807f124e 0x26ec5c280f712ea) (w 0xc3c44c80010622 0x2ae0c980e680f7 0x1c40e683351575 0x3bc0b5814f030e))) (q (q (w 0x2e1407b8119032e 0x1ec4cf80ab10f2 0xc3c44c83111376 0x13b428e806d01be) (w 0x249c0008975137a 0x55c096406d80fe 0x6240c288390132 0xe6203dc19d0442)) (q (w 0x2401780a30c1e 0x23c41c843902f2 0x7ec20a80b71d8a 0x65c28e86ab02e2) (w 0x1b434684e51482 0x22640008b8501ee 0x3f540d04009861e 0x2e1434680f70012)))) (q (q (q (w 0x2264000819700da 0x31a004d05d061e 0xf401b80f70506 0xbe03b8197170a) (w 0x7ec37e801d011d 0xc34355855102e2 0x26a44a4887910c6 0xa9c37789b5032e)) (q (w 0x3dc036868d12ea 0xc3c44c8001170a 0x403c04380c680ff 0x1dc0178037011f) (w 0x14745c280f700fe 0x4493819700da 0x4174004830f1132 0x107c29687dd13ba))) (q (q (w 0x23a004c009136a 0x2e14017803701ee 0x21e482e8077032e 0x403680090326) (w 0xba418788990a3a 0x7ea017c2110013 0x65c08c81df04de 0x3dc346851d09ca)) (q (w 0x35641eb8a84806f 0x2e6c0438269016a 0xdbc04c807106f2 0xf40c38123066e) (w 0x96c0c6819310f2 0x3dc017866d006e 0x40368b850d1a 0x2418788990a3a)))))))) (q (q (q (q (q (q (q (w 0xe482e4009a0ba 0x258a004c00900da 0x401c21b402f8bca 0xde2a18a3d1ca6) (w 0xae42a18a3d1a9d 0x1bc80186b48073 0x1b9409288df1356 0x69449380010072)) (q (w 0x26145da86c70942 0x1b5482e406d8012 0x244c284a120d2 0x25d40178bb500da) (w 0x28a400c406d8002 0x1de004898500da 0x2d9c83590610a75 0x694250846f006a))) (q (q (w 0x1ba01ac0f70d8e 0xd480186b511be 0x226400489850942 0x253a01ac06d00ee) (w 0x1b6285806902a2 0x44ba8035005d 0x1be108803585d2 0x30a03bcd1b1f01)) (q (w 0x244052407f8702 0x2cbc7f14087809a 0x10fc4b8881508ba 0x1fc4cf408f8702) (w 0x2f542078067051e 0x1f2c034853f10f2 0x267a034c50b0db6 0x1b9443c85410b26)))) (q (q (q (w 0x25d4091803900e2 0x6944de84a1136a 0x244c2806f0d8e 0x46435a80610002) (w 0x244c2830f1132 0x282a01cc96300de 0x26604b82090216 0x3640528e43200d)) (q (w 0x128429d84cd0132 0x4640cf81850312 0xcdc22a81890122 0x40cf81190a16) (w 0x244c28039006a 0xda01ac96300de 0x69482e86d5139e 0x258c2508039006a))) (q (q (w 0x25d42f28009130a 0x8ec82e40358002 0x261401a8bb5034a 0x44ba802f0012) (w 0x224c0fc889c8013 0x7e4438402f912e 0x21bc43b887510fa 0x2c187802e806b)) (q (w 0x72400084dd0012 0x246f4800109ba 0xde1788008805f 0x10da017c02f106d) (w 0x150c51e8e5300fa 0x12945d481370572 0x400585df0073 0xe2037c0090dbe))))) (q (q (q (q (w 0xff411240398dbe 0x1a342858a9b1d66 0x27bc1d884a50042 0x1b7c178806f0072) (w 0x428e800908a6 0x22017c02f0622 0xbe581802f05d6 0xe60058bd304bd)) (q (w 0xd448f832710c5 0xe408281e305d6 0x237c36889a309da 0x6ac2518e3f1082) (w 0xf740ad80090016 0x2201ac02f0002 0x207c31240399f2a 0x1b445068a430b72))) (q (q (w 0x21401c86630d1a 0x241c081f9083e 0x17b45e0406f8522 0x1fc083844500ca) (w 0x351c14881ef0212 0xe204cc41f0702 0x16b403780991bd2 0x1374005803503f2)) (q (w 0xf7401b82910012 0x21434240358002 0xe600589a10702 0x268401c80990d09) (w 0xf7401a89ad0016 0x400484dd006e 0xec46f48020806b 0x25942ef8ab1006e)))) (q (q (q (w 0x13740de800b006a 0x249201ac0010012 0x2d4417882eb203a 0x258475480f71082) (w 0xd44ce8983136e 0x13740de802f0016 0x2ea201ac0010012 0x54a01cc0cf01ee)) (q (w 0x4bc346800f1aba 0xbc41d880210cc6 0x129455881a5147a 0x9436f803912c2) (w 0x6f401a851d019e 0x24005800109ba 0x3a010c311005e 0x419c15c83c1178e))) (q (q (w 0x4ac0044025893e 0x322017c0210ba2 0xd627985f3070e 0x27e42398a111a89) (w 0x6ac0178197028a 0x2f4c18781051126 0x8436e82eb123e 0x2c251800109ba)) (q (w 0x2400580bf0012 0x407402b8afa805f 0x426e84ed0156 0xbc188800905d6) (w 0x4074558402f806e 0x24017800b12b6 0xbe00084dd006e 0x17442b2864f0cfd)))))) (q (q (q (q (q (w 0x24ac18589970b32 0x18545a889bf05d6 0x268c00084dd0042 0x259c25187270016) (w 0xdc01783110012 0x2c50d89a0805f 0x24010802f0dae 0x2f7400740398622)) (q (w 0x15e36b89fb1062 0x2425184871776 0x24a2037c021005e 0x1bc185831100ae) (w 0x426e84a305d6 0xdc004802f0042 0xc440b340578072 0x2ac418589591b56))) (q (q (w 0xbc01b803900ae 0x426e80210012 0x1b8c0cf8024805f 0xbc1ee80090042) (w 0x18ec38340258002 0xf74012895b1562 0x84004800b005e 0x426e85e50002)) (q (w 0x27140ae87948003 0x3414680875c8013 0x860c88cb70ef6 0x3732012c4d50791) (w 0xef42138507041a 0x34d4007402f8db6 0x45134037890a 0x15e00085e08073)))) (q (q (q (w 0x1aaa037c0010a01 0x32e2002c001000a 0x3b432686031dbe 0x43558161032e) (w 0xc4c1838c9c810b 0x20e409684d7098e 0x1a04347869115e6 0x21444c81910d56)) (q (w 0x30400d8f9706d6 0x351c4cf858d0a96 0xd2419385d109da 0x6e0008039203a) (w 0x249a042c00105cd 0x15c00d809985ce 0x644537401b8002 0x153c4cf8899057a))) (q (q (w 0x1bac148841f03f2 0x1abc28e8039136a 0x1784000801b09da 0x36ac4de401b8002) (w 0xa0a051c01b00ae 0x34d40b8803d201e 0xf6000819d01fa 0x2d1c18983070df1)) (q (w 0x147449f40a58322 0xf444c80a50b72 0x19c2f585ed10f2 0xe040f7807f088a) (w 0x107c14889a91a8e 0x249c05189b50072 0x400d89bd05ce 0x177438a80308157))))) (q (q (q (q (w 0x65c20a803d1072 0x1a3407e8b550d56 0x182401540318002 0x68409680230bf2) (w 0xccc49f8d830bb6 0x1a3428e825b09ca 0x64400086690a96 0x267c33480311132)) (q (w 0x6c01c89bd0156 0x42f084dd0146 0x11b44fb80048037 0x6c1ee84a108e6) (w 0xa2c037800101fa 0x17140b940058002 0x154a00dc65f0e2a 0x17a431940238cde))) (q (q (w 0xc603784dc8057 0x31201ec0010d2d 0x23540a88ba108f6 0x28e0ce8a5715ea) (w 0x73421d82270bc5 0x17406e839104fe 0x1634060803711da 0x67404b80a30002)) (q (w 0x407e803d00e2 0x40f0810080bb 0x1b9c168805c8157 0x1434d86af0a3a) (w 0xf403880ab0172 0x3c8202ec00101fa 0x26d420f85b10d3e 0x344c4cf889900ba)))) (q (q (q (w 0x1d5441287e5203a 0x217442f8879020a 0x2b740a4883d10c2 0x17600284ed064e) (w 0x12840d28b670a75 0x1604007842704d6 0x3f43d180050002 0x402e81c90942)) (q (w 0x2fe18b8004816f 0x30e25081a51479 0x1b9406180bf1131 0x14357869b016e) (w 0x3f43d18581001e 0x402e81c90942 0x12b202ec0390062 0x2e403580a908f6))) (q (q (w 0x57c0068111007a 0x45aa819701fa 0x1a84240802480d7 0x6e412c86370b72) (w 0xfe45a5820b0d02 0xc7433485ff07ca 0x19d46f68edb0dea 0x42c680c10006)) (q (w 0x19c147807e804b 0x18f205fc421016f 0x1ac13540c393c2 0x1ae4de80bf10f2) (w 0x31600081e11701 0x400c0c4814108d9 0x10145a58657018a 0x19a433a858d0802))))))) (q (q (q (q (q (q (w 0x152c6f686f5063a 0xb44002806b133e 0x11d41ee89bd01fa 0x34447be406b8002) (w 0xa0c0ec8c331a6a 0x11c480740c59b7e 0x400c01e80b9018a 0x1fc43c80610156)) (q (w 0x3f4168856d017e 0x22640cb869b0dda 0x11d41ee841f062e 0x44da8291000a) (w 0x37dc67285fc807b 0x1d743c7881b000e 0x33426a84c50f4e 0xc0338193013e))) (q (q (w 0x1e20f829105a2 0x146430483510b1d 0x1c43c8037076e 0xf44cf854b0cd2) (w 0x26d418b8899032e 0x15341ee806b0dda 0x3f4002869b08ae 0x423a89bd1352)) (q (w 0x27dc328801a800f 0x425080fd09fa 0x160400a883904d6 0xe44de8031000e) (w 0x402e800501fa 0x1e18a875a800b 0xb7c16d81e9180d 0xc3ae8f9f002b)))) (q (q (q (w 0x2a8c058835d05a2 0x1404c401b97de 0xf3a002c0570002 0x9c1d440318702) (w 0x1e5c3a580650436 0x15a40948770804f 0xb3c154865d156a 0x134400286a10b72)) (q (w 0x276a01bc0010d06 0x191c32482b31936 0x1edc55a82df13da 0x21343bc8a8f140a) (w 0xf61938853108e 0x110c55a8af70089 0x1a0c08f8df30c92 0xb7a022c00106b2))) (q (q (w 0x1143b88ab50dd2 0x1bfc20b80b9007e 0xdc3af82a103c2 0xf418483150d42) (w 0x7bc05986330bea 0xc9c18b84d10a9a 0xde000828b0d06 0x174c09690430179)) (q (w 0x152c07a87d50c3e 0x1634060822f0cde 0x4a41ed403d8002 0x30a457a885918be) (w 0x161c2f3860300aa 0x78405c83931dbe 0x152c337858d007a 0x65c07a8037133e))))) (q (q (q (q (w 0xc5c44c811b0982 0x26a449389bd064e 0xc002828b12c6 0xde00086150072) (w 0xf60c880211989 0x61c1e384ad1741 0x11600080f5033a 0xeec060860302c1)) (q (w 0x15600085d1000a 0x174407a8a95059d 0x18bc1e1405d8002 0x38642b48071039a) (w 0x197415b82b50e56 0x1ae00085d1000a 0x2663c587e50079 0x1d743ef83590e09))) (q (q (w 0x31142698cc5007a 0x1e0a055c3270322 0x2e401f80ab0266 0x134c06a80f901d2) (w 0x1ac167403f8002 0x21e40ce803f0002 0x22640c8804902b2 0x258c19389a900ba)) (q (w 0x2ea01fc1ef000a 0x193421581770286 0x1aac007829b013a 0x1760d183c702c2) (w 0x172035c19302b1 0x7742e8854d014e 0xfc0f08c7f059a 0x7bc03588790006)))) (q (q (q (w 0x26f41938055133e 0xf5202ec001124e 0x1f7c0b18359082e 0x2ac183875d0b92) (w 0x3314189803d1976 0xc9c0c88c4509a6 0x864010828880d7 0x1e244f08adb0fca)) (q (w 0x12403587810f0a 0x6ec02e88990322 0x1544cf81ef007e 0x26a449389bd064e) (w 0x153401b869b12c6 0x185401c8003000a 0xa3c6928e8c806f 0x335c203403f80ce))) (q (q (w 0x1304009828300e2 0x68c0e685170236 0x9ac00080f50c3e 0x3c2158cf680ab) (w 0x7340968143068a 0x34c0d1817702aa 0x9ac00084510a8a 0xb3463f80530172)) (q (w 0x21e402a81dd03c2 0x13444cf81ef007e 0x258c493828b0562 0x1401b866b1b56) (w 0x25d400080390a3a 0x13c197810e806f 0x170c34183090902 0x13a42e083b50b82)))))) (q (q (q (q (q (w 0x134403a8bfd09de 0x89a01fc41f0522 0x20ac03d81830eaa 0x176c7908c5f001e) (w 0x31e403885b90bba 0x226407a84c1127e 0x2b5c1a188790322 0x249c19389b50522)) (q (w 0x46c28e86af0dd6 0x16e449f404f8002 0x13c3c388251e42 0x1534193803f0516) (w 0x249c4d4851d0006 0x26d420f800512c6 0x100c7cd403f8002 0x196432f86c502ca))) (q (q (w 0x46c0cb839b0b8a 0x3d44ba866b0a2e 0x1bb418b88990002 0x13e000851d0516) (w 0x5940118071015d 0x37ec044865f10f2 0x78418f81a1059e 0x105405c800f0586)) (q (w 0x30ec260819700a6 0x44ba811b01ea 0x6446bd82728047 0x145c011889909a6) (w 0x258c4ba89a90a9a 0x1a3434d841f000a 0x26f4027868d18a2 0x26d4148841f007e)))) (q (q (q (w 0xe401b892712ea 0x119406b80088047 0x5cc0d08fd28013 0x400c15b814d0b8a) (w 0x4c79d800d0172 0x40cb80f502be 0x1f7c4f18024801b 0x134405f8e8d133e)) (q (w 0x249c04189bd037a 0x11d400289631352 0x21e4006826a804b 0x147401c84a7004a) (w 0x249c04189bd037a 0x8c23a800512c6 0x18c0838fe2801b 0xc449684eb09ce))) (q (q (w 0x134421f86c100fe 0x7aa012c41f037a 0x378c08e40378002 0x1d540f38309062a) (w 0x1fa438f8bf70ef2 0x14647808a3516fa 0xccc19c860b09ca 0x21e479d803704b2)) (q (w 0x267c2a58669013e 0x3d4253841f004a 0xe414883171132 0x26f400689b50dda) (w 0x10fc0de84d10106 0x258c4d48927170a 0x8c23a851d000a 0x664054400d8002))))) (q (q (q (q (w 0x183c63e40238002 0x30ec0d08173001e 0x1372012c0010d1a 0x14556403f837a) (w 0x1784006404f8002 0x7bc09d400d8002 0x13c4b14055864e 0x40ed404f800a)) (q (w 0x1ae00082ce80bb 0x3e203ac0010205 0x4072407b8002 0x27e00081dc813b) (w 0x297a053c00103c1 0x411140a98002 0x2be00084c08157 0x57a059c00109c5))) (q (q (w 0x407040bd8002 0x316000854e817f 0x6da063c0011bfd 0x40b940c98002) (w 0x33e0008560819b 0x1712069c00107d5 0x407e40d58002 0x10e000804281af)) (q (w 0x30206cc0010515 0x400840c18002 0x37600080f48023 0x14a00bc001002d) (w 0x478440538002 0x38600080fe81bf 0x12a000c0010025 0x2614009c6e10936)))) (q (q (q (w 0x13c0de84dd00ae 0x26d2025c0d9001a 0x12c4c1897300e6 0x13c0de80d9001a) (w 0x3402b89848097 0x5140c0846681cb 0x27841ad40e781ba 0xa3c10e874b00d6)) (q (w 0x18403c8879014e 0x2bc0a280e71d92 0x69406e811b0a0a 0x7bc13580470936) (w 0x10641354079808e 0x1e60238079137a 0x38c3d08755197d 0x1841d4846309b6))) (q (q (w 0x41c0a28447011e 0x25c423c892f020a 0xe041708031102a 0x10fc0f780571352) (w 0x3a606e81a5064e 0x118c26d801f01c5 0x25c423c8447011e 0xe040848107102a)) (q (w 0x129401a845f1352 0x7e341843f03de 0xc44978107011d 0x26a444c82e109be) (w 0xc9c00f805701d2 0x7e26e843f03de 0x15c4de86db20d1 0x129403689bc81c7))))))))) (q (q (q (q (q (q (q (w 0x21e2036c0dd01c6 0x2a6c0d7840f016e 0x15c4de86db0a16 0x30e0f780c2816f) (w 0x21e2071c1bb00d5 0x1d2c06380670f96 0x36c37e87410186 0x7bc2a6897105c6)) (q (w 0xc408381090702 0x86406480e2818f 0x1bf42a88cdd047e 0x1d2c3d980270156) (w 0x31c18f832105ae 0xc408481070a16 0x26f444c83810db6 0x1b405b84a51352))) (q (q (w 0x137421f81ef003e 0xe407280790006 0x1da00fc04f0096 0xc9c061808f004e) (w 0x10fc0f78683006a 0xc408381090702 0xd602b89b4804f 0x2c4c2401f803e)) (q (w 0x12e00f800d12fa 0x30402186030259 0x33ec0eb899f000a 0x6f42e886e109ba) (w 0x29c0d4404381b2 0x46c2828b27031e 0x19bc117858d0936 0xf6a036c1d7133e)))) (q (q (q (w 0x15c4cf808d0ea2 0x2e203bc0dd034a 0x194406e90031726 0xe445f440798ca6) (w 0x23628486010142 0x1934328827900ed 0x1e4053806a80ef 0x267c3298077011a)) (q (w 0x5aa03bc0dd00ae 0x2e24301812d0602 0x1634060854b000a 0x6240828af880f3) (w 0x10140f3820b04e2 0xe24046858306f6 0x1dc03c86010a12 0x152c21f81a501ba))) (q (q (w 0x163401789bd064e 0x1b402b899f0072 0x10c03684dd04d6 0x12c02b801f009e) (w 0x267400589b4805f 0x249a00fc01f005e 0xb2a00fc01f00ae 0x187434382651e9e)) (q (w 0x12ac015881f1682 0xbe14880550bd2 0x267a021c30914cd 0x1534017404b80e6) (w 0x12c01c801f0006 0x34a017c0e501b2 0x1414119818f164e 0x126c337854b0236))))) (q (q (q (q (w 0xbe06c80e5005e 0x7a47f386431569 0x12e50289e1064e 0x1a0c0158057133d) (w 0xae01c801f005e 0x66c282849b0a79 0x2c372804f9132 0x1abc30a83170056)) (q (w 0x7c017869b01ca 0x1172017c9750057 0x12c5239059088e 0xb84341843f140a) (w 0xc5418481070212 0x7a41aa86f280ab 0xa4c0ca83a70e6e 0x1d2c3cb881f0686))) (q (q (w 0xa4400680030f02 0x93a036c315003e 0x13c423b844716ba 0x281402a8a470f72) (w 0x1a0c4d4800300da 0x7c18b82e1064e 0xac5c281670072 0x41c084800512c6)) (q (w 0xa4c25c4055805e 0x1ecc40f834310fe 0x1e04423874b0f2e 0x7c148800d0006) (w 0x416431c88c680ef 0x281402580b10036 0x13c403b89e113ba 0xc2418a8055107a)))) (q (q (q (w 0x10fc19382e1062e 0x2e144b189a902ce 0x340018005005e 0x15c00f80390056) (w 0x67c2e38e5e8037 0x854114803b0236 0xae3b5849b0a06 0x29c500865f00d5)) (q (w 0x69476480b9005f 0x126c3b5850301ba 0x344c2856d0056 0xba015c01b137a) (w 0xac4cf805b00f6 0x185424d89bd0a06 0x3400d8985003e 0x108c03f402b92ea))) (q (q (w 0x103410b402f80ce 0x2d405c809b014e 0x1f414180710df6 0xbc43c8001002e) (w 0xa4401881050a16 0xbd2017c1a501ba 0xb641f483610e72 0x1b403589e10552)) (q (w 0x10fc00183150612 0x26a406e815b037a 0xe4033800512c6 0x41c084801f0846) (w 0x2d7402f403b8056 0x29c020404b8de2 0x694082803b013e 0x6c4c289bd0a16)))))) (q (q (q (q (q (w 0x3d4c3ae403b801a 0x544e5839f06c2 0xc18a803b0162 0x1f143ba89a9087e) (w 0x1ee40de884f10fe 0x258c01580390096 0x162a00ac005003e 0x101402686090416)) (q (w 0x5140c4808704f6 0xacc325403b8cd2 0x1c25986990dee 0x272c1cf801d09ee) (w 0xc8401d81050222 0x21fc00a831f064a 0x213c3dc87c50456 0x153443c804b0eea))) (q (q (w 0x6940de843f0006 0xbc4cf850b0a96 0x7c23a89a901ba 0x258c01589bd0072) (w 0x3400d8985000a 0x1c451c80b8800f 0x5c0088f3b01ce 0x37428581a5000e)) (q (w 0x3400d8985137a 0x3540688f9a800f 0x152c0c4827b019a 0xe82008c50b0cd2) (w 0x21e404d84290506 0xc7c0d080151f36 0x142c00381350022 0x3740d2802f133e)))) (q (q (q (w 0x261423a801f0072 0x6c015800d137a 0x1c11a8898800f 0x15c002802b12c6) (w 0x160428057124e 0x112471e80d708d9 0x2ca003c4dd12c6 0x1c9439f400d800a)) (q (w 0x110c12480df1cea 0x11943fa81cb0c92 0x461af8a3308ba 0x5606c81751885) (w 0x1fa43ef87790021 0x1f7c3208f9c8023 0x1c461d8044802f 0x22c78e401b815e))) (q (q (w 0x56443c801b01b2 0x10cc0f780490bea 0x31144c989a90006 0x7e0028927064e) (w 0xae56b8e611ab5 0x74519806313a5 0x7a405c87831572 0x337424080970686)) (q (w 0x1d741da83090146 0x5d404584e509de 0x267c00d80d9002a 0x115c057801f00e2) (w 0xc9c62289a90006 0xd7c01588790236 0x1435789271326 0x1f7c7f5875c802b))))) (q (q (q (q (w 0x2bcc2948b0f0c82 0x762698327188a 0x1f7c7f587790159 0x2c3c0108d050fd2) (w 0x7bc02485f5003a 0x14a200ec3270866 0x2200bcaf3002e 0x32242c28cb71592)) (q (w 0x28cc0e587f5037e 0xf2004c4d306be 0x2200fc7830fbe 0x5c277801f062e) (w 0x5444c84d3003a 0xc9c4d48003188a 0x26d401c8993124e 0xfa45694009800a))) (q (q (w 0xc240e286490886 0x216451981cb08ba 0x1a0c1af83271556 0x25c5b080b8802b) (w 0xc5400a84e50146 0x1c400d80d909a2 0x226405780dd0236 0x21e4004818d0322)) (q (w 0x249c00180390056 0x264c1af86af1352 0x315a004c005136a 0x37401c802b1f8e) (w 0x1430a892702b6 0x2e741488010802b 0x226426981910a5e 0x107c37580d9002a)))) (q (q (q (w 0xd7c004861500b2 0x249c1938993000e 0x21400286af130a 0x16f43fa400792ea) (w 0x15c003400986ca 0x17a40f7867c800f 0x5600289928023 0x1ac07085d903c9)) (q (w 0x3432b865f0d56 0x197c071400d800a 0xd5c2dc813f0aae 0x1a0431f832d0d56) (w 0x360cb800c802f 0x5e00f89d5002d 0x291c430809910bd 0x13b40068899002e))) (q (q (w 0x2a44da89931352 0x360028007037a 0x3400bc085124d 0x3601c8d4701b2) (w 0x1c00681bd12c5 0x1941b18028801b 0x1c8c68d8717013a 0x41c6a3875b0ebe)) (q (w 0x218418a81490612 0x38a00dc4ed1556 0x7a456982190552 0x1f941e5801b0502) (w 0x217c41e875513c6 0x2aac193886110b2 0xc5c22b80a91352 0x1434184ed1326))))))) (q (q (q (q (q (q (w 0xe400380170037 0x20c00b400d801a 0x34003801d92c6 0x6440bf400d80ae) (w 0x5401c80c51132 0x1bac00384ed01b2 0x258c357800d0c2a 0x3600b8007037a)) (q (w 0xe4006801b000d 0x15c003801d002e 0x340e48006801b 0x3602b8014800f) (w 0x36403980131369 0x39240074013800e 0xa3c677899f0466 0x514073806110f2))) (q (q (w 0x126c06e8081015e 0x46c0cf8505008e 0x11c13588bb06f6 0xe40068013000e) (w 0x15c00b400f806a 0x249a007c4dd001e 0x9440f24013824a 0x1d40b880e100d6)) (q (w 0x71c0034017800a 0x197c00b401b88ea 0x760cf8e3f002f 0x36413580070942) (w 0x7e00780390036 0x2247cd808d0171 0x5ac0b8814f025a 0x96406e819f16e2)))) (q (q (q (w 0x1aec70184f1058a 0xb8444c8327000e 0x3421f86830ae6 0x7c4b18027133e) (w 0x6c06c89a9124e 0x864a4800f0072 0x10c05f81e9197d 0x311c7ab8a910456)) (q (w 0x1d545198ac1062a 0x218442c885b0ef2 0x26a417085730042 0x36400686831292) (w 0x258c21f83270036 0x3c01c8927003e 0x3c00d80d9062e 0x14092400d810a))) (q (q (w 0x5e00b80b2801f 0x15c4da80570019 0x1aa008c011001b 0x1ec1c7865f005a) (w 0x267c337818f1ac2 0x126c01c811b0022 0x1c0078505033e 0x13a007c92701b2)) (q (w 0x1a6c3728007062e 0x1374357800d0c2a 0x262a007c085001e 0x6e002891d0022) (w 0xca007c057001d 0x6a008c9170022 0x6e00289930016 0x1c00784750025))))) (q (q (q (q (w 0x7444c401f800a 0x7c2508537062e 0x15c01c80070a3a 0x12441e688c6800f) (w 0x16d4384821304ba 0x248448f85e90a8e 0x2aac04a8e96803b 0x17c42f7831b10b2)) (q (w 0xc9c54f801f862a 0x10fc00189a9124e 0x6f414883090d06 0x3400780070022) (w 0x72010c0390036 0x16ec34182910006 0x3c0038011037a 0x2c01c801b001a))) (q (q (w 0xd2400f400b8042 0x2c19383e7153e 0x6f421f86830612 0xe4148801b0022) (w 0xc007800d000e 0x242fd4007810a 0x14bc06d83850fbe 0x40840288b490362)) (q (w 0x2620f835f09a6 0xd8c3f08ac71d81 0x29ec62a86fd07c6 0x135c08381090322) (w 0xb74380400b898e 0xf8c29683b508ee 0x1e143c48ac70fca 0x107c26b84c70016)))) (q (q (q (w 0x2e08381090322 0x2f401183450959 0x15c4de400d8332 0x1400b400f800e) (w 0x5e0cb80118072 0x336406c805704d5 0x258a007c00f002e 0xd4007801b80ae)) (q (w 0x7649180a4801f 0x25d200fc0071379 0x1406740219b9e 0x201c0058cec8047) (w 0xe420f8c910062 0x2b1c67e86fc804f 0x14bc5ce87e10aa2 0xa4400581070212))) (q (q (w 0x902005c039083e 0xa44385839503d2 0x72003c0070072 0x28c40658007064a) (w 0xa4418383130016 0x26a401c8027083e 0x5401188990322 0x261400f8021124e)) (q (w 0x15c06c8003001e 0x5c44c4003810a 0x6c02b8003062e 0x1bc00280128007) (w 0x694008400781b2 0x258c001800704d6 0x115c001c057010a 0xe40338dd6800f)))))) (q (q (q (q (q (w 0x4038800c8017 0x64c005400d81ba 0x26ec268800d10f2 0x264c1af83fb015e) (w 0x2e0028003003e 0x2c44c83fb0031 0x33c44c400b803e 0x1426884d301b2)) (q (w 0x85c43c400f8006 0x9418f805d084a 0x105405c83730586 0x46c28b80d900a6) (w 0x2bc0cb80dd001e 0x46003800512ea 0xc20f81131551 0xfbc2df82568027))) (q (q (w 0x2d245a38d7d173a 0x4444c81910012 0xa4420f800f0026 0x249c4d4800b136a) (w 0xc00f89751326 0x264c280050072 0x2e0ce88550019 0x2262006c2350005)) (q (w 0x356c43c800d0016 0xbdc3dc89b516ba 0xd7c00481bd0126 0xe400f89851326) (w 0x2604280050006 0x7c0048a4d1375 0x8747968c5a8017 0x1dc43a688011bc6)))) (q (q (q (w 0x6fc0e2831b0eb6 0x2f5c2f685eb0d3a 0xe42dd854703de 0xe414883090006) (w 0x7c20c8008801b 0x4620e89ba801f 0x24008800f04d5 0x7c410b400f803e)) (q (w 0x6cc073837318fe 0x69c281876b0936 0x208a003c007000a 0x19c4218423048e) (w 0x1c114887906f6 0x26d44c9835f0936 0xe428e8a4d0a6e 0x3c0048003000a))) (q (q (w 0xc5c0054007803e 0x1a2003c0071132 0x249c0038975034a 0x2e01c8009003e) (w 0x393c04881b90175 0x1c403e82310c16 0x142c5b88001006e 0x2524006899f01ba)) (q (w 0x2f3443c81a71352 0x264c1af803f0b76 0x1401c800312ea 0x249c005820f136a) (w 0xe4003801f0012 0xfc1358085000a 0x2b8003000e 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h92 h100 h110 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749243 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,(R u101 Z1995 101),Z2838⟩,⟨⟨Z285,Z3943,Z285,Z285⟩,(R u32 Z1187 32),Z2201,Z3105⟩,⟨⟨Z503,Z4041,Z503,Z503⟩,(R u85 Z1493 85),Z2413,Z3327⟩,⟨⟨(R u79 Z771 79),Z4136,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u36 Z1773 36),Z2641,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R u36 Z2029 36),(R Z2883 u64 64)⟩,⟨⟨(R u79 Z344 79),Z3982,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1224,(R u76 Z2262 76),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u76 Z548 76),Z4059,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u32 Z1554 32),Z2439,Z3412⟩,⟨⟨(R u79 Z812 79),Z4152,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u36 Z1831 36),(R Z2696 u100 100),Z3660⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3870,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4003,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,(R Z2325 u110 110),Z3240⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4091,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,(R u32 (R u30 Z1620 30) 32),Z2486,Z3495⟩,⟨Z897,(R u101 Z1898 101),Z2767,Z3718⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,(R u21 Z1140 21),(R (R Z2140 u44 44) u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z480 u12 12),Z4023,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1367 u59 59),Z2351,Z3304⟩,⟨⟨(R u30 Z687 30),Z4120,(R u30 Z687 30),(R u30 Z687 30)⟩,(R u36 Z1727 36),Z2586,Z3525⟩,⟨Z929,(R u101 Z1941 101),Z2799,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R u101 Z1999 101),Z2849⟩,⟨⟨Z290,Z3948,Z290,Z290⟩,(R u32 Z1193 32),Z2217,(R u57 Z3118 57)⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,(R u32 (R u30 Z1504 30) 32),(R u79 Z2417 79),Z3335⟩,⟨⟨(R u79 Z775 79),Z4140,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1785,Z2645,Z3618⟩⟩,⟨⟨⟨Z61,Z3831,Z61,Z61⟩,(R u92 Z1033 92),Z2046,Z2893⟩,⟨⟨Z378,Z3986,Z378,Z378⟩,Z1235,Z2276,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨⟨(R u79 Z555 79),Z4063,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1562 32),(R (R Z2458 u44 44) u64 64),Z3427⟩,⟨⟨(R u76 Z821 76),(R Z4156 u60 60),(R u76 Z821 76),(R u76 Z821 76)⟩,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u37 (R u21 Z2710 21) 37),Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z434 65),Z4009,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u30 Z1305 30),Z2335,Z3260⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4097 u60 60),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u37 (R u1 Z1672 1) 37),Z2511,Z3505⟩,⟨Z903,(R u37 Z1907 37),Z2775,Z3724⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3902,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1156 85),Z2158,(R u121 Z3036 121)⟩,⟨⟨(R u76 Z488 76),Z4027,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 (R u76 Z1428 76) 92),Z2385,(R Z3314 u96 96)⟩,⟨⟨(R Z719 u110 110),Z4124,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1737,(R Z2592 u122 122),Z3568⟩,⟨Z941,(R u37 Z1960 37),Z2811,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u36 Z2016 36),Z2855⟩,⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1200 32),Z2221,(R u121 Z3138 121)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4049,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u32 (R u30 Z1513 30) 32),(R u79 Z2424 79),Z3341⟩,⟨⟨(R u32 Z793 32),Z4144,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1810,Z2677,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1060 85),Z2053,Z2903⟩,⟨⟨Z395,Z3995,Z395,Z395⟩,(R u57 Z1248 57),(R u37 Z2287 37),Z3225⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4083,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u79 Z1591 79),Z2467,Z3447⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4160,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101),Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z450 65),Z4013,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,Z2341,Z3291⟩,⟨⟨(R u79 Z648 79),Z4101,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2551,Z3512⟩,⟨Z921,(R u37 Z1913 37),Z2790,Z3739⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3909,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1166 85),(R (R Z2168 u110 110) u122 122),(R u121 Z3040 121)⟩,⟨⟨Z495,(R Z4031 u60 60),Z495,Z495⟩,(R u92 (R u76 Z1440 76) 92),Z2394,Z3318⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4128,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,Z1758,(R (R Z2615 u52 52) u59 59),Z3574⟩,⟨Z946,(R u37 Z1971 37),Z2815,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1011 u28 28) u52 52),(R u36 Z2023 36),Z2875⟩,⟨⟨(R u79 Z334 79),(R Z3958 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1215,Z2255,Z3155⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4055,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u30 Z1518 30),(R u79 Z2428 79),Z3385⟩,⟨⟨(R u79 Z805 79),Z4148,(R u79 Z805 79),(R u79 Z805 79)⟩,(R Z1815 u100 100),Z2684,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R Z2062 u100 100),Z2909⟩,⟨⟨Z403,Z3999,Z403,Z403⟩,(R u121 Z1274 121),(R u101 Z2316 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z604 76),Z4087,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u79 Z1599 79),(R Z2482 u110 110),Z3471⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4164,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1890 101),Z2753,Z3712⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2122,(R u121 Z2941 121)⟩,⟨⟨Z469,Z4017,Z469,Z469⟩,(R (R Z1363 u28 28) u59 59),Z2345,Z3296⟩,⟨⟨(R Z669 u69 69),Z4116,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u36 Z1723 36),(R (R Z2565 u52 52) u58 58),Z3519⟩,⟨Z925,(R u101 Z1934 101),Z2794,Z3752⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3915 u60 60),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),(R u92 Z3096 92)⟩,⟨⟨(R u76 Z499 76),Z4036,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u21 Z1462 21),(R Z2408 u15 15),Z3322⟩,⟨⟨(R u79 Z765 79),Z4132,(R u79 Z765 79),(R u79 Z765 79)⟩,(R Z1762 u100 100),Z2626,Z3579⟩,⟨Z959,(R u101 Z1985 101),Z2829,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,Z972,(R u101 Z1996 101),Z2839⟩,⟨⟨Z286,Z3944,Z286,Z286⟩,Z1189,Z2207,(R u57 Z3106 57)⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,(R Z1496 u94 94),Z2414,Z3328⟩,⟨⟨(R u79 Z772 79),Z4137,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u36 Z1774 36),Z2642,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1020 92),(R u36 Z2030 36),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u79 Z346 79),Z3983,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1227,(R u76 Z2265 76),Z3186⟩,⟨⟨(R u79 Z550 79),Z4060,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1557 32),Z2444,Z3415⟩,⟨⟨(R u76 Z814 76),Z4153,(R u76 Z814 76),(R u76 Z814 76)⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2697 u100 100),Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3871,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u30 (R u21 Z1078 21) 30),(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z411 1),Z4004,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u30 Z1293 30),Z2330,Z3245⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4092,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2487 u110 110),Z3496⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),Z2768,Z3719⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3896,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),(R u121 Z3026 121)⟩,⟨⟨(R Z481 u12 12),Z4024,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1384,Z2353,Z3307⟩,⟨⟨(R u30 Z688 30),(R Z4121 u60 60),(R u30 Z688 30),(R u30 Z688 30)⟩,(R u36 Z1728 36),(R Z2588 u122 122),Z3540⟩,⟨Z930,(R Z1957 u110 110),Z2802,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,(R u101 Z2000 101),Z2850⟩,⟨⟨Z291,Z3950,Z291,Z291⟩,Z1195,Z2218,Z3129⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4046,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u30 Z1507 30),(R u79 Z2418 79),Z3337⟩,⟨⟨(R u79 Z776 79),Z4141,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1791,Z2646,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1035 92),Z2047,Z2896⟩,⟨⟨Z379,Z3989,Z379,Z379⟩,(R u57 Z1239 57),(R u37 Z2278 37),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨⟨(R u79 Z556 79),Z4064,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1566,(R Z2459 u64 64),Z3428⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4157 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u37 (R u21 Z2716 21) 37),Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u30 (R u21 Z1085 21) 30),(R u121 Z2096 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z440 65),Z4010,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1312 u28 28) u58 58),Z2336,Z3261⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4098 u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3508⟩,⟨Z904,(R u37 Z1908 37),Z2776,Z3733⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3904,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1157 85),(R (R Z2164 u110 110) u122 122),(R u121 Z3037 121)⟩,⟨⟨(R u76 Z489 76),Z4028,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 (R u76 Z1430 76) 92),Z2387,(R Z3315 u96 96)⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4125,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,Z1755,(R Z2593 u122 122),Z3569⟩,⟨Z943,(R u37 Z1961 37),Z2812,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u36 Z2017 36),Z2856⟩,⟨⟨Z300,Z3954,Z300,Z300⟩,Z1201,Z2222,(R u121 Z3143 121)⟩,⟨⟨(R u76 Z541 76),Z4051,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u32 (R u30 Z1514 30) 32),Z2425,Z3351⟩,⟨⟨(R u32 Z797 32),(R Z4145 u60 60),(R u32 Z797 32),(R u32 Z797 32)⟩,Z1811,Z2678,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),Z2057,Z2906⟩,⟨⟨Z400,Z3996,Z400,Z400⟩,(R u57 Z1251 57),(R u37 Z2290 37),Z3226⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4084,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u79 Z1595 79),Z2469,Z3449⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4161,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101),Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨⟨Z455,Z4014,Z455,Z455⟩,Z1353,Z2342,Z3292⟩,⟨⟨Z650,Z4102,Z650,Z650⟩,(R u101 (R u65 Z1703 65) 101),Z2560,Z3514⟩,⟨Z922,(R u37 Z1915 37),Z2791,Z3742⟩⟩,⟨⟨⟨Z179,Z3910,Z179,Z179⟩,(R u85 Z1167 85),(R (R Z2169 u110 110) u122 122),(R u121 Z3041 121)⟩,⟨⟨(R u76 Z496 76),Z4032,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R u92 Z1442 92) u96 96),Z2399,Z3319⟩,⟨⟨(R u79 Z754 79),Z4129,(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z1759 u100 100),(R (R Z2616 u52 52) u59 59),Z3575⟩,⟨Z953,(R u37 Z1972 37),Z2823,Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1013 u28 28) u52 52),Z2025,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u79 Z335 79),Z3959,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1218,(R u76 Z2256 76),Z3158⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4056,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u30 Z1519 30),Z2429,Z3397⟩,⟨⟨(R u79 Z807 79),Z4149,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u36 Z1819 36),Z2686,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),(R Z2063 u100 100),Z2910⟩,⟨⟨Z404,Z4000,Z404,Z404⟩,(R u121 Z1277 121),(R u101 Z2317 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4088,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R Z1601 u96 96),(R Z2483 u110 110),Z3473⟩,⟨⟨Z883,(R Z4165 u60 60),Z883,Z883⟩,(R u101 Z1891 101),Z2764,Z3713⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),Z2135,(R u121 Z2942 121)⟩,⟨⟨Z477,Z4018,Z477,Z477⟩,(R (R Z1364 u28 28) u59 59),Z2346,Z3298⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,(R u36 Z1724 36),(R (R Z2567 u52 52) u58 58),Z3521⟩,⟨Z926,(R u101 Z1935 101),Z2796,Z3756⟩⟩,⟨⟨⟨Z247,Z3916,Z247,Z247⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),(R u92 Z3097 92)⟩,⟨⟨(R u76 Z500 76),Z4037,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u85 Z1487 85),Z2409,Z3323⟩,⟨⟨(R u79 Z766 79),Z4133,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1765,Z2630,Z3602⟩,⟨Z962,(R u101 Z1986 101),Z2830,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,Z980,(R u101 Z1997 101),Z2840⟩,⟨⟨Z287,Z3945,Z287,Z287⟩,(R u32 Z1190 32),Z2211,(R u57 Z3111 57)⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,(R u32 (R u30 Z1501 30) 32),(R u79 Z2415 79),Z3331⟩,⟨⟨(R u79 Z773 79),(R Z4138 u60 60),(R u79 Z773 79),(R u79 Z773 79)⟩,(R u36 Z1775 36),Z2643,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1028,Z2031,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z349 u69 69),Z3984,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1229 u96 96),(R u76 Z2268 76),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u79 Z551 79),Z4061,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1558 32),Z2450,Z3422⟩,⟨⟨(R u76 Z816 76),Z4154,(R u76 Z816 76),(R u76 Z816 76)⟩,(R (R u36 Z1840 36) u44 44),(R Z2698 u100 100),Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3872,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z415 1),Z4007,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u30 Z1294 30),Z2332,Z3258⟩,⟨⟨(R u76 Z613 76),Z4095,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1659,Z2488,Z3500⟩,⟨Z899,Z1905,Z2770,Z3721⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3900,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨(R Z482 u12 12),Z4025,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1393,Z2382,(R Z3312 u96 96)⟩,⟨⟨Z702,Z4122,Z702,Z702⟩,Z1729,(R Z2589 u122 122),Z3563⟩,⟨Z932,Z1958,Z2803,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,Z984,Z2009,Z2851⟩,⟨⟨Z293,Z3951,Z293,Z293⟩,(R u32 Z1197 32),Z2219,(R u121 Z3132 121)⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4047 u60 60),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u32 (R u30 Z1511 30) 32),Z2420,Z3338⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,Z1808,Z2674,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),Z2051,Z2897⟩,⟨⟨Z380,Z3991,Z380,Z380⟩,(R u57 Z1242 57),(R u37 Z2281 37),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨⟨(R u79 Z557 79),Z4081,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1571,(R (R Z2460 u44 44) u64 64),Z3430⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z443 65),(R Z4011 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1328 92),Z2339,Z3262⟩,⟨⟨(R u79 Z645 79),Z4099,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3509⟩,⟨Z906,(R u37 Z1910 37),Z2777,Z3735⟩⟩,⟨⟨⟨Z173,Z3907,Z173,Z173⟩,(R u85 Z1158 85),(R (R Z2166 u110 110) u122 122),(R u121 Z3038 121)⟩,⟨⟨Z491,Z4029,Z491,Z491⟩,(R u92 (R u76 Z1434 76) 92),Z2388,(R Z3316 u96 96)⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4126,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,Z1756,Z2594,Z3570⟩,⟨Z944,(R u37 Z1969 37),Z2813,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,Z2019,Z2859⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3955,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u32 Z1202 32),Z2252,(R u121 Z3144 121)⟩,⟨⟨(R u76 Z542 76),Z4052,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u32 (R u30 Z1515 30) 32),(R u79 Z2426 79),Z3359⟩,⟨⟨(R (R Z799 u12 12) u15 15),Z4146,(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,(R Z1813 u100 100),Z2680,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R Z2058 u100 100),Z2907⟩,⟨⟨Z401,Z3997,Z401,Z401⟩,(R u121 Z1268 121),Z2299,Z3231⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4085,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u79 Z1596 79),Z2478,Z3469⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4162 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),Z2112,(R u121 Z2939 121)⟩,⟨⟨Z459,Z4015,Z459,Z459⟩,Z1355,Z2343,Z3293⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u52 52) u58 58),Z3515⟩,⟨Z923,Z1931,Z2792,Z3746⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3911,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1168 85),Z2170,(R u92 Z3087 92)⟩,⟨⟨(R u76 Z497 76),Z4033,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u30 (R u21 Z1449 21) 30),(R Z2404 u15 15),Z3320⟩,⟨⟨(R u79 Z761 79),(R Z4130 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,(R Z1760 u100 100),(R (R Z2618 u52 52) u59 59),Z3577⟩,⟨Z954,(R u37 Z1974 37),Z2824,Z3776⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,(R (R Z1014 u28 28) u52 52),Z2027,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z336,Z3960,Z336,Z336⟩,Z1220,(R u76 Z2259 76),(R u30 Z3167 30)⟩,⟨⟨(R u76 Z546 76),Z4057,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u30 Z1525 30),Z2435,Z3399⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z4150,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,(R u36 Z1822 36),Z2688,Z3656⟩⟩,⟨⟨⟨Z87,Z3867,Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),Z2064,Z2911⟩,⟨⟨Z405,Z4001,Z405,Z405⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z606 76),Z4089,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u32 (R u30 Z1608 30) 32),(R Z2484 u110 110),Z3475⟩,⟨⟨Z894,(R Z4166 u60 60),Z894,Z894⟩,(R u101 Z1894 101),Z2765,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z478,Z4020,Z478,Z478⟩,(R (R Z1365 u28 28) u59 59),Z2347,Z3301⟩,⟨⟨(R u30 Z677 30),Z4118,(R u30 Z677 30),(R u30 Z677 30)⟩,(R u36 Z1725 36),Z2579,Z3522⟩,⟨Z927,(R u101 Z1937 101),Z2797,Z3758⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3917,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1180,(R (R Z2194 u44 44) u59 59),(R u92 Z3098 92)⟩,⟨⟨(R u76 Z501 76),Z4039,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1488 85),Z2411,Z3325⟩,⟨⟨(R u79 Z768 79),Z4134,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u36 Z1770 36),Z2636,Z3608⟩,⟨Z968,(R u101 Z1987 101),Z2832,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u101 Z1998 101),Z2841⟩,⟨⟨Z288,Z3947,Z288,Z288⟩,(R u32 Z1191 32),Z2214,(R u57 Z3117 57)⟩,⟨⟨Z528,Z4044,Z528,Z528⟩,(R u32 (R u30 Z1503 30) 32),Z2416,Z3333⟩,⟨⟨(R u79 Z774 79),Z4139,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1782,Z2644,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1029 92),Z2045,Z2887⟩,⟨⟨Z358,Z3985,Z358,Z358⟩,(R Z1230 u96 96),(R Z2270 u100 100),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z554,(R Z4062 u60 60),Z554,Z554⟩,(R u32 Z1560 32),(R (R Z2456 u44 44) u64 64),Z3424⟩,⟨⟨Z818,Z4155,Z818,Z818⟩,(R (R u36 Z1841 36) u52 52),(R Z2699 u100 100),Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u30 (R u21 Z1081 21) 30),(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨Z429,Z4008,Z429,Z429⟩,Z1296,Z2333,Z3259⟩,⟨⟨Z625,Z4096,Z625,Z625⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3501⟩,⟨Z901,(R u37 Z1906 37),Z2771,Z3722⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3901,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1154,Z2152,(R u121 Z3028 121)⟩,⟨⟨(R u76 Z486 76),Z4026,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 (R u76 Z1423 76) 92),Z2383,(R Z3313 u96 96)⟩,⟨⟨(R Z718 u94 94),Z4123,(R Z718 u94 94),(R Z718 u94 94)⟩,Z1732,(R Z2591 u122 122),Z3564⟩,⟨Z936,(R u37 Z1959 37),Z2806,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,Z2011,Z2852⟩,⟨⟨(R Z296 u69 69),Z3952,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1199 32),Z2220,(R u121 Z3137 121)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4048,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,(R u32 (R u30 Z1512 30) 32),(R u79 Z2421 79),Z3339⟩,⟨⟨(R u32 Z791 32),Z4143,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1809,Z2675,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2052,Z2902⟩,⟨⟨Z392,Z3992,Z392,Z392⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3211⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4082,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R Z1579 u15 15),(R (R Z2461 u44 44) u64 64),Z3441⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4159,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37),Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z449 65),(R Z4012 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1339 u94 94) u122 122),Z2340,Z3263⟩,⟨⟨(R u79 Z647 79),Z4100,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u101 (R u65 Z1692 65) 101),Z2547,Z3510⟩,⟨Z908,(R u37 Z1911 37),Z2778,Z3737⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3908,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1159 85),(R Z2167 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z492,Z4030,Z492,Z492⟩,(R u92 (R u76 Z1436 76) 92),Z2390,Z3317⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4127,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,Z1757,Z2613,Z3572⟩,⟨Z945,(R u37 Z1970 37),Z2814,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1010 u28 28),(R u36 Z2022 36),Z2862⟩,⟨⟨(R u79 Z331 79),Z3957,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1214,(R u76 Z2253 76),(R u121 Z3150 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4054,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u32 (R u30 Z1516 30) 32),(R u79 Z2427 79),Z3378⟩,⟨⟨(R u79 (R u76 Z804 76) 79),Z4147,(R u79 (R u76 Z804 76) 79),(R u79 (R u76 Z804 76) 79)⟩,(R Z1814 u100 100),Z2682,Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1065 85),(R Z2060 u100 100),Z2908⟩,⟨⟨Z402,Z3998,Z402,Z402⟩,(R u121 Z1271 121),(R u101 Z2313 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4086,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u79 Z1598 79),Z2481,Z3470⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4163,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1128 u94 94),Z2117,(R u121 Z2940 121)⟩,⟨⟨Z466,Z4016,Z466,Z466⟩,Z1358,Z2344,Z3295⟩,⟨⟨(R u79 Z660 79),Z4115,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1712,(R (R Z2563 u52 52) u58 58),Z3517⟩,⟨Z924,(R u101 Z1932 101),Z2793,Z3749⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3914,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1169 85),Z2188,(R u92 Z3088 92)⟩,⟨⟨(R u76 Z498 76),Z4034,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u30 (R u21 Z1456 21) 30),(R Z2406 u15 15),Z3321⟩,⟨⟨(R u79 Z764 79),Z4131,(R u79 Z764 79),(R u79 Z764 79)⟩,(R Z1761 u100 100),(R (R Z2619 u52 52) u59 59),Z3578⟩,⟨Z956,Z1983,Z2826,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1015 u28 28) u52 52),(R u36 Z2028 36),(R Z2882 u52 52)⟩,⟨⟨(R u79 Z343 79),Z3981,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1221,Z2261,(R u30 Z3178 30)⟩,⟨⟨(R u76 Z547 76),Z4058,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1553,Z2437,Z3401⟩,⟨⟨(R u79 (R u76 Z810 76) 79),(R Z4151 u60 60),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,(R u36 Z1825 36),Z2691,Z3658⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z1076,(R u57 Z2067 57),(R u57 Z2923 57)⟩,⟨⟨Z406,Z4002,Z406,Z406⟩,Z1282,(R u101 Z2322 101),(R Z3237 u59 59)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4090,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u32 (R u30 Z1609 30) 32),(R Z2485 u110 110),Z3488⟩,⟨⟨Z896,Z4167,Z896,Z896⟩,(R u101 Z1895 101),Z2766,Z3716⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,(R u21 Z1133 21),(R Z2139 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z479,Z4021,Z479,Z479⟩,(R (R Z1366 u28 28) u59 59),Z2348,Z3302⟩,⟨⟨(R u30 Z683 30),Z4119,(R u30 Z683 30),(R u30 Z683 30)⟩,(R u36 Z1726 36),Z2580,Z3524⟩,⟨Z928,(R u101 Z1938 101),Z2798,Z3759⟩⟩,⟨⟨⟨Z284,Z3942,Z284,Z284⟩,Z1182,(R (R Z2195 u44 44) u59 59),(R Z3099 u122 122)⟩,⟨⟨Z502,Z4040,Z502,Z502⟩,(R u85 Z1490 85),(R u79 Z2412 79),Z3326⟩,⟨⟨(R u79 Z769 79),Z4135,(R u79 Z769 79),(R u79 Z769 79)⟩,(R u36 Z1771 36),Z2639,Z3613⟩,⟨Z969,(R u101 Z1988 101),Z2837,Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
