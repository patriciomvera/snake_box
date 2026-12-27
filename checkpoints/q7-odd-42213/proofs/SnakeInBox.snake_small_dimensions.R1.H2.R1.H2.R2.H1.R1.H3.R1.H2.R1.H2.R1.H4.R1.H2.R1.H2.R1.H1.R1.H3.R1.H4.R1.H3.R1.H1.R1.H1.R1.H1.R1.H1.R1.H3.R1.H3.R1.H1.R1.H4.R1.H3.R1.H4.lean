import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2745219 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 14832804045) (lf 548899)) (node (lf 11745239183) (lf 12819341499) (lf 110016824868412175078228012) (lf 16107044931)) (node (lf 155037179789339) (lf 5436383241) (lf 17248952545) (lf 155037179789339)) (node (lf 95668720124038) (lf 132505178595473) (lf 3178821) (lf 95668720124038))) (node (node (lf 1089541) (lf 7583703057) (lf 53332488618016) (lf 11274838056)) (node (lf 5570207763) (lf 12685058221) (lf 16175194319) (lf 1925206)) (node (lf 12819062927) (lf 1794255) (lf 3260681) (lf 12819062927)) (node (lf 128104984289445) (lf 50583239802900) (lf 3293533) (lf 128104984289445))) (node (node (lf 2617319431) (lf 92484965266054652776169490) (lf 129757943210148) (lf 123157382692916)) (node (lf 12147925139) (lf 4161241120) (lf 9445818464107209818288) (lf 16107044966)) (node (lf 55528357437477) (lf 14832738501) (lf 3211553) (lf 55528357437477)) (node (lf 1925293) (lf 15034163412) (lf 3309933) (lf 1925293))) (node (node (lf 9731907719) (lf 34638307680279) (lf 893035) (lf 16107044918)) (node (lf 1252030384766599174) (lf 55531042021381) (lf 68727731888189) (lf 1252030384766599174)) (node (lf 125906229502117) (lf 1712209) (lf 3162411) (lf 125906229502117)) (node (lf 15906218149) (lf 12839366271999406669900) (lf 92368640737296) (lf 15906218149)))) (node (node (node (lf 548871) (lf 1450033) (lf 53332690034775) (lf 704547)) (node (lf 13892968591) (lf 1548349) (lf 139104396091597) (lf 14227783764)) (node (lf 10403094669) (lf 5369282568) (lf 3187075) (lf 10403094669)) (node (lf 26940786663433) (lf 132506252353681) (lf 3162443) (lf 26940786663433))) (node (node (lf 2483200005) (lf 132503030849681) (lf 140752589619408) (lf 123156577386536)) (node (lf 10403094675) (lf 1135011022429913260) (lf 1080995317913600174) (lf 15033221216)) (node (lf 12751945870) (lf 1679437) (lf 3195157) (lf 12751945870)) (node (lf 6789194545579406164104) (lf 120960776315076) (lf 3277151) (lf 6789194545579406164104))) (node (node (lf 4765048839) (lf 29140480991253) (lf 56631493189671) (lf 15772057652)) (node (lf 1482901) (lf 565315) (lf 1007667) (lf 16912449643)) (node (lf 29140078338053) (lf 8707854109071898083468) (lf 3178789) (lf 29140078338053)) (node (lf 1053944579064430754) (lf 8255152219) (lf 3260783) (lf 1053944579064430754))) (node (node (lf 11342520453) (lf 34088551858198) (lf 1941739) (lf 704579)) (node (lf 12416376969) (lf 125908377182341) (lf 68727664771132) (lf 12416376969)) (node (lf 30239724216359) (lf 53331750412305) (lf 3309867) (lf 30239724216359)) (node (lf 1433647) (lf 139103322218715) (lf 13087408144) (lf 1433647)))) (node (node (node (lf 1204357) (lf 7583703087) (lf 1843297) (lf 835619)) (node (lf 792713258540826760) (lf 4094074925) (lf 8855504637150434525356) (lf 14227955796)) (node (lf 14832607381) (lf 647235) (lf 3252619) (lf 14832607381)) (node (lf 26391030841352) (lf 5839167571) (lf 3293515) (lf 26391030841352))) (node (node (lf 9463472261) (lf 132503030800529) (lf 59930162520133) (lf 15771959336)) (node (lf 46732801122309) (lf 1432179320012849198) (lf 62129789829200) (lf 138553498501216)) (node (lf 303139) (lf 6241755205) (lf 3326229) (lf 303139)) (node (lf 8560118009301034123400) (lf 990910679573102740) (lf 3162467) (lf 8560118009301034123400))) (node (node (lf 11208351879) (lf 29140413874196) (lf 56631426072614) (lf 1597494)) (node (lf 14295670933) (lf 1614019) (lf 67076786634802) (lf 14295670933)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 3309861) (lf 88255274378863047984037892)) (node (lf 7315267629) (lf 1810525) (lf 3252619) (lf 7315267629))) (node (node (lf 95117487743109) (lf 12416614568) (lf 62129722662989) (lf 15301640259)) (node (lf 14564139157) (lf 6912860231) (lf 140754468831452) (lf 14564139157)) (node (lf 56628540153895) (lf 53331750395921) (lf 3277107) (lf 56628540153895)) (node (lf 4228243495) (lf 16980353243) (lf 125353990062096) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 7583703085) (lf 53332555735073) (lf 16107462768)) (node (lf 936845489248239752) (lf 11658900734477227950124) (lf 62129856897071) (lf 15033172054)) (node (lf 120958896783508) (lf 1679555) (lf 3326211) (lf 120958896783508)) (node (lf 92919941079177) (lf 5839151123) (lf 3178845) (lf 92919941079177))) (node (node (lf 13221798021) (lf 3959857203) (lf 59380406698020) (lf 12080144436)) (node (lf 10182981059645083369476) (lf 4228358177) (lf 132507192107217) (lf 131956697071716)) (node (lf 1351843) (lf 3984911095072614285324) (lf 3162395) (lf 1351843)) (node (lf 483375) (lf 51682885648406) (lf 3178861) (lf 483375))) (node (node (lf 22541129293829) (lf 101167217803412) (lf 16108036324) (lf 15301640246)) (node (lf 117110136283269) (lf 6778691653) (lf 13946297033705294348346) (lf 117110136283269)) (node (lf 125905692598437) (lf 14027448519) (lf 3227943) (lf 125905692598437)) (node (lf 11879686309) (lf 53332555767885) (lf 3277179) (lf 11879686309))) (node (node (lf 11610988677) (lf 4228341811) (lf 68726792429645) (lf 876611)) (node (lf 118759605059732) (lf 56630687948871) (lf 1153060608667254972) (lf 118759605059732)) (node (lf 88858040197222780681601030) (lf 62128917192721) (lf 3277119) (lf 88858040197222780681601030)) (node (lf 7449600047) (lf 139103322218701) (lf 138548129792016) (lf 7449600047))))) (node (node (node (node (lf 155653) (lf 12819226767) (lf 16980353237) (lf 1335363)) (node (lf 13892722831) (lf 12685107355) (lf 139104396091621) (lf 16107724912)) (node (lf 1269907) (lf 5369282628) (lf 141304224686305) (lf 1269907)) (node (lf 1384489) (lf 132506252353741) (lf 3227973) (lf 1384489))) (node (node (lf 1409359877) (lf 91882494582086001678942224) (lf 123709823844560) (lf 13087604776)) (node (lf 1812127763) (lf 139100905971885) (lf 16175194287) (lf 16107044950)) (node (lf 104463940632718) (lf 1925327) (lf 3293449) (lf 104463940632718)) (node (lf 128104447385737) (lf 46734747664404) (lf 3342685) (lf 128104447385737))) (node (node (lf 4764803079) (lf 1482805) (lf 127558718357668) (lf 125356405981236)) (node (lf 14295408787) (lf 4161142816) (lf 9445818463007429755056) (lf 16912449638)) (node (lf 29139809902597) (lf 15906480325) (lf 3244321) (lf 29139809902597)) (node (lf 1532079) (lf 1794139) (lf 3342701) (lf 1532079))) (node (node (lf 92918464454791) (lf 30239992635415) (lf 909419) (lf 16912449590)) (node (lf 1252047976952643590) (lf 97926681115943859833552900) (lf 68726792364093) (lf 1252047976952643590)) (node (lf 125906229436549) (lf 6510223439) (lf 3195179) (lf 125906229436549)) (node (lf 12684992653) (lf 12839492374438441861196) (lf 98965710602256) (lf 12684992653)))) (node (node (node (lf 548883) (lf 3288719401) (lf 53332690001999) (lf 1335382)) (node (lf 927837190414786694) (lf 4094124085) (lf 139104396091565) (lf 123159530176596)) (node (lf 12684845197) (lf 5369266184) (lf 3195139) (lf 12684845197)) (node (lf 26940786647049) (lf 1080987069898670284) (lf 3195211) (lf 26940786647049))) (node (node (lf 4630683653) (lf 97318390276241) (lf 6913040483) (lf 125355600674856)) (node (lf 84672462880915) (lf 1564735) (lf 1974385) (lf 15033262176)) (node (lf 12751913102) (lf 5436448837) (lf 3227925) (lf 12751913102)) (node (lf 8560118009301034123428) (lf 120960776315028) (lf 3293535) (lf 8560118009301034123428))) (node (node (lf 9597689991) (lf 33538661720085) (lf 61029808136231) (lf 131953475846196)) (node (lf 1745045) (lf 581699) (lf 811091) (lf 16913358972)) (node (lf 55528894341157) (lf 1695823) (lf 3195173) (lf 55528894341157)) (node (lf 1417261) (lf 6376087635) (lf 3285391) (lf 1417261))) (node (node (lf 11342585993) (lf 30239925518358) (lf 1958123) (lf 1597526)) (node (lf 14563860617) (lf 954875284410613892) (lf 68726725247036) (lf 14563860617)) (node (lf 25841275035655) (lf 6510223437) (lf 3326251) (lf 25841275035655)) (node (lf 3288719399) (lf 15101305051) (lf 116557896908816) (lf 3288719399)))) (node (node (node (lf 1335429) (lf 3288703017) (lf 53332690051153) (lf 1335398)) (node (lf 936828446616682632) (lf 8389107765) (lf 9298240007368015970476) (lf 15772319828)) (node (lf 14832607373) (lf 745551) (lf 3260675) (lf 14832607373)) (node (lf 26391030824968) (lf 6107603027) (lf 3342667) (lf 26391030824968))) (node (node (lf 13221568645) (lf 1080961229026328744) (lf 59930162520101) (lf 131952670539816)) (node (lf 1243022085866012676) (lf 1564859) (lf 62129789829168) (lf 15301656676)) (node (lf 319523) (lf 7315497029) (lf 3211543) (lf 319523)) (node (lf 8560118009301034107016) (lf 52232641470535) (lf 3228003) (lf 8560118009301034107016))) (node (node (lf 7305658333200028598407) (lf 32988905898004) (lf 60480052314150) (lf 14227767350)) (node (lf 12147925125) (lf 1613893) (lf 8389615707) (lf 12147925125)) (node (lf 88255274414894044026257412) (lf 6375989319) (lf 3326245) (lf 88255274414894044026257412)) (node (lf 4094009381) (lf 53332555817045) (lf 3162491) (lf 4094009381))) (node (node (lf 112709673787525) (lf 4228358203) (lf 62129722662957) (lf 15302418532)) (node (lf 14564139145) (lf 6912925767) (lf 140754468831420) (lf 14564139145)) (node (lf 56627600613383) (lf 7584096337) (lf 3309875) (lf 56627600613383)) (node (lf 3154436111) (lf 123709890928845) (lf 9664512016) (lf 3154436111)))) (node (node (node (lf 1335443) (lf 3288670225) (lf 53332622934096) (lf 16912769148)) (node (lf 1204243) (lf 12685107381) (lf 13503521126143666995278) (lf 15301640278)) (node (lf 120958896783500) (lf 1794253) (lf 3350935) (lf 120958896783500)) (node (lf 101716705222823) (lf 1744981) (lf 3195229) (lf 101716705222823))) (node (node (lf 7231862348606289805445) (lf 3557187603) (lf 55531914428452) (lf 13087703092)) (node (lf 1220755) (lf 4228259873) (lf 141303419314353) (lf 138553766936676)) (node (lf 1368227) (lf 14027432133) (lf 3195163) (lf 1368227)) (node (lf 10994736881380318609442) (lf 47834259308566) (lf 3195245) (lf 10994736881380318609442))) (node (node (lf 2751537157) (lf 103366241058964) (lf 15638233256) (lf 835638)) (node (lf 1237015) (lf 5704818693) (lf 2072701) (lf 1237015)) (node (lf 99517145063557) (lf 16040730831) (lf 3260711) (lf 99517145063557)) (node (lf 12685025453) (lf 68725987057749) (lf 3309947) (lf 12685025453))) (node (node (lf 13758472325) (lf 4228341787) (lf 68726792429613) (lf 1925187)) (node (lf 118759605059720) (lf 56630687883271) (lf 17181819070) (lf 118759605059720)) (node (lf 88859811084653856798556166) (lf 101553901350691461298487312) (lf 3309887) (lf 88859811084653856798556166)) (node (lf 4058562945784431820814) (lf 15101305037) (lf 11275624488) (lf 4058562945784431820814))))) (node (node (node (node (lf 548869) (lf 16040452239) (lf 16980353229) (lf 1597603)) (node (lf 11745222791) (lf 12819325083) (lf 132507057823949) (lf 16912449603)) (node (lf 1532059) (lf 43985163288584) (lf 141304157569248) (lf 1532059)) (node (lf 26940786663461) (lf 123709085556881) (lf 3293509) (lf 26940786663461))) (node (node (lf 2483101701) (lf 97318524493969) (lf 140752589652184) (lf 116559507521576)) (node (lf 3422740499) (lf 16980091061) (lf 132507191861423) (lf 16912449622)) (node (lf 10335993998) (lf 1794243) (lf 3178765) (lf 10335993998)) (node (lf 128105521225897) (lf 50583239688212) (lf 3211615) (lf 128105521225897))) (node (node (lf 2617434119) (lf 33538661834789) (lf 129757741613220) (lf 12080431156)) (node (lf 117110136283283) (lf 4026925088) (lf 1007715) (lf 16107044971)) (node (lf 55528894308389) (lf 13758931085) (lf 3293473) (lf 55528894308389)) (node (lf 1925295) (lf 6376104027) (lf 3211631) (lf 1925295))) (node (node (lf 11342520455) (lf 34638307581975) (lf 876643) (lf 14227767363)) (node (lf 1237139) (lf 125908377247941) (lf 68727664902236) (lf 1237139)) (node (lf 6641602578041397330052) (lf 7583965263) (lf 3244331) (lf 6641602578041397330052)) (node (lf 15906349229) (lf 12839492372788973043788) (lf 9664118800) (lf 15906349229)))) (node (node (node (lf 9518817198302440767492) (lf 62125695688745) (lf 1576312652513886286) (lf 15033720928)) (node (lf 1187857) (lf 8389107771) (lf 139104127590605) (lf 125358553464916)) (node (lf 14832328845) (lf 647245) (lf 3219847) (lf 14832328845)) (node (lf 26391030841380) (lf 1008921229322190992) (lf 3244363) (lf 26391030841380))) (node (node (lf 4630814725) (lf 132503030833321) (lf 106993846205060452603936802) (lf 11275124776)) (node (lf 1220629) (lf 4228341815) (lf 62129856946257) (lf 15772418144)) (node (lf 6509830161) (lf 6241787981) (lf 3277077) (lf 6509830161)) (node (lf 8560081976655523119240) (lf 118761551593620) (lf 3318163) (lf 8560081976655523119240))) (node (node (lf 10134560903) (lf 32988906012708) (lf 60480052543558) (lf 138550545711156)) (node (lf 12147925125) (lf 680003) (lf 811059) (lf 138554572243056)) (node (lf 55528894275589) (lf 5436465223) (lf 3227941) (lf 55528894275589)) (node (lf 3288703013) (lf 8255168603) (lf 3309935) (lf 3288703013))) (node (node (lf 1206988890464952324) (lf 34088551759894) (lf 1941613) (lf 15033172035)) (node (lf 14564139159) (lf 1026932878448541828) (lf 141304224522429) (lf 14564139159)) (node (lf 56628003282983) (lf 7583965261) (lf 3211569) (lf 56628003282983)) (node (lf 4228259887) (lf 139103053766869) (lf 9664380944) (lf 4228259887)))) (node (node (node (lf 1597573) (lf 62125695672361) (lf 53332690051105) (lf 1335403)) (node (lf 936845489248256140) (lf 8389107757) (lf 1957999) (lf 131955623329876)) (node (lf 103364428988556) (lf 745539) (lf 3293443) (lf 103364428988556)) (node (lf 97318121824421) (lf 5704933395) (lf 3178833) (lf 97318121824421))) (node (node (lf 11074117765) (lf 1080961229026328720) (lf 59930162274341) (lf 138549740404776)) (node (lf 1243039678052057092) (lf 1564847) (lf 62129789599792) (lf 15301697636)) (node (lf 417827) (lf 7315628109) (lf 3277079) (lf 417827)) (node (lf 385069) (lf 52232641372183) (lf 3309923) (lf 385069))) (node (node (lf 1122313) (lf 103916265447589) (lf 495452590436827174) (lf 704566)) (node (lf 14295408773) (lf 5704884293) (lf 8389615675) (lf 14295408773)) (node (lf 99517413531813) (lf 7449731143) (lf 3162407) (lf 99517413531813)) (node (lf 7315234853) (lf 68725987057755) (lf 3187075) (lf 7315234853))) (node (node (lf 11611021453) (lf 4094124083) (lf 68727060930637) (lf 835651)) (node (lf 101165137297544) (lf 5839052807) (lf 140754468700348) (lf 101165137297544)) (node (lf 56628540203047) (lf 6510223377) (lf 3326269) (lf 56628540203047)) (node (lf 7449468967) (lf 139103322218709) (lf 15771762704) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 7583703081) (lf 53332622934048) (lf 98967321215016)) (node (lf 1543675923) (lf 139100906021045) (lf 13503521126143666798638) (lf 835670)) (node (lf 120958896734348) (lf 1925325) (lf 3178761) (lf 120958896734348)) (node (lf 101716705222821) (lf 51132995510293) (lf 3244381) (lf 101716705222821))) (node (node (lf 1105927) (lf 3959873587) (lf 59380406452260) (lf 116560312827956)) (node (lf 12147925139) (lf 4094042145) (lf 9445818464107210014896) (lf 876646)) (node (lf 1351717) (lf 14832771277) (lf 3326235) (lf 1351717)) (node (lf 1433773) (lf 51682885550102) (lf 3244397) (lf 1433773))) (node (node (lf 2751602697) (lf 846777897163456660) (lf 16108036264) (lf 876598)) (node (lf 47832446984211) (lf 6778560517) (lf 68727732019293) (lf 47832446984211)) (node (lf 125906229469349) (lf 14027448463) (lf 3309863) (lf 125906229469349)) (node (lf 11879686285) (lf 68725987057741) (lf 3342715) (lf 11879686285))) (node (node (lf 918828891648401540) (lf 8254906427) (lf 110016382146554406048989228) (lf 1597547)) (node (lf 118759605043336) (lf 5436399685) (lf 17249050865) (lf 118759605043336)) (node (lf 88859811120685952352403462) (lf 132506252353743) (lf 3326271) (lf 88859811120685952352403462)) (node (lf 12819243183) (lf 16980386013) (lf 12080930868) (lf 12819243183))))) (node (node (node (node (lf 155655) (lf 8781505959783715618958) (lf 9298167940976811344076) (lf 14228414548)) (node (lf 13892706439) (lf 104466222637210) (lf 132507057823917) (lf 16913031292)) (node (lf 1794203) (lf 4698177544) (lf 3162371) (lf 1794203)) (node (lf 22542605918217) (lf 132505178579089) (lf 3342661) (lf 22542605918217))) (node (node (lf 4630585349) (lf 132503030849705) (lf 140752589652176) (lf 11274993704)) (node (lf 3025491222364862709779) (lf 16980091053) (lf 16040714415) (lf 125359358771296)) (node (lf 12751945878) (lf 1053962173398220994) (lf 3178773) (lf 12751945878)) (node (lf 128104984289417) (lf 121510599237829) (lf 3244383) (lf 128104984289417))) (node (node (lf 4764917767) (lf 33538661834773) (lf 1062977070777794724) (lf 12080472116)) (node (lf 1220741) (lf 1597507) (lf 1007699) (lf 16108052592)) (node (lf 55528088969221) (lf 15906480269) (lf 3326241) (lf 55528088969221)) (node (lf 1925307) (lf 6241869907) (lf 3244399) (lf 1925307))) (node (node (lf 9731907717) (lf 34088551858214) (lf 1007723) (lf 14228676692)) (node (lf 1237127) (lf 117111747289221) (lf 68727664902204) (lf 1237127)) (node (lf 1368103) (lf 62128917192783) (lf 3260715) (lf 1368103)) (node (lf 15906218125) (lf 123709890978005) (lf 9664225296) (lf 15906218125)))) (node (node (node (lf 1106053) (lf 3288719377) (lf 1576312102422495310) (lf 15302156388)) (node (lf 114908697059465) (lf 68723570860085) (lf 139104127590573) (lf 14227914836)) (node (lf 14832607387) (lf 745549) (lf 3227907) (lf 14832607387)) (node (lf 22542538801160) (lf 1080978823360118928) (lf 3260747) (lf 22542538801160))) (node (node (lf 2508919334607006007301) (lf 132503030833297) (lf 1876069) (lf 11275165736)) (node (lf 46732801122323) (lf 4228309039) (lf 62129856716849) (lf 131956428636256)) (node (lf 158336117121040) (lf 7315529805) (lf 3293461) (lf 158336117121040)) (node (lf 8560118005452542083208) (lf 120960574849172) (lf 3342687) (lf 8560118005452542083208))) (node (node (lf 11208302727) (lf 32988906012692) (lf 60480052543526) (lf 548918)) (node (lf 14295408773) (lf 811075) (lf 679987) (lf 14295408773)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 3260709) (lf 88253503491431971867082756)) (node (lf 4094042157) (lf 14765744282) (lf 3342703) (lf 4094042157))) (node (node (lf 9731940485) (lf 12416622761) (lf 68727060930661) (lf 15033983072)) (node (lf 12416360585) (lf 5839118407) (lf 139104127525053) (lf 12416360585)) (node (lf 30239321546759) (lf 62128917192781) (lf 3227955) (lf 30239321546759)) (node (lf 7449485359) (lf 14832853205) (lf 123154966773776) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 3288702993) (lf 53332689952801) (lf 1925283)) (node (lf 936845489248256136) (lf 68723570810925) (lf 62129856897103) (lf 138552693194836)) (node (lf 120956615032972) (lf 12175328519692063703106) (lf 3318163) (lf 120956615032972)) (node (lf 101716168335525) (lf 6107619411) (lf 3293521) (lf 101716168335525))) (node (node (lf 13221601413) (lf 3691421747) (lf 59380406698052) (lf 12080037940)) (node (lf 1243039680132456466) (lf 4228358193) (lf 62129655382064) (lf 15772450916)) (node (lf 811043) (lf 7315496973) (lf 3293463) (lf 811043)) (node (lf 483373) (lf 51682885648454) (lf 3342691) (lf 483373))) (node (node (lf 2751537159) (lf 103366442524820) (lf 132506789388457) (lf 15033172022)) (node (lf 14295670933) (lf 6778626117) (lf 8255135803) (lf 14295670933)) (node (lf 95119098552453) (lf 7449862223) (lf 3211559) (lf 95119098552453)) (node (lf 7315365933) (lf 68725718605909) (lf 3219847) (lf 7315365933))) (node (node (lf 13758505101) (lf 8254890043) (lf 68727060930605) (lf 1597542)) (node (lf 118757323341960) (lf 6912794631) (lf 139104060407996) (lf 118757323341960)) (node (lf 56628540137479) (lf 7583965201) (lf 3211583) (lf 56628540137479)) (node (lf 4228243471) (lf 15101305045) (lf 131951059927056) (lf 4228243471)))) (node (node (node (lf 873787397950718084) (lf 62125695639569) (lf 53332622835744) (lf 11274731560)) (node (lf 3422724115) (lf 16980091067) (lf 13503516619794991923246) (lf 876630)) (node (lf 10403111055) (lf 1695939) (lf 3211529) (lf 10403111055)) (node (lf 97318121808009) (lf 50583239802948) (lf 3277149) (lf 97318121808009))) (node (node (lf 1543577607) (lf 3691405331) (lf 129757943210180) (lf 12080300084)) (node (lf 14295408787) (lf 4161241136) (lf 8892402629997261095088) (lf 1925222)) (node (lf 29140078370853) (lf 15906513101) (lf 3178785) (lf 29140078370853)) (node (lf 1417379) (lf 15101272277) (lf 3260781) (lf 1417379))) (node (node (lf 9740061023700435124228) (lf 34638307680295) (lf 1925227) (lf 1925174)) (node (lf 47832446984199) (lf 55531042086981) (lf 68727732019261) (lf 47832446984199)) (node (lf 99517413499013) (lf 16040714383) (lf 3326247) (lf 99517413499013)) (node (lf 12684992677) (lf 68725718556749) (lf 10939924496) (lf 12684992677))) (node (node (lf 9731956871) (lf 4501284810151336230938) (lf 110016824881924623630434348) (lf 1925315)) (node (lf 155037179535378) (lf 4765294601) (lf 17249050849) (lf 155037179535378)) (node (lf 96218610196615) (lf 123709085573265) (lf 3350935) (lf 96218610196615)) (node (lf 11879702671) (lf 139103053717709) (lf 1335350) (lf 11879702671))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeda26cc46709b1 0x102c1db46cf85e6 0x100c27b46d185f2 0x34c0ad825c8da7) (w 0x1b5e1c883b88dab 0x1b6606380c902c9 0x1b6e27284c7073d 0x9aa36ec34500f9)) (q (w 0xef236fc451099a 0x81404546e185e6 0x1b9626482688dc7 0x9a2373c4cf0771) (w 0xe441d046e9846e 0x40c06081148dd7 0x394073801e8ddb 0x156e2e5855a8ddf))) (q (q (w 0xeaa378c42b0899 0xe441db46f381a2 0x1bde25182068deb 0x162a37cc48309e1) (w 0x172c2df46fb8bae 0x18941df86288b7f 0x1bfe15a81c88dfb 0x722380c4cb0875)) (q (w 0x4e40aa815d0d6e 0x1c1627f84f48e07 0x38229dc5d70a75 0x14cc07147078a66) (w 0x1c2e06480f48e13 0x7ce0fb81f304cd 0x13da0fbc23704a1 0xac2386c3d108da)))) (q (q (q (w 0x145c29b470f8472 0x14de0b382668a2f 0x1c4632580d10d29 0xc5c2b485ad0b21) (w 0x31412b47138376 0x6ec28d856a8e2b 0x1c5e266843a8ad7 0x18f238cc2a509e9)) (q (w 0x187a38dc0c90196 0x72238ec63704de 0x122427c471f83b2 0xe441d14721880a) (w 0x1c9620187188e47 0xe8a393c46d09f1 0x15a40dd4729899e 0x1cae1fe87188ad3))) (q (q (w 0x1cb6305866b0ddd 0x1bbe33386070ddd 0x932397c237049d 0x31c07e4731828a) (w 0x1cd608480908e67 0x6ec29385d50ac1 0x1bec2e24737816a 0x174428746fb862e)) (q (w 0x1cee00685650e73 0x10fc22181e10925 0x1cf615181c883c3 0x10fc39fc46d096d) (w 0x1d0e1e883ae8e83 0x163214ec29d0e79 0x1ce618b800d0e72 0x1c1a39ec02d031d))))) (q (q (q (q (w 0x1436006850b0a1a 0x16323a2c2370499 0x131421c47478ba2 0x1d2e26682668e93) (w 0x7223a6c23704cd 0x4743a7c29f054e 0x1d4e0a2843a8ea3 0x10da28cc51b0a31)) (q (w 0x1d561cf851b8996 0x6323abc0c104ad 0xa4c1274759828a 0x1d761b984208eb7) (w 0xc223afc2930589 0x11dc273476186e6 0xe923b2c2930ec7 0xb641cf476785b2))) (q (q (w 0x1444287800c8ed3 0x144608281268a1f 0x19623b5c2d90c85 0xccc272476d85b2) (w 0x1cee39d81ba8edf 0xc0a3b8c3750841 0x15940dd477386e6 0x1dd626284368acb)) (q (w 0x7222c6c58d062d 0x13a23bbc2a10536 0x1dee1cf8779898e 0xf3a3bec2d90605) (w 0x8743ac43cf820e 0xa1e08282868eff 0xe7a3c0c38b0131 0x141c006478387b2)))) (q (q (q (w 0x8dc13545078a12 0x1e16267826a8a13 0x4623c3c29309cd 0x1d404a47898206) (w 0x93c26484e88f17 0x14e62ea85388f1b 0xe2a3c7c1030155 0x1e46048809700ee)) (q (w 0x24a3b0c0570ec1 0x874162479380ce 0x1e5e23784e48f2b 0xeea3ccc21b0589) (w 0x15407a479b81b6 0x1e4a3cfc0db0f3b 0xa0c154479380de 0x1e6e3cd812a8f43))) (q (q (w 0x492045c2010115 0x4b421042018206 0x1e961bb84b68f47 0x1e9e12884cd0871) (w 0xeec3d4c4cb0899 0x1eb604481288f57 0x4723d7c081012d 0x10ac22747b180ea)) (q (w 0x1ed626584508f67 0x11323dbc17108a5 0x11b427947b9898a 0x1ef63b583a28f77) (w 0x10f23dfc46f09cd 0x32412e47c188de 0x1f161bb830a8f87 0x1ed41dd47c780ba)))))) (q (q (q (q (q (w 0x1f2e08281188f93 0x1a8a3e6c48309e5 0xbcc1dd47cf85e6 0x1c7e0fe871e8fa3) (w 0xeb23e9c0850255 0x146400647d581a2 0x1f5e02e830a8a33 0x4aa3ecc2f308a5)) (q (w 0x10ac22847db8102 0xeaa3efc2f30fbb 0xcc1d647e187ea 0xc5c3a385828fc7) (w 0x1f9616c86ba8e8f 0x1b72371c35f0dc5 0x14404546dd806e 0x22e23584a880a3))) (q (q (w 0xbb2175c2d105d5 0x4ec0c042ed85a2 0x124623484908303 0x592249c4690925) (w 0x4e438f41658272 0x120623084808953 0x11f223fc46108fd 0x4cc0bc447d88c2)) (q (w 0x5f6099817c82f3 0x9020bdc13302f5 0x4e436c4135826a 0xb8e16482e28483) (w 0x12720a7c131029d 0x118c24f449d88c6 0x126e231849a893f 0x542216c4650859)))) (q (q (q (w 0x4c40a941518262 0x54e28a800c8263 0x32285c50b0019 0x15840dd400d8a26) (w 0x14562b181ba8a27 0x4d20ddc5670375 0x15c409a45618ade 0x4d62b981348ac7)) (q (w 0xc5a2b3c589062d 0x163c18b456f8b16 0x15ce2c883168ae3 0x10b218bc593062d) (w 0x16dc21645898b66 0x163e2da842c8b17 0x1362216c5b10859 0x177426c45918bb2))) (q (q (w 0x16c62ed84d88b27 0x155226cc5d309b1 0x175428945558baa 0x159e2ea85668a27) (w 0x1362216c5d50859 0x175c29444d98baa 0x152e2eb854a8a53 0x16ea2cdc5d70b35)) (q (w 0x175c28545b38bae 0x14562eb85148a17 0x14aa2b7c5d70add 0x17442a6452b8ba2) (w 0x15662e885588a9b 0x15822c1c5d10b05 0x17442c445618ba2 0x153e2e5854e8b13))))) (q (q (q (q (w 0x14822dac5cb0b91 0x172c00645218b96 0x6ee2e581ba801b 0x148a2b8c5cb0ae1) (w 0x16b429745238b5a 0x15162d685448a5f 0x165a2c2c5ad0b09 0x16b42d045978b5a)) (q (w 0x16ae2d685aa8b43 0x15ca0a9c5ad02a5 0x15fc2be45738b5a 0x154e2bf85528afb) (w 0x157a29ec57f0a79 0x15fc298455f8afe 0x15d62bf85748a63 0x7a2a3c57f0a8d))) (q (q (w 0xc7c00f457f8cfe 0xb46168801e863f 0x7a2d6c67d003d 0xc6400f42c7858e) (w 0xc96192801e8633 0x7a2dbc623003d 0x199c00f45bb8ce6 0x172e343801e8b93)) (q (w 0x7a2e8c683003d 0x194400f45d38cd6 0x175e33b801e8bab 0x7a2ecc66f003d) (w 0x17a400f45db8c76 0x7600e8326803f 0xc9a2eec605064d 0x641934015802a)))) (q (q (q (w 0xc9e30b85dc8033 0x16b22bfc6170afd 0x180c16345ad8c2a 0x162e09b858a858f) (w 0x10b22c7c1370b1d 0x4dc2c4442d826e 0x16de2fd85b68b13 0x17222ddc60f0b75)) (q (w 0x186c2e545c98c0e 0x174630c85d08b97 0x17522e9c60b0ba5 0x184c2eb45d58bfe) (w 0x176630685d88baf 0x7a2edc5fd0bb5 0x1334128401f8bbe 0x177e0a287a68bbb))) (q (q (w 0x17a6275846d0889 0x932302c1450879 0x1cea30bc1450e2e 0x50c311c23b0472) (w 0x13d231dc253049e 0x199e248865183ca 0x1e92335c15d04b1 0x1912337c22108de)) (q (w 0xbd4287467385e6 0x19de1dc83bd0732 0x96233ec2210585 0x199c278467f82b6) (w 0x13c41d483430ccf 0xb4c21b468387ea 0x1b6616983ae8d0f 0x1c5e3df84c90e61))))))) (q (q (q (q (q (q (w 0x139238fc373096d 0x1f9e21c87a7898a 0x1ce61ca83930e71 0x10ea3f4c3730615) (w 0x2b4265825d027a 0x93a3f5c3a5073e 0x5cc39d47ed8e52 0x125425947ef82da)) (q (w 0xdbc18b47f188da 0x28c07f47f386ce 0x1fd60b887b28147 0x1c36210870d096d) (w 0x12ca3fbc2650321 0x12023fcc46108c6 0x9a23fdc5730b82 0x2b41d147fd847e))) (q (q (w 0x20061e9839e8fff 0x9a2393c3d10e4d 0x1fc0954803899e 0x201e0b88450900b) (w 0x242404c16f04d5 0x203603f880b80ea 0x12c2407c36f0841 0x12c2408c46108c6)) (q (w 0x2b43a1481386ae 0x205e2378436902b 0x118423384e70d91 0x11bc1ed87e69033) (w 0xd1401b82ec9037 0xd1606b811d075e 0x134240ec46709c9 0x1354274481f847a)))) (q (q (q (w 0xb34164839e9043 0x159c2dc847e9047 0x209e0e8882588c2 0x1652414c02b0879) (w 0x74423f45958ace 0x20b623284389057 0x158613c85610ac9 0x9b2417c4cd08a1)) (q (w 0x99a418c1ed03d6 0x118440e483383da 0x20d621584d0903b 0x1d5241bc1cf09d5) (w 0x20e623c875585be 0x139241dc28d1041 0x20f623c832b0eea 0x1eca41fc04708a1))) (q (q (w 0x10e2420c1ef03d6 0xb7c39c48438856 0x211641183a1074a 0x211e1a983570899) (w 0x99a41fc045107d 0x10ac21b48498556 0x20a60a388289097 0x213619883350879)) (q (w 0x1184415856b0b85 0x214619a8436909f 0x20b2429c42b107d 0x10cc268482d88c2) (w 0x1dd4273485589ba 0x21661b1830890af 0x16ea42dc029031d 0x217600a801d0032))))) (q (q (q (q (w 0xeba41bc1d1106d 0x119421b485f81ae 0x122c279486188c2 0xea432c2a310c7) (w 0xe0404a48678682 0x13f427a48698106 0xcac19786da90d7 0x15cc2e0847c90db)) (q (w 0x21c623684c290df 0xeba439c4d309d1 0x84c2b446878d0e 0x13f443248758416) (w 0x5400c85d290cb 0xb0243bc6a1003a 0x15e415848798562 0x21f615782c290f7))) (q (q (w 0x10ea43fc393073d 0xd5422848818856 0x220e0b8842b0fea 0xeac1d6834105d9) (w 0x218a008c011018a 0xc1a1a0c1c9053a 0x5ac0c8488585a6 0x222600a82ec910f)) (q (w 0x2002207c3c5081d 0x11bc25b48018726 0xd661ac838a9117 0x107a1b8c3710841) (w 0xa243bd488d86ea 0x642e847eb8fd6 0x1392447c6c7003a 0xa54162489189a6)))) (q (q (q (w 0x4f40b8818c9127 0x1eee14487ba912b 0x122624483ff09e1 0x225e11480810129) (w 0x127a44cc07f0121 0xd4c20f489b82e2 0xb0a44ec3630606 0x11e421b48419082)) (q (w 0x208c332489f85ae 0xd0e1a182ec9143 0x228e16582c90605 0x1702452c847083d) (w 0x5d413348a78b0a 0x5dc13548a9855e 0xd441a6844c9157 0x1272452c8a5115b))) (q (q (w 0x85c16248af8b8a 0x22ce0ea814e9163 0x12ca45ac0c904ad 0x39c2db48b788de) (w 0x8843d248b981ca 0x1fae16c87ea9177 0xc1a45ec46f10ad 0x11b422348bf85b2)) (q (w 0x230e1b9841e9183 0x3ea462c06701f9 0x1132463c06101ce 0x3f2464c49705e2) (w 0x262465c0f9009a 0x1ed436748cd80ea 0x1e76056879c919f 0x23461b18531062d)))))) (q (q (q (q (q (w 0x10ea469c1d51049 0x146c1d148d585b2 0x235e204841c8a37 0x20dc16248d987aa) (w 0xf2c1d048db852a 0xa4c38b43cb878a 0x1cce03487328e2f 0xc1a46ec3db1045)) (q (w 0xb1a46fc2c90596 0x128c27d40a98152 0x13ec102812a91c3 0x2a606780a891c7) (w 0x1dca379c3bf0de5 0x13c23b9c2c90596 0x10dc33848e589fa 0xb3c164846d0906))) (q (q (w 0x239e3b9868111ca 0x23a616782c9086d 0x19d2475c389084d 0xc44165849d08aa) (w 0x173c3b98455859e 0x180446d88ed8ad6 0x23be15682af0cf2 0xb9c34083870691)) (q (w 0x11b400a87730802 0x179c275806f0106 0x19ec477812d0572 0x179a477c2ab0256) (w 0x72c10b81c90102 0xb14476867b0c06 0xb1c477841509c2 0x134408281030256)))) (q (q (q (w 0xedc06d826104ca 0x180416682cb0776 0xabc15582cf0cf2 0x2043a848ed855a) (w 0x1d4633d860300de 0x13f4477c7730d01 0x1d4437148f189f6 0x100c16388f10f36)) (q (w 0xaac16682cb0206 0x199447686850152 0x86414882c48ea3 0x16d40dd80b308aa) (w 0x134426c85910a4e 0xeec20a826104ca 0x237439188a10dea 0xabc15687510736))) (q (q (w 0x19e430082cd0596 0xb3c164800b000a 0x2240954261862a 0x1ec0e48015056a) (w 0xa24163811d00f2 0x36c16081050206 0x1bd41dd83d1082a 0x199439180ad1142)) (q (w 0xb3433d86030596 0x239a22ac2610592 0x57412e44d98806 0x136422a45b584de) (w 0x1cda26cc64f020e 0x135420a883703d6 0x134416082bf049e 0xb3411b82930e9a))))) (q (q (q (q (w 0x2c00286790c02 0x105c4514737859e 0x20c1c380148ea3 0x19c03780910132) (w 0x87410d86810bce 0x1b523cdc2090cf6 0xb1c3cd862104de 0xb0c16082890206)) (q (w 0xedc39b86390ea2 0x11541cd84d90d0a 0x41c16682cb04c2 0x9dc40f42618c9e) (w 0x19b4130866888ab 0xb3416583ba84c3 0x3dc02a830489b3 0xb241658723015a))) (q (q (w 0xec401980f6860b 0xd8418286650152 0x15418340338846 0x17a054c2c90596) (w 0x16a4340852106ee 0x14188840d0a02 0x2620883150012 0x10342d285290165)) (q (w 0xc5400580050622 0x60c13882430822 0xb2c18388a30012 0xd84181400b8592) (w 0x3d40058427060b 0xb2416587230152 0x199439180ad0cca 0xb2c1db8033077e)))) (q (q (q (w 0x136406d82c9059a 0xb1a005c2610cd2 0x2282005c00b0206 0x13ea019c3d1077e) (w 0xf4441143118942 0xc541fb8664862b 0x1d4a005c2610016 0x201a130c2cf0592)) (q (w 0xeba18ac2cf0596 0x1ac07a452185d2 0x19c3b885e68ea3 0x1e6c09685e68f37) (w 0x2374336479b80ce 0x239e10d82c29143 0x23b61b083d10845 0x18821f9c3f30761))) (q (q (w 0x39c0954315862a 0x93c05683ac91e3 0x23d6056824e91e7 0x25c0ee82850dfd) (w 0x179c03f80930256 0xc1c1b0837500aa 0x19ec30182cb1146 0x77626c80db0592)) (q (w 0x1fc03a86ff0255 0x3da142c67b0c06 0x1bfe16482cd0ffe 0x77600581dd0cd1) (w 0x19a23ffc4ff0849 0x199247bc0db09b2 0x2a407b86ff0196 0xa1404946ff91ee)))))))) (q (q (q (q (q (q (q (w 0x109c004805d0bce 0xcc451830706c2 0x41416682cb076e 0x23dc37f86690592) (w 0xa1600581dd0cda 0x109c2f3805d0011 0xc1c142836100fe 0xedc16480331146)) (q (w 0x2c37f86690596 0x2a416681dd0cda 0x9c43bb81188017 0x109c10180090306) (w 0x154093812501ea 0xc1c05680db06c2 0xe8c37a84d91146 0xb3433d86030596))) (q (q (w 0x1994334800b0592 0x237a004c033077e 0xc5433a403380ba 0x2600486fe8153) (w 0x1d8a0eec35b09f5 0xddc25a4285852a 0x87425a43158442 0x19d614984ea86b7)) (q (w 0x1bfe16682cb076d 0x49a3b1c2930499 0x36c13448f78556 0x23ee03b809891f3) (w 0xa943e648fd870e 0x129625284bc91ff 0x1cda480c18308b5 0xedc33447378556)))) (q (q (q (w 0x19b2165c2cd0596 0x49c32780090e6e 0xb2c33484d901b6 0x1a141cd87378016) (w 0x2ac16349038806 0x49407b804b0f36 0x2c33484d901b6 0x241606880090cda)) (q (w 0x179c13780330c41 0x241e025807f01ea 0x1c431080330bcd 0x57c07a803b04de) (w 0x2ac48382c70f36 0x49415a82b30392 0x19a426c80db024e 0x18e40688905074e))) (q (q (w 0x2c33d86031206 0xce1e880090cda 0xf44019839f0cc9 0x19aa019c2c9059a) (w 0x2a4327407184de 0xe7a054c0d100e2 0x2445043a787b6 0xabc20b82c08bcf)) (q (w 0x13a426a85131146 0x53c12e85490512 0x19e4300818304de 0x4f40688243000a) (w 0xb3c21b847b0876 0xb2c05486710592 0x1994004866d0c9e 0x23dc16140058bce))))) (q (q (q (q (w 0x105c26c818b01b6 0x1884451866911be 0x10ec00582cb000a 0xb2416780090cda) (w 0x179c33280a90ce2 0x10640c582c4800b 0x2433688a311be 0x138c12c826f0c42)) (q (w 0x10ec21b813d000a 0x19c406882cf0592 0x1a142f386650152 0x18e446e8736800b) (w 0x243368685000a 0x2e23688e8800b 0x2392054c0db04d5 0x2c019c0050066))) (q (q (w 0x19c4004866d11de 0x1a0424180328017 0x19b43b980050016 0x1cfc27b40058012) (w 0x2e06580f68013 0x2392019c361084d 0x7d424e414f8906 0x136610d81928597)) (q (w 0x179e1fa84ff09e1 0xafa300c0d104b1 0xf4427b464f8412 0x57405e82588cf3) (w 0x1cfe2ac817c8e6f 0x165e1bd85970ab9 0x17223b9c6e704d5 0x1a4c00c8015003a)))) (q (q (q (w 0xa1e15982868f37 0x8bc11481c90eee 0x2f406685c89143 0x2ec06385c89147) (w 0xab404e873a91bf 0x239613388a904d6 0xc5a474c3910775 0x592477c335078a)) (q (w 0x7d40bc41658072 0x1462481c44d08a2 0x1dea482c0af0162 0xa040e4490787b6) (w 0x13d427881e51213 0x1b1c00a888e9217 0xa428c88ee911f 0x934274824f09ce))) (q (q (w 0xd401881a8921b 0xd6311824e8063 0x13a2311c0e701ed 0xf0407c490f852e) (w 0x244e17e841a9223 0x8dc11d802d0a19 0x14361ce824f04a6 0x153406f880902a1)) (q (w 0x24562b4856502a6 0x13aa48bc3cd0b25 0xd7c045491983aa 0x2464126408b840a) (w 0x70c1544205852e 0x1241dd41c3837a 0x11421afc0df04d6 0x15cc2d8491985e6)))))) (q (q (q (q (q (w 0x24761c887d09237 0x4ce09b81331231 0xe7a09bc0d90cfd 0x184233cc3910cf2) (w 0xa2427b41338266 0x12dc16283d108da 0xde409686118842 0x125427d43798442)) (q (w 0x24661b984b48cff 0x139a48fc3db0dd5 0x9bc3a8492188fa 0x4ce09986089247) (w 0x1242304c6fb0939 0x3da37dc34703ce 0xf6440749258782 0x249e20184f4901f))) (q (q (w 0x8943d749298512 0xf92496c06b1257 0xcb425b492f865a 0xa243934931866a) (w 0x24ce01c82ea8e4f 0x16222c7c2cf0b1d 0xb3c2c54589859e 0x10b6167842c8b17)) (q (w 0x23fa451c0d11145 0x118447748ff89fa 0x1cde137873691df 0x1a0a41cc3df1071) (w 0x11843fd468389fe 0x20f6196883c8ff7 0x7da436c3df10d9 0xf6418b4935828a)))) (q (q (q (w 0x10ac3a9493787a6 0x1da439386048ea7 0x1bec08e47278c2e 0x27441f873a8df7) (w 0x94412681ed04e6 0x8dc3a6826b031a 0x93239dc13302e2 0x8dc39d818d039e)) (q (w 0x8c12841cf82e2 0x73e0028237039e 0x5c40c787f508c6 0x534128473b8856) (w 0x24ee1c887689273 0x9aa475c50111d5 0xfc438c493d82e2 0xe8c4828936927f))) (q (q (w 0x99a4a0c1330ed2 0x113a4a1c27304ea 0x7bc0f6874b8e96 0x251e179844c928b) (w 0x1b6418149498856 0x217635b885c9297 0x22d24a6c04102f1 0x169420648b584de)) (q (w 0x11c421b494f8ade 0x9aa4a8c4cb05ae 0xe7a4a9c0dd047e 0x127a4aac3df0ede) (w 0x149c059495783ea 0x24424acc1330a0e 0xd3c184495b84de 0x4c24aec2ef0dea))))) (q (q (q (q (w 0x1524098495f839a 0x231606688c492c3 0x1d2623787490f7d 0x258e07380e50bb1) (w 0x6400a801d003d 0x37c4ac49658bea 0xff427b496781ba 0xe0c1fd842692d3)) (q (w 0x7ac0fa84b492d7 0x12d40e887fa92db 0xa54274496f8962 0x1eb615a87ac92e3) (w 0x46410181e31211 0x78e0938125022e 0x9a4133804501c5 0x31433580108407))) (q (q (w 0x107c196841c818b 0x18ee099863a8cd7 0x141a3f7c1330fdd 0x4cc00645078266) (w 0x142e099850a801b 0x146239cc1330e71 0x4cc28745198266 0x54e09981528a1f)) (q (w 0x15aa2b4c1330ad1 0x4cc2b2456b8266 0x144e09985128acb 0x6ea28ac1330a29) (w 0x4cc33b41bb8266 0x211609988448cef 0x1582389c1330e25 0x4cc43a45618266)))) (q (q (q (w 0x213e099884e90eb 0x1432472c13311c9 0x4cc01a450d8266 0x2426099890c806b) (w 0x2452482c1331209 0xd8426141338266 0xb5c21b44c38412 0x1ac2f9490d8e26)) (q (w 0x54c2ae817a922b 0x25d62b8859e92e7 0x54c2b44977925e 0x54c2ae817892f3) (w 0x189a4bdc09d107e 0x17e24bec69b028a 0x54c2a8497f86ea 0x15640bc498182a2))) (q (q (w 0xf2448d41798aca 0x1762422c4d1108a 0x1ab400e80150032 0x260e28c83169237) (w 0xb0416282ad10e9 0xd8c1778302930b 0x9ac266844e930f 0x262e0a282509313)) (q (w 0x135426984790e25 0x4724c6c4e909d6 0x26020f3c1e703ca 0x2606126824f0052) (w 0xbcc17a89050b15 0x1c1e2858706931f 0x93243dc1bb10f5 0x2744ac49918296))))))) (q (q (q (q (q (q (w 0x102c204858c9327 0x265e16a8982932b 0x11024ccc46909e5 0x11a418e843f1266) (w 0x266e0b8874c9267 0x1c4a4cec46b09f5 0x5c40c8499f88ee 0x268e073857e9343)) (q (w 0x1b2a4d2c2f30605 0x11a427849a78da6 0x11040b2843e9353 0x26ae23481c102cb) (w 0x26b606d88e90d25 0xee24d7c0c701e9 0x3342bf49b181ba 0x1c1c1dd49b3817a))) (q (q (w 0xf141a78982936b 0xeec181809d065a 0xb641d1839f076e 0x26de33d845f0722) (w 0xaac4dcc2090585 0x1adc38184409377 0x1c0e23481c7038a 0x251a3e1c7c30c91)) (q (w 0xa2445a49bd898a 0x39c072857e937f 0x34409b819f01ea 0x1a4a0cfc26f0c02) (w 0x1a8435f819f123a 0x67c13287de833f 0x1afc381865f0d42 0x67c4df82be833f)))) (q (q (q (w 0xa4c4d3419f8412 0x2632381c4690512 0xf342c8840d082a 0xeec1dc84d105f2) (w 0x9ac0bb850f0732 0x6ec2b2842b0cf6 0x247622f85150b4a 0x247406f826511c9)) (q (w 0x93c156814b029a 0x117c15f82c5049a 0x8dc45482090cf6 0x2bc287491d8d7e) (w 0xd7c375839f0056 0x1a4c27b839107a2 0xa2c38185650d96 0x247414482910526))) (q (q (w 0x22a433d846908be 0x1a4a48ec6bf046e 0xa4c38186cb0cf2 0x4f4169824d0512) (w 0x247435b8441087e 0x197c0cf8649046e 0xc0a0cfc4690d42 0x1c4a33cc2f1115a)) (q (w 0x56c2bf491d855e 0x26fe06d87d0934f 0x27060e981d70871 0x1ada4e1c293057d) (w 0xa442b549339266 0x32412c49c58516 0x8e411d87ee938f 0xa3414a87128fdf))))) (q (q (q (q (w 0x272e28587089393 0x110435087df0d6d 0xbcc38449cd88d2 0x133411f84510a16) (w 0x19ec155826d04ce 0x233a384c65f0d7e 0x4f44e648cf85e6 0x82432f8171031a)) (q (w 0x67e0cf86bf0c62 0x1f2617d80df0f91 0x268402b805b0e11 0x1afc104865f02e2) (w 0x27360b888ce8e13 0x1a82384c7091339 0xa34389841b0812 0x1b2c0eb847509c6))) (q (q (w 0x125c4cc84b70932 0x8c436383731232 0xb0c144812d0bea 0x117c4ce82ab057e) (w 0x18c435f82090cf6 0x3943a849cf8e12 0x42409249d18176 0x1fc073809301ea)) (q (w 0x454276850493a7 0x31c3a8811f022e 0x274c2bf879300de 0xc8c18e838b13a2) (w 0x8cc0d381a50822 0x67c4e784bb046a 0x159211ac1c1038a 0xf5c272438b8a9a)))) (q (q (q (w 0xefc46544ed89a6 0xc74175857f01a2 0x3d41df89ac939f 0x1cbc32f49ad81fa) (w 0xbcc4d680ad13a7 0x271c32482930d42 0x1b2c0d381a1034a 0x70425d84ff0466)) (q (w 0x1ab40cf86bf038a 0xa4c4e94233846a 0x3344e784448977 0x13c24e7c4690e6e) (w 0x12ec36589990222 0x26b405689cf0c92 0x1a8435f82f308d2 0x67c0d381a1034a))) (q (q (w 0x44611a86ad0466 0x69e23582ab09f5 0x8d60b8882f04cd 0x8cc08887090c61) (w 0xa2414987c28223 0x6840d38209057e 0x8cc0cf845b034a 0xa2427941118222)) (q (w 0x69c1048469057e 0x44608886cb0466 0x173a0cfc0af0e0d 0xbcc35041a18ad6) (w 0x12ee09e824c8467 0x210a384c4990e25 0x132c4a347c3828a 0xdcc20d482f8d9e)))))) (q (q (q (q (q (w 0x274e26786ce939f 0x1c4a4eac1710fbd 0x13c24ebc47308e2 0x1f624ecc46907fa) (w 0x87415f49db82e2 0x277e16c83a293bb 0x1faa4f0c3d50835 0x22cc21b49e387b6)) (q (w 0x8e412648b38876 0x279e11e826693cb 0x21fe16c83d710fd 0x64a4f4c5130b71) (w 0xdea4f5c1410426 0xb8421d437b8b2a 0xbec3ee4595828e 0xcc421049ed82e6))) (q (q (w 0x10824f7c36b0616 0x27c61b582d710a2 0x25a24f9c50b0ad9 0x143a4fac469054a) (w 0x12da4fbc56502de 0xf1427249f9843a 0xf543f949fb89a6 0x139a4fec41d083e)) (q (w 0x26a24ffc4d5051e 0xb6440b49a987ea 0x86415f48178856 0x7442584a01852a) (w 0x281637086be9407 0xc0a07fc0ff04fd 0xf642104a0785ae 0x282e23484449413)))) (q (q (q (w 0x155a080c27b0201 0x23a213dc17b0a2a 0x94287485390a6 0x254c0c6819101be) (w 0x2552507c26d141b 0x1f408e4a118722 0x15fc03086229427 0x47408180370dba)) (q (w 0xfdc06583b10232 0x1944d94a158382 0x24ca4d9c0f901f6 0x1a4c35f845d102e) (w 0x8d2499c5010d8e 0x69c35f8a1785e6 0x18c449981a78cbe 0x27d436583bf1267))) (q (q (w 0xd8428084c09433 0xb64337830b0d8e 0x17d42bf87370d6e 0x154032806b00d2) (w 0x19be088846908d6 0x19bc4d682330d7d 0x1b2c0648a1904de 0x26b61df869313ea)) (q (w 0x18c406d826f1365 0xe4435f81a70fa2 0x26a627f89a90d26 0x1afa499c39b1265) (w 0x24cc36549b39342 0xfdc1d549339352 0x26b449986930192 0x31434949338d5a))))) (q (q (q (q (w 0x3f4034857f0cde 0x324499826f1196 0x1ab44d689a90d96 0x232e27f89d88cdf) (w 0x24ce35b845d1355 0x18c40d381450a02 0xa4c32f8237049a 0x69e32488cb0d96)) (q (w 0xbac1e880370239 0x1adc4c08445040a 0x60c35f8233136e 0x2bc058813d034e) (w 0x1cbc1af824d015a 0xaa4149865f046e 0x71c0e088cb0d96 0x192433d8469063a))) (q (q (w 0xefc34983910cde 0xe2426041a78d5a 0x86c36385f50a02 0x444234846b043a) (w 0x13fc1fe84248467 0x3f402a89b285d7 0x2b431882710466 0x8ce324865f0e5e)) (q (w 0x8140e688ed096d 0x13543df48cb83aa 0x117c46589810aca 0x1ada465c24d0cf6) (w 0x109422b83d10ed2 0x232c3638501097a 0xd7c28786bf1152 0x11a42358391015e)))) (q (q (q (w 0x93401481110cf6 0x8dc11981830e5e 0x197c17586cb0526 0x1ab433781a70c92) (w 0x8cc50a86928467 0x71c0e082eb0552 0x1a840d3866f0d5a 0x71e064895a834f)) (q (w 0x254a119c4c5089d 0x1afc09982eb82e2 0x19be02e8308897b 0x282c34982d30e45) (w 0x70405682410196 0x90603489ae8383 0x1ab612d88950d7d 0x192432f80c9054a))) (q (q (w 0xa944cc4895843a 0x192444a86c709fa 0x1ab6356865e912b 0x267415582bf0512) (w 0x10443638505043a 0x1afa465c1a70192 0x25e2476c65f139a 0x634275802503aa)) (q (w 0x117c15d84151342 0xabc15681a70cf6 0x13aa4ccc6bf02e2 0x15cc1ee8421065e) (w 0x1f244a98999130a 0x102c20486bf02e2 0x197c33d845f11da 0x23b43184999834e))))))))) (q (q (q (q (q (q (q (q (w 0x624017815291db 0x37448380b7030a 0xcdc297826706be 0x1c4c26486e50666) (w 0x1de427484eb10ea 0x102c20484151076 0x2254365867b08be 0xb0415f820b0426)) (q (w 0x266447681a70cbe 0xbe31888950d96 0xa2406482b70d59 0xcde1ed8768816f) (w 0xa2406482bd0d59 0x132c45246ad8c62 0x1c4c1a683b70d7e 0x1074335820b07aa))) (q (q (w 0x117c35682c3083e 0xa5414681a70cf6 0x1082476c631016e 0x1c4c4ccc3dd06d6) (w 0x102435682c30416 0xa5405b88ed0816 0x19ec22f802f051a 0x225436581a70c92)) (q (w 0x1b544d1402f8c62 0x32449182a513a2 0x18c42fa80b784de 0x69c324889506f2) (w 0x15fc03787808d5b 0x2744035892301ce 0xc8c18e812d0bea 0x9bc0d384110222)))) (q (q (q (w 0x39c4d389c68f03 0x17d444ac92301ca 0x9bc06482c50442 0x1a4c1e8834491db) (w 0x4f4237881b0fce 0xa242da825d0d6e 0x18c4137878111da 0x1ab436588cb0192)) (q (w 0x1ab60d386490d8e 0x13f426080b70719 0x11a4191831d08d6 0x2de0d384110222) (w 0x15fc0ad81810351 0x1ac49189d101ce 0x4440e2812d0bea 0x2252088c26f034e))) (q (q (w 0x22340d3418184de 0xc761ee8370838b 0x85c191c2ad0e25 0x117c16282c103da) (w 0x21f210bc65f0cf6 0xa542b58371841e 0xc7418b8217051a 0x17d40e2840b0812)) (q (w 0x1b2c06481110302 0x117c356802f016e 0x192432f81a70cf6 0x70449a86b6805f) (w 0x244205bc631015a 0x104438182b911f2 0x24ca088c1a7046e 0x2dc088824d028a))))) (q (q (q (q (w 0x197c1218271046e 0x24da05bc02f0c62 0x117c20e841f06ce 0xc5a088c1a70cf6) (w 0x203c088840b0812 0xa2c15786930ad6 0xb1416187030522 0x19ec22f821d016e)) (q (w 0x1b1c318802f0cbe 0x37c28740b7834e 0x6064a987730223 0x12f20e0c2ad0ac9) (w 0x19ec22f82ad055e 0xafc0c2874c838b 0x51409f81c5042f 0x71611b824d0286))) (q (q (w 0x1b2c1c6c4fd09e5 0x2dc0e282890526 0xbc32f84690c62 0x197c1328a04816f) (w 0x8640ea871e838b 0x7140c08565097b 0x19ec22f82ad055e 0x69c127824d0052)) (q (w 0x606017865f046e 0x1fcc23882df0671 0x1b4426b858d126e 0x2d4215839109a2) (w 0x149c2b4817b00da 0x54c28785570a4a 0x260428585070a32 0x88410880df01ba)))) (q (q (q (w 0xafc3a682690432 0x60c33d845f0302 0x93c1268029016e 0xbc32f8237034e) (w 0x734096822280db 0x142c15f82c10ada 0x5dc37080dd04ca 0x1b435f88a9119e)) (q (w 0x19ec127824d0052 0x60c017865f046e 0xe82036c1a7016e 0x15a449b81530162) (w 0x117c45486d10ad6 0xe4411b81a70cf6 0x3ee1e080fa8303 0x60606e81810d7d))) (q (q (w 0x1a4c1c886d706be 0x1b438182910516 0x1b6017865f046e 0x16441cc883502a1) (w 0x15940dd81530a9a 0x71633d845f0ad2 0x7541628417096d 0x5dc3e443398432)) (q (w 0x141426d81c50a4b 0xab415784fb0d7e 0x60c208846b0556 0x93c0148409016e) (w 0x8dc12686c70672 0x69c32f802f00da 0x11c43aa80b4838b 0x141c4c089950a4e)))))) (q (q (q (q (q (w 0x105406f80dd0a1e 0xce40e282c104d2 0x60c33d845f0d8e 0x934014806d016e) (w 0x197c11b81a7049e 0x26340a841c5805e 0x1c4c2b283dd0a9a 0xce60d3867b08be)) (q (w 0x73410284150589 0x13ec27e86cb0672 0x11ac15582ad055e 0x88a19cc1a7046e) (w 0x4b406f80dd13e6 0x1d3413481eb039a 0x12ac19c82bf0582 0x93c1268029038a))) (q (q (w 0xbc32f82370cf6 0x102420580b70306 0x1c4a05bc1a700da 0x117c15782b9101e) (w 0x9a20e2c1a70cf6 0x102c11b81c50302 0xa2c14881a70812 0x1b1a0c0c7030d26)) (q (w 0xe441af8181071a 0xa4c38186cb0d26 0x8dc23480b70512 0xbe036802f0cbe) (w 0x1b60f881f9089d 0xafc3a681850499 0x3429a40b7846e 0x15444241818406)))) (q (q (q (w 0x71616d83a4834f 0x51421581cf031d 0x1da416c8700839f 0x88e09688e68407) (w 0x1d9c265824b0875 0xbc35043398ed2 0xe361e08622805f 0x15a222fc0b10a1d)) (q (w 0x12d2234c5730282 0x264a235c357069e 0xe4436b83b7008e 0x51c0c9456d800a) (w 0xeea2c8c0230aff 0x37c28c45f586a6 0x64401f88e88c63 0xe7a0b9c17305f6))) (q (q (w 0x1342324c2df10a2 0xbec429465f8792 0x15c42cf83e28cf7 0x1a4e18983e28ae3) (w 0x21ca350c39113bd 0x118c4c146ad87ae 0x1ade0b887f512a6 0x5f235fc2790269)) (q (w 0x1b1e0c7819303d6 0xf8a365c049031d 0x6dc09a46d18b32 0x135449047018262) (w 0x159c38985b90e07 0x1354273471f87ae 0x6440da817c8eab 0x1e06363895f0262))))) (q (q (q (q (w 0x1b462b3871f0da1 0x1c0a38fc4b10d89 0xccc1cf4703851a 0x206e2d884d0901f) (w 0x54c2ab85510f01 0x257c0c848358a16 0x119c3c34851831e 0x52c129485388c2)) (q (w 0x6143d948738522 0x15242ac8780830b 0x21423d9c5670b1a 0x1e0243ec4d104c6) (w 0x10b42c585490abe 0x13441e487b2910b 0x1ece41a80a5110a 0x162c2a883c910f9))) (q (q (w 0x14640a9831710fb 0xbfc17987b301ba 0xcc4002839105de 0x13fc37c4895808e) (w 0x1934321864b1197 0x145c07048e78c82 0x1b5c16d889491db 0x1b4244ac391076e)) (q (w 0x1b461eb8713051a 0x145247cc28d0ea9 0x155c381c5b30e06 0x87436882f90d8e) (w 0x64c0c781eb0426 0x24861988027005a 0x248e16d82ef1305 0xe441d088950745)))) (q (q (q (w 0x54c43e48958d42 0xe4416d89230a32 0x11c06e82f305fe 0x8743fc487d8662) (w 0x63c131865c8ff3 0x324144825b027a 0x140437c86c909ce 0xf4436b87f90d8a)) (q (w 0x119426884610742 0x1ad417f84670722 0x1a8444a86ab0c8e 0x1a861c883b70746) (w 0x1c6239fc73f0ac9 0x9dc268489589fa 0xbfc43e87b29267 0xe4436782db05de))) (q (q (w 0x1416c80470662 0x1ece36b8391076e 0x98c09e82ff031d 0x324152865d04b6) (w 0x119432386c909a2 0x1a841ed87b308ce 0x1b5c1d083a3076e 0x8c42d46a18722)) (q (w 0x8c01481928f67 0x21f6476887490b7 0x195c476c4ff0e55 0xbbc1bd830a931b) (w 0xf7c1eb865d133b 0x86c10e898d0cc6 0x142b6802310b6 0x268e1c883b7073a))))))) (q (q (q (q (q (q (w 0xa94382886b0d5d 0x17e447586cc934f 0x119426849a98d62 0xf5c4ce89ab88ce) (w 0x98c4d389a907be 0x216c0c7821b043a 0x142b680230052 0xedc36b839d07a2)) (q (w 0x1f6a4cec9a30722 0x225433049a3856a 0x94a44ac663043a 0x67a4d6c13f0522) (w 0xb6441a419f8162 0x75c23f48358056 0x26be0a285df04a6 0x11c4d9c0050e0d))) (q (q (w 0xbfc17986c6936f 0x14023819e938f 0x14e03f8052833f 0x1db44e8c6f90cc1) (w 0x140a1870693b3 0x21f40c949f3808e 0x94411c89b7004e 0xedc1d1804713e6)) (q (w 0x1aba43ec6d70722 0xbf425b89d909fe 0x1964222846d0906 0x1b0a4dbc2d307a2) (w 0x4f44db89f385e6 0x26de1058293028a 0xf8c2cc82ef0acd 0xbcc2c449f58662)))) (q (q (q (w 0xf244db84d10aca 0xe44145829313ea 0x26de09f8145000a 0xbbc17985730b1d) (w 0x27d427084d1140b 0x15cc40d4a0b8662 0x93a50ac2ef140a 0x21f411d8251136e)) (q (w 0xe441db83a10746 0x206414986c890fb 0x1b1428086f9136f 0x1aac2ef86b50ff2) (w 0xe841e8887d08c2 0x120243ec3910d42 0xf5c2c64a19866a 0xff43534a1b87be))) (q (q (w 0x287e2418444943b 0x2792510c3fd0d5d 0xbfc41a49e5851e 0xc34349483585e6) (w 0xedc0cf887c8d27 0x165a0cfc6d70722 0x1b1c10d821d065a 0x8c014885b0616)) (q (w 0xbcc41a839f0ada 0x165e002839105de 0x165a4d9c09d1365 0xedc023887d013a) (w 0x67e0cf86d70722 0xcc4491858f0cbd 0x7dc1d083a3028a 0xbcc1c882371356))))) (q (q (q (q (w 0x1d340c3830a8b2f 0x164c1f182ad065a 0x5144c784d10792 0xe742d182370722) (w 0x6340b4856490fb 0x5a40f981fa9447 0x135c0998875055e 0xe7c26882d51246)) (q (w 0x126c2cb887d131e 0xe444d582ef05e6 0x8dc28c85cf02a6 0x23920f9c13f028a) (w 0x50c0fb41fb82e2 0x54c2cb449b8162 0xbfc3fb44d78936 0x21f410e839f057e))) (q (q (w 0x14641c881f30496 0x37406f84d70936 0xa2c43a8a2283e7 0x165e11b824d0522) (w 0x286c275880f062d 0x165c12581f30d5a 0x14641c882371356 0x135c24d81530a1e)) (q (w 0x7ce17780dd01be 0x64a26bc1870e99 0xabc2b247f785fe 0x86c26882bf04fa) (w 0x26140fd812f0b1e 0x142cb8293027e 0x203e2a182371356 0x7ca43ec33309d5)))) (q (q (q (w 0x9f426841f3800a 0x15b43504a2384ce 0x1b5c1c883b703e6 0x13242724a25833e) (w 0x1904475864a944f 0x86c10e899d0bc6 0xac42d839f07a2 0xedc0f986a1144a)) (q (w 0x67e1c8819f0dae 0x91414589ab1429 0x64c20d83d30a1a 0x1417f82fd05aa) (w 0x7ce1c883b7008e 0x1fe4122c14f0d89 0x241449b86b50d92 0x7cc1cf83a307a2))) (q (q (w 0xbbc36b8047000a 0x14320f9c391076e 0x1417e841f057a 0x914364499d808e) (w 0xe8c48289370d6a 0x141c883d1133a 0xe7a122c2ef008e 0x87412289139226)) (q (w 0x24cc12742458722 0x2814491823b142a 0x24141d189338722 0xe441e983d9126e) (w 0x9140f9499d85de 0x7ce1c886d7076e 0xedc0f983db1225 0x192a0f9c19f0722)))))) (q (q (q (q (q (w 0x916321864d029e 0x106426882771309 0xc2c50a8a050ae6 0x225413189ab05de) (w 0x63c1db821d048a 0x15b401180290326 0xf4400283910dae 0x67c1ed83d907a6)) (q (w 0x9de0f986a1073a 0xe441cf802b0ad9 0x7cc3508277112b 0x143c2cb870683e7) (w 0xe441db804702a6 0x2c405780050dae 0xe440a2882d13be 0xaf420f427783e6))) (q (q (w 0x5f413280a304fe 0xd342dc85390aaa 0x11c413882b109e 0x10ac10e81d103d6) (w 0x20a40c784cd098a 0x8c01485910b2a 0x141e983d90ada 0x9dc35081f3033e)) (q (w 0x22541c883b70dae 0x2252051c2770d42 0x1a840cf80a307b6 0x13f435740a384ee) (w 0x7ce4e8819f89fe 0x109c2fc83610cdd 0x24ca13bc50111d6 0x13f4330427f85ea)))) (q (q (q (w 0x198c29cc65913a2 0x15561c883a107a2 0x14e22b6c03f0611 0xff435546a187a2) (w 0xb5417a8922904f 0x63c09e8a1e9267 0x143838045007e 0x155c12489c6943f)) (q (w 0xbd41e6850b09a2 0x287c1dd8933131e 0x2bc05880050722 0x2744510882705a6) (w 0x24ca413c19f0cb2 0x287c1dd87d10d7a 0x198416980050722 0xe7c41384090cb2))) (q (q (w 0x2bc05883910d42 0x155605185550cc6 0x170420585a10d25 0x26b4426847f104a) (w 0xe441d085df0796 0x10c365447f828a 0x67c16c87268b43 0x27b432d46a18722)) (q (w 0x1c9c16f89950a1e 0x514416839109fa 0x2c400286a10cc2 0xfc0c746a1815e) (w 0x11fc35086628d97 0x1b2a23fc0050146 0x16862d083bb008a 0x103223fc47f0aa9))))) (q (q (q (q (w 0x15bc25b85a50826 0xf2c4d683310ff6 0x11ac3fc83a10746 0xccc25b4555843a) (w 0x1b2e49885708d43 0xd8425b846d09e1 0x209610e8727884e 0x195a413c65707fa)) (q (w 0x1b2a413c82709fe 0x198a365c46b078a 0x1a8418b4827904e 0xccc3fd46a18fe6) (w 0x92c1628417096e 0x1a8448285a1027e 0x155410e846b0ff2 0x1682350c4090722))) (q (q (w 0x105448282c50496 0x1fe4350839f126e 0xe442aa821d08d6 0x11fc0518005104e) (w 0x155602b830888ff 0xb84477823b0a31 0xe841d185df04a2 0xd4c4da45df828a)) (q (w 0x177c170823b0d43 0x141c883a304a2 0x26541f145df828a 0xb641cf884d078a) (w 0x2bc482850f0b46 0x20b42d085df0162 0x141c8847f028a 0x374283447f8146)))) (q (q (q (w 0xf8c4fa85990776 0x37405347fb8662 0x209e06e83ba814f 0x1fec4ca850f04fe) (w 0xe841d183cb0662 0x8dc1af89ab0936 0x135c184427f8722 0x164c1a9834f055a)) (q (w 0x13441e685af081a 0x165c09f81fb0b16 0x143c0a989051356 0x8dc1af827f015e) (w 0x7ee24d80050722 0x162c268827d0b25 0x135e11b874d08a6 0x7ee23f81fb0145))) (q (q (w 0x24dc3fdc2d5073d 0x26ac4ca89050816 0x126c13f80af0a1e 0x7ec1c8823706be) (w 0x7ee23f80a3000a 0x2bc0a9850f0b2d 0xd7c0fd814503ee 0x11fc11b849b1356)) (q (w 0x11f20fdc0050722 0x16e413fc31708d6 0x18ec28385190416 0x8ec1298143135a) (w 0x21d4443447f849e 0x165e2b9871300ae 0x6442dc820b0a25 0xd6c01f804508fa)))))))) (q (q (q (q (q (q (q (w 0xd4c1a783570776 0x139c23f85978b2e 0x93c40c84c90472 0x11fe26d8293135a) (w 0x162c22981870611 0xf2c1ef847e8c77 0x11fe1c880050742 0x155c38389c70775)) (q (w 0xe4412485a10a16 0x221e00280af0162 0x168428786a11435 0x1405780b10722) (w 0x221c1cf88190d43 0xe4426d8249048e 0xccc13f424788fe 0x21d4356820509d6))) (q (q (w 0xe444d582931076 0xf3426842498b86 0xeec499898f04ff 0x2bc05880050e0e) (w 0x922443c3911356 0x2c4002890502a6 0x11fc1ce8247015e 0x13ac19985969263)) (q (w 0x92c1c8883b0d5a 0xe7449885a1027e 0x11fc1c882471356 0x165e00280a303f6) (w 0x14d41a980e10775 0xe44482800d062e 0x24c605780b1000a 0xf7c1e283db129d)))) (q (q (q (w 0x15e40978878936b 0x21e62b481bb0a8a 0x271e23e85890b79 0x21e426a875509a2) (w 0x644229821b0416 0xeec1ad803f008a 0x26d41a9834f06ae 0xf6c1c889ab000a)) (q (w 0x271c27349b587be 0x26d449849c789a2 0xf7c350813f0496 0x26ac2cb839f078a) (w 0x7ec051847f048e 0x1a843b442478722 0x51441685a10bbe 0x7ec0518391048e))) (q (q (w 0xd5c28c863a848f 0xeec4a780dd069e 0xf7c2708a0b09a2 0x7dc1e5824f07b6) (w 0x26ac24d83a10746 0x92e1c8823706be 0x143c0a983db101d 0x8dc1af824b015e)) (q (w 0x11fe24d80050722 0x54c23f8249073d 0x1412580af120a 0xd7c24d81fb0146) (w 0x9261238391046e 0x5a43ac81ed0e99 0xa3c14b81530ad2 0x5140fb824d015e))))) (q (q (q (q (w 0x126c4d5835f0492 0xe440fd8247046e 0xbfc3c041fb800a 0x294123c3bb0fa2) (w 0x144a742498a32 0x92c20a82c08497 0xc09a86bf04ea 0xc5c2a8855d0492)) (q (w 0xcc41e580050ae6 0x4d61c883a10746 0x9c124c55b0d8d 0x3843838535005a) (w 0xd5c1dd844d014a 0x1334002813506a6 0x1c0209ac3910746 0xd3c2aa424b8aa2))) (q (q (w 0x1684125857306a6 0xcc409a80070002 0xe441d083a30796 0x4d60fd80a3000a) (w 0x4d2125c7f90d89 0xcc44a741358cba 0x155610e86ca88ff 0x198c32c835b03e5)) (q (w 0x1423f834f06ae 0xf2c09a89ab07a2 0xe441d083a30146 0xd3c2b683ba826b) (w 0x1141dd41f386a6 0xbd423fc05710a2 0x40f985730aa2 0x14e410e86108b2f)))) (q (q (q (w 0x177e1e88413082a 0x4d433183910742 0x157412341358146 0xeea123c09d0aa2) (w 0x141c88707106a 0x1c9c32b46118056 0x198c4c686368c77 0x15cc12386108d43)) (q (w 0xe4401582d50b2e 0x1afe32e8247800a 0x1afa350c1fb0d41 0xe7a35fc4090816) (w 0x198c1c886bf0bbe 0x7ec05181350d42 0x239c27f8824826b 0x1be436045df8c82))) (q (q (w 0x11aa350c19f0d66 0xd5c3db86a1043a 0x232c36246a186a6 0x253c35a86ab0ff2) (w 0x3743fe46a18d42 0xb4013818e8d7f 0x1a82380c9530a32 0xe8c19883d10796)) (q (w 0x1a8600283910742 0xd5c13b835b0d99 0x1b244a78353069e 0xcc435082778d62) (w 0xe841d183cb07a2 0xc2a350c0050722 0x10c42847278046 0x142c06f816f0776)))))) (q (q (q (q (q (w 0xff42ef47818a96 0x1aa22efc1fb0c82 0xe441da87d111da 0x133442484fa8ffb) (w 0x5c43db8451092a 0xeec0fd8966901f 0x1ff401580050722 0x28c09a86a10146)) (q (w 0x1fe42aa47fd8bbe 0xe7c1e889a70aab 0xc0a412c391000a 0x1ff44124835869e) (w 0x1b0a2efc5df0146 0x1ff61c883b50fa2 0x1b3422e821d0e81 0x203c42885010602))) (q (q (w 0x141c2a486c302e2 0x1ff41dd809d01be 0x1aec35880050722 0x1a8401582d30bbe) (w 0x1a8605181fb026a 0xcb42aa87d71351 0xe7c1e883c504ee 0x141c885df0d42)) (q (w 0xbc0e445558146 0x177e017874e8393 0x782350c02f0eed 0xbc25441e1805e) (w 0xa76017829c8953 0x6200ac02f0029 0xbc00e4019805e 0xd060178340803b)))) (q (q (q (w 0x242a3a0c02f1111 0xbc450474f805e 0xbe01781e28eef 0x78e0c184db0aa9) (w 0x127a3fec23d1445 0x209625884b703de 0x2ca424c46313b5 0x2562444c9530f66)) (q (w 0x239e01588a1800a 0xe4447382d50b2d 0x28c204800503f6 0xb5450a490b83c6) (w 0x1afc1dd8931855a 0xe4448580dd013e 0x102426d8135000a 0x1342485c0a303c6))) (q (q (w 0x21d42d882c304be 0x2614444845588aa 0x24dc2b985310b1e 0x242c1cf841507b2) (w 0x102c00281fb0722 0x4d40f186bd0812 0x1c02485c0a309b6 0x165c2c7898508aa)) (q (w 0x10541ec89370ae6 0x1af448583a10746 0x4d400281fb0722 0x28c204840b09b6) (w 0x1ecc4ac445583c6 0x212418b490b800a 0xe841d183d90e02 0x5c44a987c91216))))) (q (q (q (q (w 0x78c205840908aa 0x28c1c884db026a 0x1b220f1c00503f6 0x153c0984455903a) (w 0x75409847c98a5a 0x134413a85629093 0x21242a4854f085a 0x91c1e689fb0d5a)) (q (w 0xac1ce8135103a 0x7ec0f985a1000e 0x22120f9c3910146 0x27c1dd84d105fe) (w 0x7ec1c88611013a 0x28c12383cd0056 0x17d213ac1f303f6 0x28c0f982751366))) (q (q (w 0x7ce1c8802b0cba 0x159c2a7835308fd 0x2cc32e85270a5a 0x9d600280070002) (w 0x172a216c8490319 0x135440f447f81ca 0x1f4404e80b28ac7 0xac00283170a62)) (q (w 0x5cc2a7895e8beb 0x2cc4ac852d0b42 0x5ce00281fb0722 0x176a2a7c0051265) (w 0x7ec1234611802a 0x115405184090816 0xe441d383db03c6 0xbae1758172848f)))) (q (q (q (w 0x1afc136816f11cd 0x64c42484ea903f 0x153443a82ff052a 0x102c4ca85730e26) (w 0x13aa485c83b0812 0xcac19984210572 0xeec40f82af1216 0x1154015824712ce)) (q (w 0x28c1c883db074e 0x91e0f1800503f6 0x1c2d087c90165 0x5cc04e87d0874f) (w 0xe441cf802b03e6 0xeec1a9894e82e7 0x7ec1c8899303e7 0x28c1e28247000a))) (q (q (w 0x1c0c29947c987be 0xd4c1dd853381c2 0x82c109821d0da2 0x9d43e4800310b6) (w 0xe440b983c507be 0x91c00281fb0146 0x9940c641738cba 0x162413f840c84eb)) (q (w 0x5a40dd85650b52 0xe9c4ac809f12a6 0x144b383bb06a6 0x13ac199894e84ff) (w 0x91c13f82950d5a 0xeec1a982eb1076 0x7ec1cf802b12ce 0x28c1c88173000a))))))) (q (q (q (q (q (q (w 0xe444b381f284ff 0x5cc123800503f6 0x9fc1ef80a3078a 0x15942c484d085d7) (w 0x21d21d3c28d09c2 0xb0426a812f0a8a 0x98c13283a7138e 0x1b441a983bb04c7)) (q (w 0x84c10d821d02e2 0xbac42d87b30416 0x28c1c8827f07be 0x5ce0b98247000a) (w 0x58c4b588eb1425 0xa2412d850102c2 0x207440c86c507a2 0x191c35a86ab0ff2))) (q (q (w 0x2b40f181fb02e6 0x4bc1614173848e 0x63402e81f1048f 0x82c2a985470262) (w 0xa5444283a70b16 0x91a13fc4e109a2 0xac4184805d0312 0x15a40dd85450af2)) (q (w 0x29413f845302da 0xd3c1ab83bb0e0e 0x142cb894f06a6 0x21e2123c295051a) (w 0x4ba13fc20b0436 0x4c42a8854500ba 0x1cfa175c18d0322 0xafc16282eb03e2)))) (q (q (q (w 0x9fe4e384d504fe 0x624175c12f0589 0x170c2a3830900ba 0x114c26284e708fa) (w 0x4ba13fc27f089a 0xac42bd85450cde 0x6d410982bf058a 0x1c1c052827f036e)) (q (w 0xd3c1ab83bb06b6 0x142cb894f06a6 0x28c1e581fb048e 0x5cc1d083df123e) (w 0x87429940a58722 0x64c1dd820b0426 0xc01680271242 0xf7c1d18597123e))) (q (q (w 0x7ec0b983cb0742 0x2941c880050146 0xabc2b440a58cba 0x26141618295048f) (w 0x1742b1812f10ea 0x54c4ae85410b1e 0x1edc0fd85970f02 0xd4c1dd80dd06ae)) (q (w 0xf7c48f83cb129e 0x28c00281730742 0x98a13fc0a50722 0x63c10582130436) (w 0x9fc01680270326 0xd5c1dd87b706b6 0xe8c4a78353069e 0xe841ef891f0796))))) (q (q (q (q (w 0x28c0b980a50722 0xad447840a5800a 0x7242d6808504c7 0x40c12d816102c6) (w 0xa240648119020a 0x185432386b51032 0x5cc1d083d1014a 0x2160f181fb0722)) (q (w 0xeec2a7809f1429 0xac4b3881f055a 0xe841cf86c9000a 0x155405184090722) (w 0x21409a81fb03c6 0xe441cf82d50306 0x5ce0b886c2814b 0x22241d185970e01))) (q (q (w 0xf6449b853102e6 0x15542058409014a 0x78c04281350d92 0x140fd80a30722) (w 0xfc1dd40858306 0x24ec04240a58322 0x165421586c6826b 0x2cc00080230052)) (q (w 0x2141c8833683c7 0xcde04e81f284ff 0x21d41a9816b0149 0x149c29785670a26) (w 0x29600280b312b2 0xcda0b5c2d90109 0x15640f14337878a 0x92429a41e38a56)))) (q (q (q (w 0x16844ac80e10046 0x158416040e1800a 0x215c10d8855025e 0xfc0dc828d0322) (w 0x5044ac80a5008a 0xeec37880e10052 0x150c50d835306ae 0x5ac1d1833703c6)) (q (w 0x20e400281fb0722 0x4d41e2827f010a 0x7ca070c65d0146 0x20e4002839101ba) (w 0xf141ed808501c2 0x253c05141b98146 0x78e0428839000a 0x150429d80ff0a29))) (q (q (w 0xeec13282c1025e 0x82c10d81e306a6 0x13344ac85910f66 0x140fd843b0b42) (w 0x6e405183c507b6 0x3841c8816b0746 0x138c042847b09ba 0x8f405240ff826a)) (q (w 0x11ec07f802910aa 0x28c1e2883903f6 0x5ac1d181350372 0x38604280e10722) (w 0x20a414682950149 0x5ac1d180e110ae 0xe4409a83c50372 0x21441c81fb0146)))))) (q (q (q (w 0x38616c8860814b 0x1ada052c085014a 0x220c4f686490b2a 0x21400283910856) (w 0xd1c0f3849081ff 0xa9408e886b09ee 0x18dc0f1c0c90373 0x7ec331813507a2)) (q (w 0x9260528085085e 0x9fe2c8882b1051 0x10f414cc1d70531 0xc2c35f8187055a) (w 0x255c1ad827f0166 0x26140b583a31112 0x14c42ba85c10b9a 0x10541ec89370ae6))) (q (w 0x92407f81350826 0x28c1c8840b0812 0x294042800503f6 0x926052866282d7) (w 0x9fe00a801d0ba9 0x18dc0b5898d0491 0x24983f6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,9335043396576731594800),(5,118761551216776),(6,1805979735667294212),(8,1026939476591943827),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(23,990880988799352980),(24,6789194545579405975685),(25,140752589652049),(26,2150098844208105591415719610859524),(40,113260906021007),(41,7305658333200229924999),(54,56631426015279),(56,125906229469332),(66,54981420556329),(69,16108085391),(81,51682885673001),(82,68725315903529),(83,26297162090371741957390355),(84,83016819294246),(91,279256165937225769),(98,7969952807730374058131),(112,7181475925),(125,1008922877112795272),(127,3800434650985091489833),(128,155037179830299),(136,119989097627488584571437060),(152,10773348927599370608644),(153,1182075622925584638699248678375628351238979588),(154,50583374045225),(155,959367887847760005),(167,139104396026076),(168,10773348923201055662084),(169,1823994134176776196),(178,8707908163810620702888),(181,477434892654387241),(185,1134975279509610535),(188,262460819745340580137078677510),(189,10847144907794660253702),(190,10847144912193109417990),(192,212945636320753039272520499204),(194,4058747622506346389541),(207,141304223629408),(208,1652879341253935148),(211,13221568582),(220,1139536064815734932),(221,1806001728584532012),(224,14610298722576773791788),(225,138551150149807),(226,50583239294981),(227,1008922876911624342),(228,102266259734690),(231,32040334703960659788636198),(238,140751515803838),(240,9298240004618901356740),(241,139103523537077),(243,130306893258900),(249,2150173131189928879590152545517590),(251,30240126828564),(253,47834460495913),(256,10067533966),(257,55531511914532),(258,563000534513369133),(267,2287666511357753499685),(273,53330475032593),(281,67627347927078),(282,463909248687333417),(288,101166412382341),(290,8117378108542367334452),(291,14905446627756328017964),(292,477429394961776681),(293,16107003945),(304,55529833930793),(305,11745214599),(314,2324537477657939705879),(315,5111711951217749124962767312797737),(317,262474118076930293647676858374),(319,981897982155735094),(322,68727664943149),(323,1540283),(332,11658900760865708392500),(334,1139514621721690274),(355,80273342496835),(357,1648379043718479911),(360,887298196832829572),(369,11953940565911115702276),(373,1297089473267761168),(374,125358017388676),(386,14026326084),(392,140753663287486),(394,7584202769),(395,15053020595190753755202),(396,923326993851793540),(398,563003284902903825),(399,932334193106534532),(401,2150158270771006118244576951386156),(402,986377388634980484),(403,119860593524899),(412,3726656680788855595061),(416,77380587593307341140115618),(417,130307430326404),(418,1026941675615256757),(428,1080987069898653895),(429,62129789599785),(431,391858251249369095),(440,30239724142609),(444,139095805009937),(445,2271892347914856037619194541916176),(453,1319612968828518444),(454,1008922874696761479),(487,1802459),(505,8302007727800557535380),(519,1576312102623821902),(534,722989929860829607499663720452),(554,16912310364),(559,119989023840511190087385094),(564,17614319690372888063741565640026431525),(565,62128782958640),(574,13429734148748914294828),(575,1134990128218931324),(576,13429788191944442740780),(580,1153060609002741965),(584,1080994217999302828),(585,1135039063399170220),(589,382836208453361669),(590,1648379043718479918),(591,1648378493358686254),(594,77380144848956864486310063),(596,105015844151461),(605,90713736257586),(606,62128916897829),(609,9445818463007428714545),(619,67793143076198597434284022664394088486),(620,22542404427784),(630,68726725238869),(643,1751936540138848260),(644,30240126844950),(645,1769950938648330244),(646,230282539526695494737429979142),(647,1787965337157812228),(648,12752216214),(649,1751958533056086060),(650,1769972931565568044),(651,3318039),(652,1842008532686258180),(653,486444290798026772),(656,1031445275242299525),(657,3318025),(658,56630687752199),(660,3219733),(661,3252501),(663,3318037),(664,3350805),(667,91813382119474),(668,1139531659520802870),(670,3350811),(675,3350817),(677,3219749),(678,3252517),(681,3350821),(684,3252519),(685,3285287),(687,3350823),(689,563003834994483255),(690,1783483730447679532),(691,14352044320389790793794),(692,1819512527466643500),(693,1842030525603495980),(694,43985162919943),(695,14499618272979467206722),(696,307041169819187842248950251586),(697,14942340130748496445506),(698,3350845),(702,3350847),(703,454889953395015685),(705,3252549),(706,3318085),(709,224307217989731),(710,14610298737421724516418),(711,222108194734179),(713,1837536825943212090),(714,454917444138770437),(717,3219805),(720,391858250309730311),(725,3318111),(726,80273342496875),(728,1819522427433730106),(729,3219821),(730,1031427680908943508),(731,756685010740740136),(733,1026900988382969956),(735,3285357),(740,954843394345042004),(741,1134987379439861884),(744,1080944183911415920),(745,80273342496854),(746,80273342496822),(747,80273342496870),(748,1008886589873487968),(749,810728206269186100),(750,54429382639636),(751,139100905914530),(755,139104060448981),(756,8449491581454282096700),(762,17614360255194815671591528427363401749),(768,117110337872036),(770,486444289657053225),(772,277332120402534598015944507438),(776,65894058146388948185825332),(779,454900949786730537),(785,118757189025927),(792,123615875086332472095555588),(797,77380587498691611085684784),(804,454917444139106381),(807,11878776892),(808,1153060608734363821),(815,441403896880578610),(819,9445872508401713119436),(821,53332622811168),(823,43985163067409),(825,98961885552692),(826,68726725247029),(827,14647138180723541983236),(828,56631426146372),(829,463926292795531271),(830,62126567981073),(831,17181425775),(833,9335133490567028867285),(835,8117526740523941666914),(841,1567320846489067599),(848,103915996954786),(854,68725584339004),(863,47832917008403),(869,307043285808320562872864751664),(871,56631157776466),(873,139104060350652),(874,846777897163497605),(875,51682885672982),(876,120960574455877),(877,563009333223923780),(878,108313439240333),(879,463909248217432086),(880,56631157776406),(881,131401304367238),(882,67624126308374),(883,51682885394454),(884,34088551882774),(885,50583374045204),(886,103366240919692),(887,116558367064148),(888,60480052568134),(889,123709823819957),(890,51682885673030),(891,8892186424225972928654),(892,1153060609002873052),(893,8855504633851362640020),(894,977373484559269928),(895,6308945987),(898,139103322210492),(900,18777597050402363529304283675741339692),(901,101167217688712),(902,76471494575357099667488800),(903,11732412987346170306606),(904,1080945831702069300),(905,262470492037476332793191841836),(906,959370087072440467),(907,563012082606710825),(908,140754468700341),(909,9999908916),(910,101708449873960),(911,1080924390957080656),(912,1153060609002676412),(913,47834460618772),(914,140754468642997),(915,43985028685829),(916,46733808001044),(917,140754468741301),(918,10134519894),(919,32989040254996),(920,454896551270432809),(921,118759605215365),(922,6493952053811352813704),(923,125906229469331),(924,262468981064678267941168398340),(925,3800484172986658922532),(926,310770916827136005),(928,1026940575633998021),(929,117111142907997),(930,32989040255012),(931,11990861078954968186946),(932,563012082606768164),(933,495452588020785190),(934,34088551882790),(935,9445872497404113436834),(936,828755250236260497),(937,463926291520200745),(938,68726724984891),(939,103366442524819),(940,454892702644117542),(941,68723033915412),(942,62128917282848),(943,68723033899040),(944,508960088904769543),(945,68723033915428),(946,563017031214342189),(947,55531511914516),(948,55531511914578),(949,1026919676791791668),(950,125350030385206),(951,563017029805252677),(952,53332488224785),(953,423386197419933718),(954,67627213692996),(955,1085467027878199441),(956,68725651431484),(957,563000536661000252),(958,55531042111558),(959,508962286787174438),(961,436895898602676292),(962,45633423851542),(963,68727664902197),(964,120958896734355),(965,936845491127328910),(966,563000534983155732),(967,10067542163),(968,72543814246061062355009672),(969,114358941237381),(970,62126433837088),(971,563017031214735452),(972,32988100558865),(973,981901280825409620),(974,101165136257033),(975,101165002055689),(976,1135011022027194523),(977,53332488618001),(978,62129655119889),(979,68726725304412),(980,60480052420678),(981,495452589698629654),(982,13892968602),(983,936845491261546632),(984,990895283725566097),(985,22542538678277),(986,56630419439654),(987,495452588557656105),(988,67627347927110),(989,140754467790909),(990,8412525992279229759508),(991,563017031214735420),(992,563012082606833700),(993,486445391383273513),(994,62126970511368),(995,62126970707985),(997,120958897053844),(998,1153060609002873020),(999,131948912369735),(1000,56630687973398),(1001,104465349918855),(1002,118761551593653),(1003,43985028849681),(1004,60480052453414),(1005,104465349918865),(1006,56631627399206),(1007,56631627538470),(1008,1139534415280119956),(1009,972894627433619589),(1010,1135032458745126981),(1011,563009333827960868),(1012,62128917086216),(1013,6789217039383924539477),(1014,382843355748802580),(1015,2150190453584401461496005454520324),(1016,131407545245744),(1017,123314603042287727034376258),(1018,495452590638030889),(1019,319793509916024868),(1020,7584178217),(1021,50583239802957),(1022,441397847418920998),(1023,139103322210520),(1024,53332421550148),(1025,45633893752854),(1026,104463672156295),(1027,463924642386993193),(1028,247725470047715335),(1029,792728651904958600),(1030,792728651904909447),(1031,1152978134153748521),(1032,7584178256),(1033,508966137896763471),(1034,117111142457365),(1035,563012082741321813),(1037,122106083015010073623085106),(1038,8389484636),(1040,68725651243067),(1041,6174711875),(1042,13503525628093758308430),(1043,391858252256043027),(1046,7181475876),(1047,60480052510807),(1048,30239858483222),(1049,247725470584791078),(1050,52232104493124),(1051,68725651152941),(1052,68726255427661),(1053,8389361723),(1054,68726255394893),(1055,56631425687559),(1056,463926291117498400),(1057,59380540940324),(1058,92797499525532719041088924540588278242945100880592900),(1059,56631426277455),(1060,10773389486384832880644),(1061,59380540940356),(1062,55531578957860),(1063,307042983687456031321362907180),(1064,88255274414892394825711620),(1065,8389484597),(1067,563009333827764284),(1068,53331616120840),(1069,26391030702085),(1070,1026940575633997924),(1071,120960574849205),(1073,1153060609002537133),(1074,139104395632813),(1075,66800715437450194964250757),(1076,1085481321462112396),(1077,139104395952316),(1078,68725181653069),(1079,2271899778577775274351287710793772),(1080,9445818460806795624557),(1081,55528894341140),(1082,1819512527466668073),(1083,119860593524822),(1084,262472304762041896692242284560),(1085,3910993502292410744876),(1086,563000536124137532),(1087,68726255476821),(1088,56631627382820),(1089,463926292258414633),(1091,16617276991651054375204747636996481030),(1093,563012082606932016),(1094,53332622442513),(1095,1080983771162443888),(1096,68726725247067),(1097,68722698330144),(1098,3468402264857574277141),(1099,1085481871150817420),(1100,792713258406576263),(1101,110620808023233943598080039),(1102,53331616104480),(1103,68726255534157),(1104,234198726703366148),(1105,99515802632276),(1106,463924644199129120),(1107,2990405),(1108,56628540227631),(1109,463901001544548359),(1110,56631426162767),(1111,1765472634030112814),(1112,32988368994321),(1113,88255311515560969450618884),(1114,12617949353),(1115,563012083211083824),(1116,92369111253032),(1117,7584186385),(1118,563012082606833724),(1119,55531042029576),(1120,1044961020786016365),(1121,62128917299232),(1122,972878686729674885),(1123,118759605018759),(1124,62129319985231),(1125,1139543212245655772),(1126,936845491127328904),(1127,56631157776422),(1128,83722024154955344087973954),(1129,307042983687519092713074475045),(1130,55531914567716),(1131,436899747497435168),(1132,563003285842878496),(1133,68725651120160),(1134,68725986992195),(1135,116558232862804),(1136,140753663148207),(1137,140750240473238),(1138,17614360195764021198591594200123359236),(1139,310776963000320006),(1140,47834460635158),(1141,132506252443793),(1142,16980385973),(1143,15053034108739421585474),(1145,7969952814319322701874),(1146,81917643235378),(1147,10335993919),(1148,8389492795),(1149,936861434247258248),(1150,1085480221950484616),(1151,139104396026037),(1152,15638233129),(1153,88859848212345678522023942),(1154,15089819494550180372486),(1155,563003285440069692),(1156,170161456337575601869779096912309474443270),(1158,17946728128607861300258957993254961196),(1159,563017029805056045),(1160,1008922877112795284),(1161,3579091739247865643079),(1162,92917927297040),(1163,1837536825943253050),(1164,62129789739056),(1165,1008926177124515936),(1166,2150158270771006118244577152786476),(1169,17614096576441723279861470218716069894),(1170,1008922874831077512),(1171,140754468643004),(1172,140754468642877),(1173,936844941103079560),(1174,114360954724497),(1175,12839492372788973043793),(1176,11327819764937922087213134645512546640799684026418),(1177,262470492369558261266127536146),(1178,454893802491289620),(1179,123314344747336099095494722),(1180,454892702778163205),(1181,55531511930965),(1182,463901001544704022),(1183,140754468692149),(1184,17614319707706164455336192668613386246),(1185,33539064520742),(1186,463901001477644326),(1187,60480052543575),(1188,60480052568151),(1189,990909025942634566),(1190,10846928735012546469897),(1191,32040076422541273222185026),(1192,62129185644621),(1193,47832447107091),(1194,563017029335531597),(1195,1648378493358686247),(1196,2435204416456364179460),(1197,8265096207660026609812),(1198,47834460708872),(1200,14315123789751604518916),(1201,123155436830816),(1202,981897982155816976),(1203,26296571794562482562048004),(1204,139104060448956),(1205,140753663434957),(1206,62127776063527),(1207,2515298598550835422096582739853378),(1208,68727664771117),(1209,252559716987521837668862312452),(1210,12876304794493026664514),(1211,2515281262251981731508037960171586),(1212,262463237744553761983627837444),(1213,17115798285296357108853676720672382980),(1214,1026913079789002789),(1215,1134986279256858705),(1216,2028404386586195586886435954900998),(1217,262470492037476332790507159556),(1219,53332153065540),(1220,495452587550883862),(1221,454892702778335252),(1222,139100368404534),(1223,247617931981227830882779701269),(1224,454896551270432813),(1225,2435204417556077133828),(1226,119687567288493311217205314),(1227,2150158272886700103058918511525892),(1228,68725986926624),(1229,463904850171043881),(1230,168797668292210776856673609251720498946054),(1231,20771479616327491572077834781940203566),(1232,463901001410486280),(1233,11745280145),(1234,56630687957060),(1238,29140078370836),(1239,901257829432690471489281269780),(1240,423386199232012307),(1241,243207025671061508),(1243,16912310325),(1244,11878776864),(1245,12819243040),(1246,67627347927127),(1247,83020040822866),(1248,55531914371117),(1249,68723637919792),(1250,1842030525804879918),(1252,309517049676330112222436499502),(1253,3173137230899041058820),(1254,463922444504588329),(1255,62128917299292),(1257,56631157776435),(1258,463926292795285545),(1259,2292182188181463838263381710028846),(1260,77380587498691060591796278),(1262,62126568210473),(1263,55531042127892),(1264,563003286044237904),(1265,6789217039383924580437),(1266,68723436593188),(1267,34088820334630),(1268,1643872141999194156),(1269,55528357437448),(1270,463926292795170823),(1271,53331481591816),(1272,454917444944371744),(1273,138546787311687),(1275,17613609726801645310645872814238875652),(1276,62129655382057),(1277,68726725271643),(1278,1010196855158174857030877593632),(1279,68726724976693),(1280,68727060545581),(1281,508967236401504301),(1282,262473515126851682402793218114),(1283,55530706542662),(1284,436895898468458528),(1286,982950687764386498554651525143),(1287,982950687764418027600803602470),(1288,563017029469773901),(1291,463918594536169513),(1292,13429788191944442880044),(1293,119688268305299409180672066),(1294,1139536064882180192),(1299,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745219,get4 s2745219 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745219 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a219bc01d0b95 0x103415782ad0376 0xe8c266896704d2 0xb7c32481470282) (w 0x7ec1c88571109a 0x5ac0528085000a 0x6ee05183c50492 0xf140dd830d04ed)) (q (w 0x14051813507a2 0x175a052c16b014a 0x6ee00a801d0032 0x9de32083d103c5) (w 0x13ec15a86130539 0x109c19f86670972 0x9dc27f84f10e0a 0xf1407f842f02d6))) (q (q (w 0x924052813507a2 0x19140fd80a3010a 0x7ec09a83c501fe 0x21407082490146) (w 0x28e11b835e810b 0x27ec4a7834f1025 0xd4c41a40a588de 0x3fe051890481c3)) (q (w 0x4d60ae84570885 0x5ae00e80190c21 0x6940ce88c10965 0x4e412c419d8412) (w 0x5642438446834b 0xa242f4415988ae 0x114a0fdc15d04ba 0x263c2c781750932)))) (q (q (q (w 0xc34187840c8493 0x5400e85b684ef 0xcfe15a88e085bf 0xe9e12b8347853a) (w 0x3fa1e5c2b50391 0x37c41840ff8722 0xabc35f82c30a1e 0x20ec46d85688877)) (q (w 0x187c243c43b087b 0x10f43f244b98c6a 0x12e409a876d0876 0x240a09ac02b05a6) (w 0x17d40bd44b9907e 0x1c35f8953055e 0x265429585590166 0x137601584090816))) (q (q (w 0x56c299c06f0075 0x153421a81508a6b 0x13244ca824d040a 0xa4c27584e90666) (w 0xb0229dc6350c3a 0xa4c21e82c503da 0x19322a2c6370cc6 0x151407f843b087a)) (q (w 0xe441cf802b1046 0x265418b85730dd6 0x1024205832b082e 0x10ee1c8839f1046) (w 0x179403583c101f9 0x137221ec0ad0736 0xc5c21e854581fe 0x208c204840b0822))))) (q (q (q (q (w 0x10f60968391073e 0x153e31b86750cc5 0x284427582b90dc9 0x208c32689670aab) (w 0xe441cf83330056 0xae44b386e48ac3 0xccc508842109d6 0x18d42bcc4dd0656)) (q (w 0x208c121826f0e3a 0x15ee1c8839f0056 0x814126843508f9 0x153c14984e90992) (w 0x17042a2871d0cc6 0x102420583170ae6 0xe7c41186eb0af6 0x187a2c4c0850722))) (q (q (w 0x208c04286350af2 0x1bac1c8839f0056 0x4d43ae86608af3 0xe441cf8823010a) (w 0x14d42ea41358dd6 0x179407280e700d6 0xe6c09a812d12b6 0xb4c37580ad0822)) (q (w 0x15cc26e8391073e 0x10242058085132a 0x1bac1c8839f1046 0x196209ac2430af2) (w 0x15520fdc66303f6 0x14d61c8839f0666 0xe441cf82d50269 0x1556264824c826b)))) (q (q (q (w 0x11bc23b84e902a2 0x198c2a786610526 0x14ea2a2c5450c6e 0xe7c411802b087a) (w 0x24cc1dd443d8722 0x17e43a8857981b6 0x153c2b080af0cea 0x1084096843d0666)) (q (w 0x14ec05684090876 0x208c375802b026a 0x4d60428391073e 0x10ee37580850af5) (w 0x16242a684ab0a89 0x102c0428995062e 0xe7c01588230812 0xb5421d86eb0722))) (q (q (w 0x4d609a8391073e 0x21430f82d903f5 0xe7c16986eb015a 0x1544ae41fb8722) (w 0xeea21ec0f50877 0x90c29dc35312ce 0x1bac1c8839f0056 0x144c157826c8a8b)) (q (w 0x2cc4ac85270092 0x11242b5858a8ac3 0x254c26882af0862 0xeec2b0809f0d7e) (w 0xf344fd897112ce 0x7ec2a28431929e 0x90c00281351076 0x1bac1c8839f0056)))))) (q (q (q (q (q (w 0x1b0c4b387d083f7 0x90c00281fb0cc6 0x1bac1c8839f0056 0x169c2d5848683f7) (w 0xac4b3840d0a6a 0xe441cf830f061a 0x7ec1c887fa861f 0xe7c015853a83f7)) (q (w 0x10c621886eb0722 0x1409a80850e3a 0xe441cf802b0486 0xb5441d81fb0dd6) (w 0x18d2243c391073e 0x121c0fd808504de 0x5400c833683f7 0xd5c226865a866f))) (q (q (w 0x1ab4262894f06a6 0x4d431b829309d2 0x2602243c1fb000a 0xa4c102824d086a) (w 0x2bc05182370cea 0x10c41c8839f0742 0x1409a8085090e 0xe441d0839f0056)) (q (w 0x19d418744319076 0x4d421883330a9e 0x7ec1cf83a1000a 0x73415f430f8722) (w 0x163a218c24d1302 0x16c42b284d102ea 0x994218828b0522 0xeec3f2842f09ae)))) (q (q (q (w 0xe444a7835306ae 0x9dc0a9850f010a 0x5ea243c5af046e 0x9a413582af0892) (w 0x1e9424e4449876a 0x9941628453025e 0x260421881cd03aa 0x15a226bc237049a)) (q (w 0x135c29ac28b0522 0x1f94217858f1152 0xf3426884490776 0x150c2ae84870626) (w 0x8dc2e7850f02a6 0x193405780ff0146 0x4d4042830f0cc6 0xe841cf802b000a))) (q (q (w 0x13a209ac39103f6 0xab440d41fb8aaa 0x27c35f83bb0892 0x140598967000e) (w 0x9b402488e6861f 0xccc25b82bb0d7e 0x18cc3ae841709ba 0x4d44b388ff0776)) (q (w 0xe7c01580050486 0x21431586eb0722 0x37c17a83ba890f 0x214243861e89bb) (w 0xa942da44879276 0x24c435f453b8cb2 0x259c1dd84db013e 0xe7c01580050486))))) (q (q (q (q (w 0xeec49983910dd6 0xac002824312ce 0x14ec3758391073e 0x1bac056893b090e) (w 0x4aa243c1350812 0x72415984fb0116 0x14ee15a88e28117 0xa74045848f09e5)) (q (w 0x18a22a2c4ff0a76 0x1aca2a7c08511da 0x158629d80db0fa2 0x1a9c27f8257053a) (w 0x153c13781a500e2 0x24ec1d080ad0722 0x121e09a8391090e 0x13dc03a80770921))) (q (q (w 0x4c2ea4491823a 0x1e42ea454f8036 0x46408281030392 0x17522a7c54f023a) (w 0x4640378103071a 0x15e407b438d823a 0x141c8839b0782 0x2b41bc85e500d6)) (q (w 0x10441c883a1073e 0x15e6042861f0812 0x15ee2418457087d 0xb6432c85790cc2) (w 0x21430f8637015e 0xe441cf82d30742 0x156407f830e8af3 0x26542b983170a56)))) (q (q (q (w 0x1626204840b0722 0x1426d808505aa 0xe441d0839f0056 0x15e609a84870af2) (w 0x221c01e83cf04fd 0x21e42f2823906fe 0x84410c8221091a 0x27643b4863b09e2)) (q (w 0x109c27a82890eda 0x18dc32b84ff07fa 0xe4424383a1073e 0x177a13fc579026a) (w 0x287427f84f50ac2 0xe4449d86a70c1e 0xeea2b0c579026a 0x17a2c8c9670ce6))) (q (q (w 0x214235895d0442 0x16c633f84b08b2f 0xeec3e882fd1049 0x22e29d808a85fb) (w 0xe7c01580050b21 0x9fc1c884870742 0x165c06d82fc890f 0x177c319846d0a76)) (q (w 0xff427a86f909e2 0xe442fd862909fe 0x15ec35742fd810a 0xa2c14885648af7) (w 0x163c12483bb09ae 0x253c1e684d10892 0x143c2e780850b2e 0x8dc07f85af04ee))))))) (q (q (q (q (q (q (w 0x1574283853f0a3a 0x2bc1c880a302a6 0x7741e7888e8493 0x186424681c9056a) (w 0x1be4278829f054e 0x15ec1fe84f5084e 0x147417e8249033e 0x28c05785cf0a0e)) (q (w 0x1584217848701fe 0x1409a857904fe 0xe841cf802b05a6 0x177c27a41358722) (w 0x92601187e8833f 0x39c2e58021061d 0x18d4331895b01ca 0x98c2db427f815a))) (q (q (w 0x178401081c90102 0xde418781050206 0x123c31985fb0c3e 0x21ac27b81190b6a) (w 0x9fc05682a50372 0xf4404283910736 0xf142b983db0822 0x24dc298855f07b2)) (q (w 0x98e2058135000a 0x4a40ff80510061 0x42c03782b50f5a 0x56c36a803b0d42) (w 0x39c2e5801300d2 0x9bc064895b01ca 0x14dc10340318c6a 0xad4040823d055a)))) (q (q (q (w 0x8442f0856b092a 0x86425881c90412 0x18cc082870d06f2 0x79c2da85fb0c3e) (w 0x13dc08c81b908da 0x14615280c910d6 0x21aa0ffc2ad1089 0xc213fc4fd068e)) (q (w 0x98c1d182d300a2 0xe441cd8005126e 0x102c20883d1010a 0x4d420a841307b6) (w 0xeec3cf83088063 0xf7c4a78353069e 0xe444c686630192 0x1c740028135078a))) (q (q (w 0xc3a028c031010a 0x14a42ad83a30e4e 0xcc42d285a90b56 0x253c20683df065a) (w 0x4d41e280850722 0x98e0188051000a 0xc0a17ec95b0c51 0x542db430f873a)) (q (w 0x18cc280896b0032 0xb6c285851f0b2e 0x40c083830f0e46 0xf4404285fb005e) (w 0x37c06d834f0696 0xc3e1a988e901ba 0xbf4187826f0879 0x36c042839b0192))))) (q (q (q (q (w 0x4d4131835311d2 0xc602880050062 0x23a2028c28d0581 0xf6c1e2894f06a6) (w 0x253a131c13507be 0x98c06d80f50876 0xf6c1ef8639078a 0xf3c00c42fd826a)) (q (w 0x165c325850112d6 0x142c4a7851f0696 0xf413182db01ba 0x2ec06383a30bb6) (w 0xf441c882fd015a 0x19041ef8639078a 0xbf6018813507b6 0xf141c880db03e5))) (q (q (w 0x4d41ed83df0c72 0x56429d81c8861f 0x147c2cb864b0a02 0xb4c013876b0a16) (w 0xbc4ae80e1020a 0x98c26e80dd129e 0x18e41e283d10722 0x19041ef85fd0c3a)) (q (w 0xc3c042813507b6 0x1cd409241598062 0x67411085e300fe 0x2941ab846b0c86) (w 0x14043258639129e 0xe8c2ed842505a6 0x2ec06380f101de 0xbf41878159015a)))) (q (q (q (w 0xe441ed83df0c82 0x187409a83c507a2 0xa62052c0850062 0x19f416284b7055a) (w 0x89404840ef8442 0x45c08e811f0bbe 0x7fc35f40f180de 0xf04399411f847e)) (q (w 0xe6c07280e70bb6 0x244401880850c3a 0x10ac08f41598736 0x91417086450a1e) (w 0x47e1c883a30c72 0x42415589b90121 0x178c03f81250256 0x194073811f01de))) (q (q (w 0x2ec06385db007a 0x105420983d1015a 0x15d41e283d90b1a 0x187431c840b126e) (w 0x4d401880a5010a 0x47c33d8644833b 0x16242f180ef048a 0x39c2ed802101e2)) (q (w 0x17f41e880e901ca 0xf642c684150826 0x102c49b8575078a 0x1934042861d0c72) (w 0x6740ac8135014a 0x24920acc0310c82 0x21430e839b00d2 0x5640188641033a)))))) (q (q (q (q (q (w 0xa4440864483ff 0x47c1ce858904c7 0x18e4205858d048a 0x29404283c507b2) (w 0x40c0ff85db007a 0x6741e88159005e 0xc432081350bfa 0x177c3d881c8823f)) (q (w 0x178c03f812b056a 0x7fc2ed811f01de 0x56401781050206 0x105449b8575033a) (w 0xf44320840b0826 0x19342fe8639026a 0x14ea077c031014a 0xe4432287d101b6))) (q (q (w 0x13fc0cf411f89fe 0x6761e2894e82b3 0x1934077811f02b1 0x17f409a83d1014a) (w 0xc601886370062 0xf6c33683df0339 0x8b40e440a5826a 0x143407040ef844e)) (q (w 0xf6c149866d0146 0x195c1c883530776 0xc409a83db014a 0x1afc08080a6814b) (w 0x9441d1802d0a1e 0xe44051823701fe 0x19ec32d40a78a7a 0x177c2a740ff8a72)))) (q (q (q (w 0x268c2f241018bfe 0xbec1dd80db06f2 0x198c07f81010cb6 0xac207fc03d0722) (w 0xb1425a827303f2 0x2412080c2210cfa 0x163405380ad01fe 0x14205893707b2)) (q (w 0xf4401880a5078a 0xa2c422411f826a 0x196c127842b033b 0x14e4170850f0476) (w 0x7fe33183a3000a 0x143c11d819d049d 0x6761d182e10856 0xa24160870f049d))) (q (q (w 0x6744b78499071a 0x16341e883910736 0x1ac09a83c5000a 0x7220cec0850c3e) (w 0x47408c8075020a 0x67432d42738bbe 0x47c0ff81010bca 0x15f4052839107a2)) (q (w 0x16340538413082a 0x14205893707b2 0x67609a83c50062 0xad40e4822b0121) (w 0x49409581050212 0x31c2ea80e700fe 0x1794035819d0176 0xf441c881ff0202))))) (q (q (q (q (w 0x47c2be84150826 0x294042861f0bfe 0x24dc1ec858d014e 0x4d41e280050816) (w 0x31c2ea41018062 0x40401e80ff0176 0x163405380a507a2 0x14205893707b2)) (q (w 0xf609a83c50062 0x24141d140ff8cae 0x253c20683310b5e 0x29c2ce4101878a) (w 0xf1408086930b46 0x14053c3910146 0x4d4052803d01fe 0x15240a8403d8062))) (q (q (w 0x3861ce80e0814b 0x3841d1856d0a19 0x253c1a9834f0776 0x1420883c50722) (w 0xa4c09a83df007a 0x286425840e18062 0x167c1ab82190b7e 0xb641f185710d96)) (q (w 0xf141e8833113b2 0xbcc32d40ff8cc6 0xd8407f83030203 0x38433184ff084e) (w 0xf4002841107a2 0x38405340ff826a 0x1401e8411026a 0x22d2018c03101fe)))) (q (q (q (w 0xb644ce403d854a 0xe444ce82ef1282 0x244c1db40a787b6 0x10440e340e18722) (w 0x36c1cd863701ff 0x71c32641098c3e 0x178208fc0db0c6a 0x7241bc82b50fb6)) (q (w 0x4640f38633020a 0xa9406484f709fa 0x4d62fd861d0e32 0x25620cec9330745) (w 0x1ef4002839d04c6 0x192c12284fd0df2 0x3741c883b7008e 0x104408f813501fe))) (q (q (w 0xf4404283db0212 0xc436b80db01c2 0x9244ac40ff8736 0xedc0238005073a) (w 0x38408480dd0722 0x3fc0ce86d7010a 0xf4c1c883b7000a 0x1b5c070810901ba)) (q (w 0x38405380850062 0x1436b83b7008e 0xba053c0310722 0x248c1d140e18206) (w 0xe4444a83a081ff 0xe6c0e386288213 0x17841bb8632823f 0x16dc21380610a02)))))))) (q (q (q (q (q (q (q (w 0x24cc185802106c2 0x40c02a8a1b0a1e 0x32401780f5087a 0xf4400280850bf6) (w 0x3842e8413587ae 0xcc185419d81b6 0x1a402a819d0a02 0x69406d80f500ca)) (q (w 0x17c439b801e8067 0x7e032806b00d2 0xa401987c10f8a 0x11c002839d1326) (w 0x36c07a805507a2 0x11c002839101fe 0x40406e83d707be 0xcc05680fe8067))) (q (q (w 0x36c0028391026a 0x3741eb83df008e 0x26ec09540338202 0x4bc2f0807f012e) (w 0x3cc28086330f8a 0xc2c1b08423084e 0x151c01080230b6e 0x286c18b87230a1e)) (q (w 0xbc08182ef1266 0xcc13785fb0192 0x21408f810101ba 0xedc02380db000a) (w 0xf7c1e886d70722 0x176a019c10907ae 0xcc33940ff8206 0x47a019c391076e)))) (q (q (q (w 0x42604286d701b6 0x1da431584830a89 0x13fc29d829d09e6 0x1b3208fc5fb0c6a) (w 0x22a09ac4ff0a02 0x69427f82570546 0x13fc0d283a704de 0x2b408f826f13e6)) (q (w 0x1b5c06d83a1076e 0xcc04283910212 0xeda042c031014e 0xc41c880850ce6) (w 0xedc47689f2810b 0x29c01983910212 0x14ec0ac41098062 0x13fc36b80db023f))) (q (q (w 0x4242fe86410c9a 0xc4019808507a2 0x8ec4994033814e 0x1ab41c8824f0746) (w 0x4261488990810b 0xedc0acc2f30d51 0x29e05380310722 0xe7a08fc3fd023d)) (q (w 0xe4417789331436 0x21405780b10a1e 0x11c00282930d5a 0x47e27f811e810b) (w 0x127c4ab82af0e99 0xbcc309811e833b 0xedc06d808513e6 0xc436b80a70722))))) (q (q (q (q (w 0x6416f40318066 0x21624c84b48067 0x29e15782110585 0x6962ef87cb0391) (w 0x1afc0e3c1f102f5 0x39407041e792a6 0xb2416d899681c3 0x916196830283ff)) (q (w 0xc1a070c01b01c1 0x92617a83bb007e 0x25e2131c1d50499 0x12da14cc0af0162) (w 0x74c0a842a383aa 0x1af20e9c251049e 0xc42328463128e 0x8c01587e88063))) (q (q (w 0xa1e14381c88593 0x203216dc12d0ee1 0x115c22042df80c6 0x3942ea42fb8906) (w 0xc3e3ba879685fb 0x172a143c6a1050d 0x9721a3c06900ca 0x7221c6c0c90d42)) (q (w 0x8ac16f439f83d2 0x244085812885bf 0x113a1d3c2250102 0x267a1e6c49902ea) (w 0x3942ed43d388ea 0xfac1fd801c87af 0x12dc1a884b287b3 0xbee0ae82fa87c7)))) (q (q (q (w 0x11bc16c87750f7d 0x10f6073847e8877 0x1fb2224c16704d5 0x39c17e447f805a) (w 0xa4c16c890685fb 0x135e156891c890f 0x1742286c9e908f9 0xacc288451d81ce)) (q (w 0x14a608381168a23 0x25e229bc5591329 0x4b4446453982ee 0x1516096867c8a7b) (w 0x7222a3c2bd0841 0x542115c22b044a 0x152c28f454f8716 0x91e15682468ab3))) (q (q (w 0xa7c2ef80ef0949 0xa7e22b84830f9a 0x17fc17e80c701e1 0xdb42b840f180d6) (w 0x129615e84b685fb 0x7222adc3750fad 0x8a43d745618566 0xf2e15983ca8adb)) (q (w 0x107a2b8c3fd0e09 0x5a43bf457586d2 0x123420284f08af3 0x16261fe819e8af7) (w 0x9322c7c4970e11 0x15c0c84591827e 0x167606588de8b2f 0x213a166c2cd0e71)))))) (q (q (q (q (q (w 0x144c9459f83a2 0xb3e1678a048b4b 0x275a1e9c46107a5 0x118c2c745a988c2) (w 0x16be0ba89448b1f 0x79a2dac2a504ad 0x51439d41e7800e 0x17a615287568b7f)) (q (w 0x17d615280d704ad 0x382167c465059d 0xacc1a040bb8176 0x184630780e1856a) (w 0x18ee1b6805b1305 0x14ec0e485df10c5 0x67a324c4fd0a22 0x18ec1834667867e))) (q (q (w 0x68424f463b8606 0x19ee08381268343 0x19f60b8821d0319 0xa941fe86fb12d1) (w 0x95a349c72b0a06 0x39c1eb429d853a 0x1ade2c2824687af 0x21cc129814d0069)) (q (w 0xfb41ff80328d8f 0x194632884f08d97 0x4aa368c14302a5 0xfe43cd46d58106) (w 0x73425b46d787d2 0x7f40e446e583aa 0x41403c839e83fb 0x54c08c811d0a6a)))) (q (q (q (w 0x2421cfc02101aa 0x25442c646eb8216 0x19de1dc8677072e 0x14a176c33b05d9) (w 0xaf4004405380c6 0x8e412740098512 0x1c06061878880c7 0x1cba381c37f0f35)) (q (w 0x1241de47058522 0x67a383c0df04d6 0x74168419f8806 0xba417283270032) (w 0x1c263a083ae864f 0x1722386c58105c5 0x46408e806f0206 0x1c3e20183ce8233))) (q (q (w 0x4ce0a2813f0265 0x4ca248c4030921 0xee2099c005046e 0x149c05a4719872e) (w 0x932391c0050a0e 0x26c2393c7230052 0xbd43b047338732 0x26cc1cc83b88e6b)) (q (w 0xefc1d547378e46 0x2fc06785d88e73 0x1cee02e8190817f 0x2022049c07f0125) (w 0xfd4212473f81be 0x1d762818757877e 0x1bda3b0c2370e61 0xacc18846f78102))))) (q (q (q (q (w 0x1d3e15a874e8ed7 0x8dc3e187bb0e61 0x1aa421586868edb 0x1a9c278846d0196) (w 0xffc48d47718806 0x13ea1ffc6f907da 0x1b6431d46f98e9e 0x1edc4a980ad092e)) (q (w 0x8dc0b8873f0e5e 0xefc212463b85e6 0x183414f83fe8db3 0xdf424584c0853f) (w 0xacc36b80ef0392 0x181c19f84fb0e9e 0x73e0b881ce81df 0xace23684ef0d0d))) (q (q (w 0x2b4159840309e1 0x1582159c2890e5e 0x1b2c1ffc311067e 0xacc27984f50916) (w 0xace215876d0bf6 0x266c3db82ab0cfd 0xace159862b05e6 0x17140b688470939)) (q (w 0x142c3ef89490d9e 0x94c267809f0056 0x11b427982890e62 0x27b43a982611086) (w 0x12ac30f842b028a 0x1cc204fc2b30cb2 0x8dc359862d1252 0x21d42d0815284c3)))) (q (q (q (w 0x133c11c823b0056 0x20b4398861704a6 0x98432d42b3828a 0x1c9430e409f813e) (w 0x38607084fa84c3 0x6ea130c9d504c1 0xcfc1f683410ed6 0x1224309864504fe)) (q (w 0x9fa130c2610683 0x1844188885d07da 0x1224130860f0c86 0xfb624a894884c3) (w 0x98431b85ff01c2 0x196404f8341013e 0x136204fc09f04c2 0x220c24e40e180ba))) (q (q (w 0x210a130c5c50fea 0x1ecc4724185830a 0x1366307827e8917 0x27e04f8403029d) (w 0x192a114c2290391 0x87434086b90566 0x13be23685b08567 0x1c8a2b0c7f109f5)) (q (w 0x8dc39f817112a6 0x16c60b8872f0f66 0x1b3a308c7330e45 0x1b441264681898e) (w 0x91c39982370e0e 0x262406d808a8d0f 0x13ec24a86c102e2 0x18cc30c86510e9e))))))) (q (q (q (q (q (q (w 0x27e04f86610806 0xdcc278874f09dd 0x1642277c4030bf6 0x13c2328c687046e) (w 0xaac201821d0ac2 0x13bc144821d057e 0x195a04fc927013e 0x1c9432086a90b62)) (q (w 0x27c31482890062 0x13be0128130813f 0x26842b2818d0a9a 0x249a2b0c49902e2) (w 0x864123409f813e 0x27a2d8c2c50582 0x1b2e208868789fa 0x252c368c2f30c59))) (q (q (w 0x18cc20180cb06e6 0x35c0dc46d78d96 0x25d41f241b98806 0x1cc23a7c84d0e4b) (w 0x18407a476b8472 0x1dd615586be8edb 0x1e0602d82dd0fd1 0x1bee20186fb0da5)) (q (w 0x18c637f87330c61 0x146431886e70e0d 0x1bc23c4c7330dfe 0x185a3cfc49705f2) (w 0x192c15981450fee 0x32c37d81b90512 0x1344219818c8567 0x157c3c4827902fa)))) (q (q (q (w 0x127c2e285cf0a2a 0xee4023878105e6 0xafc23981f9076e 0x874004835b13f2) (w 0xe5c1e483b70566 0x1401884db0e4a 0x11e20d83d1083e 0x5f630281b90c95)) (q (w 0x11c19a833113f2 0x1cc2023c24b0836 0x192c14483b7099e 0x32c0f186fb0566) (w 0x1b2c02383730806 0xcac0be40478dae 0x252a0bec36f065e 0x146213cc2b30196))) (q (q (w 0x1cd43c083b70732 0x168c13c835b06aa 0x136c20d83d107ca 0xc4c18680050062) (w 0x1b5c365804706c6 0xb7411d80b4808f 0x192c30b89af0e62 0x32c37d81b90512)) (q (w 0x14d43b5427989b6 0x27e43bf896d0b52 0x127c179894a8567 0x100c00482bf03f2) (w 0x8741ad82b30e36 0x10842dc85c504f2 0x159c2b785730a56 0xc426d89950e4a))))) (q (q (q (q (w 0x92c204840b000a 0x104404f804709fa 0xb5c30b42b38dae 0x78c32586fb0512) (w 0x27e21b7c4030196 0x13f4159836f08e2 0xace208809f0dae 0x14ac2dc837304f1)) (q (w 0x1401889950ace 0x13f412584090816 0xacc208809f0dae 0x13f4159817d008e) (w 0x11e36b8411013e 0x107a0bec3990775 0x32c37d427986c6 0x1ad432886588567))) (q (q (w 0x18ec359436f8ce2 0xafc1b784090cb2 0x6e432182b30512 0x87433886b50806) (w 0x11c36586b90dae 0x11b409e8444808f 0x1f5c25b819305a6 0x16020dcc21f00ba)) (q (w 0x12e41de421f8a0e 0xace36782f30996 0x25dc1cb86cf0d81 0x107420f866b06c6) (w 0x1b14002803109b6 0x1474095436f89fa 0x9cc15a80810f26 0x18641b083750bee)))) (q (q (q (w 0xbcc36043c98176 0x1c9419883030867 0x10241e4842108e7 0x100c065836f0816) (w 0xc426d84fd0d8a 0xdbe0028411013e 0x1b44181451d9186 0xcd419889f90a57)) (q (w 0x1c94231896e8abf 0x136c1b984210abe 0x102c20480050062 0x11c217836f0a3a) (w 0xe6402b850686df 0x16641db8309004e 0x1c941f282ef130e 0x252c3e786c080af))) (q (q (w 0x100c1e443e58196 0x100c1f283c98196 0x9d415843e58d96 0x15f450c81b703aa) (w 0x127c2e285cf0b66 0xe5c0fc83b90d9e 0x2402b82bf0626 0x106c4fc83d1066a)) (q (w 0xc426d83731232 0xf943fc821d000a 0xdbc023842f0dae 0x39c29085b680af) (w 0x9cc04082b50256 0x100c2fd85e10176 0x5c43da42758196 0x36c17986610fa2)))))) (q (q (q (q (q (w 0x20415a812b0d82 0xc4e30c85f704e6 0xa9c152845d02c9 0xc4c4fc846d0da6) (w 0x13f420180cb04ea 0xdbc0968057082e 0x11e208809f008e 0xe5c4a384630c11)) (q (w 0x233c36781750996 0x27e393872e80af 0xa720b2c4f50512 0xc40b2417584de) (w 0x1c1c3998403046e 0x15a0b2c4fd046e 0xbcc4a5836b06c6 0xc4201871b0682))) (q (q (w 0x13f40b284ab000a 0x32c496827280af 0x155c2cd892e82cb 0x196c36782b3072e) (w 0x11c0c1803109b6 0x9d620e841f00ae 0x17fc2f280f10c91 0x11c13a812d0806)) (q (w 0x1c440ba427580ae 0x9ca14ec6190c96 0x5942fb42a78196 0x11c46183750c32) (w 0xf4420f836104ea 0xbbc33b4165883a 0xc7c073802e8567 0x244037810b0176)))) (q (q (q (w 0x124404082250f22 0x32c2fb806b04e6 0x104430c812d0806 0x42e1648722805f) (w 0x106c1e880090e5d 0xc4e13785b48593 0x4044a5436f8ce6 0x32c1b9841b07a2)) (q (w 0xf24219894a87cb 0xb22219c4030196 0x1c1c21983730216 0x15c3998031046e) (w 0xc4c325410b82ca 0xf441b7894a82cb 0x1c6c0b283730836 0x11c01880570216))) (q (q (w 0x9d41f2866080af 0x374088405780ae 0xc4438787088217 0xb0439782ab015a) (w 0x13f4244886b0512 0x118c4a486bc8223 0x446201811082cb 0x9ac15782ad04f5)) (q (w 0x9241da82758dd2 0xb5c265842b0606 0x102c084872513e2 0x92621082370812) (w 0xcc418182f30d65 0xc426d82490e4a 0x102c00280470306 0x92621080570812))))) (q (q (q (q (w 0xb2623084630e3d 0xf22124c1110492 0x44412483c986e6 0x5d606881748223) (w 0xd044a484d90c85 0xb0415584fb092a 0x92627e886b0512 0xf962b781f5115d)) (q (w 0x10ce0b289490fbe 0x10cc30781750c85 0x10841b5833f0682 0x1427e824907a2) (w 0x102420580470956 0x17d20bac11100ae 0xd06325824984de 0x17c1348523048d))) (q (q (w 0x12dc26e83b50432 0x254401284cd0606 0x27bc4f882d7066a 0xc426d874f0e4a) (w 0x1084204840b000a 0xdcc1bc881106e6 0x4440ba81830682 0x190a0bac04700ae)) (q (w 0x11c0ba83418492 0x130c16241118222 0x1f341e882890842 0x120c0a784fd02eb) (w 0x444023837988ae 0xc0c01382e28913 0x255c13544918612 0x25bc24883b505e6)))) (q (q (q (w 0x26542b785830b8a 0x130e1b984090816 0x102420586c508e5 0xab428a44738842) (w 0xbcc24f86e90b8a 0xc0c1088219076a 0xcd419884b1096e 0x204411b840b0986)) (q (w 0xf24217842108e6 0x1224002803109b6 0x9621e4c0570222 0x1c44038447384de) (w 0xc0a038c0310c96 0x1c6c392833106de 0x1084002803109b6 0xf241bc80711022))) (q (q (w 0x15c20584090222 0x7c4954071808e 0xdd4325829d0bee 0xde4038836106e6) (w 0xc4088842f0792 0x17fc0cf4071808e 0x2532088c4fd067e 0x126418489f10a6e)) (q (w 0xbcc4a487df0856 0x140b2865b06e6 0x17fc15385e482cb 0x11c0c18164853b) (w 0x198432c807100ae 0x2652088c0710222 0xcc40b2c4910b06 0x108440881010606))))))))) (q (q (q (q (q (q (q (q (w 0xdcc21780050062 0x44402b83790cc2 0x10ca038c04700e2 0x67a080c2f3140e) (w 0x183c0cf41118c26 0x13f419f81110202 0x102420580050956 0x40602b8071082e)) (q (w 0x2654287810b02f9 0x149418182dd05ae 0xad41d3417d85e6 0x100c06586fb04e6) (w 0x5f430989150be6 0x11c096802f1022 0x15c0388417000a 0x1bac3d6402f8202))) (q (q (w 0x9cc42e8081044a 0x32c38786fb00d6 0xca409685f10806 0x1ad430786b90986) (w 0x136c11b8101005e 0x15c00280470062 0x1043c2410180e2 0xbc1a0419f89ba)) (q (w 0x209a017c0470202 0x149439181018732 0x40428542a785e6 0x74a080c05f0a3e) (w 0x9c153805f0ab2 0xbcc29283030612 0xcfc08841d3846e 0x36c224411189fa)))) (q (q (q (w 0x89425386d5040e 0x9cc0dd82b50102 0x100c065870f0652 0x184c2f986bd0986) (w 0x1401884db0d82 0x8dc09681d30222 0x105c02381830062 0xbc217805700e2)) (q (w 0xc240138100805f 0x1417985250606 0x40418986448203 0xc4017812d0e36) (w 0x1c420b80470306 0x3c44d1402f80ae 0x4b420185e5053a 0xbe0178071008e))) (q (q (w 0x11e2b985350b61 0x27a02bc4fd0ccd 0x5d40a74071846e 0x1d74343409f8906) (w 0xab402d813281e3 0x26844a9818d055e 0x195a088c1711336 0x5d635486a713aa)) (q (w 0x4ac1e18083064d 0x110c20680db0556 0x169c13582670d9e 0x1334265813d0bde) (w 0x125c02e805b0a1e 0x14944a98451031a 0x19b40b887b71342 0xbc32b821d05e6))))) (q (q (q (q (w 0x1aa431486af02ea 0x3c6078845d005e 0x3c607884ff0eae 0x1dc20bac8030fa1) (w 0x4020ddc4fd005e 0xc5a0e9c221095e 0x1f442b5839712a2 0x1bea112c265055a)) (q (w 0x74c11282bf0512 0x1aac00289490fbe 0x10ac35783cd0f3e 0x1a9c11b81090196) (w 0x6ee0dd8183005e 0xbc0dd82490c81 0x6ee078802f0cae 0x15940a9810b1155))) (q (q (w 0x1a0a0e9c2ad048e 0x6ec112c3bf0eba 0xa7c1fa88ca8377 0xa4153424989fa) (w 0xa7611b872f049a 0x6941b0892d0bdd 0x11b424784b70f4a 0xa7414482b70da6)) (q (w 0x32c30680310806 0xa760178657005e 0x1ac02983591255 0x123c03e85d9034a) (w 0xe7c380811d091a 0x36c14484030da6 0x14940ba81670862 0x8dc3a680cb0d7e)))) (q (q (q (w 0x1834355842f0306 0x1abc14e8657005e 0x6ec0178249000a 0x13fc36c405381e2) (w 0x14e029807d87ea 0x6963d5826508a5 0x574124c0d108e5 0x3c40dd80530c82)) (q (w 0x1aa2029c07d005e 0xbe029802f00fa 0x2262029c2b30779 0x27439140f180c2) (w 0x1454145824c8377 0x5ec4b98557029a 0x1afc13480df0212 0xb220bdc2370e9a))) (q (q (w 0x235214ec6c506e6 0xf6c274429f828a 0xade09687988567 0xb262328463089d) (w 0x1c8a16bc16913ed 0xc4e002850f1436 0x11f2193c0290a9d 0x132c1db43418666)) (q (w 0x49a1acc8ad069e 0xfa4212436f81d6 0x874088868e86f3 0x16fc34741118d22) (w 0x44434a88cb0d1a 0x1a341f6868e8223 0x1a3a077c8cb01de 0x3bc1c7808d0202)))))) (q (q (q (q (q (w 0xc6c19081110dfa 0xde41df86890822 0x3be1f4842706c2 0x11b424a84b10d29) (w 0x18f427886f904fe 0xde41df860701de 0x194c1f4842706c2 0x18fa077c379077e)) (q (w 0x1722088c63d0062 0x212a13fc02f0062 0xc43cd431b85b2 0xfbc1e7432190ee) (w 0xe3e14b859086f3 0xc5a1cfc6110e6d 0x20c416143a787aa 0x195401886528787))) (q (q (w 0x6e61bb81b88793 0xf362b585c30901 0xfb626a84d307a5 0x1036018802f0d15) (w 0xa7e14f84cb13bd 0x112631f802f0221 0x632232c7fd0a29 0x11ce0a0884303a2)) (q (w 0x1d12240c8470d9d 0xf7427244898526 0x17f438d825a891b 0x129e09c82890526) (w 0x130e1cb83c5076d 0x252a122c3310489 0xab42ea44d98e36 0x13c600b80130036)))) (q (q (q (w 0x13d61d883d109d5 0x17ea220c1390881 0xc2402a8189035a 0x4e410484bf06c2) (w 0x994370413b8276 0x15dc24e82b1108e 0x13c42b585150b9e 0x11ec2e8813b057e)) (q (w 0xbcc30a846d08de 0x12542158031094e 0x186c4a487df03ea 0x4c00d801704fe) (w 0x50408584b88277 0x15cc389858d0aba 0x134c3e883b706ae 0x1d5421c82dd098e))) (q (q (w 0x7d409d884b09ce 0x10ac4a487df113e 0x129c17986150c06 0x5c13f861b0062) (w 0x114209dc0130036 0x22b4255894707ca 0x124c26284d3048a 0xb9427384eb0606)) (q (w 0x1104221846d05a6 0x4e40df813b0c1e 0x172417986150c06 0x9fc30d8031094e) (w 0x4ee009801b002e 0x12742488373129d 0x15cc2b385cd0b02 0x11441db81f506ae))))) (q (q (q (q (w 0x131c2698245128e 0x180c27384eb098a 0x186c01882f30c2a 0x4c00d801704fe) (w 0x16dc0b885d48283 0x4ec25685d108ae 0x11b422282d30606 0x183c09c84a70282)) (q (w 0x186c30982f30062 0x6c00b801304fe 0x18341df84228313 0x13a41db83d10826) (w 0xd8422684c50996 0x11b422282d30606 0x183c09c84a70282 0x9fc30d80310b92))) (q (q (w 0xbcc009801b002e 0x130c209837a837f 0x16dc27483b700ba 0x114422b84c50996) (w 0x6fc25681890ba2 0xc0c183832f06b2 0x504236844505a6 0x185430181390c1e)) (q (w 0x186c01884a705e6 0x6c309813b04fe 0x10ca0a0c0170026 0x10ca0c4c4e90986) (w 0x180c1ac818909a6 0x227c01884a705e6 0x5c13f861b0856 0x9220c4c0130036)))) (q (q (q (w 0x9c15341bf8272 0x6fc2ed86c70606 0x624184804108b6 0x4ec21784590956) (w 0x129c30a85c905e6 0x1f7c0fa86030062 0x186c30981411292 0x5c009801b04fe)) (q (w 0xeec1cc850a8493 0x9244a6897b0aae 0x1040df85db0d8e 0x6241848303004e) (w 0x11640fa81830956 0x10ac4a487df08b6 0x129c09d8141085e 0x186c17980310b92))) (q (q (w 0x6c30a860304fe 0x4ee30980170026 0x506169843509e9 0x6020c4c4fd0f99) (w 0x60611b80af0162 0x174a0dfc0af08bd 0x5c009801b0276 0x4ee1ca83a0802f)) (q (w 0x92616a84750db5 0x1092153c3d51121 0xe7427542b187ee 0x9261ef824886f7) (w 0xea21efc0750229 0x102c38943e587ee 0x1552220c3dd07aa 0x116e3b282970296))))))) (q (q (q (q (q (q (w 0xeda22fc3d110bd 0xf92249c39713f6 0x102420d43e5877e 0xbcc2eb44a786e6) (w 0x11d44ca85830922 0x16b43cb84e50836 0x9fc2e58031058e 0xc9418c831f10ee)) (q (w 0xeba25cc373002e 0xb4425c83d10b3a 0xc7c43b80310b92 0xebe00b83250632) (w 0xebc48d83bf0751 0xc7c43b80310b92 0x5c16883250632 0x17241d7891b07ee))) (q (q (w 0xc6418f88770062 0x11121d4c017064a 0x11b4237885d0976 0xea426482d109d6) (w 0xc7c43b827f0b96 0xa4c00b83250632 0xc7c43b827f0b96 0xebe00b83250632)) (q (w 0xa1a252c4df0949 0x21740f4844502c2 0x13ac236846f07da 0x108420d840b094a) (w 0x1f541df891b06e6 0xb4416383af0bb6 0x172c1d480310b92 0xc6418f887704fe)))) (q (q (q (w 0x1d0c1d7c017064a 0xc7c43b80310b92 0x5c16883250632 0x138442f85db11ea) (w 0xea426483af07a2 0x9fc2e580310b92 0xb4418f831910ee 0xeea13fc017064a)) (q (w 0x91c16143a9898e 0x2f406685d2875f 0x19c03085d2817b 0x14041df82b0819b) (w 0x10ac03688408563 0x7b4156844080db 0xb141608421083e 0x79c29b873287db))) (q (q (w 0x11061ee842083cf 0x1d12252c1710a11 0x8744e144b9827a 0x138626487be8977) (w 0x13c60eb81d10589 0x45a27ac1f110f5 0x1e8408e451d8206 0x2a407b451f822e)) (q (w 0xb8a054c055030e 0xd9417e42e38656 0xcae174853285fb 0x14861ed886d0841) (w 0x5aa172c2e507e5 0x4ba1f9c38506fe 0x5aa29bc5150a82 0xe1c44b45578702))))) (q (q (q (q (w 0xe0c0b5455980ee 0x8f416b438386fa 0x15de08381288abf 0x12da2bec38702d5) (w 0xefc0884215842a 0x176c1eb82008b23 0x23e047806700c2 0x1bc08683d70249)) (q (w 0x8242b0835a821b 0x244500810102fa 0xd740ee810d0556 0x178c1bc808f02d6) (w 0x104420d87a30a0a 0xcf41b086470c72 0x12ac31f80310c7a 0x19341e886451076))) (q (q (w 0x1902047c6370892 0xc431e808f07ee 0xde42ab408f8c7e 0xd84210812d0bc6) (w 0xc431e833d07a2 0x436047864b0c7e 0x1902100c3e70705 0x23c3258201021a)) (q (w 0x23e31f80310c7a 0x43625b854709d5 0x22aa100c3790c79 0x20c0b5435d907e) (w 0x4ac08284a88707 0xb543c14125824a 0x10a404784248953 0x33e06787e2884b)))) (q (q (q (w 0x14a2214c1570075 0x10a40e4452987de 0xcec03f80810bb6 0x41411580990122) (w 0x8ae03b85fd022e 0x10a616c846f0a35 0x7f21acc34d06b1 0xe3a0fec28103b6)) (q (w 0xb8a140c2850992 0x75421a8341114e 0x1cc1a44435805a 0xc4352407385ce) (w 0x9fc2e843498d2e 0x7b4197871284ff 0x20ec16282c109d6 0x39c3b6451b91b6))) (q (q (w 0x137626784dc8a8f 0xb2e3ee82cb0de1 0x71e13481c704d5 0x2a2abc2dd0605) (w 0x11841e6400b877e 0xcae06a832a879b 0xf0a045c0170115 0x1bfc02943c3855e)) (q (w 0x606002818080a7 0x147a28dc81d0a35 0x5413f45618dba 0x134c1e284e88b33) (w 0x169e1b58a088b37 0x147c08e81df0075 0x10e20efc33d0676 0x20cc0c6433b839a)))))) (q (q (q (q (q (w 0xeae06183aa8b53 0x1a74018802f0d1d 0x18d401786248b67 0x7c40fc84528b6b) (w 0xc2417183068b7f 0x176e06583488ba3 0x17c6204840b0e49 0x25fc096841f0842)) (q (w 0xc434b800b0d62 0x642fc83290d4a 0x1a14364807f010e 0x1b0a043c67b0256) (w 0x25fc096841f02fa 0x1aec3a080830bf2 0x55c01d82e905ce 0xc434b868500f2))) (q (q (w 0x147a03cc6b10d92 0x22419b807b0802 0x1a5c00580790392 0x414095861b0062) (w 0x172c331826f0cf6 0x49c08180f5010e 0x49c08183470d4a 0x5c436f40798bb6)) (q (w 0x21e13e891680f7 0x1a940abc9d50d85 0x18d432681630d76 0xc4300869682fb) (w 0x5f6121817d0d4a 0x172c08280e50155 0x186c040807f0392 0x96a194c0750192)))) (q (q (q (w 0x186c095812503fa 0x48e0fe8122824b 0x24407a812504e1 0x57c43341258bb6) (w 0x41408381c9066e 0x1bb408a811d0b96 0x1e22edc61b0d42 0x7f409345f58242)) (q (w 0x45c30d833d0132 0xc40c0433d822a 0xaac374874d008a 0xcdc294869700f2) (w 0x454144872f067a 0x176c32682710bea 0x1fc041808101ea 0x1d1447b821680f3))) (q (q (w 0x45414486a10c9a 0x1ac2e586350206 0x20430d807900ce 0x22a40e9407980fe) (w 0x3f4067843c83a7 0x27bc2f840cf81f2 0x25fc096841f0842 0x85e34286c90bf2)) (q (w 0x85c030878f0b95 0x67a10bc0550736 0x1842e5419f807e 0xfdc39c433780ce) (w 0x1bca294c0d1067b 0x14a435843e787ce 0x3f406283468a53 0x33a062c0d104de))))) (q (q (q (q (w 0xe412d40cf81a2 0x3441d6843d01a2 0xec4089803a8073 0xba40ab86ba8077) (w 0x1a9401c82550076 0x198c06880e9087a 0xe606780c50c6a 0x27bc1a983c50e49)) (q (w 0x4b420f83090842 0x1e3c19b85f912fe 0x1b2401c80f700aa 0x14a4068839b0d0a) (w 0xee03c81248073 0x1d419483cb0255 0x88c2fc803b00de 0x3cc07680d10c36))) (q (q (w 0x9bc31a85290cc6 0x84c4d040398072 0x1714285851500b6 0x13ec28284ab093a) (w 0x233c4a9849506ae 0xbcc0b88525034a 0xaac15782ad0d86 0x104434286c90072)) (q (w 0x18d429486630d4a 0x85c07a403984de 0x3440be843d0077 0x1e629480390d4a) (w 0x14a406882410075 0x4dc21e80390d4a 0xe6331803900f2 0xe841c9839503fd)))) (q (q (q (w 0xe41a4403b874a 0x277c19a82cc8073 0xc6c03cc2d9074a 0xc5c3f98440818b) (w 0x33e4fe840b0812 0x15cc2e682cb10dd 0xdcc1b5860881a3 0x42c31b40e986b2)) (q (w 0xdac1848303004e 0x191c2e285c70ade 0x3b6204840b0c72 0x16f44ca83410919) (w 0xc0c01386370216 0xbcc31c86470612 0x34427240fd8c8a 0x131407e836b0826))) (q (q (w 0x12740da81f508a2 0x18e432380ed0596 0x1914204840b05e6 0x3b6280842481a3) (w 0x10e207ec4490c99 0x131426981f908d2 0xd443aa87bf057e 0x27e441e821d116e)) (q (w 0x61445b411388de 0xf94320412588de 0x163c27682a70c7a 0xa544fc8125107a) (w 0x212c08982d3051a 0x191423786390c8e 0x5b422740fd81fa 0xbbc42c41138932)))))))) (q (q (q (q (q (q (w 0x4de1178228824b 0x170c18b847d09d9 0x5b62a5842c82af 0x19ba076c59101d9) (w 0xd6418b417d86ea 0x6d628d8420830b 0xb0c0f581ef08a5 0xabc28941ff8b7e)) (q (w 0x9c0168192842f 0x85623b82148327 0x173424882f3093d 0x10244ca85730b06) (w 0x226c4a142298816 0x1c4c2b987550b9a 0x8bc17784d8845f 0x8a420d83d107aa))) (q (q (w 0x191c25b84b103de 0xdcc10a839b0c72 0x1ccc10f41ef8c6e 0x102c248819f00b6) (w 0x1242092c2ef024a 0xf542c685830ce6 0xdcc09286470836 0x87e31c86370c3a)) (q (w 0x5a448c81f904d9 0xed42b183d3041a 0x160c24883b3059e 0x49410f8409132a) (w 0xe6c31c864703de 0x4961b9861d0c6e 0x4941ee84750219 0x201c322410d86e6)))) (q (q (q (w 0x18dc30e83b70996 0x1eda092c63f0ce6 0x12ac31b864501a2 0x34631f86730c3a) (w 0x494068807b0c89 0x18dc320863f0ce6 0x43431f40d18c3a 0x1904068864b01fa)) (q (w 0x112432681110c3a 0x3f61c0857c81a3 0x4361b3840b0835 0x8aa092c6410c96) (w 0x5ac03580770a3a 0x1c6c09683790bc6 0xf441ed841f0c7a 0x344325812506ce))) (q (q (w 0x102c224864d0696 0x3f447d41258c82 0x4b42f1823100d6 0xde41b1816b083e) (w 0xd2c06886410c7a 0xf6c1a6841a82d7 0x1934092816b0dea 0x496320840b0892)) (q (w 0x14641cc87d103cd 0x6940ba416b8216 0x191431b81e785e6 0x173409283c3093a) (w 0x12420f7c6370956 0x5ac0f783b50aae 0x16042c683170ae6 0x191c31c83dd0ace))))) (q (q (q (q (w 0x60c209812507aa 0x112432683db01a2 0xc220b5c6410c6e 0x104c0b582f5033e) (w 0xe0a0b5c6410c6e 0x1ac04c809700ee 0xdd42f180998462 0x107c068864106c2)) (q (w 0xf6c31e837902d6 0x5ae224864d0c82 0x15cc05389c90b61 0x5ac32583d507ba) (w 0x190432386390c6e 0x5ae09284490c9a 0x3440c186e7038d 0x105431b85730aba))) (q (q (w 0x19041ea83dd02d6 0x49432384490c9a 0x3fc08b419f8c72 0x178c045807505be) (w 0x34406d812d0a0a 0x19041ed871b07a2 0x67c0b584490c9a 0xbd417985190042)) (q (w 0x18e41ea83dd062e 0x19343998647024a 0x5ac20a86370892 0x9c31840ff8c82) (w 0x3fc1de83030612 0xf541ee83170c6e 0x18e432384490c9a 0x5ac20c8415024a)))) (q (q (q (w 0x3f404c40ff8c82 0x4b42f1809986f2 0xf6c31e816b01fe 0x112432680d10c82) (w 0x178c04c80d081fb 0x44407e864105b6 0xb6c08086448133 0x3440c1863706e6)) (q (w 0x26432580fd0c82 0x34607680998c7e 0x3b631f80310401 0x190c17483d70015) (w 0xc2c3d2805508de 0x3b41f985e30442 0xc431e83b105a6 0x112432680990c7e))) (q (q (w 0x23c1b080d10c96 0x23e31f80310e36 0x18f4068c3f70845 0x23c04c863f0062) (w 0x18fc018863d077e 0x5a42d4408f8132 0x13ec0fe84c08133 0xfe443b84a106fa)) (q (w 0x232c24187cd07d2 0xcc43b740ed8c16 0x3fe26e873e81fb 0x21e13e856b010d) (w 0x44601780310d19 0x3dc07c806b04e1 0x1afc15781c0824b 0x15442a6852f016a)))))) (q (q (q (q (w 0xe7a0b5c02902a2 0x844437419f8e0e 0x40c09341c78e26 0x7f611f855e83df) (w 0x80601780310d29 0x1ba413581f10a71 0x80436641f1846e 0x87e2a888b28403)) (q (w 0x8a634e80310d1d 0x1a6a115c40d0d31 0x13243c3422f8222 0x9561fe84f88483) (w 0x93a13ec2950ad5 0x10143cd42418482 0x21b438942a787e2 0xb3611b875a8597))) (q (q (w 0xc3a167c4090e31 0x15ac06742df88de 0x1461568050819f 0x5ea17ac17b02d5) (w 0xa40a9417b83d6 0x93c084824701be 0x1d341358953049a 0x6020f5c237000a)) (q (w 0x8dc1348267008a 0x68615781a08303 0x1413481fd04d9 0x262c0b7829883fb) (w 0xa2c14887590af2 0x5be10e8005046e 0x2da14cc9c11219 0x5043a4430f8526)))) (q (q (q (w 0x4a2194c46f10ae 0xf7a094c081056a 0x40c09482870d42 0x1d414343378182) (w 0x166208ac129022a 0xf641f583478032 0x741a3434d87f6 0xd4620489e0868f)) (q (w 0x139a1b3c5670e19 0x93a131c29704c6 0xeaa1bac85706f6 0x13841ba437b87ee) (w 0xab410b437588de 0x11bc23a8490842f 0xe0e22f808e86fb 0x18aa1d0c0310b69))) (w 0x15543c342df85be 0x3ab8526 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,9335043355342830805025),(5,123709353541768),(6,1805979735667294212),(8,1026939476591943827),(10,119860593524869),(11,163),(12,119860593524871),(14,119860593524883),(15,815244450481340432),(23,16980287575),(24,712789),(25,981897982156013608),(26,2150098844208105591415719610859524),(28,16912916604),(29,3911124121526621863942),(30,16980025513),(35,18777495598732707710884514905230524448),(40,68723436609568),(41,34156065568772145859969028),(43,139104395952290),(49,32989308690452),(54,56631627210784),(56,3099323250600973582342),(57,71334740884036637108084869),(60,269902968825057839341090422788),(61,463909248217456662),(62,16980386005),(66,508963388110798895),(67,37481238784529428497416236),(69,140753595891862),(71,1474612),(73,936828446482432135),(76,247725470450524196),(79,77380587593332633128149024),(81,391858251249393671),(82,14315123785353289572356),(83,62126098341920),(84,65287454743161263509250057),(91,279256165937225769),(93,1802387),(94,99515802632278),(95,1008923424519667808),(98,262474421894980846719814647812),(102,80274080735318),(103,20771479608897131142536902682169671712),(104,123709555384528),(112,2751758353),(116,2251609940427082846475225064292398),(118,9445872508951536083030),(119,1153060607929049172),(120,96766755176583),(125,1008922877112795272),(126,68727664648261),(127,47832447131655),(128,3800421136335905292304),(132,55528894382125),(133,14647106643980540108804),(134,508960090381541455),(136,139103522553943),(137,508963389318750249),(138,6936791012318123294865),(140,66498742345049960996716628),(143,139103321735318),(145,6973666486067032932494),(146,972876485626069137),(148,11745312913),(152,10773348927599370608644),(153,17614035657403322253988199937570127876),(154,141302344679536),(155,1085469776657268881),(157,50583239294995),(160,534854477731978009061391564837),(167,139104396026076),(168,10773348923201055662084),(169,1823994134176776196),(171,67793163363561775000773786327532978220),(172,123151745474631),(178,17614299425299583302709274226899599426),(181,2150183032292170018338127661539349),(182,973053817796476423029286813700),(183,279806489139340872196783775785),(185,1134975279509610535),(186,463918594536169494),(188,262460819745340580137078677510),(189,144296673280162957671068393711234342780967),(190,53331011903505),(192,3173222820734921252885),(194,1010191112391524742975638306882),(196,139104396026044),(201,37936372719621),(206,13503516617594357866549),(207,28412966872745219692077060),(208,274854729019061315146927759404),(210,4058747614811174461495),(211,13221568582),(218,309514329667076999896671682592),(220,125901665017873),(221,378315014492176388),(223,14647097636781151133702),(224,14610298722576773791788),(225,138551150149807),(226,50583239294981),(227,18112881625602677411431079099358388268),(228,102266259734690),(231,3911173669917072728105),(233,17614360247760827874246398087079804932),(238,140751515803838),(239,623984953737882322450636669061),(240,9298240004618901356740),(241,139103523537077),(243,495452589698506774),(245,32040260853936719080628262),(247,12751913107),(248,17614360195764928077464281604348329988),(249,2150173131189928879590152545517590),(251,30240126828564),(253,563000534983155748),(254,32038821863774984626946052),(255,56629546836000),(256,131949717749847),(257,55531511914532),(258,563000534513369133),(266,563012081197359145),(267,1751958533391704108),(271,122105234464770586342391812),(273,53330475032593),(274,139103523578069),(276,1736806),(277,16980377696),(279,16980410468),(281,67627347927078),(282,463909248687333417),(288,563009331076177940),(290,6241755206),(291,1819512527802261548),(292,68727060734029),(293,16107003945),(298,1153060608667295932),(304,118478862856832460708495401),(305,563017027187785773),(313,9335043388883439091857),(314,2150187974379776882291625731211270),(315,192420978090061),(316,53332622827552),(317,262474118076930293647676858374),(318,15089999660526044921902),(319,131951194325124),(320,563012079385419817),(322,68727664943149),(323,99517480665250),(332,17946728128607861300258957993456386094),(334,16107004001),(335,454910295165706260),(337,508950741579571237),(339,1139532215988371540),(344,16175079637),(345,563017030140862524),(347,53330340814865),(355,80273342496835),(356,7181492262),(357,20771337592412197324946041076980236332),(358,68723168157716),(359,53332421566486),(360,887298196832829572),(363,2150098843603716459575852614696964),(365,6510313489),(367,68914970387054711370448936),(369,11953940565911451246596),(370,8449622214436684669076),(373,1297089473267761168),(374,125358352932996),(378,9683585803754578816114512270864350329390879776789),(381,1139543212245295273),(382,307043285808320561773151920194),(386,14026326084),(391,562984041973194793),(392,140753663287486),(393,309517049787010546424902369284),(394,7584202769),(395,15053020595190753755202),(396,923326993851793540),(397,59380540940373),(398,563003284902903825),(399,932334193106534532),(400,119860996194508),(401,2150158270771006118244576951386156),(402,986377388634980484),(403,262473513614020486333089488917),(404,65289853238766847614820412),(405,8449568142649289932933),(411,99516675154065),(412,3726656680788855595061),(413,486444291670286381),(414,15101239444),(415,17181843631),(416,13429734148748914237484),(417,130307430326404),(418,1026941675615256757),(419,131956026753228),(420,16913170556),(422,131956496638158),(424,563003285842878544),(428,56630687965263),(429,62129789599785),(430,463924641380319239),(431,391858251249369095),(435,2150183033198864486649485104529412),(439,119309763559561),(440,30239724142609),(442,4612194980716322717749),(444,1794261),(445,123709555384467),(446,97927603583770077453484102),(449,117111142457396),(453,1319612968828518444),(454,828761848916770978),(455,562979093835259945),(463,3468379745205874638852),(464,92367298945064),(467,1010196854899879905402200621122),(468,67625804152854),(469,68726724927524),(471,14905446623357610328096),(484,1736758),(485,12819202210),(486,37480722248663321169739820),(487,1802459),(497,62129655373872),(498,15101239492),(499,123709756711093),(502,20771337609743962300903637598471553056),(511,1153054009650938018),(519,1576312102623821902),(532,563012082606972948),(536,2028404387190916764624879892971526),(537,277329702366427932968436203586),(538,4132561611055247695909),(541,563012082606972988),(554,16912310364),(557,563012082606710829),(562,973052911028459847600014983206),(565,62128782958640),(569,463926289976598566),(574,13429734148748914294828),(575,3136216737647807332357),(576,463924643528065103),(579,563005485268770869),(580,68723168157732),(581,17614360195764021198591595850531774470),(584,11953940565911384195142),(585,563009333156831302),(589,382836208453361669),(590,1648379043718479918),(594,463901001746030614),(595,508960090381574231),(596,53332018872397),(604,90713736273973),(605,563012079989465129),(606,62128916897829),(609,51133398310982),(619,262470492037476332793527459884),(630,68726725238869),(631,10773348927599370608649),(632,7315234848),(634,3910993502292410728487),(643,1751936540138848260),(644,30240126844950),(645,1769950938648330244),(646,277331515939669825596911108140),(647,1787965337157812228),(648,1532054),(649,1751958533056086060),(650,1769972931565568044),(651,3318039),(652,1842008532686258180),(655,9298149904035225960588),(656,563003285440143392),(657,3318025),(658,56630687752199),(661,756652571523317800),(663,3318037),(664,3350805),(665,7231862348606625349765),(666,1819512527668027438),(667,32040076255883895471611920),(669,17181302934),(670,6510329873),(674,62128917037073),(675,101165003055239),(678,3252517),(679,262473513614020486333089488900),(681,3350821),(682,67623992074276),(684,132504909897873),(685,53330877685777),(688,76170444090422164391624848),(690,1783483730447679532),(691,14352044320389790793794),(692,1819512527466643500),(693,1842030525603495980),(694,1085481871150817416),(695,14499618272979467206722),(696,16980385980),(697,14942340130748496445506),(698,436900846203306001),(699,14698397838),(701,140754468774093),(703,454889953395015685),(706,3318085),(708,1153060607928680610),(709,224307217989731),(710,14610298737421724516418),(711,279808000370424893023302664236),(713,1837536825943212090),(714,454917444138770437),(715,26391030841351),(717,68725852823612),(718,10000318548),(719,37480832969660160073408558),(720,391858250309730311),(722,234199826416320516),(723,53332018831392),(725,3318111),(726,80273342496875),(727,56628540219439),(729,2072678),(731,756685010740740136),(733,1026900988382969956),(735,56629546967087),(740,954843394345042004),(741,1134987379439861884),(744,11953940565910712549380),(745,80273342496854),(746,80273342496822),(747,80273342496870),(748,1008886589873487968),(750,54429382639636),(751,139100905914530),(755,139104060448981),(756,139100570427539),(770,486444289657053225),(779,454900949786730537),(785,118757189025927),(807,11878776892),(815,441403896880578610),(826,68726725247029),(828,56631426146372),(829,14698397846),(830,508963386433019940),(831,17181425775),(832,67626878091351),(841,1139536065151279252),(848,103915996954786),(854,68725584339004),(859,1463728157239992364),(863,47832917008403),(867,262473816140686350512724017158),(871,56631157776466),(873,139104060350652),(874,113812205387921),(880,56631157776406),(881,131401304367238),(882,62127776047141),(884,34088551882774),(886,103366240919692),(887,116558367064148),(889,123709823819957),(891,8892186424225972928657),(896,120960574783635),(897,68010121088617062100770900),(898,30240126902292),(901,101167217688712),(905,262470492037476332793191841836),(906,959370087072440467),(907,563012082606710825),(909,9999908916),(910,101708449873960),(912,1153060609002676412),(913,378313914779222020),(914,307041169708493863709275947074),(916,46733808001044),(917,140754468741301),(918,10134519894),(919,32989040254996),(920,454896551270432809),(921,51682885427219),(925,26391030841361),(926,310770916827136005),(927,391843407506776071),(929,117111142907997),(930,32989040255012),(931,11990861078954968186946),(932,563012082606768164),(933,495452588020785190),(934,34088551882790),(936,828755250236260497),(937,463926291520200745),(940,454892702644117542),(943,68723033899040),(944,454896551404675113),(945,68723033915428),(946,563017031214342189),(947,55531511914516),(948,55531511914578),(953,423386197419933718),(954,105009199374355),(955,1085467027878199441),(956,68725651431484),(957,563000536661000252),(958,55531042111558),(963,68727664902197),(965,936845491127328910),(966,563000534983155732),(967,10067542163),(969,114358941237381),(970,62126433837088),(974,101165136257033),(975,508963389520404559),(978,62129655119889),(979,68726725304412),(980,60480052420678),(984,990895283725566097),(985,22542538678277),(987,495452588557656105),(988,67627347927110),(991,563017031214735420),(992,563012082606833700),(995,62126970707985),(998,1153060609002873020),(1000,56630687973398),(1001,104465349918855),(1004,60480052453414),(1007,56631627538470),(1008,1139534415280119956),(1011,563009333827960868),(1012,62128917086216),(1013,6789217039383924539477),(1015,2150190453584401461496005454520324),(1018,495452590638030889),(1020,7584178217),(1023,139103322210520),(1024,53332421550148),(1026,104463672156295),(1027,463924642386993193),(1029,792728651904958600),(1031,1152978134153748521),(1034,117111142457365),(1035,563012082741321813),(1038,8389484636),(1040,68725651243067),(1047,60480052510807),(1051,68725651152941),(1052,68726255427661),(1053,8389361723),(1055,56631425687559),(1059,56631426277455),(1060,10773389486384832880644),(1061,59380540940356),(1062,55531578957860),(1064,88255274414892394825711620),(1065,8389484597),(1069,26391030702085),(1071,120960574849205),(1074,139104395632813),(1076,1085481321462112396),(1077,139104395952316),(1079,2271899778577775274351287710793772),(1080,9445818460806795624557),(1082,1819512527466668073),(1086,563000536124137532),(1087,68726255476821),(1088,56631627382820),(1089,463926292258414633),(1093,563012082606932016),(1097,68722698330144),(1099,1085481871150817420),(1102,53331616104480),(1103,68726255534157),(1104,234198726703366148),(1105,99515802632276),(1106,463924644199129120),(1108,56628540227631),(1112,32988368994321),(1116,92369111253032),(1117,7584186385),(1118,563012082606833724),(1119,55531042029576),(1121,62128917299232),(1122,972878686729674885),(1123,118759605018759),(1124,62129319985231),(1126,936845491127328904),(1128,83722024154955344087973954),(1129,307042983687519092713074475045),(1130,55531914567716),(1131,436899747497435168),(1132,563003285842878496),(1133,68725651120160),(1134,68725986992195),(1138,17614360195764021198591594200123359236),(1141,132506252443793),(1143,15053034108739421585474),(1145,7969952814319322701874),(1146,81917643235378),(1148,8389492795),(1150,1085480221950484616),(1151,139104396026037),(1152,15638233129),(1155,563003285440069692),(1156,170161456337575601869779096912309474443270),(1159,563017029805056045),(1160,1008922877112795284),(1164,62129789739056),(1165,1008926177124515936),(1178,454893802491289620),(1179,123314344747336099095494722),(1180,454892702778163205),(1182,463901001544704022),(1183,140754468692149),(1188,60480052568151),(1191,32040076422541273222185026),(1193,47832447107091),(1194,563017029335531597),(1200,14315123789751604518916),(1201,123155436830816),(1202,981897982155816976),(1205,140753663434957),(1208,68727664771117),(1209,252559716987521837668862312452),(1214,1026913079789002789),(1216,2028404386586195586886435954900998),(1219,53332153065540),(1226,119687567288493311217205314),(1228,68725986926624),(1229,463904850171043881),(1232,463901001410486280),(1234,56630687957060),(1238,29140078370836),(1243,16912310325),(1246,67627347927127),(1247,83020040822866),(1249,68723637919792),(1250,1842030525804879918),(1253,3173137230899041058820),(1254,463922444504588329),(1255,62128917299292),(1257,56631157776435),(1258,463926292795285545),(1262,62126568210473),(1263,55531042127892),(1265,6789217039383924580437),(1266,68723436593188),(1267,34088820334630),(1269,55528357437448),(1272,454917444944371744),(1276,62129655382057),(1277,68726725271643),(1279,68726724976693),(1280,68727060545581),(1281,508967236401504301),(1286,982950687764386498554651525143),(1287,982950687764418027600803602470),(1291,463918594536169513),(1293,119688268305299409180672066),(1299,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745219 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca06bc0d7011d 0x102c13c43b390d2 0x326064808e84f3 0x10721dac2930f19) (w 0x23e438943bd87aa 0x1cc03f85b68787 0xaa40ed81e50f16 0x4741398103020a)) (q (w 0x1ce03b85fb022e 0x4dc08281230235 0x1fc0498095009a 0x1cc06a80c30b6e) (w 0x13603b85fb112e 0x24e364802f0d21 0xb143c381cd0aa9 0x1c0a04ac29109e2))) (q (q (w 0xa8404740c3870a 0x46e0af808e81ab 0x23a091c155011d 0x95c047415584b2) (w 0x79612d808e82bf 0x23a12bc25d011d 0x34c04742598dda 0x306060808e81a7)) (q (w 0x23a06cc0d9011d 0x56c047425b84de 0x97614d808e82b7 0x23a0aec15d011d) (w 0x58c047416182c2 0x9be121827082c7 0x23a138c2a5011d 0x219404742738d42)))) (q (q (q (w 0xa861a2808e8537 0x23a008c011011d 0x1bcc04742a58e56 0xd16451808e8553) (w 0x70a1e9c8ff011d 0x1ddc04741c38486 0xf6649f808e87af 0x23a1efc8c5011d)) (q (w 0x278c04743e98fd6 0xa1e143808e87e7 0x23a01ec03d011d 0x7c04741e383c6) (w 0xe361c6808e803f 0x23a17dc2fb011d 0x17a404743f98d26 0x1016385808e87f7))) (q (q (w 0x23a206c2430a3d 0x1c54047442590be 0x10f61218560885b 0x23a0efc24303bd) (w 0xe404743e787ce 0x2f605e808e8073 0x23a092c2430249 0x4540474337866e)) (q (w 0x1ce1218072811f 0x24e2026c2430099 0x94a08ac2e10e52 0x14ca121c0b108fe) (w 0x10041a340c7818e 0x271447742e187de 0x9cc3d8828687df 0x97612e81e48883))))) (q (q (q (q (w 0x9ca13ec28d04f9 0x54a047c08f0252 0x2122094c2d70b2e 0xe2e23784770716) (w 0xcea1f5c3eb11d5 0xd744e5433b83a2 0x1126267839504d6 0x1a8a228c05b0afd)) (q (w 0x100c35244538372 0xcd423e445f8526 0x47e06d811e88d3 0xa2414982550d49) (w 0x11fe1ed867484ab 0x1d14052c2170149 0x552241c0b10302 0x7e43a6448d827a))) (q (q (w 0x11bc2a7449f83ea 0x13a410284eb09aa 0x83424f84b48943 0x58c033832a893f) (w 0x58e0b1872c8983 0x57e064828902bd 0x57426cc0c902a9 0x3e007872c89bb)) (q (w 0x58c00780bd02a9 0x154246818e801f 0x3242a3416381ea 0x58c0b8869c891b) (w 0x58e00784dd0c4e 0x2f60b1848d0179 0x1b8c27d850108a5 0xaac202812b0096)))) (q (q (q (w 0x86c15b82bf0d32 0x189c0af80bd0bda 0x3e32a800f09ba 0x27944ff814508d1) (w 0xfdc358404b836e 0x83404240bd8526 0x57e1fa822a810b 0x13ac27484ad0f71)) (q (w 0xbe43d483b682c7 0xc420dbc40b092e 0xd84295420d8a02 0xfdc1f282d30846) (w 0x79217cc3bf0c4e 0x10041d943b782c2 0xde41eb844100ea 0x18a21d9c5fb050e))) (q (q (w 0xca1fac2f90a7a 0x1dcc06d86d50ab2 0x128c040820702ce 0x17ec1eb83b3056a) (w 0x404316408186f2 0x1784040863306e6 0x18a430f80d707ea 0x7640f2408185f2)) (q (w 0x20c2db80610122 0xcac16982de8123 0x244033811b018e 0xcdc220807507a2) (w 0xe84143863301ae 0x33a03ac5fb04e6 0x151409682af055a 0x110403a82e08123)))))) (q (q (q (q (q (w 0xa1c0e580910bc2 0x35c31085fb0c5e 0xbe4314861f0742 0x79c31640758c66) (w 0x14ec27d80db092a 0xbc2828075056a 0x109203ac2f90c3e 0x22e43e9409185ce)) (q (w 0x100405d80910b6e 0xf5c03788688123 0x33e13e88b0818f 0xc7402883170ad6) (w 0x22e406385e1025a 0x24401980890256 0x17ec31781e9056a 0x102420583790c42))) (q (q (w 0xb0c107827c8113 0x15cc18b82470582 0x72c2f0812d063a 0x1d404482870766) (w 0x187c040840b0812 0x18842fd862f01ae 0x1d617c86290742 0x15942b9810b059d)) (q (w 0xab4123802906d2 0xc74244872f07da 0x4b4160875f03da 0x4b404a861f0526) (w 0xbe431486210c5e 0x132040c3a100ea 0x1e2a026c401070e 0x1b5428883cb026e)))) (q (q (q (w 0x20c1c087931172 0x2042f0804d0066 0xce1bc80750bf6 0x22c155864f0f15) (w 0x20c3c988b90daa 0x84417a8488809b 0xafc30f81010e5e 0xd840ee82ab1402)) (q (w 0x18843178347009a 0x178431983a10526 0x1dc03381de809b 0x20407885b68103) (w 0x70c0ed810300e6 0x1dc08e8117081a 0xe6c2f0804d0802 0x14141bc80cb00ea))) (q (q (w 0x13601782f90066 0x134110812d0ebd 0x18a41d080330c66 0xce313807505f2) (w 0x12ca026c6bf0861 0xa4410c824d03aa 0xcc018862480e7 0x34c08e40338c4e)) (q (w 0xd3c0ab407580de 0x2261b284b08103 0x24621182d30609 0x3c61a78a0308d5) (w 0x1163a680450dd1 0xed411b82050905 0x84423541178526 0x170c1b1847d0836))))) (q (q (q (q (w 0x15242a985130ace 0x7ec254867502a2 0xacc26384d309aa 0xed40588293085e) (w 0x4ae26482048237 0x46e14982b30236 0x17a09bc37305f9 0x2c408a405f8a7a)) (q (w 0x70e0ee8426822b 0x4a600281290ad1 0xb4c16c83e50d11 0xa24369868883b3) (w 0x11b434f824f00f2 0x1594156818083b7 0x76c2f38689037e 0x220433c846d029a))) (q (q (w 0x22a41ae81d91096 0x8dc08480050856 0x76e34f822f007a 0x7760208049117d) (w 0x47e305811f0a11 0x7744b982af0301 0x1408a80af023e 0x1c04e8274823f)) (q (w 0xefc3f041dd846e 0x60c056811f0d12 0x11b427f8254823f 0x1a244ef84cb086e) (w 0x76408f824f00fa 0x76c117803d046e 0x9941cc87d080fb 0x1c8a08fc00503a6)))) (q (q (q (w 0x766292811f0d7e 0x1d140f5814d0b66 0x24c11b81090e5e 0x15c20edc03109b6) (w 0x8bc03e81db0512 0x3241fc403d807a 0xcc4ea85b280fb 0x4a20edc03d045e)) (q (w 0x5bc145884d0b3e 0x4543028099015e 0xa7c08487610672 0x1a7c019823712fa) (w 0xab4094409985b2 0x26403e416f855e 0x8bc26d81db0d12 0x203a01ec225007a))) (q (q (w 0x16cc27f807d85e6 0x76e28187cc8133 0x13fc279848f0115 0x5d414480db03b6) (w 0xf42d982bf03b7 0x125427f84fa83bf 0x77c0f3c2ab034a 0x10c20efc5b305e6)) (q (w 0xd12103c005046e 0x1d44061809700fe 0x1a5411085eb003e 0x3bc10382fb04b6) (w 0x16cc292817501b6 0xaf4104802f085e 0xcc0ef82bb0d7e 0x13fc018803d0132))))))) (q (q (q (q (q (q (w 0x79c0ed82c0803f 0xf400f85b305e6 0x6fc024844c803f 0x1e342b284c50466) (w 0x266149883b09d2 0x20ec3c6832703f5 0x10c45040ef8526 0x8e18583030046)) (q (w 0x8143a682af01dd 0xc432a40ef846e 0x76e018869882eb 0x77e2f580310bd9) (w 0x1952076c50301d9 0xca0f3c0ed007a 0x57401941b38366 0x306060815482bb))) (q (q (w 0x15b41eb88cd050d 0x1960328032840f 0xca107c0cb0679 0x5bc3a641af835e) (w 0x16042e881870316 0xeec06e85070317 0x140a1814502b2 0x8dc1c7873f0d56)) (q (w 0x141c0ac818a8423 0x50c0a282110732 0xc439f838f0912 0x62e11b86ab000a) (w 0x6ea0bdc17b0e99 0x1ba402281bb8052 0x8661ef85d28423 0xf22112c0310ba5)))) (q (q (q (w 0xa9a117c655005e 0x5c16842338806 0x9d62cd83bc84ab 0xc842e5802f0ba5) (w 0x5c18f8319064a 0x24e0188092853f 0x1432043c467010d 0x118443742a788c2)) (q (w 0x68623181a085a3 0x90200dc01b066d 0x11841c542418526 0x4e00980c685bf) (w 0x1e2063c1430265 0x7440e3407988c2 0x50e00289ca8267 0xca0e3c22d0065))) (q (q (w 0x115c01941238246 0x8b6118803283a3 0xca0cac1950065 0x66c0194227844e) (w 0x1ae03580328337 0xca034c0690065 0x5fc019415b82b6 0x65e0cb803282ff)) (q (w 0xca0d1c1a30065 0x96c01941998332 0x6ae0d580328463 0xca0d4c1a90065) (w 0x6b401941b18362 0x6b60c1845c8067 0xeaa0c1c18304dd 0x110a12dc46d027a))))) (q (q (q (q (w 0xd84103426f83a2 0x74a170c06b0202 0x3740c7897100b6 0x1ec0b884cd098a) (w 0x17541708807046a 0xb1c17982db12ca 0xc6409e827f0b5a 0xa7c09c831f064a)) (q (w 0x63e149829e8273 0x74e3a281bb0e5d 0x1c8a173c7d10ba5 0x74c17342f58142) (w 0x1cbc3a2814d05ea 0xe6c215823706ba 0xb820a6c5d5031e 0xb6c4b285d513aa))) (q (q (w 0x9fc0a683830ba6 0xc7c192831904aa 0x11b43d3414d8bb2 0x4e41378445100e) (w 0xa7c12a827f0706 0x5342dd85d305e6 0xa4c48441398bb2 0x273426289530816)) (q (w 0x1494179880702e2 0x63c25c41d3846e 0xb1c09c81d304de 0xa7c12a827f0b5a) (w 0x5342dd85d30bb2 0x7ec40a82528273 0x9bc12d843e831f 0xa7c12a827f03a2)))) (q (q (q (w 0x10440a685d683a7 0x17620a6c1d30b76 0x5c12a814d07ca 0xac2d08722829b) (w 0x185c12984cf0476 0xe6c0e9c1450e62 0x19d440a824084b7 0x63c09e844508da)) (q (w 0x954149825b0b76 0x5362e9814d053e 0xefc2ea81390bad 0x95406b8017075a) (w 0x23440114139829a 0x1da40a380a10166 0xb64101887f0ece 0x1722011c83907b6))) (q (q (w 0x6d2059c139044a 0x1074210834f0b36 0x71c11381c88273 0x15240018150828f) (w 0xa4428b851301c6 0x93c12885350516 0x99c0c0826902ee 0x540594003846e)) (q (w 0x22200ac01d0032 0xa40a84019892e 0x1a9c45e86ae803b 0x39c07280b28113) (w 0x39617483ac81c7 0x34e069815b04ad 0x8c4008815d02a9 0x536196894e8023)))))) (q (q (q (q (q (w 0x48c10581690319 0x18340f28287027a 0x324139865703d2 0x10c20bbc1e90c1a) (w 0xafc35f88a902f6 0xabc11b80b7008a 0x5dc149865702f7 0x8ac35886ab0cda)) (q (w 0xb401581f682ef 0x18e1478062831f 0xc1c2c3814105c5 0x149417985190612) (w 0x3cc059809b0d52 0xcc02a806500d2 0x1a2c06582930cda 0xb34014813d0062))) (q (q (w 0x1ac432b82310912 0x4240ec40338456 0x74435386a903d6 0x122416680290066) (w 0x1aac1188293046e 0xc411586b10cae 0x10d424984328067 0x154184830706b2)) (q (w 0x3ce179813d0352 0x68c0dac0c10165 0x47a0d1c06500d2 0x258c07a411f84be) (w 0x68c0d4820382b6 0x227c07984890192 0x74435386a90856 0x1ac432b84ab0cda)))) (q (q (q (w 0x3ce01980310456 0xd0c17684a3097d 0x43c14184250392 0x57409180eb0156) (w 0x2cc2448011085a 0x194034813d017e 0xcc07981b10356 0x1ac430680310d16)) (q (w 0x6d2008c6570456 0xce03280690332 0x74435387df0d51 0x122406482028157) (w 0x8ac35881b3027a 0x1d3415581ee817f 0x1a401980b312c6 0xce0b380bf00ca))) (q (q (w 0x111c1a584851235 0x23421e867b1436 0xf442a0812f0376 0x142c08581cb012a) (w 0x37c353898101de 0x2b401482ab01b6 0xb343a6850903d6 0x65c14982370912)) (q (w 0x254c05580330462 0x19b432b801102ce 0x4611586b10d56 0xf2c28480db024d) (w 0x59c306838d020a 0xce0cd81950cae 0x1a41b7896301f1 0x1aa40a581d8811b))))) (q (q (q (q (w 0x74405580310d4e 0xb3401482370d56 0x71c30682870912 0x8ac3588011044e) (w 0xf2c04681ae8157 0xb3409e80ad0156 0x195c14381050912 0x89c019822b0d62)) (q (w 0x440e3860d028e 0x166c13b81f28067 0x1ac433687330732 0x1aac12385ab0456) (w 0x54c1c880a2811b 0x994297808d016a 0x19b40a581eb048e 0x122401482930d56))) (q (q (w 0x49a046c22b0d62 0x5ac13184c7137e 0x41404686a90062 0x12241e5824f057e) (w 0x8c41498657046e 0x8240e381470066 0x1ac4355860d0022 0x62c32b40118456)) (q (w 0xce11586b10022 0x3fc05c800d0a59 0x195c0b889530f66 0xc4008866d0d52) (w 0x91c4f3400d8066 0x1aa2019c21310ea 0x23632b801113aa 0x174098829505d5)))) (q (q (q (w 0x15240198851031a 0x19b428381530a7e 0x1ac44a980ff0d56 0x5c439e80a38456) (w 0x195c00883070d52 0x1aa2055c08d02b2 0x2ac02d80a302e2 0x2360088657011a)) (q (w 0x18c0a28335054d 0x94c4d682410f1a 0x44006808d0526 0x8ac35881770956) (w 0x5dc3558536801b 0x6e414987950502 0x1ac400686af0d4e 0xab432b40118456))) (q (q (w 0x8ac35884bb0022 0x195a008c00d0d5e 0x18e11586b10912 0x152410b80450099) (w 0x8dc166802902a2 0x1aac33681cd0cae 0x18c11586b10526 0x258c04540458022)) (q (w 0x10343d285ef00de 0xf4405281cb08ee 0xb3405680290942 0x14140bb86ab046e) (w 0x270c00880630526 0x1ac4022800d0d5e 0x552008c6570456 0x324022c15d0462)))))))) (q (q (q (q (q (q (q (w 0x22a026c6a70022 0x18e006822b0a0a 0x17bc03184c112c5 0x44018868b0372) (w 0x1a9c026800d0d5e 0x18e1468536809b 0x6f40b0827303c9 0x1a9c00880c9009a)) (q (w 0xb4c3a140118c1a 0x11bc217808909d6 0xc434580c90d5e 0x8ac358800d0022) (w 0x116c0ec827a809b 0x13438b86c703d6 0x1324263802d06be 0x19b43df87490112))) (q (q (w 0xc421781770d56 0x1abc008846f11f2 0xb611586b1001a 0x27ec16e810b00a5) (w 0x1f043f3833107c2 0x15942d181e5027a 0xa4c14a827d0192 0x1aac336802d0512)) (q (w 0x11bc47c803102ee 0x1ac400686af0022 0x10e2006c6570456 0x234a008c47b0296) (w 0x10ac18d88810cf2 0x72409181b2805b 0x1d2a026c17f009e 0x86c4d0404f82e2)))) (q (q (q (w 0x1340d5405380ba 0x1a603480b2809b 0x46c34d406580ca 0x1be01883db090e) (w 0x1cba044c00d0d31 0x10ac1ce83cd0516 0x227424b801901e2 0x10841e28047114a)) (q (w 0x169c00283731186 0x1df2023c2371152 0x24643a680030896 0x22a41b982bd0572) (w 0x19e4062408b846e 0xc21582d9022a 0x2360c082371152 0x28e119859d0231))) (q (q (w 0x2ae24383db022d 0x941c981370615 0x63c0fb83a50746 0x7c2058c0050162) (w 0x36c15682bb0546 0x1cbc0928181015e 0x22c47a81df0e8a 0x11c0588373025a)) (q (w 0xc4037869d0d46 0x11e14e8237000a 0x22ec16d83ef0589 0x40409682210a7a) (w 0x1a240db88a906e6 0xa74023868f0d2a 0xf040448237000a 0x57422c40478792))))) (q (q (q (q (w 0xe32037c1a90362 0x9410f408b8246 0x232440087e90ae6 0xc6c16c88d508e2) (w 0x1a8c007869b0856 0xa7411880050d3a 0xab42c740b18062 0xccc162840903ae)) (q (w 0x14f445d83150a8a 0x4044d2812d0442 0x1a3c34a83730d12 0x11c1e480050162) (w 0x200401640478112 0xa4c1ed8138805b 0x2e647e80148163 0x27e27e81d1013d))) (q (q (w 0x1a6c2d382d90059 0x12ac26d809f0d3a 0xd22016c031000a 0xe32058c0050162) (w 0xb0c2d786b302ba 0x55c2b581e9055e 0xd3c1f98231000a 0x108420e883b103a)) (q (w 0xe41ed852111b6 0x12ac01680b10462 0xb61e48047002e 0xaac1f883110029) (w 0x13f434d8003029e 0x6fc0e040b18d3e 0xd7433c8079011a 0x454084842b0636)))) (q (q (q (w 0x1ac47e80b105b2 0x1a7c2f688a9045a 0xc400280470d3a 0xf2411b802d025a) (w 0x231c1fd821880f3 0x1e411883c10bda 0xb6016812d0062 0xf244db80ab0691)) (q (w 0x1a6a03cc02d0062 0xe41ed800f07d2 0xc401680790462 0x1e61e3865e805b) (w 0x6ca046c2370e4a 0x974113804d00d2 0x3040e880c9071a 0x91a026c15d0462))) (q (q (w 0x9f416282c10676 0x2ca034c3170ae6 0x17ac06985470036 0xf5413a82db0512) (w 0x10ac03688a500d2 0x2664064804d0d1a 0x8c433286910c0e 0x10cc04688d680d3)) (q (w 0x9e4088842b13e2 0x1b626d84ab013e 0x177c041807f0145 0x1ac1b0856d012e) (w 0x4b42f58101045a 0x1a44303822f00da 0x235a036c6890cca 0x10ac4f884330986)))))) (q (q (q (q (q (w 0x12ac04f82790222 0xb842f5407f85e6 0x194c03f809f825a 0x1a24332860700da) (w 0x10cc16883c280db 0x266413c81ff11b2 0xe7a03fc2f3012a 0x14940808029082e)) (q (w 0x4b43298489059a 0x1fe332869100fe 0x1fc329809f00d1 0x12ac344806d0d2e) (w 0xb43478607008e 0x11e16a82a6805b 0xb601681db0d15 0xad41e781c30641))) (q (q (w 0xf41fe85890af6 0x5c1e4834909fe 0x16cc3614069805a 0x125c1ae831280db) (w 0x2943b28073098a 0x22a425080af0006 0xf2411b8489059a 0x214c351822906ea)) (q (w 0x1a401882930486 0x26423a858e8007 0x3e118800e80d3 0xc41a483c9007a) (w 0xc8a039c003005a 0xafc23b81f9092e 0x1fe11088bb062a 0x8a440b800f0d35)))) (q (q (q (w 0xc01880730d46 0x1ce00f86528007 0x1ccc18940998d12 0x1fc0808359129e) (w 0xa425084c3048a 0x1494397874502f6 0x26434b8653046e 0xbcc33286910822)) (q (w 0x1fe34a868f0d12 0x1fc14980730d2d 0x11dc35b40738d12 0x1fe1bb88bb06fa) (w 0x130c273894f0d01 0x4041b68163095a 0x1a440d2849700fe 0x1f6204fc2f30cca))) (q (q (w 0x1ac257806f02ce 0x82411085eb0202 0x194c118809f057e 0x1a5c34786950822) (w 0x1a2401680730132 0x124c14c406f8006 0x1e7c215846f0932 0x95a04fc2f31292)) (q (w 0x1a340ae82310e36 0x1bc1468289013e 0x1a2403980990d2e 0x1a44332868f0d2a) (w 0xd22001c02d0006 0xb4018800303ce 0xfac07386e280df 0x13ec190867b0aee))))) (q (q (q (q (w 0x1ce106850112d6 0xa4c39781810556 0xc03783c90062 0x20c00a406f805a) (w 0x220409e84d8813f 0x8c4007869b05b2 0x3b401e40a38062 0x1bc05182288157)) (q (w 0x1cc3ba872280df 0x122439780290d12 0x149400f86970526 0x22c143401f8d12) (w 0x19fc0d240738462 0x7c039408b8556 0x181c2808653067e 0xb4001806f0d1e))) (q (q (w 0x19ec36a80148007 0x25420a8204803f 0x1be23c8674805b 0x8dc0b5802d033d) (w 0xb616684890052 0x13b41f182cb096d 0x84410b852680e7 0x774051c029016a)) (q (w 0x1224166802d0296 0x2fe01886a28163 0x268406d805501f5 0x60c10e85b3094a) (w 0xc435180030792 0x22a441d806880ab 0xa4c1c786ad08fe 0xc41a4869d07b6)))) (q (q (q (w 0xf241258005046e 0x1dea034c0550006 0xe3c23f82ad008e 0x22a44cd83db0526) (w 0x1a436086cd039e 0xc1e4824b046e 0x1e744d0404780aa 0x129410e82cd01b6)) (q (w 0x11c35486af0d62 0xc1e4818300aa 0x156057813a808f 0xb3414485710691) (w 0x9409f88e5006a 0x22a44d0867d007e 0xf2411b8171094a 0x1a8c334869f043a))) (q (q (w 0xc02380310452 0x1a60df8034808f 0x30614784d50565 0x94062c2df00e5) (w 0x13c33e89a10932 0x1692027ca01043a 0x34e0c8826d007e 0x29c14a828d0189)) (q (w 0x13a062c21d0f2a 0x19f2027c9dd051a 0x3541db40e7818a 0x3ae27f82a481ab) (w 0x3be064827103c9 0xae415782df09d5 0xf6c062804f1076 0x19f410e89a1004a))))))) (q (q (q (q (q (q (w 0x19f409e80ee809f 0x19a4023804f0692 0x5d401886990d3e 0x13e018869d0006) (w 0x19f44d0802501cd 0x216c0e240c5843a 0x8fc1ca84d081cf 0x3bc073816e81df)) (q (w 0x138c26f80c50b16 0xa54146807308de 0x29c16282c304fa 0xc410e869f0cd2) (w 0x3ac1a4800302ea 0x852053c047009e 0x150428a856f06ca 0xabc34d81b9025e))) (q (q (w 0x2774356843b055a 0x924018869f0cd2 0x644277818c818b 0x1cc2c681690a9a) (w 0x10a2077c4ed07c6 0x3bc0b4845101a6 0x1502039c24900e6 0x18c097816902da)) (q (w 0x138c34d80e70372 0xa54146807308de 0x1a7c33480c50572 0xd24053821d0062) (w 0x5d4208804701d6 0x11e05f8003009e 0x19fc48c404f8ca6 0x27e4199899480e7)))) (q (q (q (w 0x143c1b989cd134a 0x19f44d08953004a 0x29e10e81710a4a 0x1a2434586530d1e) (w 0xc34886650d2a 0x41c04740bf808e 0x11c04c80be818b 0x253a04cc0470d2e)) (q (w 0x1ccc13b859b08d6 0xab412380c70b56 0xa4c25d848902f6 0x1a440278237071e) (w 0x2fc04c84110cca 0xc02386950d12 0xc0238695043a 0x11dc1aa81a0809f))) (q (q (w 0x22ec18a807f00a6 0x2643298691055a 0x14e02380030d2a 0xf8c275814d0771) (w 0x11dc26384d313f2 0x1fe10e8295050a 0x1cea069c1930f8d 0x199434880d305ae)) (q (w 0x280415f86bf051a 0x26410e865300a6 0x11c00186950d12 0x34e1328a0c80a7) (w 0x3ae37788050165 0x1e4c03a80830699 0x1e54061828901d6 0x1c6c097801b018a))))) (q (q (q (q (w 0x17ac2088695002e 0xc34882170a7e 0x13c1558053017e 0x1632027c0470ca6) (w 0xf8c27580d3065a 0x11dc03f84d313f2 0x1a440278295050a 0x264329821d0822)) (q (w 0x199434a8689017e 0x150a027c003008e 0x18c0978169141e 0x13c50082c3057e) (w 0x1a4410e865300a6 0x2fc04c84110cca 0xc02386950d12 0x107c1ab87b6808f))) (q (q (w 0xe8c49b830105fe 0x1a41ca80550572 0x15942b588e50286 0xfc164818d027e) (w 0x144d084a502e2 0x8dc24d82af055a 0x42405782d6809f 0x126c00289350eb2)) (q (w 0xccc1534053846e 0x121c23f8907071e 0x2582031c293046e 0xd042754069842e) (w 0x108203ac3db120e 0x1fe290841d0102 0x15ac2dc80750572 0xabc1568005042e)))) (q (q (q (w 0x20626d83db08aa 0x136c1ed84550045 0x9840344083800a 0x26615782ad0a2a) (w 0x26423983d30d35 0x5c40c68025009e 0x1a741a4869f1342 0xc02384ab0062)) (q (w 0x20c040404f8792 0x20615682af00c6 0x63414381670ded 0x13ac2f681d507ae) (w 0x2040e58295056e 0xf6c15580170062 0xab4157804f00c6 0xc02384ab0792))) (q (q (w 0x8fc04e826a809f 0xc402786988103 0x1a41668348809f 0x1a6c01288e501da) (w 0x1fd40c68043099a 0x26840b8880f089e 0x1a7c27d84950452 0x1402385010556)) (q (w 0x13c01881750006 0x63409f82868087 0xf2419f822902e2 0x13c28080430396) (w 0x10e0238003002e 0x1d34060805505ad 0x136c1ed8455000a 0x63409e81e4809f)))))) (q (q (q (q (q (w 0x14a02ac0c902e2 0xffc00a40538516 0x1a6c029829b07b2 0x5c27e81890e42) (w 0xc15f82890d3e 0x14e01880470086 0x23f403b82590199 0x7c15a844080ef)) (q (w 0x31406d8077080e 0x39c1eb80c903fa 0x14c1a483db0526 0x88c14485ed0caa) (w 0x5c34c869f057e 0xc402180470006 0xe40298654803f 0x10c15f82950522))) (q (q (w 0xe3a00fc01f0062 0x79c0234053846e 0x270c02a822880ef 0xafc14480770692) (w 0x7c1e480030062 0x2554153401f8086 0xaf403f4043944e 0x144c2b585b900ea)) (q (w 0x15646e83db1076 0x244203ac28f1041 0x129439780db015a 0x6241e982890306) (w 0x119203bc0470006 0x12742ca85c50892 0x1a6c44187f50856 0x1a7c1a4817100ee)))) (q (q (q (w 0x12ac10582130d3a 0xf24002801f008e 0x18a03bc0310006 0x126c060804f03da) (w 0x152027c3db106e 0x1154002820b0046 0x13c1ed883709b6 0xc02384ab003e)) (q (w 0x133c11e80428047 0x8c34c40438992 0x8e1e4803100ee 0x10bc18d890110e1) (w 0xc40558348809f 0x1561e48023008e 0xbc4021848b0075 0x109c40783d105ee))) (q (q (w 0x824255804f02e2 0x84c10580550a02 0xe2401886690d3e 0x11c00f821b03be) (w 0x8c1e482290006 0x8e1098892803f 0x1a3c02384fd00f9 0x7c34480030792)) (q (w 0x14c05182cc8077 0x1644d040438912 0x40c07585eb0436 0x8601086ef024e) (w 0x285a019c033075d 0xcc0a980210556 0x254c33286910046 0x7c001852502e2))))) (q (q (q (q (w 0x4c03380b88043 0x484030880a8027 0x4c07580b30796 0x6c064808f018a) (w 0x8409685eb07ae 0x5c01d86970086 0x5c44a98691008e 0xc34583c90d1e)) (q (w 0x15d200dc01f0d12 0x34c16785730816 0xa3415782470aca 0x86c15b8223063a) (w 0x1a22010c12d0046 0x140400f880f05e6 0xf2400180470036 0x122200dc01f0d1e))) (q (q (w 0xaec039401f8422 0x7c16640238556 0xce2c28490803f 0x161a01ac5350069) (w 0x104183403b8a62 0x23f404f80968083 0x11e1c080148087 0x10e11688fd0086)) (q (w 0x561bf83850029 0xf2a027c01707ad 0x5c02b4055802e 0x16600b820680af) (w 0x15a00bc0170099 0x125c3a3404d8806 0x15e25b84b506fa 0x7f2031c06501e9)))) (q (q (q (w 0x1ac02140678216 0x54c4d680348087 0x246402d84990e46 0x87406f89a101ba) (w 0xd611b893d000a 0x15e179837300ad 0x135a035c41302c9 0x10ca039c269059e)) (q (w 0x129a03bc4090816 0xbbc248407d87aa 0x20e117866280ff 0x131426384810625) (w 0x37410282630292 0x8dc29287050e8a 0x1afc038408f852e 0x122401488e5023e))) (q (q (w 0x1411b8525059a 0x1aa038c2930062 0x1b843e88779048a 0x274a04bc03105e6) (w 0x1e34127809980d6 0x7ea04fc03105e6 0xbcc0dd89810132 0x25c04f809d0062)) (q (w 0x21f418140ab800a 0x98a057c36b07ba 0xbcc11b808f0752 0x12442498184811f) (w 0x161c1798031054e 0xd6401940b98ad6 0x130c02582d10b82 0xc403a89ff048a))))))))) (q (q (q (q (q (q (q (w 0x16fc15f403185e6 0x12744de40338416 0xc3412285cf09d2 0xbcc01880b90ad6) (w 0x1cc416e87ee8063 0xc601887530fbe 0x763a2801d0e5d 0xe9a025c0930d3d)) (q (w 0x4ac487407587ba 0xca405682408127 0x2e61df829308de 0x5044b980490081) (w 0x5ec08481dd0052 0x32c3a2872f03d6 0x14359865b046e 0x3411483bf0d7a))) (q (q (w 0x10634e806d0526 0x38c07b837b00c9 0xb3447980ad05d2 0xa4c020865b046e) (w 0x3411483bf00da 0x12605880418d3a 0x2b612681bb049d 0x93c1268029033d)) (q (w 0xde402140b1846e 0x15cc03a806e8087 0x91c20584090ad6 0xa4c00f80b1055a) (w 0x14454802d0212 0xbc4db8049046e 0x73400e402d8736 0x15344e28745058a)))) (q (q (q (w 0xdac03b8995062e 0x22a40028373082e 0x76204840b046e 0xcc4035842b0119) (w 0x74080830305b6 0x7617980050816 0x14f41cb80e90201 0x22a400e86cf105e)) (q (w 0x144db802d00da 0x7601782370736 0x26dc020808f00e1 0x188c13f402d805e) (w 0xec4158803700ca 0xa2405e811d0e02 0x6ec1344037877e 0x1263a28237049e))) (q (q (w 0x342035c11f11c9 0x4d403586e506c2 0x1d1401480490116 0x14941798037049e) (w 0x144db802d0196 0x10401782370736 0x7600e8089077e 0xd8c423805f0611)) (q (w 0x1344269871305e2 0x1c050842b113e 0x15a405180a50a46 0x122401482371152) (w 0x1400f82ad059a 0x7e02186a2800f 0x4b420c85ed0dca 0x12240038205012a))))) (q (q (q (q (w 0x1a7434f82370736 0x103c2104007803a 0xdcc00c80091186 0x13dc2d586a308da) (w 0xa2422f853510d6 0x2611b88a90d3e 0x14f44e7801f0bd9 0x13442c9808700f2)) (q (w 0x294050856b0856 0xe6c10880a3055a 0x1d1401488a90d3e 0x1a940048237049e) (w 0x1e00e869d000e 0x17b402184bd0d45 0x1d140e682c5025a 0x1e00e80070522))) (q (q (w 0x2c34d80e501c5 0x2ec35180650172 0x261df83f70562 0xefc352815f0ffd) (w 0x32c004400b8d32 0x7400386990016 0xea43df8076800f 0x2617980050dc2)) (q (w 0x20fc056823902f1 0x1f7c44f81f50012 0xe6c21580111292 0xec05a40098526) (w 0x274000803f0ba2 0x2b404c80928003 0x2bc04f80010156 0x2400282f3012e)))) (q (q (q (w 0xbc4db82930736 0x242000c0070cb6 0xbcc1df83e507ee 0x1c32d80010112) (w 0x1952000c0070106 0x60018001000e 0x31c2ee87b30e45 0xbcc4a982ad100e)) (q (w 0x1b40b9899b1152 0x8dc352873f0096 0xe1cd80830002 0xc017804d0d45) (w 0x1a9401a806c8007 0x1e1cd80010096 0x17140b8830d0339 0xab428a8081079a))) (q (q (w 0x1d1405b813f0146 0x13dc144872f0ec2 0x24644fc849f08da 0x874003840306e6) (w 0x20c1cd804b0006 0x83c04440038002 0x174a001c003000f 0x28c04d80cd0656)) (q (w 0x17b434d813d0a8e 0xb3415b87610e8a 0x214c1cd80cb0526 0xc2a004c00100a6) (w 0x61c33a832f0666 0x102c284807500e6 0xab405881bb0ad6 0xa4c1668763055e)))))) (q (q (q (q (q (w 0x1cfc0298005061e 0xe6c0048001046e 0xc00088530306 0xbcc01980308013) (w 0x4002813f0cb6 0x2e00182930caa 0xac42d89870265 0xf741ea85a10e46)) (q (w 0x7ec12984cf0476 0x2c1d589e5049a 0x1400182930736 0x2005c0010caa) (w 0x1414011401183a6 0x2c25584bb0f2a 0x2432a82930022 0x214c26d839b0822))) (q (q (w 0x6c00380030002 0x41e980388003 0x413886d28007 0x1a8c1b989f908da) (w 0x57c1544007805e 0x3c00180070112 0xe0008039005e 0x1e00080d70089)) (q (w 0x5a004c001001d 0x23f4023400b8002 0x1e3c066800f80b2 0xde402780130e5a) (w 0x4600080d70bda 0x38414a819300d1 0x88c15b855b0436 0xc34f842f0022)))) (q (q (q (w 0xac434c40118002 0x1a44f340118022 0x2144d0802505be 0x410e81710cfa) (w 0xdcc10a89f90d3a 0x1a8c001869f085e 0x44c09440178022 0x133411e823f050a)) (q (w 0x268401280a90992 0x1a8c10e869f0cfa 0x5600a80d08033 0x1a641df80190d39) (w 0xc06b8011002e 0x18400740118002 0x4c071878f0166 0x41bc80d7009e))) (q (q (w 0x15bc13e80ae801f 0xabc24e85c50b9e 0x1f642058409046a 0x5c44e682f30592) (w 0x3c2f94013800a 0x5e00286bd0042 0x12ac00180110026 0x1405380128033)) (q (w 0x13ec06a8054803b 0x1b0410e8919092a 0x91c033401f8002 0x1fa42c6857300b6) (w 0x7a010c005130e 0x136c28280d7003a 0x4400c829d0822 0x660008003000e))))) (q (q (q (q (w 0x36c0f081a701ed 0x7617981ad00f6 0x1b040dc80150be5 0xefc17284db003a) (w 0xac400183e701ae 0x1c0088019001a 0x131407e40078002 0x27344d2880702ca)) (q (w 0x361b9800505e6 0x68423a858500fd 0x8541ad89f9048e 0x9c1b34011855a) (w 0xbcc18489a5015e 0x196c1b981b700fa 0xa24005865d0cc2 0x1c7410782570112))) (q (q (w 0xc1cd842f01ae 0x24002800102ba 0x2e00386548013 0x27e423a80570cb5) (w 0x19841b9807d043a 0x1c32e80030736 0x1794179817c8007 0x224001800f0cb6)) (q (w 0x1c002800b0012 0x41184003841e 0xe001801a800f 0x35a004c00102a9) (w 0x406c400b8002 0x6600082a0802b 0xe200ec00103c5 0x4064401f8002)))) (q (q (q (w 0x24000815a8047 0x33c3894001802a 0x18a004c3d500ea 0x38a00ac0230f1e) (w 0x6c00380150002 0x1441b880088003 0x14f4096831d06a6 0x3c2f6817d05b6)) (q (w 0x195434f804d003e 0x7a003c001000a 0x40178089002e 0x1c017801f0026) (w 0x13d2004c0010112 0x88c4f58191051a 0x179402e821b056e 0x2432e8659001e))) (q (q (w 0x224003802f003e 0x62003c0030002 0x1c00d40098006 0x80400986c0800f) (w 0x400386af0d46 0x6a003c0070cc2 0x1b02003c0070562 0x435c86a313aa)) (q (w 0x1e00386610006 0x72007c0030d35 0x4e00f80030806 0xdcc10e888b001d) (w 0xd9a00ac0010112 0x27740c984e3021a 0x3423a80110042 0x85444584b70cb2))))))) (q (q (w 0xdcc10e83510ff2 0x540018001000e 0x1c0448013000a 0xf404140018036) (w 0x22002c01f0006 0xefc194828907ee 0x1400780098016 0x2e00380010036)) (q (w 0xb4c35983611349 0xefc1fb83e50846 0x2c000801b0006 0xc00480048007) (w 0xe6c00d8001000e 0x36 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h58 h59 h64 h76 h78 h79 h100 h111 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2745219 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),(R u78 Z2373 78),Z3989⟩,⟨(R u79 Z334 79),(R u85 Z1475 85),Z2778,Z4095⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1831 36),(R u127 Z3298 127),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R Z988 u91 91) u115 115),Z2047,Z3632,(R (R Z988 u91 91) u115 115)⟩⟩,⟨⟨Z35,(R u32 Z1202 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4020⟩,⟨(R u1 Z415 1),(R u78 Z1543 78),(R u127 Z2840 127),(R Z4128 u107 107)⟩,⟨(R u79 Z764 79),(R u101 Z1895 101),Z3355,(R u79 Z764 79)⟩,⟨Z1028,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3747,Z1028⟩⟩,⟨⟨(R u1 Z91 1),Z1256,(R (R Z2589 u113 113) u122 122),Z4041⟩,⟨(R u78 Z491 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2909,(R Z4150 u115 115)⟩,⟨Z896,(R u101 Z1936 101),Z3470,Z896⟩,⟨(R u85 Z1064 85),(R (R (R Z2270 u100 100) u107 107) u124 124),Z3816,(R u85 Z1064 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1353,(R u37 (R u21 Z2710 21) 37),(R Z4061 u91 91)⟩,⟨(R (R Z533 u12 12) u15 15),Z1732,Z3168,(R (R Z533 u12 12) u15 15)⟩,⟨Z927,Z2011,Z3517,Z927⟩,⟨(R u85 Z1109 85),(R Z2351 u14 14),Z3900,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1182,Z2383,(R Z3997 u107 107)⟩,⟨(R u79 Z346 79),Z1500,Z2793,(R Z4114 u107 107)⟩,⟨(R u78 Z702 78),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3318,(R u78 Z702 78)⟩,⟨Z995,Z2057,Z3661,Z995⟩⟩,⟨⟨(R u1 Z43 1),Z1218,(R (R Z2486 u80 80) u111 111),Z4025⟩,⟨(R u65 Z437 65),(R Z1548 u96 96),(R Z2855 u115 115),(R Z4134 u115 115)⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z1905,Z3413,(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1036,(R (R Z2164 u105 105) u122 122),Z3754,Z1036⟩⟩,⟨⟨(R u1 Z104 1),Z1296,Z2610,Z4045⟩,⟨(R u78 (R u76 Z497 76) 78),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z4158⟩,⟨Z900,Z1957,Z3488,Z900⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2284 37),Z3822,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 (R u85 Z2736 85) 101),(R Z4083 u107 107)⟩,⟨(R u76 Z599 76),Z1758,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u76 Z599 76)⟩,⟨Z941,Z2020,Z3524,Z941⟩,⟨Z1129,Z2358,Z3905,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1191 32),Z2435,(R Z4003 u115 115)⟩,⟨(R Z400 u80 80),(R u32 Z1511 32),Z2802,Z4118⟩,⟨(R u78 Z716 78),(R u37 Z1878 37),Z3322,(R u78 Z716 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2067 57),Z3668,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z62 65),Z1227,Z2547,Z4029⟩,⟨Z479,(R (R Z1579 u15 15) u63 63),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4139⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),Z3420,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1040,(R Z2169 u122 122),Z3765,Z1040⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4052 u91 91)⟩,⟨(R u76 Z501 76),(R u101 (R u65 Z1692 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u76 Z501 76)⟩,⟨Z906,(R u37 Z1961 37),Z3495,Z906⟩,⟨(R u21 Z1080 21),Z2329,Z3854,(R u21 Z1080 21)⟩⟩,⟨⟨Z285,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2765,Z4087⟩,⟨(R u76 Z607 76),(R u36 Z1771 36),(R (R Z3205 u122 122) u125 125),(R u76 Z607 76)⟩,⟨Z945,Z2026,Z3559,Z945⟩,⟨(R u21 Z1140 21),(R u78 Z2365 78),Z3910,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1197 32),Z2450,Z4010⟩,⟨(R Z405 u80 80),(R Z1525 u14 14),Z2813,(R Z4124 u107 107)⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1890 101),Z3327,(R (R u78 Z720 78) u80 80)⟩,⟨Z1018,(R u57 Z2080 57),Z3742,Z1018⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4036⟩,⟨(R Z483 u12 12),(R u32 Z1609 32),Z2888,Z4144⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1931 u166 166),Z3441,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1050 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3810,(R u21 Z1050 21)⟩⟩,⟨⟨Z153,(R (R Z1338 u89 89) u122 122),(R (R (R Z2694 u100 100) u115 115) u124 124),(R Z4057 u91 91)⟩,⟨Z505,(R u36 Z1726 36),(R Z3129 u63 63),Z505⟩,⟨Z922,(R u101 Z1985 101),Z3501,Z922⟩,⟨(R u85 Z1103 85),Z2340,Z3870,(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u21 Z1458 21),Z2770,Z4091⟩,⟨(R (R u76 Z614 76) u80 80),Z1782,(R Z3210 u122 122),(R (R u76 Z614 76) u80 80)⟩,⟨Z957,Z2031,Z3610,Z957⟩,⟨(R u21 Z1144 21),Z2369,Z3916,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1169 85),(R u78 Z2374 78),Z3991⟩,⟨(R u79 Z335 79),(R u85 Z1481 85),Z2790,Z4096⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3304,(R u79 (R u78 Z645 78) 79)⟩,⟨Z989,Z2051,Z3635,Z989⟩⟩,⟨⟨(R u1 Z37 1),Z1205,(R (R Z2483 u80 80) u111 111),Z4021⟩,⟨(R u1 Z417 1),Z1544,(R u127 Z2841 127),(R Z4129 u107 107)⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1896 101),Z3357,(R (R u79 Z771 79) u80 80)⟩,⟨Z1031,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3749,Z1031⟩⟩,⟨⟨(R u1 Z92 1),Z1288,(R (R Z2591 u113 113) u122 122),Z4042⟩,⟨(R u78 Z492 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2911,(R Z4152 u115 115)⟩,⟨Z897,(R u101 Z1937 101),Z3471,Z897⟩,⟨(R u85 Z1066 85),Z2276,Z3817,(R u85 Z1066 85)⟩⟩,⟨⟨Z173,Z1355,(R u37 (R u21 Z2716 21) 37),(R Z4063 u91 91)⟩,⟨(R (R Z534 u12 12) u15 15),Z1737,Z3178,(R (R Z534 u12 12) u15 15)⟩,⟨Z929,(R u36 Z2016 36),Z3519,Z929⟩,⟨(R u85 Z1110 85),(R Z2353 u14 14),Z3901,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u32 Z1187 32),Z2387,(R Z3998 u107 107)⟩,⟨(R Z349 u69 69),(R u32 Z1501 32),Z2794,Z4115⟩,⟨(R u78 Z705 78),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3319,(R u78 Z705 78)⟩,⟨Z1001,(R Z2058 u100 100),Z3663,Z1001⟩⟩,⟨⟨(R u1 Z44 1),Z1220,(R u57 Z2490 57),Z4026⟩,⟨(R (R Z455 u89 89) u105 105),Z1553,Z2859,Z4135⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u37 Z1906 37),Z3415,(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1037,(R (R Z2166 u105 105) u122 122),Z3755,Z1037⟩⟩,⟨⟨(R u65 Z115 65),Z1305,Z2613,Z4046⟩,⟨(R u78 (R u76 Z498 76) 78),(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),Z4159⟩,⟨Z901,Z1958,Z3489,Z901⟩,⟨Z1076,(R u37 Z2287 37),Z3823,Z1076⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 (R u85 Z2742 85) 101),(R Z4084 u107 107)⟩,⟨(R u76 Z600 76),(R Z1760 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u76 Z600 76)⟩,⟨Z942,(R u36 Z2022 36),Z3525,Z942⟩,⟨(R u21 Z1130 21),(R u78 Z2359 78),Z3907,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1193 32),Z2437,(R Z4004 u115 115)⟩,⟨(R Z401 u80 80),(R u32 Z1513 32),Z2803,Z4119⟩,⟨(R u78 Z717 78),(R u37 Z1879 37),Z3323,(R u78 Z717 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 Z2070 57),Z3670,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1230 u96 96),Z2548,Z4030⟩,⟨(R (R Z480 u12 12) u14 14),(R u127 (R u79 Z1595 79) 127),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4141 u115 115)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),Z3424,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1041,Z2181,Z3769,Z1041⟩⟩,⟨⟨Z139,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4054 u91 91)⟩,⟨(R u78 Z502 78),Z1712,(R u57 Z3111 57),(R u78 Z502 78)⟩,⟨Z908,(R u37 Z1969 37),Z3496,Z908⟩,⟨(R u21 Z1081 21),Z2330,Z3865,(R u21 Z1081 21)⟩⟩,⟨⟨Z286,(R u21 Z1449 21),Z2766,Z4088⟩,⟨(R u76 Z611 76),(R u36 Z1773 36),(R (R Z3206 u122 122) u125 125),(R u76 Z611 76)⟩,⟨Z946,(R u36 Z2028 36),Z3560,Z946⟩,⟨(R u21 Z1141 21),Z2366,(R Z3911 u115 115),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1199 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4014⟩,⟨Z406,(R u78 Z1532 78),(R Z2827 u63 63),(R Z4125 u107 107)⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1891 101),Z3328,(R (R u78 Z721 78) u80 80)⟩,⟨Z1020,Z2117,Z3743,Z1020⟩⟩,⟨⟨Z87,(R u57 Z1245 57),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4037⟩,⟨(R u78 (R u76 Z486 76) 78),(R u32 Z1614 32),Z2903,Z4146⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),Z3443,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3811,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1339 u89 89) u122 122),(R (R (R Z2697 u100 100) u115 115) u124 124),(R (R Z4058 u91 91) u115 115)⟩,⟨Z512,(R u36 Z1727 36),Z3158,Z512⟩,⟨Z923,(R u101 Z1987 101),Z3503,Z923⟩,⟨(R u85 Z1104 85),Z2341,Z3871,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u21 Z1461 21),Z2771,Z4092⟩,⟨(R (R u76 Z616 76) u80 80),Z1785,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R u76 Z616 76) u80 80)⟩,⟨Z959,Z2035,Z3611,Z959⟩,⟨(R Z1154 u151 151),(R u78 Z2370 78),Z3982,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1171 85),(R u78 Z2375 78),Z3992⟩,⟨(R u79 Z343 79),(R u85 Z1487 85),Z2791,Z4099⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z3316 u96 96) u124 124),(R u79 (R u78 Z647 78) 79)⟩,⟨Z990,Z2052,Z3639,Z990⟩⟩,⟨⟨(R u1 Z38 1),Z1214,(R (R Z2484 u80 80) u111 111),Z4023⟩,⟨(R u1 Z420 1),(R u78 Z1545 78),Z2842,(R Z4131 u107 107)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u101 Z1898 101),Z3372,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1033,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3752,Z1033⟩⟩,⟨⟨(R u1 Z102 1),Z1293,(R (R Z2592 u113 113) u122 122),(R Z4043 u115 115)⟩,⟨Z495,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u57 Z2923 57),Z4154⟩,⟨Z898,(R u101 Z1938 101),Z3473,Z898⟩,⟨(R u85 Z1068 85),(R u37 Z2278 37),Z3820,(R u85 Z1068 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1358,(R u37 (R u21 Z2719 21) 37),Z4081⟩,⟨(R u79 (R u76 Z539 76) 79),Z1755,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 (R u76 Z539 76) 79)⟩,⟨Z930,(R u36 Z2017 36),Z3521,Z930⟩,⟨(R u85 Z1111 85),(R Z2354 u14 14),(R Z3902 u91 91),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1189,(R (R Z2406 u15 15) u63 63),Z4000⟩,⟨Z353,(R u32 Z1504 32),Z2796,Z4116⟩,⟨(R u78 Z706 78),(R u37 Z1873 37),Z3320,(R u78 Z706 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2059 u100 100),Z3665,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),Z1221,Z2511,(R Z4027 u115 115)⟩,⟨Z459,(R u32 Z1554 32),Z2862,Z4136⟩,⟨(R u32 Z797 32),(R u37 Z1907 37),Z3417,(R u32 Z797 32)⟩,⟨Z1038,(R (R Z2167 u105 105) u122 122),Z3756,Z1038⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4048⟩,⟨(R u76 Z499 76),(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57),Z4163⟩,⟨Z903,(R u37 Z1959 37),Z3491,Z903⟩,⟨(R u21 Z1077 21),(R u37 Z2290 37),Z3824,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2753,Z4085⟩,⟨(R u76 Z601 76),(R Z1761 u100 100),Z3200,(R u76 Z601 76)⟩,⟨Z943,(R u36 Z2023 36),Z3546,Z943⟩,⟨(R u21 Z1131 21),Z2361,(R Z3908 u107 107),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1195,Z2439,Z4007⟩,⟨(R Z403 u80 80),(R u32 Z1515 32),Z2806,Z4120⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1882 37),Z3325,(R (R u78 Z718 78) u80 80)⟩,⟨Z1016,(R u57 Z2074 57),Z3689,Z1016⟩⟩,⟨⟨(R u65 Z67 65),(R Z1232 u96 96),Z2560,Z4032⟩,⟨(R (R Z481 u12 12) u14 14),(R u127 (R u79 Z1599 79) 127),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4142⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),Z3427,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1044 21),Z2188,Z3773,(R u21 Z1044 21)⟩⟩,⟨⟨Z141,Z1325,(R (R Z2620 u59 59) u179 179),(R (R Z4055 u91 91) u107 107)⟩,⟨(R u78 Z503 78),(R u36 Z1723 36),(R u57 Z3112 57),(R u78 Z503 78)⟩,⟨Z920,(R u37 Z1970 37),Z3498,Z920⟩,⟨(R u21 Z1083 21),Z2332,Z3866,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1452 21),Z2767,(R Z4089 u115 115)⟩,⟨(R (R u76 Z612 76) u80 80),(R u36 Z1774 36),(R (R Z3207 u122 122) u125 125),(R (R u76 Z612 76) u80 80)⟩,⟨Z954,(R u36 Z2029 36),Z3604,Z954⟩,⟨(R u21 Z1142 21),Z2367,Z3913,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1200 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4017⟩,⟨(R u1 Z408 1),Z1533,(R Z2830 u63 63),(R (R Z4126 u107 107) u115 115)⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1892 101),Z3351,(R (R u78 Z723 78) u80 80)⟩,⟨Z1026,Z2135,Z3745,Z1026⟩⟩,⟨⟨Z88,(R u57 Z1248 57),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4039⟩,⟨(R u76 Z488 76),(R u32 Z1620 32),Z2907,(R Z4148 u115 115)⟩,⟨Z883,(R u101 Z1933 101),Z3449,Z883⟩,⟨(R u85 Z1060 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3813,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1340 u122 122),(R (R (R Z2698 u100 100) u115 115) u124 124),(R Z4059 u91 91)⟩,⟨Z528,(R u36 Z1728 36),Z3166,Z528⟩,⟨Z924,(R u101 Z1988 101),Z3505,Z924⟩,⟨(R u85 Z1105 85),Z2343,Z3872,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1462 21),Z2776,Z4093⟩,⟨(R (R u76 Z617 76) u80 80),(R u36 Z1819 36),(R u127 Z3292 127),(R (R u76 Z617 76) u80 80)⟩,⟨Z962,Z2045,Z3612,Z962⟩,⟨(R u85 Z1157 85),(R u78 Z2371 78),Z3984,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1180,Z2376,Z3996⟩,⟨(R u79 Z344 79),(R (R Z1496 u89 89) u125 125),Z2792,Z4100⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3317,(R u79 (R u78 Z648 78) 79)⟩,⟨Z992,Z2053,Z3641,Z992⟩⟩,⟨⟨(R u1 Z39 1),Z1215,(R (R Z2485 u80 80) u111 111),(R Z4024 u107 107)⟩,⟨(R Z429 u137 137),(R u78 Z1546 78),(R u127 Z2852 127),Z4133⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R u101 (R Z1904 u69 69) 101),Z3412,(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨Z1034,Z2154,Z3753,Z1034⟩⟩,⟨⟨(R u1 Z103 1),Z1294,(R Z2593 u122 122),Z4044⟩,⟨(R u78 (R u76 Z496 76) 78),Z1659,(R u57 Z2924 57),Z4155⟩,⟨Z899,(R u101 Z1941 101),Z3475,Z899⟩,⟨(R u85 Z1073 85),(R u37 Z2281 37),Z3821,(R u85 Z1073 85)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 (R u21 Z2720 21) 37),Z4082⟩,⟨(R u79 (R u76 Z543 76) 79),Z1756,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 (R u76 Z543 76) 79)⟩,⟨Z936,Z2019,Z3522,Z936⟩,⟨(R u85 Z1112 85),Z2356,Z3904,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1190 32),(R (R Z2408 u15 15) u63 63),Z4002⟩,⟨Z386,Z1507,Z2797,(R Z4117 u115 115)⟩,⟨(R u78 Z707 78),(R u37 Z1875 37),Z3321,(R u78 Z707 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2060 u100 100),Z3666,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z61 u130 130),Z1224,Z2541,Z4028⟩,⟨Z469,(R u32 Z1558 32),Z2869,Z4137⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u37 Z1908 37),Z3418,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨Z1039,(R (R Z2168 u105 105) u122 122),Z3757,Z1039⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4051 u91 91)⟩,⟨(R u76 Z500 76),(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57),(R u76 Z500 76)⟩,⟨Z904,(R u37 Z1960 37),Z3493,Z904⟩,⟨(R u21 Z1078 21),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3825,(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u76 Z1434 76),Z2764,Z4086⟩,⟨(R u76 Z605 76),(R u36 Z1770 36),Z3204,(R u76 Z605 76)⟩,⟨Z944,Z2025,Z3557,Z944⟩,⟨(R u21 Z1133 21),(R u78 Z2362 78),Z3909,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1196 32),Z2444,Z4008⟩,⟨(R Z404 u80 80),Z1518,Z2812,Z4122⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 (R Z1888 u5 5) 37),Z3326,(R (R u78 Z719 78) u80 80)⟩,⟨Z1017,(R u57 Z2076 57),Z3694,Z1017⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1239 57),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4034 u91 91)⟩,⟨(R (R Z482 u12 12) u14 14),(R u32 Z1608 32),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4143⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1915 37),Z3428,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1046 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3774,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1337 u89 89) u122 122),Z2686,(R Z4056 u91 91)⟩,⟨(R u78 Z504 78),(R u36 Z1724 36),(R u57 Z3124 57),(R u78 Z504 78)⟩,⟨Z921,(R u37 Z1972 37),Z3500,Z921⟩,⟨(R u21 Z1085 21),Z2335,Z3868,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1456 21),Z2768,(R Z4090 u115 115)⟩,⟨(R (R u76 Z613 76) u80 80),(R u36 Z1775 36),(R (R Z3209 u122 122) u125 125),(R (R u76 Z613 76) u80 80)⟩,⟨Z956,(R u36 Z2030 36),Z3608,Z956⟩,⟨(R u21 Z1143 21),(R u78 Z2368 78),Z3914,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1201,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4018 u91 91)⟩,⟨(R u1 Z414 1),(R u78 Z1536 78),(R Z2832 u63 63),(R Z4127 u107 107)⟩,⟨(R u79 Z761 79),(R u101 Z1894 101),Z3352,(R u79 Z761 79)⟩,⟨Z1027,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3746,Z1027⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),(R (R Z2588 u113 113) u122 122),(R Z4040 u107 107)⟩,⟨(R u76 Z489 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2908,(R Z4149 u115 115)⟩,⟨Z894,(R u101 Z1934 101),Z3469,Z894⟩,⟨(R u85 Z1061 85),(R u76 Z2262 76),Z3814,(R u85 Z1061 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1352,Z2700,(R Z4060 u91 91)⟩,⟨Z532,Z1729,Z3167,Z532⟩,⟨Z926,(R u101 Z2000 101),Z3506,Z926⟩,⟨(R u85 Z1107 85),Z2346,Z3899,(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1470 u157 157),Z2777,Z4094⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1822 36),(R u127 Z3293 127),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z968,Z2046,Z3613,Z968⟩,⟨(R u85 Z1158 85),Z2372,(R Z3986 u91 91),(R u85 Z1158 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
