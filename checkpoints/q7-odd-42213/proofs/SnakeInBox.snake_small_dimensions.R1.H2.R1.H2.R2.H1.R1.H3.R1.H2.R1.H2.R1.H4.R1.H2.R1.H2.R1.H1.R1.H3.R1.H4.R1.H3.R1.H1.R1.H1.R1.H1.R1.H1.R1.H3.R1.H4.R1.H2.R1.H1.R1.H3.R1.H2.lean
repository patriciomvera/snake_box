import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 14362173526) (lf 548869) (lf 548869)) (lf 6715398561535624495238) (lf 15906480325) (lf 3252619)) (node (lf 9887797121271134814221) (lf 3288719377) (lf 1024091) (lf 3195211)) (node (lf 47832446984211) (lf 101717107875993) (lf 130857387475110) (lf 3539325)) (node (lf 855771900466610318) (lf 4228358177) (lf 2056419) (lf 15301640227))) (node (node (node (lf 1409359877) (lf 16643981419) (lf 1409359877) (lf 1409359877)) (lf 828759099802157192) (lf 14966972559) (lf 3490073)) (node (lf 26940249612297) (lf 3557187603) (lf 17114587351) (lf 3539287)) (node (lf 14429905047) (lf 16845873339) (lf 1007723) (lf 125353990062096)) (node (lf 1319057) (lf 1613893) (lf 8523849851) (lf 13087604776))) (node (node (lf 1105927) (lf 7315234853) (lf 14430134419) (lf 3260715)) (node (lf 12013756563) (lf 11363464594523139899412) (lf 140752388227232) (lf 3359079)) (node (lf 7969714099905612644488) (lf 8389107741) (lf 139104127590573) (lf 126454038577176)) (node (lf 29140078338053) (lf 127007486173319) (lf 140754468946156) (lf 15772057652))) (node (node (lf 1122313) (lf 7449485359) (lf 999917878962176150) (lf 3522871)) (node (lf 83417800140907063963435012) (lf 1396149973036711958) (lf 129757741858980) (lf 3539315)) (node (lf 103914386137229) (lf 1564735) (lf 17248936173) (lf 10469859356)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1153061708313116862) (lf 15301640259)))) (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 5436465223) (lf 3416479)) (node (lf 112710479126669) (lf 11215841098488869093392) (lf 1024029) (lf 3178833)) (node (lf 118207768879251) (lf 136901614280873) (lf 6913040425) (lf 3441023)) (node (lf 999903581619536014) (lf 1441185969645944864) (lf 1859763) (lf 1925155))) (node (node (node (lf 4630683653) (lf 17046683755) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 5436448785) (lf 3326241)) (node (lf 7674638256168252850312) (lf 12282405043) (lf 2089183) (lf 3342685)) (node (lf 18143619768341) (lf 16845856923) (lf 2056427) (lf 138548129792016)) (node (lf 303139) (lf 6778560517) (lf 114248139091603012690067514) (lf 11275165736))) (node (node (lf 2617434119) (lf 11879686285) (lf 565269) (lf 3211569)) (node (lf 15944596496403) (lf 101716973625493) (lf 6913040483) (lf 3228009)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 69826438291503) (lf 138548666662936)) (node (lf 88255274414894044227608610) (lf 1035941177349128326) (lf 140754468831420) (lf 12214362166))) (node (node (lf 22541666164741) (lf 11879702695) (lf 16711885015) (lf 3350935)) (node (lf 86321931657349) (lf 105015777091751) (lf 1892455) (lf 3424633)) (node (lf 846764701413228684) (lf 8523341879) (lf 17248936113) (lf 139648446742556)) (node (lf 56628540203047) (lf 1925325) (lf 17249067261) (lf 876611)))) (node (node (node (node (lf 1597573) (lf 136354743648356) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 7449862223) (lf 3547567)) (node (lf 918828891648401540) (lf 97318390276241) (lf 69825364451415) (lf 3473749)) (node (lf 100615582834823) (lf 1116994424628740264) (lf 991333) (lf 85771570872336)) (node (lf 2214830097) (lf 565315) (lf 3080313) (lf 16644333688))) (node (node (node (lf 10000343173) (lf 139654889193596) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 14027448465) (lf 3162407)) (node (lf 3422740499) (lf 12282388627) (lf 17114587351) (lf 3318163)) (node (lf 1261025489527685128) (lf 4094124061) (lf 13429788191944845393964) (lf 10939990040)) (node (lf 1351843) (lf 1630279) (lf 17114816731) (lf 139649252048936))) (node (node (lf 11208302727) (lf 15906218149) (lf 1540282755446358086) (lf 3391797)) (node (lf 29139004497941) (lf 828761849185206420) (lf 1876069) (lf 3342701)) (node (lf 14698127515) (lf 139100905971885) (lf 16040911023) (lf 92369446043676)) (node (lf 125905692598437) (lf 565257) (lf 1720444884832075838) (lf 126456051843126))) (node (node (lf 2751668233) (lf 12819226791) (lf 136354006220952) (lf 3506497)) (node (lf 702645114753925252) (lf 855785096552530086) (lf 6912794663) (lf 3187075)) (node (lf 14966595739) (lf 12819325111) (lf 130857723101360) (lf 12080930868)) (node (lf 96218610196615) (lf 1794243) (lf 17249050873) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 15772467302) (lf 1335443) (lf 1335443)) (lf 828759099802173604) (lf 14966972615) (lf 3375385)) (node (lf 13892722831) (lf 797232803100295312) (lf 14967070935) (lf 3408215)) (node (lf 14429642899) (lf 8254890043) (lf 1621361843396968488) (lf 100065222246416)) (node (lf 10805813393) (lf 1614019) (lf 140754200232120) (lf 17046986878))) (node (node (lf 13221601413) (lf 3288703013) (lf 1712273) (lf 3408169)) (node (lf 14161191059) (lf 33538661720085) (lf 14564335777) (lf 3309923)) (node (lf 119307280490633) (lf 4094074909) (lf 16980484301) (lf 10201096216)) (node (lf 1351717) (lf 5839052807) (lf 2072701) (lf 117659824472116))) (node (node (lf 11208417415) (lf 8707709976289488437388) (lf 122610110881991) (lf 3359031)) (node (lf 3556974613) (lf 34638307680295) (lf 7315693605) (lf 3482023)) (node (lf 1286173) (lf 1135011022429913260) (lf 140203773452495) (lf 13087506460)) (node (lf 99517413499013) (lf 647235) (lf 141304358887615) (lf 138550679928886))) (node (node (lf 84122371432581) (lf 16040583343) (lf 14967070875) (lf 3408201)) (node (lf 47830433718291) (lf 855784546461073558) (lf 131407143297191) (lf 3391869)) (node (lf 14966546575) (lf 140200551833775) (lf 1007667) (lf 1597475)) (node (lf 127004935774343) (lf 7315497029) (lf 3162371) (lf 17046683715))))) (node (node (node (node (node (lf 155655) (lf 15772336214) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 13758931085) (lf 3293443)) (node (lf 86321394720901) (lf 3288703017) (lf 745501) (lf 3244363)) (node (lf 47832446984199) (lf 136901614297257) (lf 1071983720075411622) (lf 3359103)) (node (lf 999887088542466190) (lf 1441185969645944864) (lf 2056403) (lf 15302156388))) (node (node (node (lf 2483101701) (lf 16644923512) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 16040714383) (lf 3522841)) (node (lf 114908697043081) (lf 3959873587) (lf 1827031) (lf 3178845)) (node (lf 118209782145159) (lf 12819325083) (lf 1941739) (lf 126453501706256)) (node (lf 10805813401) (lf 630853) (lf 8389615675) (lf 117659019165736))) (node (node (lf 1543577607) (lf 7315365933) (lf 14698569875) (lf 3309867)) (node (lf 14161240211) (lf 1387141674136010772) (lf 1153043564894748832) (lf 3424615)) (node (lf 7969822190145161576596) (lf 68723570810925) (lf 9298226494919463764140) (lf 10201423896)) (node (lf 55528894341157) (lf 127008023044231) (lf 1153060609606910140) (lf 136351522422836))) (node (node (lf 22541666164743) (lf 4228243495) (lf 972895731106496662) (lf 3391803)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 125909249589412) (lf 3252619)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 16040960209) (lf 15771861020)) (node (lf 8412490009117514285188) (lf 1695949) (lf 1148555359906676926) (lf 15302418532)))) (node (node (node (node (lf 1106053) (lf 126459138850916) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 6376005711) (lf 3449251)) (node (lf 112711552868493) (lf 97318524493969) (lf 8389238813) (lf 3260753)) (node (lf 10268893319) (lf 136901614280857) (lf 991335) (lf 3506559)) (node (lf 999903581216882830) (lf 175926021586976) (lf 1728691) (lf 1335403))) (node (node (node (lf 4630814725) (lf 17047576702) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 1513254010252525584) (lf 3178789)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 14967070935) (lf 3162463)) (node (lf 18143619751945) (lf 9224227824150620029082) (lf 1941613) (lf 139647641436176)) (node (lf 319523) (lf 125907840311429) (lf 17114833147) (lf 15771959336))) (node (node (lf 4765048839) (lf 15906250925) (lf 186922480205844) (lf 3309873)) (node (lf 1677893651) (lf 103915996881045) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 1270064574820999186) (lf 139100906021045) (lf 13503516619794991923246) (lf 139648178307096)) (node (lf 88255274378863047984037892) (lf 581701) (lf 2089087) (lf 13087719478))) (node (node (lf 1677795333) (lf 12819243183) (lf 14564384921) (lf 3375425)) (node (lf 99516339658901) (lf 105015777091735) (lf 6913024039) (lf 3449251)) (node (lf 846763051944411276) (lf 8523341871) (lf 17248919761) (lf 11274616867)) (node (lf 56628540137479) (lf 1695939) (lf 17249067257) (lf 1925187)))) (node (node (node (node (lf 1204359) (lf 138553766936676) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 14027448519) (lf 3383707)) (node (lf 918828892453707908) (lf 11879686313) (lf 69825364418639) (lf 3490133)) (node (lf 118207768879239) (lf 1116994424628641944) (lf 8120999977) (lf 10939924496)) (node (lf 2214797329) (lf 581699) (lf 141303956054201) (lf 16912449571))) (node (node (lf 11074084997) (lf 1925295) (lf 1712333) (lf 3211559)) (node (lf 10134659219) (lf 6863008549520194945170) (lf 14967054545) (lf 3514795)) (node (lf 1261025489527668744) (lf 8389107771) (lf 16980484325) (lf 92369177608216)) (node (lf 1368227) (lf 5839118407) (lf 17114816699) (lf 100067638165556))) (node (node (lf 13355786375) (lf 12684992653) (lf 1540282755446358038) (lf 3424565)) (node (lf 1946361877) (lf 846776247694688404) (lf 7315693667) (lf 3211631)) (node (lf 120407060603027) (lf 139100905971869) (lf 17114718415) (lf 98966515908636)) (node (lf 99517145063557) (lf 1477224662940811272) (lf 1720444884831944766) (lf 12214689846))) (node (node (lf 84122371432583) (lf 11745419407) (lf 1794139) (lf 3522881)) (node (lf 810731505810817156) (lf 855785096552530070) (lf 61029808136231) (lf 3219847)) (node (lf 12819112087) (lf 140200551866551) (lf 140753461969072) (lf 12214255651)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 17249050873) (lf 16644595832)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 16040714439) (lf 3408153)) (node (lf 13892706439) (lf 1466419) (lf 17114587355) (lf 3424599)) (node (lf 118209782145171) (lf 94905178124558541550665754) (lf 893035) (lf 9664225296)) (node (lf 1319069) (lf 1630403) (lf 16711876792) (lf 98967321215016))) (node (node (lf 11074183301) (lf 4094042157) (lf 712787) (lf 3162411)) (node (lf 10403111059) (lf 1387141674136125476) (lf 140752388292816) (lf 3342691)) (node (lf 119309428007061) (lf 8389107765) (lf 16980484269) (lf 13087473688)) (node (lf 29140078370853) (lf 56630687883271) (lf 68727732019261) (lf 125356405981236))) (node (node (lf 13355901063) (lf 1433647) (lf 119311441649815) (lf 3408183)) (node (lf 1946329093) (lf 34638307680279) (lf 6778560549) (lf 3359091)) (node (lf 2214830101) (lf 1135011022429913244) (lf 140203773452463) (lf 117658213859356)) (node (lf 125906229502117) (lf 876623) (lf 1153061709118554334) (lf 139650191573046))) (node (node (lf 92918464454789) (lf 16040452239) (lf 14698569883) (lf 3457353)) (node (lf 30238247673863) (lf 101717107974313) (lf 130857387704518) (lf 3416479)) (node (lf 12819030159) (lf 17114325175) (lf 811059) (lf 1335363)) (node (lf 127005875364007) (lf 893005) (lf 3187075) (lf 17047249022))))) (node (node (node (node (node (lf 548871) (lf 136353804124246) (lf 548871) (lf 548871)) (lf 8486322024707295297670) (lf 1062963875027648652) (lf 3326211)) (node (lf 95117487743109) (lf 3288702993) (lf 1024077) (lf 3293515)) (node (lf 10268893331) (lf 136901614297241) (lf 8121016421) (lf 3383707)) (node (lf 999903581619568790) (lf 175926021685296) (lf 2056371) (lf 15435874339))) (node (node (node (lf 4630585349) (lf 16912449643) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 8781650092566125265038) (lf 3162395)) (node (lf 7674566190327676371080) (lf 3691405331) (lf 17114587343) (lf 3195229)) (node (lf 7896026202252887867526) (lf 16845889723) (lf 1958123) (lf 9664552976)) (node (lf 10805813393) (lf 827461) (lf 8523833435) (lf 125355600674856))) (node (node (lf 2617319431) (lf 11879686309) (lf 981902380672499858) (lf 3326251)) (node (lf 7748434236364146507923) (lf 103916265447589) (lf 140751985574048) (lf 3457383)) (node (lf 7969822186296669536392) (lf 68723570810909) (lf 1957999) (lf 15771828248)) (node (lf 55528894275589) (lf 1035945575865442498) (lf 140754468946108) (lf 138550545711156))) (node (node (lf 1677795335) (lf 7449468967) (lf 999917878962077846) (lf 3440955)) (node (lf 99516071190675) (lf 1396149973036613654) (lf 1062975421309026468) (lf 3375481)) (node (lf 720662262378037388) (lf 8523341883) (lf 16040960177) (lf 136349911810076)) (node (lf 1368103) (lf 1679555) (lf 141304359002361) (lf 15435874371)))) (node (node (node (node (lf 1204357) (lf 15301697636) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 6375989319) (lf 3490053)) (node (lf 112710479093893) (lf 11879702697) (lf 1567320846086275100) (lf 3375445)) (node (lf 12282175639) (lf 136901614182553) (lf 8121016361) (lf 3539327)) (node (lf 1318945) (lf 175925887369248) (lf 137454121795762) (lf 1925283))) (node (node (node (lf 78582687194285503361908741) (lf 138555109113976) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532077) (lf 1712335) (lf 3227941)) (node (lf 1204243) (lf 12148170899) (lf 17114587355) (lf 3211615)) (node (lf 1261025489527685140) (lf 1548349) (lf 68726792429613) (lf 85772107743256)) (node (lf 417827) (lf 112163408068740) (lf 16980599003) (lf 136350717116456))) (node (node (lf 9597689991) (lf 12684992677) (lf 1761367) (lf 3309875)) (node (lf 3556941843) (lf 846777897163571364) (lf 15504023779) (lf 3244397)) (node (lf 10537361555) (lf 139100906021021) (lf 17114718439) (lf 10469269532)) (node (lf 99517413531813) (lf 4765294601) (lf 69827243532351) (lf 117659958689846))) (node (node (lf 22541666230281) (lf 11879702671) (lf 136903762043033) (lf 3408193)) (node (lf 99516071190661) (lf 101717107859607) (lf 7449927751) (lf 3506553)) (node (lf 846764701413179532) (lf 69823216705591) (lf 140753462198480) (lf 11275624488)) (node (lf 88859811084653856798556166) (lf 1794255) (lf 17249067257) (lf 1597547)))) (node (node (node (node (lf 1335431) (lf 139653278580836) (lf 1335431) (lf 1335431)) (lf 101716168319113) (lf 14966989007) (lf 3293453)) (node (lf 9731956871) (lf 11879686289) (lf 1576312102422495310) (lf 3539285)) (node (lf 118209782161559) (lf 1116994424494424216) (lf 827433) (lf 92368640737296)) (node (lf 1297054836503805968) (lf 680003) (lf 17181909208) (lf 16912769148))) (node (node (lf 13221568645) (lf 1053944579064430754) (lf 14027432081) (lf 3309863)) (node (lf 10403094675) (lf 1482805) (lf 17248805081) (lf 3195235)) (node (lf 119307280507017) (lf 68723570860085) (lf 15906676941) (lf 98966247473176)) (node (lf 1466531) (lf 6912860231) (lf 16846119099) (lf 12080144436))) (node (node (lf 11208351879) (lf 15906349229) (lf 1540278906820018198) (lf 3506485)) (node (lf 29138736029701) (lf 846777897163456660) (lf 6778806309) (lf 3285391)) (node (lf 12550627475) (lf 139100905906333) (lf 17114718383) (lf 100066027552796)) (node (lf 125906229469349) (lf 630851) (lf 1720444884026638398) (lf 15772074038))) (node (node (lf 92918464454791) (lf 16040452263) (lf 778331) (lf 3547567)) (node (lf 1237015) (lf 828762948696850582) (lf 13208364209366475784230) (lf 3309947)) (node (lf 10403111055) (lf 17114325179) (lf 140753327751344) (lf 12215148598)) (node (lf 100616656707719) (lf 1679437) (lf 2105597) (lf 16912449603)))) (node (node (node (node (lf 873787397950718084) (lf 138553901154406) (lf 873787397950718084) (lf 873787397950718084)) (lf 828755251310133384) (lf 13893165199) (lf 3424537)) (node (lf 927837190414786694) (lf 3691421747) (lf 1827035) (lf 3473751)) (node (lf 12282159239) (lf 12819341499) (lf 909419) (lf 13087408144)) (node (lf 10805780625) (lf 1728707) (lf 140754200232120) (lf 100066832859176))) (node (node (lf 13221666949) (lf 7315267629) (lf 5839151123) (lf 3195179)) (node (lf 12013723795) (lf 1387141674136125460) (lf 122060287901856) (lf 3391845)) (node (lf 119309428007049) (lf 4094009373) (lf 15906480301) (lf 117657945423896)) (node (lf 29139809902597) (lf 127008023109831) (lf 8389500989) (lf 126455917625396))) (node (node (lf 13356032135) (lf 3288719399) (lf 122609976533143) (lf 3424567)) (node (lf 3557007381) (lf 30239992635415) (lf 13134568224772871192612) (lf 3391859)) (node (lf 4093878293) (lf 1135011022429847708) (lf 131407143362735) (lf 125354795368476)) (node (lf 125905692565637) (lf 745539) (lf 1153061709118554302) (lf 14362001475))) (node (node (lf 92919001325701) (lf 1450033) (lf 16846119067) (lf 3490121)) (node (lf 47830433718279) (lf 101717107974297) (lf 130857387704486) (lf 3441021)) (node (lf 14966841495) (lf 17114325167) (lf 679987) (lf 14362001443)) (node (lf 127005338427527) (lf 14027432133) (lf 3195139) (lf 125358687682646))))) (node (node (node (node (node (lf 548883) (lf 138552827412566) (lf 548883) (lf 548883)) (lf 1384489) (lf 1695823) (lf 3350935)) (node (lf 95118293082253) (lf 3288670225) (lf 630813) (lf 3342667)) (node (lf 100615582834835) (lf 101716973658265) (lf 843877) (lf 3408255)) (node (lf 999903581619568782) (lf 175926021685280) (lf 1859795) (lf 15436374118))) (node (node (node (lf 2483200005) (lf 16913358972) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 1712209) (lf 3244321)) (node (lf 7674638256168252850316) (lf 92484965266054652776169490) (lf 1827023) (lf 3277149)) (node (lf 1253401) (lf 12550824091) (lf 1925347) (lf 136349106503696)) (node (lf 1335331) (lf 565253) (lf 8523833403) (lf 126455112319016))) (node (node (lf 4764803079) (lf 12685025453) (lf 679957) (lf 3178801)) (node (lf 1220629) (lf 103916265447573) (lf 1859683) (lf 3211625)) (node (lf 7969822190145161576584) (lf 95509714816837451367415836) (lf 69826438291535) (lf 136349643374616)) (node (lf 88253503491431971867082756) (lf 963883583311200390) (lf 139105000063164) (lf 139650057355316))) (node (node (lf 13745036271621) (lf 7449600047) (lf 999917328870719638) (lf 3277117)) (node (lf 99516339626131) (lf 101717107957911) (lf 129757741613220) (lf 3408249)) (node (lf 846764701413228692) (lf 4228309039) (lf 17248936145) (lf 138548935098396)) (node (lf 56628540153895) (lf 1794253) (lf 17249067261) (lf 15436636262)))) (node (node (node (node (lf 1335429) (lf 15772450916) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 7449731143) (lf 3514795)) (node (lf 112711552966797) (lf 11879702673) (lf 1826911) (lf 3391829)) (node (lf 14429659287) (lf 833265998702641304) (lf 843817) (lf 83572547584016)) (node (lf 2214830105) (lf 1597507) (lf 2039929) (lf 16643981347))) (node (node (node (lf 9463472261) (lf 139654620758136) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 14027448465) (lf 3309861)) (node (lf 1812127763) (lf 12550856883) (lf 14967038159) (lf 3293535)) (node (lf 1261021641035644936) (lf 4094124085) (lf 13429720636300764741676) (lf 10200834072)) (node (lf 811043) (lf 125357547602052) (lf 16980598971) (lf 138549740404776))) (node (node (lf 10134560903) (lf 11611185293) (lf 52232641372183) (lf 3375413)) (node (lf 15944596496389) (lf 846777897163571348) (lf 8634112179769926238370) (lf 3309933)) (node (lf 12550643867) (lf 103915996946589) (lf 16040911055) (lf 10940022812)) (node (lf 95119098552453) (lf 581641) (lf 1720444884832075870) (lf 125356540198966))) (node (node (lf 1677860873) (lf 16040468655) (lf 16711884953) (lf 3440961)) (node (lf 99516339626117) (lf 105015642742935) (lf 7449927719) (lf 3539321)) (node (lf 10805797015) (lf 69823216672815) (lf 140753462198448) (lf 12080021539)) (node (lf 100617059377319) (lf 1925327) (lf 2105599) (lf 1925315)))) (node (node (node (node (lf 1597575) (lf 15435915366) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 14027448463) (lf 3326229)) (node (lf 11745239183) (lf 11879653521) (lf 1576329145188302926) (lf 3359063)) (node (lf 12282159251) (lf 1531963) (lf 991273) (lf 98965710602256)) (node (lf 10805813401) (lf 811075) (lf 17181909176) (lf 17046683683))) (node (node (lf 11074117765) (lf 1417261) (lf 14027432081) (lf 3326247)) (node (lf 12013707411) (lf 33538661834773) (lf 14967054497) (lf 3228003)) (node (lf 119309428007063) (lf 4094074925) (lf 15906676909) (lf 100065759117336)) (node (lf 1859747) (lf 6912925767) (lf 9372081034554964132026) (lf 13087703092))) (node (node (lf 13355835527) (lf 15906218125) (lf 1540282755446259734) (lf 3522869)) (node (lf 1677893637) (lf 1499191) (lf 59930162520101) (lf 3342703)) (node (lf 981886983818403986) (lf 851282596235411612) (lf 16040714415) (lf 10469531676)) (node (lf 125905424130181) (lf 876621) (lf 14093884496544365527102) (lf 136351656640566))) (node (node (lf 92919001325703) (lf 12819226767) (lf 14967070931) (lf 3375433)) (node (lf 30238247673875) (lf 855785096552431766) (lf 127008828350631) (lf 3375485)) (node (lf 12819062927) (lf 12819292335) (lf 1007699) (lf 548899)) (node (lf 127005875314855) (lf 630853) (lf 2105593) (lf 16913031292)))) (node (node (node (node (lf 1089541) (lf 139653412798566) (lf 1089541) (lf 1089541)) (lf 828759099802173576) (lf 16040845519) (lf 3473689)) (node (lf 1187857) (lf 3959857203) (lf 14967038159) (lf 3490135)) (node (lf 14429642887) (lf 12685107355) (lf 876643) (lf 117657408552976)) (node (lf 1319065) (lf 1859779) (lf 2056315) (lf 11274838056))) (node (node (lf 13221798021) (lf 4094009381) (lf 14698602707) (lf 3244331)) (node (lf 14161207443) (lf 1387137825643986964) (lf 140752388292768) (lf 3457381)) (node (lf 6789122479188201341064) (lf 8389107757) (lf 139104127590605) (lf 125354526933016)) (node (lf 55528894308389) (lf 118211393151111) (lf 1711436586065690684) (lf 12080472116))) (node (node (lf 7305658333200028598407) (lf 4228259887) (lf 999917878962176198) (lf 3506487)) (node (lf 3556941829) (lf 1396149973036711974) (lf 129757741859012) (lf 3506547)) (node (lf 103914386186381) (lf 1135011022027194524) (lf 9372022478413690945710) (lf 126454307012636)) (node (lf 125906229436549) (lf 876635) (lf 1153061709118423230) (lf 14362894422))) (node (node (lf 756688309476966532) (lf 3288719401) (lf 1126021967331868826) (lf 3162443)) (node (lf 47832447000599) (lf 136901614297269) (lf 127008761233574) (lf 3506557)) (node (lf 14966841487) (lf 1144019321196298414) (lf 1666398938913718322) (lf 14362632278)) (node (lf 127005875298439) (lf 15906513101) (lf 3227907) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11422d4c5210b51 0xd3c16a4833876e 0xbca0ecc0ef03b2 0x16842e948358552) (w 0x20e621d8452906f 0x20ee126824f02c5 0x129c0c4805b0849 0x1af241ec26b04de)) (q (w 0x1a5c22b46bd8df6 0x20fe09886190c26 0xaf2420c4030121 0x211614e884381b2) (w 0x1962423c7050d2d 0x1bec37c46598e0a 0x212e201816a9093 0x13f213dc27b0139))) (q (q (w 0x3fc096484d8b12 0x21464238618909f 0x15e4170485388a6 0x1c2432f88558ba6) (w 0x1a6c34f860b0c1e 0x129c24e83f28c1f 0x21662be845290af 0x1c0a42dc5ab0b81)) (q (w 0x217e37b885d8e0a 0x2186082810b0039 0xce4431c0d10579 0xba410248658afa) (w 0x179442d486784e2 0x1f1429987ba90b7 0x21ae0cf814690d3 0x164438187050dc9)))) (q (q (q (w 0x1a5c382868c90db 0x21be37d866c8d2f 0x1712438c6f30d01 0x1a5c22548738b56) (w 0x184c36d857e8d2f 0xc1c18587ac8c27 0x21d61be82348db7 0x193a329c6eb0ca5)) (q (w 0xdec17948778cb2 0x21ee37d868e90f3 0x194243ec53309bd 0x22061c1887f90de) (w 0x170a441c4a308c1 0xda42e948858b56 0x2226382866a910f 0x19aa439c5e910e5))) (q (q (w 0x65c0c0488b8cb2 0x223e0cb8182911b 0x1722448c29d057d 0x1ac434248938a66) (w 0x225611383e10c86 0xb3a44bc1f505e9 0xcb42e24899855a 0x89c30386449137)) (q (w 0x194437d86e68c8b 0x224444fc591113b 0x228e0fa82f69143 0x1712452c1f500bd) (w 0xc043d948a786a6 0xbf43ce48a98f36 0x8d2454c8a9060e 0x1bec32848ab848a))))) (q (q (q (q (w 0x1e443f9801c915b 0x1ea418087d28fe7 0x22c629c85c8915f 0x1a4c459c6b30ca9) (w 0xa7422582bf116b 0x22e61a982ce916f 0x8d245dc1ef05ed 0x2224381437386e6)) (q (w 0x1a4e35986928e07 0x165a444c8b50895 0xc242cb48bd8bca 0x6c40d9821c917f) (w 0x1ba637586e89183 0x21ec37348c38cde 0x10ec462c5910896 0x23262548188918f))) (q (q (w 0x1b02465c4a308c9 0x14cc2b646c18e0a 0x23362c582f48e0b 0x112a467c5ad08fd) (w 0x190c11348d18afa 0x234e0a881828c87 0x54e221815308fd 0x43c3bf87df10c1)) (q (w 0x22e615488b890c3 0x1bf2445c88b070d 0xda416f46538ca6 0x235e335838691ab) (w 0x222e1b4888b05bd 0x18e237cc86f0df1 0x163231cc6510df6 0x17c42ca486f8b6a)))) (q (q (q (w 0xf8443886d291b3 0x17ac2ca46d38a96 0x2376375869a91b7 0x238622888df8e12) (w 0x176a471c2130ae5 0x1bac32e48e58b56 0x174c16f865d8e12 0x18fc37185fe91cf)) (q (w 0xd4411a48e98012 0xa7415d48eb8696 0x23be15482d091db 0xe2a478c15108fd) (w 0xa7416f48f386d2 0xd341aa823491eb 0x60c191837e869b 0x181c30248f78312))) (q (q (w 0x181e15680c48c0b 0xb3c1b8824d0469 0x23e6154883505a2 0x16d447dc2af0b19) (w 0x1acc34f48fd887e 0x226247fc65f0d3f 0xabc11a489981ce 0x240e1b488f49203)) (q (w 0xaf2482c33b1089 0x10ec22849078676 0x104c29e83f29213 0x242e1cd85730ade) (w 0x15b2486c53d0ad9 0x1652125c5730496 0x150a487c5e108b2 0xf1a488c56d0496)))))) (q (q (q (q (q (w 0x84c10049138832 0x244c2f0491584d2 0x24662d98234922f 0xcec1c686f90b7d) (w 0x246e13485728df3 0x15ca48ec8ff05c5 0xe6c48fc3c70826 0x19f6359867c9243)) (q (w 0x1182311c6110c45 0x34c3a949238956 0x18042ff8008924b 0x180630d81328bff) (w 0x1eea304c609031a 0xffc2a149278a2a 0x6122a1c56f0ae6 0x10fc4374929829e))) (q (q (w 0x24ae1d287ba90df 0x1f3a496c6450dad 0x2404179492f874a 0xb32480c1b303f6) (w 0xc942c649318552 0x198630886609267 0x224249ac1f30469 0x184432b493781b2)) (q (w 0x195e47482268c23 0x23ba474c1db1261 0x18fc113493985fe 0x1a0e34183e08c7f) (w 0x24ee1a783490469 0x24f640a85150f61 0x24fe2f585f11061 0xd4c453858505a5)))) (q (q (q (w 0x16c425688f09283 0x251629984e09287 0x194632886fb0c35 0xafa4a3c24d059d) (w 0xcb4166494981b2 0x17c445f494b8536 0x19ee36c867a929b 0xaca492c0d91249)) (q (w 0xbfc49842b38182 0x2546337838a929f 0x1c524a9c14f0655 0x20d24aac07100de) (w 0x1504270495785fe 0x256e1d0844a92b3 0x174a4aec5f10b2d 0x258646a895f8af2))) (q (q (w 0x224b1c87b0c35 0x204a2fcc5fb0bf2 0x211c32745fb8a2a 0x213c428845492cb) (w 0x11524b3c43b01fe 0x3fc14e8969923a 0x2466294891892d7 0x25260d481ad1291)) (q (w 0xfca4b6c0fb0261 0x1bac30e496f82a2 0x4b44b8c66f0c3b 0x25d62d585dc92e7) (w 0xf1a48ac1b31229 0xd9449649778736 0x173c2e982670a96 0x25e632882be925b))))) (q (q (q (q (w 0xb8a4bdc06b0265 0x1c24443497d853a 0x1152305c69b0c16 0xcec2df469b8afa) (w 0x260606a813292ff 0x29a4c1c05d12ed 0x1bc43124985810e 0x188445982bc8c4b)) (q (w 0xa5405348b3825a 0x262628a875c930f 0x20524c5c5150ff9 0xdd42f1498d8a2a) (w 0xc14236859a931f 0x264e186895c9323 0x60a4cac5f10ae5 0xc9c2c64997816a))) (q (q (w 0x117448949998652 0x21c4356445d8736 0xc7c1ac487187c2 0x244e2d9898e86b3) (w 0xe324c7c2730139 0x23fc22a499b850e 0x2676185859a91ff 0xd7a4cfc24d06b9)) (q (w 0x165a116c35b045a 0x1684443435b861a 0x243e487891686bf 0x243a48bc46f0b29) (w 0xe6c0d9820104e2 0x10ec4b549a180ba 0x16c4485891892d7 0x176a4d1c1b30a52)))) (q (q (q (w 0x7cc4d189a58952 0x17427c89151342 0x268e23485949343 0xe6c4d082e9121d) (w 0x243e2cb84f900ba 0x1654234896b1011 0x11a448f496b8762 0x22fc100859504d2)) (q (w 0xe6c0d9896b0f8e 0x79402e874b0fb6 0x247e27c8917121e 0x2924b5c2ff0b2d) (w 0xd401c868f0c12 0x18261d083ad0896 0x6e416186390419 0x20c419d860909c6))) (q (q (w 0x15b413e82990a66 0x1c406c85730496 0x107428a88150f62 0xf1c21d83e30826) (w 0x1f1c2ca84691012 0x7dc0fd87b112d6 0x245c487874b123e 0x13dc02e839b03ca)) (q (w 0x10744b7420d89f2 0xe6c42b8189030a 0x13de20084e0878f 0x11bc4ce44f989c6) (w 0x18e620984bc8c13 0x1a3e069818f12cd 0xe32106c5f70419 0x6341c3490f92e6))))))) (q (q (q (q (q (q (w 0x15cc1ff856e923f 0x25ce069875492df 0x165a4d0c0970151 0x133427f49a78bee) (w 0x10fc24c845e9353 0x46c22084629357 0x119c25b8462935b 0x26c625485de935f)) (q (w 0x26ce02d805d05e9 0x80a4dac4cd09f9 0x162c46682f304e2 0x26e60288146936f) (w 0x215e3db87c110ad 0x112a362c6d90d89 0x130a4ddc43b1256 0x1afa4dec42d093e))) (q (q (w 0xc40a146bf8db2 0x17dc2ce46d9828e 0xb3c18e899e8b3b 0x1614167499f85a2) (w 0x26fe22580c70b8a 0x27060f283b109fd 0x10124e1c8470dc9 0xb524e2c52b0742)) (q (w 0x59a4e3c0310066 0x16410049c9829e 0x170a4e5c27105de 0x9ac45549cd8a66) (w 0x273e02984fe9157 0xb424e8c5890599 0x181400449d38b12 0x275602882f48c0b)))) (q (q (q (w 0x6224ebc1ff05e9 0x25405449d9812e 0xdce1bc837293b7 0xb424eec23106b9) (w 0x9d417849df83be 0x16ac1bc85dd13c3 0x20d413882f493c7 0x1c0c2ea49e58552)) (q (w 0x251e4a382d093cf 0x19ca4f4c3210b19 0x10e405546738cea 0x27ae01b816c8ceb) (w 0x23e24f6c8df08a5 0x2c07848f993ca 0x1bac36140f18026 0x1bae24784be8d87))) (q (q (w 0x17424f7c4cd09f5 0x230c1c549f18b42 0x155448c49f38b22 0x21e24fac5e10bbe) (w 0x27d24fbc2a9021a 0x21d62a6891310ea 0x27e62e0858109c9 0x246411a83750bbd)) (q (w 0xdc12781e293f7 0x9ee211827a83c7 0x263a420c0391081 0x6cc4e5498f80aa) (w 0x78e0d881e29397 0x157a2dbc5290b6d 0xe6c1e2455f8a4a 0xf261cd83c8878b))))) (q (q (q (q (w 0x1112267c39f099d 0xe641d64445873a 0xebe1cc83ae875b 0x812100c1b30401) (w 0x6cc10142058366 0x7860d881e08407 0xaca433c1b310cd 0xbf44fb42b3864e)) (q (w 0x22ae0d888aa93ef 0x14ba298c51b0a61 0x6ac0f6452f8a36 0xa9e0d682a683db) (w 0x152a0e3c1a9038d 0x147c265454b8a3a 0x72e0d481ca8997 0x242a0e4c1a90391))) (q (q (w 0x66c1e3490b845e 0x9b6136883c878f 0x22301c6030011 0x183401640098bfa) (w 0x17f631d8226805b 0x89a306c63d044d 0x193415342278c82 0x18ee331831a854f)) (q (w 0xf8218dc6650635 0x1a041f0463d8cfe 0x193634283e08c83 0x132a1f0c68707c1) (w 0x1aec26546638d6e 0x19fe35a84ca8ccb 0x15fa265c6b90995 0x1b842bf46818dba)))) (q (q (q (w 0x15fe36f857e8d0b 0x18ea2d4c6f50b51 0x1bec340463b8df6 0x188635986208d03) (w 0x18c2016c6b30059 0x1bc435546318de2 0x17f637885fc8d0f 0x1a9231ec6f10c79)) (q (w 0x1bcc00446a58de6 0x1836379860c8013 0x19fa320c6f30c81 0x1b8c316467f8de6) (w 0x1aae37186c88c5b 0x1a2a331c6e30cc5 0x1b54113468b8daa 0x18563588614844f))) (q (q (w 0x180a357c6b10d5d 0x1ac432646038d62 0x18de33486368c9b 0x18a230bc6690c2d) (w 0x1fbc00e46298cd2 0xfae1f5801c8cd3 0x721cec39d0039 0x1de400e43998732)) (q (w 0x1ace3f6801c8d63 0x721c7c38f0039 0xe7c00e439b8736 0xf961f2801c873f) (w 0x721f8c3f10039 0x1f8c00e46b58f42 0x1ae63fb801c8d6f 0x7235dc7fb0039)))))) (q (q (q (q (q (w 0x1f2c00e46c98fbe 0x1b763f3801c8dab 0x7236fc73b0039 0x1c7400e46e18f6e) (w 0x763ac801c8dc7 0xfca00dc01b07e5 0x5c1f940118022 0xfce3c68668802f)) (q (w 0xaca267c1b7099d 0x69c35842b3836a 0x1ac63c586b28cd3 0xe7a1c7c77b071d) (w 0x6bc332439f836e 0x132e0d784ca8ccb 0x198a33fc1af0cfd 0x1db435a4663835e))) (q (q (w 0x1ad63c186b68d67 0x1aea35bc7950d71 0x1dfc36446b98f32 0x1b263ba86d48d77) (w 0x1b7a36ac7870db9 0x1dc437046dd8e62 0x1b8638986e28dbf 0xbda00ec74f0039)) (q (w 0xa7c32b46e39202 0xaf40de86578542 0x6c3f946f18586 0x1bce4118011002e) (w 0xb8237ac1f709fd 0x1c4e38686fb8cc2 0x15d42d7829306ad 0x1c7629985c90b82)))) (q (q (q (w 0x1384155853706b9 0x7544e982d505a2 0x14d4219856c86bb 0x1d661db87bc8e77) (w 0x17fa3bcc54d0add 0x114c22b843d0772 0xaa40e982d08f1b 0x1ede28888148f43)) (q (w 0x1d4a3e5c5110f9d 0xe723efc33b0682 0x12ea3f1c8cd03ea 0x14443dd47e7885a) (w 0x1fbe28888128fdb 0x16423fbc60f1071 0x7dc27e47fb9186 0x230e266854d107b))) (q (q (w 0x167c28185450ba1 0xec16649018b02 0x21ec46882bc93a7 0x16ac2ef49fd915a) (w 0x280607b85fe93ff 0x4ca057c0af0295 0xaac4a9414b819e 0x12ac21f88f09407)) (q (w 0x312503c5ad140b 0x53415684410232 0xa941704a0981ce 0xb82506c0f71417) (w 0x16bc2e24a0f8afa 0xd1c11386669423 0xd1e24785d2844f 0xb7a333c0c90c05))))) (q (q (q (q (w 0x5c35c4a138af2 0x280235cc82b0022 0x217442a4a0181f6 0x14842df882490ab) (w 0xa8c3404a158a36 0x97c13085d0942f 0x286e1df80169433 0x97c12e8a131431)) (q (w 0x1a2631e86889427 0x27fa298c23d0a61 0x9d44754a1d86f6 0xb9250fc1b30a4a) (w 0x4ca510c25f04ba 0x1bba511c06901ae 0x15342b94a258c46 0xb4c2c285c4944f))) (q (q (w 0x14c432286d09453 0x14742e745318a36 0x15342f046d18a42 0x28b61b283869457) (w 0x25b2517c03f0731 0x5c35a496d80c6 0x1bb2518c0110036 0x15342804a338cfa)) (q (w 0x28be0d88a2e946b 0x174251bc12105f1 0x154c4724a398b4e 0xd4429d88849477) (w 0x26421880a6910b 0x1934367852e947b 0x290636b854a947f 0x190a516c3331459)))) (q (q (q (w 0x13f2521c27f0506 0x2212522c55103f6 0x5c35d4a478bce 0x200e401801b0022) (w 0x2926335885d0ba5 0x177a525c5151021 0x16ac2f3888506e6 0x29363398386910b)) (q (w 0x4ca524ca49070d 0x279c1c54a4f92e2 0x215632c885493cf 0x8d2528c5ad0de5) (w 0x16bc27f84fb04ea 0x17242e2853b0b02 0x295645886f294a7 0x140252bc5af0b85))) (q (q (w 0x293c1c54a598aa2 0x23ac29d85c294b7 0x14543e745c3846a 0x297e00b8a2e94bb) (w 0x29862ed858109f5 0x1ae2531c37d13e9 0x140235cc82b0036 0x2582532c54f077a)) (q (w 0x12c43fc496190ba 0x17c41a988b094cf 0x5ec0b980a494d3 0x5ee2c282d082e7) (w 0x13fa535c3b108cd 0x58a536c4670b0e 0x29a537c2d303c6 0x19641704a71851e)))))))) (q (q (q (q (q (q (q (w 0x9d41004a738cd6 0x254253ac4ff09f6 0x149c267461d8c3a 0x25464e982ce899f) (w 0x173a4e9c4410739 0xdd42ee4a778b42 0xa541478919046a 0x29ee2a9891094f3)) (q (w 0x29f61478097014d 0x29fe2aa837d0bb9 0x1f3a53cca790ae5 0xf4a540c7a505f6) (w 0x7ac1714a838762 0x190c31f86031402 0x2a1e28887a4950b 0x2a26054802f014d))) (q (q (w 0x1642142c2850719 0x83427e4a8b8dce 0x2a362e584fb041b 0x16da22ec05b08b9) (w 0xbc0494a8f864a 0x272017c0a70152 0x24e0c2818304ee 0x1662548c6810e0d)) (q (w 0x17b42cc4a938be6 0x2a5e2fa85c0952b 0x2a4a54cc4450b19 0x14cc2e04a9b88de) (w 0x1a7c38585d0953b 0x11ac0878882953f 0x273e02889ce9543 0x118a551c53509cd)))) (q (q (q (w 0x1e9a552c115119a 0x76c2704aa78a16 0x13342704aa98a6e 0x17ae2f585969557) (w 0x2782556c4cd09bd 0x16410149e184f2 0x3e407e8604955f 0x1e3634183e10f1a)) (q (w 0x17842ef89e11231 0xd3c47449e186e6 0x2ac607789de91d3 0x1684559c86d0ba1) (w 0x6ac0d682de956b 0x2ade07f845485bf 0xf4c55cc06f0e35 0xe441c984270872))) (q (q (w 0x2ae655c81309577 0x2adc55ec9c30b21 0x231255fc3950726 0x2b061c8839501b2) (w 0x1644561c6590dc9 0x1632563c2e1158b 0xa7415e4ac9899a 0x2b362d086809597)) (q (w 0x12fa567c4cd0fc9 0x1d5c24487f50be6 0x11ec230816f02a2 0x5443ab4ad188f2) (w 0x2b462348ad095a7 0xc2409880710f3d 0x130421383d295ab 0x2b543cf818d00e2))))) (q (q (q (q (w 0xe441c983090b26 0x109c2fb84c08b27 0xe4c0388ad787a6 0xe4c56b4ad98722) (w 0x4ac2254ad78722 0x21ec1c8818d15ae 0x2adc34e867b0d32 0x2b4a56bc393072a)) (q (w 0x11e456b812d01a6 0x2adc350862301fe 0x2b5e3ee8393072a 0xc7c185815106ad) (w 0x17142e082550b2e 0x12243ab4adb88fa 0x2b7e3fa815115bb 0x2b4456b873915b6))) (q (q (w 0x67c25f4ad18f92 0x2b462fb8ad095af 0x2b6e1ca8393156d 0x2b5e2f9846f15ad) (w 0x1642570c5550bc1 0x2b963098ae38dca 0x1f72573c5110fc1 0x14cc5734ae9956e)) (q (w 0x1fe443a87e495d7 0x19cc1c383690a0a 0x1fac3bd85910dde 0xcb412a85330fc2) (w 0x11f42fa85c50b82 0x68425e4aed88f2 0x2bc657687f495df 0x1302569c19115a5)))) (q (q (q (w 0x2bd62fa8af38872 0x2bc40c68ad30e36 0x1fc43e487f508f2 0x184c46b4ad195a2) (w 0x17bc3fc85a106d2 0xe5425e84bb031a 0x235e19d829d072e 0x5443ab848915a1)) (q (w 0x2b4e55e845495a3 0x2bc61ca839301ea 0x1dec2f38ae10b85 0xb5257bc5ab0fd6) (w 0x176a57cc30703aa 0x145c3cf4afb8a9a 0x2bfe377859095fb 0xe5c1ca8319142d))) (q (q (w 0x285e57585c08633 0x164231cc49f0c71 0x18421383d31466 0x43c2518141097a) (w 0x11ac1c88393033e 0x2bae06388c49467 0x28ce1c883951466 0x2c061ca839308a9)) (q (w 0x2b32581c07d15f9 0x1ed43fa87f9053a 0x1e7c18385f50bde 0x2b361cb83950a2e) (w 0x2c163e485910dce 0x1304219842d0021 0x1fac581813f160a 0x114446380c7091e)))))) (q (q (q (q (q (w 0x3d41c883950726 0x28cc3ee819f1602 0x1abc2d44b0595a2 0xd8c16d84970d02) (w 0x5740ad838706d2 0x1bbc37386730912 0xe541ec88c70b22 0x11441ee83970722)) (q (w 0x1d5c1ca839302b7 0x2c04582838f029a 0x2af43e48a330fba 0xb6e25285e082bb) (w 0x441c745a98aa6 0x622357c42d0036 0x37415e4417882e 0x2af612881e09467))) (q (q (w 0x1aba582c14d0ead 0x12a42f046af8866 0x2b3e2858ace960f 0x26a2584c1df09c6) (w 0x142c3f281f3077a 0xeac0b680111276 0x145c3cf8b090072 0xe3c0cd87eb0ef6)) (q (w 0x1ce455f87dd029a 0x3bc1c74b0995ba 0x2c2656e8b09016a 0x1ce45848ac10f69) (w 0x1f240ae8ad115ce 0x8ec2984b098fea 0x1af41c384dd0632 0x27cc37786e70ce6)))) (q (q (q (w 0xe5c1c887770b22 0x8d43f0825b07aa 0x34c462453183aa 0x1a82462c391072a) (w 0x73429846fb8df6 0xb3c16983130372 0x1fac3bd8387065a 0x2bda298c7c90b1e)) (q (w 0xd841b487f914ce 0x1f7437786730a62 0x16e43e48abf0b22 0x1d5c0aa8739031e) (w 0x2d4584815d029a 0x222415e41558182 0x1d5c19c80d115ef 0xa741c88395029a))) (q (q (w 0x57439c81550f6a 0x17d451441558f92 0xd4c077879f03a6 0x1ed446287570a2e) (w 0x2c240ae87391582 0x89a0aac155071e 0xe1c50983190476 0xe542cf861282bb)) (q (w 0x16ac53f4227872e 0x129c1ff80108633 0x11bc56b8a7f898a 0x22244224b098be6) (w 0x22261c8839501b2 0x131425384330021 0x222439c846f15ae 0x55c0cd83530f6a))))) (q (q (q (q (w 0x17cc3f5832d063e 0x29fe53f84be9113 0x1ed406389eb05a5 0x21ec170829d0896) (w 0x2b6c35086990cc2 0x29fc23487dd01fe 0xda40cd8b090e72 0x1fac43985c90ff2)) (q (w 0x22242f98391072a 0x55c19485c494ff 0x1f242f9888914fe 0xe3c0aa87f115a2) (w 0x22262f988a68653 0x165a53fc8bf0f3d 0x2c2639c8ad78616 0xc9c0ab85851111))) (q (q (w 0x1fc456883290566 0x2144096432782aa 0x118420c84628653 0xca619484549617) (w 0xb3a586c5f10b89 0x193c15e4b0f8616 0xce406e8b118c26 0x2c4e1cb8395053a)) (q (w 0x1ed4587868f0e71 0x30458283931626 0x268c3ee40c1816a 0x220a060c5f30182) (w 0x167c060488388d2 0x67c0a140c1961a 0x2ec05a846f160b 0x167c2f985c0816b)))) (q (q (q (w 0x95418587b51626 0x1d5c05a830b06ae 0x220a05ac31f029a 0x302586c0bb0186) (w 0x1a3c3ab40b5816a 0x184442287b506a6 0xcb41c98adb0d42 0x2d439c8b0d0fba)) (q (w 0x1fc43e483270182 0x9f411040b582aa 0xc9e3f586ae8183 0x1a3e34f870b06bd) (w 0xc2c3da832711ad 0x236c3fc46af88de 0x1684548835e91af 0xe5424784a90ff2))) (q (q (w 0x1abc586c29d072e 0x166a357c30b0f6a 0x1fd43578b0f88de 0x2b440aa87f1016a) (w 0x17dc25d46af8f92 0x2c561b485d09627 0xe541c9846915d1 0x17dc347859515d3)) (q (w 0xa742bf468f891e 0x2c5e2d08397072a 0x11a43ee80ff0b25 0x2c661938b128b27) (w 0x1a84311868f0b26 0x2c5c3da869d0cf6 0x74c3cf4b1b8d3e 0x66c168838f15b2))))))) (q (q (q (q (q (q (w 0x112c3ab80c7029a 0x1a0414d8b1b0912 0x16841cb8391072a 0x1a7433d869910f6) (w 0x1a3c34f8b170f6a 0x2ba43478b1895b3 0x2b4405a87f515b2 0x1fc43e486af0e72)) (q (w 0x1fc446b80b582aa 0x36434b468f82aa 0xe5423487dd15b6 0x1ed434788d78722) (w 0x1fc435787390f92 0x12a42c9468f82aa 0x1a8434e86230cf6 0x17b42ca859715d2))) (q (q (w 0x1ce405a87f90d1e 0x1f240aa87f10d5e 0x5560d084c2816b 0x130e22f805b08c1) (w 0x1a3e219842d002d 0x268a1dfc3bf08c9 0x17dc4d146af8be2 0x2b462fb85949347)) (q (w 0x1ce256cc19b097d 0xd7a574c46f11ae 0x11bc39c8593091e 0x19ec38585970b27) (w 0x1a8434e869f0c46 0x1ed4237873915b6 0xf4a574c7dd15d2 0x2b5409581930856)))) (q (q (q (w 0x1a9c1a9868b137e 0x112c069848d0eae 0xf641c988d70f6a 0xf741ea8391072a) (w 0x1a8431180ff0fea 0x1a7433d869910f6 0x1a2e237873915b6 0x1a2a353c36905c1)) (q (w 0x1a9a46bc7dd15d2 0x36422546a7853a 0x29e24dfc391072a 0x64c38d854d1576) (w 0x3fc3f5877b15aa 0x1a7433d86a10c46 0x165c1c98395156e 0x235c3fc87dd1577))) (q (q (w 0x16045464ad59612 0xd84574c54d0bba 0x1a8433082e11613 0x11bc39c80ff156e) (w 0x1fe456a87b5053a 0x1f741ca839311ae 0x1f244d18ad10bee 0x1ed42878a7e91af)) (q (w 0x2b6c34c887b137e 0x29fe2fb846f0e72 0x5a56ac2c509c1 0x131423c84150866) (w 0x1bc0984415897e 0x6340d08ab888f3 0x2adc3508623082a 0xe543f5839301fe))))) (q (q (q (q (w 0x1ce40cf84149573 0x29fc2fb87eb1572 0x268c05a87dd0fca 0x2b1a20ac8d70f92) (w 0x11f40ab48d78af2 0x142c3f24ab98b5e 0x2bac0a04ac78786 0x2b9256dc391072a)) (q (w 0x2b961cb8395053a 0x299e247835f14cd 0x2c5e56088a70f69 0x2c0258ccabf0e71) (w 0x1644372884702b6 0x1fc43ab83950726 0x285a0adc7c9082a 0x185c070829d044e))) (q (q (w 0x231c372848d0d52 0xe4400380010b22 0x49c2dc83dd07aa 0x10543f8815b02b2) (w 0x9b405440018f92 0x2c642fa8000800f 0x63e484150fe2 0x130423383ff1435)) (q (w 0x160c23e84a3023e 0xc7c2fa85c482b7 0x9b60098ab902ae 0x9b43ab818f15d9) (w 0x634298426d8e72 0x17242c285af02b6 0x19cc2dc87eb162e 0x21ec22580c70dde)))) (q (q (q (w 0xe541c885910dce 0xd4c43987f906d2 0x1ce41368ac10f6a 0x10543f880010fba) (w 0x56e2fa87c9016a 0x1fa43bb815d0715 0x125442a415d86d2 0x1a8c343815d0252)) (q (w 0x21ec42e844b091a 0x1b9c37286730cc2 0xf6456085910dde 0xf741ea8391072a) (w 0x2b1c232415d86d2 0x56c23581130946 0x1fc405a80010fba 0xa743404001882a))) (q (q (w 0xf0c0fc89a882b7 0x1f8428587e504db 0x1f7428b879f0a22 0x270c580431f957e) (w 0x3d408987dd0b22 0xf6603b8afc87ab 0x1ce40cf83d515b6 0x1a3c26043dd863e)) (q (w 0x67c09f87eb159a 0xe4446380c707aa 0x211c228848f0dce 0x1f741c985910dca) (w 0xc7c39c83dd08d6 0x10543f8800115be 0xf641ca87c9016a 0x1f2405a831f0e72)))))) (q (q (q (q (q (w 0x1fe2000c4150fe2 0x2afc1a9887302ba 0x2d60ac87c90fea 0x4c41b080f50309) (w 0x1c6c0c9806f070e 0x282418f838f0106 0x59c0b2832d14ce 0x19cc311885d0336)) (q (w 0x16443ee86ef0dca 0x1f2400080b5157e 0x576063844a816b 0x21ec1c88395016a) (w 0x164456086e70f6a 0x2d44628756816b 0xa6c0ea82d0816b 0x2b3457286810f6a))) (q (q (w 0x1fe437380c70b42 0x17bc2c888c70fea 0xe5c1c883950bea 0x145c3cf85110fc2) (w 0xe40b2835c863f 0x100429983ad01da 0xf560ea84e309c2 0x5943fc825310e9)) (q (w 0x2b943ab85a102ce 0x1fac3bd8b0d0912 0xc7c28587e50002 0x2d439c846b0fba) (w 0x193c15d43d98f92 0x13842e081b9044e 0xa744498533065a 0xf6406388c6844f)))) (q (q (q (w 0x13341c882270fea 0x14443f0850b0fca 0x1ce423587dd063e 0xf52113c7c9016a) (w 0x411387b5060e 0x1f9426685170f3e 0x1ce428887e10a16 0x2d439c819f016a)) (q (w 0x89e137856c816b 0x14cc3fa819b15b9 0x145c3cf81d509c2 0x16844368886863f) (w 0x17d42f787f50ff2 0xf5625e84c5091e 0x1642193c017064d 0x127419343d98dda))) (q (q (w 0x131425f8433085a 0x77c1d643278fd6 0x15ac27084df07bb 0xc7c19383d50866) (w 0x2b9c56780b50f92 0xc9e3fd838c863f 0xefa20ac53314ad 0x133427141138226)) (q (w 0x14c60c7812c877f 0x2baa2b5c499119d 0xf52343c391072a 0x2c343fa468f8866) (w 0x139c5668533097e 0xdc58187e10292 0x10e442080910a22 0x1a3c1ea816704a6))))) (q (q (q (q (w 0x3743ab81a302ca 0x1ce4373887b0896 0xe441ca8ac10b22 0xc7c34387b50002) (w 0xe12000c7c9016a 0x2240b440b586d2 0xf560cd84bc863f 0x165400085f70fe1)) (q (w 0x1a9a343c0010fe2 0x12a40aa468f81fe 0x2aec2c987f882ab 0x29fc3f285f7134e) (w 0x19ec35086230fea 0x1ed434f870b0d3a 0x2adc34c887b137e 0x11a43ee8393072a))) (q (q (w 0x1a1c23787390f92 0x1a2a2c9c0010fe2 0x1f742c985b90be6 0x43f8868708d2) (w 0xcec15d40018f92 0x10dc04480aa8b27 0x1a2e4b1812e8d0f 0x15ba18cc5e70631)) (q (w 0x154c2b945578aae 0x1dc03e838e8e37 0x1dee21f89228eef 0x11823e4c3050b35) (w 0xabc45547e9887e 0x87410f82f505ee 0x1f943cf81f70602 0x43f5850b0a2e)))) (q (q (q (w 0x1f243f881150fd7 0xc0457e47fb8002 0x1ddc15882f49083 0x145c3f2879f03ee) (w 0x45442ac0010a16 0x43e487f10ff6 0x43e487f11082 0x138c55e84de8ff7)) (q (w 0xc1442087f0918b 0x2bc443548418002 0x1f763fd87dd1082 0xe440cf815d0285) (w 0x21041ca86e710f6 0x1ddc57e415d8b22 0x43ee815d020e 0xe560fb821c82bb))) (q (q (w 0x21040ae859b0fe1 0x1dde0d1814282bb 0x23eec37b05f1 0x21543f547fb821a) (w 0x1fec0ae87eb027a 0x1fae2fa8892827b 0x16ac29985e70b81 0x4f423787f08ff7)) (q (w 0x1741e4413d82ba 0x21061828b0e82bb 0x51242ac1f705e9 0x2a92435c035007a) (w 0xe12491c05100a6 0xa6c15e49c384fa 0x286e24784bc942f 0x295e0ea80e505a1))))))))) (q (q (q (q (q (q (q (q (w 0x28ea533c1a3027d 0x93c0f04a3b894a 0x2a9629b84e094ff 0x7544774ab9899a) (w 0x3644274abb85f6 0xf8c2168a7a957b 0x21641714a7b8bde 0x280e1ba8a02957f)) (q (w 0xa3c11a89191276 0xf0c4e94ac7852a 0x5924e9c46508c2 0xaac1664acd8112) (w 0xa342b74acf83aa 0x2b6e2e4834d0aa2 0x2b760f9828d043d 0xf82569c43b15a5))) (q (q (w 0x225256fc3fb08ea 0x782572c36d06de 0x137c1268ae7807e 0x17042c084e115d7) (w 0x2bb62f885331126 0x1812578c4cd0de9 0x1b7257ec0cd01be 0x1d1400880170036)) (q (w 0x265e05989968e8b 0x55a2b5c43f0ad5 0xdcc4ba4b018646 0x3fc42c82e09607) (w 0x8d2586c8470cb2 0x170412a8b17863a 0x195c15e4b198b8a 0x2c0658081828caf)))) (q (q (q (w 0x211c171804b08a9 0x40c37786e50cc2 0x6a40d685928097 0x2c6e2a687848b27) (w 0x277a58ec2ff12b9 0x444083866901da 0x4743344b1f8552 0x1b41438a5a9643)) (q (w 0x2c8e17f89a694b7 0x225a231c11508c5 0x7d433448978246 0x2aec52b82f501da) (w 0x1e1258fc2a9163e 0x43417a81f70a0a 0xbec58f87810552 0x24ca58fcb230f1e))) (q (q (w 0x7340ea8235099e 0x4ca592c789034e 0x2c9e2c88a25944a 0x91c110818f00c2) (w 0x2c941b88235059a 0x69c05c80e70e9a 0x31c58f872f0f12 0xbd40fb883513ca)) (q (w 0x2c8c3c782fb0552 0x8d41238950859b 0x74c018822106e2 0x20d40fa82cd0cd2) (w 0x1e240d382f513ca 0x8720d3c2fb0552 0xbbc59081d30062 0xf62166c0b305f6))))) (q (q (q (q (w 0xf6609682ef8c42 0x19a4077874d031e 0x2cc16682f100b2 0x1e3c15481a701ea) (w 0x2c7c39782fb1646 0xddc17b41a7818e 0x1e023a6c1ef059b 0x69c55d87898a22)) (q (w 0x26d20d3cb230f1e 0x145c3b549b583f6 0x2c8c3c781a7163f 0x2c860368132834f) (w 0x2aaa591cac511a9 0x1e140ea8b258a66 0x2c7c288850b0f02 0x1e3c59187969653))) (q (q (w 0x6b40d585f30bd2 0x1e02591c1a70ee6 0xc243b585151126 0x2ca43c78b230b2e) (w 0x1e1459287809657 0x2cac162850f0a2a 0x2c8c2cb83090ed6 0xb8a591cb290f1e)) (q (w 0x76c4ac4b2981fe 0xc4e10383129657 0x25d2596cac505c5 0x16443c74b2f8a9a) (w 0x6b40d588d49663 0xda432e85d09667 0x2cde20083ac966b 0x166a54ac4691529)))) (q (q (q (w 0x10ec3404b3988d2 0x168459dc1af035a 0xb8c32d8b230f26 0x1df4185872f01fe) (w 0x69c3b989a71346 0x176a591c1ad0356 0x2adc2cf83b71636 0x20e421d8b3b091e)) (q (w 0x196c2fb8b230f2e 0x3fc171865f0d3e 0x268c3be830b0e5e 0x6ac0d38773134e) (w 0x6ac59445db835a 0x17bc2ef4b1b835a 0xd843738b3b0b3e 0x2ccc3cb84a905be))) (q (q (w 0x1e3c2c886ef0cc2 0x2c8e0d387730bb6 0x28ae2f78a2b0f09 0x15142c18a6b09e9) (w 0x6bc0d585e11362 0x12c451585ef0962 0xb7c1b08b230efa 0x6b40d582e301ea)) (q (w 0x1dcc3308b330f2e 0x1bbc37286c1034e 0x69e2ed878f0b22 0x29622edc5350759) (w 0x106c4bb46c183e6 0x4fa52cc4fd1457 0x164a535c11100ee 0x2c8e0d3876f115a)))))) (q (q (q (q (q (w 0x164e0d385930edd 0x2a32545cb231515 0x236c3cb4b298a9a 0x1dbc0d5846f1206) (w 0x2a2c3c74b33834e 0x196a599cb331677 0x1e3a591cb331646 0xc142cd8a8b08de)) (q (w 0x2c8c3b98a8b0f1e 0x2c8e181859a9517 0x6a449b88771635 0x1cbc58dc1a70ede) (w 0xc0c2f54b339516 0x2cfe2668b28967b 0x2cf43b5850f0f0a 0x2d063278592967b))) (q (q (w 0x184c2d08b3d0f2d 0x10ec0d781ad1682 0x1372599cb330ee6 0x184c35f82c10b76) (w 0x1a5434686910c22 0x6bc0d481ad0896 0x1e041d281a70ede 0x1dbc06c843b1666)) (q (w 0xb06545872f034e 0x16ee3c7889f1291 0x1dbc545872f0582 0x2a743c442c1834e) (w 0x227415f46918bea 0x1a443c942bf8b22 0x6b4309859f0582 0xafa348c43b035e)))) (q (q (q (w 0x69c3b781a9035a 0x2b8c348878e857f 0x2cbc3cb46918f1e 0x6ac16f890306c2) (w 0xaea16fc1a70ede 0xb7c32d88ad1136 0x69c3b781a9035a 0x1e5c32d890285bf)) (q (w 0x6ac2cf85ab0d02 0x69c3b781af035a 0x143c16f87848d7f 0xb043c9843b0d7e) (w 0x1cbc348830d0ed6 0xb7e34885971636 0x1e0235fc3030b2d 0x112c2e083a50a66))) (q (q (w 0x195430986930b3e 0x1cbc06c89490c9e 0x6bc0d68597060a 0x1e4c16f87730876) (w 0x69c3b786910582 0xb043c986910be2 0xb061828a9a835f 0x1a0216fc89f0575)) (q (w 0x7dc1e446918b4a 0x268c3be476b8832 0x1b9c5988785835e 0xb8c3b94789915a) (w 0x6b40d580f5022a 0x227656281af0efa 0x172244fc03f0759 0x1bbc30882bb065a))))) (q (q (q (q (w 0x14443c085330b22 0x1e143c781a9035a 0x16ea0d4c1a70ede 0x69e0d3876f0f0a) (w 0x10cc2ba45bb8e5e 0x6a43c9476f8a72 0x6a43c28b3a8353 0x1e1444e878e8353)) (q (w 0x164c2f387928f03 0xef457841a98352 0x1e5c3c481a88b27 0x69c235872e8353) (w 0x1e3a0d3c1af0efa 0xbd2397c78515c6 0x26b415884610ed6 0x248c03e86690882))) (q (q (w 0x23543b98301028a 0x6ac3c0872f0cb2 0x69c0d7877d035a 0x1e3c15f80c70b76) (w 0x1e3c58f81a90f0a 0x4f439c41458f0a 0x69e1cb84ca827b 0x19920d4c3970cc5)) (q (w 0xe5c33f41ab872e 0x6be4df813c835b 0x1e8215fc5e7165d 0x2b0409e44cb85f6) (w 0x198e0d28acc8b77 0x295a332c51b15bd 0xc045354669860e 0x1cbe1f78a7a8cff)))) (q (q (q (w 0x19a239cc19314b5 0x14143914669855a 0x33c333476b8e42 0x6c52f40cf828a) (w 0x1dce28b8aa68ccf 0x23923bec1ab0c25 0x17bc57947818bd2 0x14ec14a85748f0b)) (q (w 0x1e3e45a82c28f13 0x78e0f1819b02d9 0x17223c9c5ad114d 0x211c55f47978802) (w 0x214455b47a18cb2 0x3fc03883b7025e 0x10f407c8454913b 0x11c425f48b5876e))) (q (q (w 0x4b442888389247 0x252607f812e90a3 0x16324d6c80f1461 0xd442e449bf8b56) (w 0x2c644fa4a318a76 0x126c472855504aa 0x21cc2e08539135a 0x16ac3c1880f1476)) (q (w 0x1dc0fa821c8aab 0x190435684969477 0x295e3fc8829092f 0x55a52dc3b708a9) (w 0x55e0c4818b032e 0x297e08082a505c5 0x42608480e50285 0x13020a1c5e511c9))))))) (q (q (q (q (q (q (w 0x64c1424a6b8866 0xa745398384850b 0x94c58b4a7386d2 0x223c0b2816704ee) (w 0x1742324253830a 0x12442e7488f80b2 0x235c2e84a7b8b4a 0x1244249889491af)) (q (w 0x19cc1c24a8b828a 0x210e14f88429537 0x2a9e21a842f0021 0x24b250ec5e91439) (w 0x514378492d828a 0x17e60a285f88de3 0x1812004c1450011 0x5142ff4605828a))) (q (q (w 0x180e0a286028bff 0x1912321c1450c85 0x51431f4645828a 0x17f60a285fc8c7f) (w 0x2252306c1450c19 0x5145214895828a 0x28060a28a009487 0x1e32542c1451509)) (q (w 0x514572478d828a 0x195e0a28656957f 0x87a0a2c14515f9 0x1afa560c07703ea) (w 0x3a43f94ac58be2 0x18d40f64acd81c6 0x180c3214adf8c06 0x2b96266883c95c7)))) (q (q (q (w 0x1c3257ec55f0ae1 0x7bc11a4a4d949a 0x2c5e2c285af05ea 0x2c6e12882450ae1) (w 0x2c7e0e586030c5d 0x2142549c4691525 0x18141f04b2f81fe 0xe341b18a429663)) (q (w 0x46c2304363870e 0x5c40b64b338882 0xcc10c416b82d6 0x16142e04171843e) (w 0x95c12a816c9677 0x24d60d98934967b 0xf242324b418a02 0x9c58f446593a6))) (q (q (w 0x139a013c2bb057a 0xecc22841dd83ba 0xbec4984b1f8926 0x2d16130854a9687) (w 0x2d1e07682fd13bd 0x2cc2519c3391465 0x3fc1704b498746 0x227c2704b4b853a)) (q (w 0x149c29183e909be 0x2d360f284fc87d3 0x13ea5a7c05312ed 0x14945a8c4fd00ba) (w 0x45417a4b538a4e 0x2d5e06c812e96ab 0xbca5acc623025d 0x1402557c2f1155e))))) (q (q (q (q (w 0x3fc3d04b5b8762 0x2d7601e83ac8f43 0x2d7e171857d156d 0x2b9e2708ae709bd) (w 0x25da5b0c0e9027d 0x1641004b638222 0x26e602c89b896cb 0x15b25b3c32d05a5)) (q (w 0x148c29285f70872 0x208c28b87aa96d3 0x8cc117829916d2 0x8ce0c688f6845f) (w 0x1eae02d805711ed 0x20f629385251079 0x1bbc372866112c1 0x39c1f949618b22))) (q (q (w 0xd0416a876301de 0x209c1b08385065a 0x149429487810bc6 0x83c10981f904fa) (w 0x252c46a43f3845e 0x83c1f9882b016a 0x8bc13e81e50426 0x83e37786610ce6)) (q (w 0x198407f8a0f156d 0xfce37288470dde 0x149c292820f09f9 0xcec2e38826841f) (w 0x148c2948385065a 0x20aa3b1c67304fa 0x14a41b083690bc6 0x1d8c3e045298a4a)))) (q (q (q (w 0x14a42c8820f0dde 0x14a62348976841f 0x2d4c27d82130b36 0x1494107882309fa) (w 0x83e117852707de 0x1f523b1c8cd08c1 0x8bc10787c1907a 0x149402e84fc841f)) (q (w 0x12c410747d58a4e 0x20ac1b48960904f 0x794107848f104e 0x209e292852709fa) (w 0x84c413859b1045 0x8bc293852509fa 0x25dc3e0820f08b2 0x83e11783ef0faa))) (q (q (w 0x83c293852509f5 0xc0408682f6841f 0xfbe15482f0845f 0x206222cc5f70d7d) (w 0x203a107c20f0a0e 0x83e10783e987d2 0x872293c87f0709 0xbe23e0c07d03a6)) (q (w 0x26c23eac36101ea 0x191436b480f86f6 0x1494107856e9033 0x16842df420f8a46) (w 0x83e2fb820e8a47 0x27f2292c1b90585 0x293c1c6456f81b2 0x183c42c8712904f)))))) (q (q (q (q (q (w 0x183e1b480ff06be 0x67c08786d913a5 0x20ae0df82ba8e27 0x4b241ec3a50895) (w 0xe944fe487f81ee 0x17f436548cd81b2 0x25863018a429297 0xfa2215c6890855)) (q (w 0x83e10788230a22 0x18121f4c2650c89 0x20d2344c0f901fa 0x16c4bb482385f6) (w 0x293e1d088c69487 0xe1a5a9c60d0c65 0x2d4c0f64b6986c2 0xdac1b2864296a7))) (q (q (w 0x2db60f282e496d7 0x17fa5b0c07d16c1 0x82447a4b6f8206 0xd41d64209870a) (w 0x28762548a1c96e3 0x62402a82730405 0x66c3ee837b16e7 0x2dde2fa88a696eb)) (q (w 0x1f763aa87dd0ed1 0x2de640985551029 0x2dd24a0c5f51281 0x103c53b4b758952) (w 0x2392207c49308a2 0x10ec41e48e58a9a 0x2df6254878496f7 0x12a41bd85ef0bc1)))) (q (q (q (w 0xdec15f45e18a9a 0x14b629685be96ff 0x16fa031c063025d 0xf3409745a38b46) (w 0x10ec1e6c44b08aa 0x235c27982e49703 0x146c290897e9707 0xa9e30182a6970b)) (q (w 0x1a245c3c3b307c1 0x70c1614b898726 0xcfc2964b8b866e 0x156c1be89748a5b) (w 0x1f1c3fd87ba92eb 0xccc2d14b8d8f8a 0xe9c1d98b308b47 0x2e3e0ff84fe9663))) (q (q (w 0x184e290851f0c25 0x2e460dd83370585 0x17a5c9c5a507c1 0x15344f7405f812a) (w 0x1a8c1d9863c972b 0x69a351c3f7091a 0x12043414b978c9a 0x1541014b99890a)) (q (w 0xcb429289f89737 0x149629987eb0bea 0x27e61d183b91661 0x1df201bc03714fd) (w 0xb8c17081e70b9a 0x1df62a684fc8b9b 0x160426f4a7f899a 0x282e0808a0a9663))))) (q (q (q (q (w 0x1b8a11ac20f0469 0x83c47c46e3841e 0x150e107854291f3 0x24ea1a6c20f0699) (w 0x83c1e3493b841e 0x24461078910878f 0x22aa43ac20f10e9 0x83c1b948ab841e)) (q (w 0x23ae10788ea86e7 0x424fdc20f13f5 0x83c00b4011841e 0x6e107801a802f) (w 0x294a442c20f1109 0x83c2e14a53841e 0x29e61078a788b87 0x2c624f0c20f13c1))) (q (q (w 0x83c5814b19841e 0x2b6e1078ada9607 0x2a9a563c20f158d 0x83c1294aa7841e) (w 0x199e107866684a7 0x24d25a0c20f1681 0x83c58b4935841e 0x1e6453f8786841f)) (q (w 0x1b7a58bc1b30f06 0x47417b4b9d8022 0x125e55f8496973f 0x2afe008801b0d91) (w 0x1b525d0c01b0d6d 0x2e8e008801b002e 0x514025c29d0095 0x6c00b8b9c974b)))) (q (q (q (w 0x2e9e0e88aa4973b 0x2ea60da81b105a1 0x2eae0e8853709cd 0x2eb6008801b0d65) (w 0x8d2570c37d15c1 0x2c040c44baf86fa 0x1cda580c10b0136 0x2e925d8c7b301b2)) (q (w 0x11c22a4ba58876 0x4400b8ba0808f 0x9c11c83849743 0x156c58c4bb38576) (w 0x1cc43c0c78113fe 0x1c425dac5e90b56 0x14cc27347118326 0x40c1dc8454976f))) (q (q (w 0x1cb406e87349773 0x66c2604925924a 0x1eec06c873e9777 0x2efe0ea83be977b) (w 0x8d2451c1111145 0x2e025e0c28d0526 0x28743ce4bc381fe 0x7545a14bc58f5e)) (q (w 0xddc1b882349687 0x16ac29c85c0978f 0x25ce4b987369793 0x1b725e5c14d04a5) (w 0x2f3639680e701de 0x1f403b814d0dbd 0x2f3e3b8813f04a6 0x70e19b81c30575)))))))) (q (q (q (q (q (q (q (w 0x2eb25e8c2b110a9 0x5c55f4bad802e 0x2f4e1548854957f 0x2f561a689c90469) (w 0x282c131c26303d9 0x211c5e14a5f94be 0x1b9c372862310f6 0x2f1c45d4bc38dde)) (q (w 0x4fa45dc35111d6 0x2f2a5ebc0770216 0xe9c5a44bcb820a 0x32c06b86049693) (w 0x1d725edc44b17b3 0x2d225eec8131172 0x2f862258bdf8722 0x8ba5e5c0191795))) (q (q (w 0x9ac10b422f978e 0x6ac3484be391d6 0x31c0cf813e8d23 0x2f9e21684c097cb) (w 0x24a411a4be98bea 0x2eac11a4beb978e 0x2fbe50c838497db 0x2fc654e85331661)) (q (w 0x72a5c4cb8908a1 0x1814348423f847e 0x1a461d383a51692 0x2c525a4c4931691) (w 0x4345824bf390ba 0x1dc449c8790960b 0x45c3f949398362 0x296427f4bf5823a)))) (q (q (q (w 0x1d94069874694b3 0x1da4069874a97ef 0x7608b801c97f3 0x267a165c2cb17c5) (w 0x19fa4cfc2cf11d6 0x2d3c10f4be3832e 0x9e420d82350526 0x162417b884d0dea)) (q (w 0x25625fdc2f5055e 0x1bc3934bfd83a2 0x41408587f297ff 0x300e2a884fc9803) (w 0x280a345c68b0895 0x213a501c2351232 0x258e21d844b12c6 0x13121c4c2810711))) (q (q (w 0x2952602c5f50872 0x1bca52ac5ad094e 0x29544914c07894e 0x20b41a98b770bea) (w 0x141c40d4a558336 0x24845a04c0995ba 0x1dc283881b0aa2 0x23ac1a5828d1812)) (q (w 0x2fa2490c791089a 0x14e43798c09894e 0x24842e285c90b5a 0x24860cf85f51462) (w 0x1884605c69f1701 0x303632d865f10f6 0x8d2607c5f51539 0x256411a4c118a82))))) (q (q (q (q (w 0x9a44758acf13a2 0x280a4acc21d0442 0x41435a4a039276 0x304e59b84e0959f) (w 0x24ec16a4c1589c6 0x151427e4c1781d6 0x23044ac4c198ba2 0xd844d848c183aa)) (q (w 0x2f6c1f0495985c2 0x2d665ac86a09363 0x2f6e069818f12c5 0x138c270803d166d) (w 0xa8c5488a38966f 0xdac41b4a398b4e 0xaac0e682349523 0x306e49d82cf05aa))) (q (q (w 0x1b7a60ec3b1156d 0x9942e84105820a 0x4bc012844a983f 0x187630e8130804b) (w 0x64c26084390e2d 0x30863e285f3031a 0xff4611c1d70759 0x17042c084df09c2)) (q (w 0xec44d48758984b 0x211c1728ab703ca 0x3fc34a868d0cc2 0x298e53189fa984f) (w 0x251403e8077073d 0x23060ea86691182 0x2bea614cafb1035 0x24d46014c2b891e)))) (q (q (q (w 0x30b62c085af046a 0xac456081710fe5 0x43411788550526 0x2fea117c1f70f22) (w 0x71445b4ac183ee 0xd7c46f8908916f 0x2fba46fc4930766 0x1940974bef86d6)) (q (w 0x2d2a617c0fd17f7 0x21de1b4884510ee 0x1ad2618c5450a01 0x2d2a619c5ff003e) (w 0x1c9a61ac0ff181a 0x5343f94c378326 0x216642c82bc9873 0x30ee33986111765))) (q (q (w 0x211c31086931701 0x21145c0c64f0caa 0x30fe0fb8a58987b 0x30f2620c30d161d) (w 0x310e06c8c3d81fe 0x215417b85d91099 0x26cc1cd45d983ee 0x21560308be4909b)) (q (w 0xb8a622c2690409 0x19845a54c4783ca 0x121424088949893 0x252e4a5852e9897) (w 0x24a2626c4330759 0x10b4379492986ea 0x1e4412984c102a2 0xbe2627c1a314d6)))))) (q (q (q (q (q (w 0x10b45a74c5186ee 0x315621984c498a7 0x12fc24e84a70de6 0x36419d8c3c98af) (w 0x31662548ad8987b 0x258c34a83811891 0x10ec1d28c430896 0x6cc10c4c4981b2)) (q (w 0xec46184c5b8362 0x112c35184549863 0x22b443d869f1466 0x10ec170865b0cbe) (w 0xea445b46a3853a 0xa4414582348753 0x1bee37d88388517 0x186c34c8047025d))) (q (q (w 0xeec4b4404781fa 0x4345f243bb83d6 0xda435148b78602 0x10cc52846a38922) (w 0x2512528cc09181e 0x83a5f2cc0f0b02 0x14cc54b8be503a2 0x15d42d78bc098bb)) (q (w 0x1e442998a51181e 0x123c2388ad894a3 0x11c462b4c5f889a 0xe243224c618336) (w 0x19c45c5884316d6 0x36430d8621115a 0x1a221c4c18f0672 0xe24096813300ce)))) (q (q (q (w 0x36424383e10c9a 0xe262488493031e 0xe2439381a11245 0x49c3f8844d091e) (w 0x1bc30043898eca 0xce406c83a50ade 0x300c11a4601831e 0x2f1c17c8589055e)) (q (w 0x10b421986669247 0x2f9438e8bf10b5a 0x49c62f4667981e 0x1a8430888448e3b) (w 0x2cbc41c86fb0702 0x1bee07f829d01b2 0x63c51986511579 0x1c7437d4abd853a))) (q (q (w 0x294a38ecabd0eca 0x1afc3e84a53869a 0xe84292892e957b 0x1496456887b0896) (w 0x1e32597cac50001 0x1ac22883b3090e 0x1a6430d818f0266 0x120c21d86fb0a4a)) (q (w 0xec43608a530eaa 0x1dd4292869908a2 0x2cbc21d8abd0d7e 0x23943ed44878df6) (w 0x1f6a472cabd0d7e 0x239647286bf0952 0x2ed2529c9930e95 0x294c1ad87410952))))) (q (q (q (q (w 0x226e44d82bc957b 0x160427183a112c5 0x2d2c2e281b90702 0x2e04606832d126e) (w 0x3646248c43102a 0x6c44a2438181fe 0x2ed600583ac965f 0xeea48ec91d08a5)) (q (w 0x3d442a43bb8206 0x106420984c090ab 0x106602b89768827 0x30d2621ca2b14e9) (w 0x82c0974c3581b2 0x247435089370c46 0x3fc14e88391702 0x20e248ec0d90876))) (q (q (w 0x7944d44c4996b2 0x173430c4c5f8762 0x6ec1058645025e 0xdb41b782e3126e) (w 0xa7461a8c0d1702 0x247406c843b01fe 0x17365ac8a5a8417 0x8d248ec6110585)) (q (w 0x1944097495392a6 0x30d62a7857296b3 0x1e0a631c05909fd 0x6dc3b68513128a) (w 0x156c27e4c658362 0x31a6289873e98cf 0x31ae3dd85130f35 0x20424adc0c712b5)))) (q (q (q (w 0x8fc4224c6d89ce 0x31be315823f926e 0xb0a638c15b0f7d 0xa5c2ba4c738ca2) (w 0x62e07a818a98eb 0x24d611a893518cd 0x1ae2633c5390ae9 0x8d263bc54d0a9e)) (q (w 0x29142e48c798a76 0x31ee2e285810b5e 0x25da147c28f1341 0x30242808923023a) (w 0x26861a6819b03f6 0x2f1c17c82751235 0x9142ba4275846a 0x246e12684e0848b))) (q (q (w 0x916573824509c1 0x2eba63ec1e51861 0x143c4054baf86ea 0x291411a4c7f8a2a) (w 0x320e2c085af1903 0x202c13a80f50b99 0x16bc2c287831906 0x14ec29c89ad085a)) (q (w 0x1c42e285c90b5a 0x1454160873f177a 0x268213ac5f10876 0x96c1a649a18aa2) (w 0x2e440c786f10eba 0x188c30880470266 0x2034196869510f6 0x2682378c7e10f06))))))) (q (q (q (q (q (q (w 0x2d224d0c34d06aa 0x10ec22a845101fa 0xaf41508b4993f2 0x186c30c88ad108e) (w 0x120e0c784830266 0x14e43b78433044d 0x1aa42468473135a 0x268440585cd0d12)) (q (w 0xd343f085b9089a 0x1d740cd8c090f06 0x112c1fb83a70906 0x1cfc5de80710de2) (w 0x1f842aa82c1102a 0x9d41968515101a 0x1312113c5f10876 0x17c42aa4275833e))) (q (q (w 0x82c48b873e87ef 0x20343e783f7102a 0x82e2f882270a2a 0x269c2ca846f061d) (w 0x82e1058926844f 0x137c2708797113d 0x14cc2f889cd0b02 0x120e5e3818887ef)) (q (w 0x175a105caed0415 0x2dac247838304c2 0x180c32b81a115ea 0x15e415081c50e2a) (w 0x2bdc1618601031e 0x31ec4d0832d0ea2 0x1e7c3b687a9089a 0x2e2c346885d0ce6)))) (q (q (q (w 0x2f143d880470c22 0x21ec16b85b90d2a 0x10ec1d280d90896 0xb0439985070f4e) (w 0x1e6c2f882270be2 0x11c57687a4808f 0x93444940478416 0x1334573820b89c2)) (q (w 0x143c40d42278a66 0x145444988108583 0x160457343838bea 0x20442998355153a) (w 0x1eb41c185f50a2a 0x246c1ab4355808e 0x14cc54e85810b5e 0xe0c2fa85151022))) (q (q (w 0x11e02387ad06aa 0x58a1aac3050b31 0x2f1c371425784ae 0xc14086814686af) (w 0x17242d78c10860b 0x31421c1c34d0b8a 0x63c413455583f6 0x1504105459980e2)) (q (w 0x150619c85988417 0x11ee061847b0889 0x175e15788fb0656 0x1fca300c3a113f9) (w 0xaa45a346a980e6 0x1bc618088a28dc7 0x28ea413c2fb17a5 0x17d43b748a38602))))) (q (q (q (q (w 0x1f0618387c08edf 0x2cba48bc1a116f9 0x179c5e4491b836e 0x176618185d8924f) (w 0x23024d0cba91835 0x2ea447c48c1860e 0x1c4e251871291f3 0x2c021c9c39313f1)) (q (w 0x65c12949cd8026 0xb1e16382ca84a7 0x297a165cba9133d 0xdb451c40038006) (w 0x24b6368892c933f 0x1a424fcc197179d 0x11ac38946918722 0x27361f689cc8e27))) (q (q (w 0x25aa51cc0e31795 0x24fe02385b9127e 0xfda4a4c0711291 0xec44d484fb143e) (w 0x252430c8847156e 0xc2c4ae4a1f899a 0x263450f874b1477 0x312250fc43b0fb6)) (q (w 0x16ac03880ff1856 0x2c0628a873e94bf 0x28ec2f28a5d14be 0x1cca50fca1f167e) (w 0xc2c1b0848f161a 0x16ac2f582bf15f6 0x10ec41e868d0bca 0x156c475887294bf)))) (q (q (q (w 0x297c3d284cd151a 0x287c3ce87b10eda 0x2aba2adc047127e 0xbfc2f289e306f6) (w 0x143c3d848738552 0x11c439893f903e 0x9e458c48738ab6 0x50e247814313fe)) (q (w 0x1f422e1c3750b85 0x1e1c0a149e38a1e 0x1c407f889d1892 0x278c2f285ab0876) (w 0x287e18588bc8287 0x24fc0a1850f0e82 0x63c44487508287 0x1cca444c5ab12ce))) (q (q (w 0x1e741db8889143e 0x21cc49f81430f4e 0x1baa0a1c0470ab6 0xb14555455b831a) (w 0x2974375c53307ee 0x21ce58e89e312ba 0xe4c40689a9102d 0x2adc0f2844b0762)) (q (w 0x211c41e82e51416 0x1864248887b0cb2 0x252444e8c490c36 0x1c4439836901fe) (w 0x1bac39f48738876 0x22264ae86090a2a 0x1d0244ec5070e7d 0x2574185893f8a1e)))))) (q (q (q (q (q (w 0x1e72439c8731112 0x2eb2444c873163a 0x1d4453487931812 0xe944b18bdb031a) (w 0x1bac3d247938be6 0x257418587330f26 0x1e92375c88910e6 0xd4c41e85c90a66)) (q (w 0x63c34c875110f6 0x222421d8967156e 0x17cc37587a7076e 0x2b5c39946eb90e6) (w 0x50c43985f30dd6 0xe043e34143808e 0x27fc1be8b188703 0x17242d78c7886fb))) (q (q (w 0x139a375c34d0b8a 0x147c3424793875a 0x2d2c35186610a42 0xda421d829d0df6) (w 0x1a8e07f82d70002 0x1f3a37dc50711c9 0x1f6c2f286fb0ff6 0xf3c55b46fb958a)) (q (w 0x20f4345868d108e 0xf3e07f843b074a 0x3fc14e8b811135 0xe042d585b9171a) (w 0xe0637d83cf0be6 0x1a2e18683030e6d 0x1d2c2f285071579 0xc3445e8a528bcb)))) (q (q (q (w 0x17960a183810bca 0xc343a587fb0e7d 0x17940a1838112ba 0x64c03781328703) (w 0x1bee0d08af48bcb 0x121c24785e50e32 0x141c18187b30be2 0x10ec41e86950c46)) (q (w 0xa342ba448792ba 0x14cc3758873984a 0x226e21c8c749113 0x14cc30d85e50e32) (w 0x1ecc3e785f30a4a 0x2574243843b0606 0x121c56287d2890f 0x1dc456d8666890f))) (q (q (w 0xf4422545258be6 0x173607f843b0b9a 0x1eec2dc88690a49 0x1eec61385cd0f7a) (w 0x121c35183cf06d2 0x25721e7c43b0b72 0x1baa243c3cf0d16 0x28cc56f872d04b6)) (q (w 0x2ee414e83a90202 0x1cd439886a71206 0xd6c3308611108e 0x20f428386950d1a) (w 0xf3c09e82070876 0x2fc21d4c5f3090e 0xfdc1968af70742 0x10ec39a873f053a))))) (q (q (q (q (w 0x121c2f9835b0752 0x25340a18381079e 0x127460341438286 0x141c3fd881086b7) (w 0x3d449143819036 0x10e43c4818f10a2 0x318439387650712 0x188c0fb85f50bca)) (q (w 0x20f428386951036 0x1d1c3c8843b089a 0x50c50e882f1042 0x17d463086668713) (w 0x1f0c22683891022 0x20ba1c4c143008e 0x16e4351871d0bd2 0xe243eb43a98286))) (q (q (w 0x50c3e187470752 0x141c117881a8713 0x3174408422f8602 0x1e44180810d045e) (w 0x8be0a180470712 0x544074809102d1 0x1bcc29d8c4f15ea 0x22c42e480f506b6)) (q (w 0x17d460487650d4e 0x1a5419683390cc2 0x67c1d2883d15ee 0x8bc3eb829d0712) (w 0x8be21d81430f86 0x17a425485071851 0x50c117882f0b56 0x20442fa8a50845f)))) (q (q (q (w 0x11c1c4819f045e 0x106c521422f8286 0xe265728af11582 0x320c5e385d70469) (w 0x13342aa8b2b11d6 0x2cc42e343a98552 0x16e452a43cf8742 0x1d1c0c78765090f)) (q (w 0xa340b88bf48a4b 0x1e4447588bb03de 0x209c5fa895105f6 0x50c17d85071036) (w 0x1eb20b8c22f0552 0x1f5c0b885558a2a 0x2fd41d441718286 0x143c40d8aab03be))) (q (q (w 0x8bc3c8844d0f5a 0x5c440885330fae 0x7545f243a98286 0x5c440883a90b8f) (w 0x2faa0b8c143045e 0x1fda1d4cbc713b2 0x1d1c41780ff06d2 0x258a2e6c14302e2)) (q (w 0x19644238a0d1692 0x1494248884f0c32 0x208422687470b9a 0x5c41b4822f0fe2) (w 0x23aa0b8c143105e 0x10cc3cb856d0aa2 0x2aac26f81df075a 0x14cc2fa8525899a)))))))))) (q (q (q (q (q (w 0x1eb436d89208b9b 0x50c0b8822f0a2a 0x173416087ac8d17 0x1e4434588111182) (w 0x5c60a18171045e 0x1a2e46089211021 0x16ac4ba85c3057d 0x5c43c883810bce)) (q (w 0x20420a1c143045e 0x5440c241718a0e 0x1b40c9861c845f 0x170e287881e8703) (w 0x204230ec5151015 0x34c3a745558aaa 0x156454646a38e62 0x78c514471d899a))) (q (q (w 0x26220f1c5f306a6 0x78c51d8b0101a6 0x34c3a84789818e 0x78c51d87890e66) (w 0x78e0238143018e 0x2a723c4c42f0981 0x257416284e10b02 0xfde2f9853307ee)) (q (w 0x1d520f1c1e3008e 0x1d7a3cbc7b301ba 0x15523fbc7bd01ba 0x67c62b455583c6) (w 0x11c2e682c0909f 0x78c2aa87ad0f22 0x1c5c3118478808f 0x12cc21c86a11842)))) (q (q (q (w 0x15441d88995156e 0x1ef4375828d0d82 0x16e45de88d90a0e 0x3fc3b889250876) (w 0x17cc02386bf1762 0x21ca0f1c14301b2 0xe0c26885b910d2 0x78c2f989250ee2)) (q (w 0x78e0a1804701b2 0x161c25988f10e89 0x26540cd8c090b02 0x16540f985511806) (w 0x1bac56d8539051a 0x1cc449285070e82 0x78c0a180470be6 0xe0c444873e8707))) (q (q (w 0x11c2f981e30e62 0x11c4c98143124a 0x1d7a0f1c047129a 0x2b6a1c1c74101a6) (w 0x141c1ad881b0a72 0x294409b8811189e 0x68c3c885f5109e 0x11c06e8765018e)) (q (w 0x78c0a180d90e8e 0x8c42a88b408aab 0x206c56d853b17aa 0x2f5c40889770a0e) (w 0x68c3c88a511812 0x1d942aa844d0bea 0x1d1c063804701ba 0x1f0c0f1814301b2))))) (q (q (q (w 0x121c5fb455583c6 0x81c0a1844d0db6 0x121e2aa81e3008e 0xd4c167858516ed) (w 0x121c2aa8143018e 0x11c243868a86a7 0x15540a1835317ee 0xf3c463404783c6)) (q (w 0x31a43994143808e 0xd4e28b8a8683c7 0x145c3d843cf808e 0x14962998524890f) (w 0x15562668aeb1555 0x1dca2e6c5330ee6 0x17d444985cd0a4a 0xf3e0238c65079e))) (q (w 0x14960238b7f0f6d 0x17365e0890b1269 0x2bec1ba84fb095a 0x16ac2f382bf0a9a) (w 0xd17 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,93702598165064096694992915),(3,515045624710964332880672653447),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,6752210975541687255068),(18,102769025213233672015216645),(19,51177306242105847302383458256748167174),(22,129659803073003585993244677),(23,515044718053547161499015979150),(27,98967322140813),(35,16979525719),(37,13909236889828251312135),(47,7305658333200229924999),(49,10330361342607443001351),(73,67102983767830900373586054),(87,1270064574820999191),(90,1441221703773904944),(96,828755251175686193),(103,14942159953224739758086),(120,85772108734599),(130,6641517000300547833908),(132,65289927187903518518485139),(137,8191327264457945718919),(158,548888),(161,9335115476715791114260),(162,1842008535035191302),(165,10330320812410021150725),(169,1126021967331434643),(170,1153061706836607121),(171,549711270910478341008260219022),(173,15385134050509878386741),(174,126457663250599),(181,1004406081533935756),(184,136354743648359),(185,7674705805214861066376),(189,1130504673687797908),(197,999903581216817175),(211,222108194734179),(212,218259904036963),(213,224307217989731),(214,216060880781411),(215,22817562677),(225,1387164214124494893),(227,10773132750418941878276),(228,10773348927599370633253),(229,10773348923201055662084),(236,828761848849604741),(238,1062975419295572101),(240,810742502202318980),(241,1026913084218744856),(246,10847144907794660253702),(256,819750800968704134),(257,1035923583082487942),(258,1035927981531652230),(260,792375319181330021054232731685),(261,1153060608197542061),(262,9187550532427432124542),(263,626473526762809309505936179350),(275,9445872503453977575592),(278,138551150149788),(279,8191340761509778399382),(281,76774980719648479395299361),(282,102266259734690),(287,762659319474222659128772468740),(290,77379960349987631531458728),(293,140753461969069),(297,67101360440841615252308116),(299,71635791567149200395419796),(305,10847144917140509089798),(310,1040457422433755271),(314,140751985574041),(317,131401304367238),(322,1441184869127495697),(325,837766848812695697),(327,936844940499099784),(339,163425616602537183589726994436),(345,100067639189659),(351,140204712976574),(352,136354877866025),(355,5131922579947303091869184766943368),(357,57732997103667068974366868),(358,828762948495523990),(365,1153061708312993982),(367,544968543817842724),(375,2302073),(386,9187451426842921345160),(393,1116994424628510761),(396,17114833071),(397,126941712344346214680379418),(399,7564011834922329391249),(403,66524480405536),(404,26297162157915840696205332),(419,1720497661725851710),(422,1139514621251829917),(425,15302197369),(426,1153058408301519001),(427,8523224525002107011222),(428,1135011022027194523),(429,136354408792184),(430,76170776073269245562290324),(431,1720444885033271351),(433,122113314174699270299787296),(441,1148522920622260386),(446,9445881522749269852322),(448,2287612460463764455441),(449,1035913686403563541),(452,69823915655402081423270050),(455,80273342496835),(457,3911115115426409390098),(458,8523224525001905701000),(460,887298196832829572),(461,896305396087570564),(462,950348591616016516),(463,124804368744580),(468,549700692145365843807141281937),(470,13691822212),(471,15302434948),(477,3800421137435417001991),(479,127008962543780),(482,126458200178887),(483,918843738142515350),(484,126457663250566),(486,846853755896435891037435772948),(487,16979918935),(490,122060287901853),(492,544953148775776276),(494,1031436478075805861),(496,15053020595190753755202),(498,923326993851793540),(500,15089936610131060293671),(501,932334193106534532),(503,855785096552554662),(504,986377388634980484),(505,13909236883231651323929),(507,139104932896949),(519,115465033918169381509677135),(521,140751381520544),(522,1153060608197230779),(523,8191295734861366821014),(524,117661570228367),(533,32039854998555396720312336),(546,119861130453138),(556,16711606441),(558,14966907031),(561,7969961829224420925593),(562,549710667369995814319500083332),(572,1261025489527685137),(573,14363025563),(577,67102135271651103980306574),(579,139649252049017),(587,2150170653798250262905154383044652),(609,999917878962176135),(613,824258248953725061),(615,15436906723),(635,1031448573240713380),(636,125909249663140),(657,1711437685778645052),(658,9335092958167563223127),(659,169878707732528),(660,1121515618052923526),(662,1711436586065633325),(663,1639370194458083372),(664,1261023840260243476),(672,1955571067137260986388),(673,9445868003702573760684),(677,1648378493358686254),(682,8707903660211597377704),(683,1153051260871901359),(685,140751984648225),(687,1144045712428351662),(693,139102919516314),(695,1878038432035807257),(703,1927607717301207090),(713,8523427204579873710249),(716,2213825484169194709012),(718,16711876792),(721,208915598770235),(724,140754602811582),(731,1144052860663316666),(733,8120721461),(737,139653412798505),(739,139103590326441),(742,42540468468895521613713903614246068386),(747,75566202618110426616389815),(748,77682892871240829436764310),(749,130307497435268),(752,17114652855),(754,153933305774097),(757,17114800312),(764,1751936540138848260),(765,138553766936617),(766,1751958533056086060),(767,1787965337157812228),(768,1878109350535798804),(769,1823994134176776196),(770,1842008532686258180),(771,7748447747163028619411),(772,16711590041),(773,1544804499364495415),(774,1769972931565568044),(775,4686035996358532849689),(776,3547445),(777,227056332455986),(778,3318029),(779,3350805),(782,126459138850857),(784,3514649),(785,3547417),(786,3186971),(788,3350817),(790,3252517),(792,3186983),(795,3350823),(796,972895730905178272),(797,126035017979635242799349786),(798,14352044320389790793794),(799,1783483730447679532),(800,14499618272979467206722),(801,1819512527466643500),(802,1842030525603495980),(806,14942340130748496445506),(808,2531609),(809,3121461),(811,51177427936563469212387987540404125700),(812,3383607),(814,3137847),(816,3547447),(817,923324245609709713),(818,1837528577726857282),(819,9445872502351177523356),(820,1031423831812808851),(825,3547457),(826,792721505079361672),(829,3481929),(830,3514697),(831,6752269527285920596103),(832,1878068121400131634),(833,14610298737421724516418),(834,1945622115810689074),(835,7563957791726800871560),(836,15089828501747556081668),(837,9408979015306357055650),(839,11437553330685045284889),(840,69288585408782522599772922436403740678),(841,3514709),(843,188571747647508),(845,1540278906014556182),(847,3514711),(849,89620667891733),(850,3219805),(851,1396185707164639254),(852,74959046177398833338679416),(853,3252585),(855,16980582615),(856,80273342496875),(857,756685010740740136),(858,1026900988382969956),(859,1134987379439861884),(860,1144034165945630846),(861,963850593599782998),(862,3416421),(863,140754199961769),(864,127006881996969),(865,3449191),(866,3481959),(868,819735405523927094),(872,210015244607582),(873,274854729019115366590001463342),(874,1035908187637710950),(876,7969822190145161576581),(878,684627416702812184),(879,810728206269186100),(880,657604719426961424),(881,1031424932129742981),(884,3449209),(885,1153060604506030237),(888,855784545856987271),(889,1117012568181407864),(890,1040455772025577641),(892,4612235516959112167456),(893,16980361361),(897,3137857),(898,1153060608801546448),(904,702640708921819161),(905,1040449723771928729),(909,1153061706299728048),(910,1148554809681158351),(919,140204645843151),(924,279245718563225617),(925,140753462141133),(934,828762948495548566),(940,1035926876180766772),(945,67103352950426848959185046),(949,1035953268285448208),(951,16980222128),(953,15436415097),(955,7969822188495894134932),(956,1153061708178972848),(957,120411020517526),(958,140203236540582),(960,77380661434362019234693282),(962,140202632020113),(964,1153043564290375825),(966,56826646987983072070380302455355416580),(967,1535760461839237140),(969,1062975419832369284),(971,819754098697355285),(976,15237433991081509568537),(981,76774980796214072717869191),(987,139653278580857),(992,815244452427931781),(996,136903694672025),(997,125356540370998),(1002,824256599484260375),(1006,53803323994527483543601180),(1007,98966516506685),(1009,522466313918402277334697787524),(1011,140752388292815),(1012,999919528296767638),(1013,16980418748),(1014,125356406153268),(1015,138553766936697),(1017,1116972980930379896),(1019,1035926880811532309),(1021,17114833125),(1025,981902380337037398),(1031,140754603163831),(1036,1652879341253935148),(1041,855784546662424726),(1043,1040432131384615062),(1045,11363649245956354228265),(1049,1540287703718486098),(1050,855785096552554646),(1051,1720444885033271358),(1052,188022797295638),(1053,6383316631413488566420),(1054,186923755388948),(1055,28412966809682178847457288),(1056,16711606425),(1057,1387141674538803225),(1058,1387141674270367769),(1059,3383639),(1060,3416445),(1061,7564052382712138514580),(1062,60150848751903525773131908),(1065,1265563178176757782),(1066,828746445619372041),(1067,122609238179892),(1068,846844077627690166491336065044),(1069,140204713124076),(1070,3383679),(1071,3137917),(1072,84122774044758),(1073,11363464594523139842073),(1074,1387154318519672857),(1075,1035932930072174726),(1077,7969880750134456926341),(1078,3137657),(1079,1017933926738911410),(1080,12950091770787864870978),(1082,9445881510652762488994),(1083,4685864840878847598617),(1084,1148519072331612310),(1085,3416405),(1086,139103590695108),(1087,10330424396850718212115),(1088,1391646373744869408),(1089,136903627784342),(1090,9408979010355669147810),(1091,1720444884831944759),(1093,4685743240939793858592),(1094,7010469897823791005838),(1095,999917878961823879),(1096,1387138925356941332),(1097,140754468774076),(1098,262470492037476332793191841836),(1099,7932928714643804070023),(1100,846777897163399315),(1101,140753327431825),(1102,125354526957592),(1103,13691822245),(1104,544965795038658580),(1105,824251651548455047),(1106,59848580340445931772117127),(1107,1153060609606459549),(1108,833250047327371304),(1109,105015844151461),(1110,3416373),(1111,833250050884157480),(1112,140754468577468),(1113,18135842874288826065534996),(1114,1540287703248216083),(1115,824251650810118165),(1116,9334881264245931221140),(1119,140754199945385),(1121,1148544913941913769),(1122,8449626707038980866180),(1123,66526292508692),(1124,1148522369322762382),(1125,118761685827734),(1126,1878056573977665561),(1127,1139532766213980314),(1128,186921540542484),(1129,8191340745016902598798),(1130,1396185707164614694),(1131,115457101791187840623108118),(1132,16980582616),(1133,17114800344),(1134,3449175),(1135,572025877991907383),(1136,1724930340168548422),(1137,9445804936812230418599),(1139,38387896201690914952200230),(1140,8449437548707872874653),(1141,1139514621721690274),(1142,1387141674270367780),(1143,828762948898160788),(1144,1126021967331868829),(1145,1441221703438303264),(1146,1396149973036736550),(1147,76774980719648480066453646),(1148,828762948898046100),(1149,1126024165750956215),(1150,1017933926738911415),(1151,1400667318371532822),(1152,115461677079162465094197310),(1153,1396185707164639270),(1154,1387177408398270489),(1155,1387177408264028180),(1156,188022797295686),(1157,9445804942310728138925),(1158,1153052360450875565),(1159,2213825479221123923988),(1160,9445868003702574022860),(1161,140203706269883),(1162,833265998501306502),(1163,2089105),(1164,1148555905367113890),(1165,16980418723),(1166,1950091627557322772),(1167,175932665479228),(1169,8523220015354763034774),(1170,98966516727829),(1171,17114833101),(1172,9408839379524223475862),(1173,125356405727284),(1174,115457101795687044351639596),(1175,125356539945014),(1176,846777897297813668),(1177,1017928977325973682),(1179,1387138925356941337),(1180,824248351939559476),(1181,851279847053607069),(1182,139653278924926),(1183,126454038077464),(1184,1139510222534189204),(1185,140202431103133),(1186,139103590695076),(1187,828761849185280148),(1188,10330568524684251570196),(1189,32947139744644019507281964),(1191,1121499673590669476),(1192,846777897163571333),(1193,619027450555899340452879679645),(1194,92368640614409),(1195,1121500773102297238),(1196,93701196901654847954501654),(1197,186930198388818),(1198,16980582584),(1199,1720444882952634419),(1200,262463237744567271133242507268),(1202,2810165),(1204,26297162157928486757777430),(1205,140754199961781),(1206,10330424401798990340103),(1207,140753461944496),(1208,2629913),(1209,819740904289386517),(1211,117661570228358),(1212,1265540635704983572),(1213,1261025489527668741),(1214,1396146124611698710),(1215,1711436586065690677),(1216,10330415389651463372805),(1217,117661570228391),(1218,62870636653085369849487502),(1219,7674624745369370738828),(1220,125354794885148),(1221,125358687567913),(1222,139653278580777),(1223,113260906021007),(1224,136903627563161),(1227,999887088206897294),(1228,124258908332187),(1229,1441184868859117585),(1230,136903694655641),(1231,4685968444562810036279),(1232,6789217066326523355284),(1233,2040023),(1234,140754603163886),(1235,2039992),(1236,127008962560166),(1237,120411020517574),(1238,1026940575633997924),(1239,968389381894447254),(1240,56494339979130904604181674308669743110),(1241,896317493198864519),(1242,1071983720276615343),(1243,569516195697485668369336287366),(1244,7969822193993922060423),(1245,12544812889799420968980),(1246,1153040266292748448),(1247,1148557008368713906),(1248,127008760193063),(1249,175933739221052),(1250,936861431831044165),(1251,846777897163235461),(1252,846779545021554836),(1253,105014636109975),(1254,8191286701821307068551),(1255,127008760733831),(1256,1022420481855627428),(1257,69823657410009289765077124),(1258,6789226075723526119559),(1259,8523224525002509566087),(1261,7674638256168252801159),(1262,1135011021691650204),(1263,8449437547608159715461),(1264,633902377326298265033976938658),(1265,126456051449897),(1266,828762948898250902),(1267,4685968442362444513312),(1268,1017928977191755954),(1269,6936718953624775065733),(1270,1724930340168548374),(1271,130857387729094),(1272,1720444885033402430),(1273,66524614623264),(1274,9445881505702812680354),(1275,140200014946457),(1276,4503150548353025443361943557668916),(1277,9445881505701738938530),(1278,1878038432035807252),(1279,1153061709319749822),(1280,14647012062339038109700),(1281,9408654724793481052317),(1282,137453652074653),(1283,139102919516317),(1284,118209647976595),(1285,1396163717401862163),(1286,1396149973036507155),(1287,1396161518378606614),(1288,140754468438203),(1289,14094708658021262041135),(1290,208924121587772),(1291,1387207095547764756),(1292,1720444884831576111),(1293,118761215754335),(1296,1396146124343336982),(1297,1261030437799796741),(1298,1697874653382606856),(1299,1153061707843240112),(1301,131406002446470),(1302,1441221708136013856),(1303,108312969494662),(1304,140754468380845),(1305,169328347856925),(1306,140203236311206),(1307,968378385771675814),(1308,999887088743817363),(1310,932341890627543180),(1311,269902968788186869195566759980),(1312,1837529677708247086),(1313,117661570228375),(1314,127008761110703),(1315,140204712566957),(1316,4686022485557973057568),(1317,136354743648297),(1318,210560637960224),(1319,108310016221204),(1323,9371513495230343659596),(1324,1040455773099180166),(1325,1540287703248683030),(1326,125356539822121),(1328,9445881514501657575622),(1329,1153061707238965410),(1330,127008023109798),(1331,6789108968389319229576),(1333,140752388202656),(1334,8523395679381877997718),(1335,4624854909797813294788254985568404),(1336,7674633752568625479820),(1337,4685743240939995267094),(1338,8523413684433464918150),(1339,1720444885033402462),(1340,9445881514500113580177),(1341,1720444884026613847),(1342,936844940499099788),(1343,140203236565158),(1344,8412548563055132721192),(1345,1477290084553752584),(1346,3456759802610970293228846808983953707041439748),(1348,7674638256168252850309),(1349,2576128491667288936085707345477676),(1351,1144052860663316671),(1352,1720444885033271343),(1353,139104932782264),(1354,140204444410040),(1355,16980590828),(1356,9224389970231691722898),(1357,238048428654640),(1358,140754468946149),(1359,1544804499364626494),(1360,14430126233),(1361,125907840303268),(1362,125909249400996),(1363,119860794368133),(1364,125909249466541),(1365,129757876101284),(1366,129757876101316),(1367,69520245219352135872135336),(1368,8449437547608159789189),(1369,572024231006421054),(1370,572025880273862718),(1371,12617964804669589348377),(1372,127008962355364),(1373,1031424932129874068),(1375,981897982156128310),(1376,69823362117971330620211350),(1377,3088695),(1378,139104932520105),(1379,9408654726442077364369),(1380,1126026915805282482),(1381,1387141674270367764),(1382,9150292209824074612856),(1383,8412404431376664789092),(1384,2040024),(1385,66526292525078),(1386,8707894651363075236021),(1388,140752388292765),(1389,77380587570814081209483421),(1390,1040432680737775752),(1391,252559716987521837668862312452),(1392,140754602934447),(1393,262463237744553761983627837444),(1394,1071983720276615337),(1395,8707894651362471149736),(1396,1153061709051388094),(1398,1139547610291798184),(1399,122060287901841),(1400,1040457421293019305),(1401,140752387834001),(1402,139103120392337),(1404,8449455562006065258644),(1405,1153061709118496990),(1406,76775497444674020832575662),(1407,3539065),(1408,125354526449688),(1409,77380661434355418943291554),(1410,972878686863958164),(1411,140754603065534),(1412,1153061709051387967),(1413,972895731106570390),(1414,15237433991081979469849),(1415,16711614617),(1416,36875853429412795251048468),(1417,136904097595600),(1418,1720444884832075831),(1419,89618654216292),(1420,9445872513896787853474),(1421,130855843766437),(1423,1540300897388216399),(1424,10330361346455935025169),(1425,136903694672041),(1426,139103724937380),(1427,544953148775759880),(1428,140204444541154),(1430,544965794837348374),(1433,999917878961954963),(1434,1400689311288770615),(1435,125909249327253),(1436,16711868600),(1437,140754468831411),(1438,1067448230181314708),(1439,140204444541157),(1440,8781690619463803961513),(1441,1031427681043259561),(1442,1648378493358686257),(1445,11437373172956055117849),(1446,130857387704359),(1447,117661570228361),(1448,130857387704455),(1449,262474118076930293647676858374),(1450,7932928714643804045465),(1451,1261037034399776776),(1452,1391626030229389320),(1453,130857387212871),(1454,13691822229),(1455,846844681832268992830538719254),(1456,55616823422432118175875205),(1457,7896134314484615553175),(1458,819750800968704151),(1459,815249400095998013),(1460,175934678728736),(1461,1819524075560099884),(1462,1396207697866973206),(1463,119989097627488584571437060),(1464,13691822217),(1465,69521425837986203972141206),(1466,77077507326963115900510358),(1468,1153046857389146212),(1469,186923755429908),(1473,7748648029807154386458399899836438),(1474,208915598762037),(1475,123314344715807602564980802),(1476,56826646987983072070398316851113418756),(1477,1387164214124453908),(1479,1040455772025577607),(1481,123315119627687931564097602),(1482,140203236565190),(1483,262474119626695511910847709250),(1484,1783494179029631042),(1485,1035923583082487951),(1486,981897982156111924),(1487,855785096552431751),(1488,1135026966690889852),(1489,1035947774888738918),(1490,123626574292476865271996437),(1491,125909249401001),(1493,125907236135081),(1494,981897982156013608),(1495,140200551743650),(1496,819754098428919829),(1497,435612606965043339685143058709363996901382),(1498,13691822215),(1499,139103590449316),(1500,1540278906819895303),(1501,140752388227229),(1502,1026919681288339477),(1503,1040457421158785193),(1504,102266461036706),(1505,1697904891965677588),(1507,105015642783906),(1510,6678405983748827086872),(1512,8523224525001905586323),(1515,6789163015433339699335),(1516,1842008533156143110),(1517,391850554667802649),(1518,564556275254159242178469855260),(1519,3911115110478472429574),(1520,841831266569061645923993665542),(1521,6752269525636653154439),(1522,16980418724),(1523,140752388219040),(1524,139103120777376),(1525,549700692219197857197966205078),(1526,8449491593552198967458),(1527,14094753694022032130095),(1528,140754468774084),(1529,1860056473280561207),(1530,1116993323036344440),(1531,1116978479696379925),(1532,1144000077460652053),(1533,1261021641035644935),(1534,1139536614974136489),(1535,1116971880478351369),(1536,1116976830361927800),(1537,127008761045158),(1538,139102717739153),(1540,16980238496),(1541,129669839200694827579785236),(1542,1400667314545934356),(1543,16980590821),(1545,1031448572703572100),(1546,125909249327236),(1547,55617266207344130883035289),(1548,115460939186863923771949118),(1550,12618469210577439219737),(1551,14093884496541143916583),(1553,1031436478075707557),(1558,9335183031808640229538),(1559,1261055726097432583),(1560,127004733988935),(1561,982993305351362778986130325510),(1562,1153048512160194736),(1563,1116971880478416921),(1564,9150292210922579591288),(1565,71946493676245762537683182017566621702),(1566,562997785868541977),(1567,8523413693229625057414),(1568,16711491737),(1569,72241841135667322746634374),(1570,1035927981732978822),(1571,1396207697397170198),(1573,37782842924017846845816876),(1574,14027366532),(1577,117661771554953),(1578,140751985549472),(1580,140754602885277),(1581,101166882300067),(1582,76473007528174002367643798),(1583,127008961519655),(1585,1040455772025315463),(1587,1153060606788083888),(1589,1026919682362253364),(1590,9150648017835143397476),(1591,960734561463161961629331169284),(1592,126037158072189611890327607),(1593,1265544484197007380),(1595,1076487319165960318),(1598,127001042673703),(1599,15436906537),(1600,8523413677836462293154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153434581b309f9 0x1a2e1e780470f6e 0x2f0411a853b0ef1 0x179c15f831906ea) (w 0x6dc1e780470f6e 0x141440f42bf8d16 0x14440234319902a 0x14ee285880a86eb)) (q (w 0x11c15f868b86ea 0x1c840d08c04857f 0x49c06c84710bca 0x4341808ac08db7) (w 0x163c22686db0e7e 0x1bbc3118783079e 0x11c1ba87bb0b22 0x112c06382528db7))) (q (q (w 0x2c7c348849d02a2 0x67c4588c09135a 0x28cc39f832d0eba 0x2d2c5058bb301ea) (w 0xda4353829d0096 0x21ec42386db0f9e 0x1b9433986610c22 0x1eec2c886ef0dce)) (q (w 0xdd43f0880d0f06 0xafc1e782070876 0x1a2c2fa84e9008e 0x14cc56d42bf808e) (w 0x17d433385f51236 0x2eda1bac2bf079e 0xe8416186678372 0x10ec0a1844b065a)))) (q (q (q (w 0x21ec37786110a66 0x50e02385910dce 0x207a345c50b0f79 0xafc1ba850b0ff6) (w 0x41c51746db808e 0x2f9462e8bf10cfe 0x1fdc3a081a30602 0x142c06385f51236)) (q (w 0xa740258bb28cff 0x1bbc308867306d2 0x142c3e8404b8b22 0xcb433f804b0e8b) (w 0x50c06680d91126 0x11c21d86db0b76 0xafc26883cf040e 0xdd434585f506ea))) (q (q (w 0x11dc5d14143808e 0x22144938b03083e 0xafe52385e70f0e 0x1d021bac0eb1341) (w 0x2f722f3c73f0a0a 0x179c1c180d30a0a 0xafc4df4383818e 0x149415484cf0632)) (q (w 0x17d42dc8b790a0a 0x2c6215fc0470286 0x1b0437a8901036e 0x2b4c37283b110ba) (w 0x3d402385f50b22 0xaa41788361104e 0xf3c0a182fb03ee 0x284411a42bf857e))))) (q (q (q (q (w 0x229c017431991d6 0xbdc107843904ee 0x6340c980f50ed6 0x87c0308133025e) (w 0xc640f7828d0ede 0xbe2fa8a3105f6 0xbc3c185050f0d 0x31c45c8382805f)) (q (w 0x16443778623005e 0xbec2dc82bf0bce 0xbe02383cf0286 0x209c107c5110a75) (w 0xf3c023802f021a 0x1df43cc402f8286 0x1f2a13bc1b3036e 0x8c42a88b41183a))) (q (q (w 0xc645e18774857f 0x211c01783cf057e 0x11c21d8a310dca 0x1cfa1c1c5f50286) (w 0x16441c184cf8a22 0x25043514383808e 0xc62282c0c70362 0x17d421d8a31057e)) (q (w 0xf3c2c886e5108e 0xe0c2828047005e 0x83c02384cf0286 0x14443c1402f808e) (w 0x2d046298572857f 0x8c4146855115ba 0x17d42268a310632 0xbc0a18307057e)))) (q (q (q (w 0x11c1078047079e 0xbe1e781430b8e 0x412023c5810b89 0x14543c141058216) (w 0x2c0439941438eda 0x3e4429812c8707 0x71432b43cf887a 0xe1a21ecb8b0586)) (q (w 0x6cc17a450596d6 0xa6c17c4525836a 0x171e24781848a77 0xd5a2f3c5170f35) (w 0x2a9c05243578a4a 0x8d20bac15102ea 0x1f541c3467f84d6 0xce450b818f0a62))) (q (q (w 0xe7c1cd86f48d47 0x2f1c0e783948db7 0x47408b86db05d6 0x20c0cd8174839f) (w 0xcc419e864282eb 0x17a42548780867b 0xa7c15e43958b56 0x15145ad83f2853f)) (q (w 0x3fc42e88d70b22 0x1bd607f865916da 0xcdc16182390719 0x16042cf8c188ed7) (w 0x1df60d28af48ef3 0x3f403283b9107d 0x11e60c984788f03 0x1d1a3fbc1530035)))))) (q (q (q (q (q (w 0x41c5e8483f8a2e 0x254052484f8602 0x21463228a40814b 0x2b2a293c5271055) (w 0x2162328c12d0ca2 0x186c30c88ad108e 0x14cc2aa482b825a 0x2166639813290a7)) (q (w 0x13fa434c33901a2 0x126c57d4873988e 0x194607f8650910b 0x2ff45e085570469) (w 0x155e29985810b5e 0x2522444c0d10bc9 0x160456a48a792f2 0x2a744ae889315da))) (q (q (w 0x28c418c48b98a66 0x22ee27487728633 0xe2a1b1c33d06c5 0xd8c1b388bd84fe) (w 0x22f61b588bc86c7 0x20a20a5c0690295 0x15142b846d18da2 0x173c133854a9183)) (q (w 0x152e17e88f884cf 0x21ca080c10116dd 0x140a439c3b1089e 0x13a410745038b02) (w 0xffc1fe84de91cb 0x1a8e06886a287ff 0x1d02480c50b103d 0x68426049218a16)))) (q (q (q (w 0xcf6067833c924f 0xfca49ac11d05f1 0x33c4bd49419706 0x33e31986350012) (w 0x253627d898309f9 0x24d237ac3690de9 0x30fc3ba493583fe 0xfba4b1c015036e)) (q (w 0x1e6a1f7c1f705f6 0x191a4b3c7bd0a1e 0x1e724bac2890bfa 0xaea4bcc7b106d2) (w 0x18cc0e2860d065e 0x40c0e181ed15be 0x184447a8a0b05c2 0x1ea2081c29d0cc2))) (q (q (w 0x71646181c38a2e 0x165a15dc1a50981 0x2032197c3030bb2 0xcbc3d48515167e) (w 0x236a197c8290fa6 0x48419745d988d2 0x2032197c8010fa6 0x205c1978821038a)) (q (w 0x20820e2c7d31052 0x71440b832f0a22 0x1b9c424897e838b 0x183628581c4865f) (w 0x20043068a951041 0x6c358460d9052 0x2c62461c0170022 0x12844ff85ab0f16))))) (q (q (q (q (w 0x12842f489ff06f2 0x208428687a886f3 0x20824bdc2ff05f6 0x1bf437485910bb2) (w 0x20944bd87bf12fe 0x1f4c290851b06f2 0x71441488010c1a 0xbdc0fb81c2838b)) (q (w 0x10740ab4379822a 0x119c1bc815d07da 0xac42c582f7091e 0x55e08a82f3055e) (w 0x172c0ab886d0da1 0x55c1b08ab282af 0x22ba0abc51d0a42 0x20843e981570a2e))) (q (q (w 0x20320abc7d31322 0x14443d488170b26 0x27ba1bcc5170a16 0x10b458945938a9e) (w 0xde441084690bb3 0x1ea21bcc7d31002 0x183623485151646 0xd842e8885f12fd)) (q (w 0x162c17f82f90f7e 0x48c44784c30ec6 0x1474290851b0d62 0x6e427147639666) (w 0xbfc3df80d90586 0x25fc19d87010c22 0xeac59c82ff0f7e 0x220c3f485871186)))) (q (q (q (w 0x183440687630242 0x2094290851b08d2 0xd8441181c28c1b 0x21245c287bf0242) (w 0x14742c88ab50dce 0x20940e287d31002 0x55c3a1860d1042 0xde43e98801038a)) (q (w 0x18361e484668387 0x225c08d8441104e 0xbc23b1c2fb0552 0x23ac01881ef058e) (w 0x1d8c35889510996 0xaa43c582fb112e 0x7ec2fa8318858f 0x21742e8836105f2))) (q (q (w 0x14843c585910dca 0x205a358c2a90a3a 0x1ea409086b10a1a 0x2cec17942c7858e) (w 0x203418a85f50a66 0x1ac62c782070a26 0xf5c14d8a330919 0x1ab435286110b72)) (q (w 0xf6c1ef86ef092a 0x1644372885d0da2 0xde40e182c70f7e 0x1f4c40081c50b96) (w 0x7dc285881687af 0x1ac43d483d705f2 0x1b9442e85d106c2 0x148416381210b22))))))) (q (q (q (q (q (q (w 0x20040e281570a3a 0x55e1bc81c30fa6 0x70c0ab86af1041 0x55e40084a31002) (w 0x25fa0e1c12105e5 0x15144f341c58a56 0xde62ff8b98858f 0x105c25e43d7827a)) (q (w 0x45417c43db894e 0xfe61fc852e87bf 0x25da20bc47f0035 0xbd42a7845b1366) (w 0x27222dc4fd09fe 0x6144468421009a 0x174100404d826a 0x302a09ac4fd09f6))) (q (q (w 0x1fa2210c6210d26 0xbc402856b02de 0x1ff2246c8d9097e 0x303c3f486a58a22) (w 0x12fc246802f02de 0x303c352416f8b5a 0xbc2d6816f0ad6 0x9e41bf416f891a)) (q (w 0x123601787b886ff 0x93e270824f15cd 0x5ba2b5c02f1005 0x30c4228416f8932) (w 0x8409646ad94ee 0xccc54540218262 0x17453f46b1867e 0xd1c23046d1972a)))) (q (q (q (w 0x28821a3c5830b3e 0x11864f985911586 0x4c4151804515c5 0x118417082e50042) (w 0x1bbc3308a0d0c46 0x21b450940218b22 0xe6c1ce845e88c3 0x1d8e01787cc88bf)) (q (w 0x266a3c5c5ed101d 0x123c53b47e98326 0x71427348018a8a 0xb0c15e81b90af2) (w 0xff457e41c58676 0xcec16f485f87c6 0x6cc0db84fe85bf 0x141c52c878690db))) (q (q (w 0x1e444d181b70366 0x3c1d6488d802a 0x6c427184e10802 0x22343c181b7111f) (w 0x6c459282be911b 0x10d41ea48978f2a 0x1b241b4827687ab 0x6d400c836107be)) (q (w 0x6d60d98015001e 0x13f42a28ab504ed 0x225c0da81b3036e 0x5452c41b58f0e) (w 0x6d413bc1b70366 0x21c424a41b58f0e 0x6d224ac48107bf 0x6d644687310a16))))) (q (q (q (q (w 0x6dc0d8853309c9 0x6dc0d884f889cb 0x13e64b28ab6836f 0x25da3c3c1931641) (w 0x4841d444138826 0x11ac08788ca90e3 0x32c06b8602911b 0x22be0388b56912f)) (q (w 0xd52461c4a913c1 0x141c36a48cb88de 0x129c0cf89cc92cb 0x130e24c84c292f7) (w 0x16c42d985cd09f5 0x17bc57d854d0b02 0x39407686ba8b67 0x260e0758a668b9b))) (q (q (w 0x264603b807d0d75 0x22b451980dd11a1 0x2fe429848d190f6 0x2112298c74b0ed2) (w 0x20c227cc43b09f2 0x26724c9c02f0912 0x122c44a499588da 0x26762b08aac9337)) (q (w 0x164a1b1c60306c5 0x63c43449a1877a 0x229e14e88a690d3 0x12603280490261) (w 0xc9a4dfcc6314e9 0xb7a121c243047a 0x102c22849cd853a 0x65c51c44098812)))) (q (q (q (w 0x5941ac816c832f 0x2c946118aac86b3 0x71426d881493b3 0xe8430888490586) (w 0x164446386ef0dce 0x136e19d80d9105e 0x1b9c30888490389 0x8344f749e18dde)) (q (w 0x128c232420d899a 0x279e2f78a2688cb 0x211c3d089c108ad 0x10cc42b445781fe) (w 0x67c23784bf098a 0x27062a28b068f43 0x1e822c5c58b1541 0x3a40a047a18bee))) (q (q (w 0x5062c18aa081d3 0x16542cb846d061d 0x284613c823493ff 0x117a50bc43718cd) (w 0x117e4e9811f0232 0x5bc4de8c551739 0x10b42198b9c937b 0x123435787c493a7)) (q (w 0x128c25f4a1d8f8a 0x15cc12a8a10943f 0x2662508c31d0aea 0x1742094a2788f6) (w 0x27be26689ef09fa 0x13ec27e805d1229 0x163423e85b69453 0x14d455645b79332)))))) (q (q (q (q (q (w 0xbbe1778130945f 0x17fa518c12108cd 0x1e6a51cc06b00ca 0x1fb428b853313b2) (w 0x1b444bb49d98d16 0x2342024a3b972a 0x99e13385d2811b 0x292520c7ed0f85)) (q (w 0x664438407380e6 0xac408d82f490e3 0xdf62d5837c948f 0x19fa2d5ca390d05) (w 0x13345fe43238646 0xe420183ac94a3 0x1ebc18687488073 0xc74123867e8807))) (q (q (w 0x35401188a08cff 0x263c0c048a19302 0x2606157814f05f2 0x181a4aac955025d) (w 0x181e15482cf05da 0x7ec4da827905f1 0x133451584fe84f3 0xb3a515c4410026)) (q (w 0xb3e154831d05d2 0x175c41a82c51829 0x11042c1800d099a 0x28ac27e40bf817e) (w 0x133405c80bf059e 0x106c08d8976817f 0x4c27f84fd05f2 0xaa405f858d064a)))) (q (q (q (w 0xb2459b42cf899a 0x181c05988350b07 0x26641908325059e 0xaa426680bf0b1a) (w 0x95459b82d2817f 0x8d4167c1db09c2 0x6415484cd03f6 0xb245524607817e)) (q (w 0x2cc13c82f5046a 0x181c05f80190552 0x95416942c9899a 0x9e2303c1db09c2) (w 0xb243038235022e 0xaa42668019017e 0x77c59b89de817f 0x8d422289e88593))) (q (q (w 0x2cdc29b83ed05a6 0x2c0ef84e112ee 0x1e540d88b248c0f 0x7fc303839a9333) (w 0x13f427d89b50366 0x181e05f82a9099a 0xb3e15484cd059d 0x137c2b085630975)) (q (w 0x111423b83e7075a 0xbe423883250b1a 0x26cc02d82ff05fa 0xaa426681ff09fe) (w 0x1fca1f3c607017e 0x15844b589b38a2e 0x1b6c359839909be 0x181c05f84cd07ce))))) (q (q (q (q (w 0x12ea1f3c2cf046a 0x158c2c6801108ee 0x11c4190854f0ac2 0x2cdc17f83ab05a6) (w 0x77c16484e309c2 0x133411a83e70dc6 0xb2616786070552 0x157413c8a4309fd)) (q (w 0xaa426682c903f6 0x1f5456942798c0e 0xec44b58791156a 0x21b44cc84e10ac2) (w 0x6c40d98b170efe 0x1344303854504f2 0x6ce15484cd09d2 0x2e3a13cc9b30d65))) (q (q (w 0x153c00842c98786 0x9e21f3c3990756 0x137c0ef856112d6 0x8d443783e709c6) (w 0x13ec43681fb059e 0x2fc15484ff15e2 0x9e626681b30592 0xeac008886f1901)) (q (w 0xb3c1cd81df09c6 0x133416480bf0552 0x223c0d98279077a 0xbc39e40bf899a) (w 0x9e601787a28367 0x1d92167c4890eb5 0xbc40243e78912 0x181e305890888ef)))) (q (q (q (w 0x90c31484890329 0x182e09e889507c2 0xbe417b82a90629 0x104423a86d28fab) (w 0xe142e985d104c2 0x1b9442e86ef0ce6 0x25fc1fd85b9142a 0x1b9c424833b0b42)) (q (w 0x21b615788aa8ba7 0xd7427e81f31275 0x13340ea8b3715f2 0x142c58b488f860e) (w 0x10e415d48ab8a22 0x1e160d287848577 0x98e170826305c5 0x2a9a484c3bd1119))) (q (q (w 0x118440c49998ef6 0x8f42df4461968a 0xc1240cc33f070a 0x112a182c19f08de) (w 0x23fc172478f8f1e 0x26ce21d80ff11ff 0x130a4f4c14f030d 0x246c2ab44c3887e)) (q (w 0x246e33f8a108aaf 0xea2428c51d10a1 0x100442f43a98332 0xe0614383808803) (w 0x217e40480b50f99 0x209a508c50b1039 0x1fb43e086b50222 0x144457881f7109e)))))))) (q (q (q (q (q (q (q (w 0x75445186d48223 0x1ef410786690dc6 0xd72088c50b0222 0x1b042668c17166e) (w 0x1f2c0ea850b0fa2 0x1f4a088c1110f66 0xd76290851f18e2 0x1f063a480d90f89)) (q (w 0x213e2c88a4f13c1 0xdc1ac824d02d9 0x3d429d86809147 0x2ad456986e706c2) (w 0x14ee21d85910b42 0xe8407a8bab1245 0xec40fb88c715a6 0x2786017879515e2))) (q (q (w 0x121428f8397172d 0x124c42e8a7b0a76 0x1644372884708a2 0xe6c5ca43978876) (w 0x1ae400d80170022 0x13f413481348d73 0x16c44424a2b8ae2 0x136c3a548858bde)) (q (w 0x290e24e8bba89b7 0x139a527c50d1039 0x256e0ea8abb12b6 0x256c196852b0a45) (w 0xdcc4fa45239686 0x31c55d87c092b7 0xa1619f828494a7 0x1a24153861307c1)))) (q (q (q (w 0xa9e07e80f901fe 0x13f2344c4a90b65 0x24662c0891904d2 0x10cc35c85111359) (w 0x1534442824b085a 0x8ae11585ef0b96 0x86c11088670bbd 0x4401a85b10936)) (q (w 0x10b421983ad0016 0x14dc5d581d10aea 0x8ac3b9820f0526 0x10b4212422b8bde) (w 0x68c16f87488d73 0x219e06380d902da 0x8ac2e588ab175d 0x17bc2e588ab13ea))) (q (q (w 0x234a115c22b0952 0x15e4bb801700ae 0x184e3098b970d01 0x13345df81d51825) (w 0xec42a2853a91a7 0x231a29dcaf115ca 0xd741f08bdf028a 0x121420784910a76)) (q (w 0xa842bd843b0d5a 0x217442386e70b76 0x27824fac5910dca 0xe2418089e194a6) (w 0xbc22689f50fb2 0x234c0fc8041002a 0xc0426d49f58016 0x113441887db0712))))) (q (q (q (q (w 0xe5c4f044db805e 0xe241d885450602 0xbc2268af115ca 0x19321c4c4d109d2) (w 0x69c58f86ad0922 0xe5e340884710ba 0x164437386e5090a 0x43ec87d30b42)) (q (w 0xbc26d89f50712 0x54274843b0b1e 0xe5a1c4c1f909a2 0x1b9c372848506ba) (w 0x13a421d85a10b22 0x1a4446343978002 0xa7431b8ba50006 0x198437382d70002))) (q (q (w 0x1b944238b1f0dde 0x276a26dc43b0b22 0xd6404882970872 0x3740cf80770ece) (w 0x231c5d580c70f82 0xf841fa83a3075a 0x136c0d5815b0b4a 0x1b9c3728847163e)) (q (w 0x104005843b0b22 0xb5c000820709a2 0x13a41cb802f104a 0x2c46981f909a2) (w 0x8ac1c482d7053a 0xbc42788308123 0x11440a785c6872f 0xd8410d83b31782)))) (q (q (q (w 0x27345d981b907ae 0x18cc13180f50676 0x1d2c0cd800900ee 0xe5c06c80df019a) (w 0x19cc3308611108e 0x1da42c886ef0dca 0x24441888291326 0xe2416b829d0002)) (q (w 0x13a4115843b005e 0x81c2688041002a 0xf0402b409183f2 0x2f042b885010a6a) (w 0x5440a7854513a6 0x1cd40858253162a 0x36c5ec87530336 0x18145ef88c7018e))) (q (q (w 0x69c29d87b3054a 0x1244326861307c2 0x21743568b1f091e 0x1b9c3728485108e) (w 0x1f143da85a10b22 0x234c04887bf0f8e 0x10ec017844d03f2 0x2c00a84e90456)) (q (w 0x1eaa048c4d10082 0x140412d838b031a 0x151428e885108c2 0x13a41b48b151032) (w 0x184c15185a105ae 0x103c242848f0922 0x13a421d85a10d5a 0x212433982d70002)))))) (q (q (q (q (q (w 0x1b9442e88470dce 0x69e2c886ef0cc2 0x69c129c5170f5d 0x244268822b005e) (w 0x1184119838a834f 0x2354247851d0546 0xda41af8b151032 0x79402c805503fa)) (q (w 0x19cc274822b034e 0x1b9c42486ef0cc2 0x211c42e840f0b42 0xb5c21d85910dca) (w 0x69e017809104a6 0x145c3ce80bf0f35 0xbc42782528467 0x28541f043898466))) (q (q (w 0x99c3408491056e 0x16ec0a286d70356 0x103c0d382330712 0x2124242884710ba) (w 0x16842c886e70dca 0x134402084e90876 0x121c017809104a6 0x1fb2048c22b0122)) (q (w 0x24d441383610ba6 0x1f841a984e9023a 0x66c1838bd6828b 0x35c063875d0e7e) (w 0x2f7c2ff88c701b6 0x1f2c26d82a50fda 0xf84309829b028a 0x144440687e10d06)))) (q (q (q (w 0x121428b804109d2 0x124420785a10dce 0x1b9442e88470d5a 0xbc3f7843b0b22) (w 0x8ac3db835303f2 0x65c35a40918122 0x144456980f516c2 0x282c0cb8c3281b7)) (q (w 0xec408883691732 0xd4c3f6830701b6 0x103c3778661057e 0x1644372884710ba) (w 0xbc3f7822b0f6e 0x14443f0880d0876 0x37c06683d681b7 0xd7c0fb87ca8223))) (q (q (w 0x36a0a2c3530d5a 0x1d740a2819f091e 0x103c04881110912 0x1644372884710ba) (w 0xbc3f7822b0f6e 0x144439f880d0876 0x184c0588bde81b7 0x231c1e5848115a6)) (q (w 0x2c628884850876 0x1b5c1f0849104cd 0x2c45ec80da828b 0x144440687e1028a) (w 0x217421d8847081e 0x164437384850dca 0x1edc01787ef0b42 0x1cfa06dc22b09d2))))) (q (q (q (q (w 0x3d407e8ac10602 0xee45dc8ad30f96 0x1b94423851101b6 0x11341a982bf0b22) (w 0x2f042b840db8876 0x109c04f827b029e 0xf4c0ca8189030a 0x14ac297824306c2)) (q (w 0x122442784490f2e 0x22a4183897f0ba6 0x1bb433e884909a2 0x123c56980f50a2e) (w 0x1b2c0a286290e6e 0x168424287d30c7a 0x103c22884910dce 0x1644372885d108e))) (q (q (w 0x65c36441a78876 0x69c244875516c2 0x30fc4b18737033e 0x3d42668091089a) (w 0x211c228848f15a6 0x36c27485910dca 0x14bc4bf41a78876 0x1b2c3a88beb046e)) (q (w 0x67c31e8489148a 0x1db43d482330f3a 0x124424281a70e66 0x133426885a1081e) (w 0x2174373884901b6 0x123c56980f50a2e 0x1b94423843b08a2 0x30fc3ed41a78b22)))) (q (q (q (w 0x2b4c02181a70f62 0x113428b83b91772 0x1334048822b0876 0x1b94423800501b6) (w 0xee456940058b22 0x1f4a002c00501fa 0x2c20d3c7a9187e 0x168437388c70722)) (q (w 0x1b9442e8847081e 0x512058c43b0b22 0x8cc61f800117b2 0x11340d380b101b2) (w 0x103c28b84cd09d2 0x10ec372885d108e 0x1bd42c885a1090a 0x1b9400280db0122))) (q (q (w 0x32c1bc41ab8b22 0x2f0c1d980d70487 0x1ec461f87db156e 0x145c0d588290ff2) (w 0x11342c886e5108e 0x1334048822b0876 0x2eca0d5c00501b6 0x882133c29d0676)) (q (w 0x223c27080350aca 0x13345df81d511a6 0x98c42a83d284f7 0x2e6431983b30812) (w 0x37c06685ff0012 0x1f1c14e884f0892 0x13a421d802f04f6 0x1b9442386ef0cc2))))))) (q (q (q (q (q (q (w 0x22ac2c886ed0cfa 0xade28b87b11052 0x6241bcc98f1351 0x27c2478977033e) (w 0x98c0ca845101ea 0xd8419384070766 0x8e43138b990c66 0x9c2ff800904ce)) (q (w 0x273419d80df019a 0x1f1c244829d109e 0x30fc3ed82b7060e 0x10ec414874b0f62) (w 0x1334268809109d2 0x1984339813d000a 0x1b9442386ef0c22 0x8ac06d81ab0b22))) (q (q (w 0x1b7a013c517089a 0xd7c00f848f032e 0x185c3a9800301c2 0x51424481110c6e) (w 0x4f4183835d0162 0x103c28b86ef0cc2 0x10ec372885d108e 0x164437385a1090a)) (q (w 0x4144fc426785ae 0x3841af801f091e 0x18dc30b87530006 0x51406384890222) (w 0x99c13d835d0162 0x198409e84e9005e 0x211c20785170dde 0x121421d86e510ba)))) (q (q (q (w 0x6d42c886e70b42 0x7c469410585ae 0x174c50587350c0a 0x4143a18369028a) (w 0x1bbc330813d09d2 0x1b9442e8847081e 0x16442d084850876 0x7c0cb86b2820b)) (q (w 0x282c247875101c2 0xd7c24481110c2e 0x1ea4058814506d2 0x4f427481050e66) (w 0x103c28b86ef0cc2 0x10ec372885d108e 0x3862c885a1090a 0x1cdc3d988a904f5))) (q (q (w 0x2c40888233187e 0x11340da80e1034e 0x145c26684e9005e 0x1b9442e8847081e) (w 0x24401385910876 0x1606d81ab000a 0x512013c30704f5 0x53c5f640e19726)) (q (w 0x96c43381670072 0x12c0f6832d0572 0x1bbc33084d11206 0x1d9c063829d033e) (w 0x37c004863301ba 0x3841d188c7019a 0x1f645dc851709b6 0x244266844d187e))))) (q (q (q (q (w 0x211c58f882510ba 0x20c421d85910dca 0x94c01387c509d2 0x1fd411580db0f2a) (w 0x1d22004c02f000a 0x164437280090dea 0x30fc3ec822b1062 0x36c266844d04a6)) (q (w 0x1601780050122 0x19a40d18bd70da9 0x7c3af8741060e 0x31c2448bd90d16) (w 0xc05884db0c0a 0x83c28b87731772 0x38431b86ef0cc2 0x103c40b84850fca))) (q (q (w 0x1644372884710ba 0x24040178a110876 0xe115850b000a 0x1f4026814d0da9) (w 0x1d345f18b05013e 0xd9430588b7021a 0x31c240836106d6 0xc0442785d312fe)) (q (w 0x168424287410336 0x1b94423885d081e 0x12243af87e5102e 0xc3a285230d16) (w 0x1b9c424877310f6 0x284421d820f0b22 0x142c1158901005e 0x3f40584009800a)))) (q (q (q (w 0x1a2c00480d90842 0x205c00187450a46 0x83c3b9843b0a16 0x1b9c424887b0dda) (w 0x24040178a110b22 0x2772001c22b000a 0x118c36440058452 0x26b2004c39b073a)) (q (w 0x1ff200fc433085a 0x3ec5ec404b805e 0x21fa026c1330262 0x1ac032860517b2) (w 0x14f4202404d809a 0x46c306408f811e 0xd1443140918026 0xda45268b148163))) (q (q (w 0x313451540db831e 0x2aac26681df03aa 0x103424b40dd955a 0x211c55b8b4b08a6) (w 0x2ada07ec0ff0cb2 0x41627884ef153e 0x1a603480d7025d 0x1b640a3805308c9)) (q (w 0x43c446846b033e 0x51621c8a708223 0x1ffa0d3c4a30ef9 0x66c50f41ab805e) (w 0x99e0d584690be6 0x9ee2198be91745 0x9ec2d68c0f041d 0x99c40d85f50982)))))) (q (q (q (q (q (w 0x99e0d5819b0946 0x16241578ba70469 0xade1d7840484f7 0xae650889a90fdd) (w 0xd1621d869714b5 0x1f041a283d1025d 0x1a843118749117e 0x20c21aec43b14b6)) (q (w 0x207432f868f0d12 0x17dc3e0835d0842 0x1f644d1880701fe 0xc3418483030f8a) (w 0x1e543d789a70806 0xe262378ad086bb 0x5e419689c3014d 0x10d4044866302d6))) (q (q (w 0x63c5d087290ece 0x129c063818d0326 0x18644a48131093a 0x3fc0388b0d0cd6) (w 0x20c41b483890e92 0x5ae1ae848f0952 0x23da1c5c50f1039 0x26fc4d4809503fa)) (q (w 0x64c1d8872914ea 0x1a7c0988ab7031a 0x133407f82d70c42 0x13f42a28b1483fb) (w 0xb84172857903ca 0x13340fe865f0e16 0x17ec07f83690b96 0x143c038843b103a)))) (q (q (q (w 0x81c568846f0e92 0xd720b5c16b06ba 0x1c7451d41fd8a2a 0xd74287881d0723) (w 0x204c0b58831089a 0x7f4409416b83fa 0x5ac4d1880683fb 0x7f405f838a82d7)) (q (w 0xd740b587d9143a 0x203c2c2887883fb 0xe2e1c5835c872f 0x290c5d085350489) (w 0xd7410385f70872 0x7f41c584cd056a 0x13f417683a88747 0x17dc4d3854f0496))) (q (q (w 0x1d9c1d1842f094e 0x1e540c9818f0e52 0x5ac3ec83890e92 0x228a0b5c38b099a) (w 0x7843b3803b0336 0x2ab40dc825110d2 0x21ec22583a1077e 0xe2c0b581330c36)) (q (w 0x10ec1ae8071040e 0x36415a8469100e 0x17ec0fe83890e92 0x8220b5cad106ba) (w 0x116a0fec6610ce6 0xc416420983ee 0x12b42ef435d82d6 0x9c508438b8b62))))) (q (q (q (q (w 0x20b2013c7950fde 0x201c01383a3932a 0xaa417a402786ba 0xe8c013825287a3) (w 0x10aa013c35d100e 0x2c52129c481090a 0x1f1c1d1c5450b42 0xec451a85010807)) (q (w 0x287434c870708aa 0x1a842de8a9a8813 0x71c2bd845509ba 0xd9c51082630766) (w 0x18bc31a83e10446 0x225c5ec848515be 0x26ec24080cb01ae 0x3fc3da87bf1256))) (q (q (w 0x1ecc065ca1d0f76 0x71e350866109d2 0x17dc2b989e70805 0x64c38b8439052e) (w 0x188c38581c70092 0x21ec50e86a10d3e 0x3fc0f284090d7a 0x198406540498f66)) (q (w 0x15142d08b150e1a 0xec451a85010f8e 0x287402484551772 0x102435e887b09d2) (w 0x1263d980ff03ca 0x49c103830f134d 0x71e27487588197 0x1964423869b05c1)))) (q (q (q (w 0x24943ef859886cf 0x100e39a8a1d0ea6 0x2c52204c5850f15 0x26cc33084ed0e1a) (w 0x3fc21d810505ca 0x2f64210410586d2 0x1c3407083b9081b 0x112632f8661090a)) (q (w 0xb940f289a90091 0x81c3da83b10892 0x124c1b480ff0876 0x168408287bd0c1e) (w 0x1263df87b3143a 0x38458a82a307d1 0x1214385881905c2 0x1a7c33586f70cc2))) (q (q (w 0x11541b389b30d42 0xda424981050092 0x28743da85a10c1e 0x1cd407f87bf0876) (w 0x1a22024c7b30f42 0x38602487c70ee2 0x190c2ff88970049 0xa8c16c88190c7e)) (q (w 0x7a42758681054a 0x96424887b03d6 0xd842bd89c109e9 0x256216cc2e505c6) (w 0xb6401285790b3e 0x188c36280e10f7a 0x1a6434e86730cc2 0x28743da8ab70d42))))))))) (q (q (q (q (q (q (q (q (w 0x3fc3df843b0bee 0x1f1c3d987a10e6a 0x12cc47140258092 0x17ac46d854d146a) (w 0xec40e387bd0b66 0x1f1c01285f70ee2 0x962fb86bf0092 0x68429a88570981)) (q (w 0x10e412284390bee 0x12626680250bee 0x14d414c8c351739 0x133452182450a6e) (w 0x93c5ae816c81c3 0x27bc2b18aad0aaa 0x100c0cd80e10866 0x29140248717050e))) (q (q (w 0x1e8428a87bb099a 0x943cd85f7089a 0x12401289668093 0x1e6c3d087350196) (w 0x268c3dc4025804a 0x225c3214025804a 0x2d3c4e78a748093 0x11ec159858c8197)) (q (w 0x942f387c281c3 0x9400187c2838f 0xa660128a40849f 0xa62159c087130d) (w 0x24cc17c429989a2 0x8d4220811b0562 0x1dc40eb81d10dbe 0xd8413d8a368237)))) (q (q (q (w 0x46c59287c5156a 0x2b941368c030a8a 0x7dc14c87bb099a 0x1f1c12787b90ee2) (w 0x8ca08dc0250f86 0x1eec01287c305ae 0x46c3cd85130236 0x31aa08dc0250f86)) (q (w 0x772119c2d70466 0x29fc3f641dd806a 0x46c0fb80250f86 0x9411987c28237) (w 0xe412c411b8236 0x9434587c28467 0x12fa08dc11b049f 0xc3dc84a108d6))) (q (q (w 0x67c2f780250f86 0x9b6244875284b3 0x12342fa846b1379 0x43c1a388f08533) (w 0x128c25e89d3087e 0xda42c886e510ba 0x943e1811b0f66 0x1f1413682590f8e)) (q (w 0xc3dc42598532 0x943e1825904db 0x11ac1364259833e 0x96612c80250f86) (w 0xa5c47981930e2d 0x1cd408d87b304fa 0x2762136c1c704b2 0x1bbc339826d0ede))))) (q (q (q (q (w 0x9b601287c30b22 0x15f407d847517c1 0x23cc46a82e50252 0x2834428846104ca) (w 0x1b4a14cc41106d2 0xa6411284850902 0x217440c88370822 0x19cc330887b1092)) (q (w 0x2ad437786e70dca 0x9b43e285a10b22 0x1ecc3da87bf06d2 0x1cd401287c30236) (w 0x9612784e904b2 0x93c01286890f8d 0x2fea012c771038e 0x1f4074411b81f6))) (q (q (w 0x1c4c087845f0622 0x71e2fa870481d3 0xaf2112c4a517cd 0x93e14e83391102) (w 0x96624d84a51005 0x18ea136c4cd1551 0xa662d382a306da 0x6640c3815f14f9)) (q (w 0x17d425d415f812e 0xc460858ace85b3 0xd1e24e84a71359 0xdb625784ab1359) (w 0x1a051c0a30849 0x14c0514007885e 0xfa604483468147 0x8d435a85b502a5)))) (q (q (q (w 0x26404b8095135a 0x20c04480870f06 0x13c003415387d2 0x53411a89ad0d6a) (w 0x61c4f4818902a2 0x21c0cc878302a6 0x1e1f480830112 0x9ac051842f0151)) (q (w 0x2ebc5e3823506fe 0x10341f040a38f06 0x15142e8870b090a 0x183c2178491084a) (w 0x1ff401788130b42 0x3d4188811f0e7e 0x28c11887ab11ee 0xd843f0880d080e))) (q (q (w 0x2ebc40a8bc70f9e 0x290a020c0410f06 0x10e400188110bee 0x47c3fe8089135a) (w 0x1044d681510306 0xfa404180890332 0x412020c087000e 0xbc40980a38b42)) (q (w 0x25dc28187f6820b 0x19fc1bf80a9085e 0x272c03f8a6f0692 0x2f605e80830112) (w 0x2f40a9c309134d 0x1ad43c181051016 0xc4088bbd0106 0x1ff440a87cf0e7e)))))) (q (q (q (q (q (w 0x17441328850817b 0x19c437f870b1032 0xb9415181050842 0x124c05e8c0d05c2) (w 0xbc40985a10c1e 0xc4408c873f0ffa 0x265c0a6818301ea 0x20c0cc80410d6a)) (q (w 0x2f1c3e7836107d2 0x21c0038baf102a 0xc9423f40418f06 0x26b411a86b50886) (w 0x26404b809502ee 0x20c1f480070082 0x1e3c180870112 0x1e0c11a831d02d1))) (q (q (w 0x10604b80070332 0x174450c84111895 0x19cc42e8385106e 0x28fa05ec7010dee) (w 0x20dc2e881058822 0x124c5c488388233 0x204444187fd147e 0x1ba446e802b0b22)) (q (w 0x464383870913fa 0xaf42be80bd12fe 0x12143f0880d1086 0x1744082897e817b) (w 0x184442e8701106e 0x2f416141058c9e 0x1f844068485020a 0x204c2cf832d017b)))) (q (q (q (w 0x233c3fb8169102a 0x11cc02082371286 0x5340038199135a 0x31c0bf809906c2) (w 0x94071873f0172 0x95415b404181ce 0x10d40b4831d046a 0x1c0cc87830082)) (q (w 0x23b2020c097029a 0x59205cc61103fa 0x53400381990082 0x29c21a83468083) (w 0x1040c181690cfe 0x53400381990f06 0x2ce05981648083 0x53400381990082))) (q (q (w 0x1c0cc80b28083 0x6ec3c740b3829a 0x20dc1c9864d16d6 0x211c42e8451081e) (w 0x271422541198876 0x46437b868d12fe 0x1f3c17983030f4a 0x168430788110902)) (q (w 0xfd421a843b0006 0x12a41a387fd102a 0x38c05b873f0946 0x944098165018e) (w 0x123c04b893b069a 0x203405981850302 0x1c0cc87e10f06 0xcb4020814d015a))))) (q (q (q (q (w 0x1c0cc814d02d2 0x23c07983588083 0xd1c21c8073075e 0x10435a80070332) (w 0x1012020c5b9056a 0xdb41d784370a72 0x104409802f0ffa 0xd744034041800e)) (q (w 0x2ce24e88f0815b 0x289205bc661141d 0x1c7c2c880d300da 0x2022036c7a30eb6) (w 0xc3ad40e38006 0x14402782f682ff 0x9e0138748809f 0x844079801314b1))) (q (q (w 0x4ec2668b370076 0x4c621813483fb 0xec0f080f30452 0x13340fe8b37099a) (w 0x133422685830276 0x3cc23487cc81e7 0x25fc32982c281e7 0x138412a8256826b)) (q (w 0x30b454e41fd9076 0x1d8c3ba89ff14a2 0x243a118c3f70be2 0x312c15386b10506) (w 0x28b41d384810f1a 0x19c4225840f117a 0x21ec242884710ba 0x4cc30d86190c42)))) (q (q (q (w 0x272212bc0710876 0x9ae2a882351276 0x6340c789ef0eaa 0x269c07985f70eea) (w 0x1cdc23484cd1552 0x27ba141cad108de 0x95c4b9819b04d6 0x1f4c3ba80010506)) (q (w 0xad407985f70f3a 0x1f6c4d3830f1552 0x8c43ec84cd1652 0x11bc39b84690f9a) (w 0x28a42b940f395a2 0x9ae01f8c4c84af 0x29da12bc4b904ad 0xecc249854511c2))) (q (q (w 0x1b1c0cd864113de 0x14643aa84850902 0x17dc59487db0912 0x1f3421d80f3040e) (w 0x1344274858f08d2 0x2b443e98001099a 0x822079c2310fb2 0x1afc2b48c5b04f6)) (q (w 0x8262668a450606 0x8c62f88ac51171 0x4d2104c2091645 0xeac00841358b42) (w 0xa0e2bc897e84f7 0x25fa153c41b0a51 0x16d42eb42b78ca6 0x1da449281348623))))))) (q (q (q (q (q (q (w 0xd6209ac0250676 0x122409a434d8336 0xdc01d846f069a 0x231429585370372) (w 0x2ca405f8aad077e 0xde118816b099a 0xee270826b0489 0x11a425c856313dd)) (q (w 0xba418841358bee 0x8b420f84ff0022 0xd6426089ef0826 0x91600580bf099a) (w 0x1be2135c19b0459 0x9ec2a7857304fa 0x2fc012859f0b6a 0xfb429489a88623))) (q (q (w 0x2b24195844505d2 0x9140c6826b0622 0x14ac01c89a70462 0x2c00682af16ba) (w 0x289c09a8535075a 0x17dc01d8537046a 0x11a413b8a45017e 0x8c40b58037099a)) (q (w 0x2b9201bc0f315a2 0xde07980370412 0xe6123824d0431 0xee5d8892f0895) (w 0xc3a079cc2f0879 0xcfc3224135856a 0x8c614182bc8413 0x1a5434986110dfe)))) (q (q (q (w 0x266425e42458676 0x1d6a123c4a30242 0x262c13c424d805e 0xa0e5ec8b8684d7) (w 0x14a41f1842d1221 0xc46244898885d3 0x29ac24789ed14ed 0x16042c380b30022)) (q (w 0x140427f85450a9e 0xa9c174432b8336 0x104c19542a78bee 0x3d40cd898b0876) (w 0x17dc4d382ed0016 0xc42174c121006e 0x492174c2e9006e 0x165c2ca89a3026e))) (q (q (w 0xcfe005800d0bee 0xba601b82e914b9 0x5ac4d1802f1315 0x9e2174c03705d2) (w 0x25744d1833f0606 0x10ec1958750869b 0x268c15387a30912 0x2c07a80370b2a)) (q (w 0x5ac18185f705da 0xcae4d382e9069a 0x128c2448ad90ea9 0x1e74620812508d2) (w 0xba41a6816b0656 0x496005800d0bee 0xbb41538a350f61 0xd342cb85950d7e))))) (q (q (q (q (w 0x49400585f7006e 0x28d44c642e9867e 0xbb44c5802f054e 0xdc2cb85951346) (w 0x17dc19f81250016 0x16044d2412585d2 0x2452174cb290a9a 0x11742b9850100b2)) (q (w 0x10b420b432b8966 0x245405d857312de 0xa9a05dc0590d92 0x2ec28042a780b6) (w 0x12243aa40bb8656 0x13643c7432b8336 0x2ec401d833b048a 0x24bc21d87cf004a))) (q (q (w 0x23c0be89528077 0x2cc55f843314d6 0xec24487551276 0x2ec2a785510656) (w 0x165c2ca83af054e 0x4942c085890b0e 0x5ac3e680370eea 0x26fa05dc5f70ec6)) (q (w 0x1654153803b0612 0x269c0b585f7006e 0x268c3e687630176 0x24d41cf40bb8712) (w 0x4942dc82a709fe 0x165417682eb05ce 0x9aa092c0370bee 0x45c092417d805e)))) (q (q (q (w 0xc0c4d1817d02d6 0x2ee05d89a7006e 0x15e45f785e11279 0x1c1c30880f3057a) (w 0x233434a866d0c36 0x1ea43cf87a516f6 0x3ce19d80d90f46 0x26b400f890d06e5)) (q (w 0x1cbc28a85810bba 0x24f4594854d110a 0x5a2092c5f7006e 0x10e4043847b1236) (w 0x1ce411b8721017a 0xcec06c8361178e 0x2f60cd84810b42 0x29dc04786010e0d))) (q (q (w 0x13042a2848f068e 0x8ba047c19b0496 0x66c219801f068e 0x1bdc1508118845f) (w 0x14ac263897f1622 0xc84222840511f6 0x198c0b4800d007a 0x53c4c080070082)) (q (w 0xd1c49181fb046a 0x290c047848f094e 0x66c05e822f0982 0xcec06c87e1101a) (w 0x12042d083110876 0x3cc4c58125090a 0xc0c0be816b004a 0x17dc4b580bb134e)))))) (q (q (q (q (q (w 0x5ac0798515006e 0x25ac012803702fa 0x268c4d383030bee 0x1ccc01b8b00800f) (w 0x1c4d383031082 0xdc4d383030286 0x1d8c01d816a800f 0xdc09389a30f9a)) (q (w 0x14543ce400d800e 0x1f3c00688bf0077 0x362fb8007006e 0x3439b8c410075) (w 0x1e01b80070f9e 0xd742378c3d0e95 0x1c0a98025005e 0xf72006cad11012))) (q (q (w 0x137c2708a271096 0x15442b082351276 0x31c5fc84cd1552 0x16544c6820d0f32) (w 0x343d8859b0616 0x21cc1528392806f 0x211c22b844b156e 0x186c30c848110f6)) (q (w 0x133401b8949181a 0xd7421d8829131a 0x3fc00687b1005e 0xc2c3a580071012) (w 0x66c0c340378b36 0x28bc513884a8077 0x154463b82351276 0x20544f784cd1552)))) (q (q (q (w 0x63421c8a430a2a 0x17dc09880c70e56 0x1e64038894908f2 0x115435086230a62) (w 0x1ec440480ff0876 0xf60938007001a 0xd74242848114ad 0xf440483b3005e)) (q (w 0x1a412189488083 0x10441c86a10c46 0x3fc01e83b30772 0xd7441482d70002) (w 0x343d88809005e 0x11bc3a5403d800e 0x3f201bc037007a 0x18640dd84850902))) (q (q (w 0xb5c00088af114e 0x3fc017835d0876 0x2024414874b01b2 0x343d88037004a) (w 0xa74483400d800e 0x361c4800c806f 0x300a01ec5f11171 0x268c006404183e6)) (q (w 0x1a6017835c801b 0x181a047cc410e79 0x300c1d887ab091e 0x40a05dc2d709fe) (w 0x1a14336870717de 0xa7416b800102b6 0xda42d0833b0876 0x134c15b88ec817b))))) (q (q (q (q (w 0xcec2d080bd09aa 0x124c383835e817b 0x1aac0d68b9902b6 0x168405e85190d8e) (w 0x31043a18689001a 0xb5c00084e90b1e 0x54c01281b5040e 0x23e047843b000e)) (q (w 0x23c0b58c410365 0x88c51f408f9346 0x2c542df84810da6 0x21744248485081e) (w 0x13a4335866d108e 0x1c26882d70002 0x276a05ec5a10876 0x10e42a78c430196))) (q (q (w 0xa1c0c6870f13de 0x2f41c2838704fa 0x23c399874305ae 0xda44d1873d0bee) (w 0x1334594800d000e 0x12741928a98817b 0x2d9402a81830302 0x4c05d82ab144e)) (q (w 0x27bc2a88c43046a 0x2f41a0872d0336 0x3418785a104da 0x268c59489a70e7a) (w 0x1c16b84cd0bee 0x4e3a4808f036a 0x4e009808f0705 0x4e00986af0365)))) (q (q (q (w 0x15600383690019 0xb6a047c46f097d 0x2c2402a40bb8ab2 0x9fc293852e80ab) (w 0x193436986cf0446 0x174423a83fb0822 0x1c3450a85bf06be 0x42d080b90e02)) (q (w 0x2e619d829d05ae 0x1ca009c3890025 0xda405c4073833a 0x2f627b83be8173) (w 0x204a05cc5b90171 0x12c41be40cb8096 0x1d6c1a080da81e7 0x3fc1c040db8b42))) (q (q (w 0xf7a07ec7fd0e42 0x317c55b41038822 0x1c2433088dd05ca 0x3fc1b48b150e1a) (w 0x1c3208cc0070026 0xda458a8119016e 0x2de003801301fe 0x36a08cc19b02cd)) (q (w 0x8d45138119016e 0x9dc00385450aa2 0x2ca400685a104da 0x133400989a70b06) (w 0x95c4f740b7804a 0x17dc266800705ae 0x13842ed83be81b7 0x310c05b800b058a)))))))) (q (q (q (q (q (w 0xc2445c816b01b6 0x1c16b89a70bee 0x2de56884cd004a 0x2da05ec4cd0179) (w 0x288c57140b79346 0x28b445e8a0d12da 0x433986610c46 0xc7a06dc36905ae)) (q (w 0x92c488891b0646 0x342a68ae913ce 0x69415d848f0c1e 0x16e400980070872) (w 0x2ee414141198bee 0x211c2408b7b156e 0x186c30c887b090a 0x49621d82d70002))) (q (q (w 0xc243a881190e29 0x11e428a89a704ee 0x2f6c07f8025024a 0x4660038013074a) (w 0xa6c06381b916cd 0x1a045bd84dd142a 0x10ec43d86bd1092 0x147c290851b074a)) (q (w 0x123c3c2800c824b 0x11e441c8b150e4a 0x49430d86990e0e 0x464290851d0ec2) (w 0x16e401283a517b6 0x466003801301fe 0x46428a81530f45 0x22fc3d14119804a)))) (q (q (q (w 0x5ac2f9802f0a2a 0x9208cc0250232 0x17dc174412582a6 0x3f42478af28287) (w 0x341b4860f0336 0x12243ae85f70286 0xbc1ae8013000e 0x4643fe81250f4a)) (q (w 0x62a05bc9a3016e 0xa7447a82e306c2 0x466140863e81fb 0x97430d80cf03d9) (w 0x40c7824f11a2 0x15a067c0d905ae 0x14e43608803093a 0x66c56d86eb1812))) (q (q (w 0x3d407d80cf049a 0xda435388d5141a 0x17cc135898b074a 0x1ff43bf829d09d2) (w 0x1c05b8013005e 0x93402086ea80af 0x20f41968865008e 0x17cc13580d9119a)) (q (w 0x2dc01787fd0efe 0x196c43d88ad0026 0xe54006404180ae 0x106017877f0082) (w 0x216c1be853f04b1 0x303a02bc5f30efe 0x107c067c56b0b5a 0x1042f984b713de))))) (q (q (q (q (w 0x33e0678040824b 0x107420d8b4d01f9 0x79421180fc829f 0x19640a789a909f6) (w 0x171419688450c9e 0x133400382d701c2 0x38600980b7056a 0x157427e81f3061d)) (q (w 0x33c07085af046a 0x1dfc00382d7024a 0x13342f9820b0b2e 0x2dc15a802f0082) (w 0x1de2067c013024e 0xcb44fe83690e0e 0x17242e082110742 0x14fc05e8ae7155a))) (q (q (w 0x82c02b800d019e 0xbc06c84cd000e 0x17cc2cb80b7056a 0x236423480410026) (w 0x15e5a989028083 0x2f62d08b350d4d 0x5aa067c4f90f45 0x3f602080e18912)) (q (w 0x41433687011031 0x121424088ad0c22 0xcec16b8001108a 0x32082c3690b42) (w 0x17dc1c889ef0746 0x1c7c0d2864f10ba 0x211432a86210bca 0x1c02088070676)))) (q (q (q (w 0x1d6c00980b701b2 0x3207ec0fd1346 0x15cc4f385450ba2 0x17dc14b843900aa) (w 0x262c41e87a30aee 0x179438f80fd0ffa 0x195442e86210d26 0x1c06c88450c9e)) (q (w 0x201c05b833b0026 0x5aa02ac0411346 0x1a4c1e640418082 0x1a042bf86230d32) (w 0x147c06c843b0d0a 0x2dc00380ff053a 0x25fa07ec01300aa 0x98442486d307f6))) (q (w 0x2f432d84910926 0xcec539868f0c1e 0x168407f82d70002 0x4c00380b709d2) (w 0x10400685a101fa 0x3c14300aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,991319),(2,138551150108828),(3,2040039),(4,534855082711522775972787028022),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,6752210975541687255068),(15,125358957011044),(16,2454434025279744289544588295872534),(18,1474612),(19,138550612819992),(22,129659803073003585993244677),(23,2072663),(27,1387177408398270484),(28,851281496253997222),(29,999903581418242190),(30,139104932896936),(35,140754468757692),(36,262463237744553761984097722374),(37,139103523487844),(38,15090697696477651927065),(39,855785096552194183),(43,421971238626584755520611908643265645445126),(47,7305658333200229924999),(49,10330361342607443001351),(52,1015895),(54,529889117454599307952109387801),(57,936832844864520327),(70,8707800064226497896581),(71,1153058408703983769),(72,69521425950599287018021011),(73,67102983767830900373586054),(81,4686036001306335174681),(82,7674566190327542120583),(86,16913186940),(87,1270064574820999191),(88,11363757328498918924313),(89,137453652033693),(90,1441221703773904944),(92,4686036000754431860777),(93,1153061707843231934),(95,127008962437301),(96,828755251175686193),(101,125358687879268),(103,529889114281380988619269144601),(109,8782597832933994600581943831822361),(110,8781713155606768435381),(112,16913473565),(113,139652339056761),(116,337598493947179032295618056262378392363161),(120,85772108734599),(121,1153061709319692450),(128,14647106643980540108804),(129,33551602631941034418470978),(130,38388006936219443458908185),(132,65289927187903518518485139),(136,968387181931675801),(137,8191327264457945718919),(140,14610298719827592052753),(141,1261038133911388167),(154,833265997897203765),(158,548888),(160,16846086297),(162,788217905452007564),(165,10330361346456203501573),(170,1153061706836607121),(171,7181353014),(173,15385134050509878386741),(174,126457663250599),(175,67103057689934427164221585),(181,16913473660),(183,1153060607526371543),(184,136354743648359),(185,7674705805214861066376),(186,5792975780109901430917),(189,1130504673687797908),(191,117658214146076),(203,122056328028307),(211,139102650605713),(212,218259904036963),(213,139103657705574),(215,22817562677),(217,139102583455768),(218,1335320),(219,15369609379),(225,968378385838825650),(226,114859317089171251877290004),(227,139104194699472),(228,10773348927599370633253),(229,10773348923201055662084),(231,69822513563232643302219912),(236,828761848849604741),(238,1062975417751773317),(240,810742502202318980),(241,1026913084218744856),(254,69219341880469543971930260),(256,819750800968704134),(257,1035923583082487942),(258,1035927981531652230),(260,15089999660526044921902),(263,15436906617),(274,140754602811552),(275,9445872503453977575592),(277,2089081),(278,138551150149788),(280,114859316620748507757060116),(281,8707750515283405938852),(282,102266259734690),(287,762659319474222659128772468740),(291,7969961814378463502469),(293,140753461969069),(294,139102583488540),(297,4612163444523345133584),(305,767611684168060962188527058950),(307,139103657238630),(309,1139536064412975190),(310,127008962420909),(314,140751985574041),(316,139102583586856),(317,1031444175261311109),(322,1441220603255398417),(325,837766848812695697),(327,936844940499099784),(332,15385156547615750807578),(335,1387141674538803220),(345,7674624745370176069774),(348,1135015968889602169),(349,140752387809425),(351,15302156409),(352,136354877866025),(355,8818115676067049373728),(356,1040455773166428295),(357,57732997103667068974366868),(358,828762948495523990),(359,117658214178902),(364,139103120851152),(367,563016477431971876),(375,544953148775776264),(386,136901479833736),(393,1116994424628510761),(396,1153060604975890594),(397,126941712344346214680379418),(403,66524480405536),(404,26297162157915840696205332),(407,1697925787183579189),(414,262463237855234218180017823750),(418,463918594938552340),(425,15302197369),(426,1153058408301519001),(427,1040432681274671254),(428,76168968238295280820322444),(429,136354408792184),(430,16912449623),(431,1720444885033271351),(433,53171269930239331421684263434072408068),(435,15237402456538739040278),(441,1148522920622260386),(442,6789217066326523355289),(444,8523427199631467085967),(448,279245718563242001),(452,2039961),(453,140754602909886),(455,80273342496835),(459,1153061704688918678),(460,887298196832829572),(461,896305396087570564),(462,950348591616016516),(463,124804368744580),(468,67102135271651103778979985),(470,13691822212),(471,15302434948),(477,3800421137435417001991),(482,126458200178887),(483,918843738142515350),(484,126457663250566),(487,3468379716618840866835),(488,828762948898177174),(490,999917878290653329),(491,37782842923994754416951300),(492,544953148775776276),(493,972891331717496982),(496,15053020595190753755202),(498,923326993851793540),(499,136349911851128),(501,932334193106534532),(503,1040435979809628329),(504,986377388634980484),(505,13909236883231651323929),(508,1639370194458026028),(511,125909249695949),(512,9371981930071911170222),(516,140204444147891),(519,115465033918169381509677135),(522,1153060608197230779),(524,117661570228367),(528,1932092070575652884),(533,32039854998555396720312336),(542,6247244631740855176926266120110086),(556,16711606441),(559,8523395679932774629508),(571,139104865665144),(572,153933305790481),(577,67102135271651103980306574),(586,37782843000590036969816130),(609,120411020517511),(613,824258248953725061),(615,125354527105048),(626,139103590449315),(636,3210048753788418170905),(642,122113314269300151577575456),(658,101167352012950),(662,1711436586065633325),(663,1639370194458083372),(672,1955571067137260986388),(673,9445868003702573760684),(677,824258247879999636),(683,9445872514449094074537),(685,140751984648225),(687,1144045712428351662),(693,1139530566855147724),(695,1878038432035807257),(709,14429872281),(713,127008962633926),(718,16711876792),(721,208915598770235),(724,140754602811582),(725,262470492037476332790977019913),(731,9372081020809457844379),(737,139653412798505),(742,7896021699202881994838),(745,113945944534679554886189109),(748,136904097595599),(752,17114652855),(754,153933305774097),(757,17114800312),(764,1751936540138848260),(766,1751958533056086060),(769,1823994134176776196),(771,4686022485559650861111),(772,16711590041),(775,4686035996358532849689),(776,3547445),(778,3318029),(782,126459138850857),(784,3514649),(785,3547417),(786,3186971),(790,3252517),(792,3186983),(796,972895730905178272),(798,14352044320389790793794),(799,1783483730447679532),(800,14499618272979467206722),(801,1819512527466643500),(802,1842030525603495980),(806,14942340130748496445506),(808,26296350433634148407255060),(811,51177427936563469212387987540404125700),(812,3383607),(814,3137847),(816,3547447),(817,923324245609709713),(818,1837528577726857282),(819,139103590449189),(820,1031423831812808851),(825,3547457),(826,792721505079361672),(829,3481929),(831,105016045478050),(833,14610298737421724516418),(835,7563957791726800871560),(839,11437553330685045284889),(841,3514709),(849,792374722761754633654071697433),(850,125358687854678),(851,1396185707164639254),(852,74959046177398833338679416),(856,2576175536713622981926657091674158),(858,1026900988382969956),(859,1134987379439861884),(860,1071978770998018190),(861,963850593599782998),(863,140754199961769),(865,3449191),(868,819735405523927094),(872,140203236565127),(873,274854729019115366590001463342),(874,1035908187637710950),(876,7969822190145161576581),(877,69822218352273219801628804),(878,684627416702812184),(880,657604719426961424),(881,1031424932129742981),(884,3449209),(885,1153060604506030237),(888,855784545856987271),(889,1117012568181407864),(890,124830113842996195069714457),(893,16980361361),(897,3137857),(904,702640708921819161),(905,1040449723771928729),(909,1153061706299728048),(925,140753462141133),(945,139102583701558),(949,11807303344999421444116),(951,16980222128),(953,15436415097),(955,7969822188495894134932),(957,120411020517526),(958,139103120367761),(960,423386195876323335),(962,140202631995537),(963,1261030437329993745),(964,1153043564290375825),(969,1062975419832369284),(987,139653278580857),(996,136903694672025),(997,125356540370998),(1002,74960411403106120388247702),(1006,53803323994527483543601180),(1009,522466313918402277334697787524),(1011,140752388292815),(1012,1441184868859060241),(1013,16980418748),(1015,138553766936697),(1017,1116972980930379896),(1021,17114833125),(1024,1720506464261365885),(1025,981902380337037398),(1036,14020966716627682312237),(1041,855784546662424726),(1043,1040432131384615062),(1045,232759023736076107084845989908),(1049,1540287703718486098),(1050,855785096552554646),(1051,1720444885033271358),(1054,186923755388948),(1055,136349642727448),(1058,1387141674270367769),(1059,3383639),(1060,3416445),(1062,60150848751903525773131908),(1064,4095636594410358423596),(1065,9335092958717722132648),(1068,18135842811238431282331656),(1070,3383679),(1071,96723437479030160015982640),(1072,84122774044758),(1074,1387154318519672857),(1076,238710573406298120),(1077,7969880750134456926341),(1078,860288146155643045),(1079,1017933926738911410),(1080,67103315912816914985099409),(1082,9445881510652762488994),(1083,4685864840878847598617),(1084,1148519072331612310),(1085,3416405),(1086,139103590695108),(1089,136903627784342),(1090,17114652891),(1091,1720444884831944759),(1092,1261037034668236817),(1093,4685743240939793858592),(1094,14430027929),(1096,1387138925356941332),(1097,140754468774076),(1098,262470492037476332793191841836),(1100,846777897163399315),(1101,140753327431825),(1102,125354526957592),(1103,13691822245),(1104,84629271732816998652125189),(1106,59848580340445931772117127),(1110,3416373),(1112,140754468577468),(1113,18135842874288826065534996),(1114,1540287703248216083),(1117,11275280487),(1119,140754199945385),(1120,129756332163183),(1121,77380661123576807749419170),(1124,1148522369322762382),(1125,140754199961753),(1126,1878056573977665561),(1130,1396185707164614694),(1131,115457101791187840623108118),(1132,16980582616),(1133,17114800344),(1134,3449175),(1135,572025877991907383),(1138,15301812327),(1139,38387896201690914952200230),(1140,8449437548707872874653),(1141,1139514621721690274),(1142,1387141674270367780),(1143,828762948898160788),(1145,1441221703438303264),(1146,1396149973036736550),(1148,828762948898046100),(1150,1017933926738911415),(1151,26297162157932335384018966),(1152,139653412798585),(1153,1396185707164639270),(1154,1387177408398270489),(1156,127008023109785),(1157,9445804942310728138925),(1161,140203706269883),(1163,2089105),(1164,77078282337941328869294242),(1166,1950091627557322772),(1167,175932665479228),(1168,126454038732824),(1169,8523220015354763034774),(1171,140752388227217),(1172,9408839379524223475862),(1174,115457101795687044351639596),(1176,846777897297813668),(1179,1387138925356941337),(1180,824248351939559476),(1181,851279847053607069),(1183,126454038077464),(1184,520014102812356786808349774545902649942038),(1186,139103590695076),(1187,828761849185280148),(1189,32947139744644019507281964),(1190,1071983720075542734),(1191,1121499673590669476),(1192,846777897163571333),(1194,10330933365181262250004),(1195,1121500773102297238),(1197,9445881505702342918306),(1198,16980582584),(1199,1720444882952634419),(1200,262463237744567271133242507268),(1202,1035908187637710949),(1204,26297162157928486757777430),(1205,140754199961781),(1208,2629913),(1210,32038674262801896899411984),(1211,117661570228358),(1212,1144014372185038888),(1213,113809923711111),(1214,1396146124611698710),(1215,1711436586065690677),(1216,510088727061914898414886371472),(1217,6789217056979600720008),(1218,62870636653085369849487502),(1224,7895967656007152246870),(1229,2535563670948496234285804477055005),(1230,1157556511377760452),(1231,4685968444562810036279),(1232,127008962699471),(1233,2040023),(1235,2039992),(1236,127008962560166),(1237,120411020517574),(1238,1026940575633997924),(1239,968389381894447254),(1240,56494339979130904604181674308669743110),(1241,3210048754887929675801),(1242,1071983720276615343),(1243,569516195697485668369336287366),(1244,7969822193993922060423),(1251,846777897163235461),(1256,1022420481855627428),(1258,6789226075723526119559),(1259,8523224525002509566087),(1263,8449437547608159715461),(1265,126456051449897),(1266,828762948898250902),(1267,140203236393136),(1269,6936718953624775065733),(1272,1720444885033402430),(1273,66524614623264),(1275,140200014946457),(1277,9445881505701738938530),(1278,1878038432035807252),(1280,14647012062339038109700),(1281,9408654724793481052317),(1282,137453652074653),(1283,139102919516317),(1284,118209647976595),(1285,1396163717401862163),(1286,1396149973036507155),(1288,138553901154425),(1289,14094708658021262041135),(1291,1153060606586519697),(1292,1720444884831576111),(1293,118761215754335),(1295,140751985631392),(1296,1396146124343336982),(1299,124259176767643),(1301,71939794170728999500038312),(1302,1441221708136013856),(1304,999917328870719671),(1305,169328347856925),(1307,968378385771675814),(1308,1787965337627672585),(1309,1148544913942167758),(1310,932341890627543180),(1313,140752186900637),(1314,127008761110703),(1315,968375087236694163),(1316,4686022485557973057568),(1317,136354743648297),(1319,1135033558257049641),(1325,1540287703248683030),(1328,9445881514501657575622),(1329,1153061707238965410),(1330,127008023109798),(1333,140752388202656),(1334,8523395679381877997718),(1339,1720444885033402462),(1340,9445881514500113580177),(1342,936844940499099788),(1343,140203236565158),(1344,8412548563055132721192),(1345,1477290084553752584),(1346,3456759802610970293228846808983953707041439748),(1348,7674638256168252850309),(1349,2576128491667288936085707345477676),(1351,1144052860663316671),(1352,1720444885033271343),(1353,139104932782264),(1355,16980590828),(1358,140754468946149),(1361,125907840303268),(1364,125909249466541),(1365,129757876101284),(1366,129757876101316),(1367,69520245219352135872135336),(1368,8449437547608159789189),(1370,572025880273862718),(1371,12617964804669589348377),(1372,127008962355364),(1378,139104932520105),(1379,9408654726442077364369),(1381,1387141674270367764),(1382,9150292209824074612856),(1392,140754602934447),(1395,8707894651362471149736),(1399,122060287901841),(1401,140752387834001),(1402,139103120392337),(1404,8449455562006065258644),(1405,1153061709118496990),(1407,3539065),(1413,972895731106570390),(1415,16711614617),(1416,36875853429412795251048468),(1418,1720444884832075831),(1421,130855843766437),(1425,136903694672041),(1426,139103724937380),(1427,544953148775759880),(1430,544965794837348374),(1433,999917878961954963),(1435,125909249327253),(1436,16711868600),(1438,1067448230181314708),(1441,1031427681043259561),(1448,130857387704455),(1450,7932928714643804045465),(1451,1261037034399776776),(1452,1391626030229389320),(1454,13691822229),(1455,846844681832268992830538719254),(1457,7896134314484615553175),(1460,175934678728736),(1461,1819524075560099884),(1464,13691822217),(1465,69521425837986203972141206),(1466,77077507326963115900510358),(1469,186923755429908),(1484,1783494179029631042),(1485,1035923583082487951),(1487,855785096552431751),(1488,1135026966690889852),(1489,1035947774888738918),(1494,981897982156013608),(1495,140200551743650),(1498,13691822215),(1500,1540278906819895303),(1504,102266461036706),(1507,105015642783906),(1510,6678405983748827086872),(1516,1842008533156143110),(1519,3911115110478472429574),(1524,139103120777376),(1525,549700692219197857197966205078),(1527,14094753694022032130095),(1529,1860056473280561207),(1530,1116993323036344440),(1531,1116978479696379925),(1535,1116971880478351369),(1536,1116976830361927800),(1537,127008761045158),(1540,16980238496),(1543,16980590821),(1547,55617266207344130883035289),(1551,14093884496541143916583),(1563,1116971880478416921),(1564,9150292210922579591288),(1565,71946493676245762537683182017566621702),(1566,562997785868541977),(1568,16711491737),(1570,1035927981732978822),(1573,37782842924017846845816876),(1574,14027366532),(1580,140754602885277),(1590,9150648017835143397476),(1591,960734561463161961629331169284),(1598,127001042673703),(1599,15436906537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff2006c3090049 0xe840e240138946 0x1560c787108083 0x2de017848906b9) (w 0x2f60d184a9011d 0x1684303848f011d 0xbc0b580bd0f62 0x68c00387a7076e)) (q (w 0x23c1aa879c811f 0x1d42047c5f708de 0x5ac04780bd8912 0x10245ba40fd805e) (w 0x2bca092c00701ea 0x17b44aa81a50952 0x49422a86a10c46 0x1c3d383b70876))) (q (q (w 0xaa44a388c2824b 0x31c06c802505fe 0x1ccc3b685ed024a 0x50e21c8714824b) (w 0xe9c32a85fd18dd 0xd1421081e9074a 0x36419a834312d2 0x9e4067843b06ba)) (q (w 0xedc07f829d0f52 0x254401240cf8f46 0x1ac06a812e829f 0x54e0f482e481ab) (w 0x1260f481eb0091 0x1fa0bec16f1759 0x1eb20c0c0a91512 0x1eb20c3c7a7000e)))) (q (q (q (w 0x127c2ec418b8b22 0x21c51e8bac833b 0x280c5638a4314d6 0x10e40d284a915c2) (w 0x11e424487150ea2 0x2adc01286a10c46 0xedc3b680cf01fe 0x1e8c21d80070f4e)) (q (w 0x6b621982d8819f 0x16aa0e2c4b114c5 0x3ac01241ed916a 0x7ee4ab802481d7) (w 0x1daa105c2ad0049 0x92106c18f01a2 0x7340124211869e 0x88e1858024839b))) (q (q (w 0x92117c2d10049 0x20d401241d983b2 0x91617f80248487 0x92127c2d30049) (w 0x3bc012425785aa 0x39e073802481df 0x92072c0e50049 0xc1c01240ed81da)) (q (w 0x74e0e9802484b3 0x9212ec2fb0049 0xaa4012426185fa 0x9fe155802484ef) (w 0x92140c3490049 0x75401242838696 0x76e0ed802483ab 0xc520efc1df0049))))) (q (q (q (q (w 0xad40f042a1856a 0x8b615a822c83c3 0x92152c3510049 0x24c401242a7917e) (w 0xaae4a780248553 0x92156c8f90049 0x25ac01242b79276 0xb164e38024857b)) (q (w 0x92168c9f70049 0x279401242d391d6 0xb664ef802485ab 0x9216dc9d10049) (w 0x2a0401242e79412 0xbae474802485d3 0x92176caf90049 0x23bc01242fb9562))) (q (q (w 0xbfe334802485fb 0x92084c1090049 0x208c01243078dc6 0xc2e5e680248613) (w 0x92187c8270049 0xb2c01243119406 0xc5644c80248597 0x9218fcb430049)) (q (w 0xad45734323982e 0xcae15a8852864b 0x9219fc3ef0049 0x182401243198632) (w 0xd164c180248683 0x921a3c2b506b1 0x2fc01243499552 0x89e15a8226817f)))) (q (q (q (w 0x9206ec0dd0049 0x5ec012434b87a2 0xd36265802482f7 0x92013c0270049) (w 0xad4074434f8b9a 0xad61ba802481d3 0x921a8c54b0049 0x3ec031402584da)) (q (w 0x1744081883680c7 0x6ec16141038b42 0x47408b86ba8377 0x15d41fe84e684db) (w 0xa0412743598a6a 0xccc104428184fe 0xd7624d87848413 0x8c2064c0c9079d))) (q (q (w 0x1b72118c8ad1092 0x29aa004c1b50012 0xe4162436d8336 0x4745e381cf0db6) (w 0x974187833f022e 0x174c2c8403983ee 0x28dc2c587d4839f 0x1c25180e8861f)) (q (w 0x5fc3b240e988d6 0x60621c8180867f 0xdd64bf83fb0a5d 0xcb419d85c9100d) (w 0xdfe46d880886fb 0xe0e00385070ffd 0x239a1bfc46f06fd 0xda42d0888b0ab6)))))) (q (q (q (q (q (w 0x2364403833b06fe 0x79c5878223053a 0x1c3ff88cb0f9a 0x20142fb87a308de) (w 0x20120f3c8051882 0x143c3ff437f8706 0x145c0f34383800e 0xe4e28587fe8723)) (q (w 0x2cda0a4c0eb0291 0x1e8c0ea82ed05b6 0x217a16dc32d0722 0x1c7c37880951192) (w 0xe140c6819106c2 0x1bbc33980c1071a 0xd3c3ad88610b22 0xb6c0f380eb01da))) (q (q (w 0xbb617f899103aa 0x75417f89910181 0x85c0f28b2c8183 0x9bc2f1428b8516) (w 0x1d6c10b82b50952 0xb8c0c8836103ca 0x19841c6838510be 0x1c7c57f87cd0ce6)) (q (w 0x79c3bf80f50516 0x5ec17f899105b6 0x9fc14d82fd0f9a 0x3040ea82ed045e) (w 0x4fc0c6832682f7 0x79c17680c102f6 0x30617f899105b6 0x30606083910f45)))) (q (q (q (w 0x5ee29b81db09cd 0x1eb2145c86508a1 0x17bc2d442b58ee6 0xb8e0ed824e85b7) (w 0x30ea176c08914f9 0x1c340f586611416 0xcec14e835f11ce 0x1e8c111879d12f2)) (q (w 0x11bc4d1859d0f92 0x1e7c01e87af0b42 0x62a0f5c5cb09a2 0x62e41b87090dd2) (w 0x223418783db02b9 0xd844bc8115033e 0xc3d1846b0316 0x2a5a0aec7ad0b96))) (q (q (w 0x1ebc3d185330282 0x1ccc0f5815d00d2 0x10ec419414189d2 0x16443d689a30f46) (w 0x15b20aec6e911ba 0x312c29582850286 0x151c2fb82bd12fe 0x29dc4bc83650a8a)) (q (w 0x2a4441b87ad0b42 0x1ea43d188bb00d2 0x249a0a1c5cb0f3e 0x268c15a418b8872) (w 0x50c111c4e903d7 0x57433786fd0e12 0x17a407941418282 0x1792079c76d04f2))))) (q (q (q (q (w 0x1042b7414381b2 0x106424833b01b2 0x3f600180fd0f59 0x1d4409280cf0f39) (w 0x3f439980cf8912 0x1e8c00187ad0bda 0x1ec407987af0446 0x16c450241258282)) (q (w 0x20c077816c8283 0x88e2fa84c082bb 0x71c113826f0631 0x13341ff85f50ede) (w 0x2ab401f83ad038f 0x1e9c3b68533164a 0x128c3d14227824a 0x2fc4bc426f8006))) (q (q (w 0x184442e8041106e 0x164437786e70dca 0x9e600387ad0b96 0x22142f7873b1759) (w 0xc3d189a10a9a 0x1ec215ac0070f5a 0x89c3d782b504f2 0x89e09287a70e66)) (q (w 0x117c0c482470139 0x291408a82c9033e 0x20dc137836112f2 0x21742e584cd0eda) (w 0x11ac4d085910dca 0x1c3d680030f46 0x27611381250f4e 0x1ebc2fa81c702f9)))) (q (q (q (w 0x1e8c4d0846b013a 0x1c3d6876d0006 0x27611381250f4e 0x1e9c04e82b50f61) (w 0x8e4476409d824a 0x1ec44bc8ab4824b 0x71e2a687b082fb 0x13344da88fd0469)) (q (w 0x2ce2c280b2844f 0x2cc2c6847d0075 0x89c100827104e6 0x2eb421f84890ea2) (w 0x14cc29b85350f5e 0x2d4404e848f0eda 0x133427e84fb077a 0x2fc58d83248077))) (q (q (w 0x138401f8c4d1456 0xee266803b09be 0x1bbc37386110081 0x172c0be403f8b22) (w 0x12f42b384be8167 0x1cca0bec46b0346 0x1b9c308817d0082 0x12243a885910dde)) (q (w 0x1c3d6809d091e 0xcac3f5417d8076 0x303a0bec17d0f5e 0x3cc3d88b150b3e) (w 0x1e742c886e510ba 0xec2a280070f5a 0x1eb2079c17d017e 0xec2a280070166))))))) (q (q (q (q (q (q (w 0x3cc3d7817d017e 0xf2201dc03b038e 0x2ce23489ab0986 0x7aa079c32d123d) (w 0xc3d1403b8076 0x33c034417d8076 0x1e8c2f680fd0e66 0x33e01d817d0f5a)) (q (w 0x1c3d380a300d1 0x28c04787328147 0x33c3d8817d0f5a 0x1e8a051c03b0f46) (w 0xec0be87ad011e 0x186c4568040811f 0xaec15e87150286 0x1e7404787330bee))) (q (q (w 0x1eb4034848f0146 0x27401d87a302fa 0xec3d18069017a 0x1c1f680b28077) (w 0xd4c28381868083 0x1e2201dc03b0f4a 0x1c5d1408f894e 0x141c0d5409d8de6)) (q (w 0x2ce288804a8147 0x12c23b80070145 0x145c01d404b8166 0x217460f88f48147) (w 0x1fca059c36f0cb2 0x2f601d807b00ea 0x1cc405f803903c5 0x73c05f40399242)))) (q (q (q (w 0x1cfc490813d09d2 0xea067c3610a22 0xdec3a540fd863e 0xda42e940cf819e) (w 0x3ec2fc417d8b22 0x11413140f781ee 0x18c407b897d16ae 0x188c308823f0c56)) (q (w 0x1162c886ef0cc2 0x2a8a07bc0030f99 0x1120c3c01104f6 0xeec0d44045853a) (w 0x120434184d707ae 0x12140ad88ed12fe 0xcec2d088ad1092 0x33406f829d0876))) (q (q (w 0x10a405083d2838f 0x189c3418bdf032a 0x221c0808491089e 0xe1c1c286a71772) (w 0x196c33c86990e0e 0x37c06681c70cda 0x1684244843b0676 0x20641fc40a191be)) (q (w 0x1b2c41e844b12fe 0x18f4349866d0e02 0x121432a88ad0c22 0x237c0508acb0902) (w 0x28621d833b0b42 0x336103803d0095 0x18840a1889b0e3d 0xa9c1be88450caa))))) (q (q (q (q (w 0x33401d804b0a66 0x17c42c781e70e7a 0x2b1401e826a819b 0x22ca01ec0cd0f9a) (w 0x1cec40140cd81b2 0x16b42e785451812 0x21744048a9d0b3e 0x17d43fd85910dca)) (q (w 0x88c247803d100a 0x16b460488030866 0x200a06fc5f5153a 0x1b42ab8bc10ede) (w 0x67c0d0819b0e7a 0x63454e85ad0b5e 0x20142fa877f01be 0x37e352806d807a))) (q (q (w 0x88401d410183ce 0x71e0ea803a832b 0x73e072820b045d 0xea03bc0770075) (w 0x7945af41d5843a 0x3fc27d84fd0762 0x61404a8c3883c7 0x104442841858312)) (q (w 0x7ae2bc895f162a 0xe1c106825f0cad 0x1bbc02186730c22 0x164459383d9064e) (w 0x40a021c0d10672 0x142c3a3420b90ba 0x1d1c12285ea843b 0x1455742218006)))) (q (q (q (w 0x1cf2111c277029e 0xbe2110c1210442 0xdec110830916e6 0xb440c682770952) (w 0xc2404b8b9a8443 0x1f74254837b0312 0x63413b82d700aa 0x89e110818f0b96)) (q (w 0x89e113827716e9 0x9dc113825d10f1 0x8e648b86e0844f 0xb6c1b6838b0021) (w 0x45c11c84a90bde 0x64c113837b023a 0x245c02a42278442 0x8862f08221044e))) (q (q (w 0x89e38f80030e4d 0x984086827713a9 0x8fe244882c8473 0x22943b9824788ee) (w 0xcfc0c88227012a 0x4441e28239060a 0x98413b897b13ae 0x6460868127036a)) (q (w 0x11ac3f98003069d 0x51c18280ed01ca 0x8e60868261027e 0xd041a780030de5) (w 0xf941f5800907e2 0xb5c07680e50272 0x8e41a88127036a 0x260c6810d0322)))))) (q (q (q (q (q (w 0x2408680eb06a1 0xb140ba81628013 0x29f415b40e58106 0x20c5e3824301ca) (w 0x4e63bf80ef03b2 0x1aec0b1c0510149 0x2f1c15b8087062a 0x9b412182f505aa)) (q (w 0x9dc001877f0272 0x163c0c682270872 0x4e600480390326 0x213451887e306a5) (w 0x90c5e381d905d6 0x48425182e70a4a 0x60209cc2770272 0x25c08e81ef04d2))) (q (q (w 0x5d613b837705e2 0x2aba072c0ef01c9 0x11642c6856b151e 0xf941f5839f000e) (w 0x3945fa83f1073a 0x4740908277056e 0x1fc0b940e5822e 0xaac0b086bf155e)) (q (w 0x24e421c85f7000e 0x39400781b10f22 0x63413b811d02ea 0x39609c80090442) (w 0xd3439f85090075 0x45c18586dd05b2 0x1d1c0038741023a 0x4e40ac800904ee)))) (q (q (q (w 0x5ce283872082c3 0x1b8439180ef05b2 0x1c9c08e8117000e 0x9dc07281610326) (w 0xbac0b940e58272 0x7ec3918525178e 0x4e40c98727000e 0x142439f416181ca)) (q (w 0x7d45e3803b05d6 0xab43a082f50616 0x6d43a3800703f6 0x564004827702c2) (w 0x2920b0c0e50272 0xea4027835b0112 0x1e4404a82b3178e 0xc543f940a58872))) (q (q (w 0xddc5e382b703b2 0x269c3c880a50486 0x63409c80e502c2 0x1d940c7874681cb) (w 0x47407882ac8273 0x5fa078c00901ca 0x1d7208ec2430242 0x5ce05f81618a26)) (q (w 0x476072818f0239 0x7340ed81610075 0x5863a782d30552 0x5d620884850929) (w 0x5843b38ab5106e 0x11342c886e510ba 0xddc1b087610eae 0x4740bf874f178e))))) (q (q (q (q (w 0x394110818f0ed2 0x26da08ec0090072 0x48444184691646 0x3820b0c007036a) (w 0x3c439681610366 0x24072811d0272 0x214018867481c3 0x145e382cb0cfe)) (q (w 0x1d3c13b814f0446 0xbd416a8202829f 0x1c0a7416184ee 0x11640038161003a) (w 0x2c8c0b0401d849a 0x15400e812108d2 0x4e400380e1031e 0x63407280f1023a))) (q (q (w 0x5cc3af401d8012 0x63c12e803b0a1a 0x2400e82450272 0x91401c813880ab) (w 0x15602a8009003a 0x7412280390e8d 0x97405140098012 0x572051c01d0073)) (q (w 0x3860c283a90422 0xadc0ae81630fe5 0x3841ad808914fa 0x38621c827705f2) (w 0x21c159817702d1 0x10e41bb8bc7056e 0x5745fa80e081cb 0x2241ad40e181ca)))) (q (q (q (w 0xadc0af8097028a 0x39c0b340978872 0x39404b80e1029a 0x9140c680a30e4e) (w 0x240c98055003a 0x91401c87908013 0x22c2004c01d0012 0x157c2b6401d8bea)) (q (w 0x1e4400389648073 0xe640db83ac80ab 0x143c36a4097875e 0x139415f40a3800e) (w 0x1ad402a86b7012e 0x15635b809709ca 0x21f2070c5110d69 0x1adc0708097073e))) (q (q (w 0x394283809c81cb 0x1541f583e507e2 0x25c1cf887d0d6a 0x6402a40e58d6e) (w 0x3c62f7822480ab 0x1a2047c1a1011d 0x1104048411d890a 0x51628d894a8123)) (q (w 0x8c20a7c51d0da5 0xdc44c0415d8676 0x5862d08bee82bf 0xea0b1c30d0075) (w 0xa4c01d41738522 0x5fe0e6803a82ef 0xea0c0c3030075 0xa3401d4185852e)))))))) (q (q (q (q (q (q (q (w 0x6d6109803a8323 0xea03ec07d0075 0x1d401d407b80f6 0x6de0e9803a80eb) (w 0xea0e6c3010075 0x7bc01d41d384ba 0x7be0f8803a83b7 0xea0f8c1f30075)) (q (w 0x7dc01d41f383f2 0x7460e8803a83ef 0xea0ebc1d70075 0x7d401d41f9842a) (w 0x84e12c803a83eb 0xea006c00d0075 0x85c01d42158432 0x86610f803a842f))) (q (q (w 0x80201dc21b0075 0x81c1014201840e 0x78610381e08407 0xa8203fc20700fd) (w 0x81c09a421b840e 0x81e0e384e2826b 0x114377862301a9 0x81c233859101ea)) (q (w 0x1b74364850b0a2e 0xe3c251888d1462 0xe741cd8097073e 0x268c3f940d589a2) (w 0x78206ac0d5043f 0x78626f84e304a2 0xcba110c5070d69 0x14ac16f85910af2)))) (q (q (q (w 0x89610386b48447 0x138c26f81b90445 0x384072839f012e 0x89e13882008447) (w 0xe7c04b85110449 0x2c3a112c2230a2e 0x8943f9816382c6 0x89405187f28463)) (q (w 0x78435a42318462 0x6c427141e18a2a 0x3841cf809701aa 0xa1428240d5843e) (w 0xedc27c40e18326 0x35435d80070daa 0x39411886dd0676 0x3960c0859681ab))) (q (q (w 0x7842fb80d50d92 0xe7c04b82230fe6 0x28c103822081ab 0x1b5406a839f012e) (w 0x25e11287f3000e 0x7aa051ca1912e9 0xb8417282a304ca 0x16841b48b150a5a)) (q (w 0x6960d286748363 0x293a041c083030a 0xea0f0c1f503fe 0x248c0f5c17703a2) (w 0x145c02d805303ff 0x7843f78a110572 0x1e540ff40538f2a 0x291c04b41e18242))))) (q (q (q (q (w 0xce01981f903ff 0x7e60e6807d03fd 0x4840198ab91245 0x13f420d897703c2) (w 0x284415c8517099a 0x2d520f0c7950fde 0x1ec05541ff839a 0x2472042c08502e6)) (q (w 0x10c59386ef0046 0x8e06883390b22 0x10e0fb805303c1 0x8d2011c18f0045) (w 0x672029c1770322 0xc403f419d88d2 0x78603b80968063 0x7fc10c82af00a5))) (q (q (w 0x21740d841ff839a 0x1b9c37286611092 0x6dc12b41b18dde 0x7dc0fc40ed81da) (w 0x65462281d483f3 0xbd44368218843f 0x284034422185ee 0x71c17e40a186d2)) (q (w 0x8960eb81d48447 0x2242118c1f70431 0xa7a014c02b0052 0x7dc27e402b866a) (w 0x9361fd81448473 0x752128c1f71351 0x19fc10a42218442 0x2d64161425985e2)))) (q (q (q (w 0x3c00a805484bb 0x8d40bf819480ab 0x300a028c1ef00a2 0x6c04b41ef83e2) (w 0x227a008c011002e 0x14c26f89450ede 0x224c54e83210b02 0x5e29985b900aa)) (q (w 0x15d200dc49f0fcd 0x139a02ac53702ee 0x92c48c425f838e 0x852130c54d13ce) (w 0x74455c405180a2 0x1dc03e80d484c7 0xaa2132c2b101ab 0x48c1a5426982fe))) (q (q (w 0x9a2091c1d303ea 0x1b32134c1d3054a 0x178a0e5c1cb0c5a 0x16040e28baf0ac2) (w 0x12c4103825f02f6 0x65403e809684bf 0xc8c140819100a2 0x71c10981cf01d6)) (q (w 0x99e133875e80a3 0xdd2060c2130181 0xe2c00841cb8396 0x42135c5ef05b6) (w 0x10b438d426d8132 0x17bc0e383590022 0x3c00a809684df 0x14dc3c9400f8032)))))) (q (q (q (q (q (w 0xac0a2815c802b 0x9ce244833e8033 0x87a0a4c1a30291 0x88202ec1d500ba) (w 0x7dc08a81cd03f2 0x420fcc4cd0592 0x10c3ec42798866 0x8d413f822e8087)) (q (w 0x940e381ef166e 0x2aa13dc00f099a 0x5ce0cc808702e6 0x8660c881f10431) (w 0x7cc03a811f00bd 0x6d413d405f8786 0x6d64428a7f04de 0x21d453080531215))) (q (q (w 0x22142a684a91226 0x27ac12741f38bde 0x844171424f81de 0xa4613f886e851b) (w 0x5162df84850289 0x89e53f86d1044d 0x17bc442873b0021 0x71c01d42938a9a)) (q (w 0x7fc52380d4852f 0x9b405441ff83ee 0x55a054c1990d0e 0x9b6290851d162a) (w 0x1a1c05484310021 0x12bc24140a9830a 0x48421880990566 0x1daa14fc00f0332)))) (q (q (q (w 0x2a2150c6730c22 0xe8433340a98332 0x23344fe82c31022 0x7fa152c8ad01b2) (w 0x184435141ff801e 0x17aa153c6730c46 0x8cc27341818302 0x8ce0bb853703a2)) (q (w 0x1fa201dc1d70075 0xaae0a182a992e2 0xe2154c2a90f0d 0x10dc044853514fa) (w 0xe9c0e540398332 0xab6338876b0397 0x18440ad8447006d 0x9d201bc70d0e0e))) (q (q (w 0x17dc02080110866 0x42020c46d033a 0x128c0cd836d17d2 0x2a742d6815b8bea) (w 0x6762fa85151022 0x1d1c0a181a70e4d 0x206c0f786ea834f 0xa941968507008e)) (q (w 0x5c40881a70c36 0x3c3a385f5033a 0x77403f40479346 0x21c29b8095034a) (w 0x10e443882b3052a 0x204408287270fae 0x128c0cd85150556 0x20b419d87471042))))) (q (q (q (q (w 0x67600789a3008e 0x5cc0428075012d 0x3c14f88710122 0x132401b81028123) (w 0x1214240810506d2 0x10e404840378b42 0xab2048c19b0946 0x22b4424856f119a)) (q (w 0x50c42c861b0c42 0x3643938bff0326 0xdc3eb41a78676 0x2084226881b0122) (w 0x16840ce81a70fe2 0x268c3a38047105a 0x17542058252806f 0x15bc33c870707a6))) (q (q (w 0xe9463640918676 0x15c42a280910742 0x28dc0b4836104aa 0x25c1d882b1029a) (w 0x21c536803300c2 0x21c40fb8173010a 0x128c3f888210242 0x17c0c28439013e)) (q (w 0x16840cd81a7006e 0x268c3a38047105a 0x40a019c00f033a 0x4141b488cd0e0e) (w 0x208422680330fae 0x120419d87470fe2 0x268c023882d090a 0x17bc1b680108067)))) (q (q (q (w 0x50401bc19b01e2 0x268c019882f0942 0x18e43bd82788067 0x128c446810f097a) (w 0xce01981a308d6 0x6b40b7801b0021 0x1bec393401b8bea 0x20b4152861b0286)) (q (w 0x1d943a383390912 0x11e4d180330946 0x17e23584a30035 0xcc3b2823f008e) (w 0xd0c0dd40339346 0x28e45008130808f 0x2460fa82f4810b 0xada04fc00f0469))) (q (q (w 0x3c1b94105801e 0x50600789fa8263 0x1c4a0b4c00f14f1 0x3c5e3419d801e) (w 0x6b60078310834f 0x248a0ddc00f17d5 0x3c1d441dd801e 0x8fe0078318846b)) (q (w 0x19fa129c00f08bd 0x3c4ad4255801e 0x446007811084eb 0x3a20e2c00f0389) (w 0x3c02840e9801e 0x14e007805280a3 0x98212fc00f04bd 0x3c12c4261801e))))))) (q (q (q (q (q (q (w 0x3e00781f284b3 0x138a00bc5f5002d 0x25c2c3886b03ae 0x127c0898b0b1666) (w 0x44e0e6846b022a 0x287a08ac1cd03fd 0x10045b841d7833e 0x14dc0e8819509ce)) (q (w 0x1f3a0f9c22902ee 0x2e440e41ff8a0e 0x2bba13cc7d10453 0x133411c429f86b6) (w 0xa9623b882c8473 0x186445688470515 0x4e406881330c36 0x1d1c01988050eca))) (q (q (w 0xaae01982a48517 0x124c0b0820d1335 0x186442e833b0922 0x34401586210ce2) (w 0x5c2106c61b115a 0x206c135843300aa 0x3c2f7827506f6 0x20843f8820d105e)) (q (w 0x34432887d7091e 0xcc09c88050eca 0x156155833b0e8e 0x1244249848b0d05) (w 0xdec045826a855b 0xab441785ef04ea 0x10e40c28a390156 0x1c9c07c80610342)))) (q (q (q (w 0x154444812d0266 0x1f5c24788210fe2 0x20143b280d10ca2 0xcec3a380330272) (w 0x3fc06640558556 0xcc40287d7053a 0x22e155833b0e8e 0xe34332823d0c89)) (q (w 0x1d1c06c81328157 0x28b40b080aa819b 0x212442e86710b7e 0x33430d86190c42) (w 0x20843f885a10926 0xaac19d8033100a 0xdec1b6826a8157 0x2fd40dd40cd8bde))) (q (q (w 0x20c21c8173051e 0x20bc055806117fe 0x123c3a3808b019a 0x1d1a07cc0550336) (w 0x584322412d81b2 0x19c401586650482 0x1884456815d10ba 0x4bc12e861b0c32)) (q (w 0x11c425e402b8676 0x66c24780330343 0x64c393843900aa 0x55202ac74701f2) (w 0x10e42f780f988e2 0x344106813282ab 0x20843f887650272 0x1c41558033100a))))) (q (q (q (q (w 0x2e2106c74700aa 0x23437940b98a1e 0x2cf40b2803502a2 0x2640d2803100fe) (w 0xc614a8985010e 0xac07a8235014a 0x10e405c87d7025a 0x66c05581930e4e)) (q (w 0x20843f88493041a 0x123c1558033100a 0x15410d874700e2 0x1f5c2f082c08057) (w 0x1d9409c80d10ca2 0xaac19d8033100a 0xac417874700aa 0x55461b808a80ab))) (q (q (w 0x20bc02a807f819a 0x123c3a380330056 0x20bc11b892c8057 0x7dc2f083b303ba) (w 0x20cc2bc881b0516 0x211c42e88650162 0x3d430d8619115a 0x194441581330fae)) (q (w 0x20143b2813901a2 0xaac19d87470066 0x10f412640558056 0x22b40ae86710ed6) (w 0xcec099861b0c42 0x29241b5836501b2 0x20843f8808b8f02 0xaac01585a10676)))) (q (q (q (w 0x23601988050e8e 0x45c5fa80bd0105 0x2ae0cd81a08133 0x233416182410395) (w 0x22b4424815d13fa 0x53c53b40b18676 0x1c1c0b08833081e 0x2c205cc66d0d32)) (q (w 0x10ec24080b9018e 0x224053817902ca 0x614055835b07ea 0x2340c987270872) (w 0xcc40287f10b42 0xac155833b0e8e 0x1fa046c0550336 0x234417807f8952))) (q (q (w 0x15602a87470066 0x15040de836512c1 0x21a406487811492 0x1fc43b2813901a2) (w 0xac19d87471042 0x1684019880500aa 0xcec045408d8556 0x6fc00c408b8b42)) (q (w 0x11c16183fb1522 0x1864456815d10ba 0xc200cc33b0c36 0x80a018c4390336) (w 0xd5c17b835b05da 0x29401881a7046a 0x4ba018c4390336 0xc407a80d90032)))))) (q (q (q (q (q (w 0x23404581930e4e 0x20843f8860f0fae 0xaac3a38033100a 0x6602a821b0056) (w 0x20ac3eb80f5072d 0x1d9409c80d10ca2 0xcec3a38033100a 0x15410d802b0556)) (q (w 0xc600c882f0bde 0x20bc3a3803300fd 0x230200cc0310032 0x1c342df8a770a56) (w 0x180c5b582a10e02 0x4e406880c91492 0xcec41087f10eca 0x10e403580650056))) (q (q (w 0x640388bff030a 0x168401988050e8e 0x127411a40318556 0xc405481730132) (w 0xcc402860f0fae 0x1c4030802b0556 0x1d1c00c8bff0872 0x10e401980f88057)) (q (w 0x17bc3a3801917fe 0x77200cc02b105e 0x994110402b83ee 0xc60e681f705ea) (w 0x91a023c0790d51 0x1f460040558066 0x8145da84e680cb 0x1ae0f581d10a6e)))) (q (q (q (w 0x67c494809f02e2 0xdb4570800f1036 0x28441785ef0952 0x20843f88019024e) (w 0x1a43eb84890eca 0x2042038c033100a 0x4dc2838205044a 0x206c0388c010216)) (q (w 0x17bc2548ae1001e 0x6409380a1105e 0xcc40288210fe2 0x65c06a40718fae) (w 0x12a4244876500e2 0x6409380a1105e 0x1f5c03488210fe2 0x17bc62c8033100a))) (q (q (w 0x284244882f0eca 0x201441087f100d2 0x1f5c0198019024e 0x85c0e8817080e3) (w 0x7d417b81a702ee 0x67c3b2813f159a 0xc440d81cd016e 0xcc402801900e2)) (q (w 0x1e600c8071021a 0xbcc0d381fd02e1 0x53456680c50b0e 0x73405b819f0eca) (w 0xc440d82b100ee 0x1c403c80d5020e 0x1c601988050032 0x20ba00ac3590029))))) (q (q (q (q (w 0x49c41087f10142 0xcc40287d70032 0xdc44282c080f3 0x12243b280790952) (w 0x1c4019880500d2 0xa6c0d48b1080f3 0x2b3409d89d71732 0x6441087f1018e)) (q (w 0x2014034833b0876 0x1c203fc81b0066 0x1543b2408b8582 0x21c14a81a480ab) (w 0x4340cb8235008e 0x92412a816c808f 0x14dc03f8571078e 0x20b42d084d10b26))) (q (q (w 0x15441781a308ee 0x1e400c810d09d2 0x10b420383e30066 0x10b425e808b0a9e) (w 0x22c2668a450376 0x6408680550346 0x1c0c4f8407f80f2 0x10641bc4087870a)) (q (w 0x151404383610312 0x2044266807f129a 0xa1c045833b0a2a 0x11dc4168727021a) (w 0x1c402a80330346 0x1fe03c8019105e 0xd9438388490289 0x8dc0438a7706d6)))) (q (q (q (w 0x29144a6809f0a8a 0x57c28a8811099a 0x168419d848f094e 0x1c9c08682870116) (w 0xcc0d18477105a 0x64417807100aa 0xaca038c07f00f2 0x2b34331834702f2)) (q (w 0x11c1ad808900e6 0x1540d1847700f2 0x1c421c80330032 0x11e25480cc8033) (w 0x6603c80550032 0x201a02ac1e70e79 0x20042b94071807a 0x1c7c21c81850576))) (q (q (w 0x1d6c30d87070286 0x3642d084890162 0x6401980710bee 0x50c48b871e80e7) (w 0x1c448286550c42 0x6403980331012 0x1e40c087cc80f3 0x6401980731012)) (q (w 0x127401c801080e7 0x1ca01cc2bb011e 0x1ce01980190706 0x21da03cc5530021) (w 0x7b203fc0690676 0x1a643838133081e 0x36421d80b10c36 0x1a424084850b42))))))))) (q (q (q (q (q (q (q (q (w 0x123c0c58718810f 0x2c404380b90326 0x120403f87d10fa6 0x6400385a1090a) (w 0x1a419d80d90876 0x1a203fc00100e6 0x8cc0ff4087987a 0x2260178159045a)) (q (w 0x2c3e781b90029 0x1bc049850710b2 0xdc078871902a2 0x66c25480d9122e) (w 0x5040bb80890eaa 0x1a419d84a915c2 0x10ec1db832901ea 0x21c3ed87d101b2))) (q (q (w 0x6403f8073000e 0x5a453580788017 0x1c64254843906ba 0x6340c781930eaa) (w 0x1fc04387db0016 0x17dc00c80e500e6 0x257413c400b8032 0x1c0058127026a)) (q (w 0xde005850f0032 0x6400385eb103d 0x49c0058135006e 0x1c8201bc00b0a1e) (w 0x17dc01c406f95ea 0x1c30e875f0e46 0xaa424485cb0032 0x1cc03480d90676)))) (q (q (q (w 0xe6005850f0016 0x1c40f80470ebd 0x122401c80370032 0x4c201bc07300d2) (w 0xe616d85530496 0x2e005850f006d 0x24fa01bc0e50e6d 0x8a440f4047800e)) (q (w 0x11a039c019000e 0x139a023c0190016 0x14dc0358015006a 0x2b840a0817703a2) (w 0x1d2c39684a906da 0x4f416b80a10912 0x1c0b187430bee 0x2c02a80690032))) (q (q (w 0x58c2fb80370066 0x1d0444e80190016 0x64005800702c6 0x6446d8072806f) (w 0x1cc287803680e7 0x11c2378055005e 0xcc0058019006e 0xce02380368017)) (q (w 0x17dc00383550fa1 0x64019846f0016 0x145c005c0370a1e 0xce0d5881c8033) (w 0x2c2011c0230015 0x281c0ad403781b2 0x1ce115881e808f 0x28443f2802304cd))))) (q (q (q (q (w 0x64c03740238016 0x1144508013031a 0x2c2c886ef0c46 0x285c24c80108027) (w 0x1d7439081850efa 0x7dc53282a70286 0x17d400b80130f96 0x1bbc311851101be)) (q (w 0x1644373887b035e 0xc5c02b40138016 0x8cc2bb809f0166 0xa40e0832d0896) (w 0x11442289370236 0x188c33086e50a22 0x21ec0d786ef0c22 0x36400585910dce))) (q (q (w 0x1fbc26681ef0086 0x4e00580230026 0x1eda011c22b1061 0x2c011822b002e) (w 0x14745f981568053 0x164400986e50a42 0xaa009c00b0052 0x9442a7897700b6)) (q (w 0x98c34787d90472 0xcc2c886ef0cc2 0xbc3f7800b089a 0x1f62014c00b0026) (w 0x1fbc266823903c6 0x1b9442388310a9a 0xcc2c886ef0cc2 0xbc014800b089a)))) (q (q (q (w 0x4e00585170026 0x1b9c00985a1006d 0x2c28b800b0b22 0x1edc01f800a8053) (w 0x145c0058073001e 0x4e00580290026 0x4a014c7630fb1 0x2d2009c00b0a16)) (q (w 0xaa01bc337024a 0x8dc01b87370242 0x4c00b84ce8057 0x9344bf40378016) (w 0x16842e9836b06ca 0x144409e80370e92 0x1d2c2c886e71092 0xac009800b0456))) (q (q (w 0x164437786730c22 0x2c39e822b0e96 0x2c00180130e82 0x89a009c00b0a16) (w 0x28ec21680bb0072 0x145c009402b8bde 0x8ac40a40138016 0xe60d38a36806f)) (q (w 0x1a9201fc22b0ed1 0x83c009800b022a 0x2d8c01840438016 0x8e412881f90836) (w 0x44c08840318026 0x73402180310ffe 0x5f440440318026 0x11608088068087)))))) (q (q (q (q (q (w 0x4c093813d02f9 0x8ac3db87cb00af 0x634163405b8016 0x123c262856d04fa) (w 0x6c21985390ede 0x5bc1b489090022 0x11ac02d87ef0bea 0x1edc01887cb0026)) (q (w 0x6e00586a50456 0x83a02bc0570015 0x2bea00dc00b0036 0x8ac021405b84c2) (w 0x4f400587cd008a 0x10e0188013024e 0x1d54037c1a301d1 0xfa03cc0130912))) (q (q (w 0x1e402b848900de 0xc4021800b0026 0x17542198a1a80df 0x1dec0d185450022) (w 0x79407a876709fa 0x217448186a71466 0x1bbc37286610c22 0x1f641b4829d0b22)) (q (w 0x13344d080170046 0x1bc009846b0016 0x6e00d80310086 0x15c40e85f503ad) (w 0x1cc3ff87d108d6 0xc4009800b0036 0x10b4252805a8027 0x2a00dc5ef0526)))) (q (q (q (w 0x13a400980238006 0x8e011800b0726 0x1134005850b0025 0x1204081400b8046) (w 0x640054013890a 0x2c05f82c08017 0x8e00582908033 0xc6005800d0b35)) (q (w 0x10e00582830829 0x15e005800d0b2d 0x16e00580c10e79 0x1be28084271505) (w 0x1845ff8185052d 0x95402740798016 0x7d40e9821503aa 0x1c4f1404f8016))) (q (q (w 0x25c03e821e80ff 0xd242c4828c810f 0x1a403840898016 0x22e005821080e3) (w 0x762046c00b045d 0x2c121408f8016 0x26600582568127 0x9fa050c00b04ed)) (q (w 0x2c0e440a58016 0x2ae00581de814f 0x412058c00b03f5 0x2c15e40b38016) (w 0x2e600582e6816b 0xbea05dc00b05d1 0x2c08440bd8016 0x31600583068183))))) (q (q (q (q (w 0x6b2064c00b0615 0x2c18a40cd8016 0x356005823e81a3 0x2fa06cc00b0689) (w 0x2c06e40bf8016 0x37e005834a81bb 0x92013c00b004d 0x2c07340258016)) (q (w 0x39e005824481cb 0x3ba074c00b01d5 0x2c14040eb8016 0x3c6005817a81df) (w 0x3207cc00b040d 0x2c0e3400d8016 0x41600582128203 0x22083c00b036d))) (q (q (w 0x2c0e940098016 0x42e005817e8213 0x142086c00b039d 0x2c13740518016) (w 0x3f600580fc8223 0x3b2089c00b0445 0x2c0a440ed8016 0x45e0058268822b)) (q (w 0x48a08dc00b04bd 0x2c13d41238016 0x4b6005824e824b 0x9a005c00b0369) (w 0x17c0224131802e 0x20fa022c02700d2 0x9c02281b31346 0x161c4d740458262)))) (q (q (q (w 0x17423589b9166e 0x21c03b81d500b2 0x9cc0808105021a 0x14c052808d02c6) (w 0x4340438077032a 0x404274810500a2 0x1644d1821c80b3 0x17dc02b405d808a)) (q (w 0x1cf4001874700af 0x143c022805900ba 0x8c12d809e808b 0x17602f802680b3) (w 0x9406e8551013d 0x17c02e874080bf 0x14cc2fa806d0086 0x1d7a013c02700d2))) (q (q (w 0x41402881250912 0x94c055818680bb 0x11ac08784a30ef6 0x145c02e40879342) (w 0x16da02ec045004e 0x4b40b380970186 0xf0c04f80b3014a 0x9426689a91806)) (q (w 0x268c043881a814b 0xe240288272810f 0x26c1e086b880a3 0x59a04dc4a70a9e) (w 0x154404f80b3144e 0x2ae01284cd129a 0x9c40c480f511fd 0xec420e81e50402))))))) (q (q (q (q (q (q (w 0x129c2c9809b09fa 0x68c07480ab0a9e 0x20bc1b484cd0876 0xe2440d80510036) (w 0x21c02a8273010e 0x1741c48045004e 0x121402c889480a3 0x104424085a30022)) (q (w 0x20641af852b0a6a 0x19cc424885d01ba 0x1bbc37386e50a8a 0x41b48591156a) (w 0x26842d08025099a 0x6c001874b0e7a 0x1d0c3a080070e8e 0x46022802700a2))) (q (q (w 0x5c41684e91421 0x8c5d0401b9346 0x7bc555809f0a6a 0x207426680251342) (w 0x6e00b81010036 0x2ad442e851d0025 0xda400085910dca 0x1164248818804f)) (q (w 0xe1408182890e0e 0xf84324820901c2 0x15242a386410c9a 0x1b2a028c5a106d2) (w 0x16629780af0c4a 0x212419985a30532 0x204053802c80bb 0x18542f2862d074e)))) (q (q (q (w 0x190c024863f150a 0xda450682dd00ba 0xa8c024402d83d2 0x1e401682e1025e) (w 0x20841b484d103ca 0xed41e589b0805b 0x3ec2bd857d09ea 0x206401682e511aa)) (q (w 0x188c43d88490d86 0x1c1c384870b0cc2 0x120402889f10e1a 0x20842d08001090a) (w 0x6c013836902b2 0xb64d18011089a 0xb4335885d0025 0x9c41083690002))) (q (q (w 0xf9c4d1844d0036 0x6c4d1844d004e 0xb8402c831a805b 0x12615183330b46) (w 0x14611584e91201 0x541ac803500d5 0x71408d8ae102ee 0x20bc2f784a10202)) (q (w 0x268c274802d00a2 0x14d4011809c802b 0x26840f78aab013e 0x40440d84cd004a) (w 0x1224077803e8047 0x940f78b37013e 0x8c0138073099a 0x1134080801b002a))))) (q (q (q (q (w 0x3ac04b40159346 0x26a405283c30047 0x17d4021805e805b 0x145c40d882d0a66) (w 0x5201fc9a30a1e 0x143c00a40438a2e 0x19cc02280da80a3 0xda4081870d0e0e)) (q (w 0x11624084850b42 0x25c1d0899d16a1 0xa6c2be80bd0896 0x79417288d50252) (w 0xb40c5866110f6 0x2e4393870d0e0e 0x6340c981030946 0x42428481008a))) (q (q (w 0x172c2dc8313089a 0xf9c266882106d2 0x206c4d18127007e 0x544d1804300a2) (w 0x9440d402d8022 0x20bc2f781c50a1e 0x268c00a802d0086 0xb6017806c802b)) (q (w 0xb40568003004d 0x9e00a822b01c6 0x2a2a016c02d0159 0x198408e88190092) (w 0x23740f4866b0dee 0x296c4d983670d42 0x3fc2d08369076e 0x183c24880b70876)))) (q (q (q (w 0xd40f8803a805f 0x3bc1d68053013e 0x2aac07c8b370a6a 0x206c012c4cd004a) (w 0x208440283e7005e 0x4268810100ae 0x4400a8027005a 0x10e41ea829e806b)) (q (w 0xe043078727091e 0x201423883e701fe 0xaea01dc369024e 0x183c3af8723091e) (w 0x1ffc07f80b70702 0xec00385f70a1e 0x9c0168369006a 0x33201ac011002a))) (q (q (w 0xd74088403b95c2 0x188c23c8727030a 0x206c19f8a5b0d42 0x3fc21d800b016e) (w 0x2e02b8805105e 0x20bc287802b1035 0x3c45ae80888057 0xee254836d0076)) (q (w 0xfe2fb8809059e 0x143c05b803b0ebd 0x1c2fb803f0b86 0xb401a800b0056) (w 0x2e0088015004e 0x20a008c4690061 0x142c3eb401580f6 0x1f42013c00b1346)))))) (q (q (q (q (q (w 0x12243aa8027004a 0x2c08080170fb2 0x2c4d187d70a2e 0x1f5c03f8056802f) (w 0x2e005801701ee 0x20b2006c00d1525 0x1c423b401782d6 0x2da41794025815a)) (q (w 0xf6437780f50ce6 0x3f419680a10b22 0x240848113018e 0x48405840278016) (w 0xae0f9809f063a 0x4c400d80270049 0x31408680968037 0x9600581090202))) (q (q (w 0x2843a380cf0385 0x2c09180250212 0xb42f5802a805b 0x940648159000a) (w 0x44c07e80bf0246 0x6c2dc800b0212 0xae001805a800b 0x4043a3804f0049)) (q (w 0xac02b800b01fa 0xf9a002c027000a 0x40412c81db0166 0x2c07e80a10212) (w 0x16002801b0022 0x28405e80e5012d 0x9cc00581090226 0x2c07e8101009e)))) (q (q (q (w 0x1602b80050036 0x6400540118a2e 0x269a002c011000a 0x16005800501ce) (w 0x1d40c181510151 0x2e0cc811f012a 0xcf414480670265 0x17f407d8a010c8e)) (q (w 0x8ec19880210c7e 0x23cc1c38a1304da 0x19cc330862310ba 0x461b486ef0dca) (w 0x69a00cc1070119 0x2e41798097011e 0x48c08480a10242 0x8607280228037))) (q (q (w 0x8e08481db0599 0x9608481f5173d 0x1d72013c0050195 0x2392015c005008e) (w 0x268c408402d800a 0x143fe802d0063 0x7433980f2806b 0x26b400f86ef098a)) (q (w 0x11ac484816f0b22 0x1400388110bea 0x52c0318362803b 0xac069818f0022) (w 0x19cc3308623141a 0x7439f85910dde 0xd440580071022 0x1ff440687e106d2))))) (q (q (q (q (w 0x7dc01c4011800a 0x1f3c0508813022e 0xb44058517000a 0x1440987fd0022) (w 0x20440738b38803b 0x443e7801d003f 0x4600288130ffa 0x46008844d004d)) (q (w 0x10400ec8e51021 0x9e00287fd0e7e 0x202c28b81050339 0x1cfc0208811004e) (w 0xd7a013c0050ffa 0x1b9442e8b1502ea 0x20343f085a10b22 0x1ff401880050022))) (q (q (w 0x2064051402b800a 0x3d41b0847913e6 0x2ec0fb80df05e2 0x202c05085a1101a) (w 0x1b9c4248623005a 0x19cc51686e510ba 0x4401385910dde 0x1401587cf0012)) (q (w 0xac3e7801f0a2e 0xc00fc0050ffa 0x1cfc28781628007 0x9e00280071016) (w 0x202c40687e1005d 0xc4088027000e 0x460028011003e 0x17dc00880b50f9d)))) (q (q (q (w 0xe00280031022 0x3040a386d903c1 0x11ac082819f021e 0x144c00286a50023) (w 0x7e00284cf0006 0x44013c5150005 0xae07487768023 0x15400889a30e8d)) (q (w 0x2c04b4011803e 0x1444001400b802a 0x18413e8230802b 0x3d400482ef13e6) (w 0x7dc178836105ea 0x2ffa004c0a10212 0x36251800d0df6 0x15ca00fc03d1009))) (q (q (w 0x6442a881f100de 0x4cc30f867b01aa 0x3409c8bf7074a 0x1454283881b008e) (w 0x268c00b85f5024e 0x440018017003e 0x82c30c400d802a 0x40998481090a)) (q (w 0x2a00bc36905ae 0x4a005c0b90946 0x433080138e1a 0x21408c400185ae) (w 0x188c51688f3050a 0x35c00981930ce6 0x40c98017141a 0x1f5c3938bff06d2)))))))) (q (q (q (q (q (w 0x4428a801b0016 0x1fc44108003001a 0x3400a83e7002a 0x54001837f1346) (w 0x454032802a8003 0x3440f0400b820a 0x4140768c0101b2 0x12d40cb8096801b)) (q (w 0x8642a1807d00ee 0x140c881050aa2 0x2c00680b30116 0x1a4283881b07ce) (w 0xc00a874708ee 0xca005c001089a 0xb941f984f30dea 0xa407f836911ae))) (q (q (w 0x21743778661089a 0x25040d8400d8dca 0x1bbc33080ff06d2 0x42c886e510ba) (w 0x164400687cb0006 0x83a006c0050002 0x2c002800d0012 0x36002804a8013)) (q (w 0xd9c1728c7d13e1 0x27c2008c65910ba 0x21741b382e509e6 0x13b44d940138cb2) (w 0x19840a9401589de 0x2c544cf870d1516 0x1bdc2968485002a 0xda407f84c90026)))) (q (q (q (w 0x183c21d80030b42 0xee41e940138002 0x11e40958bd90856 0xe94026801596f6) (w 0x19dc346848507c2 0x4c40d80110c32 0x20b430784930922 0x1f5c07f8369001a)) (q (w 0x422680030212 0x243f888210016 0x5e22682a4801b 0x6e50c865d1441) (w 0x16841c280e10512 0x192c1b4800101fe 0x23cc1d28014803f 0xf8400f86b10036))) (q (q (w 0x1a34242852d0c9a 0x19ac37b86190cee 0x1244009881b0022 0x3fc1b4860f0926) (w 0x16843f888210006 0x2c0008009002e 0x24c0838bf48007 0x2e01280210132)) (q (w 0x2cc011801917e9 0x284012800b0042 0x2fd404880208017 0x42c045808f0132) (w 0x1f5c050800b034e 0x3400b83e70006 0x15c01380010012 0x1400e4001804e))))) (q (w 0x144401b40038a0e 0x206a004c0050002 0x244178003001e 0x31fc000c0570002) (w 0x2001c007000a 0x2400180051496 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h32 h36 h42 h44 h46 h52 h58 h59 h64 h79 h100 h106 h112 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4127,(R u1 Z7 1),(R u1 Z7 1)⟩,Z983,(R u101 Z1937 101),Z3322⟩,⟨(R Z271 u5 5),(R u32 Z1190 32),(R u46 (R u42 Z2335 42) 46),Z3663⟩,⟨Z528,Z1428,(R (R Z2645 u116 116) u123 123),Z3879⟩,⟨(R u79 Z771 79),(R u32 Z1609 32),(R u121 Z2939 121),Z4001⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u116 116),(R u101 Z1999 101),Z3437⟩,⟨Z370,(R u57 Z1245 57),(R u112 Z2414 112),Z3724⟩,⟨(R u79 Z557 79),(R u85 Z1482 85),(R u37 (R u21 Z2720 21) 37),Z3910⟩,⟨(R u112 (R u79 Z812 79) 112),Z1712,(R u57 Z3106 57),Z4021⟩⟩,⟨⟨Z88,(R u21 Z1083 21),(R u121 Z2106 121),Z3522⟩,⟨(R u65 Z449 65),(R Z1313 u58 58),(R u112 (R Z2485 u110 110) 112),Z3784⟩,⟨Z613,(R u32 Z1516 32),Z2797,Z3933⟩,⟨Z900,Z1810,(R (R Z3205 u110 110) u122 122),Z4045⟩⟩,⟨⟨Z141,(R u21 Z1133 21),(R Z2219 u123 123),Z3579⟩,⟨Z480,(R (R Z1364 u28 28) u59 59),(R (R Z2589 u116 116) u122 122),Z3841⟩,⟨Z714,Z1553,(R u120 Z2887 120),Z3955⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R Z3262 u123 123),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,(R u37 Z1959 37),Z3331⟩,⟨Z288,(R Z1205 u56 56),(R u46 (R u42 Z2348 42) 46),Z3689⟩,⟨Z542,Z1435,(R u52 Z2651 52),Z3883⟩,⟨(R u79 Z775 79),(R (R u32 Z1630 32) u64 64),(R u121 Z2943 121),Z4006⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R u36 Z2024 36),Z3475⟩,⟨Z404,(R u121 Z1265 121),(R u112 (R u79 Z2418 79) 112),Z3749⟩,⟨Z566,(R u85 Z1493 85),(R u101 (R u85 Z2746 85) 101),Z3916⟩,⟨(R u21 (R u1 Z836 1) 21),(R u42 Z1732 42),Z3129,Z4028⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1105 85),(R u46 (R u42 Z2135 42) 46),Z3546⟩,⟨Z460,Z1328,(R u57 Z2490 57),Z3795⟩,⟨Z617,Z1532,Z2824,Z3938⟩,⟨Z905,(R Z1814 u100 100),(R (R Z3210 u110 110) u122 122),Z4051⟩⟩,⟨⟨Z155,(R u85 Z1156 85),(R u112 Z2255 112),Z3613⟩,⟨Z496,Z1372,Z2594,Z3860⟩,⟨(R Z721 u110 110),(R u32 Z1560 32),(R u120 Z2894 120),Z3960⟩,⟨Z954,(R u101 Z1892 101),(R u112 Z3293 112),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4145,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,(R u37 Z1972 37),Z3339⟩,⟨(R Z296 u69 69),Z1220,Z2394,Z3712⟩,⟨Z546,(R Z1442 u96 96),(R u52 (R u36 Z2661 36) 52),Z3896⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1666 1) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4012⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4167,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u120 Z2047 120),Z3498⟩,⟨(R u1 Z420 1),(R u121 Z1277 121),(R u79 Z2427 79),Z3756⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 Z1503 32),(R Z2777 u56 56),Z3921⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R u121 Z3143 121),Z4033⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),(R (R Z2191 u44 44) u59 59),Z3564⟩,⟨Z471,(R Z1338 u122 122),Z2541,Z3817⟩,⟨(R u79 Z648 79),Z1544,(R u120 Z2839 120),Z3943⟩,⟨Z922,(R u52 (R u36 Z1834 36) 52),(R (R Z3233 u59 59) u64 64),Z4058⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1166 85),(R (R Z2273 u100 100) u106 106),Z3618⟩,⟨(R Z507 u106 106),(R Z1389 u123 123),(R u52 Z2604 52),Z3866⟩,⟨(R u79 Z754 79),(R u79 Z1591 79),(R u120 (R Z2908 u116 116) 120),Z3984⟩,⟨Z968,(R u101 Z1898 101),(R u120 Z3301 120),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u116 116),(R u101 Z1995 101),Z3432⟩,⟨(R u79 Z335 79),(R Z1229 u96 96),(R u112 Z2409 112),Z3718⟩,⟨(R u79 Z551 79),(R u21 Z1456 21),(R (R u52 Z2669 52) u56 56),Z3902⟩,⟨(R u79 Z805 79),(R u101 (R u65 Z1692 65) 101),(R (R Z3101 u122 122) u123 123),Z4016⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1077 21),(R u120 (R u112 Z2057 112) 120),Z3509⟩,⟨(R u65 Z441 65),Z1305,(R u112 Z2479 112),Z3773⟩,⟨Z606,(R u32 Z1512 32),(R u120 Z2793 120),Z3926⟩,⟨Z883,(R u36 Z1774 36),Z3158,Z4040⟩⟩,⟨⟨(R u65 Z128 65),Z1128,Z2201,Z3572⟩,⟨(R u42 Z475 42),Z1352,(R u52 Z2554 52),Z3830⟩,⟨Z671,(R Z1548 u96 96),Z2849,Z3948⟩,⟨Z926,(R u37 Z1878 37),Z3246,Z4063⟩⟩,⟨⟨Z178,(R u85 Z1170 85),(R u101 Z2317 101),Z3653⟩,⟨Z516,(R Z1393 u123 123),Z2639,Z3874⟩,⟨(R u79 Z765 79),Z1597,(R u57 Z2925 57),Z3990⟩,⟨Z972,(R u37 Z1911 37),Z3317,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4128,(R u1 Z9 1),(R u1 Z9 1)⟩,Z985,(R u101 Z1938 101),Z3325⟩,⟨Z284,(R u32 Z1193 32),(R u46 (R u42 Z2336 42) 46),Z3665⟩,⟨Z532,Z1429,(R Z2646 u123 123),Z3880⟩,⟨(R u79 Z772 79),(R u32 (R Z1627 u28 28) 32),(R u121 Z2940 121),Z4002⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u101 Z2000 101),Z3439⟩,⟨Z392,(R u57 Z1248 57),(R u112 (R u79 Z2415 79) 112),Z3742⟩,⟨Z558,(R u85 Z1487 85),(R u101 (R u85 Z2736 85) 101),Z3911⟩,⟨(R u112 Z816 112),(R u42 (R u36 Z1723 36) 42),(R u57 Z3112 57),Z4024⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1085 21),(R u121 Z2109 121),Z3524⟩,⟨(R u65 Z450 65),(R (R Z1314 u28 28) u58 58),(R u112 Z2486 112),Z3787⟩,⟨Z614,Z1518,Z2804,Z3934⟩,⟨Z901,Z1811,(R Z3206 u122 122),Z4047⟩⟩,⟨⟨Z149,(R u21 Z1140 21),(R Z2220 u123 123),Z3591⟩,⟨Z486,(R (R Z1365 u28 28) u59 59),(R (R Z2591 u116 116) u122 122),Z3854⟩,⟨Z718,(R u32 Z1554 32),(R u120 Z2888 120),Z3956⟩,⟨Z932,(R u101 Z1889 101),(R Z3263 u123 123),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4141,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,(R u37 Z1960 37),Z3333⟩,⟨Z289,Z1214,(R u46 Z2349 46),Z3692⟩,⟨(R u79 Z543 79),Z1436,(R u52 (R u36 Z2655 36) 52),Z3885⟩,⟨(R u79 Z776 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u121 Z2944 121),Z4007⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4161,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),(R (R Z2035 u48 48) u56 56),Z3488⟩,⟨Z405,(R u121 Z1268 121),(R u79 Z2421 79),Z3750⟩,⟨Z576,Z1496,Z2753,Z3917⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,(R u121 Z3132 121),Z4029⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1106 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3550⟩,⟨(R u42 Z463 42),Z1331,Z2511,Z3810⟩,⟨(R (R Z640 u5 5) u15 15),Z1533,(R Z2829 u56 56),Z3939⟩,⟨Z906,(R u52 (R u36 Z1821 36) 52),Z3211,Z4052⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1157 85),(R u112 Z2256 112),Z3614⟩,⟨Z497,Z1373,(R u52 Z2598 52),Z3861⟩,⟨(R Z722 u110 110),(R u32 Z1562 32),(R u120 Z2899 120),Z3981⟩,⟨Z956,(R u101 Z1894 101),(R u120 Z3295 120),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1020,(R u101 Z1985 101),Z3341⟩,⟨(R Z298 u69 69),(R u120 Z1221 120),Z2399,Z3713⟩,⟨Z547,(R Z1445 u96 96),(R u52 Z2662 52),Z3899⟩,⟨(R u32 Z794 32),(R u37 (R u1 Z1672 1) 37),Z3097,Z4013⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1068 85),(R u120 (R u112 Z2051 112) 120),Z3500⟩,⟨(R u65 Z434 65),Z1282,(R u112 Z2466 112),Z3763⟩,⟨(R (R Z591 u28 28) u44 44),(R u32 Z1504 32),(R u120 Z2790 120),Z3922⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1770 36),(R u121 Z3144 121),Z4034⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1110 85),(R (R Z2193 u44 44) u59 59),Z3566⟩,⟨(R u42 Z472 42),(R Z1339 u122 122),(R u52 Z2542 52),Z3820⟩,⟨Z651,Z1545,(R u120 Z2840 120),Z3944⟩,⟨Z923,(R (R u36 Z1840 36) u44 44),(R (R Z3234 u59 59) u64 64),Z4059⟩⟩,⟨⟨Z172,(R u85 Z1167 85),Z2276,Z3619⟩,⟨(R Z509 u106 106),(R Z1390 u123 123),Z2613,Z3868⟩,⟨(R u79 Z756 79),Z1592,(R u120 (R Z2910 u116 116) 120),Z3985⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R u112 Z3302 112),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1038 u116 116),(R u101 Z1996 101),Z3433⟩,⟨(R u79 Z344 79),Z1235,(R u112 Z2411 112),Z3719⟩,⟨Z554,Z1470,(R u37 (R u21 Z2710 21) 37),Z3904⟩,⟨(R u112 (R u79 Z807 79) 112),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4017⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1078 21),(R u57 (R u42 Z2067 42) 57),Z3517⟩,⟨(R u65 Z443 65),(R (R Z1310 u28 28) u58 58),(R u112 (R Z2482 u110 110) 112),Z3774⟩,⟨Z607,(R u32 Z1513 32),(R u120 Z2794 120),Z3927⟩,⟨Z894,Z1785,Z3167,Z4042⟩⟩,⟨⟨(R u65 Z129 65),Z1129,Z2205,Z3574⟩,⟨(R u42 Z477 42),Z1353,(R u52 Z2557 52),Z3833⟩,⟨(R u46 Z684 46),(R Z1549 u96 96),Z2850,Z3951⟩,⟨Z927,(R u37 Z1880 37),(R Z3258 u123 123),Z4064⟩⟩,⟨⟨Z179,(R u85 Z1171 85),(R u101 Z2320 101),Z3656⟩,⟨Z520,Z1422,(R (R Z2641 u116 116) u123 123),Z3875⟩,⟨(R u79 Z767 79),(R u79 Z1598 79),(R u57 Z2927 57),Z3991⟩,⟨Z980,(R u46 (R u37 Z1913 37) 46),Z3318,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4130,(R u1 Z11 1),(R u1 Z11 1)⟩,Z988,(R Z1957 u110 110),Z3327⟩,⟨Z285,(R u32 Z1196 32),(R u46 (R u42 Z2346 42) 46),Z3668⟩,⟨(R u79 Z539 79),Z1430,(R u52 Z2649 52),Z3881⟩,⟨(R u79 Z773 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2941 121),Z4003⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),Z2009,Z3441⟩,⟨Z401,(R u57 Z1251 57),(R u112 Z2416 112),Z3743⟩,⟨Z562,(R u85 Z1488 85),(R u101 (R u85 Z2742 85) 101),Z3912⟩,⟨(R u112 Z818 112),(R u42 (R u36 Z1726 36) 42),(R u57 Z3117 57),Z4026⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1103 85),(R Z2112 u106 106),Z3525⟩,⟨Z455,Z1325,(R u112 (R Z2487 u110 110) 112),Z3789⟩,⟨Z615,Z1519,Z2806,Z3935⟩,⟨Z903,(R Z1812 u100 100),(R (R Z3207 u110 110) u122 122),Z4048⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1142 21),(R Z2221 u123 123),Z3593⟩,⟨Z488,(R (R Z1366 u28 28) u59 59),(R Z2592 u122 122),Z3858⟩,⟨(R Z719 u110 110),(R u32 Z1557 32),(R u120 Z2889 120),Z3958⟩,⟨Z936,(R u101 Z1890 101),Z3291,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u37 Z1969 37),Z3336⟩,⟨Z291,(R u120 Z1215 120),(R (R u46 Z2353 46) u48 48),Z3707⟩,⟨(R u79 Z544 79),Z1440,(R u52 Z2656 52),Z3886⟩,⟨Z777,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4008⟩⟩,⟨⟨⟨Z61,Z4165,Z61,Z61⟩,(R u85 Z1062 85),(R u120 (R u112 Z2045 112) 120),Z3491⟩,⟨Z406,(R u121 Z1271 121),(R u79 Z2424 79),Z3752⟩,⟨(R (R Z588 u28 28) u44 44),Z1500,Z2771,Z3918⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1760 u100 100) u106 106),(R u121 Z3137 121),Z4031⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1107 85),Z2170,Z3560⟩,⟨(R u42 Z469 42),(R Z1336 u122 122),(R u121 Z2516 121),Z3813⟩,⟨(R u79 Z645 79),Z1536,(R u120 Z2837 120),Z3941⟩,⟨Z920,(R u36 Z1822 36),Z3227,Z4055⟩⟩,⟨⟨Z158,(R u85 Z1158 85),Z2259,Z3615⟩,⟨Z499,Z1375,(R u52 Z2600 52),Z3863⟩,⟨(R Z723 u110 110),Z1566,(R u120 (R Z2906 u116 116) 120),Z3982⟩,⟨Z959,(R u101 Z1895 101),(R u112 Z3296 112),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1029,(R u101 Z1986 101),Z3378⟩,⟨(R u79 Z331 79),(R u120 Z1224 120),(R (R Z2404 u15 15) u48 48),Z3715⟩,⟨Z548,(R Z1446 u96 96),(R u52 (R u36 Z2663 36) 52),Z3900⟩,⟨(R (R Z799 u15 15) u48 48),(R u37 (R u1 Z1677 1) 37),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4014⟩⟩,⟨⟨(R u65 Z65 65),(R u85 (R Z1075 u69 69) 85),(R u112 Z2052 112),Z3505⟩,⟨(R u65 Z437 65),Z1288,(R u112 Z2467 112),Z3767⟩,⟨Z600,Z1507,(R u120 Z2791 120),Z3923⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1771 36),(R u121 Z3150 121),Z4036⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),Z3569⟩,⟨Z473,(R Z1340 u122 122),(R u52 Z2545 52),Z3823⟩,⟨(R u79 Z656 79),Z1546,(R u120 Z2841 120),Z3945⟩,⟨Z924,(R u37 Z1874 37),(R (R Z3236 u59 59) u64 64),Z4060⟩⟩,⟨⟨Z173,(R u85 Z1168 85),(R u46 (R u37 Z2278 37) 46),Z3620⟩,⟨Z512,(R Z1391 u123 123),(R Z2620 u59 59),Z3871⟩,⟨(R u79 Z761 79),(R u79 Z1595 79),(R u120 (R Z2911 u116 116) 120),Z3986⟩,⟨Z970,Z1905,(R u120 (R u112 Z3304 112) 120),Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4152,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u116 116),(R u101 Z1997 101),Z3434⟩,⟨(R Z349 u69 69),(R u57 Z1239 57),(R u112 (R u79 Z2412 79) 112),Z3721⟩,⟨(R u79 Z555 79),(R u85 Z1475 85),(R u37 (R u21 Z2716 21) 37),Z3905⟩,⟨(R u79 Z808 79),(R u101 (R u65 Z1703 65) 101),(R (R Z3104 u116 116) u122 122),Z4018⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1080 21),(R u57 Z2080 57),Z3519⟩,⟨(R u65 Z446 65),(R (R Z1311 u28 28) u58 58),(R u112 (R Z2483 u110 110) 112),Z3776⟩,⟨Z611,(R u32 Z1514 32),(R u120 Z2795 120),Z3930⟩,⟨Z897,Z1808,(R u46 Z3178 46),Z4043⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1130 21),Z2214,Z3575⟩,⟨(R u42 Z478 42),Z1355,(R Z2566 u58 58),Z3835⟩,⟨(R u46 Z690 46),(R Z1550 u96 96),Z2851,Z3953⟩,⟨Z928,(R u37 Z1882 37),(R Z3259 u123 123),Z4083⟩⟩,⟨⟨Z181,Z1182,(R u101 Z2322 101),Z3658⟩,⟨Z521,Z1423,(R (R Z2642 u116 116) u123 123),Z3876⟩,⟨(R u79 Z769 79),(R u79 Z1599 79),(R u57 Z2928 57),Z3997⟩,⟨Z981,(R u101 Z1932 101),Z3319,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4131,(R u1 Z16 1),(R u1 Z16 1)⟩,Z989,Z1958,Z3328⟩,⟨Z287,(R u32 Z1199 32),(R u46 (R u42 Z2347 42) 46),Z3670⟩,⟨Z541,Z1434,(R u52 (R u36 Z2650 36) 52),Z3882⟩,⟨(R u79 Z774 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u121 Z2942 121),Z4004⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4159,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,Z3471⟩,⟨Z403,Z1256,(R u112 (R u79 Z2417 79) 112),Z3746⟩,⟨Z565,(R u85 Z1490 85),(R u101 (R u85 Z2745 85) 101),Z3915⟩,⟨Z830,(R u42 (R u36 Z1727 36) 42),(R u57 Z3118 57),Z4027⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1104 85),(R u46 (R u42 Z2124 42) 46),Z3545⟩,⟨Z459,Z1326,Z2488,Z3794⟩,⟨Z616,Z1525,Z2823,Z3937⟩,⟨Z904,(R Z1813 u100 100),(R (R Z3209 u110 110) u122 122),Z4049⟩⟩,⟨⟨Z152,(R u21 Z1144 21),(R Z2222 u123 123),Z3602⟩,⟨Z491,Z1370,(R (R Z2593 u116 116) u122 122),Z3859⟩,⟨(R Z720 u110 110),(R u32 Z1558 32),(R u120 Z2893 120),Z3959⟩,⟨Z945,(R u101 Z1891 101),(R u120 Z3292 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4143,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,(R u37 Z1970 37),Z3337⟩,⟨Z293,(R u120 Z1218 120),Z2382,Z3708⟩,⟨(R u79 Z545 79),(R Z1441 u96 96),(R u52 (R u36 Z2657 36) 52),Z3895⟩,⟨(R u32 Z789 32),Z1659,Z3052,Z4011⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4166,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u112 Z2046 112),Z3495⟩,⟨(R u1 Z417 1),(R u121 Z1274 121),(R u79 Z2426 79),Z3755⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1501 32),(R Z2776 u56 56),Z3920⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1762 u100 100) u106 106),(R u121 Z3138 121),Z4032⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1108 85),Z2188,Z3563⟩,⟨Z470,(R Z1337 u122 122),Z2537,Z3816⟩,⟨(R u79 Z647 79),Z1543,(R u120 Z2838 120),Z3942⟩,⟨Z921,(R u52 (R u36 Z1828 36) 52),(R (R Z3232 u59 59) u64 64),Z4057⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1159 85),(R u112 Z2268 112),Z3616⟩,⟨Z502,Z1384,(R u52 Z2601 52),Z3864⟩,⟨(R u79 Z751 79),Z1571,(R u120 (R Z2907 u116 116) 120),Z3983⟩,⟨Z967,(R u101 Z1896 101),(R u120 (R u112 Z3298 112) 120),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1036,(R u101 Z1988 101),Z3420⟩,⟨(R u79 Z334 79),(R u120 Z1227 120),(R (R Z2406 u15 15) u48 48),Z3716⟩,⟨(R u79 Z550 79),Z1447,(R u52 (R u36 Z2667 36) 52),Z3901⟩,⟨(R u79 Z804 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4015⟩⟩,⟨⟨(R u65 Z67 65),Z1076,(R u120 Z2053 120),Z3506⟩,⟨(R u65 Z440 65),Z1294,(R u112 Z2468 112),Z3769⟩,⟨Z601,(R u32 Z1511 32),(R u120 Z2792 120),Z3924⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1773 36),Z3155,Z4037⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),Z3570⟩,⟨(R u42 Z474 42),Z1341,Z2548,Z3825⟩,⟨(R Z669 u69 69),(R Z1547 u96 96),(R u120 Z2842 120),Z3947⟩,⟨Z925,(R u37 Z1876 37),(R Z3237 u59 59),Z4062⟩⟩,⟨⟨Z175,(R u85 Z1169 85),(R u101 Z2313 101),Z3652⟩,⟨Z515,(R Z1392 u123 123),Z2636,Z3873⟩,⟨(R u79 Z764 79),(R u79 Z1596 79),(R u57 Z2924 57),Z3989⟩,⟨Z971,(R u46 (R u37 Z1910 37) 46),(R u120 (R u112 Z3307 112) 120),Z4100⟩⟩⟩,⟨⟨⟨⟨Z35,Z4153,Z35,Z35⟩,(R Z1040 u116 116),(R u101 Z1998 101),Z3436⟩,⟨Z353,(R u57 Z1242 57),(R u112 Z2413 112),Z3722⟩,⟨(R u79 Z556 79),(R u85 Z1481 85),(R u37 (R u21 Z2719 21) 37),Z3908⟩,⟨(R u112 (R u79 Z810 79) 112),(R u101 (R u65 Z1704 65) 101),Z3105,Z4020⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1081 21),(R u121 Z2102 121),Z3521⟩,⟨(R u65 Z447 65),(R (R Z1312 u28 28) u58 58),(R u112 (R Z2484 u110 110) 112),Z3780⟩,⟨Z612,(R u32 Z1515 32),Z2796,Z3932⟩,⟨Z898,Z1809,(R (R Z3180 u58 58) u64 64),Z4044⟩⟩,⟨⟨Z139,(R u21 Z1131 21),(R Z2217 u123 123),Z3578⟩,⟨(R u42 Z479 42),(R (R Z1363 u28 28) u59 59),(R (R Z2588 u116 116) u122 122),Z3840⟩,⟨Z705,(R Z1552 u96 96),Z2858,Z3954⟩,⟨Z929,(R u37 Z1885 37),(R Z3260 u123 123),Z4084⟩⟩,⟨⟨(R Z191 u100 100),(R u32 Z1187 32),(R Z2325 u110 110),Z3661⟩,⟨Z522,Z1424,(R (R Z2644 u116 116) u123 123),Z3878⟩,⟨(R u79 Z770 79),(R Z1601 u96 96),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3998⟩,⟨Z982,(R u101 Z1934 101),Z3321,Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
