import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391845) (lf 155655) (lf 155655)) (lf 1368227) (lf 1613893) (lf 13134550210374361710628)) (node (node (lf 84122371432581) (lf 10201423896) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 15906513101) (lf 7449927727)) (node (node (lf 46731190509573) (lf 116560312827956) (lf 46731190509573) (lf 46731190509573)) (lf 12282388627) (lf 121510599237843) (lf 17249018049)) (node (node (lf 119307280507017) (lf 15772450916) (lf 119307280507017) (lf 119307280507017)) (lf 103916399665309) (lf 14832853205) (lf 3473717))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 1630279) (lf 13208337187768711561254)) (node (node (lf 112711552966797) (lf 10469859356) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 7449862223) (lf 1657385142991847472)) (node (node (lf 117110136316053) (lf 12214689846) (lf 117110136316053) (lf 117110136316053)) (lf 103366241173652) (lf 122610110881991) (lf 3482023)) (node (lf 102265051635858) (lf 4362592315) (lf 6510338135) (lf 3473729))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (lf 100617059360903) (lf 4765294601) (lf 860261)) (node (node (lf 6493974569610265067656) (lf 14228414548) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 6510223439) (lf 141303956185305)) (node (node (lf 3691192343) (lf 14362894422) (lf 3691192343) (lf 3691192343)) (lf 104465887019158) (lf 136903762026649) (lf 3408153)) (node (lf 121506840682645) (lf 105565935583406) (lf 1585320401457348688) (lf 3195211))) (node (node (node (lf 10134610055) (lf 126453501706256) (lf 10134610055) (lf 10134610055)) (lf 1044928033423917192) (lf 1679555) (lf 2056427)) (node (node (lf 12013756563) (lf 12215189558) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 6107619411) (lf 16846266557)) (node (node (lf 118209782145171) (lf 14227955796) (lf 118209782145171) (lf 118209782145171)) (lf 12550824091) (lf 9224371956933029675162) (lf 3211559)) (node (lf 106113677893777) (lf 141300197630113) (lf 141302345375905) (lf 3490135)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 6778691653) (lf 130307766132901)) (node (node (lf 684626317392527492) (lf 10940022812) (lf 684626317392527492) (lf 684626317392527492)) (lf 3020201997) (lf 13758931085) (lf 131407344681134)) (node (node (lf 83418980840616371454885892) (lf 126455917625396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33538661834789) (lf 990910679573217476) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 16644882534) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557138589) (lf 15101305037) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 5839052807) (lf 131407143526599)) (node (node (lf 1140973575) (lf 1376419) (lf 1140973575) (lf 1140973575)) (lf 4228259887) (lf 14966989007) (lf 1007667)) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (lf 1499191) (lf 999917878962176150) (lf 3178761)) (node (lf 1286173) (lf 4362592311) (lf 794719) (lf 3162439))) (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 8486285992611741450374) (lf 7047094281) (lf 136904835899561)) (node (node (lf 7674638256168252850312) (lf 15033720928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 794705) (lf 16712007896)) (node (node (lf 47832447000599) (lf 15302418532) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 1117015867454570648) (lf 3522841)) (node (lf 8117414157133615939732) (lf 1441187619047702576) (lf 193520556818512) (lf 3342667))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 13355901063) (lf 13355901063)) (lf 368675) (lf 1794255) (lf 13429720636300764741676)) (node (node (lf 29138736029715) (lf 14228455508) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 14295916691) (lf 140754267504860)) (node (node (lf 963870385950048390) (lf 125358687682646) (lf 963870385950048390) (lf 963870385950048390)) (lf 35738222026805) (lf 51133398294557) (lf 3162411)) (node (lf 123705863905425) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 55531042021381) (lf 1062977070778040484)) (node (node (lf 24740957921293) (lf 105563585773596) (lf 24740957921293) (lf 24740957921293)) (lf 12685025453) (lf 1695823) (lf 7449944113)) (node (node (lf 99516339626131) (lf 105565330604086) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136125460) (lf 990910679573102740) (lf 3252619)) (node (lf 972865490711117960) (lf 12953559197) (lf 14832803997) (lf 3522871))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 10846928735012479320070) (lf 98531217821735768159698950) (lf 1071984270166999206)) (node (node (lf 113809185431687) (lf 12215148598) (lf 113809185431687) (lf 113809185431687)) (lf 3154436111) (lf 16040714439) (lf 1666398938913718322)) (node (node (lf 7822230218758660702340) (lf 125357211287616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1396146124410372118) (lf 123709622509781) (lf 3293453)) (node (lf 51131384569877) (lf 4228341815) (lf 6376054863) (lf 3342663))) (node (node (node (lf 2617368583) (lf 98965710602256) (lf 2617368583) (lf 2617368583)) (lf 128104447402121) (lf 1477237857080344584) (lf 1925227)) (node (node (lf 1812127763) (lf 15436374118) (lf 1812127763) (lf 1812127763)) (lf 4362477615) (lf 123709085573265) (lf 1007675)) (node (node (lf 5838659591) (lf 1925187) (lf 5838659591) (lf 5838659591)) (lf 4228341787) (lf 6241869851) (lf 3391773)) (node (lf 4228079639) (lf 175926223028272) (lf 123710025179297) (lf 3424597))) (node (node (node (lf 1677795335) (lf 105563317338136) (lf 1677795335) (lf 1677795335)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 1067481769849749676)) (node (node (lf 46732801122323) (lf 15436415078) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 8043744303020015894674) (lf 140753327849660)) (node (node (lf 1261021641035644936) (lf 16644751446) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977629) (lf 51132995575837) (lf 3309867)) (node (lf 1008911880453062808) (lf 565315) (lf 6913040483) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 1026937276964839618) (lf 1892455)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 11611185293) (lf 5436465167) (lf 1657385143260479568)) (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995749) (lf 1540282755446358038) (lf 3350935)) (node (lf 6107144219) (lf 12684992669) (lf 53332690034775) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 127008023044231) (lf 1908841)) (node (node (lf 44533509398543) (lf 1597475) (lf 44533509398543) (lf 44533509398543)) (lf 11879702695) (lf 16040714383) (lf 1859795)) (node (node (lf 1677910035) (lf 16644571200) (lf 1677910035) (lf 1677910035)) (lf 105015642841239) (lf 123709622509721) (lf 3522835)) (node (lf 88521223397525) (lf 516143) (lf 123710025162959) (lf 3457353))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (lf 128104984289417) (lf 745549) (lf 1007723)) (node (node (lf 12013707411) (lf 1925283) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 1728595) (lf 17249034477)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 12685107355) (lf 14967070931) (lf 3522847)) (node (lf 10551960982613441822734) (lf 141300197744817) (lf 123709890961569) (lf 3359063))) (node (node (node (lf 9739988966106397196292) (lf 117657945423896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532079) (lf 7315497029) (lf 7449927727)) (node (node (lf 29138736029701) (lf 100067638165556) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 1531274456545771588) (lf 210014908956734)) (node (node (lf 153933305774088) (lf 15772418144) (lf 153933305774088) (lf 153933305774088)) (lf 11658617006051033448476) (lf 12839366271999003951132) (lf 3244337)) (node (lf 319523) (lf 1614019) (lf 1876069) (lf 3514795))))) (node (node (node (node (node (lf 286727) (lf 3424613) (lf 286727) (lf 286727)) (lf 1466531) (lf 5704884293) (lf 13134568224772871192612)) (node (node (lf 92918464454789) (lf 15771828248) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 14027432077) (lf 7449731119)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 12550824083) (lf 119311307530437) (lf 17248821441)) (node (node (lf 119307817394325) (lf 16644866148) (lf 119307817394325) (lf 119307817394325)) (lf 12685107381) (lf 14832853149) (lf 3506485))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 5839118407) (lf 13208364209916567142438)) (node (node (lf 918828891648401540) (lf 15771861020) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 7449731087) (lf 1657384043480219696)) (node (node (lf 99516339626117) (lf 15772074038) (lf 99516339626117) (lf 99516339626117)) (lf 99517749035156) (lf 119311441649815) (lf 3514795)) (node (lf 119857237680274) (lf 4362592315) (lf 6510338135) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 7047012361) (lf 136904835916005)) (node (node (lf 7674566190327676371080) (lf 14362001443) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 6510223437) (lf 140754200363224)) (node (node (lf 5838675991) (lf 15033172035) (lf 5838675991) (lf 5838675991)) (lf 100617260679318) (lf 136904298930329) (lf 3424537)) (node (lf 121506572181645) (lf 105565935550638) (lf 1585320401457348688) (lf 3244363))) (node (node (node (lf 11208351879) (lf 16644177936) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957384) (lf 1794253) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 12886278208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 5839151123) (lf 17248919773)) (node (node (lf 118209782145159) (lf 15772319828) (lf 118209782145159) (lf 118209782145159)) (lf 16845856923) (lf 1810525) (lf 3227943)) (node (lf 123705863938193) (lf 869299194305052832) (lf 9445746397716005191888) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 5704818693) (lf 128108474179749)) (node (node (lf 756683911430455428) (lf 11275567132) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315234853) (lf 15906611405) (lf 7449976913)) (node (node (lf 86321931657363) (lf 12080472116) (lf 86321931657363) (lf 86321931657363)) (lf 29140480991253) (lf 990910679573217428) (lf 3187075)) (node (node (lf 972865490711134356) (lf 2031723) (lf 972865490711134356) (lf 972865490711134356)) (lf 12953559221) (lf 123709890863261) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 6912794631) (lf 131407143526567)) (node (node (lf 3154255887) (lf 12080021539) (lf 3154255887) (lf 3154255887)) (lf 3288719375) (lf 16040730831) (lf 811091)) (node (node (lf 6641530511650192507012) (lf 116561118134336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638307581975) (lf 972895731106496662) (lf 3211529)) (node (lf 51129237069845) (lf 4362592303) (lf 6376087639) (lf 3211591))) (node (node (node (lf 2617319431) (lf 9663963152) (lf 2617319431) (lf 2617319431)) (lf 8486322024707295297670) (lf 1477237857751449668) (lf 136355080093924)) (node (node (lf 7674638256168252833928) (lf 15301640227) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 6510223377) (lf 140754200363224)) (node (node (lf 5838659603) (lf 15435874371) (lf 5838659603) (lf 5838659603)) (lf 4228358203) (lf 1794139) (lf 3244315)) (node (lf 8117414157133615939724) (lf 1441187619047702576) (lf 193520556802128) (lf 3359055))) (node (node (node (lf 13356032135) (lf 11275534360) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 1925327) (lf 15906676941)) (node (node (lf 46730922074131) (lf 14362673238) (lf 46730922074131) (lf 46730922074131)) (lf 864788446912544912) (lf 14698602707) (lf 140754267504828)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 53332555767885) (lf 3195179)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 9445746397715736690848) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 95119098552453) (lf 125908377247941) (lf 1044961022799544484)) (node (node (lf 42333143965709) (lf 10469531676) (lf 42333143965709) (lf 42333143965709)) (lf 11879686285) (lf 5436465223) (lf 7449747505)) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (lf 1387137825643986964) (lf 1761367) (lf 3260675)) (node (lf 1269787) (lf 103915996946589) (lf 14832738461) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 10847144907794593103878) (lf 127008023109831) (lf 1044962122311188646)) (node (node (lf 113261375774854) (lf 12885426211) (lf 113261375774854) (lf 113261375774854)) (lf 7449468967) (lf 13893165199) (lf 2056419)) (node (node (lf 7822230220957683957892) (lf 126456722931776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973036613654) (lf 136903762043093) (lf 3326223)) (node (lf 10478020865789331144716) (lf 516155) (lf 778327) (lf 3375433))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (lf 97318121808009) (lf 1477237857751449608) (lf 893035)) (node (node (lf 82814444134824463330082835) (lf 876579) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4362477613) (lf 123709085556881) (lf 2056411)) (node (node (lf 5838921751) (lf 1597547) (lf 5838921751) (lf 5838921751)) (lf 94905178124558541550665754) (lf 6107586587) (lf 3522845)) (node (lf 1288081174635429910) (lf 175926223011888) (lf 141302345490641) (lf 3473749))) (node (node (node (lf 1140924421) (lf 10201096216) (lf 1140924421) (lf 1140924421)) (lf 1433773) (lf 1679437) (lf 1957999)) (node (node (lf 15944596496389) (lf 1376363) (lf 15944596496389) (lf 15944596496389)) (lf 3557187603) (lf 1744981) (lf 7449862207)) (node (node (lf 153933305790484) (lf 125359358771296) (lf 153933305790484) (lf 153933305790484)) (lf 35738221912093) (lf 12839366271999406669852) (lf 3326251)) (node (lf 1008911880453062800) (lf 581699) (lf 106993846205060452603936802) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 954875284410613892) (lf 61029808136231)) (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 6375989319) (lf 1657385143260479536)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 103915996995733) (lf 1540278906820018198) (lf 3391749)) (node (lf 10404369013426366930962) (lf 7084401006900703232156) (lf 6510338139) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (lf 100616656707719) (lf 963883583311200390) (lf 7047274597)) (node (node (lf 10035389090457605734408) (lf 1335363) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12819243183) (lf 1712209) (lf 1859763)) (node (node (lf 30238247673875) (lf 14227767363) (lf 30238247673875) (lf 30238247673875)) (lf 100617327796375) (lf 136903762043033) (lf 3178773)) (node (lf 103914654638235) (lf 106115691405495) (lf 123160269373646) (lf 3490121))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 792726454291169416) (lf 745551) (lf 1941739)) (node (node (lf 14161191059) (lf 2031651) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 5839167571) (lf 17249034461)) (node (node (lf 100615582834823) (lf 123159530176596) (lf 100615582834823) (lf 100615582834823)) (lf 16845873339) (lf 16846151899) (lf 3178789)) (node (lf 88521223381137) (lf 141300197744801) (lf 141302345474209) (lf 3408215))) (node (node (node (lf 84122371432583) (lf 123155503644696) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 7315628109) (lf 909391)) (node (node (lf 46730922074117) (lf 105565196386356) (lf 46730922074117) (lf 46730922074117)) (lf 12550840499) (lf 1531274456545771540) (lf 210014103650366)) (node (node (lf 88520954929301) (lf 16644833376) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187765) (lf 123709890978005) (lf 3309873)) (node (lf 417827) (lf 1630403) (lf 55531981545509) (lf 3539297))))) (node (node (node (node (node (lf 548871) (lf 3457381) (lf 548871) (lf 548871)) (lf 1859747) (lf 6778626117) (lf 13134568226422339960868)) (node (node (lf 92919001325701) (lf 16644243480) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 14832738501) (lf 131407143362735)) (node (node (lf 46732801122309) (lf 123157382692916) (lf 46732801122309) (lf 46732801122309)) (lf 6863008549520194945170) (lf 121510599237781) (lf 141303956119745)) (node (node (lf 119307280490633) (lf 15435915366) (lf 119307280490633) (lf 119307280490633)) (lf 12685107357) (lf 123709890928845) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 6641602578041397330052) (lf 6912860231) (lf 128108608643271)) (node (node (lf 918828892453707908) (lf 16644276252) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 100949364644900102929432590) (lf 1007715)) (node (node (lf 117108525670533) (lf 16644489270) (lf 117108525670533) (lf 117108525670533)) (lf 846776247694688404) (lf 122609976533143) (lf 3547567)) (node (lf 119859250954395) (lf 35738356211759) (lf 6510338127) (lf 3522881))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 5436383241) (lf 128108608659625)) (node (node (lf 7674638247921714299016) (lf 14362632278) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 663629) (lf 17181909224)) (node (node (lf 30238247673863) (lf 15033983072) (lf 30238247673863) (lf 30238247673863)) (lf 104465886920854) (lf 1117015867454570708) (lf 3473689)) (node (lf 6936696433977169445004) (lf 105015844192430) (lf 193520556818524) (lf 3260747))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (lf 1044931881915941000) (lf 1925325) (lf 7315693645)) (node (node (lf 1220629) (lf 1376323) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 14430150867) (lf 17248919741)) (node (node (lf 819738705199775878) (lf 16644735060) (lf 819738705199775878) (lf 819738705199775878)) (lf 9224227824150620029082) (lf 53332555817045) (lf 3309863)) (node (lf 123708011454621) (lf 1153027620231151792) (lf 8302034753247350751392) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (lf 10773132750418740527108) (lf 6778560517) (lf 130307497435301)) (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 14832738445) (lf 7449976881)) (node (node (lf 99516071190675) (lf 15772057652) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 972894631594852500) (lf 3195139)) (node (node (lf 972861642219094152) (lf 2031851) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557073053) (lf 15101304989) (lf 3473719))) (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540203047) (lf 56630687948871) (lf 127008828350631)) (node (node (lf 9961593105863934074886) (lf 12080930868) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 14027448463) (lf 811059)) (node (node (lf 7822122132367603810436) (lf 117660629778496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149973036711974) (lf 999917878962077846) (lf 3293449)) (node (lf 51131384569883) (lf 4362592303) (lf 6376087639) (lf 3227975))) (node (node (node (lf 4764803079) (lf 10939924496) (lf 4764803079) (lf 4764803079)) (lf 92919941079177) (lf 1477224662940811272) (lf 128108541542568)) (node (node (lf 1204243) (lf 15302156388) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 663569) (lf 2056315)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 4094124083) (lf 6376104027) (lf 3277083)) (node (lf 8117414155484147122316) (lf 175926223028284) (lf 123710025212065) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 98966247473176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385059) (lf 1794243) (lf 15906676909)) (node (node (lf 29139004465171) (lf 15033761888) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 14430134419) (lf 140754267373756)) (node (node (lf 13745439023113) (lf 14362173526) (lf 13745439023113) (lf 13745439023113)) (lf 33539064504349) (lf 53332555767837) (lf 3244331)) (node (lf 123708011454609) (lf 1153027620096835744) (lf 9445746396616225063072) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 125907840311429) (lf 1062975421309026468)) (node (node (lf 9887797121270329483268) (lf 13087506460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906250925) (lf 6376005711) (lf 7315529777)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 52232641470535) (lf 3293443)) (node (lf 1946378259) (lf 12685058221) (lf 8265136760400524181660) (lf 3473723))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 118211393151111) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 16040845519) (lf 2056403)) (node (node (lf 7822230220957885309060) (lf 12885778496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437260579116744491030) (lf 119311441764505) (lf 3375377)) (node (lf 10478164998020038606868) (lf 4228309039) (lf 778319) (lf 3408201))) (node (node (node (lf 4764917767) (lf 105562780467216) (lf 4764917767) (lf 4764917767)) (lf 128104984289445) (lf 1477237857751433224) (lf 909419)) (node (node (lf 10134659219) (lf 1925155) (lf 10134659219) (lf 10134659219)) (lf 4362477585) (lf 123159329751244) (lf 2056379)) (node (node (lf 47832446984199) (lf 2031683) (lf 47832446984199) (lf 47832446984199)) (lf 12819341499) (lf 104576584825608357357961242) (lf 3359007)) (node (lf 1288081174635429902) (lf 106115691421857) (lf 141302345490593) (lf 3490133))) (node (node (node (lf 1677795333) (lf 13087473688) (lf 1677795333) (lf 1677795333)) (lf 1532077) (lf 6241787981) (lf 909415)) (node (node (lf 29139004497941) (lf 1925288) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 51132995625029) (lf 210014909087838)) (node (node (lf 1261021641035644936) (lf 126458870415456) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33538661785629) (lf 12839366271999406604316) (lf 3178801)) (node (lf 1335331) (lf 680003) (lf 15504023779) (lf 3473761)))) (node (node (node (node (lf 873787397950718084) (lf 3375473) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499013) (lf 1026932878448541828) (lf 13208364209916567371846)) (node (node (lf 112711552868493) (lf 125354795368476) (lf 112711552868493) (lf 112711552868493)) (lf 12684992653) (lf 7449731143) (lf 13577299093589848621104)) (node (node (lf 99516071190661) (lf 125356540198966) (lf 99516071190661) (lf 99516071190661)) (lf 103915996881045) (lf 1540282755446259734) (lf 3416479)) (node (lf 120407060603027) (lf 1564735) (lf 6510338139) (lf 3408193))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 127005875314855) (lf 1035941177349128326) (lf 7047274597)) (node (node (lf 97316510998665) (lf 1597603) (lf 97316510998665) (lf 97316510998665)) (lf 11879702671) (lf 6510223439) (lf 1728691)) (node (node (lf 47830433718291) (lf 14228676692) (lf 47830433718291) (lf 47830433718291)) (lf 105015642742935) (lf 136904298930389) (lf 3277077)) (node (lf 86322065875085) (lf 106115691372719) (lf 122610177982670) (lf 3539273))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957412) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 10403111059) (lf 2031779) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 6107603027) (lf 17249034429)) (node (node (lf 118207768879239) (lf 125358553464916) (lf 118207768879239) (lf 118207768879239)) (lf 12819325083) (lf 14967070875) (lf 3227941)) (node (lf 106113677893785) (lf 106115557105825) (lf 141302345441489) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 125354526933016) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 14027432133) (lf 909359)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 1531270608053633044) (lf 1720442135247568958)) (node (node (lf 119307280507029) (lf 126459138850916) (lf 119307280507029) (lf 119307280507029)) (lf 106115557187741) (lf 15101305051) (lf 3375413)) (node (lf 811043) (lf 1728707) (lf 13134568226422340206660) (lf 3195235))))) (node (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (lf 1351717) (lf 5167947781) (lf 130307766132933)) (node (node (lf 92919001391241) (lf 10469269532) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 15906480325) (lf 131407344877774)) (node (node (lf 83417800140907063963435012) (lf 125356405981236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 119311307415701) (lf 141303889002688)) (node (node (lf 720660063086346376) (lf 15772467302) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557138605) (lf 15101305045) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (lf 8412490009117514285188) (lf 6912925767) (lf 128108608413863)) (node (node (lf 1171471) (lf 1376291) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 14027448519) (lf 1007699)) (node (node (lf 117110136348821) (lf 12885450816) (lf 117110136348821) (lf 117110136348821)) (lf 103366241058964) (lf 999917878962176198) (lf 3383707)) (node (lf 119859250946194) (lf 4362592311) (lf 6510338127) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (lf 6715398561535624495238) (lf 7046995977) (lf 136904835915945)) (node (node (lf 7674638256168252850316) (lf 15033172003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 6510223437) (lf 17181909208)) (node (node (lf 47830433718279) (lf 15301640259) (lf 47830433718279) (lf 47830433718279)) (lf 855784546461073558) (lf 1008925627905638552) (lf 3490073)) (node (lf 8117288054694580748428) (lf 1581121) (lf 1585320401457348688) (lf 3293515))) (node (node (node (lf 11208417415) (lf 10200834072) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 1695939) (lf 7315693613)) (node (node (lf 15944596496403) (lf 1597608) (lf 15944596496403) (lf 15944596496403)) (lf 864788446912544936) (lf 14698586323) (lf 17248788669)) (node (node (lf 963853893275631750) (lf 123159664394326) (lf 963853893275631750) (lf 963853893275631750)) (lf 1548349) (lf 53332555816989) (lf 3326247)) (node (lf 106113677861009) (lf 1153027620231151776) (lf 9445746397716005191840) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (lf 10773348923200854310916) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 15944059559941) (lf 100066027552796) (lf 15944059559941) (lf 15944059559941)) (lf 11879686309) (lf 15906480269) (lf 7449944145)) (node (node (lf 117108257235091) (lf 16644472884) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136125476) (lf 990909030104334484) (lf 3227907)) (node (lf 972865490711134344) (lf 12953559213) (lf 14832804045) (lf 3506487))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 56630687883271) (lf 1071984270166999238)) (node (node (lf 96216999387271) (lf 12214255651) (lf 96216999387271) (lf 96216999387271)) (lf 4228243495) (lf 14966972615) (lf 679987)) (node (node (lf 7822230220957885309074) (lf 123158187999296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1396149973036711958) (lf 999917328870719638) (lf 3326217)) (node (lf 33537050976269) (lf 532543) (lf 778331) (lf 3293511))) (node (node (node (lf 1543626759) (lf 11275468816) (lf 1543626759) (lf 1543626759)) (lf 128104447402149) (lf 12101532530699875680264) (lf 136355080077480)) (node (node (lf 1543675923) (lf 15435874339) (lf 1543675923) (lf 1543675923)) (lf 35737416622097) (lf 6510223377) (lf 1007707)) (node (node (lf 3691175943) (lf 876611) (lf 3691175943) (lf 3691175943)) (lf 4094124059) (lf 8255152219) (lf 3326235)) (node (lf 8117414157133615890572) (lf 1441187619047702576) (lf 141302345490649) (lf 3391829))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 483363) (lf 1925339) (lf 15906480301)) (node (node (lf 46731190509587) (lf 15302197348) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 14698569875) (lf 137454792966332)) (node (node (lf 1261021641035644936) (lf 15772336214) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977645) (lf 53332555702301) (lf 3260715)) (node (lf 1008894837687255184) (lf 1597507) (lf 1859683) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (lf 99517145063557) (lf 125908377182341) (lf 1062977070777794724)) (node (node (lf 86321394720901) (lf 116558702215196) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 7449747535) (lf 7047094321)) (node (node (lf 86321931657349) (lf 116560447045686) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136010772) (lf 1540282755446358086) (lf 3326211)) (node (lf 3959660571) (lf 12685058205) (lf 1826911) (lf 3277117))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 96218610196615) (lf 127007486173319) (lf 1071983720075411622)) (node (node (lf 44531361898505) (lf 548899) (lf 44531361898505) (lf 44531361898505)) (lf 7449468943) (lf 14966972559) (lf 2056371)) (node (node (lf 1237015) (lf 15772155968) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 136904298930391) (lf 3358995)) (node (lf 10478164998020038557708) (lf 516151) (lf 123710025195735) (lf 3424585))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (lf 128104447385737) (lf 647245) (lf 876643)) (node (node (lf 10403094675) (lf 1335403) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 114912791199888) (lf 16846119099)) (node (node (lf 100615582834835) (lf 2031811) (lf 100615582834835) (lf 100615582834835)) (lf 12685107379) (lf 14967087323) (lf 3440927)) (node (lf 1288081174635397134) (lf 106115691323553) (lf 123709890961617) (lf 3539285))) (node (node (node (lf 1677860873) (lf 116558433779736) (lf 1677860873) (lf 1677860873)) (lf 1433763) (lf 6241755205) (lf 7449927759)) (node (node (lf 46731190542357) (lf 2031784) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 51132995510293) (lf 210014909087806)) (node (node (lf 153933305790472) (lf 15033262176) (lf 153933305790472) (lf 153933305790472)) (lf 11658630518499585654812) (lf 12839352759550854397980) (lf 3211569)) (node (lf 303139) (lf 811075) (lf 8634112179769926238370) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (lf 125906229502117) (lf 1026937276495052932) (lf 13208364209916567371814)) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 5302181903) (lf 1657385143260282928)) (node (node (lf 117108257235077) (lf 126456051843126) (lf 117108257235077) (lf 117108257235077)) (lf 103366241173668) (lf 119311441748167) (lf 3449251)) (node (lf 120409073868947) (lf 35738356244535) (lf 53332690001999) (lf 3440961))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 7047012421) (lf 860263)) (node (node (lf 97317584773257) (lf 14227767331) (lf 97317584773257) (lf 97317584773257)) (lf 16040468655) (lf 663631) (lf 137454121795762)) (node (node (lf 1677910023) (lf 14362001475) (lf 1677910023) (lf 1677910023)) (lf 104465887019174) (lf 123709622493337) (lf 3375385)) (node (lf 103914654638229) (lf 105565935583414) (lf 1843297) (lf 3162443))) (node (node (node (lf 13355786375) (lf 125353990062096) (lf 13355786375) (lf 13355786375)) (lf 8560081976655523119240) (lf 1695949) (lf 1925347)) (node (node (lf 14161207443) (lf 12080971828) (lf 14161207443) (lf 14161207443)) (lf 106114751766697) (lf 5704933395) (lf 16846266589)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 16845889723) (lf 16846119067) (lf 3309861)) (node (lf 123705863938201) (lf 141300197728417) (lf 141302345441441) (lf 3473751))) (node (node (node (lf 92919001325703) (lf 126454038577176) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 14832771277) (lf 7449927759)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 1531274456545656852) (lf 17249018081)) (node (node (lf 119307817394327) (lf 15301697636) (lf 119307817394327) (lf 119307817394327)) (lf 12953559227) (lf 123709890977949) (lf 3391797)) (node (lf 1351843) (lf 1859779) (lf 13134568226422340206628) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x145a4c7c3a70799 0x167c28b4991884e 0x16444524993885a 0x26561b383710dde) (w 0x265e3a188330fe5 0x48c10e8393064d 0x266e17c83409333 0x48c4cec217064d)) (q (w 0x268626d8518933f 0x20024d1c6a70df1 0x269e40f89a59072 0x1cfc39387d90a39) (w 0x28a4d5c1771353 0x168c28e49ad8912 0x26c607e8310935f 0x20f43ec49b385de))) (q (q (w 0x1e1a4dbc7b3136b 0x26ee39f89b9907a 0x26f61778173065e 0x1d6c10749bf81fa) (w 0x270600487090e16 0x5ca4e1c6bb0c61 0x19d437b49c58292 0x29405880c4938f)) (q (w 0x35c0d049c988e2 0xd640d341b98372 0x1cfa0e3c1c7039e 0x273628c89cb936a) (w 0x1be44e7c6a9065d 0x1c8c420878f13a3 0x274e3ee87e10e3e 0x14624eac07f11ed)))) (q (q (q (w 0x1ad428549d78d5e 0xbbc19749d98dd2 0x724eec15313b7 0x20ea4efc10d023a) (w 0x54c28d49e1907a 0x274c28c49e389b6 0x279626d81530b66 0xc424f3c0f702dd)) (q (w 0x27a6357837101ea 0x24ba4d7c143135d 0x18724f5c7010dfe 0x20e43a849ed8be2) (w 0x27be090850a8ea3 0x27c63ec883d0f99 0x20ae393882b0d61 0x1fba4f9c8390f39))) (q (q (w 0x27de41d89f5907a 0x27c427e49f98b92 0x27f63f885c693f7 0x1fbc2e449ff8e3a) (w 0x1c8c3fb85c89403 0xf24502c7a31407 0x282640e86a0940f 0x282e40888250fbd)) (q (w 0x1802506c9b90ef9 0x20e43e74a0f8d56 0x24c2509c7f11423 0x285647189390c92) (w 0x172a4fac9f50fb1 0x286638e8a178fe2 0x1f3a50dc7870659 0x27d428b4a199432))))) (q (q (q (q (w 0x1c9c41d86fa943b 0x1fda510c7ef143f 0x28963d18a238ff2 0xf244f9c9f30efd) (w 0x289e51185c68793 0x27fc3e74a29908a 0x1f4641987d093ff 0x1f5439187830625)) (q (w 0x28b635386f49457 0x1c9c50d4a2f8a2e 0x1be2518c7ef1437 0x1e8c1e84a3393f2) (w 0x1be23fbc7f70e46 0x20f43cd4a358752 0x28e63cd83d0946f 0x1e6a51dc83b0e4e))) (q (q (w 0xf441968a3d9372 0x2906108827c947f 0x1bba521c2df04f9 0xbbc1894a45891e) (w 0x292641e881c948f 0xf42525c6b70dd5 0x4840c64a4d947a 0x1dc43f687c6949f)) (q (w 0xd0a528c27108ba 0xbf41904a538476 0x7252bc11514ab 0x128c5174a59822a) (w 0xe2c3764a2f893e 0x9c438c877294b7 0x2976272850a8ee7 0xd1252fc9a30a2d)))) (q (q (q (w 0xe5c3764a618476 0x299636a827c94c7 0x142a533c6750df5 0xbe41904a698b22) (w 0x29b6147827c94d7 0x72537c8390efd 0x1e0a4abc8dd12ae 0x29ce3ea8a718ff2)) (q (w 0xbbc515ca2b09f9 0x201441287d294eb 0x29e630084fd14ef 0x18d253dc5a10b91) (w 0xe5c1904a7d847a 0x2a0611a834494ff 0x20ec3e789a309f9 0x1fbc3f887270e3a))) (q (q (w 0x28de51b883a9507 0x13fa51dca3b0df5 0x1fe43ea4a859432 0x2a1e35e852a8fab) (w 0x982544c5d50dd9 0x1bc2545c1ff0402 0x20f44054a8d8cc6 0x1be2547c7ff1017)) (q (w 0x1af41a14a918d9e 0x2a5636985609527 0x13f254bc58308e1 0x1dc41384a998d5e) (w 0x2926524883a8ee3 0x298a54dc23f04c5 0x6742b04a9d8b1a 0x19cc37d44ef89de)))))) (q (q (q (q (q (w 0x2a864d18518953f 0x2a8e39387d91076 0x1c743c44aa58fde 0x80c1a188b0954f) (w 0xbe453f4aa98402 0x16a454185c89557 0x7741c883ec9507 0x28f651e83cc955b)) (q (w 0x2abe39387870661 0x23aa52cc12914b1 0x2ace48c8ab1847a 0xf3255ac3a90659) (w 0x28f41964ab78f36 0x3940c64a3d8752 0x2aee08b81909573 0x1afa55ec23d11d1))) (q (q (w 0x1abc18846d78dae 0x2b062d18516957f 0x1c8c42087e114bd 0xcb43c5878f0e3e) (w 0x1f7252fc3a90b42 0x145c561c8411066 0x1aa43578a35158b 0x1b2252fc5a114be)) (q (w 0xebc1e84ac78c4e 0x2b2e41987b69593 0x2b3e2298acd8fe6 0x21043c5c8330f15) (w 0x2b4e37c832d15a3 0x1db456ac8310e1d 0x1c044384ad78012 0xc9a56cc6270d8a)))) (q (q (q (w 0x184430986e50a0e 0xe5413e4adb8432 0x8f452f886e95bb 0x2b7256fc22b0842) (w 0x2b861908add8706 0x2b6656c8adf10d5 0x2b7e563853310f2 0x11740048ad50f85)) (q (w 0x2906520832295ab 0xc8a571c2ef061d 0x20e43da4ae585f2 0x16a42e44ae78f9e) (w 0xea4518ca3115d3 0xbb4435823d10de 0x11c427586d30d7e 0x220c316822b07f6))) (q (q (w 0x21c456c88790866 0x183a575c4c90e02 0x1004204887d0cd6 0x2bbe1d483d095db) (w 0x1b22578c66b0c21 0x1afa579c6270a3e 0x2bde1818af58daa 0x105410a801d04fa)) (q (w 0x2be6335860f0c22 0x180457dc6ad0659 0x2bf61d4822b040e 0xc9a57fc2ef0659) (w 0x2bf457f886d072e 0x13e4072856d10ca 0x1e1c3e7880109fa 0x1ecc3da87270e3a))))) (q (q (q (q (w 0x2be443e86410896 0x8f411c886f0752 0x8ac100842107f6 0x1c04438888300d6) (w 0x2b7c43b8aed0992 0x2bcc43586270c5a 0x2b6656c887915d6 0xe161c2839904f9)) (q (w 0x2ca54bc593152d 0x27dc37c42c38586 0xebc2d48a3295bf 0x1a9c26488711467) (w 0x1c5e38c871695d7 0x1c6656c870115d5 0x183a56cc6ab0bf9 0x1f645604aeb8802))) (q (q (w 0x1fe43f04aed8e4e 0x295257ec78f15e7 0x267c00e8a558222 0x2c0e0888aaa9603) (w 0x2c161ce86cd0df1 0x2aaa583c2ff04f9 0xea457f4b098246 0x2c3636986be9617)) (q (w 0x2c3e2b6810309f5 0x1b54238866f04f9 0xe1437886ed0da6 0x189c3624b11952e) (w 0x172238cc7191627 0x28941e64b158992 0x171258cc5c5162f 0x10244984a1d943a)))) (q (q (q (w 0x2c7650985c49637 0xf3258fc4db0a2d 0x2c8618889f393e6 0xcc2591c4c90b95) (w 0xbbc28e8b2595fa 0x2ca62d08b278292 0x1eea595ca5f11c1 0x2c9c47d47bb8ff2)) (q (w 0x1c943a44b279222 0x2cb609b81768e93 0x13e2597c4cf0b91 0x3dc4464b318812) (w 0x1c3e38780089667 0xd9c4d94b358e22 0x13ec4f88ac0966f 0xae41f24b3989b6))) (q (q (w 0x13ac36b4b3b8582 0x2cf620489068daf 0x237a59fc4091239 0xd025a0c8f9047a) (w 0x2c1e1008243160e 0x2cfc11e840911dd 0x2d1607e88f89687 0x13fa5a3c041083d)) (q (w 0xbe418f4b4981ca 0x2d361af86be9697 0x80413e8b0705fe 0x1c943c84b4f8486) (w 0x725a8c32d0f23 0xc844cf8b5385fa 0x2d5e11c827c96ab 0x1e12523c0fd148d))))))) (q (q (q (q (q (q (w 0x2b5c13847258e4a 0x2b5e56685ca8f0b 0x112a5acc4010c25 0x1db41384b5b8992) (w 0x1f0e3e1845c96bb 0xe061c9838104f9 0x85c5a9439396aa 0x29025a9c3270642)) (q (w 0x290633086b706b6 0x1fd4411c8251045 0x2d7e2e586a316ab 0x172c5b0cacd0895) (w 0x2d8e26484090c82 0x19042254b6591de 0x1adc1924b678812 0x286e50d87b296d3))) (q (q (w 0x2bda5b5c14102e5 0x85400e827d09da 0x15b45424af78436 0x2dbe2648a8496db) (w 0x2dc63bf88390e81 0x23ba5b9c9a50f69 0x1fcc38f87b716ce 0x2a641894b758b92)) (q (w 0x1dfe3bf87cf16ef 0xf41904b798e3a 0x2df63668a3296f7 0xbb45184b7f8d7e) (w 0x8ac47083a916fe 0xc041e083409463 0x2dfe13a83fb003a 0x2d9c07e8b790f69)))) (q (q (q (w 0x23bc5a188df1703 0x81c2648221043a 0xca41218b4f16fe 0x108447188f51462) (w 0x147c26487010402 0x1c6458986c90a46 0x87603586270c5a 0x9f214bc2970641)) (q (w 0x28c610882fd15ea 0x3f457f8aa70efd 0x13f455a8b448eff 0x200430086ab0d5a) (w 0x1c9c38e87870f9e 0x19045b387b30f6a 0x241c1d4877e9003 0x2ad23bfc801123a))) (q (q (w 0x2d0c1778a47141a 0x1dfe115877f167a 0x23ec58d8b811261 0x183a3bfc4c90efe) (w 0x2bdc232865b0836 0x28c433086be9003 0x74400877f05fa 0x1ac100842107f6)) (q (w 0x81c279862d0c4e 0x1dfa400c239047a 0x8f440082170436 0x1c04364851f043a) (w 0x189c21082071626 0x3f4189421d8e32 0x5041db89be8eff 0x28c638086c49003))))) (q (q (q (q (w 0x2a9e18f86dd0d7d 0xe5451e892304f9 0x2bd6115820106ce 0x223c48e856d16c5) (w 0x2d161d48a3e95ef 0x267c01f861315ee 0x10841fd8af516a6 0x2dfe035822b0402)) (q (w 0x1dc13e82e110a9 0x9941668b7f126e 0x24c242ac20100de 0x13245b3844d16b2) (w 0xb34018826496b3 0x2d6457a8b7f16a6 0x5e43a287210f72 0x80421083fb10aa))) (q (q (w 0x2d8c498485580d6 0x224401f856d0c26 0x9f41ca899916a6 0x266621083fb126e) (w 0x2bd442a80e516a5 0x1ac10083fb1332 0xbb417e82fb003a 0x1ac10083fb154e)) (q (w 0x266641287b890ab 0x200447d4aa78e8a 0x184c44e4af59222 0x172c226856d0802) (w 0x1c7c3f984c916ce 0x1d1439087b90e86 0x1c8607e8b32889b 0x1136390844d02f1)))) (q (q (q (w 0x286a3dcc0e10609 0x13245b382ef0752 0x286e42f885110a6 0x11341c280990545) (w 0x1136170826500de 0x9941d482cd147d 0x2a5c0418af71667 0xd5c18186ef003a)) (q (w 0x9f436a86bf05da 0xd5e21083fb089a 0x2d0c26483af1505 0x10c16680e5168a) (w 0x12042438083018a 0xc0c338801d091e 0xbb4115820104ea 0x19bc2b08470889b))) (q (q (w 0x1afc226827d0f72 0xfec1ab86e30db2 0x18b4313822b0402 0x1ac11c80b3047a) (w 0x1afc1b0827c86af 0x1b8c36c866d0ac2 0x113657c861108e2 0x8ac22683571435)) (q (w 0x21541fd806b15ea 0x189c316823d0472 0x24321abc4210402 0x21541ab89231002) (w 0x189c316823d0472 0x24341778b4486af 0x1edc5b34a1b9246 0xbbc3cf89070e3e)))))) (q (q (q (q (q (w 0x2a0e1d48b4507a2 0x2d9c57bcaa702f1 0x23e448e807701fa 0x133c50d844d1506) (w 0x215457a835705aa 0xfec36485210a3e 0x1ac11582010842 0x8e411e84330c5a)) (q (w 0x5ca1abc6271462 0x13f2226cb67154e 0x1aa451a485595ce 0x1e1c41d8ab51437) (w 0x2a0e2e487ef0e4e 0x1b1438c821d06ad 0x25c0e743578c4e 0x13242d48a8295cf))) (q (q (w 0x13fa57cc8e315eb 0x1fc4200871d0f9e 0x3dc5b285cb0c26 0x2d0e264888b0ada) (w 0x1bbc33685a916e9 0xfec47a8a970842 0x2d663cf83d0952f 0xa8c3db82cd0e3e)) (q (w 0xe7447780a116ce 0x1b4c1a0861108e2 0x2d3c54b86b70db2 0x132436485230a3e) (w 0xe141fd84331622 0x189c3168b430486 0x286210820111ea 0x8ac0508af911c1)))) (q (q (q (w 0xd5c10e871911c6 0x87603b884e8143 0x2863138a310141 0x13f21abc66d0c21) (w 0x1c7e309862d8802 0x5e23dbc1410665 0x2a5e07e8aff1376 0x5da57cc6a90df1)) (q (w 0x28443a049bb9376 0x2d0e2b584f89623 0x1c2638587090011 0x1df2385c3b70f6d) (w 0x272c28d4b4f936a 0x2d9626d8149138a 0x14725bac56d0b89 0xe744cd4b7f826e))) (q (q (w 0x2c440b94b81826e 0x2c4427d4b8389f6 0x7dc0fd877e970b 0x2e260a08330970f) (w 0x22441008393048d 0x1f3427d80e501ee 0x52428d87d90e4e 0x10841fd8911126e)) (q (w 0x146a1c9c4db00d6 0x13ec3e687270fb2 0x2e3611e88e29717 0x2c9c1c9823911c5) (w 0xe4e21085a10456 0x22441cb8b0111c5 0xfec59383930ada 0x1c64035822b0402))))) (q (q (q (q (w 0x1c04050892d0b42 0xe4e3808b8d0842 0x5e427e84450b91 0x1c9c39f87cd0fde) (w 0x136c2d08ac10fb2 0x1c3a593c0fd0842 0x1db452387110046 0xb4439382710efa)) (q (w 0x4ec0a2836906de 0x26fc51e8b450f0e 0xea41778ab5152e 0x1c4641987428e1f) (w 0xf440b987438f3e 0x25b43878ab28edb 0x8ac593893f1186 0x2a5e52f8b408e1f))) (q (q (w 0x2c9e11584211206 0x222c5818b090039 0x1ac10083fb047a 0x2d0652f888e9607) (w 0x23845c6c3a70665 0x50c3f087230f1e 0x2d041cb8b01135e 0x80421083fb1606)) (q (w 0x1c3c593806b0456 0x1c8e38c80a10726 0x15b4581c5a11439 0x1c8e21084db0e46) (w 0x172a558c0a11562 0x1e743f883d10d26 0x13ec37b87cf0e3a 0x24641d48ab50d52)))) (q (q (q (w 0x1c8c1c9822b1562 0x1c6407b856d0142 0x2aca38ec83b0f0e 0x8ac38e86af156a) (w 0x1e1c05087230726 0x13fc22285ca8e3b 0x1cfc3e687ef02f2 0x15b407b871d0e4e)) (q (w 0x2c04475471d8e32 0x1c8c38e8899072e 0xfec1c9870f164e 0x1c64050806b0402) (w 0xe4e26d8ac08143 0x1b12387c56d111d 0x5e2050c6270142 0x1c8e07c871d80ea))) (q (q (w 0x1fbc39387d9135d 0x268a393c4c90b92 0x20ec560851d1702 0x2af241dc5a10fb2) (w 0x2bd448b49af8142 0x284115892b135e 0x1c9a050cb130e02 0x1c0447149af8842)) (q (w 0x14cc4d788ea9563 0x8f438c80a10b52 0x25ba4d7c6270d92 0x248e491893714be) (w 0x2462559c6930b91 0x2a0a393c4210e4e 0x24b2393c7270992 0x1c9c48888fb1652)))))))) (q (q (q (q (q (q (q (w 0x16a44d78ac70a66 0x1c0438c822b0842 0x2d4a38cc0a11626 0x1c9e100823915ba) (w 0x142c242858108e1 0x10ec29984e50a1a 0xbe457049af87f6 0x20ea55ec201048e)) (q (w 0x172447087ef107a 0x10cc47585a11506 0x238c47a89af0992 0x1ac52c822b0842) (w 0x248a41dc3fb0402 0x8f439386c90a66 0x28438c8a591076 0x10841fd8b130e02))) (q (q (w 0x189c035822b0402 0x1c663f785c48143 0x146a41dc4170c25 0x3e40bc49238d5e) (w 0x296629986c8935f 0x31a563c3fb0875 0x29c41884ae18132 0x1722538c1730e8e)) (q (w 0x2bd628e89f593ea 0x23aa580c4170a21 0x15043644b138b42 0x289651285ca964f) (w 0x240c3808a9711f5 0x1b2429d84210456 0x23aa54bc0a10c4e 0x238c29d8b299656)))) (q (q (q (w 0x1c043938abd0486 0x10ec23584210456 0x277c31386c90a76 0xfec050806b0402) (w 0x11ae31386c5152e 0x27d2393c4c915e9 0x2a5e1c989df8992 0x2ce2595c5a1122e)) (q (w 0x2a5a59cc1030ada 0x2d0647488eb1626 0x1b225a9c7b316cd 0x2843138b818a76) (w 0x2e4604080c2971f 0x8f45c784211681 0x2d060508627164e 0x10841158a5f1655))) (q (q (w 0x216c04380c894bf 0x2cae1e882cd05aa 0xb5444c81db10b5 0x2cac51e83d106e2) (w 0x2c2c3c3883d0f36 0x297c48c82ef0752 0xfec21d84b3094e 0x189c593822b00d6)) (q (w 0x2e3c5a0846b0142 0x2d04210822b1652 0xedc4f2443b971e 0x1e1e4fa839288d7) (w 0x24b449585a1152d 0x10ec59386c50e02 0x2e3c05086270842 0x15b450c8b0e8143))))) (q (q (q (q (w 0x27cc187443b89b6 0x27d6272852893e7 0x297e1b183610d7d 0xf3a54bc1370a35) (w 0x2bf428d4b2985aa 0x150c3654afd866a 0x283650683109657 0x17925a0c4870c21)) (q (w 0x13942864b8f894e 0x2e5641e87fe9727 0x2e5e2d983af0df1 0x1eda5ccc6ad0bfd) (w 0x10cc2a347b79376 0x187435286fc9377 0x6400a81669737 0x146c355861c973b))) (q (q (w 0x2e8607b888e973f 0xc7a5d1c53d0d8d 0x4b25d2c6eb0c12 0x14dc3634ba781aa) (w 0x1adc147831e9753 0x5c25d5c2950dd6 0x133422949cb9396 0x2ebe33a86f4975b)) (q (w 0x2ec60cb819914a1 0x5c25d9ca490d41 0x20cc4204bb59622 0x9cc13a83c0976f) (w 0x190c2fa86329773 0x3400581669777 0x3dc5da84fc977b 0x2efe3828ba8976b)))) (q (q (q (w 0x2d2a5e0c5b90a4d 0x149a5bdc2f916f6 0x13f25e1c4eb0b6e 0x255a5e2c409141e) (w 0x17442954bc782c2 0x27c427d45d18a5e 0xe3413e4bc99342 0x2e140b8437d86fa)) (q (w 0x2f2e58d84fc970b 0x2f363118a0b0a35 0x9d417d8227063d 0x2f465538170979f) (w 0x20e44064bd388a6 0x1a4035834297ab 0x35401e895697af 0x2f6617c83211696))) (q (q (w 0x11425edc4b10d11 0x17d43184bdd936e 0x2f8602e818e97bf 0x2e2e26d84271715) (w 0x18825f1c9a70d35 0x1f8435687f91026 0xfb41de837c8fc3 0x1a9430e4be587d6)) (q (w 0x146c3f08afc97cf 0x200e41988028fc3 0x17f257ec7f9100d 0x198c3754be994ee) (w 0x2ede5db880e97d7 0x20425f6c7df0a2d 0x2f543e74811904a 0x136c59e84fc8f9f)))))) (q (q (q (q (q (w 0x2aa60af8aa897ab 0x15fe2db857f0bcd 0x65405480ab0f09 0x2a60e981d7032e) (w 0x18125f7c4210c6d 0x189c1a14bf1888a 0x209440246278a56 0x63c018818a900b)) (q (w 0x2fce32186c8904b 0xfaa5fac119064d 0x1adc1904bf78572 0x158c07286ed17f3) (w 0x18125fdc4f909fa 0xc8410386b717d6 0xeec13e4beb864e 0x2ffe56189a097fb))) (q (q (w 0x1802600c5d90a51 0x19cc3174c038802 0x301e33a895e980b 0x146c3008b950fb1) (w 0x2e562f884270812 0x18ca536c2bb14d9 0xbec5364c0980be 0x302e1f68321064e)) (q (w 0x184a606c1210a19 0x1aec18f4c0f806a 0x304e26684549823 0x303260ac6bb0645) (w 0x12042f64c1789ca 0x1c5e38b80089833 0x6d40db80911761 0x306e12283428123)))) (q (q (q (w 0xc8a60ec3550781 0x6ac0e94c1f8446 0x1f343ab84fd09f2 0x1f643ee883d1066) (w 0x1f6626d84090a32 0xd0a3eec2c5067d 0x308617c899b0582 0x19d41e78a370df5)) (q (w 0x1b54610827c9847 0x309e2f8861e984b 0x30a64cd8c211839 0x5a214bc2970645) (w 0xd12615c00d0016 0x30be1158c2d873a 0xf3a3d2c7a70f49 0xe7419f4c31875e))) (q (q (w 0x30d615c83449867 0x30de21385f10c41 0x198c61cc6cd0dd5 0x2b0e56185189877) (w 0xc8261ec5b3172e 0x1bc261fc2f91852 0x109c5e64c418536 0x1c143634bcd8cea)) (q (w 0x311606d86be9887 0x1aac3a38afd0c01 0x4b257ecbb502e2 0xcfa623c0130016) (w 0x2edc37d4c4980ce 0x109c33a86231897 0x203e419880e989b 0x2aa2419c4cd1091))))) (q (q (q (q (w 0x161c28548498652 0xe3c1bf827c9553 0xef461a83ea989f 0x2f2626d8bc8986b) (w 0x18da628c5f51305 0x1e9c3ac4c538ce6 0x315635986148eb3 0x302c35b865b0dd5)) (q (w 0x302e1c583e70642 0x89a62bc153123d 0x26b262cc0390532 0x18c16149ad8076) (w 0xb0e0ff8c5880c7 0x1a1a182c2030609 0xfec21e46878cba 0x17de1ff85f6887b))) (q (q (w 0x13c220cc3f90831 0xfe420d44f187fa 0x10761fc841c8837 0x91a20fc3f9083d) (w 0x80412542478402 0x92610082488497 0x19c2344c65d0d11 0x7fc11346718cb6)) (q (w 0x8960ff8224844f 0x2d1a114c1ff0451 0xd843dc4b4787f2 0x1ee629a8c1686c3) (w 0x2f6a536c1ff14d9 0x194c3344bdb8cba 0x8c60fc82308cd3 0x10c2119c1f90465)))) (q (q (q (w 0x7dc106443187e6 0x17ce32b85f2841b 0x30da107c1f7041d 0x54c5c64c178c7a) (w 0x2e8e37f8ba2971b 0x2f3a5d5c3951755 0x16c45174bcf84f6 0x30de31f8c4c945f)) (q (w 0x27225e6c63f1799 0x3dc57e49c9802e 0x27060fb89c095fb 0x2238ac7150011) (w 0x1c4c004470d8e1a 0xb638d802c8013 0x34a389c73701a5 0x1da413840d38e72))) (q (q (w 0x1cde3b582708e37 0xd4a138c76f04e1 0x1e541a947398f26 0x1da63df845c86a7) (w 0x11723b5c7c108b9 0x1f1c22e476f8f8a 0x11763e4845c8f27 0x1552252c7cb0949)) (q (w 0x1ff42f945558fca 0x1e5641686b08be7 0x1d52358c82f0d61 0x20f43894755907a) (w 0x129641e84a48e27 0x1ce2016c8390059 0x20e42aa47399072 0x1e5641c87948aab))))))) (q (q (q (q (q (q (w 0x1d4a3a3c7f90e8d 0x1e9c06947538f4e 0x1e9e41a87a881a7 0x1da238dc8350e35) (w 0x20dc3864769906a 0x1cde41b87368e1b 0x17ca3b5c8370ed5 0x20c43ae45f3906e)) (q (w 0x1d8e41887628ebb 0x223d4c8310f59 0x206c13840099036 0x1dbe40d876e84e3) (w 0x1cc2396c7ed0e59 0x1fb43d747318fda 0x1ebe3f687ea8f5b 0x1e4a38ac7ed0e29))) (q (q (w 0x1e6439947938fda 0x1d3e3cc874e8e67 0x1cba3b3c7990ecd 0x119c00e472f8f32) (w 0xff61fe801c88cf 0x721fcc3f90039 0x254c00e47999172 0xfbe1f7801c8f7f)) (q (w 0x721fdc3fb0039 0x118400e43ff87fe 0x11b6236801c88c3 0x723e0c8e70039) (w 0x24f400e47c59292 0x1f26494801c8f8f 0x723e5c9410039 0x253400e47e5922a)))) (q (q (q (w 0x1fb643a801c8fd7 0x723fcc9450039 0x215c00e47fd91fe 0x7644a801c9037) (w 0x11c200dc01b08e1 0x44238482d917a 0x5e00b84708023 0x17da238c8d91059)) (q (w 0x80c1b045f7840a 0x1e660fa879886c3 0xfba3dfc8d70f7d 0x8141ff43ef9176) (w 0x17ce0fe85f287ff 0x1f123e0c8a90f81 0x23043e347c5919a 0x1f2645a87c88f8f))) (q (q (w 0x1f923e5c8c50f95 0x23443f547e59162 0x1fb643487ec8fd7 0x1ff23fcc8c90ff1) (w 0x213440d47fd915a 0x76444801c9037 0x2722416cb070689 0x18f45ca482f8016)) (q (w 0x56c0ab87c89063 0xbcc1788784906b 0x5c00d89568f0b 0xfe241bc98d0022) (w 0x255a41cc15b02ae 0xcba41ec15b02ae 0x18ca426c3a702a6 0x1e441974857847a))))) (q (q (q (q (w 0x1bb244ac84710eb 0x1ad445cc671053e 0x142c28888bd890e 0xbaa46cc58713b2) (w 0xbf419142eb8576 0x47c3e048e78432 0x11e452848ff821e 0x17fc3008653050a)) (q (w 0x24a62138908922b 0x147427184291669 0x19d4484493d8a32 0x2516177884c9283) (w 0xbe44a4c2170645 0x2a4c11d83fc929b 0x22e645c86e892a7 0x1c4e17981950e25))) (q (q (w 0x27261778a0d13b9 0x28360ad81570ff9 0xf9c16e82e317f9 0xef41f54b0787da) (w 0x2c1c62782dd172b 0x313625d80ca97fb 0x316615d82c70181 0xbec62dc03d063d)) (q (w 0xaec13e8bcf979e 0x302c1f683e71756 0x137c26e8ad498bb 0x317e07b84fe95ab) (w 0x2a12630c4c908a9 0x13fa631c56d01ee 0x31960bc8b119622 0x180256bcad708a9)))) (q (q (q (w 0x1aac1938c67840e 0x31a627f84f901ca 0x31a2635c29b0ce1 0x14ba636ca11134a) (w 0x2a641884c6f8b2e 0x2992638ca6f1422 0x299637886ed052a 0x3172639c5330d8d)) (q (w 0xa6c1134c5d8716 0x1adc18f8321007a 0xc8263ac6f10dda 0x9f25e7c2fb179e) (w 0x32a63bc2e305ba 0x4ec59a4c7980de 0x31f62cd8a9098f7 0x31fe26084c708b9))) (q (q (w 0x14aa640c6650d31 0x16742e24c838d6a 0xedc0a089d08b3b 0x1a8437985c8990b) (w 0x194c32a869a8de7 0x32263a48828990f 0x23744c68c7710c5 0x1fec41486f29917)) (q (w 0x1e4c40b86688de7 0x32362d2845c902f 0x166c63e89f70b89 0xbdc1974c8f8aca) (w 0x13e2648c13b05ef 0x15942ce4c938aca 0x325e2b18a8c992b 0x3266075813902e5)))))) (q (q (q (q (q (w 0x13ea245c48b0ce1 0x1fbc50889e11346 0xcba64dc5c50fe2 0x28444dc84fb0d5e) (w 0x5040b987410e7e 0x327e36a86ec993b 0xde61bc82710f2d 0x1672004c0090e79)) (q (w 0x1224052459d8ace 0x3286020841c8e7b 0x328e1db85a90df5 0x1c52652c1290a15) (w 0x19d430e4ca781ce 0x6c3e44ca98be2 0xcb2655c011002e 0x15ac5284cad8d52))) (q (q (w 0x1be42e0867b0da2 0x1a62657cc7d0df6 0x2640604cb18cc6 0x32d626385ca9967) (w 0x5e265bc3b30df1 0x4fc0bb4c7998f2 0x7f42ff88ca9973 0x51463d4cbb83ee)) (q (w 0x32f60a0832e98f7 0x32fe37c89e10e7d 0x1fbc3c889e113a1 0x58c5e349d18ff6) (w 0xaa415686f6978f 0x196432a86f69983 0x331607281789987 0xaa41538cad1981)))) (q (q (q (w 0x331e32b85fe995b 0x80432e82c515b9 0xaa415383329993 0x2600481089997) (w 0x309a084c0550c41 0x1872666c2ad054e 0x29aa250c49b0942 0x14c0844ccf8716)) (q (w 0x33462f885fc8213 0x2d2a669c4bd0f85 0x39c2bb4cd58716 0x1dbc59a87e901d6) (w 0x1adc3764cd78f86 0x195437a4cd9864a 0x1b4437c4cdb8cb2 0xaac0eb4cdd8746))) (q (q (w 0x11ec2fe42ab8552 0x3386272850e99bf 0x1ba2671c3670799 0x125c37a4ce58cc6) (w 0x331a673c5a50b92 0x1041fc4cc78ca6 0x33ae121834699d3 0x339a676c0e50649)) (q (w 0xe7437c4ce78d4a 0x33a60ff8ce899df 0x32aa678c5970a59 0x10846784cab926e) (w 0x33ce1d583d099e3 0x33d632986570bf9 0x1f0a67bc6d10ded 0x1f2a67cc4310f52))))) (q (q (q (q (w 0x25bc00d8011002e 0x33f61de83e499f7 0x2b362e48acd08a9 0x172a67fcbc70a51) (w 0x33146704acf959e 0x2b343fd84010e92 0x33745284cc58b92 0x1c443cf83cc99bb)) (q (w 0x340e3a181789a03 0xcba682c6d50ddd 0x286e4dc89e11436 0x341e3a2899908a9) (w 0x1142684c4330c6d 0x31b43f84d0b881a 0x343e33986f49a1b 0x1072688c4210a59))) (q (q (w 0x344e285850d090a 0x171268ac00d022a 0x2dec1134d17892a 0x1a40b24d199696) (w 0x346268dc5290a4e 0x30a64cd8c291772 0x205268cc0110839 0x347e1968d1d8f22)) (q (w 0x34862d2859b0f25 0x348e2d2859b0f85 0x34962b680f71935 0x324a693ca1109f9) (w 0x14cc2854c9389ba 0x269467a4d2989ca 0x1e3c3a3816e9a57 0x34be25384d49a5b)))) (q (q (q (w 0x34c610181ff063d 0x1722699c1e107d9 0x18ca69ac179132e 0x34c269bc52f0d72) (w 0xcba1c4c8890712 0x286a444c79b1372 0xb141234a1b8752 0x2d6269cc6330c5e)) (q (w 0x284c27f4b598e22 0x17de32f85f69a77 0x28e61d48a1b1471 0x171469eca1309f5) (w 0x316e62d83209a7f 0x1bd26a0c4ed07f9 0x28ea6a1c5c513ee 0x1a226a2c5a9075e))) (q (q (w 0x1ec42184d478956 0x112c24d85c89a93 0xb3c6794d4b897a 0x5cc1b38cec859f) (w 0x333666683d099db 0x33ce5ae87630465 0x5046a6c3a7065d 0x3546243841c9a9f)) (q (w 0x115422580710861 0x128625085c89aa7 0x355640387d509f1 0xcc268bcd170b95) (w 0x2d7438a8c7b045e 0x124c30e4d578ee2 0x12862508d59892e 0x98a6adc4210895))))))))) (q (q (q (q (q (q (q (q (w 0x112a6aec22b059a 0x17226afc3f307e2 0x8d419f4d618b4e 0xa2e145820c9ac7) (w 0x1a42578525158d 0x359606e81a68a4b 0x1b1a278c0df09e1 0x13242e04d678a76)) (q (w 0x32401780a49ad3 0x4641904d6b818e 0x35be37f86c69adb 0xefe1df82790785) (w 0xdc24681c30149 0xde06180c90526 0x2a220e1c7031815 0x150c6b743c38b9a))) (q (q (w 0x2a262c38510891b 0x63c09980130115 0x2e6a6b8c8250316 0x211437d4d73873a) (w 0x35de0af818a9aeb 0x14ac2dc805f0879 0x1746044d798a52 0x314e62986fa9813)) (q (w 0x1fbc6bdc9b50a31 0xd0c02e818c9afb 0x360635385189aff 0x17126c1c5911115) (w 0x34bc0624d7d9afa 0xf0423180a50576 0xd142dd8bb903e6 0x10d4035806505fe)))) (q (q (q (w 0x34be295852917ae 0x328a6c2c42315e9 0x13946974d879452 0x362633185fc9a5f) (w 0x6426c5c56d1791 0x1c043634d8d8102 0x36462b68c9a9b1f 0x26d44d04d938206)) (q (w 0x57c549852a9b2b 0x366626786a29b2f 0x13242d1842715e9 0x3676257843c9b37) (w 0x36862958d9f8a52 0x109430e4da389da 0x16a453346778cee 0x2d542e54da5875e))) (q (q (w 0x10245424da78d42 0x10430582269b53 0x62c02d8190844f 0x19f43688a509b57) (w 0x145c37d86f9093a 0x2f226d6c9b513c2 0x2843184daf8206 0x2bcc6ba40a18c5e)) (q (w 0x183a6bac9910cea 0x1f726d8c6430bea 0x139429547dd8592 0x4a408a87c09b67) (w 0xbe4624899a9b6b 0x1fbc3538d7a9893 0x317a6dbc5c91466 0x19c3e04c5f8812))))) (q (q (q (q (w 0x36e61a0833f01aa 0x2826ddcadf0b89 0x1b126dec6430bea 0x1c046394dbf8c86) (w 0x370e33d86f49b83 0x24f409e81470e2d 0x12926e2c7c308ba 0x26d433d8423145e)) (q (w 0x282c30e44a593c2 0xfb26e3c51d145f 0x1a626e4c1e118ee 0x10042844dcb9492) (w 0x373e2048a789b9b 0x304a6e8c5f10c7a 0x202c5cf4dd380ee 0x365439f4b9f936a))) (q (q (w 0x2d2c1dd8a6c9bab 0x37663d984529baf 0x161c3784ddb973e 0x377e0d681d29bbb) (w 0x10245f4cbe909f9 0x2ff60f68bfc9bc3 0x13fa6f1c1631b65 0x18ec2ff4de58812)) (q (w 0x167c6c24de78be2 0x37a62708d7c9b0b 0x1afa6f5c1490a35 0xbbc1884ded8bea) (w 0x142401f850a9bdf 0x2c4658881729be3 0x2aea6f9c0f70ada 0x14dc6b74df5810a)))) (q (q (q (w 0x37e63a481729bef 0xc9c19082fd19d1 0x37f607a81729bf7 0x13fa6ffcdfb0a1d) (w 0x274a700c0f70ada 0x249c701c5a10752 0xfd46f581490e02 0x18e45ad4e0587e6)) (q (w 0x381e4cc83f107e6 0x251c704c6731b79 0x21144a58b670df6 0x37aa705cd751332) (w 0x2dd2706c3f507e6 0x1c0452d4b758b42 0x38462d18d7c9c1f 0x14fc4f74e1382a6))) (q (q (w 0x385e10c83269c2b 0x71a5c7c5b9171d 0x441f7409f813e 0x40c1884e198036) (w 0x387614d82249c37 0x1bb270fc3910de1 0xe2c1934e218722 0x38962c886ee9c47)) (q (w 0x1f8a713c1e10191 0x1c94188487590ea 0xb3412d88e49c53 0xea458583d10456) (w 0x1e443a4817900de 0x29d43eb82070f4a 0xfc41fa80fd09fa 0x38b634986fa9c57)))))) (q (q (q (q (q (w 0x17aa54ec6ff1539 0x1c944044e2f89a2 0x14a4257852a9c63 0x38d60f5818a9c67) (w 0x14cc2944e378a86 0x5044e885c49c73 0x284c7004e3b874e 0x38fe2c78d289c7b)) (q (w 0x2aa265ec2ef1979 0x12142864e418a7a 0xd40c84e438a16 0x391e29d81649c8b) (w 0x1b2a724c8890799 0x2392725c5430e0a 0x190c3614e4d8c8e 0x32f61db8cbc9c9f))) (q (q (w 0x3f44fd4e518f22 0x14f449f893b1c1a 0x394e1f883f50a6e 0x14a272ac64911c9) (w 0x69a72bc52700d2 0xfcc5ad455d8aba 0x10d42964e5987e2 0x14ec7158872886b)) (q (w 0x1b1438089270d92 0x13942998e569c57 0x81c60a88fc9cb7 0x13f430080e501fa) (w 0x39643da8a11134a 0x14cc29d893b10e6 0x251c1fb83f107ea 0x397e29b86c89cbb)))) (q (q (q (w 0x2bc4730c41b0c25 0x3996033852a9cc7 0x1a62733c1df0bcd 0x39ae2fe8e69934e) (w 0xfd41f98e0717d9 0x224c1cb8bfa97db 0x394c47e84fd01ee 0x1f6c50883f107ea)) (q (w 0x250c2a188731c1a 0xfd407e84fc9c0f 0x1bfc7034e0d87e2 0x181c3614e079276) (w 0x5da729c9d91512 0x1fc1314e6d80ee 0x39c608d8a689cdf 0x682739c4e50a6a))) (q (q (w 0x395a73ac6ed06b2 0x30643784e778d6a 0x1c0c0f585e69833 0x39ee17787949cf3) (w 0x37e2426c7911099 0x13b40714e7d8282 0x39fe0ac810d05fa 0x38664a880171c31)) (q (w 0x184a21ac15d0869 0x16dc54a4e818bea 0x3a163818a5a9d07 0x1ba2743ce5707f5) (w 0x12042848e898d6a 0xb4c6794e8b88fa 0x16002894f116e 0x1a824a7c2ef1a99))))) (q (q (q (q (w 0x34b2679c2d5099a 0x43c1f74d2d8282 0x3a3e2be88b89d1b 0x1b22748cd6f12a9) (w 0x1eec6af4e938c8e 0xfcc31f861d1026 0x252c74ac67507ee 0x14f4703893e9d2f)) (q (w 0x16fc4aa8e910a6e 0x202c6544e079226 0x18e41f98d5f0f66 0x251c70389430992) (w 0x2394323894b0c92 0x3a663808e918d8a 0x1f7c57984c91c15 0xfcc2a085171276))) (q (q (w 0x1b22705c5a107ea 0x38144398e0b17da 0x381c4a185a10752 0x3a6449389131d22) (w 0x18fc4db8d5e97db 0x38161fa84c91322 0x2ad274cca591275 0x1a8435482d1000a)) (q (w 0x244c1d486f719ee 0x28472e86c8800b 0x19cc6de893f0c8e 0x27843dd8827000a) (w 0x357c3de87910f66 0x252c5f68701124e 0x250c74884c91d2a 0xc9a002c8e51c0e)))) (q (q (q (w 0x2bc420d86e5007e 0x86452c86130c22 0x39764fc86fa9abf 0x357c47e8e2b1d31) (w 0x190447289470bea 0x3a544a580050c72 0x381c4a189130992 0x165f6893f1d22)) (q (w 0x1722489c11f1d19 0x168c2e24bed8b2e 0x38ae21e85269c0f 0x2972746c23f04c1) (w 0x255252ec1210a6a 0x13ac2944005800a 0x3a6618083429d23 0x38763098e1d0c1d))) (q (q (w 0x255274dc23d04c1 0x16847024e9d8d92 0x3a8624689431d3f 0x3a726bfc15b1afd) (w 0x3a764aa8e559caa 0x23942fa821b0c25 0x396470286391296 0x25542a189430b46)) (q (w 0xfcc28d87df1332 0x24fc74e813707ea 0x56c0ab83ef02be 0xe747054e05800a) (w 0x250c49f829b105a 0x14ec3218db10c26 0x381474e89510a86 0x38164aa85f5000a))))))) (q (q (q (q (q (q (w 0x382e1fa83f31581 0x14ec4a18e9f127d 0x38144a589550a86 0x2bb43d94e059d3a) (w 0xfd41f986411cb2 0x18e43644947928e 0x251e702894695db 0x3392702c5410d8d)) (q (w 0x1e5274ec5fd0ac6 0x132474a4e9f8616 0x14ec3648e4d1296 0x251e4a3893f12aa) (w 0x25544a3848d1285 0x39360358912928f 0xd0a74ac5870a11 0x4841914ea3847a))) (q (q (w 0xd401f818c9d4b 0x17402f8d969d4f 0x3aa623185ba80bb 0xfbc48984e91c85) (w 0x18844a58245083a 0x141fb83f30456 0x3862489c639128e 0x142c72184af0b02)) (q (w 0x14d427285290a56 0x244c5f9894a9c33 0x2b043ef88110c42 0x15041fb83f507e6) (w 0x3862489c22b164e 0x24fc272852b1c9a 0x250c4a38ea71226 0x244e4aa8541091a)))) (q (q (q (w 0x34be02e8d2f031d 0x21141e78e2d14f5 0x26d457987a50fde 0x34bc49f8ac10fc6) (w 0x23f41f783710b52 0xe7417c83011126 0x2a4c1a283431ce2 0x3a9c4a189271226)) (q (w 0x25542a0848d1b1e 0x251c00283f507e6 0x18e4593895487df 0x3a844a543ef87de) (w 0x57c49f86471127 0x25540028b2707de 0x2fcc44943ef91ca 0xfbc4a38ea7083e))) (q (q (w 0x382c4a18543152e 0x250a449c3f507e6 0x1f7c4cc848d1cb2 0x395420f48939126) (w 0x24fc0af853b1d4e 0x141f789471126 0x2392489caed1127 0x2d1c01a8a979d36)) (q (w 0x18e44a38005083e 0xfbc449863f1296 0xd40208a96883f 0x9f254bc639000a) (w 0xd0c1a282ff0592 0x254445d823d042a 0x121c30888e5000a 0x17d454b88390836))))) (q (q (q (q (w 0x18fc4a5841f1b7a 0x18e448985431286 0x251c00288bb1126 0xc8a1f7c95507de) (w 0x38a20fc219021a 0x8645724893833a 0x244e28386129177 0x1f1a4a3c9d70661)) (q (w 0x258c00b80110036 0x43408e87c6952f 0x14a421c8d40968f 0xafc3444d2f8a5a) (w 0x86417d831e9a83 0x290e16c8a429c33 0x2c762b68b1d161d 0x38b623d854d08b9))) (q (q (w 0x39361d883b514a1 0x89272ac53d0d85 0xe5c44842258082 0x188415982309d43) (w 0x17d442b4eab8c3a 0x19de31f86769d5b 0x3abe13e83851a09 0x3ac607881050e2d)) (q (w 0x4400b801b0fd9 0x13ac7414eb39106 0x275c1974e838afa 0x3ad64da89b90292) (w 0x1ba414f835504f9 0xbc12d4eb78dda 0xc412d4eb98072 0x1e141884ebb807a)))) (q (q (q (w 0x3ab63228eac8f0b 0xea475ec5a11541 0x102432086009d7f 0x1bec3398dbd1196) (w 0x7dc38088b30752 0x211c3c489a503fa 0x16844c888cf0f22 0x3b063c78af309b6)) (q (w 0x54c3c78af31341 0x21445349dd93ba 0x3b0e45781570f32 0x2cc44658ead114d) (w 0x2a7c6de4ec58842 0x198c30188cb075e 0x3b142b184f70dde 0x30fc455830f06ce))) (q (q (w 0xe4c4c888af119e 0x26944da89e1156a 0x1fbc3c887251422 0x7ec0fc87fb0fe2) (w 0x168407281fd03ee 0x132451986cd09b6 0x22fc2648a7b1166 0x1c0429d85411186)) (q (w 0xb543fb8b2e8c07 0x212c762c3af0fef 0x266c4554ec783b6 0x2ad41b8839d115e) (w 0x1e943c883d307a2 0x2c52764c1fb03f2 0x3b1c4438ec90ff6 0x229a763c5a10316)))))) (q (q (q (q (q (w 0x3b2616a884b010e 0x22cc072818d1d8e 0x2146d187989d8f 0x1b24453864700fe) (w 0x230a765c0e5031a 0x1c043018ecb1d8e 0x180c37f88c68c07 0x2e341d38a4c8c07)) (q (w 0x293602d81f91d86 0x28e4461815f115d 0x1bfc46385a9149a 0x1c044598ec9026e) (w 0x150476088be949b 0x76c16a884a971b 0xf441e68371110e 0xe9c19989b90f36))) (q (q (w 0x30dc467484b83f2 0xebc45381f90c8e 0x1bfc36488c70b52 0x22bc0af88c3186f) (w 0x4dc52681911096 0x36da425c7011166 0x3b062d18a4d8992 0x14ec2a188c3118e)) (q (w 0x4dc38088b31096 0x14ec52688c29097 0x26744534a4d8b52 0x22bc3cc8a3d06ce) (w 0x230c0af815d02b2 0x1bfc4638a4d186e 0x1c0445981fb03f2 0x180c42588ab026e)))) (q (q (q (w 0x136c418460381ca 0x305c505851c9063 0x33f413e484b884e 0x31d412a86d50536) (w 0x363c28286ed0de2 0x1c041c586c519aa 0x267646a81f5199e 0x278428c86a7172d)) (q (w 0x3543cc4a4d936a 0x8d456e8b7b0642 0x7d44cd8c49067e 0xf3a61bc2f911aa) (w 0x2b40cd81ad0172 0x1d640eb81d30173 0x11743f1874d0e66 0x31f424b85190ede))) (q (q (w 0x1c00186fb1346 0x234c45b826f04da 0x11d43cd8c37073a 0x29343f785c50b92) (w 0x1ccc05c41ad8b42 0x15443b7845d0e9a 0x17242e284750932 0x9bc13680070006)) (q (w 0x75c0e988d3116e 0x21143d287591446 0x2532001c5a9108e 0x212c46740079d76) (w 0x191c2d988cb0173 0x58c13188c30c92 0x9b609b81f900b6 0x2e60fc86470171))))) (q (q (q (q (w 0x1bfc46380030359 0xe2d980b90d8a 0x35447388c31196 0x1c136879902c2) (w 0x47460f4007826e 0x22cc00388a6835b 0xef461082c10576 0xc5e74007873a)) (q (w 0x232c1ce83c70782 0x1e640b188c3026e 0x2dec17c832101aa 0x7d446a800715ba) (w 0x9b40e08c748007 0x26746eb83ed025a 0xcf400188b30e02 0xc8406a879902b6))) (q (q (w 0x1c56e8b7b05f2 0x3112001c1f511aa 0x9f43cc85f706be 0x7d4108823b047a) (w 0xd0c45382f911aa 0xc7c1908b7b0006 0x7d446a800715ba 0x864453400385f2)) (q (w 0x1c56e831f0006 0xe17c88d503ea 0xe0018c37114d 0x2b3a003cd0102e5) (w 0xef46b141c18992 0x7e4213862083eb 0x57c295426d83fa 0x188633a861e84df)))) (q (q (q (w 0x294a3a6c1291291 0x1024300479982c6 0x23560fe81f71097 0x4744a649499196) (w 0x85c0188260933b 0x2b3e1de8a80949b 0x236a5e7c06f04c9 0x27844d140038006)) (q (w 0x2f7e1218bde986f 0x15b4622c5a91935 0x28b651685189a03 0x359a6ebc05d031d) (w 0x161c52e4ec38dfe 0x3b2635e83229d8f 0x1baa765cd6f11b5 0x236a766c5890ce2))) (q (q (w 0x236a765cecb0a86 0x236c3628ecf8dfe 0x3b4e31c86c49da3 0x37ac26d8ba3117d) (w 0x305c213881315e6 0x2ea446588cf1186 0x3b4445386490c8e 0x3b2c4338ecf11b6)) (q (w 0x3b2e00188af03f2 0x2e636285a10171 0x232c767c6490d89 0xc45781490172) (w 0x1882768cecb118e 0x233c46a87ff1016 0x22fc32486471196 0x3b444618c730d8a)))))))) (q (q (q (q (q (q (q (w 0x1462768c1fd03f2 0x3b4c7684b25964a 0x1bc2a08a4e9da3 0x1eec5b38453117e) (w 0x109c26481371026 0x232c46780b9182e 0x7e431c86490c8e 0x359c4618ecb118e)) (q (w 0x229c3628ed110ce 0x1c0446d40b991b6 0x1e344088620949f 0x7f40fd81f9156a) (w 0x2ad2310ca4f1166 0x3b460fd81f90f1a 0x2354591856b102d 0x229c3238a59117e))) (q (q (w 0x169446184c90d32 0x211c37d8c7d0b42 0x2ad43c787911446 0x7e476888051046) (w 0x234c45b826903f6 0x22cc1d48ecb118e 0xc45780b90e02 0x7ec0fc8a3e84d3)) (q (w 0x1a3400188af0752 0x2e438088b31976 0x231c13486731b7a 0x1e4455a42699d96) (w 0x1c0445982691012 0xc45781fb03f2 0x188446788db0172 0x9a605c8003115e)))) (q (q (q (w 0x190446585f51abd 0x219a310c0b90c72 0x230c5c68ebf0292 0x3b2c46386c90c42) (w 0x1e3c57986390172 0x1e44423863f119e 0x22bc0fc81fb156a 0x236c45382690006)) (q (w 0x2e652780b88007 0xe05c80031165 0x1bda05ccc4b0c3d 0x106a134c3a915a2) (w 0x165c5d74621890e 0x2ebc70488ce916f 0x132c2e548d38dea 0xdee1bd8e18947f))) (q (q (w 0x293e31884b1158d 0x2e360ad807f030d 0x2352625c6730d31 0xbfc19f48d5951e) (w 0x123c1508670951f 0x233c75688ca891f 0x3b462a2818a9d97 0x9b265ac56b1969)) (q (w 0x192446788cb11aa 0x1b1446ac6390c8e 0x219a76ac8db114e 0x7ec5c383130c06) (w 0x3b5e00188ab03ee 0x144c76cc5470d91 0x1bfc45388d509e6 0x3b2a46ac8db1daa))))) (q (q (q (q (w 0x22bc21084091322 0x1f54585839309fa 0x1df43c189b9136a 0x136c0fc8ed70c06) (w 0x23542d080031156 0x1c0446388b3114e 0x235646d8ed50dfe 0x3952765c58d0dd9)) (q (w 0x235445f8e558dfe 0x389435a850e9dab 0x394443c8870b22 0x1004331836706e2) (w 0x18042ff830f0626 0x22ac0fe81f703f6 0x26943fd87250006 0x10845604edb8fe2))) (q (q (w 0x232c4698ead0d4e 0x9b44678edb11a7 0x28c445988d5117e 0x26d476a88c70b42) (w 0x9b63f789e11016 0x18fc32088d3119d 0x26d44f088a704da 0x2a0c2e488af0fde)) (q (w 0x22cc2d081f90992 0x9b676a88c71462 0xd9c3318401110d 0x32ec30080e501ea) (w 0x1c944d28313061e 0x233c60b8815101a 0x7e432486471196 0x22ac0fe81f703f6)))) (q (q (q (w 0x18e446a88bf0006 0x180c702488784da 0x305c40a87250626 0x221c46588cf10ce) (w 0x7ec0fc86490c8e 0x9b400188ab03ee 0x7ee45388d5117e 0x39e4136c4a90bd9)) (q (w 0x11d42bb460383d6 0x7ee0fd88da910f 0x296214ac2950ce1 0x22be0fd88c30c72) (w 0x22ce0fd8a591185 0x3a542b18b23118d 0x288c30084010a12 0x187c4068813134a))) (q (q (w 0x191c46588cf0cea 0x229c45788b30c92 0x13940fe81f703f2 0x7de0fd88c30a66) (w 0x22fc31c86491291 0x132457441f983ee 0x230c3648537118e 0x7e43c18a2303f6)) (q (w 0x7e63c08805114e 0x7e40fb8ed7117d 0xc5c388aa83fb 0xe0fc81f7117e) (w 0x7f40fd8d671185 0x642001c00310ce 0x1bc55c41f7810a 0x7ee020841a83f3)))))) (q (q (q (q (q (w 0x2aa20fec5891831 0x2eba3c0c4e50a62 0xf6c1a24867976e 0xc46d48a7831e) (w 0xfbe1f788728007 0x38e21fbc3f70be5 0x38341f745f389ca 0x22ae0908b4690e7)) (q (w 0x38b2457c47f1d15 0x3b438948b38ca6 0x22fe31d8ca88e27 0x205a461c0131b45) (w 0x1c0c5fe48178ca6 0x12962d884a4918f 0x36da465c6491abd 0x3409a48cf8b42))) (q (q (w 0xbf420f412f825e 0x107e2748d14826b 0x1292469c5a11ae9 0x84466a44a5897e) (w 0x15942b5845c91ab 0xc0798ca691b7 0xe5c5fc8a629293 0x13f2531c591024e)) (q (w 0x123c0e74a839d3e 0xc4a5a3c6f11573 0x17dc35f4b878416 0x30663e78c1697fb) (w 0x251a653c4870de1 0x236a4a3c9b9136a 0xc59884fd1d62 0x138c09e851a9953)))) (q (q (q (w 0x38c43004cbb884e 0x37540b94d158626 0x368e08e88349abf 0x2e2a6dbc64904b9) (w 0xd341964dd58292 0x2bec30f432d8696 0x383615682a915f7 0x38b6020860b0839)) (q (w 0x17c471cc4270c39 0x3a2e02582309cf3 0x98274fc13d0a31 0x146a76ac07f0476) (w 0x19942fe4ed7884e 0x3b7635584051db7 0xc384873b020d 0x1cee08e8d8c820f))) (q (q (w 0x36360ac810d0315 0x3b7e29f81eb0321 0x388e09082171c45 0xbf42a08e6f12ad) (w 0x3b8616c81210642 0xbf42a0823712ad 0x1c5a771c1210642 0x3b7422e8601081a)) (q (w 0x361435584e109c6 0x54c26480450a32 0x255c4c1892512e2 0x26940b583ef1316) (w 0x17143f789b50fe2 0x1bba6c2c5a90006 0x158c287841d090e 0x3b8c77086391b0a))))) (q (q (q (q (w 0x385c2a085351c46 0xbf435e86b714d6 0xe2c19382070642 0x263413e4d858242) (w 0xc8417d8d311b0a 0x4841c583270422 0xedc5504d858a82 0x2784770c1530b66)) (q (w 0x36144bd4ee3936a 0x5fc1a24d858a82 0x344a772c3bd046a 0x48470b83210d7a) (w 0x36166c28e230716 0x1bba136c26d0bcd 0xacc3504e238b1a 0x1a9c6e14ee7854e))) (q (q (w 0x3ba62988e949b87 0x1a84775c285102d 0x27e45d74eed8d32 0xbbc44483ca93f3) (w 0x239c20f48898752 0x1ac29648e7822a 0x2ecc37d4eef80ce 0x11e43338a509767)) (q (w 0x11e600186010bfe 0x3bc636785ab0de9 0x16b60a185ad0a31 0x42779c2f11361) (w 0x1ba277ac4d309a2 0x143a77bc8b90cda 0x11d42e24ef98d72 0xc0544efb8b92)))) (q (q (q (w 0x2ec60018bb08153 0x32ba048c0030121 0xc48a4caf8006 0x1c260018708922b) (w 0x2b52386c0030e19 0xc38b4ad58006 0x2cd60018b348e2f 0x1dc238ac0030e29)) (q (w 0xc3b947718006 0x2d760018b5c8ee7 0x1cda38dc0030e35 0xc13847378006) (w 0x24f6001893c84e3 0x294266ec00319b9 0xc1bc4a518006 0x335e0018cd686f3))) (q (q (w 0x31ea004c0030011 0xc6ab4c7b8006 0x36b60018dac9aaf 0x39326e2c0031b89) (w 0xc3c24e4d8006 0xe0018eb08f0b 0x1f02758c3af0799 0x14d44b84efd8226)) (q (w 0x150443c4eff910a 0x255a77fceff0a66 0x8ec1314f018216 0x19244be4f0380fe) (w 0x10142fe4f058c8e 0x21fc04388609e0f 0x256429d88769e13 0x42c08b89569e17))))))) (q (q (q (q (q (q (w 0x16a457c8b209e1b 0x1d941194f0f875e 0x1dbc3f44f118e2a 0x1c5a78ac8871e27) (w 0x3b40e981d5009e 0x7520d5c0ff0356 0x66c027c1d3009e 0x6ac44380f10006)) (q (w 0x11743b4874f0fce 0x17142e48efb092e 0x288c3cd87550caa 0x155c2dd41ab8f46) (w 0xf344aa81aa892f 0x1be43688c7d0df6 0x1da678783af0b52 0x8c23f3c7150ee1))) (q (q (w 0x33c08487150eca 0x3c2e77f8f0a910f 0x24fc49d85631a51 0x288c70588730b8a) (w 0x1e8c0d589b51422 0x1da41e6879b0f3a 0x1be43688f0f01ca 0x16a41d786fb18fa)) (q (w 0x1da64e183428357 0x18c2705c0fd1641 0x3c3e2fa823d0c8a 0xf3278bc08704b5) (w 0x3c6e4238f198f4a 0xd0a0d5c3af0356 0x1bbc75786b7046a 0xd0c11a827c9e3b)))) (q (q (q (w 0x73278fc6b70daa 0x18ec05c41a7834e 0x1ca2790c5f10cea 0x21c0c74f238e12) (w 0x1d8c1184f2583b6 0x16c437d4f2796ba 0x3cae2648bb29e53 0x1b22796c4c90d41)) (q (w 0x168464d4f2f8c92 0x16642b28d3e9e63 0x255c03f818e9e67 0x373a79acdf5107a) (w 0x5246af4dcf8be2 0x4400b87f89e6f 0x117279cc9790036 0x160c7594f3b8e2e))) (q (q (w 0x108c2254f3d8b26 0x5842944f3f897a 0x12146534f4189da 0x98c019825c890b) (w 0x3d0e35b86e8994f 0x3f47a2c0f5112d 0x7ac29c85ec9e8f 0xa8414f81ce9e93)) (q (w 0x2d5e1008b569e97 0x27024fac15f13e9 0x9e1878311004e 0x18ca7a6c1431abd) (w 0x41a7a7c23f0872 0x16643e140cf819e 0xe9c7244f518b3e 0x386e1b88e1a9ea7))))) (q (q (q (q (w 0x6427aac4031e75 0x3d5e20d8035007e 0x23d27acc1290a1d 0x5241974f5b8c8e) (w 0x50c28c4f5d85de 0x3d7e3e689b50b66 0x3d8632d86610dd5 0x183c0fdc1fb0c21)) (q (w 0x3d8e32f865b08ca 0x18ba7b2c05f158d 0x8ca7b3c63100d6 0x3540c84f698566) (w 0x136c4694f6b831e 0x3dbe07e890c9edb 0x188a7b8ca591ec5 0x1ab471c4d119a22))) (q (q (w 0x3b7e08f8ede9ee7 0x16527bac7471bf9 0x47c0c84f778722 0x3dee0a489469ef3) (w 0x2dfa7bec1490a39 0x18dc5bfc3470842 0xcc43578dea9eff 0x1844112860e9f03)) (q (w 0x183e08b8186844b 0x2f827c1c14d0a31 0x43c0c6406780ce 0x57c0c74be182b2) (w 0x16840a48a389f0b 0x15a42b887c29473 0x3ba2083cb35020e 0x13946f84ee989ca)))) (q (q (q (w 0x2a4c2944f878b0e 0x3e26601850e9527 0x3e2e143828d0bfd 0x1b127c6c0fd1e99) (w 0xdbc3b94f8f8dfe 0x1d745ae4f9186d2 0x2d9c3458e789f27 0x258c26d8b309f2b)) (q (w 0x1ac7324f978b0e 0x3e66035843c9ccb 0x26444c089b716cd 0x136c7b184c9084e) (w 0x1974050898712c6 0x2e044b785a10cbe 0x2c9c36286ff12f2 0x1a944058e389ec7))) (q (q (w 0x18fc2e489f90fde 0x3e6e2d086750992 0x380c4eb88950df5 0x3e762d081490752) (w 0x19740508f9b130d 0x1b1437f89790cbe 0x158c6868b229f3f 0x196c33083970dde)) (q (w 0xb4c5284d0d8812 0x352c1d183ad1f43 0x1ed43f883cd07a6 0x15941b38c710f3a) (w 0x2a142b1856b0dde 0x228c686890d01fa 0x18fc4c0840918c6 0x29644b18f710992)))))) (q (q (q (q (q (w 0x19443308f9f12de 0x2844c389510cb6 0x3d8c441865f0cba 0x1bfc4bc8a31126e) (w 0x8ac58546518d8a 0x3aac38a87648cbb 0x3d8e2648a009a1b 0x3d44b18e051105)) (q (w 0x150c2ca4f718206 0x3e7e23784651c0a 0x34327adcf5b0ca1 0x5cc03880750292) (w 0x202c3a38cbb02f2 0xc443be8783136a 0x25bc35f842705da 0x16fc2ca8c730a02))) (q (q (w 0x197c23784650cc2 0x3dc4328863912a2 0x1b1c7cf88831146 0x14067ad89870be2) (w 0x25bc26d8f5f18bd 0x25e429e853712c6 0x228c2b183670a02 0x3e7c441838b121a)) (q (w 0x1ba47b083910d8e 0x140638086610cb6 0x14044c0864911e9 0x16a44fc45018ca2) (w 0x228e73282488cbf 0x288c7038f9712f1 0x39e440688131422 0x2a12486c6750ac6)))) (q (q (q (w 0x10241cb84c91ede 0x258c2ca89791106 0x25bc6398ba91ace 0x3d843748563121a) (w 0x196c23784650cc2 0x260432389870c72 0x31c2232c6510c92 0x2dcc225446f81fa)) (q (w 0xebc37d465b8bfa 0x17243f789e10cc3 0x19d4486c5a91107 0x140449b89518992) (w 0x261c23286ff12f2 0x119632888f50c8e 0x2942280c1371af5 0xf4a328c6670cca))) (q (q (w 0x275c44a48f59a06 0x24de5628bae912b 0x2104355880f1c71 0x109c33a8baf126e) (w 0x258e03d818e926f 0x3f44b7c40909f9 0x26062d08f7c92f3 0x261e115806f04c5)) (q (w 0x17f2562c13b02e5 0x31c2145c6010516 0x33da65dc0fd0812 0x19ec3504d0d8746) (w 0x51c38b4d7b892a 0xb4c1e54e39827a 0x1a8414286989eb7 0x3d866e18a509ebf))))) (q (q (q (q (w 0x524026804b1f01 0x3dc639b87609edf 0x112a7bec4750d45 0x8ca24ac4950936) (w 0xe8c3b8449b9ee2 0x2f9c4e34f71875a 0x8ca7cbc6751f03 0x163470f4f9f8ec2)) (q (w 0x4945804fa38e06 0x3e9e01d81ce9f4b 0x187a7d4c9e11b49 0x19d45d78fab8d4a) (w 0x183e042860e9f5b 0xad615782b50c3d 0x106a7d7c11f0319 0x10246364fb1806a))) (q (q (w 0x3ed62048a0e9f67 0x284470d86af161d 0x41459a4fb78e4a 0x1196232898c9f73) (w 0x26362078cdf09f1 0x1dbe3b787e90ae9 0x3a8266fc45b0ae9 0xf40964ea18716)) (q (w 0x31d27ddcccf19aa 0x1bd27dec38b0e06 0x3bb27dfc6ef0d9a 0xea437b4fc18cea) (w 0x3f1616a86a29f87 0x1e5a7e3c2230f81 0xc5a1bbc37704e2 0x2aaa3cbc36f0412)))) (q (q (q (w 0x108c79d4fc98232 0x1c0c1f64fcb8816 0x30bc5334fcd8716 0x11946124fcf9f5a) (w 0x3f461228632984b 0x2c163768b0507cd 0x3f4e3668cef0681 0xeec1de820104f9)) (q (w 0x3f5623283410686 0x4042b485711e75 0x124c24e86989faf 0x3f6e201845c9fb3) (w 0x117265bc6d1196d 0x1bec37c849d0d9e 0x21b4667886e9fbb 0x3f8623d86689fbf))) (q (q (w 0x3f8e4b9858d1139 0xe861d083ab16b9 0x13e222bc45719bd 0x16344504cdf9fb6) (w 0x10a47e54fdb92ee 0x11ec7be4fcb8806 0x35ee6bd854d0ede 0xcfa184c3091055)) (q (w 0x6ca7bec2030402 0x3bc7eb4095812a 0xbde0a682f69fcb 0x9f20d8c1b10799) (w 0x1194417427d88ca 0x20b6232882c905f 0xe021c2c4650709 0x11941be438188ca)))))))))) (q (q (q (q (q (q (w 0x2af62328abc86fb 0x29b25f2c46517c9 0x11946274a6d88ca 0x2b762328adc989f) (w 0x3172008c4650021 0x11945834c5d88ca 0x29962328a64960f 0x5a63bc46518ed)) (q (w 0x119400d401788ca 0x34662328d188037 0x3722463c465118d 0x119475b4dc988ca) (w 0x290e2328a429d6f 0x3bd2757c4651d5d 0x119478e4ef588ca 0x2d5e2328b569e3b))) (q (q (w 0x33a232c4651e3d 0x1dc2067c3ef02a2 0x34c462e4f1f874a 0x1f927f4c38b1fcf) (w 0x1faa7f5c0110036 0x3fb6008801b002e 0x2cc2069c19501a5 0x27c476b4fef9422)) (q (w 0x80c0ff832293e3 0x4400d87c09fe3 0xdec36a8ecc9fe7 0xb645d58a4314ca) (w 0x290a766c38b1f9a 0x3f361f683e70776 0xdfc6278a431729 0x17c42ff4b959f9a)))) (q (q (q (w 0x3fde07e886e9feb 0x4247554ff991f2 0x3aae04b80428213 0x3fee16986670d45) (w 0x1dc2740c6451d01 0x24127fec36906de 0x146a7ffc87b01fa 0x17c4300451b8852)) (q (w 0x2194081886ca003 0x3f443e50038e42 0x19c2803c907200b 0x73c37780990136) (w 0x146e0aa851aa013 0x3a02805c7cf1cf1 0x2e741a1500d8432 0x3ab44944b9d8402))) (q (q (w 0x56c530500f8842 0xeae1d58a5094c3 0x2d2a808cead1265 0x8447ea50138432) (w 0x405e1c88fcca02b 0x864804501983ca 0xe5c19083270d6e 0x406e2c18caaa013)) (q (w 0x23844458fc911bd 0x2e865d0886ea03b 0x34a80fc14310d9 0x82418740d385e6) (w 0x16c12d502186de 0x40961808ea2a047 0x3faa7f9c0171fe5 0xdbc4e04feb802e))))) (q (q (q (q (w 0xeec13e49c18056 0x40a62088f3aa04f 0x3f367e68c35189d 0x8ca815c2f91d45) (w 0x3f7c438502d855e 0x244455588909fbf 0x28c35b8a44a05f 0x73c19090090422)) (q (w 0xcfa051c99f064e 0x1c0c7664a45847a 0x40260ff8cd49d9b 0x40c61c58bf914b5) (w 0x337a819c7032031 0x4040778fe50e2e 0x409e1de902699bf 0x96a81acd311d99))) (q (q (w 0x3d5281bc23700fe 0x1d9c1194f558816 0x3ac07d8716a073 0x40f633e86f6a077) (w 0x40fe56e82bb04b5 0x269450885f11319 0x410e367876ea083 0x41167568bdb1e1d)) (q (w 0xf2a807d00f1679 0x19f434d50479982 0x109c5ee8516a093 0x21a4819887097bb) (w 0x40ce18380fd2006 0x972808d0111795 0xa1c107504b8452 0x2bfc7b486faa09b)))) (q (q (q (w 0x8f430f89849ed3 0x413e32b86550456 0x22b2828c1dd202d 0x305a829c1ff15ca) (w 0x18ca82aced71416 0x415e3238a4f949e 0x221282ccbdb0c61 0x400a82dc8a501ee)) (q (w 0x283282ec90f091a 0x417e0ef85431bea 0x24a44f68a0b1dad 0x2f5c31950619212) (w 0x77c2a1818aa0c7 0x419e5aa86a0a0cb 0x20f2834c0e51555 0x3f4c672499d933a))) (q (q (w 0x21142ef85d90bfa 0x2bcc0c3818d134a 0x2f7428b806f0fb6 0x17c417c84270812) (w 0x136c4ce902b1312 0x3f727e9c8bb1306 0x41044f08717075e 0x1fc43f78a1d00aa)) (q (w 0x25ec5ba856d1afa 0x267481589891fa6 0x229482d810101de 0x136c4aa898320d2) (w 0x3f7607288bb0b66 0x1afc27884631d1d 0x1bfc36286470bee 0x2e5c17c84f30d9a)))))) (q (q (q (w 0x2bcc42288bb0a26 0x39461f81371342 0x2dd400e4e8f878e 0x41060ad81570ff2) (w 0x41ae44d80f710f5 0x41ac53d8693079d 0xcfc1ce86fb2082 0x41a47478add046a)) (q (w 0x2bcc3d287ef108a 0x4dc4d087e3136a 0xc8461f821706ce 0x414c17c8fdd15ca) (w 0x3a3e2d983c701ca 0x282e28b8a0b117d 0x19244848929120e 0x136c37f86c50c8e))) (q (q (w 0x3f76747890f0b66 0x2b2c010802918c1 0x29ec46787f3019e 0x33e0d4816b0992) (w 0x3e6c36486471211 0x410648285130a8e 0x13cc7ee8905019e 0x13e2067ce8f121e)) (w 0x1fc45818a11201e 0x41744828b750ada 0x136c74780cf111a 0x19f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,2398355985746165415956),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,6247229765882061438279230744051718),(22,126033025614159698469126149),(27,66800826099900788803485832),(39,1288081174635429895),(46,7969961814377993674887),(49,13825794191),(51,972869339471618183),(72,386578382959305069783817540949021120692241),(74,47193029724323313617874886896212115460),(79,544759511306622050728527675525),(80,9187550532977523703905),(81,66497856869820771425558676),(84,47522051017481406482645613344060481540),(92,33249297426094277888819238),(103,3712099413241905680530168793694229),(105,130869245478018421174206483),(131,144295177574126863061208438789530416365572),(132,886453928013460644046087569431),(151,954862087519273109),(154,1031423831812808851),(211,544759510679549845812714553484),(213,53330676514869),(214,1031423832416788613),(216,11806335077677747380245),(220,102265387180181),(224,468427693735067656),(225,8301904127414055993492),(227,66498963579883003948712076),(250,869295345343258793),(251,7969754636150751002757),(252,972861642218053641),(253,71335183677961896250147013),(254,9445746394416463446176),(262,1315079681447600132),(263,1315106069726666756),(270,92368640614409),(274,71335183677961894102401192),(275,1049447026616762533),(276,1026919682631049348),(280,1324087980348203014),(281,1324114368627269638),(291,819750800968704134),(292,1035923583082487942),(293,1035927981531652230),(308,1400686561704026167),(310,9445746396616225054880),(311,7969961829224420925593),(312,1806001728584532012),(318,102266259734690),(325,881501563393400308432514744324),(330,130307430383793),(331,99517749108884),(341,1288081173763186710),(346,13208337187768711503919),(353,125355601207437),(359,175926222905361),(373,864796143695265936),(379,1396163717401862163),(386,837769598330101906),(388,124826092322162294972129317),(406,1396149423549374502),(425,128150638163960843855085594),(427,1044961022799356068),(432,100067639189659),(443,32038895677780574146494492),(444,32038784983802034472189980),(445,1031430430090764457),(446,869298643609600157),(448,851279847053607069),(450,103915527094429),(452,106115020120092),(457,1540284404713824326),(464,1783483730917580844),(469,2150158270771006118245676999983148),(479,12886466742),(481,1126023616867565729),(484,1391648023146627120),(503,548888),(507,216060880781411),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(524,125358554316997),(525,116561924366468),(526,125358017388676),(527,1026939476591943827),(536,12027736550504854511622),(538,8191327264457945718919),(541,3579060210201847570461),(542,126457663250566),(550,30528513252088372059619348),(555,1567305453124837404),(558,15053020595190753755202),(560,923326993851793540),(562,9261089778303346426006),(563,932334193106534532),(565,5839167543),(566,986377388634980484),(567,15384967400829514850329),(568,119860593524899),(572,484579704875981214396874133141171615416356),(578,140751247286460),(581,130307430523052),(582,16711950489),(583,15906668685),(586,1477237858758156356),(587,123160269398222),(589,32040297616812779986280454),(592,108211847831768195333365839),(594,27716673615),(631,9224371956933029240979),(632,981902380739747991),(640,1860069665540857938),(653,1540278906819895303),(658,14966907031),(682,126035018123768025208995866),(686,122608030015634),(703,77379554476576516559077533),(718,193520556793885),(726,1540281106178916377),(744,8302003222551192674454),(761,1121518367436087446),(763,15436906723),(769,77379554481080115649847449),(775,6235720159176139391109),(784,130306356584580),(787,576949881743031782161245421718),(790,1531332180906229780),(808,269902968825080357342314709038),(813,32644834507279763107266628),(814,1396207698068299829),(815,67077122302032),(816,210014103650369),(820,1639370194458083372),(824,130307430383788),(827,196819494387791),(835,16040902862),(836,16040706222),(856,1927607717301207090),(875,1017933926738911410),(889,15938455307377982300208),(900,1751936540138848260),(901,170427993604121),(902,1769950938648330244),(903,6715317457704702353462),(904,3449113),(905,15237379929192538488851),(906,1823994134176776196),(907,1842008532686258180),(908,226505905651804),(909,1751958533056086060),(910,153933305774085),(911,841869352861222924863956205588),(912,810733700538114069),(913,153935184863237),(914,3547445),(915,436900846740488214),(918,3318025),(919,3350793),(920,3318029),(921,3350799),(923,1769972931565568044),(924,126035017979635242799349786),(925,7969808679346279424133),(926,887303695062114436),(929,2629913),(931,3514649),(932,3547417),(934,959366238378991749),(935,3350811),(936,3416349),(937,3547421),(938,3383583),(940,3547423),(942,3252517),(945,3252519),(947,3350823),(948,8781695141205171814550),(949,14499618272979467206722),(950,2398355979149095649300),(951,262472305979671133941301526556),(952,1819512527466643500),(953,1842030525603495980),(959,11363577184513824161817),(960,123709488275604),(962,51177427936563469212387987540404125700),(963,3579091736499086557254),(965,3449143),(968,3547447),(969,14942340130748496445506),(970,1878068121400131634),(971,11363649248705133256724),(972,968374537145360519),(978,3547457),(979,3187015),(980,3252551),(982,3318087),(983,3318109),(987,2287643984011888607240),(988,968391031027835033),(989,3514697),(991,80273342496875),(992,92368775725188),(993,14610298737421724516418),(994,1026900988382969956),(995,954843394345042004),(996,864771401797632064),(997,963850593599782998),(999,2941269),(1000,3449173),(1002,3514709),(1004,30528845325015145043435542),(1006,131403921899695),(1008,2109625640725028670359478737354774),(1010,819735405523927094),(1011,262463237744553761983627837444),(1013,1035908187637710950),(1014,684627416702812184),(1019,436900845264027665),(1020,1008886589873487968),(1022,810728206269186100),(1024,46732935602201),(1025,3449189),(1026,3481957),(1029,3383655),(1031,3449191),(1032,3481959),(1035,32946918338680239438708780),(1037,657604719426961424),(1041,3481969),(1042,972865490711134341),(1045,1860053722890649650),(1046,1040435979809554582),(1047,4422080338314117699579800034803847),(1048,3800484190580992409622),(1049,83572548050968),(1050,7084373967159050666048),(1051,136354073264332),(1052,7268841412844082880644),(1053,8560320698775009263749),(1054,1116993323170717828),(1060,118209782243481),(1061,13134550210374361849892),(1062,1950106471769759794),(1066,1481731012152557588),(1067,8560329705973257527465),(1075,197370525311070),(1081,186922681524277),(1082,1544768760739938326),(1089,495449291633590337),(1091,487301631484059928958990654722889727778820),(1092,2398346975800010866710),(1097,66196437058138960729112723),(1098,115767265224433358701256726),(1105,69521204589670400355795111),(1107,636366469308212113727013699720),(1109,815235655193903188),(1111,1153040266158547149),(1113,15053034108739421585474),(1115,210021687181415),(1116,1153058958862942412),(1117,1031424932129874068),(1118,9445800444210068480197),(1119,196819494412358),(1121,1035946675980648595),(1123,1013416031312691345),(1125,77682671420237205743247529),(1127,436896997979987990),(1129,463924093772251198),(1130,869295345544569001),(1132,9445759910163886284948),(1133,123314344747336099095494722),(1139,972894629648474259),(1146,2398346971949840891912),(1151,959359089875525766),(1158,60479649742913),(1161,70126147164367078200475797),(1162,484579372508127609298420768501293839138852),(1169,1540278906014556182),(1172,1035926876180766772),(1179,549496336056827991),(1182,119998505593084561080893444),(1184,126455917699124),(1186,1396163717603188789),(1187,15237433991081509568534),(1188,14942159953224739758086),(1190,824258248953725061),(1191,1396151622304178198),(1192,6913007681),(1193,63777589254200074196631684),(1195,136349240836228),(1201,7969714099905612619911),(1207,1531279404348096532),(1212,12544240880419607060505),(1216,12618009843414642122777),(1219,1044931881914916873),(1222,881516070503235683983752314957),(1223,175926223011895),(1224,1540287703718486098),(1225,12618036870511105556559),(1226,75567014373941497767108661),(1227,2892057),(1228,3481929),(1229,104465887043734),(1230,9150409318808891367575),(1231,846776247090651269),(1232,1540282755446382614),(1233,210013029818430),(1234,3416421),(1235,3023205),(1236,1265563178176659478),(1237,3468379737509561810952),(1238,108313439240333),(1239,1261037034399662085),(1240,11363577188362316300313),(1241,11363577188362450542617),(1242,3383639),(1243,2810185),(1244,3383607),(1245,69823731201487537983512728),(1246,2287643992258225815572),(1247,3136225745947647483926),(1248,2028411816040262799992341643018246),(1249,1071984270166614182),(1250,1261055728110739476),(1251,210014909030462),(1252,3210012724991399206932),(1253,1544748417559986184),(1254,1265563178176757782),(1255,1396183508611162134),(1256,1589822349669490710),(1257,1544786353395785750),(1258,136349710622855),(1259,1540282755446104086),(1260,9445795936212126179476),(1261,1396149973036736534),(1262,3468379745758382317621),(1263,23019135070),(1264,3383679),(1265,1540278907021344823),(1266,47834460569655),(1267,10330559503190271901704),(1268,11363568183911840456729),(1269,141303955062848),(1270,13208364209916567396422),(1271,8117540287063797440665),(1272,1535784103621312534),(1273,2398355985748044693540),(1274,8191327264458348617881),(1275,3137889),(1276,549495785898360912),(1277,1544781406935744532),(1278,1873550777609060432),(1279,1535780805556273232),(1280,226505905651792),(1281,235851754487888),(1282,176478126587984),(1283,29319919473864323361112112),(1284,1855543526596149296),(1285,3800484194429417701446),(1286,6752319063033396625460),(1287,13134550210373355077668),(1288,3416405),(1289,2892117),(1290,128105990357056),(1291,228704928890960),(1292,187473242849360),(1293,1860038327513047062),(1294,3579091739247999860806),(1295,227056533880894),(1296,194071185047614),(1297,3514721),(1298,176478126571600),(1299,1932097572764876880),(1300,1724931989905834064),(1301,25692699239112873404039188),(1302,14094852763866106617878),(1303,12654961887705280823366),(1304,16712007873),(1305,67076719509569),(1306,1720442134173589559),(1307,3137857),(1308,3579060199205053530137),(1309,495447640419844144),(1310,292766964819312678),(1311,193520556802065),(1312,75867068865325044331724948),(1313,869296994543542434),(1314,1040435979809603753),(1315,11363577185613537116185),(1316,3137905),(1317,140753327587507),(1318,8560104494653659848837),(1319,8560329705974331129990),(1320,262470492037476332793191841836),(1321,824256599686299783),(1322,103366241001619),(1323,117110606307475),(1324,136904768676053),(1325,1153058958325850293),(1326,990910129817165977),(1327,124258908332187),(1328,855784545856987271),(1329,140751784026269),(1330,9445723861023284641954),(1331,210013633888318),(1332,972894631594533012),(1333,103366375415956),(1334,105015844151461),(1335,3416373),(1336,2213848007114865426452),(1337,2793781),(1338,25692699239113973116993556),(1339,2924885),(1340,257522057164249056065618214932),(1341,193520556761168),(1342,8781695141206178586793),(1343,99517748977812),(1344,855784546259771542),(1345,8458606640825314068308624958464037),(1346,3579082728199984545812),(1347,972895730301034646),(1348,1013428677709955220),(1349,127554691555464),(1350,140752253845613),(1351,104466155495590),(1352,210013029883966),(1353,8191327264456335212694),(1354,999920078253867162),(1355,981901280825409620),(1356,1531270607113969684),(1357,8560329678483520290951),(1358,1126036811141259421),(1359,210022760693822),(1360,14094852755069543628822),(1361,1860038328989499414),(1362,1589822351347269654),(1363,2695449),(1364,1013428677710069908),(1365,100617461932180),(1366,1153027619291373721),(1367,1860016886029533206),(1368,141303955652672),(1369,1585328098240086065),(1370,1396151622304153638),(1371,226503757905980),(1372,71637267518359673010102420),(1373,7969714102104837128325),(1374,6678505073388205277318),(1375,1387154318989631508),(1376,1540284404713799750),(1377,1724930340168548374),(1378,1261038133911388179),(1379,117661570228358),(1380,21475369008),(1381,3449161),(1382,3837359668177857445896),(1383,869295345141883030),(1384,3137847),(1385,4501428926438655279142),(1386,262468981064678267941168398340),(1387,3837359667078345818120),(1388,13134568226422340083780),(1389,636371306339849828376350466217),(1390,103915996954786),(1391,194071990353982),(1392,62870636653085369849487502),(1393,1387141674270367780),(1394,100617461989524),(1395,66497856775238581375606917),(1396,23623114832),(1397,1062977070778040389),(1398,16711876713),(1399,175926222970928),(1400,1044961022799618212),(1401,3514711),(1402,3579091736498750930966),(1403,180871340654600),(1404,210013029646387),(1405,886458763938104537795170590758),(1406,2109620688359891957056469400207368),(1407,1396149973036736550),(1408,8449599696438547349637),(1409,436899747228958790),(1410,115461861497060858986233950),(1411,77378373745326065200660625),(1412,100617461932165),(1413,1396151622304178214),(1414,124259512500402),(1415,12544222866021097578525),(1416,3394583752915957235732),(1417,117659019255903),(1418,23623114846),(1419,194068164886588),(1420,3579091739246523301948),(1421,1026926273861558336),(1422,3579091735399373381661),(1423,1540282755446382662),(1424,2398355985748044693524),(1425,23623114844),(1426,28412966863738020437475350),(1427,136904768659609),(1428,1441187619047702545),(1429,1153058409375604889),(1430,153941761531912),(1431,193520556818449),(1432,1531279404817883218),(1433,574455261395439747099699593254),(1434,1787965337157812228),(1435,11364045576467592421401),(1436,3579060210201176481821),(1437,1153027620096827559),(1438,1026919676791791668),(1439,1026920776303419446),(1440,8560320698774472663204),(1441,12544222866021097775172),(1442,292764215704682534),(1443,77379665161529161589956756),(1444,1531305793096949828),(1445,103366375415972),(1446,1017928977325973682),(1447,2810165),(1448,1950092727203282982),(1449,1855538577518755910),(1450,3023201),(1451,1040433780048076967),(1452,154485746286640),(1453,1477237858892300356),(1454,1783483730447679532),(1455,3984965147614998298672),(1456,1589827848435712068),(1457,454916894853079110),(1458,3210116313280386637844),(1459,1477236208819634246),(1460,1130506872711053460),(1461,153935319080980),(1462,3579051200253008257044),(1463,436899747094626324),(1464,2531609),(1465,2924873),(1466,1585320400987529245),(1467,102770058244436240212721684),(1468,15384967400829044949012),(1469,103366375415941),(1470,137995219501121),(1471,846811137941312940441556729943),(1472,136904768675993),(1473,3394583760612538630164),(1474,27808430166937916458303496),(1475,11363649242107861958661),(1476,1396146124410372121),(1477,3800443658184345960468),(1478,6752269527285920596103),(1479,68010194893611054185111712),(1480,62870046267194771252543621),(1481,972895731307806868),(1482,9445602261084029599904),(1483,210014908899393),(1484,13134568226422339821604),(1485,945894392933638166542572634174),(1486,963870937517940888),(1487,124825649627337670324174870),(1488,6715317487940734992405),(1489,16711950549),(1490,77380476876837741833658546),(1491,7822122132367738052740),(1492,140754200305879),(1493,140749636509869),(1494,1477237857079926792),(1495,210014909030494),(1496,262466865186185465618499870747),(1497,4058752122259763609648),(1498,25692699239099677586669576),(1499,3137895),(1500,12886466733),(1501,1121523316177813670),(1502,117657945956485),(1503,136904298913985),(1504,8302007728900404797638),(1505,1013430327178879174),(1506,107606942200102011332231188),(1507,1117010917370028164),(1508,3468402264857574031380),(1509,102767107247278954608328724),(1510,463918595878207510),(1511,1044931881915940873),(1512,1481698022776799240),(1513,31435023104297871358459912),(1514,102767107193236858792738836),(1515,109413689344135),(1516,9150431837907345137798),(1517,16040648878),(1518,31435871762645741942112264),(1519,8781695141208258961583),(1520,7969961830870668173448),(1521,1607845547359404080),(1522,77378373722804218773110941),(1523,13208422760010325221446),(1524,267426484283635822124312592404),(1525,881490686160437096613543714884),(1526,193529012559952),(1527,1071983720075149383),(1528,107598382910851809831845897),(1529,136904701681880),(1530,846776246755106969),(1531,9445602264932722991264),(1532,138001327235220),(1533,102768140246985460593344580),(1534,1126026365982359730),(1535,1724930340168572950),(1536,68010268703105347361185942),(1537,13134969046789176180772),(1538,1044962122311188591),(1539,126458065182804),(1540,1044962122310688903),(1541,9445602259984048193684),(1542,7969952822025031950489),(1543,8560320698771720708229),(1544,124807187701924),(1545,1477237856945709064),(1546,124806717800596),(1547,1612345298226176038),(1548,1535784104560877606),(1549,1040432131183132807),(1550,105565935607982),(1551,1031423832416747653),(1552,100617462079638),(1553,3800452653287429603376),(1554,9261089783251350077590),(1555,13208364209916567396390),(1556,8412580089357472694422),(1557,117659959222405),(1558,100616455241791),(1559,100615380787239),(1560,175926223011888),(1561,100617260679231),(1562,9445602261084432236694),(1563,227055460048958),(1564,140753327587451),(1565,140750105829485),(1566,549486988798468118),(1567,864791745917010068),(1568,1153042463503786149),(1569,136904298922177),(1570,436899747094577172),(1571,954848893111279751),(1572,104465887043719),(1573,1657456061760471120),(1574,6493974569610130817105),(1575,106115557081250),(1576,136354945851492),(1577,115460939186881518575009854),(1578,1130533264211607716),(1579,1035927976699158551),(1580,7047444454062500708488),(1581,103366241173637),(1582,77379665039928123897168032),(1583,12544240884268098887705),(1584,1477237858892283912),(1585,3579051200253008257049),(1586,3394583752915957219336),(1587,13134824931601100324932),(1588,7221379674952900441184299689615428),(1589,130307430383781),(1590,1032498818955718821412696924228),(1591,968389381894357087),(1592,15384967400829514850324),(1593,140754200223957),(1594,9445759907413227905192),(1595,869296994543485073),(1596,693309292636407484270724194324),(1597,14647012062339038109700),(1598,210013231210558),(1599,15053020599039849799746),(1600,13577299091390624038989),(1601,1130522268155822230),(1602,1720545488266518553),(1603,202317321011248),(1604,3023129),(1605,1116998822943662096),(1606,123314344747337198942650434),(1607,53332421550142),(1608,1396149973036507155),(1609,1531277205727518788),(1610,193520556793941),(1611,140750105714781),(1612,153937332346899),(1613,3579091739247865479188),(1614,3394583749619435642900),(1615,140752253845691),(1616,125358017388709),(1617,210014103674935),(1618,8117540287063797440645),(1619,1044931881915957381),(1620,462801633332184016474644802299873380966406),(1621,981897982156210240),(1622,1720545485649223727),(1623,520009944837184115238035664138707692535852),(1624,1657454962383061072),(1625,53199119357155448965939336),(1626,193520556744781),(1627,25636356155),(1628,153933305675783),(1629,15385039467769401614361),(1630,170427993727001),(1631,154489571754046),(1632,210014908588079),(1633,25636462654),(1634,4462662491399397460933783316537352),(1635,1603340298196131876),(1636,131404324577447),(1637,1396146124343336982),(1638,886461786031288140784655122479),(1639,106115154485396),(1640,13134568226422474448964),(1641,119687567288490562035482690),(1642,106115154485412),(1643,17614157431096058850378155918396276740),(1644,9445723861023552995476),(1645,25636462686),(1646,63472786966907651102848931733105393708),(1647,56494339979131811446129343967487238150),(1648,990910129817288852),(1649,175934544551998),(1650,140754267373677),(1651,1720568578346590287),(1652,108312969494662),(1653,8523251546600273993878),(1654,84631485896109622806388758),(1655,210019539697758),(1656,972895727079120967),(1657,1657385142991724561),(1658,1603340298196131908),(1659,210014103388219),(1660,2150187984959095415146879673450502),(1661,981902380337037398),(1662,9445602263833748308143),(1663,74961592143371466979074180),(1664,436895897260105748),(1665,176473294143496),(1666,129757137567931),(1667,1265568675265019912),(1668,8781690634858913194150),(1669,12101532542244747280389),(1670,210014103412795),(1671,210022760923230),(1672,7261652348774667755357265938145318),(1673,8412688192243149996164),(1674,257522057164172478927826354196),(1675,193520556802127),(1676,1026940575633998021),(1677,67103352950441142543122578),(1678,2941239),(1679,1616826354777866278),(1680,14942340134597927993410),(1681,14610298741271156064322),(1682,3579091735398031007769),(1683,1878047779361161236),(1684,1121517267924459668),(1685,1878059875465732164),(1686,1400649722359873544),(1687,69823657410009289765077124),(1688,12617949347),(1689,9445602263833278390417),(1690,3579091732646768836616),(1691,70126220933327874010955926),(1692,70126220951332925597876358),(1693,1589821251701473300),(1694,1589821251701587988),(1695,3579091739247865643028),(1696,16040706225),(1697,549499634189058140),(1698,60479649620016),(1699,16040730798),(1700,15053002578593220976646),(1701,12987985065750416711748),(1702,1396151622304153622),(1703,1396151622304153625),(1704,130307430326404),(1705,6653437518339196800118881595719705),(1706,1607835650211070020),(1707,3456759802610970293228846808983953707041439748),(1708,13208337187768711651407),(1709,1477290086164463684),(1710,1044928031409709095),(1711,3468379745755899019284),(1712,193520556703823),(1713,855784546461147305),(1714,119859250946199),(1715,140754200223897),(1716,193520556818524),(1717,515044718053547161499015979150),(1718,846776247694631065),(1719,16711950552),(1720,4381525415373278522137955332702352),(1721,945894395922037728631644209222),(1722,463922444504809534),(1723,7969961814378463568020),(1724,69521536635570077949935753),(1725,7464189208867756729366474184327196),(1726,3579091739247999860758),(1727,7969817696441138839687),(1728,1540298698834763798),(1729,121510330433564),(1730,8265100717857529208985),(1731,4058720597063177470007),(1732,13135149190774271000644),(1733,29319919505400513654079508),(1734,7969961813278951940243),(1735,16711876801),(1736,3579091735398031007764),(1737,3579091735398031204381),(1738,1860038328989687830),(1739,7969961822626344386713),(1740,13577290084191100600337),(1741,56631359102998),(1742,126458804101254),(1743,69521204589670402033369222),(1744,8486475169637499846790),(1745,58035191665068833410031680),(1746,210013633912897),(1747,4058752123909836505136),(1748,3726679202636424151060),(1749,972865490711117959),(1750,68623545450574200442419604513853259820),(1751,28413151353713248545513494),(1752,1121526065091354820),(1753,972895731307823254),(1754,959366237707739270),(1755,9187509969790390550692),(1756,7010587004609248796804),(1757,549492487162134590),(1758,1121527164602982497),(1759,140754200355045),(1760,136903627808961),(1761,210013029818447),(1762,56826646987983072070380302455355416580),(1763,272378244514564324466885181462),(1764,77378373745327714468077713),(1765,1724939137671037008),(1766,990910679573217349),(1767,31435871794169839821815828),(1768,3800484189481279455252),(1769,1477237856945774609),(1770,31133234447846164322787348),(1771,65289927183388373549236359),(1772,1855540226450571272),(1773,272378244514514777173261467656),(1774,1153051262080164028),(1775,86441664509200697686990870),(1776,32644834507279763442909204),(1777,7969961830873688367239),(1778,1531279404817883156),(1779,1603340847884836900),(1780,3579091739248268337174),(1781,12617964804669589348377),(1782,1126026915805282482),(1783,1387141674270367764),(1784,990910679573217413),(1785,3579051193653321211926),(1786,7969754636151019479173),(1787,16711950551),(1788,238045945315348),(1789,887312492832915590),(1790,1261037034668236822),(1791,66498779337639292866560134),(1792,12544222866020157857817),(1793,12654903331561725681686),(1794,140754200207513),(1795,193520556802135),(1796,1121523316177100897),(1797,25692072022796618007199769),(1798,886458763716739078921877053478),(1799,1126036810805813429),(1800,436899747228958742),(1801,436899747228958775),(1802,8302025742199402438809),(1803,1031427680908943508),(1804,1031427681311695017),(1805,11363577191111095369757),(1806,70126147164355531113824388),(1807,1153051261744455837),(1808,1153058958325850269),(1809,1126029664315736221),(1810,1126029663510429853),(1811,62871263855893024783581320),(1812,1950091627557437460),(1813,69521425955105635693084806),(1814,128106796458149),(1815,77379554490087314904318097),(1816,2924853),(1817,972895731106570390),(1818,8302007716801951219860),(1819,9187491964736656031892),(1820,15089828501747556081668),(1821,3579091739246523244569),(1822,13023838211936606199833),(1823,1121514519011106964),(1824,1121520016569286804),(1825,972894631594926228),(1826,7969880736940317376645),(1827,75263639126312641648279686),(1828,2398355985748178911254),(1829,1121523865665151129),(1830,262470492037476332793527459884),(1831,1153058409308528856),(1832,238047958835225),(1833,633900564196007928050386378900),(1834,136904768757973),(1835,999917878962176135),(1836,180326887071811),(1837,1121518367436087431),(1838,495449291633590334),(1839,136904768757975),(1840,70126147164364328817426564),(1841,8560320698774942154884),(1842,972895731106242695),(1843,77379554490089514531528857),(1844,1607845547359404112),(1845,33249445004552116728627268),(1846,153933305790481),(1847,8560081976655523029127),(1848,972894631594533017),(1849,118211795460249),(1850,9445858986602882359442),(1851,1130525566757953671),(1852,13208364209916567396439),(1853,15385134050509878386741),(1854,238047958605844),(1855,968373436022988947),(1856,1040457421158686884),(1857,123709756727450),(1858,1126023616666280117),(1859,549710667370013849059780083844),(1860,140753327849683),(1861,1324087980348203017),(1862,8560329674634894049415),(1864,999919528296767638),(1865,136904701575337),(1866,1013428677710069956),(1867,15435694147),(1868,100616455241875),(1869,8560329682331811217544),(1870,881490688447486558743294615620),(1871,12617996332616565071891),(1872,103915996053532),(1873,1040432131183288470),(1874,959366238378950809),(1875,972885831676248197),(1876,123160269275341),(1877,59243416400319521383055493),(1878,1040457421293019305),(1879,8707854090377985540253),(1880,21475369020),(1881,981897982155882520),(1882,15237433991081979469849),(1883,9445858986605231325346),(1884,792726454290980997),(1885,792726454291046533),(1886,14094852756718811070486),(1887,115465033783040500491018262),(1888,53332152950806),(1889,136904298913945),(1890,53332622712849),(1891,1013428127954018457),(1892,116010624778388),(1893,1153058958661353629),(1894,8301904127414525771936),(1895,140754200338601),(1896,614085967227608350223638904980),(1897,17181909097),(1898,8560113501852780404871),(1899,1540287703248683030),(1900,9187523506980572004504),(1901,13134550210374361784388),(1902,1603338648727216205),(1903,8301994206003068993669),(1904,210029672849463),(1905,27716673591),(1906,65591346981561035033682073),(1907,1657381842846081063),(1908,123709488275652),(1909,32946918338680239438708785),(1910,7464199112388218563836118896836674),(1911,999917878961823879),(1912,210014103625815),(1913,11363577188362718978073),(1914,1013429776952729733),(1915,1153058958325940397),(1916,1022438075987951764),(1917,193520556818509),(1918,7859069666459330330756),(1919,119311306506264),(1920,9150292209824074612868),(1921,8560113505701406646407),(1922,1121524411662123108),(1923,13134568226422340206669),(1924,8486263457566811160592),(1925,1121515609998917656),(1926,1116979029519540358),(1927,1071983720276615337),(1928,30830043577577798159613956),(1929,12876304794493026664514),(1930,2150165702038314504837535380291612),(1931,6494015113553259995281),(1932,238048629997628),(1933,210560839303228),(1934,4787193416905345592303111338434710),(1935,122105418783589787358388268),(1936,463926293265104934),(1937,1193490186344906756),(1938,7969754634501483577489),(1939,32038674285319895036256262),(1940,1720435536634175550),(1941,4058752123909970575408),(1942,1657385142991986736),(1943,136904567357609),(1944,3579082729299831668756),(1945,3579078225700204462100),(1946,614083548232077333611588821138),(1947,3468379745757912309780),(1948,1008926177124515936),(1949,262470492037476332790507159556),(1950,995408777883877400),(1951,12101532540046865457220),(1952,999917878961954963),(1953,140753327849651),(1954,7822122094977765023765),(1955,954848886466486293),(1956,77379554481079565961142425),(1957,8744747577974843482260),(1958,423386199433093140),(1959,8560329705974398263431),(1960,119687567288493311217205314),(1961,292766964819312662),(1962,262470492295739758674184388614),(1963,7969948315126936633497),(1964,8117526774614708363397),(1965,1441187619047702573),(1966,11437373172956055117849),(1967,1657385142991847469),(1968,63472786966907651287316372469731147820),(1969,27649646686),(1970,117661570228361),(1971,1071984270166999175),(1972,7748648080279106338557022062419974),(1973,972865490711109768),(1974,463924093772275774),(1975,103374594950219900188172295),(1976,1819512527936544812),(1977,13208364209916567281715),(1978,1932073379146440726),(1979,67708000341201094096462013),(1980,7969952794534355206277),(1981,15237433991081509568537),(1982,12752183459),(1983,56829324605287432133439569433671221335),(1984,115465624137407002751582270),(1985,12617996332616565317651),(1986,7969961814378463568008),(1987,1013428677844312197),(1988,7221082576900328431826064871538724),(1989,13134550210374361653293),(1990,423386199433322521),(1991,16712007905),(1992,15089914069593136472110),(1993,1319612968828518444),(1994,7261914759720135192425719178895430),(1995,14094924818162213503038),(1996,126457663250599),(1997,6913007703),(1998,4058720593213074628633),(1999,1765467132109578246),(2000,2150158270771006118245676664365102),(2001,129757473153181),(2002,8449599696438547423365),(2003,66498188942734347585355909),(2004,227056064143425),(2005,13208422760010325221414),(2006,14094924818162213699622),(2007,7969952790685863182469),(2008,116561924366473),(2009,126037453485805520191979605),(2010,13134550210373489418276),(2011,130881604994736979389620253),(2012,119989023840511190087385094),(2013,64080189707046046227693714),(2014,8412728728486946447528),(2015,14094375442785053294686),(2016,7464184256805515684369162813669442),(2017,1720442135247331383),(2018,13577290084189959888913),(2019,8449424029661579591814),(2020,100617461932185),(2021,262470492369558261266127536146),(2022,77378373722800370482413718),(2023,115465624466195064384446558),(2024,8560329705973257527431),(2025,337597496235081549359831274382308437319765),(2026,869295345343234198),(2027,2150165700526935801809428260470790),(2028,1657384043480211527),(2029,121503216304156),(2031,5608476766340550918168),(2032,1639370194458222636),(2033,1026942217787015196),(2034,262471398990104467994314973190),(2035,77379665039931973060329632),(2036,9445759892569351061664),(2037,981897982156128310),(2038,1035947774888738918),(2039,1878056576125411410),(2040,12148039828),(2041,119860593524904),(2042,13134568226422474448932),(2043,6715299436706505596949),(2044,6715425574331791884309),(2045,13577272068142182965293),(2046,14905446628856040955950),(2047,8264952076524132671509),(2048,13134550211474074664996),(2049,810733705034899477),(2050,8412399899736201928725),(2051,8412526029114077519893),(2052,106115154485411),(2053,12581174911410442641495),(2054,1040457421158785193),(2056,56496206213384737306448047274243653652),(2057,1031427681043259561),(2058,58337423119986235807146134),(2059,77378373722800370482413725),(2060,77379554359464781218594973),(2061,8154388734265932357696),(2062,756688853662072860),(2063,810731501649297431),(2064,11363649248705133297709),(2065,6494015113553259978887),(2066,1040432130579153043),(2067,869299743725289634),(2068,17614319690375003757757909580850020358),(2069,1040432131384615062),(2070,1324114369768120326),(2071,7084364957205177745436),(2072,1153042463839395988),(2073,557128332270352583780077051925),(2074,8301904131263621832864),(2075,6494042136800291659911),(2076,1842028325774876678),(2077,15089819494548301324294),(2078,210014908694575),(2079,472950223430474610530325905544),(2080,616561847232248024238257791028),(2081,304565289740617075101947936796),(2082,1040457420286312617),(2083,115464222238879153125818415),(2084,1657384043479957551),(2085,574473093641755076055350427780),(2086,1315106070867517444),(2087,13208693008427788361832),(2088,77378373722800370482389145),(2089,100616253898804),(2090,3800484190580791099414),(2091,75264155684703894810968198),(2092,8560329705973324562598),(2093,1116978479696093205),(2095,5050877119641942193117049314795572),(2096,4665399900503324351487861995241494),(2097,70126220951324678992216199),(2098,9187491944945446731924),(2099,1589831148581290032),(2101,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc35f80df07f9 0x20d666788349d1f 0xbe414b8fd5187d 0x2b9410b8834852f) (w 0x3dc1c58890906b 0x2aac14b88351fbe 0x39419482f90642 0x3f7682f8e36906b)) (q (w 0x12b43608063194d 0x25c0608be50196 0x1fbc597885105ca 0x26840428df5136a) (w 0x18e0ee8137141a 0xd04484839d11a5 0x2143fe83011d46 0x3f744828063030e))) (q (q (w 0x16cc26d81dd171a 0x794382901680c7 0x2f962a38d8e90a3 0x144c279806310a2) (w 0x2832031c8fb01ca 0x38dc2a181eb03ee 0x38de7cd8908941b 0x241438086c50c8e)) (q (w 0x23ec0319003141a 0x3948298835121e 0x11dc3b74063819e 0x1bec2518551019f) (w 0x21140eb81d309fa 0x2bcc1d787591422 0x2f244d087e30fb6 0xd0c4aa84db026e)))) (q (q (q (w 0x6a417c85bf0b66 0x111427e48358476 0x233c3a48a1102e2 0x4dc4d087e30fb6) (w 0x3fd2506c5a109b6 0x1f6c4c18207134a 0x26848098b4b0cc6 0x158c0a183971e3a)) (q (w 0x26241ce8f311772 0x1684506902b068a 0x255c11d883512f6 0x4640888123110a) (w 0x23741e380631556 0x28362d98fd2906b 0x136c5ba856d1a79 0x128c35289149a7b))) (q (q (w 0x75c5cb8cb70df6 0x1d644d28845079e 0xd9c10382a50f4a 0x15a43f187db15e6) (w 0x2684190832315ba 0x16cc1d781431792 0x22ec4c18a0d110a 0x25ec46e895505f2)) (q (w 0x40fa48ac8a51a7a 0x81c6e74a0d863a 0x28348098b4b1306 0x262403f8a610476) (w 0x474086902b12ae 0x267646e84db133a 0x3cea506ce8b02e1 0x940ca84a3008e))))) (q (q (q (q (w 0x74c0eb84fd0df6 0x1d64508884502e2 0x1f8c3ed8af30e92 0x2f244d085710ad2) (w 0x22142d983af0286 0x20d44528915133a 0x11e4aa806309b6 0x4b241ac211063d)) (q (w 0x267606a8915977a 0xaec745d02302cd 0xbe41c08235067e 0x19f433d84789e3b) (w 0x32dc37d86a50d9e 0x2bcc4d28845172e 0x21f42d989a10fb6 0x2dc0564f3187de))) (q (q (w 0x11743b78733119e 0xadc25183f108ee 0x75c27e86fb0aa2 0x2844422817103a6) (w 0x1f6c57987490eb2 0x16cc5e489a10fc6 0x1bfc2a340ad89b6 0xe740568f30816f)) (q (w 0x81c0b380451892 0x4441cb8b4b2026 0x18c28981371556 0x2d32399cfc90352) (w 0x48c1e0895307fe 0x80411d82970222 0x1ccc4cd8c210686 0x3c72399c3c705f2)))) (q (q (q (w 0x340278ec111063a 0x123400e87f9075e 0x2b9410b815702b6 0x16cc5ff8b969a03) (w 0x22ec2fb86bf0d9a 0x26ec5634fd385f2 0x1b1436486350dfe 0x59c06f8fd30c8e)) (q (w 0x3f4e09b851309e6 0x65425183f11e75 0x75c27e86fb004a 0x2844422817103a6) (w 0x1f6c57987490eb2 0x26842b885690fc6 0x1142d980ad1792 0x2b7479887dd1fa6))) (q (q (w 0x4dc26d839d067a 0x81c17c83211176 0x11c3998d0115ca 0x2904747419580c6) (w 0x312419f8235047a 0x2b941908217032a 0x3ce20cac2f91176 0x119c3638d3d0dfe)) (q (w 0x5f400e846d08c2 0x245406a815b023a 0x144c279819501aa 0x656399804700c6) (w 0x9dc13d83c11ef9 0x3ce20cac3c7032a 0x11842338d3d091a 0x474086801d08da)))))) (q (q (q (q (q (w 0x24567aa84fc8947 0x17dc06d8c250d7d 0x2d2c809812d0422 0xa5c2518add16f6) (w 0x30841a182010476 0x18c27981952056 0x11e399804705f2 0x4b20cac11d1779)) (q (w 0x128e06a800b02b6 0x25ba399cadd0641 0x29064d087db1422 0x2f2a680c211204d) (w 0x16cc4d087db1422 0x3cc609b84db1d1f 0x3cc48138c4902cd 0x2d2c80982110a26))) (q (q (w 0x44408c85131e3a 0xe261c488b49e3b 0x8ec5a58d010f91 0x266c61083430702) (w 0x44409183891e3a 0xbe403181a91556 0x6544ab4389808e 0x144c27980d50946)) (q (w 0x2d2a0cac939199e 0x654680c38b202a 0x3a3a0cac2f91272 0x3a3e09b84db1176) (w 0x368c06a84a302cd 0x368e28984f31d1e 0x2dec096817d1b1d 0x368c66780d50716)))) (q (q (q (w 0x9f2096c19509e6 0x8442fb80db169a 0x2dec5a590130f92 0x266c815873315ba) (w 0xd0c11d82011842 0xe240968d0105f2 0x11e03182f9008e 0x241448483af11a5)) (q (w 0x144c0ad905f20ae 0x192410d871e825b 0x41845cf89070f9a 0x242448784db1252) (w 0x1141d780ac832b 0x25040ca40ad826e 0x192482a8906832b 0x241c7c58f5a8713))) (q (q (w 0x1a942a78f0f14a2 0x19cc4a0867b0cfa 0x1bec37c8cb708ee 0x28444d2884509fa) (w 0x1f8c3ed8af30f4a 0x136c2d98bc91342 0x11c031839d11fa 0x65238fc1370a9f)) (q (w 0x21b405687fd20ae 0xcfc35d8301025a 0x18c26d85130e3e 0x4dc0d48047121e) (w 0x20444228fac815b 0x16844d087df15e6 0xe2436286ff120a 0x242426d890f026e))))) (q (q (q (q (w 0x11c056822b047a 0x4b637f8eca815b 0x656056854f0689 0x2f6a1c4cf6504c5) (w 0x191c4e188570592 0x153e1a186bb068a 0x407a38fca111229 0xe747b68905091a)) (q (w 0x243c2a78909032a 0x2b60568345008e 0x6564838c1917a9 0x2bcc37f83931209) (w 0x188c32488130d8a 0x24241158929032a 0x18c11e890f1282 0x22fa056c047015a))) (q (q (w 0x24a44838bd50f9e 0x1b1432386491212 0x223469e89050dfe 0x11c4878063015a) (w 0x405c0ee9040815b 0x22b427988510e02 0x402c27e419591f6 0x25043248907167a)) (q (w 0x136c48487010d8a 0x16846c54733921e 0x1b1409b8705120a 0x1ccc323823d0a9e) (w 0x65444688fb121e 0x18c023890f015a 0x18e32386c4808f 0x2ebc37a8e091211)))) (q (q (q (w 0x65610a8356815b 0x20da399c07710c5 0x13f23e7c4d109a6 0x1294508851b19be) (w 0x136c3cd879d136a 0x28621e7c3a9079e 0x255a494cb310992 0x380c4d04b4d80fe)) (q (w 0xe9c4f24b9f8b42 0x136c4f88b3093cb 0x2f564f2892493e3 0xe5c08c81db0145) (w 0x16cc5ff86f89833 0x54c74286cd076e 0x158c03b8b8497ff 0x54c442886317fe))) (q (q (w 0x7940f581ed20b6 0x237426d897b1d9a 0x40e446d4bff9272 0x19ec33e833519bf) (w 0x362e37d8af914ce 0x362c0eb80510669 0x1d6442283b715f2 0x26843f18af30f22)) (q (w 0x136c6be4da38b42 0x2ffe5ff8da30b42 0x24940028bd502a6 0xfdc7cf4bd5808e) (w 0x12942118dd887ef 0x2f9e33a8be69b47 0x9f25fac39717e9 0xd5c13e4dd98cda))))))) (q (q (q (q (q (q (w 0xae456e8e191822 0x3d52704c26104ca 0xea40034e19829a 0x3b2e0f083e29d1f) (w 0x3f92766cee30f99 0x2cc427e851b1e52 0x20445088af31086 0x19d445f880d1026)) (q (w 0x1b1278ec3a9084e 0xbec6b64f3193d6 0x9927b6c38104fa 0x3e6c48d4f8b8d82) (w 0x102478e4f9f923e 0x136c44d8975125e 0x3f4e2b689289e3b 0x109c5054fdd913e))) (q (q (w 0x3c742d084db1fba 0x246a505c0051f3e 0x282a78ec88f1fa6 0xc9c1c58bf50c8e) (w 0x1fc82b4f9f891a 0x282c7eec23904c2 0x2b741c5848d1f3e 0x144c7f88327182a)) (q (w 0x290c1f64f9f97ea 0x34c418f818305f6 0x3f7e1c58d8f0e02 0x119c1ff8d410c5d) (w 0x994130823f07f6 0x191c36481851516 0x4345fa8fdf1416 0x282e7cf848d023a)))) (q (q (q (w 0x3b5c22585991c31 0x146c21389911326 0x3f744be4e1989b6 0x26d45658e191e0a) (w 0x13242e587ef0fe6 0x2b7424689730ada 0x23342898327182a 0x20a27cfcbf5113a)) (q (w 0x3a344be4fdd8f4a 0x2b2c70c4e8d9e0a 0x172c3f787f3136a 0x12344b9856d0992) (w 0x1fc7468bf5113a 0x3e7c086811d0f8a 0x282e0028a0b123a 0x109c3008b7316cd))) (q (q (w 0xafc7374e198be2 0x1aec31890571f3f 0xe5c7b68d6d0472 0x247c3238f1d1edb) (w 0x2cfc48d84c91c32 0x386624684db0a26 0x2fea78ecc57119d 0x3c725f5cbeb14ee)) (q (w 0x3c764ba89330992 0x2cc424a8021020d 0x1eec3ea8b1f08a2 0x5543ff8807136a) (w 0x373c4188601029a 0x102426d85f1084e 0xe2c3808bea820f 0x136c20481071e3a))))) (q (q (q (q (w 0x5ac5ea8047000a 0x35543004107840e 0x384e2b68e129aab 0x84470c848d020d) (w 0x2f5450581ff040e 0x7fc7b64107808e 0x3f5a78ec6470422 0x1ffc4da84a50a36)) (q (w 0x17bc0668a790c02 0x136c28990570ff2 0xb341e74f6d8812 0x15a47b6807f04c6) (w 0x18c21e7c4090c8e 0x27847b6c6f70ce6 0x35543e686a50bde 0xe0c5ab83cf1662))) (q (q (w 0x84410384db06ce 0x3c7444d8409042e 0x1c0449783a90a26 0xf3e24686470d8a) (w 0x270a6aac2bf04c5 0x9f45ab87f91f3e 0xf3c19082fb05fa 0x123410b821103fe)) (q (w 0x284c59843cf8c8e 0x36b440f8ffa9f3f 0x356a7efc7ff134a 0x17bc6d686330f66) (w 0x3f7c30286010cce 0x15ac2b28ea10752 0x168420484db0ada 0x284c7034d5b8992)))) (q (q (q (w 0x136c6ad8b311427 0x844103838316ae 0x1a141c486329ab7 0x28413e8b57057e) (w 0x356c19086bb05f6 0x191c10881ff079e 0x1470c81070a26 0x282c108820703fe)) (q (w 0x25d2083c04717aa 0x3db21e7c89f16ea 0x24bc3fc83a9047e 0x2842d08d0e96eb) (w 0x191c362870116ea 0x28444f087f1079e 0x13f435285ef0f9a 0x136c2048dcf14f2))) (q (q (w 0x464086848d1c32 0x81c0ff810701ca 0x2f5450582170422 0xedc4694107808e) (w 0x144c78e897d079f 0x384a5bac48d12e6 0x2dd444e4d5b89b6 0x136c24689731ab6)) (q (w 0x356e40e8cf296eb 0x282c0838b751239 0x1842083cbd5008e 0x282e1938c150dca) (w 0x382610c8a8b1c11 0x21403f83ff1cc5 0x192410c81351c12 0x41e5ea84f3020e)))))) (q (q (q (q (q (w 0x1f4c03b89991825 0x8e416d825c9c27 0x398e11582609c33 0x1d47efc67d1e21) (w 0xe5c5f54fe58dee 0x3e525d0c0e51742 0x1f343e9880b1332 0x2e847cacbe909fa)) (q (w 0x18c48f85f1084e 0x2e8620484db0dfe 0x246c7cd8e93123d 0x144c2798ba10a8e) (w 0x2fac1cb889e9743 0x13f27fac0e501ee 0x136c43f8ff51d9a 0x3b3637f80630812))) (q (q (w 0x2cc428d8f291fad 0x20445088af31086 0x19d445f880d1026 0x3bc21384db0752) (w 0xe2c1cb887110ca 0x102426d80e517d6 0x3be0028ecd0dfe 0x3ca673c868b0895)) (q (w 0x102426d80ef1f29 0x41c76684270be2 0xc8a077c04717aa 0x17f407286631e86) (w 0x158c50889a509fa 0x20c44f887db040e 0x109c07781491bd6 0x136c37f8ecd0be2)))) (q (q (q (w 0x3be204810717aa 0x15ac07d842919ad 0x324c27e844b1e7e 0x1f7c50889991662) (w 0x168426489a10fb6 0x136c4ba887f0292 0x3e6c43d49f18812 0x204479485fc9d9b)) (q (w 0x1f6c3ef89a51332 0x17c42138ecd1bd6 0x3bc2a38e9313e2 0x144c27984091742) (w 0x2f54023800509b6 0xe5c5fc40ef820e 0xa0434d49f1953a 0x3dc4f8889c953b))) (q (q (w 0xd9c7474ba181ca 0x1bfc70786ed1262 0x3bb4222817497f3 0x19d449b8ef10b62) (w 0x1f8c3a48bf90d9a 0x2bcc42287df1046 0x1bfc031897d1dae 0x13f42b184770292)) (q (w 0x3b5c3ed8a111baa 0x52437f806312fa 0x371a222cba109b6 0x19d421389370d4a) (w 0x25cc749897d0b42 0x21f40a484450a8e 0x144c27980ef123a 0x41c5ea8047000a))))) (q (q (q (q (w 0x184401f862081df 0x2dc36244458c26 0x13cc07786490d92 0x3be0838bd50a26) (w 0x41e217822f0fc1 0x972310cd1d184d 0x28456e8cc9057e 0x9f23f0cc15064e)) (q (w 0xc8419382fb0422 0x5da1c0c3811743 0x5245cf4bd59ede 0x19e4116861e973f) (w 0x371e604905697f3 0x20c482a82071cc5 0x3f741e84dd589b6 0x11c23588f89bd7))) (q (q (w 0x1a9423c404781de 0x12943d98f3e9cc7 0x36c43398cb09d1f 0x3a7427c4cb19b7a) (w 0x22341c888fa9d3b 0x3b367738f10911b 0x1dc16a8b5902ed 0x3dbe16883d09e53)) (q (w 0x2e6a683cd0702ed 0x1f7c5798811108a 0x10b42d8867f0a2e 0x3f5e32284449f2b) (w 0x3f7670b8c110889 0xcba5dac0771769 0x1f7c3c888111ee6 0x2a0a7b9ced70fc6)))) (q (q (q (w 0x3b5c41887db1422 0x20c62f8840909b6 0x1e5427e830b0c01 0x411a185ca11134a) (w 0x1e5c1058785075a 0x20fc3eb8725062e 0x1e5627e8c710f3a 0x2fa2541c2d12091)) (q (w 0x1c40ba4ff581ca 0x402e33986349ff7 0x1f32807c23d0a9d 0xc2627e8a790612) (w 0x1f1280ace3908b9 0x37d48328dab02ae 0x401c44e854303be 0x401e18380e50206))) (q (q (w 0x2141288e9912ad 0xc4274cc187171a 0x10a479d49d793ae 0x407e11e9056a02f) (w 0x40ae03490238bea 0x8ac11e8c171311 0x40fe5eb83faa073 0x2682820c1031a79)) (q (w 0x236c7a88f3f136e 0x3c40828003166a 0x27ec4c849b78ad6 0x92a4fdc4db0812) (w 0xe9c4ee424b8572 0x3a6a4eec5a30573 0x109c6ed4f518c8a 0x19ec5284ddb8cea)))))))) (q (q (q (q (q (q (q (w 0x41261808956a08f 0x109c4c886a5145d 0x19d42d08a2f926e 0x20444228fcea0a7) (w 0x2a3a82ac7df15e6 0xe821ecca4307b2 0xb5447a43a1966a 0x132c4ff505d80ee)) (q (w 0x79c4528863161e 0x36bc45249ff83ba 0x340e68183cc9b5f 0x26fa82fc6751cf1) (w 0x214444f5061874e 0x8a2428c06311a2 0x414444e5065994e 0x41b632486caa0d3))) (q (q (w 0x41a648e88cd20d1 0x10be217842d1e75 0x1b3c33d898d0edd 0x2cc45cb86fb0d4a) (w 0x2bcc50889a5108a 0x16cc1d789a10fb6 0x22940ef8e99026e 0x11c26d80e50206)) (q (w 0x18da4c6c97b12aa 0x10843398ea30d76 0x268428b86fb026e 0x26d44f085b3075e) (w 0x8f44c684fd0f9a 0x10242fc84db0c96 0x26364bd87031272 0x417c74ccbb714cd)))) (q (q (q (w 0x18043528b969e77 0x2bcc10389a5108a 0x6044d08e9b0fb6 0x417e2d98409026e) (w 0x41be30790491d45 0x41bc0ab905f1e69 0x40c45281df171a 0x1084805507181ca)) (q (w 0x278428b86fb2017 0x41c427e87cd136a 0xebc79d8989047a 0x1c0c49c898d0b66) (w 0x102402384db12f6 0x27ec0fc8bdc931b 0x7e62d0840909b6 0x41ba4fdc5f90c95))) (q (q (w 0x3cd40098f3b82ae 0x15144fd870703ba 0x229427985130b7e 0x263426d85a3163a) (w 0x10a465449fb808e 0x375279fcf3f16ce 0x2f740fc806f026e 0x7e62d0840909b6)) (q (w 0xf647378f3b1e69 0x262411e870703ba 0x168458e88a503f2 0x16fc2a288dd09b6) (w 0x26344fd84f30a26 0x31820fcc885008e 0x11ac492485590aa 0x145a0fcc1f9131b))))) (q (q (q (q (w 0xd124fdc42720aa 0x8f478790450592 0x26226eac9fb1312 0x2bcc7a8884514ce) (w 0x20f44d080850436 0x16cc1d78dd5026e 0x3cee26d87031272 0x3cd27a8c3c70e0d)) (q (w 0x24e40ee8dd502ae 0x168458e88a51ea2 0x3cec2a2897b09b6 0x3cee2798513110a) (w 0x26e44f087611ed1 0xc4c205877d0e1a 0x3d461d482ef14ea 0x11c4c18f3b1319))) (q (q (w 0xadc66e41f983f2 0x21140eb86fb0932 0x11d43f18af30eb2 0x136c4678e111342) (w 0xade1d78c8f0b42 0x3c0266ec02b09f9 0x38460ee8ed10c1e 0xf4258ecb1d1149)) (q (w 0x27744924f0185aa 0x3cee262845c93bb 0xc44189836f041d 0x3f2e2b28fca9ed3) (w 0x1a8a814c40f2051 0xb6c13e50559046 0x21d44d0507185c2 0x1c0c2d0897a90eb)))) (q (q (q (w 0xc243ca50739272 0xbcc81486ad0d52 0x13f406784fa8613 0xc444e0877e819f) (w 0x1d480a479581fa 0x26642258451098a 0x136c7aa84fd0fa6 0x3e3402349c1827a)) (q (w 0x357a0fcc1f90b66 0xdc47a94d5f81fa 0x40560a989249ea7 0x1bc8378bdd1311) (w 0x1b343528e9c97bb 0x136c20481f9172e 0x2bcc50889a5108a 0x40a62d989a10fb6))) (q (q (w 0x2d1a520c4db1481 0x40c452858d0722 0x28444b781eb01ca 0x40a449c89a10fb6) (w 0x22140fc804709b6 0x40a64bd85b30bf2 0x40545c68bdd030d 0x77c07285b309b6)) (q (w 0x4dc2048103114a 0x11c442897b2052 0x3a8c35d8c5297bb 0x109c1a28989073a) (w 0x278428b90390842 0x13f43e689b51016 0x4dc629c4db0812 0x2f7481485b3202a)))))) (q (q (q (q (q (w 0x6ac1b782b697bb 0x55c2a28f34856f 0x16fc28984f31da2 0x11c08188a501ca) (w 0x1154026844aa02b 0x2cc426589b7936e 0x28444cc84db0812 0x25544d087db0fbe)) (q (w 0x40c45281db10c6 0x366280ad015008e 0x4054520502985aa 0x218a4eec04713ba) (w 0x229455682e5165e 0x26d450887ef161e 0x290626d89a10fb6 0x7e402389dd1272))) (q (q (w 0x27765ee85b3110a 0x66c3cd875503a9 0x1dc43a580ab059e 0xda46478715166a) (w 0x6ac1d7815106de 0x22944aa81db10c6 0x3b4408280f12082 0x16fc28984f301ca)) (q (w 0xf02055c047026e 0x1b54232834104e6 0x24942b186ed0d6e 0xebc0a983671936) (w 0x237402380ab0356 0x2ae1e3813703f2 0x27fa0eac39f1e3d 0x41447e688a50ada)))) (q (q (q (w 0x54c46e84db124a 0x277409b80ab1272 0x7e402385b317ba 0xebc53340ab910a) (w 0x1bec3398f0e859f 0x2bcc42282cf1312 0xe7e49283af1342 0x37523a5c2d51845)) (q (w 0x24941cf813709b6 0x260c02385b30572 0xb6453242b98156 0x2e6a1cfcaad0722) (w 0x3a044c48675085e 0x377c18a82070056 0x13f423b85690802 0x229408180d31792))) (q (q (w 0x260c4aa84db073e 0xedc02382ef0156 0x28443f187250eb2 0x21143ef88110fb6) (w 0x24940a989a115e6 0x22140f581f9172a 0xae42d9893911ba 0x16346d740ab92f6)) (q (w 0x24940a980ab0ac6 0x24e42d981eb172a 0x2374023897b0572 0x170a055c88503f2) (w 0x28442d187f1099e 0x79c587856d10c6 0x136c8288b95114a 0x54c520442f91ba))))) (q (q (q (q (w 0x24e421789250b42 0x11c44280ab0572 0x16cc7a640ab83f2 0x11c05580fd03f3) (w 0x1d2403b81708157 0x50c07e89a10fc6 0xdde14383768573 0x417c0ad902312e5)) (q (w 0x25d4323900f1d26 0x136c28983af1aea 0x3ffc0fc887a885f 0x27ac0238307085e) (w 0x10be2d980ab0dfe 0x10bc48d89e513d5 0x168c217c0ab0dfe 0xfbc15b842e93bb))) (q (q (w 0x10a422542b7808e 0x381c27b89b693cb 0x26d44cc87ef0992 0x277421789a10fbe) (w 0x35124dbc04707de 0x1c543b8867d05a2 0x6ac0a8836f06d2 0x3c41f7842f1737)) (q (w 0x2f764db8047020a 0x244480789fb1265 0x26dc09b8bdd13f7 0x2774055870109b6) (w 0x4044815900e97bb 0x24445e590531266 0x26843ed8a11056e 0x2ac38084db0a26)))) (q (q (q (w 0xade5ee89dd085e 0x104440bc8171505 0x31fc26087170ee6 0x1fbc40e84fd0b92) (w 0xda42b58dad0f9a 0x52c7998c9b06de 0x136c0d583af02a2 0x2f2e4ee842f008e)) (q (w 0x133c16a9067165d 0x2f741f78bca9847 0xadc09b89fb056e 0x2774055870109b6) (w 0x26d43f78a7a856f 0x1d3c0cd81d893f7 0x362c46d800100a2 0xedc65b867b066a))) (q (q (w 0x2f24000c5651946 0x28444228b0f136e 0x1f6c57987910eb2 0x10bc26d89a10fc6) (w 0xadc17783ef13ba 0x2f6c6de4051808e 0x1e4432e82608337 0x13f453a87d7040e)) (q (w 0x10be40e869883b3 0x14615b815300a1 0x284425288731229 0x13242e487f10fde) (w 0x14215bc4db1e66 0x14602389dd1f1a 0x18c365854312e9 0x1d3e24689748cbb))))))) (q (q (q (q (q (q (w 0x28ba439c4c50edd 0x18c3a749158cea 0x26dc031887e936f 0x2ac26d8915136f) (w 0x16cc02380fd00a2 0x26644f28ca893bb 0x136c3ed87df1422 0x2e6c4d049e58812)) (q (w 0x25f42048e8f13ca 0xfbc08280f11d9e 0x18c2d9804701fa 0x414c26480ab00a2) (w 0x1f8a4eec4db13ba 0x28be26d8ed71bf2 0x16cc48a81f9136d 0x277402880ab09b6))) (q (q (w 0x28443f88a7a9797 0x25f420484fd17bb 0x14405580631d9e 0x2f2c82984c913ba) (w 0x269474e49dd89b6 0x20c43ed86cd1422 0x17c420484db1dae 0xc2c3668e9c9063)) (q (w 0x221a185ca11134a 0x203460b89ed0cf2 0x10242f888310616 0x19e6082842709b6) (w 0x221e767900712e5 0x20345b3868b13d9 0x17c45f4830b0f6a 0x1d94084468b8812)))) (q (q (q (w 0x4f40a38715101a 0x17c4418820b0616 0x3f426d8dcf0812 0x50c0b94109884e) (w 0x1a645aa85c89797 0x246c3248e4a97d3 0x19e4443891d1222 0x3b3c24689728cf3)) (q (w 0x136c33c868b110f 0x19e64db842707de 0x3b3c819868b10f9 0x109c33c886f10f6) (w 0x1b1a33cc4db136e 0x41a4498468b8a8e 0x17c4204830a936f 0xc2c76789b68617))) (q (q (w 0x109c4c88b390fb6 0x227a4c8c5a109b6 0x234482884c90876 0x18c4c8891f1266) (w 0x16fc28984f30d16 0x10ee02380510cf2 0xf3a33cc5932035 0x20c21e7c43b09b6)) (q (w 0x2cbc430483182a6 0x2c3c44f8aad05ca 0x1f6c4da8a110fde 0x24cc62b85a30a32) (w 0x18c02384db079e 0xf3e21d832900a2 0x136c1e7905310fd 0x328a1e7c05100c6))))) (q (q (q (q (w 0x26462d081531586 0x1f6c2b480d30e3d 0x2e2c0838f950fc6 0x400c0a983b713c6) (w 0x11c18384db10ca 0x18c43f842707de 0x1b54521410780a2 0xe440f2812d07da)) (q (w 0x21a4438887b020e 0x41e028843b079e 0x11c0288831110d 0x1d3c21d83cf020e) (w 0x41c1e7805100c6 0xf3e0a48d5e820f 0x144c0b585bf0d15 0x1c9459b443b89e6))) (q (q (w 0x14642b187e30dda 0x1c7e07e84db1792 0x11c08385b3079d 0x5c44c38bcc879f) (w 0x217a418c91d0c92 0x20c476788c70572 0x145c3f187491486 0xdfc07e84db084e)) (q (w 0x20c676788cc8573 0x5ac34581430571 0xc2c41884f30a26 0x136c21385170fb6) (w 0xf9433a8d728573 0xae437686d51486 0x211427d85631062 0x2bcc508830b1022)))) (q (q (q (w 0x136c28b87db0fbe 0xf3c2d9842701fa 0xae60288107008e 0x249c36281091429) (w 0x41c02383cf0572 0x10245da410980a2 0x231c78288610286 0x234448f88510d8a)) (q (w 0x1a2c03184db1266 0x424279851302d6 0x1460288107079e 0x23b2083c2bb14c9) (w 0xae64358109891a 0x2b0427d8fcb09f9 0x1df43c189b50faa 0x36fc44e430b89b6))) (q (q (w 0x4dc7e743cf913e 0x26d440589e10a32 0x20c67cf85c08fbf 0x284446d87f11c0d) (w 0x2b042148ca90006 0x136c2648e8f13ca 0x190c47780038812 0x14436283ef11e2)) (q (w 0x2c52428c0510572 0x102427e8a110fe2 0x13ea443c5a109b6 0x41524c3c4db1426) (w 0x2c1437888430cc6 0xb3426489870ac6 0xf3c1c88aad03ba 0xae44438d3d0b42)))))) (q (q (q (q (q (w 0xae6028886b10a2 0x42415c84db20a5 0x144471805110d6 0xae61c588de8213) (w 0x40c46c785d90a8d 0xf3e434886d1816 0x23bc428c40917d5 0x292a443c4db11be)) (q (w 0x26de19383210c12 0x278e48490531209 0x136c4438643136e 0xf3c15c848d0d8a) (w 0x31d21e7c51309e6 0x221e1c58c5d0bb2 0x2e924dbcfe711bd 0x2eac13e86d505f6))) (q (q (w 0x26dc32189e31a62 0x136c1f383ed0576 0x12340c182b90d8a 0x1441e7886b1b1e) (w 0x2ac402888e30212 0x17ec477410980a2 0x1c945088a4709fa 0x1f8c3ed8af30d62)) (q (w 0xbbc38f89a10d9a 0xae607e84db0292 0x5ac28984f317c9 0xd0a1e7c5bf0212) (w 0x272c4d045fb81aa 0xed41fb86b0936f 0x17e43668af30096 0x26844db8b2510ea)))) (q (q (q (w 0x3f426d82b90e3e 0x23842d982ef0292 0x13f2025c6190e02 0x231c204884f1c26) (w 0x190c2a388a911de 0x13cc02586c70d8a 0x1c040b584db0a26 0x109c5b2404b81fa)) (q (w 0x12c07e88f111c2 0x50c2d989b68097 0xfde1f88f548573 0x231c42780770571) (w 0x3f402588a911da 0x19d41db8f728097 0x1b1c443864311e2 0x23b447086c50292))) (q (q (w 0x1c0426d88df1152 0x87c81342b98096 0x33544438b7b1b72 0x22a41c582f9199e) (w 0x2f9438086c711be 0x13cc1e7804b0572 0x4240b580510a26 0x16cc1db88748097)) (q (w 0xae62d18f4c8213 0x40ba161c2c316d1 0x238a1e7c0e501ee 0x336a025c0510096) (w 0x16844d08af3108a 0x10ec44040518096 0x61c12c88f28877 0x40c45081dd155a))))) (q (q (q (q (w 0x414c4c2425981ca 0x25fa38fc6430d63 0x96438f89b79bc2 0x195c32984db0d8a) (w 0x24d4380843b0e02 0x14602881370096 0x25fc42884091fe9 0x195c32984db0e3e)) (q (w 0x144485838b0d8a 0x14602589350e02 0x23ca12cc5431b1d 0x10ee6f0897f1d9e) (w 0x1c0432b865309b6 0x1c7e12c888101fa 0x39407b8fdb2061 0x195c32984db0876))) (q (q (w 0x25dc12c88810e02 0x10ec38f890a8877 0x12c49a805112ee 0x146342827c8097) (w 0x10ee02586391461 0x1c7e6de86731321 0x2444807815b203d 0x190449885f50e3e)) (q (w 0x12c26d851311c6 0x264631f893290a3 0x10ec438804b10a2 0x272e07e82b890a3) (w 0x278e1768c3315f1 0xae24e5c9cb10a1 0x23ec428846b079e 0x18e4798843b1396)))) (q (q (q (w 0x54c084404b8096 0x7742b688a48213 0x14040c542b993fe 0x4221e7c0e50fde) (w 0x19ec731410985de 0x32dc37d86f90cfa 0x381c1e789868877 0x2ac47b43cf89b6)) (q (w 0x2e5449245018096 0xe7e2c6839e90a3 0x23dc520815310a1 0x237426d85a10572) (w 0xc541038e8090a3 0x2f2427e8ddf0802 0x28441cf88a50206 0x1f8c3ed87590e4a))) (q (q (w 0x54c1db82ef1342 0x260c5ca85b3124a 0x25ec0f5864111ee 0x237444284db10a2) (w 0x1fc708439f8096 0xbbc00047db831e 0x441e89248003 0x2bcc3c88759108a)) (q (w 0x1f6c09b89a10fc6 0x23dc45283cf1bea 0x25ec2a282b92082 0x13cc1cf870320e6) (w 0x22141f784db0a26 0x19044c140018096 0x262400085008573 0x86422240018096))))))))) (q (q (q (q (q (q (q (q (w 0x23dc4c185f51c2e 0x243c1c586390c82 0x12c27989890002 0x290c13140018a02) (w 0x11ac470439f9516 0x290c5ab825c879f 0x17d41bd8219032a 0x1406084886c86f7)) (q (w 0x6025898b0001 0x151640589e11f59 0x2460db80930121 0x447b863f0155) (w 0x2f7a000c04b1316 0x41643194093857e 0x21460a48bfe8fb7 0x23544e5d027067d))) (q (q (w 0x1bba4ffc2f9047a 0x3e340004a138ce2 0x23548134a158b66 0x291c82689b29483) (w 0x2a2e5b883169497 0x28560258a15121d 0x2142561c2191fb9 0x23dc50a800112aa)) (q (w 0x2492000c04b1316 0x18f44c4800113fe 0x2ac31c8ac31306 0x28541c584f311ee) (w 0x24e402588dd1316 0x28dc57c40018096 0x1b4c2c186ee8097 0x27fe115900a90a3)))) (q (q (q (w 0x2ad4339822b0c69 0x2b0457c86fb0842 0x1f343c889b513c2 0x28561d485a10fae) (w 0x379a3a7c74f10fd 0x1c547fe4af997c6 0x2c5633e9046960b 0x1ba2592c6d51bb1)) (q (w 0x21fa59bc66b0b26 0x2ce633986751b7a 0x19cc33a8dbd123d 0x19cc6de890696cb) (w 0x19042048f3e96d3 0x1fc450884c909b6 0x22e25c5c7f31596 0x2c943784ba58902))) (q (q (w 0xe6a592c3850dda 0x2e94374439b86aa 0x2ed620d8e1c974b 0x51c4e04bc98016) (w 0x2f361778e1a9383 0x108c25f84a516a5 0x2f8e0fc886a96a7 0xc243928b8700f1)) (q (w 0x268402487d70e5e 0x215427e8b2f11b6 0x10245c58b5313ca 0x13242d084db0c82) (w 0x23ba184c9870aca 0x23b4184872f9b7e 0x12340b588e511e6 0x28ba184c00117c6))))) (q (q (q (q (w 0x16ac246886b1382 0x414c48a88ed0b62 0xc2447884270c7e 0xc2647288f309b6) (w 0x23b439786410005 0x21ac24688e511e6 0x1634733400381fa 0x245447685970a86)) (q (w 0xc478863f20a6 0x3f4081886b1116 0x3ff2001c4db0612 0x54415b430985a2) (w 0x168447988cf0296 0x1bfc47684c90002 0x2e6c467414b8006 0x52c08280f102a3))) (q (q (w 0x23cc47288ed0992 0x237c00080030dfe 0x52e08b8ae68007 0x23da025c04b1641) (w 0xf2418842b78006 0x260a1e4c2ef0752 0xec39e45b18cd6 0x1cf629a89f48e5f)) (q (w 0x3e1a0d6c2f90359 0x190476e48558a62 0x270629a8be0930f 0x16b24f2c3f515a9) (w 0x80c5ce45ad89c2 0x34e07680d293eb 0x2cba076cff10701 0x34c45d043818b52)))) (q (q (q (w 0x19463298650945f 0xdea56ac14120c1 0x8b4706437b8c8a 0x24de31f893695cf) (w 0x221a051c3970145 0x18fc48a48878e06 0x2d4e25f8da2922b 0x35ea57cc63b15f1)) (q (w 0x331c23c4b8b990e 0x29561cb8a5488f3 0x18346ff800b1aa1 0x1adc37786bd0a1e) (w 0x49c19385910642 0x18f473c4b9b872e 0x2e861c59034973b 0xf423f0c6470fc1))) (q (q (w 0x163463a4be1873a 0x1ab45a84be3872e 0x19d453380b9108e 0x123469e88ec96a3) (w 0x7e4435846b203a 0x1baa5f2c003060e 0x2e2c27f4beb8536 0x302e2688ff297ff)) (q (w 0x27743298657136d 0x305e67a89dc936f 0x30ce807815b2045 0x26da62bc07702f1) (w 0x26de26d86390c92 0x25f48078137119d 0x25cc2d089150992 0x27ec1c94c7f923a)))))) (q (q (q (q (q (w 0x13245ee84fd087e 0x18fc619874f09b6 0x26dc364854718fe 0x7e426d86410a26) (w 0x2f721c9c00109e6 0x1e1a3a7c91b0992 0x13243a784fd087e 0x136c1c9891b0b42)) (q (w 0xe4e00089b71f1e 0x25fc4bb8c330d61 0x22044908de1091a 0xe4c4ee86530cae) (w 0x7e400084db0a26 0x20143208c168727 0x136c204896f0fa6 0x18fc43f46b18002))) (q (q (w 0x1e1e2a38e930e9f 0x241a3e2ce8d0f89 0x18b474049fb8212 0x3da2316c4db142a) (w 0x76420587090eb6 0x18b44c28f090616 0x5540a68f51040e 0x136c17788750fee)) (q (w 0xc2e2d083a907de 0x27ec185871f1211 0x762185c9b709b6 0x2bc4200841b006a) (w 0x7662fa84f31d02 0x146c58f85ab07ed 0x26e44da84a505ee 0x29d4189843f0efa)))) (q (q (q (w 0x25d417781d9040e 0xc2c4b98977120a 0x7e44db84db0c7e 0x1ac400083930752) (w 0x20fc66d41d997ca 0x242c4bb8e7b0b42 0x7644ee86590cae 0x2f941c9800109b6)) (q (w 0x16fc32e850083b3 0x22044ee863f0dfe 0xe4c0ec86ff1656 0x45f289b703f2) (w 0x1b240c280b683b3 0x382410c8ecf1416 0x4340c287c4816f 0x3a4c5ba87e1023a))) (q (q (w 0x18fc185c8cd12fa 0x277463f8f370f0e 0x1ac44b9897f0b42 0x13cc28980b709b6) (w 0x7647c78001136e 0x7660008be5136e 0xfb21c9c5b3059d 0xc5214ac6eb052a)) (q (w 0x7e4442443f9c62 0x4dc6ca41f983b2 0x136c4b78c530f9a 0x16cc15b89250a03) (w 0xb24530451b83b2 0x3ab48228685158e 0x260c48a89891e1e 0x16cc08489250a36))))) (q (q (q (q (w 0xadc48784db0a26 0x14020fcc1d903f2 0x249447b81d90b66 0x3f5c45d42b783b2) (w 0x26242fa88f70432 0x16cc26d84f3122a 0xadc4c181f9124a 0x3ec20ecc46b03b2)) (q (w 0x8648068e0915e2 0x2abc39f41f98bea 0x260c0fc8988856f 0x7e631c86410c7e) (w 0x2942025c04b0799 0x3dc445446b8d9e 0x146e0728aab0a03 0x21942d0856d1af9))) (q (q (w 0x39455584db0a36 0x238228dc13720d6 0x16ae4358001173e 0x394555851b187d) (w 0x23b42d58001078e 0x29ea28dc1d90006 0x18b63f785ab8992 0x136c2d48519136a)) (q (w 0x41e38c3f026e 0x1f644b9465d81ca 0x1fe40d685b3075e 0x55c0ad865d1136) (w 0xf1c7e48c3f026e 0x76407280010006 0x6b647b83cf0a36 0xf3e2678a251e01)))) (q (q (q (w 0x21aa267c0810311 0x3944f885018a02 0x123400181ad03b2 0x40c44f4003835a) (w 0x146e33e8a3a835b 0x2ae40e782c31c45 0x3fa2161c3970b1a 0x19442fe465d83d6)) (q (w 0x1e1e0a18c3c8d63 0x23da3e2c8230f19 0x1c445ea40038006 0x1e6c3cf89b9136a) (w 0x1fde17f90708fb3 0x28ea43ac33f04c6 0x5441d786970d1e 0x21b44ee80f1020a))) (q (q (w 0x400183ef1102 0x1a3e0ec8fff0b46 0x242c02386391db1 0x13cc289868f01fa) (w 0x11a347c00303b2 0xc07e890b1da6 0x1a5e0ec868f0dfe 0x1a5c4408ed313b9)) (q (w 0xc000868f0dfe 0x54626481508d1f 0x5444ba8c331235 0x136c289864118fe) (w 0x1a3c0b583ef0006 0x76408280f10002 0x30cc3208c7e8d2f 0x144c34b89851242))))))) (q (q (q (q (q (q (w 0x4347800309b6 0x372c66d46978c7e 0x19544bb85a10992 0x1a5c4dbc9dd0ca6) (w 0x1a5e08480010006 0x19044848c33120d 0x1c7c48349f18c7e 0x23e431f86411212)) (q (w 0x2414485804713e2 0x1a3c26d85130d2e 0x1a3e347848d0006 0x151c0008aed136d) (w 0x1a5e001851309e6 0x136c63f8641136d 0x13cc28980b70002 0x1f8238fc0030d1e))) (q (q (w 0x3bc4c288a11e3a 0x136c18586411fa6 0x7640728ff1060e 0x13cc28980b70e3e) (w 0x234c001868f0d2e 0x438f83a909b6 0x25cc320804681df 0x144c05b80ef12ee)) (q (w 0xc347830709e6 0x109c204865a808f 0x25dc4c2897f0992 0x19244ee86530cae) (w 0xc02386390c8e 0x2de7c780478002 0x2e742048d2b1019 0x277432a898512fe)))) (q (q (q (w 0x3b3c03180b70c72 0xc00080470dfe 0x2de3388eae808f 0x3be16982d10ee5) (w 0x542185cadd145d 0x3c44bd89551316 0x40ec890f020a 0x2ac27981f9008e)) (q (w 0x6023898b0006 0x3c3c8228685158d 0x260c4928b8d1d5a 0x42431f89890c82) (w 0x221408188a503be 0x262c055800101fa 0x144c0ec80e50006 0x2ac0fc8047121e))) (q (q (w 0x11c4c5800309e6 0xe35d83408003 0x1bea023c3a911c1 0x1aec3398347073a) (w 0x108409b86330c6a 0x26d44f08ac10a32 0x41458240ab8b42 0x54608c80ec8213)) (q (w 0x76656e8c9f04f9 0x41120fcc6b30dd9 0xda401344db8592 0x4dc4a7402784d6) (w 0x2f2c0a189cc84d7 0x1a3e00088e88caf 0xdbc7b8851b0ee1 0x26a40b9451b86d2))))) (q (q (q (q (w 0x146e184851a8d2f 0x260c4ae8e5512e5 0x1f86518892a8e3f 0x29a2469d0670b91) (w 0x24124d4c11309d2 0x5ca4dbc9011746 0x27c62e489cd932e 0x27ee26485a30286)) (q (w 0x44748ba311da 0x28562c88e1e9417 0x1442505ca0b10d5 0xb745324a25807a) (w 0x282c47b43e987d2 0x80c10083429417 0x29ee63b80c694eb 0xc261e6830907a1))) (q (q (w 0x4940e74aab9ee2 0x162454b4aaf812e 0x41c1f64aed8afa 0x191c76c410787ce) (w 0x2c16000851312ca 0x191c80f806910ad 0x329c14d8228963f 0x163c41b4b2b84ba)) (q (w 0xaec13e4b758b02 0x81419f8355173b 0x97458f82910d76 0x2e7e11e8647201e) (w 0xf4471282cd1655 0x1d1c1b887a31136 0x8a45cf8173000e 0xcfc1ce8bbd1772)))) (q (q (q (w 0x4dc35986bb0bea 0x24bc323854f163e 0x144c58289fb12f6 0x27c2582ca0b047a) (w 0x153c09b84c90b42 0x8f4582890f120a 0x19cc516454f9416 0x1fbc31a89b513c2)) (q (w 0x168457a85c90842 0x1d243fd85aa960b 0x153c4fd891a97ab 0x27ee37f80628a9f) (w 0x1a625eec3671d61 0xebc0254be5898a 0x195c61b873e982f 0x24e41d785b31796))) (q (q (w 0x191c72a465793f6 0x282c32b854e9797 0x195e38080628a9f 0x25ec11e84c91609) (w 0x16b46e24b058cae 0x96c10386050cca 0x1d4220886305ca 0x26d40b8806f00ee)) (q (w 0x1fbc2118749134a 0x172457a87fb0fe2 0x18e432289830992 0x25ec2d18143160a) (w 0x195c4aa898b047a 0x215c3ee8bda8b47 0x1bb40fc86b70c62 0x16c8244b05847a)))))) (q (q (q (q (q (w 0xe7c540833f194e 0xdfc62783d507ba 0x2e542c3823d160a 0x2c1632b88dd0e06) (w 0x304c4c3840d1b89 0x26d44cc85ad0a32 0x1d0439f8745134a 0x260c03b817116a6)) (q (w 0x16cc58286390c8a 0x168c46388630286 0x262c4aa88dd12ca 0x24922d1c0010cae) (w 0x282c2a785a30cae 0x168e1698f708a9f 0x19cc31a89c316fd 0x1a9c4d186f5073a))) (q (q (w 0x27844da85a10156 0x161c2c688968157 0xffc1fd88568b5b 0x136e26d8f0e960b) (w 0xdce1b583730ee1 0x168e1e685a307a5 0x3bc422e866517c9 0xdb41ba877096a7)) (q (w 0x13844c387c296ff 0x12945f2c519127a 0x1072619c9b50b42 0x99c7fe447d88fa) (w 0x1c54555caab0b46 0x2e5c2d98d80986f 0x30f64f089b5172f 0xe7431b86bb067d)))) (q (q (q (w 0x28b44d184210ce6 0x26d44f085190a3a 0x19cc5f7851698a7 0x3b025f7c6fb1346) (w 0x21ec4388c7f826e 0x27ec643c657201e 0x282c2a7886f110a 0x282e2718f108a9f)) (q (w 0x26044a389ff1459 0x24e45e5892a93ff 0x14641da8a0a9797 0x144da8eb5128e) (w 0xf4a505c1490652 0xa061b783170502 0x5244da89e113fd 0x211c37c49ff8b42))) (q (q (w 0x3b8c39f4c9f8f22 0xf22654c54f138a 0x22121e4c36f05a6 0x15c28e4d2b9952) (w 0x3954323886a9a63 0x2b0269ec00110ee 0x3c442108b87169e 0x55411582b30c6a)) (q (w 0x18644a78b0b05ee 0xea41778329000a 0x53438a4b4f8ce6 0x2bcc5c38ebf02aa) (w 0x2d3c3c4878f14de 0x2ce41e4877110fa 0x268c37d86d10cfa 0x22041948005146a))))) (q (q (q (q (w 0x191c1d485a105de 0x5344268846829b 0x21ac438887b05de 0x153c6958d3d10da) (w 0x195c435414d9952 0x5366548d2b029a 0x55635986cd1ed9 0x18c42588017158d)) (q (w 0x143c5ab84130c66 0x17d435a86d50da6 0x22f44ec454f8c8a 0x21362c88a690a22) (w 0x1adc3668d0f1efd 0x26d44f08cef0d66 0x161c2a748bd8d9a 0x5c00d83f88a9f))) (q (q (w 0x276620b841308e2 0x405a59cc23d0155 0x114e22a8453080a 0x145e1f983f50a2d) (w 0x1e744da89a517c9 0x10a44d54b4f8f36 0x30f43cd4ca980e2 0x50c65487151556)) (q (w 0x262c4aa89390b66 0x33be0a680e901f2 0x153a687c5b318a5 0x7943768b470cda) (w 0x794083454f9f46 0x26b481383e8968f 0xfa61c881cf1e96 0x29a41f481e50a91)))) (q (q (q (w 0x285437686b50a1e 0x259445283910b22 0x4289892511ba 0x33bc0a680f501ca) (w 0x50c6298f6287d3 0x41cc47b897b047a 0xf1c1f48703124a 0x19f41b943e999de)) (q (w 0x32a22a4cb530b46 0xfa448749ad828e 0x22f612188bc87d3 0x211c3c78af3172d) (w 0x524654c94f0f22 0x52475f4cef9272 0xfa4677890e9a57 0xe44381854e99df))) (q (q (w 0x15c4c0454f8b22 0x5244da89471416 0x211c75e4d3d8b42 0x5247ae89d30f22) (w 0x153c4bd83b70b42 0x153e00089650a26 0x2d1e1c88703168d 0x394452854f11ed)) (q (w 0x53407a83e919de 0x251c6988a0a87d3 0x243a2a7c9b50292 0x2ce444d43e987d2) (w 0x2e5c7984947911e 0x282e4f089b50c8e 0x2d3e5a78429186d 0x24445b2849d123a)))))))) (q (q (q (q (q (q (w 0x336c28e8a2d000a 0x191c50585a11672 0x50c4f089b50cae 0x3892505c0e901f2) (w 0x18043318207173e 0x1c7c20086410bfa 0x1acc2f785f51df2 0x246c44d900f163e)) (q (w 0x1ffc2d586471caa 0x42898a0b0fde 0xfa40a680f501ca 0x18062d087188b57) (w 0x158c2c8889b128e 0x53407a8e550b56 0x2f822d5c3e90c8e 0x21641318875059a))) (q (q (w 0x1fbc0bb8b2f00de 0x4dc2d0879b0e7e 0x8f4807895b0156 0x245c49588c113f6) (w 0x195c32380010b56 0x393c46c40ab87d2 0x23b42d5c6ff0a7a 0xfa40a680e50e33)) (q (w 0x2d3c47748758156 0x3e41f985a111c6 0x28b424e8cdb01d2 0x26d42d0851d13c2) (w 0x168451686731b7a 0x18b40a189e1136a 0x21d405583e9029a 0xf946c18a64893b)))) (q (q (q (w 0x27d46298243189e 0x268c1ce87010a26 0x27842d089b50a32 0x3d40a1871911c2) (w 0x784583487581ca 0x21d431649478722 0xfa424e80e50e32 0x447480ab029a)) (q (w 0x211c77040ab8156 0x195c654892e893b 0xfa405588ed0292 0x53407283e90b56) (w 0x186469e8f628e33 0x2a8243ac0f90b42 0xea44a78e0315a2 0x21d438c4a0b8b42))) (q (q (w 0x2f2a38cc0ab029a 0x40a486571952 0x2ac1f4895b11d2 0x23a243ac7190002) (w 0x21d4505892b0cae 0x1c64055814907d2 0x190463040ab8002 0x2b40148021120e)) (q (w 0x10a435384e30012 0x26d447e8af50a32 0x1fcc56587ef13c2 0x262d084c90b92) (w 0xa609b900f11bd 0xe4408340ad8012 0x16ac05689048853 0x2b607280011202))))) (q (q (q (q (w 0x242c6198b691459 0x27844da85a111fa 0x1fbc4d280290e33 0x168426485c90fe2) (w 0x16ac48280ad01e6 0xa607280011202 0x24042d580091209 0x23e40a480e50002)) (q (w 0x269438c40098052 0x13242e487f10fde 0x52400480f30b42 0x16ac482802911f2) (w 0xfa407280011202 0x3c42004c0ab029a 0x13bc00d402980e2 0x2b62718f828157))) (q (q (w 0x3bec2e4859d19a5 0x1c66004888487d3 0x443b85ab190d 0x53438c80e510d6) (w 0x54c50548758012 0x16ac43d865710e2 0x21bc072800110ee 0x21b40a6887510d6)) (q (w 0x2c820a6c7190012 0x3a8c1a282ed073a 0xdc447b823d107a 0x46c45280e5023e) (w 0x77c79a45ab829a 0x142c27488a511ee 0x1e6a38cc5870a7e 0x4dc1ce83cd1a1e)))) (q (q (q (w 0x21d611e8343067e 0x23da505c2d5109d 0x1af438c837110ea 0x1c662c3853f0a16) (w 0x25ea43ac1572049 0x16ae2d5814d0e32 0x41a38cc4b900d9 0x2c1e3818c35189e)) (q (w 0x10de21b87190c6d 0x237449c81eb160d 0x16ac08f883d0b0e 0x38d449c4719829a) (w 0x7ac7224b078a7e 0x2a245838939107a 0x16ac0a6853f0e32 0xbaa2d5c90f12f6))) (q (q (w 0xbbc71442eb9772 0x1c643f1849c8e33 0x2145a6449d86e2 0x249424e88a48e33) (w 0x255a24ec0e50236 0x6342748ea713aa 0x16ac24e8aa91512 0x30224ec14d0a7e)) (q (w 0x1c0c08347e3815e 0x27261b389c8907b 0x20dc36983b70dda 0x1c0c2f6826d115e) (w 0x39449c892503d6 0x53429f85870b56 0x53424e8b07093a 0xbbc7a9449d921e)))))) (q (q (q (q (w 0x4dc08d8925114a 0x16cc579851893ab 0x136449289450f1e 0x14fc2d589d51552) (w 0x251624e8137029a 0x249441e83b71391 0x5ec0b480151272 0x161c28980e5021e)) (q (w 0x24941db89d282f7 0x2aa426c85b30a32 0x14fc2d5894502f6 0x243c24e8137029a) (w 0x107474a417b92f6 0x2e8c74988ec893b 0x5ee0a6817b0a82 0x2a5a2d5c00112ca))) (q (q (w 0xdc40fe85ad04da 0x3a4c47445ad86ce 0x256c2d58543128b 0x16ae0a6800102f6) (w 0xfac1f682c1189d 0x160427385089393 0x5cc5b88dee93ab 0x29bc4da89d69513)) (q (w 0x3d40b987410e7e 0x1e3a583c14313af 0x2ce60a98f5d1eea 0x3e225a6cee51729) (w 0xf125a7c4d90d56 0x363a1e2c27304ea 0x35442874b658a82 0x2e5e0068d5096d3)))) (q (q (q (w 0x5c1fe812b0a1d 0x2764238801b0022 0xedc59c4b9f8cd6 0x2a2e54581789673) (w 0x1baa5e5c5911c41 0xc8419386b718d6 0xe2c63a858f0a0a 0x1ad42844be18d8e)) (q (w 0x31ae0a48a889867 0x7fc101838b063d 0x161c6f8849c98eb 0x321e17a87e6893b) (w 0x139c4ea81830a1d 0x1f8e03d87e29953 0x14fc3014cd388da 0x86435b831e8c07))) (w 0x677c38b14b6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,124807321936022),(2,1491011),(3,2398355985746165415956),(4,1040430480170344473),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,6247229765882245932743215273885702),(20,252559716987517326372653572100),(22,126033025614159698469126149),(27,66800826099900788803485832),(35,100066832949311),(37,3468280653922062213140),(39,1288081174635429895),(40,8818584112559025389730),(46,7969961814377993674887),(49,140754200354985),(51,972869339471618183),(72,47189744013587044282383003896950980625),(73,8560329707621518287023),(74,47193029724323313617874886896212115460),(79,544759511306622050728527675525),(80,9187550532977523703905),(81,8117382636884228022420),(84,47522051017481406482645613344060481540),(85,75566055071188231870718099),(86,1540282755446136851),(91,68916889204256288200212637),(92,33249297426094277888819238),(103,56494339993988603185526910993064755220),(105,15975249692140920553491),(118,815247201408360596),(119,1842030526073356337),(131,9445723863772801810592),(132,17613995112394178188941906138840055814),(150,1126036811141316765),(151,954862087519273109),(154,1031423831812808851),(165,66497856775238581711151237),(166,127005673848919),(168,815247201408360601),(170,14094443003379419758654),(189,1040448623991324759),(202,1044961022799356073),(205,9187519006128716759137),(211,544759510679549845812714553484),(213,53330676514869),(214,8486204891529061244949),(216,11806335077677747380245),(220,102265387180181),(224,468427693735067656),(225,8301904127414055993492),(227,66498963579883003948712076),(234,14905446628856175190060),(236,9445723857174792601762),(250,869295345343258793),(251,7969754636150751002757),(252,140752723869884),(253,71335183677961896250147013),(254,9445746394416463446176),(262,1315079681447600132),(263,1315106069726666756),(270,92368640614409),(274,71335183677961894102401192),(275,1049447026616762533),(276,1026919682631049348),(280,1324087980348203014),(281,1324114368627269638),(291,819750800968704134),(292,1035923583082487942),(293,1035927981732978822),(300,136904298733721),(308,1400686561704026167),(309,1396198901975277621),(310,9445746396616225054880),(311,7969961829224420925593),(312,1806001728584532012),(318,102266259734690),(320,11807303351597028188180),(325,881501563393400308432514744324),(330,77380476854306000137060512),(331,100617461874836),(341,1288081173763186710),(346,13208337187768711503919),(347,1265541735216627734),(348,16644866153),(353,68917073568110934525976724),(359,210013633888321),(373,105565935509648),(379,1396163717401862163),(386,837769598330101906),(388,14906410421716555120693),(389,815247201408401556),(406,1396149423549374502),(425,128150638163960843855085594),(427,1044961022799356068),(432,100067639189659),(441,14905446628856040898589),(443,32038895677780574146437148),(444,32038784983802034472189980),(445,8523427192483500859554),(446,869298643609600157),(448,23623114769),(450,103915527094429),(452,70125593671962976278880422),(457,210013633830977),(461,7084410015749225414812),(463,8560158547195238596744),(464,262463238002884740209226858500),(469,2150158270771006118245676999983148),(479,12886466742),(481,1126023616867565729),(482,12819284141),(484,292764215905984532),(487,436899745752399889),(492,77680605177708426292412578),(500,119696643127111072944242717),(503,548888),(507,32039855016569794759639046),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(524,125358554316997),(525,116561924366468),(526,125358017388676),(527,1026939476591943827),(532,9445723863771056963741),(535,1855543526864781392),(536,12027736550504854511622),(538,8191327264457945718919),(539,69823804943402543954854023),(541,63477857599023357052304001723756167204),(542,126457663250566),(543,13171245513746675957780),(546,8560320698774942154901),(550,30528513252088372059619348),(553,3657466509564609364549745593785629328673931268),(555,1567305453124837404),(558,15053020595190753755202),(560,923326993851793540),(562,9261089778303346426006),(563,932334193106534532),(565,304565289076457720656460890156),(566,986377388634980484),(567,15384967400829514850329),(568,119860593524899),(572,59152755433121046056936128967443071012),(574,125358352932996),(578,140751247286460),(581,130307430523052),(582,16711950489),(583,15906668685),(586,1477237858758156356),(587,123160269398222),(589,32040297616812779986280454),(590,8412728726289265606860),(592,108211847831768195333365839),(593,7822243731756700311687),(594,27716673615),(615,65287897906426778783719557),(621,1040457420823257257),(631,9224371956933029240979),(632,981902380739747991),(640,756690509506453525),(651,188022797295683),(653,14905446644799228059701),(658,14966907031),(674,1860043827621642278),(676,37272797022480735233702179644207247671465072926749),(679,124825354434387696456769540),(682,126035018123768025208995866),(686,122608030015634),(703,77379554476576516559077533),(718,193520556793885),(721,1819630178432196668),(725,127005673390167),(726,42539859947085276503592313269042782261),(728,136355348324452),(744,8302003222551192674454),(761,1121518367436087446),(763,15436906723),(765,824256599484965011),(768,226505905635415),(769,77379554481078466382405785),(775,6235720159176139391109),(784,11474370266987869544486),(787,576949881743031782161245421718),(790,27649646679),(808,32946955232168386186657838),(811,136904701386921),(813,32644834507279763107266628),(814,77379665184049909915254937),(815,67077122302032),(816,210014103650369),(820,1639370194458083372),(824,130307430383788),(827,196819494387791),(828,995408780232728640),(835,16040902862),(836,16040706222),(837,9445854485206171025560),(839,14228455511),(843,3468379737509561810964),(856,59152755433121046056936130067491668014),(875,1017933926738911410),(889,15938455307377982300208),(900,1751936540138848260),(901,170427993604121),(902,1769950938648330244),(903,6715317457704702353462),(904,3449113),(905,15237379929192538488851),(906,1823994134176776196),(907,1842008532686258180),(908,1116985626589282441),(909,1751958533056086060),(910,153933305774085),(911,1044960464587194452),(912,810733700538114069),(913,153935184863237),(914,3547445),(915,436900846740488214),(918,3318025),(919,108313439338637),(920,3318029),(921,136349105725449),(923,1769972931565568044),(924,126035017979635242799349786),(925,7969808679346279424133),(926,999917329071923353),(929,2629913),(931,3514649),(932,3547417),(933,3800452653287429603345),(934,959366238378991749),(935,126454038601752),(936,3416349),(937,3547421),(938,3383583),(940,3547423),(942,3252517),(945,3252519),(947,3350823),(948,8781695141205171814550),(949,14499618272979467206722),(950,2398355979149095649300),(951,262472305979671133941301526556),(952,1819512527466643500),(953,1842030525603495980),(959,11363577184513824161817),(960,123709488275604),(962,51177427936563469212387987540404125700),(963,549486988798468121),(965,3449143),(968,3547447),(969,14942340130748496445506),(970,419244493120719170420776521546877722836998),(971,11363649248705133256724),(972,968374537145360519),(978,3547457),(979,3187015),(980,3252551),(982,3318087),(983,3318109),(987,2287643984011888607240),(988,968391031027835033),(989,3514697),(991,80273342496875),(992,92368775725188),(993,14610298737421724516418),(994,3023159),(995,954843394345042004),(996,864771401797632064),(997,963850593599782998),(999,1117016417277452433),(1000,3449173),(1002,3514709),(1004,11843201538727361036295),(1005,1044962122310992038),(1006,131403921899695),(1007,124828342851972432388612178),(1008,1121523864791842880),(1009,53199193144129544780873863),(1010,819735405523927094),(1011,262463237744553761983627837444),(1013,1035908187637710950),(1014,684627416702812184),(1019,6752314572629116993681),(1020,1008886589873487968),(1022,810728206269186100),(1024,46732935602201),(1025,3449189),(1026,3481957),(1029,3383655),(1031,3449191),(1032,3481959),(1035,61146597424320121493350984781901717548),(1037,657604719426961424),(1041,3481969),(1042,972865490711134341),(1045,1860053722890649650),(1046,1040435979809554582),(1047,4422080338314117699579800034803847),(1048,30528956037008634526974032),(1049,83572548050968),(1050,846776247694762153),(1051,136354073264332),(1052,7268841412844082880644),(1053,8560320698775009263749),(1054,8302025731202809610400),(1060,118209782243481),(1061,13134550210374361849892),(1062,9445759905215882174612),(1064,129757070459037),(1066,123709488275589),(1067,8560329705973257527465),(1075,197370525311070),(1081,262472305979671135590703185948),(1082,1040432130579177619),(1089,495449291633590337),(1091,68917073730254266416038050),(1092,2398346975800010866710),(1094,851279289914916892),(1097,66196437058138960729112723),(1098,115767265224433358701256726),(1105,69521204589670400355795111),(1107,636366469308212113727013699720),(1109,815235655193903188),(1111,1153040266158547149),(1113,15053034108739421585474),(1115,210021687181415),(1116,1153058958862942412),(1117,1031424932129874068),(1118,124830852181167595464671319),(1119,196819494412358),(1121,1035946675980648595),(1123,1013416031312691345),(1125,77682671420237205743247529),(1127,436896997979987990),(1129,4058752123909970722864),(1130,869295345544569001),(1132,9445759910163886284948),(1133,123314344747336099095494722),(1139,972894629648474259),(1146,2398346971949840891912),(1151,959359089875525766),(1158,60479649742913),(1161,70126147164367078200475797),(1162,56631157776466),(1169,1540278906014556182),(1172,454916894853079122),(1179,67077122277463),(1182,119998505593084561080893444),(1184,126455917699124),(1186,1121523315305513044),(1187,9445602261083559796881),(1188,14942159953224739758086),(1190,824258248953725061),(1191,1396151622304178198),(1192,6913007681),(1193,63777589254200074196631684),(1195,136349240836228),(1201,7969714099905612619911),(1207,1531279404348096532),(1212,12544240880419607060505),(1216,12618009843414642122777),(1219,195719848419405),(1222,136351656370261),(1223,175926223011895),(1224,126456722956352),(1225,12618036870511105556559),(1226,75567014373941497767108661),(1227,2892057),(1228,3481929),(1229,104465887043734),(1230,7896161312440799387797),(1231,846776247090651269),(1232,1540282755446382614),(1233,210013029818430),(1234,3416421),(1235,3023205),(1236,118761551274131),(1237,3468379737509561810952),(1238,51682885181447),(1239,1261037034399662085),(1240,11363577188362316300313),(1241,11363577188362450542617),(1242,3383639),(1243,1121495269704892468),(1244,3383607),(1245,69823731201487537983512728),(1246,2287643992258225815572),(1247,3136225745947647483926),(1248,968391028141875336),(1249,1071984270166614182),(1250,1261055728110739476),(1251,210014909030462),(1252,9445602257235604684960),(1253,7121267469051774681250),(1254,194065480204308),(1255,1396183508611162134),(1256,1589822349669490710),(1257,1544786353395785750),(1258,120411020501188),(1259,28412966764657727714304022),(1260,1031444175731146949),(1261,1396149973036736534),(1262,6235476935654773530689),(1263,23019135070),(1264,3383679),(1265,1720475674110312499),(1266,32039670540121858879045636),(1267,10330559503190271901704),(1268,11363568183911840456729),(1269,141303955062848),(1270,13208364209916567396422),(1271,8117540287063797440665),(1272,3579091732646768853012),(1273,2398355985748044693540),(1274,117660026429592),(1275,3137889),(1276,549495785898360912),(1277,136904701649065),(1278,1873550777609060432),(1279,124830151204845509595815961),(1280,226505905651792),(1281,235851754487888),(1282,176478126587984),(1283,29319919473864323361112112),(1284,1855543526596149296),(1285,92368640942129),(1286,727993369899632172668559736852),(1287,13134550210373355077668),(1288,3416405),(1289,9224398978529787084972),(1290,1153051261274693789),(1291,228704928890960),(1292,187473242849360),(1293,1860038327513047062),(1294,3579091739247999860806),(1295,227056533880894),(1296,194071185047614),(1297,3514721),(1298,8117540287062857785477),(1299,1932097572764876880),(1300,1724931989905834064),(1301,25692699239112873404039188),(1302,14094852763866106617878),(1303,846776247426293908),(1304,16712007873),(1305,67076719509569),(1306,1720442134173589559),(1307,3137857),(1308,3579060199205053530137),(1309,495447640419844144),(1310,292766964819312678),(1311,193520556802065),(1312,7121303500598176719010),(1313,869296994543542434),(1314,1040435979809603753),(1315,11363577185613537116185),(1316,3137905),(1317,762659319474357768217977626628),(1318,8560104494653659848837),(1319,8560329705974331129990),(1320,262470492037476332793191841836),(1321,824256599686299783),(1322,12147990675),(1323,117110606307475),(1324,136904768676053),(1325,1153058958325850293),(1326,990910129817165977),(1327,124258908332187),(1328,855784545856987271),(1329,140751784026269),(1330,9445723861023284641954),(1331,210013633888318),(1332,972894631594533012),(1333,103366375415956),(1334,105015844151461),(1335,3416373),(1336,2213848007114865426452),(1337,2793781),(1338,12282257558),(1339,2924885),(1340,257522057164249056065618214932),(1341,515041393876433066745964642444),(1342,8781695141206178586793),(1343,99517748977812),(1344,855784546259771542),(1345,1657384043480096815),(1346,3579082728199984545812),(1347,972895730301034646),(1348,2213857015963387609108),(1349,2213847999418284015624),(1350,140752253845613),(1351,104466155495590),(1352,210013029883966),(1353,8191327264456335212694),(1354,999920078253867162),(1355,981901280825409620),(1356,1531270607113969684),(1357,8560329678483520290951),(1358,13577299093589848334373),(1359,210022760693822),(1360,14094852755069543628822),(1361,1860038328989499414),(1362,1589822351347269654),(1363,2695449),(1364,1013428677710069908),(1365,1819630178432196661),(1366,1153027619291373721),(1367,66498779238544706290983045),(1368,141303955652672),(1369,1585328098240086065),(1370,1396151622304153638),(1371,226503757905980),(1372,71637267518359673010102420),(1373,7969714102104837128325),(1374,6678505073388205277318),(1375,1387154318989631508),(1376,1540284404713799750),(1377,8560320691076750287017),(1378,1261038133911388179),(1379,117661570228358),(1380,21475369008),(1381,3449161),(1382,3837359668177857445896),(1383,869295345141883030),(1384,3137847),(1385,4501428926438655279142),(1386,382841706145816601),(1387,3837359667078345818120),(1388,13134568226422340083780),(1389,636371306339849828376350466217),(1390,103915996954786),(1391,194071990353982),(1392,62870636653085369849487502),(1393,1387141674270367780),(1394,100617461989524),(1395,108210298305266000844955695),(1396,23623114832),(1397,1062977070778040389),(1398,1013431426421997652),(1399,175926222970928),(1400,1044961022799618212),(1401,3514711),(1402,3579091736498750930966),(1403,180871340654600),(1404,4058770141607484588068),(1405,886458763938104537795170590758),(1406,2109620688359891957056469400207368),(1407,1396149973036736550),(1408,8449599696438547349637),(1409,436899747228958790),(1410,574474000446768720772995268740),(1411,3468379732013882777625),(1412,100617461932165),(1413,1396151622304178214),(1414,124259512500402),(1415,12544222866021097578525),(1416,3394583752915957235732),(1417,117659019255903),(1418,33551602609415338357899308),(1419,194068164886588),(1420,3579091739246523301948),(1421,1026926273861558336),(1422,74959156637158852818255925),(1423,75264155684703895750516887),(1424,2398355985748044693524),(1425,23623114844),(1426,9445764411011915595933),(1427,136904768659609),(1428,1441187619047702545),(1429,71637415128336662732808358),(1430,153941761531912),(1431,193520556818449),(1432,1531279404817883218),(1433,574455261395439747099699593254),(1434,1787965337157812228),(1435,1153058958929928349),(1436,391843407708004377),(1437,1153027620096827559),(1438,1026919676791791668),(1439,1026920776303419446),(1440,8560320698774472663204),(1441,12544222866021097775172),(1442,292764215704682534),(1443,1013430875390754973),(1444,1531305793096949828),(1445,103366375415972),(1446,633890891461096261783385292953),(1447,881479806750249125659288428580),(1448,3837386689774413602854),(1449,67798376576656422741453566071196467266),(1450,3023201),(1451,1040433780048076967),(1452,154485746286640),(1453,1477237858892300356),(1454,1783483730447679532),(1455,3984965147614998298672),(1456,1589827848435712068),(1457,454916894853079110),(1458,136903493427353),(1459,1477236208819634246),(1460,71637267518373420260819076),(1461,153935319080980),(1462,3579051200253008257044),(1463,436899747094626324),(1464,2531609),(1465,2924873),(1466,136354274648270),(1467,102770058244436240212721684),(1468,15384967400829044949012),(1469,103366375415941),(1470,137995219501121),(1471,14905446626656480772125),(1472,136904768675993),(1473,3394583760612538630164),(1474,27808430166937916458303496),(1475,11363649242107861958661),(1476,1396146124410372121),(1477,911155304527552617932852166684),(1478,6752269527285920596103),(1479,68010194893611054185111712),(1480,62870046267194771252543621),(1481,972895731307806868),(1482,9445602261084029599904),(1483,130307430326419),(1484,13134568226422339821604),(1485,14295670941),(1486,860289795288826018),(1487,4807498119102402413242126735474840),(1488,1013416031178530976),(1489,16711950549),(1490,1153058958862942417),(1491,7822122132367738052740),(1492,140754200305879),(1493,140749636509869),(1494,1477237857079926792),(1495,210014909030494),(1496,262466865186185465618499870747),(1497,4058752122259763609648),(1498,574473397570472581673432449156),(1499,3137895),(1500,12886466733),(1501,1121523316177813670),(1502,117657945956485),(1503,136904298913985),(1504,8302007728900404797638),(1505,1013430327178879174),(1506,107606942200102011332231188),(1507,1117010917370028164),(1508,574473397570472581673432449159),(1509,1153058957856088221),(1510,11363577191111229612061),(1511,1044931881915940873),(1512,1481698022776799240),(1513,31435023104297871358459912),(1514,18858385495),(1515,109413689344135),(1516,9150431837907345137798),(1517,16040648878),(1518,21476384833),(1519,8781695141208258961583),(1520,77380439960822800520224936),(1521,9445759910161537106077),(1522,59157582658987022389330033718050603012),(1523,1612356293543911494),(1524,4058770142156972343376),(1525,1153058956178202789),(1526,193529012559952),(1527,945889561695021247652740915262),(1528,107598382910851809831845897),(1529,136904701681880),(1530,99516809453721),(1531,9445602264932722991264),(1532,13208337187768711438383),(1533,102768140246985460593344580),(1534,1126026365982359730),(1535,500952138407050589125126819663954776915988),(1536,68010268703105347361185942),(1537,13134969046789176180772),(1538,1044962122311188591),(1539,126458065182804),(1540,1044962122310688903),(1541,8302016732800721682577),(1542,7969952822025031950489),(1543,8560320698771720708229),(1544,124807187701924),(1545,1477237856945709064),(1546,124806717800596),(1547,423374103127695380),(1548,8117382636884026663057),(1549,1040432131183132807),(1550,105565935607982),(1551,1031423832416747653),(1552,100617462079638),(1553,4058752123909970599953),(1554,9261089783251350077590),(1555,13208364209916567396390),(1556,8412580089357472694422),(1557,117659959222405),(1558,100616455241791),(1559,100615380787239),(1560,175926223011888),(1561,1130524467246309572),(1562,9445602261084432236694),(1563,792313664112126144452275257348),(1564,140753327587451),(1565,140750105829485),(1566,227054990139414),(1567,864791745917010068),(1568,1153042463503786149),(1569,136904298922177),(1570,436899747094577172),(1571,954848893111279751),(1572,104465887043719),(1573,1657456061760471120),(1574,6493974569610130817105),(1575,106115557081250),(1576,136354945851492),(1577,124830114095222513684111382),(1578,1130533264211607716),(1579,153933305774097),(1580,7047444454062500708488),(1581,103366241173637),(1582,77379665039928123897168032),(1583,12544240884268098887705),(1584,1477237858892283912),(1585,3579051200253008257049),(1586,3394583752915957219336),(1587,13134824931601100324932),(1588,7221379674952900441184299689615428),(1589,3210003715043230949396),(1590,1032498818955718821412696924228),(1591,968389381894357087),(1592,15384967400829514850324),(1593,140754200223957),(1594,12953493667),(1595,869296994543485073),(1596,693309292636407484270724194324),(1597,14647012062339038109700),(1598,210013231210558),(1599,83019638169665),(1600,13577299091390624038989),(1601,1130522268155822230),(1602,1720545488266518553),(1603,2150098842696874529921138170052612),(1604,3023129),(1605,1116998822943662096),(1606,123314344747337198942650434),(1607,53332421550142),(1608,1396149973036507155),(1609,1531277205727518788),(1610,193520556793941),(1611,140750105714781),(1612,153937332346899),(1613,3579091739247865479188),(1614,3394583749619435642900),(1615,170982246170686),(1616,125358017388709),(1617,210014103674935),(1618,8117540287063797440645),(1619,1044931881915957381),(1620,8117553797861739864217),(1621,981897982156210240),(1622,1720545485649223727),(1623,520009944837184115238035664138707692535852),(1624,911199133069738087119481217104),(1625,53199119357155448965939336),(1626,193520556744781),(1627,25636356155),(1628,153933305675783),(1629,15385039467769401614361),(1630,170427993727001),(1631,154489571754046),(1632,210014908588079),(1633,25636462654),(1634,4462662491399397460933783316537352),(1635,1603340298196131876),(1636,131404324577447),(1637,1396146124343336982),(1638,886461786031288140784655122479),(1639,106115154485396),(1640,13134568226422474448964),(1641,36391186522030295863961056291794813060),(1642,106115154485412),(1643,17614157431096058850378155918396276740),(1644,9445723861023552995476),(1645,25636462686),(1646,12544168821173281521669),(1647,17614339990118186069326309215617474566),(1648,990910129817288852),(1649,175934544551998),(1650,140754267373677),(1651,1720568578346590287),(1652,108312969494662),(1653,8523251546600273993878),(1654,84631485896109622806388758),(1655,9445764411013190820009),(1656,972895727079120967),(1657,1657385142991724561),(1658,1603340298196131908),(1659,210014103388219),(1660,2150187984959095415146879673450502),(1661,981902380337037398),(1662,9445602263833748308143),(1663,74961592143371466979074180),(1664,7121267470701444800662),(1665,2398355985746165399560),(1666,129757137567931),(1667,3837283092686849622024),(1668,8781690634858913194150),(1669,12101532542244747280389),(1670,210014103412795),(1672,7261652348774667755357265938145318),(1673,8412688192243149996164),(1674,257522057164172478927826354196),(1675,193520556802127),(1676,1026940575633998021),(1677,67103352950441142543122578),(1678,2941239),(1679,1616826354777866278),(1680,14942340134597927993410),(1681,14610298741271156064322),(1682,3579091735398031007769),(1683,1878047779361161236),(1684,1121517267924459668),(1685,115465033783040500491018265),(1686,1400649722359873544),(1687,69823657410009289765077124),(1689,9445602263833278390417),(1690,3579091732646768836616),(1691,70126220933327874010955926),(1692,70126220951332925597876358),(1693,1589821251701473300),(1694,124825354447898495338881028),(1695,3579091739247865643028),(1696,16040706225),(1697,549499634189058140),(1698,60479649620016),(1699,16040730798),(1700,15053002578593220976646),(1701,12987985065750416711748),(1702,1396151622304153622),(1703,1396151622304153625),(1704,130307430326404),(1705,6653437518339196800118881595719705),(1706,8818588598565325815944),(1707,3456759802610970293228846808983953707041439748),(1708,13208337187768711651407),(1709,1855543526596026385),(1710,1044928031409709095),(1712,193520556703823),(1713,855784546461147305),(1714,119859250946199),(1715,140754200223897),(1716,193520556818524),(1717,515044718053547161499015979150),(1718,846776247694631065),(1719,16711950552),(1720,4381525415373278522137955332702352),(1723,7969961814378463568020),(1724,69521536635570077949935753),(1726,3579091739247999860758),(1727,7969817696441138839687),(1730,8265100717857529208985),(1731,4058720597063177470007),(1732,13135149190774271000644),(1734,7969961813278951940243),(1735,16711876801),(1736,3579091735398031007764),(1737,3579091735398031204381),(1739,7969961822626344386713),(1740,13577290084191100600337),(1741,56631359102998),(1742,126458804101254),(1743,69521204589670402033369222),(1744,8486475169637499846790),(1746,210013633912897),(1747,4058752123909836505136),(1748,3726679202636424151060),(1749,972865490711117959),(1750,68623545450574200442419604513853259820),(1752,1121526065091354820),(1753,972895731307823254),(1754,959366237707739270),(1755,9187509969790390550692),(1757,549492487162134590),(1758,1121527164602982497),(1759,140754200355045),(1760,136903627808961),(1761,210013029818447),(1763,616564265785070718620582330505),(1764,77378373745327714468077713),(1765,1724939137671037008),(1766,990910679573217349),(1768,3800484189481279455252),(1769,1477237856945774609),(1771,65289927183388373549236359),(1773,3837386685927330594824),(1774,1153051262080164028),(1775,86441664509200697686990870),(1777,7969961830873688367239),(1778,1531279404817883156),(1780,3579091739248268337174),(1781,202864257908784),(1782,1126026915805282482),(1783,1387141674270367764),(1784,990910679573217413),(1785,3579051193653321211926),(1786,7969754636151019479173),(1787,16711950551),(1789,887312492832915590),(1790,1261037034668236822),(1792,12544222866020157857817),(1794,140754200207513),(1796,1044961019779424392),(1797,25692072022796618007199769),(1799,1126036810805813429),(1802,8302025742199402438809),(1804,8560329677933764706449),(1805,11363577191111095369757),(1809,1126029664315736221),(1810,1126029663510429853),(1811,62871263855893024783581320),(1813,69521425955105635693084806),(1814,128106796458149),(1815,77379554490087314904318097),(1817,972895731106570390),(1819,1035926876851986484),(1820,15089828501747556081668),(1821,3579091739246523244569),(1822,13023838211936606199833),(1823,1121514519011106964),(1824,1121520016569286804),(1825,972894631594926228),(1827,75263639126312641648279686),(1828,2398355985748178911254),(1830,262470492037476332793527459884),(1831,1153058409308528856),(1832,238047958835225),(1833,633900564196007928050386378900),(1834,136904768757973),(1835,999917878962176135),(1836,180326887071811),(1837,1121518367436087431),(1838,495449291633590334),(1839,136904768757975),(1840,70126147164364328817426564),(1842,972895731106242695),(1844,1607845547359404112),(1845,33249445004552116728627268),(1846,153933305790481),(1847,8560081976655523029127),(1848,972894631594533017),(1849,118211795460249),(1850,9445858986602882359442),(1851,1130525566757953671),(1854,238047958605844),(1855,968373436022988947),(1856,1040457421158686884),(1857,123709756727450),(1858,1126023616666280117),(1859,549710667370013849059780083844),(1860,140753327849683),(1861,529891535785952985962639450258),(1864,999919528296767638),(1865,136904701575337),(1866,1013428677710069956),(1867,15435694147),(1868,197369250168894),(1869,8560329682331811217544),(1871,12617996332616565071891),(1872,103915996053532),(1873,1040432131183288470),(1874,959366238378950809),(1875,972885831676248197),(1876,123160269275341),(1877,59243416400319521383055493),(1878,1040457421293019305),(1879,8707854090377985540253),(1880,21475369020),(1881,981897982155882520),(1883,9445858986605231325346),(1884,792726454290980997),(1885,792726454291046533),(1889,136904298913945),(1890,53332622712849),(1891,1013428127954018457),(1892,116010624778388),(1893,7121298999746992775313),(1894,7464184256502546251593622065561604),(1895,140754200338601),(1898,8560113501852780404871),(1899,1540287703248683030),(1901,13134550210374361784388),(1903,8301994206003068993669),(1907,1657381842846081063),(1908,123709488275652),(1909,32946918338680239438708785),(1910,7464199112388218563836118896836674),(1911,999917878961823879),(1913,11363577188362718978073),(1914,1013429776952729733),(1915,1153058958325940397),(1916,1022438075987951764),(1917,193520556818509),(1918,7859069666459330330756),(1919,119311306506264),(1920,175926223028241),(1921,8560113505701406646407),(1923,13134568226422340206669),(1925,1121515609998917656),(1926,1116979029519540358),(1929,12876304794493026664514),(1930,2150165702038314504837535380291612),(1931,6494015113553259995281),(1932,238048629997628),(1933,210560839303228),(1936,463926293265104934),(1937,1193490186344906756),(1938,7969754634501483577489),(1939,32038674285319895036256262),(1940,292768062317445137),(1941,4058752123909970575408),(1942,1657385142991986736),(1943,136904567357609),(1944,136904767701056),(1948,1008926177124515936),(1949,15053020595190955098178),(1950,995408777883877400),(1952,999917878961954963),(1953,140753327849651),(1954,7822122094977765023765),(1955,954848886466486293),(1956,77379554481079565961142425),(1959,8560329705974398263431),(1963,7969948315126936633497),(1964,8117526774614708363397),(1965,1441187619047702573),(1967,1657385142991847469),(1968,63472786966907651287316372469731147820),(1969,27649646686),(1970,117661570228361),(1971,1071984270166999175),(1972,762659319474267695125717221380),(1973,972865490711109768),(1975,175926223028271),(1976,1819512527936544812),(1977,272378244514514778272236494870),(1979,67708000341201094096462013),(1980,7969952794534355206277),(1981,15237433991081509568537),(1982,12752183459),(1984,115465624137407002751582270),(1986,7969961814378463568008),(1989,77682671366166519336960136),(1992,15089914069593136472110),(1993,1319612968828518444),(1995,14094924818162213503038),(1996,126457663250599),(1997,6913007703),(1998,4058720593213074628633),(2000,2150158270771006118245676664365102),(2002,8449599696438547423365),(2003,66498188942734347585355909),(2004,227056064143425),(2005,13208422760010325221414),(2007,7969952790685863182469),(2009,126037453485805520191979605),(2010,13134550210373489418276),(2011,130881604994736979389620253),(2012,119989023840511190087385094),(2013,64080189707046046227693714),(2014,8412728728486946447528),(2015,14094375442785053294686),(2016,7464184256805515684369162813669442),(2017,1720442135247331383),(2018,13577290084189959888913),(2019,8449424029661579591814),(2023,115465624466195064384446558),(2024,8560329705973257527431),(2025,454916894383292445),(2026,869295345343234198),(2028,1657384043480211527),(2031,33551454927356013437829124),(2032,1639370194458222636),(2033,1026942217787015196),(2034,63473111505261096012761645424402571270),(2037,981897982156128310),(2038,1035947774888738918),(2039,1878056576125411410),(2041,119860593524904),(2043,6715299436706505596949),(2044,6715425574331791884309),(2045,1261021641035644935),(2046,14905446628856040955950),(2047,8264952076524132671509),(2048,13134550211474074664996),(2049,810733705034899477),(2050,8412399899736201928725),(2052,106115154485411),(2055,1121523313090568342),(2057,1031427681043259561),(2060,77379554359464781218594973),(2064,11363649248705133297709),(2067,869299743725289634),(2068,13577290084191100739601),(2070,1324114369768120326),(2072,1153042463839395988),(2075,6494042136800291659911),(2077,15089819494548301324294),(2078,210014908694575),(2079,7342628397935618048132),(2081,304565289740617075101947936796),(2085,574473093641755076055350427780),(2087,13208693008427788361832),(2091,75264155684703894810968198),(2093,1116978479696093205),(2094,292766962805800977),(2097,70126220951324678992216199),(2098,574473093641755076055350427813),(2101,8264843990133075779605),(2102,1153058409174204585),(2104,837766848812695697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3772687c0d50255 0x1adc1c588350ce2 0xfe2698c5871172 0x1cbc08782dd0fc6) (w 0x2f2c2858df1189e 0x139c4ea86ed1dee 0x22bc26b88370da6 0x14fc0f586030bda)) (q (w 0x127216ec8dd0b0e 0x1ad474a472f8d6a 0x2e94457872e8fc7 0x161c72949d58b0e) (w 0x181c3f14d5f8a7a 0x1f8e2c38ddd0dda 0x27645cf8e891d29 0x11c41fe4b9f8b0e))) (q (q (w 0x1ad459b80171ae7 0x2e7c74a89a91f4a 0x395259bc58713b2 0x23c23f1c53d0fc6) (w 0x13c435f4b9f8c7e 0x130c2b785ca89e3 0x274c44a8aa09aeb 0xdca44ac3b702a6)) (q (w 0x3a8444649d385a2 0x2a863668ce4911b 0x1f7e5d786a70fbd 0x245649b86a71229) (w 0x75249bcc330dd9 0x7561e983cd05a6 0x3892619cf130aed 0x1cda672c5911572)))) (q (q (q (w 0xb1c6274d7b86de 0x79c06483ed07d6 0x3dba6c0c2e5010e 0x360e0ea8373074a) (w 0x108c5f24d8b8f26 0x80478b881a97cb 0x64007801503fe 0x194c32a86989037)) (q (w 0x7561b981d49b2b 0x18726d1c1491bf9 0x1f7a28ac6ab0a2a 0xe747be47df93c2) (w 0x36e610c8cd49b5f 0x21fa6e2c02b0bf9 0xe745524dcf829a 0xe7c1dd8a8e954b))) (q (q (w 0x375638a8372951f 0xdca6ecc6b91d29 0xf546b14de19292 0x22b26b1c6bd189e) (w 0x16cc44a48ad98ea 0x31d62d98914912b 0x342a6f3c3710799 0x138c74f4d0b80ea)) (q (w 0x5cc4a481d489c7 0x37fe169869a9bf3 0x380e4f085b314cd 0x1472013c2f1004d) (w 0x31040ec4be597ca 0x1c7438a4c4195ba 0xafc12f471d9292 0x168448a89329293))))) (q (q (q (q (w 0x23c458989149c0f 0x23da706c51311da 0x2e8c4424e119746 0x23dc702886a9c27) (w 0x145468e832e9c2f 0x2cb414b45158d5e 0x34d43fd80e50e92 0x38447064b2d8b92)) (q (w 0x2f565ea81769c1b 0x5342a0811b1099 0x38140a6484d94c6 0x152270ece0d11ee) (w 0x1c403a87150e2e 0x138c69588e1165a 0x26d44f084a51046 0x1fec3f787f50f4a))) (q (q (w 0x222c26486410b92 0x23cc47788e51c2e 0x3874706884d0b42 0x10ea2a4c8ed11ee) (w 0x390c650443b9522 0xc9c19086bd181a 0x3a92426c1210a82 0x27bc28886bd044e)) (q (w 0x48442683950dce 0x36d455e42278a82 0xbe4624833f0486 0x38341ce8047029a) (w 0x23840a48bd4909b 0x238469e8a0093df 0x27bc03a84c91626 0x37524f7c51310d6)))) (q (q (q (w 0xf441e684e305a2 0x1fec3f787a5136a 0x2cb42e4807100ea 0x222c4358b130992) (w 0x27bc28988f311ca 0x18640a68b9b109a 0x89c593484d9c1a 0x27be1b881aa844f)) (q (w 0x222c0ed8ec5109d 0x33941b381aa9523 0x46c73886b51522 0x237c58989ef1116) (w 0x213411385410a26 0x89e47b854911da 0x15261138ab111ed 0x89c0a68be111c5))) (q (q (w 0x152670688f70a92 0x23dc2a48b6511c5 0x23dc113cba3044e 0x23c039802c8a93) (w 0xb6105840d01fe 0x23e36883b10df1 0x365207fc40514a1 0x3e641a2484d8992)) (q (w 0x2af60948c1e9563 0x2c4e27285310a4d 0x30b2596c6391099 0x191c4c289c7209e) (w 0x1bea5eac6390cb2 0xd14549839d0b2e 0x27845ea88f297c3 0x1b24596881d1016)))))) (q (q (q (q (q (w 0x14ec0af848d12ee 0x33d2596c9211316 0x404c4794bd58812 0x30b63d28eb0981b) (w 0x262a650c43d0a5d 0x1efa672c96d1bee 0x25823dfc16102c6 0x16a466d4cf58ada)) (q (w 0x308456e8c0c99b7 0x33b475848d791ae 0x1bec42387a50e92 0x16a466a8935075e) (w 0x235c09b87bf0446 0x25dc44082f90caa 0x22842048df291af 0x1efc3a68b0912c2))) (q (q (w 0x336a3dfc2f9026e 0x8ac31e8c27176e 0x30367518343130a 0x235c4bf88f30f7e) (w 0x25b44bb82f90caa 0x195460647bf9102 0x5e4221904e91af 0x210407e8749101e)) (q (w 0x296437b8961108e 0xd0c4bf839d0c92 0x195432c88d70682 0x261432388568887) (w 0x14bc2cb84c913f2 0x196422186bb0d7a 0x235e26489f88887 0x303632c8647130a)))) (q (q (q (w 0x258407e84c913e1 0x110c09b8c0d14b2 0x262c48588f30b52 0x2b2c5b3897e8887) (w 0x17244c287f31d5a 0x29644b084c913f2 0x23cc2d48659181a 0x13ea221c98b0886)) (q (w 0x148c1a249f1957e 0x27e44c2823d09b6 0x196432486c90992 0x2d5442644db91e6) (w 0x25fc26486410b92 0x262c22185a909b6 0x136e07e81728887 0x33944bb87bf0885))) (q (q (w 0x24844b68b2d1102 0xd0c12886c88887 0x1fc3e3830102ae 0x1ac1234251810a) (w 0x2fda123c6310c5e 0x6ec0d047bf8582 0x6ee37680dd06b2 0x2cb636984631171)) (q (w 0x3a420d0c27b0341 0x15f42f386d30376 0x30b441441bb9d06 0x25ac31f86750d32) (w 0x19c40f68e4f125a 0xd9c331829f09ae 0x6ec4b886ed0dd2 0x179c369846308d2))))) (q (q (q (q (w 0x42be85e30976 0x15841ac81b88377 0x15f436984e71552 0x2e9432488e88373) (w 0x6e44b285e30d86 0x15f42f386d30dda 0xa240d941b98376 0x81435f41b3862e)) (q (w 0x640d041bb8406 0x80e3698e748343 0x9ee8138ceb04f9 0x10f413d838f0dd9) (w 0x3740cf80e10a5e 0x7940d082030026 0x1b4c741857d08d2 0x38638185b709d6))) (q (q (w 0x135a0cfc38f0de1 0x231c0d0c46308d2 0x1c0c2db857d0bd2 0x38427586d30376) (w 0x6ee6b186ec81c3 0x80e48080011205 0x98c12d86090451 0x25a432488ea84f7)) (q (w 0xd9c0bc87411976 0x2e8c36286ed12b2 0x21e407a807712e2 0x296c481889910b6) (w 0x1c0c36980e10afa 0x216218bc1eb03da 0x2e8c44b435980ee 0x2e8c43b45e9914a)))) (q (q (q (w 0x26dc4874b55910a 0x17a42d98b55160e 0x296c2df86ed06ce 0x7ac38186d30afa) (w 0x23aa18bc3170002 0x1c0c2f4c8c5172a 0x23da4dbc31701c2 0x23a2583c8dd172a)) (q (w 0x14f44fa8ba5972a 0x27d63818b071ade 0x418b80e102d6 0xb744b24317936e) (w 0x2d5216ec703110a 0x418b82dd091a 0x42f44317936e 0x1c0c070831703ca))) (q (q (w 0x3844608ba481c3 0x1b4c18b81e51796 0x2e5462e40e18e06 0x87c81383e6862f) (w 0x27d22f4ccd50716 0x2e8c46e49b78a26 0x22f462049f59182 0x26240bd8e8519aa)) (q (w 0x39b44d5873f084e 0x218c2c3870300ee 0x16cc442814303da 0x27d44db8ba30b7e) (w 0x22f652183e482f7 0x23a44d5c2f91a01 0x7946678fbb01aa 0x376a4fac17b136e))))))) (q (q (q (q (q (q (w 0x1b141ac8639099a 0x257c4b288590e06 0x50c0f689f5029a 0x5ee0bd8877136e) (w 0xba41accb3b067d 0x1c0c10f902707ca 0x231c66a82f90716 0x3d047dd42e9a012)) (q (w 0x221c2c385cd12b2 0xba418b8be31f7a 0xba60bd87032012 0x23a47748d511bb9) (w 0x1c0c0b08fd5071e 0x5ec4758301001a 0x21540958aa8862f 0x23ac4dbc4e50a62))) (q (q (w 0xc5c4748587168e 0x11c218bc2e902f6 0xe440f2848504da 0x14c477489b70b0e) (w 0x1c0c00c88c51182 0x5ec174831713eb 0x16e459b431781c2 0x1394298885519fe)) (q (w 0x3d047434b0792e2 0x215459b85b91626 0x38447584e50a62 0x27d418b88e90e06) (w 0xba60bd80e105d2 0x3843818db9160d 0xc5e5d182e902f6 0x5ec583cba312e1)))) (q (q (q (w 0xe2c2428d309627 0x121400d4b558e06 0x3d041a085b907aa 0x2e544db830102c2) (w 0x3ba45aa89f52032 0x1c0c18b8b130a62 0xba6174817b01c2 0x259218bc9a519a1)) (q (w 0x5847ea49f59bee 0x235617c88d51f76 0x5ec17489f512b1 0x38c1dd81a482f7) (w 0xc0427681610682 0x260c45f898885d3 0x27d60bc873f1016 0x192c4fa829b179d))) (q (q (w 0x14a42ec86f10cda 0x17442108f990b72 0x40643908b951bee 0x1bc4fa45d18e06) (w 0x14b4210864b04ca 0xf0c10985d90cda 0x1ad44a981bb0dd6 0xd0c1ea83d70ba2)) (q (w 0x37dc75183411faa 0x40641748721172a 0x313a0ddc0e10e06 0x1bb22e8c3d51502) (w 0x1af42e883c31802 0x1c0c5ca81bb0d6e 0xbfc19c88bc8377 0xf941b28a428673))))) (q (q (q (q (w 0x1afc31285f686cb 0x13645c246258a4e 0x97412d806f0c4a 0xf5c19e866d0536) (w 0x158c2ec8365204e 0x2e5437583c30dda 0x4dc07090190346 0xa8a0d1c7030672)) (q (w 0x149c1fd82131d72 0x1ad42e685d90dbe 0x218c2048c1286cb 0x5c43a289991306) (w 0x96c31c806f0787 0x1bc4336829b1656 0xf94813833d06ca 0x37dc0d186d51486))) (q (q (w 0x40643908b95118e 0xba40b181370e06 0x6ec07087032032 0x12cc25882ca8347) (w 0x176429383fb0022 0x421b2c5890b9a 0x149c2f184a70902 0x19ac39983c287af)) (q (w 0x18e41eb85b90022 0x9ea1ebcdf7194e 0x1c841eb827b8112 0x329c4ab43d786ca) (w 0x22413145cd8c72 0x3ab41e14625994e 0x22f62048cd08787 0x15a427a871307ed)))) (q (q (q (w 0x12445e980910856 0x19ac00884cd1826 0xf0c4c488bd1306 0x255448788a510c6) (w 0x1d444d2899904f6 0x5c43a0873f0e8a 0xf5c29185cd0e66 0xcfc1b28f430cc6)) (q (w 0x313c6b182a5046a 0xd9c1c783d507ba 0x6ec09b81630346 0x2354097872105d2) (w 0x1c0c80c8b95118e 0x467284f301c2 0x37dc46e8df702f6 0x6ee6fb88848347))) (q (q (w 0x269445e41a38346 0x1bc460986630f6a 0x25ac2ec80770812 0x195c363863912d2) (w 0x1c0c5ca86c51d9e 0x446288c710b6 0x5ec000887912e2 0x3544d5427b8346)) (q (w 0x3a2a174cccf1f76 0x3b3c19f82290602 0x174411a8bbd12e2 0xe3c1ea83dd189e) (w 0x40645ca82e904f6 0x13cc38181a3118a 0x23aa0d1c17b0002 0x68c0bd827b8002)))))) (q (q (q (q (q (w 0x2efc0d188f682f7 0x198c56c417b82f6 0x28444d286f109fa 0xba600d81328347) (w 0x23021b2c27b11d1 0x16f21e1c8c50002 0x7f46278c3502be 0x179c13685ed09ae)) (q (w 0x231c0f580e10e06 0x454b40e182f6 0x44b843d799f6 0x38429c88e909eb) (w 0x7ac2468703172a 0x21241e140e182f6 0x3860bd80e10b7b 0x5ac07084f305b9))) (q (q (w 0x9ea070c17b091a 0x3842c385bd172a 0xb760bd81eb0e06 0x16f45ca85e90cb9) (w 0x7ac38180e10b0e 0xb744ac45cd82f6 0x16f43818b950d1e 0x5ec0f580e10b0e)) (q (w 0x14e40af8d7085bb 0x2e5446385cd05ba 0x3842c3858d0b7a 0x386381817b03d6) (w 0x5ee29386b90c6d 0xb7630986b90a4d 0x16f625380170879 0x17363818d6711ed)))) (q (q (q (w 0x6c23883f91dd1 0x134c77a8a97002e 0x17462dc8e2e88e3 0x31642698ebb0149) (w 0xe3c6278d811392 0xfac40d8aad0322 0x2d4172808707da 0xba205ac1eb0e06)) (q (w 0x135c7a485870afa 0x14e405a81eb1742 0x1c0c2e682d9155a 0x53c1a987e685d3) (w 0x82433d80a91762 0xb44f083150dfa 0x1ecc4cc87590e4a 0x102422787bd0f6a))) (q (q (w 0x25944c588a51306 0x243c25d839d05de 0x18e43228863124a 0x1435986cd0c62) (w 0x1efc1528ba101c2 0xb241f68367155a 0x7ac38182d907d6 0x14ac6bc84210dd2)) (q (w 0x5647b584ed00de 0x12042cb8133019a 0x16247a485e7115e 0x359c07282e908e6) (w 0x2ab429c80b51742 0x7ac2e6870305b2 0x40c5378dee805b 0xbbc19787c70f12))))) (q (q (q (q (w 0xff400e87fd1552 0x36ac09b81590fca 0x14e4070802d0316 0xd9c55682771742) (w 0xb641f5839d07da 0x760f585cd0e06 0x1efc00e8ebb03ed 0x14e40f5870305b2)) (q (w 0x16dc0dc401d8b9a 0x7f446e8c4e805b 0x7ac3818d670a72 0xb46b3801d106e) (w 0x34a00ec5390e06 0x2445bf871509be 0x198c34e88290ea6 0x19d4116822f0dd6))) (q (q (w 0x4dc115817b1312 0x1a72048c98b0a5a 0x1bac4c486630cea 0x1f1419a40d39d02) (w 0x2294177809101a6 0x144b2892510c6 0x18e41ce852d026e 0x359c070890f05ba)) (q (w 0x158c24880b51742 0x9b42c38f570b1a 0xb341f384ab0976 0x117c2e6829507da) (w 0x16e40f585eb094e 0xd7c3818539003a 0x7dc01e8a4301ca 0x119c1f683e7003e)))) (q (q (q (w 0x5640ae85cd189e 0x1c0c2f584a70a5a 0x14e400e85b903d6 0xb643df825a8123) (w 0x24404281f7007a 0x5740ac88dd08ce 0x16e42f584a70a5a 0x14e40f585cd003a)) (q (w 0x16ea00ec7031ace 0x246296852b0ab2 0x2d62d2867b0df5 0x3ec0bc802509fd) (w 0x1fc450887fb0e92 0x5dc010817281a7 0x1c44648871702f7 0x6e63cd879f1372))) (q (q (w 0xaec17f8a430781 0x27920fbc3450686 0x13fc27d8049004a 0x38a14ac17302f2) (w 0x38e276830102c2 0x149a16ec6bd0a4d 0x245a174c3fb07fa 0x19a21a9c9190002)) (q (w 0x32021e0c7731032 0x191c47443e7898e 0x12a4173882e87db 0x16ec5dc81f308be) (w 0x8ec03384eb07b6 0x22ac7778e6500ba 0x30844cd8d670232 0xa5c17c815f0686)))))))) (q (q (q (q (q (q (q (w 0x5ac4ac8f0b02be 0x85c4744067891a 0x35fc14b81570f8e 0x23a2173c2f90646) (w 0x22ac25183430476 0xb9e17c82e70232 0x256c227cf9b12bd 0x24aa251c067091a)) (q (w 0xa5c09b88cf0716 0x132403382f90642 0x22aa033c48d12b6 0x128c033817d1836) (w 0x184a033c2f905ce 0x31fc4ac417d8c86 0xb9e1f687e102be 0x90c41682c90ed1))) (q (q (w 0x403c47443ed84e6 0x12344ad42e785ce 0x2162173c2e70947 0x3cac44b82d503b6) (w 0x301c2d483af13de 0x19c48086c90c72 0x19e128818f05ce 0x128c0338d8f1255)) (q (w 0x3e6c4ad406791d2 0x19c2a18f0b04a3 0x19e173895f02d6 0x113a251c21304b5) (w 0x19c0af895905ce 0x1c9a033c48d12b6 0x3540b342e7884e 0x3e6c4a2895e889f)))) (q (q (q (w 0x19c28985bf0a8e 0x24544fd895e8b9b 0x23a42e6895b0b66 0x17a63238e9a8b9b) (w 0x98476a80851609 0x3b5a32ec875047a 0x1cfc53789b513d2 0x19a607a81730e82)) (q (w 0x18ca34eca411335 0xf0a37ec201040a 0x206a1e1cba31bee 0x1f02389c2cd05aa) (w 0x1d4646887278c8e 0x3c00c86490f81 0x1c4c6a247bf802a 0x1d4430c86750c9a))) (q (q (w 0x37dc36488c90f7e 0x6400780150a76 0x8040cd8bba8e27 0x1c4c3e4419b84ee) (w 0x1c4e00a800f0032 0x23141e18f9b1191 0x1d4643488dd0e26 0x814100801520ad)) (q (w 0x1c4c3a888d10f82 0x3c00c886911ba 0xe9c3f24713802a 0x80400a8a4e8ea3) (w 0x367429547bf840a 0x14d4272815f0e7a 0x3564212844a8f8b 0x1f860788fb88f93))))) (q (q (q (q (w 0x188e117842b0c45 0x1f1a3f3c4df09f5 0x359c46280011c0a 0x5400780190e02) (w 0x1ff646e871310d2 0x2bc21e1c3c31191 0x2fb240dc20503fe 0x37ac796482d9446)) (q (w 0x22ae6908f709093 0x3c00c87270c61 0x2a7c1028201002a 0x231c53387ea918f) (w 0x231e2e487ef13c2 0x5400780190b52 0x36bc467c8dd0992 0x5400780190ea2))) (q (q (w 0x3e6c3f54751919e 0xe7426488c6919f 0x1f9446e8f7d0b52 0x231e00c8015001e) (w 0x237246acc4b0c6d 0x80400a854920ae 0x109c4688513040a 0x277c4d0851d0f8e)) (q (w 0x5400780190bf2 0x66c17387ea8403 0x233400a800f0032 0x3c00c89570402) (w 0x5243fe419b802a 0xb5a0cdc8c70336 0x22d2100c7370eee 0xb9e3a88205915a)))) (q (q (q (w 0x22d43808ecf1151 0x17023bbc8dd0ea2 0x200446048cd9a76 0x1212463c2e7118e) (w 0x107409587010722 0x6418385091a52 0x1394299816b001e 0x1074095850c91a3)) (q (w 0x1394468858f0b22 0x22d40b588c70a66 0x66c3e588dd0ea2 0x643bb82e7060e) (w 0x363a173c015001e 0xb9c43487778a76 0x640cd87cb11ba 0x1d4445a8015001e))) (q (q (w 0xb9e1d88cf68337 0x3bb20cdc5a90335 0x59429747519046 0x26945cc8b8690d3) (w 0xf0a45ac20b14de 0x26e46a7419b8336 0x231e54685fc8787 0x255a468c6ab0ac6)) (q (w 0x5400c800f0336 0x66e29b8526802b 0x1fac33987270141 0x1fbc4f082cf0df6) (w 0xffc2d484c90b92 0x191c5824727875e 0x1c9c6fb8f3892a7 0x54230846708da)))))) (q (q (q (q (q (w 0x18fc61785448e4f 0x544a987eb14ce 0x5ec01449a193c2 0x1c4643402982ee) (w 0x5dc0bd8c91065e 0x5ca3c5c7110f16 0x18ba4d5c78f0e8e 0x299c33987eb0c8e)) (q (w 0x541fd83ff0df6 0x1c9e39389569393 0xb5a4efc3b70fc9 0x3ec38a49e980ee) (w 0x1e9c21849f581d6 0x18bc16286888f4f 0x14cc2864a418c66 0x1f044a98956949f))) (q (q (w 0x3b3a4a9c9df002a 0x3ddc45c4a818e02 0xcfc3808dc10672 0x26845d7822b0d9a) (w 0x18fc7b189e10a8a 0x1fac1ce87c11502 0x277c5df8f3912a6 0x119c3938cab106e)) (q (w 0x16a400a846d08c2 0x32ac41b8bbf1e72 0x118423684670e4e 0x27243e04339802a) (w 0x13242e487ef13c2 0x3ce219cc3390b52 0x1c9c655833901c2 0x54230846d08ce)))) (q (q (q (w 0x14ac6b381648673 0xff41fd87050a6e 0x11b423387271956 0x16ec19c801508c2) (w 0x59600a846d08ce 0x5942978e4705d1 0x5419c83fd07f6 0x191c520416592ae)) (q (w 0x5423383fb07fe 0x119c0b28cfb119e 0xba600a846d08c2 0x119c0b2800119f5) (w 0x59600a846d08c2 0xce60a68647164d 0xba479c853d1d29 0x118423383f908da))) (q (q (w 0x5943e3801507fa 0x8f432741658f82 0x255a174c6370c5e 0x16e472b416582ca) (w 0x11b62db8e5688c3 0x31847ec804d19f1 0x15ac2b284c916ce 0x4743e5464f8812)) (q (w 0x56c3e547eb821a 0x1ec3e548b982ae 0x2143e5407b8102 0x40c54c48cf80fe) (w 0x254e5088a6f1c36 0x26862f882b51999 0xc9c7218e2d0a19 0x14f46af88d88a1b))))) (q (q (q (q (w 0x1adc36e83209393 0x26947da84f893bf 0x1c740ea4a819422 0x1f454d41d58276) (w 0x28960208a24951b 0x2a5e06584ad0181 0x167e2cf84bd15e9 0x1c411782b702ed)) (q (w 0x2a7e2728a4e9537 0x1394020803d149d 0x280e50188068083 0x293e7ea82ff04f9) (w 0x5da556c0711971 0x2f02029c07100a6 0x3740e24ad98866 0x1aac46340dd81aa))) (q (q (w 0x269423784fd06ce 0x12fc43941c59422 0x231e2db8e9090e7 0x62a0bec5f502f9) (w 0x4542854b138a82 0x3edc3f84b2b89d2 0x3641fd4b558ff6 0x3d4590403d807a)) (q (w 0x34843b840d985de 0x2e662d48e5c970b 0x27a5d2cba30405 0x171a04fc4630b16) (w 0xea47904bb193a2 0x132450188bc9783 0x2a1c1a34a038c76 0x187c30e822b0842)))) (q (q (q (w 0x5343218b268c3f 0x144c1018f9b1212 0x89c19c8e36950f 0x80e2898203150e) (w 0x2504113c4c91731 0x363c47d83af0c32 0xce610189030a66 0x1a9c528840309f1)) (q (w 0x28444f089c719ee 0xb4c16887f10fde 0x323c31f8da70b96 0x132433a8e5d0b4a) (w 0x5cc0388cd69283 0x1cfc25e817b02ee 0x286c2e485c51df6 0x2a1e2d4814113a2))) (q (q (w 0x16a432f8c3b1405 0x2cf42648c63111a 0x359c767886d120e 0x24044a888fb0e02) (w 0xce610189030672 0x32c2446cc8f150d 0x14ec7494447888e 0xfb45ed8768920f)) (q (w 0xe745cc43ed8a46 0x1aec3398a451407 0x8f41f688570c6a 0x23e41d4888c950f) (w 0x23f42998901150e 0x195c47d86471216 0xce4484890710da 0x3a4c26482031206))))))) (q (q (q (q (q (q (w 0x4aa101c3391212 0x343c689412b8016 0x21b63ae8d228673 0x22363c8880f15f5) (w 0x2412101c20311bd 0x24145d282031bee 0x78c2f642038406 0x23e62668d0691bf)) (q (w 0x210247dc42b08a1 0x223637b8847111a 0x8c247ec9cd0b95 0x1c459a490180a6) (w 0x14d4293490580ea 0x16a42e0490b89ca 0x14cc2728526939b 0x202c4f08f80950f))) (q (q (w 0x3c8c03c4afb8cea 0x19862d48660967b 0x18725d2c6a71f85 0x136435585270842) (w 0x273e4e78fc2979f 0x3aa25f1c0571e4d 0x100c5a14bed88be 0x115402684309687)) (q (w 0xa740524bf78896 0x17d43228f4e853b 0x30361db8e5c9803 0x14aa609c2e714a1) (w 0x5841a14c1b8872 0xc5c40f4c2d8602 0x30be5f6841c862f 0x396c2f980d507f5)))) (q (q (q (w 0x4c0954c35950e 0xfa669183e88257 0x34a224cc49914a1 0x13942998df1186a) (w 0x31060f185e49877 0x1f0a625c4bd1ac1 0x2afc5874c59920a 0x28443fd87250206)) (q (w 0x3bfc2854abf8fe2 0x3206164868898bb 0x19d431d83170d35 0x321e3208cf2862f) (w 0x77c0068117013d 0x17d43228194813f 0xb3c5db88be832b 0xc402d87c6976f))) (q (q (w 0xa445ce47c781aa 0x2e7612d829186aa 0x8f43238a4d15c9 0x8740ba4a4d842e) (w 0x21e407a88989957 0xe82481c9031963 0x2cd21d0c139027e 0x345265cc139027e)) (q (w 0x11642b94ccd8d56 0xb241a344598af2 0x29aa1a3c24317be 0x37c4cd457386aa) (w 0x266a06dc0db0ae6 0xd6c1af8a6b01aa 0xbe42fa80db0d7e 0x184414f8b4a81b7))))) (q (q (q (q (w 0x17d4121827d043e 0x17ea1adc0db0032 0xc921afc35b05f2 0xa7e10f8611053e) (w 0xd7c14f87dd04f9 0x6406d835b0c62 0x307a00cc2f90bea 0xa7a06dc223088a)) (q (w 0xbe42fa821f088a 0x17d41229062853f 0x2c143e0435b85f2 0x17d406d801906b6) (w 0xfe206dc01505f2 0x88c1adc6131076 0x18c4317824507f6 0x36c3df80190bea))) (q (q (w 0xd6c111816486bf 0x1a41a38bda86b7 0x17d41ad82450c66 0x36c3df801905f2) (w 0x641ad40db86be 0x3f42122c0150bea 0xe0c192435b8872 0xfe1fc803f19d2)) (q (w 0x9f401f8fc70c25 0x3ab437e8243053e 0x91400c82f90c66 0xfe2fa80db06b6) (w 0x4427586e10d7d 0x18442228415064a 0xbe41fd82230c26 0x17d41ad82450032)))) (q (q (q (w 0x6606d803f0866 0x3c0ff881b1cc1 0x36c1ad82450032 0x13ac586400f8bea) (w 0x191432188f68033 0x3202007c00f007f 0x48c0b240db896a 0x443c42238222)) (q (w 0x259214fc877048b 0x534475435f89ea 0x43c08f8466882b 0x15ec2c28ff289eb) (w 0x15e617f8a6c8ae7 0x5e22bdc1ed0ba1 0x19bc0cf458581ea 0xcbc8168330833f))) (q (q (w 0x27d426f896e8bf7 0x1d43ad875f0e12 0x10f4295464580e2 0x2bb2337c7991d46) (w 0x57c45c46e18b0e 0xf60ff803c8dfb 0x52a1bdc01506f5 0xe1c41a414b83b6)) (q (w 0x1c262c08ca8870f 0x1f8a3adc6ff1abd 0x13ac23647bf8dfe 0x1f8e37f89c888db) (w 0x11c240dc58d168d 0x194c1e0447189a2 0x20d60ad8dd68783 0x167a13bc2771699)))))) (q (q (q (q (q (w 0x102454044238846 0x22e628b893c8b3f 0x7da23ac4751e29 0x1dc47c41f794ea) (w 0x24f60a28a9a91f3 0x2f921f8c3f10f29 0x19045a945178a2e 0x71607e81c48f2b)) (q (w 0x2ca21dccc70875 0xaf606580c3057a 0x5924e4d0271489 0x9bc3f24a458022) (w 0x3032137c3fb07fa 0x44ae43fd8b52 0x51481d4a6d92d2 0x5ca53ac17902ee))) (q (q (w 0x1d40388c7b19ae 0x15943e1845d14ea 0x40ec5624a818ad6 0x29d403a80710e2e) (w 0x4c0b08ca08e2f 0x24ac000892c9537 0x2bb62cb8d2e958b 0x2c360ac815d0ff1)) (q (w 0xd2e1a6834b065d 0xd361d48f1b1f85 0x16342f6857f08e1 0x24145ae4b4783c6) (w 0x13442dc85e4969b 0xd9c0728c1696a7 0x2f2c3768e411266 0x3fb42cb86d30ab2)))) (q (q (q (w 0x14f42c6826d0bce 0x262437f8a631212 0x15664b5800112be 0x27543f181bf0f7d) (w 0x14f437f88af0ab2 0x25ac000895f1312 0x1efc242841c8ab3 0x17b409281bf126e)) (q (w 0x14f42c686ff0ab2 0x25ac000895f1312 0x44af89890fc6 0x38aa2accdf712d6) (w 0x1efe35a845f1cee 0x17aa2acc5591311 0x374a2f3c5e708fe 0x241447d490997a2))) (q (q (w 0x137c3e487c313ca 0x14547b948fb89ba 0x210c4e745158752 0xea440a88110f22) (w 0x2f4616a8aee939f 0x2f1650889a51789 0x29e651586ad14f1 0x20c230dc61b1459)) (q (w 0x22e45ae4a2d8992 0x137426f83f69173 0x21ca5efc4ff09f6 0x40ec6a44be589ba) (w 0x2a3e11e8a8e981b 0xeec8138a430945 0x26944f0843a8947 0x32861c087f10fde))))) (q (q (q (q (w 0xcba3ecc1490fb1 0x248e4dc89b51246 0x32a61d785a91b75 0x30a663c14f0e29) (w 0x138450e4cd18912 0xa1c5f844e18b32 0xb4c33383d30d46 0x1ec42498430850f)) (q (w 0x5b481d845108aa 0x1914355828a82db 0x124e0bc896f00ea 0x5e40bb813f2075) (w 0x326422e87c3120a 0x2fc625e85c8943b 0x325465a8c4b1439 0x133e08b84ce943b))) (q (q (w 0x312e15482850781 0x3fea66ac07508a9 0x393481e4cd7828a 0x19141064cdb94a2) (w 0x1a84142820099cb 0x80c48742018d32 0x120e24180a48407 0x80a487c9e51661)) (q (w 0x208c6cc4ceb8716 0x33e608a83fe99db 0x33ee2368461002d 0x1b4417a83b10e71) (w 0x3044489832685eb 0x244e68b8bde8e73 0x3932680cb171645 0x592698c9a31b86)))) (q (q (q (w 0x2f9c5d74d3b9836 0x34f6087816497cf 0x35262728aa910aa 0x3a926acc15d1835) (w 0x44c0b24d5f85f2 0x1a9c6dd4d61824a 0xdda6b1c5a11afa 0xcc4197834b055e)) (q (w 0xdde6fd8b92855f 0x35c60b1816102c9 0x3d126bcc75f0515 0x225a390c2030e42) (w 0x257a6bec8990002 0x69a6bfc96b0002 0x157c1b1850f172e 0x224a0d3c1cd0d6a))) (q (q (w 0x59c14b41cd8602 0x20b43c1436389d2 0xbb41b08313152a 0x1b643718feb0d7e) (w 0x2b822afc2030cd6 0x9cc6a386890972 0x19cc2d08882905b 0x14cc48c84c90142)) (q (w 0x220e2fa864317e6 0x190c4418a311221 0x224e18280189107 0x26ec5ed8feb04f2) (w 0x2ed4006800b1a72 0x8925cbc3530bea 0x19ac6c0c68904e6 0x2e5e2fa8b9708be))))))))) (q (q (q (q (q (q (q (q (w 0x2a126cac6431461 0x2bae2b186e315d6 0x1afc2af830300a1 0x81c10d87e509da) (w 0x22c46d8817d0db2 0x65426489171ff2 0x14ec6df8b971e9e 0x17d45f985bf0142)) (q (w 0x157e44183530c86 0xd413282cd1a89 0x1b66335860d0836 0x98c03785a91a69) (w 0x1b647578239057e 0x157c2008c63111e 0x2e5c264819515d6 0x16fc4588ff91b7e))) (q (q (w 0x190c2fa80a10ce6 0x21bc6ca8911122e 0x2fcc44183530a76 0x17d446588e08abf) (w 0x1b142af888306a6 0x14dc1a9455f8c86 0x157c48d86d98a7a 0xda4779455f97e6)) (q (w 0x220e03388768fcb 0x2dda458cb1f201d 0x20a440f87251422 0x3ab41f688b095d7) (w 0x190c2fa823d1e5e 0x2436264890c87db 0x17d40508b1f8ce6 0xfb44714b778c86)))) (q (q (q (w 0x2dde6ca8b770abe 0xb25cbc53711d9 0x2fca6ccc6ff0a6e 0x259a6cecb77172e) (w 0x1bfc4b34daf829a 0x44b34db9829a 0x150c59380671baf 0x190c6ce8bf3082a)) (q (w 0x10562af8b77001e 0x10525bbc53d11d9 0x22c21f6c55f07da 0xd1435d88570a46) (w 0x191c364823d067e 0x3ffc2048b10882b 0x158c7f1887b12b6 0x22c607e8c448abf))) (q (q (w 0x21f432085a91e55 0x22c46a2892a9b3b 0x16540d4855f1b3a 0x2ee433886ef0ac6) (w 0x80c16683d90522 0x66c6b88a4d194e 0x8f400a8b810a66 0x19cc1ce86c50d92)) (q (w 0x320425a846908be 0x3a8c09b86b90d66 0xb245ed88570d76 0x66e32383ed082a) (w 0x25a449686411091 0x284a2afcdaf029a 0xc2c18f8505051e 0xb3400a85470abe))))) (q (q (q (q (w 0x541ec82910dfe 0x1acc35d819b047a 0x320422f8bdb10ae 0x10541ce86730592) (w 0x191c1f686c50d92 0xa641ed80c68337 0xd54517428f9772 0x354147827d0452)) (q (w 0x98c02d8089160a 0x540cd8ca704ba 0x12e46a386c5047a 0x215c35d8ea31902) (w 0xfb420a82c917b6 0xe45c8419b8c8e 0x2a3c1318b0505d6 0x21d40bf818102b6))) (q (q (w 0x1aec751819b0cba 0x2f6c6a384b910ae 0x8f400a82c91902 0x66e20a86470d92) (w 0x98c01c80c305d5 0x5fc0c0903f151e 0x8f400a865d10ea 0x21e4481876c8073)) (q (w 0xb3420a839d029a 0x5fc0a6892c82ff 0x17a405f80bd01ba 0x2ee406a8a6b0452) (w 0x4dc5de816705d6 0x8f432386c507b2 0xe420a80150522 0x148c56384a70966)))) (q (q (q (w 0x191c364841500d2 0x2fe52a8d6a817b 0x2fc2ef8a5503e1 0xfec14789c90452) (w 0x2f4653825d0c4a 0x1b1411e80150072 0x12cc253845f082a 0x191c3648523158e)) (q (w 0x19040e0403980d2 0x1da44e18038817b 0xfb411e819b14fa 0x277448c40398c8e) (w 0x2484593853b122e 0x1d3467c830a817f 0x18d435d80d58472 0x19cc1668a8d0c5e))) (q (q (w 0x40a434c86a310a6 0x1e54686877281bb 0x5fe33382d10d1a 0x18d435d823f01a9) (w 0x5fc46986730c5e 0x1904490800501ba 0x12944f0851306a6 0x17243fa88230fde)) (q (w 0x316206ac4c90b42 0x2c0c05e84e1130e 0x138c25287f1134a 0x13242e487ef136a) (w 0x38e428e40bd8b42 0x2f4202856708ba 0x3542108d0b0896 0x1fcc4da84a51596)))))) (q (q (q (q (q (w 0x223c2d085c90fde 0x144c0a683531736 0x24840028647002a 0x13241f6891d0c82) (w 0xe432b891110de 0xe5c4cf8726817b 0x348455540d594aa 0x3dc4353903c81bb)) (q (w 0x11bc3cb896f1ffa 0x1e744f08a6f1422 0x15ac06e8d210f36 0x5fe20484c9150a) (w 0x2aac4b784df0e29 0x1c403a87a51422 0x172456687fb0fe2 0x1024264864102fe))) (q (q (w 0x141018ff902ff 0x21bc32b89111242 0x193a0c0c3ed123a 0x1eec40f86ef0cc6) (w 0x2a1440389a50ac6 0xc8410380e51096 0x1acc35d85ef1822 0x6041cb80d51e9e)) (q (w 0x245c2048c63111e 0x21bc05e89190a66 0x244432084c9017e 0x191c30c891b0cae) (w 0xfb448e8921000a 0x3a4c01c86d90072 0x14246f88c2e8073 0x134c2f640bd9876)))) (q (q (q (w 0x6062c686f0817f 0x31943a085630345 0x43c137419b82f2 0x2a7a0d1c4e51a26) (w 0x306c0d18ea7023e 0x68e272854107da 0x310a0e0c03911c1 0x37dc1b2428f8a7a)) (q (w 0x37dc47542998072 0xe41f682990a92 0xb266b88d3a8533 0x70400a815f0345) (w 0x26a46f882c88347 0xc0431343558b22 0x34a21eccd710592 0x14cc1aa43fb8b22))) (q (q (w 0x27bc101435589ca 0x1046f886e71696 0x2964471888b07b2 0x14cc272835518e6) (w 0xa1416b40419b82 0x3f643308f2d0772 0x1eac218867b016a 0x2d9c482870d0ef2)) (q (w 0x278456588231932 0x1dc03a80710e92 0x1fec3f787f30fea 0x19042d48ae9159a) (w 0x18641aac4090992 0x10447488e50a26 0x2a440c7404191de 0x2b341018b5500de))))) (q (q (q (q (w 0x238c2d48c290b92 0x102432084c90eee 0x14ec0af81a31106 0xfb4477804110d6) (w 0x2b22020c1c10072 0x69a0d1c5a9140a 0x16445e58a15091e 0x256448187010722)) (q (w 0x5920d3c0e5125a 0x6446d581570102 0x46c2a081db1626 0xf662cf89fc8383) (w 0xd9420ac54911d5 0x10601c83ed0082 0x23b21f6c9a51805 0xe601c82990082))) (q (q (w 0x17ea020c5cd12b1 0x344494299826e 0x34e422f8bc888df 0x12ce2fa8bdb0d12) (w 0x2872270c13b1699 0x163446f45059446 0x157e0a088f88a3b 0x190c2fa88cb0d89)) (q (w 0xbf408a83248b9b 0x189e183814c8bd3 0x193e27285330a11 0x8e470c82db20c9) (w 0x86439c465d84e6 0x17bc7838dac8cc3 0x27840508c7d1346 0xb4c339868d134a)))) (q (q (q (w 0x281c72e87f10fde 0x19042d083a90b92 0xe419480050992 0x191c52c88791102) (w 0x21c4749853d10f6 0x2b6a36cc8770cae 0x1b6443e874d8bea 0x21dc74980630c8e)) (q (w 0x191c52c8879029a 0x4940b246d990ee 0x11e23b4c3fb1352 0x30443bccc7d040e) (w 0x2844d289e10bde 0x19f433d87f10fde 0xdac72e85c90ce6 0x21f4264864110ca))) (q (q (w 0x19845cd83a90b42 0x14f41b3814d10f6 0x296474986d910f2 0xe41948005164e) (w 0x1034229414d8c8e 0x194456085fd0882 0x31f404789a30c82 0x2b2c4ae85ef015a)) (q (w 0x2844d289b513c2 0x1fc43f787f31b7a 0x1724339867d0cf6 0x258419480051cba) (w 0x168401c83a90992 0x1234749895b1e16 0x2b6323814d10ee 0x53605686571255))))))) (q (q (q (q (q (q (w 0x2c9c229c65710e1 0x2b632380ad029a 0xa7c4b385431d25 0x53605684f30002) (w 0x233a330c6411f65 0x35f209ace09026a 0x233c56b8a550ada 0x1b6600084f300de)) (q (w 0x1cc0268a11121d 0x2b5c3f886650cf6 0x28fc5b18b5f1b4e 0xb5420486410992) (w 0x8e46aa89c280e7 0x35f41cb81511ada 0x13cc36c80730ada 0x102432084c912da))) (q (q (w 0x546000813512d2 0x158c2b68c191af9 0x16a41ec46d989e6 0x19042648bf5040e) (w 0x1b64000813512d2 0x840268b3c90a7 0x2d8c56b8a8509be 0x1b644298d7d1fa6)) (q (w 0x1904204815110b6 0x1324279813512d2 0x357458541358002 0x1fec3d2879107a2) (w 0x216c04383a90b96 0x4d410184c9079e 0xea419480050c8e 0x432b892d0072)))) (q (q (q (w 0x2c520a8c0ad029a 0xff41b4885386de 0x5442b585650356 0x24b426481350406) (w 0xca4002800112da 0x195c05686470072 0x9140564135829a 0x32a443d4135826a)) (q (w 0x191c5c08e930a6e 0x1a9c494414d826a 0x3a4c29b887b029a 0x2e0405685cd10fa) (w 0x212a0a6c1350c8e 0x1bbc10386631cd2 0x1acc2f78c110ce6 0x10e411f8f4f0c6a))) (q (q (w 0x15b4432839701aa 0x1324320814d0ac6 0x14dc2e6887b10fa 0x2b43238e931702) (w 0xafc825414d826a 0x198c37783850732 0x1acc2f786731cd6 0x10e411f8f4f0c6a)) (q (w 0x5462fc86470016 0x4dc37d8ad1129d 0xea4293852b0b2e 0xafc32e8624848b) (w 0x1ef21ccc2390c8e 0x1896210844b1e32 0x8e432383990c6a 0xd9c1c280390752))))) (q (q (q (q (w 0x13242b186b30dde 0x189431943998cc6 0x18961b383850472 0xea43128b7d0ddd) (w 0x10242b183c70e26 0x198c1cc86410992 0x5442fc80390c8e 0x219420484c90c82)) (q (w 0x53405685630ada 0x54609a83c70e26 0x1a9440e89e11f85 0x253a1ccce6b0d32) (w 0x2024218879100aa 0x17bc3d585fd0cb6 0x19cc33d80a10ed6 0xca400286190732))) (q (q (w 0x54432084c90072 0x80c28986470812 0x15942b58881029a 0xff202ac135015a) (w 0x5466de86730992 0x15601c805510fa 0x191c02a8e5f10f5 0xc0c6f64055826a)) (q (w 0x53c08443038daa 0x1c944a7830f0626 0xbbc19480050f22 0x211c5d284f88213) (w 0xa9433981090fae 0xc0c5ab827d0c62 0x100467480cd09da 0x19ac5788db1040e)))) (q (q (q (w 0x53410186470072 0x17d402a8881015a 0x1c4c0ca81351802 0x16a443d414f878e) (w 0x3acc4238d990df6 0xa9434286730212 0xc0c5ab827d0c62 0x86c3f680cd09da)) (q (w 0x80c0568647040e 0x4d460085f51102 0xf1c38983a9032a 0x3420d41098072) (w 0x9f44a48630861f 0x36f443d431396ae 0xe147e1812d0ce6 0x211c27c88650d4e))) (q (q (w 0x1e243c88a1112a6 0x1b543ed822b1616 0x1fb401a831304f2 0x4240be8401061e) (w 0x17d46008195029e 0x1c4c09a84f30c8e 0x53410180ad078e 0x2c5a084c0550072)) (q (w 0xf642e088cd061a 0x8ac69b414f8812 0xc364a78b0b026e 0x82c630804d13c9) (w 0x167c4cc8b31130e 0x1e243c68a11134a 0x53c2cb85a5061a 0x19042648b630842)))))) (q (q (q (q (q (w 0x42443e83a90812 0xe40a68203015a 0x397c43d80551102 0x4d44838647026a) (w 0x15609a890708a6 0x23b2056c15d02c9 0x393c477410980aa 0x5362ae81ca826b)) (q (w 0x1ddc0a7cdd712b5 0x21aa186cb6504b2 0x19ec358430f80aa 0x23c35286cf0cfa) (w 0xca40028a350df6 0x1e744d2879b13c2 0x91e344824687b3 0x10c64ae8e1b1139))) (q (q (w 0x114e2c389d50bd9 0x5c00d872707ad 0xf5e2c485870022 0x422056c0ad1a5d) (w 0xfe2084c30f091a 0x193c6f8810f1ab2 0x80a312c4e51a52 0x564697437786ee)) (q (w 0x15447140ad815a 0x1ac663482028cbb 0x23a23f6cd8f0cb9 0x9ec02a87ed0a82) (w 0x197632e877700aa 0xe419486850965 0x197443544b38c86 0x154477465d80aa)))) (q (q (q (w 0x215e5a0817c8fdb 0xf2a190c3210405 0x36ac3934875854e 0x14ec6c681190e76) (w 0x190c5c0830e8e4f 0x1541b248838fda 0x190c1878883164e 0x15041b2430f8fda)) (q (w 0x4242d483d88fdb 0xe432e83a7061e 0x19741d383d107b3 0x164c0e348838072) (w 0x158c0268b629127 0x1f0400f814b00f2 0x1bc0c4815d02b2 0x169c46d48b183b6))) (q (q (w 0x22c45668ad711bf 0xda47fe87730e5a 0x22c626488f306ce 0x80c45883d90799) (w 0x76c4748727074e 0x282c16982d105aa 0x42419480051106 0xc3c01c80550cba)) (q (w 0x220e20488e887b3 0x1c9e0ed87270405 0xf6402a8883061d 0xa621ecc30f0c82) (w 0x1c5429587910eca 0x108402681010ff6 0x172c35784d909be 0x3f4c5b18a8515ae))))) (q (q (q (q (w 0x23a444588830ada 0x1430c84c90c82 0xc3c01c80550652 0x282a080c10907b2) (w 0x1e6c56482cd018a 0x165c25484b71436 0x10cc7198a87026e 0xec2c08d19006a)) (q (w 0x2e4c3128e3f1a26 0xf1c389810109ca 0x17e401c80550cba 0x3b9c657403b861e) (w 0x278441187f11616 0x1f343e98a110f22 0x306c26c84fd0fae 0x1f041e4859702ba))) (q (q (w 0x42c08b8203015a 0x11c5b6888b0232 0x23a444184c90c82 0xe4194800511e6) (w 0xc3c1e3871300aa 0x1974084803b01ca 0x43c6ac81648203 0xec08084e5023e)) (q (w 0xd942fc84148077 0xee18780550076 0x15401d853b0fd9 0x2aca01dc05510d6) (w 0x446b9405593a2 0x4061d48d628023 0x1f02084c9ff0c01 0x289476442999d26)))) (q (q (q (w 0x2cac14c8ca50252 0x2a1c617864e8533 0x3a4c20a430f8016 0xa6418783d98c86) (w 0xf62187c6c90c86 0x1b2414c830f0872 0xc3e21c86348533 0xa661018d6f0531)) (q (w 0x32406182930149 0xf6600b8a448527 0x5bc39f8a1b11c5 0x16c0f88037043a) (w 0x5942cb84a9096e 0x3940948c35026e 0x23ac1ec850d1c66 0x15242c0858f0dce))) (q (q (w 0xec6c7858702d6 0x2fcc20f80391d26 0xde36480150d8e 0xdc2a484e511d5) (w 0x80c5f982991d26 0x4060a48100806f 0xde14c8591006d 0x5be474835511dd)) (q (w 0xec002861911da 0x144c32183291d26 0xa1c672421d8072 0x28444d2859f1046) (w 0x1fd40698ad70f4a 0x2c8c26487fb0fe2 0x23b447188e91106 0x872143c329000a)))))))) (q (q (q (q (q (q (w 0x12fc606421d806e 0x3a4c10e83648533 0x6c1ec421d806e 0x2fe0f180be8037) (w 0x2fc2bf85d10035 0x134c62040bf83c6 0x11c67186f087b3 0x1bfc2fe87a30cc6)) (q (w 0x124c2b186ab0e8e 0x28444d284ff09fa 0x18e401c8329000a 0x220c01d88e3043a) (w 0x3a4c474864311de 0x1d045b54415806e 0x5ac26fc501082a 0xdc01d88e90072))) (q (q (w 0x157c427450d9d26 0x18e401c850d03c6 0xdc441803b043a 0x1436749864311de) (w 0x1ed416180e50829 0xec10e86391ba6 0x190c47780371106 0xb0e28682031d26)) (q (w 0x1ed425f8fd90895 0x163405f4415903e 0xb0c427850d8dfe 0x5ac26f8e93043a) (w 0xdc01d88e90072 0x3a4c01b83651d26 0x3a4c01b8364843b 0x137e32088ee8587)))) (q (q (q (w 0x1f0c2a4c67b1cb9 0x2bb4566455f9a46 0x4ec63d8905003e 0x32422bfc329000a) (w 0x341c48280eb1356 0x15fa075c329000a 0x13242af80eb026e 0x11c441856b0aca)) (q (w 0x23b447988e311d2 0x5400284df050e 0xec01b832911de 0x1bfc16180391d26) (w 0x23b201bc21d0d86 0x1bfc01b803902a2 0x363c749821d0d86 0x190c2fa8856806f))) (q (q (w 0x151c37f8dbe81d7 0xdc0a8c03b02d6 0x14dc2e688ec843b 0x87601b8203043a) (w 0x1eda143cb97006d 0xec0a2807100ae 0x5d2161c0390752 0x3f0a0bac4550532)) (q (w 0xa2c35285ef180a 0x211c0ba80750c8a 0x1e3c3c889a50e8e 0x1430c83330f12) (w 0xea432084090652 0x31bc569428b8842 0x25bc35786a709b2 0x1864145813702da))))) (q (q (q (q (w 0x10242898329000a 0x5b621083a90c82 0xa2e01d81410071 0x1abc3538269065d) (w 0x29fc83542698752 0xa2c13484fd01ca 0x18cc31a86bb0ce6 0x10240b5816d0456)) (q (w 0x80c323803b0072 0xdc29b82c30842 0x5d43548fe482db 0xca40028333065e) (w 0x1d244f0828b1922 0x5b43eb87cd0f22 0xec20485130c32 0xb0c01c83a90c82))) (q (q (w 0x5ac835849282db 0x28443de87490812 0x30420bac7b5134a 0x3547a785ef18ce) (w 0x1ed44d28175072e 0xe42048329000a 0xdc29b86410076 0x319a0bac2030c8e)) (q (w 0x8fc7a782610bde 0x324438e89d284d3 0x1e443a483d1079a 0x226c4b787d70f4a) (w 0x5ac194800520d6 0x1e94577428b92ee 0x9a416688090533 0x279414580d5151a)))) (q (q (q (w 0x1bc03884c5097e 0x21742288b671a16 0xea40ba8dd302da 0xe432082870c8e) (w 0x24bc4bb82030076 0x14dc4b9895b0812 0x53c06ac21d006e 0x403188ea82db)) (q (w 0x35606a816d0dfe 0x3544ad89fb11d1 0x24bc29b892c81ab 0xdc5bb80d482db) (w 0x59411f87da82eb 0x2b7409481151822 0xc2a10ece190616 0xb3416d876d01ca))) (q (q (w 0x17bc1f6879c84d3 0x1b9c35f83cd1df2 0x45452b89df06ce 0x2a340b282fd09d2) (w 0x874103821704d2 0x21743a6871f0c82 0x191c36283a91e52 0x2324279820302ea)) (q (w 0x14cc4b38149125e 0xec01b80d50a7a 0x191c47640d58072 0x5d606a83c71e62) (w 0x36fc00a8063110d 0x5d410180d50e0a 0x36540b74063806e 0x1430c88eb0a66)))))) (q (q (q (q (q (w 0xdc01d80390652 0x132463140d580c6 0x225432b80d482df 0x2e6c10140d58072) (w 0x5ac289854702eb 0x18c2df80370076 0x1a441738378843b 0x2bbc6a982d105a6)) (q (w 0x1fcc20187a51596 0x34043d8845d0ff6 0x1454087171646 0x2d42648c8f0652) (w 0x51411942698752 0x29443b3834b065a 0x32d416882d308ba 0x1e8c3fd8aef079a))) (q (q (w 0x2d413487470e92 0xca400289b913c2 0x1722134c3a9191e 0x1fbc38b8cb5191a) (w 0x323c26482690e7e 0xca400288f311d2 0xe401d86190752 0x80c5cd88e300c6)) (q (w 0xa1e10e80d50352 0x2841ff823f061d 0x165c50f428b8c8e 0x16c0bc8d370e7e) (w 0x8fc21c826300de 0x88c7a785468587 0x29540b2430f824e 0x18cc1318f650872)))) (q (q (q (w 0x8e415f8685194e 0x1b2076c30f01da 0x35043b684b9026e 0xea416182cd04a6) (w 0x88c2a38397063e 0x18a453f80e5024e 0x19cc07686bb0c56 0x16fc01b816b0072)) (q (w 0x18c14386470406 0xa2c2a342538076 0x5ac09381230222 0x16fc01b82030076) (w 0x28435d8a7f00c6 0x191c101806304a6 0xd5449540a1850e 0x28449689310a66))) (q (q (w 0xe419480050c32 0x35403180370076 0x3b46de40a1843a 0xdc01d816b0bea) (w 0x191c10180630b7e 0x42050c0a1050e 0x27846954011802e 0xe401d8063136a)) (q (w 0x241200bc0d511c6 0x1cfc4e2817701ce 0xca400287c3002e 0x23cc01c803b0292) (w 0x37a200bc0a11116 0x402073c5990ace 0x108c07380170ade 0xe40a488e31116))))) (q (w 0x18c01d80d50142 0x1004223401791d6 0x5e46f284ff11de 0x1fd43a48a111046) (w 0x132459187fb0fe2 0x222c07b80630ada 0x14cc474803b0142 0xbc037002e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(1,124807321936022),(2,1491011),(3,2398355985746165415956),(4,1040430480170344473),(7,127008962437301),(8,981900731069595794),(10,163),(11,136904701182004),(12,124259512541362),(13,14631420108),(14,123709488111769),(19,762601289780547599211818008582),(20,693277252043390531742139072530),(22,1153045214363582679),(27,136904701575220),(28,16711999542),(29,16711999512),(30,896314743211597958),(31,15638257893),(32,1121513969188003924),(35,100066832949311),(37,3468280653922062213140),(39,1288081174635429895),(40,8818584112559025389730),(41,153934245339143),(42,33551270586028712775786518),(46,7969961814377993674887),(49,136904700592180),(51,1121512867729973332),(57,32040260898990309553741841),(61,7895895594564756512854),(71,210013029621815),(72,8265114240752717185174),(73,8560329707621518287023),(74,47193029724323313617874886896212115460),(79,1013422626637553797),(80,136904701091892),(81,8117382636884228022420),(84,47522051017481406482645613344060481540),(85,75566055071188231870718099),(86,69823657410009289765101700),(90,210013231112254),(91,68916889204256288200212637),(92,33249297426094277888819238),(94,5050884559675143507675616865042594),(95,77379554481080116186423441),(103,56494339993988603185526910993064755220),(105,1589821251701121029),(106,136904701386804),(108,19647332235249081842376729),(109,16040845503),(110,792313665255959397658694000693),(112,15101075639),(113,968374535534575763),(115,436899197472710678),(117,1121523316177871012),(119,1842030526073356337),(127,2150185509078721655943255445323820),(131,9445723863772801810592),(132,70126220370310293174542361),(149,810733705035423879),(150,1126036811141316765),(151,954862087519273109),(154,9445854489054595580004),(165,8117414155484079988869),(166,552187755378171936426568073356),(167,123159665344608),(168,9187519006129925046484),(170,14094443003379419758654),(178,9798992004),(182,9187455935386055524416),(183,436895897662758937),(186,14295474228),(189,153933305790469),(190,1121523316177797284),(191,2150185511194600081174539461140500),(192,1153051262079959197),(202,127008962355369),(205,5192762355425396866640459671437320),(207,1153042464644800685),(208,14698553488),(209,53331683188784),(211,5050884556651352930811843854204949),(213,53330676514869),(214,8486204891529061244949),(216,11806335077677747380245),(217,762656900146834892375619485716),(220,1012731970867714610003559235590),(221,123709487775768),(224,9187437916043837907089),(225,8301904127414055993492),(226,8458398696517618137968984505884697),(227,66498963579883003948712076),(230,66196437080656958865965203),(234,435607954788752551008007783661828038647814),(236,9445723857174792601762),(250,869295345343258793),(251,824256049930616982),(252,140752723869884),(253,71335183677961896250147013),(254,9445746394416463446176),(256,7464199112992829002551229451452432),(257,1474612),(258,10939269172),(262,1315079681447600132),(263,1315106069726666756),(273,99516339626118),(274,71335183677961894102401192),(275,7382769726),(276,1026919682631049348),(280,1324087980348203014),(281,1324114368627269638),(290,534855084482612849236295213109),(291,70126220951337323644436648),(292,1035923583082487942),(293,1035927981732978822),(296,1008922871676461140),(300,136904298733721),(308,562164084493380457711943934908053579857945),(309,1396198901975277621),(310,9445746396616225054880),(311,534855082711522775972787028022),(312,1806001728584532012),(315,77379259211559602268479641),(317,14362673237),(318,102266259734690),(320,11807303351597028188180),(327,136904298897601),(328,105016045478050),(329,515044717463179285298995593348),(330,6896712543703496560642099014475796),(331,100617461874836),(332,238048629940272),(334,918838238302544004),(335,117661972496408),(341,1288081173763186710),(343,6287809439765410196378455652925462),(346,13208337187768711503919),(347,1265541735216627734),(348,16644866153),(350,62871743399174749788635270),(356,69823436044574058253271172),(359,210013633888321),(366,999917878962077875),(371,210014103363639),(372,74962182506742967994728631),(373,105565935509648),(378,1878034033922203674),(379,1396163717401862163),(385,1040457422098358419),(386,837769598330101906),(388,14906410421716555120693),(389,815247201408401556),(390,136902150922336),(393,4706091024656509155776789665300616),(395,486445391383396400),(400,103366039601204),(412,4624924244112600478662396315099268),(419,70126220964835477874401430),(421,1396149423549374486),(422,549499632041295927),(425,117661972742198),(427,1044961022799356068),(428,77378373754336014643904687),(429,8560329705974398378119),(431,16644751572),(432,100067639189659),(433,529902719899387494013621928070),(434,14363033768),(441,14905446628856040898589),(443,65289927318511755197464628),(444,32038784983802034472189980),(445,1040457420957458601),(446,869298643609600157),(448,23623114769),(450,103915527094429),(451,869294245831614633),(452,70125593671962976278880422),(457,210013633830977),(460,272379453477290930344504598583),(461,7084410015749225414812),(463,8560158547195238596744),(464,262463238002884740209696759812),(469,2150158270771006118245676999983148),(479,12886466742),(480,4021840609816753848364),(481,1860022383923314713),(482,12819284141),(484,292764215905984532),(487,436899745752399889),(491,1013431426824650817),(492,68010268698602297154052241),(499,13577299091390624178253),(500,119696643127111071736283165),(503,548888),(504,51177306289150289321057413483997577222),(507,32039855016569794759639046),(508,887298196832829572),(509,1121514519010713748),(510,60479649742903),(522,1873556825593995332),(524,125358554316997),(525,116561924366468),(526,125358017388676),(527,1026939476591943827),(529,53332153065494),(532,9445723863771056963741),(535,1855543526864781392),(536,762639980793634386975482355762),(538,8191327264457945718919),(539,69823804943402543954854023),(541,945893788249353914594907111460),(542,126457663250566),(543,13171245513746675957780),(545,7181353014),(546,8560320698774942154901),(550,30528513252088372059619348),(551,963853893275656326),(553,9445759910163886284960),(555,1567305453124837404),(556,1567305453124878364),(558,15053020595190753755202),(560,8302007728900404797575),(562,9261089778303346426006),(563,932334193106534532),(565,304565289076457720656460890156),(566,1013430327178879111),(567,68312389450507019835834501),(568,8302016736099591921748),(570,262471399174598938578800623644),(572,59152755433121046056936128967443071012),(574,125358352932996),(577,941346890590560388),(578,140751247286460),(581,130307430523052),(582,16711950489),(583,15906668685),(585,484618588364569441975596128628288545562644),(586,1477237858758156356),(587,123160269398222),(588,2150158271677700482952799449350159),(589,32040297616812779986280454),(590,8412728726289265606860),(592,108211847831768195333365839),(593,477902588124312915239213531269),(594,27716673615),(601,616566381405268553923558801576),(615,65287897924442826694860933),(621,1261054628464893974),(624,2150098843603716468584700197396489),(625,1540282755445891091),(631,9224371956933029240979),(632,75566202636138020875944087),(634,7859245309593845407878),(640,756690509506453525),(642,129667624807785148856156185),(646,9187491977385200558225),(650,272378244514550809818235854870),(651,881516675039932465394288345092),(653,14905446644799228059701),(654,9445746394416664518801),(658,14966907031),(674,1860043827621642278),(676,436900846270799934),(679,124825354434387696456769540),(682,126035018123768025208995866),(684,126458937974886),(686,122608030015634),(687,980480551227314683644918382654),(697,1013431426489106600),(700,860288146155643045),(701,77379554463065167384551569),(706,1261037034668236808),(718,193520556793885),(721,1819630178432196668),(725,127005673390167),(726,42539859947085276503592313269042782261),(728,136355348324452),(734,1035947775090065607),(744,77379554463065167384281233),(755,9445746397715736666272),(756,959370086870974611),(761,1121518367436087446),(763,15436906723),(765,93702598165046504173256710),(769,77379554481078466382405785),(775,6235720159176139391109),(781,945889556972060246200029601814),(783,59487334344221021694586083048166318178),(784,11474370266987869544486),(785,13208364209916567019527),(787,127003794268213),(790,27649646679),(802,102769504914180969685262345),(807,1121517267924459716),(808,32946955232168386186657838),(811,136904701386921),(813,32644834507279763107266628),(815,67077122302032),(816,15385431333716292763733),(820,31133049881308641494245398),(823,534855084482648918173072826518),(824,130307430383788),(827,196819494387791),(828,995408780232728640),(835,16040902862),(836,16040706222),(837,9445854485206171025560),(839,14228455511),(843,3468379737509561810964),(846,7121267470700840763542),(856,7221379674950059629081201264328756),(875,1017933926738911410),(876,529893046943168947004900089941),(880,123709890871380),(889,15938455307377982300208),(894,824242854582845526),(900,986405429537153177),(901,170427993604121),(902,1769950938648330244),(903,6715317457704702353462),(904,3449113),(906,1823994134176776196),(908,1116985626589282441),(909,1751958533056086060),(910,122414069709916001290829830),(912,954862087518232597),(913,153935184863237),(914,3547445),(915,75263565078111625100664884),(918,3318025),(919,9261292469426790768844),(920,3318029),(921,136349105725449),(923,1769972931565568044),(924,70126147123832480853303460),(925,7969808679346279424133),(926,999917329071923353),(929,2629913),(931,3514649),(932,3547417),(933,3800452653287429603345),(934,636371306413650315470070784169),(935,126454038601752),(936,8620296459796363778001112220139586),(937,3547421),(938,3383583),(940,3547423),(941,1121522216397873300),(942,3252517),(945,3252519),(948,9187451444438664192134),(949,14499618272979467206722),(950,2398355979149095649300),(951,262472305979671133941301526556),(952,1819512527466643500),(953,1842030525603495980),(955,136903627645081),(956,4259926922427281470161473885128972321027473454),(959,11363577184513824161817),(960,123709488275604),(962,51177427936563469212387987540404125700),(963,549486988798468121),(965,8539156906375245416729863998611478),(968,3547447),(969,14942340130748496445506),(970,8276169015705129729179693307510850),(971,11363649248705133256724),(972,968374537145360519),(978,3547457),(979,14352026303792258015238),(980,3252551),(982,3318087),(983,3318109),(988,968391031027835033),(989,3514697),(991,9261301474976778084557),(992,92368775725188),(993,14610298737421724516418),(994,8486470664936548933766),(995,954846144130785364),(996,108210962388052657274740804),(997,963850593599782998),(999,1117016417277452433),(1000,3449173),(1002,3514709),(1004,1445703312832929799),(1005,1044962122310992038),(1006,131403921899695),(1007,15237834820797416063063),(1008,14647097636781151133702),(1009,136904298897556),(1010,11363577191111498047513),(1011,1531274456545263635),(1013,7896021699202881994838),(1019,6752314572629116993681),(1020,1008886589873487968),(1022,1335320),(1024,46732935602201),(1025,3449189),(1026,3481957),(1029,3383655),(1031,3449191),(1032,3481959),(1035,61146597424320121493350984781901717548),(1037,123708011462813),(1041,3481969),(1042,972865490711134341),(1045,1860053722890649650),(1046,8818336395886077386897),(1047,4422080338314117699579800034803847),(1048,30528956037008634526974032),(1049,83572548050968),(1050,7969961814378463568007),(1051,136354073264332),(1052,7268841412844082880644),(1053,8560320698775009263749),(1054,8302025731202809610400),(1060,4058752123908024418352),(1061,13134550210374361849892),(1062,202317321011297),(1064,129757070459037),(1065,2251609936497299061378097418289205),(1066,123709488275589),(1075,197370525311070),(1076,549710364954037452123342520454),(1078,10810269462086988431426),(1081,32040076413534074168688668),(1082,11806208975238779494439),(1089,116559507660869),(1092,2398346975800010866710),(1094,36876296250373396186456102),(1097,65894021054729772913016972),(1098,712759),(1105,69521204589670400355795111),(1107,636366469308212113727013699720),(1109,262472608284849956900842233900),(1110,12953346100),(1111,1153040266158547149),(1113,15053034108739421585474),(1114,126034501659974902866935813),(1115,210021687181415),(1116,6936846556150166541254919729627140),(1117,1031424932129874068),(1118,13134568226422474448981),(1119,196819494412358),(1121,1035946675980648595),(1123,1013430327178879126),(1125,77682671420237205743247529),(1126,29319919527918515213860884),(1127,7895967656007152246870),(1128,881490686160090293602974588996),(1129,4058752123909970722864),(1130,911193692718942752470245113936),(1131,67077122302046),(1132,9445759910163886284948),(1133,123314344747336099095494722),(1135,123314344747337199144050754),(1139,972894629648474259),(1146,2398346971949840891912),(1149,32704756601788517444756623521200286777454201348100),(1150,3579082725447514112020),(1151,959359089875525766),(1152,10847946552926781366297),(1154,1787965337627672585),(1156,31434580179776469695864840),(1157,999917329072046233),(1158,7382769729),(1161,871612550262721600382352654342),(1162,6912983127),(1169,15237402456538739040278),(1179,9445723876418863530172),(1182,463901001544572935),(1184,262474421747438423178908016702),(1186,1121523315305513044),(1187,9445602261083559796881),(1190,824258248953725061),(1191,1396151622304178198),(1192,6913007681),(1195,136349240836228),(1201,7969714099905612619911),(1207,1531279404348096532),(1212,12544240880419607060505),(1216,12618009843414642122777),(1222,136351656370261),(1223,175926223011895),(1224,126456722956352),(1225,12618036870511105556559),(1226,75567014373941497767108661),(1227,2892057),(1228,3481929),(1229,104465887043734),(1230,7896161312440799387797),(1232,108210667240147478123126831),(1233,210013029818430),(1234,3416421),(1235,3023205),(1236,118761551274131),(1238,51682885181447),(1239,1261037034399662085),(1240,11363577188362316300313),(1241,11363577188362450542617),(1242,3383639),(1243,68010010412640273331060882),(1244,3383607),(1245,69823731201487537983512728),(1246,2287643992258225815572),(1247,3136225745947647483926),(1248,968391028141875336),(1249,1071984270166614182),(1250,1261055728110739476),(1251,210014909030462),(1253,7121267469051774681250),(1254,193520556802128),(1255,1616852743728062486),(1256,1589822349669490710),(1258,9445759910163886285009),(1259,28412966764657727714304022),(1260,1031444175731146949),(1261,1396149973036736534),(1264,3383679),(1265,1720475674110312499),(1266,32039670540121858879045636),(1267,10330559503190271901704),(1268,91880723694654925561864201),(1269,141303955062848),(1270,13208364209916567396422),(1271,53330676457501),(1272,102770058275970783923052564),(1273,2398355985748044693540),(1274,14942245541958624911366),(1275,3137889),(1276,549495785898360912),(1279,124830151204845509595815961),(1280,226505905651792),(1281,105010743222352),(1284,1855543526596149296),(1285,92368640942129),(1286,727993369899632172668559736852),(1287,13134550210373355077668),(1288,3416405),(1291,228704928890960),(1292,187473242849360),(1293,1860038327513047062),(1296,194071185047614),(1297,3514721),(1298,990910679572848773),(1299,1932097572764876880),(1300,1724931989905834064),(1301,25692699239112873404039188),(1302,3726679203736405581906),(1304,16712007873),(1305,67076719509569),(1306,1720442134173589559),(1307,3137857),(1308,3579060199205053530137),(1309,495447640419844144),(1310,292766964819312678),(1311,193520556802065),(1312,1044962122311254214),(1313,869296994543542434),(1315,11363577185613537116185),(1316,3137905),(1317,762659319474357768217977626628),(1319,7121267466852751392918),(1320,262470492037476332793191841836),(1321,824256599686299783),(1322,12147990675),(1323,117110606307475),(1324,136904768676053),(1325,1153058958325850293),(1326,990910129817165977),(1327,124258908332187),(1328,855784545856987271),(1329,140751784026269),(1330,9445723861023284641954),(1331,210013633888318),(1332,972894631594533012),(1334,125358688600164),(1335,3416373),(1336,2213848007114865426452),(1337,2793781),(1338,123622995615119366364012552),(1339,2924885),(1340,257522056684620191652699734036),(1341,515041393876433066745964642444),(1344,5679337161630678822224830147256345),(1345,1657384043480096815),(1346,3579082728199984545812),(1348,2213857015963387609108),(1349,2213847999418284015624),(1353,8191327264456335212694),(1354,999920078253867162),(1355,7637744768020833730696),(1356,1531270607113969684),(1357,69521425950599287018021011),(1358,13577299093589848334373),(1360,140752253313133),(1361,1860038328989499414),(1362,1589875678131183638),(1363,2695449),(1364,1013428677710069908),(1365,1819630178432196661),(1366,18790686727),(1367,66498779238544706290983045),(1368,8486430124843791212694),(1370,1396151622304153638),(1371,226503757905980),(1372,71637267518359673010102420),(1373,7969714102104837128325),(1374,1031441424804364421),(1375,13023838211936069525533),(1377,8560320691076750287017),(1378,117661972824128),(1380,21475369008),(1381,3449161),(1382,3837359668177857445896),(1383,869295345141883030),(1386,382841706145816601),(1387,3837359667078345818120),(1388,8523409190731657134287),(1390,103915996954786),(1391,194071990353982),(1392,62870636653085369849487502),(1393,1387141674270367780),(1394,100617461989524),(1395,108210298305266000844955695),(1396,23623114832),(1397,13614079969752927993876),(1399,175926222970928),(1401,3514711),(1402,3579091736498750930966),(1403,180871340654600),(1404,4058770141607484588068),(1405,1860043827621445694),(1406,2109620688359891957056469400207368),(1407,1396149973036736550),(1408,8449599696438547349637),(1411,123709421166678),(1412,100617461932165),(1413,1396151622304178214),(1414,8265109703064537825376),(1415,12544222866021097578525),(1416,3394583752915957235732),(1420,3579091739246523301948),(1421,1026926273861558336),(1422,74959156637158852818255925),(1423,16039813185),(1424,2398355985748044693524),(1425,23623114844),(1426,9445764411011915595933),(1427,136904768659609),(1428,1441187619047702545),(1429,990910679572979859),(1430,140752790978779),(1431,193520556818449),(1432,1531279404817883218),(1433,574455261395439747099699593254),(1434,1787965337157812228),(1435,5192863903082941439330059896127640),(1436,391843407708004377),(1437,1153027620096827559),(1439,1026920776303419446),(1441,1531277205324841037),(1442,292764215704682534),(1443,77379554463065164028715092),(1444,1531305793096949828),(1445,103366375415972),(1446,262463237744553761984097697801),(1447,881479806750249125659288428580),(1448,3837386689774413602854),(1449,68010194893611054184792209),(1451,1040433780048076967),(1452,154485746286640),(1453,1477237858892300356),(1454,1783483730447679532),(1456,1589827848435712068),(1458,136903493427353),(1459,1477236208819634246),(1460,71637267518373420260819076),(1462,3579051200253008257044),(1463,436899747094626324),(1464,2531609),(1465,2924873),(1466,136354274648270),(1468,15384967400829044949012),(1469,103366375415941),(1471,14905446626656480772125),(1472,136904768675993),(1473,3394583760612538630164),(1474,262472608284849956900372332588),(1475,11363649242107861958661),(1476,1396146124410372121),(1477,911155304527552617932852166684),(1478,6752269527285920596103),(1479,68010194893611054185111712),(1481,972895731307806868),(1482,9445602261084029599904),(1484,60479649742910),(1486,57733181517058012800630920),(1487,15436415081),(1488,1013416031178530976),(1489,16711950549),(1491,7822122132367738052740),(1492,140754200305879),(1493,140749636509869),(1494,1477237857079926792),(1495,210014909030494),(1496,29319919527915765226725398),(1497,4058752122259763609648),(1498,574473397570472581673432449156),(1499,463926293265170497),(1500,12886466733),(1501,1121523316177813670),(1503,136904298913985),(1504,3800484194427941085222),(1505,1013430327178879174),(1506,15385052987366054330388),(1507,1117010917370028164),(1510,11363577191111229612061),(1511,886432171481282662989499785299),(1512,175926222970897),(1513,31435023104297871358459912),(1514,1603340298196131925),(1515,109413689344135),(1516,9150431837907345137798),(1518,21476384833),(1519,102762605791365006471888902),(1520,115460385735011465050636398),(1521,32039153918684608174850087),(1522,262472305979648618692279287836),(1523,14094924818162213699654),(1524,4058770142156972343376),(1525,1153058956178202789),(1526,15034212557),(1527,945889561695021247652740915262),(1528,193520556818511),(1529,136904701681880),(1530,99516809453721),(1531,812187197062890234389511913540),(1532,13208337187768711438383),(1533,102768140246985460593344580),(1534,1126026365982359730),(1535,500952138407050589125126819663954776915988),(1536,1040457422433755271),(1539,126458065182804),(1540,1044962122310688903),(1541,8302016732800721682577),(1542,2069018730951779147328130038013958),(1543,8560320698771720708229),(1544,124807187701924),(1545,63472868126256626652379754119018430508),(1546,124806717800596),(1547,423374103127695380),(1549,8523368657784918950023),(1550,105565935607982),(1551,1031423832416747653),(1552,100617462079638),(1553,4058752123909970599953),(1554,9261089783251350077590),(1555,13208364209916567396390),(1557,117659959222405),(1558,118209782268051),(1559,1026943875309674628),(1560,175926223011888),(1561,262471399174598936929398964252),(1562,75263823593770421912248452),(1563,792313664112126144452275257348),(1564,140753327587451),(1565,9187478468785342161058),(1566,227054990139414),(1567,864791745917010068),(1570,436899747094577172),(1571,954848893111279751),(1572,104465887043719),(1573,4021840609817089490993),(1574,6493974569610130817105),(1575,106115557081250),(1576,136354945851492),(1577,124830114095222513684111382),(1578,1130533264211607716),(1579,153933305774097),(1581,103366241173637),(1582,8117526774611486359576),(1583,12544240884268098887705),(1584,1477237858892283912),(1585,3579051200253008257049),(1586,3394583752915957219336),(1589,3210003715043230949396),(1590,1032498818955718821412696924228),(1592,15384967400829514850324),(1593,140754200223957),(1594,843863),(1595,869296994543485073),(1596,693309292636407484270724194324),(1597,14647012062339038109700),(1598,210013231210558),(1599,83019638169665),(1600,16040706239),(1601,1130522268155822230),(1602,1720545488266518553),(1603,1657385142790397969),(1604,3023129),(1605,1116998822943662096),(1607,53332421550142),(1608,1396149973036507155),(1609,1531277205727518788),(1610,193520556793941),(1611,140750105714781),(1612,153937332346899),(1613,3579091739247865479188),(1614,3394583749619435642900),(1615,170982246170686),(1616,257522057127396091518349770769),(1617,210014103674935),(1620,67076719607873),(1621,10330933365181262250004),(1622,1720545485649223727),(1624,7895909108658213396501),(1625,53199119357155448965939336),(1626,193520556744781),(1627,25636356155),(1628,1787965337627713540),(1629,15385039467769401614361),(1630,170427993727001),(1631,154489571754046),(1632,210014908588079),(1633,25636462654),(1634,4462662491399397460933783316537352),(1635,14942159967518256676868),(1636,131404324577447),(1637,1396146124343336982),(1638,257522056610770156716539805716),(1639,106115154485396),(1640,62871706672328035255042184),(1641,36391186522030295863961056291794813060),(1642,12101532530699741110277),(1643,1261038133911388167),(1644,9445723861023552995476),(1645,63473111515171870472424841486235263020),(1646,12544168821173281521669),(1647,17614339990118186069326309215617474566),(1648,990910129817288852),(1649,175934544551998),(1651,1720568578346590287),(1652,108312969494662),(1653,12953559092),(1654,15680218908593989484561),(1655,9445764411013190820009),(1656,972895727079120967),(1657,1657385142991724561),(1658,954821951384952861),(1659,210014103388219),(1661,8302007728900404772999),(1662,9445602263833748308143),(1663,74961592143371466979074180),(1664,436899745752399932),(1665,2398355985746165399560),(1666,129757137567931),(1667,3837283092686849622024),(1668,8781690634858913194150),(1670,210014103412795),(1671,6641530511650326749316),(1672,7261652348774667755357265938145318),(1673,8412688192243149996164),(1674,257522057164172478927826354196),(1675,193520556802127),(1677,67103352950441142543122578),(1678,2941239),(1679,1616826354777866278),(1680,14942340134597927993410),(1681,14610298741271156064322),(1682,3579091735398031007769),(1683,1878047779361161236),(1684,1121517267924459668),(1686,1400649722359873544),(1688,7748142940296344151283736873721900),(1689,9445602263833278390417),(1690,3579091732646768836616),(1694,959350843269759108),(1695,3579091739247865643028),(1696,16040706225),(1697,549499634189058140),(1700,8302007728900605681798),(1701,12987985065750416711748),(1702,1396151622304153622),(1703,1396151622304153625),(1704,130307430326404),(1705,6653437518339196800118881595719705),(1707,3456759802610970293228846808983953707041439748),(1708,8523368657784918974599),(1709,1855543526596026385),(1711,959367338091905177),(1712,117108525670534),(1714,119859250946199),(1715,140754200223897),(1716,193520556818524),(1719,16711950552),(1720,118209782145156),(1722,193520556679197),(1723,7969961814378463568020),(1724,1000363149977910648889625968644),(1725,118780872779648457616302126),(1726,117661972529180),(1727,126458200227942),(1728,591806673962089733297628676264),(1729,14906410421716555063325),(1730,8265100717857529208985),(1731,4058720597063177470007),(1732,13135149190774271000644),(1733,6490633543660572011995914073202717),(1735,16711876801),(1736,3579091735398031007764),(1737,3579091735398031204381),(1739,7969961822626344386713),(1740,136904298946775),(1741,56631359102998),(1743,69521204589670402033369222),(1744,8486475169637499846790),(1745,10330568524685056909337),(1746,210013633912897),(1747,4058752123909836505136),(1748,3726679202636424151060),(1749,972865490711117959),(1752,1121526065091354820),(1753,972895731307823254),(1754,959366237707739270),(1755,9187509969790390550692),(1756,77682671429237805579173984),(1757,549492487162134590),(1758,1121527164602982497),(1760,136903627808961),(1761,210013029818447),(1762,107598382910851810972704773),(1763,616564265785070718620582330505),(1764,77378373745327714468077713),(1765,1724939137671037008),(1766,990910679573217349),(1767,810731502656217112),(1768,3800484189481279455252),(1769,1477237856945774609),(1770,2150098845719558013830938960642052),(1772,1022440824968487108),(1774,1153051262080164028),(1775,86441664509200697686990870),(1776,2150098845719558013830939430526982),(1777,7969961830873688367239),(1778,1531279404817883156),(1779,1441187619047645213),(1782,1126026915805282482),(1784,990910679573217413),(1786,7969754636151019479173),(1787,16711950551),(1788,435607954788752551008007783661828038639622),(1789,887312492832915590),(1790,1261037034668236822),(1791,13577299093589848498221),(1792,12544222866020157857817),(1793,227056064061502),(1795,1035933473921753152),(1797,25692072022796618007199769),(1799,1126036810805813429),(1800,15101239464),(1801,123709353558040),(1802,8302025742199402438809),(1809,1126029664315736221),(1811,62871263855893024783581320),(1817,972895731106570390),(1821,3579091739246523244569),(1822,13023838211936606199833),(1824,1121520016569286804),(1828,2398355985748178911254),(1832,238047958835225),(1834,136904768757973),(1835,999917878962176135),(1836,180326887071811),(1837,1121518367436087431),(1838,495449291633590334),(1839,136904768757975),(1842,972895731106242695),(1845,33249445004552116728627268),(1847,8560081976655523029127),(1848,972894631594533017),(1849,118211795460249),(1851,1130525566757953671),(1854,238047958605844),(1855,968373436022988947),(1857,123709756727450),(1865,136904701575337),(1866,1013428677710069956),(1867,15435694147),(1868,197369250168894),(1873,1040432131183288470),(1877,59243416400319521383055493),(1879,8707854090377985540253),(1880,21475369020),(1883,9445858986605231325346),(1889,136904298913945),(1890,53332622712849),(1891,1013428127954018457),(1892,116010624778388),(1893,7121298999746992775313),(1894,7464184256502546251593622065561604),(1895,140754200338601),(1901,13134550210374361784388),(1903,8301994206003068993669),(1907,1657381842846081063),(1908,123709488275652),(1909,32946918338680239438708785),(1911,999917878961823879),(1918,7859069666459330330756),(1919,119311306506264),(1920,175926223028241),(1921,8560113505701406646407),(1925,1121515609998917656),(1926,1116979029519540358),(1932,238048629997628),(1936,463926293265104934),(1938,7969754634501483577489),(1939,32038674285319895036256262),(1942,1657385142991986736),(1943,136904567357609),(1949,15053020595190955098178),(1950,995408777883877400),(1952,999917878961954963),(1953,140753327849651),(1955,954848886466486293),(1964,8117526774614708363397),(1965,1441187619047702573),(1967,1657385142991847469),(1968,63472786966907651287316372469731147820),(1969,27649646686),(1971,1071984270166999175),(1972,762659319474267695125717221380),(1973,972865490711109768),(1975,175926223028271),(1976,1819512527936544812),(1980,7969952794534355206277),(1981,15237433991081509568537),(1986,7969961814378463568008),(1989,77682671366166519336960136),(1992,15089914069593136472110),(1993,1319612968828518444),(1995,14094924818162213503038),(1997,6913007703),(1998,4058720593213074628633),(2000,2150158270771006118245676664365102),(2003,66498188942734347585355909),(2004,227056064143425),(2005,13208422760010325221414),(2007,7969952790685863182469),(2015,14094375442785053294686),(2016,7464184256805515684369162813669442),(2017,1720442135247331383),(2018,13577290084189959888913),(2023,115465624466195064384446558),(2025,454916894383292445),(2026,869295345343234198),(2031,33551454927356013437829124),(2032,1639370194458222636),(2038,1035947774888738918),(2039,1878056576125411410),(2041,119860593524904),(2043,6715299436706505596949),(2046,14905446628856040955950),(2047,8264952076524132671509),(2048,13134550211474074664996),(2049,810733705034899477),(2050,8412399899736201928725),(2057,1031427681043259561),(2064,11363649248705133297709),(2067,869299743725289634),(2072,1153042463839395988),(2075,6494042136800291659911),(2077,15089819494548301324294),(2078,210014908694575),(2081,304565289740617075101947936796),(2093,1116978479696093205),(2094,292766962805800977),(2101,8264843990133075779605),(2102,1153058409174204585),(2104,837766848812695697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24145ea8d230b89 0x130c22488050fe2 0x2a143e98a110276 0x146f28b1118ca) (w 0x18b2076c4090652 0x446496810193fe 0x1e6c39f81b102e5 0xea40a489ff0212)) (q (w 0x16742d28d8a8213 0x1e6c3f78d750b92 0x2b5a091c329000a 0x15bc2028b5d120a) (w 0x362c16982d106d6 0xca40028aef079a 0x2d44dc8c910c82 0x132409189e118fa))) (q (q (w 0x103463d41278752 0x24140d8cd5302ee 0x288c6ba87c30f52 0x1e7c3d18acb0e22) (w 0x324405a8c7d024e 0x132409189b913c2 0x4244b4896d0c82 0xea419480050c32)) (q (w 0x42408088988213 0x2a0459141018222 0x1ecc3f78d4b0213 0x9a420486410e7e) (w 0x1444b88a1113a 0x33d459141118652 0x48e26487ef0246 0x241456587110361)))) (q (q (q (w 0x1f0c320879f0f52 0x15b44b0895d024e 0xca40028b231aea 0x2d44dc8c910992) (w 0xea409189e118fa 0xdcc0a2871c824f 0x330c19480050f16 0x2bbc1e682d305a2)) (q (w 0x1fec3f987a50e92 0x26e44f08c91024e 0x186408883a90246 0x191c08085330a26) (w 0x18c06a80a1002e 0x44601b80390076 0x22444958b1b02dd 0xe408085330222))) (q (q (w 0x35403180370076 0x28600b86470142 0x17d43a688cb0a8d 0xdc01d816b0142) (w 0x80c36280630b7e 0x304a00bc0170c8e 0x2d416982d10d26 0x325465a85cb15de)) (q (w 0x1e7419480050752 0x171201bc83f0fe2 0x11bc5da40639442 0x35632b88ea8143) (w 0x3b3206cc37101b1 0x27cc3d0820b1046 0xacc4244101879a 0x32f401d4111854e))))) (q (q (q (q (w 0x712091c039002e 0x102427f85630c82 0x259c29e895901fa 0xc1c00489691b72) (w 0x284401d816b002e 0x5be23b8d52824f 0x2c8c05a87ad1866 0x31f426486411556)) (q (w 0x186449683a901b2 0x244b68329000a 0x13cc01c8017060e 0xec0b585bf0a8e) (w 0x1e6c423812701aa 0x26e43c889991446 0x48c3c4878d0f1e 0x5c183800912d2))) (q (q (w 0x54406ac03b02d6 0x17d40fd8db08247 0xb141c441278c86 0x5463448d411482) (w 0x8fc23384e90605 0x12c43428bbb04fa 0x23ac0ca821b02a2 0x36f432185f5118a)) (q (w 0x48c06a853d12ce 0x5ac00b83070012 0x8fc47541518076 0x2eec13e830307f2) (w 0x36f446284b10d0a 0xc1c004853d12ce 0x20ec01d816b002e 0x140c2fa864306ae)))) (q (q (q (w 0x48c06a815102fa 0xc1c00488ea8363 0x7ee01d816b002e 0xc4a10ec2790d11) (w 0x7ec10e8b571b8e 0x36f40a883570362 0x190c091853d12ce 0x2446280d50bea)) (q (w 0xec0b58017060e 0x19b45ab8bba81ab 0x2a540938bb50a42 0x17d406a853308c6) (w 0x341b086bd0c86 0xca400b8307060a 0x6ac49541238072 0x98c0378a8b01fa))) (q (q (w 0x1c040ca8b5706ce 0x360437782071a82 0x6c33580eb0dd2 0x5c18386b70246) (w 0x17d406a85330076 0x24aa091cdbd0c86 0x29bc4f0877f1f86 0x54617787410e7e)) (q (w 0x126a0d8c8011255 0xa0c1b4805312c2 0x2bbc1e68ab50efe 0x211c3d287910e4a) (w 0x6c417783a91f86 0x147c6f686cd02a2 0x1a245208657054a 0x19ac0758d81040e)))))) (q (q (q (q (q (w 0x186409180190036 0x5c183803b0072 0x17d46de86730a66 0x3e4a091c0d50c86) (w 0x1c94525837506da 0x2c8c3fd80d3157e 0x24d433c892b1122 0x28445ef40d38ac6)) (q (w 0x6a01bc8a1006e 0xda0a8c5830b26 0xea44df80d9028a 0x225c1b88d00806f) (w 0xea403185a5006e 0x65413e82a501a6 0x542fc80390cae 0x1c842b18dbd0ce6))) (q (q (w 0xc1c01d812302a2 0xde06a8533002e 0xc1c36286e31b01 0xdc32185f5002e) (w 0x24ba01bcdbd0246 0xec01c865715aa 0x14dc299803712b6 0x6a01bc01701aa)) (q (w 0x9cc12340a18142 0xdc050866b044a 0x5c18380390652 0x190c2fa80d50a66) (w 0xe41948246806f 0x28613c86430bea 0x5441d480d91135 0x14846de8561125e)))) (q (q (q (w 0x13ac52f8a410d12 0x14dc00b803b0072 0x1b5413c86430bea 0x35401b80a10cae) (w 0xfe4276830281a7 0x19ac0758db10436 0x28460080d30036 0xde00a80d5006e)) (q (w 0x5f401a82ef1665 0x300427681650436 0x12cc01c8bbb0456 0x5ac29b89bb0c5e) (w 0x14cc32185f50076 0xdc00b830701aa 0x12cc32b80390362 0x5ac29b89bb0c5e))) (q (q (w 0x14cc32185f50076 0xdc00b830701aa 0x28418188688143 0x12cc25a827d1802) (w 0x2eec317866d058a 0xdc22f89bb024e 0xca42fa8643002a 0xe400b830702d6)) (q (w 0x35429985370076 0x2d43d8816e806f 0x1dcc59185c901ba 0x2664511879b108e) (w 0x1e441b4836f05a2 0x2d143c6878f1372 0xca40028b0b147a 0x2861d484c905de))))) (q (q (q (q (w 0x14c1e683690935 0x29bc3a3879b2042 0x34e3c4878f1372 0x4043b083691af5) (w 0x253c64881450466 0xea4050811101a6 0x1430c86571256 0xc1c00482ef0652)) (q (w 0xe401d816b002e 0x257432084c912c2 0x14dc299895b006e 0x35429988e901aa) (w 0x26bc5b88b868143 0x51459a890501a7 0x144df855f0276 0x15ac26482ef0652))) (q (q (w 0x3ae07e80ed0aca 0x1a62069c07501a5 0x19ec333820915d6 0x17ea080c7c316ba) (w 0x341c3a380710f1e 0x4043b18c7b09b6 0x3ac1d883b501a6 0x14076856b0aca)) (q (w 0x132407e82ef0652 0x333451540eb8c82 0x24c458d80ea8203 0x1a0c72e4111926a) (w 0x348c3e18b5d097a 0x21344d38bd48247 0x15ac63d81230c82 0xca400280ed01a6)))) (q (q (q (w 0xdbc1b48c8f137e 0xbbc07e83a91642 0x1d1c3d180dc81a7 0x31ec48289af1a6a) (w 0xea419480050246 0x2a12076c4c90276 0x1324076856b0806 0xda41b780d312fe)) (q (w 0xea459089bf191e 0x3b608880fd05de 0x3aa088c20b0201 0x195c47988ef1106) (w 0x14cc01b80a101da 0xe401d801701aa 0x208c5ff40eb8c32 0xb443ce87a11422))) (q (q (w 0x1c545ae8aab0a36 0xda409d814518f6 0xca40028b21137e 0xea406c80fd05de) (w 0x3f4080820b0412 0x24bc204864105de 0x25cc4bb88ed0cae 0xe400b80a101d6)) (q (w 0xdc06a85370076 0x2f2050c945006f 0xdc05ec01509ca 0x3ae01b86c681ab) (w 0x6a076c3691641 0x2ba2080c5810b1e 0x16a41db812393a2 0x5be26481278282))))))) (q (q (q (q (q (q (w 0x17b20bec03b0072 0x7b42bd84710dc2 0x6c67288846832b 0x36444d859101a9) (w 0x1bfc4f58db90752 0x17e40be80a101d6 0xc1c01d816b0072 0x1c0409a40a1802e)) (q (w 0x5a06ac0371d26 0xec01c83a901b2 0x306c09b89bc826b 0x22741fd876901ca) (w 0x25a42728037026a 0x5ac00b83070012 0xe449883a90076 0x2601b8bf301aa))) (q (q (w 0x2840048bf312b9 0x2b544f54009806e 0x2401d803901d6 0x32f2004c17d002e) (w 0x343479340179a5a 0xe616a8c30806f 0xee17783a91641 0xb4c333820915f1)) (q (w 0x3563108b0a8143 0xd2c1bc822f1bf1 0x253c19982d105a6 0x1e443a483d1079a) (w 0x20547cb40eb8f4a 0x188c4894135908e 0x209c508880b1446 0x132434c881f103a)))) (q (q (q (w 0x23c44798b9f0cea 0x7ee4ec850882fb 0x2ea41b2421d8ae6 0x197a112c28f0e0a) (w 0x8ce00488f10992 0x5f2123c22511da 0x2d2c19388e101ca 0x1bac32686630c12)) (q (w 0x23b4380838b0d8a 0x13ea0bec009044a 0x5f410180fd1432 0x132412386cd0d4e) (w 0x14ec435853311d2 0x8944768f9b11d6 0x8ca0bec00911e2 0x222c1c886ed0d9a))) (q (q (w 0x1c040be85630ada 0x3e6c475853311d2 0x24478822511da 0x8963c88afe82fb) (w 0x8b45fc8d1d1711 0x10441058d148467 0x6c60d88ca2848f 0x19d41fe42538cea)) (q (w 0x5f60be8d8e84d3 0x80a13cc6a71a85 0x2a742ff428398b6 0x49477e42878cce) (w 0xa3e00488f68517 0x46410142b391e2 0xb0e4cd82028233 0x80a162c4c916c1))))) (q (q (q (q (w 0x28445a142fd85fa 0xc16491879a8607 0x1a82187cb7b0405 0xa02189c67d1982) (w 0x844101432d81ea 0xc7e18f82028423 0x80a191c3230405 0xc9410141218242)) (q (w 0xc9e1938202864b 0x4ca098c3070261 0x4341014133860e 0x45608a8202821b) (w 0x80a08ec11d0405 0x85c10141298252 0xbe617c8202842f 0x80a18cc3190405))) (q (q (w 0xbec101431b8636 0xd561c1820285f7 0x80a10cc2190405 0xc1c114421f843e) (w 0xc7618e82028453 0x80a1abc3970405 0x2d2c1014383872a 0xe2e58482028713)) (q (w 0xd821cacae50405 0x1ee41014361860e 0xfb65fd8202872f 0x80a1ffcbab0405) (w 0x2f64101444795ba 0x114661082028893 0x80a237cc1f0405 0x305410144719822)))) (q (q (q (w 0x12c64a682028937 0x80a259cc6d0405 0x107c10144b9999e 0x137e66c8202883f) (w 0x80a275ccc90405 0x312410145039b6a 0x15ce6fd82028ac3 0x80a2bfca5b0405)) (q (w 0x385410145819c1e 0x163e73f82028b07 0x80a2c9cec70405 0x297410145999176) (w 0x17366c282028b3f 0x80a2fdc73b0405 0x239c101460194c6 0x4be183812e8c13))) (q (q (w 0x80a310cf590405 0xa5c1014623984a 0x18961838ffe852f 0x80a314c3072005) (w 0x2e84101462ba026 0x70e0e182028c5b 0x80a051c0a30405 0x2fd41014635a062)) (q (w 0xdee1bd82028c87 0x80a323cac30405 0x33bc101465794aa 0x7660ec82028cbb) (w 0x80a1cdc3070735 0xe1c101430b8616 0x16ae18385aa870f 0x2cda33cc3071b9d)))))) (q (q (q (q (q (w 0x1a741014683860e 0x1a461838d0e8d13 0x80a34ec307136d 0x295c10146c39656) (w 0xce618383388dc7 0x80a382cc3f0405 0xc1c09542238446 0x1c4e55e82028257)) (q (w 0x80a007c00f0405 0x357c10147179d92 0x69e18381a68e3f 0x80a183c7eb0405) (w 0x17a410147218e72 0xd8e1b182028bd3 0x80a330c6610405 0x2a645c342038db2))) (q (q (w 0x1abc3bf46d98822 0x96012802309fa 0x257a39cc6fd030d 0x256239dc9650012) (w 0x26344b8474d912a 0x1d9e08b8eaa8ecb 0x31822c2c0770b09 0x32c418847a995ee)) (q (w 0x317a3d8c3670722 0x198c2b188bd14ee 0x25623dbc6eb0dda 0x2d123dccba31002) (w 0x3723f5c22d05a2 0x20a420287ed8f4a 0x215e26486991cd6 0x194461983691a01)))) (q (q (q (w 0x16942cd88570cca 0xea406c84c91cba 0x32441738d5690af 0x16340e28789107e) (w 0x34c204824712ce 0xbbc49f896d01fa 0x226406a822d0be2 0x2eca069c3a901b2)) (q (w 0x216c2cb82d5099a 0x14f44ea851d0bc6 0x256442b859112ce 0x364116889901a6) (w 0x17e42f880a101aa 0x19d431f893f12da 0x19dc06740d38752 0x1df43c1880b0faa))) (q (q (w 0x1b3c37683671366 0x3f436686a50d4e 0x13f45f2845481ab 0xfc46ab802309fe) (w 0x2b2c6488a47004e 0x8bc3c887251422 0x2234423883f1082 0x2c9415280d5138e)) (q (w 0x3641e488990b1a 0x25a4583895901fa 0x24fc462896d01a6 0xea433a863f05de) (w 0x25c437f8967125a 0x101c3d4402392ce 0x355c52880f900ea 0x26e44f08c9105ce))))) (q (q (q (q (w 0x166c2d282ef0c7e 0x9e33a84c91cba 0x1a64069cf911165 0x1fbc40e83cd1646) (w 0xb4c2d280270f36 0x18fc3f588491cba 0xbbc26483a90cea 0xf3406985ca804f)) (q (w 0xb4472e85a51cba 0x1fbc40e8f2d0d32 0x132449f896d0f36 0x7f4136801a81a7) (w 0x1af419040d58e06 0x14c427281fa81b3 0x7f623f883683f7 0xc8208fc11f1601))) (q (q (w 0x231c4ec43f199d6 0x13942988ee91c66 0x11fe0f485fa880f 0x62c0c7810b00f5) (w 0x1e64224868880f7 0x112646e8ceb05f2 0x29ea28ed02707c5 0x20dc04584d3013a)) (q (w 0x63c71980b30cde 0x23740f58539118e 0x3f5413a827309da 0x2760af89570602) (w 0x3947868d911149 0x16a41a0839d0316 0x255c180809d12f6 0x16a46c945fb82be)))) (q (q (q (w 0x2cc0fe8ae08cdf 0x12dc57040b384e6 0x2cc219852f0952 0x22c0e68099039e) (w 0x255c276815f030a 0x2cc78681868167 0xe7433788a5071a 0x17ec04e897b0682)) (q (w 0x3f541398c2d0492 0x2ce0af89570602 0x278478689a31639 0x2cbc04587ef030e) (w 0x9d40598c8b05c6 0x16a41a0839d1faa 0x255c180809d12f6 0x19d472e408b82be))) (q (q (w 0x61c04388630996 0x262433788a51e1a 0xd041ce808b1d46 0xc0404e897b0b52) (w 0x2292045c15f12ae 0x16a404581dd1b26 0xd041ce809d12f6 0x22e0af89570602)) (q (w 0xf6c1ea8beb04b5 0x298435b8a4f03ee 0x1e64567823b0e32 0x4c0af88dd11ee) (w 0x4cc5c688f6813b 0x2ce00984f30352 0x1bbc4b7866d1305 0x158c50889e11346)))))))) (q (q (q (q (q (q (q (w 0x2cbc64d87f10fde 0x322c65941338b52 0x192a0e6c27510c6 0x734032882d05d2) (w 0x96c099821510c6 0x7dc1cf80e5073a 0x1aec17f8a4f06fa 0x1c645c68a610d6e)) (q (w 0x23dc3cc8acf0476 0x14e44bd80b3114a 0x22c009809d106a 0x23da045c15f11ba) (w 0x2b3c47b409d8c1e 0x4ce46e80b3949e 0xee420189e11ec1 0x23343f784dd0766))) (q (q (w 0x13242e48d3f1936 0x15b4099827f0b52 0x25ec04e88a50206 0x57c4aa88250a72) (w 0xf6c001409d8116 0x19b462a86eb0c2a 0x379420089830442 0x170c3f88a1109fe)) (q (w 0x22942b681030b52 0x79c43184cb03ba 0x2cc1c781eb12f6 0x23740af808b013a) (w 0x9041218da08007 0x27c2045c6bd0676 0x25c204eca6f1422 0x262c00089250006)))) (q (q (q (w 0x253c1a583788007 0xea43d28791079a 0x3924354834c8167 0x16a450d41338752) (w 0x73607281730e7e 0xd9c1b881811131 0x7de24689708303 0x27844e38cf708d5)) (q (w 0xb4416984bf098a 0x22f418b8e6b0ffe 0x19d431e85f10812 0x22344088faa83fb) (w 0xea458586750f1a 0x9062748d128443 0x24fc4b683a91281 0x259c4b8800912d6))) (q (q (w 0x16a4650424383ee 0x8644b4863b0752 0x226442d8643040e 0x24fc121856d0406) (w 0x244b581f712ce 0x3ea4069420392e2 0x7dc4b383a90cea 0x25c4004896b0c7e)) (q (w 0x2122069c92d0406 0x4dc03d420385aa 0xdbc44c80b303b6 0x36940d589ef108e) (w 0x884116820310b6 0xea40fb896712da 0x244b5863f0cea 0x117c417407b92e2))))) (q (q (q (q (w 0x344c34384ab09ce 0x8dc05782190596 0xb6c0b48c2b206e 0x1824467818d04e6) (w 0x6441df81f30242 0x484304830b119e 0x24462807b02ea 0x2564194892d03ee)) (q (w 0x25c40b580d31e16 0x33cc7d4881c80f7 0x25ac33a863d12ce 0x25c479789690012) (w 0x2262057c92d03ee 0x2bc42d81c113de 0x246449681f712ce 0x1bf2057c97100f6))) (q (q (w 0x34e79281db1bea 0x216c0b4c5a91845 0x7062b6889901a6 0x34c44c810316d9) (w 0x10240e0807310b6 0x132433a80af12b2 0x25b479789690c7a 0x7dc4b3800912d6)) (q (w 0x1ec48c892d12e2 0x2be33b8fc080e7 0x6d458785530d56 0x1d4c508880b1046) (w 0x1fbc3fa84090806 0x172c54287fb0fe2 0x25ac49f84c90c7e 0x40c1b8856d0012)))) (q (q (q (w 0xd0c3fb825a81a7 0x1ce408587cb0476 0x76c04388c50dfa 0x172c7d487ee8383) (w 0x259c264892d0407 0x25c4004896b03ee 0x118c26a82bc8487 0x45c04b81c708d2)) (q (w 0x360ed800d0016 0x1b0411482731d6d 0xbfc8388f030c92 0x8ec53083430d6e) (w 0x1ce40e0810b0f96 0x90c2b1800d0dfa 0x21c069889903b6 0x24b40fb8967118a))) (q (q (w 0x1cc785807b1232 0x5a2006c16b12e2 0x244b5863f0cea 0x3442d892d12e2) (w 0x294a006c1f712ce 0xbe408e83070dfa 0x12c437e870480e7 0x1ec48c800d00e6)) (q (w 0x1ce38083e4801b 0x151440e8f2d059a 0x8ac19e85a90cea 0x3431f81f712ce) (w 0x34e4b8800912d6 0xcfc17f8a4300e5 0x1bf404280d30946 0x1ce0068971118a)))))) (q (q (q (q (q (w 0x34e1a2839d1cb9 0xf940c682131f15 0xc0419b88cf0f96 0x18420b4c23b05be) (w 0x25a42f78649042a 0xd041ce8f210172 0x207434c866302d2 0x19d4069822b0a8a)) (q (w 0x1cc5678a4f0b52 0x7dc4b384c9118a 0x244b5800d0c7e 0x2b3c627407392e2) (w 0x34e039800d118a 0x9f46c7870104ed 0xcec521825b0426 0x313a0b4c08505fe))) (q (q (w 0x34c37e816903ea 0x25c400688c500e6 0x1c040c18b9480e7 0x25c446280731b1e) (w 0x7742144073801a 0x23142b1856d1132 0x16a433a8d8681a7 0x3c2c26480d302d3)) (q (w 0x1cc48c8d8f0e02 0x259c004896b02d6 0x23ac006897103ee 0x1ce2238388801b) (w 0x34e22f84d10525 0x24620c1c9e512f1 0x420e0c1430282 0x153a008c4e909ce)))) (q (q (q (w 0x5247bd89810c36 0x7d64f089b50b42 0xada121c8951249 0x32da124c1730456) (w 0x78455742738b52 0x222a13ac5910722 0x238c145850313de 0xb3a13bc8f702fa)) (q (w 0x34a42b184c91452 0x2447885a904ee 0x9de47b817d11c6 0x23fc3e086911185) (w 0x390442a828b0a06 0x23dc29984e50012 0xa2c13b88ec8517 0xa2e2648e5c84ef))) (q (q (w 0x244788675075e 0x14cc13b8e570b2e 0x23dc0be88e309ca 0x3664230821c8527) (w 0x14cc272829311da 0x21aa10ec27711ee 0x378c0ae88e102de 0x395421088ed0a56)) (q (w 0x874477864d176e 0x5f4471800911e2 0x14cc13b8e570b2e 0x23c20b7c4e511ee) (w 0x23dc47580091f36 0x5be70888ed02de 0x3b9a10ec17d11ed 0x14dc79388ed0992))))) (q (q (q (q (w 0x3eac30e861f00ae 0x19d447986a50da2 0x3da213bc32911d6 0x1d7407e877f19ba) (w 0xa4e35586ad16ba 0xd0435e808b1145 0x44758619068a 0x23b2045c16f11d2)) (q (w 0x23ac47b853711ae 0x23dc13b808b056f 0x210c4118841101e 0x410e88e3059e) (w 0x2e2045c16f11d2 0xa4c07e8763141a 0xd9c1a7830f16ba 0x2b2475882d103a6))) (q (q (w 0x35c40af886b075e 0x23ac33a88f3026e 0x1e940b788e90002 0x211c39287590e92) (w 0xca4167883f1422 0x2e45f1861c84ef 0x1bfc14588ec8173 0x1a9415b88f70d8e)) (q (w 0x210440783290172 0x44798675059e 0x28ca05cc16f11d2 0x23dc24688ed0992) (w 0x9f410f83888527 0x21ac3f28451088e 0x22a41a486d10526 0x2e210fc16f11d2)))) (q (q (q (w 0x22c1ce821f1ede 0x211c39287a504ee 0x17e410e88e3059e 0x1a6c1468c308117) (w 0x1e9433a808b05a6 0xb3c4218823108e 0xf2a045c21d11c6 0x2e6169869b051a)) (q (w 0x20644458f910e4d 0x1a542e38fe10ada 0x23b4780884f1592 0x23cc33186f10dfe) (w 0x23a400088eb0bf2 0x87e1b380b902de 0x23b437f81e90bd9 0x1a6c25d8a0b0992))) (q (q (w 0x23ac29d821f0d32 0xf340b788e90002 0x3aa10fc7a510d6 0x87c47288f30282) (w 0x23840238b51045a 0x21144118a230116 0x19d416788471086 0x2e7c10e88e311ee)) (q (w 0x26c41ab40478c32 0x1bd47df86a906ce 0x3ae07e8c568117 0xd92023c0470565) (w 0x16a4476421d82de 0x2f0c236843c843f 0x178a146c53704ef 0x11cc37f8d991816))))))) (q (q (q (q (q (q (w 0x213c14285af14a2 0x23cc67986a10d32 0x23b429b859711ca 0x1bb2149c17d11c6) (w 0x1bdc36686ff19c6 0x1e940be88e30cea 0xebc40e89e11052 0x178a159c17d11c6)) (q (w 0xa4c25d82b78dfe 0x23dc29b85b50566 0x11c2cb85a911da 0xa3c47886750c7e) (w 0x13441468ff28527 0x33cc42782b709a6 0x23dc0be853711c6 0x18fc67b88431046))) (q (q (w 0x87c1d988f10cea 0xacc40b421f8b2e 0x17e4472817d11c6 0x23dc133828f11e2) (w 0x23b4478863f098a 0xa4c2da85af0b52 0x99e023828f043e 0x238c15982d10d41)) (q (w 0x23b413388f702fa 0x19d410f82930b52 0xa3c47880470c7e 0x100c261844a808f) (w 0x178c3df85bc843f 0x1172133c6b50a4e 0x3eaa146c5af0b6a 0xd92147ccc1054e)))) (q (q (q (w 0x9ea023c16f008e 0xa4e0b788e91d86 0x32ac153cc8919e5 0x14b42e88137109e) (w 0x5f447185bd1fe6 0x244788675173e 0x1bfc29b85e70bd6 0x5bc474827b1b32)) (q (w 0x23a4149886b0a02 0x16e41eb429382de 0x238c0238557043a 0xdc401d421d82fa) (w 0x9ec2ed8ba88567 0x874149816f11d2 0x2f7a10ec8f7008e 0x5842974293808a))) (q (q (w 0x163410e42b789da 0x3694471421d808e 0x23dc004817d11e2 0x13244e687ef13c2) (w 0x87447680470ac6 0x1a9c45b8bce808f 0x5bc347421d8cea 0xf9c1438a5085c7)) (q (w 0x2684686859b0b4a 0x202c4f082cf1046 0x1fec3f787f50f4a 0x18ec2f888e511e6) (w 0xc1e33a804711de 0x1e218bc4c910e5 0x1f0c3958495165e 0xcde07887e10e1a))))) (q (q (q (q (w 0xcda19dc1050db1 0x31842b5844b009a 0xc1a19bc4c91926 0x4002183c7f1134a) (w 0xd264d2831f040e 0x1adc36686f7107e 0x158c69086ef1ee2 0x199c1838b230b92)) (q (w 0x19d473586630cca 0x239447984c906ae 0x5f447186411106 0x2447788f10be2) (w 0xc1e0b788f7008e 0xc1c1a5ce5f11d9 0x23dc02380090c9a 0x243268e5e860f))) (q (q (w 0x5fa1a7c8f7008e 0x2e04435417f81fa 0x23a447288f302fe 0x238c02388ef02de) (w 0xc1c1a788ed02fa 0x11c47b80090c9a 0x1a946c486ee82fb 0x394542417f8d9a)) (q (w 0x23a40be827a860f 0x2e04280417d82de 0x23ac0be816f11d2 0x15b45b7427b85c6) (w 0x193413d834b069f 0x23a402388ef1106 0x23ac0be888b02de 0x124a023c00905c6)))) (q (q (q (w 0x11c47b416f81ee 0x2f7c248801a808f 0x5f62b185890afa 0x2a220fbc00103ed) (w 0x9ee19481c106ce 0xb2c16cc2d9008d 0xe744dc83310456 0x9f40b989bd0e7e)) (q (w 0x19b436a801505c7 0x70413d8ddd0dda 0xca42dc84b7096a 0xcc6381858705de) (w 0x1bb433686d505c5 0x161c17787031bba 0x92416542e3802a 0xb8c1ea83dd189e))) (q (q (w 0x5417783290382 0x2154348852c8493 0x12b425584a70492 0x79430183310bc6) (w 0x394381858704da 0x139413d86ec8493 0x394124849d0d6a 0x926381858708be)) (q (w 0x2a2413dc0f51149 0x1bb40e083671746 0x92428586b509ca 0x161c194826d03ca) (w 0xedc4de42498e06 0xb2e44a897084db 0x384c124853d0a62 0x92638185870c06)))))) (q (q (q (q (q (w 0xb8e12481bb053d 0xd7a198d06d008d 0x16fc171801d061a 0x278417342e38492) (w 0xd2e4008964861b 0x1ee21b2c2e30492 0xb8a1bec0011bee 0x206c4ac8d7d1672)) (q (w 0x9241be88c11bee 0x3fb2124c2e306ca 0x1a5a171c8370012 0x237440d827b0b66) (w 0xd962db883684f7 0x21da1bec34b1109 0x9ea1c6cf470c52 0x22144c48149084e))) (q (q (w 0x9ee5d18b070c4e 0x3944428733002d 0x1a0c0ca88d91746 0x13cc13d8531005a) (w 0xd2c00bc2490e06 0xa7a0cac1bb177e 0x1d3400b81951002 0x20f200bc195002e)) (q (w 0x7dc37081eb002a 0x6561248017003a 0x5c00e825906bd 0x2aa40878cd28377) (w 0xa7400d801118ee 0x17b408f88af09ae 0x313c0dd853f08a6 0x1b840ca837f0722)))) (q (q (q (w 0x5c00e81eb03ee 0x463818249002a 0x22b40e181210e99 0x4400e81eb03ee) (w 0x1d345df8964802f 0x5c42d98cbe823f 0x25c40a988850e66 0x18d41f280e5073a)) (q (w 0x18b452181ed1746 0x1b543668ceb002e 0x1c0c00885870afe 0x54e0238015023e) (w 0x12143618cfb07f1 0x54c77488550a62 0x161c2bf86b5002a 0x446758703023e))) (q (q (w 0x16e456c8266823f 0xae448441538d6a 0x1ccc82d84090282 0x6564c1888510c6) (w 0x7940f6801b0cd6 0x1bc400b811f01aa 0x54c0088ceb0e06 0xb40088bbf0afe)) (q (w 0xbf41f840d58e06 0x6ee10b832682a7 0xc7c5e9842105b9 0x133432382190c72) (w 0x1ccc82d81950282 0x656279888510c6 0x11a0fbc21d09f5 0x6c2dc857b032a))))) (q (q (q (q (w 0xb406a858d0b12 0x445df8ceb0e06 0x2bf2016c017023e 0x1ccc4c181410812) (w 0x98c31c8885114a 0x76404482071676 0xe1c141831f1486 0x197462386b70daa)) (q (w 0x7b42ec86350afe 0xf1c102862d03ca 0x2efc2798ceb0e06 0xb400b811f0022) (w 0x3b3c023402d808e 0x13cc1af87030113 0x2bf206ac02d023e 0x7b4103885b00ee))) (q (q (w 0x11c35b862d063e 0x29b4204863d0f6e 0x206c0e08d7d01aa 0x23141af800912d6) (w 0x13cc000802d053e 0x446758017023e 0x1d02008c3290e06 0x1edc0b986b70692)) (q (w 0xb6204863d01ee 0x1634378866303f9 0x25644b6802d1132 0xca400288951746) (w 0x2e8c56283a70282 0x2e8c0048d7f0022 0x4b43db8d7c805b 0x3560048d7f0c7a)))) (q (q (q (w 0x29b4016848d053d 0x23441f6402d9746 0x269450884090966 0x656016835e825b) (w 0x1bb435a85831109 0x65601681950b0e 0x1c0228ccb1ba9 0x188407289570eda)) (q (w 0xac20084df0bd2 0x1ab42ff85fd040e 0xca40028c91065e 0x22944c586ed0d6a) (w 0x1c46f040078c02 0x5dc1e68aef1982 0x1d1c3cd8847138a 0x143c789b90f22))) (q (q (w 0x7961d481490652 0x27140298cad1bc1 0x1d244f083cd15de 0x1440487ff0f4a) (w 0x5241d483330652 0x14c15c800680a7 0x260c45283a903ca 0x18040a4898b1272)) (q (w 0x198c4b886ed0d9a 0xb400885871bba 0x1e016835f032a 0xbdc3ca817b1fbd) (w 0x380c38888230666 0x6e44dc89e1094a 0x1e6c3cf87a10fb2 0xea40a48329000a))))))))) (q (q (q (q (q (q (q (q (w 0x1c37f82ca805b 0xea401683cc800f 0x22144c589391306 0x14e709829e805b) (w 0xb20cacba31af9 0x263a016c0111746 0x1cec21383a7060a 0x14c0a48001005a)) (q (w 0x24e2016c00706ce 0xb449580539746 0xf0a016c0110002 0x124c4b7873f0d5e) (w 0x3dc2048329000a 0x6e6004896b0c7a 0x4ec03a871d1af1 0x1d240b98cd702f2))) (q (q (w 0xca400281b90fae 0x244b585f10c7a 0x23ea0dcc0f70812 0x317c4b780750ae2) (w 0x202c3dd87d502f2 0x20243ff88070e92 0x3dc20485f10c7a 0x2e8c4b589590372)) (q (w 0x25b419480050012 0x21e44b88011125a 0xd5c01689691132 0x2254008807b000e) (w 0xb60298ac4800f 0x21e2029c895160d 0x4403d895915aa 0x440168053112a)))) (q (q (q (w 0x1214397402d800e 0x14e2c389370dda 0x11a03dc5b3176d 0x145448a41b9805a) (w 0x1c120f2c1490cea 0x48451285111072 0x380c4c441ed8e3e 0x87643388be840b)) (q (w 0x926375848b0dd9 0x255a12cc14104d9 0x304023808300fa 0x2e7419f4267859a) (w 0x9ee2cc804684db 0x202c4f08fab138d 0x854023429d8cea 0xbde1688be2842b))) (q (q (w 0x11a182c62b008d 0x18f445e423d847a 0xd2638789168667 0x216a043c087008d) (w 0x2e0a1a5c8590002 0x1cfc4dc8d4d0d5e 0xe1e2b680f702e6 0x36dc83883cf0695)) (q (w 0x8ac19580470432 0xe1c2b68355118a 0xd5c6be8ceb158a 0xcae4ac800d053e) (w 0x35d403a8c7b07d1 0x1d1c511817902e6 0x117c23485948697 0x44070891886ab))))) (q (q (q (q (w 0x9e613c8d3e870f 0x8ac4b482191b6d 0xa3c34c8fab0ca2 0x278441186f719ee) (w 0x1fbc3fa82cd1016 0x39745918da70b36 0x259c24884c90c7e 0x19d449f8ba30202)) (q (w 0x158c023800912d6 0x363c4a0892c871f 0x25ac49f896d0a8e 0x256400689670012) (w 0xe7e1ce838f0ac6 0x111c22882f909e1 0x17dc01687b71232 0x3b3c31f889912d2))) (q (q (w 0x25641cf858d0afa 0x244b588c5071e 0xe74023800d10f2 0x3b3c0fe8968873f) (w 0x244b5893f12da 0x20a21dfc04712b2 0x18fc26486991e32 0xd9c1df8ba312ce)) (q (w 0x1ba4376892d0cc6 0x25ac33a839f0afe 0x24b21cfc39d0012 0x1bc41b38ceb079a) (w 0x1e9441186990cc6 0x132437b88471086 0x19d45d1838f12ce 0x1b341ce800912d6)))) (q (q (q (w 0xefe1cf86c50c72 0x81c232899d0729 0x4b4425838306ae 0x24644e3883f134a) (w 0xefc4ac8547005a 0x1b1c31c89690be2 0xe7c36686c51d9e 0x244b588c5073a)) (q (w 0x1ca016c047001a 0xbe419f8235049e 0x1c2a340738d8a 0x24640068ecf0d8e) (w 0x2314023802d00e6 0x16942b78fa0800f 0x1b3c3688d011092 0xa941a683a90516))) (q (q (w 0xd9c6758447125a 0x246433a893f12da 0x2264462802d00e6 0x244b5863f02ea) (w 0x11c0038ba312ce 0x93e6e586f6825b 0x1bb437886cd0cc6 0x259c2648675071e)) (q (w 0x25ac003863f1746 0x922003c12d0012 0xf9416f8a430daa 0x3b3c00383a9125a) (w 0xb40398919025a 0xb0a003c047118a 0x2c8a016c561089e 0x8c43b0876b0aa2)))))) (q (q (q (q (q (w 0x74c0eb82b1093e 0x288c1a183e7026e 0x8ac02b87591046 0x3c844238843108a) (w 0x18ec2d48da5176e 0x246431582f912d2 0x25ac33a893f12da 0x2e12039c3af0012)) (q (w 0xf9c05c86fb19ee 0x1e44411879b108e 0xcbc31d878d1372 0xa9410c82ed12d2) (w 0x73418583270642 0x19d4462893f12da 0x1cc1d7800912d6 0x21e402386ff12ce))) (q (q (w 0x1c380892d001a 0x207c1f38a50825b 0x11e457c89a505a6 0x31f467b80b50ca2) (w 0x73631d85f10cea 0x21241cc82d301fd 0x4b207fc6510992 0x21e403983290382)) (q (w 0x1c044968047001a 0x1ce00386ff12ce 0xea41e68a370399 0x32424180c0825b) (w 0x1d2c0b3885b00b6 0x37c1ce8291058e 0x1afc19f85a903e2 0x4b448c823508a2)))) (q (q (q (w 0x86418c89690bee 0x231449f896d040e 0x34496800912d6 0x306152836712ce) (w 0x3fa06fc6490c21 0x2d406f89690c76 0x1b3c368879b13c2 0x24641d4834d079a)) (q (w 0x24fc4b683950936 0x37e004896b0cea 0x3fa060c2170181 0x1b443cd89e1016a) (w 0xea41a683cd0d9e 0x113a07fc63b0cea 0x8d4228826d00b6 0x141c797412d8636))) (q (q (w 0x28f4324832b0c2e 0xd3407f86a912d2 0x25ac33a893f12da 0xe0c06080df0012) (w 0x111c15283570dba 0x1cc1b386e5118a 0x1c0449686ff12ce 0x246207fc047000e)) (q (w 0x30406f80ff025a 0xe0c2238357054a 0x1cc1b386e50dba 0x1c0437f892d12ce) (w 0x11c00688c5000e 0x1ce07e8a70800f 0x3061b381ab000d 0x169452882f10f61))))) (q (q (q (q (w 0x17242ce8d75050a 0x208c3fd8f2d0d32 0x1d043a2874914de 0x1c33a893f12da) (w 0x22644628c4f054a 0x18fc060892d0722 0x1324006800912d6 0x4dc56781c081bf)) (q (w 0x313c02380df02e6 0xe440038cb1118a 0x3443c80c1125a 0x3c9c15a88748183) (w 0x309c45f8d0d00ae 0x32ec3ce880d107e 0x25a44ac85f10142 0x8c31f8ecf1746))) (q (q (w 0x259c37f8387125a 0x3443c896d0182 0x244b58675008e 0xd1202bc367000e) (w 0x325c59140c19406 0x1d2441187fb0d32 0x3c8206fc4c90e8a 0x8ac1f2839d0b52)) (q (w 0x2b3c52780c105be 0x280c1f240c18cea 0x5c403b885b05ca 0x69c06f80c1026e) (w 0x3b3c345896909e6 0x1c33a8047118a 0x18fc38083c700ae 0x3443c800912d6)))) (q (q (q (w 0x3061c389670992 0x21e406081b11231 0x244b58675001a 0x3061c38967000e) (w 0x19d4060890d1259 0x6da06fc00912d6 0x32c0c08753011a 0x176436f88990fae)) (q (w 0x158c2c6817d0bae 0x41c4038806f12da 0x3f40cd807710b6 0x1b54204863f125a) (w 0x1b1c29e895901aa 0x1bfc767896900ae 0x21e400380df12ce 0x244b580c1001a))) (q (q (w 0x309a046c047118a 0x207c41f8a83006e 0x1bc40e28663101a 0x25b40cd8071011a) (w 0x24b4050863f00ae 0x256420480fd0cea 0x3b3c4b486c70a7a 0x8c02389670dfe)) (q (w 0x3443c800701be 0x1e004896b0182 0x11a011c4cd1f89 0x33ac19340378b9a) (w 0x85c0234057823a 0x11a02bc057011b 0x6ec02340c184ca 0x37e108804681ab))))))) (q (q (q (q (q (q (w 0x743fc810d02a5 0x11a02bc057001a 0x3fe0c7807f80fe 0x11a096c649008d) (w 0x1ddc4bd4153847e 0x1ae421b4167801a 0x60610c804682fb 0x59c0f5853901fd)) (q (w 0x15e006805702ba 0x3fe08682fd0645 0x3cba051c1190145 0x9a44c441678a76) (w 0x69e264837b0337 0x69c4c18661142d 0x259422484c9124a 0x16fc2e68ceb0eee))) (q (q (w 0x28a0d3c00d00ae 0x25942b688a503ba 0x158c2df85cd0eee 0x15e02b800d034e) (w 0x255a051c15f08a1 0x1ac20d3c15902ba 0x11a0d8c7d11006 0x96c023405780ae)) (q (w 0x73611c80468377 0x258a0f8c80b0ced 0x47406a421183ce 0x17c06c852a81ab) (w 0x1e202fc15d031a 0x1adc19040218042 0x85e000805681b3 0xdc02b82510e75)))) (q (q (q (w 0x11a01bc0570002 0x1d944b242199e5e 0xdc0f581c28463 0x59201bc32703fe) (w 0xce6d581910066 0x245a01bcceb006d 0x15c00080e1002e 0x94200bc0370242)) (q (w 0x15c00b80370242 0x48439d80570002 0x25d200bc217006e 0x59c023403798ea) (w 0x240ac88c280af 0x1ddc00641678a76 0x3e6c00641c38002 0x47c4ad873b0eee))) (q (q (w 0x70c5b28067122e 0xd141de8eb6823f 0x125c2ad8925114e 0x395c7328e330b76) (w 0x5740c781eb023e 0x27040b587fd04de 0x96c3058e6e8387 0x18fc0238bb3059a)) (q (w 0x118c20e83b70cea 0x63c0f5897b0996 0x574108811f10c6 0x14242dd81ff8b2e) (w 0x70c257806b16ea 0x26240ae818f03d6 0x1c22035c11f1ab2 0x1b425b85bb03fe))))) (q (q (q (q (w 0x7fe0ae818f03d6 0x85e37483df0ddd 0x19d431f8545085d 0x1fea11cc2170cc6) (w 0x132c1db85c7044a 0x8e42b1822b002e 0x1ac64181ff0456 0x35644c481c30b2e)) (q (w 0x63c0f5897b0996 0x574108811f10c6 0x70e130804680d7 0x85c6a886070c1a) (w 0x3bbc21a8b750a12 0x63c08f806b1cee 0x327c4ed406b82ba 0x84631f898883ff))) (q (q (w 0x85e17c8799008d 0xe22112c23b008d 0x118c449423981be 0x8fe12f80468477) (w 0x133a0e2c4090389 0x162c1ec425183b6 0x206040876684b7 0x272a0cacdf70329)) (q (w 0x13b454d425f85f2 0x996299876884c3 0x2b2136c53f1a91 0x2417440ad802a) (w 0xa161f98c0c84df 0xa3a123c105048d 0x5c0f6428f855a 0xab6272836283db)))) (q (q (q (w 0x34c2012c0fb0049 0xb7c02340fb87ea 0xb7e1708046856b 0x11a109c213008d) (w 0xb6c02342e185ca 0x95612a804685b7 0x11a042c085008d 0x1f402340838106)) (q (w 0x8d611a804680fb 0x11a11bc237008d 0x95c023421b8436 0x936126804684af) (w 0x11a12ec25d008d 0x18f43db404784c6 0xb960c0861284c7 0x592174c1391209))) (q (q (w 0x1b2185c085185a 0x1f9c38a43198162 0x2d6453a431b93ea 0x16a471d4321874a) (w 0x172c46f85c88657 0x21fc08f8932865f 0x8ec20c43638012 0x69c0ac80970102)) (q (w 0x6bc05d408183b6 0x21144098be68177 0xd962dc8364835f 0x1db42e482ab0931) (w 0xeaa155c1d7192a 0x1d542e482ab0982 0x1d243fd8c950e7e 0x1ccc5d642ab82e6)))))) (q (q (q (q (q (w 0x164063437b90c6 0x90c4b840598196 0x17d401f8610871f 0xe7e087818a8733) (w 0x5921d2c0851dbd 0x56e7b5818f02b6 0x5921cfc157073d 0xe7c1d2815b00fe)) (q (w 0xe7435d8bee873f 0x314c09b83450686 0xe964f089b5047a 0x20d41d5c10b02c9) (w 0x7741dfcd77104a 0x1fc03543c382be 0x8940b1834487ab 0x36cc7198ab087af))) (q (q (w 0xdbc7ad43d989ca 0xf9e043818e87bf 0x63c0c5805d0755 0x49461a43ab82be) (w 0xfc60968a5887db 0x25ca1f9c15f07b1 0x7ca1fac12d0666 0x7ce0c6818b010e)) (q (w 0x36ca1fcc0851f5d 0x86c41d44299b3e 0x1a42217c03f0bea 0x105c5c944379be2) (w 0x165c1158d10887b 0x202c4f08fcf17c2 0x17403544498cea 0xf5202ec4e50016)))) (q (q (q (w 0x2bea035c00b09ca 0xf564f08a6719e2 0x24220bc417072d 0x2466ac843902fa) (w 0xc8a0bec11d08dd 0x3de40ad444b8302 0x1ee213807a82b7 0x10842cb8e99117d)) (q (w 0x1e6a213cdb30be6 0x1394214444f87aa 0x1a4122891a8853 0xc2e11e830a80d3) (w 0xbf620f82fd0895 0x25d408f807b125d 0x1ee10c89730012 0x256a225c12d164d))) (q (q (w 0x92c0e144618002 0x1504230424b8182 0x15e4023407b80f6 0x9f2230c3450686) (w 0x1ec4bd4463846a 0x95c07f816488cb 0xda12bc07f010a 0x11840e1446d8012)) (q (w 0xcfc148825c88c3 0x120e10381ba88df 0x24ac00880e1122d 0x1ed44d28332890b) (w 0x14fc0f5839e8917 0x19b410a861083d7 0x1fc0428164873f 0x89403e81ba891b))))) (q (q (q (q (w 0x126638a83088927 0xe0c11c449f8742 0xe0e23289668473 0xcda077c0ef08b9) (w 0x2c400d433789ee 0x2c602c80c90136 0x2c426984d10035 0x128e0ee8aba8163)) (q (w 0xcee7fe833b0e29 0x6ea252c40f1db5 0x3b2a19ec33d0522 0x50426d44a785c2) (w 0xa8c24084d48953 0xa8e04c80cb152e 0x11821c1c38310f5 0xd6c11e815f0616))) (q (q (w 0x2a4a230c03f0bea 0xf8a240c53902be 0xbec18f43e383ba 0x1a641668c4c8957) (w 0x11c422244ad8d36 0x12c617d86d6895f 0x21f2161c15f0585 0xdda25ac931002e)) (q (w 0x167c09086e700be 0x20c0b243778a6a 0x14d41f9408380fa 0x127e09c849e87e7) (w 0x594200811319c1 0x14bc210843916b6 0x6ea089c4e51ae2 0x7546fc44bf80de)))) (q (q (q (w 0x130e4ec8ce083ab 0x13161b88e731135 0x225a267c15f030d 0x1140b244d193de) (w 0x3f0c22144db97be 0x2d226fc6590caa 0xbc407644e7876e 0x34d417482aa81db)) (q (w 0xb440778b5d0b4e 0xaae264856b0aca 0x1e7c3d187110a09 0xf441ef82aa85d3) (w 0xaae07e80ed05d2 0xd1413f82ff08c5 0x19ec145427f8682 0x16942a442e98b4a))) (q (q (w 0xcbc51181ae8683 0x3bc3b985a5084a 0x234a197c4c905a6 0x19d419786f30fda) (w 0xcbe1d683a30992 0x1fcc0778acb1cb1 0x68c2e4834106d2 0x13242d483af0356)) (q (w 0x144c221856b0aca 0x130407741a38652 0x12c4298e5d1476 0x288c19b43a381da) (w 0x1e7c3d18a111596 0x212219bc1050f3a 0x110c48f80ef0cea 0x19f442443ad800a)))))))) (q (q (q (q (q (q (w 0x137a1efc0ef14a2 0xeb2231c84d1492 0xf7c1e489250012 0xeb600282e901da) (w 0xcbc4928009123d 0x1407e83ad0752 0x247c33a8b98865f 0xf241ef43ad8012)) (q (w 0x1e4c555833701da 0x13242b585650682 0xcdc1d68924866f 0x15ac19784c9000a) (w 0x118c1d785130aca 0x920d1c1a30a26 0x1e7463d8a6f1422 0x2944184876d0642))) (q (q (w 0x236c3c987c301de 0x3f4076856b0aca 0x961778e0b06de 0x198c39289e10115) (w 0x17245f487fb0fde 0x22e33a85a50982 0x159401285a50745 0x961d480fd0ad6)) (q (w 0xa063d287250501 0x3972088c4110221 0xc862d284bd0cfe 0x1282197c6b70ddd) (w 0x1fec40a884719ce 0x73458f8630866f 0xf1c2b18707164a 0xae42fa86390b7e)))) (q (q (q (w 0xe8e00a81a30422 0xeb600a87071649 0x25f4012805710fd 0x2431f8641130a) (w 0x18fc48f4025800a 0xaaa012c009004a 0x252c43f83af0886 0x2e0428983290c7e)) (q (w 0xe8c0048639004a 0x132c66240258346 0x48a0d1c8630e66 0xea4091c5a90282) (w 0x74c09c87148557 0x89a027c309009e 0x2aaa113c9890cea 0x15dc19b87af0f4a))) (q (q (w 0xebc11343379866 0x1eb45658bf6844f 0x6ac574851b0fe6 0x30cc23b84c90b52) (w 0x262c0d4851305d2 0xebc113861912aa 0x12dc2dd4227804a 0x10e403e811300da)) (q (w 0x33846b0812502c6 0x24945fb823d0802 0x2b2c5558a350f5a 0x1fcc4c487a513c2) (w 0x68c4fc87fb0fde 0x152c2cd86cf0b92 0x144c264822708b6 0x22144c585bf0ac6))))) (q (q (q (q (w 0x1b601289651ce6 0x2a5203ec59703fd 0x142c261819d0a42 0x10cc21c8d6102ca) (w 0x17d41d681cd0c66 0x18e415c8211085e 0x158c4b284e500da 0x1b601285bf078e)) (q (w 0xcdc2cd86cf13f1 0x16a45f4419d8992 0x24ec4b0819d08f6 0x301c39d81a90992) (w 0x676012806d0012 0x10720ffc5bf17d9 0x193c0ffc1ff07e2 0x14cc2728c3b1be2))) (q (q (w 0xb142e44227802a 0x89c0ce42c58992 0x1cea0cec56300da 0x67431c8a590c7e) (w 0x2292012c02500da 0x3d4159406d93de 0x241407788f4833b 0x89e3e182f305e2)) (q (w 0x1c7439880d10129 0x1d4c1408aab02e6 0x1c403a87a50e92 0x41742e48d350ff6) (w 0x256264837101ea 0x227a036c02500d9 0x13442b6800912a2 0x10a2159c02500da)))) (q (q (q (w 0x30ba095c6910256 0x34a46f8812b00ae 0x139461d864f0a66 0x9403680090566) (w 0x9600a85bf0ac6 0x1b659083a114e1 0x541ce827f1ee1 0x227c08d887e84ff)) (q (w 0x34a46f8812a8237 0x4ae00484e50a66 0x25ca159c55912e9 0x35c403442e99bee) (w 0x19d40508f71084e 0xfc46fb82e912ee 0x14cc6948df11ac2 0x1a600482b309ca))) (q (q (w 0x1a4174cdf712b5 0x942b184590f5e 0x2b5448d40698352 0xa9e15380ea85e3) (w 0xea44dc826b07a9 0x3264482817884d7 0x211c1688b5d0e92 0xb3c51d80ed06de)) (q (w 0x250c4bb83af182e 0xbce33a887b0c4a 0x2bec14e82f71591 0x20a440e87a50502) (w 0xc5c3b7847b0d32 0xebc2a685b501da 0x25dc0d4832905e6 0x18fc33a86251286)))))) (q (q (q (q (w 0x24159887b05e2 0xbce23d876e85e3 0x76c2248d5b10b9 0xbde33a8f8502be) (w 0x6ec16d82df1d5d 0x212c643820710ba 0x9ac11587ff103a 0x198c17b891b0442)) (q (w 0x59c24683af03fa 0x25cc2f8863b0cea 0x250c178853b00ae 0x1a400482b312ee) (w 0x37dc00a8563004a 0x4ae09582e880d3 0x305c2da82271641 0x15c41b88227875e))) (q (q (w 0x250c44d887b0ad2 0x4ac6fb862912ee 0x4ae03480250ac6 0x109c48d839d07e5) (w 0x131400489750076 0x2c3402b89730a76 0x13946948df101ca 0xba66fb853b12b6)) (q (w 0x1e4c0778f710795 0x203441f87c91a1a 0x19d4638879d0f6a 0x17c433a80a10812) (w 0x15c36489730c72 0x40c2b4857106e2 0x244bb89751136 0x37dc0b583ef0a76)))) (w 0x158c034812b05d2 0x69804a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,712789),(1,9150454339406364327989),(2,1491011),(3,16711860310),(4,2040039),(6,14362550358),(7,127008962437172),(8,15101075511),(10,163),(11,12953264180),(12,124259512541362),(13,14631420108),(14,123709488111769),(16,9739988968855646052358),(17,1657384043480096785),(18,968327252440260661),(19,262474421747321318592741810201),(20,693277252043390531742139072530),(22,7896062248092404195380),(25,7969736621752241520786),(27,126458870366295),(28,175926223011857),(29,292766964819337236),(30,896314743211597958),(31,15638257893),(32,1121513969188003924),(35,127555161342088),(37,3468280653922062213140),(39,435608951709818714639712904668437329158148),(40,8818584112559025389730),(41,9445759910163886284988),(42,33551270586028712775786518),(43,136904567349401),(44,7674638256168252833927),(46,65289927318514506325500039),(47,65289927205902523059724340),(49,495449291633688638),(51,1121512867729973332),(52,1121514510956896309),(53,7969961830873352577159),(54,17613609744134317276197155227320877060),(57,3136216737648679788566),(61,1121519462786007127),(62,8227797330117551104022),(63,10268778631),(64,41210692791100320653266977835871010961),(65,9799082121),(66,10268778629),(67,10268844169),(68,17181909221),(69,544741071461373886575946620953),(70,11074052148),(71,210013029621815),(72,4685791280871062825118301246521479),(73,8560329707621518287023),(74,2150175606767259392028041615220761),(78,15384998935372755279892),(79,1013422626637553797),(80,4058747622507420229677),(81,968374536943902772),(84,47522051017481406482645613344060481540),(85,75566055071188231870718099),(86,8523395679932774555780),(87,61151749166266899152591288757907980354),(88,557138910629564697202163515527),(89,1072088112953683558589238837270),(90,210013231112254),(91,68916889204256288200212637),(92,111232981816206196163985453),(93,673463562138358127847624810504),(94,75264044995235554988318933),(95,77379554481080116186423441),(96,127555161325704),(103,56494339993988603185526910993064755220),(105,557135585493246925617446846596),(106,103364361756724),(108,138001326964788),(109,16040845503),(110,792313665255959397658694000693),(111,11611185204),(112,15101075639),(113,968374535534575763),(115,436899197472710678),(117,1261054628464893969),(118,292768064599400468),(119,262470492037476332793661702193),(125,945818230016643573154752946220),(127,90170222338100),(128,14832804046),(131,9445723863772801810592),(132,7140101458947501073170202454581273),(134,84122639949876),(136,31435797935118356612022277),(137,446488851361889244125355925323361628782689),(138,117107988783156),(140,86321931657268),(141,8486461622547485261848),(142,84122639835188),(143,16711688345),(144,117108257234996),(145,436893148481249305),(147,53331683106841),(148,117107988668468),(150,16712016101),(151,954848893111279669),(152,7822104116319625445429),(153,495431697165639702),(154,1945612220541485118),(165,8117414155484079988869),(166,552187755378171936426568073356),(167,123159665344608),(168,14832746653),(169,15503515783),(170,14094443003379419758654),(173,7969952807179208827016),(178,9798992004),(179,136903627317395),(180,463924094107779127),(182,9187455935386055524416),(183,484618588364569441975596128628288545595417),(186,14295474228),(189,153933305790469),(190,1031422181471461428),(191,107602515359838785642471492),(192,15369281588),(193,56494340006366492162824743079242678276),(202,136904298430492),(205,1117019157935292471),(206,292764215905853465),(207,1153042464644800685),(208,14698553488),(209,5030582340310521598297119799361561),(211,1117010915356762244),(213,53330676514869),(214,8486204891529061244949),(215,1927597822032199750),(216,1042402336429189760513464631348),(217,762656900146834892375619485716),(220,125359426814007),(221,96768164659336),(224,117659958190103),(225,127554490237064),(226,1032519372133498307857541931033),(227,66498963579883003948712076),(230,15503581351),(234,53174799168548895386719700154031742982),(236,9445723853326367604788),(242,3837386685926324232217),(245,1013427027100229785),(246,66498890031611783951884340),(248,227056064151631),(249,67707815756635976940830868),(250,15237447501880391573508),(251,63477898743232356870054719838562721812),(252,140752723869884),(253,69219305198682468769243342),(254,267427088820346116531546497086),(255,75263860487258571680022625),(256,7464199112992829002551229451452432),(257,463924094107779137),(258,1860123000981610558),(262,1315079681447600132),(263,1315106069726666756),(264,16644882537),(265,11611185285),(266,15369347237),(267,118209782014004),(268,16711983320),(269,15369281669),(270,549495786166796358),(271,12101532540046731223110),(272,3837386673831025221670),(273,86321663098932),(274,12282290311),(275,2150158270166174269050539143798804),(276,1026915284114505781),(280,136353804878006),(281,31435871780642546117894169),(282,12282355879),(283,11745419399),(284,12282339380),(285,7563885732482891530380),(286,15503646887),(287,1044931881714614408),(288,8412688192238989238404),(289,16644489303),(290,534855084482612849236295213109),(291,31435797993682744155455493),(292,1153058958862680236),(293,8560325178182092259462),(294,11208532105),(295,4501501009324749226046),(296,7969700589106730508421),(297,463924091624529945),(298,15637815461),(299,128103373414452),(300,30240126738452),(301,8302034751047588880529),(302,127555161342116),(303,7121267465752837111860),(304,8486502191234995904659),(305,633900864914280313079223001113),(306,1121514519010713734),(307,74959304431815865608011825),(308,56631359045687),(309,1022603762376551679727675826229),(310,1013428127953789062),(311,8781690635959162945719),(312,1806001728584532012),(313,25636380731),(314,959372834039275653),(315,8486515704233572622542),(316,4058720597063177510932),(317,125906363514932),(318,102266259734690),(319,14905793452759612661823),(320,1950094376336465940),(321,103366039478324),(322,252565763055637102942576877574),(323,111234309981779505667915821),(325,60479649857598),(326,1837526928459399234),(327,14094924818162213330991),(328,105016045478050),(329,102763675765575525170003988),(330,6896712543703496560642099014475796),(331,100615381483572),(332,238048629940272),(334,1860043827621380134),(335,117661972496408),(337,4543725269871864853119043906969736),(339,33249297345011339902525457),(341,436893148682575897),(342,64383085244720413609607220),(343,6287809439765410196378455652925462),(345,126454374121568),(346,12953460909),(347,999917328065290387),(348,16644866153),(350,62871743399174749788635270),(353,968378385771470900),(354,468427693869285444),(356,69823436044574058253271172),(357,16644751415),(359,210013633888321),(364,12953460911),(365,11879702673),(366,999917878962077875),(367,11879686289),(368,12953460881),(369,119860593524838),(370,1044961022799544372),(371,210014103363639),(373,105565935509648),(377,269902968640626434001976442908),(378,1878034033922203674),(380,12282388532),(381,12550823988),(382,972894627433701428),(385,1878054376632369229),(386,125906699345972),(387,5497566633712541106244),(388,14906410421716555120693),(389,8523364136589280223366),(390,227056533594167),(391,103366375022644),(393,14094969864054159048751),(395,3911128627875230007324),(396,62569216823390260020969607),(397,1002834193910409017964586123268),(398,103914923008052),(399,103366039732276),(400,56631359037502),(401,97867541938228),(402,846774597487591476),(403,103365100077108),(405,436899745752342553),(406,96725429056282854917644313),(407,129757137567923),(408,140754200338648),(409,1603340847884836949),(412,4624924244112600370573806167687221),(413,3791545929240572208237919471444606029438009350),(414,57733181580107307937882248),(416,53331683303486),(419,70126220964835477874401430),(420,7822239228153448603702),(421,1062184593820041681650153889812),(422,549499632041295927),(423,436895897662758932),(425,117661972742198),(426,1008927826794635420),(427,12684861492),(428,77378373754336014643904687),(429,8560329705974398378119),(431,16644751572),(432,100067571884085),(433,136896043286552),(434,1117016417613045964),(441,14905446628856040898589),(443,1157543316029644852),(444,32038784983802034472189980),(445,12102181084232870838297),(446,1117009266021425205),(448,23623114769),(449,123159664394264),(450,103915527094429),(451,123709421002838),(452,103366375276596),(453,100615851122740),(454,954848893110493205),(455,16644751542),(457,210013633830977),(458,100616321007668),(459,968391031027605556),(460,129757876101284),(461,7084410015748688412725),(463,127558718603437),(466,1860113651978715223),(469,65289927183388373817696388),(479,65289927183388373817696406),(480,4021840609816753848364),(481,7969961819877565243545),(482,12819284141),(484,292764215905984532),(487,436899745752399889),(490,124829560837006695051616318),(491,118210252169351),(492,69521204589672050697101462),(497,7121298999746992775321),(499,972865490711134353),(500,119696643127111071736283165),(502,75263823593770421912314005),(503,548888),(504,136904567349461),(505,8486470664937018941593),(506,881488572200653370440024850517),(507,32039855016569794759639046),(508,972894627769270405),(509,1121514519010713748),(510,60479649742903),(511,140749368041524),(515,1031448024156119190),(522,1873556825593995332),(523,8449577176787116400692),(524,125358554316997),(525,116561924366468),(526,125358017388676),(527,1026939476591665204),(529,53332153065494),(531,616559429491437867761220231230),(536,762639980793634386975482355762),(538,8191327264457945718919),(539,4462664967283387007182228157538357),(541,945893788249353914594907111460),(542,8449581681490282053765),(543,13171245513746675957780),(545,7181353014),(546,8560320698774942154901),(547,103915527094324),(548,124829560837024840080490599),(549,136904567333017),(550,30528513252088372059619348),(551,97024266985870224033374270),(552,100617059221556),(553,9445759910163886284960),(555,1567305453124837404),(556,1567305453124878364),(558,15053020595190753755202),(560,1040457422433869977),(562,123155570753623),(563,932334193106534532),(565,304565289076457720656460890156),(566,136904230830167),(567,70124671231164953828556962),(568,124807187562548),(570,262471399174598938578800623644),(572,59152755433121046056936128967443071012),(574,125358352932996),(575,8302007694811181654068),(576,8302034750496356745369),(577,96768164429861),(578,123709285892160),(581,1481743657945833557),(582,10268852361),(583,15906668685),(585,824255499839086727),(586,1477237858758156356),(587,123160269398222),(588,6490633536406537415904677813338116),(589,124805576818740),(590,8412728726289265606860),(591,53171269930242354179009198772879147012),(593,7969862720892540354693),(594,13134550210374361849933),(595,869299194304897169),(596,1261054628599341081),(597,103366643712052),(598,911172231297010827590519062632),(599,70126147101300737210228788),(600,1017933926738911284),(601,1032498816114906718314271637556),(602,1026875694917255192),(604,106115154214964),(607,96768164659209),(615,7932924198398115086472),(621,841843357376892388499343917076),(623,210013902258241),(624,2150098843603716468584700197396489),(625,1540282755445891091),(627,210013231112247),(629,131404324462644),(631,9224371956933029240979),(634,7859245309593845407878),(646,9187491977385200558225),(651,881516675039932465394288345092),(653,14905446644799228059701),(654,58337607596433072847077536),(658,14966907031),(674,1860043827621642278),(682,126035018123768025208995866),(686,122608030015634),(687,980480551227314683644918382654),(697,887312490618208308),(703,1153058958325850164),(704,1126036810805813300),(705,8302025742199402209332),(706,1261037034668236817),(711,968358592548855860),(713,1013428127953788980),(718,193520556793885),(719,990910129816936500),(721,1819630178432196668),(725,127000036171829),(726,42539859947085276503592313269042782261),(728,136355348324452),(756,959370085729984564),(761,1121518367436087446),(763,15436906723),(768,140751783829556),(785,9261089778302876565556),(786,8264825944947502260245),(787,127003794268213),(801,90170490822708),(802,102769504914180969685262345),(807,1121517267924459716),(808,32946955232168386186657838),(811,10537295924),(813,32644834507279763107266628),(815,67077122302032),(816,15385431289735223615540),(820,31133049881308641494245398),(824,130307430383788),(827,196819494387791),(828,684603224292237336),(840,5756068781163868618805),(846,68010010412627078923042869),(881,117110606028852),(898,864791743836618804),(901,170427993604121),(904,3449113),(905,1031441424602669108),(906,1823994134176776196),(907,116009483796532),(909,1751958533056086060),(910,122414069709916001290829830),(912,70126147123832480853164084),(913,153935184863237),(914,3547445),(918,3318025),(921,136349105725449),(923,1769972931565568044),(925,14227914836),(926,999917329071923353),(929,2629913),(931,3514649),(932,3547417),(935,126454038601752),(936,8620296459796363778001112220139586),(937,3547421),(940,3547423),(941,1121522216397873300),(942,3252517),(950,2398355979149095649300),(951,262472305979671133941301526556),(952,1819512527466643500),(953,1842030525603495980),(956,4259926922427281470161473885128972321027473454),(960,123709488275604),(962,51177427936563469212387987540404125700),(963,549486988798468121),(965,8539156906375245416729863998611478),(968,3547447),(969,14942340130748496445506),(971,11363649248705133256724),(978,3547457),(979,14352026303792258015238),(983,3318109),(994,8486470664936548933766),(995,954846144130785364),(996,108210962388052657274740804),(999,1117016417277452433),(1002,3514709),(1005,1044962122310992038),(1006,131403921899695),(1007,15237834820797416063063),(1009,136904298897556),(1010,11363577191111498047513),(1013,463906499438460975),(1024,46732935602201),(1026,3481957),(1029,3383655),(1032,3481959),(1041,3481969),(1045,1860053722890649650),(1048,30528956037008634526974032),(1049,83572548050968),(1051,136354073264332),(1060,4058752123908024418352),(1061,13134550210374361849892),(1064,129757070459037),(1066,123709488275589),(1078,10810269462086988431426),(1092,2398346975800010866710),(1094,36876296250373396186456102),(1109,262472608284849956900842233900),(1114,126034501659974902866935813),(1116,6936846556150166541254919729627140),(1119,196819494412358),(1123,1013430327178879126),(1126,29319919527918515213860884),(1129,4058752123909970722864),(1130,911193692718942752470245113936),(1150,3579082725447514112020),(1152,10847946552926781366297),(1154,1787965337627672585),(1157,999917329072046233),(1182,463901001544572935),(1187,9445602261083559796881),(1191,1396151622304178198),(1195,136349240836228),(1207,1531279404348096532),(1224,126456722956352),(1225,12618036870511105556559),(1226,75567014373941497767108661),(1227,2892057),(1228,3481929),(1232,108210667240147478123126831),(1233,210013029818430),(1234,3416421),(1236,118761551274131),(1238,51682885181447),(1241,11363577188362450542617),(1242,3383639),(1244,3383607),(1247,3136225745947647483926),(1249,1071984270166614182),(1251,210014909030462),(1255,1616852743728062486),(1256,1589822349669490710),(1259,28412966764657727714304022),(1264,3383679),(1265,1720475674110312499),(1266,32039670540121858879045636),(1267,10330559503190271901704),(1268,91880723694654925561864201),(1269,141303955062848),(1270,13208364209916567396422),(1271,53330676457501),(1275,3137889),(1276,549495785898360912),(1280,226505905651792),(1284,1855543526596149296),(1287,13134550210373355077668),(1288,3416405),(1293,1860038327513047062),(1297,3514721),(1299,1932097572764876880),(1302,3726679203736405581906),(1304,16712007873),(1306,1720442134173589559),(1308,3579060199205053530137),(1309,495447640419844144),(1311,193520556802065),(1312,1044962122311254214),(1315,11363577185613537116185),(1320,262470492037476332793191841836),(1324,136904768676053),(1330,9445723861023284641954),(1331,210013633888318),(1332,972894631594533012),(1335,3416373),(1337,2793781),(1340,257522056684620191652699734036),(1346,3579082728199984545812),(1355,7637744768020833730696),(1360,140752253313133),(1361,1860038328989499414),(1362,1589875678131183638),(1363,2695449),(1364,1013428677710069908),(1365,1819630178432196661),(1366,18790686727),(1371,226503757905980),(1372,71637267518359673010102420),(1380,21475369008),(1381,3449161),(1382,3837359668177857445896),(1386,382841706145816601),(1388,8523409190731657134287),(1391,194071990353982),(1393,1387141674270367780),(1395,108210298305266000844955695),(1396,23623114832),(1399,175926222970928),(1401,3514711),(1402,3579091736498750930966),(1405,1860043827621445694),(1406,2109620688359891957056469400207368),(1414,8265109703064537825376),(1416,3394583752915957235732),(1420,3579091739246523301948),(1421,1026926273861558336),(1424,2398355985748044693524),(1425,23623114844),(1427,136904768659609),(1428,1441187619047702545),(1430,140752790978779),(1432,1531279404817883218),(1439,1026920776303419446),(1443,77379554463065164028715092),(1444,1531305793096949828),(1446,262463237744553761984097697801),(1447,881479806750249125659288428580),(1449,68010194893611054184792209),(1453,1477237858892300356),(1454,1783483730447679532),(1459,1477236208819634246),(1460,71637267518373420260819076),(1465,2924873),(1468,15384967400829044949012),(1471,14905446626656480772125),(1477,911155304527552617932852166684),(1479,68010194893611054185111712),(1489,16711950549),(1491,7822122132367738052740),(1495,210014909030494),(1496,29319919527915765226725398),(1499,463926293265170497),(1500,12886466733),(1504,3800484194427941085222),(1505,1013430327178879174),(1506,15385052987366054330388),(1507,1117010917370028164),(1510,11363577191111229612061),(1512,175926222970897),(1515,109413689344135),(1518,21476384833),(1521,32039153918684608174850087),(1523,14094924818162213699654),(1524,4058770142156972343376),(1526,15034212557),(1528,193520556818511),(1531,812187197062890234389511913540),(1534,1126026365982359730),(1539,126458065182804),(1540,1044962122310688903),(1543,8560320698771720708229),(1547,423374103127695380),(1549,8523368657784918950023),(1550,105565935607982),(1555,13208364209916567396390),(1558,118209782268051),(1559,1026943875309674628),(1561,262471399174598936929398964252),(1563,792313664112126144452275257348),(1564,140753327587451),(1565,9187478468785342161058),(1566,227054990139414),(1570,436899747094577172),(1573,4021840609817089490993),(1575,106115557081250),(1576,136354945851492),(1582,8117526774611486359576),(1583,12544240884268098887705),(1584,1477237858892283912),(1585,3579051200253008257049),(1586,3394583752915957219336),(1589,3210003715043230949396),(1593,140754200223957),(1594,843863),(1595,869296994543485073),(1596,693309292636407484270724194324),(1597,14647012062339038109700),(1598,210013231210558),(1599,83019638169665),(1600,16040706239),(1602,1720545488266518553),(1607,53332421550142),(1608,1396149973036507155),(1612,153937332346899),(1613,3579091739247865479188),(1614,3394583749619435642900),(1617,210014103674935),(1620,67076719607873),(1628,1787965337627713540),(1629,15385039467769401614361),(1630,170427993727001),(1635,14942159967518256676868),(1640,62871706672328035255042184),(1642,12101532530699741110277),(1643,1261038133911388167),(1645,63473111515171870472424841486235263020),(1647,17614339990118186069326309215617474566),(1648,990910129817288852),(1652,108312969494662),(1653,12953559092),(1654,15680218908593989484561),(1657,1657385142991724561),(1659,210014103388219),(1661,8302007728900404772999),(1662,9445602263833748308143),(1663,74961592143371466979074180),(1664,436899745752399932),(1665,2398355985746165399560),(1666,129757137567931),(1668,8781690634858913194150),(1670,210014103412795),(1673,8412688192243149996164),(1675,193520556802127),(1677,67103352950441142543122578),(1679,1616826354777866278),(1680,14942340134597927993410),(1682,3579091735398031007769),(1683,1878047779361161236),(1689,9445602263833278390417),(1690,3579091732646768836616),(1694,959350843269759108),(1695,3579091739247865643028),(1703,1396151622304153625),(1704,130307430326404),(1707,3456759802610970293228846808983953707041439748),(1708,8523368657784918974599),(1712,117108525670534),(1714,119859250946199),(1715,140754200223897),(1716,193520556818524),(1719,16711950552),(1720,118209782145156),(1722,193520556679197),(1727,126458200227942),(1729,14906410421716555063325),(1731,4058720597063177470007),(1735,16711876801),(1739,7969961822626344386713),(1740,136904298946775),(1741,56631359102998),(1745,10330568524685056909337),(1747,4058752123909836505136),(1748,3726679202636424151060),(1753,972895731307823254),(1757,549492487162134590),(1760,136903627808961),(1761,210013029818447),(1762,107598382910851810972704773),(1764,77378373745327714468077713),(1766,990910679573217349),(1768,3800484189481279455252),(1769,1477237856945774609),(1772,1022440824968487108),(1775,86441664509200697686990870),(1777,7969961830873688367239),(1778,1531279404817883156),(1779,1441187619047645213),(1784,990910679573217413),(1787,16711950551),(1788,435607954788752551008007783661828038639622),(1790,1261037034668236822),(1791,13577299093589848498221),(1792,12544222866020157857817),(1795,1035933473921753152),(1797,25692072022796618007199769),(1809,1126029664315736221),(1811,62871263855893024783581320),(1817,972895731106570390),(1822,13023838211936606199833),(1828,2398355985748178911254),(1832,238047958835225),(1835,999917878962176135),(1837,1121518367436087431),(1838,495449291633590334),(1845,33249445004552116728627268),(1848,972894631594533017),(1849,118211795460249),(1851,1130525566757953671),(1854,238047958605844),(1857,123709756727450),(1866,1013428677710069956),(1867,15435694147),(1879,8707854090377985540253),(1880,21475369020),(1889,136904298913945),(1890,53332622712849),(1907,1657381842846081063),(1908,123709488275652),(1909,32946918338680239438708785),(1919,119311306506264),(1926,1116979029519540358),(1936,463926293265104934),(1939,32038674285319895036256262),(1942,1657385142991986736),(1949,15053020595190955098178),(1950,995408777883877400),(1952,999917878961954963),(1953,140753327849651),(1955,954848886466486293),(1967,1657385142991847469),(1969,27649646686),(1971,1071984270166999175),(1976,1819512527936544812),(1986,7969961814378463568008),(1997,6913007703),(1998,4058720593213074628633),(2003,66498188942734347585355909),(2005,13208422760010325221414),(2017,1720442135247331383),(2023,115465624466195064384446558),(2025,454916894383292445),(2026,869295345343234198),(2039,1878056576125411410),(2043,6715299436706505596949),(2050,8412399899736201928725),(2067,869299743725289634),(2077,15089819494548301324294),(2078,210014908694575),(2081,304565289740617075101947936796),(2101,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbbc1d4851b1c91 0x395c49281370b2e 0x59416487af1836 0x262c42a89a908b2) (w 0x259429884e50352 0x4ae012806912f6 0x165c2108bb71305 0x35c467f8de3080e)) (q (w 0xba642a853109ca 0x9ac1d4879b0611 0x8444c482e9124a 0x11640b287af0256) (w 0x6a44c588551352 0x944bd89650a62 0x1d2463c412b80d2 0x299c51d8847059a))) (q (q (w 0x20dc2f2809b0b2e 0x78c5a982770f9e 0x19d431f82a710c6 0xd1a13bc0fd0c32) (w 0xcbc3ed8a410a4a 0x8f4335803f0bea 0x1e943ac804e85e3 0x25bc53c87d70416)) (q (w 0xbc44c182b90812 0x1ebc2ba84dd0aa2 0x12c23983670a36 0x158c2cb85b906ca) (w 0x25544c5802512f6 0x200449283af01fa 0x303c11f404b80d2 0x1f6c0b280930436)))) (q (q (q (w 0x8f401f85f506b6 0x108409b844c809f 0x6c25d8bc3118e 0x24e0f1825b0bca) (w 0x86e0758aa71ba5 0x218c0f18b530125 0x260c15c84090436 0x26240258f41009e)) (q (w 0x6a4400892504ee 0x221409583af01fa 0x1a42b1802512f6 0x1bc40e285b08127) (w 0x305c1678367107e 0x3f42cb83650b9e 0x271a0e2c2111312 0x278427e821b8d4e))) (q (q (w 0x5e43a0873f1422 0x4ec63d89050816 0x26fc3f580ed16ba 0x3f417783a90792) (w 0x2c404b81648277 0x2e2a058c1e3152e 0x2b2451d87a11046 0x20c058425b875e)) (q (w 0x5e43a481348163 0x33415b89050842 0x32c04d801a819b 0x20c0f187cf0162) (w 0x1d24480829c8037 0x11ec34c8829103a 0x6c2a583170ede 0x1fa43b08457019a))))) (q (q (q (q (w 0xb44138873716ba 0x249412d82cd05a6 0x7141d7880101da 0x84433a82a710c6) (w 0x6a44aa898b1312 0x158c095888501fa 0x1a4012897b0126 0xb6c16f80b68037)) (q (w 0x10cc15b80b1009e 0x4c2049c015106e 0x20c11d82bd0016 0x24c616809b08be) (w 0x24e0f1823d0f9e 0x22d43a48cb902e5 0x2fdc32887bd0f6a 0x2d743f487ab08ae))) (q (q (w 0xb4c16882710e6e 0xcec65d40b1862e 0x4fc09c8a6f1422 0x96c3b6879d0cfa) (w 0xae420480b11592 0x1b4c277804f1306 0x25544c585130a96 0x3b40d4804b0c32)) (q (w 0x200449280fd075e 0x158c01288850036 0x2b22058c0690256 0x218c16a80eb0e86) (w 0x12c49280b10126 0x25ec2b1801b1002 0x4ac27981a9004a 0xf9a00dc069110a)))) (q (q (q (w 0x27c0d381df0a72 0x6c012897b06ca 0x410c51a404b80d2 0x28ec3cd867b13c2) (w 0xb541d5892507a2 0x27c1d7804b10c6 0x262c2cb836508e6 0x77c29c81a912aa)) (q (w 0x1a4012897b0036 0x6f41338a088097 0x62c032867504d6 0x5944c482110a5a) (w 0x19649280ad034e 0x1d7404085f9041d 0xbd45718b5d040e 0xa943c482d314de))) (q (q (w 0xd9c1c2894f1112 0x45c128814b026e 0x64c4928065003e 0x1b4c7418f850156) (w 0x2d4c3e784d3010e 0x39cc2f284bb1316 0x19600a853903be 0xbca040c15f077d)) (q (w 0xb3c34f854d0b6a 0x27c26b40938cea 0x2e3c0498989015a 0x208c4a781370a5a) (w 0x1e6c3d089b913c2 0x19443182d507a2 0x6a44aa898b075e 0x158c02585e50976)))))) (q (q (q (q (q (w 0x14e40ef8081124a 0x1a400d802512f6 0x12e5dc839a8037 0x24e1b88597182d) (w 0x2ae452888501ea 0x260a058c4370a15 0x29444c48797009e 0x1f94354903d138e)) (q (w 0x1a744b285711c16 0x16d44f08a6f1e82 0x1e6c3ce89250a9a 0xebc758819d182e) (w 0x3d41b889551316 0x6c05588a5110a 0x2de034802512f6 0x25942b48571044d))) (q (q (w 0x25544c580b70a62 0x229444280f506e2 0x1a4012897b0036 0x3360f483e6816f) (w 0x394081878112c9 0xea41358ab681d7 0x356449289890422 0x2594272826d0e7a)) (q (w 0x3ac049853906e2 0x8f424040ed914a 0x1aa44f089c71312 0xebc6f38b210f36) (w 0x24c1b8803b124a 0x2dc00d88a501d6 0x6e012806912f6 0x3974368847b1895)))) (q (q (q (w 0x132432f8be911a6 0x19d42cb85f91322 0x244978c2f1266 0x13946f8864f1876) (w 0x363c00a85330ac6 0x3baa012c01b0a66 0x19d45f488d30116 0x60a034c63f0992)) (q (w 0x10ac03a87f11422 0xb1456685c9084a 0x312a045c63f0992 0x39745f488d30da2) (w 0x17e42d486750cbe 0x244c8856b1266 0x22a049c92f0992 0x24c58d89310b52))) (q (q (w 0x24d443889330ad6 0x22e004892f1256 0x222049c3bd06b1 0x9404580b78e02) (w 0x2a845f440eb8036 0x1324095c5a90cbe 0x242b1873b180e 0x4c638086c50c72)) (q (w 0x2b3209ac675049d 0x16a403bc40900ee 0xe7409a897d10c2 0x198c0498a6507ca) (w 0x1bc426486b70d9a 0x241c889470dda 0x5438086c50c72 0x132433a812a82e7))))) (q (q (q (q (w 0x242b18173113e 0x15b438086c50c72 0x197c400891e8257 0xe4437686cd0992) (w 0x5cc400888e82e7 0x3ac098856d0256 0x22c38080090ac6 0x39aa075c01b004a)) (q (w 0x18ec6e488330812 0x198c05b887d0be2 0xe4437686f10daa 0x21dc33a856d10ca) (w 0x242b180eb10fe 0x6c012808b0e02 0x2dcc1fa40eb802a 0x1bc442e86631ba6))) (q (q (w 0x25d43808391128e 0x25cc20486390012 0x592095c015025a 0x20c20c84930086) (w 0x9f4071819f0536 0x7bc04981a518ee 0x41c35b86d5091e 0x4b459686ed0de2)) (q (w 0x5409787010d8a 0xfd4103843e8087 0x3d0c04186630376 0xfac19f81ef05da) (w 0xb6411a83bd01c6 0xd9c1bf8c4f034a 0x21ec095812f0086 0x256c312800912ea)))) (q (q (q (w 0x1c04362812d165a 0x200448d4043802a 0x3ac43d895b0086 0x6c2b180250116) (w 0x15145f181ae804b 0x288c36883b90cce 0x27e472e8be90fde 0x72c06b81ce8117)) (q (w 0x85415180990106 0x78417084a7204e 0x122c6e94093802a 0x38e16c8cfc81af) (w 0x30b2075c1271249 0x844093c04f047a 0x25ec04985a90346 0x24e42b180eb0722))) (q (q (w 0x24e4bd801b0992 0x35840b28fa719c1 0x72c616855c8257 0x262404c823d0226) (w 0x129c7e790270776 0x2b2c65e89251ae2 0x7843c8880b13c2 0x1fec3f787f304ea)) (q (w 0x132415c8ae90346 0x158c00a85a90722 0x24c00d897b1272 0xa840a681128127) (w 0xeec1ed832f1312 0xf5c1a18fcf204e 0x4c005822502c6 0x4e00a85a90722))))))) (q (q (q (q (q (q (w 0x7445bf81b316b9 0x1c742af83b90766 0x1d403881391972 0x16a407a8d351bfa) (w 0x1fec3a987250e92 0x25544c584c915d2 0x24c45285670ade 0x24e012897b110a)) (q (w 0x19cc41b823d1a11 0x197c34c819f1312 0x1b3436a866304fa 0x1bb437881f901c6) (w 0x2ba43fa8823165a 0x15144c44099802a 0x2352071c22b047a 0x1aec19785230cc6))) (q (q (w 0xdf2089c33f068a 0x1a2097c0250126 0x249409389890b52 0x22144aa8563025e) (w 0x15b4452856b0aca 0x944bd809312ca 0x370c0c140698bf2 0x1c450889e112de)) (q (w 0x34d43f887ef00ea 0x262c07e84c90b92 0x15ac2d4898312ca 0x120a097c97b12ca) (w 0x1bc1708bc501c6 0x2b3443187f10fde 0x132420480770b92 0x172203bc9830572)))) (q (q (q (w 0x22e31d86750116 0x1de49280fd00ed 0x24c4428069025d 0xabc5234025804a) (w 0x1d0439f8a6f1372 0xbbc0a084a900e6 0x241463d817680d3 0x44070892480e7)) (q (w 0x16dc2dc81fa8127 0x38e2058cd481c3 0x6c097c0931271 0x960128df7004a) (w 0x34f2098c5370431 0x3bfc62e8df100d6 0x5ac289896509ca 0x61c0a98f0c829b))) (q (q (w 0x21c17081a7008e 0x722023c1dd0296 0x147c78686bf06c2 0x1be43178f670d9a) (w 0x1fbc1fe89e10ce6 0xedc02388630702 0xfc2fa89250b52 0x13240ee839108c2)) (q (w 0x940a6856d114a 0x11e2b1801b1272 0x25ec0a5c4c904d1 0x53402389890006) (w 0x6c49c897b0ac6 0x52c0014047804a 0x25ec2b1814d1312 0x5ce012801b1272))))) (q (q (q (q (w 0x1bc4208acb18c1 0x359436681870df2 0x2ae41ae86ef10a2 0x54c0dd41778392) (w 0x45c78681850452 0xe441f183c502ee 0x5de2d482b903ba 0xe043318ced0fe9)) (q (w 0xad416c88631d5e 0xae40bb82cd05c2 0x260c20483b7002a 0x15b445280030652) (w 0x6c49c8563029a 0x25ec0238173004a 0x52e0a58988808f 0x69c03f81530121))) (q (q (w 0x69a048c1171e1a 0x2440c58191010a 0x11c1e189250296 0x5342b688a503ba) (w 0x6c49c80250ac6 0x24e4012801d12f6 0x9a404540478036 0x52e26481178b52)) (q (w 0x5ac1b180571262 0x47c00d892f126a 0x11c6fb8025008e 0x9607a82588037) (w 0x1fea023c885114a 0x2c20b9c0f51cfa 0x2641ed83450226 0x6ec103831506ce)))) (q (q (q (w 0x3d40f782e10106 0x1c9415c84c9185a 0x13943fa88230ff6 0x317c4b285a913c6) (w 0x8f44c187f11422 0x49c59187ef13c2 0x249444288a50036 0x9ba058c97b008e)) (q (w 0xd0c1a286bb01b6 0x5c421081370a5e 0x36e15c873306f6 0xa6c5e3832f0685) (w 0xc541b3851d0426 0xb8404181bb040e 0x16a44f180b101b6 0x2b2c62f896509ca))) (q (q (w 0x1d243928a1113c2 0x1fec3f887ef0fe6 0x6c09389831646 0x221445280f512f6) (w 0x11c492823d185a 0x16141004047802a 0x204c573874905ce 0x1fec3c78827108a)) (q (w 0x2c6591834b1b4e 0x2f9a0bbc2531311 0x16a41398fab17c6 0x208c1478f5f0cbe) (w 0x1fbc3fa880b13c2 0x132459186751b4e 0x26244c5801b0422 0x9e20bbc88502ee)))))) (q (q (q (q (q (w 0x25ea0c1c6750b52 0x11e023817782ee 0x132407a86750161 0xbfc02886368163) (w 0x54813833f0d76 0x2f1c18c816480a3 0x20c0dd80510426 0x1d2456580db05c2)) (q (w 0x30b459187fb0fe6 0x94492823d024e 0x6c27281010866 0x5cc591402581ea) (w 0x13246d440518036 0x2494093898301b7 0x5dc012896500a2 0x229407a897b0036))) (q (q (w 0x1fea012c047110a 0x25ec00d8b231ca2 0x10ac7738f26808f 0x6bc2a282731ebe) (w 0x262c4c482110cea 0x1464f085a90992 0x4ac53483db0225 0xae404c80131ac2)) (q (w 0x14411e8127185a 0x202c4f08acb1046 0x1fbc3f987f51446 0x11c49284c91646) (w 0x25ec00d84e50b22 0x262c03440138722 0x4c4b281a9078e 0x2622023c885004a)))) (q (q (q (w 0x49c35389e1175e 0x2c8c03b8d3f0fde 0x249407e801b0b52 0x22140098965008e) (w 0x2d32009c02512f6 0x5e4154835101a2 0xcb40da83d311fa 0x961b880f5079a)) (q (w 0x5e40248075093d 0x1e943a488fd0502 0x24e42648b230ff6 0x6c4c5895512f6) (w 0x3a45568c36808f 0x1e943a4804701f2 0x25ec49c8b230ff6 0x11e00d898b12aa))) (q (q (w 0x11a024c3af1889 0x22aa009c8850026 0xcb41e685c51aea 0x1d2453787a30ff6) (w 0x11e1b887410e8e 0x14649c80930025 0x111a034c01504f9 0x545324077802a)) (q (w 0x26600a84668127 0x188a068c0151d5d 0x540ec40e9802a 0x41e00a810681f3) (w 0x13d2089c015128d 0x541484127802a 0x5ce00a8c3a8257 0x7b20bbc01504bd))))) (q (q (q (q (w 0x541f64185802a 0x67600a833c8327 0x101a00ac01508dd 0x67e3c088550d22) (w 0xb443c28a730635 0x1e7455583d305a6 0x1c403a81a3813a 0x2743a08179034b)) (q (w 0x6c0cf8965013b 0x3d400989551316 0x1444528371110a 0xce40558528833f) (w 0x2594272853110aa 0x3192055c0510026 0x6c0558409034a 0x221407a89551316))) (q (q (w 0x260c02888a506e2 0x395c6b040ab833e 0x1394298878101c2 0x386009858d12ca) (w 0x67e0288ad51109 0x25544c5801b0139 0x27644280fd00a2 0x28444f0821b09f5)) (q (w 0x2de20d2c7410e7e 0x1e742d785b507ee 0x1d7c555851b041e 0x326403880750e2a) (w 0x6ce1b780fd02f2 0x136418081550d7d 0x13c01f85f5047a 0x28444f0898909f6)))) (q (q (q (w 0x6cc3a0873f034a 0x67c492809d075e 0x1444aa898b0036 0x38444280fd0bf2) (w 0x1f473b404f8156 0xec0a089950d9a 0x1e040728531110a 0x1f602883af0026)) (q (w 0x249416482e91311 0x26a46b08d5100fa 0x14c43c088551dd2 0x4e028801309ca) (w 0x4fc09c80750931 0xebc5888c650f4a 0x3f420484ff0fae 0x262c00d801312ca))) (q (q (w 0x2ac442805112aa 0x38ca009c04f1306 0x3bfc272843d034e 0x10ea027c51302d6) (w 0x26944f080a90412 0x1fec3f887ef0eb2 0x218c2d483b70b8e 0x57c0c8892503ce)) (q (w 0x7c1fc8085026e 0x13c4c182b91a26 0x3bfc0358101024e 0x144c4b2814d09ca) (w 0x5ac4aa898b0036 0x4c2648939114a 0x3ec436820e809f 0xbbc18a81b70512)))))))) (q (q (q (q (q (q (q (w 0x3ec2d28cda80a3 0x1374028837506da 0x28444f084fb0d4e 0x1fc43f787250ea6) (w 0x172c20584030ff6 0x249408184c9150a 0x22944aa898b0036 0xa028c5f912f6)) (q (w 0x144035c0130652 0x14649c897b009e 0x192c39486190f4d 0x81c10580c100f2) (w 0x1942026c04d00de 0x1814352836d0626 0xb84026884b062a 0x28fc68b859b10c6))) (q (q (w 0x5ac4aa85130b82 0x1f5c39282ef0026 0x208c40287cd13c2 0x13245b38a110fe2) (w 0x37943e9899918c2 0x102415c81030036 0x1ac49280511306 0x25ec49c88a5009e)) (q (w 0x13e224881c809b 0x13445289ef12f5 0x4c00e8938809b 0x1df45e680ec803b) (w 0x13429c88a504d6 0x2624026801d0026 0x13c35040518422 0xb5410889890cea)))) (q (q (q (w 0x33443184cd003a 0x2494009853902be 0x9b2027c04d00a2 0x4c29c84e51ab2) (w 0x2594081803a80a3 0x74492837100a2 0x63401e81ba80a3 0x365c24682eb0872)) (q (w 0x33461683450686 0x13c028815f047a 0x741e380130a72 0x1f1200ec8a5009a) (w 0x5ac2898eff00ba 0x1362d48d86807b 0x19d44bd84c90036 0xc4b2404f9312))) (q (q (w 0x4c0278925007a 0x262400d82031272 0x3c3201ec97b0992 0x13e4c580e50526) (w 0x63c0c5810b0919 0x69c24684a280a3 0x740ee805102b2 0xc0c528405d8026)) (q (w 0xc8435387f10d02 0x1714031836f06d2 0x6ac1d78ca9191e 0x17449c40638b52) (w 0xb6c33180d080bb 0x26c06584ad05be 0x19405f83650ba6 0x16346798863010e))))) (q (q (q (q (w 0x17433a826b103a 0x77c29c8081124a 0x18fc00e8013007a 0x14e402e403d9312) (w 0x184c126863080d7 0x260c20085f5007e 0x268c0c38a2d09f2 0x19ec50889e1009e)) (q (w 0x1343f887ef0ce6 0x16a400185c1076e 0x774264803d0036 0x14d44b2801d1272) (w 0xe4bd801300ba 0x8ac5168c510c6d 0x1e444f083351346 0x170433987fb0fde))) (q (q (w 0x16a417783b7009a 0x4dc0af8523124a 0x132401e801b0006 0x17429a896512f6) (w 0x16a476240038026 0xf3a027c1db10c6 0xc2c43189250752 0x4c00d807f010e)) (q (w 0x394024405d807a 0x331a024c53512ca 0x274428d810501e2 0x16a40d585cb1936) (w 0x1242678925075e 0x13c264898b12aa 0x4c00e853512ca 0x25ec001805d0036)))) (q (q (q (w 0x17404881888093 0x740098049009e 0x1264bd8003007a 0x32c54b823b09a9) (w 0x13e04b8aef059a 0x13a02ec5a91761 0x1fec43187a503b6 0x3c341d385cb079e)) (q (w 0x5740d3848d124a 0xc024815902be 0x74009801b0992 0xbc0c8400392f6) (w 0x13b40568f0d038e 0x14e456c85b9086a 0x1ac001402f83be 0x11a401740498026))) (q (q (w 0x77c29c8050805f 0x13e009801d0006 0x20dc03281a10bc9 0x13c0d3809f06ca) (w 0x14e401e858d005e 0x124009801d03be 0x2c444b40038006 0x4e43b895f12c2)) (q (w 0x25fc4be80b11139 0x76194800510fa 0x141c680db0025 0x4e004801d0652) (w 0x4c43d880112b5 0x257c0a5895c8027 0xbe0c1897c803b 0xf61c6801d01b6)))))) (q (q (q (q (q (w 0x81c17080830375 0x374c425822b10ba 0x26644028261184e 0x1f4c1aa84971016) (w 0x19d42f880430f9a 0x25cc48d8c5f0812 0x21ec4ad89751136 0x14dc2998009007a)) (q (w 0x1c0436286390112 0x18e400985130886 0x14dc38080890d8a 0x166c3a840138a66) (w 0x102420187f50b4a 0x318c2e58279007b 0x24cc44884c90cea 0x5b4438892b1322))) (q (q (w 0x144c1c68013124e 0x72009c5330012 0x4014017401d92c2 0x132407e8a84805f) (w 0x5a443f40438812 0x21fa024c4c90086 0x110c2648043022e 0x7401780490a26)) (q (w 0x14cc00487010112 0x240c18932805f 0xbc438892b01fa 0x44c42e402f8a66) (w 0x266465e8dd31236 0x13fc3eb87d30f22 0x18fc04489730812 0x256c4ba89eb01fa)))) (q (q (q (w 0x24017887b125e 0x4e00985370a66 0x370a017c2e11a65 0x10e27d829501ba) (w 0x10c43f874f015d 0x13ec26f86ab09ba 0x284440589e11046 0x1fbc3fa87a50e92)) (q (w 0x172c20187fb0fe2 0x10e2648e97150a 0x6c4af84c90405 0x12600185330012) (w 0x132407e8da90085 0x343477387728087 0x2784411845d184e 0x1f4c2d2859b1016))) (q (q (w 0x13246f288cd0f9a 0x21fa027c4090cea 0x3a5c021888100c6 0x12400485130992) (w 0x68a024c0030036 0x6940bc81b300e2 0x25d44bb8943075e 0x14cc4ad80fd0012)) (q (w 0x18e29b887b0a6e 0x18c205807518c9 0x14cc4ad887b01fa 0x26845f140638a6e) (w 0x27b461380a10276 0x202c3f286750c7e 0x1f5c3e687a50e4a 0x1024035c4ff00cb))))) (q (q (q (q (w 0x256c4ba80fd00c6 0x12443d894312ee 0x14dc29980090036 0xc00d80130006) (w 0x9e401e8a848027 0xa01ec4c91646 0x1422024c0131b1e 0x16440c9812503fe)) (q (w 0x9444f84e514d2 0x13243a4894b0f4a 0x2c8c3fd87250ea6 0x10c4af8009130a) (w 0x9600485131266 0x10840808dcd16b5 0x4dc5658db31c66 0x132459188fd0fe6))) (q (q (w 0xea409a404389ca 0x194c32c8443126a 0x10e31f804280c7 0x23f448b81370891) (w 0x24ac59180270fde 0x18c00d80431276 0x9e28984c90c7e 0x741fd82031121)) (q (w 0x9c07280f50432 0x4c01284c90012 0x76024801b0006 0x9400e80fd0305) (w 0x6c00180130092 0x1241018870803b 0xc004887f0992 0x2f8a00ec01d0036)))) (q (q (q (w 0x19044be40259a1a 0xe741ec40278c7e 0x22fa021c009084e 0x109c2108137139e) (w 0x19d427283a9048a 0xdc4176806c8093 0x1b6c44d86bf01ea 0x31cc00f8df104ca)) (q (w 0x246c0218d7102c6 0x24bc33a80a10092 0x25cc4a1897712ea 0x2410c85f71bee) (w 0x37dc43d84e51b1e 0x246b78974803f 0x198c61c882a8087 0x129419989e506ce))) (q (q (w 0x201466b89b30cee 0x1f4c3a487251016 0x13fc08887d70f9a 0x24c458d80fd0be2) (w 0x9c4f5892b126a 0x217a036c2ef0012 0x1e64b984310a1a 0x1f64ad86251bc9)) (q (w 0x216444b81e30b59 0x2061888de506e2 0x3f47a38b4710b1 0x1f46cc86ff0102) (w 0x1df43e68bd100f2 0x24013826b0f36 0x1aa013c06d05de 0x247459f89111fee))))))) (q (q (q (q (q (q (w 0x140138443122e 0x8640218d8f0a26 0x19403e4027803e 0x250c497895b12e6) (w 0x9c19484431ade 0x363c28982190086 0x35bc43d401f803e 0x4c00e801b003e)) (q (w 0x27bc44f40138006 0x760b5800906c6 0x6ba00fc3b700b9 0x9e6d98421144e) (w 0x22fc40888431945 0x10e33a890b0842 0x244402185971b0d 0x10e33a811f1262))) (q (q (w 0x14ec2f98597004d 0x57c1018042804f 0x19c41974027804e 0x4045dc8bed0096) (w 0x1cf46d98e3317ae 0x39c40af83f30f8a 0x1324013404389ca 0x6c2728e71003a)) (q (w 0x14ec364863900ae 0xd3a00ec0030026 0x7a013c89f035a 0x9c0ed8051026e) (w 0x10241d483cf10c2 0xd8c4af897d123e 0x15c29d816b0012 0x134488401f8992)))) (q (q (q (w 0x47c00f86750406 0x7dc4be401f8992 0x1024508880b13c2 0x172c54287f10fde) (w 0x57c033818d01ca 0x15c29d8009003e 0x6c2648167091a 0x4c29d86c90c72)) (q (w 0x246a00ec01d0006 0x25d429d80430092 0x24bc02b89730012 0x109410e401f823e) (w 0x2cc44f286a7092a 0x1ecc3e6822f0cca 0x9ac110824703fa 0x17c431f82ef0752))) (q (q (w 0x1f345a440278812 0x246c0af8449031a 0x7c4ad8409004e 0x25d449789730c7e) (w 0x2400d801d12ee 0x5ac1f7811f0a76 0x4c0b3848d00ae 0x19c48b401b8006)) (q (w 0xc761801a803b 0x57471940038026 0x113c1e840138132 0x7e00182ca8037) (w 0x39aa013c73302e1 0x30cc23a847b08ee 0x1a9c57989928087 0x1684216821d035e))))) (q (q (q (q (w 0x12e1ce81348093 0x189c026cc751311 0x275a02ec00312e2 0x6e4492406586e2) (w 0x82410588b880cf 0xb641ee809280d7 0xe94500406d87c2 0x16842648f9b1312)) (q (w 0xc00f892512e2 0x1e6001838e803f 0x7c2d583af0409 0x24e43cd800312e2) (w 0x7c4bd807903d6 0x22941b8803900ba 0x1744b281eb1272 0x218c00f897b00f2))) (q (q (w 0x259429f815b03d2 0x7c4bd807900ba 0x43c2748aa88073 0x259429f8039091a) (w 0xe602e801f12f6 0x1440ad81570919 0x259429f803903be 0x17403c801f12f6)) (q (w 0x7e00189710002 0x181201ccf9b113d 0x25f4220806b0ca2 0x2240b882730772) (w 0x26944da89e11546 0x1fec3f887ef0e92 0x2ba40738af50846 0x252c4c284c90286)))) (q (q (q (w 0x21fa028c0f50012 0x1c7413f405d9f36 0x2542b780471632 0xdc4004894b130a) (w 0x51c09e81371f36 0x2402e85a100ca 0x47c4f78e06808f 0x7c00484650072)) (q (w 0x18e4028405d801a 0x11c49987010d8a 0x1fec3a48da3123e 0x3e6c26486790b92) (w 0xc00385a10012 0xc0038039003e 0x1c01b801f0012 0x17400f80090006))) (q (q (w 0xc00340378006 0x47c49a4039803e 0x47c49540479102 0x2e8c242405190ee) (w 0x7c01b80390002 0x196006887880bb 0xdc4001803b1231 0x704334403b81ea)) (q (w 0x31ac48f406b8006 0x7c004803b00d6 0xee02e80f506e2 0x4020cba30081) (w 0xe400f800300bb 0xcc201cc0370076 0xd4c14f81b90a86 0xc00f86ff1746)))))) (q (q (q (q (q (w 0x19201dc039006e 0xec00f800300ba 0x7a01cc039006e 0xde01c8037032a) (w 0x50c5748aa507c9 0x1c0408385a100da 0x24cc26483910b22 0x1c004897506c6)) (q (w 0xe463a80068073 0xee703892e8073 0xc00f8039006d 0x1440a18d9a8073) (w 0x2401c8d7f12b6 0xc00f80070002 0x138c39187148073 0x1e943a489b51556))) (q (q (w 0x26b42e487fb0fde 0x26144a584c90b42 0x31fc0c640518012 0x46c2a089a9091a) (w 0x244ba805110fe 0x3e6c23640518352 0x1c01b803900a2 0x35fa01cc003003e)) (q (w 0x1c028c0091f36 0xe44ad8003003e 0xc00f80070002 0x14c0df84528073) (w 0x1f8c29e86ff0662 0xe400f803700d7 0x18fc0f2891680f3 0x16fc15984850082)))) (q (q (q (w 0x1e401c80370012 0xc00f80070002 0x1b2c09681b88083 0xa7c00e85430dfe) (w 0x401c804100d6 0xdc00f8003000e 0x7612081648007 0x7e16b8d210ef5)) (q (w 0xde19480050695 0xae03a802b18c1 0x1e4a01cc3871259 0x35d42ce8d2117e2) (w 0x1ae1d98cf68083 0x4a03cc6ab08f1 0x139429a812105fa 0x167c0808003082e))) (q (q (w 0xddc6b340138006 0x7344e1407d8006 0x39744c48673007e 0x13242d08f9b0752) (w 0x160a040c00300ee 0x2494040897b0b0e 0x1c5c19183270896 0xc0908181072a)) (q (w 0x3e6c03d4081801a 0x20449c875b06c6 0x48400b8013001a 0x12c2006c00302d6) (w 0x70a009c0690006 0x1ee01f81531812 0x9ec389811502c9 0x20600182f9042e))))) (q (q (q (q (w 0x862041c3730b45 0x144c00688851dfe 0x2041558924810f 0xfc404384c91272) (w 0x2040cd8924810f 0x255c03d83f10992 0x17a423883270252 0xfc40c0808719d6)) (q (w 0x104c67d407b8006 0x14c4774811512ae 0x1ec4bd878110aa 0x1ee00184e507e2) (w 0x25c4026800f0485 0xe0a007c00300f6 0x2443f8ba31f36 0x3c03d8007001a))) (q (q (w 0x1dc1608014809b 0xbe4182827b005a 0xb6001812d0302 0x1fbc3a4817b03e9) (w 0x52426485c90ff6 0x2062d08f9b123e 0x27ac67587210d95 0x246c31f81e5125e)) (q (w 0x4b4016808112ea 0x134004800d0302 0x3c5d1807b000e 0x214125400d8006) (w 0x12ac034400f82ca 0x70c1ff823700ee 0xb6001807f0182 0x3540e181cd00ed)))) (q (q (q (w 0xb40b2800f010a 0xa72016c00301fe 0x1fbc0dd804d8456 0x15b46d385cb059a) (w 0x229433a83a90992 0x95c4c48965124a 0x190c0168639007e 0xf1c3838181001a)) (q (w 0x1ee44280030b7e 0x136a040cd0500d1 0xc072811d021a 0x21e11b81c2810b) (w 0x1ec44280171271 0x12bc193407b8006 0x1ec26480ea8123 0x1c44511810880f7))) (q (q (w 0x2562049c79f0f46 0x3439d8f9b00ae 0x25603d800d10ee 0x246001800d0121) (w 0x126c200856d060d 0xd5c308861710ca 0x22426480910dca 0x1940c0812d00ae)) (q (w 0x1ec04a80030002 0x6040968090812b 0x46401940978006 0x1a019c0030c86) (w 0x13412e40998002 0x21241e682cd0f36 0x2431f83a9180e 0xd9c0968181001a))))))))) (q (q (q (q (q (q (q (q (w 0x136001807b012e 0x278426f80b50125 0xd9c1d483cd0f36 0x151c289804d0127) (w 0x1409680970d92 0x2540b5807b0b7e 0x24c04b404d801a 0x24006895f0002)) (q (w 0x25403d8005009a 0x2c8c2008e3c809b 0x223c1a480938c2e 0x245c04a83570dca) (w 0x6043628097009a 0xc03d812d001a 0x3405b892a809b 0x27600183568137))) (q (q (w 0x22442b686e50125 0x25c04d8a31013a 0xc09681810112 0x13604a807b009a) (w 0xc8a03dc003063d 0xc19240938006 0x26e0018326812b 0x45204fc0030219)) (q (w 0xc09440a18006 0x2ae001820c8153 0xbea056c00305f1 0xc18e40af8006) (w 0x2de0018cea8163 0xe2a05fc0030711 0xc18740c18006 0x34600183968197)))) (q (q (q (w 0x114203bc00300ed 0xc23840db8006 0x386001849a81bb 0x12e2075c0030965) (w 0xc20f40ed8006 0x3d6001837881e3 0xa0a07dc00309d5 0xc2b940fd8006)) (q (w 0x416001857e8207 0x163a084c0030b01 0xc2cf410b8006 0x43e0018600821b) (w 0xa5a074c00301d1 0xc32141118006 0x45600186568227 0x5d207cc00301f1))) (q (q (w 0xc371411b8006 0x47e0018704823b 0xab2092c00302ed 0xc2c941278006) (w 0x4d600186608253 0x48208cc0030231 0xc11141218006 0x4ee001847e8273)) (q (w 0x60209ec00305c9 0xc00b413f8006 0x51e00181b0802f 0x17a06cc00301b1) (w 0xc046405f8006 0x5360018184811b 0x5ba06fc00301bd 0xc05141558006))))) (q (q (q (q (w 0x3fe00180fe8147 0xc120abc00304ad 0xc13d415b8006 0x35600180d482bf) (w 0x85a0b1c0030471 0xc0be41698006 0x5be00184b482db 0x21a001c0030585)) (q (w 0x244007807700fe 0x242007c13f01fe 0xe6401f802d0dca 0x8b43c5407f827e) (w 0x21e1d481410e16 0x25ea048c3b71939 0x13443d804d00ae 0x1a9c693879c82eb))) (q (q (w 0x185c1a683cd0802 0x274372867520d6 0x4b4362897506ce 0xea44bd8009012e) (w 0x5ac026800d12b6 0x25ea0bac13f02ea 0x5d449780b7012e 0x1340a74097809a)) (q (w 0x59204bc00d012e 0x14b416e815d02da 0x165c352861d0842 0x278433a8a670dee) (w 0x69c066414f9016 0x33cc066c8630276 0x3fc31c814f103a 0x4fc29c8057001e)))) (q (q (q (w 0x37dc44289890cea 0x221449c83a900fe 0x3e04b80111bee 0x198c81d8f3b0d31) (w 0x6a404e8e23019e 0x15c6fc88a480af 0x284441187470f36 0x1e243c6878f1372)) (q (w 0x353c2da8233127a 0x299c33a898b0282 0x1a9c35286cd0d52 0x24e41d489c70d9e) (w 0x262410880578022 0x134007800d12ca 0x1fe04b8131000a 0x33e3cd873f03a9))) (q (q (w 0x1e4441180b9010d 0x211c42088430f4a 0x4449c83a900fe 0x19d4007898b000a) (w 0x25c09882111312 0x1a40578094801f 0x73400982e28023 0x186431786310866)) (q (w 0x3ec0e680108027 0x1f6c15f823e8023 0x11141cf80130022 0x1844243841b006a) (w 0xfc09e800d027e 0x3eaa007c00f0bea 0x4644686a91a3e 0xdac009c19705e9)))))) (q (q (q (q (q (w 0x13740cc8554806b 0xfe36785af0ad2 0x8c203fc09906bd 0x222007c00d001e) (w 0x3e04b800f0dfe 0x3c48d81311249 0x9414e404d809a 0x964f0867515f6)) (q (w 0x3c006804d06a5 0x1dc11a8014801f 0x2f1c018819c802b 0x1dc11a80db067e) (w 0x57c0ad813f015a 0x4fc00a4031801e 0xc4096815b015a 0x1f1c0ce4015801e))) (q (q (w 0x3411a80db067e 0x57c0ad813f015a 0x3c0ad8077001e 0x54006807e801f) (w 0x1cc1f4400d801e 0x288c01b8d7501e6 0x47407e8164801f 0x2840548164802b)) (q (w 0x2a404680928063 0x2840b0811e806f 0x2b40b4803702ca 0x7343428d08809b) (w 0x38403b81010c96 0x5646748103005a 0x1c1c73981f302ba 0x221408680d10242)))) (q (q (q (w 0x48a016ceff001a 0x2494039c3a90992 0xb4411781d480ff 0x6c008879b0e7e) (w 0x6e1d4867507aa 0x360c0ea89970081 0x1c44648800e810f 0x1e6c3cf87a31372)) (q (w 0x1fcc0a2878a801f 0xb4c1688041010e 0xea40078aef1b06 0x259403f802c801f) (w 0x13449c897b12e2 0x3fba016c97112ca 0x36ec2e287f10d4e 0x37c12440418b52))) (q (q (w 0x27408c811301b2 0x15b40204087801a 0xb43838087114a 0x25ec49283a91306) (w 0x23a020c00d110a 0x25ea043c5c913ee 0x10649c804100fe 0x26c1ae80df00d1)) (q (w 0x3540b2809f0216 0xc0b4807700d3 0x3040b2407f8146 0x23e0b48089822a) (w 0xc0b48c1d00d1 0x1a644280038146 0x22941d785a91a49 0x24e44bd8069011e))))) (q (q (q (q (w 0xb64b8802d0082 0x594020c08d0135 0x5a405b801480d3 0x2a40204015815a) (w 0x2245d3404182ca 0x3b40b180fd1faa 0x2dc00b80ad02d2 0x1a609c8068812b)) (q (w 0x162020c11d0081 0x2c20e847d0912 0xa144b7400b801a 0xb840f08058812f) (w 0x2ba41c084bb10c6 0x299c1588cde80b3 0x278419a81d7016a 0x1fec3f787910eb2))) (q (q (w 0x25540a083b700b2 0x11400b88851316 0x25942b186ef091e 0x1a408d8095124a) (w 0x1b3435480b7022a 0x139c22e4059801a 0x28444f084f9081e 0x34fc3f887ef2076)) (q (w 0x262c4aa80590b8a 0x260c4b28017110a 0x11408d8095124a 0x1a9c05b811500d2) (w 0x1662d4800d0d9e 0x1f5420a8675012d 0x201c4d28e6b0cb6 0x1b34377817f0cc6)))) (q (q (q (w 0x25e20486a70d4a 0xb44b8805912f5 0x218c1708e2680b3 0x2ba41c080a70976) (w 0x21143ac8a2303ae 0x5041db86f9108e 0x2b340378017110a 0x260c20482b90992)) (q (w 0x254492896512f6 0x1642d4800d0236 0x166016897112f6 0x1a9c08285631061) (w 0x1de406e40998d9a 0x18dc4d289e10bde 0x1fc43f7843902a6 0x21c339867d1312))) (q (q (w 0xa2c1348ae90682 0x24941db82b90992 0x260c4aa80150082 0x344bd85a9016e) (w 0x24941db8d24802b 0x16a400a8965012a 0x229400b888512f6 0x5602c802d12e2)) (q (w 0xb61a182250061 0x227202cc4c90115 0x21f44bf891d001e 0x2f2007c00d000a) (w 0x80a04dc00d0a66 0x21fc264809b0ac6 0xcaa04fc07d0012 0x26e04f809b0ac6))))))) (q (q (q (q (q (q (w 0x396c0b986e70081 0x3c498409f98e6 0x16448f400f801a 0x165c004809b0886) (w 0x16600a8007013e 0x1fbc1da81f10ca1 0x39745f480870d9e 0x19d426489f90b92)) (q (w 0x16449989110be2 0x18e404f8597001e 0x46c52c807d000a 0x540038009009a) (w 0x14ec08c805e801f 0x26e134891c80b3 0x1324004897d011e 0x10ac01040a1801a))) (q (q (w 0x1cb4700845509fe 0xf043b88403043e 0x2b2c4118d0d0d32 0x1fcc3fa8a1113c2) (w 0xb4416987f10fde 0x15b46d385cb05aa 0x18fc26480a1113a 0x24c44ae897d0cea)) (q (w 0x86006800912fe 0x2861038bc5107d 0x36403d89c701ca 0x1904377832f0d9a) (w 0x343463e80ee8147 0x124441088411e5a 0x28c2b18f3d028e 0xea473586630cca)))) (q (q (q (w 0x190420484c90cea 0x27443b888110de 0x10a053c5f1000a 0x10e33a863b0be2) (w 0x10c0fe86630145 0xc343f740438ac6 0x10c6808b2301ea 0x18c72e82d30b36)) (q (w 0x8b426483211092 0xea431d86750022 0x23c04e80050352 0x54003800f0042) (w 0x3dc4021804e8153 0x199c22e87932076 0x39ac2cd85a50cca 0x19d426484090116))) (q (q (w 0x2a422189170c76 0x6a401085f1014e 0x164022808f000a 0x1c04e811500d2) (w 0x21fa021c00f002a 0x24021891f00e6 0x4540348059011e 0x10e00a8007013a)) (q (w 0xcbc37b80a100f5 0x40ec01e8563012e 0x13241908c8f08ba 0x27a4566403d8cea) (w 0x1dc43ba8d2111a6 0xf41d883b50e36 0x39ac33386650cc6 0x24442f884c90cea))))) (q (q (q (q (w 0x24ac43889911636 0x16402189351266 0x2740028069008a 0x840048115011e) (w 0x3400a8007001e 0x1324031814a807b 0x1c00780210c76 0x1a9c6544043802a)) (q (w 0x227c4af8fd30ada 0x3c01080090086 0xf601e8015000e 0xf449a814b1265) (w 0x1c004800f0042 0x164034400f802a 0x2942010c167013a 0x2edc41f84250026))) (q (q (w 0x1aa01ec3a914ce 0xa343b98013107e 0xa94009c675007a 0x15a4051836700ee) (w 0x199c33286630ac6 0x21201ec3a903fa 0x17c1ea87c90f9a 0x59458687b5101a)) (q (w 0x19044bb80d501d6 0x344b984090be2 0xfc41f89c68087 0x1dc15280130d9e) (w 0x199c01e804306ce 0x25cc1d481fd0cca 0x4e00689771286 0x226c009807f1235)))) (q (q (q (w 0x14ec0b3895b0042 0x4e004897500fa 0x20fc173846b1f85 0x158c0a880eb0922) (w 0x1994333822d0146 0xea40fe80110cc6 0x2744ad891b0812 0x25dc4a1811b011e)) (q (w 0x25d433a89730c82 0x33a010c00d0012 0x2f0450d822f045a 0x246c00d8597026e) (w 0x250c0268533013e 0x1904004897512ee 0x8444d887b12e6 0x6e006892f0026))) (q (q (w 0x4cc68186d109c1 0x75201ec3a9069a 0x158c07581a50f3a 0x8b401e83670146) (w 0x443318667045e 0x19d432083a903fa 0x23425f403d8812 0x35c439f812b02e2)) (q (w 0x36c012833f026e 0x2b403b82a5046a 0xd542dd8260804b 0x9406580a302ca) (w 0x19040fe86630cce 0x246c056801902d2 0x6c4ad906b007a 0x4c43d80211136)))))) (q (q (q (q (q (w 0x24bc4a1897712ea 0x17dc003800f12e6 0xebc00680150012 0x45a007c00f125e) (w 0x4e006816f008e 0x1b4331804b07c9 0x42408386f10d9a 0x26a00cc701016e)) (q (w 0x9a448b401b801a 0x3cb4147801e8043 0x19943338dd31ad2 0x203440f883f0ca6) (w 0x4d473587b50fe2 0x6c2f880210812 0x19d400980190ac6 0x132400280b7078e))) (q (q (w 0x2ba404c8ade8027 0x257c48f85a9076e 0x1c04004801312fa 0x2172009c00d0992) (w 0x1bc40f0866301ae 0x5c43d80b7020e 0x6600689730812 0x1ed46e9802f10b9)) (q (w 0x2dc00c8563026a 0x25cc204801710f6 0x15c462f4019801a 0x1d43ea867713ca) (w 0x2bf4403880d00e2 0x81c4258bc51ba2 0x41ac13186b700f6 0x10240a080191136)))) (q (q (q (w 0x21ec4ad891b0be2 0x4c4b9897712ea 0x370451880950c72 0x5400480b70e02) (w 0x1c006800f002e 0x344c1400f802a 0x89403b80408027 0x58c0924015846a)) (q (w 0x10140774019802a 0x1a9432886a30bfa 0x27844118a3518fa 0x1fc43f787f5134a) (w 0xd042e480870cfa 0x262c26486410516 0xca400285a10026 0x6e00789390752))) (q (q (w 0x52451c80551f39 0x7e1d4800f0b42 0x158c07c82a50105 0x1fbc2ce85c50f26) (w 0x1f7c02484c70f36 0x58c2d0808b0c76 0x26241d28f628043 0x25544c588a50042)) (q (w 0x4c38385a1021e 0x3c00d89251272 0x6e007800112ca 0x2a8a010cf9b001d) (w 0x17240c687ef026e 0x48459384c902ae 0xea4010887f0a82 0xec004800f0b42))))) (q (q (q (q (w 0x8600d8009001e 0x3c010801f0075 0x3a00fc01b0012 0xd0a010c0090076) (w 0x247c056801518fe 0x7c0108f9b0012 0x20200fc00f0036 0x3e6c39d402180ee)) (q (w 0x144c028801a804b 0x283a00dc01f001e 0x145c28c802b081a 0x1fcc4d289b51596) (w 0xae42e487f10fde 0x262c2d081490992 0x64492401f801a 0x3c4428013003e))) (q (q (w 0xd8a00bc01b002e 0x1e200fc3c71f36 0x145c28c83b50056 0x26944da8aa31596) (w 0x21c3f887ef0fe6 0x18e426484230b92 0x46c44f8a3101ce 0x5247cd897d130a)) (q (w 0x242d08329000a 0x247a00fc00d003e 0x2400f8f9b0032 0x2600d800f002e) (w 0x2400780010049 0x3c236897a8013 0xb408840098012 0x165c642400f815a)))) (q (q (q (w 0x4540ef8032802f 0x3c468d40198a72 0x2ff200dc00d09ca 0x58461680e9047a) (w 0x58c07e816509da 0x7e00680ad02d2 0x9600681b906a5 0xae00681290371)) (q (w 0xac01280191149 0x64447402b8012 0x24442802b1232 0xae00681b88033) (w 0x33cc16a82991051 0x14e433a80cd005b 0xd4328402f8012 0x1e8401f88230046))) (q (q (w 0x2bbc33e867b0f3a 0x1cec06682d5005a 0x4c29c83ef005e 0x1904004802b0252) (w 0x6449288850026 0xf1c00180648027 0x192001c8850026 0xe00480031bee)) (q (w 0x2429880170035 0x175473b401382d6 0x3544029800b0dde 0x215477485310062) (w 0x2e00687810b0e 0x259402b878b1081 0xb3416983670016 0x140a08aef1d62)))))))) (q (q (q (q (w 0x8b400485bf1316 0x218c1d486750022 0x355a00bc92517a2 0xa1c23c86511b8a) (w 0x271c68686a90d9e 0x26944118c910cee 0x1e844dc880b13c2 0x8b400b879b0f3a)) (q (w 0x1433a85f10022 0x24941d4898b1306 0x19140554011801a 0x1a3422a80e30c0a) (w 0x1ef43eb88090d26 0x102407a80b300d6 0xea40a0878b1082 0x377a00bc2d305a2))) (q (q (w 0x2443b98571051a 0x1d5c00b836b01ee 0xd9c00589650f16 0x3ac416682d105a6) (w 0x260c002814115de 0x218c1d480091316 0xc006892517a2 0x4e00989248017)) (q (w 0x40f40a080290e15 0x229404e858d02fe 0x4c4b2840902aa 0x28444d287111922) (w 0x1e743cf89b913c2 0xc008800b0f36 0xea40048983000a 0x260c320800d124a)))) (q (q (w 0x2f7400f4005801a 0x1bc0ce400b800a 0x4dc5e389e7011a 0x229411a80db067e) (w 0x7c044896500ee 0x2b41e38169009a 0xc005879f0e22 0x37dc0044003800a)) (q (w 0x1c4b840038006 0x4bc00440038006 0xc01c8df70006 0x2e8c03340038012) (w 0x3400480030a26 0x144c0128008800b 0x2c0050006 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,712789),(1,86),(2,182),(4,224),(6,229),(7,14295687318),(10,14295687335),(14,8412688192238989131908),(16,129757137453228),(19,10331293653151451889684),(24,14295408774),(27,14295646341),(32,14295728262),(46,1121520016636174423),(59,1548462),(73,11946721428),(86,1499315),(88,12684927125),(93,673463562138358127847624810504),(95,12617965732),(105,557135585493246925617446846596),(124,140752253730988),(141,1745053),(147,7859263335537159864454),(149,12819341489),(151,16644841536),(166,990910679572996249),(177,1499309),(221,96768164659336),(252,140752723869884),(264,16644882537),(298,15637815461),(311,8781690635959162945719),(348,16644866153),(457,210013633830977),(526,125358017388676),(574,125358352932996),(583,15906668685),(590,8412728726289265606860),(808,32946955232168386186657838),(921,136349105725449),(940,3547423),(963,549486988798468121),(1005,1044962122310992038),(1006,131403921899695),(1041,3481969),(1428,1441187619047702545),(1447,881479806750249125659288428580),(1460,71637267518373420260819076),(1499,463926293265170497),(1515,109413689344135),(1521,32039153918684608174850087),(1566,227054990139414),(1600,16040706239),(1640,62871706672328035255042184),(1704,130307430326404),(1772,1022440824968487108),(1791,13577299093589848498221),(1866,1013428677710069956),(1936,463926293265104934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2695528 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x14004853f0299 0x19446ff8be2800f 0x75c0cc81970562 0x10b43ac882303a6) (w 0x2edc79088471086 0x262410886750726 0x260c4aa898b0652 0xebc2d9811b114a)) (q (w 0x1c4428143025e 0x44b280050b0e 0x2e00680030012 0x7e437480b116d1) (w 0x9bc0dd86b30d72 0x3c01b8bd700b6 0x58c07c82bb0fba 0x2b419f80090b0e))) (q (q (w 0x460068005002a 0x1ba45a786cd0f0d 0x143c0498d51040e 0x1c0088031024e) (w 0x2b401b80090b0e 0x50c61e87ff000a 0x2ea008c00d0006 0x9c16a8b29099a)) (q (w 0x46c45288630e66 0x1cfc39a879b075e 0x22140a1812f187a 0x44b28587000e) (w 0x3342009c0030012 0x1ae474a849d08fa 0x240698c8104de 0x9ba00bc00d000a)))) (q (q (q (w 0x8474a87dd0d72 0x2b424780a50912 0x1408d80090b0e 0x37643ed4019801a) (w 0x2fc01082551aa2 0x64062812b0576 0x242c380170bc2 0xcfc08d8163006e)) (q (w 0x16c0568bd7002a 0x34002800f00c2 0xaec2478020802f 0x17742ef80c90186) (w 0x161c02d8061002e 0x2b419f81630012 0x34002800f002a 0x12242ef80c6801f))) (q (q (w 0x74163847d083a 0x49c03b812b0a1e 0x4c00780410062 0x2c19f82b90022) (w 0x140568037002a 0x1c442812f1306 0x44b280090b0e 0x22000c00d0006)) (w 0x4001851300ba 0xa 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h15 h16 h20 h28 h36 h44 h56 h58 h59 h60 h62 h63 h64 h79 h92 h100 h122 h123 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z868 65) 85),Z1712,(R Z2565 u58 58)⟩,⟨⟨Z178,Z3934,Z178,Z178⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R u63 Z2824 63)⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,(R u121 Z1277 121),Z2144,(R u126 Z3303 126)⟩,⟨⟨Z600,Z4143,Z600,Z600⟩,Z1532,(R u126 Z2361 126),Z3568⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,Z928,Z1765,(R Z2618 u59 59)⟩,⟨⟨Z293,Z3955,Z293,Z293⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z501,Z4059,Z501,Z501⟩,(R (R Z1337 u92 92) u122 122),Z2201,Z3335⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1556 15),(R u63 Z2388 63),Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,Z979,(R u36 Z1822 36),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z400,Z3996,Z400,Z400⟩,(R u85 Z1166 85),(R u56 Z2019 56),Z3095⟩,⟨⟨(R u15 Z518 15),Z4084,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1390 u92 92) u123 123),Z2265,Z3433⟩,⟨Z710,(R (R Z1603 u79 79) u127 127),(R (R Z2456 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3911,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1039 u92 92),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z449 65),(R Z4018 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,(R u57 Z2076 57),(R u126 Z3193 126)⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,(R u85 Z1490 85),Z2325,Z3500⟩,⟨Z817,Z1652,Z2481,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,(R u36 Z1726 36),Z2580⟩,⟨⟨(R Z189 u100 100),Z3942,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1082 21),(R u101 Z1938 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z484,Z4043,Z484,Z484⟩,Z1293,(R Z2164 u122 122),Z3317⟩,⟨⟨Z613,(R Z4151 u60 60),Z613,Z613⟩,Z1538,(R u126 Z2369 126),Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,Z934,(R u36 Z1774 36),Z2632⟩,⟨⟨(R u15 Z305 15),(R Z3982 u20 20),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨Z505,Z4066,Z505,Z505⟩,Z1341,(R Z2219 u123 123),Z3351⟩,⟨Z671,(R u63 Z1560 63),(R u63 (R u15 Z2392 15) 63),Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,Z985,(R u36 Z1837 36),Z2688⟩,⟨⟨Z404,Z4000,Z404,Z404⟩,(R u85 Z1170 85),(R u56 (R u36 Z2028 36) 56),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z522,Z4088,Z522,Z522⟩,Z1447,(R Z2274 u100 100),Z3439⟩,⟨Z720,(R (R Z1627 u16 16) u28 28),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3921,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1045 21),(R u101 Z1895 101),(R Z2778 u62 62)⟩,⟨⟨Z462,(R Z4023 u20 20),Z462,Z462⟩,(R Z1231 u120 120),(R u121 Z2100 121),(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨(R Z564 u79 79),Z4125,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1501,Z2336,Z3517⟩,⟨Z821,Z1656,Z2485,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,Z1732,(R Z2589 u122 122)⟩,⟨⟨Z261,Z3946,Z261,Z261⟩,(R u85 Z1104 85),Z1958,(R u56 Z2866 56)⟩,⟨⟨Z491,Z4050,Z491,Z491⟩,(R (R Z1311 u28 28) u58 58),(R Z2169 u122 122),Z3322⟩,⟨(R Z617 u92 92),(R u126 Z1542 126),(R u126 Z2374 126),Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z957 u20 20),Z1791,(R Z2642 u123 123)⟩,⟨⟨Z333,Z3986,Z333,Z333⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z509,Z4071,Z509,Z509⟩,(R (R Z1365 u28 28) u59 59),Z2250,Z3378⟩,⟨Z690,(R u63 Z1566 63),(R u63 Z2399 63),Z3651⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3901,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1025,(R (R u36 Z1842 36) u44 44),Z2700⟩,⟨⟨(R u1 Z417 1),Z4004,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u56 Z1191 56),Z2046,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u15 Z530 15),Z4092,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u21 Z1461 21),(R u37 Z2285 37),Z3452⟩,⟨(R u15 Z736 15),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2468,Z3710⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3925,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R Z2802 u120 120)⟩,⟨⟨Z469,(R Z4027 u20 20),Z469,Z469⟩,(R u57 Z1242 57),Z2112,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4130 u60 60),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1512,Z2347,Z3524⟩,⟨(R Z826 u79 79),(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R Z1759 u100 100),Z2594⟩,⟨⟨Z287,Z3951,Z287,Z287⟩,(R u85 Z1108 85),(R u37 Z1962 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,Z1319,(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨(R u15 Z622 15),(R u126 Z1546 126),Z2383,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,Z1811,Z2647⟩,⟨⟨Z363,Z3990,Z363,Z363⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨(R u15 Z513 15),(R Z4076 u60 60),(R u15 Z513 15),(R u15 Z513 15)⟩,Z1379,Z2256,Z3410⟩,⟨Z698,(R u63 (R u15 Z1573 15) 63),Z2413,Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3907,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1034,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z440 65),Z4008,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,Z2064,(R u126 Z3186 126)⟩,⟨⟨Z542,Z4114,Z542,Z542⟩,(R u85 Z1481 85),(R u101 Z2313 101),Z3467⟩,⟨(R u15 Z750 15),Z1641,Z2474,Z3716⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3930,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u56 Z2813 56)⟩,⟨⟨Z473,Z4034,Z473,Z473⟩,(R u121 Z1265 121),(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4136,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R Z1525 u62 62),(R Z2355 u62 62),Z3547⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2541,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R u65 Z873 65) 85),(R u36 Z1723 36),(R Z2566 u58 58)⟩,⟨⟨Z179,Z3935,Z179,Z179⟩,(R u21 Z1078 21),(R u101 Z1935 101),(R u63 Z2826 63)⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,(R u121 Z1280 121),Z2145,(R u126 Z3306 126)⟩,⟨⟨Z604,(R Z4145 u60 60),Z604,Z604⟩,(R u126 Z1533 126),(R u126 Z2365 126),Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,Z929,(R u36 Z1770 36),(R Z2619 u59 59)⟩,⟨⟨(R Z296 u69 69),Z3956,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u37 Z1974 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z502,Z4060,Z502,Z502⟩,(R (R Z1338 u92 92) u122 122),Z2205,Z3337⟩,⟨(R (R Z666 u69 69) u79 79),(R u63 Z1557 63),(R u15 Z2389 15),Z3618⟩⟩,⟨⟨⟨Z87,Z3884,Z87,Z87⟩,Z980,(R u36 Z1828 36),Z2675⟩,⟨⟨Z401,Z3997,Z401,Z401⟩,(R u85 Z1167 85),(R u36 Z2022 36),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u15 Z519 15),Z4085,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1391 u92 92) u123 123),Z2268,Z3434⟩,⟨Z715,(R (R Z1604 u79 79) u127 127),(R (R Z2457 u16 16) u44 44),Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3915 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1040 u92 92),(R u101 Z1891 101),Z2753⟩,⟨⟨Z455,(R Z4019 u20 20),Z455,Z455⟩,Z1222,(R u57 Z2080 57),(R u126 Z3198 126)⟩,⟨⟨Z558,Z4119,Z558,Z558⟩,(R u85 Z1493 85),Z2329,Z3501⟩,⟨Z818,(R Z1653 u92 92),Z2482,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,(R u36 Z1727 36),Z2583⟩,⟨⟨(R Z190 u100 100),(R Z3943 u20 20),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R u56 Z2862 56)⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,Z1296,(R Z2166 u122 122),Z3318⟩,⟨⟨(R Z614 u92 92),(R Z4156 u60 60),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u126 Z1539 126),Z2370,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,Z936,(R u36 Z1775 36),Z2633⟩,⟨⟨(R u15 Z308 15),Z3983,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1132 21),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,Z1358,(R Z2220 u123 123),Z3352⟩,⟨Z678,(R u15 Z1561 15),(R u63 Z2394 63),Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3898,(R u1 Z91 1),(R u1 Z91 1)⟩,Z988,(R (R u36 Z1839 36) u44 44),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z405,Z4001,Z405,Z405⟩,Z1180,(R u36 Z2029 36),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u15 Z525 15),Z4089,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u21 Z1449 21),Z2276,Z3445⟩,⟨Z721,(R (R Z1628 u28 28) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3922 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u101 Z1896 101),(R u126 Z2796 126)⟩,⟨⟨Z463,(R Z4024 u20 20),Z463,Z463⟩,(R Z1232 u120 120),(R u121 Z2102 121),(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,Z1503,Z2340,Z3519⟩,⟨Z822,(R Z1657 u92 92),Z2486,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,Z1755,(R Z2591 u122 122)⟩,⟨⟨Z262,Z3947,Z262,Z262⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u56 Z2869 56)⟩,⟨⟨Z492,Z4051,Z492,Z492⟩,(R (R Z1312 u28 28) u58 58),Z2170,Z3323⟩,⟨Z618,Z1543,(R u126 Z2375 126),Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z959 u20 20),Z1808,(R Z2644 u123 123)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3987,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨Z510,Z4072,Z510,Z510⟩,(R (R Z1366 u28 28) u59 59),Z2252,Z3390⟩,⟨(R Z692 u16 16),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z2401 15) 63),Z3652⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3902,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R (R u36 Z1843 36) u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z429,Z4005,Z429,Z429⟩,(R u56 Z1197 56),Z2052,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u15 Z531 15),Z4093,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1470,(R u37 Z2294 37),Z3458⟩,⟨(R (R u15 Z747 15) u16 16),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2469,Z3712⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3926,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1060 85),Z1905,Z2806⟩,⟨⟨Z470,(R Z4028 u20 20),Z470,Z470⟩,(R u57 Z1245 57),Z2117,(R u63 Z3231 63)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4133,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1514,(R Z2352 u62 62),Z3525⟩,⟨(R Z827 u79 79),(R u37 (R u1 Z1672 1) 37),Z2511,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,(R Z1760 u100 100),Z2613⟩,⟨⟨Z288,Z3952,Z288,Z288⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z498,Z4056,Z498,Z498⟩,Z1320,(R (R Z2194 u44 44) u59 59),Z3330⟩,⟨(R Z643 u5 5),Z1547,(R u63 Z2385 63),Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R Z1813 u100 100),(R u56 Z2648 56)⟩,⟨⟨(R Z379 u16 16),Z3991,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1157 85),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z515,Z4081,Z515,Z515⟩,Z1381,Z2259,Z3412⟩,⟨Z700,Z1580,(R (R Z2432 u79 79) u127 127),Z3658⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3908,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1036 u92 92),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),(R Z4011 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,(R u57 Z2067 57),(R u126 Z3187 126)⟩,⟨⟨Z546,Z4115,Z546,Z546⟩,(R u85 Z1482 85),(R u101 Z2316 101),Z3488⟩,⟨Z814,Z1642,Z2477,Z3718⟩⟩,⟨⟨⟨Z172,Z3931,Z172,Z172⟩,(R u85 Z1069 85),(R u37 Z1913 37),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z474,Z4035,Z474,Z474⟩,(R u121 Z1268 121),(R (R Z2140 u44 44) u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z592,(R Z4138 u60 60),Z592,Z592⟩,Z1527,Z2356,Z3550⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2551,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R u65 Z875 65) 85),(R u36 Z1724 36),(R Z2567 u58 58)⟩,⟨⟨Z181,(R Z3937 u60 60),Z181,Z181⟩,(R u21 Z1080 21),(R u101 Z1936 101),Z2851⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,Z1282,Z2156,Z3309⟩,⟨⟨Z606,Z4148,Z606,Z606⟩,(R u126 Z1536 126),Z2366,Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,Z930,(R u36 Z1771 36),Z2623⟩,⟨⟨(R Z298 u69 69),(R Z3958 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,Z1983,(R u57 Z2923 57)⟩,⟨⟨Z503,(R Z4062 u60 60),Z503,Z503⟩,(R Z1339 u122 122),Z2214,Z3339⟩,⟨(R (R Z668 u69 69) u79 79),Z1558,(R u63 Z2390 63),Z3619⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,Z982,(R u36 Z1831 36),Z2677⟩,⟨⟨Z402,Z3998,Z402,Z402⟩,(R u85 Z1168 85),(R u56 (R u36 Z2023 36) 56),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z520,Z4086,Z520,Z520⟩,(R (R Z1392 u92 92) u123 123),(R Z2270 u100 100),Z3436⟩,⟨Z718,(R (R Z1605 u79 79) u127 127),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u92 92),(R u101 Z1892 101),(R u56 Z2765 56)⟩,⟨⟨Z459,(R Z4020 u20 20),Z459,Z459⟩,Z1225,(R u121 Z2093 121),(R u126 Z3199 126)⟩,⟨⟨(R Z559 u79 79),(R Z4121 u60 60),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1496,Z2330,Z3505⟩,⟨Z819,(R Z1654 u92 92),Z2483,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z904 u20 20),(R u36 Z1728 36),Z2586⟩,⟨⟨Z247,Z3944,Z247,Z247⟩,(R u21 Z1085 21),(R u101 Z1940 101),(R u56 Z2863 56)⟩,⟨⟨Z488,Z4045,Z488,Z488⟩,Z1305,(R Z2167 u122 122),Z3319⟩,⟨⟨(R Z615 u92 92),(R Z4157 u60 60),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1540,(R u126 Z2371 126),Z3577⟩⟩,⟨⟨⟨Z61,Z3835,Z61,Z61⟩,Z954,Z1782,Z2636⟩,⟨⟨(R Z323 u5 5),Z3984,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z507,Z4069,Z507,Z507⟩,(R (R Z1363 u28 28) u59 59),(R Z2221 u123 123),Z3357⟩,⟨Z681,(R u63 Z1562 63),(R u15 Z2395 15),Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3899,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1018,(R (R u36 Z1840 36) u44 44),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z406,Z4002,Z406,Z406⟩,Z1182,(R u56 (R u36 Z2030 36) 56),Z3105⟩,⟨⟨Z528,Z4090,Z528,Z528⟩,(R u21 Z1452 21),(R u37 Z2278 37),Z3446⟩,⟨Z722,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2465,Z3707⟩⟩,⟨⟨⟨Z139,Z3923,Z139,Z139⟩,(R u21 Z1049 21),(R u101 Z1898 101),(R u126 Z2797 126)⟩,⟨⟨Z465,(R Z4025 u20 20),Z465,Z465⟩,Z1235,(R u121 Z2106 121),(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨Z567,Z4127,Z567,Z567⟩,Z1506,Z2342,Z3521⟩,⟨Z823,(R Z1658 u92 92),Z2487,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1757,(R Z2592 u122 122)⟩,⟨⟨(R Z270 u5 5),Z3948,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u56 Z2875 56)⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,(R Z1313 u58 58),Z2181,Z3325⟩,⟨(R u15 Z619 15),(R u126 Z1544 126),Z2377,Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z967,Z1809,(R Z2645 u123 123)⟩,⟨⟨Z353,Z3988,Z353,Z353⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z511,Z4073,Z511,Z511⟩,(R Z1367 u59 59),Z2253,Z3392⟩,⟨(R Z694 u16 16),(R u63 Z1571 63),(R u63 (R u15 Z2402 15) 63),Z3653⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3903,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1028,(R (R u36 Z1844 36) u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4006,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u56 Z1202 56),(R (R Z2058 u100 100) u120 120),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z532,(R Z4097 u60 60),Z532,Z532⟩,(R u85 Z1475 85),Z2299,Z3460⟩,⟨(R (R u15 Z748 15) u16 16),Z1635,Z2471,Z3713⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3927,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z471,(R Z4029 u20 20),Z471,Z471⟩,(R u57 Z1248 57),Z2122,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4134,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1517,(R Z2353 u62 62),Z3545⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3826,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z926,(R Z1761 u100 100),(R Z2615 u59 59)⟩,⟨⟨Z289,Z3953,Z289,Z289⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u56 Z2882 56)⟩,⟨⟨Z499,Z4057,Z499,Z499⟩,Z1331,(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨Z651,Z1553,(R u15 Z2386 15),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,(R Z1814 u100 100),(R u36 Z2650 36)⟩,⟨⟨Z391,Z3992,Z391,Z391⟩,(R u85 Z1158 85),(R u36 Z2016 36),(R u121 Z2944 121)⟩,⟨⟨Z516,Z4082,Z516,Z516⟩,Z1384,Z2261,Z3417⟩,⟨Z702,Z1584,(R (R Z2434 u79 79) u127 127),Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),(R Z4012 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R u57 Z2070 57),(R u126 Z3188 126)⟩,⟨⟨Z547,Z4116,Z547,Z547⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3491⟩,⟨Z815,Z1646,Z2478,Z3719⟩⟩,⟨⟨⟨Z173,Z3932,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z475,Z4036,Z475,Z475⟩,(R u121 Z1271 121),(R (R Z2141 u44 44) u58 58),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z595,Z4141,Z595,Z595⟩,Z1529,(R u126 Z2358 126),Z3563⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R Z2562 u58 58),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,Z883,(R u36 Z1725 36),Z2579⟩,⟨⟨Z184,Z3941,Z184,Z184⟩,(R u21 Z1081 21),(R u101 Z1937 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z480,Z4042,Z480,Z480⟩,Z1288,Z2158,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z612 u92 92),Z4149,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1537,(R u126 Z2367 126),Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u36 Z1773 36),Z2630⟩,⟨⟨Z300,(R Z3981 u20 20),Z300,Z300⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨Z504,Z4065,Z504,Z504⟩,(R (R Z1340 u92 92) u122 122),(R Z2217 u123 123),Z3341⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1559 15),(R u15 Z2391 15),Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,Z983,(R u36 Z1834 36),Z2682⟩,⟨⟨Z403,Z3999,Z403,Z403⟩,(R u85 Z1169 85),(R u56 Z2025 56),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z521,Z4087,Z521,Z521⟩,(R Z1393 u123 123),(R Z2271 u100 100),Z3437⟩,⟨Z719,Z1606,(R (R Z2459 u16 16) u64 64),Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3920,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R u101 Z1894 101),(R u56 Z2766 56)⟩,⟨⟨Z460,(R Z4021 u20 20),Z460,Z460⟩,(R Z1230 u120 120),(R u121 Z2096 121),(R u126 Z3200 126)⟩,⟨⟨(R Z560 u79 79),Z4124,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1500,Z2333,Z3506⟩,⟨Z820,(R Z1655 u92 92),Z2484,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z906 u20 20),Z1729,(R Z2588 u122 122)⟩,⟨⟨Z258,Z3945,Z258,Z258⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R u56 Z2865 56)⟩,⟨⟨Z489,(R Z4047 u60 60),Z489,Z489⟩,(R (R Z1310 u28 28) u58 58),(R Z2168 u122 122),Z3321⟩,⟨(R Z616 u92 92),(R u126 Z1541 126),(R u126 Z2372 126),Z3578⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,Z1785,(R Z2641 u123 123)⟩,⟨⟨Z332,Z3985,Z332,Z332⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨Z508,Z4070,Z508,Z508⟩,(R (R Z1364 u28 28) u59 59),(R Z2222 u123 123),Z3359⟩,⟨Z688,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z2398 15) 63),Z3649⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3900 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1019,(R u36 Z1841 36),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R u1 Z408 1),Z4003,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1190,(R u56 Z2031 56),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u15 Z529 15),Z4091,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u21 Z1455 21),(R u37 Z2284 37),Z3449⟩,⟨Z723,(R (R Z1630 u16 16) u64 64),Z2467,Z3708⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,(R u21 Z1053 21),(R u101 Z1901 101),(R u126 Z2799 126)⟩,⟨⟨Z466,(R Z4026 u20 20),Z466,Z466⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4128,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1511,Z2344,Z3522⟩,⟨(R Z825 u79 79),Z1659,Z2488,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,Z923,Z1758,(R Z2593 u122 122)⟩,⟨⟨Z284,Z3950,Z284,Z284⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u56 Z2878 56)⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨(R u15 Z621 15),(R u126 Z1545 126),Z2382,Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,Z968,Z1810,(R Z2646 u123 123)⟩,⟨⟨Z360,Z3989,Z360,Z360⟩,(R u21 Z1145 21),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,Z1378,Z2255,Z3401⟩,⟨(R Z697 u16 16),(R u63 (R u15 Z1572 15) 63),Z2409,Z3654⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3905,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1031,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4007,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1203 u20 20),(R (R Z2060 u100 100) u120 120),(R u121 Z3150 121)⟩,⟨⟨Z541,(R Z4098 u60 60),Z541,Z541⟩,(R u85 Z1478 85),(R u101 Z2304 101),Z3463⟩,⟨(R (R u15 Z749 15) u16 16),Z1640,Z2472,Z3715⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3929,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1065 85),(R u37 Z1910 37),(R u56 Z2812 56)⟩,⟨⟨Z472,(R (R Z4031 u20 20) u60 60),Z472,Z472⟩,(R u57 Z1251 57),Z2135,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4135,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R Z1524 u62 62),(R Z2354 u62 62),Z3546⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),Z2537,Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3827,Z35,Z35⟩,Z927,(R Z1762 u100 100),(R Z2616 u59 59)⟩,⟨⟨Z291,Z3954,Z291,Z291⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z500,Z4058,Z500,Z500⟩,(R (R Z1336 u92 92) u122 122),Z2198,Z3333⟩,⟨Z663,Z1554,Z2387,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,(R u36 Z1821 36),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z396,Z3995,Z396,Z396⟩,(R u85 Z1159 85),(R u56 (R u36 Z2017 36) 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u15 Z517 15),Z4083,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1389 u92 92) u123 123),Z2262,Z3432⟩,⟨Z709,(R (R Z1602 u79 79) u127 127),Z2435,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z447 65),(R Z4017 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1219,(R u57 Z2074 57),(R u126 Z3192 126)⟩,⟨⟨Z548,Z4117,Z548,Z548⟩,(R u85 Z1488 85),(R u101 Z2322 101),Z3495⟩,⟨Z816,Z1648,Z2480,Z3721⟩⟩,⟨⟨⟨Z175,Z3933,Z175,Z175⟩,Z1076,(R u101 Z1933 101),(R u63 Z2823 63)⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,(R u121 Z1274 121),(R (R Z2143 u44 44) u58 58),(R u126 Z3302 126)⟩,⟨⟨Z598,Z4142,Z598,Z598⟩,(R u126 Z1530 126),Z2359,Z3564⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),(R Z2563 u58 58),Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
