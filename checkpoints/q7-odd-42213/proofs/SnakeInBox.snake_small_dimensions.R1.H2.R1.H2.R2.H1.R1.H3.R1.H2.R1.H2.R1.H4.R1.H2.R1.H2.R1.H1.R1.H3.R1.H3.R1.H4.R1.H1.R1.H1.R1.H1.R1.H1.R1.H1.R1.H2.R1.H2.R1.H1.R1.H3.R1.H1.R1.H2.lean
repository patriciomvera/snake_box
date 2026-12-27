import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2696055 : Store4 := (node (node (node (node (node (lf 57349) (lf 401453) (lf 1605780) (lf 3318163)) (node (lf 84122371432581) (lf 4094124061) (lf 1153045214564843680) (lf 3309933)) (node (lf 10256777031044682629126) (lf 15369543813) (lf 62129722662989) (lf 14362001438)) (node (lf 125906229436549) (lf 15906513101) (lf 2023635) (lf 117661166649416))) (node (node (lf 1597587) (lf 12550840499) (lf 6241869907) (lf 3309861)) (node (lf 360314359609655304) (lf 139100906021045) (lf 128108474179749) (lf 13087408144)) (node (lf 88520954929301) (lf 127008023060679) (lf 139104127590605) (lf 13423108168)) (node (lf 3221536804) (lf 14027448519) (lf 140754200477928) (lf 138552827412566))) (node (node (lf 13221666949) (lf 101716973625493) (lf 12839492372788972978204) (lf 3277117)) (node (lf 29138736029715) (lf 516127) (lf 131407143297191) (lf 13087473688)) (node (lf 88521223397525) (lf 114912455614661) (lf 132507191861423) (lf 16912449571)) (node (lf 3288703013) (lf 62127843385361) (lf 68727731888189) (lf 131956831289446))) (node (node (lf 7305658333200028598407) (lf 16711622837) (lf 6375989279) (lf 3342667)) (node (lf 10268876933) (lf 1614019) (lf 136905372803273) (lf 13087506460)) (node (lf 319523) (lf 1679555) (lf 132507057856689) (lf 14362001475)) (node (lf 4228259887) (lf 132505178546321) (lf 8188051518) (lf 4228259887)))) (node (node (node (lf 548871) (lf 401425) (lf 51682885648406) (lf 3178773)) (node (lf 684626317392527492) (lf 4094074925) (lf 6913040483) (lf 3285391)) (node (lf 118207768879239) (lf 56630151028807) (lf 62129722466349) (lf 876574)) (node (lf 1368103) (lf 1062963875027648652) (lf 2056371) (lf 13422649416))) (node (node (lf 4630585349) (lf 1482805) (lf 16846151899) (lf 3309863)) (node (lf 1204243) (lf 139100905971869) (lf 1044961022799544484) (lf 125353990062096)) (node (lf 828750302635278484) (lf 127007486173319) (lf 9298240007368015970476) (lf 15033720928)) (node (lf 385069) (lf 16040845519) (lf 140754200363192) (lf 15772418144))) (node (node (lf 2617319431) (lf 828761849185206420) (lf 53332690034719) (lf 3227973)) (node (lf 29138736029701) (lf 4228358193) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 846764701413179532) (lf 8560226109437932765320) (lf 1974385) (lf 109963242962996)) (node (lf 7315234853) (lf 101553901350691461298487312) (lf 68727664771132) (lf 16108052592))) (node (node (lf 4899020807) (lf 4228358203) (lf 122610177982670) (lf 3293521)) (node (lf 12147990677) (lf 1613893) (lf 1117024664621449416) (lf 125354795368476)) (node (lf 1368227) (lf 1794243) (lf 9445818464107210014896) (lf 15301640259)) (node (lf 7449600047) (lf 5839151123) (lf 141304224686305) (lf 7449600047)))) (node (node (node (lf 1106053) (lf 132503030849681) (lf 1108007568553951430) (lf 3162391)) (node (lf 95118293082253) (lf 8389107757) (lf 1876069) (lf 3187075)) (node (lf 963853893275631750) (lf 56630687948871) (lf 110016824881924623630434348) (lf 16912449566)) (node (lf 15503581351) (lf 7449747535) (lf 1126035161941164210) (lf 138551887888456))) (node (node (lf 4630814725) (lf 32988906012708) (lf 1126021967331868826) (lf 3244331)) (node (lf 10134659219) (lf 1135011022429913244) (lf 61029808365639) (lf 136349106503696)) (node (lf 10404369013426501148690) (lf 8486466157489704943750) (lf 62129856897071) (lf 15436374118)) (node (lf 876603) (lf 53331750412361) (lf 8389615675) (lf 126459138850916))) (node (node (lf 4764917767) (lf 12416508055) (lf 6510338127) (lf 3211591)) (node (lf 99516071190675) (lf 4161241136) (lf 136904835916005) (lf 131951596797976)) (node (lf 123705863938201) (lf 630851) (lf 62129789829200) (lf 126455917625396)) (node (lf 12684992677) (lf 132506252353743) (lf 140754468946156) (lf 16913358972))) (node (node (lf 4899020805) (lf 12685107355) (lf 6510329948) (lf 3277149)) (node (lf 17044108140563) (lf 11953940561512599404548) (lf 876643) (lf 136349911810076)) (node (lf 3557138469) (lf 6241787981) (lf 1007699) (lf 1925187)) (node (lf 11745419407) (lf 1728659) (lf 141303889133792) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 1108007568553853078) (lf 3293463)) (node (lf 918828892453707908) (lf 68723570810909) (lf 55531914428452) (lf 9663922192)) (node (lf 1677901844) (lf 98531217821735768159698950) (lf 132507057823917) (lf 1597475)) (node (lf 3288653861) (lf 5302181903) (lf 16577781975) (lf 14362173526))) (node (node (lf 13221568645) (lf 103915996995749) (lf 53332555702301) (lf 3162419)) (node (lf 14161207443) (lf 4228341791) (lf 56631426072614) (lf 10200834072)) (node (lf 119859250946194) (lf 43985364631620) (lf 7449927727) (lf 1925283)) (node (lf 1433763) (lf 62127843418185) (lf 16980598971) (lf 136354743648356))) (node (node (lf 13355786375) (lf 1107986675349635222) (lf 52232909938719) (lf 3195211)) (node (lf 86321931657349) (lf 565315) (lf 136904835915977) (lf 10469269532)) (node (lf 123156108116120) (lf 745539) (lf 141303419363565) (lf 136351522422836)) (node (lf 15906218125) (lf 132506252353741) (lf 140754468831420) (lf 15906218125))) (node (node (lf 4899151881) (lf 16845856923) (lf 141302345490593) (lf 3228003)) (node (lf 47830433718279) (lf 13490495621) (lf 1925347) (lf 12080021534)) (node (lf 6778298373) (lf 7315497029) (lf 679987) (lf 16643981379)) (node (lf 1450033) (lf 1720516) (lf 3227907) (lf 1450033))))) (node (node (node (node (lf 286725) (lf 7583703085) (lf 1761367) (lf 3326211)) (node (lf 110510650499205) (lf 8389107771) (lf 1153045214564843680) (lf 3342701)) (node (lf 10268893331) (lf 8412634141899923931268) (lf 62129722662957) (lf 15033171998)) (node (lf 810742502000967812) (lf 15906480325) (lf 2023603) (lf 123158724870216))) (node (node (lf 873787397950718084) (lf 12148170899) (lf 8255152219) (lf 3326245)) (node (lf 7674566190327676371080) (lf 139100906021021) (lf 130307497435301) (lf 109960827043856)) (node (lf 101715631349911) (lf 118210990497927) (lf 139104127590573) (lf 14362001443)) (node (lf 2550431752) (lf 14966989007) (lf 1153058410315186360) (lf 125359358771296))) (node (node (lf 13221798021) (lf 103915996881045) (lf 1826911) (lf 3350935)) (node (lf 29139004465171) (lf 4228341791) (lf 9076870068535266394310) (lf 109961363914776)) (node (lf 103914654638229) (lf 110514274869385) (lf 131407143362735) (lf 16912769148)) (node (lf 4094042157) (lf 62128917192721) (lf 68726792364093) (lf 136354877866086))) (node (node (lf 1122313) (lf 16711622809) (lf 123710025195735) (lf 3178833)) (node (lf 12147957909) (lf 1630403) (lf 1117024664621465828) (lf 109961632350236)) (node (lf 417827) (lf 1794253) (lf 141303419347153) (lf 14362894422)) (node (lf 7449485359) (lf 132506252353681) (lf 7382745150) (lf 7449485359)))) (node (node (node (lf 286739) (lf 925745) (lf 47834259308566) (lf 3227925)) (node (lf 900803497552822404) (lf 4094074909) (lf 106993846205060452603936802) (lf 3309935)) (node (lf 14429659287) (lf 56630687899719) (lf 68726792429645) (lf 1925150)) (node (lf 6912598055) (lf 1695823) (lf 1859795) (lf 15772221512))) (node (node (lf 1409392645) (lf 33538661834789) (lf 14967070875) (lf 3326247)) (node (lf 1543675923) (lf 139100905906333) (lf 1062975421309026468) (lf 126453501706256)) (node (lf 828746454143238280) (lf 127008023044231) (lf 1957999) (lf 15301640227)) (node (lf 368675) (lf 14966972559) (lf 2056315) (lf 131956428636256))) (node (node (lf 4764803079) (lf 846776247694688404) (lf 53332690001999) (lf 3293509)) (node (lf 29139004465157) (lf 4161241136) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 52231030431767) (lf 1044945627757707400) (lf 62129856946257) (lf 117659824472116)) (node (lf 7315365933) (lf 123709085573321) (lf 68726725247036) (lf 16643981419))) (node (node (lf 13745036271621) (lf 4094124059) (lf 1843297) (lf 3342673)) (node (lf 12147925125) (lf 55530505183301) (lf 1925227) (lf 126454307012636)) (node (lf 1466531) (lf 1053962173398220994) (lf 8892402629997261095088) (lf 15302418532)) (node (lf 11879702695) (lf 12470404365078690807826) (lf 141303956250849) (lf 11879702695)))) (node (node (node (lf 1204357) (lf 132503030833297) (lf 999917328870719638) (lf 3211543)) (node (lf 112710479126669) (lf 8389107741) (lf 59930162274341) (lf 3219847)) (node (lf 1253401) (lf 56630687883271) (lf 110016824868412175078228012) (lf 12080021539)) (node (lf 127005338427527) (lf 5436465167) (lf 16712130791) (lf 123159664394326))) (node (node (lf 9463472261) (lf 32988906012692) (lf 68725987057755) (lf 3260715)) (node (lf 10403094675) (lf 1135011022429847708) (lf 61029808136231) (lf 138548129792016)) (node (lf 102814874558611) (lf 1646665) (lf 7584211023) (lf 876579)) (node (lf 10994736881380318609442) (lf 62127843434569) (lf 1007707) (lf 15301697636))) (node (node (lf 4765048839) (lf 855785096216887446) (lf 53332689936415) (lf 3293511)) (node (lf 10268876947) (lf 507952) (lf 128108608659657) (lf 136349643374616)) (node (lf 123705863938193) (lf 745549) (lf 62129789829168) (lf 12080472116)) (node (lf 11611185293) (lf 123709085573265) (lf 1153060609606910140) (lf 136355548954736))) (node (node (lf 1677860873) (lf 16845873339) (lf 6510329936) (lf 3293533)) (node (lf 47830433718291) (lf 13758963909) (lf 1007723) (lf 138548935098396)) (node (lf 6778363941) (lf 7315529805) (lf 1007667) (lf 1597547)) (node (lf 16040452263) (lf 14698602707) (lf 3162371) (lf 16040452263)))) (node (node (node (lf 1335431) (lf 3557187603) (lf 9076798001593970114710) (lf 3326231)) (node (lf 113809185431687) (lf 68723570745373) (lf 59380406452260) (lf 9663963152)) (node (lf 13745371906056) (lf 118211393167559) (lf 139104396091597) (lf 1335363)) (node (lf 2617548809) (lf 7449862223) (lf 2023655) (lf 15772336214))) (node (node (lf 11074117765) (lf 103915996995733) (lf 68725987057693) (lf 3227955)) (node (lf 7748434236364146507923) (lf 516155) (lf 60480052314150) (lf 10939990040)) (node (lf 1286173) (lf 40136872591368) (lf 110620845065368920025317422) (lf 16107044899)) (node (lf 1532079) (lf 62128917192781) (lf 16846119099) (lf 138553766936676))) (node (node (lf 11208417415) (lf 1107989974287171734) (lf 6376087583) (lf 3244363)) (node (lf 99516339658901) (lf 581699) (lf 136905372803301) (lf 10940022812)) (node (lf 123156108116112) (lf 876635) (lf 132507192107217) (lf 138550545711156)) (node (lf 8707709976289488437388) (lf 123709085556881) (lf 7449862207) (lf 8707709976289488437388))) (node (node (lf 84122371432583) (lf 9224227824150620029082) (lf 140752589668560) (lf 3309923)) (node (lf 47830836371475) (lf 125907571875973) (lf 2056427) (lf 548894)) (node (lf 55528894341157) (lf 7315628109) (lf 67076786634802) (lf 16644595832)) (node (lf 401455) (lf 1720468) (lf 3252619) (lf 401455))))) (node (node (node (node (lf 155655) (lf 3288702993) (lf 52232641372183) (lf 3350935)) (node (lf 110511187370117) (lf 33539064504349) (lf 140752589553824) (lf 3211631)) (node (lf 118207768879251) (lf 1630279) (lf 68727060930637) (lf 15301640222)) (node (lf 1026915284114751620) (lf 13758931085) (lf 2056419) (lf 125357748158536))) (node (node (lf 1409359877) (lf 1532083) (lf 6376087579) (lf 3211559)) (node (lf 7674638247921714299016) (lf 103915996946589) (lf 1062977070778040516) (lf 117657408552976)) (node (lf 101715631349909) (lf 127007083520135) (lf 130307497500845) (lf 14362632278)) (node (lf 3221536776) (lf 14966972615) (lf 140754200477880) (lf 126458870415456))) (node (node (lf 1105927) (lf 846777897163571364) (lf 53332690034775) (lf 3178821)) (node (lf 15944596496389) (lf 4228243487) (lf 9076870068535266394278) (lf 117657945423896)) (node (lf 720662262378037388) (lf 1044949476249747652) (lf 1080995317913600174) (lf 12080144436)) (node (lf 7315267629) (lf 101553310987325458780586000) (lf 68727664902236) (lf 138553901154406))) (node (node (lf 1677795335) (lf 136901614280857) (lf 123710025162959) (lf 3211601)) (node (lf 99516339626117) (lf 1728707) (lf 1080992019110461640) (lf 117658213859356)) (node (lf 811043) (lf 1695939) (lf 141303419117745) (lf 15033172035)) (node (lf 4228243495) (lf 1728595) (lf 141304224751857) (lf 4228243495)))) (node (node (node (lf 548883) (lf 7583703057) (lf 51682885550102) (lf 3277077)) (node (lf 9887797121270329483268) (lf 8389107765) (lf 15504023779) (lf 3342703)) (node (lf 14429642899) (lf 47833655336967) (lf 68726792429613) (lf 16107044894)) (node (lf 6912532487) (lf 5436465223) (lf 1859763) (lf 131954818023496))) (node (node (lf 2483200005) (lf 29140480991253) (lf 14698569883) (lf 3162411)) (node (lf 1812127763) (lf 851282596235411612) (lf 1062977070777794724) (lf 15771762704)) (node (lf 828750302635278472) (lf 7896134315035445444742) (lf 7584211047) (lf 15302156388)) (node (lf 483373) (lf 16040714383) (lf 1024123) (lf 136354475212896))) (node (node (lf 2617368583) (lf 12416606375) (lf 6510338135) (lf 3342661)) (node (lf 10182728842672787832836) (lf 4161241136) (lf 9076870067985174806694) (lf 10201423896)) (node (lf 423372451913875470) (lf 1044949476249747592) (lf 62129856946225) (lf 123157382692916)) (node (lf 11879686309) (lf 132505178595529) (lf 141304224768237) (lf 16644923512))) (node (node (lf 1677795333) (lf 4228341811) (lf 53332690051153) (lf 3162451)) (node (lf 6641530511650192507012) (lf 55530236715013) (lf 893035) (lf 10469859356)) (node (lf 1859747) (lf 1679437) (lf 9445818464107209818288) (lf 15435874371)) (node (lf 12819243183) (lf 1761491) (lf 141304157634784) (lf 12819243183)))) (node (node (node (lf 1335429) (lf 97318457409680) (lf 1108007568553951382) (lf 3227927)) (node (lf 918820095555379332) (lf 33538661785629) (lf 59380406698052) (lf 83572547584016)) (node (lf 13745439023113) (lf 98530627489893313900199942) (lf 139104396091621) (lf 12080930868)) (node (lf 15503515783) (lf 6375989319) (lf 16712130775) (lf 125358687682646))) (node (node (lf 10000343173) (lf 29140413874196) (lf 53332555816989) (lf 3309867)) (node (lf 12013707411) (lf 1135011022027194524) (lf 60480052543558) (lf 85772107743256)) (node (lf 120407060603027) (lf 44535120453641) (lf 7584210991) (lf 1925155)) (node (lf 1433773) (lf 62128917192783) (lf 1007675) (lf 15772450916))) (node (node (lf 10134560903) (lf 1107989974287270054) (lf 6510338079) (lf 3342663)) (node (lf 10537312403) (lf 491568) (lf 136905372803303) (lf 138548666662936)) (node (lf 123705863905425) (lf 876621) (lf 62129789599792) (lf 15772057652)) (node (lf 15906218149) (lf 123709085556937) (lf 140754468946108) (lf 138554572243056))) (node (node (lf 40133852274697) (lf 16845889723) (lf 6510313552) (lf 3342685)) (node (lf 17044108140551) (lf 125907840344261) (lf 1941739) (lf 286750)) (node (lf 3557072901) (lf 5436448781) (lf 811091) (lf 16107044931)) (node (lf 12819226767) (lf 14430134419) (lf 3187075) (lf 12819226767)))) (node (node (node (lf 1597575) (lf 11289668610479358230546) (lf 1794139) (lf 3277083)) (node (lf 113261375774854) (lf 95509714816837451367415836) (lf 130307766132933) (lf 10939924496)) (node (lf 1677901832) (lf 127007486189767) (lf 139104396091565) (lf 1597603)) (node (lf 3288653833) (lf 7449731087) (lf 2023639) (lf 131955757547606))) (node (node (lf 13221601413) (lf 103916265447589) (lf 68725718491165) (lf 3309875)) (node (lf 1220629) (lf 4228243487) (lf 128108608413863) (lf 98966247473176)) (node (lf 270231922305826828) (lf 43985364631560) (lf 132507192058063) (lf 16107462768)) (node (lf 1532067) (lf 62128917192777) (lf 1135045110511911098) (lf 15435915366))) (node (node (lf 13355901063) (lf 1107989973884518550) (lf 6376054863) (lf 3260747)) (node (lf 10537345173) (lf 680003) (lf 132506789388489) (lf 98966515908636)) (node (lf 1335331) (lf 12175328519692063703106) (lf 141303419363537) (lf 13422362691)) (node (lf 1433647) (lf 132506252353737) (lf 8188182622) (lf 1433647))) (node (node (lf 110510650499207) (lf 1548349) (lf 123709957996704) (lf 3178861)) (node (lf 47830836371463) (lf 15369609413) (lf 1941613) (lf 1597470)) (node (lf 88255274414894044026257412) (lf 6241755149) (lf 2056439) (lf 16912449603)) (node (lf 7583703087) (lf 14094467220) (lf 3260675) (lf 7583703087))))) (node (node (node (node (lf 286727) (lf 7583703085) (lf 51682885648454) (lf 3326221)) (node (lf 110511187435657) (lf 68723570860085) (lf 1859683) (lf 3244399)) (node (lf 10268893319) (lf 47834058006599) (lf 68727060930605) (lf 15435874334)) (node (lf 1026919682161262724) (lf 15906480269) (lf 2056403) (lf 126457259802696))) (node (node (lf 2483101701) (lf 1466515) (lf 14967070931) (lf 3227943)) (node (lf 7674638256168252833928) (lf 139100905971885) (lf 1062977070778040484) (lf 123154966773776)) (node (lf 720660063086346376) (lf 127008023109831) (lf 8855504637150434525356) (lf 15033172003)) (node (lf 3221520392) (lf 16040714439) (lf 136905708339384) (lf 15033262176))) (node (node (lf 1543577607) (lf 846777897163571348) (lf 6510338139) (lf 3195205)) (node (lf 29139004497941) (lf 12819316910) (lf 8781695141208057757862) (lf 123155503644696)) (node (lf 846764701413228692) (lf 936859236700815496) (lf 1076488969238724782) (lf 13087703092)) (node (lf 4094009381) (lf 101553901283135817486237712) (lf 68727664902204) (lf 16107044971))) (node (node (lf 40133852209159) (lf 136351858458776) (lf 123160269373646) (lf 3260753)) (node (lf 10537312389) (lf 1859779) (lf 1117020816129425608) (lf 123155772080156)) (node (lf 1351843) (lf 1794255) (lf 9445818464107210014928) (lf 15033983072)) (node (lf 7449468967) (lf 6107619411) (lf 141304224751841) (lf 7449468967)))) (node (node (node (lf 9518817198302440767492) (lf 7583703057) (lf 122609976631495) (lf 3326229)) (node (lf 86321394720901) (lf 4094009373) (lf 8634112179769926238370) (lf 3252619)) (node (lf 14429642887) (lf 56629748359175) (lf 110016382146554406048989228) (lf 16643981342)) (node (lf 10847144907794593103878) (lf 6376005711) (lf 1728691) (lf 136352864600136))) (node (node (lf 4630683653) (lf 33538661720085) (lf 16846119067) (lf 3195179)) (node (lf 3422740499) (lf 1135011022429913260) (lf 1892455) (lf 131951059927056)) (node (lf 828750302635262088) (lf 8486430125394151096454) (lf 62129856897103) (lf 15435874339)) (node (lf 876591) (lf 1712209) (lf 8389615707) (lf 138553498501216))) (node (node (lf 2617434119) (lf 12819308711) (lf 53332690001951) (lf 3162439)) (node (lf 10182836931262867980292) (lf 507964) (lf 132506789404901) (lf 15771828248)) (node (lf 88521223381137) (lf 1044949476249731208) (lf 62129722499121) (lf 125356405981236)) (node (lf 12685025453) (lf 114912858284177) (lf 141304224768189) (lf 16912449643))) (node (node (lf 40133852209157) (lf 12819341499) (lf 53332622934096) (lf 3178845)) (node (lf 1237015) (lf 11953832472922519257092) (lf 909419) (lf 131951865233436)) (node (lf 1351717) (lf 5436448837) (lf 1007715) (lf 15436636262)) (node (lf 12819226791) (lf 1794259) (lf 141304157569248) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 1466419) (lf 1108003719927611542) (lf 3277079)) (node (lf 918828891648401540) (lf 68723570810925) (lf 59380406698020) (lf 85771570872336)) (node (lf 13745371906056) (lf 98531217785703672605851654) (lf 132507057823949) (lf 548899)) (node (lf 1035923583015338118) (lf 7449731143) (lf 2040055) (lf 126458199326806))) (node (node (lf 11074084997) (lf 32988905898004) (lf 68725987057741) (lf 3326251)) (node (lf 14161191059) (lf 1564735) (lf 60480052543526) (lf 10200793112)) (node (lf 102265051635858) (lf 44535120437257) (lf 7449927759) (lf 1335403)) (node (lf 1532077) (lf 53331750395977) (lf 16980599003) (lf 131956697071716))) (node (node (lf 11208302727) (lf 1107989974287270038) (lf 6376087639) (lf 3162443)) (node (lf 12147925139) (lf 1597507) (lf 132506789404873) (lf 10469228572)) (node (lf 88521156264080) (lf 745551) (lf 62129655382064) (lf 131953475846196)) (node (lf 15906349229) (lf 132505178579145) (lf 139105000063164) (lf 138555109113976))) (node (node (lf 4899086345) (lf 12550824091) (lf 123710025113761) (lf 3318163)) (node (lf 47830836387863) (lf 15369576645) (lf 1958123) (lf 1335326)) (node (lf 6778429477) (lf 6241755205) (lf 811059) (lf 16107724912)) (node (lf 16040583343) (lf 14698569875) (lf 3195139) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 1482931) (lf 6376104027) (lf 3178789)) (node (lf 360314359609671688) (lf 103916399665309) (lf 130307766132901) (lf 98965710602256)) (node (lf 1677885448) (lf 113812943986823) (lf 132507057627309) (lf 13422362659)) (node (lf 3288637449) (lf 4058707078566841466894) (lf 2039929) (lf 136353804124246))) (node (node (lf 11074183301) (lf 103916265447573) (lf 12839366271999406604316) (lf 3178813)) (node (lf 15944596496403) (lf 516143) (lf 127008828350631) (lf 10201096216)) (node (lf 414347110381682700) (lf 43985364615176) (lf 132507192058031) (lf 16644333688)) (node (lf 1053944579064430754) (lf 53331750363153) (lf 2072701) (lf 15772467302))) (node (node (lf 13356032135) (lf 12416622745) (lf 6376054815) (lf 3293515)) (node (lf 99516071190661) (lf 811075) (lf 136904835899593) (lf 10469531676)) (node (lf 303139) (lf 1695949) (lf 141303419347177) (lf 13423370312)) (node (lf 3288719399) (lf 123709085524113) (lf 8188182590) (lf 3288719399))) (node (node (lf 110511187370119) (lf 4094124085) (lf 140752589668512) (lf 3195245)) (node (lf 10256524826167014998022) (lf 13758931077) (lf 68727060930661) (lf 13422362654)) (node (lf 125906229502117) (lf 14027432133) (lf 2023651) (lf 16913031292)) (node (lf 7583703087) (lf 14094467220) (lf 3293443) (lf 7583703087))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x101a3ecc30b080d 0x175a3edc3110896 0x160c12d47dd84fa 0x87c12b425384a6) (w 0x1f7e2d685e084b7 0x25a3f0c5710bc1 0x113c20647e3870a 0x1f9e185840c8fcb)) (q (w 0x1fa62c1858d0989 0x2923f5c52d0bbd 0x26e1b580990136 0xfec28a80410605) (w 0xfbc2db85d107f2 0x50405981368fdb 0x5241388138826f 0x1d408e4141828a))) (q (q (w 0x1fc62bc84088fdf 0xfec02080d50045 0x161c1fd47f387f2 0xcba3fbc5d10feb) (w 0x1fe620984150b32 0x10623fdc5ad0b91 0xff2209c4130b02 0x1ff6075841985f2)) (q (w 0x12d23f2c0f70fc9 0x38c1fd47ff8912 0x200e34986589003 0x1b0c36484df0da5) (w 0x201e1908416900b 0x101c404c5710bb9 0x203617983f89017 0x16a2309c61301fd)))) (q (q (q (w 0x38c36e480f89c2 0x204e17984009023 0x169a40ac3dd0909 0x38c3ac48178b2e) (w 0x206e28a85d89033 0x197a300c6010c31 0x6cc1ae86350cee 0x20762ca85a48c33)) (q (w 0x8a40fc5970b49 0xe74405482181ae 0xc8c01143998732 0x202e13e85d4873b) (w 0x18de0d986050c6d 0x1262411c3ed07f5 0xaa42ea48258aee 0x20a615b82d2904f))) (q (q (w 0x204230ac68f0c29 0x181430d481181ba 0x8a07fc0ff0c37 0x105a3bdc73f0ef6) (w 0x1134239482b8646 0x20be1548246905b 0x1c0a1cec2e30739 0x13f42ec483182a2)) (q (w 0x20d60a881269067 0x96241bc5b30bc1 0x10c241cc5810b1e 0x18d40d9483b8b6e) (w 0x20f629685e28c6b 0x8a41fc7e10811 0x96237ec6f70dfa 0x21060b4816b0b3a))))) (q (q (q (q (w 0x1e02417c21f105d 0x1fe2421c327063a 0x21162d383ed04a2 0x211e21d82990b91) (w 0x2082424c177046d 0xa2c424482181d6 0xdac17e87851097 0x2d43a485910852)) (q (w 0x2f4020802301ae 0x1fcc37183fb07f2 0x1e2c19683ed108a 0x17c0b4859305c6) (w 0x1722422c4bf097a 0xfc200484d8876 0x12a40ea8183109f 0x21243ca82f7094a))) (q (q (w 0x5a43a580c70516 0x21462c985a704c2 0x8c17980e70801 0x1fcc1f783f106d6) (w 0x214642886e510a7 0x1a6242ac20b05a5 0xfb420a48578412 0x98c13086bc90b3)) (q (w 0x212417e86c890b7 0x5dc118485d87f2 0x218617b84a890bf 0x218e0b781770d92) (w 0xfc43088490d91 0x21961798401017a 0x8da433c5bb0b21 0x21ae1fe8869817a)))) (q (q (q (w 0x1722432c28b10c9 0x219435e486d8ae6 0x21be13085a690cb 0x219401183f110d5) (w 0xb8c179828b10c6 0x218e35e805f02d2 0x16ac2db88470da9 0x21ae126859090cb)) (q (w 0x218c1b583ef10ca 0x214c35a886f0d7a 0x164c171831d0b4e 0x12fc25e805f02d2) (w 0x113420348638d9e 0x21ac438c3e510cb 0x11ca439c5a7060a 0x21de2268875877a))) (q (q (w 0x168436185e50da2 0x21e442686d490f3 0x213614588730b56 0x105402080b10045) (w 0xfb421483f907f6 0xfb41b5886b10e7 0xb8c42686c5064e 0x1b3c25f805f02d2)) (q (w 0x12f42c985a710c6 0x2f442e484d8d7a 0xcb41f6828b07f6 0x17c171884d06be) (w 0x1fca426c6bd10c6 0x17c0b482e30b0e 0x1a12426c84d0d6a 0x14ec401c35d1006)))))) (q (q (q (q (q (w 0xfb443286c490bb 0xc14126859107ca 0xcb41f687f290c7 0x21ae02f816905c6) (w 0x164c2d384bf10c5 0xb52426c84d097a 0x98442648638526 0x213625e85930b4e)) (q (w 0x1adc43cc2c105a5 0x21f616086b690f7 0x1a5243dc20b10f5 0x1a3c2fc469580ee) (w 0x14a243fc00f0c62 0x220625284a903aa 0x682441c2a7037d 0xa84441488582ee))) (q (q (w 0xce2443c2471107 0x13f42e34889860a 0x22361de83389117 0x155a447c21f0491) (w 0x148425248918416 0x225613e82469127 0xa8e15182ab037d 0x11ca44bc1770931)) (q (w 0x1814301489988aa 0x181611180ba8c07 0x20ba44dc225037d 0x16dc2c840e581ca) (w 0x227e1de8474913b 0x12f4450c5930b41 0x229614682d49147 0x1e4453c20b0349)))) (q (q (q (w 0x1e41de833c9153 0x22b603c833c9157 0x171a457c3051155 0x3dc08e48b18a0e) (w 0x1be445ac0791167 0x229610588a4916f 0x3a45cc0ef0239 0x4722fcc5fb0bf2)) (q (w 0xfcc43345fb80e6 0x22ee03c833a90cf 0x171245ec6370d19 0xebc2b548bf86f2) (w 0x64444d82569183 0x87c122489b82d2 0x89413a85909187 0x6440b481bf1136))) (q (q (w 0x21fe43f81b2918b 0x6ca447c261111d 0x15bc24a46318c62 0x196e32d835c918f) (w 0xa7e152829f037d 0x91a464c20b1109 0x74412348cb807e 0x233e0478148919b)) (q (w 0x96a468c2611185 0x148c25348d384c2 0x235e2b985e091ab 0x17ce2fa85f3001d) (w 0x4622fac0ef0819 0xaec45e48d9817a 0x17742f081e90a76 0x236e459870c917b))))) (q (q (q (q (w 0x47a46ec0c9023d 0xb0416548df80de 0x1154226870091c3 0x210c428878091c7) (w 0xb8c3cd879d1152 0x12f402f818902d2 0xfb43fc4843897e 0x9444218321064e)) (q (w 0x17c2c982e30b4e 0x22a43c047f9897a 0x1e446d48518f3a 0x1bfa472c78d11b7) (w 0x239418288a90fca 0xfe417488ba9153 0x21441d2840f108a 0x62418288a90ff2))) (q (q (w 0x103e42688a30bca 0x16442db880d06d5 0x21941f2859109f6 0x103c190831d1086) (w 0xc1417185a7049a 0x179425f84bd0b26 0x21ba207c84d1146 0x210e25e87f98b26)) (q (w 0x21460b4821f110d 0x1e32443c3010951 0x22a616a80790416 0x68a473c0790239) (w 0x214c19648e982ee 0x214e02f816905c6 0x21aa436c86d0465 0x1e32435c8530642)))) (q (q (q (w 0x16b442348eb91ce 0x23b610b8256908f 0x1002477c0c7023d 0x22cc38848f18602) (w 0x23d63c888f380f2 0x103c3d0884d063a 0xbdc42487ba91ef 0x1cc35983e1069e)) (q (w 0xa2c3ea811f00c6 0x82c16a48f9818e 0x1bcc14588f911f7 0xb8c47b886b065a) (w 0x1f4442684bd00be 0x23bc37948f7881e 0xc9c3c8886b00f2 0x103c3e888f70642))) (q (q (w 0x1e408f48f7909a 0xfec47ec0bd11f3 0xc9c1f6884511ff 0x1ba2422c84d0642) (w 0xfe405e82f71092 0xb8c429832d07f6 0x161c27d828d00be 0x1e445986d690a7)) (q (w 0xb8c3f986e50dc6 0xc742c3805f02d2 0x213447b884510a6 0x214e03c86fe8fe7) (w 0x15aa480c2b7059d 0xa3416a81f91116 0x11ac20785ef0b5a 0x23dc25e84c10742))))))) (q (q (q (q (q (q (w 0x240e03c88e89117 0x24161f882270b21 0x1d2c483c8b70e91 0xc9c421884d1116) (w 0x113c37c484d863a 0x213642688a29117 0x213417188450659 0x222c238484580be)) (q (w 0x1d5443586dd0876 0xc8442688430e96 0x211e423888b908a 0x1b94438c8710b21) (w 0xc1443588470fe6 0x21341268321097e 0x12f42c988450b4e 0x21c43cd47f39116))) (q (q (w 0x12fc18287f309f6 0x21142d3824d0642 0x1d6a25fc4bd0b26 0x103c42184bf11ee) (w 0x12fe13185a6881f 0x103e20784bd0b26 0xfea051c0810145 0x9dc2c847f387e2)) (q (w 0xb042f0427784f2 0x171a421c5ad04f3 0xaba422c507052e 0x3bc20542af84e2) (w 0x213610482d4908f 0xad2435c2650b4d 0x168a158c2b1036e 0x1e40d242b584c2)))) (q (q (q (w 0x222e174840090e3 0xd3a451c0f70e05 0xfb41fe48f7806e 0x242e22f82789213) (w 0x8d4486c577092d 0xc2c22f840c921f 0x102c2ba84b49223 0x245629685dc9227)) (q (w 0x245e0da81b7058d 0x164c268848d0991 0x4c00881109233 0xace13782b29237) (w 0x232e10f88cb11a1 0x43448ec3f5082d 0xfb420b491f8b3a 0x248e086877a9243))) (q (q (w 0x1a8a492c2fd07f1 0x12da493c07900e6 0x1a4c32349298912 0x169a495c6650c8f) (w 0x614122492d89be 0x962497c1b70442 0x1dea498c05d00be 0x91c46180b1007e)) (q (w 0xe9c2a24933843e 0x14dc29c8618926b 0x20861718820926f 0x131249cc0430309) (w 0x13642d3493b891a 0x24c40f78196927b 0x42c20b825904ae 0x25062968928927f))))) (q (q (q (q (w 0x9224a1c52d096d 0x251606f812f006e 0x9224a3c56f0969 0x16b42ee494981c6) (w 0x253612184aa9297 0x210649f810b1081 0x120e1e884650905 0x171a49fc46308fd)) (q (w 0xc14266494f89fe 0xadc3ef49518a56 0x105c25e825892a7 0x624077825892ab) (w 0x4b401a812892af 0x164c26885a692b3 0x2576071824692b7 0x257e03b83c1067d))) (q (q (w 0x102a4b0c3050991 0xba424c496387ca 0x259e28a85d292cb 0x13224b4c45f0fbd) (w 0x38c1fe496b80b2 0x25be296894a92db 0x3a4b8c3ed12d9 0x16b42e246038c06)) (q (w 0x133c2cc84c892e7 0x65412c4975891a 0x25e613782c692ef 0x9524bdc1810491) (w 0x7bc12c497d83e6 0x15524bfc21f04b6 0x96a1e0c3c10a5a 0x25fc4bc49818b36)))) (q (q (q (w 0x2334124497984b6 0x260e10582d0919b 0x26160c482b704a5 0x1aba4c3c52d0aa5) (w 0x9524c4c20b0412 0x122425c498b856e 0x242a4c7c30b131b 0x25e412349918b5a)) (q (w 0xbdc0c24993843e 0xd324cac24907fa 0x9524cbc3dd09ae 0xbd4252405b80b6) (w 0x123426149998a2e 0x267624e85d09337 0x265a4cfc5ad0bbd 0xa4c3714997864a))) (q (q (w 0x24e412449a18f22 0x1fdc2c7851d0a2a 0x24e607188010802 0x92446684a30a4d) (w 0x10043fb858f0706 0x1fda4d1c0e31002 0x24e407189a309ea 0x17442c284aa9273)) (q (w 0xec0e981849347 0x1f8e01e87e2934b 0x16f24d2c1671349 0x13dc2a345bd89f6) (w 0xcc617183308a8f 0x123a197c2e3065d 0xb8c196448f85ce 0xc0e1708302865b)))))) (q (q (q (q (q (w 0x15120cbc169032d 0x13d4293454589ee 0x14a627a85288a4f 0x60a0c2c1670309) (w 0x59c0c3418382ce 0x234e2cb88d2830f 0xad24d3c5950b41 0x16542d342b58b2e)) (q (w 0x24d627b89349353 0x1442289c4ed0a25 0x13b4287451189da 0x63e0b0818e8a1f) (w 0xfaa10ec1630439 0xb6417843eb85ba 0xc5616d831485e3 0xc5a18cc2db0631))) (q (q (w 0xb64177431785b6 0x14ee277853a85df 0x5f2245c4f10915 0x984465417d82be) (w 0x24f62c9893c9197 0x226a488c0f71221 0x6f4497489b8b36 0x1fb61b487ec925f)) (q (w 0x21ca1ccc45d0731 0x13bc49b487386d2 0x23162cd88c4926f 0x3a04dc01d0135) (w 0x17dc00745ff8bfe 0x3e2fe800e8bef 0x6ca2fec62d0365 0x18cc0d9462d8c5e)))) (q (q (q (w 0x18be31d821c8367 0x872319c63d0439 0x195c1ae421d8c72 0x18ee32c835c8c73) (w 0xd7231ec65d06b9 0x19841ae46578cbe 0xfae33683ea86bb 0x122a32cc6790915)) (q (w 0x1a44308448b8cf6 0x193e348864e8c23 0x8722fec6910bf9 0x1a4431c421d8d22) (w 0xfae34883ea8c73 0x17da32ec6930cfd 0x1a4c31645f78d26 0x18ee349863a8c5b))) (q (q (w 0x189a305c68f0c15 0x1a3c32446278d1e 0x18be347862e8c93 0x199a32cc68f0cb1) (w 0x1a24007465f8d12 0x6ce34481b2801f 0x192a31ec6890c79 0x19dc329464b8cee)) (q (w 0x198633b86688ca7 0x17fa333c6770ce5 0x19dc32b45ff8cee 0x188e32186228caf) (w 0x183a315c6430c55 0x190c303460f8c86 0xd961b280228c0f 0x8a172c2e50045))))) (q (q (q (q (w 0x1c6401142e185c2 0x19a63b980228c87 0x8a16bc2d70045 0xb9c01142e385c6) (w 0xd861b0802285cf 0x8a1b4c3690045 0x1d7c011466d8ed6 0x19de3bf80228ce7)) (q (w 0x8a33cc7770045 0x1dbc011467b8ec6 0x1a2636080228cff 0x8a347c7670045) (w 0x1a8401146918e8e 0x8e37080228d27 0xdaa010c02106d5 0x5c1b546a18e3a))) (q (q (w 0x7600e836a802f 0x123a1b5c7390d41 0x574321448f82da 0x19a639b86688c87) (w 0xb9a16bc71b05ad 0x59424542e782da 0x19660b286588917 0x19ca336c72d0cd9)) (q (w 0x1d0c33b46738e42 0x19e639e86788cef 0x19fa33dc7250cf5 0x1aec344467f8e62) (w 0x1a3e394868e8d13 0x1a4a348c7150d21 0x1b6c01146938d3a 0x1a7644d82528047)))) (q (q (q (w 0x21ca350c3630fd9 0x167442046c18afa 0x26e008809a8dc3 0x126a38cc177121d) (w 0x2094118471d82ee 0xbe4172473982ee 0xfec20083f10e8f 0xa2c14686f28ebf)) (q (w 0x86c10c887e8ec7 0x8dc11981750ecf 0x233401b81848ed7 0x843bd476f8492) (w 0x1dce3e68017003a 0x1dde083810305c1 0x1dfe08381030ef5 0x13223e6c90d0461))) (q (q (w 0x75c2ea47ed8b36 0xe0c2c388258a4e 0x21063fb83fb0802 0xb52439c2c1059d) (w 0xa2c439489b8516 0x7141bc8618921b 0x243e24b849909da 0x10341f4830d0bf1)) (q (w 0x14b43a849ab8812 0xa4c36e49ad8eae 0x20942e849af851a 0x26c61e8847a904b) (w 0x100440083f105c1 0x41c08186909367 0x26de17483fe936b 0x26e64a7857310bd)))))))) (q (q (q (q (q (q (q (w 0xb524ddc52b0bbd 0xfc12249bd84fa 0xbba122c92f0442 0x125431c81790c8a) (w 0xef419f492f892e 0x27061dd8474937f 0x21fa4e1c1d50a4d 0x154a43fc18b031a)) (q (w 0x91412349c58a56 0x18c05342218442 0x9162238836814f 0x20de1da83bb06b9) (w 0x271e41b85b30bb9 0x92c29385890bad 0x5244d280910126 0x272e2c384169393))) (q (q (w 0x11c24e6c0c5023d 0x13bc2a949cf8892 0x57c0d049d189da 0x3c30b49d382c2) (w 0x13c4eac1010c2f 0x195c340851293af 0x276e223847093b3 0x155a4eec18f0341)) (q (w 0x3c408c49df9066 0x278e2dc85d493c3 0x279614e81b30c81 0xffc4e481d90fc5) (w 0x272607485d70292 0x3a40a489a50495 0x279c2c489c893cf 0x279e007860c9393)))) (q (q (q (w 0x2624edc43513b5 0x3144eb4099870a 0x47c08e81a5017e 0x125c0bc82ee93af) (w 0x27ae2b789e9892a 0x27244f6c8790dad 0xafc31b49c987da 0x181c046813d04d2)) (q (w 0x4f414782d4827b 0x180c05f8119015a 0x274c4eb806d00ca 0x20dc1dd83c30582) (w 0x277c16989d113b6 0xc0a09ec5491392 0x3a41fd49c98086 0x17824f7c3ed13bf))) (q (q (w 0x27c620a85ab0886 0x17c409e89ef02b1 0x4f62a4846b0226 0x20aa0acc1cb13c9) (w 0x46416b882b81de 0x92c05e80d701d6 0x12640b7859d043e 0xb7c3b488ab0eba)) (q (w 0xfb409e82db05b2 0x27ce43c8700827b 0xb04387413d827a 0x27de07583fa93eb) (w 0x12d24fcc0bf0bfd 0x155a4fdc4890a5a 0xcfc249c1a70926 0x4f24fec079077a))))) (q (q (q (q (w 0xb0c2f0413d937a 0x27fe07a811c937b 0x125c3954a0180ca 0x4f2501c15f02ca) (w 0x13fc24a413d8416 0xb6416f87690efa 0x13cc2e387ce940b 0xe6c2394a0789da)) (q (w 0x274441b835d0aaa 0x15bc2d7892e9413 0x282e05e83fa925f 0xffc1c2803d0605) (w 0x1712506c0e90292 0x3a43744a0f89e6 0x19da508c43b07f6 0x35c07581191056))) (q (q (w 0x16743c883fb017a 0x20ae1f687bb13fa 0x69c24d806d05dd 0x18dc13487de9427) (w 0x28540f482d2942b 0x18e43228a1302e6 0x1714219846d1412 0xed41dd892f129e)) (q (w 0x13fc4fe85570aa6 0x1c12497c9d113a6 0xa0c31b8a090892 0x11c44e889d305aa) (w 0x1c12224c4750776 0x112622482d3057a 0x172a4fec5b10b91 0x24bc22485070522)))) (q (q (q (w 0x4f4502820b1056 0x82c415892f1422 0x112609e8a0507da 0x1e543d0820b125d) (w 0x4f609e8a050892 0x1126298818b096d 0x177a415c10f1245 0x178a491c1e103c6)) (q (w 0x47a497c1e103c6 0x87c1254a09817a 0x47402781a29423 0x19f42884a1580ca) (w 0x7141b98a178c72 0x13b450b4a1989da 0x126a50dc1c5142f 0x18e43314a1d805e))) (q (q (w 0x27a250fc3c70cc7 0x1994323863b05be 0xc842084a21878e 0x7142884a238b32) (w 0xbbc301864c944b 0x27a2513c2d9005e 0x19745128a2109e2 0x191e1e386650c8e)) (q (w 0x1976077859d10b1 0x28a60cf8a21823a 0x191c1b783730936 0x1cc5104a2b8666) (w 0xe3c22184471456 0x28862388475027a 0x28ae16d82d91175 0x404278861b06b9)))))) (q (q (q (q (q (w 0x220a30dca15092e 0x186427587bd0322 0xaec12e892902d2 0x7ec16782b70bb6) (w 0x284413e859d043e 0x186c0b781c10332 0x2f405580ef1406 0x28ac08f811d1432)) (q (w 0x4f437f8079076e 0x186e2238455071e 0x185a516c4f1092d 0x285424d810105da) (w 0x47408f80ab1456 0x18bc318461780f2 0x288430d426d84da 0x1c4230dc47508e2))) (q (q (w 0x14ec2ef4a2188aa 0x43c0868676945f 0x11c430d8a209463 0x283e2768a0e8c37) (w 0x15b43ba873b0c31 0xa0c2f685df0a56 0x248c2df81f90592 0x68a2f6c1c30b5a)) (q (w 0x17b2519c16102be 0x111c2e284fd0a16 0x4f423585ad0ff6 0x11d41c783af141e) (w 0x28d60e185ca8bdb 0x171251bc28313f9 0x28e6285836f118e 0x33a495c92b078d)))) (q (q (q (w 0x17b430d49e793ce 0x28ee0b78a108c37 0x12e230dc61b08e1 0x122424b4a3d80a2) (w 0xe541cd84b4947f 0x28f60278a3c9483 0x1252521c36f05dd 0x1e40d14a458912)) (q (w 0x28760bc8a1c948f 0xf1a524c3b10cb5 0x126a1a9c35706a6 0x1102525c37706f6) (w 0x18f42fc8671017e 0x16242ea4a4d8cb6 0xdec50d4a4f8496 0x28a62218a2894a3))) (q (q (w 0x18ec15d8685145d 0x28fc2b784f10c32 0x28a4517ca4b092e 0x107c2288a511406) (w 0x8040fd861b027a 0x294e31b86829453 0x177252ac4ed144a 0x33a52bc4f309de)) (q (w 0x15bc2ee4a59886a 0x18641d8839113d2 0x18dc306864d14b2 0xb3c15d8a550366) (w 0x2f40558a1104fa 0x67c0bc811d023e 0x7ec114816f02be 0x295c23983710402))))) (q (q (q (q (w 0x294415d82448367 0x15bc45e460d94aa 0x295c3068497147e 0x15bc52a84968c1b) (w 0xe442f185dd0576 0xbba306c3710c1a 0x1e451286810c96 0x5945198a030932)) (q (w 0xdc40d9860d0006 0x186c09e8a2908e6 0x27a2514c20103f6 0x177c19e853b0912) (w 0x192415d85b500a2 0x196c30c8a4d0d0a 0x16d42f046858c76 0x6cc30649e98576))) (q (q (w 0x115408041b388e6 0x47433e89e90c22 0x12540cf8a2514aa 0xb6416f83510932) (w 0x28a438b8009001a 0x2609e81fb0402 0x532306c4891479 0x18c415c82cf04d6)) (q (w 0x17720a6ca010bf2 0x9ae22884730722 0x171a308c4ed1459 0x15ea514c50d0386) (w 0x18e40d884f1043a 0x2ac067860907d6 0x67c0bc811d023e 0x87615d82ce8363)))) (q (q (q (w 0x184451786190b86 0x10dc114826b0362 0x28a4491843b0866 0x27bc36f41b18b5a) (w 0xfb407489b687d7 0x59436c84991453 0x10ec1f581b102be 0x28b605589e68363)) (q (w 0x114c0a6839308e5 0x53630189d506ba 0x1b5a1c9c04305c1 0xae41674a3393de) (w 0x6c40044a3d8506 0x19b2004c13d0c36 0x1ff41fd832301ae 0x5320d8c3ed082e))) (q (q (w 0x1e408f80ab018a 0x1ecc07781b10f0a 0x5362ce87690e56 0xfb430dca0b0231) (w 0x187c1d8863894a3 0x28543c2817d067a 0x6c4000806500a2 0x10e452880ef029a)) (q (w 0x8044f786e9086a 0x1da43d9822903f6 0x1e120a6c0090b3a 0x47433680790ffa) (w 0xfb4077810f021a 0x68a0d8c59d10b2 0x110c0d84a51805a 0x7433641b188e2))))))) (q (q (q (q (q (q (w 0x6c252cc0170042 0x28d2004c009029a 0x9ac30c414d838a 0xb54169826913a6) (w 0x6c415e8a328363 0x6c616a829105a6 0x13c43768a290929 0x10ec2e185c10362)) (q (w 0x6c616a84370866 0x144403c89eb04d5 0x10d421c89d70cae 0x18fc322867d053a) (w 0x9a44e985fd0c6a 0x19322e0c2d305aa 0x27ae509818f0c56 0x292c50a8617147e))) (q (q (w 0x17040b981cb0342 0x69a2e0c9d305aa 0x6c230bc17900da 0x27820d8c43b07d6) (w 0x18fc2ff829d017e 0x27aa31fc5fd0c6a 0x69c5258a3f00f2 0x18fc0b981cb0342)) (q (w 0x9a44e985c11402 0x170630b82d505a6 0xfb431fc2e907f1 0x278627684f1092a) (w 0x14424f5c2bf05a5 0xfac24a828f14a6 0x170416c82df06a2 0x8a40d889e113d6)))) (q (q (q (w 0xb54169826913a6 0x28b20d8c009027a 0x69408e811f009e 0x6240d243eb93a6) (w 0x284e0b781a693c3 0x47c0d380bd1475 0xfb407483fe942b 0x28ce15b85e09453)) (q (w 0x104a1c9c1670725 0x52c4eb4a358886 0x4744e98a2b08e2 0x28d24ebc07905a6) (w 0x1a1c29d4a35860a 0xa4415f862c9477 0x274c16a82d3146e 0xf1c3328009141e))) (q (q (w 0x11d4238838f1472 0x294e039813d0362 0x79431886150201 0x283c4e982d3146e) (w 0x47c05581a5009e 0x52c1694a5b823a 0x4740d3817314b6 0x1e45294a5b88e2)) (q (w 0x294e0d8800914b6 0x24ae521836f1255 0x184424d81e502b1 0x56613489d30342) (w 0xf1c1aa82bf13c9 0x5cc14e86410cbe 0x9a41c789d302b2 0xa76313818e82b3))))) (q (q (q (q (w 0x12640f286310912 0xb4c4e981a10c22 0xf1c303866a86ab 0xf1a046c375011a) (w 0x187432f800f06a2 0x4fc05684250262 0x284405e8119011a 0x564147835502de)) (q (w 0x285403280731256 0xb54169827d04d2 0xe3c30b89d30452 0xd52007c47508e2) (w 0x28440b7849b0396 0x46403980bd1256 0xae413e814b142a 0xe3c30b82d505a6))) (q (q (w 0x2409e800f1402 0x294c0d8847108ea 0x28ac4eb83ea811b 0x6c4114808d00f2) (w 0x177a046c0090c2e 0x8417140ad8b6a 0xb4c16087048263 0x143a004c08d0012)) (q (w 0x14ea046c6570d02 0x276c1ae413f8d1a 0x5660558a2d0c06 0x11b42f684471431) (w 0x8042b78489117a 0x5e430b8a1d0932 0x1441c683b702b2 0x1004174833b067e)))) (q (q (q (w 0x1e408e811f017a 0x1c8c09e82290f02 0x243ca87990ec2 0x6c6141821c82b3) (w 0xd560fd82010c69 0xb4c14882bf0c31 0x6c41aa82d506eb 0x10dc219826b0cae)) (q (w 0x7ec0d943eb8b5a 0x1a1408f41b38402 0x28bc0cf8179023a 0x109610081fb1436) (w 0x181e07482a91421 0x10e452586e502de 0x107c22884248c3b 0x6ce1f581b308da))) (q (q (w 0x6cc16982bf0b81 0x8a41f587a10c3a 0x6ce3cc87610e46 0x28dc51c85ed06e9) (w 0x1e643b087230ff6 0x11c42238475071e 0x13121bac0090f2a 0x220c1f5c53f0322)) (q (w 0x2f42cd84d71422 0x121c244811f0f2e 0x126c24a816f033e 0x82450c864706de) (w 0x11541ba87a1001e 0x11c423a838f088e 0x1e6c09e879d0366 0x243ca87610e4a)))))) (q (q (q (q (q (w 0x11ca004c1590666 0x1e445c400f8762 0x56603c833e827b 0x20ac20a41b385d2) (w 0x23344ca43758b3a 0x10963fe822301ae 0x1674191810f082d 0x170614082ce890f)) (q (w 0x175a2f6c9e90c31 0x161c1fc461d8b72 0x191e176833a8c83 0x14ea32fc4890931) (w 0xfb4511466b8d16 0x1a2e29585dc8d0b 0x232a415c3050825 0x1b0417185bd04e6))) (q (q (w 0x10442c8810f021a 0x20741f685e5082a 0x1b06130821f0b2a 0x9cc110492b891e) (w 0x123c2c884290b7a 0xfb44d485e509aa 0xfea110c595103a 0xe4450f481d81ae)) (q (w 0x88426a892a932b 0x24ae10f82611352 0x6e40de82c704a9 0x13e436049d782d2) (w 0x87c2ca89d71256 0x61446146c184c2 0x612495c0e50552 0x280613088c31196)))) (q (q (q (w 0x2250ac4d50b4d 0x5cc24d46c18d82 0x28be22a84709447 0x88427d84f90b21) (w 0x98410f859507da 0x25e448b8a008443 0x10ec238497991a6 0x294e00b83029473)) (q (w 0x88600482210d81 0x1b0622884470cad 0x296e22884470cb5 0x208a52ec3ed07f1) (w 0x27dc3394a5f817a 0xfb440e8415021e 0x1052530c0790b2a 0x298e2ca83ed1172))) (q (q (w 0x20a410f89e104a9 0x27863c6820b04c2 0x29860048a6114c5 0x3ac447839307f9) (w 0x13944aa810f0ce6 0x16541f689a9103a 0x298e03c8261043e 0xe4c532c0eb111d)) (q (w 0x29744aa810f0cf2 0x87c13089a909ca 0x16541f6881d10ea 0x110c2ca8a6313c2) (w 0x886110800914c2 0x11ca4f0c44308e5 0x3ac0114a61877e 0xc8c0984a6381d2))))) (q (q (q (q (w 0x119c20841318636 0x29a6130800894cf 0x2152535c293059d 0xfb43fe4a6d8582) (w 0x29c614882d494df 0x298a539c07d0699 0x13e42474a6381ae 0xb8c1b28a66891f)) (q (w 0x121c4eb842506d2 0x11ac53783ed043e 0x884004859514d2 0x275e06b83fc8443) (w 0x154a533c27d11f5 0x29a624b89290332 0x52253ac3f505c9 0x22e44bc4a778126))) (q (q (w 0x165c110878100f2 0x205a53cc00904c2 0x17bc2d24a7b84c2 0x27ce10589f294fb) (w 0x29e42708a7f8f3a 0x165c2d382210012 0x92a110c00904c2 0x29a24d2c9a50b1e)) (q (w 0x472534c4890a5a 0xe0c1814a7980ce 0xc2618483389503 0xc52520ca4108e5) (w 0xe3425a4a8380a6 0x29065208a858722 0xb6c16c83390eb9 0x81610282d4950f)))) (q (q (q (w 0x12da229c45308e5 0xa342e34a898a56 0x2a3617b81849517 0x154a547c5e70b49) (w 0x37c0974a9189fe 0x17a42e84a93810a 0x2a5e1638256952b 0x174254cc597151d)) (q (w 0x166c4bb4a9b8a2a 0xe42c7896c92ef 0x1641974a9d928a 0x25ae02b896a953f) (w 0x2a8612c80570255 0xcba551c07f05c9 0x105c20a8aa5874a 0x2aa62ca83f5154f))) (q (q (w 0x2aae02184a10309 0x2ab60948055025d 0x612546c2f91519 0x2ac61248aaf919a) (w 0x129a559c5230bad 0x25ca55ac51902fe 0x103c2624ab789fe 0x113c2394ab98986)) (q (w 0x2af624684a69577 0x129255fc4db0b45 0x25f2560c4d1091a 0x2a34200497d83ee) (w 0x2b160ca89189587 0x87c2cb805b11a5 0x2afe2f28abe80b7 0x164c268848d1571))))))))) (q (q (q (q (q (q (q (q (w 0x2b2629985dc958f 0x180a565c1c9142d 0xd744d580f301f2 0xe641cf4acd8cb6) (w 0xe7e29983070733 0xfe2567c8cd1555 0x2b0c1244ad185ee 0x2b56087892095a7)) (q (w 0x2b5e2cb810f12f1 0x2b66219844508e1 0x536148814d05a9 0x26e256dc48d0b21) (w 0x1041fd49b9851a 0xf7423d4add87f2 0x39c17c840095bf 0xb6416d888c95c3))) (q (q (w 0x17a41f18480911b 0x2b962d6857a95c7 0x2192573c31d0985 0x197a574c2dd05b6) (w 0x166420b465f82ee 0xb7c16c889695d7 0x2bbe0ea818295db 0x201a578c2f70801)) (q (w 0xbdc1fe48078b32 0x524019812695e7 0xe9420b403381b2 0x165420a4af5882a) (w 0x2be6132824695ef 0x2bee20b83a508cd 0x8c257ec4d91141 0x8241694aff851a)))) (q (q (q (w 0x2c0e2f585a49603 0x2c162c984d50b41 0x1042450c4d11141 0x17420a4b0787da) (w 0x16541f68b098822 0x2c362f585a09617 0x14542534b0f8b2a 0xb7416d84069623)) (q (w 0x2c56221847a9627 0x10042c0849d0b41 0x146c1814b178fee 0x38c2004b198a2a) (w 0x2c761f6880c9637 0xfb458fc0dd07f5 0x2c8e2c385d49643 0x2a1a216c42d07f5))) (q (q (w 0x2bc2543c3dd075e 0xfb44034b2581c6 0x2ca61f88af2964f 0x2b92584cb0905c5) (w 0x1742572c2df05ba 0xe04595c3f90b0e 0xa444584b2d86fe 0x2cbe10588629163)) (q (w 0x12d2598c1d70a51 0x2cce29682df05b6 0x1d9259ac20b0aa9 0xfd44034b3795d2) (w 0x2cee515875c9673 0x208a59ec07f024d 0xbdc52e4b3f81c6 0x2d0e1f984149683))))) (q (q (q (q (w 0x21662ce810b10b1 0x162c2548aef0949 0x101c22f86fa95df 0xb7452e876105b6) (w 0x2ca60698b28968b 0x2a825a3c07f0259 0x17a440d4aa1820e 0x2d2e2ce825c9693)) (q (w 0x20022d1c5e50b45 0x10c3bb89930b02 0x2d1438d80e31292 0x1040954b45843e) (w 0xd8c2334b4d8072 0x2d462cb84be969f 0x2c843b0845f080d 0xb7416d890d0dbe))) (q (q (w 0x97c5a24b538df6 0x2d145a98744968b 0xb2e10482ca968b 0x2ea0e9c1d30305) (w 0x102a09ac3f7026a 0x1afa1fbc6fb01ee 0xfda515cb451456 0x1afc16ec2dd05b6)) (q (w 0xa3416743f7968a 0x20e041834696a7 0x104c20a832b14e9 0x136c25f4a758b32) (w 0x166c12a44bf8b3a 0xe9c02c833096ab 0x60a5abc345069e 0x12940e88b598086)))) (q (q (q (w 0x17442c284a716b7 0x2d762f285151036 0x87c13080e90491 0x6fc151861c96bf) (w 0x7401086888c3b 0x18125b0c6cf002e 0x725b1c3f101ae 0x175a5b2c3cb07aa)) (q (w 0x25362c58587129a 0x12aa3b3c7670465 0x7242e545258a4a 0xc5a5b3c2970462) (w 0x88c3214b69871a 0x4bc549876f00fe 0x82c4e9422384ca 0x58c57f4a938e76))) (q (q (w 0x20fa57fc71302be 0x169a41fc45f0582 0x25043974b6b89c2 0x169c27084d90e76) (w 0x9842cb872b02c2 0x57c0b08a469283 0x165c496894096db 0x25065b6871f04c2)) (q (w 0x165c55f88550e75 0x88c38f4b6f84c2 0x29434d815b077e 0xebc447876f0076) (w 0x40c321847301be 0x11544a086b9020e 0x2dbc4958a8f0e4e 0x25fc0fa81ed0dea)))))) (q (q (q (q (q (w 0x9842cb821f036a 0x250435c41ed856e 0x7b4441824701c6 0x98410f815d0e6a) (w 0x2c4075864283db 0x9840f688d300b6 0x82c47086f483eb 0x87c0fa824704fa)) (q (w 0x9842cb8abf0e76 0xec1d780a483eb 0x11cc0ad81f103d6 0x2514441888f0ede) (w 0x115446580df01ca 0x1ae408186f50c86 0x16c2f387271282 0x165c10f826104aa))) (q (q (w 0x1cd40ae81f511a6 0x9842cb85a503da 0x56e13e82ce81cb 0x13fc50141ed856e) (w 0x7d6130881e83e3 0x250a0f8c1f10e55 0x1cba111c16502c2 0xba44b646439286)) (q (w 0x15ec24c83e50e6b 0x1cac0b2815f02c6 0x1ae4111873b09b6 0x3943a085ad1282) (w 0x9842cb85a70e5e 0x13440f8873a8447 0x1d041118a7b09aa 0x42c20b40e581ca)))) (q (q (q (w 0x134c321873a83e3 0x88e0b2816109ba 0x38c4a484a107fd 0x15ec1f2825f043e) (w 0x190e0b181650b5a 0x190c39587350931 0x57c0b1857b07ca 0x1c7a321c5ad02ca)) (q (w 0x88e111873596da 0x14dc31c83e70629 0x193c39784b70972 0xbbc39d864509ae) (w 0x280c24c850b09fe 0x584111857b0e56 0x57c003800302c6 0x16b4399871702ca))) (q (q (w 0x1cd432186b90666 0x1bd2003c6430d72 0x91c13e82cf0582 0xc5612f821f01c6) (w 0x29041e346438d72 0x135c340872f0cc2 0x82c239873b0a22 0x1c7c4e981ab02ca)) (q (w 0x5840d1807316da 0x125c226837902be 0x88c39580090932 0x3940b2815f0c86) (w 0x2a242b64009800e 0x125c26b84fd0e5e 0x88c5b6872b0e3e 0x3960b2815f02c2))))) (q (q (q (q (w 0xf8c07289390d71 0x274c0fc82090d36 0x1c3a0815d0bd2 0x57654980090e4e) (w 0x1cec1ee85e901c9 0x2db40fc820b0e3e 0x57412f86b913a6 0x2439380070e82)) (q (w 0x2607b883e800f 0x25941ff40e58dea 0x6ae0c8893a82bb 0x1022111c4fd092d) (w 0x126439546439012 0x57c1a782e905ee 0x82c39d83e102ca 0x1c7c03189d3000e))) (q (q (w 0x1ae4039869b16da 0x57c0b081a3062a 0x586039811e800f 0x2bca18ac58f0491) (w 0xde419c464f87da 0x16b422685dc8d37 0x1c5e21d84748deb 0xcb2212c3f10849)) (q (w 0x2bfa38fc4c5074e 0xe04252472b800e 0x1cce2c98a148e5f 0x8d239ac27d1065) (w 0x1c389815f02c6 0x1dbe1318a988e77 0xffa404c27d10d1 0x2f444548338b0e)))) (q (q (q (w 0x222e13e823090d3 0x2c7a495cb2307f5 0xa2c40586d90b0e 0x1c389872b0e82) (w 0x57c0b182310d72 0x121235cc0070e26 0x17a454943a38746 0x1ae635c872b0e82)) (q (w 0x15ea36cc44d08e1 0x5940b183e70b66 0x1d061b8844082cb 0x11340b2882d08e2) (w 0xa2c066860f0cea 0x1ae4393873b0462 0x57c005800302c6 0x39400387130e56))) (q (q (w 0xe342b888648007 0x166c0d5400b84d6 0x10344a8864281cb 0x94c12a80ef0b1a) (w 0x2ce20b2c44d0b36 0x9f443941ab820a 0x58c50582348c1f 0xfb4003871302be)) (q (w 0x1afa001c0030e46 0xb7c2454007968a 0x58e16f865882bf 0x2bda02dc26100b5) (w 0x164c55c42df87da 0x19662c98ada8917 0x109233ac59d15a9 0x153c50c4425803e))))))) (q (q (q (q (q (q (w 0x1ae600c8aa88a9f 0x276235fc0e31365 0x166c4aa471389da 0xe7e22e839e8e47) (w 0x2b4a393c26112f1 0x15fc265472b919a 0xfc440e44c7898e 0x1cee26d8b5c8997)) (q (w 0x1c9a1cfc3b3073d 0x98456b43b38b2e 0x2076058891c8e4f 0x247600180c513f1) (w 0x209e07487f5104d 0x1a5649386950d85 0x249e0c680650345 0x252249cc3830bb1))) (q (q (w 0x16042c1896d159e 0x160e13280e30b4a 0x102a49dc3df0909 0xc2c4a0c3e901e6) (w 0x122418584b49287 0x25461f289b6928b 0x17624aac7b514b1 0x10224b2c51d054e)) (q (w 0x20841fd497981e6 0x7060e0817c9367 0x274e0718aaf1291 0x11fa4ecc44d0fcd) (w 0x15c456443a38746 0xde4281861893f3 0x280e0018499092e 0x1772041c2f90105)))) (q (q (q (w 0x190a50ac5b308ae 0x102250cc0f708be 0xc5a22cc0f708b2 0x117430c4a598caa) (w 0x5a53dc00308ae 0xffa544c3db07a6 0xdc42384a938b16 0x17942d04aa988e6)) (q (w 0x22f255cc595155f 0xc49b48bd8006 0x1dae001876a926f 0x243a43fc00310fd) (w 0xc2f9490f8006 0x17de00185f68be7 0x17e2301c0030c05 0xc2ff45f98006))) (q (q (w 0x18d600186348bff 0x18c231bc0030c6d 0xc2fe46318006 0x18b6001862c8bfb) (w 0x27524d5c0031355 0xc2f649d58006 0x186600186188bdb 0xd52136c00304d9)) (q (w 0xc4f243558006 0x289e0018a2693cb 0x279a526c0031499 0xc51649e78006) (w 0x29560018a54945b 0x1d9a564c0031599 0xec430c40038006 0x14cc29b87c08ecf))))) (q (q (q (q (w 0x18f631e8670959b 0x17e434346718e82 0x21941cb830d0a76 0x7e446047418fb2) (w 0x2b3e0bb87949183 0x2b4e3c883bf0d65 0x197c24b83790a21 0x1a3a288c1770912)) (q (w 0x1ea40108017003a 0x2b5e301835c95ab 0xfd42ce810d0829 0x2bfe0bb823495ef) (w 0x52259cc5890ba1 0x25fa0ecc1d903ae 0x19bc21f4b4584be 0xcbc2094b5d8c72))) (q (q (w 0xc1c2034b6d94ea 0x17dc3094b6f88ba 0x6d40dd82ac8c27 0x112c222865a96e3) (w 0x2dd60f1853a96e7 0x2dde06f825f12f5 0x2de617c80e10801 0xbe42008035068d)) (q (w 0x2df607583fe96f7 0x10225bfc5ad0fd5 0x69a5c0c45f01ee 0x13ec2e94b8382ee) (w 0x24c42664b8589ea 0x4b4058812e970f 0x1f7c22d89369713 0x20ac25d4b8b8bbe)))) (q (q (q (w 0x2e3628386189057 0x2e3e27d84f50ba1 0x16422c1c5830b51 0x13e427d83ed0b3a) (w 0x180c52c44f9843e 0x97418285f494b3 0x2e462cd84cd0beb 0x12925c9c5d70fa1)) (q (w 0x12aa5acc4a716b2 0xb043854b958602 0x2e66439870a972f 0xb8a5cdc9910e15) (w 0x1c2a5cec0410166 0x2e860fc8b9f90f2 0x87c5d1c25f1291 0x87c12f89d2974b))) (q (q (w 0x13ec1468b92974f 0x2b725c9c27d09ea 0x20e420a4ba987da 0x71c0e584969757) (w 0x2ebe0f48618975b 0x296a5d8c7e10fb1 0x9e43854bb38bf2 0x69a13cc8590886)) (q (w 0x3bc12e4bb582ea 0x1e40d34bb7856e 0x105c54f81269773 0x2eee004870a953f) (w 0xb525dec05f065d 0x165c2d04bbf845e 0x165c13185a49783 0x2f162d685c69787)))))) (q (q (q (q (q (w 0x2f1e3aa828d1731 0xfe25e4c30b13f5 0xbb424c4bcb8606 0x3740944bcd82f2) (w 0x274c2c78800979f 0x12aa4e9cb1b05f2 0xfc0c14bd182de 0x2f56219846e97a7)) (q (w 0x8c25ebc3050679 0x14dc2ee4bd98432 0x115c2034bdb88a2 0x19f25eec30b07ce) (w 0x86c4ea4bdf8bfa 0x5cc10081a697c3 0x198e33183c897c7 0x1e6a5e3c4f9178d))) (q (q (w 0x2f1e3678bc71776 0x2f960c683131319 0x8843aa8b931731 0x13dc2b584dd1776) (w 0x1ea43c58ba109ea 0x1f245e387d10bd2 0xdf45264bbb8d9e 0x69408f804d0056)) (q (w 0x824039809f0142 0x11cc356841f08a2 0x2eec1d783e108ea 0x17a43d4877109d6) (w 0x1b3c3e48bc70fa2 0x254419d402b8f16 0x136226830b0fb2 0x13ec15d87dd059d)))) (q (q (q (w 0xddc23a409f89ea 0x402050c3b7067e 0xcec1aa830f0c02 0x9f4174887305aa) (w 0xfb404f85d707fe 0x13ac27d804d0f36 0x47c05580bd09ea 0x1b3c0158079023a)) (q (w 0x2f1c3e885e90f52 0x13c474404d8f92 0x88450e87550bf2 0x11442268a5b142e) (w 0x1e43b884eb088e 0x27aa04fc7b50156 0x16cc32b85ed06aa 0x27a423983b1117a))) (q (q (w 0x133c3da8be3013e 0x1dc4275804d0f7e 0x1e4050811f023a 0x17a43d486cf0056) (w 0x1363e48bc70fa2 0x11cc028802f1765 0x15ac1d788ad067e 0x47c05580a1009a)) (q (w 0x1ea40158079023a 0x13d427584f70bd2 0x1b3c3e48ba10ee2 0x1f445c78bc70fa2) (w 0x297c08f402b978e 0x27e32e8118809b 0x101a056c2bb0159 0x2e7a1bec38d13f2))))) (q (q (q (q (w 0xae01584fb8416 0x17fa300c0730789 0x11f232ec11f00da 0x10cc41b46ad87be) (w 0x180a367c47108e6 0x171a3dac0f301f2 0x18c22d8c5b1050e 0x81c16647bf8a6a)) (q (w 0x27ae18685f892a3 0x154227cc4f90f35 0x27e628285c506e2 0x2e3e15f82bb0c69) (w 0x2e123f5c9470fd5 0x13ec3e485e902b6 0x56e3e887a9172e 0x49a3d4c20f10f1))) (q (q (w 0x2e6c0ad47d180f6 0x251c13c879a928f 0x56e0ad85ad0056 0x11ca13cc0e711e1) (w 0x274a3cdc15b075e 0x13dc3cd856b09ba 0x56c2268ba109ea 0xae015825f0f92)) (q (w 0x8040fd8aa90ecd 0xb0443c8abb048a 0x27a43b884eb09eb 0x1e2c385815b089a) (w 0x12da015c4fb0056 0x14b448a84f78ade 0x1d9e1c8861889f7 0x914144892f1552)))) (q (q (q (w 0x21cc43c8abb0bc6 0x13ac4f4870b0582 0x1d540ad844d0ee2 0x1824066402b8056) (w 0x7a425b40cd8be6 0xac27c415b83ca 0xae5cc8b930eaa 0x13ae03280f90235)) (q (w 0x46227cc28f171d 0xc4c205460981ee 0x27a2385c7b50c06 0x15ea3aac35d08ae) (w 0xe5c4a547718846 0x1e6e22e84070f17 0x63a3e4c50d0b8d 0x251e0d181a703be))) (q (q (w 0x1772029c0530345 0x63a4e9c5d70b56 0x15f42644b858352 0x2e5e2a887c69727) (w 0x2e660d181c10349 0x22125cdc1c7034d 0x17fc3194b9f8966 0x1f2614887c88c67)) (q (w 0xd125d0c1991251 0x19da5d9c4d707ba 0x82c0d34bbb80fe 0x36c12f882e978f) (w 0x20be10589d081b7 0x2746188818b0c31 0x20f25f3c29d0c61 0x132227dc4fb130a)))))))) (q (q (q (q (q (q (q (w 0x28cc12b4be9832a 0x29425f5c57d0b56 0xb40d34a51804a 0x97c36a4bed804a) (w 0x13cc278857a97df 0x2fc6312894689e3 0x2fce0b88289046d 0xd724dec5b51379)) (q (w 0x178c2f083970b66 0x2fde0e281a697eb 0x17825fcc5350bc5 0x57a2dac5b504d2) (w 0x54440a415f8cae 0x80c0fe863097f7 0x145426e84ac97fb 0x2f661438bd8895b))) (q (q (w 0xae615c82bd0c61 0x14a5ffc21906a9 0x11c0d14c018096 0x3006600840b009e) (w 0xee255803b03a5 0x15ea0e9c2890599 0x5a412a422b8456 0xa5411b4c0382d6)) (q (w 0x86c301429582e2 0xc34034833a980b 0x1d342f48756980f 0x302e08386769813) (w 0x60a606c4cf0949 0x12346064c0f8a46 0x6fe01581be981b 0x1a7204dc02b0135)))) (q (q (q (w 0xac462469d8056 0xa8e01582a2918b 0x220214fc02b053d 0xac42848818056) (w 0x220e015888290a3 0x7200bc02b002d 0xac010401d8056 0x294e0158a528043)) (q (w 0x2d92098c02b0261 0xac30e4b658056 0xae0158a888c3b 0x184a4eec1c713b9) (w 0x1a42544c0070156 0x97c1234c11802e 0x267a60ac21f1827 0x149a0f3c1e703ca))) (q (q (w 0x7662eb838703b2 0x5221c3c0210ced 0x7433f41d983b2 0x304260bc0170042) (w 0xcf2608c021003a 0xdbc1ae4c19808e 0x5c00e83869837 0x9fc1448634870f)) (q (w 0x307e186840a983b 0x30860b581670491 0x175c04880930a4d 0x20c436b45278292) (w 0x1b5c0a786989063 0x309614182ce9847 0x8a60fc0fd183d 0x309e00b8021003a))))) (q (q (q (q (w 0xd22614c1d10bb1 0x55434b4c2b8702 0x14c42aa4c2d82a2 0xa7e14f824a8a63) (w 0xcea617c5350bbd 0x30c6186840b008e 0xb32619c1c90461 0x21145c785df0a9a)) (q (w 0x30d62d6828d0b8e 0x2dd62ef8b750599 0x154a61bc9230599 0xdc419c4c398a6a) (w 0x1c7e38f84c886e3 0x1c3a61dc1510251 0x3e42ff4c3d889e 0x31062f385d4987f))) (q (q (w 0x1212621c53f0989 0x311e2f48c4587c6 0x6fa624c5e91535 0x110c3ec4c4b8a46) (w 0xe04234847a989b 0x20942e8835f06c6 0x2e362828b8c989f 0x31462ab83910aa5)) (q (w 0x1262629c0f70e19 0xafc61b422d845a 0x30e60ff8c38986f 0xcc24e2c9c50989) (w 0x31561a5834f0742 0xb8a62bc30d15ad 0xc2c4894c599262 0x2f7c2874c5b8a5a)))) (q (q (q (w 0x31762fc82b897bf 0x96262fc3d90909 0xc4456b4c618206 0x14843b94c638626) (w 0xb0441e4c658bae 0x1ae03588dc907b 0x122a633c027046d 0x13f438e4c698d16)) (q (w 0x13ea636c5d918d7 0x1ec2637c40901de 0x125a638c4d509b6 0x62448c4c7382ee) (w 0x189c5fe4919860a 0x8da63ac947034e 0xa543b54c7784fa 0x8dc39a871898f3))) (q (q (w 0x31ee29e84c68e6b 0x31f610b898b11ad 0x12a263fc1d10305 0x12a2607c4a5181e) (w 0x1c3a17dc2fb0302 0x15bc48a4c8181ee 0x31ee18e8c7a9907 0x6fa449c2f51125)) (q (w 0xfac2ec8c858a3a 0x321e2ea85850b72 0x322626a84d70f1d 0x15a2573c53d15cd) (w 0x129a0f5c1f303d6 0x175a0e6cb59039a 0x133c55e45698b6e 0x322e5e186d0957b)))))) (q (q (q (q (q (w 0x31a62c285ab18d1 0x1742625c5b91895 0xafc3b54c8d8a42 0x32461b98712991f) (w 0x472649c0511511 0xe044124c9580ca 0x175462585d8992f 0x9bc1564c4b8546)) (q (w 0x325e64b85d084df 0x235264cc5ab1015 0x12aa46ac5231852 0x7fc60e4c2983a2) (w 0xaf414e82b89937 0x23240d382890092 0x5dc10582d505a6 0xae60b88230853b))) (q (q (w 0x692467c0d9119d 0xf404c4c9d80d2 0x2a3e2ca8a8e8133 0x31ea5bbc21f16ed) (w 0x17a45fd4c7b89ae 0xfae2cd83ea97f7 0x2952573c4d715cd 0xf9c22c4a55838a)) (q (w 0x2eae2ce8baa88b3 0x2962309c0070c25 0x13b45c64a5985b6 0x318e16d8c62971b) (w 0x2fd25f5c58917d5 0xb6c4e84bf585b6 0xdf61c7837c85b7 0x280a45eca571179)))) (q (q (q (w 0x163c1fd49d18c22 0x2fd652b8bf49407 0x168a57ec5e715f9 0x1c456b45a389c2) (w 0x32442aa4c9f8772 0x17642dc8c849923 0x47a642c2a30baa 0x117c41e407580ea)) (q (w 0x159e5ab85669943 0x9725abc5b7189d 0xd32651c57d0b12 0x72c2a94ca580fe) (w 0x2cd41dc8a7a994f 0xce464f833a9953 0x32ae0ba8234993f 0x2c12656c081024d))) (q (q (w 0x15f46214caf8bca 0x12345ad8abc9887 0x97415b85e296b7 0x1324263858d0a56) (w 0x2194204830501de 0x6fa658c44d0b36 0x17524f1c88313c6 0x2abc3694cb38b0a)) (q (w 0x18242d0870e996b 0x32de26b859b196a 0x179465cc6090e1d 0x135c2cd8cb7196a) (w 0x32de13f8a54996b 0x31de2cd8c77190d 0x321e3a4878502ee 0x321a65dcbe31179))))) (q (q (q (q (w 0x23e43c74c8791f2 0x321e64385e5197b 0x1cd265fc5a10f1d 0x23e4644473582ee) (w 0x2aba643ccb5190e 0x166c643873f09aa 0x5dc35d8c76955f 0x1af436484d50bca)) (q (w 0x8d2557caaf0da6 0x2e3c1694c778436 0x9fc1448355190f 0x11c414584409913) (w 0x199c2ff835106b2 0x47c644806500da 0x5dc63b884914ae 0x2e3a1acc44d0b7e))) (q (q (w 0x31dc16985ff17e6 0x462644c06d00ca 0x17fc6434cb581e6 0x1940368c8902e2) (w 0x321a660ccb50416 0x330408f4cc38512 0x1da43d987b71983 0x10842034cc586b2)) (q (w 0x2da6329865716d2 0x1022661cc9b1985 0x2da42108cc781f2 0x2e3c1674cc98cae) (w 0x333616086f89997 0x1d5c667c20b05a6 0x334e1da8cc899a3 0x33165578cc519a1)))) (q (q (q (w 0xd6466ac8f90f09 0x336647c878c99af 0x336e3e98afd0f55 0x1d9466ec5ff1985) (w 0x337266fc8490f4e 0x337c57e87cb0ef2 0x31dc08f806500da 0x1e8a66ec1771092)) (q (w 0x336c66e87b915fa 0x337e2f385a099b7 0x32fa670c7d30f56 0x2ee465fc7830bce) (w 0x1e3a671c20b02ee 0x82c0bb8ce31772 0x1ee466f87a299c7 0x338466d8ce299cb))) (q (q (w 0x1d3266dc59b19ca 0x331466d875919be 0x335a662c59b155e 0xd643dc4cd789b2) (w 0x23e43a44cd799ae 0x335c66dc75909b2 0x338e304870c99af 0x1eac672c5e70e69)) (q (w 0x2ee43c14ce78f6e 0x339c67281770416 0x1f4a66ac4d919aa 0x33543dc84e919ba) (w 0x2abc6628cdb19ae 0x3356024818e998b 0x18b431288c9034e 0x9fc14482d3057e))))))) (q (q (q (q (q (q (w 0x18b610581771092 0x2092464c4af0d9a 0x232436848258b6e 0x2abc66286bd0d92) (w 0x75401f8ac29193 0xbdc43084a5181e 0x303e268848d155f 0x82c455891910e1)) (q (w 0x1d743c48cc09233 0x303c6578cd91232 0x303c47c8cbe998b 0x23242688593198a) (w 0x145466087d2981f 0x123426982f7094a 0x331665e87790f96 0x335e24684d3155d))) (q (q (w 0x133c28a8b5b1691 0x23246078cc499b7 0x1d3448c8756981f 0x2abc66f8749195e) (w 0x303c3ac859309a2 0x155248cc8c9091a 0x2b1c10583bd0a56 0x32bc36386d1158f)) (q (w 0x13445578cdf0d86 0x123448c86d30b26 0x3543f948c99192 0xc0442788868fe7) (w 0xb540cf82369233 0x303e2268bea833f 0x1c663ab87190f6d 0x67c60e81fb190d)))) (q (q (q (w 0x1c24662cbf30bfe 0x1b407986fb0df2 0x1824275811f0232 0x8cc15b88ec99bb) (w 0x2c2394ce5859e 0x33a61cb8a5899cf 0x33ae13e88730d6d 0x5dc3644ced8baa)) (q (w 0x9f40e88237157a 0x17b2677c51d0bae 0x9142f181fb0722 0x33bc34e82b705a6) (w 0x11cc5548ced0be2 0x11ac2cf844d181e 0x1a765f986cd000e 0xf9c3f08397175d))) (q (q (w 0x2aa4204840d0c86 0x1b34003844d13d2 0x99c5f9869d01de 0x6fa34ec59f0d7a) (w 0x152c4e94baf8322 0x337434e4c0f89fa 0x82c38c469d9192 0x2314169851d0a46)) (q (w 0x13f412b8259056e 0x17542ec85870b12 0x9f438cc59b1966 0x47c0778267033e) (w 0x1d946624cdd8b3e 0xf12662c5e90f4e 0x17fc1be835186a2 0x295c66188910cc2))))) (q (q (q (q (w 0x2fac2eb84fd0e1a 0x17fc1a88b3497d7 0xb4c5c785db0cc2 0x1174386820b105e) (w 0x33145f9819f17d6 0x67a1a8c59f04ce 0x1cc036835104fa 0x3cc07b80ef11f2)) (q (w 0x67e66e811f01f2 0xd461678c9b05a5 0x1a740cf4beb971e 0x46407b86f91192) (w 0x23c0738148833f 0x102c1ca8a58811f 0x326e2bc821b0fe2 0x33163718cd70dd1))) (q (q (w 0x337624684d310c1 0x33b629082fd0955 0x17a4677c87b0da1 0x167c133871899e3) (w 0x3bc672827d19e2 0x1a74363859b0d7a 0x23242cf8267033e 0x1c6648586b68d3b)) (q (w 0x20fc35b48c98b56 0xb3a0cfc19f0d3a 0x2e3a34ec119176e 0x1fa42fa4207840e) (w 0x177415b852b098e 0x113465885710fc2 0xca400e45f58b36 0xa0414786348fd3)))) (q (q (q (w 0xb3c10382d4976f 0x32c60148498840f 0x146c40685871529 0x81c0d48c1c901b) (w 0x33962ff8beb97d6 0x11345f583b516d1 0x33ce10c823299e3 0xadc266858d16a9)) (q (w 0x190c3f083050a56 0x16362cd8409081a 0x1dea67ac0d50d21 0x1a2c5c84cf781aa) (w 0x1a2e2c285890b56 0x1a2a5c8c0090dad 0x2102345c5ab1466 0xf942044a33817a))) (q (q (w 0xfec1f7846899f3 0x1c0a63dcadf18f6 0xee42aa4cfb8012 0xb345c785db0cae) (w 0x1e40d3822f02e2 0x82c4208491198a 0x2f437686ef0dbe 0x331622e8457018e)) (q (w 0x12040a9898905a9 0x33f62ea8c9704fa 0x31b467fc27d0e71 0x161c1ff82e90e0a) (w 0x257c34c4cfd99fa 0x34060a9870d0dfe 0x12041d781590dfd 0x161c1ff82e91a02)))))) (q (q (q (q (q (w 0xb342ed85528903 0x9f427e870d0416 0x2f424085d50ba2 0x33f466b845f0886) (w 0x117c22180bd198a 0x1f360bb87cc8903 0x69a571c15315c5 0x5dc34a8cc58412)) (q (w 0x2b7c66d87050d32 0x117c24086d715c6 0x12060cf80c70886 0x1e434acbbf034d) (w 0x2b8e1058b828d33 0xdac00e802105c1 0x1a625dfc30105fa 0x1c3437f86998416))) (q (q (w 0x1c3a67eccd70012 0x1e3c680c0791166 0x28ce67e8a329a07 0x294c01082e507fd) (w 0x294e1b5801d002e 0x6441aa8c3f0b19 0x1e44f48c85034e 0x1bfc37b86fb02ee)) (q (w 0x67c06080c90e0a 0x321261fca5719b6 0xfac6424cfd8322 0x135c1fd81690b16) (w 0x100c0048c3f18f6 0x28cc5c8819f017a 0x67c06382670902 0x3240328ce48903)))) (q (q (q (w 0x120467d4a338182 0x295c6698bea8903 0x312a5c8c44d1552 0x21d45c84c3f8322) (w 0x1b64239870d0df6 0x2e4622684af0012 0x1ba2625c0090e1d 0xba427e85150e3a)) (q (w 0x33f263dc4010fee 0x7b42ea4cd382d2 0x1134669868b02ca 0x2f41338b9118f6) (w 0x596240819f018e 0x30406480f919c9 0xcf41758c5683db 0xc0c4194481867e))) (q (q (w 0x26ac1cb8a3a9723 0x1c3a51dc40d0c86 0x176c6544c5788be 0x5c416682bf0576) (w 0x82c51981a7045e 0x69c11782cc98f7 0x300c1058a33056e 0x1bfa519c71b0e6e)) (q (w 0x1c3438486fb18f6 0x6242c64c7b88be 0x1bfc10581ed10e2 0x2c4c52b80090e1a) (w 0x211c41c458d98f6 0x12bc022819514b2 0x28cc33c484787ca 0x2f41fd83f10ebe))))) (q (q (q (q (w 0x741c588469467 0xbcc17c83ef1466 0x1634199840107f6 0x30406480bd0b36) (w 0x1c3a2c6c267033e 0x251a423c20b10f2 0x17a467d4a3382ee 0x1d020b2c1650b1a)) (q (w 0xf9c50a8245057e 0x2fd22c6c3b11592 0x95c5548741856e 0x219420480ef0f6a) (w 0x2c4c1fd858f07ca 0x166c22680c9017a 0x1636226858c94b3 0x67c0b2826714b1))) (q (q (w 0x29662fb8bf082cb 0x26125f8c64505e1 0x194674498581de 0x474206864300f2) (w 0x31ee07c8c9497eb 0x1be253cc0f914f1 0x1f820b2c1650012 0x28ec321840903d2)) (q (w 0x1754669868a9477 0x325641f87028d17 0xfec3f987470801 0x179c45088408e8f) (w 0x25864b0840a9953 0x339605e8ca91929 0x1e9c3b281ed033d 0x2f465487ab19ca)))) (q (q (q (w 0x5946578165033e 0x33a61f283fa99cb 0x33f622680bd0812 0x341607b88770dfd) (w 0x295c050858d08e5 0x1e3406480c1089a 0x33f408a8d050eea 0x2f43a386ee9a0b)) (q (w 0x65457481ed018e 0x341426c85f502d2 0x7b62268a5719fa 0xfc41f7836b05c5) (w 0xc7419282f905e6 0x13641a6834f07f6 0x25ac0b482e4863b 0xd0c2c583f10992))) (q (q (w 0xc741fd84010072 0x67a18ec59309b2 0x32bc672816503da 0x32bc65441ed82ca) (w 0x82c1478c868687 0x21dc3a64747840e 0xb92643c0bd0686 0x162c1f8834117d2)) (q (w 0x10041fd831d05f2 0x321c3a484d90b26 0x1d5a1a0c0bd0e2a 0x5940cf8341195e) (w 0xaec1aa416583da 0xd0616a82cf03db 0x23c29380931721 0x2bc442045278292)))))))))) (q (q (q (q (q (w 0x321e0c48b549723 0x10224b1c30512c5 0x339622b8ca987ce 0xf9c51d8c93080d) (w 0x332649c00708ae 0x9463a40cd800e 0x2ac07e80cd005a 0x1b34257890d107e)) (q (w 0x31d635e845f137a 0x155c2aa85090f7d 0x142632d8bfd0772 0x1efe2fc80fd1355) (w 0x5943688c75033d 0x33401682309357 0x16ac05580fd1016 0xb04485883f11ae))) (q (q (w 0x17a422f86bd121a 0x67c36386b71356 0x26ac35b480b82ca 0x1d0412e48d782ca) (w 0x251c0c483b70c56 0xb40128a51067e 0x102407780ab019a 0xf941748865183e)) (q (w 0x2f41fd84010b1e 0x276c524462b889a 0x1efc3a0caa908e6 0x1adc31580cb0186) (w 0x11343668007095e 0x9144ca462b8b36 0x2aec5548b010bc6 0x67c31586b70582)))) (q (q (q (w 0x59435e86cd000e 0x202c46b8549089a 0x18ae105889a833f 0x18623dfccd30be9) (w 0x323c166480b8872 0x1bbc10589ec91af 0x26ae41f86fc932b 0x8cc63c8573186d)) (q (w 0x1f1c33c804513db 0x1c4ca828b0c56 0x38406980bd0226 0x335c336499581ba) (w 0x972524c67302ee 0x67a480c1951202 0xeac23e4995932a 0xc040158a530146))) (q (q (w 0xfbc20082ff007a 0x1ddc3e840a387f6 0x1a5c61680a30046 0xccc36d86ef12be) (w 0x100417483fb07e2 0x13f424e89c48147 0x235a17fc5d70a4e 0x5a434982ff04fa)) (q (w 0xb94105895f17e6 0x162c2c383330cd2 0x11f217fc2e907e2 0x13341d78bbf0752) (w 0x25ac02c833f09d2 0x41c0ca812700c6 0x100417483330b36 0xf601e81408a4f))))) (q (q (q (q (w 0x2fb406680ab1355 0x30c429382ff0416 0xf942cd8113000e 0x54401e82e90b16) (w 0xfec1f883ef0146 0x149c33c41418802 0x28c0a8803d0282 0xfbc1f8858b0802)) (q (w 0x243437e40a387f6 0x3bc12889608283 0xbfe2cd812f024e 0x1f460aa89891135) (w 0xc0401c84e905fd 0x10043e885270282 0x162c1f883ef07ca 0x28e1fd80a30666))) (q (q (w 0x1c0a17fc0ef1929 0x235e105852790f2 0x67c05189618f56 0xeb461340a3932a) (w 0xbcc0ca84cd00c2 0x1b8c011807f064a 0x29245e34bfd8b36 0x13342a182a29493)) (q (w 0x12745df85d7032a 0x2cf44b5805909d2 0x29240a8859b0036 0x2ff40a8812700c6) (w 0xfc42c585870802 0x1b8a151c3fb07de 0xa8c5bc8039106a 0x20fc37f42a38802)))) (q (q (w 0x3bc08389ab16f2 0x26ae59e875e92d7 0x1cf4377878d02a2 0xfec1f8896b0546) (w 0xa8e4ca819f0146 0x163c2cd89010281 0x49a0a0c28b07e2 0x1c323e8c0390fa2)) (q (w 0x1f440a04901921a 0xfc4200819f12d6 0xeb4030414187f6 0x26540a082a280c3) (w 0x2e443c141418146 0x265405181410be2 0xca403084cc8147 0xc3))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(3,548888),(4,5838725145),(5,53332153081935),(7,53332622827593),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(21,1013429776952729733),(25,6936696433977102352517),(29,8707894651363544957069),(30,65893725906824593560191109),(38,14428610568),(41,39035078770695),(45,136901949825159),(48,609136323133350497794323972231),(53,29138735996933),(58,40133852299281),(65,936859236700397701),(70,2271899778577775274351287710793772),(71,846764701413154949),(76,108313439338637),(77,4422080338314117699579800034803847),(79,122060219293716),(80,53331481927688),(81,626472622134696111964785664053),(83,7674638256168252833801),(86,901179),(102,1033125766064871882756),(109,139100368904345),(114,1071984270167023791),(127,15089571773478917521414),(152,65894390187793823386845316),(154,8080475631340185878675),(155,102265387180181),(158,10134036505),(159,15053047628335000698926),(166,8389361709),(172,43985364615193),(173,56631426015279),(174,945837292387057700),(175,262474119626695511910847709250),(176,1677885457),(177,218259904036963),(178,9335092931777203462169),(190,10773348927599370608644),(193,98967590576260),(194,125355869642884),(195,125356406513796),(199,1324114368627269638),(203,126455515504774),(207,1139537711398584407),(213,1040449724912705683),(216,1024059),(217,108307264643097),(223,102266259734690),(224,10773348927599706152964),(230,8707908163813707776177),(233,34088417624109),(236,626473226597592412882832957588),(243,8388993063),(245,9445818463007429484711),(246,222108462866481),(248,1108003719927611545),(250,17181909173),(258,4026900497),(259,222108932980796),(270,491579),(272,1026920227353051161),(273,130298906689572),(277,4501446951832683716645),(278,3726683693039764267029),(290,6510305342),(297,104465954029718),(301,1107989974287294614),(309,8188076111),(310,32038858743756181790359570),(311,860291444757594268),(315,1108009767241474203),(316,15369216133),(330,29140078272532),(334,4169441598300731383839),(335,54710461162168716744695956),(343,1135011022027194523),(344,138551150149788),(345,1135012122142802076),(346,140754200363189),(348,32988906012717),(357,4161241105),(363,80273342496835),(365,2150190460839210870385627984396327),(366,5839020057),(367,136904097587350),(368,887298196832829572),(369,896305396087570564),(370,950348591616016516),(371,124804368744580),(375,1459208065542299652),(376,1459221259950268420),(381,8560320698774204096645),(383,123155436535895),(385,1026932878649892996),(388,463914747386470468),(394,950360688592978068),(395,12027736546106405347334),(396,12027736550504854511622),(398,1121523314768552084),(406,963883583378350214),(407,1035941177416278150),(408,1035945575865442438),(416,27112849468),(417,1139547610426384532),(424,1819516378978697269),(425,12396716470724299653136),(426,222108462825521),(428,76468284769825180797313044),(430,15053020595190753755202),(432,923326993851793540),(434,932334193106534532),(436,986377388634980484),(437,119860593524899),(440,418877101442646084),(442,9150584977888807780472),(446,62128246104143),(451,1135026966690889852),(457,108312969494662),(460,4058707082415199346758),(462,7933005284632488460420),(463,62128246087753),(465,140752589545632),(473,136904499962006),(480,508963387641036817),(501,1085495069049110703),(507,712771),(519,1121523314164293729),(521,122060220711062),(524,115462211010693),(530,110513268105363),(534,14698111124),(548,62129319985199),(553,53331683303455),(556,50033617788953),(576,144296506903556983148246651605430898327556),(577,9445818456958974943392),(579,118211594494087),(581,9187550532977523703905),(583,15436906723),(585,4169419068205819101192),(598,9335137994714801275044),(607,1121528813736091801),(611,1071984270166769830),(613,1482899),(629,47830433693703),(632,7181320242),(634,262472608248006012197681971231),(635,67627347927078),(636,1819512527802310685),(637,828744802392399966),(644,980482667179540401473033093178),(647,13429734148748914294828),(648,110016824881921324759818284),(649,13429788191944442740780),(658,8449626711987856973988),(659,15033172016),(660,1135039063399170220),(664,508963388110798895),(669,13503521126143398363182),(674,131957436039342),(675,131407076245678),(679,37480722203630075017445425),(691,5192893616968946864281896246386884),(692,139104060399804),(705,1153058406154018969),(710,152464114619133739371507567958199694934020),(721,9335174032860353470648),(728,68726724976693),(730,6308732987),(734,138555311210682),(736,4161232925),(758,262471701406026817888745537580),(761,1751936540138848260),(762,1044962118283829335),(763,1769950938648330244),(764,1787965337157812228),(765,1677901841),(766,1751958533056086060),(767,1823994134176776196),(768,831924723608170158330560585737),(769,1842008532686258180),(770,7748447747163028619411),(771,139100368961693),(772,47830836387860),(773,3252501),(774,56631627014151),(775,1548319),(776,7181475876),(777,1106912743459221716996),(778,3252503),(779,55528558632965),(780,262470492037476332793191841836),(781,14093066262),(782,9335115446478148223133),(785,3350821),(787,3252519),(789,7583735837),(790,4169441598300731383828),(791,1787960941393371154),(792,1783483730447679532),(793,19949416080169151068422148),(794,1819512527466643500),(795,1842030525603495980),(796,14352044320389790793794),(797,14499618272979467206722),(798,12876304794493026664514),(799,1720389),(800,2056388),(801,60479448473622),(803,454903699236519941),(804,3252549),(805,3318085),(807,125908511432852),(809,3318087),(811,14942340130748496445506),(812,9224493560170953719986),(813,14610298737421724516418),(814,14942159951025380933638),(815,56631627382837),(816,3318097),(817,2271892347914856037619194541916176),(819,3318109),(820,80273342496875),(821,14905473675745324285998),(822,1026900988382969956),(824,2515281262251981717995589676318748),(825,900800198816596040),(826,14430027911),(827,1134987379439861884),(828,1080944183911415920),(829,963850593599782998),(831,1035908187637710950),(834,127008492937417),(836,684627416702812184),(837,633901773564576404450208104535),(839,1008886589873487968),(840,810728206269186100),(841,657604719426961424),(842,29140279533576),(844,508946893624254485),(845,490936345016475718),(846,9076599816262263185428),(848,1153060609002791112),(854,1013431975439237265),(860,9187514494832574906515),(863,815240603264663684),(864,14942340134597927993410),(871,123315045795675641727402050),(876,6510313559),(880,8486470663287348805785),(890,68726859505751),(894,80273342496798),(901,1012666085185398941849200246788),(905,307042076661112988414421516332),(907,68725986951197),(908,83571071705112),(910,59380406452277),(911,609136625549358436973267959942),(913,70428452356703584194543766),(915,1121521665970708615),(917,905324692319387796),(919,8560320698774741164228),(921,136905372786872),(922,1153060599606190100),(924,55529901097013),(925,1139547611097505972),(928,119687567288492760521785373),(931,222108932980765),(938,123314344702291855880503355),(943,110511791440006),(945,138548934582325),(947,2251609936497483573855380341899308),(949,262463237818372264577114210310),(951,139104932864153),(952,441403896880578610),(953,1117012568181407864),(955,887298197302730884),(957,1116972980930379896),(959,1116976830361927800),(965,68725785616455),(973,68725315878991),(980,7583555601),(986,15089828501747556081668),(991,633901773564580931689335496791),(996,68727664844845),(998,59380406386741),(1004,463922444504809545),(1005,463924093772251215),(1006,139105000063037),(1007,8389378110),(1008,6308913214),(1009,108313439240333),(1010,436896997308620825),(1011,463922444504735766),(1012,1040451374381850759),(1013,508967237945180222),(1014,1044962122311188646),(1015,40133852315665),(1016,51682885394454),(1017,1286291),(1018,2056340),(1019,140754468831380),(1020,136904768807093),(1021,8389361724),(1022,115462211281029),(1023,60480052568134),(1024,14094344345),(1025,13540387581146570522690),(1026,8596867351469420511256),(1027,1040449725517078678),(1028,103913848479780),(1029,17614238568165740544017971682778382365),(1030,1139543211977056457),(1031,1153058409979388088),(1032,84122639171612),(1033,13758963860),(1034,1153054010859135136),(1035,16712007864),(1036,1116976830227611700),(1037,1153060609002873020),(1038,1108003719121903763),(1039,17181909176),(1040,896315842521899142),(1041,1761428),(1042,9445872508401713111244),(1043,140754468380829),(1044,1564720),(1045,8191322725117680476198),(1046,6510272592),(1047,925803),(1048,725163659088871452),(1049,16845930644),(1050,8301741982433502462088),(1051,123314603042287727034376258),(1052,116010826121366),(1053,1139532766213980314),(1054,62129319952415),(1055,5838725142),(1056,1153060608935755924),(1057,8389378079),(1058,563017031214342189),(1059,16643981425),(1060,55529364168724),(1061,55528894210068),(1062,491537),(1063,13154689157),(1064,9334881263145949913236),(1065,109953176248329),(1066,925758),(1067,9664077854),(1068,14899929241),(1069,136901613223960),(1070,2271904730338006202848682145497134),(1071,55529364168754),(1072,1044961022799585444),(1073,8389001245),(1074,53332153090118),(1075,9076816018191838306482),(1076,565269),(1077,1121531562716209305),(1078,563000534983155732),(1079,136905708339381),(1080,40135395950617),(1081,491551),(1082,62128917299273),(1083,62128917241929),(1084,393247),(1085,10201473048),(1086,10201063448),(1087,262474420603587145679784525828),(1088,76171182117838041390874820),(1089,1139514621721690274),(1090,55528894365734),(1091,1044961022799282309),(1092,109406776270916),(1093,103907406004260),(1094,62128917127235),(1095,136901345706132),(1096,7584186448),(1097,9335097462319832735945),(1098,828761849185075261),(1099,55531914428469),(1100,6510215199),(1101,3557163037),(1102,9335160511064878760114),(1103,62128917282889),(1104,140754200355045),(1105,1008859098927800343),(1106,8389533749),(1107,7583612936),(1108,1080973865758433289),(1109,508960089106333721),(1110,43985364631577),(1111,896278454763855897),(1112,68727664943149),(1113,47830836387848),(1114,47833655009305),(1115,810695766581870617),(1116,10133643272),(1117,40136872591385),(1118,4501510013224797978668),(1119,563017029805252677),(1120,8892402629997260054577),(1121,103366442524836),(1122,69823804956923239918264470),(1123,67627213692996),(1124,137998910545944),(1125,136901815607429),(1126,828761849185280148),(1127,6936696433977102311557),(1128,136901815607460),(1129,136901949825174),(1130,9445872504003733766317),(1131,15033311328),(1132,9999425558),(1133,1080925489059143705),(1134,29138735923205),(1135,40133852299269),(1136,4026925087),(1137,14362091615),(1138,1080973869248602137),(1139,4899151894),(1140,55528894283784),(1141,1080973869248094230),(1142,1107989974287040563),(1143,29139004497928),(1144,15369142405),(1145,1134975281657356313),(1146,1135017065582354457),(1147,8560226109437798293637),(1148,4899151892),(1149,925756),(1150,9999818777),(1151,14093459481),(1152,131948911960093),(1153,454903698095915033),(1154,137455464104083),(1155,900818887359496217),(1156,14430011540),(1157,8187994143),(1158,3557023773),(1159,2048766033420227578026672261546020),(1160,463918595274170393),(1161,495452589698629654),(1162,67077793439838),(1163,1564845),(1164,127558718603397),(1165,117657945956485),(1166,14942159953224739758086),(1167,14430027923),(1168,135254360244374),(1169,8187682863),(1170,15369650381),(1171,56627264954375),(1172,60480052568102),(1173,140754468438164),(1174,1121531562515046584),(1175,6308634671),(1176,1107994922089595015),(1177,74960337620640570996211832),(1178,131957435981998),(1179,33551491928950896100589612),(1180,1153060606586691772),(1181,1153045213155164305),(1182,136904701452472),(1183,1153045214363574432),(1184,47833453633555),(1185,463918595274121235),(1186,495452590638293065),(1187,1324114367955927046),(1188,828761849185206425),(1189,8389509214),(1190,76473265985268412507922581),(1191,563017031214735420),(1192,62126568210477),(1193,12818817118),(1194,1026940575633997924),(1195,1107986675348594711),(1196,828750302635278469),(1197,136904701681848),(1198,846777897163571353),(1199,62127306473489),(1200,16107962464),(1201,116011832107030),(1202,1153060609002479789),(1203,9445872513900143747260),(1204,68725315715103),(1206,115461875736729),(1207,68727060881502),(1208,118210654806169),(1209,8389492828),(1210,8892371100950437871782),(1211,1040432680938946695),(1212,423386199231766547),(1213,8449437547608159715461),(1214,1108016912322150575),(1215,1107986675551035542),(1216,1040435979876737174),(1217,7583809596),(1218,101159297933335),(1219,62129655570480),(1220,16107307057),(1221,1107986675349635135),(1222,56631627399206),(1223,463926292795432998),(1224,8389320735),(1225,1107986675550830740),(1227,8892371098750474584199),(1228,8892375604550803497161),(1229,9076870068535266418886),(1230,9445872513899606876357),(1231,8389509182),(1232,1135017067729715261),(1233,9445872506202756776100),(1234,8412665660499171639437),(1235,140754200363223),(1236,136904768676024),(1237,7416320788742072877204),(1238,1080990366486618164),(1239,98966516506685),(1240,1153054010859307215),(1241,945865335302799494),(1242,810732055700734004),(1243,14094073925),(1244,68727060865077),(1245,16040017982),(1246,6308716575),(1247,508960089106317320),(1248,62128917282893),(1249,1080994217999302821),(1250,609136625549358410579149946928),(1251,1010193228270035548701096288322),(1252,1026932878649893029),(1253,1130538760830238870),(1254,15944596389893),(1255,53332488708127),(1256,2292162378722577750530310229311524),(1257,1139540460714180702),(1258,25994340227052891329839108),(1259,115461875736723),(1260,463924093772177430),(1261,6510305309),(1262,88859811152212249725476870),(1263,14094344349),(1264,14966071376),(1265,9445872475962495828130),(1266,307041168527758110209454997532),(1267,19949194611137382822494212),(1268,770107),(1269,119989097659022580941733892),(1270,32038969460250519437213702),(1271,14429888669),(1272,9261373528722122129470),(1273,14362222678),(1274,16643981375),(1275,14094344325),(1276,563017031214809165),(1277,62129320009798),(1278,68725651243067),(1279,17044108017671),(1280,1121521664158769324),(1281,1466516),(1282,138553766846531),(1283,16912310332),(1284,9999425544),(1285,1720341),(1286,68916520251368112685056157),(1287,8389484636),(1288,103366241058964),(1289,11073355784),(1290,7382720599),(1291,307042983687519092713074475052),(1292,60478978252825),(1293,307042983687519092713074475057),(1294,59380406067205),(1295,2271892346101135253292025345753104),(1296,138546787393631),(1297,59380406452269),(1298,13429788193594314162225),(1299,2804229396311583113222),(1300,118210654806173),(1301,598083),(1302,19949194611138482535448580),(1303,6510313503),(1304,1135025313731870844),(1305,10847144938032102178822),(1306,118207567093831),(1307,8389361723),(1308,68725987065885),(1309,277329399876705093782939549700),(1310,8389091359),(1311,59380540940324),(1312,56631426293839),(1313,1459210814321369092),(1314,59380540940356),(1315,40134724845593),(1317,55531578957860),(1318,168797668150216573936684183442075429158916),(1319,9445872479811256221844),(1320,2550308869),(1321,8412697195593711812756),(1322,37480832969660160073408558),(1323,876638),(1324,30830043532530256342728708),(1325,14610298741271156064322),(1326,1761476),(1327,1761301),(1328,53332622778385),(1329,99515802632220),(1330,136901345706117),(1331,1548401),(1332,62129655570533),(1333,8389115933),(1334,925727),(1335,118210990350469),(1336,8389001261),(1337,8560226109437932347527),(1338,8523395679379461947524),(1339,7564011834922329342097),(1340,47833654960135),(1341,262472003526792244406432153644),(1342,9298280544712867446968),(1343,16107880534),(1344,1067478469435760772),(1345,12027664488512367419431),(1346,56631426162767),(1347,132506252353603),(1348,1106912743459423043588),(1349,68727664902197),(1350,110514140446885),(1351,1139547610023649464),(1352,563012083211083824),(1353,15235317908),(1354,1139548160853377249),(1355,9076635854962806866070),(1356,139104932864184),(1357,1153060609606951141),(1358,6789217058628868055173),(1359,40878426356972696075192227474720342164),(1360,9076626844463339307143),(1361,63778253305456582278062212),(1362,1035950523265114246),(1363,74357424376962982666748038),(1364,6510329933),(1365,128106326491301),(1366,828750302635262087),(1367,9335097462319832703156),(1368,8412544059460740612228),(1369,1139548160047677613),(1370,8892375604550803300525),(1371,68727060865116),(1372,1139547611097530583),(1373,53332153073695),(1374,1085497268072390820),(1375,9335174032860353700024),(1376,1121526065091354820),(1377,110512462667924),(1378,1121523316177813639),(1379,9187519006122944766025),(1380,17614177713508382658974751463701684228),(1381,307042983687519092713074475045),(1382,131956831281231),(1383,1026938368556441637),(1384,15369650377),(1385,9298059812248247607377),(1386,1008926177124515936),(1387,262470492037476332790507159556),(1388,68725987041367),(1389,9224480049372071608498),(1390,1720453),(1391,1153054010859307209),(1392,13490167941),(1393,62129185398792),(1394,8389156914),(1395,9076883578784056991945),(1396,6510272579),(1397,1040449725517054102),(1398,6778544181),(1399,8560320690527531335812),(1400,15369576596),(1401,125908175888532),(1402,1108003719927685270),(1403,14899929235),(1404,9187325324955051303060),(1405,74357203052067294224728214),(1406,1139547610426384585),(1407,55528894382100),(1408,507921),(1409,1121531563320549560),(1410,140754200436967),(1411,135254830145734),(1412,609133602644441524198700105860),(1413,136904097587335),(1414,1121531563320606945),(1415,1121528813937500375),(1416,9335137996365948010660),(1417,6308945987),(1418,140752589553759),(1419,9445872513349582479508),(1420,9335137999112780685444),(1421,13154820249),(1422,14430085321),(1423,14094147737),(1424,14429692057),(1425,140754468626620),(1426,125907571744921),(1427,127008023060630),(1428,125907571515539),(1429,140754468831428),(1430,140754468610253),(1431,8389533725),(1432,1135039063399170237),(1433,7584145475),(1434,7584202832),(1435,15033098307),(1436,140754468831411),(1437,13422321689),(1439,14429888665),(1440,15369691337),(1441,1108007568822427798),(1442,1107985025880760470),(1443,7416419867933875028103),(1444,1139543212245655740),(1445,968378385436033174),(1446,887310291930628229),(1447,123160269275341),(1448,16712007833),(1449,8389115957),(1450,1040435979876712614),(1451,77380587588826834210087126),(1452,8707908163813707776172),(1453,72846488539946321196851380),(1454,262472305979671133941301526556),(1455,136901345706141),(1456,981897982155882520),(1457,99516138307731),(1458,1013429776953188487),(1459,563000534513369133),(1460,4516045199375589387113056489969447148821430278),(1461,1121531563320352952),(1462,549710364806472495737670254724),(1463,47834259382345),(1464,103915929854108),(1465,119687567288493311217205314),(1466,110621214004751793209720892),(1467,125906229338245),(1468,13490135173),(1469,114362699792517),(1470,115461875736709),(1471,68727060881470),(1472,47834258989081),(1473,55528894365704),(1474,1324114368560160774),(1475,609138438938087842422879207559),(1476,828750302635253896),(1477,2535603288958688493228051057180703),(1478,309519165997544756919495245870),(1479,222108462866476),(1481,9261310487124506099878),(1482,1062975421308764293),(1483,1080924390957080656),(1484,10773348927598967717892),(1485,33538326241288),(1486,7342691439533838475398),(1487,4095641110655241986096),(1488,495452590637981733),(1489,99517749035161),(1490,12148048025),(1491,125356473524356),(1492,1761413),(1493,999917327125627030),(1494,55531914371117),(1495,1040433780048060578),(1496,463922444504735806),(1497,8892371098750475092164),(1498,29140279427077),(1499,1819512527667970077),(1500,40135395934233),(1501,76169742915970285777748092),(1502,1035941177416278183),(1503,125908712800453),(1504,17181909224),(1505,17181909145),(1506,8389492796),(1508,508963389520404553),(1509,1026936177453236356),(1510,55531914469381),(1511,828750302903738518),(1512,1062975421309026341),(1513,98967590576277),(1514,563003286044237904),(1515,109406776270856),(1516,68723436593188),(1517,67077122302031),(1518,56630956449865),(1519,277331515939669825596911108140),(1520,212945635988693620552458354692),(1521,6778363912),(1522,56631627538439),(1523,32040297616812779986280454),(1524,9076843046387410583687),(1525,222108932980789),(1526,3221397509),(1527,1135008823070654488),(1528,1747451636101980164),(1529,3557138452),(1530,30831076779885814303834116),(1531,59926403907592),(1532,62128715710511),(1533,9335137992515777699993),(1535,1819512527131140145),(1536,47834259030023),(1537,135252682408099),(1538,15089733919010300411908),(1539,47833655312391),(1540,9482765963555997745204),(1541,9297848146915528573052),(1542,1085497268072390852),(1543,9334899240156701376593),(1544,981897982156111924),(1545,846776247694598292),(1546,103366240968852),(1547,1035947774888738918),(1548,360328107061862407),(1549,123314344715804304164298818),(1550,1819512527668027438),(1552,101167217795220),(1553,725163654659670032),(1554,8389115963),(1556,8707894651363545030829),(1557,71637415024765417651994760),(1559,67077793103919),(1561,490925348289396781),(1562,1819522976518586421),(1563,8187772975),(1564,7584186415),(1565,8301863581822666064020),(1566,1116958684795887703),(1567,77380587548294983426785437),(1568,1139548161390158012),(1569,75868987556423631027691686),(1570,1153054010858799249),(1571,1139543211976687761),(1572,1139548160853319905),(1573,136347495620633),(1574,1004359347591594057),(1575,77380587633869427754934486),(1576,62129655373872),(1577,1080925489058750487),(1578,70126184003803232857030790),(1579,136347495686231),(1580,74356280539201229489848452),(1581,508963388580765718),(1582,262463237929012188374643032068),(1583,1153054010859167904),(1584,9076626844464211763347),(1585,262474421489161483201370275844),(1586,626473226892744838157574832248),(1587,270245116042616837),(1588,9261387048868261929054),(1589,130298906443829),(1590,9445872479805886726197),(1591,6788910782514165637202),(1592,1121528814003601508),(1593,59380406698037),(1595,29139474219027),(1597,5838675975),(1598,1107986674543738931),(1599,103915929772164),(1600,1116958684124225559),(1601,62129319993438),(1602,9445872508947844579485),(1603,1040435979876712487),(1604,262463237560095324048210427913),(1605,1153058409911549976),(1606,1153060609606852813),(1608,20605326119331164229889256190315462700),(1609,2271882442883273763539077835169796),(1611,9445872513900076630225),(1612,140754467905597),(1613,252566064807364059697420222468),(1614,40135395950599),(1615,18777495598732707600222072009180463110),(1616,62129319895071),(1617,138001461330070),(1618,8560226109437932413063),(1619,508967235126427693),(1620,51683154124822),(1621,29140413743109),(1622,5903647236803349586053),(1623,139104932995303),(1624,454917440850173957),(1625,140754468757692),(1626,47830433693715),(1627,307042983687456032970898808878),(1628,1116958684124225556),(1629,36876370028341394405965832),(1630,1117002666803929108),(1631,626472924587516459102948294728),(1632,34156065505706355632316436),(1633,1819516378978689077),(1634,2416058376),(1635,423386199231766535),(1636,4516045199375589387113056489969447148821430297),(1637,222108462841900),(1638,12080111668),(1639,12080521268),(1640,16107601972),(1642,1324114368627269641),(1644,1080973869248094228),(1645,9335137995816192188596),(1646,127008962584740),(1647,1139547611433074913),(1648,76473634969701022371283040),(1649,1080925489058750484),(1650,6107619350),(1651,53332622893135),(1652,1212499),(1653,12684820504),(1654,1139536614974398628),(1655,16107372568),(1656,1260136400390179255677652577165048812021391366),(1657,32989308690452),(1658,6641535013599545688116),(1659,9150292207624044707960),(1660,116004785676310),(1661,123151745474585),(1663,103910627377205),(1664,1116958684124618777),(1665,1117002666804437017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696055,get4 s2696055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd2051c0a319a1 0x294c4aa8141817a 0x12141d186a107b2 0x242a151c5e9102a) (w 0x175441883ad8b56 0xb523e8c27d0516 0x5543e8887310ae 0x17a40cf8cdb0546)) (q (w 0xb841fc42a38146 0x841b587d185ca 0xf6442bc01d002e 0x205424283a30d42) (w 0x13f43e6496b8bd2 0x1f3654d85d10f46 0x1cd439c80bd136d 0x2dbc6008ad6932b))) (q (q (w 0x86c01782eb1926 0x217c39c82370af2 0x1e8a4dbc00702ee 0x292627e851518e6) (w 0xe1403d81b7012d 0x49c1f7868f0272 0xcc0a481470802 0x1b9c06e8b1f0fe6)) (q (w 0x8da019c27d0516 0x25e0bb873910d2 0x161c50541398f46 0x2d6c0b785d7046e) (w 0x4e428a84cf157a 0xce0cf82ff0066 0xe5c09cc637027d 0x178c3f08407125e)))) (q (q (q (w 0x20c4160845f10f2 0x4fe145827f0512 0x4fc17fc8730e05 0x15240cf84af0066) (w 0xce05182a30f4e 0x1a7c09fc20910f1 0x67c4b586f902aa 0xce05180330e9a)) (q (w 0x313c59685871795 0x38409284d1090a 0x2a6466f85e715fa 0x28e65785930686) (w 0x4a4216803d0eed 0x3740a387f30802 0x1ca413e828b0dce 0xa8c47087028547))) (q (q (w 0x32bc3d582630416 0x1e9c14e88308547 0x2d4426887a31136 0x32bc3d5820b095e) (w 0xcc051874d0546 0x326a019c19f0806 0x242c60089b71512 0x15cc2bc8237005e)) (q (w 0xa8e42f81770e72 0x1f8611b821b144d 0x1c3a418c3ef07f1 0x133c5ad48698fca) (w 0x15d420348e18a2a 0xf942ba815c936f 0x14740e7856c82bb 0xb9407683fe9417))))) (q (q (q (q (w 0xdac0108017003a 0xfe2544c521177e 0x2b5e2e88add1502 0x2cf612a8189131d) (w 0x17525adc4e10b41 0x97465182171116 0x15f42c08ad69117 0x160e132858295af)) (q (w 0x1f364ca85870f99 0x13f41ff82e90e39 0x9f42ea85d90b0e 0x1cd405e87cd0e3b) (w 0x15dc1118a948f9b 0x5dc4ca885f0b0e 0x1c7639a80bd0e3a 0x26562558bd307fd))) (q (q (w 0x1c3c35882c10595 0x2522165c96b02aa 0x97c5d384010086 0xb2a5c8c0e3043e) (w 0xb2e071892b04fa 0x9220ccc199121d 0x163c28d872b1392 0x9261fd87f70802)) (q (w 0xc2c2068957131d 0x1b2c4a286c28e57 0x1fdc28d8a5292af 0x2b745e549c98d42) (w 0x64c19484cc94a7 0xf2c23d41938a86 0x2f1e05880ec8653 0x19025e9c58714a5)))) (q (q (q (w 0x2ff62ec85d51502 0x11ea60fc23f01d6 0x27241f283d1189a 0xeac0524c2787f6) (w 0x26423d81570072 0xf441d185611502 0x25944e487f70802 0x1e45048c268073)) (q (w 0x16846388bc30d92 0x2f4a04cc78515ae 0x337a1d5cc97165a 0x136c54d85618afa) (w 0x2c5e58b83fa9393 0x26762db899d1061 0x17642ea849d0c81 0x2efc5448b2a984f))) (q (q (w 0x2cae1b582e49513 0x9e42c38c8d003a 0x2efc54483f90fe6 0x175461385609513) (w 0xbac5d68a168ac3 0x5dc32f885f147e 0x2f408d4bad8912 0x278e4b289e2984f)) (q (w 0xbc1aa8c010bfd 0x8dc2bc82190436 0x5dc308885f0e72 0x30c601987a4985b) (w 0x15e41f385371759 0x332626c7d9128a 0x30145d640cd943a 0x153a5d6c45706ba)))))) (q (q (q (q (q (w 0x2aec43c82451482 0x313451f86ff0582 0x2ba4226848902ee 0xa2c616889a8a9f) (w 0x15242df854e9483 0x24bc52a80cc8a9f 0x21e439a80fd1552 0x1c1c004883f01f6)) (q (w 0x290422689e90b7e 0x295c27a40cd95d2 0x1a2c36b44f5889a 0x295664c890a8d17) (w 0x44c151827d0d16 0x8a42a480cd033e 0x2ba4520844d14ae 0xa8e5b788bc819b))) (q (q (w 0x3363e6854f0199 0x11344f484f50e09 0x3343d187690f0a 0x153e21c8474819b) (w 0x7ec169468b876e 0xb4c27c82d49483 0x13e64ed865706aa 0xf9c2d987d91179)) (q (w 0x27a427a86f896df 0x1b5a602c745089a 0x2aa423983b109f2 0x13d42268a2b104e) (w 0x28ac2268a5713d2 0x13e227ac0cd180a 0x2aa4602c4730016 0x209c22689e90dc6)))) (q (q (q (w 0x13d43ae87890e92 0x38c60944f5819a 0x2443986c704fa 0x1dc6624c13843e) (w 0x304e6098702985b 0x1c0a638c2bb0b81 0x304c3a64c7388be 0x33606684f518eb)) (q (w 0x31b227acbb705a9 0x33fa636caa9144e 0x30040558c6d144e 0x1cd405e815d0812) (w 0x20ca513c1771552 0x20ce39a85d1017a 0x238a600cb79174d 0x29544394c6d8806))) (q (q (w 0x11341998a2694ab 0x1efe26b87be944f 0x287c30c828f0409 0x1b45f142058016) (w 0x3236136863318f3 0x18cc0b98cb117c5 0x12242bd80af04da 0x1b5c41387bf0ea2)) (q (w 0x102448582bf00a2 0xf9c2d9824510ca 0x2aa400584f90ce2 0x2ba42df847308e2) (w 0x289c22689e914ae 0x1b7460086b489f3 0x13e627c80cc8c67 0x276c16a8209143d))))) (q (q (q (q (w 0x242c38247bf8516 0x1efc33885b3143f 0x11c42398aa90016 0x1ecc19985490b7e) (w 0x8123dfc44d0ed2 0x27a42398aa913b6 0x1ecc4f181dd089a 0x209c37487690e5a)) (q (w 0x1efc3a785490666 0x1972066c0cd09f2 0x13d2102c91d196a 0x3e45fa44f586aa) (w 0x140008be509f3 0x19764f484f5040a 0xaec2ed8ba1121d 0x1efe24482d5059e))) (q (q (w 0x28fc202819b1319 0x247427e8119023e 0x1efc13e8bb70bb2 0x197422b845d17ca) (w 0x1e8c3e68c748337 0xafc52040cd819a 0xebc0fc856c8f9b 0x1774295847305aa)) (q (w 0x2a6c2d58515089a 0xffa4c6c81b04fa 0x3324d1c9a30486 0x8440df498d931a) (w 0x16ac48587028423 0x263413e82fe944f 0x290451389669483 0x682066c0cd131a)))) (q (q (q (w 0x1c324b3c1a719aa 0x276c32b498d8416 0x27723a3caa90e8e 0x33c45b489e50c52) (w 0xf9c432840900a2 0x190632085d493bb 0x290648a857118dd 0x24542b8c5710fb1)) (q (w 0x2e860ca8b54922b 0xf1a5fac1930039 0x2c330865716de 0xb3c2398aa9171e) (w 0x113416a82010412 0x1f1c3ba827d0017 0x1c321e3ca67019a 0xf1c2ea85ab1216))) (q (q (w 0x261c4ee4b6f819a 0xed460787470ce2 0x21d42388aa908e6 0x82c2df88fb0f9a) (w 0x113452b89e915d2 0x1eaa1e3c3c716de 0x1d1e1e380cd14ce 0x30c065818d0c05)) (q (w 0x1c4c0b882950342 0x28542aa837306ba 0x2742061c52d130e 0x14b4244818b142a) (w 0x274651385d28197 0x82c27e89871861 0x3341e382290f56 0x289e3a385d913bb))))))) (q (q (q (q (q (q (w 0x13e25b7c0e31829 0x176c10280050002 0xb542a98987176e 0x2dbc36382d30f9a) (w 0x82c3d3876509fa 0x81667d86c6800b 0x289c3a6800513a1 0xf1c06687ab0e8e)) (q (w 0x17644ee874c800b 0xf1c00286e7104e 0xeec2a740058e8e 0x1f640358352819b) (w 0x307445e86610bfe 0x91415f85b30512 0x1ae1f3840901e6 0xd4e50689a50291))) (q (q (w 0x1ce21e3c63d0881 0x13e60bb885f0fc2 0x27322a7c06d0f69 0x1b446e463d80da) (w 0x14bc18887fe8e8f 0x1f861e384708a5f 0x295c4d2c9e91809 0x1c4e8caa9139b)) (q (w 0x15242f849dd8226 0x1f862df87e0941b 0x289e4ee8113000e 0x30063ec83351975) (w 0x30741648b9f16d1 0x11cc23882bf0016 0x36c31986e296d3 0x11cc6008b690df2)))) (q (q (q (w 0x16cc1228a151216 0xf9c203840900a2 0x27740898007144e 0x122445e46338a92) (w 0x12544eec1730ade 0x289e1bd8a4b06ee 0xdbc24a89dd0935 0x18cc513846f06e6)) (q (w 0x126e6738a570a92 0x17c2319c82f0f8d 0x11ac002859f0936 0x2c4c4e8449b98da) (w 0x1f844e8c40311c6 0x1c623f0ca571626 0x1f8423884230936 0x1c6660084068937))) (q (q (w 0x15ec2448cc90cd5 0x28543e68b69191a 0x3cc38c89e9048a 0x2c4c23884230936) (w 0x101c204805114ae 0x15243f0847307ce 0x126e2268aa919ce 0x17c2335c4590e19)) (q (w 0x11ac002859f0936 0xe343f2870c8937 0x1f862818a228e33 0x1ecc4d2c44d1349) (w 0x287a4eec49b0ed2 0x339c23883c70846 0x11343b487b30b7e 0x339a24dc49b13ba))))) (q (q (q (q (w 0x80445e49dd889a 0x23e42c687d917da 0x1024079847313ba 0x1ac005458d889a) (w 0xf9c20480f913ba 0x80416a406b889a 0x2aa424d428f851e 0x53c0ec449b889a)) (q (w 0x14ac2b541d981ba 0x123447081cd13a6 0x14ea0e6c515099e 0x100229dc5dd03d2) (w 0x17cc32248e181ba 0x44c00389cc8c8b 0x2ffc11849cd8d16 0x100c47189cc8463))) (q (q (w 0x274e21a8470939b 0x26963c48aa91349 0x27344d2844f0dfd 0x19e24d2c113000e) (w 0x21c03f86930786 0x101c26e8305068e 0x2b4459283e515de 0xbdc23983af16f2)) (q (w 0xa2c4f646939652 0x1d5c05e8045139b 0x2de459284010cf2 0x2ca417b8113000e) (w 0x113434949ed8f8e 0xb524d2c49b134a 0xcd445e82011736 0xf9c21184070fb2)))) (q (q (q (w 0x1c2df83b10ce2 0x295c55489a50226 0x68250fc47308e2 0xb2425984b10456) (w 0x1d240e6800b0f0e 0x91450a80db080e 0x277433883e70846 0x295c1d78a1f0dc6)) (q (w 0x16fc23884731552 0x269408980070936 0x11ac002859f0be2 0x2832005c40311c6) (w 0x2c23580050b3e 0x36e06e86d68017 0x1a4c22782f70802 0x2e24d89a50016))) (q (q (w 0x7362678195098d 0x2aa42df8ce7078d 0x1a22115ca571626 0x9e4365852b039a) (w 0x1ad43ec8a150fe6 0x16320e6c3e70d86 0x12c652b8b131552 0xaa44ef85870bad)) (q (w 0x12c4371806b0e92 0x14545898473039a 0x101c182842314ae 0x1ae238822b07ce) (w 0x90c08f82370d79 0x18c2eb80bd04fa 0xd240b785851526 0xbdc26e84ad094a)))))) (q (q (q (q (q (w 0xf9c203830500d6 0xebc23885150456 0x19ac338406b88e6 0x1ac3e386d10e32) (w 0x2744005849b0b7e 0x11cc2388b131552 0x11ac002859f141a 0x6542fa400b889a)) (q (w 0x10d421c8a4c80d7 0x11c421a8836839b 0x14b450a422b88e6 0xd2616285e28487) (w 0x1bfa211c5f10bb1 0x25143de4439921a 0x13bc5cb449b89de 0xa417844b189da))) (q (q (w 0x180a014c33d0672 0x17fa263c0c90182 0x5c172458d91ba 0x2a4c40485d68cd7) (w 0x319c08f46718b0a 0x1c6638e86c88d27 0x1c743c248098bd2 0x33e430d48dd8bd2)) (q (w 0x1af230dcadf0886 0xc2c45d48099012 0xbb422e8bac934b 0x1e9c3b28783189a) (w 0x5dc51f837917ca 0x14e42ef49d18cbe 0x19f42d585fd057e 0x9fc14485110bae)))) (q (q (q (w 0x274419984f904fa 0x2f945248a3f06f2 0x16fc24481770cbe 0x144600587a70a92) (w 0x15c6485845f0ae1 0x1f643f383e90c25 0xbc41048bb48bfb 0x196c33286490792)) (q (w 0xcec19e836f0c76 0x1e0c2b887028793 0x115c1e446138016 0x5bc338467d88ba) (w 0xbdc26e84ad094a 0x14443d185150c26 0x2a32256c00b0e9a 0x38c4a48b1b119a))) (q (q (w 0x7b2288c21f04be 0x47c16782d5123a 0x247465a85fe83db 0xb3c16a82bb06aa) (w 0x144400582048ce3 0x2c3d284ad0c26 0x4940908a96840b 0x1fdc5b8857d0b72)) (q (w 0x14545a48c491672 0x92425187f6895b 0x97c07189490802 0x1aa2124c21f0bd2) (w 0x14462f4869f0e3a 0x190428d80e10605 0xb5413e85d91256 0x5542f485110412))))) (q (q (q (q (w 0x25ac0a884ad12d6 0x2a141e444ad8bd2 0x19f43ec857507ce 0x1ecc1858079115a) (w 0x2c38e88dd0ed2 0x21fa1e4c5e90a92 0xf2448346138576 0xf2610284ad1012)) (q (w 0x17a43a8871d0f61 0x17a438e87048cfb 0xf2433e47d98df2 0x232462443c9840a) (w 0xba44d286fe8cfb 0x237661489949193 0x19f446e88c90e0d 0x16142c385ab1216))) (q (q (w 0xf2428a8b491892 0x1efa1e4c205095a 0x662256c00708ae 0x176c25682d30502) (w 0x14dc5e685fd08ae 0x2f944ab898f03ba 0x1ad44f185710912 0x1aec36186cb0d92)) (q (w 0x9242f48827000e 0x1d520ccc2050792 0xbb4542887f0c06 0x2f944c7849b17c6) (w 0x191224dc36f0912 0x18f408e82f101f2 0x22b41b7849b0dd2 0xc2c03c8943134a)))) (q (q (q (w 0x7740cd449b9456 0x1c843c486e313c6 0x126e24d875d0f0a 0x1ed42408c1b1175) (w 0x2ac22e8457080a 0x77447c865d023a 0x1bac4f180790c7a 0x1ef439887870f62)) (q (w 0x209c0cc849b0eda 0x66610283c90bd2 0x1bac03c8c0703d9 0x23243b687bd0f0e) (w 0x268c48582e90d6e 0x312413e85870b56 0x9240cc85151692 0x8142f483c9104e))) (q (q (w 0xbdc26e85668333 0x48412b43c98a2a 0x24ac2be8589024a 0xb4c13e82b70baa) (w 0x554288820905aa 0x3dc3ec41218bd2 0x205409088090c36 0x295435b41218bd2)) (q (w 0x1b5a240c5e9080b 0x2438387050336 0x12045898a570f9a 0xf2409088270492) (w 0x6641ee8adf0886 0x48620182050bd2 0x1c0a0cccc731229 0x120cdc0791166)))))))) (q (q (q (q (q (q (q (w 0x8162cf81210be2 0x1c32124c0e31081 0x74c50b43c98ae2 0x2b3422b85db1436) (w 0x25146268a3f05d6 0x1d5c3db81770cbe 0x15c45e4870483a7 0xbae2df800703a6)) (q (w 0x180c3268bc905e1 0x21c40d3818d0062 0x22b40e9836f0416 0x28ac4a18079134a) (w 0x4842df830b05d6 0x32c29680ac83a7 0x32e44281770a5e 0x1e343a487850416))) (q (q (w 0x74e09081d30eba 0x2e440e48bb90d91 0x2cd450a83730e26 0x14b45e4839f130e) (w 0x16fc51583c90416 0xb6a0e9c1d30242 0x12dc50a82db815a 0x29a4281850113f6)) (q (w 0x1e243c284890a5a 0x74e09081d30f1a 0xb52175c0e115dd 0xdcc0e5c7130396) (w 0x14b44c38a15166a 0x28ac1e4820b073e 0x72a1e4c4910b7e 0x261c59a837306fa)))) (q (q (q (w 0x72e296820b142a 0x12441e4875d0f1a 0x74e09085bf03a6 0xf2636580090e0d) (w 0x120610588790e0d 0x74c090849b8f82 0x12b648e8bb683a7 0xa2c51f837909f1)) (q (w 0x2a12288c1770cbe 0x30c2aa845d1906 0x18040d340c38a5a 0x1c4c31d81c90cca) (w 0x261c2aa837306fa 0x1bba1bec52d142a 0x197c28882e911c2 0x1b445f28b910eae))) (q (q (w 0xb6a288c3330f6e 0x24a450a85030a02 0x18cc296898713f6 0x26aa16dc20b0242) (w 0x3740a888e10eee 0x1cb410580c30dd2 0x2552061cb790f66 0x2d941798ca5063e)) (q (w 0x200435f840107de 0x2de4061874f01c6 0x144416d872d0d92 0x74c10285bf000e) (w 0x30e2cf812109c6 0x8161a780590689 0x48406180090e19 0x72a16dc2db0187))))) (q (q (q (q (w 0x16fc06182db0ed2 0x23844f686ee8187 0x175a16dc2f70da2 0x742908ced18fe) (w 0x1fc5b28347063e 0x20c45bc8b250d22 0xfc42c5858705ee 0x72c16d451195a2)) (q (w 0x72e24885bf000e 0x338c1058b3306f9 0x2bc405e81cb0c66 0x2c2df80c30922) (w 0x30e0e983330242 0x2d94652831f182d 0x10043af83ef05e6 0x1d420e5c73107f6))) (q (q (w 0x374375884b01c6 0x1ec41e481cb017a 0x4840e9859f09c6 0x72e00580c30f4a) (w 0x1444470889b0dd5 0x182438342db85ee 0x2f410582db0d96 0x1e943e081cb15e2)) (q (w 0x2c09081d30186 0x48665087028187 0x32d20e5c0eb0d11 0x2c5458941d38182) (w 0x1bc32342db950e 0x3e4189840c86fb 0x14461f489788793 0x1dd2297c1530d59)))) (q (q (q (w 0x6643d545679666 0x17f622f86b68333 0x6a40ff8c911871 0x17dc48e88de8c03) (w 0x1c1a30dc6250c52 0x183c383463b921a 0x30c00580328c8b 0x191e0058c130067)) (q (w 0x19762eb89c30495 0x19963af8bf51105 0x47233ecb910065 0x9f40f6c1ed01f2) (w 0x19f420246ad80f2 0x472202c6470bd2 0xadc12e80ef10a6 0x17a42ea827d059e))) (q (q (w 0x1afe00481910b36 0xc1417488bb0dfd 0x16142c384cd07fe 0x64420280090d7e) (w 0x30c2cd89e30a7e 0xcc32385e9043e 0x1b6c3568a108d7f 0x59c39b86bb0e42)) (q (w 0x17a4413867d0d7e 0x2d82356c0330c8e 0x32cc2db851b0326 0x278c67585d50bb2) (w 0x166c2f486bb0d12 0x2f413e869c8d7f 0x1a760c8821f0b36 0x146c26687e905c5)))))) (q (q (q (q (q (w 0x17542ec8cb30b6e 0x278c29f81910d3a 0x23e4390453f8b36 0x35c07586bf0a7e) (w 0x30c2f486ad017a 0x14fe323867d0066 0x1ab60b7820b1771 0xb5235fc8a91165)) (q (w 0x1afe13e86bf131a 0x1c4e48e88df0bfd 0x2403c81ed0dad 0x7b6154827d0c66) (w 0x9f40f688fb0f19 0x17a416d853e83db 0xe0c2eb42db8c8e 0x19f4677453f8cba))) (q (q (w 0x7b429f475585b6 0xfec20085870b1e 0x7b616d87550066 0x2f416dc8f90dfd) (w 0x7b63aa800903da 0x7b43aacb3b000d 0x1996332865c83db 0xfac573836b1105)) (q (w 0x16042c583ef149e 0x135c40683fb1586 0x298a3dfc5e912ca 0x1b44cb85ff09ea) (w 0x2f408f84eb00c6 0x144452b89e90f7e 0x2b7c22184050f9a 0x7b401980c30bd2)))) (q (q (q (w 0xbcc33244058c8e 0x161c2c7858b07de 0x13d61fd84010b02 0xbcc39e8a670cb9) (w 0x100427a85870b1e 0x2edc33844f587f6 0x1b407985ff0dae 0x3a43e6811f0232)) (q (w 0x18cc05e84eb0c12 0x30c2028cef09ea 0xfdc0f6867d0066 0x175c251824a83db) (w 0x25fc08382e487ef 0x173c4418591120a 0x2ddc2cd821f04be 0x7b4394848d16de))) (q (q (w 0x14019800b0186 0x10160cd86c6800b 0x160058783000a 0x2e17081931105) (w 0xfdc005825f1841 0xfc41f78301177e 0x10042c085870b1e 0x2e24680e31002)) (q (w 0x133c28a81eb1885 0x33ba0c9c48d1892 0x140c980330016 0x64c35f80c303da) (w 0xcc44180c303da 0x6045ca4193800a 0x17a435f8cee83d7 0x14019800b0326))))) (q (q (q (q (w 0x20fa0c9c0c303da 0x18942fb86b701f6 0xfde25781dd19aa 0x175c27e849f1389) (w 0x6241fb81bf0b72 0x69c0d0807100d2 0x1234368820b0b36 0x28ac0b78b490186)) (q (w 0xfde01981ed02fe 0x1e4459898d034d 0x2d24508816f07ee 0x14019800b0326) (w 0x2e1a0c9c0c303da 0x1a242cd819112fa 0x8ec11f88830d3a 0x35c06181ed091a))) (q (q (w 0x33ba11dc03301d6 0x2c0c9823b1692 0x140f680c30066 0x160c980bd11f2) (w 0x251c31081c105a9 0x92c30d871304fa 0x47405e80bf01f2 0x1e436d88f90c7a)) (q (w 0x59c38d86bb0c0e 0x1244257800502d6 0x7b4019800b0452 0x2437f40058186) (w 0x2c00286c30327 0x160f680c30066 0xb945b283250689 0x2b0c568883101ae)))) (q (q (q (w 0x148c01981810c8e 0xbdc2698167094a 0x7b4246800519ba 0x21cc38740058186) (w 0x2192019c28b0017 0xcc37880dd02ba 0x1f0c3ac81770616 0x143d6878f0f72)) (q (w 0x17945e140c396a2 0x30c27384e502bb 0x70668086d28187 0x1af20f6c44d1229) (w 0xba4419423b920e 0x5dc51f849909fa 0x1fda1fbc6c90912 0x23e451f80bd09fa))) (q (q (w 0xfdc00287b902ee 0x2ec415b888a8947 0x6240bb811d01de 0x100c4718079131e) (w 0x22d425185970e0a 0x18a451943f787ee 0x32451d80f90bfe 0x23e422680790182)) (q (w 0xfdc3b687b10d96 0x7b436843f78a92 0xadc077888a8947 0x11345d88189023a) (w 0x1edc2cb8177131e 0x22ac03c80050fa6 0xd6227ac30b0946 0x1ec436587c10d32))))))) (q (q (q (q (q (q (w 0x33821acc3f709ea 0x10121fbc4e51792 0x128a1acc0c306b2 0xfea202c6d30bca) (w 0x4740c480ef1072 0x1e447c898f017a 0x10142f287b904ce 0x2f8c5c744a3800a)) (q (w 0x3040648bb10bfe 0x1dd43e38cd9089a 0x1edc03c898f031a 0xc2c20284a31156) (w 0x10161ac80c3000a 0x17943e086990c59 0x1f0c3de87b10d96 0xd640618005080a))) (q (q (w 0x17942cb83f6880b 0x10143d287a30f5a 0x1bfa1acc00506b2 0x101660e83f790e6) (w 0x1e2406080c90bfe 0x321439a81dd0eba 0x128e39088ef0dc6 0x17fc64281dd0809)) (q (w 0x1e2406380c10dc6 0x332a0eec75d0e42 0x7ec10085ff183a 0x1b40ee8c8918ee) (w 0x5dc3ae87890946 0x7763618c7b0d86 0x30406485030c25 0x330451f82d3110a)))) (q (q (q (w 0x7740fdc78d0416 0x1e1c0bb875d0f12 0xd6406186c30f0a 0x7742f281fa83bb) (w 0x1e243ae86c302ee 0xd643c787870f0a 0xd720eec0c3000a 0x47c06287b513a6)) (q (w 0x30c0ee823a83f7 0x77638e87b88187 0x145e1823b8bd2 0xd662f487190bd2) (w 0x161c529835f08d1 0xeac5ab8c4f08f6 0x11a65e487d2880b 0x1014251c5e70f72))) (q (q (w 0x168227ac0050806 0xd6427a45cf95ae 0x140ee43598186 0x1c7404c41dd8bd2) (w 0x26606181dd0bd2 0x143dc8ae30fa5 0x139425185cf00f2 0x30c00283590132)) (q (w 0x337c38e84e48133 0x1ec40eec5e715ae 0x30c00280990f86 0x1e3c0ee87848133) (w 0x26606180050132 0x1d2454c88b710b5 0x1406180990eb2 0x1cac2c08b7c8133))))) (q (q (q (q (w 0x444a48393043e 0x2e9c10f825f0026 0x1eb43dc86d3089a 0x1caa061c0050132) (w 0x216c10f81dd8b2e 0x160c36386c9089a 0x30e04c82290186 0xec41db81fb0239)) (q (w 0x1bc403c8c3d08e6 0x143d687790f96 0x7ee0618099104e 0x26408e80ef0765) (w 0x30e0fd80c300f2 0x10c1ff85810e55 0x38c5d3825f1292 0x70410f80050f72))) (q (q (w 0x17940fdc7ad089a 0x30e00280c30132 0x7ee00281fb0131 0x38c435858107f5) (w 0x1cac1de87b686b3 0x87c2cb844d08e6 0x2f243d543b384c2 0x30c0fd83b30f46)) (q (w 0x3bc51d40c38132 0x47c05e80c51326 0x15242cb8261089a 0x209c37587a50eda) (w 0x1f0c2c186cb00f2 0x139415a41fb800a 0x143e1809903f6 0x87c44a41fb8186)))) (q (q (q (w 0x23e447d80bd04c2 0x13943e083590d96 0x30c3e181fb0bca 0x1e3a061c099000a) (w 0x30c04c800503ea 0x11341308a4083f7 0x1e0c0fd85e50f1a 0x14061878f0f0e)) (q (w 0xb2c36940c38132 0x340400280c30132 0x7020fdc0050f1e 0x143c781fb0492) (w 0xe466f41fb8132 0x160c60f8ad71082 0x26441381fb1532 0x11a43e140398186))) (q (q (w 0x179c2f4878f0f72 0xe600280c30072 0x1dcc0ca807b00c1 0x2a4c1f883ef05ca) (w 0x1dfc049830307fe 0x1ac40a7808f0292 0x21cc13e8abb077e 0x3742cd878f0e7e)) (q (w 0x14114819f0e1e 0x195c11882d48133 0x264378828b13b6 0x1de441683b1076e) (w 0x1e3c3dc81770f96 0x70204cc039000a 0x298435840c3829e 0xaa41a980c30383)))))) (q (q (q (q (q (w 0x1134002878f01d2 0x1f345db82ce8187 0xedc4ed8657171e 0xa3c0fdc82d0762) (w 0x1f2c3bc80c30de2 0x2643ac80050f1e 0xe204cc0050f5a 0x30e04c85e5160a)) (q (w 0xef41058493137d 0x38c5018af88463 0x163c55589488493 0x92415388010802) (w 0x30c4b0424981c6 0x19cc4738688856b 0x220c42888cb01ae 0x300c12a80ef0322))) (q (q (w 0x98410f825700b6 0x14fa12ac19f0b26 0x277c20085870b1e 0x9521a9c0e90552) (w 0x1e3212ac039056e 0x7ec37743b390aa 0x82c10087750f8e 0xd4c12a83b305a6)) (q (w 0x1c320fdc039033e 0x76413e825590e6 0x161c43b8a610d5e 0x1ce20ecc44d163e) (w 0x9241ac43b38516 0x2404377424984ca 0x1d5a1acc87704cb 0x9240ec835910ee)))) (q (q (q (w 0x26406182b503f6 0x12bc14e86fe83b3 0xa763c687850f12 0x1d221acc4390dc5) (w 0x7ec12481d9053a 0x26401c80c3056a 0x307c051819e8133 0x100c2f38a990686)) (q (w 0x101201cc0990072 0x1d62051c0990806 0x30e00282cb0476 0xe40618d030da5) (w 0x28e0518099000a 0x2e840c888831265 0xb4c15b898116aa 0x1f4a061c21f0e7e))) (q (q (w 0x28c2f481d9908e 0x26604c80050072 0x28e3d981770c21 0x7ee3e383bd0961) (w 0x94a11dc0eb12f5 0x2a2c3e74249977a 0x1e2214ec4f309da 0x13cc54541fb83f6)) (q (w 0x110c2f142b589da 0xb2e1298bab056e 0x1c221a1c53d1335 0x13bc27985df0582) (w 0x101616085e2877f 0x1ffa21cc2c116a5 0x245c12e446989de 0x128e089885a8927))))) (q (q (q (q (w 0x13d63d785eb0fa9 0xbae20082eb07f1 0x26da29fc10b04b9 0x4da2c1ca85071e) (w 0xfbc1fd843104e2 0x11fc2db85d50b6e 0x11c0378be0826f 0x9c608c811f0466)) (q (w 0x10c60b5816d0b21 0xfea23fc31b0821 0x173e1f68ba901da 0x2c22194c4650651) (w 0x2a242328b0715ee 0x181e2ce83ed1752 0x11fa308c4f70bbd 0x5a45d7447f88ca))) (q (q (w 0x7c2309c48d099a 0x7419741f18b3a 0xb8452e461b8742 0xac00e802106d6) (w 0x118c09b402b87b6 0x18b62be89ca8c4b 0x104c20b842708cd 0x43c08682e0884f)) (q (w 0x47401281188c8f 0x19761008a70804b 0xae2332cbbf07f1 0x161c4f842b9852e) (w 0x10cc1ae46718afa 0x12402584b88cfb 0x2ea024c60d023a 0x18361fa8227021a)))) (q (q (q (w 0x1a7617182e50821 0x144e31b86830a25 0x44235fc4d10951 0x2f4411b46db8162) (w 0x2bc456880bd0b16 0x1c4e17b85c709fa 0x1c660b4816d0991 0x1c7639285990642)) (q (w 0x2c12395c0050e95 0x7140d047898bd6 0x10c20b9c173147e 0xb1c601443187da) (w 0x6f40dc859704c6 0x2af20dcc6bb0e7e 0xadc29f41bd8a2a 0x5a400d871e858f))) (q (q (w 0x264437b453f82da 0x1efe00287430e3f 0xa4c38a88110495 0x59c0b5827d051a) (w 0xf9c20f84068fb3 0xdc61bb83708fd3 0x2d723dfc7bf0e49 0x42c33847f786f6)) (q (w 0x5a40b582c70862 0xb1e39887bf0b32 0x19b2218c2c10ded 0x8dc2b9871302ee) (w 0x2f407186910466 0x1c4e00d8015003e 0xba432f8ba70e29 0x1c4c57884010cda))))))))) (q (q (q (q (q (q (q (q (w 0x6c00287430fb2 0x1c4e1638015003e 0x1cc60b68167094d 0x17b449b85db1849) (w 0x251428685390a6e 0xdec27e87310cda 0x16b43fd85c70fd2 0x1f6418587370e36)) (q (w 0x7c00d80050e86 0x2f143a1466d802a 0x67416a47bf800a 0x13f425582e90676) (w 0x5b40b387d90f7e 0x1d0c163830b0e5a 0x6e43898673000a 0x7c00d80150d76))) (q (q (w 0x29ac0a586fc833b 0x101c3f4846d16ba 0x244c2b785750b92 0xdcc39b871b096a) (w 0x12ac17483390b06 0x59c3ec87bf09fa 0x143a1872d02da 0xc2c00a801f0036)) (q (w 0x1fa423686629013 0x15d42e4840700ee 0x152c0ce84b90ade 0xcec1b985831012) (w 0x13f425582e90672 0x5b40b3872d0f7e 0x1f6418587370e36 0x1c4c33980050e86)))) (q (q (q (w 0x5400f81b9058e 0x139a0cec6bb0036 0x19cc336819d0922 0x6c00a801f0e26) (w 0x1aec16384af0b3e 0x2a9420b419d8372 0xfb42ce810b10b2 0xb1e54283088373)) (q (w 0x2c84011890d0ded 0x5400f801b0cf6 0xc245d187148613 0x32da184c16702d6) (w 0xe5430c446d8416 0x1aec0ce83088973 0x59c26e8860833b 0x298c125416d82da))) (q (q (w 0x1e411843098e2a 0x160e2ce841089cf 0x12d625b8a830969 0x2f12177c64d05dd) (w 0xa4c18444b789fa 0x2152184c27d051a 0x5ac184466d8862 0x2ff20b5c1670036)) (q (w 0xeac07684850286 0x10c416743099082 0x331a389c27d0863 0x10fc2ff83e708ae) (w 0x199c06480c70182 0x1cb633687d08e37 0x132426181f30a89 0x1cde106855683e7))))) (q (q (q (q (w 0x182605e86090df9 0x11ba3dfc2e507f1 0x10bc01047d1888a 0x10be24683270b22) (w 0x284425484cf1661 0x1234180818103d6 0x161c1f78c648fb3 0x67c120823d07fe)) (q (w 0x6fc3098543177e 0x166c39f85b90b6e 0x132424f85d68fd3 0x1fa4482877b032a) (w 0x8f40bf8181091a 0x23ec3e9423d8b36 0x1cbe39788808fd3 0x187c3148b8502f9))) (q (q (w 0xb407985f30bfe 0x69c08f811d009e 0x18a6105807910e2 0x18dc5c6829b0b8d) (w 0x40c083867a8537 0x205606085f69013 0x11d2416cb171081 0x21061db8833886e)) (q (w 0x213a423c3270685 0x1e4477484f8086 0x214e28b84a490a3 0xfb4021803f07f9) (w 0x130c1d48410807f 0xea420948618b32 0x19c4ff486b874e 0x13c08e48858bf2)))) (q (q (q (w 0x119c20a404f80ce 0x275a445c35f06c6 0x54c23e489587e2 0x51415781489137) (w 0xabe1b782f0828b 0x6404e808b0149 0x173c5b88157039e 0x12142dc8143055a)) (q (w 0x2a041fd85d10bb2 0xe141bf835f1752 0x22e1f68a5d14a6 0x11ea04ec4631685) (w 0x1afa052c3d10bd6 0x98c0944157891a 0xab62708ab8839f 0x13d21b7cc2d0d65))) (q (q (w 0x11ac1608bc310aa 0x10021bfca990e22 0x163c46689491556 0xc6c00b438587f6) (w 0x20441fd41318262 0x264437c45cf8876 0x1afe1f685d18e96 0x304242ac2fd0801)) (q (w 0x104a1edc3db07a6 0xe8c23d81230742 0x33345bf48a988ca 0x179c3ad85eb0eae) (w 0x128c4ad48ab9786 0x49a455c8ab0ea2 0x2de404c48b381b2 0x1d6c4558ba90e96)))))) (q (q (q (q (q (w 0x22dc35f8adc916f 0x22de2ca8b068d7f 0x1696089885b0b49 0x216c09d88111875) (w 0x1afe35f89b50226 0x16b435f89af129d 0x311235fc8ab0e9e 0x216c40f48c982aa)) (q (w 0x44c35f87570bd6 0xfec2c085a48d7f 0x179c1bf896b024a 0x30422d2c6bf0eb6) (w 0xe8c64b8b2d0b6e 0x22ac4168125090a 0x1afc3ad85e706fe 0x41434845a58b4a))) (q (q (w 0x17945ad41058212 0x1d6c2cb8cd10d7f 0x1794407481f8e92 0x7b44ad87509157) (w 0x1d6c40f8abf0eae 0x207c19985970072 0x1cec3ab40398eb6 0xccc3ad809903da)) (q (w 0x128c0cf48cb903e 0xe43ad88cb0ea2 0x232e22a86f88073 0xfb42ca8bd70821) (w 0x1e43ab83bd13c2 0x104601c874b103e 0xfec46ec01101d9 0x105c57a86b9065e)))) (q (q (q (w 0x32bc09e83ed0b2a 0xccc3ad81130822 0x4f601c874b103e 0x1af41f68add0209) (w 0xcbe01c874b027a 0xc0c39d89ad0bc5 0x1be423382c106c6 0x207c3ad846b0666)) (q (w 0x2b7406986910656 0x105c57a882307f2 0xfb4465832f05be 0x1d2c2ca813d0d7a) (w 0x2c8435e413d8072 0x13603c804c865f 0xcbc01c874b103e 0xe601c874b027a))) (q (q (w 0xccc04c808b0e95 0x1d342f385a5103e 0x4f6248875b0072 0xf02045c5e70115) (w 0x11ec1ed869f041e 0x1d5c48a8443026e 0x179c40f874b1392 0x1d3c01c874d0eb6)) (q (w 0x1894303420f827a 0x1c5409e874f041e 0x1d342d2875b0bce 0x54c242413d8072) (w 0x1d2c450808a841f 0x179c09e8751033e 0xccc01c874d0b4a 0x171201cc75b103e))))) (q (q (q (q (w 0x4f614d8b8d087e 0x19d214dc3291821 0x136c2d0432f8656 0x10461de85508783) (w 0x10fe05e82e91211 0x1f7a101c2030aad 0x52c4a545a5889a 0x10a42c8414b933e)) (q (w 0x2c405a84150c0f 0x1cee2cc8846816b 0x2efc40fc5171819 0xcac0828416908f) (w 0x4162cc869101da 0x175a20bc92f0c31 0x11c42e7875b0c1e 0x110c42186f88b9f))) (q (q (w 0x1bc03385f891bf 0x160e1f685829203 0xa2483c5191819 0x14b43f540298c92) (w 0x12642a58aca8c93 0xe441fc82e9092a 0x1d141f684731552 0x12563ad872b0e9e)) (q (w 0x1892202c4550809 0x1d64395874d1812 0x1caa3f5c5bf0072 0x16fc01c87591682) (w 0x244e0428aa29217 0xe43ac8b1d0e55 0xd7c5a7492b8b7e 0x4c45ce883a9267)))) (q (q (q (w 0x1c541f68b1d07f2 0xe43ac872b0646 0x1d6439588230b7e 0x1d62191c5bf0072) (w 0x12242df8039092a 0x1ffc20e874f0ea2 0xc6c182846b08ce 0x242c3a783210ea2)) (q (w 0xe43ac872b0886 0x24ac098431b8b7e 0x333c38a831b0fd6 0x16fc01c87590e56) (w 0x24ac14d431b8646 0x1d346678c090fd6 0x16fc01c87590e56 0xc8e46385e08537))) (q (q (w 0x1a4423983af16f5 0x167448f8427021e 0xa6c235831b0e56 0x232c2df80390eb2) (w 0x2dec348429b8536 0xf3418d891f090e 0xa6c3958ccf0eae 0xfb42df80390eb2)) (q (w 0x16fc01c87590e56 0xc6e267873a8537 0xce2213c53b0bc1 0x11441d885dd072e) (w 0x7244ed8a16872f 0x122452282c70932 0xc0c082836d0ea2 0x2c84069881105d2))))))) (q (q (q (q (q (q (w 0xfb41fd83f915ba 0x1d3c14d87490e8a 0xe43ac85490e56 0x183c2ec42c78b7e) (w 0x189437c8c110a36 0x1cac163874d1812 0x15242df80390eb2 0xcfc0258318858f)) (q (w 0xcac575404b8672 0x14ee2fc8740892b 0x70c4de8245082d 0x115416082d3059e) (w 0x2aa43a287530762 0x96220bc89908aa 0x1a462ce8227021a 0x1cee3a483ed090d))) (q (q (w 0xb1a3a0c925058d 0x1fae2a48c091536 0x1faa408c0dd1069 0x145437c85b70b9e) (w 0xfb43a082c71822 0x237c3ad42c78886 0xfb42ce8af5058e 0x20f2163c8590216)) (q (w 0x1d441608649146a 0xfec06981050df2 0xb1c3ab8b211752 0xc0a082c10b07da) (w 0x39c67a42c79266 0xb7c05882e28b9f 0x222a16fc8b71616 0x1be2324c3ed0b3a)))) (q (q (q (w 0x7fc5124417882e 0x21cc3ef8323176e 0x1d3c3a988790582 0x19c03785ff0d02) (w 0x2db437c8443023e 0x10407680190152 0x2f438a874505d2 0xccc09d836d06be)) (q (w 0x208c08283f90d7a 0xd8c1f6835f0cca 0x175a054cb1d0e92 0xb04439827d0ce2) (w 0xc8e52e83830df2 0xf6c0a988df08f9 0x1d6c05e80750d3e 0x1cec1b186490646))) (q (q (w 0x208c05486dd0b9e 0x1af203ac1050d7a 0x3bc05e81050232 0xc8e14988728153) (w 0x1d641180a900e9 0x208c2e784170e75 0xf6e00c88dc8153 0x1af441180bd013d)) (q (w 0x1bc29d409f820a 0x1d6c078829b0e92 0x27c2218a390df2 0x1b7408c811f008e) (w 0x1af43a987450152 0x2a641180bd020a 0x27c23184651821 0x1d603a80a90e9a))))) (q (q (q (q (w 0x46407788890825 0x2a60e182d2813f 0x208a082c3011211 0xa6e1f68add05be) (w 0x18421d8c3b108a5 0x7dc2a244178a5a 0xbe43238b2688a7 0x173e06488148a77)) (q (w 0x19261f383e9193d 0x199645885730571 0x1b9201dc03b0711 0xe263a586c5018e) (w 0x1a7e07880f518b9 0xb3c16a811d0402 0x1b760a9893a8d7b 0x1df237cc0c71095))) (q (q (w 0xc945f44715800a 0x944302473b8b36 0x972302c21f048e 0x644072874183ee) (w 0x266419640e58b36 0xe9c49a810d0042 0x643f684c504ba 0xfc42c882750b76)) (q (w 0x6ec2cd848d043e 0x1d1406b86048e8b 0xfc42c8827704e6 0x9de10f848d0b36) (w 0x129c0eb80d70495 0x12340c881bf02fe 0x181613b801f043e 0x904253851908a5)))) (q (q (q (w 0x39412e8259037e 0x9dc00f821f0162 0x181426287ed074e 0x92a058c59b091a) (w 0x75e0bf84a703ae 0x6fc07280b91365 0x18143f680b103ae 0x123400c801f04ee)) (q (w 0x5b429f40b1843e 0x7205cc66d0e7a 0x16441f78bbf10a6 0xcb402e825d04ea) (w 0x2ad40df821f0982 0x166c05c848d07d6 0x291c34441d78a7a 0x19cc17288c504be))) (q (q (w 0x624246816f0302 0x221c1704275832a 0x236412342778952 0x3bc128896d0d12) (w 0x1644139839304ea 0x65413b818105ca 0x87c05881d70992 0x12341f58ab5037e)) (q (w 0x9da0ebc59b0172 0x130c0ca82e30302 0x2e4058848d098a 0x1cb433c42738b36) (w 0xe9e13b818104eb 0x1fb402e80e51269 0x87c24683a7032a 0x9cc2cd80b90162)))))) (q (q (q (q (q (w 0x12942ad834481cb 0x1cec17d82f705c6 0x2e413980e503ae 0x2e6058848d0b36) (w 0xda41b28bb308cd 0xbdc38e8685074e 0x123439d82fb0642 0x39605c84030162)) (q (w 0x25d43448189148d 0xe4c171867312e2 0x9dc1d3816f0302 0x39424680b90162) (w 0x2cfc45d86ba8163 0x1c84254830505d2 0x2e405881670e32 0x2c6072859b091a))) (q (q (w 0x3962cd832b17d1 0x2c624680b90162 0x227205cc66d0e79 0x318462c41d787e6) (w 0x9ce10f8b7704be 0x9de36288bb0f01 0x12f413988db0da1 0x133c3c6859b0172)) (q (w 0x133c3ce80b109a6 0xfce10583698162 0x174205882119d1 0x133c05c830501de) (w 0x20a412e44c18162 0x2c425e821f0982 0x81a1f9c3f30b36 0x192c311817d038e)))) (q (q (q (w 0x22b401882af0c9a 0x1e0413b820b1772 0x12441f986c50f32 0x9cc18284d30452) (w 0x133c05c84bd0b36 0xffa0bec3690162 0x4345b1842f05fa 0xfb4410810505c6)) (q (w 0x87c2cd817d0656 0x5f605884cf0172 0xea42294207923e 0x65420d84cd1696) (w 0x41213bc59b021e 0x81c13a432b81d6 0x12341f682770656 0x5f405884cf043e))) (q (q (w 0x5fc153824a840f 0x184c0c8874084ef 0x2e410f859b037e 0xa9e0be80b1099e) (w 0xcae2de83670a89 0x1c3a1b4c9910dfd 0x2efc20043f39322 0x2436a441b87de)) (q (w 0x10be160899f0f42 0x184c0df85430835 0x2c426780b90b36 0x1b5a20dc3fb02fa) (w 0x69c431816f053e 0x1403c820b0e22 0x1c0438686b70dfe 0x18a43c8429f8172))))) (q (q (q (q (w 0x229c3ce44bd8faa 0x13260bf85248983 0x1ada292c1bb0a89 0x9046768119085e) (w 0xa9c0df80ef12fa 0x654266852b0a4a 0x2f407580e306c2 0x2e410f859b10aa)) (q (w 0x81c0be80b1099e 0xbf4264835f0996 0x12f43d042a7891a 0x13021b0c99f0efa) (w 0x1e43008627031e 0x1d843c0879d0a12 0x13cc2d98361000a 0x63e4cf80ad0bbe))) (q (q (w 0x8f44418a090495 0x2e40be821f0186 0x1e3c03c82070f3e 0x133c3e9820b09a6) (w 0x1f5a061c0b109a2 0xe2c0c780c3133e 0x124415b81f708a6 0x1142678229095e)) (q (w 0x166c0ca84cd0a56 0x1344103817d091a 0x309a061c0b109a6 0xb0437f829f00f2) (w 0x8a42a2838b031e 0x106a0c7c52b03b2 0x63c0da81bb11b2 0x11426784af0922)))) (q (q (q (w 0x81c0be848d099a 0x3bc05884d309a2 0x166c0ca80c304ba 0x17f42ee40c3843e) (w 0x1b1400286d50b5a 0x2c426880c30da6 0x654266852b040e 0x30e2cd848d02fa)) (q (w 0x97c0bec10712ed 0x106a061c21f0186 0x1f6412585230542 0x9d4075818103d6) (w 0x87c24682a70186 0x2c626580b1099e 0x2172061cbbf0949 0x78c2a6839b083e))) (q (q (w 0x281c16685e10bbe 0x16b4545837b0b7e 0xd920c7c28d0ff6 0x122a0ddc0d301c2) (w 0x157404480351526 0x135c1a2834b07c2 0x72e06b81ca8113 0x18620f5c2f7120d)) (q (w 0xb3c2e581e106e6 0x5360a68a3705aa 0x7de31e8c7b0bf1 0x171c5ba837b1005) (w 0x172420f85ad0ff6 0x267c3ef839b0b5a 0x143c1768338840f 0x13bc32b839f0722)))))))) (q (q (q (q (q (q (w 0x25cc1b9869a847b 0x30642fc429f86e2 0xfa430c823d0722 0x252c206840707ce) (w 0x18dc3188a7b0d06 0x7a44a5423d8c6a 0x5b405c42a18fbe 0xa9e085880882db)) (q (w 0x233a0e5c0e30395 0x179c58b4339829e 0xd962f3856086c3 0x20b21a1c4cf0685) (w 0xf4c01543718bce 0xe2e27685128057 0x4e220dc32710c1 0x167c65f413989de))) (q (q (w 0x114e0608c76885f 0xf225ecaf5153d 0x1e435e403d8082 0x536507814c8083) (w 0x207a0a2c7e30289 0x89c09a44c185ea 0x132600b8274826b 0x57e278815f0af5)) (q (w 0x19bc1ae85ad0279 0xb940f8413d8c72 0x107c2e441f185c6 0x17a42ec42e38b5e) (w 0x13c626d8b0e883f 0xc22279c99d1511 0x165c2d084f3188e 0x37407386dd0746)))) (q (q (q (w 0xc260a985e70fe6 0x54c242893f0055 0x7e4053811e89e7 0xac049870710f2) (w 0xfec05e8153182e 0x1e5c59086cb07da 0x27c3c3402b800a 0x118c23e83af07be)) (q (w 0xba405e86cb0056 0xfb452e83fb1642 0xae0a980050f2e 0xac1e9846508f9) (w 0x54c27985e70f86 0x311c184882c8057 0x143e185e7104e 0xae0a9802b0f2e))) (q (q (w 0x305c2db86450ba9 0x143e185e70746 0x50c1b240938f2e 0xf2c1e883ab06e2) (w 0x24c23b8137182e 0x143e185e7165a 0xeb462040938f2e 0x24c24287070286)) (q (w 0x1e5c00287c30bce 0x160435f80988127 0x24c1fd837106c2 0x24e3cb80050f86) (w 0x183c049893914b9 0x3bc3f7409f8e0e 0x186c0a884130d96 0xca41d1847b0f0e))))) (q (q (q (q (w 0x189404f8c1708ca 0x24e049802b0d56 0x24c2f487a90f81 0xae383802b0d56) (w 0x252a049c3950f15 0x2aea04fc391071e 0x7a425d40a78786 0xabc19d413783ca)) (q (w 0x110c41e4153867a 0xabe131837e83d3 0x1c42184c0851165 0x284c447432990f2) (w 0x1e4415786d500f2 0xcf45c1875a867b 0xabc36a80790416 0xcf605e87910f76))) (q (q (w 0x122420082e9112d 0x1e240fa87c50eb6 0x1eec23587d509ea 0x1b5219ec33d017a) (w 0xcf43c882af11f2 0xca61058328855f 0xca43ea84f50781 0xabe2cb846b055e)) (q (w 0x11ac3ea84f516b5 0x1c42157c2af0b2e 0xca4157433d81ee 0xca6174865e855f) (w 0x2b421bfc2611279 0x24388439187de 0x2160428bba875b 0x4a41e1c1031815)))) (q (q (q (w 0x20403d86768253 0x16ec1f78ada87a3 0x2b9c0df8387044a 0x12343a1859b07d6) (w 0x12920f5c4c103d6 0x8aa17ac2f51856 0x44c5f7422b96e6 0x1e440aa836e870f)) (q (w 0x5bc4278a8d0252 0x38c2008949119a 0x1ebc1c388010b1e 0x4bc54e812882ab) (w 0x212094c38701c6 0x2fbc071812b084a 0x2b4c23940858226 0x4ac26583d11442))) (q (q (w 0x38c089808517de 0x213c4a4408582aa 0x21409183c3043e 0x4245a340858252) (w 0x4642a7811e8213 0xd7441b88328247 0x4a6367844b088a 0x1caa095c44d0541)) (q (w 0x1d6c01c875900ea 0xe403a85d08073 0x1d61928a728073 0x29f20aac2130421) (w 0x32b2108c5930e66 0x53423a40d981b2 0x12ea0a6c43b0526 0x4dc16981df03c6)))))) (q (q (q (q (q (w 0x11bc1b985c48427 0x3dc2064325886e 0x80e283820286df 0x2aa423981c30ecd) (w 0x10144978245137a 0xe1e16082d310e6 0x279a1e1c377117d 0x17a423d43d194a2)) (q (w 0x160412f899287a7 0x109600287808827 0x9d2237c49504e9 0x9d223bcab101a2) (w 0x106223dc0e701aa 0x143e9441981ce 0x12ee14389fc88fb 0xc24093807f04e9))) (q (q (w 0xc2618f834480ff 0x89c0d583f50dc1 0x42c084895904ea 0x6ae00287d48213) (w 0x130602f8057068d 0x13ce087810d04e9 0x94a283c2991789 0x4c2129c05700aa)) (q (w 0x1674086891f013a 0xdac2318ade8a27 0x1c7223fc3ed08fe 0x72411b44d789ae) (w 0xb920e4c297178a 0x148e1fd84cb109e 0x16041f881111325 0x21604286d48a4b)))) (q (q (q (w 0x1e5a29fcaa9078d 0x143c94543800a 0x153e00287948a9b 0xd022adc5ef1141) (w 0x17fc1a0c7cd183a 0x7ae26881ea8abb 0x30c2b0c3ef11fd 0x15640f587910a7a)) (q (w 0x1344246848b1142 0x7ae2688b510daa 0x1ada2c8c4390e01 0x2c401c85bb8872) (w 0x30c2b087808b8b 0x10a42de456185ee 0xfd432c84150b97 0x3943238393044e))) (q (q (w 0x6dc2e286f50ac2 0x129c5ac81670086 0x2d444508559094a 0x2c42c9853d03d6) (w 0x1344246848b0a56 0x1344246891882cf 0x164c482827503d7 0x59c2ad452b891a)) (q (w 0x2d4436a416788d6 0x14a62948b588a7b 0x9d22accac70f01 0x2d642e689051232) (w 0xfb420d8545036a 0x134405889a701ca 0x1e7220dc593091a 0x2c40b3819f0ab2))))) (q (q (q (q (w 0x2c45a88aaf0836 0x59c268848d0916 0x19620b3c167195e 0x3941c9822707ea) (w 0x1892072c4d1091a 0xfc0c1441b8bce 0x2c4560815703aa 0x122c18084f28917)) (q (w 0x75c04e85ee8a8b 0x22844ad824d177e 0xc9c26285450916 0x123426885930986) (w 0x6d449a862c83af 0x12342538b5901ca 0x24d22acc0b109a2 0x179c29481f3036a))) (q (q (w 0x21ac2ac838312c2 0x122c2a281d71142 0x2c4268848d0b26 0x2b1429541d782ce) (w 0x6d40db89350656 0x12342f3852903e7 0xcae45080b109a2 0x122e3c9819f0bdd)) (q (w 0x2d62195c3830655 0x122c2f3832b03e6 0x13445a888a1091a 0x15cc54541f38162) (w 0x7540f581828657 0x55e0ab80b11582 0x7ae0cf85e70f25 0x14a40db85bd0a55)))) (w 0x1234196835f06ce 0x55c17b84d10162 0x65b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(2,16979533911),(3,548888),(4,5838725145),(5,16643981372),(7,53332622827593),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(18,1677901829),(20,14647165198473687015494),(21,1139537164662710374),(25,136347495342109),(28,1474612),(29,71335072983976759036248244),(30,8043667713235424002181),(31,14429757573),(32,32039227741692997560115204),(36,463926293533237255),(37,98531217821736868141146180),(38,14429003801),(39,40134791864327),(41,39035078770695),(45,136901949825159),(48,609136323133350497794323972231),(53,1044962116203454551),(58,8560329696077853892743),(63,594271973283083419918869364882),(65,936859236700397701),(66,138550612819992),(68,42706500281338653501089340133093720161),(69,626472923923402155503719448728),(70,2271899778577775274351287710793772),(71,846764701413154949),(73,8389255239),(75,6778486837),(76,139103523373143),(77,4422080338314117699579800034803847),(78,1108009218089869462),(79,8389271631),(80,53331481927688),(81,15301697589),(82,1121528813467713743),(83,508960090045538321),(84,4161249325),(86,901179),(88,15504023733),(90,74357276821027540949966995),(92,1966243),(97,8707908163813708087502),(101,34155954888303853902929968),(102,62128917159965),(108,5903665252851260727429),(109,84122638991388),(114,75567051244920453209825445),(127,15089571773478917521414),(130,125908510998661),(132,8855405539813737365657),(144,1008868445850959959),(145,1842020080779730964),(148,123315045795675641727344706),(149,68725987008559),(152,8043748802220925706402),(154,986374640124461203),(155,56629546967087),(156,33854018585804027250196524),(158,20771479608896829021816516559608692782),(159,253969),(160,1153060602827808821),(162,623981326038050252678826721424),(165,68726858965015),(166,4612122917074501124125),(169,11953940559863398596612),(170,1085469776657268881),(171,136904701681860),(172,43985364615193),(173,56631426015279),(174,139104932995225),(175,2474706541639984282934696663859250),(176,1677885457),(177,218259904036963),(178,9335092931777203462169),(179,136904701681761),(181,10939768893),(182,15369576611),(185,56631627194406),(190,1040432680938971271),(193,98967590576260),(194,125355869642884),(195,125356406513796),(199,563006032944021557),(201,109957001838617),(203,126455515504774),(204,8855446018328407760969),(205,1008859098928193561),(206,1335320),(207,1139537711398584407),(213,1080932088410931287),(216,1024059),(217,108307264643097),(220,1035946125218226310),(221,932334193576419462),(222,1139543212379906212),(223,102266259734690),(224,9150233644883486949449),(228,68723033874452),(229,99515802632216),(230,168797668231353639991157475904853425307652),(231,1121484278414360724),(233,47832312782867),(235,1121528264114610391),(236,16644964472),(238,616549756719326466375666032713),(243,8388993063),(244,122603130642463),(245,636377653938295084474554318944),(246,508963389251969097),(248,7932829618957179732100),(249,616566683931880379305778782304),(250,17181909173),(251,14647106643978795294738),(253,131954817982561),(257,68727060693037),(258,1044949476249731207),(259,37783064411067312673112124),(263,1153045213624901777),(264,1135044010799005880),(265,6912786479),(270,491579),(272,1026920227353051161),(273,130298906689572),(277,8276203600957061104902096953032733),(278,3726683693039764267029),(280,508962289740226568),(285,1031425481885761669),(286,170159296342062643736652451794299115651116),(289,62129319927895),(290,6510305342),(292,69520835587228885514125462),(297,104465953792135),(298,16107044924),(301,1107989974287294614),(306,131951865233461),(309,8188076111),(310,32038858743756181790359570),(311,860291444757594268),(312,212947752088533837111462404116),(313,74357387411401296009511065),(314,131951194325124),(315,9335083925129450070164),(316,15369216133),(327,368669),(330,29140078272532),(333,136904097587362),(334,16912310325),(335,68724644716614),(336,8389378095),(337,302091223272141173928258773036),(339,84122774044758),(342,1139547611097391305),(343,138555177050236),(344,138551150149788),(345,1135012122142802076),(346,8389484597),(348,68723033915437),(355,8412724226537056411780),(357,968375086095712366),(363,80273342496835),(365,109953176248340),(366,5839020057),(367,9187478466033005797508),(368,887298196832829572),(369,68725852823612),(370,950348591616016516),(371,124804368744580),(373,1044961020786147481),(375,1837510434241421316),(376,1459221259950268420),(378,70126147164360480325681288),(381,8560320698774204096645),(383,15033172028),(385,1026932878649892996),(388,8560226112736668975239),(394,950360688592978068),(395,12027736546106405347334),(396,12027736550504854511622),(397,1085494519158989007),(398,1121523314768552084),(401,8388861981),(402,563017030140936269),(404,108308808376373),(405,68726724927539),(406,623997044287580282018235736198),(407,15503908999),(408,1035945575865442438),(412,846763051877277829),(414,1134975281656963095),(416,27112849461),(417,9076883578784258318534),(420,60479448145951),(424,1819516378978697269),(425,1139542662422372509),(426,222108462825521),(428,109961632350261),(430,15053020595190753755202),(432,1139547610292166804),(434,1139547610292166844),(436,109959552098376),(437,119860593524899),(439,423386198426509337),(440,1139547611030364308),(442,9150584977888807780472),(446,454903699236659205),(447,136904701452469),(450,1049439880395038868),(451,477434893123993631),(452,7896017197252722999317),(453,37480722248663321169739820),(456,15369724105),(457,108312969494662),(459,549492486155345988),(460,4058707082415199346758),(462,7933005284632488460420),(463,62128246087753),(465,140752589545632),(467,594281345004146879235148103814),(469,9445872508401713029320),(470,138546787311641),(472,53331616145439),(473,55529901039645),(479,107),(480,1153058410315260133),(481,68727664648261),(483,307041169708493860410606764060),(484,463922444504342535),(488,19949194656177227588321286),(489,1139543211977195728),(493,810733705035423879),(501,1085495069049110703),(505,136347831435351),(507,13422362684),(514,7382769695),(519,1121523314164293729),(520,508967238280945737),(521,950359037446373524),(523,62129319690278),(524,115462211084421),(525,1139547610023682263),(527,1139543212715417788),(529,9335169525961855860924),(530,1139528366891671624),(531,13503566162689428013134),(534,14698111124),(535,76473745677187067761393736),(536,1335356),(540,8389042207),(543,14428971029),(548,62129319985199),(553,29139474259987),(556,50033617788953),(564,58830785126470),(566,37480722140568683440119854),(567,72544072541029182968316036),(571,594280134417917634339010560132),(573,131951932645510),(574,1139547061273624663),(575,633899657944365072097950113955),(576,15435964518),(577,9445818456958974943392),(579,118211594494087),(583,15436906723),(585,1107983376479207574),(586,1040449725516660871),(589,16108011622),(593,136901614051380),(598,262463237855234218180017823750),(600,16107003984),(602,98531513046213137300832328),(603,15905824828),(604,2150170653798176453410861072367660),(605,68725651234869),(606,4990042279903893536822650238845076),(607,1121528813736091801),(608,936859236566360199),(611,15089733919008555704326),(612,8855419053362740609158),(613,1482899),(619,1085494517279514710),(627,508962289740226585),(629,47830433693703),(632,1121528813736173783),(633,131955824976004),(634,9482761497890326970464),(635,67627347927078),(636,3726584616047455150086),(637,828744802392399966),(643,68726724927517),(644,980482667179540401473033093178),(647,13429734148748914294828),(648,51682885181459),(649,8302003219252859125907),(657,815242253136199814),(658,64685316704143613717807238),(659,15033172016),(663,1013431975439212689),(664,508963388110798895),(669,1040449724913066146),(670,1135044010865295384),(671,2515281263461055165612601259868188),(673,1139537163924217958),(675,131407076245678),(678,1139533865389334624),(679,1139536064412590180),(686,3911007010340097540100),(691,16106971203),(692,139104060399804),(696,56630687899679),(705,14899929286),(710,122406174444903458953822214),(712,117656133484597),(721,9335174032860353470648),(722,68725987008574),(728,68726724976693),(730,6308732987),(733,83571272753176),(736,4161232925),(741,138555311251642),(743,14499438108649850052614),(758,262471701406026817888745537580),(761,1751936540138848260),(762,1044962118283829335),(763,1769950938648330244),(764,1787965337157812228),(765,1677901841),(767,1823994134176776196),(769,1842008532686258180),(771,9076816020391130185906),(772,5497787333187180617753),(773,3252501),(774,118207835963539),(775,1548319),(776,60480052248614),(778,3252503),(779,55528558632965),(780,262470492037476332793191841836),(782,9335115446478148223133),(786,1153060607929049303),(787,3252519),(789,7583735837),(791,1787960941393371154),(792,1783483730447679532),(793,1966187),(794,1819512527466643500),(795,1842030525603495980),(796,14352044320389790793794),(797,126450682732573),(798,1946361861),(799,1720389),(800,140754468503740),(801,60479448473622),(803,968382232652865668),(804,18777495591306578706265261281877966854),(805,3318085),(807,125908511432852),(809,3318087),(811,14942340130748496445506),(813,14610298737421724516418),(814,1024045),(815,56631627382837),(816,3318097),(817,2271892347914856037619194541916176),(818,68727060471853),(819,3318109),(820,80273342496875),(821,65894242622850079749456006),(824,138003138920510),(825,900800198816596040),(826,14430027911),(827,1134987379439861884),(829,963850593599782998),(830,1010196854899879905402200621122),(831,1035908187637710950),(834,127008492937417),(836,684627416702812184),(837,53331481927709),(839,1008886589873487968),(840,118209849376915),(841,270245116378251269),(842,29140279533576),(844,508946893624254485),(846,74357129229031411410845828),(847,262463237929012188375112933380),(848,1153060609002791112),(854,90717293191193),(860,9187514494832574906515),(863,1139547611433148617),(864,14942340134597927993410),(876,6510313559),(877,963853893275656326),(890,68726859505751),(892,55528894210073),(894,80273342496798),(901,1012666085185398941849200246788),(905,1548451),(906,68177841807427),(907,68725986951197),(909,8214613602077204696530230297436181),(911,10939768919),(913,70428452356703584194543766),(915,1121521665970708615),(918,80273342496881),(919,76171182117838041390915780),(920,129757943210147),(921,136905372786872),(922,1153060599606190100),(923,62129655382033),(924,55529901097013),(925,1044962122311213191),(931,3556974597),(938,1638467),(943,110511791440006),(945,138548934582325),(949,262463237818372264577114210310),(951,139104932864153),(952,441403896880578610),(953,1117012568181407864),(955,887298197302730884),(957,1116972980930379896),(959,1116976830361927800),(964,136905372786913),(973,68725315878991),(986,15089828501747556081668),(991,882794597205459076),(996,68727664844845),(998,47),(1000,436899747497435216),(1005,463924093772251215),(1006,139105000063037),(1007,8389378110),(1008,62129185521709),(1010,436896997308620825),(1011,463922444504735766),(1012,136355548954684),(1016,51682885394454),(1017,1286291),(1018,2056340),(1019,269902968640626434001976442908),(1020,136904768807093),(1021,8389361724),(1022,115462211281029),(1023,60480052568134),(1024,14094344345),(1026,8596867351469420511256),(1027,1040449725517078678),(1029,17614238568165740544017971682778382365),(1030,1139543211977056457),(1031,1153058409979388088),(1032,1013396238090027144),(1033,13758963860),(1035,16712007864),(1036,1116976830227611700),(1037,1153060609002873020),(1038,1108003719121903763),(1040,896315842521899142),(1041,1761428),(1042,9445872508401713111244),(1043,140754468380829),(1045,8191322725117680476198),(1047,925803),(1048,1794244),(1051,123314603042287727034376258),(1052,116010826121366),(1054,62129319952415),(1055,5838725142),(1056,68725986926665),(1057,8389378079),(1058,563017031214342189),(1059,8892371100950639263949),(1060,55529364168724),(1061,55528894210068),(1062,491537),(1063,1351813),(1064,40135731421209),(1067,14631420108),(1068,14899929241),(1069,136901613223960),(1070,2271904730338006202848682145497134),(1071,55529364168754),(1073,8389001245),(1074,53332153090118),(1075,9076816018191838306482),(1076,9150125545847375052825),(1078,563000534983155732),(1079,136905708339381),(1080,40135395950617),(1081,491551),(1082,62128917299273),(1083,62128917241929),(1084,393247),(1085,10201473048),(1086,10201063448),(1087,262474420603587145679784525828),(1088,76171182117838041390874820),(1090,119988581118641326698676228),(1094,62128917127235),(1095,136901345706132),(1096,7584186448),(1097,9335097462319832735945),(1098,13154820243),(1099,55531914428469),(1100,6510215199),(1101,1013431975908974737),(1103,62128917282889),(1104,140754200355045),(1105,1008859098927800343),(1106,8389533749),(1108,9445746393866841825433),(1109,1139547611097276600),(1111,896278454763855897),(1112,68727664943149),(1114,47833655009305),(1116,10133643272),(1117,40136872591385),(1118,4501510013224797978668),(1120,8892402629997260054577),(1121,103366442524836),(1124,1153054010858741905),(1126,828761849185280148),(1128,136901815607460),(1129,136901949825174),(1130,9445872504003733766317),(1131,15033311328),(1133,1080925489059143705),(1136,13154623641),(1137,14362091615),(1138,1080973869248602137),(1139,4899151894),(1140,55528894283784),(1141,1080973869248094230),(1142,1107989974287040563),(1143,29139004497928),(1144,15369142405),(1145,1134975281657356313),(1146,1135017065582354457),(1147,8560226109437798293637),(1148,4899151892),(1149,925756),(1150,9999818777),(1152,14647043593583743614985),(1153,454903698095915033),(1156,14430011540),(1158,3557023773),(1159,2048766033420227578026672261546020),(1160,463918595274170393),(1161,7785431311701242953865),(1162,508963389050642505),(1163,1564845),(1164,127558718603397),(1165,117657945956485),(1166,14942159953224739758086),(1167,14430027923),(1168,135254360244374),(1169,8187682863),(1171,56627264954375),(1172,60480052568102),(1174,1121531562515046584),(1176,1107994922089595015),(1177,15034212557),(1179,33551491928950896100589612),(1180,1153060606586691772),(1182,136904701452472),(1183,1153045214363574432),(1184,47833453633555),(1185,463918595274121235),(1187,1324114367955927046),(1189,8389509214),(1190,76473265985268412507922581),(1192,62126568210477),(1193,12818817118),(1198,846777897163571353),(1199,62127306473489),(1200,16107962464),(1201,116011832107030),(1203,1324114368761544740),(1204,68725315715103),(1205,139104395993248),(1207,68727060881502),(1210,8892371100950437871782),(1211,1040432680938946695),(1213,8449437547608159715461),(1215,1107986675551035542),(1217,7583809596),(1218,101159297933335),(1219,62129655570480),(1220,16107307057),(1221,1107986675349635135),(1224,8389320735),(1225,1107986675550830740),(1230,1153060608466002139),(1231,8389509182),(1232,1135017067729715261),(1234,463918595274473497),(1235,140754200363223),(1236,136904768676024),(1240,1153054010859307215),(1244,68727060865077),(1245,16040017982),(1246,6308716575),(1248,62128917282893),(1251,1010193228270035548701096288322),(1252,9445872513350387933409),(1254,3911007010340835852294),(1255,53332488708127),(1258,25994340227052891329839108),(1260,463924093772177430),(1261,6510305309),(1262,6510272591),(1263,14094344349),(1265,9445872508948314439842),(1266,307041168527758110209454997532),(1268,770107),(1269,119989097659022580941733892),(1271,14429888669),(1273,14362222678),(1274,16643981375),(1275,14094344325),(1276,563017031214809165),(1280,1121521664158769324),(1282,138553766846531),(1284,9999425544),(1285,77380587593335930254500013),(1289,11073355784),(1290,7382720599),(1291,307042983687519092713074475052),(1292,60478978252825),(1294,59380406067205),(1300,118210654806173),(1301,598083),(1302,19949194611138482535448580),(1303,6510313503),(1304,1135025313731870844),(1308,68725987065885),(1310,8389091359),(1311,59380540940324),(1312,828724460756123735),(1313,1459210814321369092),(1314,59380540940356),(1317,55531578957860),(1320,2550308869),(1323,876638),(1324,30830043532530256342728708),(1325,14610298741271156064322),(1326,1761476),(1327,1761301),(1328,53332622778385),(1330,136901345706117),(1331,1548401),(1333,8389115933),(1334,925727),(1335,118210990350469),(1338,8523395679379461947524),(1339,7564011834922329342097),(1340,47833654960135),(1341,262472003526792244406432153644),(1342,9298280544712867446968),(1343,16107880534),(1344,1067478469435760772),(1348,77380587539281739475484824),(1349,68727664902197),(1351,1139547610023649464),(1352,563012083211083824),(1353,15235317908),(1354,1139548160853377249),(1356,139104932864184),(1357,1153060609606951141),(1360,9076626844463339307143),(1363,74357424376962982666748038),(1364,6510329933),(1366,828750302635262087),(1368,8412544059460740612228),(1369,1139548160047677613),(1371,68727060865116),(1372,1139547611097530583),(1373,53332153073695),(1375,9335174032860353700024),(1380,17614177713508382658974751463701684228),(1383,1026938368556441637),(1384,15369650377),(1386,1008926177124515936),(1388,68725987041367),(1389,9224480049372071608498),(1390,1720453),(1391,1153054010859307209),(1392,13490167941),(1393,62129185398792),(1394,8389156914),(1396,6510272579),(1398,6778544181),(1399,8560320690527531335812),(1400,15369576596),(1401,125908175888532),(1402,1108003719927685270),(1405,74357203052067294224728214),(1406,1139547610426384585),(1407,55528894382100),(1408,507921),(1409,1121531563320549560),(1410,140754200436967),(1413,136904097587335),(1414,1121531563320606945),(1416,9335137996365948010660),(1420,9335137999112780685444),(1422,14430085321),(1423,14094147737),(1424,14429692057),(1425,140754468626620),(1426,125907571744921),(1427,127008023060630),(1428,125907571515539),(1429,65894242622850078675615876),(1431,8389533725),(1433,7584145475),(1434,7584202832),(1435,15033098307),(1438,609123930094042306626582143049),(1439,14429888665),(1440,15369691337),(1442,1107985025880760470),(1445,968378385436033174),(1446,887310291930628229),(1448,16712007833),(1452,8707908163813707776172),(1453,1153058410315260105),(1454,262472305979671133941301526556),(1455,136901345706141),(1458,1013429776953188487),(1459,563000534513369133),(1461,1121531563320352952),(1464,103915929854108),(1467,125906229338245),(1468,13490135173),(1471,68727060881470),(1472,47834258989081),(1476,828750302635253896),(1477,2535603288958688493228051057180703),(1478,309519165997544756919495245870),(1479,222108462866476),(1481,9261310487124506099878),(1484,10773348927598967717892),(1490,12148048025),(1492,1761413),(1499,1819512527667970077),(1500,40135395934233),(1503,125908712800453),(1504,17181909224),(1505,17181909145),(1506,8389492796),(1507,6641530511650326749316),(1509,1026936177453236356),(1511,828750302903738518),(1513,138004011778248),(1514,563003286044237904),(1516,68723436593188),(1517,67077122302031),(1518,56630956449865),(1519,277331515939669825596911108140),(1521,6778363912),(1523,32040297616812779986280454),(1525,222108932980789),(1526,3221397509),(1528,1747451636101980164),(1529,3557138452),(1531,59926403907592),(1532,62128715710511),(1533,9335137992515777699993),(1541,9297848146915528573052),(1542,1085497268072390852),(1550,1819512527668027438),(1553,725163654659670032),(1559,67077793103919),(1561,490925348289396781),(1562,1819522976518586421),(1563,8187772975),(1566,1116958684795887703),(1567,77380587548294983426785437),(1573,136347495620633),(1576,62129655373872),(1577,1080925489058750487),(1578,70126184003803232857030790),(1579,136347495686231),(1580,74356280539201229489848452),(1581,508963388580765718),(1583,1153054010859167904),(1585,262474421489161483201370275844),(1588,9261387048868261929054),(1589,130298906443829),(1592,483357),(1595,29139474219027),(1596,55528357306373),(1597,5838675975),(1598,1107986674543738931),(1599,103915929772164),(1600,1116958684124225559),(1602,9445872508947844579485),(1603,1040435979876712487),(1605,1153058409911549976),(1614,40135395950599),(1618,8560226109437932413063),(1619,508967235126427693),(1620,51683154124822),(1621,29140413743109),(1623,139104932995303),(1625,140754468757692),(1626,47830433693715),(1628,1116958684124225556),(1630,1117002666803929108),(1632,34156065505706355632316436),(1633,1819516378978689077),(1637,222108462841900),(1646,127008962584740),(1647,1139547611433074913),(1650,6107619350),(1655,16107372568),(1657,32989308690452),(1659,9150292207624044707960),(1664,1116958684124618777),(1665,1117002666804437017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb21c1c9910d6d 0x7cc26284c3032a 0x2d4445081eb02ae 0x2c4268848d0b26) (w 0x7ae15787ae82af 0x55e0b381d702ad 0x1e4c0ebc9910e05 0x191c2e58a7483e7)) (q (w 0x1294253804301ca 0x123426881b70a32 0x8944338ad481cb 0x3945ac81bf0a2e) (w 0xfac05885930636 0x1ca4657848d09a2 0x7ac3c481f30f12 0x3960b38157195e))) (q (q (w 0x1cb20abc6c117d5 0x7c20b3cae10fe6 0x6de1f683fb01a6 0x6dc5a680e11211) (w 0xe120dbc3ed092a 0x213c558422581c6 0x87c130888f065b 0x1c9c1c186c4870b)) (q (w 0x169c11283850396 0x72e07282610b26 0x72c1c2c9b90071 0xa9c4bb872c8397) (w 0x34610f80df01a2 0x1c121f5c2910c6d 0x12563ca848b9322 0x39413180b9036e)))) (q (q (q (w 0x129c0858494894f 0x3940e586c901ca 0xa3419582328397 0x2d7c074832c8657) (w 0xe4196c21f04c2 0x44224ac0e5114a 0xacc5004111807e 0x1492159c05b122e)) (q (w 0x3ac44783fb007e 0x16fc26582b30e5a 0x72c07282610226 0x229401c41cb892a) (w 0x1dbc04541cb8396 0x12562f381f515fa 0xe424a87350f29 0xdc404c81f5017a))) (q (q (w 0x72c1578afd0bce 0x12543ce41cb81ca 0x1c3224ac76f033e 0xa3404b44a79322) (w 0xe424a82af098b 0x4444c944958f6e 0x89413a80eb111e 0xcb426585a70566)) (q (w 0x125413085931532 0x842088c0e50396 0x1e740e5c93d0132 0x11dc06f89930216) (w 0x164c130821f02fa 0x24f447540df8da2 0x1eac110826118a6 0x24f404c40df81be))))) (q (q (q (q (w 0xe426287b68423 0x8443ea811101be 0x13cc237422581ca 0x6de08581b68567) (w 0x6da196c4c50fa9 0x2b7415941b78172 0x23bc377846f8fe6 0xfb40db86d100f2)) (q (w 0x37c01c893d0f1a 0x8943ce80e50222 0xacc1138722844b 0x28bc386447789e6) (w 0x35447786ee892b 0x201c3c683fb00f2 0xfb45d484f30566 0x145e2c5873a89a3))) (q (q (w 0x13443ce81650659 0xe411282630da2 0x44407287b701be 0x1eec273879081bf) (w 0x139c3ca4225914a 0xe4112819f0f02 0x98413180df044b 0x67c36a432d81ca)) (q (w 0x134636486c51372 0x98c06f80e5065a 0x69a196c2610072 0xc72273c60300ca) (w 0x11d218ec473075e 0x112c41b835d1496 0x1f3c273831d088a 0x32405e820b02ca)))) (q (q (q (w 0xe44dc81770182 0x59c28b83fa89cf 0x136413184e70712 0x4a21c4c261017a) (w 0x22943dd41298c06 0x98c1c4879502ca 0x1df21c4c2610072 0x1da43b089b902ca)) (q (w 0x2aec38844e78072 0x1acc0b38075075e 0x1eec42481610ec6 0x98c01c816509b2) (w 0x98401c88a504c2 0x1a7c63b89d480eb 0xefc105811905a6 0x19403688490512))) (q (q (w 0x1d45678795023e 0x37c07284e70712 0xcb4130803904c6 0x98c06f80e509a2) (w 0x208c03ac2610072 0x212c35a432d817a 0x11be1f6846e8713 0x394364832d0712)) (q (w 0x1d4130803904c6 0x21244868704865b 0x12621c4c0390516 0x5dc57f85770c7e) (w 0xe407283890dd2 0xe2603a83ed04c2 0x242429d86990dc5 0x2e41c480bd018e)))))) (q (q (q (q (q (w 0x1d4130803901be 0x1d603a846f065a 0xcb63c289b90f21 0xfb44d48add08ed) (w 0x88401c438980ea 0x134601f8a648933 0xe2406f81130449 0xcb2112c0e50452)) (q (w 0x1c02196c7810132 0xba463544d990e6 0x3742c384010bae 0x9f414586e5163e) (w 0x139e04c86c509b2 0x1dc097814f0d65 0x8c606e823100c6 0x1b54118876311f5))) (q (q (w 0xe2419684e71372 0x89406f80e500ea 0x40c040872c8463 0x53c0e7812f155a) (w 0x2134354408181ba 0xa3438b86e90102 0x1b243ca80990f76 0x89419683bd0462)) (q (w 0x37c07280750712 0x2e92040c075127a 0x1b14068817d0a46 0x2e40e5821f0442) (w 0x1d41c480810072 0x1d606f811101ca 0x1e4c0f982110f5d 0x26a426884768103)))) (q (q (q (w 0x7aa040c08107da 0x6dc3c980991372 0x24f43d180810072 0x1d408880e501be) (w 0x37c04083848173 0x44407280750f46 0x11bc37c86e681a3 0x3443d7819f0f26)) (q (w 0x20401c80b90d8e 0x44403a80e50f46 0x212421f87388103 0x11bc37340b98072) (w 0x67c05c879281a3 0x2e601c89b90f5e 0x1e4c05c828b01a1 0xe44dc87af033e))) (q (q (w 0x1e8c040826304c2 0x39408880df00ea 0x269c26284f480eb 0x3943d18ab90a92) (w 0x13d2040c07509aa 0x1e0c5ad86bf03ae 0x1e4c03a85490b26 0x75c0f540b98102)) (q (w 0x39404087930132 0x1fe2040c0b90666 0x1d4040803909aa 0x1d426a8593161a) (w 0x1e440cf87808103 0x23a40278a588173 0x2c1403a40d180f2 0x22f4183823c81bf))))) (q (q (q (q (w 0x2f6413581388223 0x1f340bb86f50f92 0xd02097c0390b5a 0x47447c80ab0b1a) (w 0x4bc53c87690f66 0x2d420bec0790072 0x72e03a81b789aa 0x98401c84390dfd)) (q (w 0x1d426a87811352 0x32457680d0839f 0x1e40bb811f0182 0xe421c870501a3) (w 0x20407284af0442 0x26a42dd885a83e7 0x73c03a84d503e6 0x1b14068849883e7))) (q (q (w 0x39425781f30f2a 0x1d20e7c1cf0102 0x6dc0e741f38e66 0x35433b41b780ea) (w 0xfb41978add07f6 0x1e401c88ef0de6 0x72c36a80e50442 0x37c2f287910f42)) (q (w 0x6de0db808100ea 0x114c47c80c914b1 0x7cc130803902ee 0x1e4429e807914f2) (w 0x39425787bb0efa 0x1d406f85e509aa 0x12bc0be41cb836e 0x72c03a854901ca)))) (q (q (q (w 0x5f604081b70452 0x1d426a8b510d6d 0x5f60be81cb0872 0x8a40be812f0f09) (w 0x2042a480e5095e 0x4be0e581b700ea 0x4bc0bec86f0071 0x4be03a84d50b26)) (q (w 0x14ec04441b786fe 0x100c190832f09ae 0x13545a880df0102 0x16443d041cb80ea) (w 0x6dc01c80df0bca 0x72e09781cb00ea 0x72c03a84d500d5 0x13542fa406b8102))) (q (q (w 0x73e04081cb00ea 0x25413d81db037d 0x25606a80b30562 0x8404a842d0175) (w 0xf341f085650ac6 0x113418e409587e2 0x282409780810396 0x31a404a834d00c6)) (q (w 0xbe4179818705c2 0x93c128824d0112 0x73c0b48191081e 0x37c2f280e500d6) (w 0x13542d38b51036e 0x11342c9812f00ea 0x1b52035c1cb0102 0x2d4403580818b76))))))) (q (q (q (q (q (q (w 0x179426a81b70072 0xb92035c07501be 0x1d609380d900f6 0x1cb2044c4451951) (w 0x25641187f301ce 0xdc2059cb210dcd 0xeac24240bb824a 0xfbc1fd40bb8176)) (q (w 0x37e071803881ab 0xfbc56d82390bad 0x2d9433540e38b6e 0x2caa072c3d50796) (w 0x8340d3412f802e 0x3ac427831482d3 0x74264418793ee 0x72e55b81ea836f))) (q (q (w 0x2f52010c021036d 0x3a401c41b7888a 0x4be00e812e81d3 0x820e7c5331719) (w 0x18e45f8402187aa 0xa5c61985c683b7 0x84614687fa83e7 0x2092110c2f918a9)) (q (w 0x2efc52e422586c6 0x8e606e88128463 0xbaa126c455070d 0x27bc01c424f85ee) (w 0x29623280a484a3 0x3a13dc3d907a5 0x10ec43642b18896 0x13842f742eb851a)))) (q (q (q (w 0xcb64698038863b 0x11c21a6c2631541 0x318c20643638866 0xe162bc81f286ff) (w 0x15521c3c51b083d 0x1f3a1c4c5351246 0x31c5f943ab800a 0x4f41de820287a7)) (q (w 0xee419f43d58c32 0x2bc20543e18786 0x17e409b864902be 0x27e45488335066e) (w 0x248c61783890a12 0xe7c2d681af0a6a 0x1e4003807100d2 0xf541dc889082bf))) (q (q (w 0xe7c0af8b8d105e 0x58a0afc079000e 0x2bc2bd889109fe 0x80c31a86310bfe) (w 0x24541508409066a 0xd6c1f38457080e 0x1c403485ad02be 0xe2034c079000e)) (q (w 0x96c01c40af854a 0x58e123803882bf 0xe20d7c2610071 0x8a407642038496) (w 0x35e06b803881db 0xe211fc23f0071 0x90401c40eb81d6 0x91e12f80388483))))) (q (q (q (q (w 0xe210fc21f0071 0x60401c417f82fe 0x92e11482668303 0xe20c1c2290305) (w 0x200401c425b8552 0x986461803884bf 0xe2133c8d10071 0x233401c42a5911e)) (q (w 0xcd64c980388553 0xe219bc97f0071 0x277c01c435b92f6 0xf5626580388713) (w 0xe2206c7fd0071 0x2c9401c405b80b6 0x10b659f8038881f 0x2bba21fc94d0071))) (q (q (w 0x29bc01c44458452 0x11de5af80388897 0xe2264c8270071 0x2d1401c44cb9042) (w 0x13565bb803889a3 0xe226bc22916e1 0x8a40b242fb85f6 0x9be114826e82cb)) (q (w 0xe2273c2291511 0x7d401c44f593c6 0x67e114819e83eb 0xe227fc229178d) (w 0x257401c435386a6 0x145e1148c7e8a13 0x22a28cc8950071 0x2c401c408b8452)))) (q (q (q (w 0xe9e1d380388163 0xea0a2c2290289 0x9dc01c403b8452 0xf6e11483da84ef) (w 0xe2139c2730071 0x28a401c423b8476 0xc5618a80388a47 0xe2292cba50071)) (q (w 0x104c01c4085810a 0x2e611480b88827 0xe2071c0e30071 0x8a41274039830e) (w 0x122429684b4830f 0x93e0648caa8453 0x8225ac0dd01a9 0x162c57940218796))) (q (q (w 0xd3c02c84cb074e 0xfaa1a2c519068a 0x2b8467b43a78506 0x38428b84aa8797) (w 0xfae1fc84010b16 0x32d228bc0e111e1 0x18c463d85f9123a 0x1f3431e82bb171e)) (q (w 0x32d2294c2cf051e 0x1de40fb452b817e 0x2b8437845338a56 0x2c74289453d8ef6) (w 0x5ac34e4513803e 0xb043ef88730886 0x297423f82e08a8b 0x9d42a286770bd2)))))) (q (q (q (q (q (w 0x121c2ce8ba90dfa 0x11fe58e851307da 0x2f12289c5ad1715 0x5c414b81a1038a) (w 0x2ea458c8a5c8a8b 0x1c4220fc47f083e 0x2745df4559800a 0x2761f68a5d15ea)) (q (w 0x1262041c3af0105 0x5c45fb455b8162 0x143e1bd850e8ac3 0x1c022b2c26b0c31) (w 0x1e843ce8b7f0582 0x1e5c5e185e70bd6 0x1c022b9c79f00d6 0x5743cf458d921a))) (q (q (w 0x164c536879c8b27 0x238c42145938f42 0x15ce2c985730f26 0x1c022c9c52d1669) (w 0x87c0b145738ae6 0x136613e84d882c7 0x143a0b1c0df02c6 0x6b45ec85b102ee)) (q (w 0x169e01986f08a1f 0xd1c18f81bb15e1 0xbdc594816d1226 0x13042c082728377) (w 0x134c1f681bb0662 0x244c17b8347069e 0xb3a139cb2902da 0x17412e82b70ec6)))) (q (q (q (w 0xec47085210662 0x4bc19884c104e6 0xd3c1a384d30376 0x162c2c7858105ee) (w 0x5b448983ed07de 0xa6447d41bb9652 0x5e1d0801684e7 0x1acc3d780a70e21)) (q (w 0x1122053c7a10faa 0xa54119876b0aee 0x1eac37387a70532 0x112400143318f4a) (w 0x8cc0b881750aee 0x7f42984233846e 0x170c3e88b8c83fb 0xdb41e7812e869f))) (q (q (w 0x6dc10686190d2e 0x1f6c0fe834f0aae 0xa6414382970dca 0x1bbc1d783e50466) (w 0xcc425882eb0dd6 0x10d440541b7875e 0x8cc0fe828508ea 0x1bcc3d782950fb6)) (q (w 0x1f3c3d087d50f8a 0x13742698045036e 0x61c47082e5017a 0x1c17b8b7915e2) (w 0xebc1f683e50226 0xfbc0b681bb01ca 0x224c00b40e59652 0x5e2c5834b088a))))) (q (q (q (q (w 0xe040c3c3eb0bad 0x6de1f78587025e 0x1a920c3c587030d 0x7f6002879d0e6e) (w 0x7f43e987370d61 0x6dc1e7818709fa 0x39400b84df09ba 0xebc48983ed05ee)) (q (w 0x2ca41f7816d0376 0x3961238162802f 0x5e5688017081d 0x162c1f8891901d9) (w 0x5c17b83f90802 0x9e4222416389ba 0x58c26e82f707f2 0x741e6830882c7))) (q (q (w 0x14640b687be803b 0x8120c3c2f702c6 0x103200ec01d07ae 0x61a0dbc2fb0b16) (w 0x58c0db82f7003a 0x7617b883109ba 0x4be1f883ef025d 0x1e640b1c24d0e01)) (q (w 0x15c1258258830f 0x59c2c0858f00aa 0x743e982f707f2 0x3a420041b7802e) (w 0x23ba0dbc2f7036e 0x1b4c0db86f100c6 0xadc58041bb802e 0x87c568858104ba)))) (q (q (q (w 0x1f402a80570d62 0x5c01a80ed04ea 0x261a01ac01d036e 0xd4200405589fa) (w 0x6ec28c403585ee 0x9d201ac2f7006a 0x74327844b01ae 0x16042c78c58836f)) (q (w 0x14641a38ad10072 0xbdc0b683910042 0xfe201cc035003a 0xbdc02e805f1072) (w 0x174265840080bb 0x1f5a02ec2f702da 0x82c24f842310c6 0x8aa02fc2610fa6))) (q (q (w 0x299c02f40cd819a 0x10041a580e90de2 0xe401a82f700ba 0x6da01cc01d0fa6) (w 0x7dc066405d890e 0x1bc408c812301e6 0x1f2c3bc80bd01d2 0x2d043cf80170da6)) (q (w 0x102202fc01d0fa6 0x2d043cf83e5187a 0x1e7c640805f15e6 0x17e00b86d31682) (w 0x4bc2908b2f0fad 0x132c18f86f10956 0xd1c2c580e90482 0xe440108ad115e2)))))))) (q (q (q (q (q (q (q (w 0x5b401c805f0f5a 0xd400e87d305ee 0x1f5c14687e88073 0x14f201dc03b0a42) (w 0xec097831f0c56 0x1f4c568858b07e2 0xe4401083470072 0xbdc01a801d0f5a)) (q (w 0xbd418288688077 0xbdc24684d31102 0x2d043cf801d006a 0xd600b86d30076) (w 0x1de41e480250251 0x1c3c07b844f0f96 0x1e7c00e87d30fae 0x5c369803b1682))) (q (q (w 0xe40e980350f86 0x2d043cf80170da6 0xe40648118804b 0x1b4c64080170da6) (w 0x1b408f4035802e 0xd45a0879e80bf 0x11342968642806b 0x318c1dd8aba819b)) (q (w 0x1c3c22787e50a22 0xec01a87cb0112 0x5943e1801d0fa6 0xe45a0879f004a) (w 0x1e7c64080170da6 0x9600b86d31682 0xdbc183813d10b9 0x286422f82c50586)))) (q (q (q (w 0xd64b484591222 0x159201dc17f0405 0x10dc21981c50362 0x1fec5458c3705aa) (w 0xd8a044c5ad051a 0x15dc1164123888e 0x5341c78a388253 0x10ec2e485af08ea)) (q (w 0x5364998bca827b 0x1f9a0b2c59716b5 0x165c35f417f81ee 0x5f62cb817c8377) (w 0x2fe20e2c27f19e5 0x2a416741d3857e 0x116c230835c8153 0x248c0ef84f683fb))) (q (q (w 0x81605e820283bf 0x19042ea893917a5 0x10043bb8412841b 0x149406f825f109e) (w 0x8b630182ee8457 0x1572119c0870131 0xafc53d42418e8e 0x2dfc4b789f9015a)) (q (w 0x9662d688b10a5a 0xa212fc3830da9 0xe62014c65b0cc6 0x27e04f853708ba) (w 0x97a13cc7c9171d 0x944362425f800a 0xa4c14686b504be 0x1ad2142c2b7059e))))) (q (q (q (q (w 0x165c66f429594d6 0x83413e809685d7 0x1e5454c81af05df 0x179417584db09c2) (w 0x21cc49389d485d7 0x32403587970ec2 0x1e0403c811f0182 0x136c24c8acf09c2)) (q (w 0x1e4c2cf85730d8a 0x1444ea42f585d6 0x1e0417a88e685f7 0x167c2b986c509c2) (w 0x9f411185d885eb 0x12642448acf05ea 0x1ac3cb84db0f2a 0x1b1417587930bca))) (q (q (w 0x2f02111c59f0ae6 0x902111c2230bca 0x88c53f42eb924e 0x16c36d832c8447) (w 0x17a426c881a80b7 0xc1e4dd856c85eb 0x1c040a8890d0dc9 0xc26392896b0456)) (q (w 0x4e2196c10b09a1 0xdcc1c543318736 0xafc16489870aaa 0xb2629684171252) (w 0xb3c1e981e10005 0x47c08c82d5008e 0x2382023c0c70516 0x40c08380230eee)))) (q (q (q (w 0x78600286e48047 0xd2e28583c31489 0x13ca1a7c47f0dfd 0x21c41a743819752) (w 0xadc1c0825d0312 0x16742a4821f05a6 0x71c16443818416 0x82c16982690342)) (q (w 0x4640c082048343 0x6245a580ef09e6 0x9f416982b70342 0x12642ad870711f6) (w 0x100c1c087030416 0x29020c0c549043e 0x2a64383870311c6 0x14387806b035e))) (q (q (w 0x60638881810e02 0x12643808a8f0e05 0x6bc2d18abf0132 0x23e41a741a18b2e) (w 0x1c3c002870114be 0x1c440c0870d0342 0x23e400e86fe840b 0x1c0c164c0050932)) (q (w 0x1c340d0870f040a 0x1bf21c0c7110302 0xcd41ad810f021a 0x1c0c24c8381017a) (w 0x1c042ce821f040a 0x1c340d0870f000a 0x1c02102c7110302 0x684387800514be)))))) (q (q (q (q (q (w 0x107c11f882286b7 0x8141ad82c90e06 0x68438780050e02 0x60638881810e1a) (w 0x10647c80c50081 0x316231846506d5 0x68627e816b1789 0x31445d83050b05)) (q (w 0xb840ce82e905fa 0x10c2062c47f0ce6 0x832102c2e102d6 0x8143a185e90e26) (w 0xb8413a847f018a 0x11ac01a86f6818b 0x269433f4035833a 0x19a401a4205833a))) (q (q (w 0x26433b836d05ae 0x19ec17982fd0ce6 0x81201ac2e1018a 0xb841748275099e) (w 0x31438f867a8133 0x59439f420585c2 0x8143a185e9000a 0x31433d82750606)) (q (w 0x19da01ac2e1006a 0x136c58887310342 0xb841c982e704ea 0x12dc39841a1806a) (w 0x1433b816b0132 0x266170816d0ce6 0x19ec04c81a10e7d 0xd601a82e1018a)))) (q (q (q (w 0x26613581230bd9 0xb5c334824d0ded 0xd601a868f05c2 0x243413840c594ba) (w 0xf7401041238516 0x5ae03586b88043 0x211a06cc14f01b1 0x165c1a6416d86be)) (q (w 0x8162768bde8343 0x2d2135c06b13e9 0x13b404640b5816e 0x2de0f181de811b) (w 0xf20e7c535039d 0x16b461b40138026 0x1d60a78074807b 0x27a05dc0bb1531))) (q (q (w 0x11fc045409f8622 0x12624480488117 0x77e14b85611789 0x60a138c433139d) (w 0x75625284a903aa 0x44c01a819d0f7d 0x87c1238508833b 0xd4304840084eb)) (q (w 0x31433d819d0d12 0x31663d8240806b 0xa5e03589110f89 0x5dc164c45305d5) (w 0x17bc00e87bb05af 0xa5c3c885a102fa 0xabc3e7877d0b2e 0x1f54270806b0f8a))))) (q (q (q (q (w 0x9c11a42978f22 0x11a013c0c90236 0x11e063828b0d26 0x1e7a110c0110441) (w 0xf2a0bfc78f02fe 0x8d61f683fb090e 0x2042170c64d02a5 0x41c01a42e780c6)) (q (w 0xd2083cb89025a 0xd2083c10704a6 0x6440ca81bf0266 0x4064876a825b) (w 0x1e41f04133850e 0x195c61a41918b5a 0x1c2435b84570322 0xe7c00287110df6))) (q (q (w 0x4cc30c41918dfe 0x4ce2d688451592 0xe7c09985051515 0xcfa099c2a10b5a) (w 0x32411b854b0062 0x24042fc828d1516 0x3e44f488450c62 0xa84288813319ca)) (q (w 0x1bfc2d681911296 0x1adc38887090df6 0x4ce4c88031800a 0x240c8c0050da9) (w 0x2f9a018c0310266 0x8f403481a5061a 0x199415d820b0a0a 0xa340c78a8b007a)))) (q (q (q (w 0x1438887090b5a 0x17fc03881a480d3 0x3f460e828917ce 0x74c105898301f6) (w 0x295c22f82c1107e 0x1c034845f137a 0x1e42034c0310226 0x1a437f80051322)) (q (w 0x2454002879080d3 0x962038c52d1296 0x117c00287110e12 0xc4089800700e2) (w 0x2bd4124403180d2 0x1a62ce83ed1242 0xd2038c28912a1 0x3ee56e83fb01a6))) (q (q (w 0x3f65dc86170459 0x4ce22585190d1d 0x123c11386070261 0x14ec20a868f1242) (w 0x1ca417c82f30c8e 0x74e1f684870b3a 0xd2034c10b00d1 0x8b62c783f10342)) (q (w 0x1cba11bcadd09fd 0x137c49683450afe 0x74c099423d85ee 0x110c0c4882a8267) (w 0x74e29684fb0596 0x135406f822d07f5 0x316433a80348493 0x3ac01f82a484a7))))))) (q (q (q (q (q (q (w 0x121c0db8132807f 0x2bec585413387da 0x1a841f68595021e 0x39c01a41b78bca) (w 0x2a9a150c8230fe6 0x7bc0cb42cb87da 0x89c086869104ae 0x1ac09087a4832f)) (q (w 0x98c40b84e10f56 0x6660cc87a48243 0x486090878300d6 0x1c0c4c8815d0f5d) (w 0x75c3d741218242 0x4843d681d78a9a 0x100c0eb41218806 0x7be1438cf283af))) (q (q (w 0x89e20583950811 0x95e15f8539133d 0xfe2179c9431201 0xbe626f82f7088a) (w 0xd440e80b50261 0xfb42438b1d1046 0x4c6035848f0e52 0x1ffc4a5815b0971)) (q (w 0x16b424489370bbe 0x14340bd849682b7 0xc6c07180c282f7 0x14540de848d099e) (w 0x11944d840c38b32 0x282c10a856c81c7 0x10c0c142158a8e 0x15b2188c8d5061b)))) (q (q (q (w 0x215a19fc3d90a3e 0xd16241893f18be 0xd3634f85ff06a1 0x1dc2090c1210f25) (w 0xac37543518842 0x7bc102832a86b7 0xd7e09086c68657 0xf120c6c18d1939)) (q (w 0x2bc01d436b98a2 0x1b5459786b48077 0xdb621b89c0815f 0xa1c0c29111f5) (w 0x3c403785ff183a 0x2fcc08c811f01ea 0x464078834c8007 0x3d403780f197e6))) (q (q (w 0x4f2037c119023e 0x6c01a413d8526 0x41200ac01f002a 0x2342d8401b81ce) (w 0x1a5447c401f835a 0xaf41d340e780f2 0x195c1aa82d505a6 0x9c451e83b106ba)) (q (w 0x2bc36842719082 0x386070819c815f 0x2f9a059c28b0165 0x9a40e381e510fe) (w 0x21c45dc82d317da 0x67647c820b11f6 0x18620e3c3bd0b25 0x8120f2c9370692))))) (q (q (q (q (w 0xe5a15ec2b910be 0x5d4046864b05e2 0x143c5ec885f0d02 0x6b410c85b1050e) (w 0x23621984370b5a 0x7920bac10b0d6d 0x14dc2f141a98352 0x7043c741ad88a2)) (q (w 0x78e0f181388383 0x79618c85cf0ca1 0x2d0442b848f0169 0x3b41658af5163a) (w 0x2d61f684ff07b6 0x1f5c076c4390e1d 0xc6c0b687728433 0x2f421c82da82db))) (q (q (w 0x197c38242db9046 0x2d0417484390e0e 0x3b416d806b14ba 0x1bac06e86ca85b7) (w 0x10e406d86b68633 0x36e21d82db1046 0x1104333835510f1 0xd261db847285b7)) (q (w 0x17c42748cb30985 0x21e40f18404869b 0x11ac1a6854903c7 0x9fc144827d0f86) (w 0x30fc266434d90e6 0xd340b6848d0be2 0x543e1859908d6 0x107423383a9064e)))) (q (q (q (w 0x9fc1a482db06ae 0x1bc43e5846b10e6 0x36c3eb84430f86 0x1bc411a870f0f1e) (w 0xd5c53681e282db 0xa2413f834905b6 0x1f2c06d845510e6 0x1f0c0b686850f1e)) (q (w 0x91429f416d8e1e 0x78e22a82c1035a 0x36c3bc87cb0e1e 0x31c65e416d82da) (w 0x208c11b8b26846b 0x4ec1f68113046a 0x1ee419483f8846b 0x8d43e18cbd004a))) (q (q (w 0x961f6816d018e 0x943698b210b4d 0x23e431d8318804b 0x1e1c0358823017a) (w 0x2520b6c02500d6 0x1baa11ac3ed090e 0xba43d882350766 0x1ac3e08a5d1682)) (q (w 0xb1a0b6c02502da 0x297456e89a709b6 0xab42f283ed0536 0x11ac3e2816d002a) (w 0x5b6012806b01b6 0x1ada11ac04f0481 0x82c43c86ff11f2 0x1c3211bc3ed090e)))))) (q (q (q (q (q (w 0x8dc3e3877503c6 0x4ec4118b2108f6 0x21e431586d6846f 0x8dc163c2650416) (w 0x8de0b680db14be 0x1614588830d0949 0xca452e42db9536 0xab40db82a0861b)) (q (w 0x1f3c0f187108633 0x4ec23583190efa 0x36c012816d046e 0xca626d8ab883c7) (w 0xfb44118add0169 0x1eea1a4c59500d6 0xc341a4815d097e 0x5b401280db03c6))) (q (q (w 0x145416d4025846e 0x107a06dc5e509b6 0x1e8c41183450286 0x32140da80db061a) (w 0x1e920b6c0150bca 0x1ac0b6802b8056 0x8c41d2867482db 0x1ac4d384e5133a)) (q (w 0x78e2f38960836b 0x165423f8b410261 0x6d2098c3ed15ba 0x208c23d813103c6) (w 0x940b680150536 0x5b614682fe8263 0x5b427888730e09 0x208c05e8849051a)))) (q (q (q (w 0x21cc383416d851a 0x110c146825512de 0x540f5806b0536 0x4c40b6c1eb02da) (w 0x98c0e94131804a 0x640cb41b58216 0xcfa00cc59500d6 0x16e40df854702aa)) (q (w 0xe1c54a84d7042a 0x29442b851b07b2 0x5420d85e700d6 0x6fe0988348814b) (w 0xb044c184bf0f55 0x1e9432f87a30e06 0x297417480b300d6 0x11fc5df80ba8167))) (q (q (w 0x179c454841b14ba 0x29605280bb951e 0x1eda0e9c5eb1785 0x118c1748bbf0cbe) (w 0x5414d8a5d08ca 0x11e40b5810683c7 0xfb414d8add08fe 0x545e1810b04c6)) (q (w 0x74c0f18b7f056e 0x118c5df87b0820f 0xa6c52e89b908ca 0x7ac0e981070f82) (w 0x54059806b014a 0x2960128131037e 0x107c2f481430689 0x1fcc15980b39046))))) (q (q (q (q (w 0x2943d683ed1752 0x7a43874107804a 0x1f4c5d483ed06ea 0x2cc08381318f86) (w 0x86405280250f5a 0x245c1374025814a 0x18940718856820f 0x169a071c5e904f6)) (q (w 0x2d2012c0a5004a 0x208c1fc8add0a76 0x29600a859d07da 0x5ae23184650461) (w 0x28ba0dfc0150535 0x48a0e9c70f004a 0x74c3d64123818e 0x78e00a875e83a7))) (q (q (w 0x29d20f4c01505c9 0x5430e4215802a 0x8de00a84f48433 0xb7a12ac0150c8d) (w 0x540f8426f802a 0x9ee00a853a83e3 0x1d20aac01502a9 0x541ce4075802a)) (q (w 0x8e00a80228537 0x94a115c0150455 0x5411e4253802a 0x5600a812c847b) (w 0x2ea43f982b30261 0x38a096c5a707da 0x2cc0e940e382d6 0xa3401287fa8263)))) (q (q (q (w 0x4b42d381310fae 0x12f41fa8074825b 0x62c05b81a48263 0x1654457892083a7) (w 0x2f40d983fc8567 0x1e415980ef0236 0x6ce24a83ed077a 0x1b4403581c70d95)) (q (w 0x6ce09680250366 0x1e3410588790dfd 0x7aa0d9c1b3038f 0x5ac13742b38422) (w 0xfb44b083fb1752 0x1e8a137c12d0366 0xb6e03c87ab15c6 0x139416d8cdf0565))) (q (q (w 0x6cc2ca802504de 0x6fa137c12d00d6 0x72a0dfc6c702d6 0x1b1c0df86c90116) (w 0x6cc012826f0da2 0x1baa045c1c7025a 0x12742eb41b38c76 0x8c42c481071062)) (q (w 0x13942f78931163e 0x2f0c034892115ea 0x42c13181b916a2 0x1a6035859507da) (w 0x2ee05d8211055d 0x1a2083c16b10b1 0x94096808b0176 0x121c04a86d680d3))))))))) (q (q (q (q (q (q (q (q (w 0x21e438286f907da 0x2d0443c86b70416 0xa84132408b8416 0x22c03483ed090e) (w 0x1ac24d408b80d2 0x256096808b036a 0x1bbc0a7813f0d5d 0x98c084870d121a)) (q (w 0x4b4034808b012a 0x22e517871080d3 0x239c1ac40958422 0x6dc18c82cb01de) (w 0x11ac034859500d6 0x9404a40bb825a 0xc6437340958176 0xd2205dc069025a))) (q (q (w 0x23bc05d81098166 0x1e4159812d00d2 0xaca05dc12d004a 0x1a405d87830212) (w 0x25604a8025025a 0xb2a05dc16d0259 0x1ad40db890d02ea 0x1a42ca806b0632)) (q (w 0x204235812d012a 0x42405d4081812a 0x1a404a80810d8e 0x1fcc01a4081825a) (w 0x1c4448686f30832 0xab410883ed090e 0x4b40348081004a 0x2164008814c804b)))) (q (q (q (w 0x12fc03583ed0372 0x2c0c09283fa8103 0xfb42ca85eb068a 0x13845a840818102) (w 0x1a40128081012b 0x7dc32d4025825a 0xc5c032805280d3 0x1960bf870e80a7)) (q (w 0xedc1ae84c711f1 0x113453c847317ba 0x315c3cf40818562 0x19436940bb804a) (w 0x1e7c3eb819f0f86 0x171a032c0bb004a 0x2ee2d687fb0fee 0x1b4a032c0ed00c9))) (q (q (w 0x3b6012879f1972 0x426060817705d5 0x1f2c3bc819f0f86 0x194076801d0f72) (w 0x1b4c012879f03b2 0x3b61f987d680cb 0x196012879f00ca 0x1c3a069c0d301c1)) (q (w 0x1840f440e18ae2 0xffc54983f1025e 0x540de82330606 0x5243bf80910306) (w 0x53c53b8339028e 0x166c387813f0d62 0x3743cf827d03b2 0x94005828d0fae))))) (q (q (q (q (w 0x2e03280330de2 0x1e3c00580e10f85 0x3292005c0250f3e 0xc7c2f885630abe) (w 0x4bc0f48b230fba 0x1fcc57082390b0e 0x1f5c378827d163e 0x1c3c21c890d10e6)) (q (w 0x56005846b00ca 0x8c3f9807507f5 0x54409d83670026 0x1fa009c0dd11c2) (w 0x2b843f980dd0efe 0x19400585a702a2 0x3b2019c0150f5a 0x19401985a717f6))) (q (q (w 0x1e7c00580150f5a 0xef455d400b804a 0x29043c640158e0e 0x1b5400b87ba8067) (w 0x1962b986c480c3 0x1e7203fc9910e0d 0x88c3d04091894e 0x3b645a870681c3)) (q (w 0x25a00ac06b0029 0x69c03685ff1986 0x1143de876d0416 0x1ec40bb845302ce) (w 0x543c38ae105f2 0x1a5200ac0cd00d6 0x2ba41058cc1022a 0xb1c00a844d14ae)))) (q (q (q (w 0x56005802501c2 0x1e92066cae105f1 0x1e8a092c06b18b6 0x4943c180cd0196) (w 0x1e9407087650416 0x228c005802500d6 0x9407082c7002a 0x1ac24040158016)) (q (w 0x8b458f40cb8016 0x1bfc57086b701ba 0x2c10582c710f2 0x38406581ed002a) (w 0x9400a835f0016 0xfec570822c802b 0x14fc23840cb81ba 0x33416b87b6824b))) (q (q (w 0x1f1c3ba80810f1a 0x384163806b0f82 0x543d580250016 0x8b428b84e4819b) (w 0x3740358b510196 0x5406686d1163e 0x139a00ac00b058e 0xd944ce81430746)) (q (w 0x1542ec40cb8bce 0x89401084850286 0x165c66f80cb09ca 0x1ac235802b0416) (w 0xabc1b881130bce 0xae00582c7002a 0x337c06587350f6d 0xdc405e802b0b2e)))))) (q (q (q (q (q (w 0x2c15785e7058e 0x1b22015c113002a 0x165c66f80cb0e6a 0x179c1b880bd01ba) (w 0x2c00a802b055e 0xae4528015858e 0x5401580250121 0x2c2c880e0802b)) (q (w 0x3041bf402b804a 0x10dc1b181190192 0x1e0a048c44d0db2 0x7ac2f28a99101e) (w 0x1ac076802a8197 0x1fc3e240cd8016 0x1ac06687870d7e 0xac0058597002a))) (q (q (w 0x176415580da80ff 0x5428a800b0bca 0x2ba452b8080819b 0x165c1e04081889a) (w 0x3e412040db8bca 0x4be473812d81e6 0xaa0a1c03d0ed5 0xb644d2412f825e)) (q (w 0x17ac1e041478056 0x4bc3d384690f66 0x541858081028e 0x1fc015800b0b2e) (w 0x4be14585288103 0x1afc3c280cd0dc5 0x3360058597002a 0x1cd2048c12d0121)))) (q (q (q (w 0x542f280cd0212 0x4bc040807f0016 0xa5c38840cd8056 0x15240058091019a) (w 0xac040807f002a 0xac2268ae914ae 0x136c17787848057 0x542f286bf085e)) (q (w 0xac040800b0b2e 0x136c586878280ff 0x17ac5ad4091803a 0x24604887850f46) (w 0x542cb8081098a 0x2c015807f03d6 0x1fe3da82e08057 0x9401589d900c9))) (q (q (w 0xfec2f28b228103 0x21cc06e87c504fa 0x1b2c38381b30872 0xac00a800b00d6) (w 0x1942b886b6819b 0x42606680250056 0x4b6005815d0029 0xac03285710e21)) (q (w 0x98c5e7412f804a 0x28e407786d71846 0x4b409784390102 0x11340668a610212) (w 0x9401580650016 0x1b0c00e86c880cb 0x1b0c0dd86d48103 0x33600580150056))))) (q (q (q (q (w 0x1e42084c065025a 0x2c0668109012a 0x16ea04ac065002a 0x13843c240cd8056) (w 0x33404b8b5109b6 0x540058095051a 0x17ac4e4406580ca 0x33604b86c8812b)) (q (w 0x254106827d0056 0x2c19980150bd6 0x542f581eb1786 0x94015835f0016) (w 0x168426d80cc812b 0x542f5828d0b2e 0x2545e1800b0056 0xd7c00580150bd6))) (q (q (w 0x256012802b00ca 0x2f0c066c1650d85 0x1941af85eb012a 0x5400580250056) (w 0x560e18ca68017 0x114432983770095 0x21dc43a8beb02ae 0x9644683bd113e)) (q (w 0x943ba824d0e19 0x55a012c33303f6 0x227c43a841106f6 0x159c126870d0a5a) (w 0x96012833303f6 0x32406088850c61 0x1bc038827f03fe 0x1c0c160887310f2)))) (q (q (q (w 0x943d587650f4e 0xae12686b6804b 0x1b1c025c6cd000e 0x1440f24025804a) (w 0xba445d8159071a 0x23e408e80bd1212 0x1403c83330eaa 0x1f12032c00b0a9a)) (q (w 0x784379406f8a86 0x3bc1828920812b 0x2f4174811b1176 0x166403c882314ba) (w 0x39e10580e68213 0xcea018c3330061 0x46e0ed865b13d6 0x1f0203fc11500fd))) (q (q (w 0x1f1c02386ef08de 0x1e7208ac0e70eea 0x456073811511b6 0x1c3443c80b70005) (w 0x1f1c08a879d14be 0x267a001c0e70eea 0x72449b8619026e 0xc2c04f8bdd053e)) (q (w 0x2d9c0ad412d83de 0x2d7408d85790976 0x32406382f30e16 0xa7c096865b06ba) (w 0x250c185809f17ba 0x11ac00180050faa 0x39c3e38775004a 0x1ada001c00b022a))))))) (q (q (q (q (q (q (w 0x1b2c23786b5121a 0x272012c0030d8a 0x167452e8ba904aa 0x39e00186b6818f) (w 0x2c01280310da1 0x62c31b40258006 0xb040fe8071082e 0x2b41dc80e7107a)) (q (w 0x1b44003852d166a 0xe00180250d9a 0x963e2812306b5 0xc608e82fb0675) (w 0x1c63be824d0e21 0x1e4c073c76102c5 0x3041788030822b 0x1d1c05080318c96))) (q (q (w 0x1d54126834111f2 0x12443de80790666 0x5dc22982348237 0x1d5408d87b11206) (w 0x1e9208dc7bd0666 0xccc3aa811b004a 0x6241828974804b 0x5bc17481a31176)) (q (w 0x1e428a81bd181a 0x28406880308237 0x9341a088f90e8e 0x28c03c83330eaa) (w 0x9403280030236 0x2acc1828b928063 0x60c45d818903a2 0x5bc02182e90346)))) (q (q (q (w 0x14540de84cf181a 0x1e52032c079091a 0xc403280a181a2 0x282018c0250006) (w 0x94018810905ea 0xf1c04540258006 0x56420e838d076e 0x7541748bbf1176)) (q (w 0xc6c24684cf0036 0x1f143e787550006 0x1e843d788510de6 0x1eea00dc333004a) (w 0x9400d803181a2 0x1e445c809c8037 0xc43d085990f42 0x6e01287c50036))) (q (q (w 0x2c00d800511e5 0x1a1c52d84268037 0x248c0f381a4804b 0x23425d40318b5a) (w 0xaec068820480cb 0x2a2c0c787fb06f6 0x1e40ef8031051a 0xc2a483330eaa)) (q (w 0x1e9a00dc01b0b5a 0x12ea018c4ef0dea 0x2d2045c5b10fee 0x22a046c0b31752) (w 0xa1c4de82e308c2 0xc3c02481528117 0x18c432585ff1202 0x17fc18781528093))))) (q (q (q (q (w 0x12431a40a18c96 0x28e00287ae8093 0x17cc325806702a5 0x282033c61f0c42) (w 0x1d5443f86351206 0x30406480790666 0x2ce13f821c8143 0x2840b882011771)) (q (w 0x1e40e983bf0166 0x195a00dc01b11f2 0x1a2c4ed86c1001e 0x1b1c00d804a801f) (w 0x2ce01586c68143 0x2d62d68a7b0221 0x1862046c08d1045 0x2f6c21980c98362))) (q (q (w 0x22c28940d18b5a 0x1c35b82c1121a 0xa343fd837b0d9a 0xdec06885ad1516) (w 0x5ea045c7fb1516 0x23405940d18912 0x12bc36680070006 0xe14432408d8b3a)) (q (w 0xc4460641098b5a 0x123426781bd0a2a 0x50441141118bd2 0xc2f481110d92) (w 0x6c36a80a10036 0x5d447682bc8143 0xadc16082bb06f6 0x81c54587fb007a)))) (q (q (q (w 0x15242cf824b051a 0x166436680070006 0x2c36580a10b5a 0x6c04680a18036) (w 0x23600d86c50daa 0x1c14682570115 0x2342d680a10d9a 0xb32045c01b0d8a)) (q (w 0x6c100828910fa 0xdec05a408b8116 0x2f143fd803d0576 0x85c643408d840e) (w 0x2340f982b70a8a 0xa3412585ad040e 0xc2a4859f0d96 0x6c0c886cd000e))) (q (q (w 0x18d2046c00b0116 0x1862032c12b00ca 0xa400f807703a6 0x2f640ad401f853e) (w 0x195c032801f02ee 0xc2c5ee809f053e 0x42403b8028803f 0xa7c00f80d103be)) (q (w 0x7e1858bdd013e 0x1b340458191011a 0xc2a4801b000e 0xdac2ab40038016) (w 0x271c2a8401b8716 0x2b431b838b02ae 0x19623786e28053 0x1e3203bc003069d)))))) (q (q (q (q (q (w 0x21cc03b408b88fe 0x1e8203bc41f04fa 0x1fcc052408d875a 0xfb45d48487006a) (w 0x29600187870143 0xc3c1807700c9 0x19412686fe80cb 0xc3ae83bf008e)) (q (w 0x9ec1fc4065814a 0x196052806507da 0x17ec44c80830d65 0x3bc51887af0e22) (w 0x1f141908b2708fe 0x19600180650f22 0x3c203bc761030d 0x1c0463e879d049e))) (q (q (w 0xf7c10784430bd2 0x166c0b086a50a5e 0x1fcc01a8195008a 0x1e6402386e515c2) (w 0x30412040838ec2 0x1fcc01a80450106 0x1e6402386e515c2 0x92c03b87930ec2)) (q (w 0x67c00180b90b3e 0x1de005806500de 0x20e22685110189 0x19603280770119) (w 0xa203bc3ab0f31 0xa241dd83b50452 0x82c29688fb0aaa 0x1bfa014c3410ca6)))) (q (q (q (w 0xefc12680030142 0x2940508754814b 0x5dc00e854e8143 0xa416487810f3a) (w 0x2c1df87cd0106 0xa438a87608053 0x194001800b0142 0x62c15f86108053)) (q (w 0xbd43ce40838a72 0x1d82052c0050143 0x1c543ae876508fe 0x65c01a40b58016) (w 0x167424386e70832 0x12bc3c1804707da 0x30606387848173 0xefc05c847f061a))) (q (q (w 0xdcc00d40b9816a 0x82c29689870aaa 0x6e2a7854d014a 0x45c0d2898505a5) (w 0x198400d80730412 0xefc5f981c50c6a 0x6e00580b90106 0x153c00d80bd15e1)) (q (w 0x6e00580b9084a 0xde427c846d01f9 0x197c4938453147e 0x20c05a801b02ee) (w 0x194014859f0496 0x1c200dc0030016 0x19600d80298f9e 0x1ebc3c8847f0119))))) (q (q (q (q (w 0x6e00d80650006 0xad421c86fb0111 0x2ba4018808880cb 0x10dc33e407188d6) (w 0x9e3f8802680e7 0xc5a044c47f0e01 0xf9c672840701f2 0x962046c35708ae)) (q (w 0x2962a482b50ace 0x1c140c7871b04f1 0x26442d682b50df6 0xa343fd8bc506f6) (w 0xd4205ac0bd15e2 0x1c1405d84890252 0xba415a828d0df6 0x2e605e8af10802))) (q (q (w 0xc21c80890dfd 0x19438140898036 0x6c044828d10e6 0x226146814280cb) (w 0x2e205dc1c90655 0xdec05d80b5013e 0x1fec545803d008e 0x11ac2d684c5051a)) (q (w 0x21142758088808f 0x29405a40b98b5a 0x11e02380b908d6 0x123426988f703a9) (w 0x84599876d19ba 0x7417b83910eea 0x11c052caed0ed2 0x8bc5e240478e12)))) (q (q (q (w 0x13ac21381cf00a6 0x194c2ff868d0626 0xae431a86370126 0xb0c1628a5706de) (w 0x286401387f107d2 0x2e044b4845f08b2 0x16b4052804701ee 0x13ac0e48088804f)) (q (w 0xdec38d8340808f 0x16b414687fb1516 0x19401386fe80a7 0x19400480030036) (w 0x11e0188046804f 0x11c038803100a5 0x6c0328027166e 0x6c23f86c28037))) (q (q (w 0x1c12640038006 0x6c00186c70d9a 0xe00d86c50d6e 0xc005801b04bd) (w 0x48418487a08007 0x9e48686e68037 0x44c00383bf1399 0x183414d40478006)) (q (w 0x2164233842b16f2 0x2bd4490848701a6 0x1674001810b07da 0x11c12686d680a7) (w 0x119c25a83fb017a 0xfb40018113000e 0x2bd41df82cb008a 0x21642ce810b07da)))))))) (q (q (q (q (q (q (w 0x3ea022c0530006 0xc1f68045065e 0x4d41938856808b 0x8540f88933123e) (w 0x1674093813100f6 0xc0a7810b01b2 0x9c58086a701ba 0x14c00187030582)) (q (w 0x2c840014027808a 0x243421c86f2808b 0x25c0838704808f 0xc0138763008e) (w 0x2a042eb4053808a 0xc0088a5d020e 0x42c338847f01a6 0x183c00182c11046))) (q (q (w 0x1c12008c02700a6 0x208c05e884b018e 0x11401380110dae 0x2c2ac87008023) (w 0x3fc03940278022 0x1fc4432879b00a2 0x73c15e85790436 0x2f1419282bb0866)) (q (w 0x169437a844d0ff6 0x1c126812b0b5a 0x11614680030226 0x44001801b0f39) (w 0x1c126802680a3 0x1e64029c0030226 0x4400181210022 0x1c643c802680cb)))) (q (q (q (w 0x19423580510416 0x196486802680a3 0x1ee028828d1099 0x44c00382710f01) (w 0x22600887990006 0x21c0938ae1054d 0x1c02049c14f01ba 0x1ec35280930112)) (q (w 0x14400886e50006 0x1ee00180110242 0x20440a280570925 0x16042c7867b00ea) (w 0xc041fd87f3054e 0x238406e801102a2 0x16fc26287950006 0x4403d86e500a2))) (q (q (w 0x14a028c0110b1a 0x140088121053a 0x14e001800b00a2 0x49c0818ae11815) (w 0x1d60a780dd010e 0x14359820900e1 0x2efa038c00b00a2 0x15d4151407b81aa)) (q (w 0x225c32f82890ade 0x110c03d87bb012e 0x1d4009889b0f22 0x2384174807107c6) (w 0x14400287d500a6 0x2c008809501ba 0x152405340538006 0x2aec01340718022))))) (q (q (q (q (w 0x1c403a8791077a 0x1400880030242 0x5a2013c00b00a2 0x2b840bb802305ce) (w 0x14001811300c2 0x2c008809500a2 0x1844af879080c3 0x23841748051000a)) (q (w 0x2c00880950006 0x29dc047830280c3 0x1ec3dd809704fa 0x18435980750026) (w 0x14c013815111c2 0x44001809501ba 0x9e0058051000a 0xa740088121008a))) (q (q (w 0xc0058051000a 0x7c1a186aa8023 0xb3410489890d46 0x16402b825d056e) (w 0x4c2c0858f1022 0x2efc1fd8023006a 0x23843f980d50602 0xa74089800701ba)) (q (w 0xa340058051000a 0xc00b8011004e 0xc02386d68007 0x122c0058051000a) (w 0x22940138051098a 0x2e0328003804e 0x10f414781b10409 0xa6428387fb007a)))) (q (q (q (w 0xc0058299012e 0xe001800b04e6 0x96c2eb400b885a 0xc12440118006) (w 0x5e001822a8027 0x12200fc24d0301 0xa0431e88f9017e 0x21cc05487c5016e)) (q (w 0x1c4405882c110f2 0x94423f86f30f22 0x1f3c3be86d50f42 0xc01487af002e) (w 0x474017807e8047 0x1e44d288f90616 0x5c19e86d4804f 0x2bcc4b18346807b))) (q (q (w 0x46408e80bd00c6 0xbdc1c88021007a 0x2c403780270f22 0xa43d780230806) (w 0x1df400b86d50922 0x132437340218006 0x80a011c0030be2 0x3a412d83890b1e)) (q (w 0xc06140298006 0xfb402e86c2807b 0xefc00f40458006 0x124406087830eba) (w 0xc00b80451682 0xeec00a838a808b 0x2cd43e688fb130e 0x56296820b015a)))))) (q (q (q (q (q (w 0x1b1a023c0170095 0x11e00b8047018e 0x3c1478bb71995 0x3e3e683330eaa) (w 0xefc1998755003d 0x7e0018045008e 0x12840ac88c11771 0xba45df854102de)) (q (w 0x148c2b482190406 0xc13b851504b6 0xa3c63880488097 0x2ac02586e70c7a) (w 0x1e447c811d017a 0x46c3d283330eaa 0x20c001821f01c6 0xefc071811b0f4a))) (q (q (w 0x840228047003e 0x8e06380228097 0x2ac024828111f5 0x1f3431e87a50f56) (w 0x2c406388f9023a 0xccc3aa8079051e 0xefc2cf80230006 0x840228047003e)) (q (w 0x1fd4008401f8096 0x23e437280bd0047 0x143628005001e 0x84212851500ee) (w 0x3e00b801f003a 0x1244058801500dd 0x1400f800f0f3a 0x2ee2007c0030042)))) (q (q (q (w 0x2bc4101842502de 0x5600180e904b6 0x2bc45688055087d 0xc050820b05ee) (w 0x2fc0c6819c808b 0x82c3b0842511f2 0x1bc00a86e5008a 0x28410580b1043e)) (q (w 0x1b1403b800f0f26 0x840028017003e 0x64129400f8006 0x87c0d7803f002b) (w 0x3c3eb80198b2a 0x3ac082401f8006 0x1b4c1948cee8043 0xfe00f800f002e))) (q (q (w 0x7041d781550ad5 0x150438784551132 0x12842dc87730432 0x15a401d820305fa) (w 0x3a412d85230022 0x87c01c801f0a2a 0x732008c003001e 0xb0407a8471035a)) (q (w 0x47c473870f08aa 0x1f0c00886f10c7a 0x1de43e5801f007a 0xe43c7803f00f2) (w 0x80a008c003001e 0x2f410f86ad14ce 0xc01c878f11f2 0xfc00780110fa6))))) (q (q (q (q (w 0x4406387ac8023 0x460018019001e 0x6600180e90045 0x5c36980391a05) (w 0xc00780110f3e 0x38400e88f4803f 0x7c00b86d50022 0xabc2cb81af14fa)) (q (w 0x16a2011c003003e 0xc2f284db10b6 0x7b4402817c8077 0xf6001806b0d96) (w 0xd8454c823f06c9 0xf4368403f8006 0x38400784910076 0x7c01f835f002e))) (q (q (w 0x5f2007c0110046 0x6bc019403b8006 0xc226803b09be 0xf626f817c8067) (w 0xc03580330f0e 0xcc01e87828067 0x236a019c003007e 0x1ac076844d122a)) (q (w 0x36c0198199007b 0x44070800f00d6 0x3e011801f007e 0x22c3ce401187e6) (w 0x860018020803f 0xc37182510f01 0x11fc07486e68047 0xce00180230c9e)))) (q (q (q (w 0x1b1201fc00307a1 0x2ca022c00301ca 0xc1df8007048e 0x4340878688808f) (w 0x2c142815f0093 0x87c2ce80470476 0x11e0018045001e 0x167400580490139)) (q (w 0x8602280470042 0x11e00180e915e1 0x5c3618081015e 0x12600785bf0922) (w 0x27c5ee829f0191 0x1c32e830b0426 0xc05886cb0d9a 0x840078049002e))) (w 0x43 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,16979533911),(3,548888),(4,5838725145),(5,1761433),(7,1876092),(8,136354810757207),(9,16711983257),(10,9187586552425539321988),(11,153),(12,16980476061),(13,8892294497969222975574),(14,16175112393),(15,1080987613143941192),(16,15368921112),(17,109956934729756),(18,8032136294269481239043923753140290),(19,3800479686980559978521),(20,16979886237),(21,684605423986688024),(24,123153691795543),(25,8449577112461189382172),(26,9798992004),(28,1117018615159128116),(29,2040040),(30,9187559465950078640153),(31,2435141369910073114630),(32,32039227741692997560147993),(34,14362001432),(35,15369576605),(38,14429003801),(39,40134791864327),(45,9187442423491420397620),(47,1677885445),(51,725463088860263129841326505988),(52,2150158273491163044391431228825618),(53,2040039),(57,123315045764145496264917058),(66,138546787024920),(70,12027736553254237569049),(72,9187586566713552666696),(76,2535603289866157747298605424033836),(77,4422080338314117699579800034803847),(79,68726389661775),(81,1008874494372872279),(88,15504023604),(96,1013428127080939592),(99,15369773271),(101,9187564017380945035336),(102,9445854494547857965080),(107,10000425012),(111,10268876852),(115,117654858506326),(116,10537312308),(117,10000310324),(118,1035883995227299865),(138,123159664476246),(146,307041169856085833995996643356),(149,68725987008559),(153,1008924527520645172),(156,33854018585804027250196524),(158,68725986836509),(159,253969),(165,68726858965015),(172,43985364615193),(174,139104932995225),(185,56631627194406),(192,68173210828825),(194,125355869642884),(200,684615321202122776),(201,109957001838617),(205,1008859098928193561),(206,34156065442655958970023942),(208,1121494174018994311),(212,17614360265099242532656316311209893919),(213,1080932088410931287),(215,16711622708),(216,1024059),(235,123153423269975),(238,616549756719326466375666032713),(241,13490094214),(245,138555176222816),(246,508963389251969097),(250,17181909044),(251,14647106643978795294738),(257,846774597487591476),(259,37783064411067312673112124),(271,1466420),(272,8560325195776761331845),(275,47834259382294),(283,1153060609002422324),(285,1031425481684066356),(286,76171514195260163503882292),(287,103916265185332),(289,62129319927895),(290,6510305342),(291,12416393268),(296,14429691956),(298,118210721669252),(300,4612194983466309967938),(303,83571004596248),(304,103366442385460),(307,136901815468084),(309,15503130687),(310,32038858743756181790359570),(314,12617719860),(327,368669),(330,702645113142624280),(338,136900204724276),(340,828760199582089268),(343,138555177050236),(366,5839020057),(387,77380144848943668265959486),(394,950360687451996212),(395,12027736546106405347334),(398,9482761497897642754249),(401,8388861981),(402,563017030140936269),(406,1108003717578432564),(408,33854018585813373099032620),(410,1107986673470439476),(411,1107986675148177460),(421,563017030543646797),(424,53882311630898),(425,1139542662422175796),(430,15053020595190753755202),(431,123159664394264),(436,109959552098376),(438,68727060832333),(446,454903699236659205),(448,8389533741),(449,83571273031704),(457,108312969494662),(467,1842040974185308206),(469,68177841971287),(479,107),(490,1204276),(505,136347831435351),(507,13422362684),(527,1139543211977138364),(571,136900204798004),(574,1139547061273624663),(575,15101255881),(581,125352714993751),(588,1026874047126208537),(593,136901614051380),(595,131949784858711),(598,262463237855234218180017823750),(612,140754468184116),(648,51682885181459),(658,11007107124),(659,15033172016),(661,47830702170131),(665,14647831753209508241433),(679,1139536064412590180),(691,16106971203),(730,6308732987),(736,4161232925),(763,1769950938648330244),(764,1787965337157812228),(767,1823994134176776196),(769,1842008532686258180),(773,3252501),(778,3252503),(779,55528558632965),(780,262470492037476332793191841836),(787,3252519),(791,1787960941393371154),(792,1783483730447679532),(793,1966187),(794,1819512527466643500),(795,1842030525603495980),(798,1946361861),(811,14942340130748496445506),(814,1024045),(863,1139547611433148617),(864,14942340134597927993410),(876,6510313559),(890,68726859505751),(906,68177841807427),(938,1638467),(996,68727664844845),(998,47),(1007,8389378110),(1008,62129185521709),(1030,1139543211977056457),(1036,1116976830227611700),(1041,1761428),(1047,925803),(1056,68725986926665),(1069,136901613223960),(1081,491551),(1082,62128917299273),(1084,393247),(1085,10201473048),(1096,7584186448),(1109,1139547611097276600),(1114,47833655009305),(1117,40136872591385),(1124,1153054010858741905),(1131,15033311328),(1138,1080973869248602137),(1146,1135017065582354457),(1148,4899151892),(1149,925756),(1150,9999818777),(1159,2048766033420227578026672261546020),(1163,1564845),(1165,117657945956485),(1169,8187682863),(1172,60480052568102),(1184,47833453633555),(1187,1324114367955927046),(1193,12818817118),(1203,1324114368761544740),(1207,68727060881502),(1217,7583809596),(1221,1107986675349635135),(1224,8389320735),(1231,8389509182),(1232,1135017067729715261),(1236,136904768676024),(1258,25994340227052891329839108),(1262,6510272591),(1266,307041168527758110209454997532),(1268,770107),(1273,14362222678),(1282,138553766846531),(1289,11073355784),(1290,7382720599),(1291,307042983687519092713074475052),(1294,59380406067205),(1301,598083),(1302,19949194611138482535448580),(1303,6510313503),(1308,68725987065885),(1310,8389091359),(1313,1459210814321369092),(1320,2550308869),(1323,876638),(1326,1761476),(1334,925727),(1341,262472003526792244406432153644),(1356,139104932864184),(1364,6510329933),(1388,68725987041367),(1391,1153054010859307209),(1394,8389156914),(1396,6510272579),(1408,507921),(1409,1121531563320549560),(1431,8389533725),(1435,15033098307),(1438,609123930094042306626582143049),(1461,1121531563320352952),(1468,13490135173),(1471,68727060881470),(1479,222108462866476),(1484,10773348927598967717892),(1492,1761413),(1517,67077122302031),(1521,6778363912),(1523,32040297616812779986280454),(1573,136347495620633),(1596,55528357306373),(1597,5838675975),(1605,1153058409911549976),(1664,1116958684124618777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x11e09d80470045 0x22ec4a384b30295 0xbc0168a510202 0x185431380cf0002) (w 0x47431880ab0c16 0x23e432e87cd0362 0x60018079077e 0x84023813b001e)) (q (w 0x744d083f6805b 0x1b92017c00f0b7e 0x4f409940338066 0x1e343ce801f0eea) (w 0x1b02023c0030dde 0xcc5c7896f06da 0xe0416986df0dd6 0x3c023820b165e))) (q (q (w 0x4ca019c0030162 0xca023c00308fe 0x2e62017c3bf005e 0x2754027830f00ce) (w 0xa4c020863d0e0e 0x23e408e80ab0002 0xccc3aa8079077e 0x1244016802f0006)) (q (w 0xc01080b1001e 0xbe00e8192805b 0x1c1c2b382590e19 0x2c401786330012) (w 0xc007802d0042 0x22d40138706805f 0xbc24880b11456 0x860018021005a)))) (q (q (q (w 0x1b4c00580110f3d 0x6a41d340118042 0x10dc21980730506 0x9e22a8a2f10e6) (w 0x2f6c3bc87cb0e1e 0x3c05887c30b5a 0xc01080c70f5a 0x42016c0210f3e)) (q (w 0xe43c7802d1a02 0x2e3a008c0030042 0xd741d382cf0cba 0x2b6442085390cae) (w 0x862d686f517b6 0x4400785bf0479 0x9c35b402d8006 0x1b3436585ad17b6))) (q (q (w 0x4c035800f000e 0x9c380402f8022 0x16b45ed83bf0ec2 0x26a41b480278f2e) (w 0x1ac0d7801d09b6 0xce001800f0022 0x11345748a570041 0x136c4d480270066)) (q (w 0x3c008806b035e 0x3b43c340338006 0x3c01780270066 0x6bc4d4801d00d6) (w 0x76001801109b6 0x6bc10f85970029 0x17bc0fa40158006 0x74235800f0b7e))))) (q (q (q (q (w 0x11da00ec0030022 0xd7a013c0031426 0x2444d487930336 0x165c24884db1606) (w 0xc00e8011035e 0x1eac063879c805f 0x544f9802f003a 0x440d7821f0476)) (q (w 0x239436840158006 0xce59786d6803b 0xca01cc1891315 0xe0c03c80271322) (w 0x5400e820b06d2 0x4c01781af005a 0x3e001800f0022 0x3a2008c0030405))) (q (q (w 0xc06b40138006 0x76001823e802b 0x87a013c00301d5 0xc40c402d8006) (w 0xce0018260805f 0x216a020c00304cd 0xc15240498006 0x13e00182a88097)) (q (w 0x18ba028c003066d 0xc1ea40538006 0x15e001826c80ab 0x28b202cc00313c9) (w 0xc24c405d8006 0x18e001847680c3 0xcd2032c0030991 0xc11b40678006)))) (q (q (q (w 0x1c6001825080df 0xd4a039c00303e9 0xc18a40758006 0x1ee001852480ef) (w 0x37a03fc0030109 0xc12340818006 0x21600181ae8107 0x16a043c0030945)) (q (w 0xc0c0405b8006 0x22e001832c8113 0xcc2001c00304e9 0x1f7c4cf82830522) (w 0x7ac3eb408f840e 0x24e2d583068123 0x36006805315c9 0xefc030800b0055))) (q (q (w 0x184003402b801e 0xd2003c00f0056 0x39a00ac015004e 0x285a015c3bf000e) (w 0xe540ac837308b6 0xdf41768a1d0b6a 0x12b4000805d00b2 0x23e41df887301ea)) (q (w 0x1e45f1811d0f9a 0x1b1c3c18703006b 0x1e4c3b2800b008e 0xae007802b0f46) (w 0xac10580070a4d 0x612003c3bf022a 0x245c0c2402b8086 0x176002807e80b3)))))) (q (q (q (q (q (w 0x2cf2030c0090111 0x256016859712a6 0xa4200851d0055 0x100200cc00f0032) (w 0xa602781850086 0xbc016808300f6 0x1c03f80050da6 0x5cc02b402b801e)) (q (w 0x28541a884070966 0x122422683e7048a 0x2aa40348124805f 0x4e463c85f88087) (w 0x16cc50a802f004a 0x277436c8aa90086 0x1f3463d851113d2 0x11343dd87cf0efa))) (q (q (w 0xaec3184025801e 0x1f34318402f857e 0xbc02bc28f0b82 0xbe3e58533051e) (w 0x1bc400cc0130031 0x1c0128005005e 0x1c015802508fa 0x4ac32e8098804b)) (q (w 0xc422685ad064a 0x94015c007166e 0x1dc0278184804b 0x3c5bc83fb0b1e) (w 0x15f400e85d48063 0x1b442f286bf1156 0x57436140698102 0x21c01840778f1a)))) (q (q (q (w 0x1b442f280cc8063 0xc619980690062 0x1ac0ae84e50075 0xb40ee4069801e) (w 0x1a436486cb0092 0x113403f803100ee 0x3c012806b000e 0x1a6270803a8063)) (q (w 0x21401680290095 0x7dc02b4029801e 0x14ac014805b056e 0x1f1c3ea80750dde) (w 0x44c20180690eea 0x246c0c2404b801e 0x1ca02bc067009e 0xf43c640678bca))) (q (q (w 0xc402588f500ce 0x322a018c025000e 0x9401d84e10bde 0x100201ec0310b7e) (w 0xb403d81a10726 0x1b0a025c08100aa 0x12c36486cb012a 0x1c226803d0092)) (q (w 0x3c018802500d6 0x1cc18e803a807b 0x1bb4010403b8b7e 0x28e437186df0dd6) (w 0x15c0314021889a 0x165c04280210026 0xf4089803b005a 0x9403580070806))))) (q (q (q (q (w 0x1b4a010c00f0062 0x6ac3e940258322 0x1ee42a787ba8063 0x8843c7403b801e) (w 0x100c25781ed09c6 0xb4201ec00f0a92 0xdc01e87c304d6 0x14027827d030a)) (q (w 0x204001807b0106 0x82c016802500fe 0x90c0464003801e 0x27742fb80430ca2) (w 0x21d463d86170a22 0x295c201803b0efa 0x1bc201bc44d0416 0xdc0028065005e))) (q (q (w 0x842a485f10006 0x102001c02b000e 0xadc4c1827d00b2 0x12c014802700b6) (w 0x84003800f0806 0x66c06540038006 0x1eb4201835f010a 0x1eac00180070146)) (q (w 0x1600188d70006 0x86003800303ad 0x185c2bd83e7121d 0x9e2ff805302f2) (w 0x4741138079062d 0x31ec07983e91282 0x2dac0cd87828053 0x843d680850b2e)))) (q (q (q (w 0x1eac003840306be 0xe45bf40078006 0x1e9429680051252 0xb400387a300d6) (w 0x843d68597010a 0x107a001c00f0006 0x1ba002c823003a 0x167400185e90116)) (q (w 0x208c47e80c0800f 0x1b24001846b008e 0x1edc3dd8795000e 0x21454c4007801e) (w 0x1c201803b003b 0x1e00780030f76 0x1ba2010c47f0005 0x3c03887050646))) (q (q (w 0xae00780070f2a 0x1c015800f0915 0x1e7400586d0800f 0x6e00d86c48057) (w 0x142ce825500a1 0x1bc00d8ba914ba 0x11ac03f802b0bd2 0x1adc1608294800b)) (q (w 0x1402280710016 0x24c2e940058006 0x186200dc0030bd2 0xe6c22d808f0696) (w 0x21e44cf87df1246 0x16b43e481b10582 0x17ac039402b800e 0x1df401a8790805f))))))) (q (q (q (q (q (w 0x9f420f8007000a 0x224010800310e6 0x343184037800a 0x21e451e802b1246) (w 0x3600385ad0f92 0xefc006804d0dfd 0xae01b8021000a 0x26a00ac01503c5)) (q (w 0x2b7c2ea807d0852 0x6c40680150a3a 0x2c040fc827d0d4a 0x17a4160887910e6) (w 0x1e8400c800307ba 0xd438040158e02 0x1c00280150f02 0x1c0200ac02b0ec2))) (q (q (w 0xac00a8799001a 0xc199801e801b 0x1343ce4015801a 0x3400a80050f1a) (w 0x1400b825e800b 0x18402e8004801b 0x14440134015800a 0x12241a5809f14f6)) (q (w 0x18c400285ad000e 0x7dc01f40198c6a 0x2f9c2fc806d023e 0x18c432a80190052) (w 0x31ec16e87090c6e 0xfc02f4019800a 0x2f9c32a80290bf2 0x6e63d86370c62)))) (q (q (q (w 0x1f243e681b10031 0x1400389910b5a 0x1ac2003c015001a 0x17a4464870f027e) (w 0xfcc03f400d8006 0x1c00286d3001a 0x1c6258004801b 0x1e001802f001a)) (q (w 0x1c00284a70061 0x56001801d001b 0x5415789910009 0x1c386800d0006) (w 0x21ec0058044800b 0x29b40444007800a 0x8a005c007000a 0xb5414980210002))) (q (q (w 0x2c00380050416 0x44f980048003 0x193452187e08003 0x17e4301819d0c62) (w 0x22442a985db0a22 0x9a43e683ab0e2a 0x17463d861711f6 0xec002820b05a6)) (q (w 0x1e2cf80010806 0x2e3c53d85110bfd 0x31ec00385030a02 0xb4c134805d0c2e) (w 0x1c543e6820b11f6 0x100c01d80050756 0x42003c59f0002 0xcc04186b50026))))) (q (q (w 0x6c313896702de 0x281441782590c62 0x9f414982830f9a 0xb4105838105aa) (w 0x162df8001000a 0x92003c00f000e 0x1c38780170012 0x264400040098002)) (q (w 0x6003870f0012 0xc2358a990121 0x140008085000e 0x1e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h16 h20 h28 h32 h44 h52 h58 h59 h63 h64 h79 h91 h96 h106 h108 h110 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2696055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 (R u20 Z1193 20) 32),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3326⟩,⟨Z178,(R u32 Z1503 32),(R Z2485 u110 110),Z3816⟩,⟨(R Z538 u27 27),(R u106 Z1758 106),Z2765,(R Z3971 u79 79)⟩,⟨Z929,(R u101 Z1934 101),(R u121 Z2937 121),Z4104⟩⟩,⟨⟨(R u65 Z32 65),(R u121 Z1268 121),(R u37 Z2281 37),Z3495⟩,⟨(R (R Z379 u16 16) u136 136),Z1533,Z2583,Z3905⟩,⟨Z592,Z1799,Z2796,Z3994⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u101 Z1985 101),(R (R Z3099 u108 108) u122 122),Z4131⟩⟩,⟨⟨(R u65 Z70 65),Z1328,(R Z2354 u42 42),Z3602⟩,⟨Z462,(R u63 (R u32 Z1563 32) 63),Z2639,Z3927⟩,⟨Z698,Z1845,Z2842,Z4013⟩,⟨(R u21 Z1077 21),Z2030,Z3168,Z4150⟩⟩,⟨⟨Z139,(R u91 Z1424 91),(R u63 Z2402 63),Z3670⟩,⟨(R u106 Z500 106),(R u101 (R u65 Z1692 65) 101),Z2690,Z3948⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),Z2898,Z4083⟩,⟨(R u21 Z1131 21),Z2056,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u32 (R u20 Z1199 20) 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3412⟩,⟨(R Z188 u84 84),(R u32 Z1511 32),(R u57 Z2490 57),Z3823⟩,⟨Z547,Z1771,Z2769,(R Z3975 u79 79)⟩,⟨Z936,(R Z1957 u110 110),(R u121 Z2941 121),Z4108⟩⟩,⟨⟨(R u1 Z39 1),Z1288,(R u101 Z2316 101),Z3505⟩,⟨Z406,Z1545,(R Z2591 u122 122),Z3910⟩,⟨(R Z614 u108 108),Z1810,Z2803,Z4000⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),(R (R Z3104 u108 108) u122 122),Z4136⟩⟩,⟨⟨(R u1 Z91 1),(R Z1338 u122 122),Z2386,Z3635⟩,⟨Z473,(R u32 Z1608 32),Z2644,Z3932⟩,⟨(R Z723 u110 110),Z1867,Z2859,Z4038⟩,⟨(R u21 Z1083 21),Z2035,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4155⟩⟩,⟨⟨(R u20 Z151 20),(R u21 Z1449 21),(R (R Z2434 u79 79) u127 127),Z3694⟩,⟨(R u106 Z504 106),Z1712,(R Z2699 u84 84),Z3953⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),Z2907,Z4087⟩,⟨(R u21 Z1144 21),(R u57 Z2080 57),Z3304,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1218,(R Z2217 u108 108),Z3422⟩,⟨Z287,(R u32 Z1515 32),Z2541,Z3866⟩,⟨(R Z560 u79 79),Z1782,Z2777,(R Z3979 u79 79)⟩,⟨(R u91 Z980 91),(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122),Z4112⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2325 u110 110),Z3521⟩,⟨(R u65 Z434 65),(R Z1549 u96 96),Z2606,Z3915⟩,⟨(R Z644 u5 5),Z1817,Z2813,Z4004⟩,⟨(R u21 Z1057 21),Z2016,(R u57 Z3112 57),Z4141⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1375 91),(R u63 Z2390 63),Z3644⟩,⟨Z488,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2675,Z3936⟩,⟨Z816,(R u37 Z1874 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4043⟩,⟨(R u85 Z1107 85),Z2045,(R (R Z3205 u110 110) u122 122),Z4159⟩⟩,⟨⟨(R u20 Z157 20),(R u85 Z1481 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3746⟩,⟨Z513,(R Z1737 u42 42),(R u37 (R u21 Z2719 21) 37),Z3958⟩,⟨(R u20 Z894 20),(R u37 Z1907 37),(R u57 Z2924 57),Z4092⟩,⟨(R u85 Z1167 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3315 u96 96) u127 127),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R Z2221 u108 108),Z3428⟩,⟨(R Z298 u69 69),Z1519,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3897 u79 79)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1791,Z2792,Z3990⟩,⟨(R u20 Z990 20),(R u37 Z1971 37),(R u121 Z3039 121),Z4127⟩⟩,⟨⟨(R u65 Z65 65),Z1319,Z2344,Z3553⟩,⟨(R u65 Z447 65),(R u32 Z1556 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3920⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u63 Z2824 63),Z4008⟩,⟨(R u85 Z1065 85),Z2023,(R u121 Z3138 121),Z4145⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1391 91),Z2395,Z3663⟩,⟨Z496,(R u37 (R u1 Z1666 1) 37),Z2681,Z3941⟩,⟨(R (R Z826 u79 79) u96 96),(R u37 Z1882 37),Z2887,Z4047⟩,⟨(R u85 Z1112 85),Z2051,(R (R Z3210 u110 110) u122 122),(R u85 Z1112 85)⟩⟩,⟨⟨(R u20 Z161 20),(R u85 Z1493 85),Z2471,Z3769⟩,⟨Z521,(R u106 Z1753 106),(R u101 (R u85 Z2745 85) 101),(R Z3964 u79 79)⟩,⟨(R u20 Z899 20),(R u37 Z1911 37),(R u57 Z2928 57),Z4097⟩,⟨Z1182,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3321,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u20 Z1195 20),Z2170,Z3327⟩,⟨Z180,(R u32 Z1504 32),(R Z2486 u108 108),Z3817⟩,⟨(R u91 Z541 91),Z1761,Z2766,(R Z3972 u79 79)⟩,⟨(R Z930 u84 84),(R u101 Z1937 101),(R u121 Z2938 121),Z4105⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1271 121),(R u37 Z2284 37),Z3496⟩,⟨Z401,Z1536,Z2586,Z3906⟩,⟨Z597,Z1800,Z2797,Z3997⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u101 Z1986 101),(R Z3100 u122 122),Z4133⟩⟩,⟨⟨(R u65 Z71 65),Z1331,Z2382,Z3613⟩,⟨Z465,(R u63 Z1569 63),Z2641,Z3928⟩,⟨Z709,Z1848,Z2851,Z4014⟩,⟨(R u21 Z1078 21),Z2031,Z3178,Z4151⟩⟩,⟨⟨Z141,(R u91 Z1430 91),Z2409,Z3689⟩,⟨(R u106 Z501 106),(R u101 (R u65 Z1698 65) 101),(R Z2695 u84 84),Z3949⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),Z2899,Z4084⟩,⟨(R u21 Z1133 21),Z2057,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u32 (R u20 Z1200 20) 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3415⟩,⟨(R Z191 u84 84),(R u32 Z1512 32),Z2511,Z3824⟩,⟨(R u91 Z548 91),Z1773,Z2770,(R Z3976 u79 79)⟩,⟨(R u20 Z943 20),Z1958,(R u121 Z2942 121),Z4109⟩⟩,⟨⟨(R u1 Z40 1),Z1293,(R u101 Z2317 101),Z3506⟩,⟨(R u1 Z408 1),Z1546,(R Z2592 u122 122),Z3911⟩,⟨(R Z615 u108 108),Z1811,Z2806,Z4001⟩,⟨(R u21 Z1045 21),(R u101 Z1999 101),Z3105,Z4137⟩⟩,⟨⟨(R u1 Z92 1),(R Z1339 u122 122),Z2387,Z3639⟩,⟨Z476,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2645,Z3933⟩,⟨Z743,(R Z1868 u108 108),Z2862,Z4040⟩,⟨(R u21 Z1085 21),Z2042,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4156⟩⟩,⟨⟨Z152,(R u21 Z1455 21),Z2435,Z3696⟩,⟨(R u106 Z505 106),Z1724,Z2700,Z3954⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),Z2908,Z4088⟩,⟨(R u85 Z1156 85),(R Z2086 u42 42),Z3307,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1224,(R Z2218 u108 108),Z3424⟩,⟨Z288,(R u32 Z1516 32),Z2560,Z3868⟩,⟨Z565,Z1785,Z2778,Z3983⟩,⟨Z981,(R u37 Z1962 37),(R u121 Z3027 121),Z4124⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3522⟩,⟨(R u65 Z437 65),(R Z1550 u96 96),Z2613,Z3916⟩,⟨Z650,Z1818,(R u63 Z2814 63),Z4005⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2017,(R u63 (R u57 Z3117 57) 63),Z4142⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1388 91),Z2391,Z3649⟩,⟨(R u106 Z489 106),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2676,Z3937⟩,⟨Z818,(R u37 Z1875 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4044⟩,⟨(R u85 Z1108 85),Z2046,(R Z3206 u122 122),Z4162⟩⟩,⟨⟨(R u20 Z158 20),(R u85 Z1482 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3747⟩,⟨Z516,(R u106 Z1749 106),(R u37 (R u21 Z2720 21) 37),Z3959⟩,⟨(R u20 Z896 20),(R u37 Z1908 37),(R u57 Z2925 57),Z4093⟩,⟨(R u85 Z1168 85),(R u121 Z2102 121),Z3317,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1245 57),Z2222,Z3430⟩,⟨Z333,Z1520,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3898⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1796,Z2793,Z3991⟩,⟨(R u20 Z992 20),(R u37 Z1972 37),(R u121 (R u91 Z3040 91) 121),Z4128⟩⟩,⟨⟨(R u65 Z67 65),Z1320,Z2345,Z3557⟩,⟨Z455,(R u63 (R u32 Z1557 32) 63),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3921⟩,⟨Z671,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2829,Z4009⟩,⟨(R u85 Z1066 85),Z2025,(R u121 Z3150 121),Z4146⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1392 91),(R u63 Z2398 63),Z3665⟩,⟨Z497,(R u37 (R u1 Z1672 1) 37),Z2684,Z3942⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1885 37),Z2888,Z4048⟩,⟨Z1128,Z2052,(R u63 Z3231 63),Z1128⟩⟩,⟨⟨Z172,Z1496,(R (R Z2482 u108 108) u110 110),Z3773⟩,⟨Z525,Z1754,(R u101 (R u85 Z2746 85) 101),(R Z3967 u79 79)⟩,⟨Z901,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4098⟩,⟨(R u32 (R u20 Z1187 20) 32),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3322,(R u32 (R u20 Z1187 20) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1196 32),Z2188,Z3328⟩,⟨Z182,Z1506,(R (R Z2487 u108 108) u110 110),Z3820⟩,⟨Z542,Z1765,Z2767,(R Z3973 u79 79)⟩,⟨(R Z932 u84 84),(R u101 Z1938 101),(R u121 Z2939 121),Z4106⟩⟩,⟨⟨(R u1 Z37 1),(R u121 (R u91 Z1274 91) 121),(R u37 Z2291 37),Z3500⟩,⟨Z402,Z1543,(R Z2588 u122 122),Z3908⟩,⟨Z603,Z1801,Z2798,Z3998⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u101 Z1995 101),(R (R Z3101 u108 108) u122 122),Z4134⟩⟩,⟨⟨Z88,(R Z1336 u122 122),Z2383,Z3632⟩,⟨Z470,(R u63 Z1573 63),Z2642,Z3930⟩,⟨(R Z719 u110 110),(R Z1865 u108 108),(R Z2856 u127 127),Z4036⟩,⟨(R u21 Z1080 21),Z2033,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4152⟩⟩,⟨⟨(R u20 Z149 20),Z1436,Z2413,Z3690⟩,⟨Z502,(R u101 (R u65 Z1703 65) 101),(R Z2696 u84 84),Z3951⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),Z2905,Z4085⟩,⟨(R u21 Z1140 21),Z2064,Z3301,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u20 Z1201 20),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3417⟩,⟨(R Z270 u5 5),(R u32 Z1513 32),(R u121 Z2516 121),Z3825⟩,⟨(R u91 Z554 91),Z1774,Z2771,(R Z3977 u79 79)⟩,⟨(R u20 Z946 20),(R u37 Z1959 37),(R u121 Z2943 121),Z4110⟩⟩,⟨⟨(R u1 Z43 1),Z1296,(R u101 Z2320 101),Z3517⟩,⟨(R u1 Z417 1),(R Z1547 u96 96),(R Z2593 u122 122),Z3913⟩,⟨(R Z616 u108 108),Z1813,(R u63 Z2811 63),Z4002⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),(R u63 (R u57 Z3106 57) 63),Z4138⟩⟩,⟨⟨(R u1 Z100 1),(R u91 Z1369 91),(R u63 Z2388 63),Z3641⟩,⟨(R Z481 u42 42),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2646,Z3934⟩,⟨(R (R Z748 u16 16) u143 143),(R Z1869 u108 108),Z2863,Z4041⟩,⟨(R u85 Z1103 85),Z2043,Z3186,Z4157⟩⟩,⟨⟨(R u20 Z155 20),(R u21 Z1458 21),Z2437,Z3697⟩,⟨Z506,Z1728,(R u37 (R u21 Z2710 21) 37),Z3955⟩,⟨(R u85 (R u65 Z875 65) 85),Z1905,Z2909,Z4089⟩,⟨(R u85 Z1157 85),(R u121 (R u106 Z2093 106) 121),(R (R Z3313 u96 96) u127 127),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1229 u84 84) u96 96),(R Z2219 u108 108),Z3425⟩,⟨(R Z295 u69 69),Z1517,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3895⟩,⟨Z567,Z1787,Z2790,Z3984⟩,⟨(R u91 Z982 91),(R u37 Z1969 37),(R u121 Z3028 121),Z4125⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2333,Z3524⟩,⟨(R u65 Z440 65),(R Z1552 u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3918⟩,⟨Z651,Z1825,(R u63 Z2815 63),Z4006⟩,⟨(R u85 Z1060 85),Z2019,(R u63 (R u57 Z3118 57) 63),Z4143⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1389 91),(R u63 Z2392 63),Z3651⟩,⟨(R u106 Z492 106),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2678,Z3938⟩,⟨Z821,(R u37 Z1876 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4045⟩,⟨(R u85 Z1109 85),Z2048,(R (R Z3207 u110 110) u122 122),Z4163⟩⟩,⟨⟨Z159,(R u85 Z1488 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3749⟩,⟨Z517,Z1750,(R u101 (R u85 Z2736 85) 101),(R Z3961 u79 79)⟩,⟨(R u20 Z897 20),(R u37 Z1909 37),(R u57 Z2926 57),Z4095⟩,⟨(R u85 Z1169 85),(R u121 Z2106 121),Z3318,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1256 u27 27),Z2276,Z3446⟩,⟨(R (R Z352 u69 69) u79 79),Z1525,Z2579,Z3899⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1797,Z2794,Z3992⟩,⟨(R u20 Z995 20),(R u37 Z1974 37),(R u121 (R u91 Z3041 91) 121),Z4129⟩⟩,⟨⟨(R u65 Z68 65),Z1325,Z2349,Z3560⟩,⟨Z459,(R u32 Z1561 32),Z2630,Z3923⟩,⟨(R (R Z692 u16 16) u142 142),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2838,Z4010⟩,⟨(R u85 Z1069 85),Z2028,(R Z3155 u127 127),Z4148⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1393 91),(R u63 Z2399 63),Z3666⟩,⟨(R u106 Z498 106),(R u37 (R u1 Z1677 1) 37),Z2685,Z3944⟩,⟨Z830,(R u37 (R Z1888 u5 5) 37),Z2893,Z4079⟩,⟨Z1129,Z2054,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z1129⟩⟩,⟨⟨Z174,Z1500,(R (R Z2483 u108 108) u110 110),Z3810⟩,⟨Z530,(R u106 Z1755 106),Z2753,(R Z3968 u79 79)⟩,⟨Z908,(R u37 Z1914 37),(R u121 Z2935 121),Z4099⟩,⟨(R u20 Z1189 20),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3323,(R u20 Z1189 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u32 Z1197 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3380⟩,⟨Z185,Z1507,Z2488,Z3821⟩,⟨(R u91 Z546 91),Z1770,Z2768,(R Z3974 u79 79)⟩,⟨(R Z933 u84 84),(R u101 Z1941 101),(R u121 Z2940 121),Z4107⟩⟩,⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1277 91) 121),(R u101 Z2313 101),Z3501⟩,⟨Z405,Z1544,(R Z2589 u122 122),Z3909⟩,⟨(R Z613 u108 108),Z1808,Z2802,Z3999⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u101 Z1996 101),(R (R Z3102 u108 108) u122 122),Z4135⟩⟩,⟨⟨(R u1 Z90 1),(R Z1337 u122 122),(R u63 Z2385 63),Z3633⟩,⟨Z471,(R (R (R Z1603 u79 79) u96 96) u127 127),Z2643,Z3931⟩,⟨(R Z720 u110 110),(R Z1866 u108 108),(R Z2858 u127 127),Z4037⟩,⟨(R u21 Z1081 21),Z2034,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4154⟩⟩,⟨⟨Z150,(R (R Z1446 u84 84) u96 96),(R (R Z2432 u79 79) u127 127),Z3692⟩,⟨(R u106 Z503 106),(R u101 (R u65 Z1704 65) 101),(R Z2697 u84 84),Z3952⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),Z2906,Z4086⟩,⟨(R u21 Z1142 21),(R u57 Z2076 57),Z3302,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1202 32),Z2207,Z3420⟩,⟨Z284,(R u32 Z1514 32),Z2537,Z3854⟩,⟨(R u91 Z558 91),Z1775,Z2776,(R Z3978 u79 79)⟩,⟨(R Z962 u27 27),(R u37 Z1960 37),(R u121 Z2944 121),Z4111⟩⟩,⟨⟨(R u1 Z44 1),Z1305,(R u101 Z2322 101),Z3519⟩,⟨(R u1 Z420 1),(R Z1548 u96 96),Z2594,Z3914⟩,⟨(R Z617 u108 108),Z1814,Z2812,Z4003⟩,⟨(R u21 Z1052 21),Z2011,(R u57 Z3111 57),Z4139⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1372 91),Z2389,Z3642⟩,⟨(R Z484 u42 42),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2674,Z3935⟩,⟨Z814,(R Z1870 u108 108),Z2875,Z4042⟩,⟨(R u85 Z1104 85),Z2044,Z3188,Z4158⟩⟩,⟨⟨Z156,(R u85 Z1475 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩,⟨Z512,(R Z1734 u42 42),(R u37 (R u21 Z2716 21) 37),Z3957⟩,⟨Z883,(R u37 Z1906 37),(R u57 Z2923 57),Z4090⟩,⟨(R u85 Z1166 85),(R u121 (R u106 Z2096 106) 121),(R (R Z3314 u96 96) u127 127),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1235,(R Z2220 u108 108),Z3427⟩,⟨(R Z296 u69 69),Z1518,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3896⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z1788,Z2791,Z3989⟩,⟨(R Z985 u84 84),(R u37 Z1970 37),(R u121 (R u91 Z3029 91) 121),Z4126⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2343,Z3525⟩,⟨(R u65 Z441 65),Z1553,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3919 u79 79)⟩,⟨(R (R Z665 u69 69) u79 79),Z1831,(R u63 Z2823 63),Z4007⟩,⟨(R u85 Z1062 85),Z2022,(R u121 Z3137 121),Z4144⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1390 91),(R u63 Z2394 63),Z3661⟩,⟨(R u106 Z495 106),Z1659,Z2679,(R Z3940 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1879 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4046⟩,⟨(R u85 Z1111 85),Z2049,(R (R Z3209 u110 110) u122 122),Z4165⟩⟩,⟨⟨(R u20 Z160 20),(R u85 Z1490 85),Z2470,Z3756⟩,⟨Z519,(R u106 Z1752 106),(R u101 (R u85 Z2742 85) 101),(R Z3962 u79 79)⟩,⟨(R u20 Z898 20),(R u37 Z1910 37),(R u57 Z2927 57),Z4096⟩,⟨(R u85 Z1170 85),(R u121 Z2109 121),Z3319,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u91 Z1265 91) 121),(R u37 Z2278 37),Z3488⟩,⟨(R (R Z378 u16 16) u136 136),Z1532,Z2580,Z3901⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1798,Z2795,Z3993⟩,⟨(R u20 Z1001 20),(R Z1983 u167 167),Z3052,Z4130⟩⟩,⟨⟨(R u65 Z69 65),Z1326,(R Z2351 u42 42),Z3598⟩,⟨Z460,(R u63 (R u32 Z1562 32) 63),Z2636,Z3926⟩,⟨(R (R Z693 u16 16) u142 142),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2839,Z4012⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2029,Z3158,Z4149⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1423 91),(R u63 Z2401 63),Z3668⟩,⟨Z499,(R u37 (R u1 Z1678 1) 37),Z2687,Z3947⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),Z2896,Z4080⟩,⟨(R u21 Z1130 21),Z2055,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u21 Z1130 21)⟩⟩,⟨⟨Z176,(R u32 Z1501 32),(R (R Z2484 u108 108) u110 110),Z3811⟩,⟨(R Z533 u27 27),(R u106 Z1756 106),Z2764,(R Z3969 u79 79)⟩,⟨Z927,(R u101 Z1932 101),(R u121 Z2936 121),Z4100⟩,⟨(R u32 Z1191 32),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3325,(R u32 Z1191 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
