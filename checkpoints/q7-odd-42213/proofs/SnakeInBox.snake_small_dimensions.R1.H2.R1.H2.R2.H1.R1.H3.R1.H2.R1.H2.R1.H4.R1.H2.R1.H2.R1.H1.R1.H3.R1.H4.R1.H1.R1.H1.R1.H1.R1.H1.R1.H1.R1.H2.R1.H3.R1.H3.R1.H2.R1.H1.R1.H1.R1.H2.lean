import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2754804 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 4161159190) (lf 6913040483) (lf 139653010145376)) (node (lf 5704425477) (lf 106115557171361) (lf 15973843152) (lf 5704425477)) (node (lf 99517413531813) (lf 53331750412305) (lf 69827176546366) (lf 99517413531813)) (node (lf 7449485359) (lf 16846119067) (lf 3195245) (lf 7449485359))) (node (node (lf 11074183301) (lf 1548349) (lf 57731273252903) (lf 11074183301)) (node (lf 5838659591) (lf 125358017388676) (lf 2023603) (lf 5838659591)) (node (lf 6912532487) (lf 12470404365078758055954) (lf 3293443) (lf 6912532487)) (node (lf 35737416622121) (lf 8389369933) (lf 105564391079976) (lf 35737416622121))) (node (node (lf 1122313) (lf 8389107757) (lf 1941613) (lf 1122313)) (node (lf 6241296397) (lf 1794255) (lf 136905708208312) (lf 6241296397)) (node (lf 101716705222823) (lf 990910679573217428) (lf 3195179) (lf 101716705222823)) (node (lf 12953460909) (lf 69825364418639) (lf 117660629778496) (lf 12953460909))) (node (node (lf 7674638256168252850312) (lf 8523341871) (lf 69826438291503) (lf 7674638256168252850312)) (node (lf 53330676293649) (lf 15906480269) (lf 1144052860663316666) (lf 53330676293649)) (node (lf 1417261) (lf 9076770979996205891734) (lf 3342663) (lf 1417261)) (node (lf 1482805) (lf 14967038159) (lf 123159530176596) (lf 1482805)))) (node (node (node (lf 9798992004) (lf 136902151184565) (lf 55531981545509) (lf 136354877866086)) (node (lf 46732801122309) (lf 869299194305052832) (lf 15973613744) (lf 46732801122309)) (node (lf 125906229436549) (lf 123709085573265) (lf 1148555360443678942) (lf 125906229436549)) (node (lf 4228243471) (lf 6510321755) (lf 3211631) (lf 4228243471))) (node (node (lf 1543577607) (lf 4094124085) (lf 468430992672604198) (lf 1543577607)) (node (lf 1543675913) (lf 1468220762757849094) (lf 1859763) (lf 1543675913)) (node (lf 95668787273862) (lf 14430134419) (lf 3211529) (lf 95668787273862)) (node (lf 35737416605713) (lf 123709890928845) (lf 126455112319016) (lf 35737416605713))) (node (node (lf 2751602697) (lf 106115557138605) (lf 1639370194458083372) (lf 2751602697)) (node (lf 12819112091) (lf 6241787981) (lf 8523849851) (lf 12819112091)) (node (lf 6789194545579406164104) (lf 52232641470535) (lf 3178801) (lf 6789194545579406164104)) (node (lf 11879653521) (lf 140202833862875) (lf 136352327729216) (lf 11879653521))) (node (node (lf 12013756563) (lf 12953575599) (lf 17114718439) (lf 12013756563)) (node (lf 123708011454609) (lf 7449747535) (lf 68727664902204) (lf 123708011454609)) (node (lf 4094009381) (lf 136903762043093) (lf 3260747) (lf 4094009381)) (node (lf 32988905898004) (lf 53332690051153) (lf 138552693194836) (lf 32988905898004)))) (node (node (node (lf 4630585349) (lf 136352328261812) (lf 468429893160960036) (lf 139654620758136)) (node (lf 116560313360530) (lf 55531042086981) (lf 1007667) (lf 116560313360530)) (node (lf 1026919682631049348) (lf 15101206673) (lf 1148553160883421374) (lf 1026919682631049348)) (node (lf 12819243183) (lf 68725987057749) (lf 3342703) (lf 12819243183))) (node (node (lf 4764917767) (lf 4362575925) (lf 1108016365720846534) (lf 4764917767)) (node (lf 2147663880) (lf 127008023044231) (lf 16712130791) (lf 2147663880)) (node (lf 22542605918217) (lf 50583239802900) (lf 3244315) (lf 22542605918217)) (node (lf 106114751783081) (lf 1008927827197329612) (lf 116560312827956) (lf 106114751783081))) (node (node (lf 9887797121270329483268) (lf 864795044787683500) (lf 15906676909) (lf 9887797121270329483268)) (node (lf 1318945) (lf 5167947789) (lf 8523833403) (lf 1318945)) (node (lf 828759099802157192) (lf 47834259308566) (lf 3277119) (lf 828759099802157192)) (node (lf 3959857203) (lf 15101321431) (lf 1753174) (lf 3959857203))) (node (node (lf 3556941843) (lf 17114325167) (lf 17114718383) (lf 3556941843)) (node (lf 29139809902597) (lf 14027448519) (lf 139105000063196) (lf 29139809902597)) (node (lf 12685025453) (lf 136354006221012) (lf 3211601) (lf 12685025453)) (node (lf 101716973625493) (lf 53332622835744) (lf 126458199326806) (lf 101716973625493)))) (node (node (node (lf 9463472261) (lf 8254890043) (lf 125909249589412) (lf 9463472261)) (node (lf 188423) (lf 125908377247941) (lf 67076786634802) (lf 188423)) (node (lf 2751782919) (lf 6107603027) (lf 3195139) (lf 2751782919)) (node (lf 16040452263) (lf 8389402717) (lf 3342715) (lf 16040452263))) (node (node (lf 13355786375) (lf 8389140541) (lf 66527500755045) (lf 13355786375)) (node (lf 119859250946194) (lf 745551) (lf 16577781975) (lf 119859250946194)) (node (lf 468396903785332744) (lf 121510599237781) (lf 3162407) (lf 468396903785332744)) (node (lf 11879702673) (lf 53332690001999) (lf 126455917625396) (lf 11879702673))) (node (node (lf 13892722831) (lf 4362592303) (lf 139104127590573) (lf 13892722831)) (node (lf 6510092321) (lf 15906513101) (lf 16980598971) (lf 6510092321)) (node (lf 1433773) (lf 119311441649815) (lf 3227973) (lf 1433773)) (node (lf 12550840499) (lf 140202699612375) (lf 2031736) (lf 12550840499))) (node (node (lf 172037) (lf 35738289143840) (lf 16040960209) (lf 172037)) (node (lf 55528894275589) (lf 16040714439) (lf 139104060407996) (lf 55528894275589)) (node (lf 15906349229) (lf 8255152219) (lf 3277139) (lf 15906349229)) (node (lf 846776247694688404) (lf 1013431976714764448) (lf 125359358771296) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 3355754518) (lf 15504023779) (lf 126459138850916)) (node (lf 5704687637) (lf 7121298999747529801888) (lf 15973843120) (lf 5704687637)) (node (lf 125905692598437) (lf 53331750395921) (lf 69827176415294) (lf 125905692598437)) (node (lf 4228243495) (lf 9224371956933029675162) (lf 3244397) (lf 4228243495))) (node (node (lf 13221666949) (lf 35738222026805) (lf 61029808136231) (lf 13221666949)) (node (lf 14429642899) (lf 1630279) (lf 2056419) (lf 14429642899)) (node (lf 10847144907794660253702) (lf 14430150867) (lf 3326211) (lf 10847144907794660253702)) (node (lf 26941189333009) (lf 123709890978005) (lf 1376296) (lf 26941189333009))) (node (node (lf 2751537159) (lf 106115557187765) (lf 68726792429645) (lf 2751537159)) (node (lf 414348759649124364) (lf 14631420108) (lf 136905708208312) (lf 414348759649124364)) (node (lf 101716168335497) (lf 972894631594852500) (lf 3244331) (lf 101716168335497)) (node (lf 11879686289) (lf 12913153249393756520526) (lf 123158187999296) (lf 11879686289))) (node (node (lf 1543675923) (lf 11732696719620923932718) (lf 69826438094895) (lf 1543675923)) (node (lf 12953329809) (lf 1695823) (lf 2072701) (lf 12953329809)) (node (lf 3288703013) (lf 9076798002144061472918) (lf 3162443) (lf 3288703013)) (node (lf 32988906012708) (lf 17114587351) (lf 125358553464916) (lf 32988906012708)))) (node (node (node (lf 1089541) (lf 136901614280873) (lf 59930162274341) (lf 138553901154406)) (node (lf 117110136283283) (lf 869299194036617376) (lf 15839396016) (lf 117110136283283)) (node (lf 810742502202318980) (lf 14027448465) (lf 1148555360443678910) (lf 810742502202318980)) (node (lf 7449600047) (lf 68725718605909) (lf 3244399) (lf 7449600047))) (node (node (lf 2617319431) (lf 68723570860085) (lf 495453140528185382) (lf 2617319431)) (node (lf 2214780937) (lf 1468229558850871302) (lf 1728691) (lf 2214780937)) (node (lf 126455515504774) (lf 1744981) (lf 3326217) (lf 126455515504774)) (node (lf 35737416572945) (lf 139103322218709) (lf 139649252048936) (lf 35737416572945))) (node (node (lf 9740061023700435124228) (lf 139101174472885) (lf 1639378441399271468) (lf 9740061023700435124228)) (node (lf 12819112087) (lf 7315529805) (lf 8389615707) (lf 12819112087)) (node (lf 828759099802173604) (lf 52232641372183) (lf 3211569) (lf 828759099802173604)) (node (lf 12953460881) (lf 15101321435) (lf 138551351017536) (lf 12953460881))) (node (node (lf 7748434236364146507923) (lf 140200686117039) (lf 16040911055) (lf 7748434236364146507923)) (node (lf 1351717) (lf 6375989319) (lf 68727664771132) (lf 1351717)) (node (lf 7315234853) (lf 136904298930391) (lf 3293515) (lf 7315234853)) (node (lf 101716973740197) (lf 53332690051105) (lf 139652204838996) (lf 101716973740197)))) (node (node (node (lf 2483200005) (lf 136351858458792) (lf 486445941139210276) (lf 139654889193596)) (node (lf 1237015) (lf 55531042021381) (lf 811091) (lf 1237015)) (node (lf 1368103) (lf 1008921229322190992) (lf 9408965512754617893054) (lf 1368103)) (node (lf 16040468655) (lf 6510321749) (lf 3252619) (lf 16040468655))) (node (node (lf 4765048839) (lf 68723839311925) (lf 1108016365720846502) (lf 4765048839)) (node (lf 2147647496) (lf 117661570228358) (lf 16712130775) (lf 2147647496)) (node (lf 26940786663433) (lf 46734747664404) (lf 3178789) (lf 26940786663433)) (node (lf 11879702697) (lf 1826911) (lf 117659824472116) (lf 11879702697))) (node (node (lf 112161729912964) (lf 1564735) (lf 16980484301) (lf 112161729912964)) (node (lf 270353) (lf 7315628109) (lf 13946306041455445753914) (lf 270353)) (node (lf 483373) (lf 51682885550102) (lf 3350935) (lf 483373)) (node (lf 3557187603) (lf 140202833862863) (lf 1835104) (lf 3557187603))) (node (node (lf 5704425491) (lf 1581121) (lf 16040714415) (lf 5704425491)) (node (lf 55528894308389) (lf 14966989007) (lf 139105000063164) (lf 55528894308389)) (node (lf 15906250925) (lf 136354476007638) (lf 3244369) (lf 15906250925)) (node (lf 846777897163571364) (lf 53332488618016) (lf 136353804124246) (lf 846777897163571364)))) (node (node (node (lf 10000343173) (lf 12819341499) (lf 1062975421309026468) (lf 10000343173)) (node (lf 5838659591) (lf 125908377182341) (lf 2056439) (lf 5838659591)) (node (lf 6912548903) (lf 5704933395) (lf 3227907) (lf 6912548903)) (node (lf 16040583343) (lf 68725718556749) (lf 1179664) (lf 16040583343))) (node (node (lf 13355835527) (lf 4094074925) (lf 57731273498665) (lf 13355835527)) (node (lf 4093911061) (lf 181425459019852) (lf 2039929) (lf 4093911061)) (node (lf 468400752277372936) (lf 119311307415701) (lf 3211559) (lf 468400752277372936)) (node (lf 106114751766697) (lf 69825498701911) (lf 139650057355316) (lf 106114751766697))) (node (node (lf 2951623176328392572936) (lf 8523358271) (lf 1135037413527748780) (lf 2951623176328392572936)) (node (lf 4362346513) (lf 14832738501) (lf 17114816731) (lf 4362346513)) (node (lf 1532077) (lf 9076798002144061571270) (lf 3342661) (lf 1532077)) (node (lf 12148170899) (lf 14967070935) (lf 2064508) (lf 12148170899))) (node (node (lf 434197) (lf 292768064666468384) (lf 16040960177) (lf 434197)) (node (lf 10773132750418941878276) (lf 16040845519) (lf 2089087) (lf 10773132750418941878276)) (node (lf 15906218125) (lf 6376087635) (lf 3211615) (lf 15906218125)) (node (lf 846777897163456660) (lf 1013431976714698912) (lf 126458870415456) (lf 846777897163456660))))) (node (node (node (node (lf 1204357) (lf 4161060886) (lf 15436906723) (lf 136354743648356)) (node (lf 3556941829) (lf 869299194305118384) (lf 130857723101360) (lf 3556941829)) (node (lf 125906229469349) (lf 1513254010252525584) (lf 69826371108926) (lf 125906229469349)) (node (lf 3154436111) (lf 1810525) (lf 3309933) (lf 3154436111))) (node (node (lf 13221798021) (lf 4362575931) (lf 495453140528414790) (lf 13221798021)) (node (lf 14429642887) (lf 56630687948871) (lf 2056403) (lf 14429642887)) (node (lf 96218610196615) (lf 14698586323) (lf 3350935) (lf 96218610196615)) (node (lf 35737416605737) (lf 139103322218715) (lf 123156577386536) (lf 35737416605737))) (node (node (lf 1140924421) (lf 139101174472891) (lf 68726792429613) (lf 1140924421)) (node (lf 10805797015) (lf 1679437) (lf 16711876792) (lf 10805797015)) (node (lf 101716705222821) (lf 990909030104334484) (lf 3309867) (lf 101716705222821)) (node (lf 106114751733905) (lf 12913288357382577635406) (lf 125357211287616) (lf 106114751733905))) (node (node (lf 3422724115) (lf 12953575611) (lf 1648378493358686254) (lf 3422724115)) (node (lf 15100813457) (lf 5436465223) (lf 68727731888189) (lf 15100813457)) (node (lf 4094042157) (lf 9076798001593970114710) (lf 3195211) (lf 4094042157)) (node (lf 32988906012692) (lf 17114587343) (lf 126458065109076) (lf 32988906012692)))) (node (node (node (lf 1409359877) (lf 136902151184553) (lf 486445941139456068) (lf 139653412798566)) (node (lf 117110136283269) (lf 869298094524989600) (lf 1007715) (lf 117110136283269)) (node (lf 1026919682631073957) (lf 15101206733) (lf 1148555360443547838) (lf 1026919682631073957)) (node (lf 4058562945784431820814) (lf 6241869909) (lf 3285391) (lf 4058562945784431820814))) (node (node (lf 4764803079) (lf 8389107771) (lf 127008828350631) (lf 4764803079)) (node (lf 2147663892) (lf 127008023109831) (lf 1126035161941164210) (lf 2147663892)) (node (lf 1384489) (lf 51132995510293) (lf 3195149) (lf 1384489)) (node (lf 11215841098488869093392) (lf 139103322218701) (lf 105565196386356) (lf 11215841098488869093392))) (node (node (lf 79174032212100) (lf 139101174472877) (lf 16980484325) (lf 79174032212100)) (node (lf 999903581619568790) (lf 6241755205) (lf 8389615675) (lf 999903581619568790)) (node (lf 792726454291169416) (lf 51682885648454) (lf 3309873) (lf 792726454291169416)) (node (lf 1466419) (lf 123710025162959) (lf 139650862661696) (lf 1466419))) (node (node (lf 1220629) (lf 17114341567) (lf 16040911023) (lf 1220629)) (node (lf 29140078370853) (lf 7449731143) (lf 68726725247036) (lf 29140078370853)) (node (lf 7315365933) (lf 136904298930389) (lf 3342667) (lf 7315365933)) (node (lf 103916265447589) (lf 53332622934096) (lf 123159664394326) (lf 103916265447589)))) (node (node (node (lf 4630683653) (lf 136352328261800) (lf 129757741859012) (lf 4630683653)) (node (lf 188435) (lf 1459212463857246212) (lf 811059) (lf 188435)) (node (lf 3154452519) (lf 1728595) (lf 3162371) (lf 3154452519)) (node (lf 12819226791) (lf 68725987057741) (lf 3187075) (lf 12819226791))) (node (node (lf 10134560903) (lf 4362575917) (lf 1071983720075411622) (lf 10134560903)) (node (lf 1270064576834265106) (lf 126457663250566) (lf 17114783975) (lf 1270064576834265106)) (node (lf 26940786647049) (lf 50583239688212) (lf 3227941) (lf 26940786647049)) (node (lf 106114751783057) (lf 53332690034775) (lf 123157382692916) (lf 106114751783057))) (node (node (lf 1216014783430647814) (lf 4362592315) (lf 16980484269) (lf 1216014783430647814)) (node (lf 532513) (lf 14027432133) (lf 17114833147) (lf 532513)) (node (lf 483375) (lf 119311441748167) (lf 3178821) (lf 483375)) (node (lf 483379) (lf 15101321423) (lf 1867876) (lf 483379))) (node (node (lf 3556941843) (lf 35738356260913) (lf 140203773452495) (lf 3556941843)) (node (lf 55528088969221) (lf 16040730831) (lf 139104999932092) (lf 55528088969221)) (node (lf 12684992677) (lf 136354476007636) (lf 3293521) (lf 12684992677)) (node (lf 846777897163571348) (lf 123709622460577) (lf 138552827412566) (lf 846777897163571348)))) (node (node (node (lf 13221568645) (lf 12685107355) (lf 129757741613220) (lf 13221568645)) (node (lf 712727) (lf 125358554316997) (lf 2023651) (lf 712727)) (node (lf 3154436103) (lf 6107619411) (lf 3252619) (lf 3154436103)) (node (lf 8781505959783715618958) (lf 6241820749) (lf 123154966773776) (lf 8781505959783715618958))) (node (node (lf 13355901063) (lf 68723570810925) (lf 66527500754985) (lf 13355901063)) (node (lf 6241394709) (lf 1695949) (lf 16712122584) (lf 6241394709)) (node (lf 468400752277356552) (lf 121510330671253) (lf 3309863) (lf 468400752277356552)) (node (lf 11879686313) (lf 69825498701903) (lf 1572928) (lf 11879686313))) (node (node (lf 88520417992845) (lf 69823350956079) (lf 1957999) (lf 88520417992845)) (node (lf 6509830161) (lf 15906480325) (lf 17114816699) (lf 6509830161)) (node (lf 1532079) (lf 8191327264458147414166) (lf 3211591) (lf 1532079)) (node (lf 12550824083) (lf 17114587355) (lf 2080894) (lf 12550824083))) (node (node (lf 696341) (lf 35738289045536) (lf 16040730801) (lf 696341)) (node (lf 10773348923201055662084) (lf 8781650092566125265038) (lf 69826438225983) (lf 10773348923201055662084)) (node (lf 3288719399) (lf 8255168603) (lf 3318163) (lf 3288719399)) (node (lf 4228177943) (lf 1013431976446263456) (lf 136354475212896) (lf 4228177943))))) (node (node (node (node (lf 1204359) (lf 106115288703145) (lf 1876069) (lf 139653278580836)) (node (lf 5704687637) (lf 869299194305118368) (lf 130857723101360) (lf 5704687637)) (node (lf 125906229502117) (lf 15101206735) (lf 572024230268092478) (lf 125906229502117)) (node (lf 7449468967) (lf 68725987057755) (lf 3342701) (lf 7449468967))) (node (node (lf 7231862348606289805445) (lf 68723839311931) (lf 495453140528414758) (lf 7231862348606289805445)) (node (lf 2214780949) (lf 56630687883271) (lf 2056371) (lf 2214780949)) (node (lf 127005338443943) (lf 14698602707) (lf 3178761) (lf 127005338443943)) (node (lf 26941055115281) (lf 139103053766869) (lf 125355600674856) (lf 26941055115281))) (node (node (lf 2751537157) (lf 139100906021045) (lf 59930162339885) (lf 2751537157)) (node (lf 10805797007) (lf 5436448837) (lf 2056315) (lf 10805797007)) (node (lf 101716168319113) (lf 1761367) (lf 3326251) (lf 101716168319113)) (node (lf 12953460905) (lf 123710025195735) (lf 126456722931776) (lf 12953460905))) (node (node (lf 10134659219) (lf 140200686117051) (lf 1648386740299874350) (lf 10134659219)) (node (lf 15101075617) (lf 6376005711) (lf 68727664902236) (lf 15101075617)) (node (lf 7315267629) (lf 123709622509781) (lf 3244363) (lf 7315267629)) (node (lf 29140413874196) (lf 1843297) (lf 136353669906516) (lf 29140413874196)))) (node (node (node (lf 2483101701) (lf 105565532881064) (lf 486445941139456036) (lf 138555109113976)) (node (lf 98966046916740) (lf 1613893) (lf 1007699) (lf 98966046916740)) (node (lf 1026915284316102788) (lf 123709085556881) (lf 1148555359906676926) (lf 1026915284316102788)) (node (lf 11879702695) (lf 53332555767885) (lf 3309935) (lf 11879702695))) (node (node (lf 2617434119) (lf 35738221977645) (lf 131407143297191) (lf 2617434119)) (node (lf 1476558856) (lf 118211393151111) (lf 17114800375) (lf 1476558856)) (node (lf 26940786663461) (lf 50583239802948) (lf 3211535) (lf 26940786663461)) (node (lf 11215908654132681342992) (lf 139103053717709) (lf 1474612) (lf 11215908654132681342992))) (node (node (lf 5167521805) (lf 139100905971885) (lf 15906676941) (lf 5167521805)) (node (lf 999903581216882830) (lf 7315497029) (lf 8523833435) (lf 999903581216882830)) (node (lf 828759099802173576) (lf 51682885648406) (lf 3326257) (lf 828759099802173576)) (node (lf 434227) (lf 140202833862871) (lf 1736788) (lf 434227))) (node (node (lf 172051) (lf 17114325179) (lf 17114718415) (lf 172051)) (node (lf 55528357437477) (lf 7449862223) (lf 139104127525053) (lf 55528357437477)) (node (lf 11879686309) (lf 123159866687700) (lf 3178833) (lf 11879686309)) (node (lf 103916265447573) (lf 53332622934048) (lf 125358687682646) (lf 103916265447573)))) (node (node (node (lf 4630814725) (lf 4228358203) (lf 129757741858980) (lf 4630814725)) (node (lf 5838659603) (lf 1459221259950268420) (lf 679987) (lf 5838659603)) (node (lf 56628003282983) (lf 5839167571) (lf 3187075) (lf 56628003282983)) (node (lf 11745419407) (lf 6510321741) (lf 3219847) (lf 11745419407))) (node (node (lf 11208302727) (lf 68723839311917) (lf 1108016365720617126) (lf 11208302727)) (node (lf 14698373275) (lf 745549) (lf 17114783959) (lf 14698373275)) (node (lf 468400752277372964) (lf 121510599237829) (lf 3309861) (lf 468400752277372964)) (node (lf 12953460911) (lf 69825498701915) (lf 125356405981236) (lf 12953460911))) (node (node (lf 11745239183) (lf 69823350956091) (lf 15906480301) (lf 11745239183)) (node (lf 794657) (lf 14832771277) (lf 16980599003) (lf 794657)) (node (lf 163831125229612) (lf 122610110881991) (lf 3195205) (lf 163831125229612)) (node (lf 417811) (lf 17114603743) (lf 1884262) (lf 417811))) (node (node (lf 46732801122323) (lf 35738289143856) (lf 140203773452463) (lf 46732801122323)) (node (lf 55528357404677) (lf 14966972615) (lf 1139548160517701820) (lf 55528357404677)) (node (lf 15906218149) (lf 6376104027) (lf 3342673) (lf 15906218149)) (node (lf 828761849185206420) (lf 1013431976714764496) (lf 139652339056726) (lf 828761849185206420)))) (node (node (node (lf 13221601413) (lf 12819325107) (lf 1892455) (lf 13221601413)) (node (lf 5838659603) (lf 116561924366468) (lf 2023635) (lf 5838659603)) (node (lf 6912598055) (lf 5839151123) (lf 3260675) (lf 6912598055)) (node (lf 1450033) (lf 8389369941) (lf 98967321215016) (lf 1450033))) (node (node (lf 13356032135) (lf 8389107765) (lf 66527500738601) (lf 13356032135)) (node (lf 6241624097) (lf 1794253) (lf 16712122552) (lf 6241624097)) (node (lf 101716168335525) (lf 990910679573217476) (lf 3162411) (lf 101716168335525)) (node (lf 106114751766673) (lf 69825364451415) (lf 116561118134336) (lf 106114751766673))) (node (node (lf 7674638256168252850316) (lf 8523341883) (lf 69826438291535) (lf 7674638256168252850316)) (node (lf 6510092321) (lf 13758931085) (lf 16846119099) (lf 6510092321)) (node (lf 12483674284) (lf 9076798002144061571222) (lf 3227975) (lf 12483674284)) (node (lf 102266662445202) (lf 140202699579599) (lf 117661971955796) (lf 102266662445202))) (node (node (lf 3556941829) (lf 35738154827808) (lf 15906513073) (lf 3556941829)) (node (lf 10773348927599370608644) (lf 1712209) (lf 69827176546398) (lf 10773348927599370608644)) (node (lf 4228259887) (lf 6376087579) (lf 3178861) (lf 4228259887)) (node (lf 4161159206) (lf 1013430876934635680) (lf 138553498501216) (lf 4161159206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3a30ac4c90a05 0x123c1974617862e 0x9ac0af461989ce 0x123c281426784ce) (w 0x73c04181e484d7 0x10a424a82028c37 0x10c02380008c3b 0x98408a81fe8c3f)) (q (w 0x14cc2a180fd02ae 0x145428d85170a3a 0x27405646218002 0x127c25285088c47) (w 0x113401182a08c4b 0x135c278833f0682 0x12441004627864a 0x18ae24b834e8c53))) (q (q (w 0x18b627884a50681 0x13c2317c1cf0401 0x12dc1af463189aa 0xd7424f83628c67) (w 0xd8e03d81e486bb 0x654095449f8462 0x18de24d84f08c6b 0x996132826902bd)) (q (w 0x1722134c4d509e9 0x18c231cc5fd01ce 0x165c2b2463b889a 0x18fe138815e8c7b) (w 0x1432320c4b10979 0x123c27f464384da 0x191e26a84f28c8b 0x57a324c25b0a05)))) (q (q (q (w 0x6140ff41bb8376 0x71c14641858312 0x192e0e781e68313 0x13ca326c44d09f1) (w 0x15f42b5464f894e 0x19460ab82bb0a8a 0x914126847102bd 0x130625984c08ca7)) (q (w 0x13d232ac5d90ba2 0x14942a346578496 0x1254208454782ae 0x196e26c815e8cb3) (w 0x12fa32ec4af097d 0x71c0a8465f8416 0x198e22084f88cc3 0xe0a332c4cf0a05))) (q (q (w 0xeb41fb466789ae 0x19ae24b83328cd3 0x77a2a2c54502ad 0x834104812902ba) (w 0x19be11881e48cdb 0x8fc2754671839e 0xf8c2ee46738732 0x19de0e781e48ceb)) (q (w 0x9f233cc4c909d5 0x96c0ff467b84b6 0x137e26f84ac8cfb 0x79233fc49109d5) (w 0x94c0ff4681892e 0xd361dd834c8d07 0x119415d863d0b11 0x1a1e24886488d0b))))) (q (q (q (q (w 0x1222344c4d50a11 0x164c28d468b831e 0x1a3e00085430d1b 0x1a46123824f02bd) (w 0xaec000868d0acd 0x1a4e0e781e28d1b 0x7fa34ac5930acd 0x14942914697839e)) (q (w 0x149603683348a47 0x1a6619784930819 0x1a5a34dc1eb041d 0x124c199469d84b6) (w 0x1a8626b84ac8d3f 0x132427384410905 0x1a9624881fe8d47 0x135c353c4530585))) (q (q (w 0x1aae11984ea8d53 0xfba356c3e30a11 0x115c16146af81be 0x1ac6244848305e2) (w 0x1202359c15f0282 0x142235ac48902e6 0xd5c25e46b786ae 0xda425e46b98a22)) (q (w 0x120435a845a8d77 0x1afe0a081288d7b 0x137435946c1831e 0x654284812909b6) (w 0x1ace01f86b906ae 0x63c35cc4dd02bd 0xbdc24486b50a12 0x12f435982b305e2)))) (q (q (q (w 0x10bc01f84b1097e 0x1a2c35f84888d67 0xeec04e83528d17 0xacc17884888d7f) (w 0xfc094818f0d87 0x50436146c5885e 0x1b16217803f0d8a 0x8342d8869d0b7d)) (q (w 0x19f2363c1130416 0xe0425686c9839a 0x120c16c82c3019e 0x65c0ca818f0912) (w 0xfc25881130252 0x1b1e363842d085e 0x16fc10486730b61 0xd642f584c90d8e))) (q (q (w 0xab435d835506ae 0x1acc25884bd0d8a 0xfca362c4b1097e 0x132427346c785fe) (w 0x50435185ba8d97 0x10bc25884bf0416 0x10bc35146cd8722 0x123c19846a38722)) (q (w 0x1b46119861a8d9f 0x83436686a30b9a 0x1a8e25884bf0282 0x1b3628e851b0001) (w 0x1b4e0ca818f0511 0x24270838100d5 0x7ac0f88109095a 0xe04067406b82ba)))))) (q (q (q (q (q (w 0x1433684ad09c2 0x654035820f0216 0x4a40ac815d032e 0x116a035c4bf09c6) (w 0x63c241848905b2 0x105a0f8c12902b2 0x1324273844100d6 0x1104147861880d7)) (q (w 0x7c21c0c4170832 0x1a8c271842f007e 0x2c20f8c6b30d8a 0xf9c1b7445b8092) (w 0xd5403544e18656 0x1774270835706b2 0xe4435184bd03e2 0xfc25886b30d8a))) (q (q (w 0xc9c26f406b885a 0x137e2a3859083e3 0x57a270c2cf09cd 0x20c32546a3824e) (w 0x1b5614985d48d8b 0x792347c68f02ad 0x1aac11980830922 0x150e2a181568d57)) (q (w 0x139a36bc49503fd 0x103236cc331091e 0x159c15d46db891a 0x1b76121815e8acf) (w 0xcbc247c48f09d5 0x135435b84bc8dbf 0x10bc25885dd0bb6 0x1b8622684168d6f)))) (q (q (q (w 0x13e40f681750215 0x1054012829f05b6 0x1a6e09f869a8dc7 0x432372c2d70901) (w 0x19b2086c1ed02ea 0x7ac34d810b000a 0x1aa42564005827e 0x12c425f8177000a)) (q (w 0x135c37283b0800b 0x1b8c08684f309f2 0x12fc1aa813f000a 0xfc1f384b1097a) (w 0xab4195842d085e 0x43633581e6800b 0x9a09fc08303cd 0x24406780cd00ba))) (q (q (w 0x12b40ee821f0012 0xb0c0af84d7016e 0xc4c22a844d053a 0x50c345848305b2) (w 0xd5c1ac83550282 0xfc1f384bd097e 0xab409380050656 0x197c258842f085a)) (q (w 0x1a40ef40058962 0x147428d861e804f 0x1a622c841680bb 0x9e1048027019d) (w 0x12fa048c3550979 0x57401340cd8962 0xfc0948195032e 0x50e03e8334804f))))) (q (q (q (q (w 0x12b401386c90b79 0x120c22982c309ae 0x44c258835706b2 0x4a40c782ad085e) (w 0x1adc00280cd007e 0x140a002c42d00d6 0x1425e40278922 0x1625880910962)) (q (w 0x24628b85150001 0x1603580050bb5 0xd42035c3930661 0xe4c1f74197813a) (w 0x7ae06b83ee83bb 0xa0a10fc0990161 0x1354285429d81c6 0x12c41b784bc8627))) (q (q (w 0x161f3832b000a 0x62c232825709bd 0x80a1aac4ff0a06 0xda43614357839e) (w 0x12fc36085cf097a 0x14217803f0962 0xd6601f8128800b 0x10b61a884970405)) (q (w 0x1062217c09d0546 0xeec1f744ad8536 0x140e03f80b289bf 0x121228ac09d0859) (w 0x9bc2894517833e 0x14760e681f68a37 0xd7a30fc39109d5 0x18f42bd465f8646)))) (q (q (q (w 0x19ae1e2863d8576 0x1b7228dc4dd0a35 0x1104276466d8492 0xe1406883fa8d17) (w 0x1aa635985dc8d37 0x9fa359c0eb03d1 0x13aa35bc23901aa 0x125420746c1873e)) (q (w 0xb6424146c383ce 0xda426142d98912 0xd4424984248987 0xa1c0da866c884b) (w 0xdac26046c98516 0x1b760db828a8983 0xd6a371c39f0661 0xf1c1ad46e5879a))) (q (q (w 0x1242cd46e7864e 0x1bae0e0828c8dd3 0x15c42abc5970aad 0x1b0626486c08ddb) (w 0x56c0ec810f03e5 0x1bc624984288ddf 0x13ca375c2490dd5 0x70413246f38882)) (q (w 0xff237ac287051a 0xf441fe46f7860e 0xc1c1e683fc8df3 0x1bf60c7828a8df7) (w 0x1bfe124866d04ca 0xa1c14681bf04c9 0x6d402b819c837f 0x92433686ff04ca))))))) (q (q (q (q (q (q (w 0x1bc41a841b5837e 0x197e1b3865e8de3 0x13ca37fc43d0bad 0x128c2854701889a) (w 0x1b7613386dc8e07 0x1422382c4a903e5 0x12a40fb470788d2 0xb8617080528e13)) (q (w 0x7da291c5230001 0x1004213470b8212 0x1c3e1e786328e1b 0x142a27bc4c709ed) (w 0x99414547118d72 0xeac1a0471381ce 0x64e0c986b88e2b 0x1c5e126824502bd))) (q (q (w 0x140238cc4030861 0x11c435c471b8992 0x182a38ec5110a1a 0x8e42ed471f8472) (w 0xaec34a85588e43 0x18fc38e4297852e 0x156625a84690a36 0x13c434ac4a30835)) (q (w 0x57c137850c8e47 0x126c28847258d72 0x12cc35d450f8a1e 0x130e25984c28a23) (w 0x6d20dfc0e3037d 0x148400041b581c6 0x146628c80008a43 0x55a000c51f0001)))) (q (q (q (w 0x15040ab451f8a7e 0x14fe2b182ba82af 0xaea2a0c5650575 0x15ac15d45638ad2) (w 0xaee2b682ba8acb 0x134a190c5790641 0x165429c44d38b32 0x147e2ca851e8a73)) (q (w 0x14b229fc5950a7d 0x165c2c0452d8b2e 0x14662cb85188ad3 0x15020abc59702ad) (w 0x164c29a45418b2e 0x157e2c9855e8a6b 0x158a000c58d0001 0x15f42ba45638b1a))) (q (q (w 0x14862be85208ad7 0x14aa2b2c57d0ac9 0x154c2a7452b8aa6 0xafe15f86268a9f) (w 0x104a2a9c0f30d85 0x19640f1456d81e6 0x10fc2ea457581e6 0x74c0e8868e8af3)) (q (w 0x15f60f481e501e2 0xfda2c0c17909e9 0x5c40c9458d860e 0xa2c143850d0a1e) (w 0x64e25b83e304da 0x7ca2c9c28f0689 0x165637781d90042 0x1a322aac5550529))))) (q (q (q (q (w 0x50a2cbc31b0632 0x1f405941438726 0x13d40b9865a8b33 0x1354286417389f2) (w 0x840bb810e8c4f 0x13d425381f303ea 0x16540fa410f89f2 0x254366417783b2)) (q (w 0x4dc07785448b2b 0x196613081fd04be 0x2ca332c3b70cc9 0x46c38646bb80f2) (w 0x2c40fe813a8d87 0x1c9e04a868c8ddf 0x1962394c4c709e9 0x11c02180950a42))) (q (q (w 0x148a32cc6ef015a 0x204039872b8132 0x2b2396c0b30162 0x148a397c09500e6) (w 0x1cbc39680470086 0x1cbe0eb82008e5b 0x4542a14731812a 0x12dc1f186268e67)) (q (w 0x1cde25b86268e6b 0xb0a39cc38507dd 0x125c100473b87b2 0x1cfe26c84f48e7b) (w 0xf8c3a0c26d0e6d 0x103c07a82948e87 0x1bc0614745881a 0x25403780ac8e8f)))) (q (q (q (w 0x1bbc02e85428e93 0x8d413e825504b2 0x148202ec74904fe 0x24c1af474b80de) (w 0x1d3e13682888e9b 0x1caa2cac0990b29 0x2cc3a480b100f2 0x1d461c883f28e57)) (q (w 0x19aa3a9c2530511 0x1d5633c84eb0996 0x19ac2a282170a01 0x133427547578aca) (w 0x1402116c22d0eb3 0x14123adc17f0302 0x2423aec17f0302 0x102c0588139005e))) (q (q (w 0xcbc024808100e6 0x15ac18c83050662 0x112c2bf85850a7e 0xfcc1f782cb05ce) (w 0x121a3afc16701ae 0xaea3b0c50108ba 0x99c39b47638e5a 0x2ca3b2c64708aa)) (q (w 0x1cb42bb476780da 0x1dae10a81fa8ed3 0x10c058802f0271 0xc1402485988edb) (w 0xfcc1f782e70ed2 0x1d7c34c829101ae 0x112c2b4854a8ebf 0x1da60b382cb035e)))))) (q (q (q (q (q (w 0x1dbe29f857f0895 0x4e23b8c1670596 0x9941444773808e 0x1dde0b3876e8eeb) (w 0x5fc0be86a50eb5 0x100423284fe8d4b 0x147c2a44779891a 0x15ba3bec1af0ef7)) (q (w 0x7fa2b7c3050a7e 0x10342098495025e 0x58c12f877c8eff 0x15bc16384130efe) (w 0xedc13986a50ed2 0x59c225478185ce 0xa54291855a8897 0x1a323c2c0150f07))) (q (q (w 0x1dbc3c2841301ea 0x2c41db80630132 0x1240d383030166 0x2c40998202834f) (w 0x1e1e00a80b28edf 0x146407a80470826 0x12543b780950132 0x155c2b4844b0e8a)) (q (w 0xf122abc3050ae2 0x1e021e2c5190af6 0x17720d3c2e7034e 0xfcc12581a70eca) (w 0x1dfa0d3c3ef0766 0x15bc3b8825b058e 0x15a61db82e70b7a 0x1dfa2bdc1ab0b79)))) (q (q (q (w 0xb1c165850d04a6 0x17742ab84d5096e 0x11a436185c68aaf 0x173425b868908ba) (w 0x15ec2b485568ecb 0xb9c1d9875f034e 0x69e06b83f307de 0x13442abc4650a01)) (q (w 0x15a624a842889a3 0xaea0d3c1a70bb5 0x59422181af0a9e 0xedc1de84e70eb6) (w 0x8122a7c4c90cf2 0x7fa2bdc17f02fa 0xb9c3b1475f82fe 0x139c22183b707e6))) (q (q (w 0x9d43b047718992 0x126213ac4c9033e 0x1d5c0ea84650802 0xc842b2858f0ca2) (w 0x2cc05880630ac6 0x1dc413a854f0092 0x1d6c0b284410886 0x132433c83b709ce)) (q (w 0x9d61f982e705fe 0x15ac27384430609 0x6bc3be854d099a 0x15360b284ec8643) (w 0x15ac182454f888a 0x89c3ac45638a8a 0xb9c2a783208ad7 0x1443a3432187e6))))) (q (q (q (q (w 0xc142b8852d0a32 0xc12028c0470086 0x264296c6cd0ae6 0x2c409c809501ea) (w 0xb9c335837f00a2 0xdfe071874e80a3 0x139a028c05107e5 0x163e22182c70db6)) (q (w 0x153c190817d00a1 0x14606b83f30b1e 0xfcc2c782e70ac5 0x1bb418243218ad6) (w 0x1440d083208ac7 0x1b32028c0d70a9e 0x8b42a180790132 0x68c05980b100c6))) (q (q (w 0x35c13a80510092 0x1732028c1a70a9e 0x1440f541a387c6 0xc6018842880a3) (w 0x5f60c0817d0e19 0x75428c80990edd 0x69e0d7877d0a96 0x9d628784690c15)) (q (w 0x2ca190c7650b95 0x103a2a7c0470102 0xa442cb46db8802 0x1e1a376c331066a) (w 0x18c291470d808e 0x4d407a80b30162 0xc601780308e8f 0x4d424a8769081d)))) (q (q (q (w 0x1d5e058876f0af6 0x112a14ac2c70529 0xf8c30947598596 0x1dc623484888ecb) (w 0x161c04887470ee5 0xadc182457f8afe 0xb4c20947738572 0x1bc366477d859a)) (q (w 0x25428c477f8ace 0x2c42a580990f03 0x58c09a80f5035e 0x1c34393876e835f) (w 0x1ddc2078413092a 0x16a2a5c76d0efa 0x146429780550182 0x2c40598099012a))) (q (q (w 0x152c09a80f5035e 0xfac1f48377077a 0x162c174846480ab 0x123438686cd09fe) (w 0x103c209876d012a 0x1da40d787570db6 0xcb4206405b8d4a 0x1d643bc80c18e8a)) (q (w 0x1d1c2bf855b0b22 0x19920d7c2c9025e 0x6bc09c854b03fa 0x2c40598099012a) (w 0xfc402d80490602 0x156352805480b7 0x6be0fc84a709e9 0x1d7402d41fd8496)))))))) (q (q (q (q (q (q (q (w 0x15606b805100aa 0x155a02dc2d30eed 0x19442a082570b12 0x1df420786db091a) (w 0x1b410a851c85a7 0x4d409780b30cfa 0xef402d82d301d6 0x9cc028812d06ee)) (q (w 0x1540d281a101be 0xb4e2a38586825f 0x123427f43018896 0xe2432882e90182) (w 0x95c18085470ab6 0x1b43b5822104f2 0x4b407581350166 0xb240d281a104e6))) (q (q (w 0x1992060c0df07e2 0x16e180805b04ae 0x103c36d848d06a9 0xc04207405b80b6) (w 0x141427f8257091a 0x304164805b05d2 0x37c028812f07e2 0x15602a81a50342)) (q (w 0x143a02dc32d0f09 0x182c3b280c188d2 0x68c190412f8c26 0x143c22e86c28603) (w 0x184c3b2826d025e 0x2cc036830103fa 0x7f61c280eb026a 0x1042180c06f00b5)))) (q (q (q (w 0x2b424a81d700b6 0xc863be876d0ede 0x160c225805b0825 0x2543be876d0d9a) (w 0x2cc03c80b30642 0x98c0a981a680b7 0x103c24a81ff02fe 0x42bf85510896)) (q (w 0x16c02380490266 0x1db43be8321012a 0x14402a80d703fa 0x112c037857e8003) (w 0x2b409983010826 0x1563be876d0162 0x88413c82550a85 0x26403686cd03f6))) (q (q (w 0x3d405880b3012a 0x6940d080eb026a 0x1e0c19680b280b7 0x151412a81ff0266) (w 0x112c209840f092a 0x68429185210b0e 0x1aea099c77d034a 0x2540998135808e)) (q (w 0x85402d876d00aa 0x37c1398051025a 0xba427f40018002 0x9e202ac3bd07e2) (w 0xe64000405b84ae 0x10c10f400180a2 0x600085d480a3 0x1532099c0130271))))) (q (q (q (q (w 0x11a4289415382ce 0x3d4023813c834f 0x87e098820283fb 0x152131c00100b9) (w 0x9a42ee85670e52 0x176a174c5db0496 0x1b3417443018496 0xe241cb87490b7a)) (q (w 0x402881fd0732 0x98e06b8263070a 0x176000805d0b79 0x1cca174c0eb0825) (w 0x1243aa813b0482 0x1d243668573060a 0xfcc1f782e700a2 0xfcc0fe858f045a))) (q (q (w 0xcb63a680b08643 0xd5616382cb0d31 0xc6c02180490a59 0xd5403e83310166) (w 0x153c1f983ef05ce 0x184c3b2864287d3 0xfa613183e887d7 0xa5614a82c70ac5)) (q (w 0x10042ee8737025d 0x194100849904a6 0xedc1bd837d015a 0xecc28c85410f02) (w 0x19617383050ae2 0x2a404a86590789 0x1254098820303fe 0xadc165840d0826)))) (q (q (q (w 0x12414a804300ca 0xfaa032c1fd05ce 0x150a097c5dd0e82 0x1cac366859109a2) (w 0x4bc05880b300c6 0x129c377811b022a 0xbc0fe81f90942 0x2cc036813b0162)) (q (w 0xc0409e80ef01d6 0xc8417383b300ca 0x402e83f307de 0x11bc344400184c6) (w 0x93c22a864680bb 0x35c1f4800080cb 0x11ac15682fc8003 0x4be1f080590616))) (q (q (w 0x98e16382cb0c31 0xb2c2b285850891 0x19e427383b702da 0x119214ac3f307de) (w 0x42ea42fd8b22 0x89c02d40018af2 0x6840d2854480b7 0xc1612e827c8603)) (q (w 0x1742185c3e50585 0x110c27640018002 0xdf6024813a8643 0x9f21e2c44309cd) (w 0x95413c43e984b2 0xe641f74413844e 0x6941e286508897 0xef41db827d0342)))))) (q (q (q (q (q (w 0xf162b5825b0992 0xd92268c4a30a25 0x42ec451d8646 0x10c03e86ec8003) (w 0x1a1c100452d808e 0x1506133871c8a5f 0x7040db82670e21 0x153616584e68a97)) (q (w 0x15dc3b983550add 0x136427943558e5a 0x96c1e286148aa3 0x1ac421843c58722) (w 0x70c28484a309b6 0xd520e1c55908d2 0xb9c1f743558876 0x175c1f983550aaf))) (q (q (w 0xe441e285dd0386 0x1c920e1c6e90092 0x19439b86890336 0x1d8c1c7852c86ab) (w 0x17740ee83bd076e 0x173c0e185db06aa 0x175400084b30a22 0xe3e12d86148387)) (q (w 0xecc28881dd0b9d 0x70e2de80010386 0x57c348845509e5 0xc8c1b4832c878b) (w 0xb6c161432d8966 0x10ca1a1c3410686 0x14b623485090946 0x14242adc4a30861)))) (q (q (q (w 0x14b423480050ac7 0x15be138871c8a5b 0x15c61cc823909d5 0x159a1f4c1a107d1) (w 0x19f22b9c3bd076e 0x117428245778922 0xbfc13e819f0912 0xcb42e7457f87e2)) (q (w 0x70c2cc81c30002 0x16161f185ea865b 0xf6c1f087670685 0x16141a1c32306d2) (w 0xda41a043db84b6 0x15fc33a45858646 0xf6e1d9800107b6 0x41ed83430b7d))) (q (q (w 0x7720e1c32d0386 0x70e19681c30766 0x6d4364819b0cd9 0xfca0dac0e3037e) (w 0x6dc0af432d8606 0x19413343438382 0x82425984be87b7 0x600081c30aff)) (q (w 0x24c0e1c2a306c9 0x6d60da859a8b17 0x22000c0d70001 0x96c29745918116) (w 0x16661d983f08a5f 0x12f2321c2210de5 0xca400446598966 0x19d626484fe8653))))) (q (q (q (q (w 0x18c2343c46f0d79 0x174234cc453075e 0x9c428540018002 0x12bc25e46bb88e2) (w 0xcf619e81f88d7b 0x1b8a364c23704fd 0xb7415046e380fa 0x110c14886188ddf)) (q (w 0x155e2ab83f28c33 0x1bce030801900bd 0x3ea0d4c1a904fd 0x20419a40fb82d6) (w 0x1aa4219416b8526 0x1aa625784fb0862 0xad2386c23309d1 0x64029471185f2))) (q (q (w 0x13c200cc05f00c2 0x11a42a54053889a 0x115427c4727896a 0xd7c17b82b48e53) (w 0x1bac133828685ef 0x114408384168e57 0x10c400284328e5b 0x1cce2018416800b)) (q (w 0xd823a0c4030829 0x2342c843618646 0x12c420180048b23 0x113431b84be8e8b) (w 0x1d1e1d584f88c6f 0x1d261c383b507dd 0x54e11b815304fd 0xdee1bb837b0661)))) (q (q (q (w 0xd020c4c2070311 0x80a3a6c33f0046 0x35c05647558236 0x1d6611c86c08eaf) (w 0x2b23aec0d707e5 0x1d9e06b876380f6 0x143a3b4c0df0159 0x8841b1476b88e2)) (q (w 0xfea3b7c4f50edb 0x12d40d347738622 0x1c1e25a8706834f 0x143a24cc1cf0931) (w 0x19ba3bbc46f07a6 0x1df60e78779810e 0x143a3c0c3d70a1d 0xd8a3c1c46f07ca))) (q (q (w 0x73c24f4785839e 0x1e1e26a86ba893f 0x7d23c4c25b04ed 0x96c13c478b8412) (w 0xd8e11f83628f1b 0x294387478f839e 0xd6c01e835e8e1f 0x12cc1b584bc807b)) (q (w 0x14b6258852c8f23 0x105a354c4690d51 0x8020f6c4f303da 0xabc1b24793813a) (w 0x1e561c281ea855f 0x1e5e24d84a50079 0x122a3ccc0d504f1 0x92c0c4479b838e))))))) (q (q (q (q (q (q (w 0x1e7602480b28313 0x121a2a8c44d0aa1 0xf1c333479f8322 0xf2426d83828ccf) (w 0xbcc17a850e8707 0x1e8e12d82008f43 0x12fa355c3910d55 0xbd424147a58412)) (q (w 0x1ea623984828f4f 0x12223d5c0d904f1 0xad41ad47ad88de 0x1ec63d084868f5f) (w 0xcfa3d9c32706bd 0xf4c02e47b58756 0xcee19d841880bb 0x1a1a3dbc23304f1))) (q (q (w 0x80a343c2bd060e 0xac419447b98c56 0xac625c835d06be 0x10c20ddc1b10375) (w 0x12d421b4329896a 0x984328435f88d2 0xdb425e47bb84be 0x1ef6012810a897b)) (q (w 0x64a3a7c0e70e9d 0xc9c333419381ce 0x18ac1004667874a 0x57a3dfc09d0c57) (w 0x13d427881790436 0x1f0e1dd86168f83 0x2b2225c0d90895 0xecc1a747c581aa)))) (q (q (q (w 0x1f26220840e8f8f 0x191a322c645069d 0xf3c31347cb88a6 0x27430b4627896e) (w 0x1cd612987348f9b 0x1f3e23484b50625 0x1f4622e83b30a1d 0xd923e9c2dd053d)) (q (w 0x144e28987d5894a 0x1f5e26483bb09fd 0x19b23e1c09d0f85 0x1b7639586eb0dba) (w 0x198a395c3910661 0xbcc1ff46638442 0x1f6e1dd86ae8fb3 0xa7a3eec0df04fd))) (q (q (w 0xc342454025804a 0x12bc3d247df88a6 0x1f8625a84be8f4b 0x121bfc1cb06fd) (w 0xe9c15f40058962 0x1f8e21c86da857f 0x1b0a30cc39b0c31 0x127421b46c38876)) (q (w 0xb242c74435886a 0x98e1cd8262886f 0x180a1aac4b706a9 0x192a2c7c43d087e) (w 0x1e43a547e581e6 0x1f9e37f85a28e97 0x85c03180310d1d 0x4dc0f381e302fe))))) (q (q (q (q (w 0x46c0e786970406 0x4dc0b281e28063 0xc608d81cf0062 0x73c018800d03cd) (w 0x3e40f340318272 0x1c04251841680c7 0xb7616e84f881f3 0xd423f4c2db0049)) (q (w 0xfe204bc31f012e 0x1b5c213437186e2 0x1fae0c0817f0daf 0x69a3f6c09d015d) (w 0x93c27c47ef89aa 0xc9c1b2424f88aa 0x75c10147f1896e 0x138419747f3813e))) (q (q (w 0x58c07f432f8736 0x138604e87b881ff 0xd923ecc7d907f1 0x6a23fac4b7079e) (w 0x18a428041a981b6 0x15862b082aa8fef 0xb261f882c907dd 0x14f6290853d0245)) (q (w 0x149e02580910a4d 0x14de07e85210a6d 0xc023fcc4af0d11 0xc0613c827f04aa) (w 0x1fee1018495084d 0x79a16ec2db05b9 0x194c18947fd81e6 0xee41da85668fff)))) (q (q (q (w 0x1e4e0e78792876b 0x10c2400c0390565 0xaaa401c433007e 0x7fa402c5670abe) (w 0x46c09d48078236 0x201e0e788069013 0x812405c083015d 0xa8c21a480d89fa)) (q (w 0x15862918560901f 0x10ba17ec54705f9 0x10be21984310226 0x1ef620b87bd0829) (w 0x20461dd809d0a5d 0x159a409c2e70d19 0x9f21c6c38d073a 0x9c0ff481581be))) (q (q (w 0x27439e8196804f 0xeac191874c8e7b 0xd2e1a58204902f 0x206608d85690cf9) (w 0x1bc615380a10de1 0x206e265838b09cd 0x15a608d856903fd 0x81240ec4a103e5)) (q (w 0xd2c013481f8236 0xd2e08d825b1032 0x13a2410c03f0569 0x3cc0f148238992) (w 0x209e1198692904b 0x20a60d580db0cf5 0x150a415c3150661 0x84085482d8b2a)))))) (q (q (q (q (q (w 0x42e04a80ac8043 0x3ee20880fb0819 0x10361de845f09fd 0x3d607a82930821) (w 0x2b2208c2210f19 0x464366482f8b2a 0x37c3db41198a86 0x7ae1cc81ea8f6f)) (q (w 0x274016802b0859 0x48c0ab853a805b 0x97412b854482af 0x10b6089820484af) (w 0xcb2246c48d084d 0x484378432d872a 0x60c0c584268a77 0x3cc2008030884f))) (q (q (w 0x1bc611c87aa8063 0x19d23d5c0170279 0x1fcc346483185da 0xa4c01688050236) (w 0xccc3f6837b059a 0xc5c0cb82eb0662 0x2ba346c09d0c2e 0x1f434648338086)) (q (w 0x14ac069804a8d1b 0xb34149802d0576 0xccc31187ed06f6 0xc5c0cb82eb0662) (w 0x1fba295c09d0c2e 0x1f429547ef84da 0x96c280452b8d1a 0x4e407f813a8d1b)))) (q (q (q (w 0xbac008829681ff 0x185c1bd8351015e 0xc5c1988333059a 0x81209cc52b013a) (w 0x4e214bc7f70846 0x8c40f4413980fa 0x11dc1388312859b 0x443d54317896a)) (q (w 0x6bc22082e888ef 0x3409941af89f2 0x34009813c8267 0x11a42018328827b) (w 0xde410c84d285d3 0x224078864a8433 0x88435987228113 0x7a2078c44d0c9a))) (q (q (w 0x10ca1bcc0ed0476 0x134e25a840308d2 0x1052215c11b0855 0x27c397452b8946) (w 0x185e08d82aa813f 0x117424a86830a1d 0x10ae08d842b0852 0x16b42dd87ef0b71)) (q (w 0x1ace1cf84ec8d07 0x1c4a391c0e50ee5 0x1c92397c1c70dd6 0x9c43b547ab8d76) (w 0x13b23f7c6910ed7 0x12440f14445888a 0x20de04185b4906b 0x9e23f7c7ef04d1))))) (q (q (q (q (w 0x6f40af4839844e 0xf74185483b8366 0x5f60be827a8617 0x48a13dc3d70fdd) (w 0x20429141238306 0x58c13f407380e6 0x20f623c84348103 0x14aa41fc30707f5)) (q (w 0x3f2295c053089a 0xd0c14440fd82d2 0x81c073872e9083 0x210e0b086508e5f) (w 0x10ca034c10300d1 0xf5441f484588da 0x21262398486908f 0x212e34884ef0366))) (q (q (w 0xed2426c3b30ed5 0x8c3e9484f8d9a 0x57a011c419082e 0x7d40fd81d90202) (w 0x1f4e152835283eb 0x214632b849b097d 0x1582088c0030221 0x65c28080330846)) (q (w 0x15be2b7872490a7 0x992392c4030dc1 0x215614284f308aa 0x10d242bc1cf0f45) (w 0x44c101485988ba 0x1026204833290b7 0x186a169c2d30891 0xa8c42c485d8442)))) (q (q (q (w 0x14c25186e090b3 0x6c60d8817290bf 0xa7a430c00f03d1 0x6440b948638006) (w 0x1004079840e82e7 0x1e7606e879c90cb 0x1b1222dc0dd08b5 0x4c4057486781e6)) (q (w 0x2740e782030d8a 0xde42be40af8106 0x7a433185528263 0x154e126826486f3) (w 0x84a0a7c1bb029d 0x6c414441bb83c2 0xe761ce83308363 0x186a2bec0d10ea5))) (q (q (w 0xb0a07ec6c501fa 0xe140784663860e 0x1b162a8834281e3 0x120c26b846b0585) (w 0x5d40b782dd0e02 0x100c20b87bd082a 0x10f42e285c7089a 0x1c1a0b7c12d087e)) (q (w 0x9cc10741758616 0x1d4e137815e841f 0x2192434c18f0905 0x10ec36d48658876) (w 0x21ae23984808db7 0x2162434c19910d1 0x9bc31f48598226 0x105c16e80248c7f))))))))) (q (q (q (q (q (q (q (q (w 0x113438084a3082a 0xb761ea83f6804b 0x12602480db0165 0x1ef627884a30f79) (w 0x942436c0430161 0x3b40f1486f8436 0x78e1ec87f081db 0x8623f8c367102d)) (q (w 0x824428421989ca 0xd561f1835489cb 0x1faa404c43d1011 0xdb426247eb823e) (w 0x214613783c4902f 0x7b2138c4d504e2 0xa7c20e41ed889a 0x1b8608286e090e3))) (q (q (w 0x1f3a439c253100d 0xc5e26a831710a2 0xc2a43ac0d90f19 0x1e1c3d586910f96) (w 0x1e1e03284af09aa 0x150a0bbc24702ed 0x1a440fa424783aa 0x15e62bc85a283eb)) (q (w 0x163c2d384390b51 0x169e16a829e8b1f 0x122a3d5c49b1089 0x36413f819f0d8e) (w 0x1cfc0af48778442 0x10e42eb473f8d22 0x12f42e948798baa 0xde6079837890f7)))) (q (q (q (w 0xe9c43ec3af0585 0xecc1dd868290ff 0x13542c086308d07 0x158617685608b03) (w 0xb0a318c1a10609 0xa32440c3a5075a 0x57a0b9c28702e6 0x12c425e41918322)) (q (w 0x220e10680cc8963 0x221611282350a89 0x221e114823b0a89 0x1fdc22e880f0e79) (w 0x10b604e842d013a 0x22262d6880f84b6 0x55a445c31f0a79 0x60c0168169042e))) (q (q (w 0x1e4c10187ed0cee 0x85e04e81cf0c96 0x1ee442cc8590c89 0x87c10b488d8d7e) (w 0x16bc04e81cf0c96 0x222a10fc41f0fda 0x1efc3dc834f04c2 0x2040f4488b813a)) (q (w 0x2744464081845e 0x9141a1488d8776 0x22460198352911f 0x10d2449c0a10406) (w 0x11fc23c814d1002 0xaca21ac3fb107e 0x20f441f84350222 0x135c161411187f6))))) (q (q (q (q (w 0x200614c82c2886b 0xd4c32280430ac1 0x26c43645618162 0x2222436c74b107b) (w 0x87a444c21f00f6 0xf04429489580f6 0x1cf43df8349040a 0x22444454349813a)) (q (w 0x442429c09d0f72 0x135c35184f100a6 0x6c4161824d048a 0xecc12980e7108e) (w 0x107c1a38853085a 0x4e42d883ab025a 0x16d403c81c70fbe 0x35c2b04111911a))) (q (q (w 0x1a0c1a7831f00f2 0x1c4a0d8c273013a 0x5cc12682450686 0x16d40b9c3ab01ce) (w 0x444109859f0362 0x4e444488950b62 0x16d2088c21f083e 0x4e42d884b1111a)) (q (w 0x14f2088c8950222 0xf9443e41838306 0x1c1c35d87c107ba 0x6c625a84d50f9e) (w 0x4442dd81390b62 0xc741a74111912a 0x1b42c9421f877e 0x14821dfc3790aea)))) (q (q (q (w 0x1ed203ac075010a 0x1d444342a18542 0x12c6118882480eb 0x188a031c08500c5) (w 0x2743b3408580f6 0x15d60e787548ac3 0xf7413486530a1d 0x1e0c34c82c310fe)) (q (w 0xe9c161459f84da 0x1ec04d81308ca7 0x116a098c07b015a 0x4040f9445b813a) (w 0xcf420d4683840e 0x1a8e2cf85dc867b 0xf14161826f0f05 0x1aee1b9834084df))) (q (q (w 0x99e12682670ffd 0x20923aac6ef067d 0x190e0e788650c86 0x113431b83370829) (w 0x14ac26b8800866f 0x824262441580a6 0x1e2c25388548a57 0x5dc08783430672)) (q (w 0x5de12582090a56 0x5dc25f849d066d 0x5de2de82090a56 0x11041a2828f0ad9) (w 0x1f24278456d894a 0xefc41284a5092a 0x13d21dfc0f30756 0xefc11087470ada)))))) (q (q (q (q (q (w 0xde61d5837900da 0xafc1dfc30d0585 0xeac14083ff0fb2 0xffe43985fa8503) (w 0xc1c41f82fb090d 0x106c01083448adb 0x1c5c1a188488043 0x8741284245848a)) (q (w 0xf24383421d8706 0xeac31d85dc84a3 0xe0e1f2876a868b 0x135c16180e7108d) (w 0x164c0d743c98cae 0x6be32b84a50496 0x92c3a384530791 0xeac13d43c98756))) (q (q (w 0x8843c243e58bba 0x1e0a31bc4f50b27 0x15f4056478584da 0x1dba2bec09d0f26) (w 0x1dbe2da81cf09aa 0x1aec18a87c70c49 0x2741a380ad00da 0x1dbc39f847101aa)) (q (w 0x16d235dc5c30b02 0x1dbe2e180d5010a 0x12242fd82f30e0d 0x7e407581450fc6) (w 0xf1432381d90882 0x1b41c1869103ea 0x27406a84d5015a 0x21fc20a414588de)))) (q (q (q (w 0x20ec3d4815e8f17 0x113425184d900d2 0xafc353862c80d3 0xb0c192821c89b3) (w 0xeac34c82690b02 0xf4c437850e843b 0xeac134846f0b02 0x9ec2ee42698bba)) (q (w 0xa82134c3ab04d2 0x105213dc3ab0e9a 0x1452150c05300d2 0x1ec2be43258236) (w 0x15f6033808e882b 0x9ea2c0c3790b59 0x1d1c27a8453094a 0x1ed2140c3ab0502))) (q (q (w 0x1d1c27a86ef094a 0x205a0f7c1ef011a 0xc1c16e420f841e 0x7ba16ec3ab09b2) (w 0x126c25e41ef8756 0x1cfa26cc3ab00a6 0x46c018424f849e 0x17140f0816f0063)) (q (w 0x5d42e3416f8b42 0x167c34c84d502de 0x1e0c1c1875282df 0x135432185a28707) (w 0x190e12987d08c5b 0x16a2316c62d0ba9 0x1a6426a81750962 0x12c40ba86028963))))) (q (q (q (q (w 0x18b434c84d5039e 0x1dac428416f82de 0x16bc185845d0a1e 0x1a6426a85a30d86) (w 0x1dac1d3826e82eb 0x13542dc830b0fde 0x5d60ba81b10d32 0xb0c1d383dd0fdd)) (q (w 0x16dc0d8c2710f06 0x5be0b7869902ea 0x5d621c80310b45 0x5d40f081110bad) (w 0x1a8c2e641758baa 0x5640dc801884df 0x129404687548033 0x92c32b81af09f2))) (q (q (w 0x16f41b980d70e72 0xd1c2d1843f0b5e 0x5d413783bb0976 0xc020acc5d302de) (w 0xe5c1f94175910a 0x5d61f48174835f 0xd3417682c91009 0x1994135850501b2)) (q (w 0xeec297825b0142 0x15e42d185dd0696 0x17542e9816f02b2 0x9bc2cf85ac8143) (w 0x1a640d841598ac2 0x4c20acc15904de 0x4c6118827f0342 0x1134125824d0f79)))) (q (q (q (w 0xbfc240416f8c9a 0x117406b83f10343 0x113402984c709fe 0xeec3ca81590776) (w 0x145a0acc0a102b2 0x37c1f8827f05fe 0x17741dd84ff08ba 0x14c263844d0c76)) (q (w 0x21da0d8c64d0442 0x6e60d88385089a 0x191c2d580d90261 0xe143ed844d0372) (w 0x94c3d841318362 0x11bc13f8279033e 0x88422685bb0586 0x9ae23986908373))) (q (q (w 0x9fc0cf86c7090d 0x11340dc82c304d6 0x8841d783a7070a 0xfca0dcc1b10262) (w 0x41c0af84730342 0x129c16185bb067a 0x1c042a886470946 0xe1422680d90372)) (q (w 0x4c40d883af074e 0x5640d883850fb6 0x1fea050c5d30142 0xf9c05041318236) (w 0x6602b801882b3 0x15e18e809d069d 0xd4c17283890efd 0x6861f883ef0592))))))) (q (q (q (q (q (q (w 0x6841da8303035d 0x1b3428c85290096 0x2c4016800d00de 0x35c04e812d015a) (w 0x1ec10b404b82b2 0x11bc179868882b3 0x1c0443f849d1096 0x68626a86e10c76)) (q (w 0x6be3dc842106a5 0x6c62e384390b89 0x7a40e9809b0a6d 0x1ec0f280ad0102) (w 0x218405940818462 0x206118807b0102 0x12ec10981730141 0x16842c085c48137))) (q (q (w 0x26e2c780a10136 0xfd424484730869 0x6dc3ef84a504f6 0x26c1e485bc82e7) (w 0xc42da409b8142 0xc62fd85a50bf2 0x16bc2d183790ba9 0xc62c7804b0062)) (q (w 0x8841f2825b0f31 0x9cc25d8215021e 0x26c01880a10756 0x171c2ba85ac8063) (w 0x8442388008137 0x168c04d824d01ce 0x135c2518747013a 0xeac22684f1094a)))) (q (q (q (w 0x16f2010c0a10062 0x11343a380210496 0xfea010c0a10062 0x67c1d9856d077e) (w 0x9e406887890c92 0x131c3a3822104b6 0xeac22684f109ae 0x840508031068a)) (q (w 0xc63a588848043 0x105204dc04b0ba5 0x43e0e381cf0eda 0x84087872f0b5d) (w 0x1dba087c5bd0136 0x180435d887f028a 0x12c2fc82730976 0x96c14b873c828b))) (q (q (w 0x74e0a281b9813a 0x9a40f0821d0bb9 0x43c01081d304e6 0x7a41f285ae83d3) (w 0x6e4087802103a6 0x354040410f821e 0x74e1d582a08103 0x7a63cd87a70f15)) (q (w 0x12c2e1844d038e 0x101c09680808427 0x6842da40818426 0x1802040c04b0102) (w 0x12c10980810372 0x109427e83528103 0x2020d0c09d0e7a 0x175c010810f03a6))))) (q (q (q (q (w 0x8040e686828043 0xa72040c25304ca 0x49c0a7410f838a 0x1b402081f502ba) (w 0x167406986230162 0x81c04e8081021e 0x170c05081110496 0x82025c04b0042)) (q (w 0x51402540818222 0x1e41a440a18142 0x35404e86230c52 0x12c050825b013e) (w 0x12c1f280808097 0x6dc0b9828880f3 0x16f41d5824b0cae 0x8403c842d04a6))) (q (q (w 0x20402583ab049e 0x27e0ae824e8097 0x12c010880f00f1 0x1e614d841a8097) (w 0x14c22688690f55 0x1e2029c6910806 0x14c32640798212 0xeac02580210102)) (q (w 0x12e2ec80218136 0x14e2d785610ba5 0x16f2040c77b0359 0xdb440b8281041e) (w 0x14e02980210bb2 0x5dc3c388110bb9 0x14c2e980210bb2 0x205c0f782dc8137)))) (q (q (q (w 0x26c029804b06da 0x14e1b586bc8097 0x26e191836706b5 0xcc2050c46b0e31) (w 0x45408c410f8d02 0x10cc1ac84308223 0x51612183428233 0x53e37586f50e26)) (q (w 0x17420aec1950df9 0xafc2e741738cb2 0x5ce2ec81730272 0x4e40bbc0210b9d) (w 0x20840ce815e8373 0xb043d9835d0972 0x31c23f84790ba2 0x6e405b80c50192))) (q (q (w 0x5e41fb83f902e6 0x135c1d284f109ea 0x2dc33385d0816f 0x170205bc1730372) (w 0x16ca062c5bf0042 0x31e1d284d70c6e 0x214064c0d106e1 0xe9406380210b62)) (q (w 0x1dac2f540858976 0x13d434882210f1a 0x32401084d7074a 0x195c06284bb0042) (w 0x31e26b83a5010a 0x9e43b5825b0bed 0x35427a86910442 0x31406384d7074a)))))) (q (q (q (q (q (w 0xe9426b80850cae 0x2141b385ce810b 0xa40594085816e 0x31e1268728818b) (w 0x1402042c3cb0109 0xbe424340c9891a 0x2cc37485a282e7 0x67625b868882f3)) (q (w 0xca205bc3c7016d 0x2b20e9c475055a 0x1452006c0b1001a 0x103a090c121054e) (w 0x69436440f781ee 0x2cc01486ec83df 0x1820fac16b015a 0xfc269406181d2))) (q (q (w 0x8f4076403f85d2 0x42438484ac81db 0xa40088596841f 0x2b405983350662) (w 0x8762bd827c8427 0x2c40ea802b0d1d 0x8741008205001a 0x12ac1ad423d8e62)) (q (w 0x1ec3e242438942 0x4e401085e0849b 0xaa42af854284d3 0x1b6c0b3813684d7) (w 0x18f41e140ef81de 0x9c612d87f684df 0xcc213dc4d50e01 0x1de03b82818636)))) (q (q (q (w 0x129423782b506c9 0xa5e25b850d0a1e 0xcc214dc2f10569 0xf3c32f429d891e) (w 0xa9e07386f88543 0xfe2154c2d707f1 0xdac1ad42bf8746 0xf1c01e42c98966)) (q (w 0x1004213817c85bb 0x28615680a082fb 0x1b92172c1cf10b5 0x9fa179c4b9055a) (w 0x3c2180c16d02ce 0x3c61998331051e 0xfca181c2390f19 0x22131c39104c6))) (q (q (w 0xac4052830b8146 0x23e001808e8563 0x1625787030009 0x1b1218ec1d50221) (w 0x282194c1b70e2e 0x113c3a040a18972 0xfc15943339002 0x37c3a842b385d2)) (q (w 0x11bc1ef819c85d3 0xcf625b8540833b 0x9f2047c007011d 0x96c11e887502ca) (w 0x66c344434381be 0xd1626a850d0f82 0x7e00f82df053d 0x5c610d81710321))))) (q (q (q (q (w 0x140c03f800f0c95 0x86e11c85be8323 0x17ca16fc3270d41 0xb0a1a4c5e70272) (w 0x19421a6c3a30752 0x9e4276817f0596 0x54e0a9856b04fe 0x11343a087e90e49)) (q (w 0xd66053827882ff 0x80a150c4b70541 0x812091c2010246 0x59c274435d813a) (w 0x19d21b8c23704ee 0x13021b9c6150316 0x23410743798412 0xe261068660841f))) (q (q (w 0x3ba16ec32705b9 0x96410e40ef8876 0x10cc0c78118843b 0x136c1284119890a) (w 0x884220882284a3 0x6a611b81a8864f 0x128c35c818f0865 0xddc275418f896a)) (q (w 0x4e42f143778996 0x58c20743a38bde 0xed609c85c08753 0x1c0209bc75f026d) (w 0xc3c16143c38d2a 0x169c08c430f8612 0x100c25c8109020a 0x1be2084c7410e66)))) (q (q (q (w 0x179208cc3d10552 0x1632154c1390042 0xbac41843c9879a 0x2ec05e867887cb) (w 0x21e422681e88177 0xafa05ec7e7038e 0xb5c1fe41e98796 0x46c1ae42bf87f2)) (q (w 0xfa608d861c86bb 0x108c32243f1887a 0x68604e81a10776 0x1efa1fec74b0a89) (w 0x11a41d9800504a6 0xf7428640058a5a 0x1d4325440f89b6 0x1d2c08540758d26))) (q (q (w 0x35409a81750a42 0x2cc02281ac8217 0x14843a58549008b 0x19ec35288850a3e) (w 0x89411a8099012a 0x42c06f88750686 0xdca085c3430132 0x9b406041358776)) (q (w 0x8d629f8554835b 0x12121a1c4c90d19 0x112440d437388ae 0x14b220ac5870576) (w 0xc04411441b8766 0x10961cc875c8843 0x8e40a9c15307e5 0x15341f644278732)))))))) (q (q (q (q (q (q (q (w 0x151c20a4395872a 0x80c2c5842887db 0x105624b83150926 0x1ee2159c7850565) (w 0x109a0d0c1af0342 0x5ec17041af81b2 0xb8601b812a82f7 0x109e04e880d09c1)) (q (w 0x51614381450515 0x1bda08ac115026d 0x914279413787a6 0xf4e33685ae848b) (w 0xb0c0cd83070911 0x114c26b81b71082 0x1d1c32b824f013e 0x16ba04fc24b0756))) (q (q (w 0x1f414e419b8496 0x15dc28041b7873e 0x176a127c25b0236 0x5411a429d8042) (w 0x8d6201872c802b 0xcee382833b03f5 0x1cea214c3930bd1 0x75c18e442d87be)) (q (w 0x10c62bf836e863b 0x10d62fa81390bd1 0x82437582650289 0x11ae3c781458b5e) (w 0x8340e385930519 0x122c17a82c2851b 0x11341d383af0906 0x173c025816f0652)))) (q (q (q (w 0x92025c5a3015e 0x174428885cf10ba 0x1ff42ea40af8096 0x14442e78083015e) (w 0x12c2e885a3039e 0x51423585db051a 0x2be09c85d08097 0xdb41b581458b9e)) (q (w 0xa363c885d082df 0x52c14280370c69 0x79407582210712 0x83444181cf03ce) (w 0x1e7217ac07b038e 0x38c2e9859b00f6 0x12c17a85a301ce 0xe261dd81ea85eb))) (q (q (w 0xebe26f838509c9 0x3441d781eb0bb5 0xebe1b685d30776 0x14ac1d780e706dd) (w 0x1e942ee436f868e 0x12c17a85af06de 0xde426184308097 0x82425d85d10caa)) (q (w 0x12e17a85af0096 0x118408f87eb0319 0x165208fc261030a 0xf941a941858322) (w 0xb1c04c8812831b 0x2cc18d83190022 0x50c0ee80ad07e6 0x35c1c9807d00d6))))) (q (q (q (q (w 0x7762ab81f480d7 0xd8c11f83990cfd 0x8fe03d85ae83eb 0x16ba0e5c1cb00c1) (w 0xb8c16142c7878a 0xaa615485f085eb 0x151a134c2690bd9 0x42d7431b846e)) (q (w 0x76c04581f886c7 0x76e11986768117 0x812158c3e30561 0x1772100c201063a) (w 0x8e42e0431d8836 0xebe177826e86df 0x117435483430bb9 0xf161b585d28687))) (q (q (w 0x44c1af441b8c82 0x173c20d80ae86bf 0x106c1b685d28837 0x142ee441b8c82) (w 0x173c1b485d1111a 0x168a002c6410836 0x620d85af0002 0x8d40f6846d0cb5)) (q (w 0x82c00084030e8a 0x106c2d78139019a 0xd0c3a240cd800a 0xc7435741ed8806) (w 0x3342ed83910f86 0x218ec41b000a 0x106c06685db03da 0x1c8433c4001863a)))) (q (q (q (w 0x410587e10bba 0x3342ed83910b5e 0x12c2de841b000a 0x161b485d08003) (w 0x1442a78073105d 0x1600285ce80e7 0x73c025866f0b79 0x78444a80050106)) (q (w 0xc0a000c6410002 0x12c2de400581aa 0x7b611f8676819b 0x173a11fc0710159) (w 0xa3409c84af097a 0xc0e10585ae851b 0x16bc3c887930ba1 0x8342de825b0416))) (q (q (w 0x5bc262828d0bba 0x82e25986e682df 0x16ba106c3550b5d 0x200419f42098412) (w 0xa2c4478286851b 0x124c204813e850f 0x95a09fc083092a 0x20c10942578842)) (q (w 0xa2e18686688427 0xc76238879f0a15 0xfba19fc3e30add 0x7b42d74343870e) (w 0x20d20f6c2210496 0xc0413f870d02c6 0x4042d74163845e 0x77e0f081de8203)))))) (q (q (q (q (q (w 0x16ba0f9c1f30b5d 0x9242d741f783ee 0x7e60fc85ae845f 0x16ba0fdc1fb0b5d) (w 0x81c2d7408d811a 0x7660ec85ae840f 0x16ba082c1050b5d 0x7841084107820e)) (q (w 0x92634885ae8423 0x16ba125c70b0b5d 0x1942d743018e0a 0x6d60da85ae80cb) (w 0x16ba1aac6dd0b5d 0x195c2d7438787b6 0x10262c885ae87b7 0x20da20dc81d0b5d))) (q (q (w 0x1fbc2d7442183c2 0x6260c485ae8863 0x16ba18bc3170b5d 0x83c2d7407980f2) (w 0x53e0a785ae841f 0x16ba235c1e10af9 0x1cb42d7437986f2 0x23e0f0808e88e7)) (q (w 0x16ba084c1090b5d 0x22c2d741e18676 0x27e04f85ae8117 0x43211ac2350b5d) (w 0x1792007c011001e 0x20ca008c5e70002 0xebc30a410d8132 0x6da19dc4c90a02)))) (q (q (q (w 0xdec13743af8442 0x2ee05d80b084df 0x113c24582d50839 0xdee04a852085ab) (w 0xa361b383230519 0x2223ac4b70a39 0x1fc438a8067007a 0xa841e784b70646)) (q (w 0x89c18d403d86ce 0x9cc10d879880cf 0x21641a9431b84b6 0x109c3fd44798f72) (w 0x59c1d444278236 0x136c1ec850882cf 0x154c37a43a9896e 0x7340fb4287850e))) (q (q (w 0xc4c0b88482839b 0x61c0c5869682e3 0x8a411d882c8627 0x53e073814e8477) (w 0x120e22881070839 0x109e04e843d084d 0x1072243c49d09a1 0x21ac124448d8d16)) (q (w 0x95e12b8278891f 0xd0a02bc0570d09 0xc4c2804343876e 0x6bc173844a8927) (w 0x6be27584cb07e6 0x1fe41a2846f10fd 0x12bc1a2444b895e 0x82c16e82b488df))))) (q (q (q (q (w 0x43a105c4b306d6 0x125c07842dd810e 0x82a078c0870ef2 0x1c6a105c0010582) (w 0x47434b42c188c2 0xbc317411d84c2 0x8c4087402f8d2e 0x14940fc410f810e)) (q (w 0x116408383c283f3 0xca4144819b04ca 0x34c2cd43c38336 0xbd4376417982f2) (w 0x1c8c1c283ad074a 0x175436a810d02f2 0x39c14381bb0786 0x12ec14785a307a2))) (q (q (w 0xf0e025834885eb 0x116607383ab108d 0x20ac16443c38786 0xa9c1fc82f1070a) (w 0x20c1b583cd01ce 0x51c0bd841c854f 0x17c03086f3003e 0x7e1848059038a)) (q (w 0xc1c22680690489 0xa1a02fc7910376 0xf0c02f84c10c72 0x181202fc27307ce) (w 0x17c1d185e3054e 0x219c2d1405f88b2 0x17c2ec85cf02de 0x7c0dd405f88b2)))) (q (q (q (w 0xba00fc0e7037e 0x175437682910f76 0x166c00b8319003e 0x2fc06983350662) (w 0x5a411084bb05c6 0x177432581cf03ca 0x173c05780830e86 0x1bb200bc05f08b2)) (q (w 0x2542ca8621071a 0x2cc3b18029001e 0x1d0c2ee8229002e 0x73c0f2864b02d2) (w 0x173c04180af05c6 0xf1c161400f88b2 0x7e02585d8802f 0xeb4229859309f1))) (q (q (w 0x17e04282c28053 0x1dd2030c3a50585 0x31c27c83fb08fe 0x88407383d100c2) (w 0x17c057800f0c36 0x3e00f800f0052 0x27a00fc1910c41 0xa62e7800f01ce)) (q (w 0x17e00780e70311 0x18600783790bb1 0xcd2034c07d02f1 0xa403e838505ea) (w 0x1a2030c06100be 0xf34353408581d2 0x214034830f07f6 0xf6c26b819b09f2))))))) (q (q (q (q (q (q (w 0xa4007805f00c2 0xcfa014c029015e 0x984249405f896e 0x25404c809080c3) (w 0x202c015812280d3 0x14cc29c806906ae 0xe64214402b81fa 0xae0e7802a810b)) (q (w 0xc12048c44d01f1 0xaec12b80670eb6 0x38419683430aca 0x5442d140678992) (w 0x2fe19783ec813f 0x168a063c1c70b45 0xe4c2e740d3820a 0x74c251870681c3))) (q (q (w 0xf8c0d640f987be 0x1dc43d082c281fb 0x142c26d872705b2 0x41623484b504da) (w 0x814091c2a306bd 0x10bc24382530e7a 0x51e25a8469013a 0x54626a84b70d59)) (q (w 0x5be34682ef05f9 0x5e61c5839b0675 0xcca0bdc3110395 0x13bc2474189857a) (w 0x6f60de85a28377 0x168a080c1010b45 0x7242d141bf840e 0x6ce0d985a2838b)))) (q (q (q (w 0x168a0a0c1410b45 0x49c2d14125824a 0x40e08185a2824f 0x168a0e3c3030b45) (w 0x5242d1414b8296 0x5360a685a28293 0x852094c12d0251 0x25411f412d825a)) (q (w 0x72e06984188393 0xa5a0cac1950251 0x81e136850f08d2 0x54a040c75b0101) (w 0x8e41f982e706ee 0x15a0a9c39907de 0x1f5c35f839505da 0x15e26483bb026a))) (q (q (w 0x4d622183a10d95 0x5360de81030299 0x85638384690ab5 0x84c2b984630a0d) (w 0x984366814305a2 0x84a0a1c521110e 0x30c05a82b9056e 0x8a429880830286)) (q (w 0x2642ca80830d9e 0x73c0314143812a 0x35c0a182dc8427 0x50e03e8213015a) (w 0x57a109c1bf0509 0x5a11fc1bd0366 0x82c1614017879a 0x9161b582bf0df6))))) (q (q (q (q (w 0x177a12bc36b0791 0xa6420e428587a2 0x31c2454287889e 0x173a148c30d089e) (w 0x94c0d342978272 0xc8c17b83608533 0xd401c8360854f 0x8840758090806b)) (q (w 0x76c0f281e70bfe 0xbac1a74039839e 0x97416041e786a2 0x170c07e85fa84bb) (w 0xbc40b940fd8c02 0x99e25b826682e7 0x17fc3c7822f00bd 0xae61368212856f))) (q (q (w 0x14428c42bb818e 0xa242c480d1001a 0x75c129854b08ce 0x81422e82ed0316) (w 0x46c1f881310406 0x10ac25281c28317 0x24c1f1826d0a1a 0x17ec3c782bb0316)) (q (w 0x17fc15b84b7020a 0x17fc10682688387 0x92416b831c83af 0x135422987cb09e2) (w 0x1cdc38383fe856f 0xaee26a826907b2 0xb3407980f10bf1 0xb0c34c85e1010e)))) (q (q (q (w 0x75c134819d0576 0xea2043c5ff0b86 0xadc12482c308e2 0x16fa078c19d096e) (w 0xe141d380f385ba 0x3c4133863b0442 0x1a6407941d784f6 0x8841c281d70586)) (q (w 0x3c4133819d0c76 0xad40f140f184f6 0x75e234815081e7 0x11d405c803b019d) (w 0x9b420780a509ba 0x12dc00383eb0eca 0x24c3b282068077 0x33e3b281ac8173))) (q (q (w 0x49419c80350291 0x76400484f5058e 0x7ec0f9808d094e 0x66c0df808b0836) (w 0x49c4224009818e 0x22e0cd84f2806b 0x16fa046c11b0dad 0x113408441278052)) (q (w 0xf3c38787ae8293 0x1ad40c741ad896e 0xfea0c7c4690ee2 0xbe40d6420785b6) (w 0xc8c1b3809b0a1e 0x18943fa41ad879e 0x814151845d0126 0xf3c08d842b011a)))))) (q (q (q (q (q (w 0xaee092804c84cf 0x31c3b882d90cc5 0x85215ec46904a2 0xdca10ac3cf096a) (w 0x85415682c3061a 0x7a437d82c2842b 0xd9c07381198232 0x4661b3811883d3)) (q (w 0x12943cb871106b5 0xab625b850d0a1e 0x17a15fc2b70585 0x86c0d742c18906) (w 0x1ac2e741af8732 0xd1402e88808437 0x1df410685da858f 0xb0c18387ac8593))) (q (q (w 0x6da166c0d305aa 0xb240dbc4e30e42 0xb1a164c1390ba2 0x173a163c4b7079e) (w 0xab2168c5bd0592 0xdd4156c26d07c6 0x21c216dc2d10976 0x8843a742dd88a2)) (q (w 0xae2176c61b05c7 0xb4406382b9845e 0xf3c063833d05da 0x17a2176c2d105b6) (w 0x9cc16d81270f1e 0x64a176c2ed05a2 0xb4416d82ed037e 0x6140564193828a)))) (q (q (q (w 0x36606c81ae830b 0x12a40fc41af8b7e 0x110420e8417051e 0xb461b786b283f3) (w 0xa3e36f828f0919 0x3662df80d90bc1 0x7e20d7c1af0bd1 0xc5424c41f98442)) (q (w 0x26429182190c66 0x1da40e481dd0126 0x20e04184fb01be 0x20a005c00b0561) (w 0x4fc0a885ff0eca 0x13ec30d800b0056 0xdd43688469083e 0x172a005c1930976))) (q (q (w 0x2c2de402b83ae 0x74c1df400b815e 0xf3c38384a3031e 0x2c057808384a2) (w 0x3e4161400b8326 0x64a07cc4690752 0x170a005c00b020a 0x34c1c0413f836e)) (q (w 0xea4161418f8806 0x7da0e9c19d056e 0xd4011815f03b2 0x75e201823501a6) (w 0xa620eec4b50ac5 0x6f40d988150d72 0x206c2208485033e 0xbfc1d982e70cd6))))) (q (q (q (q (w 0x37c17483ef04c6 0x6ce1c8846909f6 0x11a40e9813f0bfd 0x1ac0c984b50016) (w 0x2c18b8434827f 0x6ca0fbc193027e 0xed40fb81930272 0xecc0a341b3827e)) (q (w 0x4fc0d985ed0f9a 0xb6407c413f8326 0x4fa07cc0c708d2 0xafa082c193020a) (w 0x5040eb405d80ba 0x94425a84d3059a 0x110409c82d0827f 0x1a1c161830d0902))) (q (q (w 0x20c02e8435027e 0x64c25a846904a2 0x41415e81050016 0x1654172400b8326) (w 0x9540cf85430296 0x1edc3ee816304b2 0x3ac009821101be 0x17a4119882703b6)) (q (w 0x12ec07c85bf02a2 0x64c234800b0bc2 0xd5c44981828027 0x1e4c1d9807f00e2) (w 0x73c0a38217013a 0x2c20f80130bbe 0x8fc35840138326 0xf5c28d855903ba)))) (q (q (q (w 0x1761288469096a 0x362009c1930026 0x3e40e985e90106 0x64c25a801308d2) (w 0xc5c0d740718016 0x64c00982730bc2 0x1fe0c9805d0016 0xbfc2f08599028d)) (q (w 0xd543b882bd01a2 0x1fc2df81bf018e 0x64c00980710bbe 0x1f54286400b8016) (w 0x10ac12980930546 0x4e25b88070aea 0x1c611584cd0c3d 0x7c2011c3010045))) (q (q (w 0x14cc07f407f83b2 0x1a609980690152 0x1cdc0ce82b70e75 0xb3c16940d9896e) (w 0x11dc09e833481ff 0x4ce03585d2820b 0x13aa09ec4fb0385 0xc3411c827f0d36)) (q (w 0x131c26d82c30bb6 0x12dc31383cf0a1a 0x4fe12985d10eee 0x161c2c180d100e5) (w 0x13a41c2844907f6 0x1ce18682c509d6 0x4b4009810703e5 0x122a009c5c70b8a)))))))))) (q (q (q (q (q (w 0x1cc11080130382 0x131c253800b0976 0x115c186850f08d2 0x1ddc28684db0586) (w 0x17441e784b70e3a 0x70417140138272 0x1b0c1cf85c709d6 0x1174263871d0016)) (q (w 0x12dc286850f08d2 0x4c09c85d1079e 0x174431385db0027 0x94c0998139027e) (w 0x41e04186fe80e7 0x1c72096c5d10016 0x174409fc4b7079e 0x4e4096807302c2))) (q (q (w 0x2054039c2530266 0xa8c04985128283 0x2342b4820508ba 0x174a046c4b70236) (w 0x23413a41518282 0x2c1f181638e6e 0x1c403b81108307 0xd8a038c3910d2e)) (q (w 0xcf428684a308e6 0x1de25b800b0b8e 0xe4408280710182 0x4e427d808d01fa) (w 0x1cc0a881830016 0x201c03880fc811b 0xf8c04640718112 0x134c01f81948113)))) (q (q (q (w 0x46c0558204807f 0x2ac09d408d9012 0x1cc40fe81110402 0x2342fd803f0bf2) (w 0x21c113827d0112 0x1cc005827704e6 0x1d0c2e3408d8282 0x2ae00588070c16)) (q (w 0x11a434480cf0055 0xae27d84b70156 0xd8c078826d0b95 0xfc1b140ab8016) (w 0x4e401580aa807f 0x9b42e3402b87c6 0x2a420a872a8157 0x2aa054c8090236))) (q (q (w 0x12dc09c80a9007e 0xfe00580730056 0x80401f826d0345 0xac1c88071020a) (w 0x2c044807309f6 0x201c1c3403f811a 0xfc2e180fd0386 0x2c27d8089011a)) (q (w 0xfe09c85d100e6 0x9dc11b8815010d 0xfc039800b04e6 0x1744015818280e3) (w 0x73c076402b8272 0x13ac0b684e6810f 0x17440d380768113 0x46c31f85d107c6))))) (q (q (q (q (w 0x22424884c703fe 0x1cc0158391010e 0x4e4038803f02c2 0x201c06c402b8016) (w 0x170c07e81c304da 0x13ec03885d10056 0xae09c80730016 0xfe03980d504f9)) (q (w 0x4fc0b181610025 0x2c09c85d1079e 0x9b401f85bc80e3 0x1cc015803f00e2) (w 0xac09c812c8057 0x11c4124402b8266 0xfe25b827b03a6 0x17442ed82c70265))) (q (q (w 0x94410a40718272 0x94c009407388d2 0x175c19e826702c2 0x17441e780710b7a) (w 0x2c09981390592 0xf3c039833c8027 0x1744015819f0b7a 0xae09981390592)) (q (w 0x2c01586ff0025 0x9b43c0400b8b9e 0xae05282ae8027 0x1a640ce86530689) (w 0x176c0058071896e 0x1de06f815280e7 0x170c043c5d300e6 0x21c0fa85ca811b)))) (q (w 0x2360058071011a 0x13ec01d80b90ecd 0x143426386730016 0x12dc005807104da) (w 0x2c038808d027a 0x77 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(2,8523849793),(4,76472491149949824915636264),(5,17114497145),(6,2147663877),(7,139103321989173),(8,116556286443604),(9,140203706294465),(10,3320792278522472734741),(11,123710025162956),(12,936860884424458385),(15,21103522817662969318476923629614546950),(16,139102516093015),(17,69218825439202669124296756),(18,139103590580412),(19,69825297104934),(20,16980385985),(21,9076798001593970188423),(22,5838544903),(23,4161183751),(24,292767513970909190),(26,1108012517094187048),(28,8449617644856426274836),(29,77077286141694954663903285),(30,1148557008301646037),(31,1148557008570081332),(34,752682354924100121503320932357),(36,35736879530001),(37,2040001),(40,2751725575),(41,140204444491991),(42,572024229395554336),(43,572025878998687831),(45,572025876515348512),(46,140203236532264),(47,17114521772),(48,69827176079407),(49,55528894382085),(50,140204712501300),(51,4686035998007196393489),(52,31435760893004823614644245),(53,794709),(56,1148557008100319445),(57,1148539965199581305),(58,29140145438726),(59,8389402689),(60,8707894651364685422644),(63,9076816018191838306356),(64,38387896039554180803002384),(65,140203236532439),(66,138552692973661),(67,9408848405968622395457),(68,68727664771117),(69,1139548160517480500),(71,10000326709),(72,139103590383780),(75,5839044627),(77,9076811516241478590662),(79,828759099466383400),(80,127008962699471),(87,1753173),(91,1139534415481471191),(93,572025873629356040),(94,9335088446322269692009),(95,2535603288052326241976796079046700),(96,140203236507838),(98,17593729712135),(99,12953460776),(100,4685968447862754230310),(102,2039872),(105,125905154768936),(112,14227873885),(119,463926289976598566),(121,77077507489113046001041542),(122,3837377684775725506565),(123,3984965149814423920645),(124,1148544913002471464),(125,722988418740655753939327975428),(127,4021840605968463151148),(128,95118829191208),(129,125905692565544),(131,9408852905713650704425),(132,71939794170730649237487668),(133,8523620417),(134,2751627271),(135,50583239663669),(138,468401852191678500),(140,123709488275616),(142,69822545518599),(143,572014334193319983),(144,6912925703),(145,140203235270695),(146,96218475716648),(147,1139534415010627648),(148,95668719894569),(151,127008023109777),(152,495453140527947798),(154,69827377799245),(155,1148541614534811808),(156,712789),(161,38387121451967112720850976),(162,1753300),(163,140203236507735),(164,76473339781261803480842292),(165,828759099600830504),(166,1031419433564831784),(167,123708011642932),(171,30829748429675369062522886),(172,56080931921960),(174,869295894897680544),(179,468429893160804397),(181,55531511914501),(183,314473645979548504753575411756),(184,9408979023553500119229),(185,129756265242800),(186,222105711222816),(187,139096341798996),(188,38388006891179600975142974),(189,1013416028762390664),(190,31435871794158843229233184),(191,1139537714687484116),(194,218256615145492),(196,1040457422635442381),(197,42374132316308371086536314063761514518),(198,4686035996358533046294),(199,69823915254531130474790952),(200,3557031941),(203,5839142982),(205,139101174472756),(206,140204712845519),(208,4685936918816468164630),(212,68723839180817),(214,77078097834468498770403518),(216,8486529200182671515712),(218,106115220537360),(219,8389304385),(220,16979533911),(221,9335047911177784369204),(222,11879686184),(223,106115287646248),(226,11879456808),(227,136901613223976),(228,3557031955),(229,1031448572635545640),(230,828752501322186803),(239,102266595065909),(240,69219010019235597269631028),(241,1148538315932745878),(243,47834259382294),(244,123709488275649),(245,8389402718),(246,16980123837),(247,562985690569449504),(249,846777896962129972),(250,8389402677),(252,69217054195936639607873588),(253,846777896022474804),(259,8302034746649542697120),(260,136902151184436),(261,136904298946775),(262,140204712845364),(263,1031441425005322292),(264,136352328261685),(265,7121298999746991915048),(269,1736801),(270,35737282281494),(271,69825095983126),(278,8389361723),(279,106115557072948),(282,127008962355252),(285,274748717414932484),(286,292768063592595478),(289,999917878962077875),(290,1121520017173307552),(291,217706725228588),(292,139100905914420),(293,8449437545956878884916),(294,4362510358),(295,572017632728326185),(299,1121520017039089871),(302,572025879065534511),(306,12953575596),(308,1139533865389334624),(309,25994783133577488414113798),(311,29017724939481407440912404),(312,69826370871318),(317,140204712960188),(320,50583239294995),(322,1013432525932642388),(323,125908377247908),(325,1139534415682797773),(326,69219305198682468769243342),(327,8449347444823514849340),(328,1031448023484866600),(330,314474553411805514266443366432),(331,1736791),(333,126457864577158),(334,117106310848599),(336,1148541614467752086),(339,74357424381469331945603206),(340,1139537163924217958),(342,1148544363313946817),(345,1148544913942167745),(348,9408708769088587333672),(349,6457112606110146134056),(352,1148543813490868276),(362,125907840139428),(366,8449563661041774395524),(367,9335160511064878801074),(368,126455515504777),(377,8523409190731657134287),(382,4095636594410358423596),(389,118207634522244),(393,7449518127),(397,954832948380205121),(400,563005484933161020),(402,56630687875113),(403,130304812507261),(404,139103590424753),(406,563003284902903825),(407,563017029335531597),(411,76473745600622576703021240),(413,38388006891177951707627582),(418,1148557009710989532),(420,136353804877944),(421,4685941425714160476201),(422,123709890928846),(426,1148524020200898612),(428,292768064666263573),(430,56630687809577),(433,1026874047126208553),(440,563017027993190445),(445,222652648177668),(446,468400752277372945),(447,140200686092433),(449,17114456236),(452,69827377766487),(455,69827377741889),(462,46734747738132),(471,12684599381),(482,136903762042976),(484,1013430876934693071),(489,106115557081140),(498,69827377619015),(500,468430990793318422),(510,261234070107889670),(516,117107988676660),(518,572024229798355023),(519,140204243116222),(520,103912372183072),(521,68723839295520),(528,1008859098793811989),(530,8389402704),(531,572023680042459177),(533,9408839333890665005097),(534,140202699579596),(536,1148557008100360244),(539,563007134804615245),(546,563005484933021741),(549,1148557009912316117),(557,53332152754193),(565,83023128199221),(567,1148557009912316124),(572,1040401339219894294),(591,532533),(608,136904298913976),(620,1139547610292166869),(624,6308945958),(635,1139540462862303355),(648,16711868629),(652,216055242866692),(655,213858904293420),(656,222652312633348),(659,1475820599486753849348),(663,69825297129494),(666,3252517),(669,57181517570055),(670,30829305680793252013326340),(672,1148553159809441964),(673,217707194990636),(674,222105241501740),(687,3252551),(691,217709342736460),(696,68727664812097),(697,1783495277937418316),(706,1121517267924459668),(709,9076798001593969074199),(714,26642407428),(778,69827377741886),(779,12027628455864977121286),(780,68726255427661),(784,2576113625202888476894500503994372),(785,5838733332),(789,51682885484566),(792,571992889958408224),(797,140204712960220),(801,140195182403647),(805,3557064724),(806,139103590645948),(807,139104060145843),(808,3320765255823988736044),(812,16711876823),(814,17114800312),(824,4362510356),(827,4026966036),(828,69827377725500),(829,69823350833184),(830,69823350849574),(834,4095636601008770613294),(838,69827176546369),(844,140204712829133),(846,69823350874150),(847,54431530385428),(850,8523227183),(853,563003285440045109),(855,53332622934081),(859,8389140528),(864,69827377668156),(865,60480052568105),(869,69827377856604),(870,218254266122244),(873,869298093920936096),(876,563009333223923732),(881,8389304402),(884,9664012297),(888,68725986828350),(895,126451958226985),(903,9408852906269715611783),(909,69827377872958),(910,1148553159809417388),(911,1135033556780195901),(912,16911966269),(913,123709958094993),(914,139103724937380),(920,507923),(921,129757876101284),(922,140204712845375),(926,5839044670),(928,129757876101316),(932,563003285842878496),(934,990910679573217413),(939,6509740052),(940,69827377668161),(944,8707800048278948495422),(945,3557031958),(947,6509994006),(949,17114579119),(953,1013431976714305681),(958,5704785973),(961,17114456254),(967,1024053),(968,16711950551),(972,4362584124),(977,69823350849558),(989,4685878361574743728172),(994,4362256404),(1001,463922444504784918),(1010,55528894308372),(1014,5838635016),(1017,5838782483),(1019,69826370846742),(1024,1031444175731146949),(1025,1108016365720846471),(1027,56629010014249),(1031,127002116546625),(1032,69825498636353),(1034,53330676531248),(1036,4685941425713019625513),(1039,56629009915926),(1044,69823350775825),(1047,218255205761028),(1052,562985691710447648),(1054,47831507533831),(1057,6382978816356022435886),(1062,17114194015),(1063,29319956398883712532529156),(1067,69823350874134),(1071,139103590645924),(1073,116561924366471),(1078,1824005680592584725),(1082,69825498456124),(1084,126459139006569),(1085,136905708183648),(1087,139103053717710),(1088,139103322218702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754804,get4 s2754804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1502043c0870b79 0x12dc04380c70572 0x1dc2de403b8076 0x1c40fa85da811b) (w 0x782052c00b0ba6 0x15040df82ad045e 0x29443c80d3010e 0xee01d84b70016)) (q (w 0x176c2de80770ba5 0x2c038803b01f2 0x20c06581ac8077 0x12dc01d82a10232) (w 0x234039403b8016 0x62c2c5842a80e3 0x8bc11a86ff0bae 0xd1c1b180710a82))) (q (q (w 0x2c19184b709f6 0x1c62e980a50076 0x1ce03881070075 0xd3417983e90bad) (w 0x176c3c784090682 0xd9c191870f0076 0x26c15182a10126 0x2c038803d096e)) (q (w 0x141201dc3e300e6 0x10b201ec2610626 0x1c625b83450d32 0x21d2039c18105f9) (w 0x179c03886110462 0x11ba038c3850726 0x1444070408387c6 0xe64307407180e2)))) (q (q (q (w 0x1b4338408780e2 0x21c1c280850b0a 0x11ac153407180e2 0xda42c2874d011e) (w 0x21625980010646 0xb0c186828507ed 0xdac1a382570416 0xe143be80850bc2)) (q (w 0xb0a038c5d900e2 0x21614580b70792 0x1c4066408787a2 0x46403801080e3) (w 0xa32038c0710bb1 0x183a046c3c7079a 0x234042408f8f1e 0x21a046c3670756))) (q (q (w 0x1762043c3670756 0xb8404f409b819a 0x104401240a58296 0x17742e786ab0bb6) (w 0xe2012c51101be 0x942f084210f22 0x173a012c7910a22 0x144406f85d50286)) (q (w 0x176a012c5dd004a 0x196201cc5cf0d56 0x1c42ec8025078a 0xc15a40258136) (w 0xec414f809303c6 0x40c16a841d015a 0x11340ce805f037a 0xf9c000808300f6))))) (q (q (q (q (w 0x144401c851101be 0x1c05180f28007 0xb5c1d882df03be 0x56c0de84550916) (w 0x12cc041819d00be 0xe4000840507ce 0x42001c5110006 0xc288810f0e6a)) (q (w 0x1764038809b004a 0x176404d85110072 0xc02985d28007 0x17f2001c5d9004a) (w 0x23c2e480290ece 0x1e00185f3013a 0x1c008c09d0499 0x15c2003c0030be6))) (q (q (w 0x1072012c651099a 0x40c228812b10c6 0xb5416e4039829a 0xe00185d080e3) (w 0x1a041c3bb0341 0x210c38e4007819a 0xa047c3b30772 0x1772001c0070022)) (q (w 0x42eb40078cba 0x127419b84c48023 0xbc0ab4093897e 0x26e1ac81e4805f) (w 0x1742051c2a90c15 0xa42e040a98042 0x2b609385e88157 0x17c2055c0ab0be9)))) (q (q (q (w 0xb0a05bc60d0076 0xec2fa40b98312 0xec2e040cb8c26 0xec30040cf8b9a) (w 0xeac04240d98bda 0x5a4325408586ce 0x8ec33b40e18cee 0x73c03d876700c6)) (q (w 0x74411481e480c7 0x1ec062876281db 0x2ae05585ec818b 0x2ce05981910a4d) (w 0xbe12d802f0d39 0x3140c881c90c41 0x73c06b806301da 0x13c06140f18c96))) (q (q (w 0x14c42b980b5072e 0x1cc406b81850166 0xf4130811d099e 0x1ec078815500c2) (w 0x16f400785d2807b 0x1772007c03d0bb6 0x13e2e8803d8076 0x166a007c003001e)) (q (w 0x192c075814b038a 0x1a9413e80db014e 0x26c0898223005e 0x96c34e88570422) (w 0x9cc00184bb039e 0xf4001400f801e 0x3e0ac800f0ba2 0x3e007807b01c1)))))) (q (q (q (q (q (w 0x192c2ea80eb0e49 0x3c2eb807b0fca 0x25400f400f8bb6 0x314076807501c2) (w 0x1ec031876701ae 0x16f405e81cf023e 0xec2ee8003083e 0x3c00185d10436)) (q (w 0xe24f80030372 0x3e2de80290ba5 0x2ac09c80210159 0x984064401f84d2) (w 0xbe21e8461022e 0xe001849f001d 0x176a007c1770ba1 0x2c2f540038006))) (q (q (w 0xe3c78002807b 0x1862de81e90b9d 0xfe2031c0c70911 0x1d61eb8137069a) (w 0x57c03dc00300fd 0x28401a81cb1002 0xc25c8403046a 0xac185836480ff)) (q (w 0x21fc03c817307c2 0x22c326849b0946 0x42c2de83290336 0x23422685dd0ba6) (w 0x176c001803b0646 0xac05485da8057 0x2600180088057 0x1444015c02b0bb1)))) (q (q (q (w 0xc069885e80f3 0x5c417d887e8117 0x113413d863b0896 0x20442e9408d895e) (w 0x24c10485bd012b 0x1e42e8800309b2 0x177203cc5db0056 0xac2ed8079011a)) (q (w 0x27c07482ba8057 0x464107814b014a 0x6fc069807f018e 0xc0a740798006) (w 0xf541e580b8811b 0x19c41c80808127 0x96c40a80df06e2 0xbfc071801880cf))) (q (q (w 0x27c0928425009a 0x31c107814b014a 0x34c143802b037e 0x19c2de40198006) (w 0x13242eb840d0032 0x174402785d300fe 0xe242e940678056 0x1dc015407f8056)) (q (w 0xacc00c40818b7a 0x1fc1a380810bba 0x1b40e6401980ce 0x10408987ed0406) (w 0x34c063809f0296 0x19e00181bf013a 0x1e6200cc0190ba5 0x138c027825b0e42))))) (q (q (q (q (w 0x1e42de406d8056 0x6600c806d0ba2 0x14842a281a90a4d 0x104c10e806f005a) (w 0x3543e280b1001a 0x27403385bd00db 0x662ec80190056 0x18c402d83e504d5)) (q (w 0x1bfc02785d71032 0xe3a028c05103de 0x1324318805b02de 0x107c0f7804f00b7) (w 0x6406a802b00a2 0x25c0f3861680a3 0x157c366831f0fe6 0x7bc2a18067813a))) (q (q (w 0x874209800d107a 0x14406a802b013a 0xe6414a40518032 0x101c03085d300aa) (w 0x13c01584c90656 0x35c2e940558ba2 0x174402a832b00c2 0x2ec3f6405580a2)) (q (w 0xd3203fc09d00f3 0x1ba40bd872300b2 0x174c04980790082 0x2742de85d700ae) (w 0x14400c84270056 0x190c270404180aa 0x175c08d881f0262 0x17742de82b30dfe)))) (q (q (q (w 0x14400c809d068e 0x662ec804100aa 0xc00c81c70989 0x174428880188083) (w 0x640e3800680a3 0xdb402880950006 0x1ca003c0190082 0x185420982ef034a)) (q (w 0x1c7c06a868d04fe 0x402884e306ba 0x96c01584c9000e 0x23c35740418032) (w 0x1e0c20782c3058a 0xd7412982590732 0x21ec06f87490826 0x1042ee84af0056))) (q (q (w 0x4400c8051000e 0x33400c40078032 0x7e43654007800e 0x8e41474019851e) (w 0x6600180188057 0x1ac020c0070b9d 0x183c01f85f280a3 0xc00385e70272)) (q (w 0x1c01181fa807f 0xc0f940238006 0x15e001820880ab 0x92202cc00307a5) (w 0xc12540738006 0x196001806480f3 0xd8a040c0030419 0xc0da408f8006))))))) (q (q (q (q (q (q (w 0x25600183548127 0x3ea04bc0030861 0xc084409b8006 0x2a60018234814f) (w 0x71a055c0030375 0xc06940ad8006 0x2d600181be8167 0x52205cc0030201)) (q (w 0xc10940bb8006 0x30e00182c0817b 0x1a2062c003031d 0x75405f40038006) (w 0x9741f28371092e 0x46c40c825b0cfa 0x232034c43d0992 0x1cc27b405780ae))) (q (q (w 0x5fc22e846d0a02 0x1ce003844d0176 0x10cc40186d30251 0x2fe1ce826e8177) (w 0x1e62064c0510ba5 0x2cc2ed80910442 0x220418380aa81a7 0x22e059808b0122)) (q (w 0xd1c065825b01a5 0x3243c8808b0c1e 0x113c03d82c28123 0x12e401a873302be) (w 0xd620180a90142 0x1c18d81790031 0x244055c25b00a2 0xaa069c3470166)))) (q (q (q (w 0x2cc003803d073e 0xb5400e80388057 0x30c3b581bd00e2 0xf3c059800700be) (w 0x107c069802b0c22 0x7604880c90f22 0xae05980350c11 0x17ac05b839f0189)) (q (w 0x74015800b0156 0xd1c00380b30122 0x173a00ec0c90f22 0x19f40018497017e) (w 0x10f422f8027040a 0x1440038407049e 0x176408d825b068e 0x1cc2ed40278f22))) (q (q (w 0x9e013825b0bae 0x9c027803f0c21 0x16a013c791068e 0xc6c1b8806901aa) (w 0x132412d8007080e 0xd6064801d004e 0x1c01a87590bcd 0x32400e80270f22)) (q (w 0x1c0db803c806b 0xd4064801d004e 0x7606487910bb2 0x9ba013c0070289) (w 0x740134035865e 0x2940cc814a803b 0xe605a80c700c6 0x16fc01fc0b50119))))) (q (q (q (q (w 0xfc2e5405b800e 0x2cc1cf801880bf 0x74045805f00b6 0xebc01140198192) (w 0x17c00c80cf016a 0x2cc1a3801d00b6 0x1e200cc0c90116 0x1341fa82430036)) (q (w 0xdc0ae83110536 0x27c05280170072 0x31c148841f0296 0x642e4802b016a) (w 0x3243c8801d0166 0xcd404480fe802f 0x16f401485da8033 0x8e00e80c90037))) (q (q (w 0x117c00184970069 0x1c6c30a820503fe 0xe08d843d0992 0x1f41cf80190d95) (w 0x104001825f04c2 0x5c1a38051080e 0x2ea001c0230992 0x100c00380a7064e)) (q (w 0x81c3a040078972 0x1ec23d847d0586 0x11b402c815f0512 0xf440738265000e) (w 0x100c05480a10972 0x32400185bd0bae 0x13c00b8023003a 0x3243c885d9068e)))) (q (q (q (w 0x2b42604003804e 0x5e01e85e6800f 0x16542a480310089 0x8f42a1851f0132) (w 0x9e43528165044a 0x23c00cc25b0cf6 0x174c2de800301be 0x6606a8018803b)) (q (w 0x8e0f680c70179 0x2401180b904c9 0x262e7801d0bb6 0xb2c3dd80c70ec1) (w 0x904220842505fe 0x19e436583b7077a 0xe6406b84c907de 0x23c2e9801d0012))) (q (q (w 0x152004c5d30006 0x99405c84550c9e 0x8e0f680b50046 0x20ba013c06b0011) (w 0x984141854301a2 0xc64063833b04a6 0x8b4110824102d6 0x1f4360839f0dc6)) (q (w 0x9c2fc85ff0c32 0xc00e8009016a 0x1512004c01d0046 0x125c290840b022a) (w 0xa4c34f80f4803b 0x23c00485d0804f 0x6ac1be40098006 0x2600485d28057)))))) (q (q (q (q (q (w 0x2741dd852f0b79 0xe2400440318012 0x172401085ca806b 0x8e01185da806f) (w 0xe630784270c15 0xe401080830c11 0xeec04e8479013a 0xd400480310046)) (q (w 0x8c14b80088047 0x262e980310096 0xd2a011c0030ba9 0x22043b94031887a) (w 0x176a01ac0e5025e 0x91a01cc009010e 0x19f410280ef0b2a 0x100408d802f01ea))) (q (q (w 0xd2017c43f04b6 0x20a42ed859b07a2 0xe42e7802f0bae 0x1401180090032) (w 0xcd4044801c805f 0x43401386d90502 0x1f41cf86e3045a 0xbc00d8008803b)) (q (w 0xbc03080088037 0xe601f85bc806b 0x132401a801d0012 0x6e01780230036) (w 0x2400d843f0071 0x6e2e8802f0046 0x166a003c0070bb1 0x914072807d0092)))) (q (q (q (w 0xf4404285cf0bb2 0x2400d85db000e 0x242ed80290b7a 0x6c2ec40078ba2) (w 0x170200ec0090f22 0x17cc003800500ae 0x1e00e80090036 0x1cf4211880f0145)) (q (w 0x27412d87f7040a 0x16f40038005068e 0x176a00dc0b5000b 0x761a383e7003e) (w 0x6c004808d0009 0x3dc28c40058bb2 0x119417e8589088e 0x61c24a81d50d0a))) (q (q (w 0x87c10282eb0066 0x1cf4138862b0f46 0x274018825b0e62 0x140038023087e) (w 0x1c00e80088037 0xf040c640098036 0x10c02380670ace 0x27410f807f026a)) (q (w 0x1400480070046 0x6406640058bb2 0xd742eb4009800a 0x1c00480050002) (w 0x334002400184b6 0x20430840018002 0x1e000804e800b 0x21fc16183dd012d))))) (q (q (q (q (w 0x2634c80650706 0x13a00cc29d000d 0x400c80170272 0x17cc002860e8033) (w 0x1842002c0010032 0x41a383490012 0x1600c860f000a 0xff200cc0070bb1)) (q (w 0x1f140be841302ce 0x100411c80d50d6e 0x1404e81210872 0x1f4a002c0190046) (w 0x111401240198772 0x6e19083990472 0x1b2002c0050bb1 0x40108613013a))) (q (q (w 0x40038139002e 0x1dc00480ca800f 0x36200ec0010016 0x2dc003801d00ba) (w 0xd4a003c001000a 0x51c1d984e10246 0x79c155401d813a 0x15741018497032e)) (q (w 0x1bc01685190a7a 0x1f14058821d001a 0x1c002809d01aa 0x42ee40058bb2) (w 0x7e056865d000f 0x14d404d4005800a 0x188c0068567002a 0x27406e832d0032)))) (q (q (q (w 0x10dc42740158802 0x10940f5800d00de 0x6c429d80d70eae 0x171404e801d0b8e) (w 0x1401b8003000a 0x360008017000e 0x24c43c80150bad 0x3442ea8749003a)) (q (w 0x3405a80950bb6 0x1c01d85d10042 0x17640008003002e 0x3401c85d2801b) (w 0x2c2ec4005800a 0x14003832b0017 0x9643784005803e 0x560158004801b))) (q (q (w 0x3540ba886d0f89 0x21340f54017813a 0x16f42cd837f00b2 0x14027807708b6) (w 0xec00785db0002 0x6a007c5d3000e 0x1d243908399001a 0xc9415280090bb6)) (q (w 0x33404780df0baa 0x3c2ec80110ba6 0x260018005000e 0x40028017009d) (w 0x39400a859a801b 0x4421d811b00ea 0x175400685d906da 0xc0028009000e)))))))) (q (q (q (w 0x117436185d6801b 0xf5c009826d0182 0x16f400180050baa 0x173c0048007001a) (w 0x361a3808e8013 0x5d2007c32b0011 0x1f1408680d506f6 0x181c21f807d004e)) (q (w 0xc0008009000a 0x2c00086110b9a 0x340024011801e 0x1e44300400d8006) (w 0x60088001001a 0xc002808f0ba5 0x14c0004003868e 0x2405780110006))) (w 0x3c00580068003 0x10096 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h116 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754804 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u57 Z2490 57),Z4140⟩,⟨(R u12 Z474 12),Z1644,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u12 Z474 12)⟩,⟨Z920,Z2020,(R (R (R Z3233 u59 59) u64 64) u191 191),Z920⟩,⟨(R u21 Z1133 21),(R u101 Z2322 101),Z3811,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1500,Z2604,(R u65 Z69 65)⟩,⟨(R u27 Z532 27),(R (R Z1761 u97 97) u100 100),(R u121 Z2938 121),(R u27 Z532 27)⟩,⟨(R u27 Z956 27),(R Z2086 u33 33),Z3325,(R u27 Z956 27)⟩,⟨Z1187,(R u14 Z2349 14),Z4019,Z1187⟩⟩,⟨⟨Z141,(R u14 Z1520 14),Z2753,Z141⟩,⟨(R u14 Z689 14),(R u101 Z1895 101),(R (R Z3101 u122 122) u128 128),(R u14 Z689 14)⟩,⟨Z1020,(R Z2166 u122 122),Z3519,Z1020⟩,⟨(R u120 Z1223 120),Z2399,Z4069,(R u120 Z1223 120)⟩⟩,⟨⟨Z404,(R u27 Z1571 27),Z2824,Z404⟩,⟨Z797,(R u101 Z1941 101),(R Z3155 u117 117),Z797⟩,⟨Z1076,Z2220,Z3651,Z1076⟩,⟨Z1288,(R u79 Z2426 79),Z4115,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1433,Z2551,Z4151⟩,⟨Z479,(R Z1656 u128 128),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z479⟩,⟨Z929,Z2046,(R Z3258 u128 128),Z929⟩,⟨(R u21 Z1143 21),(R u14 Z2333 14),Z3820,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1506 14),(R (R Z2618 u59 59) u179 179),(R u1 Z90 1)⟩,⟨(R u12 Z567 12),(R (R Z1787 u33 33) u36 36),(R u121 Z2943 121),(R u12 Z567 12)⟩,⟨(R (R Z983 u81 81) u91 91),(R u121 Z2106 121),Z3352,(R (R Z983 u81 81) u91 91)⟩,⟨Z1196,Z2366,Z4027,Z1196⟩⟩,⟨⟨(R u12 Z158 12),Z1537,(R (R Z2776 u53 53) u56 56),(R u12 Z158 12)⟩,⟨(R u79 Z753 79),(R u37 Z1907 37),(R u57 Z3106 57),(R u79 Z753 79)⟩,⟨Z1036,Z2181,Z3545,Z1036⟩,⟨(R u120 Z1227 120),Z2411,Z4076,(R u120 Z1227 120)⟩⟩,⟨⟨(R u65 Z449 65),(R u79 Z1587 79),(R u120 Z2837 120),(R u65 Z449 65)⟩,⟨Z823,(R u37 Z1961 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z823⟩,⟨(R u21 Z1081 21),Z2252,Z3666,(R u21 Z1081 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2437,Z4122,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1443 u76 76) u91 91),(R (R Z2565 u58 58) u178 178),Z4166⟩,⟨(R (R Z508 u76 76) u78 78),Z1729,(R u57 Z2925 57),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z934 u81 81),(R u120 Z2057 120),(R Z3262 u128 128),(R Z934 u81 81)⟩,⟨(R u85 Z1157 85),Z2341,Z3825,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u14 Z1512 14),(R Z2641 u116 116),(R u1 Z103 1)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1811,(R u121 Z3027 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z992,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3445,Z992⟩,⟨Z1213,(R Z2377 u78 78),Z4039,Z1213⟩⟩,⟨⟨(R Z270 u5 5),(R Z1547 u78 78),(R u120 Z2792 120),(R Z270 u5 5)⟩,⟨Z777,(R u37 Z1912 37),(R u57 Z3118 57),Z777⟩,⟨(R Z1041 u116 116),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3610,(R Z1041 u116 116)⟩,⟨(R u57 Z1242 57),(R u79 Z2415 79),(R (R Z4104 u36 36) u100 100),(R u57 Z1242 57)⟩⟩,⟨⟨(R u12 Z462 12),(R u79 Z1599 79),(R u120 Z2841 120),(R u12 Z462 12)⟩,⟨Z897,(R u101 Z1985 101),(R (R Z3205 u122 122) u128 128),Z897⟩,⟨(R u85 Z1104 85),(R (R Z2273 u76 76) u100 100),Z3690,(R u85 Z1104 85)⟩,⟨Z1328,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4126,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1456 21),(R (R Z2591 u116 116) u122 122),(R u65 Z62 65)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1755,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u27 (R u12 Z520 12) 27)⟩,⟨(R u27 Z944 27),(R u57 Z2070 57),Z3319,(R u27 Z944 27)⟩,⟨(R u85 Z1168 85),(R u14 Z2345 14),Z3872,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1516 14),Z2649,(R u65 Z118 65)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1879 37),(R u121 Z3039 121),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2156,Z3498,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1218 120),Z2387,Z4043,(R u120 Z1218 120)⟩⟩,⟨⟨(R u79 Z335 79),(R u27 Z1558 27),Z2797,(R u79 Z335 79)⟩,⟨(R u14 Z793 14),(R u101 Z1934 101),(R u121 Z3138 121),(R u14 Z793 14)⟩,⟨(R u85 Z1060 85),Z2205,Z3635,(R u85 Z1060 85)⟩,⟨(R u121 Z1268 121),Z2420,(R (R Z4111 u36 36) u100 100),(R u121 Z1268 121)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2888 120),(R u14 (R u12 Z470 12) 14)⟩,⟨Z903,(R u101 Z1996 101),(R (R Z3210 u122 122) u128 128),Z903⟩,⟨(R u85 Z1111 85),(R u37 Z2284 37),Z3703,(R u85 Z1111 85)⟩,⟨(R Z1339 u122 122),(R Z2484 u128 128),Z4133,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 Z2516 121),Z4141⟩,⟨(R u12 Z475 12),Z1653,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u12 Z475 12)⟩,⟨Z922,Z2026,(R (R (R Z3234 u59 59) u64 64) u191 191),Z922⟩,⟨(R u21 Z1140 21),Z2325,Z3813,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1501,Z2613,(R u65 Z70 65)⟩,⟨(R u79 Z551 79),Z1765,(R u121 Z2939 121),(R u79 Z551 79)⟩,⟨(R Z959 u17 17),(R u121 Z2093 121),Z3327,(R Z959 u17 17)⟩,⟨Z1188,Z2356,(R (R Z4022 u36 36) u100 100),Z1188⟩⟩,⟨⟨(R u12 Z149 12),Z1527,Z2770,(R u12 Z149 12)⟩,⟨(R (R u14 Z693 14) u142 142),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3102 u116 116) u122 122),(R (R u14 Z693 14) u142 142)⟩,⟨Z1023,(R Z2167 u122 122),Z3521,Z1023⟩,⟨(R u120 Z1224 120),(R Z2404 u15 15),Z4070,(R u120 Z1224 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z1577 u15 15),Z2826,(R u1 Z408 1)⟩,⟨(R u79 Z811 79),Z1958,Z3158,(R u79 Z811 79)⟩,⟨(R u21 Z1077 21),Z2221,Z3661,(R u21 Z1077 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z4116,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,Z1435,Z2560,Z4152⟩,⟨Z495,(R Z1657 u128 128),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z495⟩,⟨(R Z930 u81 81),(R u120 Z2047 120),(R Z3259 u128 128),(R Z930 u81 81)⟩,⟨(R u21 Z1144 21),Z2335,Z3821,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1507,(R (R Z2619 u59 59) u179 179),(R u1 Z91 1)⟩,⟨(R u12 Z570 12),(R (R Z1788 u33 33) u36 36),(R u121 Z2944 121),(R u12 Z570 12)⟩,⟨(R (R Z988 u81 81) u91 91),Z2117,Z3359,(R (R Z988 u81 81) u91 91)⟩,⟨Z1199,Z2367,Z4033,Z1199⟩⟩,⟨⟨(R Z164 u36 36),Z1539,(R (R Z2777 u53 53) u56 56),(R Z164 u36 36)⟩,⟨(R u79 Z756 79),(R u37 Z1908 37),(R u57 Z3111 57),(R u79 Z756 79)⟩,⟨(R Z1037 u116 116),Z2188,Z3546,(R Z1037 u116 116)⟩,⟨(R u120 Z1228 120),(R u79 Z2412 79),Z4077,(R u120 Z1228 120)⟩⟩,⟨⟨Z455,Z1588,(R u120 Z2838 120),Z455⟩,⟨Z883,(R u37 Z1969 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z883⟩,⟨(R u21 Z1083 21),Z2255,Z3668,(R u21 Z1083 21)⟩,⟨Z1316,Z2439,Z4123,Z1316⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1444 u76 76) u91 91),(R (R Z2567 u58 58) u178 178),Z4167⟩,⟨Z512,Z1732,(R u57 Z2926 57),Z512⟩,⟨Z936,(R Z2059 u100 100),Z3263,Z936⟩,⟨(R u85 Z1159 85),(R u14 Z2342 14),Z3854,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1513,(R Z2642 u116 116),(R u1 Z104 1)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R Z1813 u97 97) u100 100),(R u121 Z3028 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z995,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3488,Z995⟩,⟨(R u120 Z1215 120),Z2382,Z4040,(R u120 Z1215 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1553,(R u120 Z2793 120),(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 Z1913 37),(R Z3129 u53 53),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1046 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613,(R u21 Z1046 21)⟩,⟨(R u57 Z1245 57),Z2416,(R (R Z4105 u36 36) u100 100),(R u57 Z1245 57)⟩⟩,⟨⟨(R u12 Z463 12),Z1606,(R u120 Z2842 120),(R u12 Z463 12)⟩,⟨Z898,(R u101 Z1986 101),(R (R Z3206 u122 122) u128 128),Z898⟩,⟨(R u85 Z1106 85),(R (R Z2274 u76 76) u100 100),Z3691,(R u85 Z1106 85)⟩,⟨(R Z1336 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4130,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1475 85),(R Z2592 u122 122),(R u65 Z63 65)⟩,⟨(R u12 Z521 12),Z1758,(R u121 Z2935 121),(R u12 Z521 12)⟩,⟨(R u27 Z945 27),(R u57 Z2074 57),Z3321,(R u27 Z945 27)⟩,⟨(R u85 Z1170 85),Z2346,(R (R Z3906 u36 36) u100 100),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1517 14),Z2651,(R u65 Z127 65)⟩,⟨(R u14 Z683 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3052,(R u14 Z683 14)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2158,Z3500,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1219,Z2388,Z4049,Z1219⟩⟩,⟨⟨(R Z375 u136 136),(R u27 Z1560 27),(R Z2804 u117 117),(R Z375 u136 136)⟩,⟨(R u12 Z794 12),(R u101 Z1936 101),(R u121 Z3143 121),(R u12 Z794 12)⟩,⟨(R u85 Z1062 85),Z2217,Z3641,(R u85 Z1062 85)⟩,⟨(R u121 Z1271 121),(R u79 Z2421 79),(R (R Z4112 u36 36) u100 100),(R u121 Z1271 121)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z1630 u64 64) u160 160),(R u120 Z2889 120),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z904 u17 17),(R u101 Z1998 101),Z3211,(R Z904 u17 17)⟩,⟨(R u85 Z1112 85),(R u37 Z2287 37),Z3752,(R u85 Z1112 85)⟩,⟨(R Z1340 u122 122),(R Z2485 u128 128),Z4134,(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4145⟩,⟨(R u14 Z476 14),(R Z1654 u128 128),(R u120 (R Z2908 u116 116) 120),(R u14 Z476 14)⟩,⟨Z924,(R (R Z2034 u36 36) u56 56),(R (R (R Z3236 u59 59) u64 64) u191 191),Z924⟩,⟨(R u21 Z1141 21),Z2329,Z3816,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1503 14),(R (R Z2615 u59 59) u179 179),(R u65 Z71 65)⟩,⟨(R u79 Z556 79),Z1782,(R u121 Z2940 121),(R u79 Z556 79)⟩,⟨Z968,(R u121 Z2096 121),Z3328,Z968⟩,⟨Z1193,Z2358,Z4025,Z1193⟩⟩,⟨⟨(R u12 Z152 12),Z1530,Z2771,(R u12 Z152 12)⟩,⟨(R u79 Z751 79),Z1905,(R (R (R Z3104 u116 116) u122 122) u128 128),(R u79 Z751 79)⟩,⟨Z1026,(R Z2168 u122 122),Z3524,Z1026⟩,⟨Z1225,(R Z2408 u15 15),Z4071,Z1225⟩⟩,⟨⟨(R u1 Z414 1),(R u79 Z1582 79),(R (R Z2829 u53 53) u56 56),(R u1 Z414 1)⟩,⟨(R u79 Z812 79),(R u37 Z1959 37),Z3168,(R u79 Z812 79)⟩,⟨(R u21 Z1078 21),Z2222,Z3663,(R u21 Z1078 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z4117,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1438,(R (R Z2562 u58 58) u178 178),Z4153⟩,⟨Z505,(R Z1658 u128 128),(R u57 Z2923 57),Z505⟩,⟨(R Z931 u81 81),(R u120 Z2051 120),(R Z3260 u128 128),(R Z931 u81 81)⟩,⟨(R Z1154 u151 151),(R u14 Z2336 14),Z3823,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1510 14),Z2636,(R u1 Z92 1)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1808,(R (R u121 Z2945 121) u122 122),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z989,Z2135,Z3373,Z989⟩,⟨(R Z1205 u56 56),Z2369,Z4035,(R Z1205 u56 56)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1541,(R u120 Z2790 120),(R (R Z189 u76 76) u100 100)⟩,⟨(R u79 Z773 79),(R u37 Z1910 37),(R u57 Z3112 57),(R u79 Z773 79)⟩,⟨(R Z1038 u116 116),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3550,(R Z1038 u116 116)⟩,⟨Z1235,Z2413,Z4078,Z1235⟩⟩,⟨⟨Z459,(R u79 Z1589 79),(R u120 Z2839 120),Z459⟩,⟨Z894,(R u37 Z1970 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z894⟩,⟨(R u21 Z1085 21),Z2261,Z3670,(R u21 Z1085 21)⟩,⟨Z1325,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4124,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1445 u76 76) u91 91),(R (R Z2588 u116 116) u122 122),(R u1 Z44 1)⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R Z1734 u33 33) u36 36),(R u57 Z2927 57),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u27 Z941 27),Z2064,Z3317,(R u27 Z941 27)⟩,⟨(R u85 Z1166 85),Z2343,Z3866,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u14 Z1514 14),(R Z2643 u116 116),(R u65 Z116 65)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1814 u97 97) u100 100),(R u121 Z3036 121),(R (R Z644 u5 5) u15 15)⟩,⟨Z1001,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3491,Z1001⟩,⟨Z1216,Z2383,Z4041,Z1216⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u27 Z1554 27),(R u120 Z2794 120),(R (R Z326 u5 5) u15 15)⟩,⟨(R u14 (R u12 Z789 12) 14),(R u101 Z1932 101),(R u121 Z3132 121),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u21 Z1050 21),Z2198,Z3632,(R u21 Z1050 21)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u79 Z2417 79),(R (R Z4106 u36 36) u100 100),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u14 Z465 14),Z1608,Z2849,(R u14 Z465 14)⟩,⟨Z899,(R u101 Z1987 101),(R (R Z3207 u122 122) u128 128),Z899⟩,⟨(R u85 Z1107 85),(R (R Z2275 u76 76) u100 100),Z3694,(R u85 Z1107 85)⟩,⟨(R Z1337 u122 122),Z2479,Z4131,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1481 85),(R (R Z2593 u116 116) u122 122),(R u65 Z65 65)⟩,⟨(R u27 (R u12 Z522 12) 27),(R (R Z1759 u97 97) u100 100),(R u121 Z2936 121),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u27 Z953 27),(R u57 Z2076 57),Z3322,(R u27 Z953 27)⟩,⟨Z1180,(R u14 Z2347 14),Z3909,Z1180⟩⟩,⟨⟨(R u65 Z129 65),Z1518,Z2656,(R u65 Z129 65)⟩,⟨(R u14 Z684 14),(R u101 Z1889 101),(R (R (R Z3099 u116 116) u122 122) u128 128),(R u14 Z684 14)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2161,Z3505,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1221 120),Z2390,(R (R Z4067 u36 36) u100 100),(R u120 Z1221 120)⟩⟩,⟨⟨Z381,Z1562,Z2806,Z381⟩,⟨(R u12 Z795 12),(R u101 Z1937 101),(R u121 Z3144 121),(R u12 Z795 12)⟩,⟨(R u85 Z1066 85),Z2218,Z3644,(R u85 Z1066 85)⟩,⟨(R u121 Z1280 121),(R u79 Z2424 79),(R (R Z4113 u36 36) u100 100),(R u121 Z1280 121)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2895 120),(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z906 u17 17),Z2009,Z3231,(R Z906 u17 17)⟩,⟨(R u21 Z1130 21),(R u37 Z2290 37),Z3756,(R u21 Z1130 21)⟩,⟨(R u27 Z1358 27),(R Z2486 u128 128),Z4138,(R u27 Z1358 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1431,Z2541,Z4147⟩,⟨(R u14 Z478 14),(R Z1655 u128 128),(R (R u120 Z2909 120) u128 128),(R u14 Z478 14)⟩,⟨Z927,(R u120 Z2045 120),(R (R Z3237 u59 59) u191 191),Z927⟩,⟨(R u21 Z1142 21),Z2332,Z3817,(R u21 Z1142 21)⟩⟩,⟨⟨Z87,Z1504,(R (R Z2616 u59 59) u179 179),Z87⟩,⟨(R u12 Z566 12),Z1785,(R u121 Z2941 121),(R u12 Z566 12)⟩,⟨Z969,(R u121 Z2102 121),Z3351,Z969⟩,⟨Z1194,Z2361,Z4026,Z1194⟩⟩,⟨⟨(R u12 Z155 12),Z1533,Z2772,(R u12 Z155 12)⟩,⟨(R u79 Z752 79),(R u37 Z1906 37),Z3105,(R u79 Z752 79)⟩,⟨Z1029,Z2170,Z3525,Z1029⟩,⟨(R u120 Z1226 120),Z2409,Z4072,(R u120 Z1226 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1583,(R (R Z2830 u53 53) u56 56),(R u65 Z434 65)⟩,⟨(R u79 Z813 79),(R u37 Z1960 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z813 79)⟩,⟨(R u21 Z1080 21),Z2250,Z3665,(R u21 Z1080 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2435,Z4121,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1441 u76 76) u91 91),(R (R Z2563 u58 58) u178 178),Z4165⟩,⟨(R (R Z506 u76 76) u78 78),Z1712,(R u57 Z2924 57),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z932 u81 81),Z2052,(R Z3261 u128 128),(R Z932 u81 81)⟩,⟨(R u85 Z1156 85),Z2340,Z3824,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1511,Z2639,(R u1 Z102 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1809,(R u121 Z3026 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z990,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3384,Z990⟩,⟨(R Z1206 u56 56),Z2372,(R (R Z4038 u36 36) u100 100),(R Z1206 u56 56)⟩⟩,⟨⟨(R u14 Z262 14),Z1544,(R u120 Z2791 120),(R u14 Z262 14)⟩,⟨(R u79 Z776 79),(R u37 Z1911 37),(R u57 Z3117 57),(R u79 Z776 79)⟩,⟨(R Z1040 u116 116),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3551,(R Z1040 u116 116)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2414,(R (R Z4103 u36 36) u100 100),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u79 Z1595 79),(R u120 Z2840 120),(R u14 (R u12 Z460 12) 14)⟩,⟨Z896,(R u37 Z1972 37),Z3204,Z896⟩,⟨(R u85 Z1103 85),(R (R Z2271 u76 76) u100 100),Z3689,(R u85 Z1103 85)⟩,⟨Z1326,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4125,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1449 21),(R (R Z2589 u116 116) u122 122),(R u1 Z45 1)⟩,⟨(R u12 Z516 12),(R (R Z1735 u33 33) u36 36),(R u57 Z2928 57),(R u12 Z516 12)⟩,⟨Z943,(R u57 Z2067 57),Z3318,Z943⟩,⟨(R u85 Z1167 85),(R u14 Z2344 14),Z3868,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1515,(R Z2645 u116 116),(R u65 Z117 65)⟩,⟨(R u79 Z660 79),(R u37 Z1875 37),(R u121 Z3037 121),(R u79 Z660 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2154,Z3495,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1217 120),Z2385,Z4042,(R u120 Z1217 120)⟩⟩,⟨⟨(R u79 Z334 79),Z1557,(R u120 Z2795 120),(R u79 Z334 79)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u101 Z1933 101),(R u121 Z3137 121),(R u14 (R u12 Z790 12) 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2201,Z3633,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u79 Z2418 79),(R (R Z4107 u36 36) u100 100),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z469,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2850,Z469⟩,⟨Z902,(R u101 Z1995 101),(R Z3209 u122 122),Z902⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),Z3696,(R u85 Z1109 85)⟩,⟨(R Z1338 u122 122),(R Z2482 u128 128),Z4132,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1484 85),Z2594,(R u65 Z68 65)⟩,⟨(R u27 Z528 27),(R (R Z1760 u97 97) u100 100),(R u121 Z2937 121),(R u27 Z528 27)⟩,⟨(R u27 Z954 27),(R u57 Z2080 57),Z3323,(R u27 Z954 27)⟩,⟨Z1182,(R u14 Z2348 14),Z4017,Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R u14 Z1519 14),Z2662,(R u65 Z130 65)⟩,⟨(R u14 Z687 14),(R u101 Z1891 101),(R (R (R Z3100 u116 116) u122 122) u128 128),(R u14 Z687 14)⟩,⟨Z1017,(R Z2164 u122 122),Z3517,Z1017⟩,⟨Z1222,Z2394,Z4068,Z1222⟩⟩,⟨⟨Z403,(R u27 Z1566 27),Z2823,Z403⟩,⟨(R u12 Z796 12),(R u101 Z1938 101),(R u121 Z3150 121),(R u12 Z796 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2219,Z3645,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2425,Z4114,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u12 Z473 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2901 120),(R u12 Z473 12)⟩,⟨(R Z908 u17 17),Z2011,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z908 u17 17)⟩,⟨(R u21 Z1131 21),(R u37 Z2291 37),Z3810,(R u21 Z1131 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2487 u128 128),Z4139,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
