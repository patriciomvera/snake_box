import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2671530 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906349229) (lf 14430134419) (lf 3326257)) (node (lf 11745239183) (lf 12819308723) (lf 6376087639) (lf 117657945423896)) (node (lf 7969822190145161560200) (lf 1564847) (lf 136904835899561) (lf 136352327729216)) (node (lf 125906229436549) (lf 972891882010476680) (lf 16577781975) (lf 125906229436549))) (node (node (lf 4630683653) (lf 8781505959783715618958) (lf 9076798002144061571270) (lf 3162443)) (node (lf 10403094675) (lf 16711622825) (lf 6510215200) (lf 14227767331)) (node (lf 1318945) (lf 9445602264933327044768) (lf 1639370194860736556) (lf 2064451)) (node (lf 1384489) (lf 1925339) (lf 8255168575) (lf 1384489))) (node (node (lf 4765048839) (lf 12953460909) (lf 16711885013) (lf 3195245)) (node (lf 12147925139) (lf 16845856923) (lf 1044961022799544484) (lf 105564391079976)) (node (lf 15100813465) (lf 13758931077) (lf 17248936173) (lf 16913186902)) (node (lf 101716168319113) (lf 16040730831) (lf 3187075) (lf 101716168319113))) (node (node (lf 92919001325703) (lf 12550824083) (lf 2072795) (lf 116557896908816)) (node (lf 1253401) (lf 12953559213) (lf 9076870068535266394278) (lf 117659824472116)) (node (lf 29140078370853) (lf 15503777927) (lf 679987) (lf 16643981419)) (node (lf 1925295) (lf 1712333) (lf 3293463) (lf 1925295)))) (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 5704925252) (lf 3178813)) (node (lf 97316510998665) (lf 135252682408114) (lf 15101321435) (lf 10201423896)) (node (lf 14698111123) (lf 35738289143856) (lf 1908905) (lf 14362001475)) (node (lf 1368103) (lf 745549) (lf 1153058410315186392) (lf 1368103))) (node (node (lf 13221568645) (lf 35737416605737) (lf 1108007568621101254) (lf 3293515)) (node (lf 1220629) (lf 101716973658265) (lf 106993846205060452603936802) (lf 15033172003)) (node (lf 53330676293649) (lf 680003) (lf 16980484301) (lf 125358553464916)) (node (lf 26391030841380) (lf 7315529805) (lf 8188051518) (lf 26391030841380))) (node (node (lf 13356032135) (lf 11879653521) (lf 15101272217) (lf 3244399)) (node (lf 12147957909) (lf 35738221977645) (lf 61029808365639) (lf 117659019165736)) (node (lf 123708011454617) (lf 125907840311429) (lf 17248690353) (lf 15772418144)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 3260675) (lf 8560081976655523119240))) (node (node (lf 9731907717) (lf 32988906012708) (lf 1843405) (lf 126453501706256)) (node (lf 18143619751945) (lf 139100905971885) (lf 136904835916005) (lf 12080472116)) (node (lf 29140078338053) (lf 8486466157489704943750) (lf 2023635) (lf 16913465464)) (node (lf 3288703013) (lf 15101206673) (lf 3309861) (lf 3288703013)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 14564368581) (lf 3350935)) (node (lf 7674638256168252850316) (lf 12953526453) (lf 14967070935) (lf 11274616867)) (node (lf 1548429) (lf 106115691421857) (lf 909419) (lf 15302418532)) (node (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 2056315) (lf 10847144907794593103878))) (node (node (lf 13221798021) (lf 106114751783081) (lf 119311441764505) (lf 3244369)) (node (lf 29138736029701) (lf 4228358203) (lf 59380406698052) (lf 15435874339)) (node (lf 1843361) (lf 1728707) (lf 9298226494919463764140) (lf 136353669906516)) (node (lf 97318121824421) (lf 15906480325) (lf 17249050849) (lf 97318121824421))) (node (node (lf 22541666164743) (lf 3959857203) (lf 1827035) (lf 3187075)) (node (lf 12147925125) (lf 12953559227) (lf 60480052543558) (lf 11275165736)) (node (lf 319523) (lf 56630687883271) (lf 1153052362329948336) (lf 15301697636)) (node (lf 368675) (lf 1712209) (lf 3350935) (lf 368675))) (node (node (lf 10268844169) (lf 103916265447589) (lf 2072789) (lf 16912613392)) (node (lf 17593863929864) (lf 4362592315) (lf 1908967) (lf 13087801408)) (node (lf 88255274414894044026257412) (lf 15638077639) (lf 2056371) (lf 88255274414894044026257412)) (node (lf 7315234853) (lf 5839167571) (lf 3260711) (lf 7315234853)))) (node (node (node (lf 1409359877) (lf 11745419407) (lf 51682885648454) (lf 3342661)) (node (lf 1543675923) (lf 12953526441) (lf 6510329936) (lf 12885426211)) (node (lf 122056529363086) (lf 7121298999747529801888) (lf 1958123) (lf 1597547)) (node (lf 11745419399) (lf 1695939) (lf 16980598971) (lf 11745419399))) (node (node (lf 2617319431) (lf 11879702673) (lf 14564384921) (lf 3244383)) (node (lf 10182836929063844724740) (lf 12819341499) (lf 59380406452260) (lf 16644333688)) (node (lf 12953329809) (lf 55531042021381) (lf 13503516619794991923246) (lf 126458199326806)) (node (lf 128104984289447) (lf 7449747535) (lf 17249018049) (lf 128104984289447))) (node (node (lf 9739988966106397196292) (lf 12550840499) (lf 16980386011) (lf 10939924496)) (node (lf 47830433718291) (lf 16980091067) (lf 495452590436827174) (lf 105565196386356)) (node (lf 1368227) (lf 15503843527) (lf 1007699) (lf 15435915366)) (node (lf 876603) (lf 15101206735) (lf 3178773) (lf 876603))) (node (node (lf 95117487743109) (lf 846777897163571348) (lf 6510338139) (lf 98966247473176)) (node (lf 972865490711117960) (lf 12953575599) (lf 16712016101) (lf 125357211287616)) (node (lf 125906229469349) (lf 15638143185) (lf 1126035161941164210) (lf 125906229469349)) (node (lf 15906250925) (lf 14430150867) (lf 3309867) (lf 15906250925))))) (node (node (node (node (lf 155653) (lf 8707709976289488437388) (lf 14698569875) (lf 3195187)) (node (lf 13892722831) (lf 12819308711) (lf 6376054863) (lf 123155503644696)) (node (lf 1269907) (lf 1581121) (lf 15638241449) (lf 16913006656)) (node (lf 6641602578041397330052) (lf 1044949476048404616) (lf 2023655) (lf 6641602578041397330052))) (node (node (lf 4630814725) (lf 1450033) (lf 999917878962176198) (lf 3195211)) (node (lf 14161191059) (lf 16711622809) (lf 9445746397715736690848) (lf 14228414548)) (node (lf 35736342700049) (lf 9445602263833815416992) (lf 16980484325) (lf 2064579)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 7449862207) (lf 26940786663461))) (node (node (lf 11208302727) (lf 11879686289) (lf 14564368537) (lf 3309933)) (node (lf 14295408787) (lf 9224227824150620029082) (lf 1062975421309026468) (lf 11274838056)) (node (lf 12953329809) (lf 15369674949) (lf 17248936145) (lf 125359358771296)) (node (lf 128105521225897) (lf 14027448463) (lf 3195139) (lf 128105521225897))) (node (node (lf 10268778631) (lf 1482805) (lf 16980386005) (lf 117657408552976)) (node (lf 18143619768341) (lf 139101174472877) (lf 9076843046387410583718) (lf 123157382692916)) (node (lf 55528357437477) (lf 127008023109831) (lf 67076786634802) (lf 16644923512)) (node (lf 1925307) (lf 14027432081) (lf 3178789) (lf 1925307)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 5704925204) (lf 3195197)) (node (lf 6493974569610265067656) (lf 135252279705766) (lf 123710025162959) (lf 15771828248)) (node (lf 1269909) (lf 35738289143840) (lf 16712016041) (lf 14362894422)) (node (lf 56628003282983) (lf 876621) (lf 1153058410315186360) (lf 56628003282983))) (node (node (lf 11074117765) (lf 35737416605713) (lf 1108007568553951430) (lf 3342667)) (node (lf 29138736029715) (lf 106115288604825) (lf 15504023779) (lf 15033720928)) (node (lf 1319065) (lf 811075) (lf 16980484269) (lf 126458065109076)) (node (lf 22542538801160) (lf 7315497029) (lf 7382745150) (lf 22542538801160))) (node (node (lf 891803995215036551) (lf 12953460881) (lf 16711884953) (lf 3285391)) (node (lf 14295441557) (lf 1423172670715281452) (lf 61029808365607) (lf 123156577386536)) (node (lf 123708011454609) (lf 8412670172895966150788) (lf 1153052362330144976) (lf 136354475212896)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 3293443) (lf 8560118005452542083208))) (node (node (lf 92919001325701) (lf 32988906012692) (lf 2072801) (lf 9664552976)) (node (lf 17593863946260) (lf 16980091061) (lf 15638257893) (lf 15772057652)) (node (lf 55528894341157) (lf 14564253893) (lf 2023603) (lf 55528894341157)) (node (lf 4094042157) (lf 1712273) (lf 3326245) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 972894631594852500) (lf 3178821)) (node (lf 7674638256168252850312) (lf 12416622761) (lf 14967038159) (lf 11275624488)) (node (lf 846764701211852940) (lf 106115691389105) (lf 876643) (lf 15435874371)) (node (lf 11745435815) (lf 1695949) (lf 1007707) (lf 11745435815))) (node (node (lf 7231862348606289805445) (lf 11879702697) (lf 15101272279) (lf 3260753)) (node (lf 46730922074117) (lf 4094124083) (lf 59380406698020) (lf 1925155)) (node (lf 10805780625) (lf 1859779) (lf 1957999) (lf 16913170516)) (node (lf 101716168335525) (lf 1695823) (lf 17249050817) (lf 101716168335525))) (node (node (lf 13745036271621) (lf 3557187603) (lf 1794259) (lf 3219847)) (node (lf 14295408773) (lf 139101174472891) (lf 60480052543526) (lf 15771959336)) (node (lf 417827) (lf 12027664488512300269574) (lf 1153052362061512880) (lf 15772450916)) (node (lf 876589) (lf 53331750412305) (lf 3178761) (lf 876589))) (node (node (lf 11342585993) (lf 101716973625493) (lf 2072781) (lf 10200834072)) (node (lf 101715094446217) (lf 4362592303) (lf 15638257833) (lf 116561118134336)) (node (lf 99517413531813) (lf 14564253833) (lf 1859795) (lf 99517413531813)) (node (lf 7315365933) (lf 6107603027) (lf 3162411) (lf 7315365933)))) (node (node (node (lf 2483101701) (lf 16040452263) (lf 51682885648406) (lf 3227975)) (node (lf 3422724115) (lf 12953526425) (lf 53332622835744) (lf 12886237248)) (node (lf 122058542678170) (lf 9445602264933595545776) (lf 1925347) (lf 1925315)) (node (lf 15503581351) (lf 1794255) (lf 16846119099) (lf 15503581351))) (node (node (lf 4764803079) (lf 106114751766697) (lf 136903762043033) (lf 3318163)) (node (lf 10268876947) (lf 12819325083) (lf 130307497435301) (lf 2064419)) (node (lf 15101075617) (lf 11953868503918561476612) (lf 16040911055) (lf 14362173526)) (node (lf 101716705222821) (lf 6375989319) (lf 17248821441) (lf 101716705222821))) (node (node (lf 9740061023700435124228) (lf 12148170899) (lf 1843419) (lf 98965710602256)) (node (lf 47830433718279) (lf 106115557138605) (lf 128108608413863) (lf 12080144436)) (node (lf 1466531) (lf 13893165191) (lf 1007667) (lf 15772467302)) (node (lf 10994736881380318609442) (lf 1712335) (lf 3227925) (lf 10994736881380318609442))) (node (node (lf 11611021453) (lf 828761849185206420) (lf 53332690001999) (lf 105563317338136)) (node (lf 972878685320454292) (lf 1581247) (lf 1908965) (lf 126456722931776)) (node (lf 125905424130181) (lf 14564335753) (lf 16712130791) (lf 125905424130181)) (node (lf 12684992677) (lf 14698586323) (lf 3326251) (lf 12684992677))))) (node (node (node (node (lf 286725) (lf 3288719399) (lf 8043744303020015894674) (lf 3277107)) (node (lf 927837190414786694) (lf 104465954128038) (lf 12913153249393756520526) (lf 125354526933016)) (node (lf 1532059) (lf 35738356260897) (lf 2040041) (lf 14227767363)) (node (lf 8412526040113757855906) (lf 1044953874766020744) (lf 2023639) (lf 8412526040113757855906))) (node (node (lf 10000343173) (lf 35737416622121) (lf 1108007568621101266) (lf 3244363)) (node (lf 14161240211) (lf 106115288703145) (lf 1859683) (lf 14362001443)) (node (lf 53328528744465) (lf 565315) (lf 15906676941) (lf 117661971955796)) (node (lf 26940786663433) (lf 1679437) (lf 8188182622) (lf 26940786663433))) (node (node (lf 13355786375) (lf 106114751733905) (lf 136903762026649) (lf 3342701)) (node (lf 117110136283283) (lf 1548349) (lf 1062977070777794724) (lf 13087604776)) (node (lf 15101075617) (lf 14295801989) (lf 17248936113) (lf 126458870415456)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 3227907) (lf 6789194545579406164104))) (node (node (lf 11342520455) (lf 33538661834773) (lf 1843413) (lf 123154966773776)) (node (lf 13745439023113) (lf 16980123837) (lf 9076870068535266164902) (lf 125356405981236)) (node (lf 55528894308389) (lf 118211393151111) (lf 2056439) (lf 2064491)) (node (lf 1053944579064430754) (lf 14027432081) (lf 3227941) (lf 1053944579064430754)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 46734747664404) (lf 3277117)) (node (lf 7674566190327676371080) (lf 135252682408102) (lf 15101321431) (lf 136349643374616)) (node (lf 1269901) (lf 35738289045536) (lf 1925227) (lf 15033983072)) (node (lf 56627600613383) (lf 745551) (lf 1121531562716496056) (lf 56627600613383))) (node (node (lf 11074183301) (lf 35737416572945) (lf 123709622509781) (lf 3178833)) (node (lf 46730922074131) (lf 9150449853405299277976) (lf 1876069) (lf 15301640227)) (node (lf 1319057) (lf 1614019) (lf 15906480301) (lf 14227955796)) (node (lf 26391030841352) (lf 1712333) (lf 17249050873) (lf 26391030841352))) (node (node (lf 1122313) (lf 7084346957107568115856) (lf 8255168603) (lf 3342703)) (node (lf 99516071190661) (lf 1423171021246464044) (lf 56631493189671) (lf 125355600674856)) (node (lf 1335331) (lf 1630279) (lf 1153052362330144944) (lf 16913268832)) (node (lf 8560118009301034123400) (lf 14966972559) (lf 3318163) (lf 8560118009301034123400))) (node (node (lf 10268778629) (lf 29140413874196) (lf 16980287693) (lf 15771762704)) (node (lf 13745371906056) (lf 16980091053) (lf 128108608659625) (lf 16912908340)) (node (lf 88253503491431971867082756) (lf 15637995717) (lf 2056419) (lf 88253503491431971867082756)) (node (lf 7315267629) (lf 15101206673) (lf 3211559) (lf 7315267629)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 1761367) (lf 3195205)) (node (lf 7674638256168252833928) (lf 12416622745) (lf 1008928926708973774) (lf 12080021539)) (node (lf 14966841487) (lf 141300197744825) (lf 1007723) (lf 876611)) (node (lf 11342766215) (lf 1679555) (lf 1007675) (lf 11342766215))) (node (node (lf 1105927) (lf 106114751783057) (lf 123709622509721) (lf 3293521)) (node (lf 46732801155093) (lf 4228341811) (lf 55531914428452) (lf 1335403)) (node (lf 12953329817) (lf 1613893) (lf 7449927759) (lf 123159664394326)) (node (lf 101716705222823) (lf 5436465223) (lf 141304224555201) (lf 101716705222823))) (node (node (lf 22541666164741) (lf 11289668610479358230546) (lf 14967070875) (lf 83572547584016)) (node (lf 14295670933) (lf 12685107381) (lf 56631426072614) (lf 136350717116456)) (node (lf 811043) (lf 12027736546106338197510) (lf 1153051262549885104) (lf 136354743648356)) (node (lf 385059) (lf 53331750395921) (lf 3211529) (lf 385059))) (node (node (lf 11342651529) (lf 103915996881045) (lf 1826911) (lf 10939990040)) (node (lf 119309428007049) (lf 12953575611) (lf 16712016103) (lf 117660629778496)) (node (lf 125905692598437) (lf 14564335813) (lf 1859763) (lf 125905692598437)) (node (lf 11879686309) (lf 5704933395) (lf 3195179) (lf 11879686309)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 47834259308566) (lf 3293511)) (node (lf 3422740499) (lf 16711688377) (lf 6510329888) (lf 1597475)) (node (lf 122058542678158) (lf 9445602264933595545760) (lf 2056427) (lf 16643981379)) (node (lf 15503515783) (lf 1925327) (lf 1153060609606910140) (lf 15503515783))) (node (node (lf 2617434119) (lf 11879686313) (lf 15101272277) (lf 3342691)) (node (lf 99516071190675) (lf 16845889723) (lf 1062977070778040516) (lf 2064547)) (node (lf 10805780625) (lf 11953940561512599404548) (lf 16040911023) (lf 15772336214)) (node (lf 97318121808009) (lf 7449862223) (lf 1157563659344150720) (lf 97318121808009))) (node (node (lf 84122371432583) (lf 1532083) (lf 16980336853) (lf 105562780467216)) (node (lf 1252013892092182534) (lf 12953559221) (lf 131407143297191) (lf 13087703092)) (node (lf 1859747) (lf 15503909063) (lf 811091) (lf 136354877866086)) (node (lf 1433773) (lf 14027448465) (lf 3211543) (lf 1433773))) (node (node (lf 13758505101) (lf 846776247694688404) (lf 6510338135) (lf 13087473688)) (node (lf 972878684850651272) (lf 12953575599) (lf 15638241449) (lf 12885778496)) (node (lf 99517413499013) (lf 15638143113) (lf 16712130775) (lf 99517413499013)) (node (lf 11611185293) (lf 14295916691) (lf 3178801) (lf 11611185293))))) (node (node (node (node (lf 286727) (lf 4228259887) (lf 1744981) (lf 3309875)) (node (lf 97316511015049) (lf 1107989974287270054) (lf 123710025195735) (lf 126454038577176)) (node (lf 1794203) (lf 35738356162593) (lf 16712016041) (lf 14228676692)) (node (lf 8412490009117514285188) (lf 1044953874766004360) (lf 2039929) (lf 8412490009117514285188))) (node (node (lf 11074084997) (lf 35737416622097) (lf 1108004270019068102) (lf 3260747)) (node (lf 945853788618653843) (lf 106115288703129) (lf 6913040483) (lf 14362632278)) (node (lf 53330676293657) (lf 581699) (lf 15906676909) (lf 123159530176596)) (node (lf 26940786647049) (lf 5436448837) (lf 8188182590) (lf 26940786647049))) (node (node (lf 11208351879) (lf 12953460905) (lf 16711950553) (lf 3211631)) (node (lf 10268876933) (lf 35738222026805) (lf 1892455) (lf 116559507521576)) (node (lf 123705863905425) (lf 15369543813) (lf 17248886961) (lf 15033262176)) (node (lf 8560118009301034123428) (lf 16040714439) (lf 3252619) (lf 8560118009301034123428))) (node (node (lf 84122371432581) (lf 33538661720085) (lf 16980385997) (lf 125353990062096)) (node (lf 18143619768329) (lf 12685058221) (lf 15638257893) (lf 126455917625396)) (node (lf 55528088969221) (lf 127008023044231) (lf 2023651) (lf 2064619)) (node (lf 1417261) (lf 1843409) (lf 3260709) (lf 1417261)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 5704810516) (lf 3326269)) (node (lf 7674638247921714299016) (lf 135252682358950) (lf 15101321423) (lf 16912678936)) (node (lf 1548443) (lf 35738154827808) (lf 893035) (lf 15301640259)) (node (lf 10846892702916925472774) (lf 876623) (lf 1153058409375531192) (lf 10846892702916925472774))) (node (node (lf 13221666949) (lf 11215908654132681342992) (lf 14564384981) (lf 3211601)) (node (lf 46732801122323) (lf 1531963) (lf 59930162274341) (lf 15302156388)) (node (lf 1581217) (lf 1630403) (lf 139104127590573) (lf 15772319828)) (node (lf 26391030824968) (lf 1679557) (lf 141304224751841) (lf 26391030824968))) (node (node (lf 13745036271623) (lf 1466419) (lf 549490837693284378) (lf 3252619)) (node (lf 117110136316053) (lf 106115557187765) (lf 61029808136231) (lf 126455112319016)) (node (lf 303139) (lf 56630687948871) (lf 1071986469257216176) (lf 126459138850916)) (node (lf 385069) (lf 8781650092566125265038) (lf 3326211) (lf 385069))) (node (node (lf 11342520453) (lf 32988905898004) (lf 1745101) (lf 136349106503696)) (node (lf 17593863946248) (lf 1564735) (lf 16712016103) (lf 12885450816)) (node (lf 88255274378863047984037892) (lf 14564335815) (lf 2056403) (lf 88255274378863047984037892)) (node (lf 4094009381) (lf 1728595) (lf 3227943) (lf 4094009381)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 52232641372183) (lf 3227973)) (node (lf 1204243) (lf 16711622837) (lf 1843297) (lf 12080930868)) (node (lf 104464343318670) (lf 141300197744801) (lf 1941739) (lf 1925187)) (node (lf 15503532199) (lf 1925325) (lf 16980599003) (lf 15503532199))) (node (node (lf 1543577607) (lf 12953460911) (lf 16711885015) (lf 3342673)) (node (lf 46732801122309) (lf 3959840795) (lf 486444291670442020) (lf 1925283)) (node (lf 15100813465) (lf 55531042086981) (lf 7449927727) (lf 125358687682646)) (node (lf 97318121824393) (lf 6376005711) (lf 17249018081) (lf 97318121824393))) (node (node (lf 22541666230281) (lf 1482931) (lf 14698569883) (lf 9663963152)) (node (lf 117110136283269) (lf 139100906021045) (lf 60480052314150) (lf 16912810024)) (node (lf 1351843) (lf 14430101703) (lf 1007715) (lf 16913301604)) (node (lf 876591) (lf 1513254010252525584) (lf 3293449) (lf 876591))) (node (node (lf 9731940485) (lf 846777897163571364) (lf 53332690034775) (lf 92369177608216)) (node (lf 828750302635262088) (lf 12953575611) (lf 15638257833) (lf 123158187999296)) (node (lf 99517145063557) (lf 14027366537) (lf 1728691) (lf 99517145063557)) (node (lf 12685025453) (lf 5839151123) (lf 3244331) (lf 12685025453)))) (node (node (node (lf 2483200005) (lf 16040452239) (lf 51682885550102) (lf 3342663)) (node (lf 5570224147) (lf 12416524441) (lf 53332622835744) (lf 1597603)) (node (lf 122058542629006) (lf 9445602264933595480224) (lf 1941613) (lf 16644595832)) (node (lf 8486285992611741450374) (lf 1794243) (lf 8255299679) (lf 8486285992611741450374))) (node (node (lf 4764917767) (lf 106114751766673) (lf 123709622493337) (lf 3178861)) (node (lf 117108257235091) (lf 12550824091) (lf 1062977070778040484) (lf 98967321215016)) (node (lf 12953329817) (lf 15369609413) (lf 1076488969238724782) (lf 136353804124246)) (node (lf 128104984289445) (lf 14966989007) (lf 3162371) (lf 128104984289445))) (node (node (lf 9731907719) (lf 1466515) (lf 1794261) (lf 13087408144)) (node (lf 1252047976952643590) (lf 139101174472885) (lf 9076870068535266394310) (lf 116560312827956)) (node (lf 1351717) (lf 14430036103) (lf 811059) (lf 16913317990)) (node (lf 1925293) (lf 14027448465) (lf 3277079) (lf 1925293))) (node (node (lf 9731956871) (lf 846777897163456660) (lf 6510338127) (lf 116558433779736)) (node (lf 972878685320454280) (lf 1564859) (lf 16712016101) (lf 15772155968)) (node (lf 125906229502117) (lf 1044953874766020804) (lf 2040055) (lf 125906229502117)) (node (lf 15906218149) (lf 14698602707) (lf 3211569) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dae1a7847b0831 0xa16142856b0519 0x3440be82e704fd 0x1db612b8288851b) (w 0x16a23b7c3f10835 0x2d413547718ab2 0xb7415382788ee7 0x15ac2ba84e08eeb)) (q (w 0x123c24483a28eef 0x1dee1f8840a8ef3 0x108e21185690851 0x104a214c48b06ae) (w 0x1dfe06b877d868a 0x1ca22f8c64b0be1 0x3fa3c0c7330a46 0xa9c3604783826e))) (q (q (w 0xbf40f247858552 0x129c26842f785ee 0x112c221873085fb 0x1a34220867e8f0f) (w 0x148c25e47878f0e 0x1e2e22186f28f13 0x10923c6c35d084d 0xa9433d478f891a)) (q (w 0x7923c8c7850cee 0x55c0b981790ea6 0x1e561af84228f27 0x3723cbc5990585) (w 0x14142c740dd8bba 0x17762b582788b1f 0x3da3ccc0c901ed 0x7923cdc0c90256)))) (q (q (q (w 0x4fc07b479d8476 0x17362e685e08f3f 0x1e1436c82ab0d7d 0x17e431d86288bc3) (w 0xa2a3c2c1db0722 0x96c13c47a1832a 0x142c2c647a3818a 0x1e9e1af80168f4b)) (q (w 0x17ea3d4c2ef0511 0xa122fdc1db0ba2 0x1eb617d87ab832a 0xe8a3d7c25f0511) (w 0x1afa3d8c45f08de 0x7923d9c295053e 0x1c7c00b47b583ea 0xa7c36846b98d72))) (q (q (w 0x10e4225873e8e3f 0x1ee61af84268f6f 0x9e23ddc58309c9 0x1e9a3dec25705d6) (w 0x123421147a7865e 0x1f062c985a88f7f 0x1f0e2b485770515 0xe8a3e2c55b0b51)) (q (w 0x158420647c788c2 0x17e62fc81da8f93 0x4023e5c3c70a7d 0xa2a3e6c13f0192) (w 0x5640ad87cf8b0a 0x1f4e03880f88fa3 0x1f561e8804d070d 0x12523ebc0c70201))))) (q (q (q (q (w 0x45c1e2845588aa 0xd0c26043c5823a 0x1f6e2cd85788fb3 0x9aa3eec47d0831) (w 0xd643d847df8ac2 0x1f8634587b1865e 0x4723f1c15f0351 0x193c2e247e5825a)) (q (w 0x1fa600485f70fcf 0x6a23f5c2e903c9 0xb5c3f547ed82ca 0x243f386248fd7) (w 0x193c31247e78722 0x1fc612b827a8fdf 0xb6616c82ed03c9 0x12d23e3c4730f8d))) (q (q (w 0x17442e747f382ca 0x174612d80a68b9f 0x1fd6204855d0961 0x9e417f81fb03c9) (w 0x1fde12b876d04f6 0x12f23fcc25d0af1 0x1f723fdc409066a 0xd7434087fd87e2)) (q (w 0x1f861a687e10cfe 0x7923ffc0c10f79 0x3443de480184ba 0x165e2cb85789007) (w 0x20161f8834d0fb9 0x152a403c15f04d9 0x152c298855303f2 0xc8417082f69013)))) (q (q (q (w 0x2036097880b8646 0x17162e385c50011 0x9b42e3c5610815 0x20460c481aa901f) (w 0x3ba409c1050235 0xffc3ed481580ae 0x66c4008288902f 0x2a4207480182b2)) (q (w 0x206e12b82769033 0x76a40ec2ef0b4d 0x5fc40d47e98fd2 0x208605a880e903f) (w 0xe422fbc5f703b5 0xb3c0f246258c4a 0xb9c16a81e4859f 0x7ee0fd827885ab))) (q (q (w 0x80a411c0b504d9 0xa5c3b6420380f6 0x209e29784be904b 0x16fe2e085bf0011) (w 0x1d022e0c2fb0631 0x208a402c35d100a 0x1022414c14f02a6 0x41c1d1482b866a)) (q (w 0x20be2d68804905b 0x1cf4418c47d0939 0xd6419787c71067 0x1f84093835d100a) (w 0x20de14e86f4906b 0xcbc14e86ff0f8d 0x20d42bd84db0b16 0x2016402882f06b2)))))) (q (q (q (q (q (w 0xd64220872f0f8d 0x136c2bd8589065e 0x11042c447c7900a 0x1f1e2d687c6905f) (w 0x163241ac6510bc5 0xb7413c48398882 0x3c241ec0a91077 0x2014399483f8162)) (q (w 0x5940d547c78f8e 0x1ec63d887c6900b 0x20e2420c07b0121 0x1f1c26d857b053a) (w 0x210e12180908f8f 0x1f1e3e386ff0f61 0x30c422c103014d 0x1ec2423c3fd04be))) (q (q (w 0x1f843e381271066 0x48424f47b186ba 0x112e225858c8f8f 0x45a222c4450b19) (w 0xa8c22547e18206 0x136e3d884db0af6 0x11123d8c3f90849 0xa8c2c644458546)) (q (w 0xb0415f85789067 0xb0610c8084857f 0xc3a080c0750201 0xb6c1674849845a) (w 0xb4417081e4859f 0xb6e14b858a85a3 0x47408d83c91059 0x12ca170c32f0ef2)))) (q (q (q (w 0x9da3bcc26d0abe 0x7e42ce857103ea 0x5c441a85f283f3 0x121c210482d83b6) (w 0x1004213483587fe 0x1d9c167484b8b0a 0x129c269484d85be 0x18563298614909f)) (q (w 0x12ac27048518c5e 0x215627a858c90a7 0xc74191824105ed 0x216624684a290af) (w 0xa2a3ebc06d0fad 0x8fc17b485b8312 0x88242ec31d0646 0x66c14342218102))) (q (q (w 0x218617a81e490bf 0x1ec2431c1050585 0x148c2ce442d885a 0x219e2ce876690cb) (w 0x223dac2130f69 0x160427145cf8b9e 0xb3a434c4ab09ce 0x674145486b846e)) (q (w 0xc8417c82ce90db 0x20408e486f8646 0x21ce03f809290e3 0xa2a43ac18104f5) (w 0x21de12b876d042e 0x9ea43cc5830ed9 0xbbc14241fb83f6 0x135243ec18910f7))))) (q (q (q (q (w 0x21dc3fb487f894e 0x220604183ce8fef 0x220e292833f0979 0xb8e17182d303c9) (w 0xa12442c4ab09bd 0x111c2c7488785f6 0xe443f786168b1f 0x21ac42b47ef867a)) (q (w 0x7f40c3486b90de 0x11c160486f8056 0x21be0ab886e8583 0xda229fc5190a7d) (w 0xcc42024369865e 0xd2e196834a880b 0x67a214c4330851 0x145c298419f82b2))) (q (q (w 0x61e0ab81868a63 0x6120c1c1570305 0x14643e5418582ae 0x20962bf88248f97) (w 0x1ed216dc57f05b5 0x16dc2c747b582ae 0x1dd606487748b1f 0x63a290c50f0a41)) (q (w 0x5440c8418f82a2 0x9560a982548323 0xd4a19ec3250679 0xc9c1aa4353864e) (w 0x5b60a7816c86ab 0x14e219dc3250675 0x144c25445398a22 0x5be0a7816e8953)))) (q (q (q (w 0x1f320b8c14f02e1 0xba40fc47cd854e 0x20062c1880083f3 0x22098c13105c1) (w 0x170c00442e18b96 0x262e480088b87 0x76a2e4c5f303b5 0x181412a41db8bea)) (q (w 0x17ce30182548b97 0xe4212ac60704a9 0x188c1c845f58c42 0x181631383908c07) (w 0xe42303c6290721 0x18f425443918c56 0x172632885c88953 0x182a2fac6510be9))) (q (q (w 0x194c320460b8ca6 0x170e32985c28c43 0x17ca0edc65303b5 0x194c30145f38ca6) (w 0x176e32785da8c07 0x17ba2f2c64f0bc9 0x193c30b45ef8c9e 0x186e327861a8c2f)) (q (w 0x18ca2f3c64b0bcd 0x192c00446238c96 0x181632586048013 0x18722ebc63b0bad) (w 0x18ec31a461d8c76 0xb8631d82e08c4f 0x17aa303c63b0c0d 0x184430745eb8c22))))))) (q (q (q (q (q (q (w 0x180630886008c1f 0x5a308c71b002d 0xcc400b43998732 0xcb619680168663) (w 0x5a314c69d002d 0xcbc00b462b8e32 0xcce1998016865f 0x5a1cac395002d)) (q (w 0x1b1400b439f873e 0x18d638880168c67 0x5a31dc707002d 0x1c8c00b463d8de2) (w 0x192e38580168c83 0x5a327c67d002d 0x1b7400b46518e1a 0x5e32f80168ca7))) (q (q (w 0xe8a00ac0150745 0x341d1465f8d3e 0x4600883a2801b 0x18421d1c6b70cbd) (w 0x53431446118d6e 0x18ae35a862a8c53 0x1eb2199c15d0665 0x554254465f8532)) (q (w 0x18ce34986328953 0x18ea31ac6af0c69 0x1a6c31e463b8d46 0x190635e86408c7b) (w 0x193a325c6a70c95 0x1aac328464f8cea 0x194e34b86528ca3 0xa1200bc659002d)))) (q (q (q (w 0x5943bc46599002 0x7ec01381868cfb 0x5435c469d84f6 0x1a7e3b1800d0022) (w 0x13ec1f38347070d 0x1b762c184e28d8b 0xeac3c246f1832e 0x12cc25a850f03da)) (q (w 0x1c2e0bb827a8e0f 0xc82386c19709c1 0xb8c11a871185f2 0x14cc2d3471990ba) (w 0x1c8e21784128e37 0x1f9a3b1c02d04ed 0x9aa3bcc3f507e6 0x6343f447ad8f92))) (q (q (w 0x6240d447e98316 0x8fc11a81e49003 0x8fe23c87c0846b 0xb323e0c0c10c75) (w 0x6a242ec5c90c12 0x29a444c151029e 0x40c445c25b0802 0x242ef488d8182)) (q (w 0xa4418c488f81be 0xa4417d82889123 0x1702449c58504ae 0x11e424e48958242) (w 0x216e42d81a8912f 0x9f244cc2911035 0x2276054889b82be 0x59c19d489f84ae))))) (q (q (q (q (w 0x216a450c4b10966 0x95c148881b02be 0x4b432e485b8b0a 0x22960f9885c9147) (w 0x229e24984910d3d 0x3400880150c79 0x1dc03480949153 0x21ce02f88729157)) (q (w 0x1a400683dd0129 0xa4414448ad80ee 0x224617d8890915f 0x2252458c8930df1) (w 0x12cc35648958522 0x1092459c14f02aa 0x108a45ac3f9085e 0x8242d348b78926))) (q (q (w 0xc9420448b9840e 0x21cc31e48bb8652 0x19741f588ab111a 0x48411188bd9126) (w 0x1c6a45fc125024e 0xf42df471b8b22 0x12bc07781ab02a2 0x102402b80b3015a)) (q (w 0x189c1f983d70816 0x148431f86430bea 0x128424e83a9076e 0x1902257c50f1176) (w 0x22341f588ab10e6 0x7b445f84ae9183 0xe8c1ab8880895f 0x145c294852b05ee)))) (q (q (q (w 0x14a61f585b30aa2 0x49409381211179 0x74c0eb822e917b 0x22fc44b85f4917f) (w 0xf5c31686370c02 0x14442d346018606 0xa443de48bf8a2a 0x15c07880a91187)) (q (w 0x18061db83370c02 0x69c13e80a901e1 0x144c383825702be 0x18bc30181d903ae) (w 0x6ac12b889a8e0f 0x2b41c885cf007a 0x3c407786fd0152 0x1c1c1eb8057045a))) (q (q (w 0x226e12b827c8e0f 0x144077803d0355 0x15c06f80ee918b 0x173c2ef863707ae) (w 0x226c0af88c50012 0xfcc20580a9015a 0x22ec17586010e0e 0x1fd419c83371166)) (q (w 0x128424e83b7095e 0x19c2300c223117a 0x18de09081251182 0xf5c31788970c05) (w 0xedc4498703045a 0x1d9431b84a1093a 0x12bc3fa83370c02 0x17fa257c8bb0446)))))) (q (q (q (q (q (w 0xea411785210c42 0x18fc29045ff83da 0x7b41d486018bea 0x143c30047078a1e) (w 0xbbc38d85288c03 0x11c418f859d0cc2 0x48416f84610b66 0x1a8c17b4529824a)) (q (w 0x16cc2958471063e 0x484294851705be 0x1c6e23886f28a53 0x45442048c1824e) (w 0x1984351872f05ee 0xb7c2d98471063e 0x14a423a849907a2 0x18dc09281211182))) (q (q (w 0x8bc2e485fc8a53 0x12bc1118528845f 0xf5c2fa862c8a53 0x180c19588a08bfb) (w 0x18b61eb862f0c2a 0x18620f6c1ed0a41 0xc94010833b0b9e 0x18b428988a08c33)) (q (w 0x18bc30a862103da 0xc04110461587ae 0x79429e819b0443 0x1984351872f0e56) (w 0xba416b8585116a 0x69c07880a91136 0x12c425c84a702be 0x88c30a83a70752)))) (q (q (q (w 0x18b62c288b485af 0xb5c11686378de6 0x224c1db847508f2 0x14a424e84a1095e) (w 0x228628984b285af 0xb5c39984750c59 0xb5e2578529093a 0x6aa257c2b30ac5)) (q (w 0xf5a294c151029e 0xfc26a485190a2 0x824102884e9183 0x15405980f0918f) (w 0x232e25384b29193 0x102c20783370ef1 0xef426848cd9176 0x61a467c3bb077b))) (q (q (w 0xf446048d1805a 0x234e1d3833a9183 0x206a46ac4a70961 0xf5a46bc29105be) (w 0xa3a1c4c38d0712 0xbac44d438d8b0a 0xbda46dc70311b3 0x17ec32248dd8a56)) (q (w 0x169246fc50f03da 0x16a2470c5150a22 0x9fa471c2f10b2a 0x239e14888e585ba) (w 0xe0a474c4a71181 0x143c45048eb87d6 0x22be12b88ae9143 0x3c2476c0310659))))) (q (q (q (q (w 0x227602888c5113a 0x102a316c62d0e51 0x2272462c0ad013e 0x23143ab888f05d6) (w 0x49c464870f0d5a 0xc41a5489d84ae 0x1d3c278835d0706 0x102413e855d09aa)) (q (w 0x1d5c1d283a705d6 0x18c430f83d706a6 0x2a405685c50b9e 0x3ac0268051034a) (w 0x1ab412b889d01de 0xedc1e8822d0e1e 0x18b409388c9080e 0x49c24e84a108ea))) (q (q (w 0x540088634834b 0xe9c204462d801a 0xb5c0d288b08e1f 0x59c02a81ae834b) (w 0xfe4217878c85af 0x2a40af88e48e9f 0x22c62c288ae913b 0x2132472c15f035d)) (q (w 0x6ba426c2df0d7a 0x239a44fc0f1113e 0x239607880a911ca 0x23b2477c2ef0b51) (w 0x1bfc45448ed82ae 0x2b42e286309153 0x14402b88cd07ae 0xea43fa46319176)))) (q (q (q (w 0x182c16647f5874e 0x74c37e862f061e 0x15c31883d703b2 0xc3c17587028c17) (w 0x98c305889f058a 0x12741db87f51192 0x694305c8890942 0x216e16f885a91e3)) (q (w 0xedc46486310eca 0x18c6250849d0fea 0x239e0af80a911cd 0x694444863111c9) (w 0x234c1d388508c63 0x12e410588a490a3 0xac444481a91142 0xe2c179885c914b))) (q (q (w 0xb34306862307ae 0xedc44488a502c6 0x227c02b88510562 0x98c187830d058a) (w 0x128424e83b705ae 0x127423a8637059b 0x16542d342d7834a 0xb5e44982d68717)) (q (w 0x18c416b460d91e2 0xbfc08e42d78c1a 0x22a40f284930106 0x11cc23082430472) (w 0x1a6c0908703117a 0x494093865d0dfe 0xf7c04842d785ae 0xd8c1e7460d8106)))))))) (q (q (q (q (q (q (q (w 0x124c04183df0a76 0xb5e44982d6879f 0xcba311c189051d 0x7bc4164631802a) (w 0xa3c02a81890352 0xbcc2c28257113e 0xb1418682ef0562 0x98c37c8127061e)) (q (w 0xb5c3568751034a 0x20b642d87568c6f 0xfac45588730c69 0xb5c416863690a3) (w 0x166443141a5834a 0x18de096885085af 0x20b618f88dd0aa9 0x214611282290bf1))) (q (q (w 0x216e29e819b09c1 0x160c278889b0fd6 0x129c07887390152 0x12c40af81a7094a) (w 0x1c1c30a83a70972 0x11e43a082cd045a 0x101c24e84a1076e 0x1bd438486a70e7a)) (q (w 0x17f2166c1a50e6e 0x12843fa822d076e 0x1c9444b860b093a 0x1bd439d8709059a) (w 0x1d02166c1a50e6e 0x4432544b988e2 0x182e39e8015001a 0x185614882f90635)))) (q (q (q (w 0x1c1e14882fb0635 0x235c38381f911a1 0x16cc16f82911186 0x6940d082cd0e82) (w 0x92c16e889483f3 0x49c37a81250cc6 0x1ee20d2c1a503f2 0x4e441641f98b0a)) (q (w 0xb362d9824b07d6 0x1c1e278835d0709 0x1ee61ed83e10d3d 0x20c1ef812d0119) (w 0x20b62cc859c8fd7 0x181a1dbc3b70939 0x1892303c47f08f2 0x139244ac47f08f2))) (q (q (w 0x102244fc53b06b2 0x124c45443f387e6 0x6240d648a58922 0xf561ea84a09153) (w 0x906120823703c9 0x9da408c8110515 0x138a45ec15b02ae 0x22f2468c42b0ae6)) (q (w 0xd7c31848bd85ba 0xfe43bf463186ae 0xf8c1a083868eff 0xd5c249842091a7) (w 0xfac034838491bb 0x23c6175827c91cb 0xe12469c06911a5 0xdfa479c05f07d6))))) (q (q (q (q (w 0xdfa014c3850052 0x31420948f58696 0x1d8e3b1827891ef 0x23e611c80810121) (w 0xc3242fc30110bd 0x233c24f48c7918e 0x23ee0208352919f 0x13421dbc3b70941)) (q (w 0xed646783b9076a 0x103a1dcc22b061d 0x134a467c3390166 0x32413c48fd8a66) (w 0x24061ae884a91ff 0xb4c17182410e21 0x160c436490390ae 0x1e3e21a878e90db))) (q (q (w 0x12410d84dd033d 0x13762d989028093 0xcc23e1c7c3084d 0x96c319490380c6) (w 0x16fc309833c920b 0x149c0bf84be867b 0x15ec277858a8c27 0x137c26d84e0920f)) (q (w 0x242625584be89b7 0x242e063806701ed 0x102a486c1890509 0x7c4300490f816a) (w 0xd741bf4911896a 0x10dc2c64913886e 0x215248bc4ff122b 0xf9c2aa4855886e)))) (q (q (q (w 0x52e0a587189233 0x21d2173c2e7103d 0xf9c251471981a2 0x218243ac433103f) (w 0x21d230ac31b0c2a 0x12ac2bc4861891a 0x87e10f811c90eb 0x1f7248dc35909bd)) (q (w 0x107248ec329064e 0x47248fc329064e 0x3e21e1c4a30786 0xd0c209492180da) (w 0x248e0ff81828827 0x1e32492c07501f9 0xa447a478d8b02 0x249e09987d291eb))) (q (q (w 0xc32494c57b0b11 0x13bc2c4492b845a 0x13a4494492d8af6 0x24be03180fe9253) (w 0x12fa1b2c3650845 0xd0c25e49318a46 0x1c8e1fc87229267 0x24d624684330f29)) (q (w 0x222a49bc2470aa9 0x148c416488b817a 0x1b1603686c4905b 0x139249cc3fd0825) (w 0x1a72272c58106ba 0x1f404a493b80ea 0x1f5425043e587ca 0xd0c1bf47d581e2)))))) (q (q (q (q (q (w 0x24f61ab83db09f6 0x137a49fc15f0989 0xbbc147494186c2 0x25161f083869287) (w 0x10924a3c3ff0849 0x12f21ffc3ff0922 0x248e2b984c11246 0x3ea05fc0bf1271)) (q (w 0x93c1c649398282 0x252e0cb828a9293 0x161402180450f85 0x11162bf8444808b) (w 0x1c823d8c5850f61 0x24ec07e494d88e2 0x253e0a080f69277 0x25364a688bb0e09))) (q (q (w 0x60a4a8c5ef0321 0x42405341fd83fa 0xa4c13c40a78806 0xa4c0bc87f08213) (w 0xa4412b883c92a7 0x3400a863a907b 0x1e724aac72f0022 0xfc420e479d8462)) (q (w 0x1d3e2c0874e92af 0x60a3fcc5830ff1 0x8340c749598062 0x1bc2106c4d109aa) (w 0xf74440495b8956 0x4400a864e9103 0xa124aec68b001a 0x3da4afc2c10536)))) (q (q (q (w 0x13b44ad496180e2 0x10dc3d2869092b7 0x12723d2c6a5034a 0xbec34c8963824e) (w 0x15fc3d2847d104a 0xb9c0f247a5852e 0x534412887705fe 0x1e9414b857f0d66)) (q (w 0x209606886288f4b 0x1aa22c7c2970b1d 0x1a622c7c58f0f4a 0x53416a47a585ba) (w 0xbec34c49658d66 0x15fc282844a92cf 0x112e2c78673052e 0x1dfa2c7c2570ee9))) (q (q (w 0x16cc30a477f885e 0xb7c46b8173037e 0xa4c35d86b3029a 0x148431085d4837f) (w 0x22cc25a83ab00b2 0x6ac11684fb0d5a 0x1c00281511112 0x160e88155029e)) (q (w 0x1a62003c5090d22 0x19cc12b80070eea 0x189c1da83d6800f 0x148427886430d62) (w 0x7440aa8127093e 0x53c0a881ab00ae 0x13742ff87c683a3 0x1aec0ea86b3029a))))) (q (q (q (q (w 0x74434c82910d32 0x12cc23e80570756 0x69444481ab096a 0x1a4400384fb0d5a) (w 0x5540a781510a12 0x13740a48672800f 0x53c0a881ab00ae 0x5342da814b0cae)) (q (w 0x6fc34881498d66 0x1c35486bb0522 0x1ac447e85508297 0x1ab425984f10a3e) (w 0x5540a7815109f6 0x88c116865707da 0x1aa435d85b11112 0x1e0a58699000e))) (q (q (w 0x1e00385090d21 0x52e05e80cd0c51 0xa2c0ca80c11049 0x9da0dfc29304ae) (w 0x746149825712ca 0x64c1428213038d 0x746149800703a2 0x64c0eac3010509)) (q (w 0x654050862887af 0x79417f82850586 0xb413a817307ae 0x5340df856503a2) (w 0xb614982570d66 0x95c13c83d712c9 0x20ea016c02d0526 0x88432b41bf84ae)))) (q (q (q (w 0x134c111822d0a66 0x5440df86991112 0x1ac4016869102aa 0x12ec43741bf8b06) (w 0xfac047854f0706 0x8b4026834d0cae 0x54444481ab09aa 0x1e943488155029e)) (q (w 0x864108802d000e 0x95c13d82790436 0x21dc0df85830d62 0x6fe0cd8852811f) (w 0x74612b858310bd 0xcd41a688eb0cad 0x103426a804d00ae 0x53c0a883f10356))) (q (q (w 0x314314421b82aa 0x19cc10d86a101ae 0x1a940ea81990296 0x74435888770b0a) (w 0x1a44003808f0152 0x147c259408f805a 0xfac0df854f0d5a 0x88c11686570a7a)) (q (w 0x160c0aa814f1112 0x148c35d40c58d62 0x147c46586ad01af 0x14cc32b83eb0a9e) (w 0x22242698223045a 0x1c0aa814f02a2 0xa4434c802d0d22 0xa4434c80c5011e))))))) (q (q (q (q (q (q (w 0xb43488007011e 0x10042cb8014811f 0x12fc25e88ed067e 0x8b44b340c58a46) (w 0x32407b813d0cae 0x6ac02688890eda 0xb4348814f02a2 0x148c356414b852a)) (q (w 0x147c22488cb0b7a 0xfac2a9854f070a 0x163c34c822d0cae 0x1354269834d0a66) (w 0x5540a585830d62 0x1344448223000e 0x53c0a8844b0356 0x258a0a5c02d0d22))) (q (q (w 0x1a6435481d188fa 0x1aea0eac14b0ce6 0xfac2aa81d50b62 0x195c4448223000e) (w 0x6ac0a5867300ae 0xb4348814f02a2 0x5260a486ba83ab 0x16a417781430631)) (q (w 0x15c32b88890446 0x5440d5814b0ce6 0xa440168691029e 0x53404786b3059e) (w 0x106c073849c8437 0x1aa423e821b0ab2 0x19cc0ea82910292 0x53c0a881ab0296)))) (q (q (q (w 0x22ca073c02d0d22 0x39c06bc51f01ae 0x79417a88ae81cf 0x67406285bc8293) (w 0x1c1c29d88690866 0x3162c2835d0956 0x14cc06284d30d61 0x5441f585550a9e)) (q (w 0x31611181550d66 0xb3c44c817f0291 0x95c359814d018a 0x161404780070896) (w 0xfa42198386811f 0x69425a86a9066a 0x1a9406b808f0d5a 0x19cc02b865701ce))) (q (q (w 0x22240d5804d0296 0x1c0aa814f02a2 0x3c2003c02d0d22 0x134294402d80ae) (w 0x3160bf8826811f 0xfac24f81290cad 0x18407b40d787a2 0x5260d5869081cf)) (q (w 0x52e2bf82a10b19 0x1a520a6c4470b11 0x4020aac0071052 0x11ac35d41018892) (w 0x86e03a80f683ab 0x3da13ac04d0355 0x23e10d8691011e 0x35c1a680050705))))) (q (q (q (q (w 0x1aa41f8847d0832 0xa6c34c882b04ea 0xfc4047814f02a2 0x1a440aa867303aa) (w 0x554339808f053e 0x53c0a9826c800b 0x2a4003c0070d2a 0x554339812b000a)) (q (w 0x23e23e8498800b 0x15fc150850b0b15 0x54e2bf883281af 0x1a820eac5930ac5) (w 0x1635d800508e2 0x218a0dfc583037d 0x14142c4427584ba 0xf061e0853e859f))) (q (q (w 0x5221ebc54d0aaa 0x3e407d804d053e 0x53c00380a902a2 0x1435284390256) (w 0x51c1f684a2800b 0x1a8423886ba800f 0x16002867302aa 0x2fa0a3c32b0951)) (q (w 0x10e448040bf8886 0x53e2bd84da8293 0x1b120a8c57b10a9 0x16143d041558892) (w 0x128e217893c8897 0x1f0a073c29f01cd 0xa4443544a98b0a 0x1b54039866e8967)))) (q (q (q (w 0x136e25387f28977 0x147e0c680510355 0x162a19ec0050679 0x1552294c57f0542) (w 0x1d4c316458d8486 0x106e06c841a8b1f 0x106406c834f0fcd 0x2e22cbc0050ede)) (q (w 0x175600285bf0bb2 0x5c2154c2a90435 0x7c429045d983d2 0x7c62ae84b50962) (w 0x440068015002d 0x95c08444b18cda 0xee609183b88213 0x17fe2c0835d1069))) (q (q (w 0x1dca30ac61f06a9 0x16b42c4462184a2 0x143f446278afa 0x16fe00285be8c53) (w 0x170a004c0050011 0x143bc45c3800a 0x173e00285ce8c5b 0xb822e2c0050b89)) (q (w 0x142fc42e1800a 0x17ee00285fa8bf3 0x17222fbc0050bed 0x140ed45c9800a) (w 0x195e00288cc83b7 0x1e12339c005111d 0x144284691800a 0x8be002822e8d2b)))))) (q (q (q (q (q (w 0x186234cc00510b9 0x1446f4619800a 0x1a86280814a800b 0x1ae206bc5ad01ad) (w 0x1382352c0bb018e 0x13b6255819709da 0x1aa639b81650d91 0x1664145819303c9)) (q (w 0x153a356c5650ae2 0x174a358c1ff03ea 0x174e02d85bf8b7e 0x1ace2fb85ef031d) (w 0x1aee28584370295 0x5400680110ca1 0x11844ae46c58e92 0x161421246d588e6))) (q (q (w 0x9b23bcc4010ee7 0xa5443b478582ca 0x15a414d82888f43 0x170c06e47a58aee) (w 0x1f0e149881a81bb 0x17523e3c4390fa5 0x11dc31245d58132 0x82429c47e788f6)) (q (w 0x1fce2c1894a8fd3 0x145c28c83e70a95 0x145c28e859c904b 0x13b62c184ec904f) (w 0x3ea414c24b0cd9 0x14644a0482b819e 0x32434548338a36 0x20ee2b58762906b)))) (q (q (q (w 0x3ea428c1650b1d 0x12fc42848538176 0xe741cb824f04da 0x214628d85170742) (w 0x20a2407c165101d 0x145c499482980ae 0x49425048558a36 0x1b143e6895d10bb)) (q (w 0xf44412837506ee 0x12f425f854b12b2 0x146c28b851903be 0xe841ce824b0962) (w 0x1d9a1bbc4fb072e 0xdde1bb84b18b66 0x3b23e6c4fb0979 0x10e42124825816a))) (q (q (w 0x21a60c4828690bf 0x245a1bbc3770ea5 0x20a40d7486b8afa 0x21be14886ea9053) (w 0x20a636982231051 0x20ea13bc2dd04ed 0x61c13b483b85ba 0x77c12b88af1076)) (q (w 0x9de1bb84ad05f6 0xbec111890d0351 0x1bac369837702ca 0x20a44ae427784ee) (w 0xe741cb81650536 0xddc13b86d30742 0x9de123827710de 0x18521bbc58309bd))))) (q (q (q (q (w 0x11c43b343978b9e 0x146428d870c8c2b 0x256425e470d8b06 0x145c0ef8829897e) (w 0x31c07b483b8a36 0x1ebe3d7861090df 0x222617d8583115d 0xdde28c851b06ed)) (q (w 0xfb42a585b10ecd 0x93428b851907db 0x223e13b81e103be 0x110c44cc1d10d15) (w 0xd3439e87fd0e5e 0x1bfc447874906ba 0x28419747fd84ee 0xd741bb48b3805e))) (q (q (w 0x22cc141811a919b 0x4cc1c3892701fe 0x258c37f48b380e2 0x1adc459868b04ee) (w 0x77c12683eb08fa 0x1cf424a81e104ee 0x160c2708833119a 0x146c1d0839d0a32)) (q (w 0xddc3fe888f0e92 0x31c05d832e86ef 0xdda3fec13d01f2 0x1e4c25f437789e2) (w 0x145c0f181e10ea6 0x11ac3b341e38a36 0xddc278870c8f27 0x1d4224878286ef)))) (q (q (q (w 0x1e0e124866c8e1b 0x1bfc3a488338252 0x1d24418888f84ee 0x22ce2c2873d0f26) (w 0x1d22466c29f0509 0x1a2c3b3846b03a2 0x1fea475c8cd11bf 0x145c30a872f07e2)) (q (w 0x10e407e48fd8a36 0x2a405a868b122f 0x6ec0de8335081e 0x185439784bf097a) (w 0x146c28b88fd0e7a 0x1d42a483868377 0x1cbc05a868b0872 0x145c3b3859d0c2a))) (q (q (w 0x6f619a851d058a 0x1d434581270fa9 0x23a431648fd870e 0x1a2c09380eb076a) (w 0x102c2a488fd0872 0xcd419c8337037a 0x1d6c25387170a1a 0x167430a872f06ee)) (q (w 0x145c3b3846b0e92 0x9dc37f851d058a 0x12d4133840e837b 0x1d6c3a984a7037a) (w 0x6f630a872f06ee 0x233434541bb8376 0x1092133c2ef024e 0x123414785770866))))))))) (q (q (q (q (q (q (q (q (w 0xc3c17782670e92 0x22cc11181bb0612 0x1bfa0ddc2770dfe 0x99e177827711d6) (w 0x1bfc11188330619 0x99c3c9874904ee 0xa2a0ddc1bb0e7a 0x1bac459829304ae)) (q (w 0xb242fd41bb8376 0x1c41c24267858e 0x152c2d687668a93 0x93428b851907d6) (w 0x6ec0f0827703be 0x212c479832c8a97 0x1d22459c37f11ca 0x93428b851907da))) (q (q (w 0x9dc0dd81e103be 0x21fc1fb862887db 0x233638b850d0fba 0x17c025c07f0095) (w 0x213c29b85f691cb 0x184404b86290b8a 0x23341a688e506a2 0x129c25a816302ce)) (q (w 0x143442a83450ea6 0x7840ef824d0e2e 0x1d6c369847d11c6 0x1bfc1f681bb06ee) (w 0x1022314c33504ee 0x18a4397885587e2 0x1c444c4629866a 0x77c12683eb0706)))) (q (q (q (w 0x1bfc1f681bb03c2 0x18a639e862904ee 0x1fc3b882ef0fc9 0x18a41a683690fba) (w 0xe7439e849508fa 0x7840ef824d0742 0x125c13b83770376 0x2a4428462987da)) (q (w 0xab441d81850f8e 0xe3414282570dd6 0x18420c2c6d303be 0x2ec06388b306be) (w 0x49c34587c70872 0x4b40c282ef061a 0x1bfc2a582230d6e 0x6ec12683eb07da))) (q (q (w 0x18a40f0827703be 0x6ee21c8548830b 0xc3202cc5bf00b1 0x2ec30843ed824e) (w 0x33449786108a93 0x17942fb454b817a 0x18a628281848b7f 0xb1428b851d10cd)) (q (w 0xc240c285470fcb 0x214613b86ff0446 0x219e13580a90f8d 0x95c37582ad0fca) (w 0x21ec096828f049e 0x9342a3885105de 0x18a40c281e103be 0x223a428c58504ee))))) (q (q (q (q (w 0x70c43d830d0f26 0x1bfc0c2822310a2 0xb1447f485184ee 0x9dc37f82230612) (w 0x1d8c27d8186911f 0x48c16287831036 0x223c345830d0612 0x88c0ef828505de)) (q (w 0x61e13b86ff030a 0x1bfc0c3829511bd 0x61e428873d04ee 0x19b412482ad0509) (w 0xc2418782ef0246 0x1bfc31482230fca 0x6142a3868b04ee 0x110c07c4629830e))) (q (q (w 0x125408e80870196 0x48442883a1073a 0x21c2318766810f 0x88c187830905de) (w 0x372043c2770dfe 0xfc0108783815e 0x1dbc20c84090816 0xfc4070800708ea)) (q (w 0x9342a387170892 0x77c13b81850386 0x223e428873d03c2 0x46c3b3810f0b39) (w 0x21c397888f092a 0x48414281c3049a 0x1f94184830f05de 0x14740ef85470c52)))) (q (q (q (w 0x145c1d0839d03c2 0x61c37588510446 0x21e13b86ff030a 0x9a40b284fb0ea5) (w 0x151c12b86eb0fca 0x21c12781850da6 0x67a043c1850a12 0x12fa087c043036e)) (q (w 0x146c28b81b90362 0xf442504185810e 0x6c63c98748830f 0x78c36987e3097d) (w 0x624111851b0a2e 0x20ea0dbc4ad010e 0x61627d81b7030a 0xc3a0dbc7170c01))) (q (q (w 0x1bfc0d882231066 0x1f9c24c41c384ee 0x2bc1c185c507a2 0x102c19a8339066e) (w 0x1cf41f883510812 0x1c5c28681c3037a 0x185439781e1021e 0x1d4c0d8887f069a)) (q (w 0x6241bb875b030a 0x1fb436981b9010e 0x1d4c04381890446 0x32415441b9830a) (w 0x1a2c14a8798837b 0x9dc37f8121024e 0x7841bb8087021e 0x70e2d1849c821f)))))) (q (q (q (q (q (w 0x6e4375810f061a 0x1bfc0d8884f0446 0x1d6c0c2875304ee 0x21e043818906ee) (w 0x1cf2087c1271069 0x127c23a847d0846 0xde41f5866d024a 0x15441e8854d06e2)) (q (w 0x1d2404385170a32 0x14642a883e7030b 0x6e634580870a2e 0x77e23f85350b49) (w 0x6e637f84b10371 0x129c47484170419 0x59c19c84b483c7 0x6341a8887e82cf))) (q (q (w 0x3ac04e85c4849b 0x225c05a88230c4a 0x27638b850d1192 0xeac04e86150e5d) (w 0x59426d88cb0a3e 0xed40e881a50dd6 0x13c43a9875b094e 0x145c28c854f09f6)) (q (w 0x6e409386d3010e 0x1a2c3b385b10e92 0x1d240dc8127030e 0x27634587670b62) (w 0x146404e83e70aa1 0x2740c280870a2e 0x61c2a7409d8d16 0x21c28b85190a12)))) (q (q (q (w 0x1d9c2d88749024e 0x614284854c830b 0x145c28c81b9013a 0xe2a04ec68b010e) (w 0xb74448418585e2 0x36406d85ce830f 0x9de2c2842c8373 0xce617982f10bf1)) (q (w 0x3ea1b8c2dd0631 0x31c04e43778892 0x2741be879a86f3 0x95c3ba809c86fb) (w 0xdf42a5893a8743 0x27412b829509f6 0x127c094866c86fb 0x10b60d883d107d6))) (q (q (w 0x10b42a7812b06f9 0x11f404385170a32 0x1bfa1bec09d0362 0x153a1bec37d0742) (w 0x8402c4495885a 0x9a413781af04a6 0x1c5c0948305060e 0x1660d8809d01c2)) (q (w 0x1c5c16488970c01 0x8a400243058362 0x1641da8305061e 0x93425388e305e6) (w 0x136c0b288cb0756 0x13c43ad84fb0ea6 0x21c23e842d0a9e 0x160d885170a32))))) (q (q (q (q (w 0x1dac13482c9036d 0x143b887c5047e 0x59426d88cb0756 0x13c427d875b0ea6) (w 0x145c28c842d0a9e 0x1bac0d8847d010e 0x272002c6d306fa 0x155c26940598256)) (q (w 0x14642848494836f 0x6c423e80870a2e 0x242c3d74005800a 0x257c023819f0b06) (w 0xa6c17d811d050a 0x27409a839d03c2 0x172430482ca860b 0x21c258832086fb))) (q (q (w 0x4d417d809d0536 0x1600286ff013a 0x134a09ac06b10dd 0x1842107c20b041e) (w 0x19b40218067111a 0x484094810f01ee 0x1d9a087c1b1013a 0x43c18543218f7a)) (q (w 0xa543b6828b05de 0x1cf42c2809d04ae 0x93c311410f800a 0x245a216c2690352) (w 0x9ac30880a900d6 0xa14127825f032a 0x20ea24ac29f0512 0x1bac0b2875309f6)))) (q (q (q (w 0x143637f86d3021e 0x143421683070939 0xbbc002873d0b0a 0x1bfc08786eb0362) (w 0x161404e84950da6 0x43c37580050e7a 0x219a216c6ff05de 0x1439e809d0f8a)) (q (w 0xc2c094866d0242 0x43c375842d0362 0xdb4213410f8dfe 0x1d4c26184bf0872) (w 0x145c134815f02ca 0x1439e809d0a36 0x22c414486eb049e 0x2742c287a50536))) (q (q (w 0x1b4c08780050e7a 0x21c090837086db 0x15421b8c09d054e 0xdc424f83d10962) (w 0x6c404385170a32 0x10b6177836c86e3 0xdc608782ef06e1 0x1ac13580a90f3d)) (q (w 0xa240ca824f0f5e 0x1cf41778585050a 0x27421682ab000a 0xdc61b886eb021e) (w 0x43a216c4391249 0x10e407d43a18742 0x209a258c09d092b 0x2a42588311062e))))))) (q (q (q (q (q (q (w 0xdb43b387c504d6 0x1439e809d0536 0xe843758371021e 0x65406387ae8623) (w 0x161404e82ab050a 0x1ac3cf431785f6 0x161414281950f5e 0xc5c17d809d0556)) (q (w 0x43c18880050e7a 0xa540648320821f 0x1f1c33642ab813a 0x6c404e81210252) (w 0xc5e1f7840a8623 0xc5c04e843903f1 0x2a41bc80bb0c22 0x127218bc72f013a))) (q (q (w 0x6c4002873d0622 0x1854002873d062e 0x93c40341b18dfe 0xa7c0ca844b038a) (w 0x71604e8061010e 0x21c14d812f0b81 0x6c408782c5013a 0x43e1e88380810f)) (q (w 0x184404280c7124d 0xe740f084390f2a 0x11d4002873d013a 0x46c08e8103010e) (w 0x21c23a82ef00b2 0xc44495866c80b3 0x184403680c70ffa 0x10e43bc87950846)))) (q (q (q (w 0x1439e809d0d6e 0x1522042c08708ea 0x21120d8c09d018e 0xc4620081e184be) (w 0x21218bc1291255 0x16637f86d300b2 0x21c02c84750609 0x2a40e281b080b3)) (q (w 0x1cf404e829f085a 0xaac3758059000a 0x16602081ac800b 0x1752042c3550076) (w 0xfc43b78419007e 0x7bc2fc4087929a 0x6bc170820b0562 0x36c186830f035a))) (q (q (w 0xc3a04ec0e301ca 0x6a4074817103de 0xd4420e41b1835a 0x255a0e2c1b90b9e) (w 0x6341a881ad006e 0xad41598308831b 0xcdc20442ab84aa 0xeec2268625060b)) (q (w 0xfc404e876f083a 0x158c28a80ad0166 0xfc417085c50556 0x129c0c680ad0166) (w 0xadc227418d929a 0x7642e58562856f 0x120447141d98a2a 0x144429a85f90722))))) (q (q (q (q (w 0x7b446581a3109e 0x8a40e282e10c8a 0x2cc45d824d044a 0x68e1f88305015a) (w 0x18942cb834f0779 0xfc400485c503b2 0xf2403f836883db 0x1dea190c3830126)) (q (w 0x1dec0d18263031a 0x10740288058831b 0x21202cc1b90b9e 0xfc43b7841d0776) (w 0x6440eb809c8347 0x36c0d685c30bda 0x16430f81a301ca 0x22ec05680b307e2))) (q (q (w 0xe3c47185f68347 0x6e61f8841906aa 0x120c1aac7e90715 0x7621b4c5f70672) (w 0x6e41b481d98a26 0xb84004861f0c9a 0x98c1f885cf0b8a 0x89411480ad0166)) (q (w 0x19241aa85f68373 0xda6182839086ab 0x14e432383050c05 0x22fc1b485fb0716) (w 0x3bc1dd83070902 0x36c028876f083a 0x89411483f10372 0x1a520d1c8bb0346)))) (q (q (q (w 0x68a0dcc09d11c6 0x12820c6c77b031a 0x12743f381a38fea 0x36c2e2800903b2) (w 0x1b5a1b6c12707e2 0x6341b8c6cb08d6 0xe3e2e7836886f3 0x107401d847b08ee)) (q (w 0x49c1b680ef0ede 0x63436186d106f2 0xfc43bd80b3015a 0xeec1cb418d84c6) (w 0x22a21b6c0ad0166 0x224417d82850446 0xde6381829105ba 0x7542ad82b704a9))) (q (q (w 0xde215bc3f104c6 0x7b21bcc703025e 0x59c18282e1056e 0x36413183f1094e) (w 0x1c0a15bc76f01b6 0x6421cec75f1112 0xe860d581af040a 0xe840af80a911b1)) (q (w 0x36405985c30bda 0x36c15b877b01ca 0x63415b839d0ede 0x2b424081ec856f) (w 0x9340b383050ef6 0xadc13183f1094e 0x93602081aa83db 0xe7606d8051083a)))))) (q (q (q (q (q (w 0x10742f680e50741 0xfc41ce836d0b86 0x236a1b6c0ad0166 0x1dec1b6815f0152) (w 0xef615b81ed031a 0xef43bd88e706d9 0x12d20f6c2b703da 0x1bbc148840d113a)) (q (w 0xfc40f683250656 0x20f43bd41ed831a 0x7b40c686c1056f 0x126c23586f6831b) (w 0xc9c204833d074e 0x6420f6c3f10832 0x17640b881ad039e 0x7b438141918742))) (q (q (w 0x36c17081b8839f 0x240ec81cf01b2 0x98c3bd80b301c6 0x1dbc06d80d9031a) (w 0x6e61f88419064e 0x221a0e7c2df1121 0x230c1bc41ed8522 0x1dec05480e5067b)) (q (w 0x6e63b781b90606 0xacc1c584cb0ac5 0x6ac17885950616 0x27604e85d90d2a) (w 0xdb637b846b0e05 0x240ec80e3013a 0x17b417085e90322 0x98c06d80e50b86)))) (q (q (q (w 0x6e40c683f108fa 0x2763bd80ad0166 0x2a404e83030679 0x27645d877b01ca) (w 0x1642e785d90739 0x5c41ce40598bd6 0x74c0ec85e70012 0x165426785a68013)) (q (w 0x176434a83070356 0x168418440e58bd2 0x13340b8856303de 0x3940d681af0556) (w 0xeec17083970bd2 0xc1c2f2835481cb 0x2140f482250bb2 0x3bc0728351073a))) (q (q (w 0x16430f841d0776 0x132425740598012 0xce42ca838b0616 0x158a042c2290d2a) (w 0x6c415585a1099a 0xe5c2f48085061a 0x16402880e905c2 0x247c004841d0776)) (q (w 0xdb41f880b3015a 0x6343bd809d0372 0x11f40dc400984c6 0x17640d640098012) (w 0x20f400440598356 0x1c3c25040098ef6 0xdc424e87e7010b 0xfc406d80e30b8a))))) (q (q (q (q (w 0x2b405986d10d86 0xdc204ec0090ef6 0x2141c840e58012 0x11dc077803b0b9e) (w 0x1b0c36080e5024e 0x1dec05680b30da2 0x1dbc1f8841d0776 0x2615b8009013a)) (q (w 0x2d4371846b0dd9 0x952004c0090ef6 0x38c24e408585c2 0x11f43b7877b013b) (w 0x5ac13740098012 0x13ec2aa40e58592 0xa543de416b8a46 0x25442fb418d8192))) (q (q (w 0x6c60ce84e28323 0x15942c888ef0511 0xbe40ac81e48373 0x14144828b05ea) (w 0xaae14a868e84ab 0xade4a680b70f05 0xfc420c803f0f05 0xdfa17cc0b70ede)) (q (w 0xc1e22483e709f6 0xbe64a682f90ef5 0xfc404380210811 0x16a2043c0090ef6) (w 0x21a19ec5950562 0x1312043c00905f2 0x9fa17cc52309f6 0x11ac3a342a7854e)))) (q (q (q (w 0xdb6224881e86ab 0x6aa126c03b0499 0x93420e803d006e 0xde605b87ee849b) (w 0xe2e0a085b106d9 0xdfc02680f51021 0x118436283db0706 0x93406e841d069a)) (q (w 0x12f40af85670aea 0x1d0c29184fb05f2 0x1a0a07ac94d0716 0xe9407a838b88d6) (w 0x25341bc833507e2 0xd5420480af016e 0x1204241840b08ea 0xfc4004808708fa))) (q (q (w 0xa04422864081eb 0x3ec098892300c6 0x1124183815501f2 0xcd41bc83a509f6) (w 0x1d5c3b280a904c6 0x1024002874d026e 0xfc420580f50d1e 0x120423e8009129a)) (q (w 0xe3a07ac0870906 0x228412680b7015e 0x120c07a81650ef6 0x21c4a683f10902) (w 0x16c42d986f681eb 0xae01581fc8263 0x5560ad8159050d 0x1d3437b88d70dc5)))))))) (q (q (q (q (q (q (q (w 0x93623e808683fb 0x11d41b685b10dc5 0xa063718679026e 0x12f2143c56d0979) (w 0x148c27d87f70ace 0x1a0c3a186ab052a 0x1419a80a908d6 0xd5609b8376860f)) (q (w 0xa06140830710a9 0x1a3c3a682ab06a9 0x2a414083078dda 0x1dec07a80870012) (w 0x12f2140c08708fa 0x7921aac4ab09ce 0x1417b41e5800a 0xdb6002865885ef))) (q (q (w 0x20321bbc0050fed 0x1416c4379800a 0xb5600282d485b3 0x2022168c00505a1) (w 0x14405438f800a 0xe760028856872f 0x1ed21d2c0050965 0x1417143bd800a)) (q (w 0x36002800c85c7 0x4211ac0050469 0x1400a4011800a 0xb3600282cc802b) (w 0x9021e4c0051159 0x1426e4241800a 0x113e0028630889b 0x1ab223bc0050f39)))) (q (q (q (w 0x6841264005800a 0x253404c80dc849b 0xe962dd83a481bb 0x194a23dc90d0355) (w 0x684140449b801a 0x59c25383a08503 0x2e40008019003e 0xc1a00cc5db0bde)) (q (w 0xfc420580a90716 0x68400480f5049a 0x2a40c68306803f 0x3d412683f10816) (w 0x2e600f81a10012 0x1b432980970031 0x4dc22480f900c6 0x189400f80b90dc6))) (q (q (w 0x2a419b84810906 0x21c1f8840b0812 0xa04004894d01ea 0x3da00cc24d0342) (w 0x7e14a82570d3a 0x190205cc46b0dc5 0x2a400f4167802a 0x1a2409b84ad0816)) (q (w 0x64374847d0e8e 0x2404380f50502 0x19da00cc3f10342 0xe42004c0190012) (w 0x22ec0568337038a 0xfc4467840b0812 0x21e09788a2803f 0x3d600a80110935))))) (q (q (q (q (w 0x9360ad815704f5 0xa0600680150c65 0xc8c18e82f508ed 0xb8c23b871085eb) (w 0x22169c2f505a6 0x59a17ac2950526 0x17e20b3c00d0022 0x402183c2c70592)) (q (w 0x129c25a41018282 0xc8e095821a8283 0x7921c5c04f01dd 0x1f0a119c233047a) (w 0xbfc0f243a182f2 0x51416944498602 0xbd414c86d8828b 0x43e026810e85a7))) (q (q (w 0x2a424e81210435 0x4ac0de421b8ef6 0x126e0c686be837b 0xade20c803f056d) (w 0x12be06080d10c9d 0x1fca140c0110501 0x18c48244b184ae 0x4fc07b877500da)) (q (w 0x1afc00c80090192 0x2436085e10032 0x11f404e44b38032 0xbdc2d9831a813b) (w 0x9fc12c817308ee 0x1e4434782df04f2 0x27433a86790cf6 0x1dbc25980190152)))) (q (q (q (w 0x2761f8840b08fa 0x17740b9825704a9 0x64c0f6425584fe 0x1e5a0f6c255109a) (w 0x5dc32884770142 0xbec12b81cf05be 0x1aac3a681fd0cbe 0x55c46b86bc839f)) (q (w 0x7b409781cf074a 0xbac08441cf813a 0x1bb42da81448213 0x12cc15281ce828b) (w 0x28416181e4839f 0x1eac142863d0326 0x1d8c0b98449000a 0x42412b869b0f86))) (q (q (w 0x73c169870305d6 0xb4c0a240058966 0x1434b86e30db2 0x12ca002c4b3013a) (w 0x1b6204ec005037a 0x1a5c22640a1827e 0x28436c80190bc2 0x1604e86ed000a)) (q (w 0x2400c849b0dad 0x27612b870a8013 0x28605680b30b9d 0x1d7a084c1090d1d) (w 0x6f625881458f7a 0x71605683f1038a 0xda20e7c7bd0ead 0x4240e780b3038a)))))) (q (q (q (q (q (w 0xc9c241848107e2 0x1dec004895305ea 0x17ca0e2c3f1083a 0x167c2b1830b0566) (w 0xbf425385ed0b46 0x38c0e7814503c6 0xbd420b801907e2 0x12c4084877b01b2)) (q (w 0x140e282f512a6 0x2a43bd40e38012 0x4ac15440e381c6 0x38c06480e30012) (w 0x129c0ea801e81c7 0x254c0de81cf069e 0x2a401f80dd07e2 0xfc420c802105ea))) (q (q (w 0x26401080850ede 0xfc19388e30012 0x143b783f10832 0x263bd80e310aa) (w 0x24376847d0171 0x40410d86e2803f 0x1dec00c86bf0152 0x2400f80190f66)) (q (w 0x19e44b180b8810b 0x1400f86ed010a 0x204c0f240058012 0x2a419140098892) (w 0x87a00fc29f0ef6 0x11ac34740858602 0xfc4487868301bb 0xdc400f847d000a)))) (q (q (q (w 0xa1a00fc01908fa 0xbfc1de40e38a46 0x7c15b876e8203 0x141f8840b121e) (w 0x9ac0f7816e800b 0x426120831e803f 0x63c26984b10eb1 0x14440eb81d90be2)) (q (w 0x51637486d10a26 0x25c31580d10139 0x1d444ad8758812f 0x1074450834d06a2) (w 0x179c00080db02da 0x1b440e981d9028a 0x1eac3868689012e 0x169c23e82ef0e8e))) (q (q (w 0x144428a83f10b4a 0x1ba417a80190da2 0x134c3ac4097800a 0x144c2888189032e) (w 0x145443d85a6813b 0x64368809d0a22 0x243c3444145800a 0x641f881450e3e)) (q (w 0x1382002c005012e 0xb5413f40198a7a 0x11a400a40978192 0xcfc262414588b6) (w 0x119c07a416d8a4a 0xd1c262418f88b2 0x1eb20bdc50302f6 0xf842aa40238046))))) (q (q (q (q (w 0x7162808528837b 0x65c37883730399 0x9b4164816e839f 0xb0414741d384d6) (w 0x97400c81e483ab 0x160c224828f0aea 0x75e03983208033 0xb20ecc1251029)) (q (w 0x13d40a6402d824a 0x53627f814c83c7 0x154a0f6c53b0f75 0x1b443741fd8a76) (w 0x87e03180f68437 0x9561a381810981 0x5aa12cc59904e9 0xbec0aa416b87ce))) (q (q (w 0x9d624783c282ab 0x7b2143c82d0481 0xf6c0fe41ed86b2 0xa96094849c83fb) (w 0x9b2154c53b1235 0x112448642b384a6 0x7d42aa42b78352 0x12f441484bf06ea)) (q (w 0x7d425f42c189f2 0x15fc2c442d39052 0x14142d6844705bf 0xbfe224811c85eb) (w 0x23218dc4e71211 0x15ec0f1432187ba 0xc8e224836c83c7 0x6e21a3c3d3093d)))) (q (q (q (w 0x48c07841b98ae2 0x144077434f80ae 0x29422b840486b3 0xb0e12e87f90586) (w 0x1ec21b4c4330bfd 0x13ec0b6436d8862 0x7b627881ec82db 0x216a0b5c5b102d5)) (q (w 0x13c415443718b06 0xca6194862c8553 0xdda1bac58111a1 0xc943f7424d849a) (w 0x73e27b81ce864b 0x221bbc4fb0f11 0x1132004c44910e2 0x10c1c143a58536))) (q (q (w 0xc860418320877b 0x1fea1e1c5ad1259 0xa221e9c4ab0a46 0x16aa1eec5670aea) (w 0x14cc1f8c28f05de 0xd3427187bb0aea 0x101623e85830fba 0x255220bc4af0f79)) (q (w 0x1066239846108e2 0xb0206cc0d901d5 0x12ac1e185ad0a46 0x6741b088e48583) (w 0x49c002871a833b 0x3c238863a8787 0x8d220ec0130016 0x1984172831f04b2))))))) (q (q (q (q (q (q (w 0x1420e847105f6 0x107609281210786 0x20c2218c4710d8d 0x564145441d883a) (w 0x16cc1e1444d82b6 0x19fa1e1c41d1062 0xf0e1e1800508e2 0x11c420ec46b0e4d)) (q (w 0xc8a1e1c0050786 0x24a191c583089a 0x1136041811d077e 0xa3a22bc21303c9) (w 0x169417785330eee 0x11f420285590ee2 0x94413544058b06 0x9bc0f4830e88ef))) (q (q (w 0x13d441c44818592 0x126e0cb84048907 0x127e00284710e4d 0x1a521acc0db06b1) (w 0x12be187830b05e2 0x12c622e846d01e9 0xe92046c07f0119 0x115408e43a5827e)) (q (w 0x1136040844d022e 0xcc222ac505105d 0x89418644b38746 0x7f627881fc844b) (w 0x792112c2f30449 0x110c20944b58472 0x15602a883e8993 0x93211cc2390899)))) (q (q (q (w 0x16cc49b44cb852a 0x140c1a18382899b 0x36605580d8899f 0x13761ed83e10019) (w 0x36e06d8351083d 0x18aa1a8c3f70835 0xfde008800d002a 0xa242bb847510bd)) (q (w 0x145440e88e10b0a 0x75408e441b8a22 0x1c09b857704ea 0x161421a878f0b62) (w 0x102c132830e800f 0xfbc094822d0ac6 0xd8c1e7842b0cd6 0x67c3158473001a))) (q (q (w 0x144c28a8219008e 0x11841b6872d0b0a 0x4de0948848808f 0x11c1c6857710bd) (w 0x4ac08d811d0206 0x11d417780070e8e 0x1ba437e88e10b4e 0xa5414d871f053e)) (q (w 0x144428a87650836 0x144426940078b0a 0x10a439d40478a26 0x99629d888483ab) (w 0xfda13ac35d0eb1 0x7543b2845908ce 0x14543d485a683ab 0x109a1b6c5850a22))))) (q (q (q (q (w 0x11b4217845d089e 0xfe42c286b50efe 0xf4c1f7842a87ef 0x624023875906ba) (w 0xfdc27d828f0e5a 0x11d436881a50eca 0x169c470829305de 0x1614288851506da)) (q (w 0x1d1c34482570e76 0x10ac023827487a7 0xdb414285770312 0x14542d382ef0b0a) (w 0x11e47084750a22 0xdcc1b780790129 0x1094315823503ca 0x15dc12f825d0856))) (q (q (w 0xb3203cc5850d6a 0x1e4147819f09d6 0x47403f808105c6 0x1d9402382ad0272) (w 0xb433e866b0ea2 0x161c35a850f0da2 0x144428a85a705de 0x161445a872d016a)) (q (w 0x1a2437488e108ea 0x6c1fa8672808f 0xe34127826d0ac6 0x3ac0788037013a) (w 0x144c14c86fd024e 0x14542d382ef0e2a 0x22d439680b50a22 0x1ba447084750b0a)))) (q (q (q (w 0x1d1c1e980470d12 0x1e639d800703aa 0x10ac3ac834d09b1 0xa142bb8189032e) (w 0x144c023807906da 0x14542d382ef0b0a 0xf4c47084750a22 0x1cec0ea8747000e)) (q (w 0x11e3ef840a800f 0x1d9203cc51105f9 0x1d4427f85890b5a 0xd3421b858500f2) (w 0x108a03cc35d0eb2 0x2d4075409d88ea 0x1e404e88e083ab 0x1cec0038761086e))) (q (q (w 0xf8429f86b0800f 0x1d3203cc1dd0726 0x129425f42358b6e 0x93e0d484d302be) (w 0x9d62b2856b10c5 0xbf636f80050dc1 0xdb623880050c75 0x4c005800f0d4e)) (q (w 0x10cc1ab842086df 0xa419843d38916 0xd5c1e987950ef2 0x122c2c2843307b2) (w 0xfde2c2842687b3 0x106e305800512a9 0x2561f582430129 0x11241c681b50511)))))) (q (q (q (q (q (w 0xdc32b41b58b0a 0x107e46780eb01e2 0x6a2245c0710cb5 0x7419444d983de) (w 0x3c4207840b006e 0xec26a432981d6 0x13de47480ef0072 0x54a27fc0050de9)) (q (w 0x3842c387870a0a 0x140e09188488a03 0x14360ac815d09c5 0x143e353858106ba) (w 0xe8a288c47105f9 0x148c18d451388b6 0x144e23485128637 0x1af2287c4f10a1d))) (q (q (w 0x2c009800f06da 0x145e1ab88b68a2b 0xe8a28cc4730d79 0x10e428b851907fe) (w 0x4c005864b0b0a 0x148c2614517801e 0x145a261c15d02ae 0x102a28ac6750a2a)) (q (w 0x2be05783f587ea 0x5740ab84fb0fb1 0x2d447886968a2f 0x14660ab815b0152) (w 0x146e26988fb09a1 0x3b209dc13b10b1 0xbec147451d8072 0x2b405982e08a53)))) (q (q (q (w 0x14f6064894e8a73 0x176033805d0c95 0x186030806b0c95 0x19e253820f118d) (w 0x120a035c05f0119 0xd8c132408d8af6 0x7d40ff83d6841f 0x117c00641ff83ba)) (q (w 0xff447b426588de 0x120e243894687af 0xf1422682110095 0x1414313404b80fe) (w 0x7a41374211886e 0x14b40de41e983d6 0xd741e186e0837b 0x113c1ab800c878b))) (q (q (w 0x3d2227c461089b 0x121e22883bf075a 0xbf2296c0c71241 0xbf637684070422) (w 0x22d4248844d084d 0x115229fc3f908da 0x15262bf85478b5a 0xbf637682fd0dbe)) (q (w 0xe761ce823705a1 0x8de11b82e3050d 0xd52107c581041d 0x161421542878a4a) (w 0x19e421c842285c7 0x4bc08d454b824a 0x114c21c87728aa3 0x121c1d68697089a))))) (q (q (q (w 0x114e24384390846 0xf9c32d885d0dc5 0xf44229867907d6 0x23c23286e288a7) (w 0x114c37080050dbe 0x149c1aa445387a2 0x124424980f486ab 0x6d612e81b4890f)) (q (w 0x112c21680bb0ca5 0x1a5c119825d053e 0x1444214818e885b 0x14440bd842c8897) (w 0x122c3fe417b8a46 0xe3417783170cb6 0xd7c37184d50312 0x1a5c213844b069a))) (q (w 0x10b635f85110872 0x12c211bc5b3046d 0x1b9a225c5110946 0x15cc25284ab085a) (w 0x5ec16985670aea 0x8dc36c84fb0a46 0x17b8d2e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(3,876630),(4,999893686149185681),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(12,1044962118687047842),(15,722987208043732520057752944644),(17,3136216737647807332357),(20,1044953874766020741),(21,98967322140813),(22,436871705521192977),(34,972895729361166471),(35,46733271146516),(36,131404995559591),(37,554661822141750711730736005255),(42,238713322386694149),(44,88255274414892394825711620),(46,7895895594564756512854),(48,7895967656007152246870),(51,463926291318824992),(53,936836693155217543),(60,1044961571145883813),(66,131406539120800),(67,10805051408),(70,136904701550776),(71,6510272592),(74,779210706197250184),(75,6789217066326187851929),(78,118761685827679),(80,15089819494548301324294),(83,120408469831827),(87,5704687635),(92,139100301295668),(95,125908376821907),(98,9335097462319832539309),(107,16980582569),(108,391842306787057683),(109,463922444504342535),(110,15100739608),(113,1139548710005153988),(114,454899300049461268),(115,761196308224704647),(122,981897982156111924),(128,12819243173),(132,77378373754336014845100192),(135,972886384317177865),(152,141304223498304),(154,828755250907390085),(155,436884902009708561),(157,9445746394417134698689),(160,56631627382820),(162,15101182099),(163,224307217989731),(164,127008022667411),(165,136904768684201),(166,1153058410315161825),(167,9187550532977523703905),(168,136904701567160),(169,136904768684185),(170,135252883734691),(179,138553096519884),(181,139103590686896),(182,15369609380),(183,10773348923201055662084),(184,10773348927599370608644),(189,9335083924579626983476),(193,810742502202318980),(194,7382507579),(195,106115020226720),(198,16980025497),(199,1139534414608760884),(200,32040297616812779986280454),(206,15503335559),(207,1035923583082487942),(209,454916894383251488),(210,8412530502476195242009),(216,9076843046387410583687),(218,7932942222143748645026),(219,67627347927078),(220,16845832286),(221,8560257638483614703761),(222,1153049061714428077),(223,1071984270167023791),(225,61029405417504),(226,140754200338601),(231,8523413694878959665321),(232,53332152950809),(233,722987208486467894123423760388),(234,382835107532316694),(235,4706088545150464891001835246321809),(236,436871705521209361),(237,1769972931565568044),(239,67077122302031),(240,14094074003),(241,140754200355041),(242,102266259734690),(244,29140346839060),(246,15503843494),(248,1639365795270721604),(252,118761685926023),(253,828761849185280148),(254,140752992198832),(255,1153049063392125093),(257,8707709976289488437393),(262,10847149439983603220486),(263,1044962122512654543),(264,16980582615),(269,101165808427141),(271,828750302635262087),(272,1071953480082833553),(274,35737282355232),(279,32038895664264827462058000),(281,102266461036706),(282,141304157642848),(283,1139536612759576738),(284,67707741960662928678068360),(287,6510305342),(288,106115355779234),(294,135252279730324),(295,584377824689341376590575378470),(298,1044961022799421573),(300,139100973138107),(306,14295875717),(307,15089914069593136472110),(314,135802438254779),(315,123709958054101),(320,981897982156013608),(322,12752191654),(323,127008962617540),(326,101167217877125),(338,53332622712849),(339,7121289988698641997972),(340,135255434215631),(341,138550881722392),(345,29139474219027),(347,6789176527324686131236),(351,1108009767241474203),(352,9335174024613210783912),(353,619039843447665090482360778939),(358,9335097442526072946833),(359,140754200477912),(360,106115557081250),(361,71335183677961894102442152),(362,103915996954786),(363,1139515171947372722),(364,139100905914530),(365,140754200363189),(367,140754200363224),(368,1823994134176776196),(369,122060220809414),(371,125906430894253),(378,16980582625),(379,106115691282594),(380,139103590449316),(382,16711581748),(383,999893686149185678),(386,55531042127949),(387,14905446628856040955950),(392,14429618323),(395,436884902143926289),(397,139103724937380),(400,932333093527847048),(401,15503655084),(402,32040223973969267557703684),(404,32039670517602758277931028),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(412,1819512527936544812),(413,1459212463857246212),(414,6308732987),(419,436900846203306001),(421,1026937276964839556),(423,292756517445337105),(424,51682885181459),(425,1468220762757849094),(426,127008962543789),(428,391835709717291015),(434,999917878962151559),(436,127008694296791),(438,1139490979067232343),(439,16980295843),(440,127558852821167),(442,8560329703775375245478),(443,139103590695108),(444,1153027619828400290),(446,3910998007541573992492),(452,184724061036560),(453,144128933447737351),(454,118210252128422),(455,77380550686333686760734924),(456,15053020595190753755202),(458,923326993851793540),(459,9445602261634255175840),(460,932334193106534532),(462,9445602261634322284704),(463,986377388634980484),(464,125906699329705),(465,119860593524899),(466,139101174251673),(474,463924644199129120),(475,6510207008),(476,292766964148019217),(478,8560226107788530868359),(480,131407076270254),(481,16979787863),(482,9335092942224443506740),(484,8043699247229109936261),(487,127008023109777),(489,1108009217821393103),(490,53331481591825),(491,972894630655205523),(492,1044958823038181538),(494,15235268792),(498,923334691372802184),(502,436884902143983641),(504,1107983376008986718),(505,6107603012),(506,5704417299),(507,118761685926086),(511,135254628827351),(514,1044962118283829335),(521,1031443076219551892),(523,9334881263144473247768),(524,16980230228),(525,981902380739707084),(526,139102448779348),(527,32040260844939413886803988),(529,122060287959238),(532,15101255887),(536,139099495890984),(546,136904768659609),(548,12819202210),(549,1139536614101778484),(550,981902929958592674),(551,1139528916916560034),(553,14027227188),(554,140754200477909),(555,860289795288826018),(571,32989308690452),(573,855785087021907976),(576,292763115857379348),(577,1108009218089877719),(579,1004420928095289396),(586,968375085693083796),(589,1044962118485155927),(591,139103254085719),(596,972895730301075622),(599,14905446628855973748768),(601,65894242622850078675615876),(602,837766849014022289),(604,14363041878),(605,1116968032187777040),(609,139103590449315),(612,1031441426750316692),(613,135252078174356),(614,9335115478366401601705),(615,8449568166842102784136),(620,274745968568901670),(621,463926291520200745),(622,14631444613),(626,1071984270166909094),(630,130857387729065),(635,3800484196624749502471),(639,117660629770304),(640,16711360596),(641,292766963879583761),(646,1108013067185733795),(647,15503482966),(648,139102583685172),(649,15101182115),(650,1335320),(651,15369674915),(652,1139500321626857493),(653,12027772588649064611918),(654,175654130839355399),(655,463893304023654407),(656,200118431744044),(660,135252883685542),(662,118757994471557),(664,1135037413527748780),(668,14942245541958624911366),(670,1013411083376074888),(671,9335160505567052210338),(675,139104933036245),(676,16980582613),(677,549710364511234482825064620049),(680,122058744250522),(710,9445795942808658747537),(711,1026940575633997924),(735,1319612968828518444),(738,1787965337157812228),(739,5704671252),(740,1751958533056086060),(742,3318039),(744,945855437886095507),(745,19948751844240868136501252),(747,3318025),(748,10773348927599706152964),(754,3252517),(759,3252519),(761,1769946542883889170),(762,14352044320389790793794),(763,1783483730447679532),(764,1819512527466643500),(765,1842030525603495980),(766,32039854998555396720312336),(770,14794766178158820032578),(771,14942340134597927993410),(773,981902380337037398),(774,932341890627543180),(775,3350845),(777,1044961022799421613),(779,3252549),(780,3099395315889445421062),(781,3252551),(782,3318087),(784,382838957635182617),(786,14610298737421724516418),(789,80273342496875),(793,756685010740740136),(794,1026900988382969956),(795,1026917481862799460),(797,954843394345042004),(798,864771401797632064),(800,138548264091780),(805,963850593599782998),(807,684627416702812184),(808,1008886589873487968),(809,810728206269186100),(825,3173137230899041058820),(830,486444288650321940),(840,262470492037476332793191841836),(842,14905446628855839596585),(844,3910984495093021786156),(847,1117012568181407864),(848,136904567357609),(850,1116976830227726456),(852,8412679160296561352741),(856,1071984268623061157),(857,32038674249289998237229062),(860,1116972980930379896),(861,16711868585),(866,1008926177124515936),(874,139102046584856),(878,1044962122311188646),(899,1040450275608494216),(908,1031425481885761669),(913,118211795779732),(935,15503909077),(945,846777897163571333),(950,135252682408117),(954,106115020243097),(956,122060287959187),(958,972894631594459269),(960,130306355789908),(962,454892702778335252),(965,977386682524008512),(966,127008090284242),(976,135252078354585),(977,959370087072440467),(979,968383332164452484),(987,119307280253014),(988,136354073288824),(989,1071984270166769830),(991,123709555400902),(992,7822234720708013883476),(994,6308741171),(996,46733808001044),(997,131407076188334),(998,129757741859012),(999,118209849475238),(1000,14429913251),(1001,972865490711117969),(1002,70125667413847190085509140),(1003,972878685320454277),(1004,1044961022799683748),(1005,9076816018191502762162),(1008,104464343261326),(1013,113809185407112),(1014,454892702644117542),(1016,101167217803412),(1018,55531042119757),(1021,8707908163813706997842),(1023,139100570427539),(1024,91812442480676),(1025,139100570427525),(1026,454892702174330888),(1031,454910295165706260),(1035,9076816018191838306482),(1036,9999917124),(1037,103366442524836),(1040,46732801245209),(1041,382835108740366361),(1042,382835107062530056),(1045,7969952807730373984409),(1048,6510272544),(1051,1121513967375269952),(1056,7674638263316085088398),(1057,7674624745369370738828),(1059,1745043),(1061,118761685827731),(1065,972878685320454291),(1072,140752589611168),(1073,1126004373065261234),(1074,1153060609606852796),(1076,1107989974287269927),(1077,136904567349432),(1078,127005942497415),(1081,936845490254913671),(1082,9224480049372071608498),(1083,135252279730351),(1084,127006345199797),(1086,12348547111),(1087,56631627399206),(1088,1071978770998018193),(1089,127558718603469),(1093,968373436022988947),(1094,14429888659),(1097,14429986997),(1098,14610298741271156064322),(1099,6510305312),(1101,103366241058964),(1103,1108013067185807526),(1106,1004420928095387712),(1107,1117015317564457080),(1109,936845490254913669),(1111,135252883783861),(1115,118761685901510),(1116,8187682863),(1118,106115221594275),(1120,56631425687559),(1122,46730922090515),(1124,382828510462550021),(1125,59380540940324),(1127,55531041660933),(1129,1044953874564259973),(1130,59380540940356),(1134,1108004270019068111),(1136,876638),(1137,6308765755),(1140,56631627014151),(1142,108312969494662),(1146,70126110225840185393381574),(1148,936844940499099788),(1152,127008090284179),(1153,7785255666367503343748),(1155,140754200355000),(1160,269901457557125374614260187202),(1161,9187523510828929777860),(1162,1121531562716487864),(1164,1153051262550024368),(1166,6510272579),(1169,70126147096801536703266948),(1172,1153058409308528856),(1174,140754200355032),(1175,972878685320454279),(1176,1139538264443338916),(1178,15101255815),(1180,1013428675763445908),(1183,1062977070777794597),(1185,135251876954175),(1186,1044953874564677768),(1188,118210252030003),(1190,67),(1194,981901280825409620),(1196,887308094182588581),(1200,828750302635262097),(1201,53332622712857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2671530,get4 s2671530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2671530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbbc2d18869049d 0x148c09383ed093a 0x1b8c1e9818e849f 0x1afc1118511049e) (w 0x15cc2ba8567055a 0x13ec16984ab0dce 0x1a5c11b86d90a46 0x5ee17e817b0cf2)) (q (w 0x8cc11e81b50a21 0x113a0bdc17b0d2e 0xfac0dd818f88e6 0x4a4093865b0cf2) (w 0x1b8c27d85110d2e 0x2120dac17b02d6 0x11d42a787cb0256 0xd74250849d07a2))) (q (q (w 0x5ac37181b50a22 0x21629184fb02f6 0x10e4042809d0939 0x5ac37181b50a22) (w 0x118407a408582f6 0x6d424e409d88e6 0x3d60bd816b0dc6 0xc920ddc3ef05c5)) (q (w 0x102420583a70042 0x11fc23a86e90376 0x8644b85110942 0x13442ae84a50ff5) (w 0x12841e8854f0a66 0x841a683c50dce 0x12b40da808501ea 0x5ac37184fb0a46)))) (q (q (q (w 0x8622586df02f6 0x1b642d984530aa9 0x148c27d817b0042 0x21621987be8043) (w 0x63a07ac06d1205 0x10320b5c5110d2e 0x2841c1833503e2 0xb8a050c03500ca)) (q (w 0x129c28d417b8802 0x22041e785330dce 0xb8a0c7c3b3082a 0x14420dac51102d6) (w 0x6d20ddc09d0926 0x6d604e85110926 0xcd40f8c91111a9 0x284329806f0706))) (q (q (w 0x1b6c2fa83910c7e 0xe22050c4a70dd2 0xad404d85f30c5e 0x158c24c840b024a) (w 0x164c23c823f112e 0x13dc04c80de8137 0x196c2a581d9005a 0x186c35f8099831e)) (q (w 0x181431280a10bbe 0x1b6c0dd83050136 0xecc0b584150dd2 0x1b7c20083ef07b6) (w 0x129c05c851107f2 0x2742b982a90dce 0x8437281b50ad2 0x121c04c40a18cf2))))) (q (q (q (q (w 0x181431285df0c36 0x5ac20a86e90db6 0x19e425383b30726 0x1b941f783050d7e) (w 0xfe436f80a10a12 0x1b9c01080b90a22 0x15a404e85730552 0xfbc33c809b036a)) (q (w 0xaa437386e5094e 0x842b4809d0ae6 0x14440da83f90dbe 0xfcc0f840998172) (w 0x10e407a8381066a 0x1b9c25383050132 0x10041fc82a90dbe 0x6d42b483ef0ae6))) (q (q (w 0x5ac04e83b307b6 0x1a5c36d80210dca 0x139c10740218a22 0x2609680088133) (w 0x26e2c2825f0515 0x276032835b099d 0xc32050c07b0c19 0x7dc22b40b983d6)) (q (w 0xf8c035416b8572 0x63e00e833a80d7 0x6d639084710e09 0x6ee2c183610361) (w 0x184a0ecc527097d 0x1f6a0f5c4eb0956 0xdc40b381e50806 0x14942c186bd0552)))) (q (q (q (w 0x6ec12a864104ae 0x7ae0f584eb0956 0x66c0df821d051d 0x220c00a41bf8b06) (w 0x100c25586dd078e 0xae4141827883e3 0xaa400a41f784ae 0x83e26084bf0762)) (q (w 0x160c161887904e2 0x10041fe856f0956 0x7c427042338806 0x160c051823303ee) (w 0x9cc10740a38956 0x166c15e85d110f2 0x160c0518579057e 0x9f2051c2570956))) (q (q (w 0x5fc25f82010182 0x95c255819b03ca 0x7620f8c0a30026 0x6fc14581e504e6) (w 0x7c4051801304ae 0x9f20ecc5830956 0x7c60bf84bf0402 0x7640f881bf03c9)) (q (w 0x95c25580130146 0x6fe25581ba8147 0x1c9a0ecc1570635 0x76435e41f7800a) (w 0xbc0dd832c83b3 0x12ac0bf81f10982 0x192a017c0a304ae 0x28c0df863b000a)))))) (q (q (q (q (q (w 0x7aa0dfc4ab04aa 0x6fc1a184bd0a46 0xd9c0d841bf8956 0x14ec00641b18b06) (w 0x19020f5c32d0692 0x130425e81810a46 0xbc0f2881703d6 0x138c26f850d0336)) (q (w 0x6c405182570b06 0x6fc1ae84ab037e 0xba413e402f89d6 0x1434040a382fe) (w 0x14364419b8cfe 0xd0c1aa41bf8d8e 0x148c27d84be83d7 0x5760ae815703e3))) (q (q (w 0x1542100c48d04ed 0x2ac159420f85f6 0x1a3c05a86ec8467 0x8fe19f8286846f) (w 0xfda053c25f014d 0x1ca2127c32f0662 0x11040a54271800a 0x13fc379414b8a16)) (q (w 0x1ae03e806a84ef 0x14141c4710e55 0xa2e21886d6850f 0x8d4223857f059d) (w 0xcd426d42b3892e 0xae6234844c856b 0x25215ec1250ce1 0x2f4320409580f6)))) (q (q (q (w 0xef40cf42bf819a 0xfec43a40498092 0x7940b3825d0b36 0x1af42c183710552) (w 0x59e11f81eb0956 0x4ac07082ab1055 0x10e449742c38886 0xb4e12b87ce859f)) (q (w 0x1ccc00282cf0e81 0xb3e07082ab0586 0xb3c15f82ab0929 0x1ccc002874101c2) (w 0x1bb2155c12b0586 0x13d448940218042 0xb0e12184b4857f 0x1f62050c2430141))) (q (q (w 0xb3e2b98923004e 0x210a17ec5270b19 0x16cc084430580f6 0x92c1f588728213) (w 0x9c623882708637 0x112219dc5690995 0x123c2c743498d5e 0x12442c7434d8912)) (q (w 0x43408c43558926 0x1f4096835506c3 0x4b41b043678102 0x84c02543618102) (w 0x10c110404b825a 0x12c04940898112 0xd341b380810112 0x117c2c783bf0796))))) (q (q (q (q (w 0x12e1b0807d025a 0x1dc02588470c69 0x4141a481168097 0x1ec357804b03ca) (w 0x4b422f858f0106 0x1439b404b80fa 0x1ca403e808986aa 0x444431404b8096)) (q (w 0x79431a859b04c2 0x20c040807f0b1e 0x1dc03e807b0d5e 0x1124025812d023a) (w 0x1d5a025c6af00f6 0x1de041858f08c2 0x1dc03fc4730ead 0xeb41df858e80ef))) (q (q (w 0x44c0b584510122 0x22408c40918d5e 0x30c03f8729025a 0x4b403b81190122) (w 0x163a025c1030096 0x45c228808300fe 0x4b4081804b0236 0x1ae096806a8097)) (q (w 0xd4a03bc2dd0041 0x14399407f8c3a 0x34c3be40898e82 0xe742dc83968123) (w 0x15fc0aa40d38b72 0x7a411740d381a6 0x155410e83c08207 0x34a082c3130a9a)))) (q (q (q (w 0xdfa069c12f053a 0x43c250411386b6 0xedc20f410f81e2 0x556217853e823b) (w 0x45a0f4c49305c5 0x21208bc11b079a 0xd74014408586ba 0xcd449f402989e2)) (q (w 0x84e23580888237 0x84a021c0430509 0xcb41bf421388ca 0x120c2268011002a) (w 0x8762c2843307b2 0x16ec10984330275 0x9d4457413b87ce 0x4bc0c342218482))) (q (q (w 0x22f417d82dd0442 0x1a3a0c3c0210522 0x1dd401042218556 0x906226842a845f) (w 0x1cd2130c2870e71 0x16140aa4275893e 0x4bc12c810882ab 0x9c439b410985f6)) (q (w 0x426172810884e3 0x5641b6838d0d4d 0x4c0ad800b001e 0x63a084c2fb0212) (w 0x50646581410756 0x18820c7c3ab0c31 0xc1c2574287858e 0x10dc0444291844a))))))) (q (q (q (q (q (q (w 0xa76274892902ce 0x22419684371201 0x13a425581670376 0x12f425f803103b2) (w 0x12ac0a7829d0a82 0x10ec044403189d2 0x73a0a9c153088a 0x12ac15081c50a8a)) (q (w 0x6ee280867e82cf 0xb020a9c1530d1d 0xc6017803101ae 0x1d320b3c1670d41) (w 0xbc16041c58566 0x13b2018c031038a 0x82018c03102ce 0x6940104167882e))) (q (q (w 0x73e10881c4834b 0x76622a85470469 0x73c0fbc1f70e69 0x320e7c57b03b2) (w 0x78a0ecc46908b6 0x3c20e7c1cf0b6e 0x4720f1c127016a 0x20dc05a8235824e)) (q (w 0x66c00387370e4a 0x115421b80890786 0x840e780310af6 0xa8c49684ef05b6) (w 0xd8c3dd4031920e 0xd0415f429d8a76 0x16e42d687028557 0x3443e042b38062)))) (q (q (q (w 0x16b40a88088857f 0x23614b808d0062 0x15c38383eb0ce1 0x54c36b81e3009a) (w 0xc42d681cf09de 0x23401086bb086e 0xaac198408d8566 0x53c0d889550a86)) (q (w 0xffc21185730926 0x143c425808d0f1a 0x22420a843706ba 0x16b40e784ef0af6) (w 0x16b43a0408d8062 0x53e046874f0062 0x73c0a781d10565 0x13bc04684450d1e))) (q (q (w 0x82018c0310b5a 0x514197408d8192 0x3425940c983b2 0x53e16a8020828b) (w 0x1c920a8c0110289 0x24620a9c441086e 0x1f2c10a81dd0a62 0x73e1f388f5071e)) (q (w 0x820f1c5af0b11 0x10e445b42158ec6 0x1414542ab86ae 0xace08486d68517) (w 0x82160c4f109c9 0x113445b40d581aa 0xa0634983ff0502 0x1cb212dc25b0041))))) (q (q (q (q (w 0x8216ac76508e2 0x5cc010417d82fa 0x9ee13d802082e7 0x82146c28d0041) (w 0x9e401042dd8eda 0xa5e14b802084f3 0x82067c0cf0041 0x9fc010427d84fa)) (q (w 0x346068802084ff 0x82060c0c10041 0x33401040bd817a 0x9ce1398020819b) (w 0x820bbc1770041 0xa5401042938526 0x95e12b8020852b 0x820bcc1790041))) (q (q (w 0x604010417f82fe 0xab613182ac8303 0x820c1c2630305 0xba401042eb85d6) (w 0xc4e40d802085d3 0x82126c24d0041 0xb6c01043419006 0x7ee0fd802085b7)) (q (w 0x821a4c8770041 0x2234010434d9126 0xd6e44d802086ab 0x82173c2e70041) (w 0x1c6401043619116 0xd9e131892286c7 0x25621b6c7f10041 0x1e84010437184c6)))) (q (q (q (w 0x6360c680208713 0x821c7c3a10041 0x3140104097812e 0xe463ff8020818b) (w 0x8212ac2550041 0x14f401042a7854e 0xe5e1eb80208727 0xaa1cec7a30041)) (q (w 0x98c11b402b84c6 0x28e0518020846f 0x82017c02f0041 0x98c16742d385a6) (w 0x886110802084c7 0x82167c33b0041 0x15844114021857e 0x7400d82bf881a))) (q (q (w 0x2ec031864a803b 0xcee3eb80fb01fe 0x8e05b802304dd 0x2de27c80e310c9) (w 0x1d02071c29505b9 0x806399874d0402 0x9ea16ec13b0e99 0x14943e6427b8ad6)) (q (w 0x10e407c43a1867e 0x2ec1ca43ab80c6 0x183c32243b1818e 0xe1a165c5210596) (w 0xcea1dbc4fb09ba 0x1cfc151812b0f6e 0x23412b82788677 0x2341b64279858a)))))) (q (q (q (q (q (w 0x1340d643bd82f2 0xbbc14281890726 0x8b409b83090e6a 0xefe09e89608613) (w 0x1b241848663011a 0x192a13cc279077a 0x96c1538181043e 0x1bd4046822f00ee)) (q (w 0x9e437a813f04f2 0x87e06584c880ef 0x3d422184fb070d 0x8be1a180bf0a2e) (w 0xfec1d683db02a1 0x2fe10f822f017e 0x1bc01282630825 0xf6c04e40258686))) (q (q (w 0xff40a883670662 0x27627d83430a2e 0x44e00883db0225 0xfac00b81250fa9) (w 0xcbc327865106fe 0x27420980a90186 0x44c23280bf0a2e 0xd0c27d846f08be)) (q (w 0x27401283b6813b 0x9627d834308be 0x54408982550731 0x11bc209845f0ae6) (w 0xe5c27d851701aa 0x198a012c343004a 0x1a0204ec125011e 0x2fc250809d011e)))) (q (q (q (w 0xaf4347408f885e 0xf440478024813b 0x11c404e408f87d6 0x54613a874c8227) (w 0x9421e842f011e 0x10f42178150811f 0x11c4347421f804a 0x75c04e422f817e)) (q (w 0x11f424d849d0242 0x13ec05f82470e82 0x87c0478025085e 0x148c26641d78686) (w 0x75e04784fb03ae 0x9563a081d10e05 0x11c41178025085e 0xcca0ebc1d7043e))) (q (q (w 0xc6c22f88470792 0x1c0c090809d0496 0x1d0423e81d1093a 0xbe43ec868f085e) (w 0x87c27d834302da 0x1272117c025017e 0x1d0423e87eb0226 0x10bc0c180270056)) (q (w 0x87c11780bf03ae 0x8bc0c18265004a 0x14a42de402b83ae 0x12f42aa85670aea) (w 0x149c0fa86b10092 0xd0c01581dd03d6 0x1104047843d09f6 0x11c40eb822f004a))))) (q (q (q (q (w 0x11c412a868e8057 0x87c21780bf030e 0x412012c02b004a 0xacc3604049862a) (w 0x2fe23886d6811f 0x11da020c0410d65 0x57c15f4105858e 0x2d425e84bf066a)) (q (w 0x2e605c830a8227 0x75e45c8205036d 0x102c1d380b30649 0x44413e41dd8812) (w 0x95c31981810066 0x1b1c05480b503c2 0xe9c1944033817e 0xdcc0194111881e))) (q (q (w 0xb8c212836b06be 0x7741f781110b0a 0x1274364847508fe 0x1b440e884a1112e) (w 0x2fc3638127095a 0x44614a824c8067 0x161414084730dad 0x2fc0df81dd8872)) (q (w 0x9f2019c0330cee 0xcc04741eb9032 0x764234821c8067 0x1a4c27d83e707b2) (w 0xa2c36480330d96 0x23a427886ce8067 0x23b407780270706 0x171401a804f0c66)))) (q (q (q (w 0x1b0c36888950bfa 0x49c44b80330d9a 0xf4423f82b30d82 0x10242ae84b6811f) (w 0x57c04783370752 0x11cc175844d06b6 0x2b41aa86d708c2 0x127425080a9016a)) (q (w 0x1a4c36888cf023a 0x1b0409380330d9a 0x19dc05f86c70566 0xae4211403383ba) (w 0x10cc349848d08b6 0x2fc0df80330d96 0x15417082908067 0x1a3c238819a811f))) (q (q (w 0xe3205fc415015b 0xca0ccc1990602 0x14331419b871e 0x15b42ce41bf8cc2) (w 0x148c27c85ad097e 0x2d425c872483b3 0x7762c3833b0d02 0x118430583b3083d)) (q (w 0x54c0ee84730e76 0x49c2d6850505be 0x1cd42c3833b0d02 0x7fc1b8415385ea) (w 0x16b401881d9016e 0x2dc0a98736816f 0x2de0d08505058a 0x1c920a9c51f011d)))))))) (q (q (q (q (q (q (q (w 0x1a040ecc0b508e2 0x9ba0eec5870676 0x1c920ffc1dd016e 0x148c2628411008e) (w 0x7740ff815f0d52 0x6842d682df016e 0x14142d682db0a0a 0x2dc06b8032816f)) (q (w 0x2dc06986f4816f 0x37c001805a816f 0x1de14a807680b7 0xca06bc4dd0701) (w 0x72c019417982f2 0x124c24886c48397 0x11b422e844c83bb 0xbc411485fa83ff))) (q (q (w 0x894133830b061e 0x57c224847a840b 0xcc12b836d03f6 0x13404680e10a2a) (w 0x18ea10ec2950726 0x18409a800501ce 0x10fc1c98121043a 0x78414a8939086a)) (q (w 0x1122030c08d059e 0x39e12b804303f6 0x9c13d8389012d 0xa5409080cd01ee) (w 0x194209ac0e10a2a 0x3dc16780e703c2 0x38428a8295011a 0x18609a80610242)))) (q (q (q (w 0x5a0fdc29512c1 0xb3c0fd80e703c2 0x184094808d01ee 0x38428a82950242) (w 0x49c3324061826a 0x4a434140e78caa 0x124c36a41358246 0x22c1bd836483f7)) (q (w 0x5f40fa864f1082 0x20c08c810b06b6 0x7ec004807b0daa 0x1454090813501ce) (w 0x88417580ad06aa 0x22e110846b00c2 0x11a41ff81450849 0x123449a84290866))) (q (q (w 0x42e109858506aa 0x77436280a10011 0x1d34355846108e6 0x39c09080050e6a) (w 0x49c08580610246 0x55413a40618116 0x1aac03087270e9a 0x18604581270216)) (q (w 0x1af423883af0695 0x11c4320408b865a 0x42e0a580328143 0xcb4045815d0d79) (w 0x4662c289428117 0x69410882ad0f9d 0x56c20a84630ca2 0xcc28a80e102b2))))) (q (q (q (q (w 0x3861b7808b0986 0x11640a2c4670745 0x8d4328414b8852 0x1428c864b0296) (w 0x18d431580e10c76 0x1a6c320808b0986 0x4641f640e18a2a 0x3c402681c90446)) (q (w 0x1c8c3514119824e 0x5120a5c0a90a32 0xf9c22c837f06ae 0x52c08c86510866) (w 0x5640ab815b0a12 0x1a6c28a86410116 0x424320836f01c2 0x49c08740e18c82))) (q (q (w 0x14241668016821f 0x59408e8033024a 0xddc31a862b1042 0x18ec05a83330116) (w 0x5e32080e10142 0x22c087863d05ca 0x28431d80b5065e 0x11ac328864101c2)) (q (w 0x18f2087c6410c9e 0xb1408e8017024e 0xddc31a862b008e 0x18ec05a83330116) (w 0x10cc32886410142 0x28420d864f021e 0x3841cc8395073e 0x106c21c824e802f)))) (q (q (q (w 0xe641ca839f0142 0x1424019410f81c2 0x5e08780168233 0xb5208ec0050369) (w 0x4c0704145800a 0x8606a802081c3 0x39a06ac48d03b9 0x4e418d40e7826a)) (q (w 0x32628980c8826b 0x75a025c04b0c6d 0x7cc16541398412 0x76059801c8297) (w 0xca059c4a709ed 0x8ec01941578a0e 0x56e11e803282b3 0xca0aec1730065))) (q (q (w 0x91401941738462 0x6d6123803282fb 0xca0ebc4fd0065 0xa8401941dd89e6) (w 0x7d614c803283e7 0xca104c2490065 0x1d4019407380e6 0x196032803280eb)) (q (w 0xca0bbc1770065 0xa4c019421d853e 0x64e0c98032843f 0xca0cbc1970065) (w 0x1bc019417582ea 0x6ce0d9803280df 0xca0e0c1c10065 0x71c0194195832a)))))) (q (q (q (q (q (w 0x7360e68032838f 0x67a019c1c90065 0x6840c1419f8342 0x6860d082ac8307) (w 0xe7c20d832f05c5 0xcc41ca80a10732 0x87c0dc41c981c2 0x72423a80d5034a)) (q (w 0x43c327863b000a 0xe7c20d85850af2 0x95c1ca80a10732 0x5c07083310666) (w 0x1904045833306ee 0x22e0da81cc802f 0x2862c1819709c5 0xa1418c819305a1))) (q (q (w 0x3860fa82fb0fa2 0x3220dcc359011d 0x32621987bf0852 0x2c4076801b04d9) (w 0x65c0ee80328037 0x70404d80168067 0x7d40454027804e 0x23a401c88248117)) (q (w 0x14e41fa82e08383 0x10ac1b584248393 0x12fc19f8567114e 0x654254422f898a) (w 0x10e407e86a506be 0x5a07ec21d00ea 0x3fc07d80450176 0x3b207fc7d7008b)))) (q (q (q (w 0x60a01dc03b007e 0x13ec4a2403f80f2 0x5dc13f4079867e 0x85c0cf40cd819a) (w 0x26e12f809b0512 0x45622481150609 0x79c0b08229056d 0x60e20a815082ef)) (q (w 0x5a10bc17906d9 0x11f406d423184ca 0x116400880c881b7 0x3400b40c988ce) (w 0x12fa006c0150022 0xc4a008c52f02ea 0x654169401582ba 0xba400a4235843e))) (q (q (w 0x11ac3af4015843e 0x8f6041800c8477 0x129c05983530419 0xcd42ba81ea848b) (w 0x12f20f5c4c5097e 0x46c207424783ae 0xdcc3bc411b84da 0x1a402f801702f6)) (q (w 0x5fc29782028493 0x3c00b420385d6 0x24a005c0130016 0x3e09683e5047a) (w 0xf7c00640138412 0x24e10483e5001e 0x18820bec17d01c1 0x124c17f423d867a))))) (q (q (q (q (w 0x4b41ef8083060a 0x7cc48a40838016 0x24a126c58502ae 0x4c3374093825a) (w 0xe32009c7b90976 0x93e0cb80a10aea 0x11240f2825d0511 0x124400642558016)) (q (w 0x139c291811284b7 0x118400641138956 0x14b400b423f847e 0xc4400b42638756) (w 0x99e09583ab0a5a 0x4ac21d82a301fd 0x97c08a838c81ff 0x23e40cf80170ef2))) (q (q (w 0x3403e88d300d6 0x2c1f58083025a 0x14142be803107fe 0x440c9825480d7) (w 0x272008c3dd050a 0x38203ec12102fa 0x29c226409d825e 0x5640b98254814f)) (q (w 0x2760fa8585013a 0xd141cd835701ad 0x29a06bc26500de 0x5c21380c308de) (w 0x10bc06b858503f2 0x19ca053c00b07f2 0x3c40278053118a 0x1054230801303aa)))) (q (q (q (w 0x1da405a81270e3a 0x1a3438080a70e62 0x8c2009c09d0e96 0x161442381f911ba) (w 0x32027c42f07f2 0x57c117409d87fe 0x102c2b083ef1046 0x1d5427d8523016a)) (q (w 0x1cc43b480b5101e 0x4e009868d009e 0x10cc21484830019 0x35e00581e48187) (w 0xde2070c00b05ed 0x2c16c41158016 0x53e005814e825b 0x11320bec00b05a1))) (q (q (w 0x2c224419f8016 0x25e005809683ab 0x2200cc00b0031 0x2c1d240098016) (w 0x8be00583d883cb 0x5aa07ac00b01e9 0x2c161416b8016 0x55600581548463)) (q (w 0xec2120c00b0481 0x2c3d3425f8016 0x7fe00581fe84cb 0x4a005c00b02ed) (w 0xfa009c76908d6 0x13ec03c816d00da 0x1ee407a8706807f 0x160421c83ff0f1a))))))) (q (q (q (q (q (q (w 0x38418e406d8292 0x3d607e801280f3 0x18c07983110d71 0x99415a838081e7) (w 0x3cc3aa80f90176 0x1ee434f8045007e 0x4ac15583ff0a5a 0x3d42c280130872)) (q (w 0x4e009806d0eba 0x454097815900f1 0x1160ea8010807f 0x8dc035802d0ce1) (w 0x84412684370e66 0x4c10881c5009e 0x1ac108868e80d7 0x4e00980ff0026))) (q (q (w 0x1ae097817d0631 0x1cc2036c1250715 0x11c43b44079800a 0x1e6009873f00f2) (w 0xce200cc1970031 0x1012079c30b0772 0x5cc0be40f5832e 0x8e201fc115007e)) (q (w 0x2043f040fd8602 0x3fe0ca82848103 0x1d0208ac33b0d01 0x8cc0a940b7816e) (w 0x5a0a9c1650293 0x2da032c06f00ca 0x162a037c0790026 0x1e40ab857f03e6)))) (q (q (q (w 0x4c0858088816f 0x2de03c80b70b5a 0x15fc01885470ebd 0x151c381410b80f2) (w 0x55e03c80d30afe 0x1d5a0acc54900f1 0x2dc0ac802502a6 0x23840ab81270216)) (q (w 0x42e037847d123a 0x1e408581590389 0x42c00286f28217 0x34e03c80d300de) (w 0x364382872d011d 0x49c085800506b2 0x2de03780b701a6 0x5340f18469039d))) (q (q (w 0x141439385b7088e 0x42c03c857f0062 0xc60378005016e 0x1e401885490d1d) (w 0x1bc282844480df 0xc40dd406f80f2 0x454002806f00f2 0x1d7a009c0310026)) (q (w 0x11ac399403184c2 0x134402084d280df 0x1e623587408083 0x9c0d8857510d9) (w 0x6d40fa808b038e 0xca013c19703ba 0x3d4018403382be 0x8ec3a2408b882a))))) (q (q (q (q (w 0x4e417983ec816f 0x366235820081a7 0x3d6075803701e1 0x1c9a03cc0790e69) (w 0x1004032410b80de 0xf9c2468421070a 0xd740ee85810866 0x3c407a805a822b)) (q (w 0x364393405b81d6 0x1d7c08486fa81b3 0x53608486f48273 0x10620a9c1390e9e) (w 0x1bcc0da85b303fa 0x1c0a0a9c13902a6 0x54c0abc741004e 0x2bc33941538272))) (q (q (w 0x3ac07880f5003a 0xdf402340af816a 0x1cc0494047816a 0x19741ba84910127) (w 0x2bc0928109032e 0x55c0a6835d03ba 0x1bda0a9c13902a6 0x1e409c8115004e)) (q (w 0x181c1a3402782a6 0x1caa08ac3070d22 0x49c018804f015e 0x65c14e841882a7) (w 0x96a0abc0af03ba 0xa741ba815b037a 0x55c2de81970032 0x125c009858706ba)))) (q (q (q (w 0x56c019415783ba 0x7433980190466 0x3c407580f5009a 0x1d042388725016a) (w 0x49c0a981dd02ae 0x11d41f840198606 0xb041ba85750a66 0x16040ee81970142)) (q (w 0x116c006403386ba 0x65c2c1889f08ce 0x77401987410e6a 0x660138019016e) (w 0x32013c1090de5 0x1d0c1b4822f08ce 0x664a680188067 0x22c026c4650305))) (q (q (w 0x105401881dd0112 0xa0a00cc0190786 0x7541c6408b816a 0x1cac01b81c88143) (w 0xa4402a80eb01e2 0x4e405b812702aa 0x1c00c87130116 0x9241904055882a)) (q (w 0x1ec239800d114a 0x197423080870646 0x68437980b5005a 0x1ee00985870212) (w 0x1ec08480850ded 0x168424e407b8e9e 0x69c0a383ed0ac6 0x94c119809f0f0a)))))) (q (q (q (q (q (w 0x3ac0788037011e 0x8fa042c127040a 0x201439440878132 0x144077803d010e) (w 0x21405a80ab011e 0x253420a8007024e 0x15400c807b0e9e 0x1ee20a80d8807b)) (q (w 0x44c278880f0065 0x1ea019c74f00f6 0x1d3c01e8033016a 0x1be2019c01900aa) (w 0x57c0b6403d8212 0x3440788210eae 0xf3c00b817b0922 0x1ccc05a835d033a))) (q (q (w 0x92c1f588ab0e9e 0x2d401686710286 0xb74381874f0e66 0xcc38180190ebe) (w 0xa40ce801680ab 0x19c421983e91096 0x154042834f0e9a 0xd743a78733016a)) (q (w 0xcc39087650ebe 0xf0c0a640298032 0x76404240338052 0x1cd202ac7090e76) (w 0x64019805508d6 0x40a019c0290786 0x1fb412887c5040e 0x10143ab81890f0a)))) (q (q (q (w 0x1d9401684f1004a 0x1563a0847d0112 0x5940d580e90939 0x9420287570312) (w 0x6423e805509e2 0xa43a080890062 0x4ec0c140318066 0x1c0c01487410062)) (q (w 0xd440dc40318066 0x13402ac47d024e 0x1d9439080190062 0xa401987410112) (w 0xa605a811a8033 0x2d401e85230b8e 0x1c1da841e8063 0x11840074033894e))) (q (q (w 0x1cc1f58209009b 0xc2039c1250cba 0x42403980b50066 0x6423880270232) (w 0x14238802680e7 0x13ec01e407380e6 0x9440a540318062 0x1e1433e826f066e)) (q (w 0x2d4018816509b6 0x640398471004e 0xc60a28006804f 0x74c25383b50489) (w 0x16c06f805304a6 0x173430e85e50bde 0x3d42fc85f70bae 0x41424080eb01e2))))) (q (q (q (q (w 0xc1c079403d824e 0x23b420081e880a7 0xe84498800d033e 0x1b446084a5048e) (w 0x49c02982e1006a 0x1ca43c0811901a6 0x198402982e10166 0x2c405584610126)) (q (w 0x49c069803d016a 0xc4238894d082a 0x7a201ac019004e 0x5b42b9800d033e) (w 0x2d401e40539262 0x49c06988310e4a 0xd400c802708e2 0x8c402540358062))) (q (q (w 0xf7412e81f10cce 0x69c18682ef0512 0x57c093834f01e2 0x14a025c58502ca) (w 0x1ca402dc4fb08c2 0x5940aa804b016a 0xc0c0d0814902be 0x6401881270b0e)) (q (w 0x25340098035004e 0xa405a87c88097 0x13ec2918725066a 0x594138802505f2) (w 0x49c02a814902be 0x47438440298062 0x9c00c804b0052 0x7fc2114027806a)))) (q (q (q (w 0xa6236842f01aa 0x2d42e3801f1045 0x4c443086f6803f 0x7242f440318212) (w 0x70443f401f803e 0xc201ac0b50076 0x42c20a80af0242 0x11c403740318052)) (q (w 0x12e13a8079000a 0xc6025894d0061 0x104106853506a5 0x37c00d855f00db) (w 0x18742e680030002 0x4140ed85ed0bf2 0x147426a4001800e 0xb84001c03b1182))) (q (q (w 0x40e9855f04a6 0x1c2fc85c90bc6 0x174c0764001820a 0x94c0b480030ce6) (w 0x48c135826f0abe 0x600084810592 0x17b42fc861d00d9 0xa4393400383b6)) (q (w 0x18e200dc02708d6 0xeec28d84850c36 0x16ac2ab859309a2 0xa629b82f30b4e) (w 0x129c01a80e50005 0x6c05a82870002 0xc420a80070052 0x9c0258019004e))))))))) (q (q (q (q (q (q (q (w 0x7401b801e8003 0xe05a80eb01e2 0x7e4048809b002d 0x1c9c21783f90b0a) (w 0x3200dc46b098e 0x199423084730106 0x7421480c8803b 0xc400d80b5069e)) (q (w 0x161c00081a10096 0x9c4a680310606 0x1cca000c0130032 0x73200dc001009e) (w 0x211c03580650326 0x438181f505f6 0x1ccc38181b50232 0x1d0423e89630002))) (q (q (w 0x5a00ec0010036 0x92c09a83eb1156 0x1c0c097802d0ce2 0x7e390876500aa) (w 0x59426d818f1195 0x211c00f80250eae 0x11f406d8351003a 0x4399801b0e82)) (q (w 0xcc001401b8032 0x22405a870300fa 0x6c00c8005080e 0xf2001c0010e42) (w 0x43b2800301a6 0x6400d8005016a 0x83c083800e8007 0x101c04484750492)))) (q (q (q (w 0x1692007c3eb0496 0x7629b818b036e 0x744108161008d 0x1d94381800f047a) (w 0x3e05a802d0ce2 0x232414880f50391 0x2d4001800f024e 0x1d9439080190036)) (q (w 0x11943a640038002 0x3e00080030e66 0x662c284690185 0x1d3400784070112) (w 0x1c9a000c0010006 0x372001c735009e 0xd74127400f8002 0x129c0e180408037))) (q (q (w 0x7e34386890d0a 0x5bc0d9894904d1 0x7c25680530022 0xbc42e485e30036) (w 0x89c185858505de 0x39c011830f0456 0x118433f80930caa 0x1a3c08c868908e2)) (q (w 0x4340800f0d06 0x38429580488023 0xfc006831f03fa 0x11cc1728461025e) (w 0x19ec2d981b50232 0x36000868f0022 0x460cb81ed0da9 0x19c1da81a30d21))))) (q (q (q (q (w 0x1a244a68685094e 0x6e00086870cfe 0x15dc1d081fb0481 0x1140d9838d0aea) (w 0x6c029817503aa 0x118408c85850022 0x39c0008471112e 0x24c00682c9058e)) (q (w 0x3c341868f08c2 0x19ea006c0010d02 0x4347800d0212 0x3400080be801b) (w 0x400c8682801b 0x1b52007c001015a 0x1b52008c5730552 0x16141ae801103d2))) (q (q (w 0x238c00e85c88023 0x148431f86430c0e 0x1a1c26d88cb066e 0x19ec0d0800b0022) (w 0x1a244a685870212 0x1a3c0aa867f02ca 0x4009800d001e 0x2e00086810d0a)) (q (w 0x6a2008c0830da9 0x1954116831710fa 0x1184029815f0022 0x161c084867b0342) (w 0x34007800b09f6 0x434780130d02 0x272000c001017e 0x732005c4390556)))) (q (q (q (w 0x46414281cb0202 0x3dc05d810f032a 0x87409580750436 0xb2408a400d8002) (w 0x4e1338000801f 0xe0200dc4190e65 0x6c206833507c2 0x99403181f907de)) (q (w 0xaac05d80c704be 0x2a400085850016 0x421c804f0026 0x3f2009c0790017) (w 0x4b409b866300ba 0x2c0a8800d058a 0x12e200dc0010256 0x7600587250016))) (q (q (w 0x89416383d5001d 0x25340948137112e 0x3e0058151001a 0x75408b810d0641) (w 0x1c423080950836 0x4095800b08e6 0x6c0ea8080803f 0x409582ed025a)) (q (w 0x35c0ea82588037 0x2c03880fd012a 0x6fc095801b0002 0x1cec0f28277001e) (w 0x1d0400e84070002 0x125c009400f8016 0x110c3e9400f801e 0x502009c13d0196)))))) (q (q (q (q (q (w 0xe42fb81910c2e 0x6bc16482c70416 0x8b409b83170fda 0x5940078765000a) (w 0x4c338400d801a 0x5440158757001a 0x1194000800b08e2 0x32c22180fa801b)) (q (w 0x5a009c13f0536 0x211c29680f900c6 0x4c09580cb0f16 0x3400780050002) (w 0x7c15281be801b 0x1ccc005815108fa 0x4e0078005001a 0x1400684970839))) (q (q (w 0x140068733001e 0x9da009c013001e 0x2c399800103ca 0x3c002800d0026) (w 0x403b86808003 0x161406781108017 0x5ac021400d8002 0x65410f81c70396)) (q (w 0x40f5400f8002 0x429182eb0027 0x17c03480168037 0x7e000828c803b) (w 0x9fa011c00104f9 0x405e40278002 0xae00082728053 0x5c2018c00104ad)))) (q (q (q (w 0x40bf40338002 0xde0008180806b 0xc4a01cc00105d5 0x41a0403b8002) (w 0xfe000814e807b 0xd32020c0010691 0x41aa40438002 0x11e0008698808b)) (q (w 0x852024c0010349 0x4173404b8002 0x156000836080a7 0x176202ec00106c5) (w 0x41c4405f8002 0x196000818c80c7 0x25a02cc00100b1 0x406240678002))) (q (q (w 0x1ae000839080d3 0xe72036c00102cd 0x4051406f8002 0xbe000802e80e3) (w 0x61a039c0010441 0x416740758002 0x86000802080ef 0xa5203cc0010181)) (q (w 0x414b407b8002 0x206000808c80fb 0x5e2041c00101a1 0x403040858002) (w 0x21e000821e80c3 0x66a045c00102b9 0x410b408d8002 0x24600080cc811f))))) (q (q (q (q (w 0x8d200ac0010029 0x410140938002 0x600080e2812b 0x24bc3eb8853002d) (w 0x2660f78046812f 0x26e023818909b1 0xc402e8079002d 0x75c0078087011e)) (q (w 0x952007c08d010a 0x18c01c803b006a 0x1a5201dc58500f6 0x61426b81df00fe) (w 0x13ec2a78533036e 0x88c116866107d6 0x147c05081890352 0x1c018815f006a))) (q (q (w 0x94395800f082a 0xec33f805b005e 0x1e0423580250e4e 0xee0128733095a) (w 0x195202dc07d10d5 0x3c18b80118022 0x3c116801080bb 0xc3c04c81a88023)) (q (w 0xbc41c681890022 0x194341805d05de 0x89420a80070062 0x46007807300c2) (w 0x2842d38189036d 0xfac2a982fd0a66 0xfb418b82230ce2 0x17627d800f0062)))) (q (q (q (w 0x179402c80510391 0x12b411486950bee 0xec20a8007001e 0xca03cc72100b3) (w 0xc3c0d481ef0b7e 0xbc41c6818900f2 0xc4256805d05de 0x23241128415000e)) (q (w 0x16f400780610076 0xce00883030e9a 0x47c00b80a503c1 0x35c23a81990432) (w 0xc405082af11c6 0xa24015804703aa 0x6c01a803703aa 0x1614018830b0172))) (q (q (w 0xec1128415000e 0xae27d800f00c2 0x176193832b09a9 0x1440f781c90671) (w 0x16418781ad0352 0xe340c4805d00a3 0x1c01882ef05e2 0xec4648225082a)) (q (w 0x44015800f00c2 0x61402c402b8066 0x2842a781890a66 0x88c334803507d6) (w 0xc41f683170036 0x3c01d88c9044a 0x148c017871300c2 0x624028401b89f6))))))) (q (q (q (q (q (w 0x6c17782f1071a 0x89420a80070062 0x184007803b1192 0x1d7c3a2802f0e26) (w 0x46008802b005e 0x5c0cc82d701ad 0x13200dc031008a 0x761f58045003a)) (q (w 0x8a008c0190021 0x42011c0370106 0x17c28f401180b6 0x17dc2fc85e50392) (w 0xfac2a78533030a 0x88c114822d0cc6 0x13ec4648225095a 0xbc39c8709000e))) (q (q (w 0x94392800f0016 0x198a015c01100c2 0x127402b84750012 0x4c034815f035e) (w 0xc3c16284fb0ace 0x9439285230056 0x44030800f0016 0xc404d828e8013)) (q (w 0xc3c1588007044a 0x148c015830d05de 0x3c03080250112 0x11ac0fb80090022) (w 0x2601280110112 0x19fc009c0650111 0x240028011004a 0x2240e8841c8057)))) (q (q (q (w 0xac00480250022 0x8a004c009000a 0x1d413b40118062 0x8e0048025082a) (w 0x18c03d805304a9 0x2c2c280430cf6 0x6a005c0090046 0x25200dc03903aa)) (q (w 0x2a4016865d0486 0xe4008801b00e2 0x2c004800f0062 0x2437b86f50e06) (w 0x1d400486f50032 0x2401282768017 0x2603a800b082a 0x2e221812b012d))) (q (q (w 0x3e037804b002d 0x19a008c091002d 0x1614031807b0116 0x8e21c80968037) (w 0x6c18b86610266 0x1ec00082ef03aa 0x84013401b8b0a 0xbbc185808b058a)) (q (w 0x24c020828904aa 0x6c33f8049010e 0x16140308031009e 0x1ec005401b8012) (w 0x65401c800e8017 0xc400a81d5050a 0x1a040248741010e 0x2400d87250016))))) (q (q (q (q (w 0x12433d40038006 0x1bdc37a800d014e 0xe00480030de6 0x10e4022808104c5) (w 0x1b4039400b8256 0x42006c093010e 0x20403b81e1007e 0x21c2c2800d00c6)) (q (w 0x22c06b400d8126 0xa402a80270576 0x2002007c091002e 0xbbc023838d02c6) (w 0xc41168317026e 0x6e030849c8023 0x89418b82f10021 0x2c342401180c2))) (q (q (w 0x442fe400b8012 0x11fc250800b0fea 0x18444b894d0036 0x7c0ea400b801a) (w 0xc40228289002e 0x3604980870b0a 0x1c00580118092 0x3a005c0090006)) (q (w 0x403d8093007e 0x3e2c2868300c6 0x199403d8081077d 0xbbc007830d045a) (w 0x1842c286830002 0x1ac01e80168003 0x58c40080a0801f 0x5e01881e70452)))) (q (q (q (w 0xc3c33282230039 0x1843a680470a06 0x8b400e86648037 0x6c178830d0446) (w 0x5c03082250e9a 0x40068743000e 0x8a000c0090016 0x19ec03d867b0256)) (q (w 0x2400086f70022 0x1a0403280728003 0x3c0ea80fe800f 0x1240448087002a) (w 0x101c0008735000e 0x603a80090006 0x2001c47100e5 0x11c4381400783a2))) (q (q (w 0x4a001c003000e 0x1e0008003082a 0x1bcc00381d10cfd 0x1d400080050006) (w 0xc0c180008007 0x2001c0190003 0xe001874108d6 0xc20a82130001)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h62 h63 h64 h75 h78 h79 h91 h100 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2671530 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1111 85),(R u121 Z2106 121),Z3551⟩,⟨(R u79 Z334 79),(R u91 Z1368 91),(R u63 Z2394 63),Z3930⟩,⟨Z617,(R u91 (R u79 Z1596 79) 91),Z2688,Z4076⟩,⟨Z929,(R u100 Z1866 100),(R u121 Z3039 121),Z929⟩⟩,⟨⟨(R u1 Z44 1),Z1180,Z2217,Z3661⟩,⟨(R u65 Z437 65),(R u91 Z1429 91),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3995⟩,⟨Z777,Z1657,(R (R Z2777 u56 56) u62 62),(R Z4099 u62 62)⟩,⟨Z989,(R u101 Z1901 101),(R u63 Z3227 63),Z989⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1223 120),(R u100 Z2263 100),Z3811⟩,⟨(R u78 Z491 78),(R u85 Z1493 85),(R Z2591 u122 122),Z4019⟩,⟨(R u78 Z816 78),(R u100 Z1751 100),(R u120 Z2887 120),(R Z4131 u62 62)⟩,⟨Z1029,(R u101 Z1987 101),Z3318,Z1029⟩⟩,⟨⟨Z175,(R u121 Z1280 121),(R u110 (R u78 Z2365 78) 110),Z3907⟩,⟨Z565,(R u78 Z1540 78),Z2642,Z4040⟩,⟨Z894,(R u100 Z1801 100),(R u57 Z2928 57),Z4156⟩,⟨(R u85 Z1068 85),(R u120 (R u100 Z2049 100) 120),Z3428,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3598⟩,⟨Z391,(R u91 (R Z1390 u75 75) 91),(R u79 Z2412 79),Z3934⟩,⟨(R u78 Z651 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 (R u100 Z2692 100) 120),Z4083⟩,⟨Z936,(R u37 Z1875 37),(R Z3099 u122 122),Z936⟩⟩,⟨⟨(R u65 Z65 65),Z1193,(R Z2221 u75 75),Z3668⟩,⟨Z459,Z1434,Z2511,Z3999⟩,⟨Z797,(R u37 (R u1 Z1677 1) 37),(R u120 Z2793 120),Z4116⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1227 120),(R u100 Z2267 100),Z3821⟩,⟨(R u78 Z497 78),Z1511,Z2606,Z4024⟩,⟨Z822,Z1757,(R u120 Z2905 120),Z4136⟩,⟨Z1038,(R u101 Z1997 101),Z3323,Z1038⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u110 (R u78 Z2370 78) 110),Z3911⟩,⟨Z576,Z1544,Z2675,Z4044⟩,⟨Z900,Z1817,(R u121 Z2937 121),(R Z4165 u62 62)⟩,⟨(R u21 Z1077 21),(R u100 Z2055 100),Z3495,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),(R u110 Z2154 110),Z3613⟩,⟨Z403,(R u91 Z1421 91),(R u79 Z2421 79),Z3981⟩,⟨(R u110 (R u78 Z717 78) 110),Z1635,(R u37 (R u21 Z2716 21) 37),Z4088⟩,⟨(R Z962 u27 27),(R u37 (R Z1888 u5 5) 37),Z3105,(R Z962 u27 27)⟩⟩,⟨⟨(R u65 Z71 65),Z1213,Z2253,Z3691⟩,⟨Z473,(R u21 Z1449 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4003⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 (R u65 Z1703 65) 101),Z2804,Z4121⟩,⟨Z1016,(R u101 Z1937 101),(R u120 Z3304 120),Z1016⟩⟩,⟨⟨Z149,(R u57 Z1242 57),(R u110 (R u101 Z2304 101) 110),Z3866⟩,⟨(R u78 Z502 78),(R u78 Z1529 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4028⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,(R u120 Z2909 120),Z4142⟩,⟨(R u21 Z1045 21),Z2011,Z3328,(R u21 Z1045 21)⟩⟩,⟨⟨(R u100 Z185 100),Z1325,(R u110 (R u78 Z2374 78) 110),(R Z3916 u62 62)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u63 Z1557 63),(R u120 (R u100 Z2679 100) 120),Z4066⟩,⟨Z908,(R u100 Z1850 100),(R u121 Z2941 121),Z908⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),Z3503,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1167 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3641⟩,⟨(R u1 Z408 1),(R u91 Z1425 91),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3987⟩,⟨(R u79 (R Z772 u75 75) 79),Z1653,(R u101 (R u85 Z2742 85) 101),Z4093⟩,⟨(R u91 Z979 91),(R u101 Z1894 101),(R u121 Z3138 121),(R u91 Z979 91)⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1218 120),(R u100 Z2258 100),Z3753⟩,⟨(R Z480 u14 14),(R u85 Z1475 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4012⟩,⟨(R u79 Z811 79),Z1732,(R Z2829 u56 56),Z4126⟩,⟨Z1022,(R u37 Z1961 37),(R u120 Z3308 120),Z1022⟩⟩,⟨⟨(R Z163 u36 36),(R u121 Z1268 121),(R u110 Z2358 110),Z3899⟩,⟨Z516,(R u78 Z1536 78),(R (R Z2620 u59 59) u179 179),Z4035⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1797 100),(R u57 Z2924 57),Z4148⟩,⟨(R u21 Z1057 21),(R u100 Z2042 100),Z3412,(R u21 Z1057 21)⟩⟩,⟨⟨Z285,(R Z1337 u122 122),(R u63 Z2385 63),Z3923⟩,⟨(R Z613 u75 75),(R u91 Z1584 91),(R u120 Z2684 120),Z4071⟩,⟨Z924,(R u100 Z1861 100),(R (R u121 Z2945 121) u122 122),Z924⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),Z3524,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1128,(R u121 Z2109 121),Z3555⟩,⟨(R u79 Z335 79),(R u91 Z1372 91),(R u63 Z2399 63),Z3931⟩,⟨(R u79 (R u78 Z645 78) 79),Z1606,(R u100 Z2689 100),(R Z4077 u62 62)⟩,⟨Z930,(R u100 Z1867 100),(R u121 (R u91 Z3040 91) 121),Z930⟩⟩,⟨⟨(R u1 Z45 1),Z1182,(R Z2218 u75 75),Z3663⟩,⟨(R u65 Z441 65),(R u91 Z1430 91),Z2486,Z3996⟩,⟨Z794,Z1658,(R u120 Z2790 120),(R Z4100 u62 62)⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),(R u63 Z3231 63),Z990⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1224 120),(R u100 Z2264 100),Z3816⟩,⟨(R u78 Z492 78),Z1496,(R Z2592 u122 122),Z4020⟩,⟨(R u78 Z817 78),(R u100 Z1752 100),(R u120 Z2893 120),Z4133⟩,⟨Z1033,(R u101 Z1988 101),Z3319,Z1033⟩⟩,⟨⟨(R u100 Z176 100),Z1288,(R u110 Z2367 110),Z3908⟩,⟨Z566,Z1541,Z2644,Z4041⟩,⟨Z896,Z1808,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4157⟩,⟨(R u85 Z1073 85),(R u100 Z2050 100),Z3488,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1140 21),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3599⟩,⟨Z400,(R u91 (R Z1391 u75 75) 91),Z2413,Z3935⟩,⟨(R u110 (R u78 Z704 78) 110),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u100 Z2693 100),Z4084⟩,⟨Z943,(R u37 Z1876 37),(R Z3100 u122 122),Z943⟩⟩,⟨⟨(R u65 Z67 65),Z1196,(R Z2222 u75 75),Z3670⟩,⟨Z462,Z1437,(R u121 Z2516 121),Z4000⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 (R u1 Z1678 1) 37),(R u120 Z2794 120),Z4117⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z139 u75 75),(R u120 Z1228 120),(R u100 Z2269 100),Z3823⟩,⟨(R u78 Z498 78),(R (R Z1524 u14 14) u62 62),Z2607,Z4025⟩,⟨Z823,Z1763,(R u120 Z2906 120),Z4138⟩,⟨Z1039,(R u101 Z1998 101),Z3325,Z1039⟩⟩,⟨⟨Z181,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u110 (R u78 Z2371 78) 110),Z3912⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1545 78),(R u100 Z2676 100),Z4045⟩,⟨Z901,(R u100 Z1846 100),(R u121 Z2938 121),Z901⟩,⟨(R u21 Z1078 21),(R u120 (R u100 Z2056 100) 120),Z3496,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1157 85),(R Z2167 u122 122),Z3632⟩,⟨Z404,(R u91 Z1422 91),(R u79 Z2426 79),Z3982⟩,⟨(R u78 Z718 78),Z1637,(R u37 (R u21 Z2719 21) 37),Z4089⟩,⟨(R u91 Z967 91),(R u101 Z1889 101),(R u63 (R u57 Z3117 57) 63),(R u91 Z967 91)⟩⟩,⟨⟨Z87,(R u120 Z1215 120),(R u100 Z2254 100),Z3692⟩,⟨Z474,(R u21 Z1452 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4006⟩,⟨(R u79 Z808 79),(R u101 (R u65 Z1704 65) 101),Z2806,(R Z4122 u62 62)⟩,⟨Z1017,Z1958,(R u120 Z3305 120),Z1017⟩⟩,⟨⟨Z152,(R u57 Z1245 57),(R u110 (R u101 Z2307 101) 110),Z3868⟩,⟨(R u78 Z503 78),Z1530,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4029⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1787 u36 36),(R u120 Z2910 120),Z4143⟩,⟨(R u21 Z1048 21),Z2020,Z3351,(R u21 Z1048 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1328,(R u110 (R u78 Z2375 78) 110),Z3920⟩,⟨Z605,(R u63 Z1562 63),(R u120 Z2680 120),Z4068⟩,⟨Z920,(R u100 Z1853 100),(R u121 Z2942 121),Z920⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),Z3517,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1168 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3645⟩,⟨(R u1 Z414 1),(R u91 Z1426 91),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3988⟩,⟨(R u79 (R Z773 u75 75) 79),Z1654,(R u101 (R u85 Z2745 85) 101),Z4094⟩,⟨(R u91 Z980 91),(R u101 Z1895 101),(R u121 Z3150 121),(R u91 Z980 91)⟩⟩,⟨⟨(R u1 Z92 1),Z1219,Z2259,Z3756⟩,⟨(R u78 Z486 78),(R u85 Z1487 85),Z2586,(R Z4013 u62 62)⟩,⟨(R u79 Z813 79),(R Z1734 u36 36),(R u120 Z2838 120),Z4127⟩,⟨Z1026,(R u37 Z1969 37),(R u120 Z3310 120),Z1026⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1271 121),(R u110 (R u78 Z2359 78) 110),Z3901⟩,⟨Z521,Z1537,Z2630,Z4036⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1798 100),(R u57 Z2925 57),Z4149⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 (R u100 Z2043 100) 120),Z3415,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1338 u122 122),Z2387,Z3925⟩,⟨(R Z614 u75 75),(R u91 (R u79 Z1585 79) 91),(R u120 (R u100 Z2685 100) 120),Z4072⟩,⟨Z925,(R u100 Z1862 100),(R u121 Z3027 121),Z925⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),Z3525,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1130 21),Z2112,Z3559⟩,⟨(R Z349 u69 69),(R u91 (R Z1388 u75 75) 91),(R Z2404 u15 15),Z3932⟩,⟨(R u79 (R u78 Z647 78) 79),Z1609,(R u120 (R u100 Z2690 100) 120),Z4081⟩,⟨Z931,(R u100 Z1869 100),(R u121 (R u91 Z3041 91) 121),Z931⟩⟩,⟨⟨(R u65 Z63 65),Z1187,(R Z2219 u75 75),Z3665⟩,⟨(R u65 Z450 65),Z1431,Z2488,Z3997⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120),Z4114⟩,⟨Z995,Z1905,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z995⟩⟩,⟨⟨(R u65 Z118 65),Z1225,Z2265,Z3817⟩,⟨Z495,Z1500,(R Z2593 u122 122),Z4021⟩,⟨(R u78 Z819 78),(R u100 Z1753 100),(R u120 Z2894 120),Z4134⟩,⟨Z1036,(R u101 Z1995 101),Z3321,Z1036⟩⟩,⟨⟨(R u100 Z177 100),Z1294,(R u110 (R u78 Z2368 78) 110),Z3909⟩,⟨Z567,(R u78 Z1542 78),Z2645,Z4042⟩,⟨Z898,Z1809,(R u121 Z2935 121),(R Z4158 u62 62)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2053 120),Z3491,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3602⟩,⟨Z401,(R u91 (R Z1392 u75 75) 91),(R u79 Z2415 79),Z3937⟩,⟨(R u110 (R u78 Z706 78) 110),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2700,Z4086⟩,⟨Z946,(R u37 Z1879 37),(R Z3102 u122 122),Z946⟩⟩,⟨⟨(R u65 Z69 65),Z1199,Z2250,Z3689⟩,⟨Z463,Z1446,Z2541,Z4001⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 (R u65 Z1692 65) 101),(R u120 Z2795 120),Z4118⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u110 (R u101 Z1933 101) 110),(R u120 Z3301 120),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z141,Z1229,(R u37 Z2290 37),Z3825⟩,⟨Z499,(R (R Z1525 u14 14) u62 62),Z2610,Z4026⟩,⟨Z830,Z1765,(R u120 Z2907 120),(R Z4139 u62 62)⟩,⟨Z1040,(R u101 Z1999 101),Z3326,Z1040⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 Z2372 110),Z3913⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1546 78),Z2677,(R Z4048 u62 62)⟩,⟨Z904,(R u100 Z1847 100),(R u121 Z2939 121),Z904⟩,⟨(R u21 Z1080 21),(R u120 Z2057 120),Z3500,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1159 85),Z2170,Z3633⟩,⟨Z405,(R u91 Z1423 91),(R Z2429 u127 127),Z3983⟩,⟨(R u79 Z770 79),Z1639,(R u37 (R u21 Z2720 21) 37),Z4091⟩,⟨(R u91 Z970 91),(R u101 Z1890 101),(R u63 (R u57 Z3118 57) 63),(R u91 Z970 91)⟩⟩,⟨⟨Z88,Z1216,Z2256,Z3694⟩,⟨Z475,(R u21 Z1458 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4007⟩,⟨(R u79 Z809 79),Z1712,(R u63 Z2823 63),Z4124⟩,⟨Z1020,(R u37 Z1959 37),Z3306,Z1020⟩⟩,⟨⟨Z155,(R Z1256 u27 27),(R u101 Z2317 101),Z3895⟩,⟨(R u78 Z504 78),(R u78 Z1532 78),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4031⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1788 u36 36),(R u120 Z2911 120),Z4145⟩,⟨(R u21 Z1049 21),Z2026,Z3352,(R u21 Z1049 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1331,Z2382,Z3921⟩,⟨Z611,(R u91 Z1580 91),(R u100 Z2681 100),Z4069⟩,⟨Z922,(R u100 Z1855 100),(R u121 Z2943 121),Z922⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),Z3519,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3649⟩,⟨(R u1 Z420 1),(R u91 Z1427 91),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3990⟩,⟨(R u79 (R Z775 u75 75) 79),Z1655,(R u101 (R u85 Z2746 85) 101),Z4097⟩,⟨(R u91 Z982 91),(R u101 Z1896 101),(R Z3206 u122 122),(R u91 Z982 91)⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1221 120),(R u100 Z2260 100),Z3774⟩,⟨Z488,(R u85 Z1488 85),(R Z2588 u122 122),(R Z4014 u62 62)⟩,⟨(R u78 Z814 78),(R Z1735 u36 36),(R u120 Z2839 120),Z4128⟩,⟨Z1027,(R u37 Z1972 37),(R Z3313 u127 127),Z1027⟩⟩,⟨⟨Z172,(R u121 (R u91 Z1274 91) 121),(R u110 Z2361 110),Z3903⟩,⟨(R (R Z533 u15 15) u27 27),(R u78 Z1538 78),Z2639,Z4037⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1799 100),(R u57 Z2926 57),Z4151⟩,⟨(R u85 Z1060 85),(R u100 Z2044 100),Z3424,(R u85 Z1060 85)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1339 u122 122),(R u63 Z2388 63),Z3927⟩,⟨(R Z615 u75 75),(R u79 Z1587 79),(R u120 Z2686 120),Z4073⟩,⟨Z926,(R u100 Z1864 100),(R u121 Z3028 121),Z926⟩,⟨(R u85 Z1108 85),(R u121 Z2100 121),Z3545,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1131 21),Z2117,Z3560⟩,⟨Z385,(R u91 Z1389 91),Z2409,Z3933⟩,⟨(R u79 (R u78 Z648 78) 79),Z1614,(R u120 Z2691 120),Z4082⟩,⟨Z932,(R u100 Z1870 100),Z3052,Z932⟩⟩,⟨⟨(R u65 Z64 65),Z1190,(R Z2220 u75 75),Z3666⟩,⟨(R Z455 u75 75),Z1432,(R u57 Z2490 57),Z3998⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120),Z4115⟩,⟨Z1001,(R u37 Z1906 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z1001⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1226 120),(R u100 Z2266 100),Z3820⟩,⟨(R u78 Z496 78),Z1501,Z2594,Z4023⟩,⟨Z821,(R u100 Z1754 100),(R u120 Z2903 120),Z4135⟩,⟨Z1037,(R u101 Z1996 101),Z3322,Z1037⟩⟩,⟨⟨Z178,Z1305,(R u110 Z2369 110),Z3910⟩,⟨Z570,(R u78 Z1543 78),(R u120 Z2674 120),Z4043⟩,⟨Z899,Z1811,(R u121 Z2936 121),(R Z4159 u62 62)⟩,⟨Z1076,(R u120 (R u100 Z2054 100) 120),Z3493,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1144 21),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3604⟩,⟨Z402,(R u91 (R Z1393 u75 75) 91),(R u79 Z2417 79),(R Z3938 u62 62)⟩,⟨(R u110 (R u78 Z707 78) 110),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4087⟩,⟨(R Z957 u27 27),(R u37 Z1880 37),(R Z3104 u122 122),(R Z957 u27 27)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1206 u56 56),(R u100 Z2251 100),Z3690⟩,⟨Z469,Z1447,Z2560,Z4002⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 (R u65 Z1698 65) 101),Z2797,Z4119⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u110 (R u101 Z1936 101) 110),Z3302,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z146,Z1235,(R (R Z2299 u46 46) u173 173),Z3854⟩,⟨Z501,Z1527,Z2613,Z4027⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,(R u120 Z2908 120),Z4141⟩,⟨(R u21 Z1044 21),Z2009,Z3327,(R u21 Z1044 21)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u110 (R u78 Z2373 78) 110),Z3915⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1553,(R u120 Z2678 120),Z4065⟩,⟨Z906,(R u100 Z1849 100),(R u121 Z2940 121),Z906⟩,⟨(R u21 Z1081 21),Z2064,Z3501,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1166 85),Z2188,Z3635⟩,⟨Z406,(R u91 Z1424 91),Z2435,Z3984⟩,⟨(R u79 (R Z771 u75 75) 79),Z1642,(R u101 (R u85 Z2736 85) 101),Z4092⟩,⟨(R u91 Z971 91),(R u101 Z1892 101),(R u121 Z3137 121),(R u91 Z971 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1217 120),(R u100 Z2257 100),Z3696⟩,⟨Z479,(R u21 Z1464 21),(R (R Z2566 u58 58) u178 178),Z4008⟩,⟨(R u79 Z810 79),Z1729,(R u63 Z2824 63),Z4125⟩,⟨Z1021,(R u37 Z1960 37),(R u120 Z3307 120),Z1021⟩⟩,⟨⟨Z158,(R u121 (R u91 Z1265 91) 121),(R u101 Z2320 101),Z3898⟩,⟨Z505,Z1533,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4032 u62 62)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1796 100),(R u57 Z2923 57),(R Z4146 u62 62)⟩,⟨(R u21 Z1052 21),(R (R Z2034 u36 36) u56 56),Z3357,(R u21 Z1052 21)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1336 u122 122),Z2383,Z3922⟩,⟨(R Z612 u75 75),(R u79 Z1582 79),(R u100 Z2683 100),Z4070⟩,⟨Z923,(R u100 Z1857 100),(R u121 Z2944 121),Z923⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),Z3521,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3651⟩,⟨(R u1 Z421 1),(R u91 Z1428 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3992⟩,⟨(R u79 (R Z776 u75 75) 79),Z1656,Z2753,Z4098⟩,⟨Z985,(R u101 Z1898 101),(R u63 Z3225 63),Z985⟩⟩,⟨⟨(R u1 Z103 1),Z1222,Z2262,Z3810⟩,⟨Z489,(R u85 Z1490 85),(R Z2589 u122 122),Z4017⟩,⟨(R u78 Z815 78),(R u100 Z1750 100),(R Z2858 u127 127),Z4130⟩,⟨Z1028,(R u101 Z1986 101),Z3317,Z1028⟩⟩,⟨⟨(R u100 Z174 100),(R u121 (R u91 Z1277 91) 121),(R u110 (R u78 Z2362 78) 110),Z3905⟩,⟨(R (R Z538 u15 15) u27 27),Z1539,Z2641,Z4039⟩,⟨Z883,(R u100 Z1800 100),(R u57 Z2927 57),(R Z4152 u62 62)⟩,⟨(R u85 Z1064 85),(R u120 Z2047 120),Z3427,(R u85 Z1064 85)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1340 u122 122),(R u63 Z2390 63),Z3929⟩,⟨(R Z616 u75 75),(R u91 (R u79 Z1591 79) 91),(R u100 Z2687 100),Z4074⟩,⟨Z927,(R u100 Z1865 100),(R u121 (R u91 Z3029 91) 121),Z927⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),Z3546,(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
