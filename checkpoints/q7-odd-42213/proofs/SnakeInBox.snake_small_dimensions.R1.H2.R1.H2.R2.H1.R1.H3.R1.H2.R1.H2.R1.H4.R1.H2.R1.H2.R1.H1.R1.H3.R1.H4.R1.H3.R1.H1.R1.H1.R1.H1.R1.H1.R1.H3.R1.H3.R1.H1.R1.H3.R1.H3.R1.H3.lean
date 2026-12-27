import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 846776247694688404) (lf 130307766132933) (lf 3539297)) (node (lf 6493974569610265067656) (lf 98531217821735768159698950) (lf 69826438291503) (lf 138548935098396)) (node (lf 10478164982626875768844) (lf 123709085573265) (lf 9372081034554964132026) (lf 16644735060)) (node (lf 10994736881380318609442) (lf 53332555767885) (lf 3375401) (lf 10994736881380318609442))) (node (node (lf 9463472261) (lf 139100906021021) (lf 9076870068535266394278) (lf 3342701)) (node (lf 29139004465171) (lf 876621) (lf 1657386792661942320) (lf 16912769148)) (node (lf 855771900466610318) (lf 14295916691) (lf 2089087) (lf 131956697071716)) (node (lf 15906218125) (lf 139103053766813) (lf 3506485) (lf 15906218125))) (node (node (lf 11208302727) (lf 4228259873) (lf 1007723) (lf 3187075)) (node (lf 117110136348821) (lf 14027432133) (lf 2056439) (lf 16644472884)) (node (lf 811043) (lf 1761367) (lf 141304224751857) (lf 16913465468)) (node (lf 16040452239) (lf 15101255887) (lf 3490121) (lf 16040452239))) (node (node (lf 86321394720901) (lf 6778691653) (lf 132507057823949) (lf 85771570872336)) (node (lf 1777815) (lf 1712335) (lf 16577781975) (lf 14228676692)) (node (lf 56628003282983) (lf 16711885013) (lf 3350935) (lf 56628003282983)) (node (lf 797232803100295312) (lf 193520556802080) (lf 3539285) (lf 797232803100295312)))) (node (node (node (lf 1597573) (lf 1499305) (lf 1044961022799544484) (lf 3424613)) (node (lf 7674638256168252850312) (lf 1035945575865442498) (lf 132507192058031) (lf 1490979)) (node (lf 121508719763613) (lf 132505178579089) (lf 208915598884972) (lf 131955757547606)) (node (lf 1925295) (lf 53332555702301) (lf 3506473) (lf 1925295))) (node (node (lf 13221601413) (lf 1135011022429913260) (lf 9076870067985174806694) (lf 3342703)) (node (lf 46732801122309) (lf 1695949) (lf 141303419314353) (lf 11274838056)) (node (lf 6509830161) (lf 1744981) (lf 210015244632126) (lf 15435915366)) (node (lf 7449485359) (lf 139103322218701) (lf 3375425) (lf 7449485359))) (node (node (lf 11208417415) (lf 21475229728) (lf 2056427) (lf 3416479)) (node (lf 12282159251) (lf 15906480325) (lf 2056419) (lf 14228570196)) (node (lf 1859747) (lf 188022327394326) (lf 1157564759124410608) (lf 1859747)) (node (lf 3288703017) (lf 2089185) (lf 3244363) (lf 3288703017))) (node (node (lf 95118293049477) (lf 117111747289221) (lf 139104127590573) (lf 138548129792016)) (node (lf 1777825) (lf 1958095) (lf 17249018089) (lf 15436636262)) (node (lf 127005875364007) (lf 16846135515) (lf 3547567) (lf 127005875364007)) (node (lf 3959857203) (lf 17248821457) (lf 3473751) (lf 3959857203)))) (node (node (node (lf 1335443) (lf 2039977) (lf 1612349146651181126) (lf 3359079)) (node (lf 3422724115) (lf 5436399625) (lf 131407143362735) (lf 14362632278)) (node (lf 8117414157133615939732) (lf 1728595) (lf 139105067049149) (lf 15772418144)) (node (lf 7315234853) (lf 68725718556701) (lf 3244331) (lf 7315234853))) (node (node (lf 7231862348606289805445) (lf 1432213954964701230) (lf 136905372803301) (lf 3457393)) (node (lf 117108525670547) (lf 1794255) (lf 9445818463007429755056) (lf 126455112319016)) (node (lf 1319057) (lf 1531270608053633044) (lf 141304358953199) (lf 16107044971)) (node (lf 11879702695) (lf 121510330736797) (lf 3506497) (lf 11879702695))) (node (node (lf 1122313) (lf 811075) (lf 68727060930637) (lf 3539325)) (node (lf 1761431) (lf 8707854109071898083468) (lf 1859763) (lf 15436529766)) (node (lf 55528894308389) (lf 123709622509781) (lf 3162371) (lf 55528894308389)) (node (lf 7583703081) (lf 17114521807) (lf 3359055) (lf 7583703081))) (node (node (lf 9731956871) (lf 1026932878448541828) (lf 9298240007368015970476) (lf 116558702215196)) (node (lf 10537361555) (lf 7583965263) (lf 8523849851) (lf 2031811)) (node (lf 1384489) (lf 14698569883) (lf 3227927) (lf 1384489)) (node (lf 12550824083) (lf 106993846205060452603936802) (lf 3342685) (lf 12550824083)))) (node (node (node (lf 1409359877) (lf 12685107355) (lf 128108608413863) (lf 3539303)) (node (lf 12013756563) (lf 180324605132808) (lf 1974385) (lf 1925283)) (node (lf 1319067) (lf 6107619411) (lf 1153060609606910140) (lf 139653010145376)) (node (lf 12684992677) (lf 139103322218715) (lf 3375413) (lf 12684992677))) (node (node (lf 4764803079) (lf 12819292335) (lf 1117024664621449384) (lf 3359091)) (node (lf 14295474325) (lf 6241787981) (lf 811091) (lf 139649252048936)) (node (lf 15100813469) (lf 990910679573217428) (lf 141304359002353) (lf 17046683755)) (node (lf 11745419407) (lf 9298167940976811278492) (lf 3375433) (lf 11745419407))) (node (node (lf 9731907719) (lf 1859779) (lf 110016382146554406048989228) (lf 3441023)) (node (lf 12282159251) (lf 7449731143) (lf 16712130791) (lf 2031798)) (node (lf 125906229436549) (lf 15101272279) (lf 3252619) (lf 125906229436549)) (node (lf 132503030849681) (lf 1144037465285902542) (lf 3391829) (lf 132503030849681))) (node (node (lf 11745222791) (lf 6912925767) (lf 62129856897071) (lf 126454307012636)) (node (lf 14698111123) (lf 7584096337) (lf 8523833403) (lf 17047249022)) (node (lf 1333091880732508168) (lf 53332555816989) (lf 3211559) (lf 1333091880732508168)) (node (lf 169328347856932) (lf 1603340847750594628) (lf 3440993) (lf 169328347856932))))) (node (node (node (node (lf 1106053) (lf 12282290327) (lf 130307497435301) (lf 3228003)) (node (lf 7674566190327676371080) (lf 127008023109831) (lf 110620845065368920025317422) (lf 139648446742556)) (node (lf 103914386186389) (lf 132505178595473) (lf 2072701) (lf 138552693194836)) (node (lf 1433773) (lf 68725987057749) (lf 3408169) (lf 1433773))) (node (node (lf 11074084997) (lf 139100905971869) (lf 8781695141208057757862) (lf 3211631)) (node (lf 46732801122323) (lf 745551) (lf 1657386792527724592) (lf 17046986878)) (node (lf 1318945) (lf 14698602707) (lf 210015244730478) (lf 16644866148)) (node (lf 1433647) (lf 123709890928845) (lf 3522869) (lf 1433647))) (node (node (lf 13355786375) (lf 21475344432) (lf 1941739) (lf 3219847)) (node (lf 1237015) (lf 14832771277) (lf 2023651) (lf 139650057355316)) (node (lf 1351843) (lf 188022327492678) (lf 141304224751841) (lf 17047683198)) (node (lf 8781505959783715618958) (lf 1843415) (lf 3539273) (lf 8781505959783715618958))) (node (node (lf 95118293082253) (lf 5704818693) (lf 139104396091597) (lf 12214992912)) (node (lf 1319061) (lf 1695943) (lf 16577781943) (lf 14362894422)) (node (lf 56627600613383) (lf 16711950553) (lf 3416479) (lf 56627600613383)) (node (lf 1080961229026295952) (lf 193520556703776) (lf 3359063) (lf 1080961229026295952)))) (node (node (node (lf 1204359) (lf 2039991) (lf 1062975421309026468) (lf 3457381)) (node (lf 7674638256168252833928) (lf 963883583311200390) (lf 140203907735727) (lf 1491107)) (node (lf 121508719730829) (lf 132506252353681) (lf 208915598884956) (lf 16644751446)) (node (lf 1053944579064430754) (lf 68725987057693) (lf 3522857) (lf 1053944579064430754))) (node (node (lf 11074183301) (lf 1564735) (lf 132506789404901) (lf 3375473)) (node (lf 10182981046450943836164) (lf 1679555) (lf 9445818464107210014928) (lf 13087604776)) (node (lf 1319069) (lf 51132995510293) (lf 1720444884832075838) (lf 131956831289446)) (node (lf 4228243495) (lf 123709890863261) (lf 3408193) (lf 4228243495))) (node (node (lf 13355901063) (lf 565315) (lf 1941613) (lf 3441021)) (node (lf 14429642899) (lf 13758931085) (lf 2056403) (lf 14362787926)) (node (lf 1351717) (lf 14430134471) (lf 1157564759124410592) (lf 1351717)) (node (lf 62125695672361) (lf 17114554583) (lf 3260747) (lf 62125695672361))) (node (node (lf 112711552966797) (lf 125907840311429) (lf 130307497500845) (lf 139647641436176)) (node (lf 1777801) (lf 1695887) (lf 17249018073) (lf 16107044931)) (node (lf 127005875298439) (lf 1794259) (lf 3383707) (lf 127005875298439)) (node (lf 3557187603) (lf 9445746396616225063072) (lf 3490135) (lf 3557187603)))) (node (node (node (lf 1597587) (lf 136351657132200) (lf 1612349146651181094) (lf 3408231)) (node (lf 12013707411) (lf 5436383241) (lf 8855513644349823500462) (lf 15033720928)) (node (lf 8117414157133615939724) (lf 5839167571) (lf 141304224653533) (lf 131956428636256)) (node (lf 11879686309) (lf 68725718491165) (lf 3260715) (lf 11879686309))) (node (node (lf 1105927) (lf 12819325111) (lf 136905372803241) (lf 3482023)) (node (lf 117110136283283) (lf 1794243) (lf 1007715) (lf 11275165736)) (node (lf 1843361) (lf 12544200348022960848916) (lf 17249067247) (lf 16108052592)) (node (lf 12819243183) (lf 139103053717661) (lf 3522881) (lf 12819243183))) (node (node (lf 2751537159) (lf 1614019) (lf 68727060930605) (lf 3359103)) (node (lf 12282159239) (lf 1695823) (lf 1728691) (lf 1491051)) (node (lf 55528088969221) (lf 136903762043093) (lf 3187075) (lf 55528088969221)) (node (lf 62125695639569) (lf 1761487) (lf 3178833) (lf 62125695639569))) (node (node (lf 96216999387271) (lf 1630279) (lf 1957999) (lf 117658213859356)) (node (lf 12550643867) (lf 62128917192783) (lf 8389615707) (lf 16912449603)) (node (lf 22542605918217) (lf 1810525) (lf 3293463) (lf 22542605918217)) (node (lf 6863008549520194945170) (lf 15504023779) (lf 3318163) (lf 6863008549520194945170)))) (node (node (node (lf 2483134469) (lf 12550824091) (lf 127008828350631) (lf 3178861)) (node (lf 14161240211) (lf 180325276237832) (lf 62129856946225) (lf 16107462768)) (node (lf 10403111055) (lf 5839151123) (lf 1153060609606779068) (lf 126459138850916)) (node (lf 11611185293) (lf 123709890977949) (lf 3391797) (lf 11611185293))) (node (node (lf 2617434119) (lf 140200551833775) (lf 893035) (lf 3391859)) (node (lf 14295408773) (lf 7315529805) (lf 811059) (lf 12215287860)) (node (lf 123705863938193) (lf 972894631594852500) (lf 141304359002337) (lf 16644964464)) (node (lf 16040452263) (lf 15101288663) (lf 3408201) (lf 16040452263))) (node (node (lf 9731907717) (lf 1613893) (lf 110016824881924623630434348) (lf 3473791)) (node (lf 12282159239) (lf 5302181903) (lf 16712130775) (lf 16912924796)) (node (lf 6641602578041397330052) (lf 16711885015) (lf 3293443) (lf 6641602578041397330052)) (node (lf 97318390276241) (lf 1843297) (lf 3424597) (lf 97318390276241))) (node (node (lf 13892968591) (lf 5839052807) (lf 69826572574799) (lf 10469859356)) (node (lf 981886983818403986) (lf 6510223377) (lf 17114833147) (lf 126458065109076)) (node (lf 1333091880732491784) (lf 68725718605909) (lf 3227943) (lf 1333091880732491784)) (node (lf 169328347856916) (lf 1603340847750594596) (lf 3473761) (lf 169328347856916))))) (node (node (node (node (lf 1204357) (lf 9076653868811560468630) (lf 1062977070778040516) (lf 3375461)) (node (lf 7674638247921714299016) (lf 127007486173319) (lf 140203907735783) (lf 11275624488)) (node (lf 103914386186381) (lf 132506252353741) (lf 68727732019293) (lf 139652204838996)) (node (lf 1532077) (lf 53332555767837) (lf 3424553) (lf 1532077))) (node (node (lf 13221568645) (lf 139100905906333) (lf 9076843046387410583718) (lf 3244399)) (node (lf 29139004465157) (lf 876635) (lf 132507192107241) (lf 98967321215016)) (node (lf 2214830097) (lf 14430134419) (lf 1720444884832075838) (lf 138553766936676)) (node (lf 3288719399) (lf 139103322218709) (lf 3277119) (lf 3288719399))) (node (node (lf 11208351879) (lf 21475344416) (lf 1958123) (lf 3375485)) (node (lf 152833659912198) (lf 15906513101) (lf 2023635) (lf 1491011)) (node (lf 1368227) (lf 188022327492630) (lf 141304224686305) (lf 139654889193596)) (node (lf 1450033) (lf 17114603727) (lf 3162443) (lf 1450033))) (node (node (lf 112710479126669) (lf 6778560517) (lf 139104396091565) (lf 131951059927056)) (node (lf 1220745) (lf 16040714439) (lf 16577650871) (lf 15033983072)) (node (lf 10847144907794593103878) (lf 1117015867454570708) (lf 3449251) (lf 10847144907794593103878)) (node (lf 1080961228892078224) (lf 1585320401323032608) (lf 3408215) (lf 1080961228892078224)))) (node (node (node (lf 1335431) (lf 1482921) (lf 1062977070777794724) (lf 3506533)) (node (lf 1204243) (lf 1035941177349128326) (lf 140203773452495) (lf 1597603)) (node (lf 6936696433977169445004) (lf 1080987069898670284) (lf 208915598770268) (lf 125359358771296)) (node (lf 1417261) (lf 68725718556749) (lf 3162411) (lf 1417261))) (node (node (lf 13221666949) (lf 8523341883) (lf 136904835916005) (lf 3408241)) (node (lf 10537312403) (lf 1794253) (lf 8892402629997261095088) (lf 123156577386536)) (node (lf 10805813393) (lf 1531274456545771588) (lf 141304358985967) (lf 16644882534)) (node (lf 7449468967) (lf 139103322218653) (lf 3440961) (lf 7449468967))) (node (node (lf 13356032135) (lf 581699) (lf 68727060930661) (lf 3473789)) (node (lf 1237127) (lf 15906611405) (lf 2056371) (lf 15033876576)) (node (lf 29140078370853) (lf 14430036119) (lf 1157564759124345056) (lf 29140078370853)) (node (lf 7583703085) (lf 1794263) (lf 3293515) (lf 7583703085))) (node (node (lf 918828891648401540) (lf 125908377182341) (lf 139104127393965) (lf 92369446043676)) (node (lf 972865490509791368) (lf 1712209) (lf 1153058410315186392) (lf 16107724912)) (node (lf 6715398561535624495238) (lf 2056411) (lf 3178773) (lf 6715398561535624495238)) (node (lf 12550856883) (lf 1859683) (lf 3539287) (lf 12550856883)))) (node (node (node (lf 873787397950718084) (lf 12819341499) (lf 1612345298024710182) (lf 3424615)) (node (lf 14161191059) (lf 180325276237892) (lf 9372026984762365821102) (lf 15302156388)) (node (lf 8117414155484147122316) (lf 6107603027) (lf 141304224653501) (lf 16644833376)) (node (lf 12685025453) (lf 105181121531399715726917660) (lf 3309867) (lf 12685025453))) (node (node (lf 1543577607) (lf 140200551866551) (lf 1080992019110461608) (lf 3506545)) (node (lf 10537312389) (lf 1053962173398220994) (lf 1007699) (lf 131952670539816)) (node (lf 15100813457) (lf 1531274456545656852) (lf 9445881521099734106302) (lf 2031723)) (node (lf 16040468655) (lf 139103053652125) (lf 3547567) (lf 16040468655))) (node (node (lf 2751537157) (lf 1630403) (lf 68726792429645) (lf 3383707)) (node (lf 14429642887) (lf 5436465223) (lf 1126035161941164210) (lf 1925302)) (node (lf 55528894341157) (lf 14564384981) (lf 3195139) (lf 55528894341157)) (node (lf 7583703057) (lf 2089175) (lf 3342673) (lf 7583703057))) (node (node (lf 11745239183) (lf 5839118407) (lf 69826572574823) (lf 123155772080156)) (node (lf 14698127515) (lf 6510223437) (lf 8389615675) (lf 16913031292)) (node (lf 1333091880732508196) (lf 53332555817045) (lf 3391773) (lf 1333091880732508196)) (node (lf 1482805) (lf 8634112179769926238370) (lf 3375457) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 16845856923) (lf 131407143297191) (lf 3244397)) (node (lf 7748434236364146507923) (lf 180325276221448) (lf 1657386792662171728) (lf 2031651)) (node (lf 1269903) (lf 14430150867) (lf 1139548160517701820) (lf 15301697636)) (node (lf 15906218149) (lf 139103053766869) (lf 3424565) (lf 15906218149))) (node (node (lf 4764917767) (lf 17114325175) (lf 909419) (lf 3252619)) (node (lf 14295670933) (lf 6241755205) (lf 679987) (lf 13087703092)) (node (lf 15100813457) (lf 990909030104334484) (lf 141304358969585) (lf 138554572243056)) (node (lf 12819226767) (lf 17114603739) (lf 3424585) (lf 12819226767))) (node (node (lf 11342585993) (lf 5704884293) (lf 110016824868412175078228012) (lf 3506559)) (node (lf 14429642887) (lf 7449731087) (lf 17114783975) (lf 17047142526)) (node (lf 8412526040113757855906) (lf 136904298930389) (lf 3318163) (lf 8412526040113757855906)) (node (lf 132503030833297) (lf 53332555735073) (lf 3473749) (lf 132503030833297))) (node (node (lf 927837190414786694) (lf 6912794631) (lf 69826572574767) (lf 131951865233436)) (node (lf 1286173) (lf 7583965201) (lf 16980599003) (lf 14227955796)) (node (lf 97318121824393) (lf 51133398294557) (lf 3309863) (lf 97318121824393)) (node (lf 1387137825643986964) (lf 1603336999258325028) (lf 3490145) (lf 1387137825643986964))))) (node (node (node (node (lf 1335429) (lf 1499317) (lf 1062977070778040484) (lf 3391845)) (node (lf 7674638256168252850316) (lf 127008023044231) (lf 132507192058063) (lf 12080930868)) (node (lf 103914654638229) (lf 123709085556881) (lf 1711436586065690716) (lf 15772336214)) (node (lf 1532079) (lf 68725987057741) (lf 3457321) (lf 1532079))) (node (node (lf 11074117765) (lf 851282596235411612) (lf 9076870068535266164902) (lf 3285391)) (node (lf 46732801187861) (lf 12175328519692063703106) (lf 141303419363565) (lf 12215189544)) (node (lf 6509830173) (lf 8043744303020015894674) (lf 210015244730430) (lf 139653278580836)) (node (lf 4228259887) (lf 123709890928797) (lf 3350935) (lf 4228259887))) (node (node (lf 13355835527) (lf 175926021586976) (lf 1925347) (lf 3391869)) (node (lf 1237139) (lf 14832738501) (lf 2023603) (lf 1597622)) (node (lf 1466531) (lf 1540278906820018198) (lf 141303956250849) (lf 1466531)) (node (lf 3288719401) (lf 1843407) (lf 3195211) (lf 3288719401))) (node (node (lf 112711552868493) (lf 125908377247941) (lf 139104127590605) (lf 16644177936)) (node (lf 1777813) (lf 13893165199) (lf 16712130777) (lf 15302418532)) (node (lf 100617059360903) (lf 1810651) (lf 3514795) (lf 100617059360903)) (node (lf 1466419) (lf 17248821465) (lf 3424599) (lf 1466419)))) (node (node (node (lf 1597575) (lf 2039989) (lf 1892455) (lf 3539301)) (node (lf 1543675923) (lf 5436399685) (lf 140203773452463) (lf 14228414548)) (node (lf 8117288054694580748428) (lf 1080978823360118928) (lf 141304224768237) (lf 126458870415456)) (node (lf 7315267629) (lf 51132995575837) (lf 3195179) (lf 7315267629))) (node (node (lf 13221798021) (lf 8523341871) (lf 136905372803303) (lf 3441009)) (node (lf 14295408787) (lf 1695939) (lf 9445818464107209818288) (lf 125355600674856)) (node (lf 15100813469) (lf 1531274456545771540) (lf 17249067259) (lf 139653412798566)) (node (lf 7449600047) (lf 139103053717709) (lf 3473729) (lf 7449600047))) (node (node (lf 7305658333200028598407) (lf 680003) (lf 62129722662957) (lf 3506557)) (node (lf 1499287) (lf 15906480269) (lf 1859795) (lf 15302312036)) (node (lf 29139809902597) (lf 9076770979996205891734) (lf 1157564758855909600) (lf 29139809902597)) (node (lf 3288670225) (lf 2089179) (lf 3342667) (lf 3288670225))) (node (node (lf 918828892453707908) (lf 954875284410613892) (lf 8855504637150434525356) (lf 12215091228)) (node (lf 1269787) (lf 6510223439) (lf 2056315) (lf 2031683)) (node (lf 8486285992611741450374) (lf 1794203) (lf 3211543) (lf 8486285992611741450374)) (node (lf 12282388627) (lf 6913040483) (lf 3277149) (lf 12282388627)))) (node (node (node (lf 1089541) (lf 12685107379) (lf 128108608643271) (lf 3457383)) (node (lf 12013723795) (lf 1477224662940811272) (lf 9372022478413690945710) (lf 15436374118)) (node (lf 8117414157133615890572) (lf 5704933395) (lf 1153060609606910172) (lf 138553498501216)) (node (lf 11879686285) (lf 123709890978005) (lf 3326251) (lf 11879686285))) (node (node (lf 2617319431) (lf 17114325179) (lf 1117020816129425576) (lf 3539313)) (node (lf 12147990677) (lf 1679437) (lf 1007667) (lf 16644374568)) (node (lf 10805813393) (lf 990910679573217476) (lf 141304359002361) (lf 2031851)) (node (lf 12819226791) (lf 8265136760400524181660) (lf 3342663) (lf 12819226791))) (node (node (lf 2751602697) (lf 1728707) (lf 68726792429613) (lf 3408255)) (node (lf 14429905047) (lf 7449747535) (lf 17114800375) (lf 16107618416)) (node (lf 125905692565637) (lf 136904298930391) (lf 3227907) (lf 125905692565637)) (node (lf 97318524493969) (lf 2089167) (lf 3375445) (lf 97318524493969))) (node (node (lf 13892722831) (lf 6912860231) (lf 62129856897103) (lf 125354795368476)) (node (lf 12550627475) (lf 62128917192781) (lf 8523833435) (lf 17046683715)) (node (lf 1333088032240467976) (lf 68725987057755) (lf 3490077) (lf 1333088032240467976)) (node (lf 29140480991253) (lf 1876069) (lf 3408225) (lf 29140480991253)))) (node (node (node (lf 4630683653) (lf 9224227824150620029082) (lf 9076870068535266394310) (lf 3309933)) (node (lf 1220629) (lf 647245) (lf 1657386792662171696) (lf 2031779)) (node (lf 1564827) (lf 14698586323) (lf 1153060608667254972) (lf 15772450916)) (node (lf 15906349229) (lf 121510733455517) (lf 3473717) (lf 15906349229))) (node (node (lf 4765048839) (lf 17114325167) (lf 876643) (lf 3449251)) (node (lf 117108525670533) (lf 7315497029) (lf 1666398938913718322) (lf 123157382692916)) (node (lf 319523) (lf 990910679573102740) (lf 141304358969569) (lf 139654083887216)) (node (lf 16040583343) (lf 1843419) (lf 3457353) (lf 16040583343))) (node (node (lf 1155085) (lf 6778626117) (lf 139104396091621) (lf 3539327)) (node (lf 14429905047) (lf 12322920481182758518798) (lf 17114783927) (lf 14227767363)) (node (lf 1368103) (lf 15101272277) (lf 3326211) (lf 1368103)) (node (lf 132503030800529) (lf 193520556802128) (lf 3490133) (lf 132503030800529))) (node (node (lf 79724190736521) (lf 56630687883271) (lf 69826438291535) (lf 16644276252)) (node (lf 10477894764999764770828) (lf 101553901350691461298487312) (lf 16980598971) (lf 131955623329876)) (node (lf 483373) (lf 68725718605853) (lf 3326247) (lf 483373)) (node (lf 169328347742228) (lf 1603340847750348836) (lf 3514795) (lf 169328347742228))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e23a3c2790685 0x13c429347498c7e 0x1d3618983448e97 0x1d3e0cc819b0219) (w 0x1d4628384b50659 0x181a3a9c4b50a4d 0x1d5631686078c92 0x16e43abc6550bc5)) (q (w 0x1d6613c82990692 0x17dc3adc6490c8d 0x10823afc5070ebb 0x9c2263c4c709a2) (w 0xcdc19c845f005a 0x1d8618f84fd0a2e 0x1d8e1e383bf0569 0xce23b2c4bd0689))) (q (q (w 0x145a3b3c5170996 0xc4c197476989f6 0x1db632a86528ed7 0x1dbe06380cd0029) (w 0x3ea3b8c75b0c59 0x1da207dc1ef03da 0xfbc20847738a6e 0x15d632485748eeb)) (q (w 0x1dde2f186550bad 0x171a3bcc6490b55 0x13ec28d477b8c86 0x1dfe32a85f48efb) (w 0x1ddc19847818ca6 0x15ac31c84be8f07 0x83410786b68c73 0x1e1629b84ec841b)))) (q (q (q (w 0x17a23c3c63f0b39 0xff23c4c6170c66 0x19242ec478b8972 0x178a3c7c5f70f1b) (w 0x1e461a1877f8efe 0x16c43c9c5ff0bf9 0x166a3cbc3e30f2b 0x18fc2ed47998ef2)) (q (w 0x1e7625a85228f37 0x844360479f8686 0x1462106c20d0d4a 0x19542d446a589f6) (w 0x1e8e29d877c8f43 0x4823d2c56f0189 0x195431547a78256 0x147a3d5c6110f53))) (q (q (w 0x15742b947ad88be 0x15ce2b385768abb 0xa9c2ca85f30b99 0xb743cf45778302) (w 0x15842cb42db85b6 0x12ec1fe42dd8302 0x1e7e111851a8b2f 0x15c23d7c12b01d9)) (q (w 0xecc19c45718c7a 0x1ece324859a8f63 0x1bc634f86f10029 0x1ed610482110db1) (w 0x1ede1da84630a3d 0x1ee62ef85ff0b41 0x17723ddc33103fa 0xff4198860b0c66))))) (q (q (q (q (w 0x1efe3c783e48f7b 0x194a11ac2350315 0x1e6412447a18f42 0x1f0e269833c8f83) (w 0x3b23e2c5ff0bbd 0x195430847c78272 0x146a3e4c6050c23 0x12f419847cb86e6)) (q (w 0x16562ca81808f9b 0x1ab635682110e29 0x12843d4c7a90ca5 0xad23e8c5290f9f) (w 0x1dba3e9c367058e 0x1dbe06886910dc6 0x192a3c3c7870c95 0x1e1c28547d58c7e))) (q (q (w 0x7443e081fe8f0f 0xe2c28547d782a2 0x2bc00a47d989e2 0x1f4c19c47db8176) (w 0x14023e9c7db0676 0x6240c3836d0a5e 0x1f4e18e87d28a5f 0x1f6e105820f0d75)) (q (w 0x191a3eec20b0d91 0x19242c147798ef2 0x7440fc81750b36 0xdbc1ec47df82a2) (w 0x1f8e09082e30fc3 0xe2c3c3c78703f1 0xa9c3bd86228fcb 0x179a3bdc22f0906)))) (q (q (q (w 0xd0c32c85e78c7e 0x1fa631f85bc8fcf 0xf8c14d87eb8bf2 0x1fbe31e85568fdb) (w 0x11c23f8c0010b22 0x1fce2028409033a 0x18bc3fac63f0b09 0x43f785c88fef)) (q (w 0x1d7c1ef47ef854e 0x191c285475f870e 0x1d7428547f98ac6 0x1ff625983fa8ff7) (w 0x1ffe2ec86490b75 0x62a400c467080d 0xff2401c221044a 0x15842af480582a2))) (q (q (w 0x15860f684d48abf 0x1912403c79307bd 0x17fc2f548098eae 0x202e0a881748bd7) (w 0x178c2b586450a15 0xe0c27883130686 0x203627e84d48ad7 0x203e1c280a7065d)) (q (w 0x9123aec75d07c9 0xf82408c3e10f2a 0x1e6412248138f22 0xf8240bc1fb102b) (w 0xb8c14548198ff6 0x9243bc85089037 0x16240e88178903b 0xbe414d85c10ace)))))) (q (q (q (q (q (w 0x20862298508903f 0x16242e0c5ff0b81 0x2096130832c9047 0xcba413c79b0c95) (w 0x192c2ef850b096a 0x16742d085650ace 0x15642ab80008acf 0x15942ed832e8aaf)) (q (w 0x142c0fd864b097a 0x1ddc1a145598ace 0x56a2b2c313065e 0xb74314459d805e) (w 0x20a613086ce8bb7 0x1612415c2bf0a0d 0x15a42c545858e92 0x168e2b485a28b17))) (q (q (w 0x7ea3a4c7f10301 0x1fc625b85678ace 0xa9a2c8c5910301 0x12d428545c98b92) (w 0x158c2ec8647065a 0x18c63198630905b 0x98414a482f8bf6 0x1c9429b87269063)) (q (w 0x14dc29e873c9067 0x1d142a0873e906b 0x7444054835906a 0x17643e681fc906f) (w 0x18da41cc5630b36 0x15a62d984a30ad2 0x7ca2dfc6330b7d 0x1ffc19840998132)))) (q (q (q (w 0x20ee08e80808fff 0x87a41ec061022d 0x12dc293483f81e6 0x154c2a880009083) (w 0x154e2d582488aa3 0x161a2ecc5d90ac6 0xe141f048438c66 0x211e27d8534908b)) (q (w 0xa2a424c3850cdd 0x8b42ed484b84aa 0x148c29381af0906 0x213613684088bb7) (w 0x212a427c15102ed 0x18c0434851809a 0x215625b850a90a7 0x166c323885783f6))) (q (q (w 0x77404345638ac6 0x191e136833e8b37 0x216619081ef09a9 0x216e05880f10139) (w 0x215a42ec4b703f5 0xc3242fc64f0b42 0x4dc040808900ca 0x21863ca83e4861b)) (q (w 0x218e276835b1035 0x21962ff860d07fd 0x20da433c05b0105 0x1b5c17c88311046) (w 0x1674202486982be 0x1022400c4671002 0x7cc002815b04de 0x200415a84fd09aa))))) (q (q (q (q (w 0x9cc1a588690d9e 0x61c0c181f504aa 0x1340a2816d0312 0x5b412a81890fa6) (w 0x13b42a0804d028a 0x1f4c3ee835b0422 0x844026816d0312 0x1a9c0a2825506b6)) (q (w 0x106426c82830422 0x206c10587db0836 0x82c36d804d04aa 0x21a610586da9003) (w 0xc4c1c287bf101d 0x21ae12a881a8f7f 0x29c2b3486d809a 0x205640a81f88acf))) (q (q (w 0x2642b387a70cdd 0xd2c29784d503ce 0x5b40c381b9036e 0x140c02681450422) (w 0x82c365838303ea 0x106c13984d90ad6 0x1f4c364434b9002 0x954145814506b6)) (q (w 0x5b2297c2e3009a 0x82c29781890422 0x6261a5804d028a 0x87610e821b09a9) (w 0xd2e12a834d1035 0xf920c4c189009a 0x16c42ff82fb0bfa 0x1b721a6c1cf0492)))) (q (q (q (w 0x6260c4852f8416 0x219a3bfc77f07bd 0x86411447d380c2 0x20060dc807c8433) (w 0x17f42ff85b10491 0x17f60e782488b63 0x161c28486330c99 0x11343ef8837096e)) (q (w 0x6241ea886c8b0f 0xd8427641898fb6 0x1f7e1ad84ec8bff 0x206e026825510c5) (w 0x62626c84190312 0x206a431c4d909d9 0x1d8a40dc41909b2 0x1674203476384aa))) (q (q (w 0xcfa2cec4710fe6 0xf54145486784b6 0x161c386859d0552 0x9540a2815f0d7e) (w 0x5c438b8711009a 0x5b40c1820f0e26 0x106402681450416 0x14f40b885370836)) (q (w 0x206c297853f0312 0x106618e833a8517 0x1ab220dc3910acd 0x206c297853f0516) (w 0x1954302428b8312 0x161e25d83fa8acf 0x1dac2cec8270a15 0x148a356c0a70722))))))) (q (q (q (q (q (q (w 0xe4419746bf88ea 0x194e2b386528e1b 0x196238bc7cf0a45 0xfcc21247cf8c7e) (w 0x62a40dc4d9085a 0x1f54304486d891e 0x1ddc19747d58a12 0x96c205486f8e9a)) (q (w 0x21ce172849490e3 0x15da43ac19b022d 0x105243bc47f0902 0x18fc31748798972) (w 0x21f631584a090f7 0x9e43b58777068d 0x1d5424f487f8626 0x220625984108eab))) (q (q (w 0x1852304c63f0c11 0x13c438b47cf8f9e 0x185e31986168e2f 0x11cc441c2730851) (w 0x21942ef488582be 0x182e319860a8bbf 0x16f2319c0bb0671 0x1d40e145bd90f6)) (q (w 0x21ee139842490cb 0x442443c25b07f9 0x117c28c488981e6 0x1bfc23a86fa9117) (w 0xff42b385e2911b 0xfbc13c8261068e 0x178e02184248acf 0xa72447c5e50685)))) (q (q (q (w 0xb141f5489185fa 0x2256167806e9127 0xa722afc55f0001 0x8ec11a489780ae) (w 0x12842de829a846b 0xa6211dc2fd08ea 0x16d42d945bd8ffe 0x16d601381168b67)) (q (w 0x1ffe13c83ef0829 0x185244cc4f10a15 0xe9419c46158c7e 0x226e1f9841e8c7f) (w 0x10a2437c31310dd 0x177c196489d88e6 0x227e27885248bbf 0x145c450c4c90815))) (q (q (w 0x11602288009147 0x14020f9c14703e5 0x111424b44498892 0x124e2228492892f) (w 0xa32144c2550511 0x9641fa428d84aa 0xc9e12b832687eb 0x9c2137c25304dd)) (q (w 0x5140b6427184a6 0x5be0a2816e82db 0x11ba24ac4450929 0x110c238446f8886) (w 0x56e0a1815a8887 0x2620a1c14302b9 0x111443940998436 0x86e21d845c82bb))))) (q (q (q (q (w 0x116222dc43b08b5 0x4fc0b244598876 0x5961268280827f 0xfc2140c43d0905) (w 0x4dc3e943f1887e 0x11c6159876088bb 0x2241c43d10ed 0x155400045018ab6)) (q (w 0x15562c681808003 0x6022adc58f0301 0x171415341818b26 0x163e2e382a68b1b) (w 0xa9a2c9c5cb054d 0x173c15345c58b9a 0xb7e2e882de854f 0x12fa1f8c60307e1))) (q (q (w 0x195416f44bf8c76 0x12fe32484be85bf 0x16322aac6410aa9 0x190c000458d8c82) (w 0x156e321855a8003 0x15ea2c7c6430b1d 0x18f41f8457b8c7a 0x606313818087e3)) (q (w 0x14022c9c6270b25 0x17cc2e245018be6 0x15fe2d3857e8b8b 0x52157c2af0029) (w 0x94c00a425784ae 0x95612a801484a7 0x5212cc2590029 0xacc00a42ab8556)))) (q (q (q (w 0x169e35580148567 0x522e3c6e70029 0x1bd400a45cb8dc2 0x173e37c80148b9b) (w 0x522e8c6ed0029 0x1b1c00a45f38dc6 0x189e37480148c07 0x5231dc6e50029)) (q (w 0x4c15a40158d7a 0x18f634682b48027 0xad2004c0090569 0x1a6431e400f801e) (w 0xfd60a483f4856b 0x96204cc1470131 0x5041f842598292 0xfc634285a68283))) (q (q (w 0x172a2d3c6950b8d 0x1a842e645c78d1e 0x173635185ce8b97 0x17ca2e7c69b0ba1) (w 0x1a2c30145d18d22 0x180e34b86268be7 0x52313c6930c75 0xab423840158d0e)) (q (w 0x1434225840a88e3 0xcfc19d8373099e 0x18f60a883fe8c77 0x165e0a8859703f1) (w 0x19060f581e90e91 0x190e0ff81fb029e 0x165e3d986070b2d 0x2400780130de1)))))) (q (q (q (q (q (w 0x32437846498e6e 0x161c0fc40c981a6 0x192c2d186090b0f 0x54422685090ca2) (w 0x19560cf851a8c13 0xb24265868788de 0x1d9c19c833f0d1b 0xafc2bb468f874a)) (q (w 0xfec1fe843b031e 0xc6c13d85568d23 0x145a349c3450692 0xcdc16486878d0e) (w 0x1a661d2876909f6 0x12cc2cf860b07f5 0x11340a8860903f2 0x1a863e081f8889b))) (q (q (w 0x1132351c25b0679 0x202226c609096e 0x1fba0dec1b3037a 0xa72304c317062a) (w 0x67423746ab85f2 0x1e343e681fa8d7b 0x1fc42ac46c78f66 0x5840b187488ab3)) (q (w 0xbcc17b82a68dc3 0x1b8e0e8824885ef 0x1b9621d843d093d 0x86a373c375054d) (w 0xf8210dc5c50c3e 0xbc13846e986f2 0x30419c46ed8592 0xb3428d46f58766)))) (q (q (q (w 0xf4c1e686488df3 0xfbc23a84108e93 0x1f062d982488ec3 0x19223e6c4f50a15) (w 0x6a429247d38762 0x186c22d41a9834e 0x1fbe0c7843b0b1a 0x116a2c6c58d0ba5)) (q (w 0x8e443245d3831e 0x200621f83fa8fe3 0x219601d803d0829 0x1d12439c01f07f9) (w 0xfbc1fc487787aa 0x229e17785c8914b 0x22a610084cd0a35 0x10ec2e982dd0c41))) (q (q (w 0x110421e85228ba7 0x8b427c85268883 0x22ae1f788648c43 0x148a456c44b0a2d) (w 0x2002457c3e305ae 0x5a410248018876 0x4c00785a69163 0x37c10248b38012)) (q (w 0x18963128280916b 0x21a45bc4f90a49 0x1df245cc0770606 0x187c22c48bb8a72) (w 0x7242ca461f8b8a 0x5a421048bd838e 0x3c2e848bf8912 0x174638380130012))))) (q (q (q (q (w 0x1c1e1f187eb0539 0x1fae2d4876d0a4d 0x5da118c5a50461 0x15da2d2c20502be) (w 0x13fc28e46218c42 0x230e27e86489183 0x9c2462c22b0ea5 0x231e19c833b058e)) (q (w 0xc0c1dc812d0105 0x2062158c2b100ee 0x2413848c989e2 0x232e19c833b058e) (w 0x233618e83530671 0x1a92467c79507c1 0xe0c1f048d18a6e 0x23561c186da91a7))) (q (q (w 0x1ccc009800f0b9d 0x107c0dd816c91af 0x1e3c19a48d9884a 0xfd622383f491b7) (w 0xcba059c0b30675 0x1be446844478f1e 0x23763c983e08df3 0x20246fc4f10a45)) (q (w 0x19408b48e18326 0x118c1d7876891c7 0x76403a808691cb 0x122c11f853491cf) (w 0x135c29e84ec91d3 0x23b617783e291d7 0xcb2477c2c904e1 0x1042478c60d0f8a)))) (q (q (q (w 0x21a479c2d705aa 0x192247ac0890042 0xa2c21048f78582 0x135c290841f0517) (w 0xd2e025834a91f3 0x211247dc2fb07c5 0x137c4234845824e 0x23fe1d2833e91fb)) (q (w 0x1282480c45f0a2d 0x9e411d49038c62 0x2416021828c8477 0x1fb22f1c0410bc5) (w 0x1fe432b490784f2 0x24261c5874b09e2 0x1340dd841d02dd 0x242e171828c883b))) (q (q (w 0x136c192890d869e 0x21e643c8746921f 0x1efa2efc2610bbd 0x62421047bf824e) (w 0xfcc2034189883e 0x142c25984149223 0x17942f4875b0c2e 0x9e41c183130e8e)) (q (w 0x10b41f984049227 0x245e18e834e922b 0x62248cc2790691 0x246e26c842d07e6) (w 0x11ec13a82db05bd 0x104216dc76d0eae 0xfbc1fd42df8f12 0x247e3dc81fa923b)))))))) (q (q (q (q (q (q (q (w 0x202490c7570685 0x29c0fd492383b2 0x249e270834e924b 0xcf2494c19d02b5) (w 0x9b419e44038806 0x24b61d9851c9257 0x2d408b802101d9 0x24be3e085c28043)) (q (w 0x183a474c4fb11d1 0xb8c1a749318b46 0x24d609181169267 0x18e631c859903f5) (w 0x18fa49bc3af1199 0xb1c19d493986ba 0x182c1fe493b8672 0x10bc276493d8b3e))) (q (q (w 0x10b4431493f89b2 0x250e1d1833e9283 0x251629f84d709d9 0x13b24a3c7b704dd) (w 0xd5e26d83570a8e 0x56a4a4c049069d 0x168c0fc494b88d6 0x253e1088434929b)) (q (w 0x23fc262840109d9 0x2e43d844018ece 0x254618e835511ff 0xce24a9c13307d5) (w 0x68422149558642 0x30c02880ec92af 0x247e48f833092b3 0xb1419b84cb0a2d)))) (q (q (q (w 0xbf4250495b8582 0x24842dc495d83aa 0x25860e884a092bf 0x258e2f485bf0529) (w 0x22a4b2c0b91199 0x23a24b3c30900ca 0x52c20648e98a72 0x25ae0b8843692d3)) (q (w 0x3b24b6c1270489 0x24a4202496f81a2 0x1bba494c4cf0812 0x8f410249718416) (w 0x25d6115824292e7 0x13ec22f85390a2d 0xfe41b988ac92ef 0x7de0fb84be87f3))) (q (q (w 0xcda25fc1cf02f5 0x66c0ad4979874a 0x25c64b886c492f7 0x43a4b9c4df12e5) (w 0xa624bec3ab00ca 0x5ce3ff827902e6 0x13b22b0c4e30ac1 0xbc0ad497f86ba)) (q (w 0x260e20281991303 0x145c2648985880e 0x261e2a0845f0f5a 0x23060c588031181) (w 0x262605180a90abd 0x23f2416c3831059 0x8540c548fd846a 0x262e28d8517033e))))) (q (q (q (q (w 0x1cce399800911ad 0x1eba320c64103f5 0x64428647af819a 0x6463ad87b303f2) (w 0x8a60c181870451 0x1e9246bc26107f9 0x23742d0498d8b1e 0x159e189856691bb)) (q (w 0xd3a40cc38b1031 0x221c19e498f81ae 0x1e763ce8344910f 0x264624284dd108d) (w 0x9ba4c9c2f90941 0xb9442549958592 0x1a76105869c932f 0x1a224ccc48511f1))) (q (q (w 0x68423746898d3a 0x132c19e446f859e 0x219e04f88668d3b 0x20fa4cdc2e107d5) (w 0x96c48a483f83da 0x267e3dc832e933b 0x9ba4ccc42f1331 0x112426a49a1805e)) (q (w 0x87610e809901ea 0x502224c7cf0d7d 0xb3c4ab414184a2 0x1f3e29c899084a3) (w 0x256a0c4c4d90311 0x4ec4be49578586 0x11c61ce847092b7 0x1be2487c00b121d)))) (q (q (q (w 0x14ec34c46f989f6 0x86e21d821a8d33 0x792158c2a90561 0x109a0f1c1e30306) (w 0x1be20f2c4230986 0x10c44c344238a6e 0xb6e17882da884f 0x18244c486e70659)) (q (w 0xa6417a82ef00a6 0x1b9e34480a9052a 0x1be61ba8381054d 0x100a4bec3ef1009) (w 0x146c28f88a90996 0x100e06082230766 0x147c26586ed0679 0x304111879f1152))) (q (q (w 0x7dc19846ed8766 0x11be23781168f3f 0x167419648a98a3e 0xcbc3dc81fe8b3b) (w 0xff23dcc51706e6 0x18442df860b02e6 0xc4c41285d70bba 0xb2428f498787de)) (q (w 0x268e16389a09323 0x262437c49a5880e 0x269e34488250662 0x1c320fec93d03f9) (w 0x12dc25e850b104e 0x104613c84108e1b 0x1c7c459482787de 0x22ce13c83468e3f)))))) (q (q (q (q (q (w 0x135249ec48f03c9 0x21b2298c5310a5a 0x111626e8429088a 0x1282436c3ad0a39) (w 0x148a0d6c1a5035a 0xae41f049a989ee 0x150427649ab87c6 0x1a242ed49ad89b6)) (q (w 0x120e34484828bb7 0x1b82321c6890c85 0x1a2434846e18d12 0x154634485508d23) (w 0x1822000c6890001 0x1a242af46098d12 0x155e34485568abf 0x1652280c6890a01))) (q (q (w 0x1a2416e45958d12 0x1646344859085bb 0x156a2aac6890aa9 0x1a240c0455b8d12) (w 0x1a4e34486928303 0x15da310c6890c41 0x1a2445e45778d12 0x174e34485d2917b)) (q (w 0x2622320c6890c81 0xd5438546898d12 0x2d4378498986c2 0x9f420a49af815a) (w 0x26c634482a684fb 0x1cba4d9c4970959 0x189a4dac4d709b2 0x1c440098009001e)))) (q (q (q (w 0x1c462af82a68c4f 0x26de17782750529 0x45608a8119022d 0xeda08cc2c71321) (w 0xede28c851f09fa 0x106a28cc4cd0a2d 0x45a4c8c6ad096e 0x1e924dcc1a1033e)) (q (w 0x61c11347a58002 0x60411849bb8306 0xe4405388568303 0x1c42118c75b0f66) (w 0x57c441471184ba 0x1fde3fb817a90af 0x5ea441c0431095 0x114c2bb49bd82a2))) (q (q (w 0x270625d8410937f 0x261a4e1c8070c69 0x137429a49c584c2 0x101c4c08404938f) (w 0x2726069884a9303 0x272e1d2831d0c65 0x1d1a4e6c4751325 0x16a43ab876d0ea6)) (q (w 0x27463cc8242939f 0x274e0f481eb0dc1 0x48236ac20b0da9 0x9844be49d5820a) (w 0x1b5636a873693af 0x3b239bc27910f1 0x1e9243cc34f120a 0x5f40b749058146))))) (q (q (q (q (w 0x1344a440418082 0x1d5c308873682fb 0x2526137840a8e6f 0x15f24ecc6110821) (w 0xddc24149db8a02 0x277e0a581fe93bb 0x27863a384b90821 0x237c32c85e70c2a)) (q (w 0x279617c83de93c7 0xee23d5c7ab0821 0xee619b833b0172 0x1afa467c8cf0491) (w 0x185420847e78fce 0x1f9c32c84b90c2b 0x1f9e13c84750d7e 0xa324f3c15103f1))) (q (q (w 0x984198428d808e 0x27ae0f481f893d3 0xd0a4f6c47f0a45 0x186a4f7c2790632) (w 0x1b8420a45558aaa 0x27c628088bc8c37 0x216a2c6c58d05fd 0x36619081ef01b2)) (q (w 0x128a42dc22d116d 0x74412148b783a2 0x27d627a850893e7 0x16522adc55b0af1) (w 0x190a2cac22f045a 0x191a4fbc1ff029a 0x1643d740bf817e 0x2094130878a93f3)))) (q (q (q (w 0x249425e880e8f17 0x27f62d1878d13f7 0x237a4ffc0a90aad 0xe52500c34305b2) (w 0xe522c9c5930bde 0x69409f42a38546 0x5da0d2c17702f6 0x13bc29145ef807e)) (q (w 0x6ac1214a038a3a 0xa9615283948357 0x211a1cac15503fd 0x281626e848f047e) (w 0x1be2503c4ef0d7d 0x5ac2124a098abe 0x6400e817a9417 0x28360a681fe803b))) (q (q (w 0x24164b880a91209 0x1e92507c18f02f5 0x11f42944a1192e2 0x13e038804e8a53) (w 0x812150c2a10549 0xdec2e442a589be 0xa7c1514a13871a 0x23e0478a108547)) (q (w 0x9e4153857f027d 0x277c451457f84ea 0x285622f854513bf 0x17ba4efc45f13bd) (w 0xd40bb45ef8072 0xd62f783470076 0xa622f7c02712f5 0x101250bc27b00a6))))))) (q (q (q (q (q (q (w 0x11a40ad4a198856 0x28661f98a189437 0x200a0c5c6d50315 0x1b543f948038daa) (w 0x1d8e36a87628fe7 0x2211ac6d50469 0x1b5400740098daa 0x4e36a8012801f)) (q (w 0x262a465c6d51195 0x1b5447e498b8daa 0x1b5636a88c091fb 0x230600480130be5) (w 0x5a40ec84890fe1 0x4c0078602943b 0x1ddc4594a1f8012 0x2400983f08eef))) (q (q (w 0x288e11f818a9443 0x289628584b703f1 0x200a513c3ef07f9 0x4cc33a4a29847e) (w 0x4c433046758256 0x75c04046618256 0x45c08d88031457 0x62a08dc061021e)) (q (w 0x45c088806301e6 0x8cc0c54a2d9006 0x26e428e4a2f8472 0x28ce0aa81f89463) (w 0x28824aec47312b9 0x3c4604a21801e 0x200c444818a9183 0x92c13187109113)))) (q (q (q (w 0x149424d82428497 0x13c428488210b2a 0x6a60d482428937 0x8e451788031461) (w 0x149626484d1040a 0x111a388c82f0941 0x111e1898845070a 0x10823bec5370ef9)) (q (w 0xc2c1f5482f8912 0x28c61e38648908b 0x209251ac3cf0c91 0x24023bbc3130eee) (w 0x11d44404a378a8a 0x28e6234818a9103 0x169a51dc0c70be5 0xb144a940c7818e))) (q (q (w 0xff251ec6870a2e 0x1e3c4f248f191e2 0x279251fc8250f1f 0x1e2441347918f22) (w 0x101c01689948f13 0x11444df402d8812 0xe6c1d58012904f 0xb6c2dc89b6932b)) (q (w 0xfe61fc832c937f 0x1fca106c1710419 0x1f144124a4184de 0x29161e286489487) (w 0x1e7a51ac3d71469 0x22cc2b385e50f1a 0x159e1f782610626 0x7920d4c22f0351))))) (q (q (q (q (w 0x9e43b0479f88e6 0x185630a8658948f 0x1d3251dc0cd1475 0x1d1a404c8991012) (w 0x29c22347898f12 0x11662aa8458888f 0x155617c877f0e8d 0x9e43a384b305bd)) (q (w 0x1b6216fc4750fce 0x8e410244b3819e 0x292618283ea8eff 0x1ffa525c3bd0c91) (w 0x3d40874a4d8c26 0x1e7e139879e949f 0x26dc418827b134d 0x15a62b482429063))) (q (q (w 0xcc4197825d0b25 0x76c0eb818a8b27 0x76e280859483af 0x1c52528c84b0851) (w 0x1a2437c4a538792 0x28dc18288c294ab 0x267c49248c3878e 0xdcc1d6867f014e)) (q (w 0x28de2338a34933f 0x28d252bc4fb0a2e 0x20bc0c54a59876a 0x28bc10284d103da) (w 0x2d408d44d189c6 0x46e02e868b1476 0x8ea417c20b0da1 0x181c1fc41d583aa)))) (q (q (q (w 0x159c2f284ef0f1a 0xfbc13083131166 0xfe6401851a8477 0x1eea2b3c0a70d05) (w 0x5ea51dc15104c2 0x11c42545858b0a 0x7043f1881a94b7 0x297624a81bb037e)) (q (w 0x225a448c0571121 0x1e3c1974a5f85f6 0x10c436b478f8626 0xba429a4a618d9e) (w 0xc4c51f453589f6 0x29761748a5c947f 0x1ef24cbc99711b1 0x98451d8a638976))) (q (q (w 0x26741964a3b82a2 0x1022289c3730a26 0x10924cec4051436 0xb0c25840498092) (w 0xb0e22f87ad076e 0xede09083bf01f5 0x62a258c3a10a35 0x22fc28f8a1b88ca)) (q (w 0x299628d84c909fe 0xf1c0f289c909a1 0x62a0f2c80302d2 0x122c47e44d1907e) (w 0x1052245c803044a 0x1e84420427f84fe 0xfcc4d28914907f 0x261444549a58862)))))) (q (q (q (q (q (w 0x150422f84c10986 0x64c20349c98862 0xe8428e4a679302 0x7a430d4a6989fa) (w 0x19da535c4bb03d6 0x120a536c679138a 0x120e2938523045a 0x288a2efc1510bbd)) (q (w 0x1b4c4d34a23846e 0x16ec3e289b7142e 0x9841ff85970c1a 0xffe362831302a2) (w 0x23c4537c4bb03f1 0x157c2f086f90b46 0x16ec4db8a17134e 0x9841ff85970876))) (q (q (w 0x2a4362831302a2 0x1b3c1898a3b0146 0x7921ffc20b0d76 0xae417f41e58912) (w 0xa6414a82a300ae 0x792478c279130e 0x1f8a0f2c803044a 0xeb453641b7836e)) (q (w 0x4e44ac498786e6 0x1b44337817b0476 0x168c0fc81e9117a 0x177c31e82a10c1e) (w 0x261c26085170896 0x140c1b1886309da 0x160c053809f02a2 0x17c405480a30a02)))) (q (q (q (w 0x165c2dd8a170d12 0xc4c51d86c504c2 0x10bc47886d08477 0x17542f886cd0476) (w 0x165c2dd8a170d12 0xc4c51d8261014e 0x1b142a084990a06 0x82c36783ff0416)) (q (w 0xa8610586ba8477 0x4644d0423b8476 0x222c2648405080e 0x466218845f0a82) (w 0x1e921ffc0751245 0x7ec12d81eb142e 0x53c2d185bf081a 0x21fc2f085dd0296))) (q (q (w 0x177e189832f0f72 0x200c08583ff0cc5 0x204c345866f0252 0x1b4413c85df014e) (w 0x82c36280eb01d2 0x13b41b9845f0626 0x46428885410862 0xd8c36640eb8652)) (q (w 0x2694075820b0233 0x10c4276845f084e 0x1f6c19485411392 0x82c35340eb8476) (w 0x269a075c0eb0477 0x17043e289b7142e 0x20121ffc2610626 0x98430685c194de))))) (q (q (q (q (w 0x1bbc2efc3ff0b42 0x792306c1510e6a 0x1a7c532869f0682 0x79627183ad0a8a) (w 0x62c17181690851 0x132427e84ff0c92 0x147c28d8465094a 0xeb42a2869f0f6e)) (q (w 0x9d414044a589c6 0x165427c852b0686 0x4fc40581c9117a 0x1a2428086290afa) (w 0x16ec2f28657142e 0x165c0d187430b06 0x1cd424c88030916 0x2a4130869f0dde))) (q (q (w 0x183438a85450146 0xc4c51d80a70cfe 0x183438a81e5094a 0xc4c51d80a70cfe) (w 0x18120f2c6d9081e 0x1cb413c89d71242 0xb0a0f2c31303ca 0x299c0cc802f128e)) (q (w 0xfcc4c08405080e 0x102161c45f0856 0x8ac257820503b2 0x149c076830308e6) (w 0x33c33386490a46 0x48c09487b70cba 0x204c33f86d90bd6 0x15942238343013e)))) (q (q (q (w 0x13bc27e83730e86 0x1eb435284c1099a 0x1c8c22f83131116 0xca41b2871503ca) (w 0x10639682790682 0x4a417688e70ccd 0x424085881307be 0x33c076410986e6)) (q (w 0x277c0ad809f0046 0x42e22f86c11146 0x17943c686e70d8d 0x42a252c5e90b7e) (w 0x424252825b0256 0x203c33f82251006 0x1d5c2d1878d0bea 0xc4c3a385ed0bca))) (q (q (w 0x1c5434f86ef0e6a 0x1cb413c834106ca 0x79439182c30082 0x3ac36086b70652) (w 0x2822020c0eb0426 0x2a4051827b04ea 0x179c198832d0686 0x280c32b86590f1a)) (q (w 0xb041da84ad08e6 0x89412d802f04de 0x2604202840714ce 0xc4c194842b07e6) (w 0x18c517410988be 0xabc078810d0242 0x1dc076845d00b2 0x4a41768667019e))))))))) (q (q (q (q (q (q (q (q (w 0xf7c324809f0246 0xdcc1da85651026 0x111c33f869f0626 0xe041ba86208217) (w 0x25ea161c565141a 0x102c09581170042 0x27c373825b019e 0x132423f84810586)) (q (w 0x29a4085851d1406 0xd04194836508be 0x17b42d186d904f2 0x17a42df85e50f1a) (w 0x17ac32e87570bea 0x19fc084872d0e8e 0x1adc0f28723088e 0x1d0c39a86ef0d82))) (q (q (w 0x3ac38a80410a72 0x12dc4f6410b8626 0x239a161c2c303f6 0xbb4333807513aa) (w 0xf7c067812b0252 0x28bc161832b1026 0x89440184a50346 0x168c2fa865d0216)) (q (w 0x1b642f687570bd6 0x42439682790e8e 0x14e43a184470cfe 0x1cd418987150082) (w 0x794391869f0dde 0x10607586c10d6e 0x1cb432184810821 0x101c12d842b142e)))) (q (q (q (w 0x28340ff814b0816 0x17742d186110b7e 0x29c19785e10bae 0xeb43a184bb0cfe) (w 0x1a942648373133e 0x1cd4189888b0f5a 0x794391845f0dde 0x24842cc41098a8a)) (q (w 0x42e189825b142a 0x178402985a313ed 0xc4c08583310b7a 0xf1c16886488217) (w 0x228c0ad80271186 0xeb448084fd08be 0xa8c17f44118a8a 0x15c15c85d50be2))) (q (q (w 0x285c14c82950d12 0x17a43c685bf065a 0x104412d87470bca 0x10ac39682790216) (w 0x24040d184c91302 0x3f41d682251006 0x1cd424c85030626 0x1c8c22f869f0dde)) (q (w 0x4242a283db03ca 0x3ac36086b70082 0xa8e21589108217 0xa8c39682790c35) (w 0x52c0a6814f0c22 0x7ac0f487b90bae 0x267c288832f0976 0x1bbc39a831306e6))))) (q (q (q (q (w 0x15140f2872308be 0x15437042b98212 0x7ac0f484150b7a 0x247c13c86130976) (w 0xa8c12d872d0d8e 0x89c0c681991146 0xc4c15c890109fe 0x1c8c22f86ef0e6a)) (q (w 0x29c084854503ca 0x10408586c10cfe 0x432020c0eb0d6e 0x123c40140eb8342) (w 0x1b3c34a872711fa 0x42611281ff02a2 0x146c085ca051005 0x162c3ab8034821b))) (q (q (w 0x4bc1f541e58d12 0xae62498846825f 0xbfe28b88930d0d 0x2002208c7551239) (w 0x1f4220ac4410ca6 0x240c2f4445d8b2a 0x1be417b834508f6 0x25c41898689120a)) (q (w 0x179401a42f786ea 0xbdc2cb80358b06 0x10540e883130656 0x82c36642f782a2) (w 0x124e27f8a38882b 0x14742348a2f09a1 0x119c1da8516894b 0x13461178642895b)))) (q (q (q (w 0x1b4227cca5d1235 0x144623984751236 0x1daa295c20b0dad 0x168c3c681090f96) (w 0x16822dec6370c5a 0x145c0848373100e 0x16f4251844b11a2 0x28ec393867709f6)) (q (w 0xbe43df81d10626 0x267400189968213 0x18b43c6833104b6 0x246c105847312c2) (w 0x1364084842d07e6 0x42617c83130682 0x18ac3ab8747105d 0x168c50645bd8626))) (q (q (w 0xe041ba85ed0436 0x140c2aa874708ee 0x17564b883131476 0x1a5c4688a29108d) (w 0x17544da872f0cf2 0x128c250844b08e6 0x7443df81090b7a 0x4fa084c52b05f2)) (q (w 0x5ec0d6805313b6 0xffc2c48635106e 0x2a4393873902a2 0x74417c89710146) (w 0xf7c3728a5487ff 0x17dc3168a17136e 0x25c413085970b76 0x22a22c4c1d105f2)))))) (q (q (q (q (q (w 0xf7c09183730216 0x211a085c69507c6 0x18c4250847312ea 0x42c30085fb0b66) (w 0x27c1ff85890cee 0x103c0e882f9014e 0x1b4c37c410b89b2 0xcac50b89b70d12)) (q (w 0x18d43f4879307be 0x82c23989610c5e 0xbe44b8810b1236 0x82c2c486ce8217) (w 0x1d1c19589628b13 0xbe4189855504f2 0xdcc4e184a28b7b 0x13ec468851b0896))) (q (q (w 0x14d41e78a1e8baf 0x12b42eb8803047e 0x1cbc33c869709f6 0x42c2c485bd136a) (w 0x29c29582f903a2 0xdcc08641098212 0x42e27d868507be 0xbe418982611061)) (q (w 0x17e43f485f70f1a 0x288440184b0821b 0x246c256848d091e 0x1acc085810d0d5e) (w 0x19b427d86a90d0a 0x15da085c2f90f7e 0x68c0e6847703d2 0x200c251849d03f6)))) (q (q (q (w 0x146c2d186310896 0xdd42f685e90a2e 0x1d1c2de83730702 0xc4c08586b10aaa) (w 0x13ec35486850d66 0x1ae417c87bf0cda 0x1a1a084c1090d6a 0x250417f410b858a)) (q (w 0x19f41b183ad0272 0xd8c097410d814e 0x146c249851e825f 0x98c53541cd9006) (w 0x1b1c30b8a0d124a 0x17b42f285e90b46 0x14d415c42638686 0xbfe10a82268573))) (q (q (w 0x42429783c90829 0x42e08585168213 0x28ec249c20b0d9d 0x3a427c449d8626) (w 0x14841a0894101c2 0x1c8227cc49d0963 0xb0a2c4c71b05be 0x168c32e81cd0346)) (q (w 0x15942f685eb06e6 0x1cc439582790e8e 0x15da0d1c3130d36 0x168c16d82c3941a) (w 0x18dc315822d0acb 0x145c22588b70ad2 0xb7c41745d783a2 0x16244b881a30bcf))))) (q (q (q (q (w 0x19e20d1c3131476 0x13e40d1867d05be 0x42420a8313088e 0x13e60b4877e8347) (w 0xd8c10589410d9d 0x68e0d183131476 0x108420f816b1095 0x1eac3944589892a)) (q (w 0x17c621e843f0dca 0x179e10585e70dad 0x66420545f98626 0xc4c0d185e68c1b) (w 0x5442ef41a38212 0x1cc438984b10e42 0xbdc51f44b192e2 0x1d5c482874c85ef))) (q (q (w 0x27943c885f504f6 0x257c50b45df8626 0x26fc153868904f6 0x177c195838106ea) (w 0xc4c17b871d0bcf 0x12c6258841512e2 0x212c0b682e7036d 0x2974210841f009a)) (q (w 0xfcc10580e101d2 0x14841a08941085a 0x4240d184b109b2 0x25c418985e681c3) (w 0x1c3a074c1d10be2 0x38429580e905be 0x3860d181090626 0xa442be81ad027d)))) (q (q (q (w 0x20dc0bd83430a02 0x160c2f2862d006a 0x28c05483130b2e 0x9840a881d112e2) (w 0x19942dd889681d3 0xbb439983070b2e 0x4e4130812f1336 0x19f439084fd075a)) (q (w 0xd8c4a080a7021a 0x43407486ce821b 0x103c1b1820b1282 0x4242fc80e10346) (w 0x2d42da40e18476 0x2674204812b0a2a 0xcc4289825b122a 0x11cc4b0862d0f1a))) (q (q (w 0xc4c21683f31236 0x150c38c8503106a 0x175425140e98a6e 0x1d1c2f486311326) (w 0x42617c81d10626 0x28ec39380e90e5e 0xbe43df86830626 0x150c38c8503106a)) (q (w 0x26dc4d840e98a6e 0xcac1c08375142e 0x1fa43c983df021b 0x4be17c862f0c6a) (w 0x68e207891b07fd 0x11cc0d185bd0e5d 0x744074812f1326 0x20d438c86f70e72))))))) (q (q (q (q (q (q (w 0x3a629b85430a06 0x18ac116822f0ac9 0x7444c987d10c6e 0x1db422041a385f2) (w 0x7444c981a30c56 0x11cc48d849c8347 0x1e3c1c083750346 0xc4c16f882f12e2)) (q (w 0xb6c4d485928347 0x18b4315878d0eda 0x26a42bb41ad8626 0x1db416d8a0d04ba) (w 0x8b411785a30d8e 0x1f4431b862d0c56 0x10520dbc1d10942 0x68e07485430346))) (q (q (w 0x170c2dc814d03c9 0x43423d821b054e 0x2584251838106ea 0x140c189812f0bbe) (w 0xbdc17c897103a2 0x11043d486e4821b 0x1054086c1d1021a 0x11ec43e412f8a86)) (q (w 0x24120f2c2f105b6 0x1d5c1a1874d04f6 0x14ac09781a285b7 0x38611d80e101d2) (w 0x74074c8230d55 0xeb40e6401d8032 0x10407082a0825f 0x203c09385d881c3)))) (q (q (q (w 0x13ec237851c8347 0x11cc20842a194b2 0x137c3b488470896 0xbc63cb824885db) (w 0x1b5217bc14d03f1 0xcc62718a2f1162 0x7fa1ffc0b51079 0x20fc40b441193a2)) (q (w 0x5ec16d8580893b 0xc4c06780ed00a2 0x28dc28e42db813e 0x21c2258ca5909f6) (w 0x79c001891f02b6 0xd2c17182051096 0x5a442384290a2a 0x8944018235091e))) (q (q (w 0x137434f83410962 0x19fc51d872307e6 0x10439d81d10346 0x38418986c10d6e) (w 0x68e07087430426 0x14ec289c3ad14ad 0x262c29a8a4a8acb 0x1e8c28b89bb08ce)) (q (w 0x15f629d84fb0d3e 0x15f41cc83a91489 0x13740d187150aca 0x1b0435b8a3b0e46) (w 0x68e07087430626 0x42639681090e75 0xc4c51d85130e45 0x98c33f45138a76))))) (q (q (q (q (w 0x9e408487150a26 0x1cd43a181a30e5a 0x1b0435b80410dde 0x127a084c0e10626) (w 0x1d8c2148473035a 0x1294225846702d2 0xfcc1d6850310da 0x138c27c41a389c6)) (q (w 0x66c0348948835b 0xdc4193406b80d6 0x13340d6409b8136 0x73423e85d7019e) (w 0xdcc1c083750db2 0x1e3c2a781b70cfe 0x1cd41ed844705f2 0x28ec391869f0dde))) (q (q (w 0x6de39d85210626 0x164c139889d1351 0x1d5c3b687c50686 0x79c0fd85990b42) (w 0x68c4018169035a 0x7942818313019e 0x7ea0d1c4e307e6 0x16ac3b687b31082)) (q (w 0x45a0e6c2430b52 0x5ac287806b135e 0x81409788030316 0x68c26684ff035a) (w 0x4e40e6822b019e 0x1a7c37787350652 0x1c8c1f9873b03a2 0xeb427183131476)))) (q (q (q (w 0x4240db87150cfe 0x38402086c10d6e 0xe641d48a308347 0x158404d821e84c7) (w 0xa3c45b421f83da 0x167c3ab86310686 0x79c492891f0b32 0x11a410f818b035a)) (q (w 0xd04194851d0896 0x1b1a10fc3f30626 0x5e4168858304b6 0xf9c076805100fe) (w 0x119c18380950a2e 0xefc03e8649064e 0x57c0b58121078e 0xca426a82050136))) (q (q (w 0x4cc06784e307e6 0x96c234860c80fb 0x79c0f6891f044e 0x98c10f89bb00fa) (w 0x1c8c1f9869f0682 0x8ac07e83131476 0x7440d181cd019e 0x4240db87150e76)) (q (w 0x38402086c10d6e 0x162c029817880fb 0x1dac43785e1018a 0xdf41c785c480ff) (w 0x50431c81eb00fe 0x6342ca85910aba 0x6b4102818b02be 0x1f426684ef09fe)))))) (q (q (q (q (q (w 0x8ac116822f019e 0x1a7c3778735039a 0x103c0f283131476 0x4240e881a309c6) (w 0x1b0435b80410e76 0xb7c396407d81c2 0x42436c807d00ff 0x104070873b0626)) (q (w 0xfdc09582a080fb 0x256053867f013e 0x1bc40b582850849 0x6b4198858900d2) (w 0x1a7c43684c9099a 0x33c07884e3075a 0x146a034c43908de 0x1aa084c3ad07ce))) (q (q (w 0x6b4097818b0a1e 0x1bc2035c3f3099a 0x3b4036812f80b2 0x42423484670042) (w 0x33c078806b0a3a 0x4e408881170d3e 0xd2c1524021875a 0x123c0b4893d098e)) (q (w 0x2541128803046a 0x19fc34f84390e46 0x4dc0f1406b814e 0xd9402380ed0386) (w 0x14ec1a5884b1106 0x5a4423844505c6 0x8844018235091e 0xfcc25884dd044a)))) (q (q (q (w 0x1a7c1a0832900d6 0x84c053867f013e 0x104360807d0e86 0x16f4529406b81c2) (w 0x1d0c035872d0e76 0x1ae070807d0082 0x44408b852100d1 0x82034c139075a)) (q (w 0xca4088806901e6 0x223a010c139075a 0x109413082730b2e 0x1adc18984390e46) (w 0x140417e845c80d3 0x94c04380330cce 0x7040da82cb04d6 0x534214840b08e6))) (q (q (w 0x3b416d88830296 0x119c25683e907ce 0xd041df83c70c92 0x138c0b4852503a2) (w 0x43438a83ad0272 0x27c34f80a70cfe 0x33c0d681ef099a 0x1cd437780a90146)) (q (w 0x1e40e08a5080db 0x1b4034407980f6 0x8440181690a4a 0x1a7c1a084e3019e) (w 0x1c5409c83ad013e 0x1cec053867f021a 0x1ac02082130d6e 0x8607086c100fa))))) (q (q (q (q (w 0x22fa034c3511395 0x93c304406d89c6 0x1f60c785d280f7 0x1c32043c5390915) (w 0x10ec41340958722 0x1e60dc80788213 0x46a086c27b0afd 0x11042ed4111825a)) (q (w 0x50626185248237 0x4320c7c4030dd9 0x33c088410d849a 0x5060a481408223) (w 0x1f6a070c20f01c1 0x13fc50d41a383ea 0x6de401851b0a3e 0x1ada0dcc3bf1461))) (q (q (w 0x74417841e38f6a 0x1274122421f85f2 0x8d62cb85828443 0x5ea126c2070db1) (w 0x16c07640e981d2 0xa16093821e84d7 0xfcc216848d11f1 0xa96053866e8543)) (q (w 0xc140dc42db8d76 0x98e099826307d6 0x106070824d0081 0xc4c035802100fd) (w 0x93407080410e76 0x150449f402181c2 0x1ae26b87848083 0xa8a010c7b50041)))) (q (q (q (w 0x1dea03fc3f31306 0x11043a98523115e 0x12d4300865f1356 0x28740db40e1849e) (w 0x1ecc0ff424f8766 0x160a198c151064f 0x25fa193c17b064e 0xdc09f434b8a86)) (q (w 0xdc227855a806f 0x210c3188837116e 0x10442cf822d045e 0xbe40e8815103fe) (w 0xde0e88151064e 0x2162193c71107c5 0xac19f435189fa 0x1da21b8c26d109a))) (q (q (w 0x4821bec4fb0caa 0xb8404440fb81f6 0xebc32442e180ee 0x6cc0c5438f873a) (w 0xe661b988dc8367 0x10a21d6c3b307f1 0x1a343b343e78922 0xfa61d987b1067e)) (q (w 0x161a1fbc4d30409 0x4c12943f982a2 0x9b413382b5001e 0x5140b481b68807) (w 0x1a4c16c8624828b 0x1d4a205c3490f3a 0x102c3ce8345035e 0xd744a0868e8817)))))))) (q (q (q (q (q (q (q (w 0x21ec1a344118a86 0x1d5c3b6840a868f 0xd7402084108817 0x13ec50283ac8823) (w 0x111604387b6875b 0x25c42a8856d0155 0x113e0968a2c8157 0x26ac1f186e9114d)) (q (w 0x11a625e81f888bb 0x14c1a4803b103d 0xc6c1a2448b84f6 0x72246c0ab011e) (w 0x49c178401d803e 0xbe43ab848b091a 0xd0a00ec1d1003a 0x13440e6401f8f3e))) (q (q (w 0x1c41db41cd941a 0xcdc51783f685e3 0xc1c04182cb00ce 0x199c03880590372) (w 0xe942718123024a 0x5ac064869f06be 0xede05d80af0de2 0x9242d587b30399)) (q (w 0x1adc01981d1076e 0x25c439a87430de2 0x27c05780bb0412 0x1c5405c867f0e76) (w 0x10a417484028067 0x3b42f180430872 0xcfc27180d302d6 0x80c1a340d386be)))) (q (q (q (w 0x80e27180ed0186 0x2244069813d0ccd 0x8ac12185ad0fd2 0x324378816b040a) (w 0xd7c19f825b09c6 0x34e39d86b703a2 0x165c2f281330405 0x9b401284390e46)) (q (w 0x96c10486b701a6 0xc442678321063e 0xd7c19c833f09a6 0x1b040198715074a) (w 0xce0388082804b 0x25e2012c0250db1 0x4c15a825704a6 0x11c4182800f0012))) (q (q (w 0xd7c1d283eb1336 0x80e09980d38a8a 0x27c3514025804a 0x7fa1a3c3310b2e) (w 0x1c521dbc59710ce 0x9c44bc4025804a 0x28f44ab84cb04e3 0x2ec071842d07d6)) (q (w 0x10441a583a50a86 0x10461b0804109b2 0x1c04012c025082a 0x8401287dd0042) (w 0x1fe215807e8853 0x123618884b9110d 0x1d417087e10241 0x12764728a348923))))) (q (q (q (q (w 0x52415a831f09a9 0x85c26a4147828e 0x11940ca84ae8293 0x62c12b8148842f) (w 0xad40098009001e 0x1f3c1eb83cf07ea 0x52626b88e909f6 0x5244c583d7028d)) (q (w 0x13ec4bb837d0a36 0x51e26b88e911ca 0xfbc4f389d90b31 0x10c44ce414988e6) (w 0x13540f381490e3e 0x288412b825304b2 0x4c004800f143e 0x1f3c1eb8847056a))) (q (q (w 0xe7447284d709f6 0x8f40f94149828e 0x10cc2ff4237846e 0x95c26a82370292) (w 0x3c12c84d7056a 0xf5c00984fb0012 0x51e4728147073a 0x52627d823f1315)) (q (w 0x145c31988ef066d 0x279c25e8342847b 0x183c30285a30eae 0x1314273823c856b) (w 0xb2419f423d8982 0x10ce27d87690d0e 0x98a232c93103fd 0x9941fe426386be)))) (q (q (q (w 0x18cc138415382a6 0x11cc4f04271874a 0xd7c05e8432894b 0x132c13840bd874a) (w 0x9c61d2810b12ae 0xd741d284011271 0xbfc4dd82b88803 0xe943d1837d020e)) (q (w 0xbd41c483e4820f 0x13060e382468963 0x1a7225fc057097d 0xcc61988517013e) (w 0x62a260c22f0981 0x12d416f44c383b2 0x6bc0c042df8fce 0xfe426588ac8993))) (q (q (w 0x13a1a3c607068e 0x99435543f982ce 0x11bc496426580aa 0x724124446f8766) (w 0x148c0d78280899b 0xa0625a8753035f 0x23a268c1d90921 0xe540aa84bb10e6)) (q (w 0xd0c08d803d1466 0xf618c84f7068a 0xe5616282c10809 0x24a226ec31b1421) (w 0x2e419c44e78176 0x131408383ea89f3 0x1a6421980bd0216 0x2f61d284fb0a76)))))) (q (q (q (q (q (w 0x76a083c0db0409 0xd143b2831b1466 0x107c42884208217 0x147435e820083b7) (w 0x41e0b581068403 0x1aa219c5151309 0x52417644fd86c2 0x87c093867f0766)) (q (w 0x1a7c24e873b03a2 0xbb635b872d02a2 0x137215ac2790569 0x184c3a383491156) (w 0xcc613c83310bca 0x233c116822f00f9 0xecc33f81271022 0x97c225833106e6))) (q (q (w 0xff40a9891d04b6 0xbb43a182df056a 0x5441f786d90a06 0xfe203ec6b70e5a) (w 0xc2176c0cf00b2 0xbb4378826900b6 0x50c0908289020a 0x89403a823f07ae)) (q (w 0x13ec42c869f1006 0x33c05c84df07ea 0x199c05c8a3508de 0x48c09381290cfe) (w 0x13ec29c873b043e 0xcf2018c6b70682 0x1f020a1c33701ce 0xde42f6847f0fde)))) (q (q (q (w 0x9e440983430f12 0x50a112c12705be 0x12f418881f90732 0x5444b88127044a) (w 0x7ac0b180aa8287 0x185c4f381ff0ffe 0xd0c2f685e90b46 0x19fc1d980b9091a)) (q (w 0x247412d825f0286 0x1d0c15a83fd02a6 0x54413c807d0062 0x1cb436086d907de) (w 0x140c38a87230d6e 0x8bc34840318042 0x88418c88cf045a 0x27c112812705a6))) (q (q (w 0xebc19d866f1182 0xcc426283730766 0x96c12f844b0bfe 0x54c48e854108e2) (w 0xb7c15a86d707fa 0x1b3c36e83ef02a2 0x1b3436886bb0d4e 0xc41b0820b09fa)) (q (w 0x51a018c9710a06 0xc643f7407d8a82 0x49c11282d3119e 0xecc1d7866f1182) (w 0x97c225833106e6 0x25f448e815304b6 0x54403e86dd056a 0x1b4435d86a707de))))) (q (q (q (q (w 0x25c42818a610d9a 0xd8410584710932 0xc421b84350a82 0xe9413889528063) (w 0xa4c4b0407d86be 0x181c315817b12fa 0x186430986110b16 0x54423a81d1148e)) (q (w 0x1c8c35b87430e76 0xd7c05e807d0a86 0x10d205ec0310406 0x150c11e834b0406) (w 0xe9405e872d0287 0x50c36040bd8062 0xc601883a5017a 0xc6018820f049a))) (q (q (w 0xf8a05ec22d0aed 0xd1a0a1c0570b0a 0x18042fb81478b46 0xa3c11a81a482a7) (w 0x17920d2c15104f6 0x3820a3c5ed028e 0x692070c4bd129a 0x51c07083430522)) (q (w 0x1ba41f1845d0af6 0x18820d2c15102a6 0x1d5c3b6825f007a 0x17d42d186070b2e) (w 0x71c0e486010bee 0xe3c46783e105a6 0x1cd437781a506e6 0x199c0ec87f0807b)))) (q (q (q (w 0x12240a983e305f6 0x19fc1d98145036e 0x126434f840f007a 0xf639186c10db2) (w 0x4a433f824f0ccd 0x1d0c36c803d024e 0x1adc018869f093a 0x7401b403d849a)) (q (w 0x42a01bc40f003b 0x90c0e68265011e 0xdc2d485990b72 0x63c36081470916) (w 0x84142867f0766 0x74439187350dde 0xeb433f40378e76 0xc9a085c69f024e))) (q (q (w 0x51627d89c708e6 0x524123837310c1 0x1a7c08581450456 0x42c01b87428217) (w 0xf439d82f903a2 0xde35b87150062 0x153a01ec1d10b61 0x131c0d6410b8a42)) (q (w 0x11bc401848f02d2 0x2e427d812b019e 0x1d0c142867f0db2 0xc439d84390216) (w 0xdc35b869f0e2a 0x51650e844e8217 0x4a40e782fb0285 0x102c04781fe8287))))))) (q (q (q (q (q (q (w 0x17d40a8805500a6 0x46a0a3c6010b46 0x97c13a810d09ee 0x51c38387ed109e) (w 0x16cc26087c10392 0x17d43b686010b16 0x51e05c8144821b 0x1a7c093867f0766)) (q (w 0x43608683e28293 0x72408d84f70c41 0x16cc3e0876d0982 0x51a0a9c6010bea) (w 0x54c1f083730d3e 0x126408682ef05ea 0x52420786ef0e6a 0x1c8c0a881430cce))) (q (q (w 0x16540f48814828f 0xd0a0c7c1c9117a 0x16ac2f68597051e 0x17140c782490f82) (w 0x51c33f86e901c2 0x43417782f502a6 0x1cd4377840f0292 0x5440a186670932)) (q (w 0xc40fa82130e46 0x93436040e18d6e 0x42c29c874301c2 0x17fa01bc715006e) (w 0xdc26c8541085e 0x1e644f340e18062 0xfa2085c1270492 0x19ba086c3610172)))) (q (q (q (w 0x82c35386d7050a 0x105401b80e1021a 0x105401b410d806e 0x24b416482008287) (w 0x1bd419f84cb09a6 0xecc060822309d6 0x1f6c369801c8183 0x62423989610c56)) (q (w 0xbe420784e90416 0x8429584cf0926 0x264a00ec36111fe 0x18b44058295110a) (w 0x51e17c85830b76 0x20cc36181d10b2e 0x133c12d801d106a 0x2e406088ff067e))) (q (q (w 0x14dc26c85030766 0x165c2a9401d86c2 0x526105866e8183 0x8ec00e852b050a) (w 0x43407081430062 0x1044018401d806e 0x1f400e4037803a 0x7401b826280fb)) (q (w 0xdc126407d80fa 0xf6c03e853b004a 0x23aa00ec031003a 0x12f43de4025885e) (w 0xc60a8826103fa 0xde39a820b0da5 0x200203ec4871135 0x10f40a887750f92))))) (q (q (q (q (w 0x284c1bf80aa81c3 0x2ae4b885570b92 0xcda086c3bf0805 0x4320a1c33f09ce) (w 0x9fa086c143078e 0xf0c36886cb13a6 0xccc12d840907e6 0x12ec25e814b029e)) (q (w 0x24940ff89f7141a 0x90c3e285a3045e 0x16ac309885f0ca2 0xe4411882db1132) (w 0x74433786d312e2 0x23020a1c44d0d9e 0x4341cb83a3078e 0x113436781430d92))) (q (q (w 0x1b7435386db0dae 0x844366853f0a8e 0x83c10584e909d6 0x1340b6410d8fb6) (w 0x2292026c421083e 0x66c4c0414384c2 0x13944c74153880e 0x7e00f88de82db)) (q (w 0x153a0c7c6e50e61 0x66e28f851d09f6 0x13641f9842d083d 0x6de269893a834b) (w 0x1b220e3c547127d 0x10220e6c6cb0042 0xb044d941d9885a 0x12e44f442018552)))) (q (q (q (w 0x82c2f942038062 0x3400380110443 0x14dc15c40078d3e 0x117c151400d89ae) (w 0x139406b890c8023 0xa52112c355063a 0x27fa118c8f304ee 0x236c1ef423d8146)) (q (w 0x9742288750847f 0x9361d3833e848f 0x206c210894502b9 0x1bc2127c4d9085a) (w 0x95c12a834f06b6 0x136c378425f800e 0x97e1a0876f04be 0x146428f81ad1005))) (q (q (w 0x9961bd850a84c7 0x1252123c38d048d 0x6ee212841f0376 0x1732138c3530675) (w 0x174431382df0792 0xacc15582af04be 0x1ed41f84275800e 0xa160cc887484ff)) (q (w 0x842e583830aa9 0xabc12f85d10626 0x9d400382b30556 0x172c226827e84eb) (w 0xabc12f85d10042 0x5400382b30556 0x10b43f9427f841e 0x9d4301827f0e3e)))))) (q (q (q (q (q (w 0x8412982590932 0xaac157825f0ba2 0x7ea13ac0070566 0x19142d186111382) (w 0x13c423a850b0ca2 0x10b430183c90b9a 0x172c226871f0fe6 0xcec4bc8373013e)) (q (w 0x96424c835d066e 0x97c2e8825704a6 0x1c15982ab055e 0x9d42e3820f002a) (w 0x172a13fc21107e2 0x10b42d3801d089a 0xb7c30184d90376 0x95412c84990b9a))) (q (q (w 0x9d42e3820f002a 0x97c2e8821107e2 0x1c15982ab055e 0x140c1b083b8802b) (w 0x171c13f825704a6 0x1c15982ab04ea 0x61c10581f284ff 0x13542168237001a)) (q (w 0x172c00e84fb133a 0x84400a84d704fe 0x126410782750b8e 0x174412b825304b2) (w 0xacc15582af04be 0xd7c1264015800e 0x5600a86f0846f 0x93628687790dc5)))) (q (q (q (w 0x168c129c75b1449 0x279a12cc6010bee 0x97e3d9875b10aa 0x94a13ac1290bf9) (w 0x100434742538f66 0xa0c03e427f86ba 0xa4e0e88992851f 0xc74017802b04e1)) (q (w 0xd9c171840284e3 0xad6270831d069e 0xb4e27082e9083d 0x7f2024c04911b1) (w 0xe8c52441fd87de 0x2ce19080b285db 0x45a18cc07111c1 0x92210cc10f0432))) (q (q (w 0x5440fe4331824a 0x7661f981d883fb 0xce2199c3cd0805 0x2e411b4347873e) (w 0x12440d8804e846f 0x17da1ccc0710fc6 0x6921d6c60113fa 0x6961f989b50516)) (q (w 0x2362145c2671285 0x4f442243b990d6 0xfa618488e687c7 0xe0c1f8c7fb07bd) (w 0x72e0e584a287eb 0x27210ec09b0439 0xdb426a41f183e2 0x25c26a40938126))))) (q (q (q (q (w 0xce419d8369056a 0xfcc270831d0126 0x25e270828e8127 0x100c147c4611431) (w 0xcee3ed86c0856b 0x149a04bc42b012d 0x16401941af835e 0xa7401c816486d3)) (q (w 0xbbc1ef436d852a 0xff6143892687f3 0xff2200c0b90f8d 0xe7c52740dd81ba) (w 0x104629c88e48813 0xce220fc4f11031 0xb2c13744219312 0x1db446f40298052))) (q (q (w 0x6540d944258b32 0x11409041b3842a 0x1160f680f3040a 0x173a0f6c1271031) (w 0xa1c5054015802a 0xc8c406421589c6 0x41e2718106886b 0x25620d80a70129)) (q (w 0x1c2a053c4030809 0x76220dc7010042 0xfcc20180a71296 0xb2c48a4437885a) (w 0x73c19842cf859e 0xaa415683d88663 0x28644d18010855b 0x10b40d2443988be)))) (q (q (w 0xe5c1d18648834b 0x69620781a4872f 0x22d21ffc13707fd 0x10ac03e445189ca) (w 0x9fe2a1827e80fb 0xb4a200c35f0801 0xfcc12742d38506 0x8061648200849f)) (q (w 0x21e206dc0db05e1 0x4a41a642f19266 0x94c2258968869b 0x1d6c12d832b0a1a) (w 0x8640cc811688df 0x26e410c41998bde 0x48984a2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,163),(4,119860593524869),(6,77078356174462170967818414),(7,119860593524871),(8,1139543212379906212),(9,119860593524883),(10,131951194325124),(14,1139536064345866327),(15,7748727289708029983133792459219026),(16,16979255381),(18,1148554810352263384),(20,14228693133),(22,8560320698774942154901),(24,3726683702385613021204),(25,7674566190327542120583),(26,15348082927576656674823),(27,107),(30,194071385940000),(32,1139547611097522392),(34,4989982851225372839189438702731408),(36,609136625549358428175966994583),(38,609138438975003871658447847592),(39,7305658333200229924999),(52,1139534415213011077),(53,1148557009912398040),(54,8892375605650314944687),(60,9076838540038198648975),(61,32039670540121858879045636),(62,9076883578784258318534),(63,72846488535441619373424808),(67,77078356138405333248000157),(71,12645793054724),(73,69823915677937673894011027),(74,68725181423645),(75,1085494519158989007),(76,100067639189659),(77,117661972979867),(83,71335183677961896652873934),(85,2535563671855190644012429787316228),(89,972894630655205523),(94,2576128490155799620174094440710188),(95,8449599696438547423365),(96,3726548576804270317600),(99,1026903737162039396),(100,136351724003460),(105,1139543211977121952),(108,117110270566547),(109,557130448407167381872800047239),(110,1040450275608510599),(112,3948067158065498464297),(116,34155733378734739530481672),(117,71635791567149200395419796),(125,539799287857172058024212349070),(131,1040435979809603719),(132,309519165997544756919495245870),(133,30528955852337957577236509),(134,1157563659410702432),(136,9335043386134324502673),(138,990895282651824268),(140,136903761772640),(141,115457101795692542446649388),(151,1116972981668618372),(159,1324114368627269638),(160,5132011720999380514724550693535892),(161,1603340847884836949),(162,5132046386646391644936225783185553),(163,566270737003108190863321081952349697998889),(164,16711385116),(169,71335183677961894102368397),(173,810742502202318980),(174,1144046262788087982),(178,12027736550504854511622),(182,972895731106496695),(183,1035923583082487942),(185,886464203846024866999950450725),(190,9076770979996205637767),(192,4649056922773817245740),(196,9187550532977523703905),(197,102266259734690),(199,202326246514736),(200,15385147558008279416877),(204,623988277361495025147052269716),(205,76473708756679523212951740),(209,2039989),(210,1121527164602982526),(212,1720550988039798831),(213,175925082054695),(214,1040432131183337622),(215,115465919361883271978598478),(217,105016045478050),(219,972894631259168916),(220,16644841676),(221,628947897750361596845895565510),(222,7047444454062500708488),(227,1121528813870391512),(229,13577312604387119833129),(230,139102583947446),(234,4685981958110806417416),(235,837766848812695697),(236,1121523316177797284),(237,74357719601440902302318798),(241,2031656),(242,572019280922140720),(246,68727664812061),(248,7748474768760792842387),(249,837769598330101906),(251,126035018141776923609833493),(254,31133566403653505653219348),(256,628946386297930151885222052014),(257,12544240880417660805140),(262,1384500),(266,8560329705974398378119),(267,77380587593335930254500013),(268,623988277361513036796581281932),(269,307042076661112988414421516332),(270,42208100642526010719019357406294679707),(271,62128916865056),(272,136898996650116),(274,1035946126090887302),(276,138551150149807),(280,13209345994085242626116),(282,1337624619230076969),(283,123709353918621),(285,16711483432),(286,14647097636781151133702),(287,3579082728199984545812),(291,14021056788619625930829),(293,32039855016569794759639046),(294,4612194984565083021344),(295,616566683636723464728281989286),(296,138554573168781),(297,1878069770264682532),(298,896305396087570564),(299,950348591616016516),(300,1589839394112970788),(303,15385147562958699012137),(305,5192923327529852774867304614961302),(306,1711436586065551445),(309,7969714098256210960517),(311,116561924366468),(312,1121514519010779269),(314,175928370339857),(318,1612345298024448007),(319,9335174029560744943764),(320,115465919361877773749215310),(322,8117346605888185802900),(324,126458200178887),(325,8449622214436684669076),(326,126457663250575),(327,1085494519158907076),(329,1657386792662081577),(336,1148554809681158351),(337,1085497268072390820),(338,819740899793084437),(339,15053020595190753755202),(341,923326993851793540),(342,139653010866381),(343,932334193106534532),(344,623994625845600194305648066696),(345,986377388634980484),(346,72846304058987637320040653),(348,633902378470275652120437309614),(353,419245490143150343068998153411226543398932),(359,1121523316177870989),(361,1044962122311327951),(365,819754098697609237),(366,1842030525603495980),(367,69826572509271),(368,932341890627543176),(374,77380144799408472895103136),(376,609136020532996765649785241748),(379,1387137825644060713),(383,860291444757594268),(390,594278926303732229409510375560),(396,52292129844532700326723719),(403,4169459609949052469280),(408,175924612145169),(409,1031442526463705285),(413,1474612),(419,8080646798916378140820),(421,9335174032859749687509),(422,53332488298513),(424,76473634906643487004221587),(427,1121528813937500375),(436,936836693155217543),(438,99143944944950097314693188),(440,70126147164368727669645445),(446,1153061709319733421),(455,1139547059999383758),(458,1044961022799651021),(459,1117016417478811854),(460,42207532655818064186526375102639046791),(470,1589824000480419869),(475,8458527442285836392602038306152484),(476,609136625549358436972060016774),(497,9445818456959310561425),(499,74357461319989076585472166),(500,8892253977669620867212),(504,563017030140919888),(506,563017030140862544),(507,9076748448252361490582),(508,193520556802127),(510,8523368657784918950023),(511,990895282651799685),(512,1013427024684040328),(513,1031444175731146949),(516,8080633258976881049740),(517,1022576859977026959049090056196),(520,1148557009375371469),(522,16711942240),(524,972895731307806868),(525,139104865665236),(526,131404995559591),(527,572025878662610973),(528,990909030103941206),(529,1148557009912176828),(530,169883070341230),(531,76473745654667421699965096),(532,9372085527155850346583),(537,636377653311096785366848798888),(538,9335160511064878801074),(539,41376907172466382389112919395623305348),(540,9335137995816192155860),(544,25636626539),(545,1135039063399170220),(546,633902378470253114877692625053),(547,436896998315434013),(548,1616862093402579047),(550,563012082606710825),(551,76472675441733133644497041),(552,968378385771675814),(556,277331515939669825596911108140),(557,13429788193594314162220),(558,119696643127111071064915997),(562,196266382622740),(564,169330361147428),(567,1032512118910716580204273639445),(568,9445872508950864920789),(577,945824577910272768729101647916),(580,623994324093756118122775158932),(582,107602515472442520020607012),(585,16711975012),(586,1144046262788145326),(587,1144045712428351662),(589,1000371018179327176932072497258),(590,9445881522749135790293),(594,1612476699126849623),(598,9445872513899338244253),(600,1585320400316006429),(601,2031767),(607,162730472669201),(608,1441221702901375008),(609,8892168410377017901201),(612,4649079464411789738028),(614,175924880678944),(616,42207877481547381159018757182532493448),(636,990910679573217437),(640,1823994134176776196),(648,75264081699521383854104673),(652,1153060608667254963),(660,1720444884227702831),(661,16712073328),(663,17047691390),(664,9482775003198496850098),(666,9445881522749001294014),(682,4169428084752466501714),(683,1787965337157812228),(684,563000536660877332),(686,3318039),(687,1842008532686258180),(689,1878069770264682516),(691,9371648620261259255829),(692,508966136889983024),(693,4686035998007800537158),(696,3252503),(697,3514653),(698,3416349),(699,262470492037476332793191841836),(709,3547433),(710,2271892347914856037619194541916176),(711,14499618272979467206722),(712,1783483730447679532),(715,1878056574514536489),(717,72845455256526777146785932),(718,4612235508165166907460),(721,3547445),(722,6004202366610951594332700040003592),(723,1026900988382969956),(729,3547457),(735,3481929),(736,107605761594952350949515300),(738,14942340130748496445506),(740,14610298737421724516418),(741,1134987379439861884),(753,9076843046387410083975),(757,3514711),(759,98967322140813),(760,1035890043883544624),(761,100065357119620),(767,1153058410315186389),(771,3416421),(773,3481957),(776,3383655),(778,1724939137335443543),(779,3481959),(783,2271899778577775274351287710793772),(784,7748194937404771573581172024131628),(792,3481969),(793,990910679573217413),(797,940903648830014760769889140861),(798,13134568224770857803817),(799,9335065929974743187604),(800,6247244621162274576897000062631940),(803,8449599696438547349637),(804,136354073264332),(816,10804756496),(826,10805313564),(836,15089819494550180372486),(848,238718271262851104),(854,4612235505416387600413),(863,1720444884832100455),(880,2150190453584585897409895756611588),(881,175929444081696),(884,1585320401255530525),(888,136349240836228),(892,123314344747336099095494722),(907,4686036006805437022256),(911,1026940575633997924),(923,227056064061478),(931,188023401275474),(932,16644759756),(933,210015244755006),(935,6383316631413488566420),(939,3383639),(940,463918594938552328),(941,3416445),(942,1715924790516776992),(943,4612235516962065219661),(944,13208440776058035019846),(950,3383679),(952,3121521),(953,1148557009912430812),(955,3800484193329906098198),(958,1148557009912299708),(960,3137889),(961,1544781406935744532),(963,4612235508163019161636),(965,13135613059886018633764),(966,3416405),(969,3514721),(970,2892097),(973,3449173),(976,3137857),(979,855770251199168654),(983,972863841108033671),(985,3416373),(989,25692699239112873404039188),(993,990909029164671124),(994,3514709),(998,208915598639163),(1001,9150580475938649784477),(1002,196271215165548),(1003,4169419053360532946964),(1004,1711437685778554909),(1005,2039860),(1006,16711843924),(1007,1153058410315186391),(1009,628941247698974383220416757902),(1010,37783433305389451108974621),(1012,3449161),(1013,176480140083262),(1014,436893149017931784),(1018,3449129),(1019,1661854653530537992),(1020,229256563998812),(1022,1603349094557589540),(1025,1139514621251829917),(1026,13134536697924198768681),(1028,4686035995259021467670),(1029,10920927384338698674214),(1032,53332488470560),(1033,3579082729299630407712),(1038,563017030878756896),(1040,1711436586065731629),(1042,1531279404817883218),(1044,125356540076101),(1045,14020088513049064480837),(1046,1878069770600489028),(1047,16711991398),(1051,10920981453922841731110),(1052,15384967400829044949012),(1053,6493974575108024533128),(1057,3481897),(1059,9445881522749001547966),(1060,819740900598718549),(1061,117661570228358),(1062,8560320698775009263749),(1063,10920927384338228887560),(1065,62870636653085369849487502),(1067,9076870067985173766183),(1069,210015244632123),(1070,169333045501972),(1071,1927609366165757972),(1073,1153058409375654104),(1074,1612345298024325127),(1076,16913473660),(1083,138552894537852),(1088,13208440781556264263750),(1092,626464157218722869561577939092),(1094,8855473099851636269140),(1098,1067447680156934276),(1100,208915733127260),(1103,1720444885033402430),(1104,1130533264211607716),(1113,1540287703248683030),(1116,8892262985418631422092),(1117,1148557009375428796),(1118,1819512527466668073),(1120,119860593524918),(1122,210019539738707),(1123,8412688192243149996164),(1124,572025878663102496),(1125,68916815471344631917691028),(1126,1121517267924459668),(1127,53332488355872),(1129,1585335794821406752),(1130,1135007168165814357),(1131,1603336999258464292),(1132,609136625549358428175966994566),(1135,210015244755054),(1137,66498484090639526938181777),(1139,8892267488468502978700),(1141,1148554810352271576),(1142,193520556695584),(1146,7674638256168252850309),(1147,1117012568382750917),(1149,193520556310545),(1151,1139529467276443805),(1154,382835106928304134),(1155,3800466176182147350536),(1156,572025878662856733),(1157,15436669062),(1158,74357424381469331744276614),(1159,9187514495383337353363),(1161,4612149942521160179750),(1163,9076770979996407218326),(1164,188023401275414),(1173,8449599694789078581381),(1175,22079209504),(1177,9076770979996205965462),(1178,8117414155483744403489),(1179,9335174015816044224660),(1181,972894631594926228),(1184,1153058409308528856),(1191,1121528264248836324),(1192,139102651064477),(1194,990910679572709523),(1195,9445872495206566863053),(1197,8301958157414907936913),(1198,202326179454993),(1200,1657386792661942313),(1202,1121517267924459677),(1203,72845344589573134576918664),(1205,1117020816129425449),(1206,175928370511901),(1207,972895727750643848),(1208,67),(1209,1148518522240155798),(1211,1148557009375502556),(1214,13134545706772720951337),(1216,71335183677961894102401192),(1220,14564368470),(1222,262470492037476332790842802182),(1224,562997787881807901),(1225,1657386792662081584),(1226,1013431426018943123),(1228,1148554810352263394),(1229,9445746396616225054880),(1232,116561924366501),(1238,9335174030110970544343),(1239,136349979156614),(1244,8744747577974843482260),(1245,103915929854108),(1246,10920927384338698674184),(1249,202866405638224),(1250,3800484193329906098217),(1254,13577375657532226019376),(1255,1445725306287218750),(1259,13134545706773861802025),(1262,21104030009139818081447655068085469228),(1265,572025879535607895),(1266,193521630584924),(1267,1387164214124494889),(1269,169328750534692),(1270,1720444884832018511),(1271,188023401308247),(1272,262463237744567271133242507268),(1273,175929444253737),(1274,208915598770235),(1275,762603103169222970812420751366),(1276,972863841108107399),(1277,12545173132139743846429),(1280,115465033918169381509677135),(1283,1720513054888566887),(1286,1387137825308483604),(1287,10920963408737201324040),(1288,12645591728132),(1292,1085497268072390852),(1297,140200551743650),(1298,14020912673430140526628),(1299,1603338098971279396),(1301,52896740328292604724740232),(1303,105015642783906),(1312,623994323909329235074583462020),(1313,1932099771653857362),(1318,1873554076613664806),(1325,117661570228367),(1327,1477234008655208465),(1328,1121524412534620260),(1329,30528513261094473547677716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ca245c0090029 0x5b612a825702da 0x22ca058c0b112a9 0x1eba12ac3130f06) (w 0x298c3dd448f8bc6 0x212c02587e28923 0x5741728079037e 0xaa40018a408097)) (q (w 0x1e61f981bb11b2 0x235a0ddc8690e81 0x1e34305814707da 0x51e13081510bba) (w 0x6fe02d80590b95 0x92a172c3d70731 0xcd41978315062e 0xdec1c6858c8497))) (q (q (w 0x11e40b08412862b 0x9a6134833e82c3 0x23aa18bc1dd0985 0xf41f2432f8862) (w 0x17dc25a87f8807b 0x26c04c84d4866b 0x26e031859a8133 0x9aa1bdc46b014d)) (q (w 0x4a447d426b816a 0xf961b988988733 0xe1c1ef82bb0a0d 0x72e22981ca8577) (w 0x232a209c3870b1d 0x68444a4453813e 0xa36173828c8343 0x1c0a15ec2bd1055)))) (q (q (q (w 0x334063446b870a 0x1c7c17285a6818f 0x3cc07a80f10316 0x31c09686950f4e) (w 0x1b3a066c06500c6 0x1c7a07ac695145e 0x1c7a172c3bf078e 0x169a23cc3d3079a)) (q (w 0x48406680f100b2 0x19423c82e5025a 0x7c2066c061018e 0x62c2d3836b015a) (w 0x1d4038811d0e3e 0x194031869500ee 0x332063c061018e 0x31e03180c701ea))) (q (q (w 0x1afa066c38313c9 0x2bc00a40f59102 0x5618e863f00d2 0x692034c3a304d1) (w 0xbac09041f1890a 0x59c03981c284d3 0xe0c1c5867080e7 0x70e1c389dc82cf)) (q (w 0x8fa172c3610399 0x109c17d86db0706 0x14cc24a83570d9a 0x38c072808b0cc6) (w 0x9bc15482c70582 0x674026840504b6 0x17bc0ad81830326 0x136404f802d0056))))) (q (q (q (q (w 0x1b244a0842d07e6 0x101c1338442805b 0x56c21683f303b2 0xb3409182188117) (w 0x112c1288443049a 0x67c07540e59302 0x394095874f080e 0x2542ac866f013e)) (q (w 0xcec36480990706 0x26635386d70db6 0xee2072c37b1181 0xc7c29881f30016) (w 0x2e1f9818501ca 0x22c22182cd06e1 0x14b404c800b1302 0x250426c854d0542))) (q (q (w 0x10b41f981890422 0x1024053400b8d9a 0x9d43ee866f0cc2 0x16cc04f83830716) (w 0x195c21281ff04a6 0x101c46f814b0cbe 0x129c24386dd02a6 0x624239800b0a7a)) (q (w 0x250421683f30d9a 0x1b6c19d82110d4e 0x12240cc84068017 0x22e09c83a70172) (w 0x1364026815d00f1 0x14fc2a3842d07e6 0x87408940a79282 0x26041288443059a)))) (q (q (q (w 0x22c05381830452 0x151c29f810d0272 0xfcc26c800b07b6 0x68c1088941085a) (w 0xa1c02483fc8017 0x100c05984368093 0xb4c2f980931182 0x10b4108831d0092)) (q (w 0x2132024c4d907e6 0x10b41f9804904e2 0x129c0c486cc8093 0x22e21683f30a8e) (w 0x13424a81f30a61 0x110c0d18183030a 0xb2446083230116 0x144a081d9080e))) (q (q (w 0x10b400188d90506 0x2c10884d907e6 0x264c129862c800b 0x93c36681d10706) (w 0x52c02486c90db6 0x260404586d70676 0x2504002815902ae 0x1074239800b0d4e)) (q (w 0xfcc216800311b2 0x127a053c21109b2 0x198c0e980570fee 0x29c0da81c1010a) (w 0x9c011814b08e6 0xb1435386d70896 0x26044a0808b0886 0xfcc216821102ae)))))) (q (q (q (q (q (w 0x432011c00502b2 0x8a40e8881d126a 0x62402681a509e2 0x1b5c22182cd0046) (w 0x9c4c0844b0116 0x140ac81570056 0x250421683f309b2 0x1636d82110d4e)) (q (w 0xfcc0c483c30d99 0x1222011c00b085a 0x4344c08139132a 0x5741ed85f30306) (w 0x1e42a68283050e 0x250421683f309b2 0x1240168023000a 0x2502013c2110016))) (q (q (w 0x9a015c0230a66 0x9e24c802b041e 0xb403f81150cdd 0xb1c3ed81f5012a) (w 0x129c202802904de 0x1401180270dae 0x1b6c00580490d92 0x8444a0842d07e6)) (q (w 0xb3c1da8114800b 0x10cc17488c10cde 0x7d41e689fb005a 0x18b43ed85a30f1a) (w 0xca40e689930c6e 0x1a9c0e883f30312 0x150436b85110422 0x1b744a085430d9a)))) (q (q (q (w 0x2e216800500d6 0x19bc46c80b9091d 0xc9c09181270096 0xfcc0c484d905f2) (w 0x144410886a703a2 0x1b2402485410dae 0x25042a186cd0016 0x10b4002806b0dba)) (q (w 0x732005c361000b 0x2e002800b06b6 0x18b2011c1190009 0x264c1c184ef0ff2) (w 0x7442ff86c90132 0xfcc0c4847309b2 0x1b5c10886a7085a 0x13ac00586db0046))) (q (q (w 0x1f7c29081f1000a 0x1421684d909d6 0x162758004804f 0x17fc28583830d91) (w 0x237c32b875b000a 0xfcc0c4847309b2 0x1b742788023085a 0x1600586db004e)) (q (w 0x12005c35b0d95 0x9641f04005841e 0x1610580048047 0x1b5c226801d0db5) (w 0x1436782110d4e 0x24dc49988c0804f 0x1f5c04f80d1079a 0x13641a586cd024e))))) (q (q (q (q (w 0x2544337831d06c2 0x1b3c353844d0db6 0x10d4229402b800a 0x42c09381e70fae) (w 0x24cc20b80150d9a 0xc740e8834f07fa 0x113436d89510cde 0xac06886cf0dae)) (q (w 0x1f6c1b080270d96 0x1a9c36b800509b2 0xc1c1f540158422 0xf0446083a9004f) (w 0x8d40bd402b827a 0xeec015866300ae 0x297a015c15106b6 0x3a2016c129125e))) (q (q (w 0x198c09b80ed00a2 0x80c04f82db005a 0x34401586cd028e 0x1b2426c84e91052) (w 0x5441ad820f002a 0x1b5c22686db03a2 0x1b3c3ed82110d4e 0x1444b7402b800a)) (q (w 0x27c16d813701d2 0x1b2441481470406 0x1a9c0e886cf02a2 0x150c366820f09b2) (w 0x113436d835b10c6 0x1436787db0d4e 0x20a402b80e88093 0x150c36680490cc6)))) (q (q (q (w 0x74436d802b10c6 0xd6c3ed8151089a 0x1b3c36b82110d4e 0x1b2c00a86c9000a) (w 0x6ec22687da8057 0x54364802b0042 0x1a9c36b80050d9e 0x2bc0b640158422)) (q (w 0x19ca015c31d118e 0xeda024c6710042 0x97a025c1510f66 0x1682026c04b06e6) (w 0xe0c3c5406b9486 0x16843e2859f0c16 0xc425c849080f3 0x5610580148063))) (q (q (w 0x105400a8363038d 0x54403c81f880ff 0x1b3c25e820f0676 0x1fc1c184f10b3a) (w 0x1436786c904c2 0x1f6c3058804810b 0xfb4189832d0bba 0x1b7401289990016)) (q (w 0x1b241c18261010a 0x14367807f002a 0x1b741b08024810b 0x724405408b802a) (w 0x280400f811b02be 0x1342c185e50cae 0x103c04584f106c2 0x1b3c00a842f0932))))))) (q (q (q (q (q (q (w 0xaa00fc085000a 0xff449988cb0176 0xd4c18e80d1079a 0x1426c801f0d96) (w 0x7e3ed80850d16 0x182c32883e50919 0x19bc2cf85a30172 0x9436e87e513ce)) (q (w 0x12d43ed815106c2 0x54042801f097a 0x1600286cf00fe 0x1600282110d4d) (w 0x54020834105c9 0x10400580050db6 0x1600a80050db6 0x2e13081510061))) (q (q (w 0x95a002c20b0009 0x56076826b00b2 0x7e18e8353066d 0x961bb84f307e1) (w 0xda2015c31f068d 0x1ff428440318262 0x20c0cb806e8083 0x3c245406f8112)) (q (w 0xeac4ca839b00ff 0x1fe009807e810b 0x422013c13b004d 0xd9c03f408b88f6) (w 0x13ec29b84230a36 0xe841da807e8133 0xe741d7807e814f 0x182c32880408167)))) (q (q (q (w 0x1060fc859f0b46 0x9a072c4f11039 0x2dc19d40278756 0x3a600a82f0816f) (w 0x3ae08181b30241 0x1a61af80bb00d1 0x89a081c2070675 0x7d4109410983ea)) (q (w 0x4660fa815a8217 0x26ea08dc2230675 0x7d417f413b83ea 0x54e0fa8428828f) (w 0x12220abc1f50431 0x1437d415983ea 0x215c14d415b8e02 0xec403f415d82f2))) (q (q (w 0x1d743ec416d873e 0x2ec323417b8716 0x62625a81ec830b 0x283a0c9c0210375) (w 0x2b41554197829a 0x82c36540ad816a 0x6660e889cc816b 0xf820cec14b0c75)) (q (w 0x20b20cfc127075a 0x68e1c1855908de 0x2f205ac0b50e15 0x49c4b684c1099a) (w 0x12ec0b08640817b 0x7fc0fd814d029e 0x69610d84a282c3 0x1ecc07f801b03fd))))) (q (q (q (q (w 0x8ec35b401b8aea 0xe601c855e81ff 0x14620d9c22f0a51 0x200c0d683d50a9e) (w 0xa520cdc0050336 0x11420d6c25d05ea 0x26440c941b582be 0x70611e824a8377)) (q (w 0x106a0e3c9190e15 0xb7c39641d381a6 0xae409d851a83b3 0x11243b041f189f6) (w 0x7d602e801c83e7 0x80e03283190231 0x9f2103c4f304c9 0x7ac0a781610dc2))) (q (q (w 0x7ec0ff84bb03d2 0xa5400c803882c3 0x23543644019853a 0x1d041c1815a8073) (w 0x1a020adc40f000a 0x1b220b3c16708d6 0x7643a141ff9092 0x12b408441d98e16)) (q (w 0x60c0c3809900fe 0x140068535079e 0x3629b84d709f6 0x28aa01fc03f0531) (w 0xc0c324409980ea 0x60e10587008213 0xd6c00280cb121d 0x58604f81608197)))) (q (q (q (w 0x61e1d7839d001d 0x92411681c905b9 0x1fa107c4c1048a 0x6f2109c3cb07a2) (w 0x43c40180ad00b2 0x19409b811f0226 0x1b3c450851c8227 0x2dc07582030016)) (q (w 0x204001868b013e 0xcc16082c500e2 0x3fc02c8065026e 0x46c1ad810a8007) (w 0x75c00181150f5e 0x1c4040812101e6 0x4dc4a886c900b2 0x2304089806501a2))) (q (q (w 0xe34583cd07a6 0xd6c08d80990215 0x4dc13583ff00b6 0x3c42f9403381a2) (w 0x2b4227810f0066 0x19409b868b0006 0xe1e683d31182 0x1b62019c0b9039a)) (q (w 0x1ebc00181cd06c2 0x72019c0590066 0x542f9826d0222 0xd8447f80b1067e) (w 0x1b2c0e680b90db2 0xc01981370d16 0xabc11086488007 0x7600382ab0566)))))) (q (q (q (q (q (w 0x20ba019c56b0325 0x4dc1354081800a 0x2de15482b48133 0x64a075c6ad0325) (w 0x10ec22c411191a6 0x36e09a80da8227 0x22a08ac43b0c3d 0x29400d408b88fa)) (q (w 0x29648981928037 0xc52022c2330089 0x13c40d4411b8706 0x5609b8014823f) (w 0x3fa016c1cf0059 0x14140fb41358422 0x8341f787770286 0x185c2df817301fe))) (q (q (w 0x181c51382550bd2 0x64c18988b30bca 0x77c07f414384c2 0x17602e80fe82e7) (w 0x5ba07fc20901fd 0x5c408c416f82e2 0x6a60b881e08233 0x27c2085c1710215)) (q (w 0xd4482417180a6 0xc4c0a185970922 0x165a01ac15104c2 0x5c4405414384c2) (w 0xfc0bb4171909e 0xfe2dd858300a6 0x1ec37c806b03f1 0x22f417a82d503d2)))) (q (q (q (w 0x9844de829d0532 0x2a4280868902a2 0x116a035c00b0146 0x59414f82d90526) (w 0x1e430589d70c7a 0x5fc0f481f90b3e 0x4fa03cc15104c2 0x15e42d582770356)) (q (w 0x5c428088bd0002 0x187434485b700f2 0x9840a8803f047a 0x28c05485830c5a) (w 0x64b887350016 0x17742cf84691049 0x1be41b6897d0c16 0x1a242db82910002))) (q (q (w 0x54401f806b0016 0x1cd42c185bb04c2 0x182c2e0400192e2 0xcb42f085dd0b46) (w 0x6b4177807b0df2 0xfc3448001052a 0x98439a89710b76 0x50c00580a902a2)) (q (w 0x1c544c487010003 0x1432035c0b506b2 0x193c51240798706 0x1ee2f087c50b46) (w 0x7209fc5390889 0x26009800f0012 0x4e36589190da1 0x596002894f09d9))))) (q (q (q (q (w 0xa5c25f825b0339 0x5de02b87e90fea 0x10620cec90b122d 0x10c48b41ab84da) (w 0x136c002831d121a 0x2ae11880aa8087 0x227a0d6c4150e29 0xfea0dec22f0902)) (q (w 0x115c3ea845702aa 0x85c0d484ae82ab 0xf1c00441a9892e 0xf1400441d7877e) (w 0x786231800883bf 0x220fbc0770011 0x80e1e781f987ae 0x2b4104c13711c5))) (q (q (w 0x5d40f381b4841b 0x44a0bac14d05ee 0xe3408941b5857e 0x6d20f3c50b0a12) (w 0xe0c03c882d0f9a 0x129442340798eb6 0x27d20dac6110eae 0x8220bfc17f022a)) (q (w 0x2ec00e42118172 0x86609b8966842f 0x4b410c81f70111 0x7dc181800883ef) (w 0x198a0b9c17312ce 0x148a001c6db0006 0xf4c03f41f790ba 0x27ca03fc467079a)))) (q (q (q (w 0x98a10cc9610992 0xfa4004421d800e 0x1d409083d3020a 0x4b406f88030472) (w 0x1be206fc007079a 0xc40564105841e 0x88603283090412 0xa440180ad022d)) (q (w 0x10ac50c806d042a 0xa6003846307e6 0x117c01489a11431 0x832014c4390022) (w 0x31c0048031076a 0xa41e980df079a 0x8840044029800e 0x1c1e683d301be))) (q (q (w 0x2b41da8008815b 0x44a056c3cd07a6 0x1d0a063c2f713ce 0x4d436c40df87aa) (w 0x4b40b9411781fe 0x2bc06e801c825b 0xf2c0f04173863a 0x51a0f0c3d10ee6)) (q (w 0x14dc10981f108da 0x136c00287730efa 0x262427c414783c2 0x1c040f0c31d0682) (w 0x2dc32441f18cfe 0x11944be4097812e 0x2e433c420d82a2 0x88605c8676842b)))))))) (q (q (q (q (q (q (q (w 0x884111c3d30665 0x96c04f8215041a 0x856002801f119a 0x7c410a81830071) (w 0xdcc28183830716 0x11dc10d4183822e 0x18c450684a312c2 0x1b8c2d585af0f66)) (q (w 0x7c609381d105f2 0x85610682230e45 0x27c0b9872d04b6 0x26242108633066e) (w 0xdcc1a08701063a 0xd04000421b822e 0x119c0cd810a8003 0x1c8c3a4800701a2))) (q (q (w 0x1d041ed83730002 0x86c1c2867f0306 0x87c39d4221822e 0x18c450681a4844f) (w 0x7442d585af0f66 0x886110872c834b 0x199c114c0ad0215 0x8ce3a08231805a)) (q (w 0x19fc0c181170656 0x1b6211dc21b070a 0xe6433381370052 0x20e413785f7072a) (w 0x28640a5825b005e 0xfcc008842b08be 0x1d0408b800b0e46 0xe1433f83290306)))) (q (q (q (w 0x1cb4110823b0436 0x1db450385168023 0x153c0cc862b00fe 0x439183d50e86) (w 0x60c3a083db06e6 0x1cec10d8011022e 0x168c3b681f68053 0x66423a86370c56)) (q (w 0x3060e880c0805f 0x694318847712c1 0x8c408b41a58b5e 0xe1433f81830e82) (w 0x7de10d832b0052 0x180413b85b30209 0xbec02b83990fda 0x1bbc39a80ad0cce))) (q (q (w 0x1d0c00883850cfe 0x86c005872312ee 0xdcc014811703ee 0x4636c81830e82) (w 0x4a433380ad0db1 0x19fc0c187410022 0x46014821b070a 0xa609b80d101d1)) (q (w 0x13ec29b84ad0425 0x3a60408010815b 0xdcc04f88cd0fb9 0x259438141058022) (w 0x7f425b81f283ef 0xdcc4a881f683e7 0x1f5c0f841f78fba 0x7c61c48379024e))))) (q (q (q (q (w 0x7dc379873d0d02 0x1bdc0f8873e83fb 0x88c24941f18d06 0x9cc00f825b03e6) (w 0x7426d80d5122e 0xc7431988cd015e 0x1c8206ac35306e6 0x96c06a820d0446)) (q (w 0xdcc0a381f1003e 0x6cc42d82c281ab 0x6943b687b305e6 0x9243eb85a90b56) (w 0x7441c48379024e 0x1b7c37f888d0ce2 0x51c0f880d50dfa 0xdcc08281f703fa))) (q (q (w 0x440028183022e 0x6fc4b740d581d2 0x32c0168669026e 0x416195835b013e) (w 0xf742e484770941 0x63c0b180c1047a 0x181c2c5862d106e 0xe041ba897d0c1e)) (q (w 0x3060e889710656 0x19aa09bc3d50e4d 0x14065802d0052 0x1c1ad809f09b6) (w 0xcac0608137015a 0x1be2014c52b020a 0x1fa407a801904ee 0x18ac31786110eda)))) (q (q (q (w 0xcac05182f90332 0xa401b801992e2 0x642b340298a56 0x59c33d867d028e) (w 0xe1419483730052 0x1b72014c00b0033 0x21dc1058137015a 0x6401740298052)) (q (w 0x1a0a014c52b0052 0x59c33e8147005e 0xca41c280190052 0x60c08b837301aa) (w 0x7a00cc0e90022 0xa638187250446 0x12644d6820b14c1 0x832014c02906b6))) (q (q (w 0x7c466825b013e 0x45c1b980290fba 0x6407480110306 0x20a40168002803f) (w 0xdcc4d6820b0862 0x82c01c402986b6 0x7fa014c0290652 0x7c19480290416)) (q (w 0x45c0c180110032 0x661e184150023 0x7e18083070011 0x1c52014c3c30829) (w 0x4600880190786 0x6639e83830dfd 0xb642185bf02b9 0xbe1d8839f0011)))))) (q (q (q (q (q (w 0x62a01bc8b90c91 0x1c5174039800e 0x3060038888815b 0x113a043c007010d) (w 0x1c0a240cb800e 0x3a60038a2281ab 0x52082c007062d 0x1c0cd4015800e)) (q (w 0x1e003813e822f 0x5ca049c0930039 0x6aa09bc8cb0c66 0xf40f1413f8176) (w 0x49c39d801105f2 0xf61e187150cfe 0x262418e838f026d 0x4fc04941378682))) (q (q (w 0xd044c480dd012e 0x8540f14093863a 0x108419b809f04b6 0xd044c4831d030e) (w 0x114409880fa812f 0xbec1e6822b0cce 0x19fc093817b1212 0x1d0448b804702fa)) (q (w 0xd044c48933012e 0x89427280d7063a 0x1c5406f872d0db2 0x440cf8700808f) (w 0x11e33f80470e2a 0x245c1e682e3026d 0x67c38083550126 0x1c5433f803d0022)))) (q (q (q (w 0x1b6406b804709c2 0x49c00888c8807b 0xf43a087150cfe 0xf7a01ec3c301be) (w 0x18d43c982f90022 0x1cb43a181e30332 0x11e1ea87150e76 0x24e4f6878107f1)) (q (w 0x5617883250029 0xd3433382290079 0x14c0e040978022 0x5d4370859102f2) (w 0x149c115822d0482 0x168c3b6879b037a 0x1944322864b0b16 0x24c36c80a30152))) (q (q (w 0x13c42ac88c91132 0x1c040f180970e82 0x1cd4377801106aa 0xbc2049c72d0e86) (w 0x1b6409580d109ca 0x35e01e80b9063a 0x1b6404f84e50029 0x19843a080d10ab2)) (q (w 0x1c041a680970cce 0x4404981e301ae 0x11c1ea803d01fa 0x5b2023c3c30e2a) (w 0x138406881e11266 0xf4c0534093863a 0x80a04bc07f043a 0x25c08b854f076a))))) (q (q (q (q (w 0x1c8c01e86d900fe 0x344023834100d6 0x25e27883f480d7 0x1ac3a083d50e86) (w 0x1cec1aa870105f2 0x1fc391406b8e2a 0xed42fb821d0286 0xbe4008874907be)) (q (w 0x24c38080d10e76 0x1fe085803d008e 0x153c03f80970e81 0x24c38083d50e86) (w 0x1cec17c8047007a 0x1ae0f1806b0e2a 0xc740f089330fa5 0x8ca03fc4e1079a))) (q (q (w 0x1c8c22f8a1904b6 0x140c03581e3008e 0x78a049c715007a 0x24c000c7150002) (w 0x24e01e89510e02 0x1fe068835500fd 0xc2425584730a45 0x13c42a5874908c2)) (q (w 0x199c0d186570a42 0x1c040088715069a 0x10ac3a0803d00fe 0x439180df008e) (w 0xf4049807f0e02 0xf0c03581e3008e 0x66201ec1350003 0x20429782f91386)))) (q (q (q (w 0x401e83c3082a 0xf54000852b0022 0x4ec04181a8807b 0x38c19b851f0596) (w 0x15040c3846312ae 0x11e49d80b9000a 0x404184805f0061 0x9d43378663024e)) (q (w 0x158c42f85ab0ae6 0x2e4023820b0db6 0xa34007893b013e 0x245c0ce80431266) (w 0xd6c26d8005063a 0x3e1e680d1026a 0x198c021c6610029 0xd340cf809f054a))) (q (q (w 0x143648a610016 0x4d424c835b09b6 0x198a023c00f01a2 0x48c04f82a5002a) (w 0x1b244648559069a 0x10c33540158db6 0xd3404a809f0ace 0x543a287050ab2)) (q (w 0x136c0028047135a 0x3c068813506b6 0xf41ea80290416 0xe2000c0110002) (w 0xd7c145400f81e6 0x560ca88528023 0x1bc41348073001d 0x1dc04d88f50192))))))) (q (q (q (q (q (q (w 0x1272007c4870606 0x21c45d40298a72 0x1f8c1738a5a807b 0x20843b881ca8087) (w 0xe0c4048742808f 0x142415d80c680bf 0x1ae32285990bea 0xbe41ef83350aa9)) (q (w 0x1de0b6821080e7 0x1fe093821f01fd 0x1e9c1b783e707b1 0x10c0b480750282) (w 0x4a405680c10cce 0xecc10e82271372 0xb7c39684e30a9e 0x1cec3a1812b019e))) (q (q (w 0x21e05c83db0e16 0x24e27887eb13e5 0x8b42bb808b0ebd 0x1c5c012847d0126) (w 0x74417c84f1008e 0x1d04043841a804b 0x3fc0e881e5004a 0x1bbc39d807f0cfe)) (q (w 0x1c2c36c87430e6a 0x273c4b640258002 0x1fe0578216808f 0xbec483408780e2) (w 0x424037408b80ae 0x1c409082ad06de 0x4c405780bb0de2 0x53c45e86a080df)))) (q (q (q (w 0xc6c0628a110aba 0x1d1c04ac163097a 0x1cd43ab8737038e 0x78c023822d024e) (w 0x25e3a180010e16 0x12c437488ed054d 0x49c2d485f5041e 0xe643ca8274813f)) (q (w 0x7ec05080c4814f 0xd0c1a284b704f6 0x16ac14081af0f66 0x163c2b880bd0c46) (w 0x12c422e86e911da 0x27c3b68757024e 0x23e04789f68143 0x213c188892b0e45))) (q (q (w 0x9ec029803b0686 0x162c00b840b011e 0x1bc3ab84c10b46 0x8ac170838f01fa) (w 0x71436c80cf12da 0x28430085b30492 0x9424c809f012e 0x199c09886ef0e6a)) (q (w 0x111c38081e3014e 0xf6c093841f0e82 0x5e000870b0e86 0x1c8a01dc16b009d) (w 0x57c00d840302e2 0xcf410280ef01f2 0x23419081ef013a 0xe3c00b803b003a))))) (q (q (q (q (w 0x1c0407e806f05c2 0x138c223841f0e82 0x8b42c585f70e5a 0x10c0938249038a) (w 0x18042d9896d0456 0x126404f80970142 0x33c3778735004a 0x29c33381310db2)) (q (w 0xf6c3a1870b03c6 0xd4400e40178002 0x28641f9807d0806 0x7d402d805908be) (w 0x25b41158043002e 0x4c405086010b66 0x1cb427180a70cce 0x1d04067809f012e))) (q (q (w 0x49c223841f0e02 0x1b643a187350dde 0x12641ed80010e16 0xd0a00bc1e3004a) (w 0x1d5c1398043118a 0x16c097401b8eda 0x16e1d980d480b3 0x3e4b3800f0c91)) (q (w 0x55c017c2b1005d 0x1d2c115800f03ba 0x184204805b0e82 0x36402c803b003a) (w 0x199c33f80250172 0x1b64067801b0eda 0x5c0f180a70cc2 0x438583db0e86)))) (q (q (q (w 0x9ec4828558801f 0x64c02f803302b6 0x438587010836 0x259c01b401b8e86) (w 0x2e4204815703ba 0x2b4021803a806f 0xdc03080630de2 0x19143a0889906e6)) (q (w 0x364007805b00b2 0x19fc012801b0172 0x78c05386610cce 0x33c00b800107b6) (w 0x1342007c6d90e86 0xecc065401b8472 0xf6c01780368077 0x1c407987a6805f))) (q (q (w 0x18c37880ad0072 0x6c01d802f00c2 0x1c0405c80d900b2 0x3c39682790066) (w 0x29c3338661019e 0x438586d90e86 0x19fc0f1802507b6 0x4a4045400f802e)) (q (w 0x69c0e48180802f 0x7b440888cf09ea 0x1cec01487410716 0x3fc0dd8701043e) (w 0x3c29087350db2 0x6e09380010e16 0x49c1c581891025 0x55c0ca883a804b)))))) (q (q (q (q (q (w 0x2e41d88077021e 0x78a014c0650256 0xb043e140338216 0x1940d8808312e6) (w 0x1d402c8203061a 0x12cc01d80d907ae 0x89c09181290cce 0x106c1d980b90066)) (q (w 0x19fc1ed8001001e 0xa201bc1e30036 0x862014c0d900b2 0x13d42d981910c62) (w 0x18042fb85fb096e 0x1c041c180cd07ea 0x199c10183d70052 0x1d04019821f0252))) (q (q (w 0x1cec17c81e3006e 0x19fc00785210e6a 0x17409640298036 0xee1d9803c806f) (w 0x80c02c8065005d 0x4ac06c80a70cce 0x19fc01486d90076 0xbe0f1800f0036)) (q (w 0x69c0e4815100f1 0x204446780230bee 0x78c0c983830222 0x4385802f0e02) (w 0x1ea011c0290932 0x1c8c01dc82502a2 0x25cc163816f051e 0x16407881ef021e)))) (q (q (q (w 0xd94189838301da 0x239c4d7802f0e02 0x19418487410062 0xf3c1018037000e) (w 0x48c0948667019e 0x19fc01486d90046 0x1c2c00783db0036 0x21c04440078002)) (q (w 0x3e067813101da 0xe5a00dc15303b1 0x266c47b4023878e 0x1c52014c3bf07d6) (w 0x1c2a017c0070266 0x1cec00080070036 0x5ac11583f68037 0x24c03f833709c6))) (q (q (w 0x1524014833f03b2 0xcc0f1801b0e82 0xbc003871506be 0x1cec38087430002) (w 0x1c0400387150046 0x1c541e48033019e 0xef400f401b800e 0x81c2e2402987d6)) (q (w 0x177432d849b048e 0xb201bc5af0c9a 0x1cb427183f312ba 0x74402b82fd03aa) (w 0x540ab402d8c62 0x256c0328209023a 0x199c07381b9060e 0x7943918037005a))))) (q (q (q (q (w 0x1cd437781d1089a 0x19fc09c80210066 0x1cec0c987430376 0x4385801b03c6) (w 0x21200ac0070e2a 0x6ec33f8015078e 0x438580070e2a 0x9c0dc40158036)) (q (w 0x1c8c01b802d0cce 0x15240e8844d03ca 0x1d0c0dd867f002a 0x1c38a87350dde) (w 0x840f1873b0066 0x4385801b0326 0x5600387150792 0x1c2c1af81bb0e01))) (q (q (w 0x6e00387150002 0x65c1bf83930905 0x1db43ad87f51132 0x3942d485ab0b5a) (w 0x13c40e781250662 0x6ec38080d30e82 0x5400387150dde 0x1cb401780010e16)) (q (w 0x78c02b867f0e86 0x12c52640218cce 0x12a408c840d0e46 0x68403382cb02be) (w 0x164018804f001e 0x438580af00fe 0x1a41f181e30066 0x1c5400a830b0372)))) (q (q (q (w 0x3dc082400f800e 0x239c1008321013a 0x6dc165896b00b2 0x3c19f801101da) (w 0x41e381b90512 0x84185801b03c6 0x1c54396802f002a 0x33c011867f000e)) (q (w 0x438581bb0e02 0x1c38a80330cfe 0x44c117874a801f 0x52c08c89eb031a) (w 0xdcc1c981850546 0x1d6c02688990e46 0x112c380876d0f66 0x3940dd85a90b56))) (q (q (w 0x199c0e781250662 0x6c00a849903c6 0x1c2c00381530e82 0x41a008c7430002) (w 0x1442d2402181b6 0x8403f80ed036e 0x160c32b85270456 0x2dc3918151009a)) (q (w 0x33c27884e30372 0x540dd8701077e 0x54c3a087430066 0x6c000870b03c6) (w 0x19fc0078011027a 0x160a007c0070e2a 0x3a008c9bd0096 0x3e00387150792))))))))) (q (q (q (q (q (q (w 0x4439182670371 0x15c1af83a7046e 0x1c5400781e3039e 0x5342414011800e) (w 0x1d6c32e84bf040e 0x17b42f285eb0b16 0x1bbc0dc8747056e 0x1c040c984f10626)) (q (w 0x438581e30022 0x1cb43a180070e2a 0x36402c84008037 0x1c540078033019e) (w 0xb5c08d4021800e 0x96c19682950a46 0xb443c685bf0cba 0x11842f285e90bd6))) (q (q (w 0x1c8c0dc874700ca 0x843808313006a 0x13c424c87350dde 0x1d0c09c81d30e82) (w 0x43858279001e 0x199c18581e30e5a 0x5400387150036 0x861d581b88037)) (q (w 0x1c38a800f0036 0x26f413082348037 0x90c3d0889e8047 0x195c3ad81e6804f) (w 0x9c46f822f045a 0x76c01c8473031a 0x1c8c21583f300da 0x11400887010046)))) (q (q (q (w 0x138c2788499078e 0x33c0e780570036 0x4e40e987410cce 0x78c00a800f0002) (w 0xcc3a180070e2a 0x55c08e809a8023 0x19401889af12b6 0x3c09c81d30372)) (q (w 0x1c54008830b0002 0x3c0108015000e 0x1c541e480070e2a 0xb7c4174007800e) (w 0x405a8007000a 0x14bc003852b001f 0x87c09a4011800e 0x5609386d7000e))) (q (q (w 0x3a41be83d70165 0x1241b08165001a 0x14dc10584d7002a 0x6b400380010022) (w 0x4600080b4801b 0x1ca00ac135000d 0x1b5c36886db0716 0x3400380050022)) (q (w 0x1c0a480070416 0xe8c0eb400d835a 0x7c187401187d6 0xefc1f5899b12ae) (w 0xd8c1d2827f01c6 0x1c43481cd0a86 0x3ac364401b8002 0xf24382402189e2))))) (q (q (q (q (w 0x1b42010c0210376 0x1db407a4023800a 0x9e37185a90c22 0xd741df801f0021) (w 0x494331810d0266 0x4628183db004e 0xbf40bb81cb02c1 0x1ecc2d486110b5a)) (q (w 0x16bc31885ab0eb6 0xa41d181de803f 0x9e29f835d027a 0x9c331801f0661) (w 0x4436e86cf077a 0x25c41ae802304f2 0x140e885f1089a 0x1c00d81350042))) (q (q (w 0x3600080b5001a 0x14ac006820b000d 0x1c105866f000e 0x460408006801b) (w 0x6d200dc52f000d 0x128c2b4862b0456 0x135c29b87730896 0x4416f82f90036)) (q (w 0x1c05a800d0766 0x40d6801503a2 0x64c3ee800710d2 0x14ac0008007016a) (w 0x2e413f401b800e 0x64c00d87dd10d2 0x340038001016a 0x7e1b080068037)))) (q (q (q (w 0x82c00e89f90cc5 0x1cc1b980b1030a 0x2e42268493002e 0x6c05a801f0102) (w 0x40d68015000e 0x76003852b001a 0x13a420382850231 0xac05f84031336)) (q (w 0xd741d38339099e 0x4e411b849302b2 0x5422683a70172 0x74003801b0a06) (w 0x14ac003400d801a 0xc4c2aa400d801a 0x343ee401d8706 0x405a801d000e))) (q (q (w 0x760d680110036 0x1f340a686e10149 0x2a4051875b04a6 0x17943a3401f8ab2) (w 0x14395801f0043 0x6439886eb000e 0x438486ff0626 0x3400d85030e26)) (q (w 0x14ba006c015003a 0x34003800f0792 0x75a006c0070a56 0x1102007c35d05da) (w 0x6621e843f0c2a 0x1d2c0cb822d0225 0x197428482bd023e 0x17ac2d9858b0eb6)))))) (q (q (q (q (q (w 0x1d641a485ed0bca 0x188200dc4f104f2 0x11542cc83770eda 0x25c402089e70f0e) (w 0x179200ec15109e2 0x7a41a181c304be 0xfbc0aa801d097a 0x13c400080b512e2)) (q (w 0x283200ec47f0902 0x4542ab806b0122 0xaec1bb85c902fe 0x1d6c2fa850b0a12) (w 0x17b42f287570b46 0x6c1a4805300aa 0x13c44b8800d0932 0x278c00e847f0902))) (q (q (w 0x6e00080b504f2 0x53c2b784130f0d 0x7e4b88a11018a 0x17d403582bb02fd) (w 0x7c0b187370c8a 0x12644f783430636 0x12042788971001a 0x9e44f1801d08fe)) (q (w 0x7600d8001016a 0x1ac32e822d0e95 0x126400e87570bd6 0x278c24084f1001a) (w 0xa00ec001016a 0xd0a001c6db0766 0x1d5c39b8013012a 0x49c023809f045a)))) (q (q (q (w 0x1c00280030cde 0x6400b827912e2 0x1c1058001016a 0x21941bb898c8007) (w 0x185c2fa88990576 0x17942f487570eb6 0x12f40f5847f0686 0x6c00e89e30976)) (q (w 0x9e400c800309e2 0x2d400a89710022 0x14bc00387dd0002 0x11c40fc4003800e) (w 0x124a002c53d0822 0x1c1b08013865e 0x231a00bc00d0006 0x30c18880b90132))) (q (q (w 0x941a487470cde 0x16ac2f282750cc6 0x1c1b08279009a 0x1b6a00cc001016a) (w 0xcbc00b8019000a 0xc00683610416 0x1f740088015000e 0x4cc0074003800e)) (q (w 0x6b4003800d0a8e 0x1f7400340038006 0x68c01040038006 0x4400680070862) (w 0x405a81930626 0x5401d84930006 0xc4c0c980070706 0x1600080b50006))))) (q (q (q (w 0x266c18283bf0011 0x64c1c8867507d6 0x151c1b980b50006 0x6b40038363001a) (w 0x1d1a004c001000a 0xc4c44c86450eae 0x405a80030326 0x1c004852f0022)) (q (w 0x1c1b1800d0026 0x2aa002c005035a 0xfc1c685bb0c26 0x38405180a90b2e) (w 0x9840a883ef138a 0x4413c80050016 0x2d40018193002a 0xe3ed80018002))) (w 0x1b62000c0010205 0x10006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h92 h100 h111 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1339 u122 122),Z2579,Z3764⟩,⟨Z400,Z1791,Z2824,Z3959⟩,⟨(R Z697 u30 30),Z2046,Z3155,(R Z4121 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2340,Z3508,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1536,Z2642,Z3817⟩,⟨Z465,(R u37 Z1876 37),(R (R Z2884 u52 52) u64 64),Z4014⟩,⟨(R u79 Z771 79),(R u121 Z2100 121),Z3211,Z4144⟩,⟨(R u85 Z1112 85),Z2365,Z3569,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1614 32),(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨Z504,(R u101 Z1932 101),(R u121 Z2935 121),(R Z4047 u60 60)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2170,Z3301,(R Z4165 u60 60)⟩,⟨(R u85 Z1171 85),(R u111 Z2413 111),Z3658,(R u85 Z1171 85)⟩⟩,⟨⟨Z284,(R u36 Z1726 36),Z2791,Z3896⟩,⟨(R u92 (R u76 Z601 76) 92),(R u111 (R u101 Z1986 101) 111),(R u121 Z3039 121),Z4082⟩,⟨Z943,(R u76 Z2265 76),Z3328,Z943⟩,⟨(R Z1229 u96 96),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3715,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 (R u76 Z1428 76) 92),(R Z2591 u122 122),Z3778⟩,⟨Z404,(R Z1812 u100 100),Z2839,(R Z3985 u27 27)⟩,⟨Z713,Z2053,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4129⟩,⟨(R u85 Z1068 85),Z2344,Z3514,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1548 u96 96),Z2646,Z3825⟩,⟨Z479,(R u101 Z1889 101),Z2903,Z4020⟩,⟨(R u32 Z797 32),Z2117,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4148⟩,⟨(R u21 Z1133 21),Z2369,Z3614,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨(R u76 Z541 76),(R u101 Z1937 101),(R u121 Z2939 121),(R Z4054 u27 27)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2195 u44 44) u47 47) u59 59),(R Z3312 u96 96),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u32 Z1193 32),(R u111 (R u79 Z2418 79) 111),Z3665,(R u32 Z1193 32)⟩⟩,⟨⟨Z290,Z1756,Z2797,Z3916⟩,⟨(R u92 (R u76 Z610 76) 92),(R u111 (R u101 Z1998 101) 111),(R u92 Z3096 92),Z4090⟩,⟨Z980,(R u101 Z2310 101),Z3339,Z980⟩,⟨(R u57 Z1242 57),(R u111 Z2469 111),Z3721,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 (R u76 Z1440 76) 92),(R (R Z2615 u52 52) u59 59),Z3784⟩,⟨(R u1 Z414 1),(R u36 Z1825 36),Z2851,Z3998⟩,⟨Z720,Z2064,Z3194,Z4136⟩,⟨(R u21 Z1083 21),Z2348,Z3521,(R u21 Z1083 21)⟩⟩,⟨⟨Z87,(R (R Z1579 u15 15) u27 27),Z2684,Z3829⟩,⟨Z492,(R u101 Z1895 101),Z2911,Z4027⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R Z2141 u44 44) u58 58),Z3242,Z4154⟩,⟨(R u85 Z1156 85),Z2373,Z3618,(R u85 Z1156 85)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1678 1) 37),Z2767,Z3879⟩,⟨(R u79 (R u76 Z545 76) 79),Z1957,(R u121 Z2943 121),(R Z4058 u27 27)⟩,⟨Z898,Z2250,Z3317,Z898⟩,⟨(R u32 Z1200 32),(R u111 Z2425 111),Z3680,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1761 u100 100),Z2803,Z3950⟩,⟨(R u79 Z645 79),(R u36 Z2017 36),(R u57 Z3106 57),(R Z4098 u60 60)⟩,⟨Z989,(R u101 Z2320 101),Z3425,Z989⟩,⟨(R u121 Z1280 121),Z2511,Z3749,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1481 85),Z2630,Z3792⟩,⟨(R u65 Z449 65),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2859,Z4008⟩,⟨(R u111 (R u79 Z754 79) 111),(R u57 Z2076 57),(R Z3206 u122 122),Z4140⟩,⟨(R u85 Z1107 85),Z2358,Z3563,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u79 Z1596 79),(R Z2699 u100 100),Z3833⟩,⟨(R u76 Z498 76),(R u37 Z1907 37),(R u57 Z2926 57),Z4033⟩,⟨(R u76 Z816 76),(R Z2166 u122 122),Z3292,Z4160⟩,⟨(R u85 Z1167 85),Z2379,Z3652,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z172 76),(R u101 (R u65 Z1704 65) 101),Z2776,Z3883⟩,⟨(R u79 Z550 79),(R u37 Z1970 37),(R u121 Z3027 121),(R (R Z4062 u27 27) u60 60)⟩,⟨Z929,(R u76 Z2256 76),Z3322,Z929⟩,⟨Z1218,(R u111 Z2429 111),Z3708,Z1218⟩⟩,⟨⟨(R u79 Z343 79),(R u36 Z1773 36),Z2813,Z3954⟩,⟨(R u79 Z657 79),(R u36 Z2028 36),(R u57 Z3118 57),Z4102⟩,⟨(R (R Z1014 u28 28) u52 52),Z2333,Z3500,(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2562 u52 52) u58 58),Z3760,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1375 92),Z2586,Z3769⟩,⟨Z401,Z1808,Z2829,Z3960⟩,⟨Z703,Z2047,Z3158,Z4122⟩,⟨(R u85 Z1060 85),Z2341,Z3509,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1545,Z2643,Z3820⟩,⟨Z469,(R u37 Z1879 37),(R (R Z2885 u52 52) u64 64),Z4016⟩,⟨Z777,(R u121 Z2102 121),(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4145 u60 60)⟩,⟨Z1129,Z2366,Z3570,Z1129⟩⟩,⟨⟨(R u65 Z118 65),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨Z512,(R u101 Z1933 101),(R u121 Z2936 121),Z4049⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3302,(R Z4166 u60 60)⟩,⟨Z1180,(R u111 (R u79 Z2415 79) 111),Z3660,Z1180⟩⟩,⟨⟨Z287,(R u36 Z1727 36),Z2793,(R Z3902 u27 27)⟩,⟨(R u92 (R u76 Z603 76) 92),(R u111 (R u101 Z1995 101) 111),(R u121 Z3040 121),Z4084⟩,⟨Z946,(R u76 Z2268 76),Z3331,Z946⟩,⟨(R Z1233 u96 96),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3716,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 (R u76 Z1430 76) 92),(R Z2592 u122 122),Z3780⟩,⟨Z405,(R Z1813 u100 100),Z2841,(R Z3986 u27 27)⟩,⟨Z717,Z2057,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4130 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2345,Z3515,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1553,Z2674,Z3826⟩,⟨(R Z481 u12 12),(R u101 Z1890 101),Z2906,Z4021⟩,⟨(R u79 (R u76 Z804 76) 79),Z2135,(R (R Z3237 u47 47) u59 59),Z4150⟩,⟨(R u21 Z1140 21),Z2370,Z3615,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1666 1) 37),Z2753,Z3876⟩,⟨(R u76 Z542 76),(R u101 Z1938 101),(R u121 Z2940 121),(R Z4055 u27 27)⟩,⟨Z883,(R u111 Z2207 111),(R Z3313 u96 96),Z883⟩,⟨Z1195,(R u111 Z2420 111),Z3666,Z1195⟩⟩,⟨⟨Z293,Z1757,Z2798,Z3917⟩,⟨(R u92 (R u76 Z611 76) 92),(R u111 (R u101 Z1999 101) 111),(R u92 Z3097 92),Z4095⟩,⟨Z982,(R u111 (R u101 Z2313 101) 111),Z3341,Z982⟩,⟨(R u57 Z1245 57),Z2487,Z3722,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u92 Z1442 92) u96 96),(R (R Z2616 u52 52) u59 59),Z3786⟩,⟨(R u65 Z440 65),(R u36 Z1831 36),Z2855,Z4000⟩,⟨Z721,(R u57 Z2067 57),Z3198,Z4137⟩,⟨(R u85 Z1103 85),Z2349,Z3522,(R u85 Z1103 85)⟩⟩,⟨⟨Z88,(R u79 Z1591 79),Z2691,Z3830⟩,⟨Z495,(R u101 Z1898 101),(R u57 Z2923 57),Z4028⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z2142 u58 58),(R u111 Z3245 111),Z4155⟩,⟨(R u85 Z1157 85),Z2374,Z3619,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u101 (R u65 Z1692 65) 101),Z2768,Z3880⟩,⟨(R u76 Z546 76),Z1958,(R u121 Z2944 121),(R Z4059 u27 27)⟩,⟨Z899,Z2252,Z3318,Z899⟩,⟨Z1201,(R u111 (R u79 Z2426 79) 111),Z3689,Z1201⟩⟩,⟨⟨Z332,Z1765,Z2806,Z3951⟩,⟨(R u79 Z647 79),Z2019,(R u57 Z3111 57),Z4099⟩,⟨Z992,Z2329,Z3428,Z992⟩,⟨Z1282,(R u121 Z2516 121),Z3756,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1490 85),Z2636,Z3810⟩,⟨(R u65 Z450 65),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2863,Z4010⟩,⟨(R u79 Z761 79),(R u57 Z2080 57),(R Z3207 u122 122),Z4141⟩,⟨(R u85 Z1108 85),Z2359,Z3564,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1597,(R u37 (R u21 Z2710 21) 37),Z3835⟩,⟨(R u76 Z500 76),(R u37 Z1908 37),(R u57 Z2927 57),(R Z4034 u27 27)⟩,⟨Z818,(R Z2167 u122 122),Z3293,(R Z4162 u60 60)⟩,⟨(R u85 Z1168 85),(R u111 Z2409 111),Z3653,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1712,Z2777,Z3884⟩,⟨(R u79 Z555 79),(R u37 Z1971 37),(R u121 Z3028 121),(R Z4063 u27 27)⟩,⟨Z930,(R u76 Z2259 76),Z3325,Z930⟩,⟨Z1220,Z2435,Z3710,Z1220⟩⟩,⟨⟨(R u79 Z346 79),(R u36 Z1774 36),Z2814,Z3955⟩,⟨(R Z669 u69 69),(R u36 Z2029 36),(R u121 Z3132 121),Z4117⟩,⟨(R (R Z1015 u28 28) u52 52),Z2335,Z3501,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2563 u52 52) u58 58),Z3761,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1393,(R Z2588 u122 122),Z3775⟩,⟨Z402,Z1810,Z2837,Z3982⟩,⟨Z705,Z2051,Z3166,Z4123⟩,⟨(R u85 Z1062 85),Z2342,Z3510,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1546,Z2644,Z3821⟩,⟨Z476,(R u37 Z1885 37),Z2886,Z4017⟩,⟨(R u32 Z791 32),(R u121 Z2106 121),(R (R Z3233 u59 59) u64 64),Z4146⟩,⟨(R u21 Z1130 21),Z2367,Z3610,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u101 Z1934 101),(R u121 Z2937 121),(R Z4051 u27 27)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3304,Z4167⟩,⟨Z1182,(R u111 Z2416 111),Z3661,Z1182⟩⟩,⟨⟨Z288,(R u36 Z1728 36),Z2794,Z3914⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 Z1996 101),(R u121 Z3041 121),Z4086⟩,⟨(R Z962 u27 27),(R Z2270 u100 100),Z3333,(R Z962 u27 27)⟩,⟨(R Z1234 u96 96),(R (R Z2461 u44 44) u64 64),Z3718,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 (R u76 Z1434 76) 92),(R Z2593 u122 122),Z3782⟩,⟨Z406,(R Z1814 u100 100),Z2849,Z3992⟩,⟨Z718,(R Z2058 u100 100),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4133⟩,⟨Z1076,Z2346,Z3517,Z1076⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1557 32),Z2675,Z3827⟩,⟨(R u76 Z486 76),(R u101 Z1891 101),Z2908,Z4025⟩,⟨(R u79 Z805 79),(R (R Z2138 u44 44) u58 58),Z3239,(R Z4151 u60 60)⟩,⟨(R u21 Z1142 21),Z2371,Z3616,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1672 1) 37),Z2764,Z3877⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 Z1939 101),(R u121 Z2941 121),(R Z4056 u27 27)⟩,⟨Z894,(R u111 Z2214 111),(R Z3314 u96 96),Z894⟩,⟨(R u32 Z1197 32),(R u111 (R u79 Z2421 79) 111),Z3668,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z296 u69 69),Z1758,Z2799,Z3943⟩,⟨(R u76 Z613 76),Z2011,(R Z3099 u122 122),Z4096⟩,⟨Z983,(R u111 (R u101 Z2316 101) 111),Z3412,Z983⟩,⟨(R u121 Z1274 121),Z2488,Z3724,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1475 85),(R (R Z2618 u52 52) u59 59),Z3787⟩,⟨(R u65 Z441 65),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2856,Z4002⟩,⟨Z722,(R u57 Z2070 57),Z3199,(R Z4138 u60 60)⟩,⟨(R u85 Z1104 85),Z2353,Z3524,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1592,(R Z2696 u100 100),Z3831⟩,⟨(R u76 Z496 76),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4030⟩,⟨(R u79 Z812 79),(R (R Z2143 u44 44) u58 58),Z3259,(R Z4156 u60 60)⟩,⟨(R u85 Z1159 85),Z2375,Z3620,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u101 (R u65 Z1698 65) 101),Z2770,Z3881⟩,⟨(R u76 Z547 76),(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122),(R Z4060 u27 27)⟩,⟨Z901,(R u76 Z2253 76),Z3319,Z901⟩,⟨(R u32 Z1202 32),(R u111 (R u79 Z2427 79) 111),Z3696,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1770 36),Z2811,Z3952⟩,⟨(R u79 Z648 79),(R u36 Z2022 36),(R u57 Z3112 57),Z4100⟩,⟨(R (R Z1011 u28 28) u52 52),Z2330,Z3452,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1288,Z2537,Z3758,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1493 85),Z2639,Z3813⟩,⟨Z455,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2880 u52 52) u64 64),(R Z4011 u60 60)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u121 Z2093 121),(R Z3209 u122 122),Z4142⟩,⟨(R u85 Z1109 85),Z2361,Z3566,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u79 Z1598 79),(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨(R u76 Z501 76),(R u37 Z1910 37),(R u57 Z2928 57),Z4037⟩,⟨(R u76 Z821 76),(R Z2168 u122 122),Z3295,Z4163⟩,⟨(R u85 Z1169 85),(R u111 Z2411 111),Z3654,(R u85 Z1169 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u36 Z1723 36),Z2778,Z3885⟩,⟨(R u79 Z556 79),(R u37 Z1974 37),(R u121 Z3036 121),(R Z4064 u27 27)⟩,⟨Z931,Z2261,Z3326,Z931⟩,⟨Z1224,Z2450,Z3712,Z1224⟩⟩,⟨⟨(R Z349 u69 69),(R u36 Z1775 36),Z2815,Z3957⟩,⟨Z671,(R u36 Z2030 36),(R u121 Z3137 121),Z4118⟩,⟨Z1021,Z2336,Z3505,Z1021⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3762,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u92 (R u76 Z1423 76) 92),(R Z2589 u122 122),Z3776⟩,⟨Z403,Z1811,Z2838,Z3984⟩,⟨Z709,Z2052,(R (R Z3179 u58 58) u64 64),Z4128⟩,⟨(R u85 Z1066 85),Z2343,Z3512,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1547 u96 96),Z2645,Z3823⟩,⟨Z478,(R u37 (R Z1888 u5 5) 37),Z2887,(R Z4018 u27 27)⟩,⟨(R u32 Z793 32),Z2112,(R (R (R Z3234 u47 47) u59 59) u64 64),Z4147⟩,⟨(R u21 Z1131 21),Z2368,Z3613,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨(R u79 (R u76 Z539 76) 79),(R u101 Z1936 101),(R u121 Z2938 121),(R Z4052 u27 27)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2194 u44 44) u59 59),Z3307,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u32 Z1187 32),(R u111 (R u79 Z2417 79) 111),Z3663,(R u32 Z1187 32)⟩⟩,⟨⟨Z289,Z1755,Z2796,(R Z3915 u60 60)⟩,⟨(R u92 (R u76 Z607 76) 92),(R u101 Z1997 101),(R u92 Z3088 92),Z4088⟩,⟨Z979,(R u111 (R u101 Z2304 101) 111),Z3337,Z979⟩,⟨Z1235,(R u111 Z2467 111),Z3719,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 (R u76 Z1436 76) 92),Z2594,Z3783⟩,⟨(R u1 Z408 1),(R u36 Z1819 36),Z2850,Z3996⟩,⟨Z719,(R Z2060 u100 100),Z3186,Z4134⟩,⟨(R u21 Z1080 21),Z2347,Z3519,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1562 32),Z2678,Z3828⟩,⟨(R u76 Z489 76),(R u101 Z1894 101),Z2909,Z4026⟩,⟨(R u79 Z807 79),(R (R Z2140 u44 44) u58 58),(R u111 Z3240 111),Z4153⟩,⟨(R u21 Z1144 21),Z2372,Z3617,(R u21 Z1144 21)⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1677 1) 37),Z2766,Z3878⟩,⟨(R u79 (R u76 Z544 76) 79),(R u101 Z1941 101),(R u121 Z2942 121),(R Z4057 u27 27)⟩,⟨Z897,Z2220,(R Z3315 u96 96),Z897⟩,⟨(R u32 Z1199 32),(R u111 (R u79 Z2424 79) 111),Z3670,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1760 u100 100),Z2802,(R Z3945 u27 27)⟩,⟨Z618,(R u36 Z2016 36),Z3105,(R Z4097 u60 60)⟩,⟨Z985,(R u111 (R u101 Z2317 101) 111),Z3424,Z985⟩,⟨(R u121 Z1277 121),(R u57 Z2490 57),Z3746,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1478 85),Z2623,Z3789⟩,⟨(R u65 Z446 65),(R (R u36 Z1841 36) u52 52),Z2858,Z4004⟩,⟨Z723,(R u57 Z2074 57),(R Z3205 u122 122),Z4139⟩,⟨(R u85 Z1105 85),Z2356,Z3525,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u79 Z1595 79),(R Z2697 u100 100),Z3832⟩,⟨(R u76 Z497 76),Z1905,(R u57 Z2925 57),(R Z4031 u60 60)⟩,⟨(R u76 Z814 76),(R Z2164 u122 122),Z3291,(R Z4157 u60 60)⟩,⟨(R u85 Z1166 85),Z2377,Z3651,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u101 (R u65 Z1703 65) 101),Z2771,Z3882⟩,⟨(R u76 Z548 76),(R u37 Z1961 37),(R u121 Z3026 121),(R Z4061 u27 27)⟩,⟨Z928,Z2255,Z3321,Z928⟩,⟨Z1214,(R u111 (R u79 Z2428 79) 111),Z3707,Z1214⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1771 36),Z2812,Z3953⟩,⟨(R u79 Z656 79),Z2025,(R u57 Z3117 57),Z4101⟩,⟨(R (R Z1013 u28 28) u52 52),Z2332,Z3456,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1296,Z2541,Z3759,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1496,Z2641,Z3816⟩,⟨Z459,(R u37 Z1873 37),(R (R Z2881 u52 52) u64 64),(R Z4012 u60 60)⟩,⟨(R u111 (R u79 Z766 79) 111),(R u121 Z2096 121),(R Z3210 u122 122),Z4143⟩,⟨(R u85 Z1111 85),Z2362,Z3568,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1599 79),(R u37 (R u21 Z2719 21) 37),Z3861⟩,⟨Z503,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4041⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2169 u122 122),Z3296,Z4164⟩,⟨(R u85 Z1170 85),(R u111 (R u79 Z2412 79) 111),Z3656,(R u85 Z1170 85)⟩⟩,⟨⟨Z247,(R u36 Z1724 36),Z2790,Z3886⟩,⟨(R u79 Z557 79),(R Z1983 u47 47),(R u121 Z3038 121),Z4081⟩,⟨Z936,(R u76 Z2262 76),Z3327,Z936⟩,⟨Z1227,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3713,Z1227⟩⟩,⟨⟨Z380,Z1785,Z2823,(R Z3958 u60 60)⟩,⟨(R Z692 u30 30),Z2035,(R u121 Z3138 121),Z4120⟩,⟨(R u21 Z1046 21),Z2339,Z3506,(R u21 Z1046 21)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2567 u52 52) u58 58),Z3763,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
