import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2612479 : Store4 := (node (node (node (node (node (lf 155653) (lf 12282380454) (lf 1728691) (lf 155653)) (node (lf 936828446616682632) (lf 127007486173319) (lf 3326231) (lf 936828446616682632)) (node (lf 29140078370853) (lf 51132995510293) (lf 126458065109076) (lf 29140078370853)) (node (lf 1433647) (lf 53332689952801) (lf 1433647) (lf 1433647))) (node (node (lf 13221666949) (lf 1548475) (lf 16980598971) (lf 13221666949)) (node (lf 99516071190675) (lf 6241755205) (lf 3309885) (lf 99516071190675)) (node (lf 56628540153895) (lf 14497235142) (lf 56628540153895) (lf 56628540153895)) (node (lf 12819226767) (lf 1892455) (lf 12819226767) (lf 12819226767))) (node (node (lf 1122313) (lf 12819325111) (lf 2089087) (lf 1122313)) (node (lf 1253401) (lf 14027448519) (lf 3211615) (lf 1253401)) (node (lf 1384489) (lf 53332555817045) (lf 1384489) (lf 1384489)) (node (lf 3691421747) (lf 8121032745) (lf 3691421747) (lf 3691421747))) (node (node (lf 9731940485) (lf 17181425840) (lf 17249050873) (lf 9731940485)) (node (lf 12550627475) (lf 123709085556881) (lf 1179664) (lf 12550627475)) (node (lf 1417261) (lf 16980353229) (lf 1417261) (lf 1417261)) (node (lf 29140413874196) (lf 140203773452495) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 1089541) (lf 4501284810151336230938) (lf 140754200363224) (lf 1089541)) (node (lf 1543675923) (lf 57179973926980) (lf 3227941) (lf 1543675923)) (node (lf 99517413531813) (lf 50583239688212) (lf 1835104) (lf 99517413531813)) (node (lf 4228243495) (lf 53332622835744) (lf 4228243495) (lf 4228243495))) (node (node (lf 2617319431) (lf 1548469) (lf 2072701) (lf 2617319431)) (node (lf 10268876933) (lf 15906513101) (lf 3293509) (lf 10268876933)) (node (lf 100617059377319) (lf 16711885013) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450033) (lf 495453140528185382) (lf 1450033) (lf 1450033))) (node (node (lf 22541666164741) (lf 17114325175) (lf 69827176546366) (lf 22541666164741)) (node (lf 17593863946260) (lf 16040714439) (lf 3342691) (lf 17593863946260)) (node (lf 97318121824393) (lf 68725987057749) (lf 97318121824393) (lf 97318121824393)) (node (lf 3691405331) (lf 16712016041) (lf 3691405331) (lf 3691405331))) (node (node (lf 918828891648401540) (lf 5704818693) (lf 3162371) (lf 918828891648401540)) (node (lf 120958896783508) (lf 123159329734800) (lf 116559507521576) (lf 120958896783508)) (node (lf 7315234853) (lf 69825498701903) (lf 7315234853) (lf 7315234853)) (node (lf 99517749035156) (lf 131407076245678) (lf 99517749035156) (lf 99517749035156)))) (node (node (node (lf 2483200005) (lf 16845856923) (lf 2056315) (lf 2483200005)) (node (lf 29138736029715) (lf 181425459019852) (lf 3162411) (lf 29138736029715)) (node (lf 99517413499013) (lf 990910679573217428) (lf 139653412798566) (lf 99517413499013)) (node (lf 7449600047) (lf 1153045214564942040) (lf 7449600047) (lf 7449600047))) (node (node (lf 4765048839) (lf 12685058221) (lf 68727664771132) (lf 4765048839)) (node (lf 117108257235077) (lf 15906611405) (lf 3195211) (lf 117108257235077)) (node (lf 127005875314855) (lf 16711884953) (lf 127005875314855) (lf 127005875314855)) (node (lf 11879702697) (lf 1071984270166999238) (lf 11879702697) (lf 11879702697))) (node (node (lf 2751602697) (lf 12819292335) (lf 141304358887615) (lf 2751602697)) (node (lf 10268868744) (lf 16040714383) (lf 3211631) (lf 10268868744)) (node (lf 1044931881915957384) (lf 14832853205) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12550856883) (lf 16980484301) (lf 12550856883) (lf 12550856883))) (node (node (lf 13892722831) (lf 14295801989) (lf 3252619) (lf 13892722831)) (node (lf 14966841499) (lf 1522266157712302098) (lf 139650057355316) (lf 14966841499)) (node (lf 15906250925) (lf 17114603743) (lf 15906250925) (lf 15906250925)) (node (lf 30239992635415) (lf 1007667) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 11074084997) (lf 68723570810925) (lf 8523833435) (lf 11074084997)) (node (lf 46730922074117) (lf 1679437) (lf 3309867) (lf 46730922074117)) (node (lf 1368103) (lf 14564352199) (lf 1368103) (lf 1368103)) (node (lf 16040468655) (lf 129757943185604) (lf 16040468655) (lf 16040468655))) (node (node (lf 11208351879) (lf 69823216705591) (lf 141304224653501) (lf 11208351879)) (node (lf 30238247673875) (lf 7449747535) (lf 3342667) (lf 30238247673875)) (node (lf 127005875298439) (lf 6376087635) (lf 127005875298439) (lf 127005875298439)) (node (lf 97318390276241) (lf 1908841) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 84122371432581) (lf 12752224432) (lf 17249067261) (lf 84122371432581)) (node (lf 1269907) (lf 53331750412305) (lf 3252619) (lf 1269907)) (node (lf 1433773) (lf 16980386013) (lf 1433773) (lf 1433773)) (node (lf 1482805) (lf 1957999) (lf 1482805) (lf 1482805))) (node (node (lf 1187857) (lf 6912794631) (lf 3350935) (lf 1187857)) (node (lf 14899724430) (lf 1794259) (lf 136351656640566) (lf 14899724430)) (node (lf 12684992653) (lf 1827023) (lf 12684992653) (lf 12684992653)) (node (lf 30239925518358) (lf 2056403) (lf 30239925518358) (lf 30239925518358))))) (node (node (node (node (lf 141838207991812) (lf 12752183462) (lf 137454121795762) (lf 141838207991812)) (node (lf 936845489248256140) (lf 15503777927) (lf 3244315) (lf 936845489248256140)) (node (lf 29139809902597) (lf 50583239802948) (lf 1736788) (lf 29139809902597)) (node (lf 3288719399) (lf 53332555735073) (lf 3288719399) (lf 3288719399))) (node (node (lf 13221798021) (lf 16980091067) (lf 17114816731) (lf 13221798021)) (node (lf 117108257235091) (lf 7315497029) (lf 3211583) (lf 117108257235091)) (node (lf 56628540203047) (lf 14899937478) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040583343) (lf 61029808365607) (lf 16040583343) (lf 16040583343))) (node (node (lf 22541666164743) (lf 1564859) (lf 69827243532351) (lf 22541666164743)) (node (lf 18143619768341) (lf 14966989007) (lf 3318163) (lf 18143619768341)) (node (lf 468400752277372964) (lf 68725987057755) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 3959857203) (lf 16712016103) (lf 3959857203) (lf 3959857203))) (node (node (lf 11611021453) (lf 17181409456) (lf 17249050849) (lf 11611021453)) (node (lf 10403094669) (lf 123159329751244) (lf 100065759117336) (lf 10403094669)) (node (lf 3288703013) (lf 9298167940976811344076) (lf 3288703013) (lf 3288703013)) (node (lf 32988905898004) (lf 140203773452463) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 1409359877) (lf 12819341499) (lf 17181909224) (lf 1409359877)) (node (lf 12013756563) (lf 57179302821896) (lf 3309861) (lf 12013756563)) (node (lf 11611218085) (lf 121510599237829) (lf 139653010145376) (lf 11611218085)) (node (lf 3154436111) (lf 53332488618016) (lf 3154436111) (lf 3154436111))) (node (node (lf 4764803079) (lf 16980091061) (lf 68726792364093) (lf 4764803079)) (node (lf 12147957909) (lf 14832738501) (lf 3211591) (lf 12147957909)) (node (lf 96218610196615) (lf 14564368537) (lf 96218610196615) (lf 96218610196615)) (node (lf 26941189333009) (lf 128108608413863) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 1677795333) (lf 1564847) (lf 69827176415294) (lf 1677795333)) (node (lf 13745371906056) (lf 13893165199) (lf 3178861) (lf 13745371906056)) (node (lf 792726454291169416) (lf 68725987057741) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12282405043) (lf 136355080093864) (lf 12282405043) (lf 12282405043))) (node (node (lf 9731956871) (lf 1459212463857246212) (lf 3187075) (lf 9731956871)) (node (lf 120958896783500) (lf 1728595) (lf 1376296) (lf 120958896783500)) (node (lf 7315365933) (lf 1576312652513886286) (lf 7315365933) (lf 7315365933)) (node (lf 846776247694688404) (lf 139654017433774) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 4630683653) (lf 9224227824150620029082) (lf 8523849851) (lf 4630683653)) (node (lf 46730922074131) (lf 1695949) (lf 3195179) (lf 46730922074131)) (node (lf 12148121765) (lf 972894631594852500) (lf 2031736) (lf 12148121765)) (node (lf 4058562945784431820814) (lf 23757373539) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 9597689991) (lf 16980091061) (lf 68726725247036) (lf 9597689991)) (node (lf 12147925125) (lf 15906480269) (lf 3244363) (lf 12147925125)) (node (lf 127004935774343) (lf 1117015867454554264) (lf 127004935774343) (lf 127004935774343)) (node (lf 97318524493969) (lf 1071984270166999206) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 2751668233) (lf 17114325175) (lf 1153061709118423230) (lf 2751668233)) (node (lf 14496768148) (lf 8781650092566125265038) (lf 3260783) (lf 14496768148)) (node (lf 1044931881915941000) (lf 16980353243) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12282388627) (lf 16980484269) (lf 12282388627) (lf 12282388627))) (node (node (lf 113811198713999) (lf 116561924366468) (lf 3260675) (lf 113811198713999)) (node (lf 12751945870) (lf 1745107) (lf 116560447045686) (lf 12751945870)) (node (lf 12684992677) (lf 1843423) (lf 12684992677) (lf 12684992677)) (node (lf 34638307581975) (lf 811059) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 13221568645) (lf 1423171021246464044) (lf 8523833403) (lf 13221568645)) (node (lf 46732801155093) (lf 5436448837) (lf 3326251) (lf 46732801155093)) (node (lf 30239724216359) (lf 14967054535) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226791) (lf 129757943185572) (lf 12819226791) (lf 12819226791))) (node (node (lf 13355835527) (lf 69823216672815) (lf 1153060609606779068) (lf 13355835527)) (node (lf 30238247673863) (lf 6375989319) (lf 3277139) (lf 30238247673863)) (node (lf 819750800968704134) (lf 14832853147) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11879686289) (lf 8121032807) (lf 11879686289) (lf 11879686289))) (node (node (lf 92918464454789) (lf 140750240579760) (lf 141304358969569) (lf 92918464454789)) (node (lf 1532059) (lf 6510223437) (lf 3187075) (lf 1532059)) (node (lf 1532077) (lf 139103053717709) (lf 1532077) (lf 1532077)) (node (lf 33538661720085) (lf 69826438291535) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 44533509529617) (lf 1468229558850871302) (lf 3211543) (lf 44533509529617)) (node (lf 53328528744465) (lf 1728659) (lf 138550679928886) (lf 53328528744465)) (node (lf 15906349229) (lf 2089183) (lf 15906349229) (lf 15906349229)) (node (lf 34088551759894) (lf 2056371) (lf 34088551759894) (lf 34088551759894))))) (node (node (node (node (lf 1106053) (lf 4228358203) (lf 2039929) (lf 1106053)) (node (lf 936845489248256136) (lf 126457663250566) (lf 3293473) (lf 936845489248256136)) (node (lf 1315075283132653572) (lf 50583239802900) (lf 139652204838996) (lf 1315075283132653572)) (node (lf 4228259887) (lf 53332622934096) (lf 4228259887) (lf 4228259887))) (node (node (lf 1105927) (lf 16980091067) (lf 17114816699) (lf 1105927)) (node (lf 12147925139) (lf 7315628109) (lf 3277119) (lf 12147925139)) (node (lf 56628540137479) (lf 14899888326) (lf 56628540137479) (lf 56628540137479)) (node (lf 16040452239) (lf 61029808136231) (lf 16040452239) (lf 16040452239))) (node (node (lf 1677795335) (lf 12819292335) (lf 69826438225983) (lf 1677795335)) (node (lf 13745439023113) (lf 14027448463) (lf 3195235) (lf 13745439023113)) (node (lf 468396903785332744) (lf 68725718605909) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 3557187603) (lf 15638257833) (lf 3557187603) (lf 3557187603))) (node (node (lf 13758505101) (lf 1613893) (lf 17249018081) (lf 13758505101)) (node (lf 103364428988556) (lf 114912791199888) (lf 1245208) (lf 103364428988556)) (node (lf 7315267629) (lf 1826911) (lf 7315267629) (lf 7315267629)) (node (lf 103366241173668) (lf 131407143362735) (lf 103366241173668) (lf 103366241173668)))) (node (node (node (lf 2483101701) (lf 16845889723) (lf 17181909208) (lf 2483101701)) (node (lf 945853788618653843) (lf 57179973926920) (lf 3162407) (lf 945853788618653843)) (node (lf 12148088997) (lf 119311307415701) (lf 1884262) (lf 12148088997)) (node (lf 7449468967) (lf 141302345490649) (lf 7449468967) (lf 7449468967))) (node (node (lf 2617434119) (lf 1548461) (lf 68727664902236) (lf 2617434119)) (node (lf 14295441557) (lf 15906480325) (lf 3227975) (lf 14295441557)) (node (lf 127005338443943) (lf 16711950553) (lf 127005338443943) (lf 127005338443943)) (node (lf 26941055115281) (lf 127008828350631) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 22541666230281) (lf 2089151) (lf 69826371108926) (lf 22541666230281)) (node (lf 17593863946248) (lf 16040845519) (lf 3309933) (lf 17593863946248)) (node (lf 1044931881915957412) (lf 68725718556749) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12550840499) (lf 1941613) (lf 12550840499) (lf 12550840499))) (node (node (lf 113809185431687) (lf 14295867589) (lf 3195139) (lf 113809185431687)) (node (lf 990895282450497676) (lf 6107603027) (lf 100067638165556) (lf 990895282450497676)) (node (lf 11879686309) (lf 15101321435) (lf 11879686309) (lf 11879686309)) (node (lf 103366241058964) (lf 1007715) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 4630814725) (lf 1548349) (lf 8389615707) (lf 4630814725)) (node (lf 46732801122323) (lf 1794253) (lf 3244331) (lf 46732801122323)) (node (lf 12148056197) (lf 990909030104334484) (lf 2064508) (lf 12148056197)) (node (lf 11879702695) (lf 1892579) (lf 11879702695) (lf 11879702695))) (node (node (lf 11208302727) (lf 16980091053) (lf 141304224768237) (lf 11208302727)) (node (lf 14295408773) (lf 1695823) (lf 3260747) (lf 14295408773)) (node (lf 127005875364007) (lf 1794139) (lf 127005875364007) (lf 127005875364007)) (node (lf 11879702673) (lf 1044962122311188646) (lf 11879702673) (lf 11879702673))) (node (node (lf 92918464454791) (lf 17114325167) (lf 1153061708313116862) (lf 92918464454791)) (node (lf 14496768136) (lf 1712209) (lf 3285391) (lf 14496768136)) (node (lf 483373) (lf 123709890928845) (lf 483373) (lf 483373)) (node (lf 12550824083) (lf 15906480301) (lf 12550824083) (lf 12550824083))) (node (node (lf 13892706439) (lf 1630279) (lf 3293443) (lf 13892706439)) (node (lf 14899429518) (lf 14698586323) (lf 123157516910646) (lf 14899429518)) (node (lf 11611185293) (lf 1827035) (lf 11611185293) (lf 11611185293)) (node (lf 34088551858214) (lf 679987) (lf 34088551858214) (lf 34088551858214)))) (node (node (node (lf 13221601413) (lf 1423205656064114732) (lf 17114833147) (lf 13221601413)) (node (lf 46732801122309) (lf 6241787981) (lf 3178801) (lf 46732801122309)) (node (lf 56628003282983) (lf 122060287918278) (lf 56628003282983) (lf 56628003282983)) (node (lf 11745419407) (lf 127558517031076) (lf 11745419407) (lf 11745419407))) (node (node (lf 13356032135) (lf 1432179320012849198) (lf 1139548160517701820) (lf 13356032135)) (node (lf 1252013892092182534) (lf 7449731143) (lf 3277149) (lf 1252013892092182534)) (node (lf 1035923583082487942) (lf 9224371956933029675162) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11879653521) (lf 66527500754985) (lf 11879653521) (lf 11879653521))) (node (node (lf 92919001325701) (lf 17181425852) (lf 17249067257) (lf 92919001325701)) (node (lf 1794203) (lf 6510223377) (lf 3219847) (lf 1794203)) (node (lf 1532079) (lf 14832804045) (lf 1532079) (lf 1532079)) (node (lf 32988906012708) (lf 69826438291503) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 97316511015053) (lf 15503843527) (lf 3227927) (lf 97316511015053)) (node (lf 158336117121040) (lf 1744981) (lf 139650191573046) (lf 158336117121040)) (node (lf 15906218125) (lf 1843297) (lf 15906218125) (lf 15906218125)) (node (lf 104465887019174) (lf 1859795) (lf 104465887019174) (lf 104465887019174))))) (node (node (node (node (lf 9798992004) (lf 4094124083) (lf 141303956185305) (lf 9798992004)) (node (lf 936845489248239752) (lf 5436383241) (lf 3178789) (lf 936845489248239752)) (node (lf 1315079681447600132) (lf 46734747664404) (lf 126458870415456) (lf 1315079681447600132)) (node (lf 7449485359) (lf 53332622934048) (lf 7449485359) (lf 7449485359))) (node (node (lf 1543577607) (lf 12685058221) (lf 1144052860663316666) (lf 1543577607)) (node (lf 14295408787) (lf 14027432133) (lf 3227973) (lf 14295408787)) (node (lf 10847144907794660253702) (lf 15101272277) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8781505959783715618958) (lf 495453140528414758) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 2751537159) (lf 1564855) (lf 69827176546398) (lf 2751537159)) (node (lf 18143619768329) (lf 14966972615) (lf 3228003) (lf 18143619768329)) (node (lf 468400752277372936) (lf 53332555767885) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 3959873587) (lf 136904835915945) (lf 3959873587) (lf 3959873587))) (node (node (lf 13758472325) (lf 5704884293) (lf 1157564759124410592) (lf 13758472325)) (node (lf 120956615032972) (lf 123159329751184) (lf 139648178307096) (lf 120956615032972)) (node (lf 4094009381) (lf 69825498701915) (lf 4094009381) (lf 4094009381)) (node (lf 103366241173652) (lf 139654017630382) (lf 103366241173652) (lf 103366241173652)))) (node (node (node (lf 4630585349) (lf 12550824091) (lf 16712007896) (lf 4630585349)) (node (lf 1220629) (lf 57179973910536) (lf 3211559) (lf 1220629)) (node (lf 11342749829) (lf 990910679573217476) (lf 138553901154406) (lf 11342749829)) (node (lf 4228243471) (lf 1013431976714764496) (lf 4228243471) (lf 4228243471))) (node (node (lf 4764917767) (lf 2072765) (lf 68727664902204) (lf 4764917767)) (node (lf 99516071190661) (lf 13758931085) (lf 3162443) (lf 99516071190661)) (node (lf 100616656707719) (lf 15101272217) (lf 100616656707719) (lf 100616656707719)) (node (lf 1369121227842879504) (lf 131407143297191) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 1677860873) (lf 17114325179) (lf 141304358887647) (lf 1677860873)) (node (lf 17593863929864) (lf 14966972559) (lf 3342701) (lf 17593863929864)) (node (lf 1044928033423917192) (lf 12839492372788973043788) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12148170899) (lf 200118431744044) (lf 12148170899) (lf 12148170899))) (node (node (lf 11745239183) (lf 117111747289221) (lf 3227907) (lf 11745239183)) (node (lf 120958896734348) (lf 5704933395) (lf 1474612) (lf 120958896734348)) (node (lf 12685025453) (lf 15101321423) (lf 12685025453) (lf 12685025453)) (node (lf 1499191) (lf 1007699) (lf 1499191) (lf 1499191)))) (node (node (node (lf 10000343173) (lf 68723570860085) (lf 8389615675) (lf 10000343173)) (node (lf 29138736029701) (lf 14631420108) (lf 3260715) (lf 29138736029701)) (node (lf 810742502202318980) (lf 990910679573102740) (lf 2080894) (lf 810742502202318980)) (node (lf 12819243183) (lf 15906414757) (lf 12819243183) (lf 12819243183))) (node (node (lf 13355786375) (lf 1564735) (lf 141304224768189) (lf 13355786375)) (node (lf 14295670933) (lf 6376005711) (lf 3293515) (lf 14295670933)) (node (lf 127005338427527) (lf 6376104027) (lf 127005338427527) (lf 127005338427527)) (node (lf 11879686313) (lf 1071983720075411622) (lf 11879686313) (lf 11879686313))) (node (node (lf 92919001325703) (lf 17248542897) (lf 1148555359906676926) (lf 92919001325703)) (node (lf 155037179535378) (lf 6510223439) (lf 3342703) (lf 155037179535378)) (node (lf 163831125229612) (lf 15101305045) (lf 163831125229612) (lf 163831125229612)) (node (lf 837769598330101906) (lf 138554371571884) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 927837190414786694) (lf 6912860231) (lf 3326211) (lf 927837190414786694)) (node (lf 14899724442) (lf 14295916691) (lf 1490998) (lf 14899724442)) (node (lf 15906218149) (lf 17114587355) (lf 15906218149) (lf 15906218149)) (node (lf 34088551858198) (lf 67076786634802) (lf 34088551858198) (lf 34088551858198)))) (node (node (node (lf 11074183301) (lf 12685107381) (lf 16980599003) (lf 11074183301)) (node (lf 10268876947) (lf 7315529805) (lf 3178813) (lf 10268876947)) (node (lf 30239321546759) (lf 14899937490) (lf 30239321546759) (lf 30239321546759)) (node (lf 16040452263) (lf 129757540286628) (lf 16040452263) (lf 16040452263))) (node (node (lf 891803995215036551) (lf 1432213954964701230) (lf 1153060608667254972) (lf 891803995215036551)) (node (lf 1252030384766599174) (lf 7449862223) (lf 3342685) (lf 1252030384766599174)) (node (lf 1035927981531652230) (lf 1810525) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1466419) (lf 7047274537) (lf 1466419) (lf 1466419))) (node (node (lf 92919001391241) (lf 140750240579760) (lf 17249067233) (lf 92919001391241)) (node (lf 12550627475) (lf 123709085573265) (lf 100065222246416) (lf 12550627475)) (node (lf 12483674284) (lf 16980353237) (lf 12483674284) (lf 12483674284)) (node (lf 32988906012692) (lf 1648378493358686254) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 792713258540826760) (lf 13893165191) (lf 3277079) (lf 792713258540826760)) (node (lf 1351717) (lf 46734814781461) (lf 123159530176596) (lf 1351717)) (node (lf 8707709976289488437388) (lf 53332690051105) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12752183474) (lf 1859763) (lf 12752183474) (lf 12752183474))))))
set_option maxRecDepth 65536 in
private def p2612479 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39228cc4130895 0xc0a0b9c17302ea 0x112a0bac42d07de 0xabc034451b87de) (w 0x70404d81de80d3 0x147e11481e68a3b 0x55c11d811b03e9 0x11c42438495020a)) (q (w 0xc234846f08d6 0x148e1ff83b28a43 0x57a292c1c103ed 0x12c2293c2430496) (w 0x94c101452989ba 0x94e12981fe8a57 0x2f2296c373063d 0x62c0fa452f88f6))) (q (q (w 0x7040f0418b831e 0x126426184b6831f 0x79a298c1570522 0x11e424d4533839e) (w 0xbcc188449b82ae 0x14de210815e8a6b 0xc4223ec4d908f9 0x11e4240453986be)) (q (w 0x14ee0b6815e8903 0x80229ec4190895 0xfd4183453f8802 0x126624c81568a83) (w 0x10c22a1c3cd0735 0xaa41cc45458826 0x1fa153c2e3054e 0xab41eb40e381c6)))) (q (q (q (w 0xa4429484d08a8f 0xeac207452987be 0x152e0e081f48a93 0xf5a2a6c4d908dd) (w 0x153e1cc839d02ee 0xf5c0b8817702a5 0x152619485488aa3 0x12ca2a9c33f0629)) (q (w 0x153614880030a9a 0x100c0ff820d084d 0x7040ee420d83a6 0x7a60e581e88aab) (w 0xcf22abc0dd0679 0xe6a19ec0dd06a6 0x8d40af455987a2 0x11e423b4225844a))) (q (q (w 0xe740b8854688ef 0x11e6086839b02a6 0x10b22a1c5430859 0x10b22a3c4030822) (w 0x1576209855b879a 0x14ca2afc24703fd 0x7440af4533814a 0x158e209842c8ac3)) (q (w 0x7822b2c3f103e9 0xeac205456781fe 0x15ae212815e8ad3 0x149a2b6c1c103f1) (w 0x98c130856f845a 0x11c423780028ae3 0x7841fa830488df 0xe74132830888e3))))) (q (q (q (q (w 0x15d606d80f68ae7 0x10b22bbc04d0199 0x132c1e745798546 0x12be14884af08d6) (w 0x15ee09a856103fd 0x8322bec55b0731 0x8c0038273052a 0x103c18c83990736)) (q (w 0x15fe06d80ea841b 0x15f22c0c09b031d 0xc222bec3490826 0x9941a484ef0136) (w 0x15f61d683ab0afa 0x1392238c0ff08e1 0xab4139457d8afa 0xe6c1ce801b0b07))) (q (q (w 0x4ea2c2c10d08f2 0x100c213815d041a 0x9cc17d81cf052a 0xe641cd8023000e) (w 0xd242ad420d807a 0x434106455b8826 0x11042be855b0736 0x10a417e83ad0756)) (q (w 0x43422e820c8ab7 0x73c2a3420d8736 0xf408a800705f6 0x5641eb4547879a) (w 0x9cc01081e90276 0x16142a3839d055a 0x7a6214803d041a 0x15ca106c1c103bd)))) (q (q (q (w 0x1174278809b08e2 0xeb41d5855b03d2 0x15a41a482fd09ca 0xeb624a815683d3) (w 0xa421f9c3f303e9 0x87c0af44718966 0xfbc21844958462 0xddc2ab43038606)) (q (w 0xf541cd43778846 0x12ce00d855087ab 0x782278c54103c1 0x118420545418136) (w 0x22e04581d68a8f 0x151a0ebc06302fd 0x18407745518756 0x156e1e9843c8aaf))) (q (q (w 0x11a623584690005 0x1452235c0d901ed 0x3320f4c1e90aa2 0x128c11e45518176) (w 0x128e04b80ce847b 0xe722b4c329081d 0x7a4281457384e2 0x36407441e98a92)) (q (w 0x15f603180828a93 0x16160ef83f10861 0xc5a2c3c2dd0711 0x23c18a458984e2) (w 0x364046458b83be 0x194171458d814e 0x103a2c7c07f010a 0x7a60f483ab0662)))))) (q (q (q (q (q (w 0x3a2040c0590101 0x83c20143ab81ba 0x18404042118422 0x16460ce80768103) (w 0xe6a2c9c3490715 0xbcc1894595855a 0x9740da84948b2f 0xcb4206459984c2)) (q (w 0xdbc18e459b88ca 0x167e1b884528b3b 0x57a2d0c3c30815 0xfaa2d1c221045a) (w 0x9142d142c98592 0x111a2d2c26104c6 0x5c06945a78826 0xf0c207401781aa))) (q (q (w 0x149c0ca82608b53 0x149a2d5c227092a 0x16b612e82630376 0x149c0da806f034d) (w 0x16b411384950b56 0x16ae120815e844f 0xe7a2d7c0db0425 0x65c29d45b1879a)) (q (w 0x79c0f681cd0a77 0xffc0f245b384c6 0x11de23b80028b6b 0xa3a2dbc171073d) (w 0x8dc12e405180a2 0x1bc07c45b9842a 0x80c0ce80f88b77 0x654101419d84a2)))) (q (q (q (w 0xd401c807e832b 0x16f60cc856a84a3 0x656122819504c1 0x11222dfc2470405) (w 0x93c22945c18826 0x9722e1c56b02be 0x1a22d9c22b0b66 0xe42c84069803a)) (q (w 0x22e107808a8b23 0xa107c0ab0a3d 0x11b4001447588ea 0xe239800288db) (w 0x55a239c49102ad 0x125c0ab44918926 0x124e258829082af 0xa4224bc4b50521))) (q (q (w 0x12e414844b1896e 0xbc625d82f08523 0xe4a25ac4c70725 0x13141c944b78992) (w 0x123626d848c8727 0x11b2239c4db08e5 0x1374248446d89ba 0x124e26e84928923)) (q (w 0x12221c9c4dd0725 0x1364253448989b2 0x12b626c84ac894f 0x134a25ac4d90969) (w 0x135400144b989aa 0x55e26a81568007 0x121224bc4d5092d 0x130c25444858986))))) (q (q (q (q (w 0x11d626184748953 0x80a258c4c30961 0xf2423c44bb8af6 0xff42d8843288f3) (w 0xff618b8313067e 0x16f2261c1310769 0x974229845502de 0x5be1bd824d04c2)) (q (w 0x9740da81bb0b55 0xbb42a6426184c6 0x5c429b44c585de 0x114a21dc43f0876) (w 0x6d40af441d883a 0x2e4237443f8376 0x13261b3853c898f 0x16ba269c3f90641))) (q (q (w 0xbe419e44d5839a 0x23219ec41f06ea 0x29406c81cf05f6 0xe001847e883f) (w 0x72c2af447f817e 0xd041b3838689b3 0x137600a830889b7 0x11641bd824d0839)) (q (w 0xde41ba8296883b 0x147e126825e88b3 0x332263c0bb098d 0x23c2a9453780a6) (w 0x86e24f821a8a7b 0x11222a9c4170861 0xa322bdc185030e 0x15942bd45ab84ea)))) (q (q (q (w 0x12722b2c1850306 0x7d20d7c1af08e6 0x79a24ec1c70472 0xbac18f41cb8396) (w 0x16c602981448b5f 0x11bc25e8093069d 0x112a24bc471092e 0xbcc18a44bd8836)) (q (w 0xe2415c84468b7b 0x14c06745c586d2 0x172616e828e8b8f 0x512021c0430aa1) (w 0x2dc18a45cb8022 0x106c22445cd85e6 0xa6c14f81748b9f 0x17460b584ae82eb))) (q (q (w 0xc922e9c4d707bd 0xd4c14b45d585e6 0x2dc0e5435386c2 0x9d419141cb8452) (w 0xda41b384b08baf 0xda41b384708bb3 0x16640d184948bb7 0xc92113c5ad044e)) (q (w 0xa0c190459984ea 0x177e11481ec8bbb 0x392113c22709c1 0x67c09d45e181ba) (w 0x1a2f1c3b50762 0x19407745e585f6 0x17a6035807e8bcf 0xe222e4c04f0b91))))))) (q (q (q (q (q (q (w 0x17ae16b82890576 0x11d4263812503f1 0xe9a2f6c499075a 0x10441f6845707b2) (w 0xcc420644118862 0x161e07d85868bdf 0x3dc07a81a100ed 0x116e22d840c8be3)) (q (w 0x14b22f9c0370509 0x1174206452d865e 0x67c1d7813c8beb 0x118420645f7807a) (w 0x17e608981ec881b 0x100421e83970629 0x1a1cbc1e707f6 0xeca2fdc09f0152))) (q (q (w 0x3420f4c3b103d2 0xe6202cc0a900b2 0xc822fec3c3072a 0x29400345ff85e6) (w 0x88421f85708c03 0xf0c1ca81e88443 0x96e0b8825a8c07 0x16b2302c2f3061d)) (q (w 0x10fc12c42218442 0x181e22e84528b5b 0x180229ac3270a69 0xce418246018166) (w 0xe542014337866e 0xc3c01083108c13 0x18360d280f88c17 0x412307c3c10515)))) (q (q (q (w 0xf4421e46118912 0xc7c16383208c27 0x1856194831e858f 0x185e18882ab0625) (w 0x1852204c3c30811 0x9fc192461585e6 0xcac05685388c33 0x149c12c453985e6)) (q (w 0x18760be83d68c37 0xc4230fc3950739 0x5ec1eb462186ae 0x18961e3840e8c47) (w 0x7b2313c0ab01a5 0x156413984390042 0x4342b4839d0736 0xbe41ba831e8873))) (q (q (w 0x15a60e9820085f3 0x802314c40103fd 0x384109462b8262 0x84e186839c81c3) (w 0xc8c18f82830bc9 0x6660cc83ea861b 0xc7e11c823b0a61 0x130a2f2c023022d)) (q (w 0x27423b44c3872a 0xd24181462d812a 0x18be1dd850c8607 0x140a105c20b02bd) (w 0x16ca318c09b06be 0x864218463388c2 0x9f416783248c6b 0xf14261407780ee))))) (q (q (q (q (w 0x18de0b484328987 0xb460d282d107d1 0xfa610c863703b9 0x33a31bc33101a5) (w 0xa8c144404d809a 0x18e619885a88547 0x102a207c3c9081d 0xfe418a463b88ba)) (q (w 0x18de0568636862b 0x100a31ec3490b09 0x187231fc0dd084e 0xf2421c461d8566) (w 0xba414982e68873 0x5d61a6817485cf 0xba615582af01d5 0x1906102820703e9))) (q (q (w 0x61c0c283f3074d 0x41e0b1810687e7 0xc92321c3e308ad 0x9342cf464586e2) (w 0xbc619c82f08b3f 0x3a40d081790415 0x5e607b80f501ce 0x7dc0fa802d0179)) (q (w 0x82e01b83228343 0x122a19cc5230401 0x152a23ac10508ea 0x96a323c1230476) (w 0xa0c1da425b82f6 0x99c2a646498266 0x192e25a84708a9b 0x7d2326c2830649)))) (q (q (q (w 0x32a327c1c10242 0x4842b646518136 0x195609081468ca7 0x17961cd85e50731) (w 0x3e232bc0a901a1 0x11b429746598076 0x10541a2842c8a5f 0x196e01e8284882b)) (q (w 0xc1232ec413085d 0x5c186465f85d6 0xee01d82848cc3 0x322331c4c70759) (w 0x70c0ee46658172 0x6be24e81ae8ccf 0x12761b483db088d 0xd5c1b98327071d))) (q (q (w 0x19a623984ca871f 0x1632335c1c508fd 0xe2a17bc2f703a6 0x163616d828f0542) (w 0xdae24984c106d5 0x16c20e4c1c907ed 0x14c14744938242 0xeb408f846e8983)) (q (w 0x105c10b842e8b63 0x19be1a3838a8cdb 0x123e0938491091d 0x3ba2c4c0b50b11) (w 0xfb41d34671803a 0x11cc24f821c874f 0x127e30883ac87db 0x10c2001c0030341)))))) (q (q (q (q (q (w 0x100419246118692 0xbec2cc828c8ce7 0x19de15e85a68ceb 0x41e0a28107028d) (w 0xed233cc0db01e5 0x9140af467b8272 0x19f60ff82418482 0x9722e5c00b0b95)) (q (w 0x8e425e467f848e 0x7040808520897b 0x1a061e9839e8a43 0x112a01fc06b007d) (w 0x199a341c41b040a 0x40c0c74667842e 0x12a42454685813a 0x86e239821a8d0f))) (q (q (w 0x138a344c45f0a11 0x772276c4ed0136 0xf1430f468b87e2 0x1a2e34584308c3f) (w 0x1a36272809b09dd 0x187a12ac2550c85 0x36c0af461f821a 0x3bc07480630c87)) (q (w 0x3640bc468f844a 0x49e0c4812682f3 0x11da2a6c2690a99 0x57a049c0930132) (w 0x8f2348c2410aea 0x59c082423d8922 0xa7614e8288820b 0x86a248c2c90765)))) (q (q (q (w 0x1a560c8869382d6 0x102a34bc3490609 0xb8414b4699878e 0x160c1cd42df85be) (w 0xe6c010858285c3 0x9343034021873a 0x181e23086988b07 0x32a2a7c2730a9d)) (q (w 0xb4422b469b808a 0x114429142d181f2 0xf1c098862b0406 0xd341a2853088a3) (w 0x14c633483ce8a47 0xfb2127c24f0ae9 0xb74146457582ce 0x148608185208c57))) (q (q (w 0x15c412e81970875 0x14616e8050832f 0x13221dc0fb0aed 0x12441da404d81f6) (w 0x135612184d48923 0x15de2c081050a39 0x19a62f2816d0735 0x12ea0bec17d01c9)) (q (w 0xb641c4469d8482 0x1a7e08081dc85b3 0x51a2abc0a90aad 0x117c2cf4047808e) (w 0x19561de86548b3f 0xfca330c3730cc1 0xd7c1cb43f38246 0x8ce11980b703da))))) (q (q (q (q (w 0x5e21cbc32f0cc1 0x13c0674179813e 0x9042dd86908cc3 0x16ee08181e08483) (w 0x782350c3ff03fd 0xf0c2a341c5838a 0x1a8e03880f88a8f 0x1c407c82c30109)) (q (w 0x65e11781968587 0x70c0ef46a588c6 0x1a9e05380068387 0xa5a053c0a70a91) (w 0xd64352454984da 0x8ec08d854a8d4b 0x174e24d85d28d53 0xf9409b8281076d))) (q (q (w 0xa0616e84e0826f 0x16b209cc13903f9 0x124251415b82b6 0x111c0c883de8093) (w 0xf961f7851b05bb 0x56e123815b0975 0x146e04b809108ed 0xe7a1bbc2f506ed)) (q (w 0xd8a355c11504e2 0x1144205433b8676 0x196c1014451878e 0x116e196845a8d5b) (w 0x16c2357c549061d 0x131c0fc45b18236 0x70404880970b62 0xec401e813a8d63)))) (q (q (q (w 0x704335403d8766 0x33c0ef80270096 0xdcc1c840278192 0x4ee231832f06b2) (w 0xec21acc35106ed 0x3821bbc3e104fa 0x1a7a070c4210446 0xd0c14842238432)) (q (w 0x118e05b853487c3 0xe7229ac4010639 0x68c19c466b8786 0x12ee0ac81350976) (w 0xa7234fc5a304b9 0x274001429d8542 0xea2001c1c1012a 0xc1204ec12504f2))) (q (q (w 0xa12092c09505de 0xd5c23142c18582 0x7f612381fc8753 0xfaa231c37b0649) (w 0x67e1da83b1033e 0x16da2c1c37b0b05 0x244236416d82da 0xfec21b81e68b6f)) (q (w 0xb6c1a5838a886f 0x21c162807e8d67 0x1ad60da85a2858b 0xc722b0c5610cf9) (w 0x33235bc3b1059a 0xa5a35cc045005a 0x167235dc35d06a2 0x1142a8459d84fa)))))))) (q (q (q (q (q (q (q (w 0x1af610b85b08aa3 0x9aa00cc01901a1 0xe54335429b8536 0x1afe1ba85488cd7) (w 0x188a188c3510621 0xb2419c46c18456 0xb2c01d43398976 0xe7415684b28077)) (q (w 0x1afa165c10f0736 0x12ee30a84b386f2 0x98235fc0dd052d 0x18fa130c5a50d6a) (w 0x75404642118422 0x12c022846e811b 0xca4179831c8b4b 0xb7616e844a863b))) (q (q (w 0xb5c22382bd0511 0xac13d42bd86d2 0xe12223c289051e 0x169a225c36905ae) (w 0x1514102842d0d2a 0x192231fc4130a32 0xc92324c395078a 0x2d435346598cb2)) (q (w 0xa3414d828a8d2b 0x1a9e03580828537 0x6d421f85a30afd 0x15fe13885bc836b) (w 0xfaa35ac31b08ad 0xabc13946c38346 0x25c2db401d803a 0xb1c2f983208b6f)))) (q (q (q (w 0x25c006818e8be7 0x90c33c44a38946 0x16440794679887e 0x183e029860e8b23) (w 0x1a0233dc2830cf5 0xabc2fe46818226 0x57421342af8566 0x74429d42b38592)) (q (w 0x1a4e10286928d8b 0x49e0fb812703f1 0xa742b1829f0545 0xa8e0c885a6853b) (w 0x3822f7c4610bdd 0x9f435b40e18486 0x1ade12380f68487 0x7121dfc3bf0925))) (q (q (w 0x192c1fb41c58122 0x187c08682e08927 0x5a42aa42e1872a 0x24a325c2190cba) (w 0x1b1e06780cd0176 0x1992337c2db0cdd 0x12c02284770126 0x8140fb46658d8e)) (q (w 0x18c0754207840e 0xcde19b836a8d8f 0x3e416981a307cd 0xaec33b41a384fe) (w 0xae415b85a684ff 0xae61f1856a856f 0x178c14980050a9d 0x1532002c395033e))))) (q (q (q (q (w 0xc2418282ed05de 0x3541b9820a8577 0xcfc2b1420b865e 0xf9e137831685a7) (w 0x1052158c2b106c5 0xd8e2678291079e 0x104c2b186930861 0xc941d78456882b)) (q (w 0xe1414f842c875f 0x99c26044578696 0x99c02844cf85b6 0x178e32180ea8a9b) (w 0x1a6a025c04b051d 0x131418346438176 0x8ae11584ee8cef 0x17e2150c2a10af1))) (q (q (w 0x92e1258527092a 0x114a16ec41905b9 0x84c0f644198846 0xd441d542138b6a) (w 0xeae26c84ee86a3 0x18f21aac35507cd 0x66c09f43e78136 0x63c0628144827f)) (q (w 0x8e405c80bb0a42 0x66e090854b0ca6 0x192c28c8457063d 0xfcc0c9431f8826) (w 0x8ec0c583dd0246 0x62e25184c68247 0x15d20c9c2170aa5 0x7e40fb82070312)))) (q (q (q (w 0x6560ca869e8313 0x3ce07b82cf01e5 0x80a167c5230609 0x72c2774423806a) (w 0x19740b481e28397 0x83c27741698432 0x125613683d6841f 0xf0c1ca866b0736)) (q (w 0x5ec0be44d9822e 0x13d20b9c1730736 0xb820bdc5a9065a 0xcc4276417d8786) (w 0x5f413283490612 0x16a416584fb02f6 0xf0c1ca854709e6 0x13f42ae85fc82fb))) (q (q (w 0xd2434c845d02fa 0x5ec2a384fb09e6 0xfaa0bec5a90652 0x8c0ac82730526) (w 0x1832011c3990bca 0x9f418d82c90d86 0x7a42a3863b000a 0xca41e1839502f6)) (q (w 0xce20bdc17d0b52 0xf0c09884c308a2 0xb262fb833882fb 0xb240cf82cd0ce5) (w 0x168422e817d0abe 0x5ec1e1839503d2 0x1684232850882f7 0x1a620bdc17b02fb)))))) (q (q (q (q (q (w 0x1aec30541e988ba 0x39619d80e48593 0x187c21c801b08f1 0xf0c1ca840b05c2) (w 0x2b605684e685c3 0xce61798329061d 0xcee27780b70bbd 0x19ac13686230425)) (q (w 0x84e08683950736 0xa21cc37b0619 0x7040fb81f5005a 0x114610c86bc8007) (w 0x117420441dd83ba 0x9f41bc831c8813 0x11e60ac84d8863b 0xc42261c63909c9))) (q (q (w 0x5c433442f585ea 0xc462ca866a82e3 0x6641f581a50105 0x109c0ae803c8107) (w 0x73c14a86090566 0x141ca80070a9e 0xb9201ec17b03de 0x39e35f80e700c2)) (q (w 0x5761e183950621 0x69627782130b51 0x5741cd862303d9 0xa0c01e81150042) (w 0x5ec0f780050632 0xf0c31d83950b52 0xca427785a108c2 0xb8427740058b52)))) (q (q (q (w 0x141e38607034a 0x7040ee81f8800b 0x5761948408807b 0xbcc194831d0591) (w 0xfac3128478834b 0xf0c301824302ba 0xca417981a5072a 0x5762a3800503b2)) (q (w 0x97a0d2c5470a29 0x9342e185a302e2 0x5c622e83e306f6 0x145c20985670a85) (w 0x140ec817083bb 0xe6a0b8c3c3072a 0xe5400281d90046 0x57428140238786))) (q (q (w 0x145c2ae80228427 0x84c0b883490c06 0x180c0ae81a50282 0x180c0f481708047) (w 0x70404d834903ba 0x130c00281a502f6 0x17c2002c3c3072a 0xa9c0cf80830636)) (q (w 0x153c14982af01b2 0x18940f482cb000e 0x151c00284e90c92 0xf0c1ca815d06fa) (w 0x160be80230c06 0x88c10686b10759 0x8a427740238382 0x160c212843e8107))))) (q (q (q (q (w 0x13520aec45d0a3e 0xd7419c41718452 0x9341bd846a82f7 0x67e05a857e82fb) (w 0xb020d2c6410435 0x18c2be807f006e 0xec07c407f8076 0x18442e8856283bb)) (q (w 0xd9c2098349053a 0x1aec2bf41e986d2 0x86e1d484ee8427 0x13ba05bc0b709dd) (w 0x73c27740ab8156 0x8a611884ee839f 0x13ba088c11109dd 0x79427741098212))) (q (q (w 0x79e0f384ee83cb 0x13ba10fc21f09dd 0x7b427741eb83d6 0x2ce05984ee83db) (w 0x13ba052c0a509dd 0x2bc27740a18142 0x7360e684ee815f 0x13ba086c10d09dd)) (q (w 0x45427741138226 0x45e0ec8116822b 0x13ba045c1d90115 0x107c27742318b6a) (w 0xa562d984ee8527 0x13ba153c5cd09dd 0x18042774227844e 0xace31984ee855f)))) (q (q (q (w 0x13ba0ecc1d90d19 0x8cc27742c18a66 0xb2635584ee8467 0x13ba165c6c109dd) (w 0x1a0427742e1886e 0x92e12584ee85cb 0x13ba188c62709dd 0xfd42a0417182e2)) (q (w 0x3c0068319860e 0xadc13f828c801b 0x32e26380ca801f 0x1a74116816d04b1) (w 0x4040f1416d872a 0x7e4354866284ff 0x8e4290428d8382 0xc6e04b85ba856f))) (q (q (w 0x4042a582390519 0xbcc357428d8206 0x59432e431d864e 0x40608082190286) (w 0x50e190838d0649 0x152a0b2c2a5079d 0x8fa0c6c18d0322 0x79a0c8c157094a)) (q (w 0x594336423f839e 0xc9c310416582aa 0xac23b42a585e6 0x8a408881ea8057) (w 0x176415184c88223 0x132c26684af08e6 0x8a621583cf0896 0x8a2151c18d0891))))))) (q (q (q (q (q (q (w 0xd742f3422982d6 0x115c102822886bb 0x146430883490ac6 0x2cc07742298826) (w 0x3fc18c438d80c2 0x26c1cc839b04ca 0xea611581e68633 0x722001c09b0005)) (q (w 0xbc2b641c985de 0x15ec0c183a685df 0x7ae08a81ea8307 0xb62a5802d0a49) (w 0x39600e82ab01c9 0x11a0b8c42102e1 0x8ec15140478782 0x84e05a82128547))) (q (q (w 0xa3c144800b0055 0x2e405d84688017 0x194401481268057 0x121c246802b0ada) (w 0x39407740298aee 0xa60e080288173 0x13aa05dc0f30b21 0x54c27540e5821a)) (q (w 0x43608a81ec81e7 0x432093c0af0106 0x20c0f640af815e 0x54e050823e821b) (w 0x49e0418127000e 0x142211fc1cd03c9 0x432093c1270416 0x73c1d4410d8156)))) (q (q (q (w 0xd4c30940a18142 0xcc07c837908b2 0x92c068829505c2 0x2bc05080070156) (w 0x9740e6853a8067 0x119c086820f04c6 0x20c093803306fa 0xcc19883108067)) (q (w 0x34401b84628067 0x1c05581e70802 0x20c01980af02a6 0x28620784ea8067) (w 0x145a02bc05709d5 0x23c32f40ab8bea 0xd2406a80d30be6 0xcc4002859b0a12))) (q (q (w 0x2bc2f78514815f 0x13aa057c6370a06 0x53c275410d8792 0x53e10285ce824f) (w 0x3a20a9c2bf0ba5 0x2e2052c0d9014a 0xc2410a808f003a 0x754070401d8606)) (q (w 0x3860c381828173 0x320c1c0750345 0x6dc275400d8132 0x61e0dc84ea8133) (w 0x13aa084c10909d5 0x6f427541a38362 0x6de1e284ea8363 0x13aa0d9c1b309d5))))) (q (q (q (q (w 0x17c27541498292 0x17602e84ea80bf 0x13aa02dc05b09d5 0x4a4275405580aa) (w 0x4ae09584ea8253 0x13aa096c12d09d5 0x4c427541338266 0x42e08584ea8263)) (q (w 0x13aa087c10f09d5 0x534275412f825e 0x52e0a584ea829b 0x4f20a8c15109d5) (w 0x50408b413d8282 0x5060a083ca822f 0x45a0dcc37b0ba9 0x45e1cc839d02ee))) (q (q (w 0x78a0bbc1310769 0x162a0dec68b0a7a 0x10cc217833f07e2 0x6f407f839f079a) (w 0x96409485a2837b 0x169a094c2470406 0x1a0e7c3d906fe 0x4a20eac05d0ad2)) (q (w 0xac0c441e38362 0x94c1fd83ae83cf 0x442102c6290a56 0xc92088c3fb0166) (w 0xee07c83f90076 0x21a105c37b05a2 0x6d4353420f8362 0x115415c84528497)))) (q (q (q (w 0x98e072833a84a7 0xa2606a8423000d 0x80a14ac10f0299 0xb1c356412f825e) (w 0x232155c2f30bfe 0x43c2b9408d81be 0x5ea06fc1b7072a 0x1a8a087c45904da)) (q (w 0x774191417b86f2 0x75609881d48573 0x80c10086c502a1 0x436086840a82a3) (w 0x4e00a8013031d 0x17a20e1c2170385 0x54409342bf80aa 0x5461348474824f))) (q (q (w 0xd40af810901e5 0x42c1ea41098256 0x109414b83e302be 0xe54229841908aa) (w 0x426084814c85a3 0x42e1e9810b0735 0x15e02b805d000d 0x17604a83010015)) (q (w 0x121a04ac0e50295 0x720f3c57703ce 0x18aa00ec34904ca 0x161c02783650bae) (w 0x194036829685c3 0x82a036c6a7010a 0x7040f3420b849a 0x5ba0f3c5810a3a)))))) (q (q (q (q (q (w 0x16c003416f88be 0x3260c580c880b7 0x127a0c5c1b104b1 0x8340c781c30432) (w 0x5fc15482e28607 0x5fe0318087058a 0x19ec09881d5024d 0x80a093c1b7072a)) (q (w 0x3520eac2490262 0x2640a4856b0d6a 0xec409685a304b2 0x75427b412d8766) (w 0x6dc10541498416 0xb1620e851483ab 0x264227824f02bd 0xf8c2d1825904ba))) (q (q (w 0x6dc1ca824d025a 0x150426e8028825b 0xe8409684e503b2 0x52410583490382) (w 0xb42096c509058a 0xdc41ca8377049a 0x754105812d08be 0x18c0c38086825b)) (q (w 0xab416581ec8293 0x3941cd839d0042 0x4b4010c395036e 0x15401f412d8416) (w 0x140a01fc2830266 0x924102412d825a 0x105c308413386f6 0x64c1d641d5842e)))) (q (q (q (w 0x11a0c9c12508de 0x15b40c8852f030a 0x7541f485b10a96 0x4cc27b81c10d0a) (w 0x4b422080c1024a 0x142416283490416 0x1a5c1bd85ae808f 0xb1402381d90666)) (q (w 0x11e0b784050a12 0x1912099c24d04a5 0xfe408880070506 0x44609982930b3e) (w 0x75a099c2af03d5 0x5be115811307a6 0x10441f981630349 0xf040908655077e))) (q (q (w 0x1784158418580a6 0x454030838d073e 0x14341ca84390166 0x1384041801d030a) (w 0x13dc28a834905c2 0xdec1d5824d083a 0xcc27283c10666 0x11c09684050a12)) (q (w 0x18602383aa803b 0x19540d480830a3d 0x2ce01984e500a6 0x1a2405981110a19) (w 0xdf41b8806109ee 0x140c023812d003a 0x3142438106803b 0xa22015c5cb0056))))) (q (q (q (q (w 0xe409e4017802e 0x11e01984e28073 0x10b2030c1c10445 0xeb2059c43102d6) (w 0x15402d40cb8196 0x1c03282be80b7 0x6e2088c213052e 0x4b600e824d03ba)) (q (w 0xa1432d80370129 0x25607d8660806f 0x74179827d0649 0x2d4137831482d7) (w 0x168a0c2c17d000e 0x19c0c280ef04aa 0x5f414b8007016a 0x5ac32686bb06b2))) (q (q (w 0x19e00e812d05e6 0x19a05ac4c70ad9 0x2c4003406786f6 0x4b619e85148163) (w 0x112c2b18635095d 0x140c28b83490826 0xcd4033812d0d66 0x10433a8056825b)) (q (w 0x19e407180f48083 0x1c0c1807505ce 0x5e402b80d10152 0xe2c19f836506fa) (w 0xc9416683b680eb 0x4c4100853f07fe 0x19c03a40e384fa 0x1a8c0a4852680eb)))) (q (q (q (w 0x1d416a828100be 0x204003407586ca 0x5e40c1808180e2 0x23207ac06706f2) (w 0xa02046c2fb013e 0xe2419f82d501ea 0x41203ac075070e 0x111c0c7820d04d2)) (q (w 0x20207ac38b00ba 0x3d416a8281007e 0xa441b2832505f6 0x11c425684b10916) (w 0x19c28b84db0cde 0x13dc13e83a1056a 0x2340af403f81c6 0x155c0398063000e))) (q (q (w 0x8bc0368085010e 0xa0428a805f0362 0xe2418f833f05aa 0x38c27b803f070e) (w 0x139428b84db00ea 0xa5c15a80670a06 0x19c28b403f825a 0x169408281c480db)) (q (w 0x1ce00685db0912 0xe2416b82870ced 0x9c006804500e6 0x764337800d819e) (w 0xfc060806d0a06 0xfe123812e804f 0x106c32083a30391 0x59c10e814f017a))))))))) (q (q (q (q (q (q (q (q (w 0x7040c7820d0312 0x17ec012803f09ee 0x19c28b84e501a2 0x49c27b403f8942) (w 0x15c01f850d01ea 0xcfc1a4805d02f2 0x17641b284e50716 0x11f426d83690522)) (q (w 0x145c2ed84ad0912 0x83a01fc29900ce 0xb54140805f00ca 0x178a01fc4e5007e) (w 0x14540d98187044a 0xd2402f8065010e 0xe1c16a8281067e 0x140c272803f0712))) (q (q (w 0x764006403f804e 0xfc06085030a2e 0x36013829900ce 0x9e0c785750419) (w 0x74c02b8657000d 0x1a01fc12f03fe 0x27c05482bb004a 0x36402b4045811e)) (q (w 0xfa02ec0d101d2 0x113201fc4f7048e 0x1ce013823b031a 0x1454117805d011e) (w 0xd2419f803f097a 0xfe006806d06fe 0xd941c0804101a1 0xa0402f80d08083)))) (q (q (q (w 0x112c0228041070a 0xbfc249404180da 0x18b4005809d04ce 0xfc020400b8382) (w 0x68c2b0403f801a 0xfc27240418132 0xc24009846c807f 0xb40d0800308f6)) (q (w 0x13da022c1250382 0xfc07d84e103c6 0x9a40f3405d801a 0xd240c480c7051e) (w 0x160428e81c10706 0x4940a8830880bf 0x1604321816700be 0x26c006805d0a3a))) (q (q (w 0x12f4039400d807e 0x140a01fc37f0692 0x4c42df400d801a 0x17600684f70c5e) (w 0x12440af80db0175 0x186c29381b10346 0x17e1ca822f0216 0xd242a285b90089)) (q (w 0x18bc02f851508ce 0xee41be8067080a 0x11602e800d00da 0xfbc25e82a307d9) (w 0xc24183837f0692 0x59c04d80130946 0x17e28e81c10a82 0x145c02f83bb0051))))) (q (q (q (q (w 0x1740068067008a 0xde4120400d8a06 0x18c128813c8053 0x19f4100824504ae) (w 0x13c2022c3ff0d42 0x15642f380ff011e 0x45c132827306c2 0x8bc1308059008a)) (q (w 0xe740548018808b 0x13840288265022e 0xa414b4019808a 0xa61e883d3067a) (w 0x1394026831909c2 0x157a00cc01903b2 0x50427b801907fe 0x6628a8405001a))) (q (q (w 0x151410a867f09ed 0x10a423380458692 0x1014036801900b3 0x14200cc06706fa) (w 0x56c0b684e104ca 0x176006822f048e 0x17423380450a29 0xdf4033840509ee)) (q (w 0x16200cc06d0032 0x124a02cc37d080a 0x1714327802d098a 0x9c01f841b0472) (w 0xd041a486850382 0x3e2016c6a9068e 0x1bc2f3829706f2 0x8bc01fc33d0d1e)))) (q (q (q (w 0x8dc028851509c2 0xb404780030602 0x340368349067e 0x47c320402d8032) (w 0x14610680270576 0x1114221800b0521 0x2e225838506ce 0xfe01f817b06a5)) (q (w 0xa04270854d0015 0x23c0018237007e 0x49428a822f00a2 0xe03686a90896) (w 0x7a40c9845105dd 0xc2a2864b0452 0x1b435481250d0a 0xe00c800d005a))) (q (q (w 0xaf2005c2470329 0x40c25784a904d6 0x19b40b28667099a 0xd0c1a5841302aa) (w 0xb608c81fc8033 0xfe1118101037e 0x12aa028c3fb0879 0xce202ec27b0b6e)) (q (w 0x5fa02fc33f0976 0x36402d8007003e 0x56434780eb057e 0x7e0318187046a) (w 0x704090828d0a81 0x118419f819680e7 0x14541a4850280eb 0x67401c80f88103)))))) (q (q (q (q (q (w 0x21612380398406 0x5340798055027d 0x160410a80ff0316 0x9fa02ac1b10a3a) (w 0x204284408d8432 0xea02fc07500be 0x142c1837b049a 0x17e02f85128077)) (q (w 0x7c29382c30221 0x29c19e81b100b6 0x19c42de401f845e 0x3da02dc695000e) (w 0x1d606c80a70ade 0xbcc32680df000d 0x2a611686c6813b 0x2ee1b6836f0639))) (q (q (w 0x9f400381990529 0x5dc33d85690766 0x12a05ec3950262 0x6dc05e404b84d2) (w 0x6e00d816c817b 0xcfc232832d0721 0x17c1b9805f0a26 0x106020812880bf)) (q (w 0x31e24c85d9070d 0x34610b82190759 0xaa402840db898e 0x1c435d81b481c7) (w 0x12ba038c67900fa 0xc2421682ed04ce 0x196403b407d860a 0x6c043407781f2)))) (q (q (q (w 0x149c12e401b800e 0x15c40d180990b46 0x15a04cc467010f 0x15e06a80d3013e) (w 0x27e28984610219 0x88427b840700a9 0x1407d84e10082 0x85c10c80c680ab)) (q (w 0x13da063c20d0c8e 0xb6c06380418082 0x76428a80550b26 0x17c28184e50a1a) (w 0x27c2898329000a 0x145c289832d0a12 0x118411084de80ab 0x16b2005c4610016))) (q (q (w 0x27e123855f03a2 0x31e08e80e1028d 0x33c07d80730015 0x2e002850d00a6) (w 0xf9c24e821900f9 0x76400585150826 0xca428184e50a1a 0x145c1968509000a)) (q (w 0xec289805f00aa 0x91c155400b8a26 0x2c050851280ab 0x194c18d80da80e7) (w 0x1f60e0820d0c8e 0x143403e805509ed 0x12ec1894055800a 0x2ac1798055011e))))) (q (q (q (q (w 0x27c27b40558a2a 0x1614270807d042a 0x17d428b85c701f6 0x145402a85030136) (w 0x1394002840d0a1a 0x2c289805f00e6 0x15608786148017 0x144c005859b0a11)) (q (w 0x842005c513015e 0x14a42d3405f8116 0x1f61be809880e7 0x19e204cc0a30161) (w 0x2bc272409f80d6 0x28e1af81968143 0xe741cd81730929 0x143c0db839500be))) (q (q (w 0x23c17981ef0146 0x155407f81c103be 0x100c04580e88147 0x6dc1ca839b086a) (w 0x7bc117835f0a1a 0x2c2028467011e 0x29c04e408b85e6 0x22c0ef40ab8966)) (q (w 0x22e2aa80ff0382 0x9b430e862301d9 0x17c1ce839b0616 0x143417981b7072a) (w 0x23c2aa80ff03de 0x2be21481c103be 0x14340db83950485 0xff417a854905e6)))) (q (q (q (w 0x2bc0e081df011e 0x22c051855501fe 0x3e4037815e8117 0x172404e84e10172) (w 0x42c13284b30a4e 0x14340db8395073a 0xc2c03a40a381fe 0xe74259809d061a)) (q (w 0xee431780df072a 0x7040f080ff0146 0x2ac2de40758016 0x1d4047850d0c62) (w 0x27628a8075842a 0xfdc15e82f107c9 0x12d426b80010026 0xeb40ab849b0606))) (q (q (w 0x70420982a30c96 0xf5c11b825a8003 0xe6c1ce854b05d2 0xe5424782f300be) (w 0x3fc00083b90c5e 0x7040f7864303c2 0x104c151864b05fa 0xc414d40018016)) (q (w 0x11bc26385a503f2 0xf92018c3ad094e 0xfdc19f82f10896 0x17c25a84d701d2) (w 0xeb40ab849b05e6 0x244018862f072a 0xa8c000808f012e 0x192c209821708ce))))))) (q (q (q (q (q (q (w 0x101428b809d00ea 0xbf400581c103de 0x2d2000c509042a 0x1392018c3ad091e) (w 0x2a000c08b0002 0x62848001001a 0x149406b84c70905 0x12f411c820906ce)) (q (w 0x2442aa80110836 0x1a202fc1c103be 0x8bc07785bd003e 0x1454318850300d3) (w 0x17c2f681610c96 0x77c008808f0122 0xeec091851d0aaa 0x1762008c00b0382))) (q (q (w 0x14642e083a5053a 0x6c412f82370a96 0x10a407d846709c2 0xeb424c85750192) (w 0x4410a8123080a 0x2c0e081e10776 0x7c04a84e080eb 0x1d410b851506be)) (q (w 0x16342ed401f8022 0x1a0c06280c3098e 0x25c04885ed040e 0x7041dd8123003e) (w 0x1a2008c0110016 0x14540138631011e 0x440b081550c96 0x2c1dd81c10246)))) (q (q (q (w 0x142428b800b001a 0x13da000c4e50002 0x40204011817a 0x7e02f80228003) (w 0xe241a782d705b9 0x12fc26b85db070e 0x163404d851b098e 0xf042e385370aa2)) (q (w 0x2c0e0831b00a6 0x2c00185028047 0x149c07880a8804f 0x16c326807104b2) (w 0x3ec270835f014e 0x143427b822f0046 0x14541e0802705e6 0xbc02e40238016))) (q (q (w 0x16f4132860f0bd6 0x171c29b808f0c62 0xbe00583c1004e 0x16c09c802900a1) (w 0x8bc1af8247014e 0x8c01780fb09c2 0x2c1e08515004e 0x1ac402640238a1a)) (q (w 0x88410b80d109c2 0x13dc354864b003e 0x9c40ed81bc803f 0x9435c8007028a) (w 0x14c1e082f308fe 0x2c2e380910092 0x69a014c537072a 0x15140378135039e))))) (q (q (q (q (w 0x91c12f82150b46 0xa407d84e100e2 0x7bc02c850305ee 0x8c2148467003e) (w 0x4202850d0a2e 0x38c0fe401f8016 0x183c13c847e8047 0x23c04885bd04ca)) (q (w 0x66c02485c70a6e 0x92a014c00b0782 0x163c03280350046 0x16c1bc806b052e) (w 0x8bc12380710072 0x138417b833d06be 0x9c1af802901f6 0xf040cd84f70742))) (q (q (w 0xde435d40238016 0x91c1d080390052 0x2c1e0819b09ee 0x151400c823c8053) (w 0x169c28c821507ba 0xe4038836504be 0x11428183a1007e 0x13dc123800b0782)) (q (w 0x140c01480fb09c2 0x8c2338515008a 0x101400f85170336 0x142400580010782) (w 0x6005806709ca 0x39a00cc2750bfd 0x64307401f86aa 0x32a00cc31704ca)))) (q (q (q (w 0x47c15b40238386 0x30c2b681f7007a 0x70418d80230122 0x162405d830c8053) (w 0x16aa017c32706ae 0xc9c1c7832305aa 0x1a9428a403586e6 0x193400340398002)) (q (w 0x8dc07b82eb01b2 0x2425b854b07ee 0xc424d848f06e6 0x14340e086430546) (w 0x2600580670a2e 0x4600580670021 0x192c20981c30011 0x19c28b850d0022))) (q (q (w 0x7c18640098016 0xbcc1ab838f0b3a 0x23c04d8503064e 0xe428683730012) (w 0x1aa401440098002 0x14640a985c08023 0x1004016401f847a 0x13840d58077028e)) (q (w 0x6a014c181048e 0x6ec03182df00d6 0x7c0c086910052 0x1adc07c80dd01b2) (w 0x145c2868373048e 0x1a9428a800b00ce 0x171c046801109ee 0xf0403385170386)))))) (q (q (q (q (q (w 0x1a9428a80530016 0x26c15285028023 0x24008801b811e 0x5d41b140098002) (w 0xa2c147850304ee 0x13c0118013006a 0x126c064848501fa 0x70409183ad0932)) (q (w 0x5a40e183bb06fa 0x19c28b86a50a2a 0x6c02080118016 0x212009c0090002) (w 0xe8400884f706e6 0x2c19380188023 0x26c2818357011e 0x400480130022))) (q (q (w 0x19c288400189ca 0x1414001850a8013 0x13f2008c00b003a 0xc280401380ce) (w 0xbc41fb40038016 0x6e1ed83628033 0x200fc34b07c1 0x4195802380ae)) (q (w 0x1422006c00b001a 0x340008023065e 0x158c14c8530801b 0xde41ba801f052e) (w 0x8dc11c82b90936 0x1aa4030864f093a 0xb4a011c413001a 0x152414c830f0a62)))) (q (q (q (w 0xae41bc837508b2 0x18432782370472 0xa6179800d0d52 0x169c27f82990035) (w 0x126c1b2837308b2 0x193c11b82390572 0x6e00686a900c2 0x442a480ad0b2d)) (q (w 0xae41b9837906ea 0x400580670182 0xcbc1958010805b 0x14443278237005a) (w 0xd6c13686048023 0xdd42848297004e 0x145415c813b06f2 0x4006864f046e))) (q (q (w 0x141c29c8002805b 0x4016850f0276 0x8c014801a8007 0x1422001c0030a1a) (w 0x4195832f004e 0x19c00080110006 0xe27b800b001a 0xbe41638617052d)) (q (w 0xcac17985dd0132 0x142401380030002 0xe0008003072e 0x74c00b832b004d) (w 0xc12380010abe 0x91c314852d0a12 0x341e080010006 0xd7414b40018016))))) (q (q (q (q (w 0x4131400386a2 0x411985148017 0x12cc2cc860e801b 0x1392008c2f304ca) (w 0xa00bc0010066 0x62001c0010106 0xf7c26884b90726 0x104c00785c10a32)) (q (w 0x48408d80090033 0x22401581f303e2 0x14c1e085c7019a 0x58c0d740098002) (w 0x4841df8655018e 0x9aa00dc0530782 0x5415081070d0e 0x195400d807b0982))) (q (q (w 0x14c1e08121077e 0x143400480010826 0x7c400c400980da 0x224015811b03e6) (w 0x14c1e085c7019a 0xf3416440158002 0x186419f80070ac6 0x4400182a706f2)) (q (w 0x3ec27080b70526 0x41ca82f3001a 0xc01785088007 0x1b400483a1002a) (w 0x5c005800d05fa 0xa7c15084c08007 0x104c2b180b3095e 0xc28940098782)))) (q (q (q (w 0x4600080470007 0x4600880010395 0x12040038025017d 0x3419f801f033e) (w 0x2200ac0010526 0x14c007863f06ce 0x52004c0010782 0x3c2e385370112)) (q (w 0x4c00483c100a6 0xe0c2604015801a 0xcfc2de8265002a 0xf0400680130012) (w 0x13d40058001016e 0x410d80030022 0x13e2005c0010396 0x4001800b0396))) (q (q (w 0x7403e400380aa 0x125c2ed82d88017 0x10c21d804d098e 0x460018502801b) (w 0x5ec2698613052d 0x19e40b785270666 0x1ac001833d0506 0x8ac052838d000e)) (q (w 0x40b840138002 0x2e001800a802b 0x145200cc0030101 0x2c00b80190012) (w 0x26001801d0a2e 0x6dc0a583330be5 0x3041be81090256 0xabc00080e50006)))))))) (q (q (q (q (q (w 0x156c005c15f0346 0x7941fd8401039a 0x39419f822f03da 0xb9400540198002) (w 0x10040e6830904ca 0x7b40f28231011e 0x407280190456 0x12c07d800c8017)) (q (w 0xd1c1a0828109c2 0x4c00d850c801b 0x10a41e0800d00f2 0x361be80c1067e) (w 0x6626d86650521 0x9f418685350265 0x57c1a98379026e 0x14340b783950026))) (q (q (w 0x3ec270801b087e 0x5419984cf0032 0x3041be83c10896 0x34000822b0006) (w 0x5c00880090016 0x13dc001801d0a2e 0x411885428013 0x112c35980188017)) (q (w 0x4604982ba801b 0x284004c0090a25 0x410f823e8027 0x404782b2802b) (w 0x11840868227009a 0x145a00cc0010a2a 0x641a4800d0076 0xc281801309ee)))) (q (q (q (w 0x1fc190400d8012 0x16b421f84010a4e 0x4041801503ca 0x1c04f8258802b) (w 0xb0408981150a4e 0x52003c0010106 0x104c003800b080e 0x20c113815d0a2e)) (q (w 0xd2400680fb09c2 0xc00985030032 0x160008009000a 0x792003c0010105) (w 0x40f640098002 0x3600084148017 0xaba009c0010755 0x407240158002))) (q (q (w 0x7600080208033 0xaa00fc001006d 0xfd40e382cf0002 0x32000c1f503f6) (w 0x6b400082390a46 0x3c00d8655018e 0x142200dc3bd00a6 0x48400d4021800a)) (q (w 0x24c1a683368037 0x46c1ef84d70022 0x58c0004011823e 0x440a381450aca) (w 0x14c00785c10a32 0x7c12b81dc8003 0xdcc04386190286 0x2c00480150802))))) (q (q (w 0xc00c801d000e 0xd141b58072800f 0x411d800d069a 0x14c00d83c1001e) (w 0x1a942898515000e 0x8400b80050b36 0x144a000c0030a06 0x4036851708b6)) (w 0x984f70042 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2612479 : (runProg 5 (evenMask 217) (s2612479,get4 s2612479 0) p2612479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h28 h36 h44 h56 h58 h59 h64 h75 h78 h79 h92 h96 h100 h107 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612479 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1391 u75 75) u92 92) u123 123),(R u121 Z2944 121),(R u1 Z5 1)⟩,⟨(R Z401 u80 80),Z1810,Z3430,(R Z401 u80 80)⟩,⟨Z894,Z2135,Z4117,Z894⟩,⟨Z1129,Z2444,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u78 Z1529 78) 96),(R u121 Z3138 121),(R u65 Z70 65)⟩,⟨Z488,(R u37 Z1910 37),Z3603,Z488⟩,⟨Z945,(R (R u107 (R Z2220 u75 75) 107) u123 123),Z945,Z945⟩,⟨(R u85 Z1169 85),Z2594,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z141,(R u96 Z1580 96),Z3211,Z141⟩,⟨Z565,(R u101 Z1985 101),Z3752,Z565⟩,⟨Z989,Z2330,Z989,Z989⟩,⟨(R u57 Z1239 57),(R u36 Z2667 36),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 Z3303 96),(R u78 Z284 78)⟩,⟨(R u79 Z656 79),Z2052,(R (R Z3914 u56 56) u120 120),(R u79 Z656 79)⟩,⟨Z1076,(R u78 Z2375 78),Z1076,Z1076⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2849,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,(R Z1470 u157 157),(R (R Z3099 u122 122) u123 123),Z35⟩,⟨(R u1 Z408 1),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3491,(R u1 Z408 1)⟩,⟨Z920,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z4137 u56 56) u120 120),Z920⟩,⟨(R u21 Z1140 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 (R u78 Z1538 78) 96),Z3158,(R u1 Z91 1)⟩,⟨(R u78 Z496 78),(R u101 Z1934 101),Z3639,(R u78 Z496 78)⟩,⟨Z967,(R u107 Z2252 107),Z967,Z967⟩,⟨Z1182,(R (R Z2619 u59 59) u179 179),Z1182,Z1182⟩⟩,⟨⟨Z155,(R u96 Z1586 96),(R (R (R Z3233 u59 59) u64 64) u191 191),Z155⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1996 101),Z3774,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1021,Z2341,Z1021,Z1021⟩,⟨(R u57 Z1251 57),(R u114 Z2688 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z296 u69 69),(R u36 Z1727 36),Z3317,(R Z296 u69 69)⟩,⟨(R (R u78 Z720 78) u80 80),(R (R Z2063 u100 100) u120 120),Z4023,(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 Z1083 21),Z2390,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z2855 u117 117) u120 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1493 85),Z3105,(R u1 Z43 1)⟩,⟨Z462,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3517,Z462⟩,⟨Z926,(R Z2166 u122 122),Z4153,Z926⟩,⟨(R u21 Z1144 21),(R Z2484 u80 80),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1543 78),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z104 1)⟩,⟨Z500,(R u101 Z1939 101),Z3663,Z500⟩,⟨Z971,(R u107 Z2259 107),Z971,Z971⟩,⟨(R u96 Z1213 96),(R Z2641 u123 123),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R u36 Z160 36),(R u79 Z1596 79),Z3246,(R u36 Z160 36)⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R u101 Z2000 101),Z3820,(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R Z1040 u92 92),(R u78 Z2362 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u121 Z1274 121),(R u114 Z2796 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u79 Z335 79),(R u114 Z1758 114),Z3322,(R u79 Z335 79)⟩,⟨(R u79 Z766 79),(R (R Z2086 u33 33) u43 43),Z4049,(R u79 Z766 79)⟩,⟨(R u85 Z1106 85),(R u107 Z2414 107),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1355,(R u57 Z2925 57),Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1518,(R u57 Z3117 57),(R u65 Z64 65)⟩,⟨Z474,Z1905,Z3524,Z474⟩,⟨Z936,(R u107 Z2198 107),Z936,Z936⟩,⟨(R u85 Z1159 85),(R (R u114 Z2588 114) u122 122),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1566,Z3199,(R u65 Z126 65)⟩,⟨Z515,(R u37 Z1961 37),Z3670,Z515⟩,⟨Z982,(R u37 Z2287 37),Z982,Z982⟩,⟨Z1220,Z2647,Z1220,Z1220⟩⟩,⟨⟨Z178,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 Z3294 96),Z178⟩,⟨(R u79 (R u78 Z645 78) 79),Z2020,Z3854,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1060 85),(R u78 Z2371 78),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1288,Z2806,Z1288,Z1288⟩⟩,⟨⟨Z353,(R u36 Z1775 36),Z3328,Z353⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u121 (R u107 Z2102 107) 121),Z4062,(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨(R u85 Z1110 85),(R u107 (R u79 Z2426 79) 107),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2940 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1392 u75 75) u92 92) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z403 u80 80),(R u107 Z1811 107),Z3445,(R Z403 u80 80)⟩,⟨Z897,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z4120 u56 56) u120 120),Z897⟩,⟨(R u21 Z1130 21),Z2450,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1530 96),(R u121 Z3143 121),(R u65 Z71 65)⟩,⟨Z489,(R u37 Z1911 37),Z3608,Z489⟩,⟨Z954,(R (R u107 (R Z2221 u75 75) 107) u123 123),Z954,Z954⟩,⟨(R u85 Z1170 85),Z2607,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z149,(R u96 (R u79 Z1582 79) 96),Z3227,Z149⟩,⟨Z566,(R u101 Z1986 101),Z3756,Z566⟩,⟨(R (R Z1011 u28 28) u148 148),Z2332,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),(R u114 Z2675 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u78 Z287 78),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 Z3306 96),(R u78 Z287 78)⟩,⟨(R u78 Z702 78),(R (R Z2058 u100 100) u120 120),Z3924,(R u78 Z702 78)⟩,⟨(R u21 Z1077 21),Z2376,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2850,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1475 85),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u1 Z37 1)⟩,⟨(R u65 Z449 65),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3495,(R u65 Z449 65)⟩,⟨(R u114 Z922 114),Z2154,Z4140,(R u114 Z922 114)⟩,⟨(R u21 Z1141 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1539 96),Z3178,(R u1 Z92 1)⟩,⟨(R u78 Z497 78),(R u101 Z1936 101),Z3644,(R u78 Z497 78)⟩,⟨Z968,(R u107 Z2253 107),Z968,Z968⟩,⟨Z1188,Z2630,Z1188,Z1188⟩⟩,⟨⟨(R u36 Z156 36),(R u96 (R u79 Z1587 79) 96),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u36 Z156 36)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1997 101),Z3810,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z1036 u92 92),Z2343,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u121 Z1265 121),(R (R Z2698 u100 100) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1737 u33 33) u50 50),Z3318,(R u79 Z331 79)⟩,⟨(R (R u78 Z721 78) u80 80),Z2064,(R (R Z4030 u56 56) u120 120),(R (R u78 Z721 78) u80 80)⟩,⟨(R u21 Z1085 21),(R (R Z2404 u15 15) u43 43),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1339 u122 122),(R (R Z2856 u117 117) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1496,(R u57 Z3106 57),(R u1 Z44 1)⟩,⟨Z463,(R u101 Z1889 101),Z3519,Z463⟩,⟨(R u114 Z927 114),(R Z2167 u122 122),(R (R Z4162 u56 56) u120 120),(R u114 Z927 114)⟩,⟨(R Z1154 u151 151),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z115 65),(R u78 Z1545 78),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z115 65)⟩,⟨(R u78 Z502 78),(R u101 Z1941 101),Z3665,(R u78 Z502 78)⟩,⟨Z972,(R Z2275 u100 100),Z972,Z972⟩,⟨Z1214,(R Z2642 u123 123),Z1214,Z1214⟩⟩,⟨⟨(R u36 Z161 36),(R u79 Z1598 79),(R Z3260 u123 123),(R u36 Z161 36)⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z2009,Z3822,(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R Z1041 u92 92),(R u78 Z2365 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u121 Z1277 121),(R u114 Z2797 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z336,(R (R Z1760 u97 97) u100 100),Z3323,Z336⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u121 (R u107 Z2093 107) 121),Z4054,(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,⟨(R u85 Z1107 85),(R u107 (R u79 Z2415 79) 107),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1358,(R u57 Z2927 57),Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1521 u14 14) u32 32),(R u57 Z3118 57),(R u65 Z65 65)⟩,⟨Z475,(R u37 Z1906 37),Z3525,Z475⟩,⟨Z941,(R u107 Z2201 107),Z941,Z941⟩,⟨(R u85 Z1166 85),(R (R u114 Z2589 114) u122 122),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1571,(R Z3207 u122 122),(R u65 Z127 65)⟩,⟨Z520,(R u37 Z1969 37),Z3703,Z520⟩,⟨(R Z983 u81 81),(R u101 Z2311 101),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1222 96),(R u36 Z2655 36),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z179,(R u96 (R Z1654 u92 92) 96),Z3296,Z179⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z2022 36),Z3866,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1062 85),Z2372,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1305,Z2823,Z1305,Z1305⟩⟩,⟨⟨Z373,(R (R Z1791 u33 33) u43 43),Z3424,Z373⟩,⟨Z795,(R u121 (R u107 Z2106 107) 121),Z4063,Z795⟩,⟨(R u85 Z1111 85),(R u107 (R u79 Z2427 79) 107),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2941 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1449 21),Z3052,(R u65 Z19 65)⟩,⟨(R Z404 u80 80),(R (R Z1814 u97 97) u100 100),Z3473,(R Z404 u80 80)⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4123,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1131 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z88,(R u78 Z1536 78),(R u121 Z3144 121),Z88⟩,⟨(R u78 Z491 78),(R u37 Z1913 37),Z3610,(R u78 Z491 78)⟩,⟨Z956,(R (R u107 (R Z2222 u75 75) 107) u123 123),Z956,Z956⟩,⟨(R u85 Z1171 85),Z2613,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u96 Z1584 96),Z3231,(R u36 Z150 36)⟩,⟨Z567,(R u101 Z1988 101),Z3767,Z567⟩,⟨(R (R Z1013 u28 28) u148 148),Z2335,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R u114 Z2677 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u78 Z288 78),Z1712,(R u96 Z3309 96),(R u78 Z288 78)⟩,⟨(R (R u78 Z718 78) u80 80),(R (R Z2060 u100 100) u120 120),(R (R Z3936 u56 56) u120 120),(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1080 21),Z2382,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2851,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1488 85),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u1 Z38 1)⟩,⟨(R Z455 u75 75),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3498,(R Z455 u75 75)⟩,⟨(R u114 Z924 114),Z2158,(R (R Z4150 u56 56) u120 120),(R u114 Z924 114)⟩,⟨(R u21 Z1142 21),Z2467,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u78 Z1540 78) 96),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z102 1)⟩,⟨(R u78 Z498 78),(R u101 Z1937 101),Z3645,(R u78 Z498 78)⟩,⟨Z969,(R u107 Z2255 107),Z969,Z969⟩,⟨Z1194,Z2636,Z1194,Z1194⟩⟩,⟨⟨Z158,(R u96 (R u79 Z1589 79) 96),(R (R (R Z3236 u59 59) u64 64) u191 191),Z158⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1998 101),Z3816,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z1037 u92 92),Z2346,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u121 Z1268 121),Z2753,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z333,(R u114 Z1755 114),Z3319,Z333⟩,⟨(R u78 Z722 78),(R u57 Z2070 57),Z4034,(R u78 Z722 78)⟩,⟨(R u85 Z1103 85),(R u107 Z2409 107),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u57 Z2923 57),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1500,(R u57 Z3111 57),(R u1 Z45 1)⟩,⟨Z469,(R u101 Z1891 101),Z3521,Z469⟩,⟨(R u114 Z929 114),(R Z2168 u122 122),(R (R Z4163 u56 56) u120 120),(R u114 Z929 114)⟩,⟨(R u85 Z1156 85),(R u121 (R u114 Z2516 114) 121),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u78 Z1546 78),Z3186,(R u65 Z117 65)⟩,⟨(R u78 Z503 78),Z1958,Z3666,(R u78 Z503 78)⟩,⟨Z980,Z2276,Z980,Z980⟩,⟨(R u96 Z1216 96),(R Z2644 u123 123),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z173,(R u79 Z1599 79),(R Z3262 u123 123),Z173⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z2011,Z3823,(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R u21 Z1046 21),Z2366,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z1280 121),(R u114 Z2798 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u79 Z344 79),Z1765,Z3325,(R u79 Z344 79)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u121 Z2096 121),Z4056,(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,⟨(R u85 Z1108 85),(R u107 (R u79 Z2421 79) 107),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2928 57),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1524 u14 14) u32 32),(R u121 Z3132 121),(R u65 Z68 65)⟩,⟨Z479,(R u37 Z1907 37),Z3545,Z479⟩,⟨Z943,(R (R u107 Z2217 107) u123 123),Z943,Z943⟩,⟨(R u85 Z1167 85),(R (R u114 Z2591 114) u122 122),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1574 u15 15) u32 32),(R Z3209 u122 122),(R u65 Z130 65)⟩,⟨(R (R Z534 u15 15) u43 43),(R u37 Z1970 37),Z3746,(R (R Z534 u15 15) u43 43)⟩,⟨(R Z985 u81 81),Z2325,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1225 96),Z2656,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z181,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 Z3297 96),Z181⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z2029 36),Z3868,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1066 85),(R u78 Z2373 78),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2824,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z382,(R u107 Z1808 107),Z3425,Z382⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2117,Z4064,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1112 85),Z2435,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R Z1389 u92 92) u123 123),(R u121 Z2942 121),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1452 21),Z3095,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z405 u80 80),(R u36 Z1831 36),Z3488,(R Z405 u80 80)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4134,(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1133 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1537 96),(R Z3155 u117 117),(R u1 Z90 1)⟩,⟨(R u78 Z492 78),(R u101 Z1932 101),Z3635,(R u78 Z492 78)⟩,⟨(R Z959 u17 17),(R u107 Z2250 107),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1180,(R (R Z2616 u59 59) u179 179),Z1180,Z1180⟩⟩,⟨⟨(R u36 Z151 36),(R u96 (R u79 Z1585 79) 96),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u36 Z151 36)⟩,⟨Z570,(R u101 Z1995 101),Z3769,Z570⟩,⟨(R (R Z1014 u28 28) u148 148),Z2340,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1248 57),Z2682,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u78 Z291 78),(R u36 Z1723 36),(R Z3311 u120 120),(R u78 Z291 78)⟩,⟨(R (R u78 Z719 78) u80 80),(R (R Z2062 u100 100) u120 120),Z3939,(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1081 21),Z2385,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2854 u117 117) u120 120),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1490 85),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u1 Z39 1)⟩,⟨Z459,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3500,Z459⟩,⟨(R u114 Z925 114),(R Z2164 u122 122),Z4152,(R u114 Z925 114)⟩,⟨(R u21 Z1143 21),(R Z2483 u80 80),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u78 Z1542 78) 96),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z103 1)⟩,⟨Z499,(R u101 Z1938 101),Z3661,Z499⟩,⟨Z970,(R u107 Z2256 107),Z970,Z970⟩,⟨(R (R Z1206 u32 32) u56 56),Z2639,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩⟩,⟨⟨(R u36 Z159 36),(R u79 Z1595 79),Z3245,(R u36 Z159 36)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1999 101),Z3817,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R Z1039 u92 92),(R Z2354 u14 14),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u121 Z1271 121),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u79 Z334 79),Z1756,Z3321,(R u79 Z334 79)⟩,⟨(R (R u78 Z723 78) u80 80),(R u57 Z2074 57),(R (R Z4046 u56 56) u120 120),(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1104 85),(R u107 Z2413 107),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1341,(R u57 Z2924 57),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1507,(R u57 Z3112 57),(R u65 Z63 65)⟩,⟨Z473,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3522,Z473⟩,⟨(R Z930 u81 81),(R Z2169 u122 122),(R (R Z4164 u56 56) u120 120),(R Z930 u81 81)⟩,⟨(R u85 Z1157 85),(R u114 Z2586 114),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1553,Z3188,(R u65 Z118 65)⟩,⟨(R u78 Z504 78),(R u37 Z1960 37),Z3668,(R u78 Z504 78)⟩,⟨Z981,(R u37 Z2278 37),Z981,Z981⟩,⟨(R u96 Z1219 96),(R Z2646 u123 123),(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩,⟨⟨Z175,(R u96 Z1641 96),(R Z3263 u123 123),Z175⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z2016 36),Z3825,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u78 Z2368 78),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1282 u81 81),(R (R Z2803 u117 117) u120 120),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R Z349 u69 69),(R u36 Z1771 36),Z3327,(R Z349 u69 69)⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u121 Z2100 121),(R (R Z4061 u56 56) u120 120),(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨(R u85 Z1109 85),(R u79 Z2424 79),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 Z1527 96),(R u121 Z3137 121),(R u65 Z69 65)⟩,⟨(R u78 Z486 78),(R u37 Z1908 37),Z3598,(R u78 Z486 78)⟩,⟨Z944,(R (R u107 (R Z2219 u75 75) 107) u123 123),Z944,Z944⟩,⟨(R u85 Z1168 85),(R (R u114 Z2592 114) u122 122),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R Z139 u75 75),(R (R Z1577 u15 15) u32 32),(R Z3210 u122 122),(R Z139 u75 75)⟩,⟨(R (R Z538 u15 15) u43 43),(R u37 Z1972 37),Z3749,(R (R Z538 u15 15) u43 43)⟩,⟨(R Z988 u81 81),Z2329,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1235,(R u36 Z2657 36),Z1235,Z1235⟩⟩,⟨⟨Z184,(R u96 (R Z1656 u80 80) 96),(R u96 Z3300 96),Z184⟩,⟨(R u78 Z650 78),Z2046,Z3902,(R u78 Z650 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u78 Z2374 78),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2829 u53 53) u56 56),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z400 u80 80),(R u107 Z1809 107),Z3427,(R Z400 u80 80)⟩,⟨Z883,Z2126,Z4115,Z883⟩,⟨Z1128,Z2439,Z1128,Z1128⟩,⟨(R (R (R Z1390 u75 75) u92 92) u123 123),(R u121 Z2943 121),(R (R (R Z1390 u75 75) u92 92) u123 123),(R (R (R Z1390 u75 75) u92 92) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2612479 ok2612479)
