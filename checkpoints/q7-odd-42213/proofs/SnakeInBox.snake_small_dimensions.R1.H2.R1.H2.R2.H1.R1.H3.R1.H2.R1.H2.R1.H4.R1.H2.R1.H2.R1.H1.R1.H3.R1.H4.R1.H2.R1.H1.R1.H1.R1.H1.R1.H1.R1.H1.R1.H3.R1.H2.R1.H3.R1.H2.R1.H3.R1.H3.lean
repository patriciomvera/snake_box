import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2677677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044899) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 6241755205) (lf 132507192107217)) (node (node (lf 84122371432583) (lf 131956697071716) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 14765555860) (lf 8255299647)) (node (lf 1220755) (lf 103366241173652) (lf 1843297) (lf 3211569)) (node (lf 120958896783508) (lf 860289795624386718) (lf 136905372803301) (lf 92368640737296))) (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030824968) (lf 6376005711) (lf 2023651)) (node (node (lf 112711552868493) (lf 138555109113976) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 16711950553) (lf 1157563659344281824)) (node (lf 1252030384766599174) (lf 1107989974220161190) (lf 1153045214430691536) (lf 3227973)) (node (lf 1335331) (lf 1630403) (lf 2056427) (lf 92369177608216))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 483375) (lf 6510223439) (lf 140754200477928)) (node (lf 2951623176328392572936) (lf 97318390276241) (lf 1126021967399051418) (lf 3227925)) (node (lf 12282159239) (lf 12550824091) (lf 130307766132933) (lf 3277139)) (node (lf 55528894275589) (lf 127007486173319) (lf 139104396091597) (lf 12080889908))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 123709085556881) (lf 68727732019261)) (node (lf 3025491222364862709779) (lf 12282405043) (lf 16980353229) (lf 3178789)) (node (lf 1269787) (lf 16980091053) (lf 60480052314150) (lf 3309933)) (node (lf 30239724216359) (lf 876635) (lf 132507192058031) (lf 12214255651)))) (node (node (node (node (lf 548871) (lf 16912769148) (lf 548871) (lf 548871)) (lf 127005875298439) (lf 14027432133) (lf 9445818464107210014928)) (node (node (lf 92918464454789) (lf 15772467302) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 16577667223) (lf 8188182590)) (node (lf 1253525) (lf 1499191) (lf 53332555735073) (lf 3326257)) (node (lf 87421577519247) (lf 12752224432) (lf 1080992019110461608) (lf 13087408144))) (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 128104984289445) (lf 7449862223) (lf 1859763)) (node (lf 1216014783430647814) (lf 62125695688745) (lf 6376104027) (lf 3227907)) (node (lf 87421443301511) (lf 9076653868811560468630) (lf 15504023779) (lf 3211591)) (node (lf 811043) (lf 6778560517) (lf 62129722662957) (lf 13087473688))) (node (node (node (lf 2617319431) (lf 136351656640566) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 6510223437) (lf 2056315)) (node (lf 792713258540826760) (lf 11879653521) (lf 1567305453124927564) (lf 3211543)) (node (lf 13745439023113) (lf 68723570860085) (lf 1062977070778040484) (lf 3342685)) (node (lf 99517413531813) (lf 4765294601) (lf 8855504637150434525356) (lf 15033679968))) (node (node (node (lf 13745036271623) (lf 16912449603) (lf 13745036271623) (lf 13745036271623)) (lf 3020201997) (lf 1008921229322190992) (lf 68727664771132)) (node (lf 12013723795) (lf 12282388627) (lf 1826911) (lf 3326245)) (node (lf 14698143899) (lf 16980091053) (lf 9076870068535266394310) (lf 3244399)) (node (lf 56627600613383) (lf 1794253) (lf 1080995317913600174) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 756688309476966532) (lf 16107044971) (lf 756688309476966532) (lf 756688309476966532)) (lf 7449600047) (lf 135254427353238) (lf 17249050873)) (node (lf 12147925125) (lf 34088551858214) (lf 53332488618016) (lf 3309885)) (node (lf 855771350710796430) (lf 17181425840) (lf 1925227) (lf 9664552976))) (node (node (node (lf 9463472261) (lf 15772057652) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 14027448463) (lf 16712130743)) (node (lf 113810124972175) (lf 11215841098488869093392) (lf 6376087635) (lf 3318163)) (node (lf 10268893319) (lf 4094124059) (lf 59930162520101) (lf 3162443)) (node (lf 1859747) (lf 15369543813) (lf 68726792429645) (lf 10201423896))) (node (node (node (lf 4764917767) (lf 15301640259) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 7584096337) (lf 1007707)) (node (lf 936845489248256136) (lf 8855234388183685070992) (lf 16980353243) (lf 3326231)) (node (lf 13745371906056) (lf 12685107381) (lf 1892455) (lf 3342687)) (node (lf 125905424130181) (lf 4698177544) (lf 62129856897103) (lf 1925278))) (node (node (node (lf 2751537159) (lf 15033262176) (lf 2751537159) (lf 2751537159)) (lf 12685025453) (lf 6107586579) (lf 141304224768221)) (node (lf 29138736029715) (lf 33538661834789) (lf 15101321435) (lf 3326247)) (node (lf 120409073901723) (lf 1432179320012849198) (lf 9076870068535266164902) (lf 3342703)) (node (lf 88858040197222780681601030) (lf 1925327) (lf 62129856946225) (lf 15301640227)))) (node (node (node (node (lf 1335431) (lf 11275165736) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 14832738445) (lf 811091)) (node (node (lf 9731940485) (lf 16912449643) (lf 9731940485) (lf 9731940485)) (lf 11879702671) (lf 1777817) (lf 141303956250849)) (node (lf 1237015) (lf 100617327796375) (lf 1013431976714764496) (lf 3309887)) (node (lf 999903581552427150) (lf 581699) (lf 1007723) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 12214362166) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 16040845519) (lf 2039929)) (node (lf 927837191354310790) (lf 11879702673) (lf 16846135515) (lf 3260685)) (node (lf 12282159251) (lf 4501284810151336230938) (lf 59380406698020) (lf 3293515)) (node (lf 29139809902597) (lf 6912794631) (lf 110016824868412175078228012) (lf 138548666662936))) (node (node (node (lf 13355786375) (lf 876611) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 132506252353743) (lf 16846119099)) (node (lf 1812111379) (lf 3557187603) (lf 16980386013) (lf 3244321)) (node (lf 972861642219094152) (lf 12685058221) (lf 61029808136231) (lf 3309923)) (node (lf 8412526040113757855906) (lf 630851) (lf 7449927759) (lf 11274616867))) (node (node (node (lf 22541666230281) (lf 138553498501216) (lf 22541666230281) (lf 22541666230281)) (lf 15906218149) (lf 14564237461) (lf 1153060609606910140)) (node (lf 10268876947) (lf 29140413874196) (lf 123710025097375) (lf 3260715)) (node (lf 14832607387) (lf 12819292319) (lf 128108608659625) (lf 83572547584016)) (node (lf 96218610196615) (lf 1679437) (lf 62129789829168) (lf 876579))))) (node (node (node (node (node (lf 155653) (lf 16107462768) (lf 155653) (lf 155653)) (lf 100617059360903) (lf 7315497029) (lf 141303419347177)) (node (node (lf 92918464454791) (lf 136354743648356) (lf 92918464454791) (lf 92918464454791)) (lf 3288719399) (lf 120960776175764) (lf 8255168575)) (node (lf 12147925139) (lf 99517749035156) (lf 53332690051153) (lf 3244337)) (node (lf 120958896783500) (lf 12819341489) (lf 132506789388457) (lf 98965710602256))) (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 7449747535) (lf 2023603)) (node (lf 11610988677) (lf 16040583343) (lf 15101272217) (lf 3162371)) (node (lf 87421443301523) (lf 1107989974220161174) (lf 1859683) (lf 3293509)) (node (lf 303139) (lf 1859779) (lf 1941613) (lf 98966247473176))) (node (node (node (lf 7231862348606289805445) (lf 12214689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 876591) (lf 7583965263) (lf 140754200477912)) (node (lf 2951695242168969035784) (lf 11879686289) (lf 1810525) (lf 3277077)) (node (lf 6715326495144419672198) (lf 16845856923) (lf 128108474179749) (lf 3342675)) (node (lf 88253503491431971867082756) (lf 15503777927) (lf 139104396091565) (lf 12215107638))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 132505178579089) (lf 68726792364093)) (node (lf 10134659219) (lf 12550840499) (lf 1810637) (lf 3195173)) (node (lf 155037179535378) (lf 2072765) (lf 135805324288167) (lf 3342701)) (node (lf 56628003282983) (lf 12175328519692063703106) (lf 132507191861423) (lf 12215148598)))) (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 14832771277) (lf 9445818464107210014896)) (node (node (lf 92919001325701) (lf 131956831289446) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 135254830153926) (lf 8188051518)) (node (lf 99516071190661) (lf 34638307680279) (lf 53332622934096) (lf 3227955)) (node (lf 105014032031887) (lf 140750240579760) (lf 1117020816129425576) (lf 123154966773776))) (node (node (node (lf 2483200005) (lf 125356405981236) (lf 2483200005) (lf 2483200005)) (lf 128104984289417) (lf 14027448519) (lf 137455464104114)) (node (lf 87420906365063) (lf 26941055115281) (lf 6241869907) (lf 3252619)) (node (lf 100615985504407) (lf 1531963) (lf 8634112179769926238370) (lf 3227975)) (node (lf 1351843) (lf 11953940561512599404548) (lf 68727060930637) (lf 123155503644696))) (node (node (node (lf 4764803079) (lf 138550679928886) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 7583965261) (lf 1024123)) (node (lf 936828446616682632) (lf 16174686377) (lf 1567320846287716428) (lf 3227927)) (node (lf 18143619768329) (lf 68723570810925) (lf 1044961022799544484) (lf 3211615)) (node (lf 125905692598437) (lf 5436399625) (lf 9298240007368015970476) (lf 15302115428))) (node (node (node (lf 1140924423) (lf 16913031292) (lf 1140924423) (lf 1140924423)) (lf 7315234853) (lf 1080978823360118928) (lf 563017030879117372)) (node (lf 12013756563) (lf 12550824083) (lf 6510338139) (lf 3211559)) (node (lf 14698111123) (lf 1564735) (lf 9076870068535266394278) (lf 3260783)) (node (lf 30239724199943) (lf 1925325) (lf 1076488969238724782) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 15906480325) (lf 1007715)) (node (node (lf 756688309946753158) (lf 16108052592) (lf 756688309946753158) (lf 756688309946753158)) (lf 4058562945784431820814) (lf 135254830006422) (lf 141304224686305)) (node (lf 1220741) (lf 34088551858198) (lf 123709890961617) (lf 3326269)) (node (lf 999886538786652302) (lf 17181409456) (lf 893035) (lf 15771762704))) (node (node (node (lf 10000343173) (lf 131953475846196) (lf 10000343173) (lf 10000343173)) (lf 1044928033423917192) (lf 14966972615) (lf 2023655)) (node (lf 96217938911367) (lf 11216124826914795126800) (lf 6376087579) (lf 3326211)) (node (lf 12282175639) (lf 8254890043) (lf 55531981545509) (lf 3195211)) (node (lf 1351717) (lf 1026932878448541828) (lf 68726792429613) (lf 15771828248))) (node (node (node (lf 4765048839) (lf 15302418532) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 6510223377) (lf 1007675)) (node (lf 936845489248239752) (lf 1466419) (lf 1810651) (lf 3244315)) (node (lf 17593863946248) (lf 1548475) (lf 61029808365639) (lf 3162467)) (node (lf 125906229502117) (lf 5369282568) (lf 62129856897071) (lf 16107421808))) (node (node (node (lf 1140924421) (lf 15772418144) (lf 1140924421) (lf 1140924421)) (lf 15906250925) (lf 1522266157645053970) (lf 141304224653533)) (node (lf 29138736029701) (lf 33538661720085) (lf 123710025195679) (lf 3162411)) (node (lf 981886983952621714) (lf 12819325111) (lf 9076870067985174806694) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 62129856716849) (lf 15302156388)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 26391030841380) (lf 15906480269) (lf 811059)) (node (node (lf 95117487743109) (lf 16913358972) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 16711950553) (lf 17249018097)) (node (lf 30238247673875) (lf 105015642742935) (lf 1153045214564942040) (lf 3326271)) (node (lf 53328528744465) (lf 680003) (lf 1941739) (lf 10604445720))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (lf 368675) (lf 14966972559) (lf 141303956300009)) (node (lf 1187857) (lf 16174686383) (lf 16846151899) (lf 3211535)) (node (lf 100615985488007) (lf 12819341499) (lf 55531914428452) (lf 3342667)) (node (lf 55528894308389) (lf 12027736546106338197510) (lf 139104396091621) (lf 1294371))) (node (node (node (lf 11208351879) (lf 1925187) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 123709085573265) (lf 1135045110511911098)) (node (lf 5570207763) (lf 3959873587) (lf 1843421) (lf 3277089)) (node (lf 118757524684948) (lf 1548469) (lf 60480052543558) (lf 3342691)) (node (lf 8412490009117514285188) (lf 745549) (lf 7449927727) (lf 11275624488))) (node (node (node (lf 1677860873) (lf 126459138850916) (lf 1677860873) (lf 1677860873)) (lf 15906349229) (lf 14765719748) (lf 1153060609606779068)) (node (lf 99516071190675) (lf 32988905898004) (lf 14967070879) (lf 3309867)) (node (lf 14832279693) (lf 12819226783) (lf 136905372803303) (lf 10604380176)) (node (lf 127005338443943) (lf 5436448837) (lf 62129789599792) (lf 1925155))))) (node (node (node (node (node (lf 155655) (lf 16644333688) (lf 155655) (lf 155655)) (lf 127005875364007) (lf 7315628109) (lf 141303419314385)) (node (node (lf 92919001325703) (lf 138553766936676) (lf 92919001325703) (lf 92919001325703)) (lf 4228259887) (lf 14967054535) (lf 7449862207)) (node (lf 10268876933) (lf 846776247694688404) (lf 53332690051105) (lf 3260721)) (node (lf 990895282450497676) (lf 17248542897) (lf 136904835899561) (lf 100065222246416))) (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (lf 128104447402149) (lf 6375989319) (lf 2056419)) (node (lf 13758472325) (lf 8781505959783715618958) (lf 16711884953) (lf 3187075)) (node (lf 100615582834835) (lf 1107986125593821334) (lf 6913040483) (lf 3342661)) (node (lf 319523) (lf 1613893) (lf 68727060930661) (lf 100065759117336))) (node (node (node (lf 1105927) (lf 15772074038) (lf 1105927) (lf 1105927)) (lf 483363) (lf 62128917192783) (lf 136905708339416)) (node (lf 97316511015053) (lf 16174686381) (lf 68725987057755) (lf 3293461)) (node (lf 1253401) (lf 9224227824150620029082) (lf 130307497435301) (lf 3178845)) (node (lf 88255274378863047984037892) (lf 1035941177349128326) (lf 139104127590605) (lf 1294403))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 132506252353681) (lf 68727664902236)) (node (lf 10403094675) (lf 12148170899) (lf 2072797) (lf 3227941)) (node (lf 10671579283) (lf 12685058221) (lf 128108608413863) (lf 3162479)) (node (lf 30239321546759) (lf 1695949) (lf 131407143362735) (lf 548899)))) (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 15906513101) (lf 8892402629997261095088)) (node (node (lf 684626317392527492) (lf 136354877866086) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449468967) (lf 122060287819926) (lf 7382745150)) (node (lf 10268876933) (lf 30239992635415) (lf 53332622934048) (lf 3178813)) (node (lf 122606218076303) (lf 17181425852) (lf 1117024664621465768) (lf 125353990062096))) (node (node (node (lf 4630683653) (lf 126455917625396) (lf 4630683653) (lf 4630683653)) (lf 792726454291169416) (lf 14966989007) (lf 16712130791)) (node (lf 96216999387271) (lf 62125695672361) (lf 8255152219) (lf 3260675)) (node (lf 10671562903) (lf 4228358203) (lf 1876069) (lf 3293511)) (node (lf 1368227) (lf 15369609413) (lf 68727060930605) (lf 125354526933016))) (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 5436448785) (lf 8389615707)) (node (lf 7674638247921714299016) (lf 132503030800529) (lf 15101305051) (lf 3277079)) (node (lf 18143619751945) (lf 1423171021246464044) (lf 1062975421309026468) (lf 3293535)) (node (lf 99517145063557) (lf 5369282628) (lf 1957999) (lf 15436333158))) (node (node (node (lf 22541666164743) (lf 125359358771296) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 1080987069898670224) (lf 68726725247036)) (node (lf 801725406134829203) (lf 6863008549520194945170) (lf 6510338127) (lf 3227943)) (node (lf 102815008776339) (lf 4228341815) (lf 8781695141208057757862) (lf 3285391)) (node (lf 56628540203047) (lf 1695939) (lf 1974385) (lf 15033172003)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 13758931085) (lf 1007699)) (node (node (lf 756688309946753156) (lf 16643981419) (lf 756688309946753156) (lf 756688309946753156)) (lf 11879702695) (lf 1843417) (lf 17249050865)) (node (lf 1482901) (lf 30239925518358) (lf 141302345474257) (lf 3211583)) (node (lf 999903581552459926) (lf 1597507) (lf 909419) (lf 131951059927056))) (node (node (node (lf 11074084997) (lf 136351522422836) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957384) (lf 16040714439) (lf 16577781943)) (node (lf 113810124955783) (lf 11879702697) (lf 4501428942933745877018) (lf 3350935)) (node (lf 100615985488019) (lf 4228341811) (lf 59930162274341) (lf 3244363)) (node (lf 29140078370853) (lf 1630279) (lf 110016382146554406048989228) (lf 131951596797976))) (node (node (node (lf 10134560903) (lf 15435874371) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 7583965201) (lf 16980599003)) (node (lf 1204243) (lf 3691421747) (lf 16980353243) (lf 3178785)) (node (lf 17593863929864) (lf 16980091067) (lf 61029808365607) (lf 3195235)) (node (lf 125906229436549) (lf 5369266184) (lf 7584211023) (lf 16644292728))) (node (node (node (lf 22541666164741) (lf 131956428636256) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 14832836805) (lf 141304224522429)) (node (lf 1243006692703223812) (lf 32988906012708) (lf 15101321423) (lf 3195179)) (node (lf 12684845197) (lf 12819325087) (lf 132506789404901) (lf 3187075)) (node (lf 88859811120685952352403462) (lf 1925339) (lf 62129722499121) (lf 15435874339)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 22542538801160) (lf 1695823) (lf 67076786634802)) (node (node (lf 11611021453) (lf 136355548954736) (lf 11611021453) (lf 11611021453)) (lf 12819226791) (lf 15101272217) (lf 17249018081)) (node (lf 30238247673863) (lf 135801968320663) (lf 1153045214564942032) (lf 3350935)) (node (lf 158331889188880) (lf 811075) (lf 1958123) (lf 10200834072))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 8781650092566125265038) (lf 141303956185305)) (node (lf 26940249612297) (lf 132503030849681) (lf 14967070875) (lf 3178773)) (node (lf 10671546503) (lf 16845873339) (lf 486444291670442020) (lf 3162451)) (node (lf 55528088969221) (lf 15503843527) (lf 132507057823949) (lf 1335454))) (node (node (node (lf 13355835527) (lf 1597547) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 132505178595473) (lf 2072701)) (node (lf 3422740499) (lf 3691405331) (lf 15101305037) (lf 3293473)) (node (lf 118757524684936) (lf 16980091061) (lf 60480052543526) (lf 3178861)) (node (lf 8412526037914533249156) (lf 745551) (lf 110620845065368920025317422) (lf 12080021539))) (node (node (node (lf 2751602697) (lf 15301697636) (lf 2751602697) (lf 2751602697)) (lf 15906218125) (lf 14765719700) (lf 1139548160517701820)) (node (lf 10268876947) (lf 103915996881045) (lf 14966972575) (lf 3326251)) (node (lf 103364428988556) (lf 105015911309471) (lf 132506789404841) (lf 9663963152)) (node (lf 100616656707719) (lf 6241787981) (lf 62129655382064) (lf 1335403))))) (node (node (node (node (node (lf 286727) (lf 16912449571) (lf 286727) (lf 286727)) (lf 127005338427527) (lf 6241755149) (lf 141303419314353)) (node (node (lf 84122371432581) (lf 15435915366) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 14564253847) (lf 8188182622)) (node (lf 12147957909) (lf 103366241058964) (lf 53332689952801) (lf 3309873)) (node (lf 120958896734348) (lf 17248526513) (lf 136905372803241) (lf 9664225296))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 128104984289447) (lf 7449731143) (lf 2056371)) (node (lf 918828891648401540) (lf 1450033) (lf 1794139) (lf 3195139)) (node (lf 10268893331) (lf 1107989974220062870) (lf 106993846205060452603936802) (lf 3162439)) (node (lf 417827) (lf 6778626117) (lf 62129722662989) (lf 10201096216))) (node (node (node (lf 1543577607) (lf 131953610063926) (lf 1543577607) (lf 1543577607)) (lf 876603) (lf 53331750412305) (lf 140754200363224)) (node (lf 97316511015049) (lf 132503030833297) (lf 68725987057741) (lf 3162391)) (node (lf 18143619768341) (lf 1548349) (lf 1062977070778040516) (lf 3195229)) (node (lf 88255274414894044026257412) (lf 5436399685) (lf 139104127590573) (lf 1597598))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 1080987069898670284) (lf 68727664902204)) (node (lf 12013707411) (lf 12550856883) (lf 16980353229) (lf 3309861)) (node (lf 12550660251) (lf 16980091061) (lf 135805189808295) (lf 3211631)) (node (lf 56628540153895) (lf 1679555) (lf 1080995317913796782) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 11274838056) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 14027432077) (lf 9445818464107209818288)) (node (node (lf 756683911430455428) (lf 138553901154406) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228243471) (lf 135254830153878) (lf 141304224751841)) (node (lf 12147957909) (lf 34638307581975) (lf 53332622835744) (lf 3277117)) (node (lf 122608365592731) (lf 140750240579760) (lf 1117024664621449384) (lf 126453501706256))) (node (node (node (lf 4630814725) (lf 12080472116) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 16040730831) (lf 2040055)) (node (lf 96217938927759) (lf 62125695639569) (lf 6241869851) (lf 3293443)) (node (lf 100615582834823) (lf 4094124083) (lf 59930162520133) (lf 3342663)) (node (lf 1466531) (lf 13758931077) (lf 62129722466349) (lf 126454038577176))) (node (node (node (lf 2617434119) (lf 15033983072) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 62128917192781) (lf 8389615675)) (node (lf 936845489248256140) (lf 16174686353) (lf 15101305051) (lf 3293463)) (node (lf 17593863946260) (lf 1423205656064114732) (lf 1062977070777794724) (lf 3318163)) (node (lf 125906229469349) (lf 43985163288584) (lf 7584211047) (lf 1294443))) (node (node (node (lf 1677795335) (lf 126458870415456) (lf 1677795335) (lf 1677795335)) (lf 11879686309) (lf 1080987069898653840) (lf 141304224768237)) (node (lf 1220629) (lf 1482805) (lf 1576312652513886286) (lf 3309863)) (node (lf 120407194820755) (lf 4228309039) (lf 9076843046387410583718) (lf 3309935)) (node (lf 56628540137479) (lf 1794255) (lf 62129856946257) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 15906611405) (lf 1007667)) (node (node (lf 1207006484530044932) (lf 16644923512) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12819243183) (lf 2040025) (lf 17249050849)) (node (lf 12147925125) (lf 34088551759894) (lf 9445746397716005191888) (lf 3277119)) (node (lf 999903581552459918) (lf 565315) (lf 876643) (lf 136349106503696))) (node (node (node (lf 13221568645) (lf 138550545711156) (lf 13221568645) (lf 13221568645)) (lf 1044931881915941000) (lf 13893165199) (lf 2023607)) (node (lf 927837190414786694) (lf 132503030849705) (lf 14967087323) (lf 3178765)) (node (lf 10671546515) (lf 8254906427) (lf 59380406698052) (lf 3260747)) (node (lf 55528357437477) (lf 6912860231) (lf 110016824881924623630434348) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 62128917192721) (lf 16980598971)) (node (lf 1543675923) (lf 3959857203) (lf 15101305037) (lf 3211553)) (node (lf 84122707067016) (lf 16980091067) (lf 56631493189671) (lf 3228003)) (node (lf 6641602578041397330052) (lf 647245) (lf 7584210991) (lf 16912728188))) (node (node (node (lf 1677795333) (lf 136354475212896) (lf 1677795333) (lf 1677795333)) (lf 11611185293) (lf 14832836757) (lf 1153060609606910172)) (node (lf 1243022085866012676) (lf 32988906012692) (lf 15101321375) (lf 3244331)) (node (lf 14832328845) (lf 12819292335) (lf 136904835916005) (lf 3219847)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 62129789829200) (lf 15436374118)))) (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 26391030841352) (lf 5436465223) (lf 2056439)) (node (node (lf 13758505101) (lf 138554572243056) (lf 13758505101) (lf 13758505101)) (lf 11745419407) (lf 16711884953) (lf 17248952545)) (node (lf 1252013892092182534) (lf 855784546461073558) (lf 1153045214564909264) (lf 3178821)) (node (lf 158336117121040) (lf 1614019) (lf 1925347) (lf 10939990040))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 385059) (lf 1712209) (lf 1153058410315186392)) (node (lf 44533509529617) (lf 11879686313) (lf 16846119067) (lf 3195157)) (node (lf 12282224791) (lf 12819325083) (lf 59380406452260) (lf 3227987)) (node (lf 55528894341157) (lf 13893165191) (lf 132507057823917) (lf 11275583528))) (node (node (node (lf 11208417415) (lf 1925315) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 132506252353741) (lf 68727732019293)) (node (lf 5570224147) (lf 92484965266054652776169490) (lf 16980386013) (lf 3326241)) (node (lf 118757524668552) (lf 1548461) (lf 56631426072614) (lf 3195245)) (node (lf 1368103) (lf 876623) (lf 132507192058063) (lf 12080930868))) (node (node (node (lf 2751668233) (lf 15772450916) (lf 2751668233) (lf 2751668233)) (lf 8707709976289488437388) (lf 14497120404) (lf 1153060608667254972)) (node (lf 12147925139) (lf 103366241173668) (lf 1008928926708908190) (lf 3178801)) (node (lf 120956615032972) (lf 105015642808479) (lf 136904835915945) (lf 10939924496)) (node (lf 127005875314855) (lf 7315529805) (lf 141303419363565) (lf 1925283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9a451c4e50cf9 0xc8a18fc31f0c46 0x734183432785c2 0x192c34548a58222) (w 0x9d413b817c914f 0x22a630a868a84eb 0xc02455c415014d 0x78418848ad86b6)) (q (w 0x1bdc0e2824906de 0x1aa435286ab0dc2 0x15aa457c00d0d46 0x1a22458c6230c52) (w 0xfc1d948b38b9e 0x19dc23d847d0b76 0x185c18948b58caa 0x13e427983f6916f))) (q (q (w 0x22ee16a83129173 0x20cc41b85bb1055 0x1a4434e8878917b 0xdd41bd825c917f) (w 0x230e292855a9183 0xc8a462c7770e65 0x192c34348c78c6e 0x232e01282f89193)) (q (w 0x1a22466c4f7091d 0x21fc12e48cf8c96 0x23460d581c9039e 0xc02469c1c904b9) (w 0x1b2408f48d58c46 0x2366083815691af 0xbe246dc2bf04b9 0x9c01288dd85aa)))) (q (q (q (w 0xa3c145831091bf 0xa3e16583928517 0x1b3a470c5bb0cfd 0x173c2fd46b18d62) (w 0x1bec3a787388d9f 0x190a471c24907c6 0x7f419248e58c5e 0x23a6318864291cf)) (q (w 0x23ae08182e50601 0x1bf612486b50df9 0xc7a476c10902b1 0xc8a477c37903fa) (w 0x186c29d48f185d2 0x23d632b825c91e7 0x1a32365c7730d95 0x139423e48f78b9e))) (q (q (w 0x1b4635a86d091f3 0x219e40288670041 0x23ee27385c10cfd 0xc0247ec1650041) (w 0x23fe08a82e106ce 0x1694480c5cf0bed 0x24162d1867e9207 0x1a2a483c4f70919)) (q (w 0x185c34549098ca2 0x243627b87be9217 0x922487c0e50321 0x5a40c946fb8df6) (w 0x244e0b584c09223 0x1f1e3de87c70041 0x24560968131024e 0x6bc3f186370649))))) (q (q (q (q (w 0xd8c1c94917835a 0x246e32586689233 0x57a48ec64b0ccd 0x1964315491f820a) (w 0xf8c46287669243 0xe941e648c58bba 0x249603e87789247 0x1bdc493c7730d51)) (q (w 0x9e42e54929801a 0x8da495c5470a96 0x24b62e5827304f2 0x1cd2497c4c30901) (w 0x249e1f1800d124e 0x142a498c02f0439 0x234c1814933898e 0x24d616a82f491a7))) (q (q (w 0x130249bc6130a71 0x5a4260493989aa 0x24e60b489389277 0xc4249ec61b0621) (w 0xda412e493f85aa 0x1954489435786ae 0x25060dd853a9227 0x1cc2359c6b50d65)) (q (w 0x25c1f186b70eea 0x250e1bc879a8d6b 0x86a4a2c13f0f35 0xb9c12e49478376) (w 0x252e32586649293 0x18aa4a6c4510a15 0x6ec29f494f8caa 0x254e1b9838c92a3)))) (q (q (q (w 0x18fa4aac4510a21 0x16b43334957892e 0x256e03f83d292b3 0xe4c1c8835f1181) (w 0x257e22885fc92bb 0x324b0c4570a1d 0x872354c6ab0d52 0x652355c07f03be)) (q (w 0x1fc1e8496382ce 0x259e37e877092cb 0x18324b4c4030cc9 0x2524191496b887e) (w 0xbfa4a4c1ad040a 0xb84418496d85c2 0x25c60fd825c92df 0x20ac2d2869b1065))) (q (q (w 0x25d622883d292e7 0x59c0c1497780fe 0x25ee164838892f3 0x25b2494c9290491) (w 0x11441e6497d83a6 0x1bde37b824892ff 0x97239ac73507c5 0x234a4c0c36506a2)) (q (w 0xcf62d08627067a 0xbb2469c03d0601 0x27413f498381d6 0x1fc03d8780930b) (w 0x2626348863e930f 0x1a8e35286a30019 0x552352c07f0439 0xd1c1c4498b80fe)))))) (q (q (q (q (q (w 0x263e2d28664931b 0x4740a949918c96 0x265638a83709327 0xc524cbc16907ed) (w 0x130c23e499985aa 0x143a4cec0ef1337 0xec42a5499f88a2 0x268e1ad83889343)) (q (w 0x5524d2c07f02a5 0xed44ba49a781e6 0x8724d5c07f1353 0xdac1c449ad8376) (w 0x19124d8c347135f 0x159431689b3892e 0x26de0b28180936b 0x33a4dcc3a512fd))) (q (q (w 0x185c33449bb813a 0x26447e49bd85ee 0x11e423a81870302 0x26fe16380ce91fb) (w 0x6624e0c07f0f7d 0x3bc24049c38232 0x26b24e3c2f7138b 0x59407649c980fe)) (q (w 0x192c33549cb8202 0x34404f84668cd7 0x129432249cd8192 0x27460b48180939f) (w 0x18aa4e9c06707a5 0x199a1a1c3430682 0x55a4eac5ad0696 0x9724ebc11900ce)))) (q (q (q (w 0x265a4ecc35306be 0x22e40cc8195086e 0x104c2a448b98742 0x168c2a449978a96) (w 0xbe430d853893b7 0x277e14f80b893bb 0x26024f0c07f043d 0x278e1c8838d0572)) (q (w 0xf4a472c49b11c9 0x173c34349e588aa 0x1a74250864293cf 0x27ae34e88e493d3) (w 0x25b24f6c4f50915 0x122a469c2e111a6 0x4e424849ef89e2 0x184c33249f18c6e))) (q (q (w 0x26024fac53713e7 0x15324fbc35d1136 0x14942ae49f9874a 0xb8c0ed82fe93f7) (w 0x10d42f449fd849e 0x17642ed88e293ff 0x280e294856a9403 0x1572502c1e70ac1)) (q (w 0x173c2ad4a078b9e 0xe4c1bb89d89413 0x27644a94a0b8722 0x282c16282bb04ba) (w 0x282e2e785f892a7 0x2302506c6130ab5 0x283e1c68393058a 0x147a508c4f70a3d))))) (q (q (q (q (w 0x146a509c45909ea 0x285e2788a15899e 0x15ca50cc5a50ccd 0xdac4534a1b876a) (w 0x287e2d2853e943b 0x288624885650649 0x288e0ef81190649 0x28960ae803302b5)) (q (w 0x1912513c4c30905 0x191a514c62d0aee 0x11541ea4a2b8af6 0x230414a8390945b) (w 0x2302517c3591302 0x28c61c683930586 0xae4519c0af0549 0xd644c08a2f1182))) (q (q (w 0xb1412e4a2f9462 0xe341c9837306ee 0x28de1028320946b 0xd1251cc4df0cf5) (w 0x12542474a3b82ce 0xcc01a8306947b 0x29060b38180947f 0x15ba521c5bb0cf1)) (q (w 0x43c23f4a4580b2 0x29262e788c8948f 0xf52525c0370a95 0x18a41814a4d874a) (w 0x29462068520949f 0x15ba359c6b30019 0x294e29485750c66 0xf5252ac2730a99)))) (q (q (q (w 0xdac1c64a5780fa 0x296e09587d094b3 0x66252ec2090649 0x2ac0684a5f815e) (w 0x298e0ea830294c3 0xb84193829d0649 0x1b3e22a86ce94cb 0xc7a533c635146d)) (q (w 0x662534c1df06d6 0x29ae1bf831f053e 0x157a14ac295063d 0x192433e4a6d8a4a) (w 0xabc3da4a6f8b46 0x1a744744a718ef2 0x1e64157889e94e7 0x15c02d80c894eb))) (q (q (w 0x29e6460839094ef 0x15a253dc4d908f9 0xa541c84a7d8a52 0xdc23f429586ee) (w 0x434540c15f14ff 0x2a161bc831e9507 0xe601c827703b5 0x277a13bc03b1155)) (q (w 0x6ac01c48ab80b6 0xbb60d782ec8073 0x17aa32dc5a10cb5 0x16742f345eb8b3a) (w 0xf161d083c48bcf 0xeca295c3a30a55 0x6b410543b3873e 0x83e0d6820e8417))))))) (q (q (q (q (q (q (w 0x17a2106c1ad0419 0x166c2e445e98b3a 0x172e2cd85ca8b93 0x75a0edc1ab03b5) (w 0x6ac0ee41d78356 0x7660d581d883bb 0x260a4abc62f12ad 0x18bc4d943418682)) (q (w 0x26ce24c8a469307 0x22b24efc59d13fd 0x164c2dc48ad820e 0x16de2c985b68b73) (w 0x7c22dac5930b69 0x6940fa41f1834a 0x7ce0d281f283eb 0x11ca16fc1a705bd))) (q (q (w 0xe5c1d544738736 0xeee1cc83ba8757 0x17720e1c1a30385 0x165c29345dd8b2a) (w 0x7160d181c48a4f 0x23ba0e3c1a3038d 0x18d44a448ef8276 0x24b62cd892c9293)) (q (w 0x22d24fec25913f9 0x165450048b587e6 0x23f61cf88fc93ff 0x32457c1a3115d) (w 0x1a9c00646af8d5e 0x36356800c8d4f 0x922356c6f30491 0x1be412446f38dea)))) (q (q (q (w 0xb7e38582de8493 0xf8a37ac73107c5 0x1cdc1f146f98e66 0x1cc639c83e28e17) (w 0x11ca1f1c73b07c5 0x1d0423947338e7e 0x1ce63a184728e6f 0x149a239c73d08e5)) (q (w 0x1d6c293473b8eae 0x1cfe3aa85268e7b 0x149a3a0c7590a4d 0x1dd436345278ea6) (w 0x1c9e3ba87268d8f 0x1ab23a1c7750ec9 0x1dd437a46ad8eea 0x11ce3ba84728deb))) (q (q (w 0x1afa293c7750a4d 0x1ddc37146bf8eee 0x1d1e3bb87468dc7 0x1a9a3a9c7770ebd) (w 0x1ddc37946a78eee 0x1be63bb86f88de7 0x1b0239fc7770e7d 0x1dcc37246c18ee6)) (q (w 0x1bb63b986ec8dcb 0x1caa390c7730e41 0x1dcc16f472b8ee6 0x1cce3b9873285bf) (w 0x1daa39dc7730e75 0x1db435c47558eda 0x1c163b687048d73 0x922006c76d0019))))) (q (q (q (q (w 0x1db438542498eda 0x1b163a786c48e17 0x1c8a36ec74f0db9 0x1d3c39647238e9e) (w 0x1d363a7874c8e5b 0x1cc2357c74f0d5d 0x1c7438d47318e9e 0x1ba638e86e88e37)) (q (w 0x1c4a378c71d0de1 0x1c7436f47138e3a 0x1c2638e87088dbf 0x8238ec85f0041) (w 0xe7c01043ed87da 0x1d3e3f38020873f 0x823abc85d0041 0xe840104395872a))) (q (q (w 0xe8e1d180208743 0x821f3c3e70041 0x204401043f387e6 0x1d6e42980208eb3) (w 0x823afc86b0041 0x20ec010476590c6 0x1db642b80208ed7 0x823b9c7a90041)) (q (w 0x209c0104775909e 0x863c480208eef 0xfda00fc01f07ed 0x541fb47898fd6) (w 0x6e00d83f6802b 0x1c721fbc7ff0f11 0x6c4295471d8ffe 0xd060d783408a57)))) (q (q (q (w 0x1d5a3a7c1a10e9d 0x1fa41ca47578ffa 0xe8e0d883a2872b 0x1d0239ec1a90e79) (w 0x6a429347418352 0x1cfe0d4873e8a4f 0x1d6239dc1a90e75 0x1fcc3ad47598fb6)) (q (w 0x1d7e404875e8eb7 0x1daa3b2c8030ec9 0x1fdc3b6476b8fc6 0x1dce3cf87728edb) (w 0x1dda3bac7ef0ee9 0x1dfc01047778fbe 0x1dfe4a4831e8043 0x27723c4c3e91169))) (q (q (w 0x168c2a647a98376 0x6ec47982f48fcf 0xb6416b89288fd7 0x204617d82f70372) (w 0x5400d801f10cd 0x18d42b74827912e 0xb5417b483b83fe 0x73c1728302909f)) (q (w 0x3f4086875890a7 0x99420188e290af 0x217629c853b0b26 0x217e41985cf1059) (w 0x17f2431c1cd0605 0x7fc2b5486b88aa 0xabc03c8220916b 0x27760dd82f49293)))))) (q (q (q (q (q (w 0x1202500c3770721 0x185c4ee4a87874a 0x17343444a899432 0xb8c01e82fe9517) (w 0xe40c349fd93fa 0x27cc29c4a8d860e 0x2a3e22883d493e7 0x6cc29d4a9180fe)) (q (w 0x19ec13988f49527 0x125c32142738cfe 0x24a254ac62f11eb 0xc0254bc1e303d2) (w 0x9724fec2e313fa 0x1aa254cc2c30572 0x10fc0674a9b8236 0x186c16d885c953b))) (q (q (w 0x173c0f3855c953f 0x13ac4844aa18a4a 0x111422783e29213 0x11143288686888b) (w 0x19f2551c5070be6 0xc142e48aa58c4e 0x61c01c809d013e 0x2aa62d385f6954f)) (q (w 0x13b427586850e62 0x1bf437d8aa30a16 0x17cc3464aa386da 0x194c37e4aab8a0e) (w 0x79c4fd4aad8d12 0x28ee1718a3a955f 0xc3c10f4ab18cae 0x46c4934ab382a6)))) (q (q (q (w 0x130c324867a924f 0x17e255ac50b0d16 0x86a55bc5930b2a 0x24e255cc1a50346) (w 0x3b249cc65509f6 0x5941728abb826e 0x2a643cb4abd81fe 0x2aca55fc805112e)) (q (w 0x343664ac180fe 0x1d842dc4ac38242 0xb7418945b98e62 0xde41914ac58236) (w 0x2b1e31b82e1027e 0x288e10d8a23029d 0x9da564c5330c39 0x61c2408aa704fa))) (q (q (w 0x189c27281150cfa 0x2b362f682111597 0x4540c380390609 0x844566803989ca) (w 0x139408a8aa6959b 0x2b2c01c4aa78ef6 0x2b2e00686c28073 0x2b1401580f7023a)) (q (w 0x2acc0aa81530442 0x3bc5114ab380fe 0x288e4b683010366 0x2b3e37a87450995) (w 0xb845114ad18952 0x1041d94a238c6e 0x12043138413060a 0x139408a867b0cfe))))) (q (q (q (q (w 0x2b560f3855e95a7 0x2b5e08181170729 0x6cc56cc07f0441 0x13f427d882695b7) (w 0x2b7e2928a0895bb 0x884570c5350bf9 0x2b8e03f845107aa 0x2aaa566c3671599)) (q (w 0x1a1a555c5091546 0x2b962fb8a6f94de 0x2a7a573c6170621 0x46418b83130426) (w 0x2a7e27484ed0926 0x68c18a814b0439 0x17da574c1a5034e 0x2740644aeb8baa))) (q (q (w 0x20fa577c0ab15db 0x16542fb4af1958e 0x14e43f84af38b26 0x2a6a57ac1a30352) (w 0x2bde18a8a9b823a 0xc2c16e80f702a1 0x1b0410e81bd15ee 0x24be077892e95ef)) (q (w 0xf540aa8511074a 0x18aa57cc07f08a2 0x169429b4afb85ca 0xe74428886915fb) (w 0x199c44c4aff872e 0x2862580c5930b32 0x1c341a64b038c96 0x2c1e19986ad160b)))) (q (q (q (w 0x1f2a584c6f51609 0x2ab41f14b0b95e2 0x17c427684eb1546 0xab41548aff0b4e) (w 0x212c4038899110a 0x2a8e28587d7158e 0x223c31989ab153d 0x17dc55084eb0d0a)) (q (w 0xaa457f850b1546 0x2b1c4258807110a 0x22645554a9f8fae 0x27c1d94aa1900e) (w 0x130c0c384810132 0x2b1c4258aa1153e 0x2bfc3eb835b022a 0x29d444282ad0552))) (q (q (w 0x2c1a53acaf90bda 0x2a7e33686650b32 0xe9429f821907a9 0x2a862d281150902) (w 0xeca551c36b071d 0x61c24084150076 0x2a82556c1151557 0x2bd454f84c30a12)) (q (w 0xbbc15482ad0b4a 0x16643324aa194ea 0x2a865508af8960f 0x1cc437d832d0d11) (w 0x109448d866109d6 0x17d42f8850b12ee 0xaa41778a9f0b56 0x2a7e3f8887d055a)))))))) (q (q (q (q (q (q (q (w 0xd6c54f84c31559 0x2b3457f8a751542 0x2a7e571888494eb 0x1cdc550c2db0c39) (w 0x1cc456287410df6 0x175c27586850e16 0x10a448d86610b9e 0x17ec28585ab0b5a)) (q (w 0x1f2c5788ab70bfa 0x2be627e848c8cc3 0x2ab422884c30cc1 0x193c334466186b6) (w 0x2a7c5718660961b 0x2b3457f8a751572 0x29d64c888828cc3 0x2a7e09b813d10cd))) (q (q (w 0x1a22548c3a51521 0x1f82566c285050e 0x2b8e3dd8ae9158e 0x2c3e14282870d19) (w 0x552545c6491515 0x13c10e4b1181de 0x1c02589c06d02a6 0x1d4e15985b70ea6)) (q (w 0x16da58ac26507fe 0x16de2c986f50eba 0x2a9c58bc69515a5 0x23041c74aa786ba) (w 0x2c5c01c4b198b86 0xed41e94b1b86ba 0x2c7e1088b1a963b 0x2b32590c2650b6d)))) (q (q (q (w 0x2b9e142828315ce 0x87429280530775 0xacc11e826110ba 0x1be4380872915ce) (w 0xe9c591c42509d6 0x2c9628383d507a6 0x1494593c5dd0d0d 0x8f4130885d0c26)) (q (w 0x1be438087670566 0xacc35686fe9653 0x1a9c016853e9657 0x54425a876701b2) (w 0x79418786190bba 0x98410e853903ce 0x2424343836d1656 0x110458a8b290ca2))) (q (q (w 0x2b9c592850b0892 0x1f5c03f8ac71096 0x2c7c44c880710d2 0x183a25ac6610336) (w 0x23042e186791516 0x211c34a838f06d6 0xc42545c8450fc6 0xc0258fc2db06da)) (q (w 0x85c18a4b2585c2 0xb40aa4b2d82a6 0xd7454587c2965f 0x2c944e08b109517) (w 0x1bfc15949c1958e 0xe5c1d482610d46 0x2592588c5370a72 0xf8c59186b30752))))) (q (q (q (q (w 0x4745888597073a 0x1fc0aa815301ae 0x2b9c58a84eb0842 0x2c5457a8b118892) (w 0x10fc1538a8b15ce 0x114c108835d1382 0xe641cb89649383 0x14344e085109517)) (q (w 0x165c36883e29383 0x2c8e58985390242 0x1bda598c5970a71 0x270216fc33505be) (w 0x2c424e0c4b50cc2 0x201c563884b08a6 0x17743444b118fae 0x50409c875e9667))) (q (q (w 0x14344e08b10966b 0x12d633084b50a22 0xacc4e0c70907c5 0x2b3413185930b62) (w 0x246c27584ed0cca 0xa0c18b4b118c96 0xcbc30e4b37850a 0x1f9442c839d1656)) (q (w 0x2c4456682630736 0x2c1a42cc64b1236 0x66c42c4b078b26 0x6940d1821c9623) (w 0x198422988589673 0x98c33648598a22 0xfec4fa466d8b66 0x1c8c38349f58b62)))) (q (q (q (w 0x2b2e56580f69677 0x12d43308b1110b1 0xcb45718b2a90b3 0x2b8e48d88a7161e) (w 0x19b442c850d0336 0x12d633084b5160e 0x14e2336c0510abd 0x27dc18348598a4a)) (q (w 0x10a42ad49f7922e 0x1d45974b11884a 0x19b6027866c965f 0x14e2553caa70fad) (w 0x2cdc10c861b162a 0x2bd259bc153165a 0x14da11fc23f162a 0x7d43524b3d8a4a))) (q (q (w 0x22641ae896c967f 0x46407789f69683 0x211a4fbc15302aa 0x3da5a1c84b0d2a) (w 0x35c15987010d7e 0x27dc0a981550502 0x6cc1308219037a 0x10142db46bf85de)) (q (w 0x16de42e8539047a 0x217620084050a7d 0x8f45a2c3710d11 0x1dbc56682b30bba) (w 0x1cc430987170e12 0x14e42cb870b07c6 0x1afc42e8b2110b2 0x1afe27684a90a0a)))))) (q (q (q (q (q (w 0x1c5e434869510c1 0x13406084070d69 0x6cc0de8b411586 0x2c8459146b581ae) (w 0x2ce406b86b510ba 0x1e4155815302aa 0x140c25484ed0d7e 0x36c23946b58a0a)) (q (w 0xf7426546bf8956 0x187429285dd07ae 0xf5e3a181510d7e 0xcd41eb8119064d) (w 0x1d1c345868706d6 0x2cac38086ff0ca6 0x98410c8b410566 0x2c3c31b81b30346))) (q (q (w 0x1d1e132875287af 0x1aac17086370641 0x14e4309868b06d6 0x66c1eb885d0e8e) (w 0x17721ebcb0f0cc2 0xb7c211861d0a4a 0x1d0c35f868b0d0e 0x55437f865301ae)) (q (w 0x2d041598b2b02a6 0xbbc0d982610432 0x1bc459f42df961e 0x1a1c21185dd0ee2) (w 0x2c4c42c85390c26 0x2c3c58a823f05be 0x29944fb42df8a1e 0x1e40a981190c6e)))) (q (q (q (w 0x1a2c30985b68d57 0x77c194836b1212 0x46435581b3043a 0x1e422381531672) (w 0x2c3c1eb850f05be 0x2d0c31b82e10d6a 0x16de3308717096a 0x1aae08e811b0d4d)) (q (w 0x6f415981530e02 0x1d4e0d182610432 0x165c59789271659 0x2bd429c853f0c36) (w 0x249e589885d1642 0x2a40608407012d 0x1a9c35186bb0d6e 0x1d4c0a9811d0236))) (q (q (w 0x68c1308219037a 0x140c25484ed124e 0x2bdc18b40a98a0a 0xacc38182130432) (w 0xacc38086ab04c2 0xf4a203c261037a 0x17743b7872d0776 0x1aac21383d28d57)) (q (w 0x1aae18a821703ca 0x1aac0a5830f0439 0x186c309868b0d0e 0x21743a388590a72) (w 0x66c2848ae9080e 0x108c2ee440795ce 0x2cbc35486870ed2 0x14fc589811b0c26))))) (q (q (q (q (w 0x1d4c59b88590a72 0x8fe5738b15047e 0x2a4203850f08a6 0xbbc38b85b715ce) (w 0x2ad22dbc4b50cc2 0xf5c425835d14b2 0x16dc33082ef080e 0xf5e25a85050a12)) (q (w 0xe741ec87470a6d 0x141458783d7072e 0xf5e25a86610336 0x1f0c1ae8b190cfd) (w 0x212c42287e3108e 0xf6626182a70d6a 0x2a61ec8ae70151 0x19ec3248aa30d15))) (q (q (w 0x8fc16f884b06ba 0x114c28784c3054e 0x12d433080a90a1e 0x2412054c3d70b6e) (w 0xe74434853706ba 0x130c2db80a9072e 0x165434340a9896a 0x1fc59c423f8b32)) (q (w 0xf5e329868a85bf 0x14da1ecc35b060d 0x14943364407880a 0x1afc06f81508b6f) (w 0x199c298861d08e6 0x1bfc5958335065a 0x141415988a7047e 0x192c56684c50336)))) (q (q (q (w 0x111c59346ab84c2 0x25c15980c10a06 0x1b0c3a186b90e0a 0x3dc02685b70d7a) (w 0x54c0aa80d71596 0x98410c81bd0d56 0x1363258acd098e 0x1a1c594842712b5)) (q (w 0x66c2848505047e 0x192c56684c5098e 0x1bbc3588120812f 0x2cbc29d852503ea) (w 0x54c0aa80d71596 0x2c4c3258acd043a 0x143c21186868183 0x164c598421989da))) (q (q (w 0x16cc1318666888f 0x79c1878b328d57 0x1e410e81530182 0x1be437f87670566) (w 0x111c04b82190dea 0x131426382ef009a 0x13632586ab159a 0x14ec04bc115150d)) (q (w 0x1872060c1a30352 0x2b2a298c65f0a62 0x1041cf465f81ae 0x1ade22983d48d6b) (w 0x1aae2d989370d55 0x2a454580c10099 0x13633084b50986 0xeec10e81e70241))))))) (q (q (q (q (q (q (w 0x197c366872b0056 0x1c2c39a805101ae 0x1424220815302aa 0xe9403f83d507a2) (w 0x131c26281150902 0x21443f8887d05de 0x2c5a054c4c3009a 0x1b44c940c186ba)) (q (w 0x2a40608884896b 0x2a6330804d1102 0x124a060c02b0439 0x1d6c43d83c30c66) (w 0xac10e8abd03ce 0x1acc011807502aa 0x46425a88510fe2 0xf8a35cc7cb0236))) (q (q (w 0x21f435c84eb0892 0x1ae621084e910a2 0x53c16e80751595 0x144435c8b2d02a6) (w 0x1fc417784b50a1a 0x1d6a25acb0b10a2 0x1ae600a801f0036 0x1c241ea840307c5)) (q (w 0xacc28384ed09d6 0x246c332826315c6 0x2b9c03f88850c96 0x66c3e58af11636) (w 0x214443e8211096a 0x13602686610152 0x2a60de80750441 0x54c0aa804f0cbd)))) (q (q (q (w 0x8820decab9043e 0x13a445344b58366 0x2a2c03f81bc8d77 0x2a602682ef0152) (w 0x55407784b507b1 0x143a0dec04d00fe 0x1afe27684b58882 0x45424046cd8e6a)) (q (w 0x1fc04b83d48e0b 0x25e0de84c30a12 0xca20dec1ab0d69 0x13a424646b5827e) (w 0x259a3a1c119076a 0xa442ac85dd065a 0x141c22086870d16 0x199429a83d107aa))) (q (q (w 0x2ae4583891b0c96 0x1fc11081b7043e 0x1d4e1ad8aac8e8f 0x24164258b4315a5) (w 0x33a493c6530d11 0x11740c9893782ee 0x4f4055801b09fa 0x2c422e80ce92cf)) (q (w 0x177c1de843c93ef 0x2ad627e80b108ba 0x223c4b3875f002a 0x138c2728abd1136) (w 0x1e62569c2cf09a6 0xe444f4ae389ca 0x66c5698ae28073 0x25b448281e70072))))) (q (q (q (q (w 0x87c3a381b3154e 0x66c1ad807f0442 0x84404b87530152 0x20fa01cc04d0cc2) (w 0xbbc1ad8a231566 0x16d204bc8510fe2 0x1772054c7310ec2 0x543ad47478ee2)) (q (w 0x21fc26984e312ce 0x79c43d8753156a 0x2bc4167807f043e 0x66c3e5878d157a) (w 0x13401c8881012e 0x45454640398cc2 0x25e08a8b24809b 0x2b3a330c3770715))) (q (q (w 0x195c33e49058802 0x2a7c56e848c92cf 0x2a36292853a9447 0xe3a04bc35b012d) (w 0xfe44134aa78576 0x2b4e167838e9567 0xeca571c099019d 0x2ba623e847f0822)) (q (w 0x2bc64b688d303b5 0x1cc257bc0150765 0x1cd2585c4ed09d6 0xf42589c4ed09d6) (w 0x125c23e4b15876a 0x2c662d285fc962f 0x260258dc42b08cd 0x28c451789e30546)))) (q (q (q (w 0xb1415d825c93c7 0x2c86229850e945f 0x2c8e0d781ab05fd 0xeea592c69b1529) (w 0xed42494b278e52 0x240a596c1191653 0xf0c248490388a2 0x287650e8388965f)) (q (w 0x2c8a598c2cf0725 0x6c3b24b2386b6 0xfda599c893003e 0xe8c1d081af129e) (w 0x14ae2cf852a929f 0x33a59bc09f030d 0x28da59fc2bd015e 0x2ac0644a3786fe))) (q (q (w 0x2d0e21785e89683 0x143a35bc07b0d6d 0x11041e68b47884a 0xe9c2d885369693) (w 0x2d361da848a9697 0xf3a5a7c4130765 0x2c4428743cf876a 0x2d460f783149623)) (q (w 0x1bec37b86af1536 0x108c20f855a96a7 0xf32588cb1116ab 0xe5c1e64b57876a) (w 0x9ac0e14b598732 0x18bc24f86428387 0x2d7634d864696b7 0x32a5afc19b1641)))))) (q (q (q (q (q (w 0x16942fc417b82f6 0x2d8e2dd867696c3 0xd541ab8a2f1401 0x18d452e4a01946a) (w 0x297602c83c4946b 0x14da522c0571489 0x1a545004b658b46 0x2d9e05781909403)) (q (w 0x12425b4c6910c85 0x13a42854b6b8266 0x2dbe21983c496db 0x18bc5b8c491091e) (w 0x2dd61db855a96e7 0x150c0ed45d18ba2 0x1540af41db8082 0x171c33e4b7782b6))) (q (q (w 0x16fc0e9854896f3 0x18b42bd864096f7 0x15a44da856a96fb 0x2e06294854896ff) (w 0x25725c1c05f0419 0x2a525c2c3531532 0x2a641c94b878d22 0x2e165c28a309713)) (q (w 0x28b25c5ca990711 0x136433f4b8d80f6 0x279603d89e4971f 0x1242531c11114c5) (w 0x69c1884b918282 0x192c4344b93834a 0x1f125cac51b0d2e 0x192c30e4b9782d2)))) (q (q (q (w 0x2e6e09687c49733 0x11f25cec69d0a35 0x1e1a01fc47b007e 0x19c03d82350592) (w 0xc0417281bc973f 0xd8c33d4ba1860e 0x2e965d084809747 0x2e9e1cb839907a1)) (q (w 0x2ea61ce839b1731 0x2e5430e4bab85aa 0x21a25cac39d0736 0xe644bf4bad9752) (w 0x1c5c5d14baf872e 0x44c1ca4ba390d2 0xe5c29b4bb181ca 0x73c1834bb3873a))) (q (q (w 0x2ede21f8518976b 0x1f125dcc06707a1 0xe645dc4bbb89ee 0x88c2b54bb9872e) (w 0x2efe29d8850977b 0x28925e0c1650f89 0x2f041ca84991736 0x2f0e31984909783)) (q (w 0x2f161ce83971281 0x24625e3c3630cfd 0xe6456a49198596 0x2a2c4074bc9873a) (w 0x2f361ae83069797 0x2f3e1ce83970a75 0x2f2a5e8c8510366 0xd745e68bd1176a))))) (q (q (q (q (w 0x196a5e0cbc10f4e 0x14a4319862b0686 0x20e45cb8bc910aa 0x73c1ca80eb101e) (w 0x6cc5df8bc103aa 0x2b5c1ec839d072e 0x2ebc3248ba281d7 0x11f424a884d0c3a)) (q (w 0xe6c32e84e51762 0xb545d682d5073a 0x3ae41c80eb104a 0xe6c41282d51731) (w 0x4644664b97873a 0xe6c324861c919b 0xc40ac4b99873a 0x1242018c105030e))) (q (q (w 0x123a5d6c48f0866 0x11fa5d8c62f092e 0x18725dfc47d0822 0x1842474bc185aa) (w 0x1640ae4bc98916 0x18bc5b44bcb891a 0x18bc24b8bc8979b 0x19c166823097a3)) (q (w 0x2f5621c85e897a7 0x21825ebc13d0925 0x16ec2a44bd9975e 0x2f7602f849097b7) (w 0x28261ce83991411 0x2f7e2dd85c10765 0x25825f0c07b02a5 0x157c42a49618336)))) (q (q (q (w 0x1e1c0418a6097c7 0x1f145ac843f08a6 0x2ebc40788610596 0x1e9c0758a619516) (w 0x2f9e1df849297cb 0x12645f4c10911f1 0x19745d7871697d7 0xe741cd8bc097db)) (q (w 0x1264087815a9783 0x2fc6460838897df 0x192c5e08bef1049 0x2f940988bed10d2) (w 0x2d625f2c83901d6 0x1f144f1878708a6 0x2e8a3c3c85b0fd2 0x192c4348baf09ca))) (q (q (w 0x20924f1cbc10c92 0x20e45f289e30f0e 0x278e05a81988f0f 0x19fa5d1c61f1791) (w 0x135c5db4a5194a2 0x12341df801b16b2 0x4f427b885b092a 0x2f965dc88ec96b3)) (q (w 0x136c23e4bed8262 0x2fce2e788ce97df 0x21343e2816916b1 0x2ed2075c0eb0f0e) (w 0xb94076478786b6 0x172a5acc12701f6 0x14a42a54bb584fa 0x2fde24a8bee97eb))))))))) (q (q (q (q (q (q (q (q (w 0x2eec5ca4bf9822a 0x20e424a84db05aa 0x11ea5cacbf9104a 0x27c0c14bbb8812) (w 0x2ff613d85ca97f7 0x19125ffc4cf0981 0x1a6c3204c018afe 0x300e04f80d28c83)) (q (w 0x1a6c4ab4c0588c6 0x30260d98236980f 0x238433f8b6510a1 0xd8c1ce839709ca) (w 0x302e2f688690e2e 0x29865ca8a611099 0xe545458863101d 0xb4c5308ad71576))) (q (q (w 0x2f0430e87c5104a 0xe741cd8c0b0c96 0x21345ec883901d6 0x13a4287439b972a) (w 0x21a45d5883894c3 0x2fb41ca4bab89ca 0x3ac5ac84990762 0x3ae1cd87a71366)) (q (w 0xe6c3d38b9b02b1 0x2e6e01b83b296b3 0x26cc5df80eb16b2 0x12641cd87a7021e) (w 0x1e9c5d5882501d7 0xf142454b598736 0x2fb6105856a9757 0x3ae1cd80eb0f4d)))) (q (q (q (w 0xe6e4348839172e 0x2f1a5cbc5a31765 0x19745ac85ed0e2e 0x21345ec8b970736) (w 0x126423e4b97972a 0x2e5e5cb88509767 0xb545cc87170ced 0x2d6441c80eb104a)) (q (w 0x2e5c43085bb0cba 0x2e544268baf0736 0xe6e1b5832881d7 0x1f1233bc10908fd) (w 0x18dc19447178256 0x2d662bd8b5c9073 0xf125aec4b709fd 0x28244304b9580c6))) (q (q (w 0x2e5e34e86429413 0xc925ccc4d908f5 0x1645b54bd983fe 0xfa427f4b6b8c6e) (w 0x303631b848e9817 0x3ac38b849917c9 0x77c0ff8be28e2f 0x2f8e075839d0732)) (q (w 0x1e9a5f2c16d0689 0x2e9a545c7171516 0x2ebc4308583173e 0x203c5f18495109a) (w 0x2e7e38b87a71516 0x80c5d3c141063d 0xc0c4c08ad706ee 0xb845e781b312da))))) (q (q (q (q (w 0x2144075885b0fd2 0xb2c5dc822c92db 0x2ebc24a884c95af 0x2f3c0d98ad69773) (w 0x203c5dc886117c6 0x21444b68825178a 0x18cc2474851973e 0x2b5e14d85e892db)) (q (w 0x2e7e0e782e305fd 0x8d246dc2b511b5 0xc825dcc1fb056e 0x18cc2b54bc58c6a) (w 0x101425483e2979f 0xdb41b788e297c7 0x3046250863e981f 0x7c2609c04103ad))) (q (q (w 0x30562ad855f051a 0xd3a41dc5291075 0xa4419682490e1e 0x305e08a83028e1f) (w 0x259e12e835712cd 0x5400d801f0ee5 0x545994c198f66 0x2cce27184d31126)) (q (w 0x19a260dc0fd08fd 0x10ec2494c1d8696 0x142a21dc0b7077a 0x15e441d4c1f878e) (w 0x3086172874e9077 0x56c51280f90e9d 0x4ac18a87e081f3 0x6940ad81190f76)))) (q (q (q (w 0xc82611c4a5034e 0x2bd2612c7f503fe 0xdfc3dd4c278b46 0x1d3c09d87ba9853) (w 0x446088874e9857 0x30b63fd81a11301 0x14e2617c3790f75 0x12945234c318b4a)) (q (w 0x1fc42d28af49867 0x30de17088ac986b 0x200461cca070fe9 0x14ec1d28a469877) (w 0x246a523c1a90346 0x160c61d4c3d8986 0x69416f87d90af2 0x45c4314c3b8352))) (q (q (w 0x299419e830090c7 0x18dc17081390206 0x239e0a088e6867b 0x18ac431833d0e9e) (w 0x20042be852b0c6e 0xb7c57a85a50fb2 0x30dc3ce8c3b0fe2 0x201a19ec2e10342)) (q (w 0x1eea19ec33d11fe 0x3fc088452b8256 0x3fe170832503fa 0x30ac0e680330465) (w 0x38c19e831b0467 0x218e2d289f28637 0xc6c190805f0221 0x3fe17080ff01c6)))))) (q (q (q (q (q (w 0xcf4071831d0465 0x66c287411181fe 0xb8461682fe8467 0xc7c14b822e8637) (w 0x44419e831b03ee 0x7dc614831e8637 0x7f4072874e863b 0x1eec1be831f068a)) (q (w 0xbf40e4831d04ba 0x187c088831b007a 0xb843fd81a101fe 0x4d409d874e81ff) (w 0x30b40fb837f063e 0xb841808303039a 0x280a07fc7bb01fe 0x30bc1934111840a))) (q (q (w 0x1e7217ec52b0c6e 0x1f6417e831b85be 0x1e40aa40ff81fe 0xc765b5815c85fb) (w 0xcf60d381a50629 0x7c3a743458fc2 0x23fe00a852b8036 0xe3a501ca591725)) (q (w 0xdac5c94a59854e 0x30a61b58a5894cb 0x1cda615c4030799 0x2ac446d470b8e16) (w 0xd743fd81a10712 0x30b615383889563 0x2ac43ec8c2f9572 0xd745c9836b0f76)))) (q (q (q (w 0x23fa558c0ff0fc2 0x30de3fd84fb09fa 0x30c261dc4e913cd 0x2ac440381a30352) (w 0x6a40d28a069863 0x30c661887f0940f 0x2ce261fc08b02bd 0x69c0d2831513ae)) (q (w 0x275e08380ff0fc2 0x126452387870fe1 0x1e1e4eb87d9021e 0x972523c4990915) (w 0x8bc0fd8981173e 0x1fec0d082cb0b7e 0x15e429481cf0a92 0xdc5c5808c9883))) (q (q (w 0x24b41278359148a 0x152c2098c410b96 0x14a42bc81cf0a92 0xdac31987fb0342) (w 0x2ac416f87d91726 0x1e1c3ce80ff0fc2 0xbfc51f8c2086b3 0x8dc10081fb1302)) (q (w 0x24b63fd81a1045e 0xa9402c80af0119 0x7ec2f08bb90ae2 0x24b40e683891302) (w 0x169440082cb0afa 0x1f641ac87f115ea 0x1eec5c982df06d6 0x2ac440387fb0342))))) (q (q (q (q (w 0x1f843c3879d0c66 0x464249408d81fe 0xd461a88b9e86b3 0x2343c3ca070fe9) (w 0xcc487874e925b 0x293c525874e921f 0x8bc11b805710a6 0x236c49688010b06)) (q (w 0x73c3fd81a106a2 0x38c48787ba90a7 0xa7c42980330e9e 0x8bc02b820f053a) (w 0x24b44008583046e 0x6840e7835111b6 0x83e04680ff0ff6 0x324068840f186d))) (q (q (w 0x1e43be80af0332 0x2ae459c82a700ce 0x30bc08c89810f76 0x1f843fd81a1067a) (w 0xa7e10787d901fe 0x83e10789d70fb1 0x83c3ce8a65053d 0x1c2a107c0ff0fc2)) (q (w 0x246c30e829f8956 0xb2c1c483470c96 0x157c1b587d9084e 0x16c45c982df0aba) (w 0x2c0d381a510b2 0x1fe43f281a90346 0x1fd43f88ab1100e 0x1f846188801011a)))) (q (q (q (w 0x1e72046c20f01fe 0x14ec1d2808d1366 0x83c3f881a90346 0x2bd42d28800811b) (w 0x134c47f40ff8fe2 0x3fa107c7fb09c6 0x11fa1a8c57d0af2 0x68c3f8853b074a)) (q (w 0x15ec320440f8352 0x18c432246418c5a 0x106c13e85c88efb 0x68c0d382f88b93) (w 0x3bc429c08d0fba 0xbd41a38a38921f 0x2343ee81a3034e 0x275e272867a925b))) (q (q (w 0xbd251cc4a516d1 0x10b42904a45868e 0x44631a81109497 0x255a527c0ef11f1) (w 0xc6a532c69b0b0e 0x1a6c53287d916b6 0x15a40fd8bd48637 0x260c2bf8c3894cb)) (q (w 0x6a40d282df0fb2 0x308a18dc31b1002 0xc6e18d879d0212 0x14aa558c7211625) (w 0x1fec26f84f10062 0x46409983448063 0x14ae3fd88fe868b 0x137c27a8a510061))))))) (q (q (q (q (q (q (w 0xd1c496861f091e 0x2343ee81a305ea 0x100414f4031834e 0x142c1e6861d0baa) (w 0x124427483b50d0e 0x69c30f8649091e 0x1fe43f281a90016 0xed44e9429f88a2)) (q (w 0x142c274848d02b2 0x114414f867b0986 0x3bc1a380310fda 0x69c1a282f905ea) (w 0xc604687dd0346 0xa7e1b5834714b1 0x18442f184090a55 0x1040eb82b70c16))) (q (q (w 0xda41ab85490a8e 0x2d8c47086250caa 0x2343fd81a10b76 0x68c0d38a44856f) (w 0x15a247fc08d0fba 0x97429583bd0bca 0x23fc33f85c70b8a 0x195c32a8a070fea)) (q (w 0x1fec0d0861f0c4a 0xade27282b71002 0x139415b88ff0cf5 0x12041d2853c856f) (w 0x6a40d1885301de 0x1fc447f867f0b46 0xc215bc4e5056e 0x1fc2018c8010932)))) (q (q (q (w 0xb7c3ec853b0af2 0x1e742728481074a 0x68c42980ef0062 0x2002018c2b70352) (w 0xc601887f5140e 0x309a15bc49514f5 0xd1c272867f11c2 0xc40d181a705ea)) (q (w 0xc6403808d0fba 0x254a295c36311f5 0x2ae229ec7fb0342 0x14f43f08b93053e) (w 0xbd41a3828f0fb2 0x2343ee81a3034e 0x83c4dc8480851f 0x1e1c41d83b5077a))) (q (q (w 0x214c07782df0fb2 0xc41478801186a 0xa7e20b85ca8063 0xd1c0188a030fc1) (w 0x1f740d181a705ea 0x19c1ea4031811a 0x114423f83a502b2 0xa3c40083450212)) (q (w 0xc6018879d0932 0x214c147c0ef17dd 0x1fb424a80310fda 0x105e34a80318062) (w 0x8bc17480350e9d 0xf0c2438325046a 0x14f6319883b03fe 0xd040b4865b0c55))))) (q (q (q (q (w 0x106461b48e18686 0x23840ca817d0302 0x2e4c3dd836b0232 0x14f429487e1067a) (w 0x2c4a19ec633011a 0x1f9400584eb0e66 0x17344b544198ff2 0x198c20c86870a16)) (q (w 0x1fc457a8b4b0b46 0xbd41a38351067a 0x1fb40d182f901de 0x192c30e84950596) (w 0x1f640d481a7100e 0xcf604687dd05be 0x14ec20c8663183d 0x6a40d18b4b10b2))) (q (q (w 0x53420183d486a3 0x10fc28585110832 0x192c33285a30c1a 0x131c262870a8a7b) (w 0xd443f885830a7a 0x157c2ae84270b9a 0xb2c30e833d0fea 0x2c0d288070c96)) (q (w 0xbd43fc87e50352 0x1fb40d181a705f2 0x1f7416f87d9092a 0xeea005c417011a) (w 0xf54393814d1692 0xd3c1d2870d079a 0x281c32e84e50902 0x2c40084510d42)))) (q (q (q (w 0xbe407784950fda 0x68c00381a705ea 0x1f7418d82450476 0x1e72003c031011a) (w 0x3e2003c0070932 0x4cc003815d16d6 0x1c296840e8017 0x11f41de820e81f3)) (q (w 0x1c07c87f11076 0x1d3c261803e81f3 0x17344f88b910a7a 0x1fd42af855d076a) (w 0x214c077861d01f2 0x69c0d2869f0fda 0x18dc00380310352 0x2e325800b0f3a))) (q (q (w 0x201c0058bef0d41 0xc442980ef000e 0x214c07788f90636 0x1c47c400b800e) (w 0xd442af40f9921e 0x1fd43f8861d05ea 0x1404350857d0b06 0x6a40d181a7034a)) (q (w 0xc6c018808d0fba 0x83e07c88070c96 0x3fe018869f01fd 0x201c07f85790f0d) (w 0x1fb434f880101f2 0x309207cc031041e 0x236c40082e7140e 0x3e400582cb070a)))))) (q (q (q (q (q (w 0xc43fd81a10c6e 0xc5446687ba8017 0x3e600381a7034a 0x3e43508a4f10a5) (w 0x1fd431980070062 0x3e618d8801140e 0x2c3f080310d3e 0x1f840d188dc81ff)) (q (w 0x68604687dd0016 0x143428884490831 0x192c30e847d0986 0x3e40a38695100e) (w 0xc5408c815b0f3a 0xc40d481a7034a 0x1fb400587e1000e 0x2e0d080ef01fe))) (q (q (w 0xb7c3ce834502b1 0x3bc59c8067000e 0x69c00587d905f2 0x1e0d1808d0fba) (w 0x1d02005c7170f4d 0xe7439d4031873a 0x3e61ce873c811b 0x1cfa07fc39d0a4d)) (q (w 0x106c5da41a1873a 0x69634a852a8347 0x28da0d3c62d16fd 0x102c5dd41a98c6a) (w 0x8ee31b8b90841f 0x2f8a122c63711cd 0x13443c442df8b26 0x5e00b8b728637)))) (q (q (q (w 0x10ea19ec5930b71 0x18d451043458c66 0x103e13086aa86a3 0x24e049800f0129) (w 0x25623783e508d9 0x105e2b686210ae1 0x124220cc3fd13e9 0x6ec46e441b81c6)) (q (w 0x11b629289408877 0x1c1a4834b1655 0x149e03f892488df 0x14ae33f85c9030d) (w 0xcb406b866d1251 0x86c17c82f5050a 0x79c16a893f062a 0x98c17a453d800e))) (q (q (w 0x79c16a853d0436 0xc2407582d51196 0x79c10e8aaf0b2a 0x70417c453d8a4a) (w 0x7a4036821c8adb 0x170c163861080db 0x16e60f383148ae3 0x2d4a355c4130cfd)) (q (w 0xc5418981ed065a 0x175c37d4717800e 0xb6416b86870d5e 0x16a429a82f90c2e) (w 0xcbc188473b800e 0x24f42ae473d865a 0x1d0614382850e7f 0x150e02085430765))))) (q (q (q (q (w 0x14da35cc87f0d71 0x186630c83a70b4e 0x56a0e3c261038d 0x1e5207dc12701f6) (w 0x21aa3a7c45108a6 0xa7c2a347878b4a 0x7c010429f88ea 0x1e263c9801b002a)) (q (w 0x142a3ceca4b0a35 0x17ea3d3c4ab0962 0x2e623ddc283051a 0x99419e47d9892a) (w 0x1cda3eec5f70bf6 0x18c24647e18962 0x16424647e580be 0x4dc4b647ed80aa))) (q (q (w 0x103c47147f189ee 0x114426284c70bfa 0x1a223fac0070b4a 0x116c00a47f9916e) (w 0x1c4ff47fb88c2 0x201e00388109003 0x1a8a408c007152d 0x1c00646a3800e)) (q (w 0x1a9e00386a6801b 0x1aa2359c0070d65 0x1c35746a9800e 0x1bee00386fa8d5f) (w 0x1bda37ec0070df9 0x1c35646f7800e 0x1bce00386f28d5b 0x2b0a124c0070491)))) (q (q (q (w 0x1c471483b800e 0x22de0038b2a90a7 0x197a465c0071595 0x1c54d465f800e) (w 0x23860038b52919b 0x303a387c0070e1d 0x4043ac4007800e 0x125c24c87b691c7)) (q (w 0x1914316884091cf 0x12943da477d8efa 0x1abc37781f291f7 0x243e35786fa91ff) (w 0x14a40ff85790ad5 0x24a62298798924b 0x24b60e286af0dcd 0x7c637b86ed03e1))) (q (q (w 0x1dd249ec4510bf5 0x21cc00f80150036 0x25ae35983e292a7 0x26e618a861b0ab9) (w 0x274e0f6836f127d 0xbe2355c4110d55 0x127429049f58376 0x25c60d6897093ff)) (q (w 0x1322501c1331819 0x12bc264c6f50e8a 0xbdc015892c895f 0x26c064474585ea) (w 0x17da04dc0871532 0x24b62ea86870842 0x15ba503c1bf05e9 0x288631982010786)))))))) (q (q (q (q (q (q (q (w 0x286a51bc63517b1 0xde43e84a1b83be 0x882525c845148b 0x7fc2b94a4f8376) (w 0x166c2d0867894a3 0x29ee0ef857294b3 0x16744ad8a1b13c1 0xb3c4494a1b8b3e)) (q (w 0x114c2288a978f26 0x123c274850b1537 0x18cc16a83130232 0x44c080871c955f) (w 0x77c2b983c308fa 0x211455784c3127e 0x167c2ce8633148a 0xfac1f8895306d6))) (q (q (w 0x136c28d4aaf87ea 0x2abc1b586bb1573 0xe141c18a591136 0x105c1d28b56955f) (w 0x21fc18881df0a8e 0x167416a886b0b4a 0x2b0e22a859f0b36 0x211445ac6351169)) (q (w 0x2b0e2cf859d1586 0x2b0c2bc87870d71 0xb243c4836b054e 0x224c1f583f507e2) (w 0x19e444d47878596 0x166c2d087871587 0x29623c3c3850706 0x1472565c383070a)))) (q (q (q (w 0x10fc22888730d76 0x15341d2847507aa 0x8840d981bb10fe 0xfac24c8c1900fe) (w 0x167c2cd83f507e2 0x293c35c4af586d6 0x125423486090aea 0x224c167878900fa)) (q (w 0x206c565889b15ea 0x16741538aaf0f0e 0x166c1fa83f107d6 0xf0c38e4787870a) (w 0x188c17281170ae6 0x6cc0ef82ff060e 0x167c2ce8221043e 0xb2c3c4881b00fa))) (q (q (w 0xfc41f582a7059e 0xe0c3c3883107ea 0x23442bc8548955f 0x17f440d85a510fe) (w 0x306431984511436 0x166c12d8257054e 0xfc424a89530b3e 0x1e1c41883f507d6)) (q (w 0x296444d8aaf1126 0x286e24c83850706 0x167c2ce82291779 0x15ac03185688453) (w 0x6f411481db155f 0xc0431182e508fe 0x167c2ce8251060e 0x20c41c18a1b022a))))) (q (q (q (q (w 0x89c10541db8f0e 0xb961e18bd68453 0x55c09681330701 0x96c12b8a3f0216) (w 0x1e1e0f383108703 0x56c18080e90e39 0x12641c0810716ee 0xb543c343818706)) (q (w 0x286e0dd86b88f0f 0x28fe1b587871495 0x224a525ca591135 0xb2416587890d9e) (w 0xfc41f582a71597 0x38c0af4af587ea 0x4bc38e4b2b82ba 0x28fc4444125824a))) (q (q (w 0x24f251fc8311036 0x2b2c51f4b398b9e 0xfd41f883eb054e 0xe061c081db1112) (w 0x87c2e78079152d 0xde442281e7119e 0xe0460c836b054e 0x22241f583f107ea)) (q (w 0xb2c40d87d103b6 0x22241b58bf31126 0x166c2d08ac303b6 0x87a0edc383070a) (w 0x79c4f0438183ce 0xe160d989f88707 0x167c2cd822107aa 0x28fe09f87d093f3)))) (q (q (q (w 0x77c0f38845063e 0xa9c03e821f152f 0xb3c3c4881b03b6 0x2b0e1f583f507e2) (w 0x77c0f383211089 0x574098871c9597 0x18e42c64b539656 0xbb43154b5b8aa2)) (q (w 0x574087810d024a 0x18ec3d9815f1656 0x2d6c44b89e10c7a 0x87c0d980670a92) (w 0x166c12d85a10436 0xa9c54b881b0b3e 0x206c43f8ac303b6 0x18bc5e88baa8c77))) (q (q (w 0x2a5e1b18a58912f 0x167c2cd858d0a91 0x14742c6829e96b7 0x17ec274843f0a3e) (w 0x224c2cf82510d0e 0x254a14fc89b0c96 0x173c54b829f1672 0xfd41f883eb054e)) (q (w 0x21fc56188930aa2 0x2b1c3e8429f8c76 0x2ce6153893c8a3f 0x2ce25b5c5ad10a5) (w 0x2b0e56188930b9e 0x18ec56188e510e5 0x4345a9429f853e 0x4b43e8463b82be)))))) (q (q (q (q (q (w 0x2dce1da8ade9673 0x2b2e31b82e11595 0x20c456583811089 0x2b2e110821f0376) (w 0x20c25bfc07f1035 0x3bc08588450876 0x5740af8b530266 0x19c5bf87b3093a)) (q (w 0x21cc565829f1036 0x206c0ed82a71586 0x166c5c7410b853e 0x29663488a58853f) (w 0x2b0e1908b830645 0xc82456c6231159 0x2b2e17083271706 0x213a52cc36314b1))) (q (q (w 0x2bd40854b538692 0x168431b862a8217 0x257c4a94af58b3e 0x226c2d286430d3a) (w 0x224c31682a716d2 0xfd42bb86b90af6 0x42c44483f107d6 0x6ec4b78bc492bf)) (q (w 0x25be10f822103be 0x6ec418835b0719 0x1fc4af863d0442 0x15dc2bf86b91036) (w 0xfd41f883eb054e 0x69c0ed810b1112 0x42c444859f0b3a 0x257e3198568834f)))) (q (q (q (w 0x1e4a5bfc59f0b3a 0xf4c40d807b0592 0x278440d4b8392b6 0x27840ef8bce9723) (w 0x11543c982c91036 0x2e0c21f86091126 0x22242cf859b054e 0x257c1da859d0216)) (q (w 0x167408588890b3e 0xfac1f883f51832 0x2e7e03f8a4c9727 0x2e460ef82271721) (w 0x167c15386330ae6 0x2e4c2ce810b1112 0xfac1f883f51832 0x2e461538b909757))) (q (q (w 0xf425dac6330ae5 0x163c03f8221070a 0x1e4c164881b070b 0x21ca5dcc89308aa) (w 0xed45c18a9b092a 0xfc41fa8c191756 0xa9c5dc4bab87d6 0x2e4c5c1859f0b36)) (q (w 0xfc41fa8c19034e 0x252c44d4bb987d6 0x14d423d84c309b2 0x1ec4b28221074a) (w 0x15d43c4881b0d72 0xa9c5dc82cf0596 0x30645c9810b1112 0x2eac1f583f107ea))))) (q (q (q (q (w 0x13dc3e84bb9876a 0x27e603f89f89777 0x2eec2b987e50451 0x167c12b8bb90c66) (w 0x2e4c2ce810b1112 0x2a6c5c142299756 0x16743198573076a 0x2e4408588890b3e)) (q (w 0xfd460c822912a6 0x8a65c983eb07e2 0xe123f2c3471605 0x15cc1da859b054e) (w 0x222431a859f1722 0x206c0d3859d0216 0x1ae4293896e9537 0x206c54d82cf0aea))) (q (q (w 0x42c44481db054e 0xfac1f883f51832 0x2e0a4b7c2291726 0x1e244498a9b88aa) (w 0xed44b782c90596 0x30645c98b910ae6 0x16741f583f107ea 0x222411486350b3e)) (q (w 0x2a6c3c442298216 0xfd41f883eb0592 0x167c2cd838492df 0xed45da43859036) (w 0x77c1c2c3851537 0x1674153881b13c2 0x42c44486070b3e 0xfd460c81a70452)))) (q (q (q (w 0x25ba0d3c3eb07e2 0x224c0d382271536 0x8a42cf859d0c0e 0xfac1f883f51832) (w 0x257a0d3c10b1112 0x224c22a8b83076a 0x167416482cb0f12 0x42c44481a70b3e)) (q (w 0xfac1f883f51832 0x152450d88308c0f 0x77c0d988b105fe 0x206c03f821f0442) (w 0x166c2ce82a70c0e 0x306411483870b3e 0x22241f583f107ea 0x20c20d3c1a70216))) (q (q (w 0x166c2a342298376 0x1f452743878b3e 0xfc41f585750d72 0x152443f460787ea) (w 0x8840d981bb1163 0x1e242cd82a700fa 0x167c165881b059e 0x257e1f583f107ea)) (q (w 0x25be2a48c130a8d 0x286e2cf859b04a2 0xed420b82230a91 0xe1c1d28455079a) (w 0x22242cf859b0b3a 0xfc416487890216 0x11fa111c3eb07ea 0xe9439d80ef0932))))))) (q (q (q (q (q (q (w 0xf34342806b00e6 0x18cc2b483b507a6 0x7fc42282d50622 0x222442d859103be) (w 0x69c2ce859f0216 0x1e2422a85fd0bf6 0x88c35c82a70592 0xfac1fa895f1126)) (q (w 0x167c2ce8bcf07e2 0x22c2111c10b1112 0x77c10d89470366 0x1cee2cf881b0b36) (w 0x1cec2ce859f179d 0x42c44482a70446 0x37c046861c8447 0xdbc1b688af0dee))) (q (q (w 0xc440da81b900e2 0xb5410d821f062a 0x22c606d861c8e77 0xa9c16786070f11) (w 0x22241fa83f107d6 0x24f44a946078216 0x57439d8681093a 0xc5418880670232)) (q (w 0xfc41f5821f128e 0xb5442d859107ea 0x3bc09681568d03 0x224c340821511ba) (w 0x1f4403382a70216 0x69c111881b0c0e 0x15cc4d489528e77 0xfac2ce8633093a)))) (q (q (q (w 0x22242cf83f507e2 0x69c11186071126 0x69c59c815d0216 0x26a63f0861c92bf) (w 0xc41b686530d16 0xc6357800d115e 0x257c04080870e39 0x6d40dc803101aa)) (q (w 0x79439d82210376 0x216c2c882a70d02 0xb4444982d50216 0x944111881b0c0e) (w 0x213a018c1a704ae 0x296c18f408781de 0x76c01882d1908a 0x4140ab4031834e))) (q (q (w 0x494478410594b6 0x4140d341258e3a 0x77c40d821f00ce 0x158c1048125054e) (w 0x88c08588890062 0x224a082c1db034e 0x41442286070d02 0xa9c40d803103be)) (q (w 0xc611181a70216 0x55c08c870f0625 0xb5446e82f501de 0x14d454d83cc820b) (w 0x167c2c8859d020a 0x16942d484551112 0x17ec1158227034e 0xb243c484550bfa))))) (q (q (q (q (w 0x1ae41658893054e 0xfd411180310af2 0x42c44483f107d6 0x88c018822705a2) (w 0xc9a018c1a703b6 0x22240ed863514b6 0xc441881a70216 0x49602e8198820b)) (q (w 0x66405b80c711b1 0x69c0ed83f104ae 0x289407d83a0816f 0x1ffc09680b7090a) (w 0xc441840b7834e 0x20c205bc7d1016e 0x69c063c03111b2 0x2de05b806100b2))) (q (q (w 0x82c02f8057018d 0x22b42b98569044e 0x167401881051062 0x22240d3859f04ae) (w 0x2fb2018c0b70216 0x23442a4405f8786 0x166c12d825710fe 0x167445a40b78b3e)) (q (w 0x242c18840c78b3e 0x41626c803e81f7 0x14e2085c2e10641 0xc7a0abc26704da) (w 0x79c4a341a7827e 0xb5c16c881083b7 0x8ae35388d68447 0xbfa168c6e50ded)))) (q (q (q (w 0x18c5ee43f58c46 0x181e0d982f48ac7 0x1694340c1bb10b1 0x1cee25286468e1f) (w 0x20023c4c4510bed 0x2e6c23f47ff898a 0x14b41f581090c76 0xfc1d9847a8c77)) (q (w 0x20c40dd88630986 0x18f431d87b30072 0x15ec40d889311ea 0x226c4c183eb0afe) (w 0x240231dc52d14b2 0x240c444486388a2 0x18ec47a869b1126 0xe4231dca591136))) (q (q (w 0x27a443948ad8062 0xe4a31dc62f0c76 0x235e01888b586b6 0x23664228a451159) (w 0x225a0d3c379034d 0x192c31e83f11876 0x222454a85811126 0x226c31d887f0aee)) (q (w 0x214a31dc98314b2 0x4240ad463d865a 0x16a42d3885291e3 0x257e02e83c491eb) (w 0x7841a3846f1495 0xb544d682f50442 0x164401c88310376 0x21fc2be881b00fe)))))) (q (q (q (q (q (w 0x11a405d88730aea 0x182c1f5860f07e2 0x224c2cd859d0062 0x26b446b88309497) (w 0x211431a857303be 0x15d443f859f1496 0x10fc4ad83b500fe 0x182c2be881b0c1e)) (q (w 0x224c2cd859d0062 0x296624a848c9497 0x296e08c87d109ee 0x3bc26d84950905) (w 0xed452d8151152b 0x10fc1ea83a512b6 0x183c40d87b300fe 0x292c018859b0b3a))) (q (q (w 0x167430587b30afa 0x292e018859b1126 0x2c4c1e980771199 0x233c45483130ab2) (w 0xb5442d8591127e 0x3cc07888e09537 0xd1c17b8a071707 0x2a6c1b5836d071e)) (q (w 0x192c5a589d30c3a 0x20c416a8a971136 0x160c43f852511ae 0x21cc21f885b0b22) (w 0x1674307860b1112 0x1a9a54bc0310b36 0x22dc380836d158a 0x9843a082b3005e)))) (q (q (q (w 0x87c10e83d50772 0x206c0f3807f12b6 0xfac23480bb152e 0x10fc42d859107e2) (w 0x167401888890c1e 0x236646c88930b36 0x187400687e10d0d 0xc5432580f10ab2)) (q (w 0x1f6452d889b02a2 0xed442d85250752 0x296e16a83a50772 0x6e454bc8cd0ded) (w 0xc543a082ab06da 0x79c1c08787043a 0x296c43f85831036 0xf5446b883105aa))) (q (q (w 0x182c42d859107a6 0x1e4c03d8889087e 0x166c2ce860f08ca 0xdac35d42ab8062) (w 0x125444d88ad0916 0x22b631b83a50fb2 0x22b246bc03d03ad 0x21141e983d5076a)) (q (w 0x11943c9807b0556 0x183c21f8a4b11b2 0x224c018859b0b3a 0x2bec38e42ab8f66) (w 0x8dc2b38063039a 0x16841e98067046a 0xed421f80310b3e 0xbdc13386f680c7))))) (q (q (w 0x1dc0a488cd11ba 0x159e16a885b0b22 0xc541b7836d07a6 0xb545e781df127e) (w 0x167c2ce80631062 0x18cc02f83b5087e 0x18342cf825716fe 0xc242cd859d0062)) (q (w 0x1cd4262850a80bf 0x18e42d85911626 0x1aa40a882dd1161 0x183e1ea83a9119a) (w 0x19c1e48a93046d 0xee41db80630c1e 0x2d2c325803110b6 0x8ad8a4a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,262470492037476332793527459884),(5,548888),(6,1805979735667294212),(10,1053962173398220933),(11,1121522765549191315),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(24,1925297),(28,1026920227352682521),(31,14765719685),(38,1026941673937477800),(47,8892389116999287365657),(49,119692326674566216889778252),(54,463893304023654407),(67,81917643251765),(70,218259904036963),(73,92369178460297),(74,131956429430928),(75,1499317),(77,579412159819473165674924327045),(84,2271899778577775274351287710793772),(91,1058473467928977508),(96,184668476852469765),(99,1058473471284535465),(117,1491011),(124,224307217989731),(125,51681207705638),(127,213861857525859),(130,139103322177669),(133,1107989974220185766),(136,8781695141208258961583),(146,8191250689517163823239),(171,55531914371117),(189,8154397711225463095432),(208,216060880781411),(209,138554573168781),(210,16980517069),(211,12282282143),(212,1040432131183337631),(222,108312969494662),(225,10773389459995748507652),(226,10773348923201055662084),(227,10773348927599706152964),(235,810742502202318980),(236,1026919682631073957),(237,3800484172986658979881),(238,1026919682362613892),(248,262460819745340580137078677510),(249,10847144907794660253702),(250,10847144912193109417990),(261,819750800968704134),(262,1035923583082487942),(263,14497226957),(268,67076719501344),(273,2150190453584401461496005454520324),(276,1058444875256897573),(277,2435078316766309433348),(281,436900846270357521),(285,118760544854151),(287,876638),(290,100617260703879),(292,1806001728584532012),(313,633901773306272447823716139170),(314,95118830026900),(315,108313439240333),(325,30239925592079),(327,15101263893),(330,140749770711190),(335,1153060608600187068),(341,140753260183664),(347,16980385940),(360,1319612968828518444),(367,15053034108739421585474),(370,1108012516825620615),(374,837769598330101906),(382,184665178586120209),(397,1153060609002791128),(398,972878135094853767),(399,104465886920854),(403,1107989974220185750),(414,307042076661112988414421516332),(416,100067639189659),(417,135255098351771),(418,8523179470862012244102),(424,8597223188622111817878),(427,1139539361270186146),(428,135254830006295),(448,463901001410486280),(449,463901001410486297),(450,337599989653239891147868820632860012970009),(451,129208187396292),(458,80273342496835),(461,9076622340864584368191),(463,887298196832829572),(464,896305396087570564),(465,124804368744580),(469,1459221259950268420),(473,125358017388676),(477,1468229558850871302),(482,126457663250566),(487,109406776229896),(491,6308741179),(492,12148048020),(497,15053020595190753755202),(499,923326993851793540),(502,932334193106534532),(505,986377388634980484),(506,135802303979684),(507,119860593524899),(515,454917444675936324),(519,68726255132717),(523,1071984270166769830),(524,68726255394893),(525,1108004268877717651),(541,454893802491289620),(546,123314603042287727034376258),(547,7181475876),(566,463926291520200745),(567,309518863655278770685714219024),(569,213861052080146),(599,32040076413527476763377691),(602,53332622827552),(612,32040076413534073967444034),(655,15772082357),(659,83572547723273),(661,77380587588826833874288788),(664,37782953708079925550268453),(670,3800484172986658922532),(673,128106796458149),(689,135254427099271),(691,581849349917893705504368287753),(694,454892702778163205),(696,77380587593332631719485585),(730,13429734148748914294828),(731,56631627014151),(732,463901001544704022),(740,131957302001805),(741,1135039063399170220),(744,62129319985231),(750,13503521126143398363182),(755,131957436235950),(756,131957436039342),(757,131407076245678),(771,90713736257586),(775,65965413994891605266646840482654650374),(780,62129185644621),(797,2040043),(798,2150158270771006118244577354039340),(800,16712081639),(813,138555311210682),(815,2435204417556077133828),(816,1153024870982221999),(821,68726725247036),(822,56631425687559),(827,14497120409),(832,486445391383273513),(849,1751936540138848260),(850,22542538801177),(851,1769950938648330244),(852,1787965337157812228),(853,1153060606586691772),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,9076653868811560468639),(859,53330877554705),(860,1026940575633997924),(861,14966300734),(863,6510207008),(864,3252501),(866,3318037),(867,3186967),(869,3252503),(870,119687567288490561699856416),(871,62129319575569),(872,3350807),(878,3318049),(879,3350817),(881,3219749),(882,3252517),(884,3350821),(886,3252519),(888,3350823),(889,1769972931565568044),(890,14352044320389790793794),(891,1783483730447679532),(892,14499618272979467206722),(893,1819512527466643500),(894,1842030525603495980),(898,14765555893),(900,3350833),(901,32039855007562595975053330),(903,4612194981816908029993),(905,3350845),(907,144296838723713718450712426721678192689156),(909,3350847),(910,129202415255684),(912,3252549),(913,3318085),(915,3187015),(917,3252551),(918,3318087),(920,14942340130748496445506),(921,218259098591250),(922,14610298737421724516418),(923,219908366032914),(924,224306412544018),(925,140754200363161),(926,33539064520742),(927,495452588020785190),(928,463901001477644326),(929,118753631723543),(930,2028404386586195586886435954900998),(931,15053047628335000698926),(934,3318111),(935,131951059804241),(937,15302623413),(938,3285359),(939,80273342496875),(940,756685010740740136),(941,1026900988382969956),(943,1134987379439861884),(946,1080944183911415920),(949,819735405523927094),(950,1035908187637710950),(953,684627416702812184),(954,1008886589873487968),(955,810728206269186100),(958,1121523865060425782),(959,8634116662475879710870),(963,463904850171043881),(964,62129789829217),(974,1153045214430691535),(979,53332421533776),(980,486444288650321940),(989,62127776063527),(995,86871217586308),(1004,16980385988),(1006,2515298598550835422096582739853378),(1008,219908701577234),(1010,103912238358629),(1011,1031448572636463213),(1013,454900949786730537),(1014,122060287320199),(1016,1040455223477526675),(1018,20771479608898340437413006971932983342),(1020,60477300727830),(1021,8634089656273022886021),(1023,2535576054278599099717986134999084),(1024,33551491928950896100589612),(1027,2150098844208105591415721020260358),(1032,2150190453584585897409895756611588),(1043,1117012568181407864),(1052,855784546461073558),(1053,2435213424755130548228),(1063,32989040254996),(1064,1777731),(1065,262470492037476332793191841836),(1067,756688860038086696),(1068,59380540940324),(1070,55531578957860),(1071,1080990366486618164),(1073,62129655570529),(1075,1116972980930379896),(1077,62129655119889),(1099,1121522765952385230),(1105,139105000063164),(1106,103366241099909),(1107,8389378110),(1108,6308913214),(1109,113260906135695),(1110,319903975945596657376406522379160160493593),(1111,144296340263207871467024375518977994047492),(1113,67077793439806),(1114,17181352112),(1115,33853833920188962826453008),(1116,70730462401132714161070230),(1117,34088551882774),(1118,8744567407048492089396),(1119,141303955292256),(1120,1053947327709200543),(1121,60480052568134),(1122,2271904730338006202848682145497134),(1123,104465887019158),(1124,8389509214),(1125,2435204416456364179460),(1126,14647012062339038109700),(1127,8389509182),(1128,6863004042621361627236),(1129,103366375415941),(1130,135802303979668),(1131,810742502202318997),(1133,1053944579265732770),(1134,30240126828564),(1135,30240126607365),(1136,144296838723706290810476723457673614475268),(1137,756686660008181800),(1138,17181909217),(1139,14563606552),(1140,140754200232119),(1141,12617949331),(1142,118757524684936),(1143,100616656642183),(1144,14496768150),(1145,55529901023268),(1146,2292182188181463838263381710028846),(1147,62129319952446),(1148,16980312212),(1149,1121528263174127640),(1150,65591494578024475350147206),(1151,252559716987521837668862312452),(1152,62129655570512),(1153,563012082741321825),(1154,37480611536681379444596802),(1155,1013428676703019158),(1156,6510305342),(1157,6308741171),(1158,123710024777768),(1159,262463237744553761983627837444),(1160,999919524471029902),(1161,1139532766281162899),(1162,10268893316),(1163,10939973686),(1164,140754468872361),(1165,8389361724),(1166,8389492796),(1167,118757524570245),(1168,1108009767845454002),(1169,13221101638),(1170,9076870067985376010409),(1171,7382483003),(1172,1134986279256858705),(1173,623994323983129723818510745796),(1174,67077793480783),(1175,13154099221),(1176,310770916827136005),(1177,563003286044147789),(1178,32989040255012),(1179,8154397726069541183630),(1180,16980336799),(1181,1126021967399051423),(1182,62129789739056),(1183,34088551882790),(1184,454917442998018089),(1185,105015642619928),(1186,100615515725848),(1187,454892702644117542),(1188,508929300297359377),(1189,8389492828),(1190,62128917299292),(1191,626472016417286120896726089860),(1192,486444289657053225),(1193,1008926177124515936),(1194,62128917282848),(1195,17181909224),(1196,563017031214399533),(1197,43985163067417),(1198,1153050159279784095),(1199,126457663250575),(1200,508960090515251217),(1201,999903583431549078),(1202,38487470710809),(1203,76473266007791356970631330),(1204,563017029805252677),(1205,262470492037476332790507159556),(1206,127008492945558),(1207,71335183677961894102401192),(1208,8634116660276118233255),(1209,77682671415708311308050484),(1210,62128917102600),(1211,508960088904769561),(1212,990895284665180300),(1213,104466222489745),(1214,1031427681043259565),(1215,62128917102660),(1216,1053946228801650850),(1217,2040040),(1218,8707709976289488437393),(1219,92368640614409),(1220,1139547611433074904),(1221,22542136057876),(1222,12752126013),(1223,563017031214735452),(1224,68727060865116),(1225,247715573369208839),(1226,1765445692438265902),(1227,1044961022799618212),(1228,30240126844950),(1229,14496727133),(1230,14496276501),(1231,62128917299232),(1232,1044961022799282309),(1233,12752167088),(1234,22542136057878),(1235,238708374114467845),(1236,14757944752004626006034),(1237,896278454763593753),(1238,454892702174330888),(1239,12617908287),(1240,11811676221),(1241,13154820249),(1242,136904701436071),(1243,990895282786042003),(1244,495452587550883862),(1245,936845491127328910),(1246,563000534983155732),(1247,8892267487367984693388),(1248,11252991316006586122306),(1249,999903581552361495),(1250,14765555733),(1251,990899674187997234),(1252,454892702174330905),(1253,97867206410387),(1254,72543814246061062355009672),(1255,136905708339353),(1256,990912327162519700),(1257,56628540252207),(1258,563017031214342189),(1259,140754468946108),(1260,128655545450658),(1261,1044961022799282285),(1262,454896551270432809),(1263,131957435981998),(1264,26391030841369),(1265,8191286718314182787207),(1266,62127104794641),(1267,67077793439838),(1268,16712122593),(1269,2040033),(1270,1108009217888477382),(1271,1108009218089877702),(1272,118760544854163),(1273,563009333827960868),(1274,454892702778335252),(1275,8892262985418564313228),(1276,8671001082941843775513),(1277,60480052568102),(1278,1026924081684324520),(1279,1153045214430625945),(1280,1139543212580855970),(1281,122060287697049),(1282,495452588557656105),(1283,454896551270432813),(1284,16106971203),(1285,62129655570480),(1286,67627347927110),(1287,9445818461904964960415),(1288,1153045214162190495),(1289,1153054010859258063),(1290,1153045214564933848),(1291,140752589643992),(1292,563017031214735420),(1293,1058473471150293160),(1294,103365905195102),(1295,563012082606833700),(1296,1044962122310951047),(1297,74961370728390037664202872),(1298,118757524684933),(1299,118760410349661),(1300,136904701681880),(1301,1153058409979633880),(1302,62126970511368),(1303,1085496165540438178),(1304,9445786911417061073041),(1305,71938096822548198350643345),(1306,1040432131183132807),(1307,1040432131183288470),(1308,139104933036185),(1309,9224227824150620053663),(1310,135255031529622),(1311,15772082327),(1312,990895284665180308),(1313,9445872513900143747260),(1314,15772147895),(1315,135254830006425),(1316,68727060881502),(1318,13221101576),(1319,454892702644117512),(1320,74357719596934552016576681),(1321,1085494519158849702),(1322,8449626707038779580580),(1323,43985028849681),(1324,123709957914774),(1326,126457663250569),(1327,8191210148874180280465),(1328,122602056712224),(1329,125906229543045),(1330,4990067043843388858169645962961063),(1331,1040435979809603759),(1332,100615380787239),(1333,999899734335545494),(1334,56631627399206),(1335,9335043396576530505822),(1336,8855121781692070961176),(1337,136904298922167),(1338,9150611950002508800092),(1339,792725353370058887),(1340,9445786904820662419615),(1341,9076870067985174806567),(1342,9076870068535266418886),(1343,118757189034117),(1344,118757524668549),(1345,14496768133),(1346,100616455315606),(1347,14765162565),(1348,4612194980714644938793),(1349,548905),(1350,56631627382820),(1351,62128917086216),(1352,887271255508852761),(1354,15101100053),(1355,2150098843603716468584700197396484),(1356,1053944579265675409),(1357,319886196182444669597992248774085447163929),(1358,792713258540826705),(1359,1116980128896811128),(1360,549493036112371767),(1361,140750106263615),(1362,1139540462862303411),(1363,1153054008510218415),(1364,508967237811044429),(1365,125359091056788),(1366,125359091056821),(1367,9076870068535266394247),(1368,11990861082804399734850),(1369,1117012568180719693),(1370,1085494517682135185),(1371,7584178224),(1372,140752589668568),(1373,801728155182334099),(1374,12148007059),(1375,1116994974048518160),(1376,2324537477657939673113),(1377,74357424264358147099312296),(1378,34088551653395),(1379,12282405023),(1380,4501460462632102674469),(1381,74357424264358147300638888),(1382,8187682863),(1383,37480611536681379444654146),(1384,37480611545690227966836802),(1385,1153054008510218385),(1386,463924642386993193),(1387,131957436039345),(1388,26391030824985),(1389,90712930852889),(1390,1117015316825890936),(1391,62129320009798),(1392,4169419068205819101221),(1393,936845489248256133),(1394,76472675504756587238244432),(1395,3691388975),(1396,125358822293636),(1397,62129655382095),(1398,792728651904958600),(1399,6494033124102203572359),(1400,8412562074958963245224),(1401,7584178256),(1402,15772082354),(1403,8634103167071704154309),(1404,972891332254359702),(1406,563012082607079492),(1407,138553766846531),(1408,16912310332),(1409,68727060865084),(1410,1747430194417139756),(1411,8389484636),(1412,2150158270771006118243477641134124),(1413,14942340134597927993410),(1414,68725651243067),(1415,6308634671),(1416,463924644199129120),(1417,14610298741271156064322),(1418,13355221000),(1419,16711909524),(1420,563012082606932016),(1421,1080987069898653895),(1422,13355319304),(1423,3959873574),(1424,53332622442513),(1425,1482915),(1426,2040049),(1427,1765467134257324038),(1428,135254829613127),(1429,118757524660360),(1430,135254828965911),(1431,1108012516422893703),(1432,140753663131793),(1433,131956228079728),(1434,1135007721545826428),(1435,990904630581035153),(1436,15771836567),(1437,2662705),(1438,59380540940356),(1439,8892267488468435869836),(1440,6493970066010503446663),(1441,131957436063918),(1442,11732678730510846312494),(1443,436893149622231072),(1444,53331616104480),(1445,68726255534157),(1446,135254830153799),(1447,130307430326404),(1448,463901001544548359),(1449,562982392705753108),(1450,56631426162767),(1451,13355319364),(1452,136905372786904),(1453,74962256311734761055125668),(1454,1008928926910234782),(1455,53332622385169),(1456,563012083211083824),(1457,9445872513900143747292),(1458,130298906689604),(1459,7010550965365929853073),(1460,139104933036248),(1461,20771479616327491572077834781940203566),(1462,122602056810576),(1463,126458804101254),(1464,1108011966667079814),(1465,109408991109221),(1466,60480052543567),(1467,118757524668551),(1468,9335178527112722612397),(1469,8892375604550803300525),(1470,140754200436967),(1472,1062977070912282788),(1473,144296838723706290810587421937615168020501),(1474,1153050158340235409),(1475,2072825),(1476,9445786911418671710353),(1477,8633932013791847137425),(1478,62126970576913),(1479,1153060608667295932),(1482,126457663250599),(1483,136905708282072),(1484,139103322177732),(1486,1121520017173348568),(1487,108307264380953),(1488,887312492832915590),(1489,138003609223303),(1490,990895284262436998),(1491,104465886920839),(1492,8389156914),(1494,135254427426966),(1495,7584096323),(1496,16711925910),(1497,14765203604),(1498,1071983720075411622),(1499,1013431976714764369),(1503,14497194132),(1504,67074706038837),(1505,127008090144918),(1507,140754468831452),(1508,135254830153863),(1509,999917874800935047),(1510,16980582616),(1512,16711925895),(1513,72846340682231216505757705),(1517,9335137996365948010660),(1519,1139543212782297220),(1520,17593863946257),(1522,75564874335441879278280851),(1523,1108007568016588935),(1524,16980312217),(1525,2072729),(1527,15101264020),(1528,8633922999994583105695),(1529,68727060881470),(1530,1044962122512498852),(1531,1843348),(1532,1843381),(1533,990904630581084305),(1534,1135039063399170237),(1535,1126023616800710810),(1536,1121531562649387177),(1537,936861434247258248),(1538,1085480221950484616),(1539,16712081640),(1540,1044931881915711525),(1541,1008928925903593630),(1544,1153058410315186401),(1546,88859848212345678522023942),(1547,12148162724),(1548,981897982155882520),(1549,118760410390675),(1550,563017029805056045),(1556,140750105337905),(1557,59928753053766),(1558,12752224305),(1561,136902352478361),(1565,122603734704231),(1566,14832083004),(1567,972870438513442949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677677,get4 s2677677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c0ef80670469 0x10fc05b88ad14da 0x166c2ce80310c1a 0x281a05bc05f1112) (w 0x20045ba48ad8696 0x2a6c1b688ad10a6 0x149430e8b4b0f4e 0x274c16a885b0b22)) (q (w 0x2d4c2b348b18c96 0xd2c38b45678292 0x6cc46e82f501e2 0x159c18a81df0462) (w 0xe941ea806700ee 0x274c458887f070e 0x164405b883105aa 0xc4306843f10b6))) (q (q (w 0x17c444859b0b3a 0x21fc01c8228816f 0x8741d281b30a9e 0x206c0f3807f07aa) (w 0x10fc02f8889016e 0x166c2ce80310c1a 0x2de03f8b1c80bf 0x31c31a881b0ad2)) (q (w 0xbea063c59f0b3a 0xea429a86a901e2 0x14ec0338c088453 0x77c4fd438787aa) (w 0xb4c16b83211002 0x16cc1c3853505ea 0xc86018885b0a4a 0x2bd42a482d30c0d)))) (q (q (q (w 0x1314263832110fe 0xe241a3891b0cce 0x166c31b851f1062 0x291432580310b3e) (w 0x8a2190c0c71112 0x8840f1806308de 0x6ec4d683a710b2 0x1fc1ea885b0b22)) (q (w 0x8a64ad83b70772 0x20c41148a1b10fd 0x11a4190881b0176 0x31c44483eb07e2) (w 0x1674018860d087e 0x226c02f88450b36 0x224c34f88730d2a 0x291419086371596))) (q (q (w 0x10fc02f8845018e 0x166c12b859d0c1a 0x226c34f88730062 0x187202fc8930d2a) (w 0x3c416c815101be 0x31e1ea83a90d52 0xb64114c98d05ed 0x31c03b86a901e2)) (q (w 0x216c1dc83b700c6 0x14945a5864b0062 0x1bb403140c79112 0x156c03785d9182a) (w 0x14945a580c707a6 0x31e4228a451112 0xbdc30e80f10e65 0x1a1c39a8801066a))))) (q (q (q (q (w 0x140c26285b3114e 0xe241a3891b0cce 0x211452280c70882 0x192c018885b0b22) (w 0x22242928b4b0422 0xc863598738818f 0x213c48d80f1098a 0xdac562433590b6)) (q (w 0xd1c1a4838911c2 0xf1c29d81c1066a 0xc442d85910772 0x187445689d31162) (w 0xe1e292864b05aa 0xcd642780f30669 0xe24429836b1211 0x7bc19a83470692))) (q (q (w 0x216c2c8838714da 0x11044e98b4b0062 0xb5430e88ad1162 0x222406385250c96) (w 0x14ec0e18536818f 0x1b9430780770792 0x216c1dc83b700c6 0x70e2928b4b0c96)) (q (w 0x34406a80ab0e39 0x1e4c03181cd0d52 0x1dc03d85d9045a 0x156c0ef81ef00ce) (w 0x216c0e18a6d07a6 0x14945a582110062 0x20c428f88450fa2 0xb6c0ab885280c7)))) (q (q (q (w 0x1ccc281861d0cd2 0x242445385db0e6a 0xe241b58ac5119e 0x2114031844106b6) (w 0x2d2c06388310a3e 0x160c444887f0a4a 0xc442d85910afa 0x1a5444d86050c96)) (q (w 0x2042031c69f10e6 0x8c07883490696 0x75c10e82f905ea 0x216c2c882510366) (w 0x25aa063c8311036 0x13140dc81c381e2 0xd1c48d82f505ee 0x112422083b90712))) (q (q (w 0x15341d283d507a2 0x18dc56182d3018e 0x167c2cd859104ae 0x206c03f803110b6) (w 0x226c52285511062 0x224c34f88730d2a 0x47408d88ae818f 0x87418a81b50372)) (q (w 0xb543c381e706da 0x162c29680c7108a 0x18ec42d85910aa2 0x224c031881b00fe) (w 0xb5c17a40c79062 0xcd623788b704a3 0x1441c3c72b0775 0x8640a983a71626)))))) (q (q (q (q (q (w 0x66c35b8b5f12b6 0x2b34207833508a6 0x15d443f81bb0442 0x164441880c71112) (w 0x1a5444d864b10b6 0x206c03f869f10e6 0x31e449805f00c6 0x95c52286371595)) (q (w 0xb6c18843358aa2 0x147e58f88b688df 0x9842a683a50d6e 0xe043a0821d0366) (w 0x162c19a884503ce 0x167c2cd85910aa2 0xcd640d807f0c76 0xcd444485750071))) (q (q (w 0x17c031881b018e 0x17e449869f10e6 0x18e27685d90d0d 0x17e3d9805f0555) (w 0x1462063c02d0cbd 0x243a155c4f7092a 0x136c1554335881e 0x162e356875c8a77)) (q (w 0x4d617481351395 0x11241ea84010a21 0xe9c20385108c0f 0xd8c14f44078892) (w 0xc450e429f8d2e 0x192c50c860f868e 0x17c439829f1136 0x1e4e25484c88e2f)))) (q (q (q (w 0x16442fe84190e2e 0x1694332892d10b6 0x21cc14f889b0c96 0x1b740cf471780be) (w 0x22b619686fb1127 0x192c50c8591114e 0xabc439829f1136 0x206c38b82ad0552)) (q (w 0x1b7c0cf48b180be 0x236642d859107c6 0x20c418880971089 0x2bf44a882130c36) (w 0x1a1446c840110ba 0x12a4157892d0bee 0x226c32585a50cca 0x217602f8873053e))) (q (q (w 0x17cc429832d119d 0x22c4254885d0832 0x164438b82a9055a 0x19944968a1910b6) (w 0xa7c44d864b0b4a 0x106640d805f10e6 0x8840d983850a91 0x22244f0807f03be)) (q (w 0x17b42cf859b0b3a 0x1ecc40d805f0c76 0x2d6a1c2c41910fe 0x17b41c2855115b6) (w 0x1ecc40d805f0c76 0x22b21c2c41910fe 0x10944ad47178b22 0x8740ef8bb490bb))))) (q (q (q (q (w 0xed41d2854d0366 0x222403f895b07aa 0x167c2cd859d115b 0x246a458c87f0f66) (w 0x236642d85910f26 0xdc4352c1e70d49 0x236419686f30e2a 0x217440d81b30b22)) (q (w 0x2fcc2fb85ab16b6 0x22c42a885cf13ce 0xa7c44d864b0bda 0x21fc3d9863b10e6) (w 0xe1415682a90832 0x199a20cc05f1036 0x17cc2fa88cf0e2e 0xabc15482ad0832))) (q (q (w 0xa7c44d864b070a 0xe1640d805f10e6 0x17ea20cc28913c1 0x21fa2f9c4210baa) (w 0x1ecc2d285ef13f2 0xbcc32f471780be 0x554110804f0056 0x199c4f0807f02a6)) (q (w 0x192c42d86870e2e 0x1ecc40d829f1136 0x216c2c887928cbf 0x1c5456083709163) (w 0xcb420c85910de6 0x1c5c46788b11236 0xa7c44d85ad0b56 0x21cc1c2865f0be6)))) (q (q (q (w 0x106602f881b0f66 0x17f425483fd0991 0x197c2f984190cca 0x226c325885b0b22) (w 0xe1402f8873053e 0x1be43a584ee870b 0x1a1c2d588d88833 0x226c32583850be2)) (q (w 0x263402f8873053e 0x17c4467836b0062 0x21cc14f889b070a 0x17d4343885d00be) (w 0xa7c44d864b0be2 0xe143d9805f10e6 0x1fc1ea43859036 0x192c30786668be7))) (q (q (w 0x1322307c29f1136 0x17ca32fc85b0b22 0x12a432f840107fa 0xe1449686650c1e) (w 0x206c14f889b0c96 0xe16439805f0f66 0x1aa2307c289043d 0x228a32fc6f703ca)) (q (w 0x226c2cd85a106c6 0x17dc2e788ac8e97 0x1ecc2cf859b0b3a 0x17c438b485d80be) (w 0x22b6325805f0d0e 0x1c5e02f87171279 0x18dc09f80b70925 0x233c1b68845016f))))))) (q (q (q (q (q (q (w 0xaa42f885f510a6 0x13ac27687d10e2e 0x16b42d588ad09d2 0x17c3d9885b0b22) (w 0xc455188a68be3 0x17b4280865d0d42 0x17c2f88667068e 0x2ab238bc63b0c96)) (q (w 0x214c1a4883110ba 0x140c2fe82a9055a 0x131426383470e2e 0x199449686670986) (w 0xe143a5864b0be2 0x206c02f885b0b22 0x19342548664870b 0x193c1a486668be3))) (q (q (w 0xe2a40dc8530e2f 0xa7c439485d86c6 0x98c429429f9136 0x1c7426d803e9137) (w 0x13dc24a87f11792 0x279c3e888890c66 0xa7c02f88730c96 0xc4c169862a853f)) (q (w 0x167c2d08a3d0232 0x17ec13285f68b43 0x199419687f4915b 0x249443f85a51432) (w 0x22242eb85d50c66 0x16743258a490d0e 0x1d2c1c2885b0b22 0x1d2c453805f053e)))) (q (q (q (w 0x1c1a389588feb 0x142c26284c7071e 0x1a8434385d508a2 0xc442d85910c96) (w 0x1d2c32e85010bda 0xdac31d805f053e 0x1d2c45387f5108a 0x1fd61d383cc853f)) (q (w 0x17da458c6f30dd5 0x23662d5866507fa 0x2222492c4250799 0x16865f985a10c66) (w 0x4e45f98a371111 0x22941c4871d06d6 0xc4170824506b6 0x9161c2874b00be))) (q (q (w 0x214c1d284211249 0x23442d684a90a9a 0x2864333866910fe 0x1a1446c8389068e) (w 0x95c1b5836f06da 0x167c2cd859104b6 0x17c14f803110b6 0x16841c2874b0c96)) (q (w 0xa7c2748245108a 0x916439805f0e96 0x7ca12bca3f1479 0x3bc23e425b9162) (w 0x19a44ce82f68b37 0x2ec235471d8e96 0x13a431b825690b7 0xac212bc873053e))))) (q (q (q (q (w 0x1ab42fd86ff10b6 0xfc41f5836f0d0a 0xe1410885ed0b22 0x168421f805f053e) (w 0x1c741a484db0a32 0x275412b884505aa 0xa7c274864b092a 0x20c4439805f0e96)) (q (w 0x1a8445a4245848a 0x140432e85ed0062 0x18ec02f874b048a 0xc4350839084af) (w 0x17c3a5865d0bda 0x9141b585010c76 0xe161bc8390853f 0x77c2b38b1d0ae5))) (q (q (w 0x211416a893f0626 0x22243198451070a 0x2fcc35087d10bae 0x167c2ce864b0d12) (w 0x140432e85ed0062 0x1d2c12b8831053e 0x1ecc122863b00be 0x17e1a380868063)) (q (w 0x1572043c03b030d 0x173c4f382458c26 0x1ab4386834e84af 0xe161b186a0853f) (w 0x15721f5c60501a1 0x17f21f8c2890522 0x424018456784da 0x23c22c8c49902b6)))) (q (q (q (w 0x1644018459d8932 0x1872018c0311672 0x109c46444ad895a 0xa0c0fa4591884a) (w 0x1a1a0fac21d0442 0x199a2cfc67d0c92 0x17dc44845a18c9e 0x8740e3821e8c0b)) (q (w 0x18ee0b38190838f 0xdc238ec263053d 0x2324453832d0522 0x1ece16d86fa8e97) (w 0x23da3e8c3330c39 0x15ba418c25714d2 0x6b412e48458412 0xc8c192837306ee))) (q (q (w 0x94060485b8062 0x16642cb861c8183 0x21fe37581f490e7 0x222620f84270bed) (w 0x22962c9894b1131 0xf5a458c2650441 0x6d445743d786da 0x19245ac1bb05aa)) (q (w 0xcb434548d18156 0xaa437b49258ca6 0xd241284959855a 0x25ae1b1838c84a3) (w 0x11141f184030bf9 0x272e201833c933b 0x151a373c7230dcd 0x20cc4fcc5290aea)))))) (q (q (q (q (q (w 0x22f6415882d117a 0x230212ec03104b9 0xc43bf48c18062 0x2576018895c8eff) (w 0x26021abc03106ad 0xc449549818062 0x276601889d89257 0x283a45cc0311171)) (q (w 0xc45184a078062 0x286e0188a78941f 0x9ca00ac0310029 0xc454c42738062) (w 0x6e018801a943b 0x2bda00fc031003d 0xc45174a318062 0x28060188a00945f))) (q (q (w 0x2e1251bc0311715 0xc45c44a3f8062 0x236e01888da948b 0x1fea4b3c03112cd) (w 0xc45f847fb8062 0x26e018809a9497 0xf32018c03112e1 0xb6c3e843fd87fa)) (q (w 0x296e4c0830692e3 0x2a82534c1230ebd 0x543bb4a798c9e 0xa3414488ce9527) (w 0x2a6e3568b049533 0x1d7a295c3630a55 0x6c5494aa1803e 0xf4a551c01f1527)))) (q (q (q (w 0x7c3ac4ac180d6 0x185c17a4ac3802a 0x2b6e2bc8bf49597 0x2a8600a801b1541) (w 0x1daa565cacb0cd1 0x1daa57ac01d0026 0x59c0b2825d0146 0x28e57a81870302)) (q (w 0x54a57ac0af0191 0x59c12e406980d2 0x61c0c0809d15ef 0xdf412e4afb86ae) (w 0x2cc032437d86fe 0x1184550406583f2 0x6c5614aa188b6 0xdce1b9825c9587))) (q (q (w 0x97257ec5d30bf5 0x7ca582c3571482 0xafc4604b1f8512 0x286a59cc38d0726) (w 0x2ce41b0835511b6 0xdce1bb837291b7 0x97250dc5d70d11 0x24624b1c37d12c6)) (q (w 0xb5c1b849198d2a 0xdac6164b398e36 0x2d6e517838e96a7 0x77c0ff855d110d) (w 0x21ca5bac5970b2a 0x277c2b5487385aa 0x2e161368a9a96ff 0x1ec3cb4b898522))))) (q (q (q (q (w 0x2e462f0856a9717 0x2832577c08315dd 0x171c12e4a0d8b9e 0x2e6e3168c009727) (w 0x1572577c2c115dd 0x2daa2e9c5d303da 0x137400f4b6b8b56 0x1eec47f44dd899e)) (q (w 0x2ed60e783f49757 0x133e26784dd1525 0x29a226ec06f02a1 0x105a534c7d70252) (w 0x18842a54a938b9a 0x2ee603381508c43 0x16d25ddc5850c89 0x115c288458b8b16))) (q (q (w 0xdfc1944bbd8336 0x2f3e22f8520978b 0x243a5eac16902fd 0xed45494bd783de) (w 0x115e22b85fa9527 0x7125ecc0b101a1 0x99c14f42d185a2 0xf4a5f1c32d17bb)) (q (w 0x6e445a4bed88a6 0x2fc614b8272916b 0x295a5fac44907a9 0x16044234c0188a6) (w 0x6ec29c4c09907e 0xbf60cd82fc981b 0x7d411086ed12b1 0x303e25b8aa283eb)))) (q (q (q (w 0x2a3a609c5c31181 0x2dfc2b74c15874a 0x28ee1ba8a3a96ff 0x18425adc8c116b5) (w 0x170c12e45c18b82 0x2a4e0ef8a92983f 0x2e02610c37d0331 0x9f40be4b818aea)) (q (w 0x19fc32b8b9284fb 0x2f125c9c3570cf6 0x1c44ba4bc5840a 0x308e0da82f492eb) (w 0x5ca5e2c6351789 0x1c410f4173897a 0x280e24c8a02897b 0x225a082c4950209))) (q (q (w 0x197445e4897892e 0x26e009809a917b 0x23d25b5c59316d5 0x7b43a048f58b26) (w 0x30961b689268e83 0x267229ec1bb0a79 0x3c5a74397872e 0x19f42408545174a)) (q (w 0xc1c27283010c4e 0xe5a1b3c367022a 0x195c60f4397956e 0x15161ab867b0cfe) (w 0x267630f86270651 0x258a5d2c26d0bf1 0xbe252fc37d14be 0x5c42604c1f8372)))))))) (q (q (q (q (q (q (q (w 0x309e312867a82e3 0x2b0a617c2d905f1 0x23e2618c4d109c2 0x13945e34c358202) (w 0x30de01e8482978f 0x9ce1c782b904e5 0x1512507c363141d 0xbe261cc363154e)) (q (w 0x61a0fac1f505ae 0x662620c0990226 0x13e627c8c438162 0x2c40cc842d01a1) (w 0x17141d6854c988b 0x9ac13085fc988f 0xe345f883929893 0x136434b839386c6))) (q (q (w 0xa5e14b825c97e3 0x312e5a1842b0ae5 0x31361d781130901 0x2682627c0890191) (w 0x23ca628c52903a2 0xea60e0856d0752 0x30e2479c4090765 0x1394609cbc71826)) (q (w 0x20c4684c398d2a 0x315616b82f698a7 0x26da62bc1010eed 0x7c1cf49b78202) (w 0xec41d683f70036 0x28c6518848098b3 0x21fa62dc3a50fd5 0x5341ea487f8d4e)))) (q (q (q (w 0x317e38f83aa98bb 0xe82630c1e51195 0x11545604c6387ee 0x1a8c35e80f49583) (w 0x319606b86bd8016 0x319e1b781e1127d 0x2e62634c0ab0195 0x5400f83f7073e)) (q (w 0x1e7418d845f0036 0x1a4c25184d90a42 0x1d1e37e87468637 0x2d6a635c3730efd) (w 0x19ec33f86570b86 0x16ec5c0467b89ca 0x2e62636c86d16b7 0xb544ee4b998766))) (q (q (w 0x31c607e876498df 0x1fd2639c2d50b71 0x39c17647f58892 0x2fa263ac62b0902) (w 0xd8c4eb4c77894a 0x290e3128a4293af 0x2fb263cc283116d 0xe944a84c7b80f6)) (q (w 0x153446b848092a3 0xd8c33d87c891af 0x13844a9467b8fde 0xd7417f4c7d89a2) (w 0x2e6263fc1ab035e 0x2ed25ccc4d9007e 0x19544eb435d86ba 0x81c1e08572976b))))) (q (q (q (q (w 0x83c29043c18bca 0xd5a2f2c4d91732 0xdb437d4b998576 0x20604087769903) (w 0x151a15ec2bd04b9 0x79c12b4c838b46 0x173c0f389b8990b 0x321e0338c149373)) (q (w 0x177203ac075134d 0x22a4644c6870522 0x14a42c646158c2a 0x168c0d9854d0a9e) (w 0x295c2fe8221074a 0x1b62454c2af00fa 0x1a5440e46d98d52 0x31c60868c7094af))) (q (q (w 0x18162c985950c09 0xf4c1e680290755 0x187c31285728053 0x3cc07886b29917) (w 0x323e1da8560991b 0x324620684090a8d 0xca2649c695178d 0x1a5433d4c958276)) (q (w 0x31fe63f87de8cf7 0x282a08bc1170ee5 0x82464a4c9784c2 0x7fc31a810a992b) (w 0x7541d8854c8217 0x326e2d18bc69933 0x1bfa295c4e50a55 0x12842f24c9d8d5a)))) (q (q (q (w 0x303443e468f8d1e 0x22442288604981b 0x2e565ca831e8c0b 0x167264fc4950915) (w 0x1572650c8430266 0x2d4a651c5970b2a 0x177c53e4b53868e 0x147634f851c94fb)) (q (w 0x13bc1b8871b0ea1 0xf84121824707be 0x16542cc8689047e 0x2dd454242438a02) (w 0x1202123c7cf027e 0x229407783df89ca 0x141c28183a51316 0x1fc11f895b07a2))) (q (q (w 0x4fc12388191652 0x18dc11f84e90f9e 0x328412188710f62 0x2d7401f42439086) (w 0x166607986a8848f 0x146232fc1e10cbd 0x152238dc4f3099a 0xb1c12e47518a46)) (q (w 0x124427e83c4914b 0x233418a4a85891e 0xb5407880f30cbe 0x32860f689fa96eb) (w 0xf4a652c07b02a9 0x18aa596c153165a 0x19fa653c1af0362 0x2ed21b0c5c306c2)))))) (q (q (q (q (q (w 0x1e741fb4ca98d2e 0x1f6426c83630d56 0x882655c697092a 0x6ec03f89ad0506) (w 0x32a46558bf0995b 0x6ac5dc822c97e3 0x13dc3ea4bb9835a 0x32ae27b87c69953)) (q (w 0x32be215801b0789 0x7c1fb839f0fb1 0x1fee23087fb0036 0x1fec18d820f08d5) (w 0x27fc28d879d09e2 0x83e24e869709b2 0xc6e27685d50d19 0x1e760a08139073d))) (q (q (w 0x2f923fdc379118d 0x11ea1aac65706aa 0x308a463cc5909ae 0x13141f149ff8696) (w 0x124025855e97cb 0x122a611c5b702a6 0x130c3824cb18742 0x32d622a88a89967)) (q (w 0x61a227c44f1551 0x27641c64aa993b2 0x23a634d88e8996f 0x32e60d681b10add) (w 0x146265dc9a50eb1 0x136c23d4cbd89b6 0xff620083fc997f 0x33060d881ab0a91)))) (q (q (q (w 0x4cc5018b6f0921 0xf325b7c4990c6e 0xeca5aacb55076e 0x10944294cc3977e) (w 0x7bc1dc8560884b 0x24542ce879e998b 0x2d323cfc79f0026 0x2dac2fb4b4d89d2)) (q (w 0x332621583c4998f 0x18a665c3790f8d 0x17641db855b0c26 0x6c40d58996999b) (w 0x6c40d587e6932f 0x15cc1de894e8fcf 0x6b400c8013003a 0x4fc3e3494f8362))) (q (q (w 0x6bc00e8839199f 0x332c0d680190026 0x64009801d0ed6 0x3346084847c9997) (w 0x114424c850b0986 0xa241b686ac99a7 0x71418a83130dc2 0x17cc54780770296)) (q (w 0x71266ac26708a2 0x1ab4374873d0426 0x17dc38f8725050e 0xbc3f383ab0bfa) (w 0x99c66a83a50802 0x11443fe884f11ba 0x84e66582d50a5a 0x3bc0a68a4d0901))))) (q (q (q (q (w 0x84c60b87de8fcf 0x267c28584c30fce 0x6ac0d78cd30ee6 0x6400e801308a2) (w 0xed4491854c8427 0x293664e82b09247 0xd242fe85f7050e 0x175c14f4c178b4a)) (q (w 0x305c40483d715ca 0x213c46e8347037e 0x1f7a572c7fd0876 0x66c3f38ae50ea6) (w 0x142c2618cd30ee6 0x1144109875b133e 0x6400e80131996 0x1aae1b186aa8427))) (q (q (w 0xecc1f4865b0d22 0x125c009825908f6 0x1f7a3a9c62f194e 0xd1c4298717155a) (w 0x252c50c84c3098e 0x17c43fe87e90c96 0x4c00e875b0b4a 0x103c21482870032)) (q (w 0x1d6c2d285fd0bee 0x114400c8013003a 0x331a572c8090426 0x173c467836d06de) (w 0x64009801d0eda 0x15ca64ec8090fd2 0xfa42f485cb1246 0x18cc653865b07de)))) (q (q (q (w 0x2b9427584ed193a 0x6b40d5824d0bda 0x114412c82530362 0x542126c2131996) (w 0x1fc65d84e50fce 0x15e408c87730eb2 0x122c65c84930932 0x17b4319894f13be)) (q (w 0x311c274845104a6 0x84c12681b10356 0x96600c801d0026 0x1fe4380832d0de5) (w 0x52c1588c7f109e 0x2ef41ea85f3029a 0x10142d7840312aa 0x17ec3ee85f70e82))) (q (q (w 0x332c22887fd0fd2 0x13ac296824d0cba 0x173c3cf821309da 0x4c00e82590eda) (w 0x309447a42598032 0x14942e785d30bee 0x332c22887e90eda 0x9643ad84ed09d6)) (q (w 0x64009801d0426 0xdb41b788f48b5f 0x7ca491c6890bee 0x31fc377893f0092) (w 0x163c58583d30422 0x15cc2b583f9076a 0x17342eb8685129e 0x6c40d686391246))))))) (q (q (q (q (q (q (w 0x332c22887fd0fd2 0x9643ad84ed09d6 0x18cc65386490aa2 0x4c10985ed0b5e) (w 0x2b961268019003a 0x277c4a784e10ea5 0x2b9440284970916 0x93412c85af0c66)) (q (w 0x84c27482530bda 0x9362d189008427 0x243a12cc84f0eed 0xd2407985af81e2) (w 0x24d44fa89ff03ca 0x1ff43f48cad135a 0x1d4e16a807f0376 0x24ea28dc40b0a35))) (q (q (w 0x116c64f8c590c3e 0x2e341e68021076a 0x125427b847b074a 0x4c29d843f09b6) (w 0x84c3f78019003a 0x1ec60b8a188fd3 0x15cc1da875307a6 0x17dc2e787f70c66)) (q (w 0x6b43f4875b0b4a 0x192c4ea87fd0362 0x1fbc29d8b43087e 0x1ddc3cf87bd0426) (w 0x6400e80131646 0x17920d8c5ed04a6 0x1fca2f2c52d092a 0x202434b85e50fd2)))) (q (q (q (w 0x84c3f787bd0362 0xde419441b18f3e 0x245a109c637027e 0x1f1a2f2c14f0232) (w 0x6bc0d8876b0426 0x6400e8013035a 0x1a5e09f8a5e8363 0x1fa6317849b0915)) (q (w 0x173c0ef85730ed9 0x1dac3fc83170b9a 0xe8c2498119027e 0x241a3f9c1b10742) (w 0x1db23fbc49d025a 0x1f1c3f98bf30c66 0x124c274899e8ff3 0x29423fec1b10742))) (q (q (w 0x23dc346876d0b9a 0x241e0d883a10746 0xcdc13285d110a5 0x279c2fb82890c26) (w 0xcde2e782570bf6 0x6c41cf84c308f5 0x1fdc4a984510a16 0xfcc1f683a10f8e)) (q (w 0x13a424c81b107ce 0x253e24c848c8fef 0x6c41d089150fee 0x8445de82b08fef) (w 0x1bf42c6870105be 0x168c13285470de6 0x24f449185f70d72 0x1d5c1d185ed08a2))))) (q (q (q (q (w 0xfb41cf83f3072a 0x1db42e781b107ce 0xdb435cc4ed09d6 0x18dc3b5868306de) (w 0x18bc31987f70ee6 0x277c24a895293bf 0x6c41f383f307da 0x1ae465f895293bf)) (q (w 0xf9c1f983ed073e 0x1fdc3b9836f06da 0x18dc3b586330c5e 0x1ae60d889df0d06) (w 0xe7c1f987d912a5 0x277e3af83e707da 0x17dc19b84050a15 0x279c32889df08a2))) (q (q (w 0x1db42e786b91492 0x6c41ca87570c66 0x2ef427682de866f 0x24c446642df96be) (w 0x26e40f3807f0be6 0x1bf438082df0562 0x17dc13286f70de6 0x1ae62e78451127a)) (q (w 0x24c64a984f7193d 0xe841ca87570d72 0x6c41f383f307da 0xdb43fb8773066e) (w 0x24c24efc7c706de 0xf9c1f983ed0742 0x24c63e383370362 0x13ac2768b6b0cc9)))) (q (q (q (w 0x1394285875f0d06 0x5440a987e70986 0x1fdc3b98451072a 0x22ba341c36f06da) (w 0x278410e82ad005e 0xc2c187811d0236 0xe543ab836d0d06 0x1dcc03f8a8f0a5a)) (q (w 0x1c9c1dd46838fee 0xeac2d1871f1112 0x7d40d9802f0a9a 0x1ff428581470802) (w 0x124c19384e90eee 0x1d5c1d1811900a2 0x14b40d883a1073e 0x1dac228877300fe))) (q (q (w 0x130c5b6849283eb 0x54c3e387e7027e 0x1a0c3b581f502a2 0xe842288977151e) (w 0x1fc19b836b0362 0x124a0fac7f70ee6 0x2a540a881191956 0x1d6403f81f512a6)) (q (w 0xfb41d0839f0af2 0x1dcc0d883e707e6 0x7d62a883370fee 0x15bc2b482a10bd1) (w 0x13dc3f4858e8543 0xab45ba89588d07 0x1ddc0dd843b0436 0x1f1c34189530072)))))) (q (q (q (q (q (w 0x7ec3b5875906da 0xfcc1ca8757040a 0x1d6c3fb877307ce 0xfb419b82a103ea) (w 0x17b41d181b10742 0x51c3fe468383be 0x1fa616a83150232 0x3bc3f48a5b0eed)) (q (w 0x260412c47e98362 0x24c43f48389068e 0x1dac1058225044e 0xa843fb877306d6) (w 0x6c41d083ed066e 0x1a0c0ef85ed0746 0xa840fa858e844b 0x6c41d083ed066e))) (q (q (w 0x8940ff85ed0746 0x96624b847e844f 0x9bc32d86910715 0x2bc431589fd05fe) (w 0x1d7a17fc2e11302 0x26b43bb47e996d2 0x1d64113807f05fe 0x77c341822503fe)) (q (w 0x1fdc3b9836b07e6 0xcdc15081f50eb6 0xe8c0d883a107da 0x333c18f42258bda) (w 0xac2113c22506d6 0x1bcc37e870105be 0x24f416fc5f704ca 0x1d5c108893108a2)))) (q (q (q (w 0x17a414085cd072a 0x1dcc1b682250ae6 0xe841f683370fee 0x1dac2f683a30362) (w 0x26344ee42ff844e 0x2b5c1b582ff0eb2 0x7d43ad82250ae6 0xe841f683370542)) (q (w 0xb542f683a30362 0xb7a113c2270ed6 0x1dac228893d06da 0x1d5c01c87590216) (w 0x17a414085cd072a 0x89411387770ae6 0xe8c1d082a103ea 0x1fdc3b983370bda))) (q (q (w 0x24c40d883ed06d6 0x7d64ef876a8217 0x124c4ef8ccf0ed5 0x6c41d088c909d2) (w 0x42c3b685cf066e 0x8945f8875e844b 0x42c0fa876c844b 0xcdc1d08493199e)) (q (w 0x69c0fa42278362 0x13a427f825703be 0xfb41f98225044e 0x42e085876d0362) (w 0x1fa20d3c0af13b1 0x125c317810b114e 0x13a424b8cb083eb 0x7d60d8862f03ea))))) (q (q (q (q (w 0x1f1a112c49508f5 0x13a43fc42278fe6 0xb7e085875f114e 0x18cc3f942ff97e2) (w 0x13a42e787c70eda 0xcde085868b0d12 0x1d6c0d988f510b1 0x79c3ac835d07ea)) (q (w 0x18cc188876d03da 0x1f1c56387f30ed6 0xb7c1ad839509d2 0x185c08589090636) (w 0xbfc4a983370ca6 0x6c41f983ed07ce 0xb8407d876a85bf 0x18cc2b9862b03be))) (q (q (w 0x23dc346876d0b9a 0xe8c19b864905be 0x3ee0d8810b0742 0x12644a986b90ee5) (w 0x249c1ca8757092a 0x46424686130ba6 0x1dac34486170626 0x23dc27483a10c6e)) (q (w 0xfcc1f683e70b9e 0x42c319876d0362 0x163c2e388a285bf 0xde4102877f06ae) (w 0x24fc3b58907027e 0x17342b4857303be 0x1a343bb86490eda 0x13fc07d868b11ee)))) (q (q (q (w 0x13a4453875f0fb2 0xe841cf83a30bda 0x7d416f83f307da 0xb7c11381b10216) (w 0x3bc51340fb8216 0x7d61378a548217 0x552113c4f11791 0x1482063c153018e)) (q (w 0x1a9a137c69f08ca 0x150c23f42df81e2 0xcde18382ff977e 0xd762528cc31865) (w 0xfd622484c70a21 0x30da27fc3bd14f9 0x10c406440418082 0x13ec247452181a6))) (q (q (w 0x1a0e07888fe8a87 0x3162346c24b0bd1 0x25b424884b70866 0x10e424544338c66) (w 0x12323f4c6330ad2 0x3b221ac4350872 0x13c0a944398c4e 0x3c42cc47f380de)) (q (w 0x1fde03f8b2c8b33 0x134c00a47f989d2 0xef44f647fd89c6 0x133400a48af8c66) (w 0x2f3a020c04109ae 0x298459648f589ae 0x264a1e3c3c9078e 0xd2432f43c980de))))))))) (q (q (q (q (q (q (q (q (w 0x27fc07880f3120f 0xb5418a88dd126a 0x25661fd83aa9263 0x145a4c9c4f1091d) (w 0x31624d6c4590d32 0x134c23e49df89f6 0x27f6081847c93db 0x289e131826105f5)) (q (w 0x2a8a528c10917dd 0x12de25b842d0816 0x295622f8459099d 0x1dda52dc12d0f81) (w 0x2a8a52fc131024e 0x118c59f4a6189aa 0x170623185c094fb 0x32c254ac13f0f81))) (q (q (w 0x2b1e4b6813d026e 0x11ec01f8b4f178d 0x2b96348849709ca 0x15045e34af1906e) (w 0x125c272847b12ae 0x150657888370d22 0x2bc631b813f1479 0xf424afc43712bd)) (q (w 0x98442c4b238772 0x8ea2d4c5a91416 0xb6c32f4b4f8786 0xdb41b78a9a8cbf) (w 0x1a6c2c0863e96db 0xed4536882a97df 0x4f427d849118b2 0x29b60f387c109fa)))) (q (q (q (w 0x124460bc13d0f81 0x2f44536882d0786 0x11ec01f81010eee 0x29b631784c3162e) (w 0x13ac2768b6b10c5 0x1a241b7836d104a 0x253441985410c96 0x29b641a8a6d1066)) (q (w 0x191c2c089fb1055 0x79c41a8a6d0d36 0x27ec592885e93f7 0x214a4fdc8350aa2) (w 0x14e40db800708de 0x1cc43b785dd0b4a 0x15045a5882f104a 0x17f20dbc5d51056))) (q (q (w 0x24cc0034a6d855a 0x6dc30d83110d0a 0x175c2ea882f104a 0x20ac2d2845114da) (w 0x13ac28541b78a82 0x11442a081b7098a 0x20b451486411066 0xf4a0dbc83513f6)) (q (w 0x16942fe8451042e 0x6dc2a08a291056 0x20b4320883308a2 0x85e1da883513f6) (w 0x14da499c4e90915 0x142c261847b074a 0x85c2b985231266 0x16940db845103be))))) (q (q (q (q (w 0x18b42e686411066 0x27ec4168a291056 0x20ca0dbc8350a82 0x15042d289731456) (w 0x20ca10bca291056 0x6dc10b8b590f12 0x6de41a89fb105a 0x13a43e0813f091d)) (q (w 0x1594524882c842f 0xde418f86450922 0x150410b8a950f82 0x20d40db88230c62) (w 0x85c4748832842f 0x6de41a81b71046 0x1e2210bc13707d9 0x20ac2d28b9b10be))) (q (q (w 0x6dc40588350a82 0x18bc32245418bda 0x20d42a085658b0a 0x191a2a0c1b71016) (w 0x1504419869b0b0e 0x6de41a81b71016 0x65a2a0c26d16d9 0x5a4551458582d2)) (q (w 0x281c15d89d88c8f 0x125c0db493392ba 0x130c4a541b7906a 0x27ee31689e892e7) (w 0x20d40db89eb1051 0x18ac25f865a836f 0x16f460743438686 0x18842a78bc9175a)))) (q (q (q (w 0x3f452f81d70eee 0x126423f847b021a 0x18864638aa2897f 0x39c24784bb0c55) (w 0x3a431540e781c6 0x11f423f84b90866 0x39e294863301ce 0x27e2074c63309fd)) (q (w 0x1302219cc590b7a 0x316427d816f0872 0x12020b7c47908ea 0x192c33284c30202) (w 0x22f42a388370b46 0x17a412a82ec8873 0x12ec2b9823b0c56 0x18cc2b18bc90786))) (q (q (w 0x1ddc269803e85db 0xbb629480e705da 0x2a8c62c84e308f5 0x13f43e042ed85da) (w 0x18cc17683bd0916 0x28fc27286a085db 0x1f7c08c81510fce 0x2a3c1e387c108a2)) (q (w 0x202c4bb863300fe 0x125441488330c72 0x235a1e3c4990f46 0x29dc20685730d1a) (w 0x278225cc529019e 0x12e41538ad714f6 0x40408987770156 0x2a8c261809f0902)))))) (q (q (q (q (q (w 0x13a427d84fd0a16 0xe943e083c70926 0x25dc5478783076a 0x18e4405807f1152) (w 0x12643d185290c66 0xbb424a882908a2 0x29942b744b99066 0x15e42948633090a)) (q (w 0xfe44908aa28977 0x1c7c018802905d6 0x1bc2e686a30ad6 0x20941e985f700ee) (w 0x35441984510a5a 0x168c56d81cb076a 0x124c1de816f0a8e 0x12ec3e081370c66))) (q (q (w 0x12643d184951052 0xbb45108c510eee 0xc625c85790a52 0x5be3e0813702dd) (w 0x17b42a8852d0872 0x2884628877701d2 0xbb629480310aea 0xbb40738c590871)) (q (w 0x3a42f685510a5a 0x15d45108c510eee 0x11fa176c5290062 0x126407e80e718b2) (w 0x39e0b780e68873 0x75c2de854b1546 0x15d4074852912de 0x5be00882ed0062)))) (q (q (q (w 0x16fc2a380e718b1 0x15d4074852902de 0xf424040e78062 0x16fc4a581d70986) (w 0x27e42a588370b46 0x14a42a8852d117a 0x1bda0b7c5750bda 0x3094395826115ce)) (q (w 0xeec10f821d1046 0x107c0ef82090b9a 0xf442f98a530ad2 0x1ddc02283c300fe) (w 0x20bc0b783a50762 0x15d429486330aa2 0xc4176880b01ce 0x10e459783f281cf))) (q (q (w 0x1f7c1d88c5914be 0x16fc25f416f8c66 0x5ba21cc57513f2 0x39c3d184390932) (w 0xc42ba80e905da 0x30416e88ca8063 0x54441181e7062a 0x1f7c41281190f3a)) (q (w 0xf441da83b9091a 0x124a073c07f074a 0x1aa20b7c13f0c6e 0x228a176c07700de) (w 0x10e633886730cea 0x66c3c18a0f0f81 0x12e641487df0f46 0x12ee21584b7148e))))) (q (q (q (q (w 0x20cc42f89231055 0x19e42e185c70c2e 0x5e41b588c10622 0x202c0c9819903ce) (w 0x209425c88db025a 0x10c420e843f0fbe 0x20b430f84b70a02 0x5e631b88230c66)) (q (w 0x2304064809b0101 0x66419f816502ee 0x12dc3ef812d0326 0x2b9c35c40818862) (w 0x17ec15380810f46 0x20cc04a885f184a 0x20b441181790d2a 0x20bc41286330c6e))) (q (q (w 0x12ea040c501087e 0x142c27580810872 0x1404261843f0a22 0x20426f88288103) (w 0x2062058a610f82 0x65a04dc13f0329 0x14820bcc389034e 0xfb416480990112)) (q (w 0x124c09e8137078e 0x119c58d80950916 0x18cc20584b70fbe 0x144c45784ce834f) (w 0x69e3e0840b034e 0x66c3d1433f94aa 0x10ac55a8a470f06 0x14443e084d31546)))) (q (q (q (w 0x102c25b84c3087e 0x18cc19f8829034e 0x11742698aa2834f 0x102c0cd8783067f) (w 0xf1e261843f0a22 0x253a19fc40b067d 0x11a421587c1025a 0x14041e387a3067e)) (q (w 0x20a219fc40b096e 0x17ea19fc33f14aa 0x217c5f983471852 0x130c21f85151236) (w 0x69c416833f1066 0x208a1e3c081106e 0x246c4808bf30a82 0x2c6c24586370863))) (q (q (w 0x130c21f882f078e 0xcfc419840b096e 0x20441b81a7105a 0x1f040b78430878f) (w 0x20cc1e385131636 0x130c21f882f067e 0x20441b840b096e 0x2060db81a7105a)) (q (w 0x69e31784970915 0x19b45a8433f8856 0x13ec27e8aa2878f 0x10c609b87768817) (w 0x123218cc3190925 0x302a21cc12d0816 0x13b4567446987ca 0x12e620587c0896f))))))) (q (q (q (q (q (q (w 0x1a2a074c57501d1 0x109c1e644bb9912 0x12fe27684410d0e 0xf341ea804b0775) (w 0x13b4220850a899f 0x19945c488c889bf 0x192c453891b065a 0x12c406d870a89ff)) (q (w 0x113c61288528a27 0x173c29285a90ba6 0x15061e18bc28a2b 0x32141308ae7116d) (w 0x150441686a50702 0x123427483d716be 0x1fc41787c1027a 0xb2423180d08ac7))) (q (q (w 0x314c0ef82571066 0x2d7c3c180ab0106 0x1504274840b105a 0x202c3e0813d091a) (w 0x102c48842578ac6 0x1e0c06884631546 0x274460456396be 0x15ce3ef80c90332)) (q (w 0x1f042b98c7b0f05 0x16402e83b509d2 0x158c3e0457380c2 0x1741df82cb0ae6) (w 0x1ae22b1c06100b2 0x208c2b08c250f76 0x217c22887c111de 0x20bc41285631066)))) (q (q (q (w 0x158e1e1882d076a 0x20cc3c182cf01a1 0xf4c4bb843f08a6 0xed42b1880b00fe) (w 0xc922b1c05900ba 0xc9631b82e90272 0x1dda2b9c10d14fd 0xf442b983a51836)) (q (w 0x102c21c87ed076a 0x1f0427180670932 0x34a21cc49919a2 0x10e447645c3859e) (w 0x6da21cc49914b6 0x44c62b41b78c72 0x2ec407183a08ba7 0x12e2071c1a717a2))) (q (q (w 0x4f421844b989c6 0x5b60b68aba8863 0x11f22f4c2670a7d 0x139441b44b98972) (w 0x12342b183c48cb7 0x18343e08431086a 0x10d641482cd0b06 0x16ac27582850c79)) (q (w 0x217c524893d17e6 0x168c13684351066 0x1e0c32d891b1296 0x39c35b84df1016) (w 0x209401883b1105a 0x20d421c87a3105e 0x20426183a5036e 0xec2e140e79052))))) (q (q (q (q (w 0x1adc1d98783006e 0x192c4c78833074a 0x204073865b1056 0x10e43d188290986) (w 0x39e23f847d0972 0x39a0dbc3f10d11 0x2edc1e640e789b6 0x2efc073847c886b)) (q (w 0x174c2b1825681cf 0x95e21c87a301ce 0x12e639887190e95 0x18dc24885630ba5) (w 0x1e8c07382571046 0x1f0212bc8290872 0x95c3ec84090a76 0x170e34f88f48ac7))) (q (q (w 0x29244c785d10f25 0x20bc41285c31066 0x20b4292850107f2 0x20dc325882b0a82) (w 0xf9412b86210ac6 0x95e07385d307d2 0x39c12b8c170ba5 0xfa6269893a84af)) (q (w 0x2e8c1df85639546 0x1f04205813d091a 0x39e12b80e70ba6 0x64a12bcb570919) (w 0x2ac577806515ee 0xdec0cc4065827a 0x120447e89d9015e 0x17462e980e70fbe)))) (q (q (q (w 0x5fc16481890191 0x174c2e884310132 0x2f62032c7df00ca 0x2042698aa30592) (w 0x1adc3c187c100ca 0xf341da83d500ce 0x125441485f31016 0x183607384390f46)) (q (w 0x192310c4d317a9 0x2c406580810856 0x1e0c03386211546 0x10e43d187c100f6) (w 0x1ddc1df80648c7b 0x2c40c9816502ee 0x1e0c04c843100ce 0x5de21c87a300f6))) (q (q (w 0x5dc55184d30901 0x18341d287c10c7a 0xefc323819282ef 0x174c032813d0156) (w 0x1ec3c1817708ee 0x10e43d187c100ce 0x313c3bb417781ce 0x5944608aef013a)) (q (w 0x2a8c05881930332 0x124c164861f07d2 0x66c08c83b50f06 0x5dc0aa815107a6) (w 0x10e43d187c10fbe 0x5de07384951052 0x23341b5846f0ded 0xbc13087410332)))))) (q (q (q (q (q (w 0x79c35283810162 0x18cc1f4882d1546 0x5bc24988230c3e 0x5441da87830232) (w 0x202c03f895b05fa 0x20943e0860d02ee 0x20a421c87a3105e 0x27da0bbc0e7092a)) (q (w 0x59c51788c1013a 0x2c424481930332 0x26403380ca88df 0x32e08c843102a2) (w 0x2b8c23bcb3f1149 0x59c1df87770132 0x32c0c9849302ca 0x1e8c3ef80b108de))) (q (q (w 0x64a306c0e70872 0x27431040cb8196 0x2ac05785d304ba 0x5a41f486590196) (w 0x1e8c3ef860d1546 0x1144419843f0872 0x20a40bb84530f06 0x32e3e080e7092a)) (q (w 0x26431085211545 0x10c404480ef0592 0x2f820bbc0cb0f82 0x2b1463043e98336) (w 0x27dc1c2460d862e 0x65c0b38a1d146e 0x2a8c058860d06d6 0x202c04c8621147e)))) (q (q (q (w 0x8c1f4878302ee 0x1f040b784311046 0x1f7c4128119090e 0x32c07784390f46) (w 0x39c24b84951052 0x654058864682ef 0x20406743858332 0xd7c0be81870316)) (q (w 0xdd44608a1d013a 0x1e0c3ef87c1070a 0x20a4077817707d2 0x10e43d180e7092a) (w 0x14406340818196 0x10c622986b707a6 0x11041b589090e69 0x1f041e986c1070a))) (q (q (w 0x2094000805101ee 0x3de06b8149105e 0x187c3e0846f0ac5 0x2a3c1da88330926) (w 0x1e0c07b80c707a2 0x5240a386070862 0x209406581770102 0x20a421c87a30fbe)) (q (w 0x2daa040c0e7092a 0x23241e98833084e 0x1424262846307ae 0x199c06788230a0a) (w 0x2bc34b864b1236 0xd7c50e88370502 0x59c1a3836313b2 0x54c0bf81870f82))))) (q (q (q (q (w 0x31e04f87df104a 0x32e21c81550f45 0x5943bb83af0901 0x174c04f84e302fe) (w 0x2041e187c101ef 0x64c0b38a1c82ef 0x17402c87c10192 0x1f7c2438177078a)) (q (w 0x20404f83e501ce 0xc6c28a87dc82ef 0x20cc42f845117e6 0x2424416882f104a) (w 0x118c23b80ce870b 0x6640b3836b070a 0x1f7c09e80ab0326 0x202a0c9c09f07f2))) (q (q (w 0x31c033807f00ca 0x64c2e985d10232 0x10e43d1816f1046 0x138c07384951052) (w 0x3da032c1770102 0x1943198493027a 0x19604081770f82 0x14442618a870d6d)) (q (w 0x1ec22980cb01de 0x1e8c03287830336 0x39c24a88290872 0x61c59f89d880cb) (w 0x2063ef85d3013e 0x204063c0ab019d 0x130c167809f0103 0x13a43d18b5f0f06)))) (q (q (q (w 0x1943e0840b0872 0x20a42288833087e 0x20da065c0e7092a 0x20cc06584ff034a) (w 0x1254414882f08a2 0x1f0420584e901ce 0xb3c04040cb80ca 0x25e2040c09f08c6)) (q (w 0x3de15c8a1d13b2 0x3dc0c1818f0711 0x20b20c9c7df02ef 0x2864524882b0062) (w 0xd1c1b188370c96 0x27c04088330326 0x102c065850b0986 0x13a45af87830f82))) (q (q (w 0x125441a882900ca 0x10e43d180e7092e 0x1961d884808063 0x125c01f80e3162d) (w 0x32e473847c8103 0x572073c0f305bd 0x9c414b4193825a 0x297424841a58676)) (q (w 0x9c46e4271975a 0x18ea14bc9a701e6 0x54215cca1d06ea 0xa8c19442df930e) (w 0x44631a82050222 0xca62ff86010a2d 0x211219dc0fb0ec9 0x200a1c2c6350786)))))))) (q (q (q (q (q (q (q (w 0x138433e41b18362 0x109e31a8c948817 0xdce1b9898112f9 0x28d2218c13f0fa5) (w 0x4fc3df44398282 0x11de62c854688df 0x145626684d71585 0x2e12081c103022d)) (q (w 0x2c7c18a4117865a 0xffc61545638626 0x23222e8c3fd1296 0x59c0cb45d38522) (w 0x180626c8c7c8bff 0x2bc2306c63116d1 0xbac0b6463189ee 0x40e087810282db))) (q (q (w 0xd5231dc13f0ff5 0x18dc35a435586ea 0xdce1bb837286eb 0x1fa231ec6950a89) (w 0x18cc5634647877a 0xc76097831c8cb7 0xcfa04dc3790135 0x164c08b433f885a)) (q (w 0x10b62ca8746822f 0x12e21aec10f06b9 0x84465a44b9847e 0x19ce00a833a8ce3) (w 0x16d233ac16902ca 0x24d2346c94b183a 0x1ad61a5891d04d6 0x1ae632684a90cd1)))) (q (q (q (w 0x1b06197832d0625 0x276438cc09d0305 0x2e3a3a3c37b1182 0x40423e46938d26) (w 0x13dc28d8a108e97 0x1d9631b88408a37 0x66421e82a30bcd 0x1462151c13d077e)) (q (w 0x23222f3c45b09ea 0x20e2210c4230842 0xd5c45144238282 0x9b42d58b088eef) (w 0x1e0e33486650d82 0x158614482910ac1 0x1e4e1e9895907a1 0x223a3d1c4f31429))) (q (q (w 0x22fc47243838706 0x5a45ff47c18a02 0x1f7e0cd87988fbb 0x29a21aeca2906b9) (w 0x56c3f4c15f0ae6 0x6da3f6c499021e 0x120a3fdc5251002 0xb1c15e4803875e)) (q (w 0x202e30d8ad4857b 0x192c4a581170cd1 0x208e04e89be822f 0x10b2232c4650a31) (w 0x209626f891b124a 0x131c28583ff0cc9 0x20ae58588c89053 0x29b2416c1e70e79))))) (q (q (q (q (w 0x13ac5b5482f8b5a 0x137608e84dc9067 0x17dc2fd82651499 0x20de2008968906b) (w 0x2dea422c6510975 0x285a42fc5290aea 0x178451948a5892a 0xb6c1b68338917b)) (q (w 0x3dc57a48c78ca6 0x134c4e848cb93b2 0x5d45b389d891af 0x236e41b885282eb) (w 0x17fa472c37b13b1 0x17fe50e82c31182 0xcea066c0990199 0x28344f348e78a82))) (q (q (w 0x23be26b880291db 0x197a47ec1310a81 0xd6c018465f85ba 0x1e603c88b69223) (w 0x248e08981010675 0x994633873d00f1 0x76c637821d0b26 0x1e60f381bb0d02)) (q (w 0x8720edc8cd1625 0x47445a88dd0292 0x24fc639836d0236 0x13cc3ee468183ce) (w 0x7b43a0829289e7 0x7b61b7828b0bb6 0xa4a3eec2971199 0xd24586429395ce)))) (q (q (q (w 0x24c60dd89309277 0xc4c360828917b9 0x2544241494f862a 0x2f5a4a8c4c30cc6) (w 0xb5445d83150512 0xa5614a8cb692d3 0xcea4b7c4fd02dd 0xc7a4bcc1410272)) (q (w 0x24724bec05700aa 0x25c01849a78b46 0x247413582fa812f 0x276452049bf8696) (w 0x1ee215dc2bb145e 0x26c448d47ed8fda 0x131c3ff49b1914e 0x265637989948fff))) (q (q (w 0xeb42e549d1914e 0x152413d827c8b97 0x125c514427584ea 0x70e07981c284f7) (w 0x9f617b80f10e89 0x3ea503c7c110f1 0x1df2506cc41136e 0x1df624b857f0aa2)) (q (w 0x27cc3d480ef12a1 0x4f42a049518376 0x1d2c234876b141f 0x20401f847b0766) (w 0x20fc0d889910986 0x212a50ac27b108e 0x18b43218a150d22 0x190e31689e9092e)))))) (q (q (q (q (q (w 0x28d2250c4a114e5 0x234c475833b0276 0xb840d881a91302 0x6a625086428277) (w 0x239a1bbc37714cd 0x239e01f84a192f2 0x27a624b84e5186a 0x25e425082e906a1)) (q (w 0x125c5d68b3286a3 0x260c1a8803f0862 0x10c6321862d092e 0x124a50ac4e5162d) (w 0xf4a50bc3bd09fa 0x286603f850f169a 0x142c274846f1761 0xd44228803f0986))) (q (q (w 0x1242237c4971306 0x11ba4dac31f136a 0x11be21886430efa 0x2ec45d6824706a1) (w 0x26d2123c62d1306 0x91c09f862d06f2 0x91e0d48643092e 0x260201cc0390061)) (q (w 0xd4617088d306ee 0x1694544849712a1 0xd440188b870fae 0x91c09f81b112f2) (w 0x1f2c218846f0c86 0x190c13d8247027e 0xd464a88a88848f 0x4ec3e443778b4a)))) (q (q (q (w 0x6ec5438a1e8277 0x1ea426180ef1026 0xc440981bb13e6 0x16943be86430276) (w 0x9ec123886d0862 0x27a443c413b8352 0x6a412386430276 0x6a608083a08277)) (q (w 0xfa123cb7d0275 0xef420b44318ffa 0x1a6c12344178bbe 0x4d43ac413b8276) (w 0x125c23d42478f7e 0xc408a83d888df 0x190e2188ae88bbf 0x1df600a87fd1005))) (q (q (w 0x206a2bfc57f1305 0x1a9c59347a993aa 0x206e09687c89007 0x3042469c1310675) (w 0x273c3d549518d3a 0x23ec5cb495192a2 0xd4440948fb90ea 0x43c54049818b4a)) (q (w 0x12944c0803106ba 0x23ec4fd87ab10da 0x18b44a8857b0aee 0x15dc347410f8afe) (w 0x281c51c87ab12a2 0xc5a087c62d021e 0xc2407583130cbe 0x2314259833886bb))))) (q (q (q (q (w 0x25b2259c429085a 0x23f41cf457791a6 0x2c5c237803f01fa 0x3ac1a589068af7) (w 0x25b232fc2f50612 0x2a222bbc577024e 0x268c018468f931a 0x1a3e3e987bf0d1e)) (q (w 0x3bc1ad884f0061 0x4b41c4815b068e 0x2d642bf813b0d1e 0x1aec2bb468f893e) (w 0x26422bbc12d144a 0x15ee3e9857b0986 0x2d640d8836b0aee 0x127c2bd4577893e))) (q (q (w 0x3f407d457b8362 0xa9c2288b188d77 0x234c5078c7091a7 0x1a3c2bd812d02b6) (w 0x43c24f8b590aee 0x15de0968af8821f 0x283c51286bb02b5 0x43c44087cb025a)) (q (w 0x43e24f8b591452 0x15ee47881090fd1 0x43e63b849f021e 0xcda1a8c3510061) (w 0xf62347c35b022a 0x1e6c507810305fe 0xd4408784971306 0x1e843da85a5092e)))) (q (q (q (w 0x69a17fc57f021e 0x2b920d3c3bd09fa 0xbfc08787b90a5a 0xbfc13d87ac85ff) (w 0xc2087c641021e 0x41c01842ff8602 0xc06568850e820f 0x19121a8c01b0ce5)) (q (w 0xf66018862d0d1e 0x11aa1a8c01f06a1 0x3c33a817f0132 0x15fe328841888d7) (w 0xf62320c4290831 0xbb458943d9892e 0x19d62ea8b6a8ce7 0x135626a84e706a1))) (q (q (w 0x552273c4c312a9 0x2c4c1eb468f8336 0x1304072839e8d77 0xc52072c47b007e) (w 0x50a260c2d50cbe 0x3c2188bad034e 0x4ec184862d0022 0x3e24b810f028a)) (q (w 0x22ea087c69b1265 0x1efa0d3c007119a 0xcec50787cb13ea 0x6a220dc0ef0836) (w 0x18b4574841b0786 0x2e6c09d83d905aa 0x9ec24b8b590362 0xdbc50d400f801e))))))) (q (q (q (w 0x6a637a8c5e8277 0x27fc4278b750ded 0x6c616a830901d6 0x123a13dc4f70f95) (w 0x18bc4f743d9826e 0xa9c36787808837 0x43c4ae8a3f103a 0x1efc00788170fb6)) (q (w 0xaf457144318d3a 0x1e044c38bec8c5b 0x5c627d81708cbf 0x1b3e40b88631039) (w 0x43e3df87db021d 0x25aa3f4cc5908f5 0x1a241b588210d22 0x207400788170b9e))) (q (w 0x16ac0144863821e 0xd6c51d48d38b4a 0x23ee1b58bf286b7 0x24da483c4e308dd) (w 0xcbc1970bfe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,262470492037476332793527459884),(5,548888),(6,1805979735667294212),(7,2040039),(10,119860593524869),(11,1121522765549191315),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(20,1459221260218761286),(24,1474612),(28,1026874044844417049),(31,14765719685),(32,1013428677239939205),(38,1026941673937477800),(47,103913848496181),(49,67077122302031),(50,125908846542981),(52,144128933447737351),(54,463893304023654407),(58,238713322386694149),(60,33853723433382603550695449),(64,136904097628322),(67,990900232534524037),(70,218259904036963),(73,92369178460297),(74,131956429430928),(75,1499188),(77,122058072907930),(81,544750443514487765113372721206),(84,2271899778577775274351287710793772),(91,8191178614875393171481),(96,22542538678277),(99,7674638255618497020039),(101,120956212150296),(102,7674638247921714266245),(113,1121518363878793348),(114,619037123143232548877483810950),(115,14499438108649850052614),(116,132506655170767),(117,1491011),(123,8117364618637360636044),(124,224307217989731),(125,80273342496881),(127,213861857525859),(129,99515802632216),(130,16980385925),(131,10268876852),(133,118760409899029),(135,136905372270632),(136,70126220964835477874401430),(139,563000535184474158),(146,8191250689517163823239),(154,12282224787),(157,67077793046575),(171,55531914371117),(182,102815008718995),(183,122059079737503),(184,1126020867820052639),(185,1004404982089474194),(186,57430950030625308885000333),(187,67405731857673809751580812),(188,67102393544082534356435089),(189,8154397711225463095432),(201,118757927362696),(203,549712178268943857980600885390),(208,216060880781411),(209,138554573168781),(210,105016045478050),(211,540386012767004436061959500146137010216964),(212,262473514794756239832709087236),(216,2535563661880814667870792604524569),(219,549499634591744047),(222,108312969494662),(225,2150158270771006118239077379776518),(226,10773348923201055662084),(227,88255274414892394825711620),(235,810742502202318980),(236,1026919682631073957),(237,2150175607069490846926199471661060),(238,1026919682362613892),(246,56628540227631),(248,262460819745340580137078677510),(249,10847144907794660253702),(250,1031448572636569773),(261,819750800968704134),(262,1035923583082487942),(263,16980385945),(265,100617260679327),(267,7637681717076697333892),(268,67076719501344),(273,2150190453584401461496005454520324),(274,15101296836),(275,1108009218089877639),(276,855780689780817940),(277,2435078316766309433348),(281,436900846270357521),(285,118760544854151),(287,876638),(289,876598),(290,67627347927078),(291,824251099779203112),(292,1806001728584532012),(294,130299712036944),(296,68723436593188),(299,999917874599034948),(300,16711712916),(301,262474118076930293647676858374),(302,102266259734690),(311,1085491220020134033),(312,1108011966667079817),(313,77380587498733948458254481),(314,8560320698772324827284),(315,108313439240333),(317,125359426887780),(318,2028404386586195586886435954958342),(325,30239925592079),(327,15101263893),(329,4058562949632722518030),(330,1153025970493735062),(331,247727118711201797),(335,4575269945379467411500),(336,74357793388417197140459718),(337,594280740282901604388784160903),(341,123709823778975),(347,16980385940),(348,6530877072654057218190),(349,8892321532763677384852),(350,1085469776657268881),(360,262473513614020486333089488900),(367,756683903913345044),(370,1108012516825620615),(374,1787965337627672585),(382,436871705521192977),(383,103366039601204),(384,2515281263461018213571061480964128),(396,9076797992246309183655),(397,62128917176382),(398,118759537975431),(399,104465886920854),(400,3320787768321882767364),(402,12282282131),(403,1107989974220185750),(404,72846599242925462586622168),(410,20771337619641134942900394858547036164),(411,1049457473051074708),(413,131951194325124),(414,307042076661112988414421516332),(415,16711819471),(416,100067639189659),(417,1135042361195643035),(418,8523179470862012244102),(424,131956026753228),(426,1139513522008613011),(427,139100905914530),(428,135254830006295),(429,137451504312479),(430,32038821863774984626946052),(432,1153060609002799277),(435,2072757),(441,1031429330310701218),(442,855784546461073567),(443,7969556451925133008937),(446,860288145685758111),(448,463901001410486280),(449,76170812696472137985499161),(450,1044962122311065735),(451,1787985132394176518),(457,140754468700322),(458,80273342496835),(459,123314603001751481291939888),(461,9076622340864584368191),(463,887298196832829572),(464,896305396087570564),(465,124804368744580),(468,55528894136325),(469,1459221259950268420),(473,125358017388676),(477,1468229558850871302),(480,9076838540037728886919),(482,126457663250566),(483,463924641380319239),(484,30238717452295),(487,109406776229896),(491,6308716599),(492,1108007568620642451),(495,16980148372),(497,15053020595190753755202),(499,923326993851793540),(500,53327991848977),(501,77682376290318932411269256),(502,932334193106534532),(504,56631426015279),(505,986377388634980484),(506,68725986926624),(507,119860593524899),(510,6241755206),(515,454917444944371744),(517,1139548160517578940),(519,68726255132717),(523,1085495069048955046),(524,32040076422541273222185026),(525,1121520016971989190),(528,8389271631),(529,855784546461073543),(530,2150170653798176453410861072367660),(531,8523251546600273862791),(534,33854018585804027250196524),(536,136904298528808),(537,8892371100950639263949),(538,8302034753247349620804),(540,127005875388551),(541,454893802491289620),(546,123314603042287727034376258),(547,7181475876),(551,508967237811183693),(555,508967237542346769),(562,8892344075504718643345),(564,123160269267102),(565,594277717488728213050876919941),(566,463926291520200745),(567,16711909572),(569,213861052080146),(571,8707908163813708087502),(592,8855477605654045278340),(598,441403896880578610),(599,32040076413527476763377691),(601,11145198977482237719080861914699655123074667626540),(602,53332622827552),(603,307041169856090339245696843842),(604,309513422898871268334912380982),(605,13503566162689428013134),(606,26391030841351),(607,67076719501380),(608,2535563660369472862852026797801476),(612,32040076413534073967444034),(615,1468229558985146436),(618,139104328851662),(622,30238247649287),(623,6510313551),(627,121503618965536),(633,137454054760607),(636,8301967182756440096913),(639,563008233846571060),(649,32040039475003333070569493),(650,1013431426019033128),(653,1153045214162165919),(654,1085491220154384592),(655,277330607363507519032045912080),(656,932341889620869256),(659,83572547723273),(661,1153060608935755924),(664,37782953708079925550268453),(669,15101198495),(670,463926290647785513),(672,127008089751687),(673,1108005919353200790),(674,9445872508950931685538),(688,56629546967087),(689,88859811125191751070040070),(690,136904567357609),(691,508950742452011053),(694,454892702778163205),(696,77380587593332631719485585),(697,118757524578437),(699,972891332254359705),(701,138552961867900),(703,37178380095291269812158530),(706,999919526551478414),(709,277331515939669825596911108140),(712,8389255239),(716,14647012061239526465542),(717,14765719573),(718,1253526),(719,9335115471767988977758),(720,68726724984891),(724,62129320009773),(727,17613609726801040847736056702350442500),(730,13429734148748914294828),(731,56631627014151),(732,463901001544704022),(736,77380587593332631518183569),(737,132506252411085),(740,131957302001805),(741,9298240007367680368812),(744,8389238854),(745,68725785485359),(750,13503521126143398363182),(751,1343540),(754,734116428223029268),(755,1013430876934627473),(756,486444289657118765),(757,131407076245678),(760,68726725271643),(761,43985028849689),(767,8191151594932198842510),(768,139103053660256),(770,16107004001),(771,53331481591816),(774,139104932790455),(775,283753167957860360),(778,13503521121195059208270),(780,62129185644621),(784,120407194763404),(790,72845455315074671814230149),(792,15100993695),(797,12282380447),(798,1139543211641258146),(800,33551602636447383093346370),(801,125358822768788),(803,1044962122311336143),(813,8523395679929217835140),(815,6198754580443762589721),(816,1153024870982221999),(821,68726725247036),(822,56631425687559),(824,9150666050372171538449),(825,262472608284849956898157510665),(826,309519166071417308204323258414),(827,14497120409),(829,139104395984992),(832,32040334546334672830668825),(833,16948995716527066676862577939511820292),(838,901258132033129809413424119861),(839,436862909092601864),(841,1139543212715417788),(843,8191178622027722645649),(849,1751936540138848260),(850,463901000940683289),(851,1769950938648330244),(852,1787965337157812228),(853,140754468577477),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,68723168157741),(859,53330877554705),(860,68725852823612),(861,119687567288482864447316023),(862,108097937136992260),(863,6510207008),(864,33539064520726),(866,3318037),(867,3186967),(869,3252503),(870,119687567288490561699856416),(871,8855473075661105274920),(872,3350807),(876,1301576577401798660),(878,3318049),(879,3350817),(881,3219749),(882,3252517),(883,2662693),(884,3350821),(886,3252519),(888,3350823),(889,1769972931565568044),(890,14352044320389790793794),(891,1783483730447679532),(892,14499618272979467206722),(893,1819512527466643500),(894,1842030525603495980),(898,14765555893),(900,3350833),(901,32039855007562595975053330),(903,4612194981816908029993),(905,3350845),(907,68726724976693),(908,990895283725615249),(909,1013430327178821791),(910,4575269945379467436078),(912,3252549),(913,3318085),(915,3187015),(917,3252551),(918,3318087),(920,14942340130748496445506),(921,218259098591250),(922,14610298737421724516418),(923,219908366032914),(924,224306412544018),(925,140754200363161),(926,33539064520742),(927,495452588020785190),(928,56628540219439),(929,118753631723543),(930,2028404386586195586886435954900998),(931,8117427669032143896721),(933,14765719699),(934,3318111),(935,131951059804241),(936,1062977070777532515),(937,49268339290208368748470297),(938,3285359),(939,80273342496875),(940,756685010740740136),(941,1026900988382969956),(943,1134987379439861884),(946,135805121904694),(949,819735405523927094),(950,1035908187637710950),(953,684627416702812184),(954,1008886589873487968),(955,1139548160517324962),(958,981903479848206469),(959,1040435979809554582),(961,170161456479579708008330961684668638199830),(963,463904850171043881),(964,62129789829217),(969,1459221259547115524),(974,887309742778802308),(975,1335320),(977,1153045214363582623),(979,53332421533776),(980,170161456479584663999728471862468642512942),(985,14905446623357811671084),(989,62127776063527),(992,16711950460),(995,86871217586308),(1000,441397847553171506),(1004,16980385988),(1006,119988322814696793961603095),(1007,9297807599672186118169),(1008,219908701577234),(1010,103912238358629),(1011,990835900701417493),(1012,1031445275578400974),(1013,454900949786730537),(1014,138550612819992),(1016,1040455223477526675),(1017,21442624430087),(1018,55531847393350),(1019,9076797927365592481817),(1020,9076225970212916428825),(1021,2474709017822294281570707713679404),(1022,14832746629),(1023,309518561313305554164122075180),(1024,33551491928950896100589612),(1025,30830486412040401280090116),(1027,2150098844208105591415721020260358),(1029,463909248217538601),(1032,2150190453584585897409895756611588),(1037,123155571204192),(1041,1085481871016599694),(1042,2535578532576713795172827237040172),(1043,1117012568181407864),(1044,563017030140936269),(1045,122408351417453870964113474),(1046,463904300683681833),(1047,563012081197359145),(1048,824241202765029470),(1049,2535581007852144979669328259924014),(1050,279807698249605407915045617680),(1051,68727664648261),(1052,855784546461073558),(1053,2435213424755130548228),(1058,13503521121195059273806),(1063,32989040254996),(1064,1777731),(1065,262470492037476332793191841836),(1067,756688860038086696),(1068,59380540940324),(1069,1107986125593870486),(1070,140754468454576),(1071,1085494519158710445),(1073,1121488674514485288),(1075,1116972980930379896),(1077,62129655119889),(1081,58829375463477),(1087,2068969203979667413389927084244996),(1092,62129655373895),(1097,222657547345936),(1099,136904634515662),(1101,2150158270771006118243477641109550),(1105,139105000063164),(1106,17181712603),(1107,8389378110),(1108,614090803484090946724596883473),(1109,113260906135695),(1110,62129789599789),(1111,127008694272207),(1112,490917101146767368),(1113,67077793439806),(1114,2150098843603716500108249126813702),(1115,33853833920188962826453008),(1116,8301953676907440758934),(1117,34088551882774),(1118,596756921412191515098672783505),(1119,141303955292256),(1120,105014904504479),(1121,60480052568134),(1122,2271904730338006202848682145497134),(1123,32989308706842),(1124,8389509214),(1125,66497893677735027359711368),(1126,14647012062339038109700),(1127,8389509182),(1128,59847953106111429574983815),(1129,11954053171846933250118),(1130,135802303979668),(1131,120409141010580),(1132,563017031214809165),(1133,20771662150581448055358514477337526316),(1134,30240126828564),(1135,30240126607365),(1136,144296838723706290810476723457673614475268),(1137,756686660008181800),(1138,105016045355167),(1139,8855477607855283429522),(1140,136905372663991),(1141,12617949331),(1142,62129319952454),(1143,1013428677172691077),(1144,14496768150),(1145,125358352932996),(1146,1153054010859258061),(1147,62129319952446),(1148,16980312212),(1149,105011749986407),(1150,127008089776263),(1151,252559716987521837668862312452),(1152,62129655570512),(1153,563012082741321825),(1154,37480611536681379444596802),(1155,16711786692),(1156,6510305342),(1157,6308741171),(1158,123710024777768),(1159,262463237744553761983627837444),(1160,1548340),(1161,1139532766281162899),(1162,10268893316),(1163,10939973686),(1164,16980517033),(1165,8389361724),(1166,8389492796),(1167,118757524570245),(1168,1108009767845454002),(1169,16107348102),(1170,6308732987),(1171,7382483003),(1172,1134986279256858705),(1173,76171182117838041390874820),(1174,67077793480783),(1175,13154099221),(1176,2535563674272599466825920662413334),(1177,140753662918815),(1178,32989040255012),(1180,16980336799),(1181,68725651234869),(1182,62129789739056),(1183,34088551882790),(1184,454917442998018089),(1185,105015642619928),(1186,100615515725848),(1187,454892702644117542),(1188,508929300297359377),(1189,8389492828),(1190,62128917299292),(1191,37480611392546948035944470),(1193,1008926177124515936),(1194,62128917282848),(1195,17181909224),(1196,1459221260285812740),(1197,43985163067417),(1198,140749300842655),(1199,15436669071),(1200,508960090515251217),(1201,67102135280663800927477910),(1202,38487470710809),(1203,9335115471767049961634),(1204,17614360195764928077464281604348329988),(1206,127008492945558),(1207,113812742529183),(1208,441397847553171511),(1209,14832083052),(1210,508960088904769543),(1211,508960088904769561),(1212,131953677492356),(1213,104466222489745),(1214,104465886683271),(1215,62128917102660),(1217,2040040),(1218,8707709976289488437393),(1219,92368640614409),(1220,1139547611433074904),(1221,22542136057876),(1222,12752126013),(1223,563017031214735452),(1224,68727060865116),(1225,1108009218089877654),(1226,3910993502292410744876),(1227,127558718431395),(1228,30240126844950),(1229,14496727133),(1230,1130507972356915350),(1231,62128917299232),(1232,1044961022799282309),(1234,22542136057878),(1235,15905824828),(1236,14757944752004626006034),(1237,896278454763593753),(1238,75264524615086170844102863),(1239,12617908287),(1240,96765412622428),(1241,13154820249),(1243,120958896824467),(1244,508963386433019926),(1245,936845491127328910),(1246,563000534983155732),(1247,68723033874452),(1248,11252991316006586122306),(1249,999903581552361495),(1250,14765555733),(1251,990899674187997234),(1252,454892702174330905),(1253,307042076661112988413951754284),(1254,72543814246061062355009672),(1256,37782842996071042568798252),(1257,56628540252207),(1258,563017031214342189),(1259,17181942010),(1260,12685000866),(1261,1044961022799282285),(1262,454896551270432809),(1263,1031446924040380575),(1264,26391030841369),(1265,8191286718314182787207),(1266,62127104794641),(1267,67077793439838),(1269,2040033),(1270,14698610836),(1271,1108009218089877702),(1272,118760544854163),(1274,454892702778335252),(1275,8892262985418564313228),(1276,1085497268072390852),(1278,120960776052883),(1279,562979093835259945),(1280,139104395649186),(1281,14899667097),(1282,495452588557656105),(1283,138555176222816),(1284,16106971203),(1285,62129655570480),(1286,8117414156583054655601),(1288,1153045214162190495),(1289,1153054010859258063),(1290,16980582548),(1291,1108012515818987670),(1292,74356907336632683842502681),(1293,67077793103919),(1297,74961370728390037664202872),(1298,118757524684933),(1299,29140346839060),(1302,62126970511368),(1303,132503634845858),(1304,8412706209390170570900),(1307,855787295776981137),(1310,135255031529622),(1311,140748361293969),(1313,9445872508951536099516),(1314,1153024871183433873),(1316,68727060881502),(1317,846773498512949407),(1318,32038674262801896899411984),(1319,454892702644117512),(1320,15101264025),(1321,1085494519158849702),(1323,1157564203730337832),(1324,123709957914774),(1329,125906229543045),(1333,999899734335545494),(1335,9335043396576530505822),(1336,8855121781692070961176),(1338,9150611950002508800092),(1339,792725353370058887),(1340,563003834994483255),(1342,8892253977669553758348),(1345,14496768133),(1346,9076834030937321947270),(1349,548905),(1350,56631627382820),(1351,62128917086216),(1352,887271255508852761),(1353,1044962114592628775),(1355,2150098843603716468584700197396484),(1356,8388993063),(1357,3910984495093021786156),(1358,792713258540826705),(1359,1116980128896811128),(1360,9298172442926566744188),(1362,1139540462862303411),(1363,1153054008510218415),(1364,990887586405974156),(1365,125359091056788),(1366,125359091056821),(1367,9076870068535266394247),(1368,11990861082804399734850),(1369,1117012568180719693),(1370,1085494517682135185),(1371,7584178224),(1372,140752589668568),(1374,12148007059),(1375,1116994974048518160),(1376,62127104729095),(1377,981897982156013608),(1378,34088551653395),(1380,4501460462632102674469),(1381,563000534983155748),(1382,8187682863),(1383,37480611536681379444654146),(1385,1153054008510218385),(1387,131957436039345),(1388,26391030824985),(1390,1117015316825890936),(1391,62129320009798),(1392,4169419068205819101221),(1393,936845489248256133),(1395,3691388975),(1396,125358822293636),(1397,62129655382095),(1398,792728651904958600),(1401,7584178256),(1405,76472675441733133778714769),(1406,508963388110798895),(1407,138553766846531),(1408,16912310332),(1409,68727060865084),(1410,76472675441738631538270356),(1411,8389484636),(1413,14942340134597927993410),(1415,6308634671),(1416,463924644199129120),(1417,14610298741271156064322),(1418,13355221000),(1419,16711909524),(1420,563012082606932016),(1422,13355319304),(1424,53332622442513),(1425,56629412298759),(1426,2040049),(1428,135254829613127),(1429,118757524660360),(1430,9076797927364988444680),(1432,140753663131793),(1434,1135007721545826428),(1435,990904630581035153),(1436,15089720408761308700718),(1437,2662705),(1438,59380540940356),(1439,8892267488468435869836),(1440,6493970066010503446663),(1441,131957436063918),(1442,11732678730510846312494),(1443,436893149622231072),(1444,53331616104480),(1445,68726255534157),(1447,127008090022023),(1449,4228358193),(1450,56631426146372),(1453,1139543212379906212),(1454,1008928926910234782),(1455,53332622385169),(1456,563012083211083824),(1457,9445872513900143747292),(1458,130298906689604),(1460,139104933036248),(1461,309519165997544756919495245870),(1462,3910993503941745344556),(1463,126456119369862),(1464,1108011966667079814),(1465,109408991109221),(1466,65965089389670053909351535265074847765),(1467,118757524668551),(1468,9335178527112722612397),(1471,74357793388417197140197542),(1472,1085497268072390820),(1473,144296838723706290810587421937615168020501),(1477,1116971880478351369),(1478,62126970576913),(1480,74357830281905344559308966),(1481,9445872502353861918882),(1482,8486430124843791212694),(1484,1139543209560907938),(1486,1121520017173348568),(1487,108307264380953),(1488,887312492832915590),(1489,138003609223303),(1490,508967235126427693),(1491,104465886920839),(1492,8389156914),(1493,2292164849161604518157858751168516),(1494,135254427426966),(1495,7584096323),(1497,14765203604),(1498,17181941979),(1500,6494015111894663348244),(1501,1121531562515169449),(1502,508960090381033489),(1503,14497194132),(1504,67074706038837),(1506,8523220018653901873302),(1507,17181941996),(1508,135254830153863),(1509,999917874800935047),(1510,16980582616),(1511,9445818456959310561485),(1512,16711925895),(1513,72846340682231216505757705),(1517,9335137996365948010660),(1518,4575269945379467411493),(1519,1139543212782297220),(1521,4575269946479180365861),(1522,1010196854899879905402200621122),(1523,1108007568016588935),(1524,16980312217),(1525,2072729),(1526,53331011706888),(1527,1121531563320582360),(1528,2072801),(1529,68727060881470),(1530,53331481886728),(1531,1843348),(1532,1843381),(1533,990904630581084305),(1534,1135039063399170237),(1536,53330877685777),(1537,936861434247258248),(1538,1085480221950484616),(1539,16712081640),(1540,9187527987483609169974),(1542,8412201745201760739369),(1545,9445872508950931587231),(1546,108309479432200),(1548,981897982155882520),(1550,563017029805056045),(1551,238718270792957957),(1552,67102135271651103913197710),(1553,3800484196624749502471),(1554,7382458423),(1555,1153060608063275196),(1558,12752224305),(1559,29139474219027),(1560,1139532215585407016),(1564,139104395477151),(1565,122603734704231),(1566,14832083004),(1567,972870438513442949),(1568,120958896709765),(1569,8191286718314182787217),(1570,62568921720526025079791752),(1571,1139536614974398628),(1572,62127776047141),(1573,609139043400997663483308130470),(1574,14765629573),(1578,32989308690452),(1580,125908712800453),(1581,887264655956156457),(1582,360325355799781397),(1585,65894058146399393546289284),(1586,108099036849946628),(1587,30240126918697),(1588,7674561686727914750087),(1589,1040432130780577942),(1590,76473450461723493535613024),(1591,454896551404675113),(1593,463901001746030614),(1594,619044376919515658143168643252),(1595,16980582553),(1596,33853833920188962692194320),(1597,53331011772433),(1600,14905446627756126617644),(1601,1044961022799544429),(1602,508963389050380329),(1603,108311090176097),(1605,1130534363857469606),(1606,15089733919008555704326),(1607,109408789782566),(1608,1044961022799651021),(1609,16980517100),(1611,508966138433347621),(1612,1062975421308903557),(1613,17181941869),(1615,135255031529670),(1616,495452590638030895),(1617,7181492262),(1618,17593863929873),(1620,136354543165560),(1621,1013432521503850628),(1622,454892702577008665),(1623,1035947775090065607),(1625,13154820189),(1630,123709958062288),(1631,15101264068),(1632,129757943210147),(1634,60480052191239),(1636,126457864577158),(1638,6913007695),(1640,14765719705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c249bc4e91491 0x204c0cd87a1025a 0x205a4a8c4970862 0x43c40e800f11f6) (w 0xcfc27e819691f7 0x254456187810162 0x23ec3ed84e309a6 0x30ec04041978f7e)) (q (w 0x23ee00788170fb6 0x43c0cb864b103a 0x65c2738812832f 0x65e087881d0862) (w 0x20740cb864b11f5 0x15cc3ac4197821e 0x23c40af8b77024e 0x1924431415f8212))) (q (q (w 0x1b3c1b185a30cf2 0x43c2188813001e 0x43e0cb88210d22 0x300a0cbc12d02b5) (w 0x32cc0184431859e 0x27c53b8a0c89cf 0x3cc0a8457389c6 0x4dc3ac467980ee)) (q (w 0x218e641894a8d9f 0xe461c88b990719 0xd344538b0b0e21 0x1c25c48fb96da) (w 0x2fcc40b4951914e 0x2c3c2fd496b903a 0x2abc40b49818bae 0x187c31285cd0b9e)))) (q (q (q (w 0xd8c50688a30b3e 0x130c4b087810f7e 0xc24d1c4510a16 0xe94299870505f2) (w 0x5bc1da83cd0052 0x130c567864b0c3a 0x13b427484510a22 0x37c39087bf09d6)) (q (w 0x233440682ed01ba 0x2064589815500ee 0x188206ec14f101e 0x2ac56187590226) (w 0x27dc06980c908c6 0x27406e881d058e 0x233406a880d0d2e 0x19c03b82ed130e))) (q (q (w 0x13a43ed8155029e 0x20644078b130f7e 0x1d64127862c81bb 0x197c3ed81350d2e) (w 0xed41df842b086e 0x242163c4fd02de 0x3322048c0d115c6 0x2744dd80c900b2)) (q (w 0x332404840c992be 0x5a40c8409192be 0x118c65787bf1182 0x24402c806101a2) (w 0x257c32f82cf0192 0x3261da81450fb6 0xa9c0cc80610121 0x51432f893d12be))))) (q (q (q (q (w 0xdac47687bf09d2 0xed42ad86130d12 0x205c064881d0b9e 0x2324148882480c3) (w 0x3102048c4eb1212 0x4d4561875909c6 0x203409f819502d2 0x2064407836b000e)) (q (w 0x1d643fe8c408193 0xd3449f880d026a 0x2314120828d068e 0x1efc1e180c9119e) (w 0xf8c38983470cbe 0x1544048895109d2 0x246c136880f1032 0xed426f85d11296))) (q (q (w 0x24603083bd00c2 0x11444698ab10a15 0x203c2e8894b0122 0x2832048c3b51032) (w 0xe42064c7bf06c6 0x295c609439186f6 0xf0c61880c9103a 0x1efc0488821077a)) (q (w 0xed4030865f0fb6 0x18f41c887be8123 0x130c3ed881d14ae 0x20841e180c91042) (w 0x130c1da80610cbe 0x28fc3df40c98122 0x14043ed85ed0d42 0x197408783b50cbe)))) (q (q (q (w 0x1d9c25d43918192 0x10ae22085030df2 0x156e62089b70eb1 0x239404c86cf02e9) (w 0x1efc3ed855b1196 0xf0c21583d300ce 0x32432584c50722 0x197c04884c307fa)) (q (w 0x206440780610aa2 0x18845184061876a 0x2642408065075e 0x44c47140918ffa) (w 0x215c26d8bb28193 0x45608a80308723 0x26b2215cbf90061 0x13f4561462189ea))) (q (q (w 0x197e262850c8c5b 0x1b3e04f87db1551 0x59c0c181a50321 0x31a40678055057a) (w 0x44c08087590156 0x27c3ed8b3f0d9e 0x128c08688ee8323 0xaf636b819e834b)) (q (w 0x128e2eb8acd0bf5 0xd2416b8b0304f9 0xd82367c64b13aa 0x9ac50543618d2a) (w 0x26ec0c587468ffb 0xf520c5c8c10586 0xc2412c8370896 0x724018436586ca)))))) (q (q (q (q (q (w 0xc0e18180308393 0xc2193c3270061 0xc1c0184305860a 0x7360e68030860f) (w 0xc2170c2e10061 0x73c01842e385c6 0x74e0e98030839f 0x75a0eac1d50061)) (q (w 0xbbc0ee41d785de 0x76617781d883bb 0xc21a0c2ef0681 0x2af401848579366) (w 0x1c16382803091c7 0xc2476caad0061 0x298c01849ad9742 0x235646a80309367))) (q (q (w 0xc2475c8eb0061 0xbbc63a436786ce 0x136026803085df 0xc24dacc990061) (w 0xcdc01849bb93fa 0xdce1b98030866f 0xc2081c1030061 0x217c01847ed8fda)) (q (w 0xc61ad803090bf 0x192c3448641114d 0x10842c883d286b7 0x273e46681508c83) (w 0x31ac1af81f50711 0x18e433841f58a52 0x6d417d49e98bda 0x134c271835093e7)))) (q (q (q (w 0xc546338a9693f7 0xdb445a49fd85aa 0xbe407988e0916b 0x24fc63388b506da) (w 0x47408d81e705aa 0x283e0798c1e9417 0x6d449f836d13f9 0x2b3444d49fd8372)) (q (w 0x24b42fc85f1065a 0x236446488cf123a 0x12543f445f98c96 0x284634f8a109137) (w 0x233a405c80b0621 0x13140544a1d800e 0x19a43338063098e 0x99448e4a1f8c96))) (q (q (w 0x86e0da834b0436 0x1a4c0828bdf0fb1 0x1f5c318884a820b 0x104c2cf426590f2) (w 0x18044a984e908f6 0xd5c5d68543091e 0x104e3f7813f0c6e 0x204c22a897b0f15)) (q (w 0x21d2247c9e10bf6 0x12643d5848f1872 0x1f2441e83570826 0xa441328bf10fde) (w 0xa041b782850512 0x79c405428586d6 0x1e5c55f8aec8827 0x6d4458424f849e))))) (q (q (q (q (w 0x180620285b4891f 0x137c28584a31065 0x114448d83491296 0x464639450b8c96) (w 0xa34148893e8d27 0x1c5c0dd86008fdf 0x2bf2300c23d04a2 0x2374425480b8552)) (q (w 0x1f7e3ef87b89163 0x69a103c2071721 0x13b45898505052e 0xa7a0d3c30901d6) (w 0x3c4354497b924a 0x4b45e583909443 0xe463df849509ee 0x1472232c46505bd))) (q (q (w 0x14ec3df445f88be 0x117c561445988b2 0x116648684590a2a 0x1334278859b08c9) (w 0x1e8424a811908b2 0xe9421a44598722 0xed426d843588f6 0x243422c8495091a)) (q (w 0xe9409e825688b3 0x39630f847b01ca 0xd440728bc90191 0xb7c155843f08c2) (w 0x3bc28a84950fb6 0xed421a40c989ee 0x13dc0648119091a 0x1e843df8515092a)))) (q (q (q (w 0x145423e84590722 0xa8c10b40c9892a 0xdac3df84f90162 0x116c27a87db12d6) (w 0x46445c848c81cb 0xcc0bd421785be 0x179c22d80e50162 0x25ac1b587bf042e)) (q (w 0x1e8407784f507ca 0x125445784590722 0x1e02019cbf70192 0x13641d28b8d0bce) (w 0x32401988210fb2 0xe443d08459103a 0x74c1824033892a 0x138c23181908193))) (q (q (w 0x257c04e834481cb 0x3bc0cc818700ba 0x13a406e849312c6 0x23243df8637027e) (w 0xdac0038291101a 0x131c261880f1032 0x1f6c14089d9098a 0x2034030816e82f7)) (q (w 0x229c27481a70f7e 0xf8c37e817b82f6 0x203c3258219098e 0x91a0c8c819098a) (w 0x20543598065008a 0x203407780f301e2 0x64435a89bf0b66 0x130c26384c507c6))))))) (q (q (q (q (q (q (w 0x2064407891d0cd2 0xcc409864b0432 0x86440c817a8323 0x2b0a0bdc34b0c96) (w 0x235c40b80e5156a 0x3743fd878101de 0x1efc40e85b508a6 0x25544a585110a1a)) (q (w 0x1bd4429875d02f6 0x192c10c880f1032 0xd2c1a380331026 0x5ee275865e81bb) (w 0x6440bd83f501b9 0x22ea06ec0331026 0x5bc0a5880d135e 0x2074167806107aa))) (q (q (w 0x112441b84e90a16 0x203c3258829098e 0x204c0cd87810f7e 0x174c48441918066) (w 0x1d8405486ad1616 0x198c2da84df0eba 0x66427d8ac2834f 0x4f4055836b083a)) (q (w 0x14142ad88a712a2 0x203c40c84c3098a 0xd1c3df80331026 0x1e0416789b0842f) (w 0x91e01988130336 0x1c12bc7ef0d11 0x13ac0b78853101a 0x85c26f824709d2)))) (q (q (q (w 0x192c407881901ca 0xd2c0cd87810f7e 0x85e019881300c2 0x1314331892d10a5) (w 0x207428584510946 0x204c4078819042e 0x6441a5864b0066 0x18b20c8c0dd068e)) (q (w 0x18421e421789f6 0x204c56180b108ba 0x5e2123c2170066 0xb3c10b824702d2) (w 0xa4433a881d01ca 0x232445385cd06d6 0x247433484c50a0a 0x66c3df87810322))) (q (q (w 0x204c32587db01ba 0x5e206ec80f0066 0xb1c40641798e8e 0x5840b488c71586) (w 0x204c072821702f2 0x1f6c1958a2f0066 0x267c22887e681cb 0x2d7c3c080e5103a)) (q (w 0x1efc1a482d705ee 0x712072c0331026 0x2c4c28986e50a62 0x131c07980e509da) (w 0x94433482f70986 0x8f41a485a105ae 0x204c407881901ba 0x57a06ec64b0066))))) (q (q (q (q (w 0x3743d080e58932 0x29e42aa85dc81bb 0x1ccc3b782410e7a 0xffc5898b0b11f6) (w 0x137c40789550a22 0x229c48488cf158a 0x19a440c826d16da 0x138c59b415f8c96)) (q (w 0x184319835882c3 0x91c40e896b0f06 0x57c0cd878102c2 0x242445385cd09d2) (w 0x137c1368b6d119e 0x203c40c894b0cd2 0x20343df88d70c96 0x1e8408a8911012e))) (q (q (w 0x374019881301ca 0x188c06488c081cb 0xefc05a84930332 0x31643ac8217027a) (w 0x1c14026803b082a 0x235c07284c3030e 0x45448887bf11c6 0x310201dc0dd0fb6)) (q (w 0x1e04026c4e506c6 0x44c24083a50d6e 0x1e8427280331026 0x37601d882117d6) (w 0x2d7c072c4e91659 0xec1b3882082bf 0x187c2e3877682f3 0x66424988c106f6)))) (q (q (q (w 0x85c04f81768323 0x13943ed80ab0322 0xcc409806106c6 0xec4108beb0f42) (w 0x13ac25b4177827a 0x2d7c5de81918c0e 0x20643c089870336 0x93440b4247901e)) (q (w 0x2304319809d04fe 0x1f6c15c81990926 0x268c20680ce849b 0x9342748217013e) (w 0x5dc15c81dd0b1e 0x1d6409e82470156 0x11443df8061136e 0x204c31c87db0bda))) (q (q (w 0x2fac3d084e50066 0xec410836301ba 0x30e43df403382f2 0x20843ed8033103a) (w 0x43c40f40338076 0x1ca426740338066 0x106c11383c48077 0x912030c62f0936)) (q (w 0x3762e784a30f76 0x43e56682830489 0x18600783ef00c1 0x1b0418b81eb1535) (w 0x13c45d4177823a 0x1be401d4179927e 0x77625f87348077 0x19243098b650cf9)))))) (q (q (q (q (q (w 0x85e13685e883d7 0x1f52113c0531581 0x412122c8051872 0x17240c1410586c6) (w 0x195c27288a302ce 0x91e1b7825682cf 0x22a2048c1130121 0x20e2126c2110c72)) (q (w 0x5060a0820306fe 0x115a101c5d11615 0x95e3da877914e2 0xa0e08d811d0d45) (w 0xb1e1b786b51901 0x26b216fc0511075 0x41e08388571222 0x41c24c813111e1))) (q (q (w 0x8de11b8032820f 0xcea0e7c1cf0065 0x1592195ca25010a 0x2eec0194359893e) (w 0x21ac2d2886c86ff 0xca1c8c2af13d2 0x16e40194085810a 0x5c19543bf85aa)) (q (w 0x127c007812d0326 0x64a00bc3590f96 0x127c007812d04e2 0x31dc2bd41938c5e) (w 0x2dcc2454271893e 0x17b4252862f002e 0x5e1388a4909d2 0x42448a83b104b1)))) (q (q (q (w 0x12940c987cb11e2 0x9c400b80330e1e 0x64c3e64017820e 0x5e00b8193801e) (w 0x12940848a8315d1 0x96634d873b0b02 0xefa138c0170fa6 0x4a4423833b187e)) (q (w 0x42408c812b0246 0x5c252810711e2 0x5e12c82710326 0x55a091c32d124d) (w 0x2f7414f82f90c36 0x12040b083b28253 0xd1c29684e5009a 0x4ae0dd89490f16))) (q (q (w 0x64e27e84fb12a5 0x10b212cc2c504fd 0xa1450d42718852 0xcae2d58900858b) (w 0xd660bc802b18c9 0xefe2d888371679 0xfbe27884f507ed 0x10aa1fbc46d0071)) (q (w 0x106e1cf875b0ea6 0xfbc2468a110285 0x5141848495075a 0xf4421f83b50836) (w 0xcc19d807f0be6 0xf5220dc39f074a 0x145c010843f00f6 0x1994261869f04de))))) (q (q (q (q (w 0xfbc24a8cc10b46 0xcec325839f074a 0x17ac34f860884df 0x9bc1f285bd0812) (w 0x9be19d839f04a6 0x18cc2b584c30651 0x1d7c0d6826f1296 0x15242d1833b17b6)) (q (w 0x12541f781bd0746 0xe7c3cf839f132e 0x1f8c10987bc84df 0x1e7c5f8875f0836) (w 0x6bc19d826f0b06 0x1ef2137c39f035a 0x9bc479839f0a76 0xecc34a86aa84df))) (q (q (w 0xca61cf88090676 0x25940198bd307a1 0x15bc35b83b50042 0x6f41d283a30676) (w 0x9bc3ba839f035a 0x32b413688b687df 0x1fac56c853f04a2 0xcc01c86b70376)) (q (w 0xcec31983ef0afa 0x1d6c1d2875701f6 0x102613787750652 0x11e45dc81191509) (w 0x624249441b81de 0x2e420d817f031a 0x10441cf8253019e 0xb341f283c5082a)))) (q (q (q (w 0x1ae432f40b98676 0x46c01586b28313 0x5ec0a9815507c6 0x142428389b082f7) (w 0xf441ea83b902f6 0x18dc3b580d300ce 0x2a341ca87570172 0x2d544798b3d0b62)) (q (w 0xb341d984150a4a 0x1db41d286b70042 0xcc13787750eb6 0x10243b683f70676) (w 0x9bc3ba83a50652 0x2e61cf879f0eb6 0xcec2ba863307dd 0x2c8c359417b8172))) (q (q (w 0xc1407880f305da 0x13141a383e30e6a 0x18c4a5891d098e 0x6bc2d180ef0c96) (w 0x1dd43cf817b0eda 0xe940de839f04de 0xe6a0c6c757072a 0x6f418142538c6e)) (q (w 0x1a320d7c39f035e 0x1d8c1f184c50c9a 0x6bc07880f30d66 0x17cc1db83b90892) (w 0x33042c1803312ca 0x1e7c0bd876d031a 0x1d5c07d833b01de 0x9bc3ba83a5072a)))))))) (q (q (q (q (q (q (q (w 0x5ee1cf80b90a5a 0xffc2c185f30065 0x252c2d181a71982 0xcec4de834b0692) (w 0x14b41ca875701f6 0x1dd41d280b9073e 0x14244c5418d84de 0x14241ea41a78be6)) (q (w 0xb34118806702aa 0x6340d380330b06 0x840d681bd0676 0xe9405c839f0d6e) (w 0x6ba0c6c26f0eea 0x5ec3cf818d022a 0x16ec649417b873e 0xcec0bd8809031b))) (q (q (w 0xcea05cc0b9073e 0x2cc20bdc75f1232 0xcec34a81a786c6 0x42417e8772835b) (w 0x2e4272848101de 0x840198bf10eea 0x5ee3af817b035a 0x5c20d6c2eb06a9)) (q (w 0x13dc0c941718cb2 0x6be00788968327 0x1df20dec6230631 0xf9421942318226) (w 0xbae231843084df 0x139a181c5930b15 0x176c65043198172 0xd562ca88c48653)))) (q (q (q (w 0x5d2054c5930151 0xa1c087417591ca 0xa1e2eb8674821f 0x8aa151c0b50545) (w 0x1494611422b8016 0xe7e2c380328737 0xca15fc2bf0065 0x72401942c18582)) (q (w 0xad615a80328393 0xca164c2c90065 0x160c01942cb8596 0xf962bc8032878b) (w 0xca1f7c57d0065 0x22c01942cd859a 0x22604480328117 0xca041c0830065))) (q (q (w 0x7dc01941cd839a 0x7e60fc803283ef 0xca0fdc1fb0065 0x7fc01942018402) (w 0x72e0e5803283ff 0xca0e8c1d10065 0x8bc01941fd83fa 0x8b61168032845f)) (q (w 0x82a019c2350065 0x844106420b8422 0x75e10881d6841b 0x24a0ecc21103b1) (w 0x8442c740938422 0xfde108858c846b 0x23a204c2110b11 0x1654259408f8422))))) (q (q (q (q (w 0x10462f686708423 0x1f1a126c5ed0499 0xc9a20dc3a102de 0x125465f432786e6) (w 0x287c196899486e7 0xd2c247891c883b 0x2324148841d0853 0x1f1c0b784e9114e)) (q (w 0xe8407d83950eae 0xdcc4a9817b0612 0x2dbc3b9807f012e 0xfb41f983e70172) (w 0x15d43b683c50a5a 0x126433b42918676 0x26644ff8a0b0ee6 0x5ec05c83950eae))) (q (q (w 0xa443b582d503ce 0xcec1e285750eda 0x168c18c894a86e7 0x1dcc35281b30a9a) (w 0xa443b5837310ae 0xe8c1e285750eda 0xa460bd833b0172 0x9e433281d709cd)) (q (w 0x11dc325854b0b46 0xfb41f980b90746 0x152a18cc17b0522 0x218c0bd4373839e) (w 0xc8a1d0c3a30172 0x1dac1698637027e 0x120407788dd05f2 0x9e446083a10986)))) (q (q (q (w 0x2e41b9854b0366 0xfcc1f683a308ee 0xa463e383190522 0x151c2a5827903ad) (w 0x9e6165803283af 0x6da18cc1ff0add 0x23841b841b78bb6 0x1bcc30e871508e2)) (q (w 0x14341a482f1033a 0x1cc445384c51236 0x192c0db86dd1616 0xdce1e2854a85e3) (w 0xb2c1a38a4b0f8d 0x7240bd833b1236 0xa4442b8c190072 0xfcc1f380b909ce))) (q (q (w 0xe863ba81ab07da 0xbea1f3c0db0d79 0x16721f9cacb125e 0x2c2c25d441d922a) (w 0x130c30b89c6885b 0x15342d1866b0cce 0xc621f9c3f30366 0x16040eb43198c6a)) (q (w 0x10ce4d3854e8863 0x10d619d839f180d 0x6ec47486a50ed5 0x1db421a84310eb6) (w 0x2e419d800f092e 0x10c620e87730746 0x293c128804f0669 0x1fc0dd89c9195a)))))) (q (q (q (q (q (w 0x874408876c866b 0xd2c1a482f30aea 0xcd43ad83f303ae 0x1fc4c589a501e2) (w 0x2e419d8757072a 0x1dcc0bd80750746 0x7fc18f4457883a 0x1dac3b6837908b3)) (q (w 0x1acc46685b70f8e 0x1d5c1ca83e30e6a 0x117e08c841d0ee6 0x117c2208b4707a5) (w 0x181c07882f30312 0x5ec22b815502a6 0x11960e0841d0ee6 0xbcc17681890d99))) (q (q (w 0x1dcc3ab839501e2 0x106a23cc17b083a 0x1dcc08d876b0bca 0xe542748673083a) (w 0x106e20e87730eae 0x131422f811b0971 0x53c1ca841b0a1a 0x106e20e877302f6)) (q (w 0xbdc0c482d908bd 0x11e40a786bf0836 0x10743b9817b08ae 0x14e2232c4650382) (w 0xbe417d861b0cc6 0x144426189c508f3 0x5ec1fa84650172 0xbb422f8152893f)))) (q (q (q (w 0x1cd422fc0f301e2 0x1d5c1ca84c508f2 0x1dcc1fa846508ae 0x127c220817b083a) (w 0x107422f877288f3 0x117e3ab83950e6a 0x117c0aa83a90835 0x11e42868acb09d6)) (q (w 0xfd4232849f0882 0x115c20e877302f6 0xdcc0d582908837 0xcec22b841b0eb6) (w 0xfca1b9c3a30172 0x15343018b31068e 0x1d6c14881ab0a96 0x5ec1d180b90676))) (q (q (w 0x1dcc1b9819b0042 0x51c498441b883a 0x103c63c44578876 0x94403f8221043a) (w 0x5ec07d87570376 0x10743b983730336 0xb4c31d40fb8836 0x88646e82f90ed6)) (q (w 0x103e1c481f713b1 0x4fc1bc822d122e 0x18c178445f8612 0x192c12d83bf0a4a) (w 0xa2402483490df6 0x1dac45d8999109e 0xe54033814b08be 0x66c01082cf0eae))))) (q (q (q (q (w 0x6fc0e081b30676 0x1f1c07d817b0442 0x106c20e877306e6 0x1fbc16388ce8093) (w 0x233435783490dee 0xe5408e811b109e 0x8840df81c10eae 0x106c02481510f8e)) (q (w 0x47620e877302f6 0xde448b840f063d 0x46408e876b0383 0xb3c3e3804902a2) (w 0xcec1b9819b0042 0x12620e877301f6 0x476184813f0381 0x7062e685051191))) (q (q (w 0xfbc319856b1236 0x8861d1833b02f6 0x3433484ab0e6d 0x25a40f7864f14f2) (w 0x6fc110876d0a4a 0x3cc3ab8395126a 0x1dac4cc81df01e2 0x66c01082cf023a)) (q (w 0x1240a387c70676 0x5ec20d80fb06e6 0x15ba0f7c41d0ee6 0xfbc319841718c6) (w 0x235c0b089690eda 0x7bc1a3834b0692 0x4743b5899903be 0x3bc07980f1028e)))) (q (q (q (w 0x1f1c16780fb0092 0xe541b9819b0042 0x5ec1d1833b0eae 0x2ae2010c41d0ee6) (w 0x1dd424a869f1956 0x219a010c33b0042 0x6ac2a54049886a 0x2e419d82910b02)) (q (w 0x1dd205cc8670746 0x12405c803913d6 0x8420e877310ce 0x2e6010842a8093) (w 0x45448883a1060d 0xc9405cc0210172 0x128c4294035806a 0x192c26384ed0a06))) (q (q (w 0x1f41578a4e81f7 0x6ae24d862082f7 0x7be2de83ad0a9d 0xa2063c0f7018d) (w 0x1acc39a87250886 0xa603b806f05da 0x88609a80c70171 0x2cac0ae812f0171)) (q (w 0x4bc4be80b8825f 0x3cc40386ce825f 0x712144c3490002 0xb5c12882f70056) (w 0xa4637186f30692 0x3062178c1d1045d 0x2e9a183c4cd09ae 0x2eb45ca41fd83fa))))))) (q (q (q (q (q (q (w 0x21fa1b9c6370922 0x54416c8223009e 0x1fc0dd89f50752 0x14c4ad404f9392) (w 0x88c29c887f0bea 0x3c44e4807f0c36 0x2b64156804f01e6 0x17c445342238376)) (q (w 0xe3c49687a906d6 0x1a8432585a5104a 0x27741a3812b10f2 0xab402780ef0446) (w 0x1fc6568ad9054e 0x21d431c8871109a 0x3c4617412b8376 0x12c02881508447))) (q (q (w 0x38e08980e2872b 0xf9429481d11341 0xe8e49b8bd08743 0x260a1dfc3b108fd) (w 0x103e00788e90812 0x1f240c983ad120d 0x106e5ae847c882f 0x10d6246895f0331)) (q (w 0x15602a80590921 0xc94191829d0419 0x251a14ec2e90272 0xa361548b61051a) (w 0xb6017802d11b9 0xeaa22fc34918a9 0x20c5a044658e42 0x23241f8842488f3)))) (q (q (q (w 0x149440086891186 0x6fc29c44258c96 0x7ec5c8449f8b66 0x1cfa259c3ef094b) (w 0x290c5ed44b783ce 0x7c00d80208973 0x5405c44cd802a 0x23d400ac01f0036)) (q (w 0x1e8c50980148037 0x6a00fc4950a36 0x6e24a8a13114a 0x13660e585bf1701) (w 0x72e2e381cb0a91 0x216042808b0041 0x12b2045c2630acd 0x2c400a44ab8956))) (q (q (w 0x1ce0398a2c895b 0x139e01688df151d 0x3ac27cc7dd029d 0x148c4ed450b8612) (w 0x117c1a582d08a27 0x119a28ac84f11ba 0x34c290827f081a 0x11445d5427f813a)) (q (w 0x119e18480eb09ce 0x804041813d11a1 0x7a425e42018786 0x12f61dc897483d3) (w 0x31cc25e84e70455 0x3261b280c88457 0x2a4a1b2c2e31241 0x27844ad85fb046a))))) (q (q (q (q (w 0x18e4157845513d2 0x52437081c6855f 0x1ea2060c0c10506 0xa3614685a51112) (w 0x832097ca25025d 0x41c3d2405b80b6 0xb7406b8314841b 0x96604e825885bb)) (q (w 0x199228bc2d513fd 0x1eb228dc66904da 0x273c37b451d820e 0x14fe09e8be68a73) (w 0xcee04180890675 0x2240bf81650041 0x3014271809f0106 0x27c23c4021859a))) (q (q (w 0x151e04880150172 0x7400980190171 0x24fc0bc84668027 0xbb41e84019958a) (w 0xc061808510803b 0x1922a6c8cd1331 0x2a438b454f8226 0x1d4430e455b847a)) (q (w 0x6cc0dc83e70b46 0x117c32782d70e2e 0x42459b43e784a2 0x1076086841c8acb) (w 0x22122b3cc590901 0x159c241834718b6 0x126400a81090aca 0x15e61bc81fc8acb)))) (q (q (q (w 0x15ee46e8bdd109d 0x142a068c4ad01a1 0x12b61e482971442 0x30e2068cc0501a1) (w 0x117400a457d8026 0xb3460280d10b03 0x1a1461685fa859b 0xb2408e458386d6)) (q (w 0x3e429984ce8b0f 0x1bc430e82f90e5a 0x7cc06f80d70dde 0x194c61285cf08ce) (w 0x6207cc7bb05aa 0x30941b684678b9e 0x119e34284668b13 0x119c2fd8ae71069))) (q (q (w 0x7dc1ab44678b12 0xd4427e869683ef 0x4c2e285c71272 0xd5e091829e86a3) (w 0x242a2c5ca6f0f11 0x3082129c2d304a6 0x1174058882309fa 0x28022c6c013027e)) (q (w 0xaa449e458f8026 0x2f8c17c459b8bae 0xde414a459d85ee 0xeac25f4295827e) (w 0x1d840dc80a90e46 0xd24300825113ba 0x192c11e82d70e2e 0x84a2d0c4c5098e)))))) (q (q (q (q (q (w 0x27fc10d82d303be 0x16d609989448b57 0x522dbc66d0241 0x182c31285e31922) (w 0x2c843cb45b98c22 0xeec07387288b7b 0x171e1f285488b7f 0xdf412e82e70645)) (q (w 0x9bc41342e78026 0x4243d7432381d2 0x174e27e89de86fb 0xcec05c803d04fd) (w 0x2bec0c1847902ca 0x27416083690496 0x118400a403d8026 0x187c279418388b6))) (q (q (w 0x4445bf424b9326 0x21042368c088223 0x114c50c427f801e 0x18bc4fa87ad0f1a) (w 0xb0428483cc8583 0x21b213fc27f05aa 0xed413f886f08da 0xbac234813d0922)) (q (w 0x1a6c4ab83b3073e 0x10c402a88e917de 0xfc3a583a501de 0x3c261846f162e) (w 0x9fe24b85ed0c5e 0xb065b185bb0b71 0x79c16a89fd05f1 0x130c13f808086d3)))) (q (q (q (w 0x121c21e427f8026 0xa6c04a84fd0332 0xe3c13980150532 0x2e4c33f837b0b8a) (w 0x9ce0098363176a 0xa6626180130725 0x1f3c1b4429b8d22 0x174c3e680eb0f86)) (q (w 0xe7e524884a8727 0xe9411d83b512c9 0x130c58b892308de 0x1e4423423b892e) (w 0x2212218c88b1102 0xe7c16a89f50746 0x21ec21d8840873f 0x8ec1c98431073e))) (q (q (w 0x11bc04084e9001e 0x130c58b892301de 0x29243da423b8026 0x3c11d87af0f72) (w 0x204274827f0536 0x1e5211dc0130986 0x8ce3a7897f0466 0x1ee43da89030f59)) (q (w 0x3c11983938f5e 0x21d456f886c8467 0x12441da823310de 0x11a420a813d18d2) (w 0x8ec1bf88f30766 0x13a41d2892300aa 0x11bc24b8b17007e 0x18bc00784c30102))))) (q (q (q (q (w 0x156009827f0536 0x662040c0130529 0x4fc18f8a6b00b6 0x1f5a119c37900b7) (w 0x214a11dc7df0b0e 0x3234427845f0696 0xf8c4e985050792 0x9fe27684eb098e)) (q (w 0x70a14ac34b13e5 0x259a0e1c3b70772 0x2ac0a08057049e 0xd445068aa50846) (w 0xde44c5819b0f2e 0xd8c44e84c30faa 0x14fc02441418026 0x24e409a85d30ace))) (q (q (w 0x3bc24080650faa 0x50631b84c30282 0x31c4ce840d0815 0x66456e809f0ae6) (w 0x1e5c55f8a0d0156 0x4fc0b3898b0336 0x227426187d506f2 0x506009814106c6)) (q (w 0x5040778c150901 0x50644e84c300fe 0x223402c80571915 0x1e1c5a1824f16f2) (w 0xdac1bd818b1182 0x2a7c05582b90712 0x66c3cb804d141a 0x227426187d51316)))) (q (q (q (w 0x4c0a0884906c6 0x6645bc88c082cf 0x12429f80b50c3e 0x26dc2e98a9f0ace) (w 0x120403287d51272 0xd8c261816701de 0x63c5fd40b58026 0x3bc548848082cf)) (q (w 0xb5405a888313ea 0x21dc26181411092 0xa6434a889d0f6e 0xad433040b580aa) (w 0x62e1bd838e8283 0xd8c5c982b50faa 0x13b448242998026 0x279c292853709d6))) (q (q (w 0xb9427485bc8537 0x225414d888d0402 0x2afc23c429b90ca 0x1f5414d819b0f2e) (w 0x168c26181871246 0x227444186490c3e 0x2f1c1b1865d0b92 0xa6412289d70cae)) (q (w 0x19405c42998986 0x2acc567429b9246 0x13a427584ed0a7e 0x151a1bdc865112a) (w 0xcec01e88c1188a 0xd8c4db89390592 0xa8c413403d8026 0xdec567863307f2))))))))) (q (q (q (q (q (q (q (q (w 0x225427484eb09da 0x66c2de42a390ca 0x1e5c04a82a306f7 0x21dc261813d007a) (w 0x120204ac9390cba 0x21e49180b9010e 0x130c1b189b7012a 0x21dc14c86950faa)) (q (w 0xa6632a82c0812b 0x252151c02f0755 0x25602a87b7016a 0x4fc56e8c43104d) (w 0x65205ac93906f2 0xb060b289b711ca 0xb941d0829b153e 0x1ea21cfc0130c66))) (q (q (w 0xe7c44185a50276 0x1314261827f111a 0x131c276889d0c96 0x13a43ea889510ca) (w 0x4ec04088488277 0x248c2b340818faa 0xe7c10084fd09f6 0x4ec524888c8277)) (q (w 0x25843cb87d50986 0x1f94506413b913a 0x240c446439f8402 0x1e5c09d8883073e) (w 0x227426187d512c2 0xb02040c8a10102 0x220a09dc013026e 0xb943cb829b02f6)))) (q (q (q (w 0x9fc4468a3f0c66 0x20444e8865112a 0x1f5409d87b70d42 0x21dc04a88a109d2) (w 0x5ee00984c300aa 0xa6c3d485a51105 0x5bc0cc805d0b36 0x5ec4248379027e)) (q (w 0x13a427687d50276 0x131c43288950986 0x2274450864b098a 0x1edc04a86a10102) (w 0x1e5a02ec05510ee 0x1f544b08081947e 0x227402e80130f6e 0x15443b80950d42))) (q (q (w 0xb941d080b880bb 0x4c499417b8c66 0x474256884884ff 0x22542828b130faa) (w 0x1cd2160c4c710ca 0xece25a839f895a 0x310404c80891195 0x5d40bf440b8026)) (q (w 0x4c0808165136e 0x230456e85848847 0x20c12782eb059a 0x2a7c21180b90156) (w 0xecc0cd87970816 0x4c43288950faa 0xbae1af8718849f 0x93c424811d0fa9))))) (q (q (q (q (w 0xb2c16082cb10ee 0x228426284c70986 0x2dc424424f90ee 0x1f544328895073e) (w 0x13a4281850509da 0xb9205bc4c5098e 0xdb42d742c18c66 0x1a2c28b8369141e)) (q (w 0xda616a864b13a6 0xe7e19184fb0581 0x31a092c12502dd 0x116e0098463013e) (w 0xdee22d837b0f2d 0x21241bc812515ba 0x1141cf888d06d2 0x153c54f8865112a))) (q (q (w 0x4ec2e9848086d3 0x153c1b480490202 0x276447288bc86d3 0x27243cb81df1882) (w 0x1e444683b30336 0x220c2f68865112a 0x4c08982bb06d2 0x10dc62688268577)) (q (w 0x5bc04d819902d2 0xaec4248379027e 0x21241bc81248577 0x2e4160888d00f2) (w 0x220c2f682bb153e 0x131c26280b706d2 0x29f404940798986 0x27641af81d90086)))) (q (q (q (w 0x44c05283af030e 0xdec05c40438026 0xda403c8add0086 0x228402e824f016e) (w 0x130c43b87b7012a 0x1054177404380aa 0x188c313862915ba 0x5b4076813b02fe)) (q (w 0x40409b813502ca 0x10e02a84c30086 0x2641a9817302fd 0x4608980111882) (w 0x10e02a80430fa9 0xeac15180f305f1 0x13c427a889a80ab 0x288c2798cae80bb))) (q (q (w 0x2f245d186330faa 0x11f41128923075a 0x132203cc4950a9e 0x196a049c5a515d6) (w 0x279c44688af0462 0x4c24a84a70952 0x29624a803e812b 0x2a7c511824b195d)) (q (w 0x24c1fc80a50cb6 0x219444a8501012a 0x125428c843f0c96 0x22745f888a10986) (w 0x1e444187d50026 0x32a424a84c30a32 0x4fc15f877e8127 0xbc204ac11d06f2)))))) (q (q (q (q (q (w 0x15ac1de80b915ae 0x7fc18c8385064a 0x10a052c6370a52 0xf9405240938126) (w 0x125403c8518814b 0x4c01b81f480f3 0x1a7c13f87d4816f 0x24e021809301db)) (q (w 0x13dc3e98a490f99 0x3c3e08b9d09d2 0x10c26180930936 0x1845e780148203) (w 0x1a6424d84c30356 0x10e02180930202 0x51426181090195 0x1a7c00d40438086))) (q (q (w 0xa2c3dd82928037 0x2ef43cb406186de 0x26dc043813d007a 0xd8c44e80430faa) (w 0x1482049c87709ca 0x66454f80990112 0x1eda044c2c90162 0x4dc24940938126)) (q (w 0xafc15a82e68133 0x32e31b811d027e 0x2e2080c8490faa 0x102c0b6ca9f0846) (w 0x25540cd808082e7 0x10c040c6a10faa 0x1edc43b889d0126 0x7dc1c540938026)))) (q (q (q (w 0x4c09f8379063e 0x1f542be809282ff 0x138c26980148357 0x7d65c5815483b3) (w 0x161426980ab02e5 0x22656e8089002a 0x7de271845b02e5 0x5ca125c86509f1)) (q (w 0x11e40b9c01509a6 0x224460809d13ee 0x92c0cd879703ee 0xd2c37b80130596) (w 0x213c1a4888d13a6 0x22843db88770126 0x2220d5c8950356 0x7dc0b9408983ee))) (q (q (w 0x7d40b9cab50402 0x7d60d580930f6e 0x7d40cd81730f2d 0x24c0d587b710ee) (w 0xd241a586f682e7 0x14442248b128357 0x7d61e486a90a1a 0x7d2125c8cd0355)) (q (w 0x93e43288950086 0x235c04e89f7104d 0x7dc04488e51182 0x3c4127819b0f2e) (w 0x1edc0b980ef01e6 0x4c04982cb10ee 0x2232044c1010faa 0xbac0c782c10f0e))))) (q (q (q (q (w 0x4c1c4836b1182 0x4062068aa48127 0x15cc04f82130442 0xae40498849016a) (w 0x1345068a9f0156 0x25540cd87d50f2e 0x1edc021836309ca 0x24e009808910ee)) (q (w 0x31405889fb01ed 0x20205ac0130572 0x21dc44e80430126 0x116a040c0130f6e) (w 0x1240928add09c6 0x163409f83790122 0x10c3344049826a 0x6cc12c40938c96))) (q (q (w 0xb541c482f91182 0x12400982cf1092 0x192c02186650b46 0x66c3cb8093068e) (w 0x20412288a11316 0x1f543db88770112 0x244269816c8127 0x31655a8323073e)) (q (w 0x3de07880f3049d 0x1e5a0b6c0430a21 0x21240b684530092 0x22dc10f40f781ee) (w 0x220c0dd84c082db 0x2254639888d018a 0x4c3cb8c391142 0x3140248848818b)))) (q (q (q (w 0x3dc0cd81470f2e 0x21dc3ea80f101e6 0x20404487b70126 0x20602983d28093) (w 0x10c53a805d00f1 0x136c44e8bf11142 0x257c0b740798092 0x66409283448113)) (q (w 0x316009825c8127 0x257207bc0131181 0x4c4ec41258026 0x7de00983ec82e7) (w 0x28fa110c013146d 0x4c52242458026 0x9660098a4a849f 0x151212ec01312c5))) (q (q (w 0x4c5c9427f8026 0xa4e0098b048517 0x2bea151c0130c79 0x4c3ce42b98026) (w 0xb9e00986968577 0x17fa177c0130cb5 0x4c0ba42f18026 0xc66009832682eb)) (q (w 0x31a071c01301c5 0x3b403c40138026 0x13543f440498092 0x66203ccbad0a86) (w 0x3f404240898112 0x3b608683be818f 0xe3207ec4990091 0x31c0ad410d81ee))))))) (q (q (q (q (q (q (w 0x65c3ea40c782ba 0x12602480fd0212 0x43207ec34916d5 0x122086c125057e) (w 0x32c3e64125892e 0x32c3e9415b9082 0x32c3e44197908e 0x43c10f42bf907a)) (q (w 0x264443d41e383c6 0xc8e007888b111e 0x257c574833b0199 0x38c0d783d9067e) (w 0x18bc1bf800f0916 0x240c3c640cd8592 0x38c49b80cc81c7 0x151a071c62f06fe))) (q (q (w 0x13f427d89fb0e96 0x1f7c0d7c2c9019a 0x38e071862f16d2 0x38c3eb89030f95) (w 0x18bc1bf8b690336 0xde409f837281c7 0x38e0718954864f 0x213c19484f90355)) (q (w 0x2dc2194c89110c2 0x211c3e98579027e 0x220400783290677 0x2da4071889f06fe) (w 0x6bc3ca43298c5e 0x38c194819b0fa6 0xdfc0718322835f 0xcea071c62f16d2)))) (q (q (q (w 0x218407980f103ea 0x13f406641f59122 0x7d40cd87d30f2a 0x6bc07780e30c86) (w 0xdfc5b4800f0646 0x12409280430c5e 0x3c5b4837f0726 0x33609280490c5e)) (q (w 0x1242071c113077d 0x2852089c62f1356 0x44c08c815101de 0x10244c441af80fe) (w 0xc5408c807883eb 0xc8e16a81e70fa6 0x18bc191860d108d 0x7d40d7800f1116))) (q (q (w 0x11fa0d7c00f0c5e 0x4640a880ef173e 0x44e228807f0226 0x274c6398a0f0495) (w 0x211a125c2d5109e 0x222c3e9824b064e 0x92e4488861001e 0x27ec5e883d903ed)) (q (w 0x11fc58b87d30ba6 0x18bc12580ef077e 0x103c21841f7913e 0x6bc08981f7001e) (w 0x1e6c34980788227 0x1ebc317860d0f4a 0x3c31781f5001e 0x1a4c5b840798226))))) (q (q (q (q (w 0x3c3d7862f0746 0xdcc0718978835f 0x6bc3d2800f1286 0x44c03c87b90f6a) (w 0x1e4204864480f3 0x124066800f0c5e 0x4945e64079824a 0x18bc1bf40cd8092)) (q (w 0x27ac4c8886c8227 0x210431887cc835f 0x44c0d741f590de 0x27ac43a4113940e) (w 0x49402480430226 0xefa066c0cd00f2 0x2f441ec87751246 0x44e31784170f92))) (q (q (w 0x1740d7c4d70029 0x27ac08941f789ea 0x44e0248079024a 0x21d44368991117d) (w 0x44c204863f0d3a 0x1e4092862f0086 0x5c024800f019a 0x1114195400f8092)) (q (w 0x12200bc4eb1616 0x2652007c00f164a 0xd041a140438bb6 0x192c4ca88b28093) (w 0x168c29485c680f3 0x1a60cd8068819b 0xd8c272814104fd 0x175c05e8a4c8227)))) (q (q (q (w 0x6fc29a85f70bfa 0x496045829e817b 0xd8415180f7154d 0x1ea407e884e8283) (w 0x114419584eb09da 0x3f6524864b13a6 0x70c480872111a5 0x114419584eb1626)) (q (w 0x201a07ec0fd1492 0x192c27589d50386 0x92e1dc84511016 0x19c03d82cd0f31) (w 0xa6614c8b62859b 0x1f32191c57d0f85 0x11405c43278afa 0x9ce27282728653))) (q (q (w 0x12142b389130535 0x7ec2b783bd0786 0x1f3431983e50a52 0x7ee272828b04e6) (w 0x152c2a482750b95 0x18cc1f285290092 0x7ee18481fb111e 0x3bc0fd852b1109)) (q (w 0x98406a874483f7 0x25fc2fe817b0096 0xe942d185d3151e 0x9ce2a585490f36) (w 0x6cc16a81fb05ed 0x5344aa41fb926a 0x130c47c889f151e 0x3bc23f847d074a)))))) (q (q (q (q (q (w 0x11f427288788517 0x11f2145c0ef0516 0xf94294864709aa 0xa2c3d787ad0f72) (w 0xb5417b80ef03f6 0x119c3f3899e83f7 0x221c44586b708a2 0xa2e0778481074a)) (q (w 0x19bc31583410301 0x18cc1f285290a92 0xc241b184e50516 0x3c31c86a101de) (w 0x174c4db817a8677 0x13943e4854b067f 0x21bc1f2852906c6 0x3c31c86a10676))) (q (q (w 0xe945c684668677 0x13943f38481133e 0x2204436887d08a2 0x18e435080ef0676) (w 0x14a4139433b801e 0x1eac3d6845107ca 0x3ac19d87b50f5e 0x6cc16a82f70612)) (q (w 0x30f41454273926a 0x612145c2d505ee 0x11d41d681a317fa 0x14a4024854b0a92) (w 0x21ba0c2c63307ca 0x6cc18481850516 0xb5417b80ef126a 0xdbc16841858cba)))) (q (q (q (w 0x162400c86b50347 0x614168c88110da 0xb5417b89350056 0x24720c2c65d1602) (w 0x3363d787ad019a 0xcee1f285290c8d 0xcec437428b8516 0x11fc4f68c590516)) (q (w 0x61416a82f701de 0x7ec49a81b3019a 0x2c0406682d104e6 0xac13981fb0cba) (w 0xb5449a82f70366 0xc520c2c52d019b 0x233417686a90102 0x114400c836f0dee))) (q (q (w 0xc2407582d50b12 0x7ee302889f0103 0x9ce27283631555 0xb5417b828b81de) (w 0x14d439981dc85a3 0x192c26384c50a62 0x3ac16a891b123a 0x18140eec9350612)) (q (w 0xcec16881fa8677 0xb5417b80f10056 0x3340c28935037e 0xb462728aaa83f7) (w 0x21d4581827310f1 0x3bc0c280cd03f6 0x96a0c2c2d505ee 0x1af416e80d9118e))))) (q (q (q (q (w 0x25fc0f5804b048e 0x139424083a5151e 0x6fc58187b906c6 0x1ed43d887ab019a) (w 0xbdc01580ef030a 0x68a025c2d5126a 0x6600c84e70b12 0x6b40cc80af0189)) (q (w 0x1adc0bd8795026e 0x72c1d285d301ee 0x1f4c1f285290a96 0x6cc30280191116) (w 0x33616a82f904ce 0x3cc228808b0101 0xcfc240408181e2 0x3bc44584e50fa6))) (q (q (w 0x364302808081b3 0xbe2066c347019a 0x1144040808b0032 0x33444c889f01b3) (w 0x1f8430a40cd85aa 0xc016861d097e 0x145400c808d0ee2 0x181437b82490dfa)) (q (w 0xbe432582470d6a 0x14c3c9401985aa 0x23341768315030b 0x181437b87210d52) (w 0x3c40d1c30901d6 0xd24123801901e6 0xb5406686b50c96 0x220443e80d88033)))) (q (q (q (w 0x108a00cc2d50032 0xbbc3c5813708ea 0xe942e98b8d02f6 0xb5417c81b30a96) (w 0x14a41d083e510ea 0xa6a066c7c910de 0xa4c4db85670782 0x14a41f281cb09ca)) (q (w 0xe3a06cc63311ae 0x138c05381ad8592 0x9d40c0817d01ee 0x18cc06c86a10092) (w 0xe841f2800f0c72 0x33407780498a52 0x64437886d0f92 0x1cf200cc3470612))) (q (q (w 0xd3c375824103e6 0xa0c08d870d0d4e 0x99c18480eb129e 0x33612d854c814f) (w 0x192c1a482470356 0xbe42b68267014e 0xc2407582d509ba 0xdac0d6879481b3)) (q (w 0x1aa4466817900d2 0x227c32582470356 0x3c4040828b0d42 0xd1c31c80d901e6) (w 0x3ac00c86050a5a 0x1bda034c00f0612 0x20618480eb019a 0xf2418a8227033d)))))))) (q (q (q (q (q (q (w 0x92404088cd0db6 0x192c1a482470356 0x3cc16888790d6a 0x21d443880d901de) (w 0xb5400c852d00d2 0x661a3830901d6 0x1c9c3c485d5099d 0x152c37085a3074a)) (q (w 0x22c0d981c50a92 0x1eb429483e508a2 0x1243cd40698f5e 0x1eb403488dd01de) (w 0x139c3d783470612 0x182024c7ab0f6a 0x1cc2030c2d50fde 0x1bec26384c5125a))) (q (q (w 0x192c1a489910b4a 0xc6c0bc80f880d3 0xa7c19686c10e7a 0x22c024806100d2) (w 0x1ed43d887ab08a2 0xc24075804b0032 0x1261e480808033 0x16242e788ad11c1)) (q (w 0x7b418480eb08a2 0xbdc07889350056 0x2334369404b85aa 0xce427588bb02c6) (w 0x3ac32983d706da 0x3c449a802b0612 0xf2034c2d505ee 0x26dc13b829b027a)))) (q (q (q (w 0x3361b181870902 0x6fc44f888109ca 0x1a4470825f0d6a 0x3bc078804b0fa6) (w 0x3ac49a82f70056 0xb540f686050612 0x11442c481248097 0x7b418480eb01fa)) (q (w 0x156410140f985aa 0xdac49f88a7119e 0x1a843ca82c9071e 0x2f74285865d0336) (w 0x3ac31c86f70df6 0x12c1a381ed0612 0x3c16a82f90c0a 0x49603d868e81fb))) (q (q (w 0x464272803d0f2a 0x3f41a486c1113e 0x181402580f90fa6 0x23343038b12807b) (w 0x24940a4814701fb 0x3cc07888e10d82 0x181418480eb007a 0xf602582d503da)) (q (w 0x139407780cd1101 0x9b444f857b10b2 0x97c11e86b504ce 0x7b407c87d3007a) (w 0xf6302804b05aa 0x12e3f787411279 0x3c4470826b192d 0xb5449a82f70056))))) (q (q (q (q (w 0x15ea066c30901d6 0x173c61282d503da 0x169402a8b8c81f3 0x192c2fc819f11b2) (w 0xc24075850b01f2 0x1bec36e86f70e42 0xb540f685cf184a 0xc2407586f70b32)) (q (w 0x309466282d503da 0x98c5d240f98b9e 0x309406680f90293 0x21d443885cf03da) (w 0xf600c82d5007a 0x2c2c27283630b3d 0x71458185a70f72 0x1ec418480eb126a))) (q (q (w 0x5c52440cd8b46 0x139c14f80cc802f 0x1bdc37286fb0bee 0x1ec46128451115a) (w 0x309437d86fd002e 0x11442e7804b115a 0xf43da87b10f56 0x5e18480eb0032)) (q (w 0x5441e983950241 0x2ebc17b82d905da 0xe5a00cc6cb08a2 0x2a3c0cd803d8562) (w 0x6407882ed0c0e 0x1bfc484831b0e62 0x1bec37e86ad132a 0x17f200ccbaf0dee)))) (q (q (q (w 0x20ec29a83e90562 0x1ca43808451099e 0x2ebc13e804b8d4e 0xbdc07882f50056) (w 0x18743d38472819b 0x3fe0e286e101fe 0x187415887a71381 0xe9c29a85330bfa)) (q (w 0x2a3c1e9805107d2 0x3fc5d780cd00de 0xbd417b802b01e2 0x114400c865305ae) (w 0x17542768686819b 0x6432980cd02c7 0x9f422783e2819b 0x3c417a802b0d66))) (q (q (w 0x14d44e5402b85ee 0xbd4015806f151e 0x13ac27686170c96 0x175c4c084a30f12) (w 0x3362288baf019a 0xf8c0a683fd12a9 0xdc41dd890907a6 0x1a9c35987150e52)) (q (w 0x13943f3417d88a2 0x61c11d884a830f 0xf4c0288153035b 0x3cc4ea817d00de) (w 0x88c17a82fb0c2e 0x8e445685d51892 0x11445d780cd047a 0xeec39386e0819b)))))) (q (q (q (q (w 0xc0403b83fd038a 0x11445d7815512aa 0x1dc0178a8e82fb 0x66c01e84ce8397) (w 0x1b940be87270e06 0x71400286e10dd2 0x17542eb845101fe 0x1cba002c2f90396)) (q (w 0x17f41dd82b10e12 0x329418085a70fea 0x17542eb8451175e 0x2a3c06f8ac8807b) (w 0x2b84267417d82a2 0x1cd4383872b0562 0x52c07086190e62 0x12c01e819b02fa))) (q (q (w 0x17542eb8451175e 0xf4a01ec2f90396 0x12025c06f072a 0xcbc1988909007a) (w 0x22c14f8653065a 0x175c228804b019a 0x242446d84ce800b 0xd240d589950e56)) (q (w 0x175c2ea80050c96 0x1144066808b175e 0x1b8439384ce800b 0xf619e81c50806) (w 0xf422785350075 0x13b430b82f90396 0xa7c4c084a309d6 0x1e24228808b175e)))) (q (q (q (w 0x128c4ca403b8246 0xec01ec64b119e 0x33404580050246 0x1c0c158400588a2) (w 0x101403d82ed0bfa 0x2ebc4aa83010c0e 0x114404581ad08a2 0x175c066800501e2)) (q (w 0x2094429403b8baa 0x6ac4ca82ed1212 0x175401d864b0692 0x3340458baf0bae) (w 0x1600280f108a2 0x2c2c3938403099d 0x2604386871109da 0x22c5d7829f069e))) (q (w 0x1e24091803d08a2 0x1144066808b000a 0x211c04a87d2800b 0x181400b80051116) (w 0xb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,594278924311150570084929699865),(3,262470492037476332793527459884),(5,548888),(6,1805979735667294212),(7,983093),(8,1004423673787064453),(9,8117504228575602114695),(10,14631420108),(11,8855446045263690899496),(12,153825244086750637511104446246734851801113),(13,1974497),(14,14647030083887124652050),(15,140753663434911),(16,72845344513005343035793448),(20,18777495623495135274068984734681284617),(21,84566687735244909229040534595684481634409478206201862),(22,37936842579973),(24,137451504132148),(25,1044931881714384936),(26,824250002347991174),(28,1026874044844417049),(31,14765719685),(32,1013428677239939205),(33,33551602667954986151231532),(36,144296672407940112621933042039261602455556),(37,43982142996487),(38,16979730565),(39,2150185501824281222470252531752980),(42,97926681079911213450018841),(45,8486502177489556856873),(46,125909182701788),(47,103913848496181),(48,508950742049398831),(49,67077122302031),(50,125908846542981),(52,3578938598716579684377),(54,463893304023654407),(57,62126970511365),(58,238713322386694149),(60,309519165886922828276472070188),(64,144296672407940112621933042039261132537860),(65,79723788034088),(66,689131016530862120),(67,1080984869465636998),(68,8486502177489556856982),(69,62127776178221),(70,218259904036963),(71,648593671881523241),(72,113260369158277),(73,571995400543421301332213153936),(74,127005875232808),(75,1499188),(76,1108007567412682899),(77,122058072907930),(81,544750443514487765113372721206),(82,1080990919531356200),(83,168797668332686452894987854638712916852740),(84,277331515718263861816842534956),(90,1080961228019515537),(91,69823915547315138395709573),(92,9798992004),(94,153825244167929796851976121043040724066313),(96,2028404385075001378344305879605269),(98,12483674284),(99,972861642218315816),(100,1031422182813761588),(101,12282224680),(104,72845824349043035328356488),(108,2150187988282718978287986532360212),(110,62129319837743),(113,15369699461),(114,9076225970212312391688),(115,14499438108649850052614),(116,132506655170767),(117,1491011),(118,125908578148485),(123,12819202207),(124,279806489213177384788853882905),(125,20771479608897131437806422644989837356),(126,17614238573110246297538437085871013892),(127,166074744742845372760656003015107789602820),(128,9335043408127778586803),(129,81922609283096),(130,16980517089),(131,1253428),(133,118760409899029),(134,140750106124328),(135,6912614447),(136,40878629223165041636819706723983212694),(137,1153060609002496040),(138,1220660),(139,563000535184474158),(142,100617126404136),(145,7382474811),(146,53327991832593),(148,307041170003511150204105900052),(149,4868332938587733470131171579207705),(151,7969849224387309518994),(154,12282224787),(157,122060555935891),(160,9445872508950931800223),(164,62129789444141),(171,55531914371117),(173,126450682740776),(175,74352516934955557950988296),(176,112712559526033),(177,67077793390671),(179,67405731934250948281753745),(182,2271892336428437271148201213296648),(183,122059079737503),(184,120960977428639),(185,1548462),(186,851267750814949517),(187,262462028929455148593148272647),(188,34088551882759),(189,8523427208424942878760),(191,9445872477062141567016),(193,123709689569425),(194,11953940541167540166660),(195,1139454688404643861),(196,563003285842657312),(197,1153024870512451743),(198,16980517093),(200,307041169856090339244085870600),(201,122609238007904),(203,131948911968296),(208,216060880781411),(209,326687689561585585596594957255818560552964),(210,123708816695429),(211,140754468872337),(212,262473514794756239832709087236),(213,14610384314609596538926),(215,123709890969806),(216,2535563661880814667870792604524569),(219,67077122310191),(222,999907981209788583),(224,1076429036928606241),(225,2150190460838805019495259122638869),(226,10773348923201055662084),(227,88255274414892394825711620),(228,95118829191208),(229,508960086690045957),(230,90718635196456),(231,125905154768936),(232,125905155432488),(233,125905692565556),(234,125905155432500),(235,70126147164355527891656745),(236,1810638),(237,2150175607069490846926199471661060),(238,309517050082244041440135389202),(241,56628003282952),(244,56628070391815),(246,56628540227631),(247,1085495068914720932),(248,262460819745340580137078677510),(250,126450683084854),(251,125909182701786),(252,96218475716648),(254,104465886666792),(255,127005875298344),(256,1040418934828884008),(257,122408351399434524518039618),(259,74357830281905344559308935),(261,819750800901324841),(262,100059182432280),(263,16980385945),(264,1360497922055856074592170103423649145459949612),(265,100617260679327),(267,55529901105197),(268,67076719501344),(269,562979093499682854),(272,104466222629009),(273,29139474259987),(274,15101296836),(276,855780689780817940),(277,279805582297267096247418945554),(278,792724804889280552),(279,1044931881714614312),(280,119861264629893),(281,1035949972368121897),(282,1117024664621449257),(283,1044931881580167208),(287,876638),(289,876598),(290,17181171857),(291,67073900716079),(292,1806001728584532012),(293,11419241678048235381226386957899396772557488463897),(294,8449153783441662484497),(295,140750106345617),(296,68723436593188),(297,824250001341005875),(299,72541157635654984176836632),(300,103365905580191),(301,262474118076930293647676858374),(302,8191178623127905362070),(306,138546787385398),(311,1085494519159013581),(312,33854018585813373099032620),(316,1085495064686297128),(317,125359426887780),(318,2028404386586195586886435954958342),(319,1153060609002799278),(321,14351864157159685283844),(322,68176163889199),(323,37783101327077308130410554),(324,20771479608887760934358667785970851845),(326,170161456479579710728414046813134543822889),(327,15101263893),(328,973058653721331985961728704552),(330,562979093499682836),(331,247727118711201797),(332,633901773564580930594052374703),(334,9076834012794574651433),(335,4575269945379467411500),(336,74357793388417197140459718),(337,139104395952302),(341,123709823778975),(343,72544072117637484365684753),(346,11879702568),(347,16980385940),(348,9335043388883237765265),(349,108314177495172),(350,215510721765392),(351,123151745204264),(352,127008492478599),(354,558513431587323951),(355,14905532219789083598901),(356,11879456808),(357,16174686248),(358,623994625623959996607456550921),(366,30239120072723),(367,2619734925730520383492),(368,12282388532),(369,12550823988),(370,1108012516825620615),(371,999899734134218897),(373,120957890150545),(374,1787965337627672585),(375,1040453574210084996),(376,999896434726805646),(382,436871705521192977),(383,103366039601204),(384,307041169856022777004009472032),(385,33853944789819433645621292),(386,846774597487591476),(387,1013431426018902040),(396,1108011414696673332),(398,118759537975431),(399,104465886920854),(400,3320787768321882767364),(401,139104395640886),(402,12282282131),(403,139104396034150),(404,9798975495),(405,563012082741149773),(410,20771337619641134758396913779896107012),(411,1049457473050804276),(414,307042076661112988414421516332),(424,76473413595259693935354001),(426,277332120254960645426268094510),(427,4575287984517189845036),(428,18740379584585983085174805),(429,37782843005095835486142526),(430,32038821863774984626946052),(434,1108009767845453876),(435,2072628),(442,855784546461073567),(443,7969556451925133008937),(446,126453837250584),(448,463901001410486280),(449,76170812696472137985499161),(450,1044962122311065735),(451,1787985132394176518),(456,67704458129435344933036049),(461,463926289104052231),(464,127008962027560),(468,55528894136325),(469,1459221259950268420),(477,1468229558850871302),(482,132506789388328),(483,463924641380319239),(484,30238717452295),(487,109406776229896),(491,6308716599),(495,16980148372),(497,15053020595190753755202),(498,128108608659496),(499,574473393843541145018658127878),(500,53327991848977),(501,77682376290318932411269256),(503,132506789404712),(504,56631426015279),(505,8449626707035288993845),(506,68725986926624),(507,1117024664621465641),(515,454917444944371744),(517,990879338927792168),(520,1117018609252900881),(521,463909248687333417),(524,32040076422541273222185026),(525,8265145766499864264852),(526,1253525),(528,8389271631),(529,990879339263451281),(530,2535563674878353806357027938058284),(531,8523251546600273862791),(532,562979093499682824),(533,1843252),(534,67299590950617525996881557932907003970),(537,8560320682279046193212),(538,8486502191783677780118),(540,127005875388551),(541,454893802491289620),(547,7181475876),(555,2535563674272599466825920662478873),(556,1040435979809374248),(559,68723436593172),(562,1787984032748314628),(565,594277717488728213050876919941),(571,8707908163813708087502),(583,490921499461754888),(591,563005485335617581),(592,8855477605654045278340),(593,67077793251375),(594,74357830281905344559308840),(597,53882311630898),(599,32040076413527476763377691),(601,9076883578784056729640),(603,495452588020785193),(604,77380587593332633128894628),(605,13503566162689428013134),(606,508963389251592199),(607,67076719501380),(608,2535563660369472862852026797801476),(614,119860593524789),(615,1468229558985146436),(618,139104328851662),(620,1085494519158644776),(622,30238247649287),(623,6510313551),(627,508960087898234885),(639,563008233846571060),(645,14646962521644095184916),(649,1044961018638082147),(650,2535563673969962174541594146013188),(651,562980193548214313),(653,68727664771117),(654,125351036878872),(655,277330607363507519032045912080),(659,83572547723273),(664,37782953708079925550268453),(668,17613609726801645310645864016870703108),(669,15101198495),(670,463926290647785513),(671,1108007568016662663),(672,127008089751687),(673,1108005919353200790),(679,15369732229),(685,2535578529251724983796537707946037),(688,56629546967087),(689,88859811125191751070040070),(690,5111711979631564430841787198119977),(691,1031445275578318996),(694,454892702778163205),(696,77380587593332631719485585),(699,972891332254359705),(701,37480611379036149355233300),(702,16980517023),(703,37178380095291269812158530),(704,1085487370991141009),(705,846738858728620095),(706,999919526551478414),(709,76472675504756587238269022),(711,16980517047),(712,8389255239),(717,62128916914217),(718,37480611401553047779131412),(720,309518863323381499694514872361),(724,62129320009773),(725,6752224472041481674793),(730,12282159128),(731,10256853629623823687698),(735,252563344687434986529226924038),(736,77380587593332631518183569),(737,132506252411085),(744,8389238854),(745,125909048271007),(750,13503521126143398363182),(751,1343540),(757,131407076245678),(760,68726725271643),(761,43985028849689),(764,4612194985665668923458),(768,110016861775403971802210345),(770,16107004001),(771,53331481591816),(775,283753167957860360),(778,13503521121195059208270),(797,12282380447),(800,8389255176),(822,56631425687559),(827,14497120409),(828,29138736037893),(829,139104395984992),(832,32040334546334672830668825),(833,16948995716527066676862577939511820292),(849,1751936540138848260),(850,463901000940683289),(852,1787965337157812228),(855,1823994134176776196),(856,3318039),(858,68723168157741),(859,53330877554705),(860,68725852823612),(861,119687567288482864447316023),(862,108097937136992260),(864,33539064520726),(866,3318037),(867,3186967),(871,309519164410985141246384873478),(872,3350807),(876,1301576577401798660),(878,3318049),(879,3350817),(881,3219749),(882,3252517),(883,2662693),(886,3252519),(889,1769972931565568044),(891,1783483730447679532),(893,1819512527466643500),(894,1842030525603495980),(898,14765555764),(900,3350833),(901,32039855007562595975053330),(903,4612194981816908029993),(905,3350845),(907,68726724976693),(909,1013430327178821791),(910,4575269945379467436078),(913,3318085),(917,3252551),(920,14942340130748496445506),(921,218259098591250),(922,14610298737421724516418),(924,224306412544018),(926,33539064520742),(929,118753631723543),(934,3318111),(938,3285359),(939,80273342496875),(946,135805121904694),(963,463904850171043881),(964,62129789829217),(969,1459221259547115524),(985,14905446623357811671084),(1000,441397847553171506),(1004,16980385988),(1007,9297843639466133823521),(1008,219908701577234),(1011,990835900701417493),(1014,138546787024920),(1016,1040455223477526675),(1017,21442624430087),(1019,9076797927365592481817),(1020,9076225970212916428825),(1022,508963385963290661),(1023,309518561313305554164122075180),(1025,30830486412040401280090116),(1027,2150098844208105591415721020260358),(1029,508963388110790697),(1032,2150190453584585897409895756611588),(1037,123155571204192),(1042,563017031214538760),(1045,122408351417453870964113474),(1046,463904300683681833),(1047,563012081197359145),(1048,824241202765029470),(1049,2535581007852144979669328259924014),(1051,68727664648261),(1053,2435213424755130548228),(1058,13503521121195059273806),(1063,32989040254996),(1064,1777731),(1065,262470492037476332793191841836),(1068,59380540940324),(1069,1107986125593870486),(1070,140754468454576),(1071,1085494519158644788),(1081,58829375463477),(1087,2068969203979667413389927084244996),(1097,222657547345936),(1106,17181712603),(1107,8389378110),(1109,113260906135695),(1110,62129789599789),(1111,127008694272207),(1112,9297978736455073431572),(1114,2150098845114873774626535595196422),(1115,33853833920188962826453008),(1117,34088551882774),(1123,32989308706842),(1124,8389509214),(1126,14647012062339038109700),(1127,8389509182),(1130,135802303709236),(1131,120409141010580),(1132,563017031214809165),(1134,30240126828564),(1136,144296838723706290810476723457673614475268),(1137,10671513652),(1139,8855477607855283429522),(1141,12617670708),(1142,125359091056692),(1143,1013428677172691077),(1147,62129319952446),(1150,127008089776263),(1151,252559716987521837668862312452),(1153,563012082741321825),(1156,6510305342),(1159,262463237744553761983627837444),(1160,1548340),(1162,10268893316),(1165,8389361724),(1166,8389492796),(1167,118757524570245),(1169,16107348102),(1170,6308732987),(1172,1134986279256858705),(1173,76171182117838041390874820),(1178,32989040255012),(1180,16980336799),(1181,68725651234869),(1182,62129789739056),(1183,34088551882790),(1184,454917442998018089),(1185,105015642619928),(1187,454892702644117542),(1189,8389492828),(1190,62128917299292),(1194,62128917282848),(1196,1459221260285812740),(1197,43985163067417),(1202,38487470710809),(1204,17614360195764928077464281604348329988),(1206,127008492945558),(1207,113812742529183),(1208,441397847553171511),(1209,14832083052),(1211,508960088904769561),(1212,131953677492356),(1213,4575269963521610596396),(1215,62128917102660),(1217,2040040),(1218,8707709976289488437393),(1221,22542136057876),(1222,12752126013),(1223,563017031214735452),(1225,1108009218089877654),(1226,3910993502292410744876),(1228,30240126844950),(1229,14496727133),(1231,62128917299232),(1232,1044961022799282309),(1234,22542136057878),(1236,14757944752004626006034),(1241,125906027847732),(1242,1062975421308510260),(1243,120958896824467),(1244,508963386433019926),(1245,120960775774260),(1247,68723033874452),(1249,999903581552361495),(1252,454892702174330905),(1254,72543814246061062355009672),(1256,37782842996071042568798252),(1257,56628540252207),(1258,563017031214342189),(1262,454896551270432809),(1265,8191286718314182787207),(1266,62127104794641),(1267,67077793439838),(1268,1031390842704961553),(1270,14698610836),(1271,1108009218089877702),(1272,118760544854163),(1274,454892702778335252),(1276,1085497268072390852),(1277,16107937998),(1279,562979093835259945),(1281,14899667097),(1282,495452588557656105),(1284,16106971203),(1286,8117414156583054655601),(1287,238718270792998917),(1291,1108012515818987670),(1293,67077793103919),(1294,2535573579304956571697381873475628),(1298,118757524684933),(1299,29140346839060),(1310,135255031529622),(1316,68727060881502),(1319,454892702644117512),(1320,15101264025),(1321,1085494519158849702),(1324,123709957914774),(1336,8855121781692070961176),(1349,548905),(1351,62128917086216),(1356,8388993063),(1358,792713258540826705),(1360,9298172442926566744188),(1362,1139540462862303411),(1370,1085494517682135185),(1371,7584178224),(1376,62127104729095),(1378,34088551653395),(1382,8187682863),(1383,37480611536681379444654146),(1385,1153054008510218385),(1388,26391030824985),(1393,936845489248256133),(1401,7584178256),(1407,138553766846531),(1408,16912310332),(1409,68727060865084),(1411,8389484636),(1413,14942340134597927993410),(1416,463924644199129120),(1417,14610298741271156064322),(1418,13355221000),(1420,563012082606932016),(1422,13355319304),(1428,135254829613127),(1434,1135007721545826428),(1436,15089720408761308700718),(1437,2662705),(1442,11732678730510846312494),(1444,53331616104480),(1445,68726255534157),(1447,127008090022023),(1449,4228358193),(1453,1139543212379906212),(1454,1008928926910234782),(1455,53332622385169),(1462,3910993503941745344556),(1466,65965089389670053909351535265074847765),(1472,1085497268072390820),(1473,144296838723706290810587421937615168020501),(1478,62126970576913),(1492,8389156914),(1494,135254427426966),(1503,14497194132),(1504,67074706038837),(1506,8523220018653901873302),(1508,135254830153863),(1522,1010196854899879905402200621122),(1524,16980312217),(1525,2072729),(1526,53331011706888),(1528,2072801),(1529,68727060881470),(1530,53331481886728),(1531,1843348),(1536,53330877685777),(1542,8412201745201760739369),(1550,563017029805056045),(1554,7382458423),(1555,1153060608063275196),(1571,1139536614974398628),(1573,609139043400997663483308130470),(1580,125908712800453),(1582,360325355799781397),(1587,30240126918697),(1590,76473450461723493535613024),(1591,454896551404675113),(1593,463901001746030614),(1597,53331011772433),(1602,508963389050380329),(1603,108311090176097),(1606,15089733919008555704326),(1607,109408789782566),(1613,17181941869),(1615,135255031529670),(1617,7181492262),(1618,17593863929873),(1622,454892702577008665),(1630,123709958062288),(1634,60480052191239),(1638,6913007695),(1640,14765719705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee1dc806f07a5 0x279c03184eb0055 0x37400c865305ae 0x114401d85cf115a) (w 0x48c03c829e8033 0x173c06e88ad0032 0x2824302819708a2 0x1f22002c017000a)) (q (w 0x5c41e886f012a 0x323c0de4019800a 0x20c418f84e903be 0x173c1bc863b027e) (w 0x6443a87c90057 0x1600b8005107a 0x1e944a185b508b1 0x143d78017000a))) (q (q (w 0x1e94015879a8033 0x5c00287b50032 0x269407e899e800b 0x15ea00bc07f1516) (w 0x200a00cc3d7030e 0x13b42c18179158a 0x11444bb83630032 0x139c00b8a8b0b36)) (q (w 0x9143ef40198c0a 0x18e400c86a10fae 0x1430284e7002e 0x1a40d84019801e) (w 0xac23281aa8057 0x64325882508ae 0x181454584e7002e 0x142cd807f151e)))) (q (q (q (w 0x11443fc899e802f 0x540b383888033 0xb0409e84fd016a 0xd8c2728939141a) (w 0xf600782af0f0a 0x1a8412282af0f09 0x5c42087c3007a 0x5e00780050c72)) (q (w 0x2a2c4cf819112a9 0x2ce42ce403d80fe 0x2b3c1dd89090e5e 0x1f9c2c5804b0baa) (w 0x13f44a684d50802 0x2a3c545816f09d2 0x11444bb83b500fe 0x181401e83090b36))) (q (q (w 0xbdc045897a8097 0x124c10484e904a6 0x13424089791246 0xed422884e5030e) (w 0x1fc54783a512ee 0x18dc302803d0b36 0xd8c02587cd0ef6 0x12e302803d0336)) (q (w 0x2f1416987e705ed 0x2d41c7834702e6 0x5bc274894d0986 0x25dc1da8451027e) (w 0x1f5c44787df06f2 0x18e401e804b0d42 0x5c00780050c0a 0x12e14481a8807b))))) (q (q (q (q (w 0x229c2628995051a 0x166c5478a8b129a 0x1fc4128451105e 0x1364bb85910c96) (w 0x13ac146804b10a5 0x20bc4128591009a 0x5c184803d0c96 0x11444bb86051516)) (q (w 0x142cd807f151e 0x132c2208844802f 0x1dc4589850d0a1e 0x181c64688cd0e92) (w 0x1fc4c589a50792 0xf616a8a0f1516 0xe2407b818f05d5 0x21c09e82c1016a))) (q (q (w 0x66c3ca84e5136e 0x211c3e98363007a 0x12e44f888b0c0a 0x2d24026c0510b7d) (w 0x139424083a512ca 0x2a2c4c589a501de 0x15bc1a8823480f3 0x109c1048629154a)) (q (w 0xde44db80870786 0x1f4c3ca836309ca 0x18cc02580790336 0x222c0078639113e) (w 0x1e545ba82fc8097 0xac12283490356 0xae4238c670d6a 0x8741d882f307e5)))) (q (q (q (w 0x20ec02287f30172 0x3c403a807f1516 0xcd444085291316 0x1d44c589a501e2) (w 0xa9203cc6051516 0x246c05782050382 0xde41c7834702e6 0x22c09f80b48117)) (q (w 0x4d403c819b0f2a 0x1a843e9802b0612 0x5c445804b0cba 0x143028a8b0c72) (w 0x19445674017801e 0x25dc1db89e7129a 0x173c3c484031516 0x2772015c07f151e))) (q (q (w 0x214c19e82d70246 0x22b4201802b09d6 0x2a3c54585cf0f12 0xedc03f84511016) (w 0x404109402b92ee 0xae302802a8097 0xcac4ca832d0495 0x25dc3408bf31492)) (q (w 0x2a2c228882f1016 0x1400b86050056 0x25941dc883a8057 0x3bc0788481074a) (w 0x1a0403a898b134a 0x12c00940799516 0x544e6809f00ae 0x22404384fd0156)))))) (q (q (q (q (q (w 0x13941b18379016a 0x4e09a813f1272 0x1e40cd87d30f2a 0x1a04423855109ca) (w 0x27ea025ca8b0c0a 0x1814044807909fa 0xde44d281190aa2 0x181434088470fa6)) (q (w 0x16844ca40579516 0x229c1a385db1236 0x2d4274838f1192 0x154409f85ab0112) (w 0x1f4c1bc8a8b0c0a 0x15c0cd8795108e 0x1a0402586a1113e 0x18e430280170056))) (q (q (w 0x5e00780051516 0x25942f9841f0099 0x3bc2728481074a 0x1fc545898b02a6) (w 0xa0c07381508057 0x283436b86d5008a 0xb5450787c9033e 0x2a94213404b8f16)) (q (w 0xd8c506835106f2 0x21b43e4804d89ca 0x1394025883d0256 0xabc3c5807f1516) (w 0x3c015887510de 0x5c002887906c6 0x154400987c88097 0x21b441e89e90f16)))) (q (q (q (w 0x2a2c43886810256 0x21d443c804b001e 0x1f22025c005002e 0x10443c58057848a) (w 0x54c078833510da 0x2a2c31c80751316 0x1e6007887100fe 0x15c43689e90f15)) (q (w 0x3c4388a8b08ae 0xa04379405780f2 0x67c1c786d702e6 0xb9a043c379016a) (w 0xd241af83f30ba6 0xde405a8087071e 0x21c432589d5027e 0x4ac436852900f2))) (q (q (w 0x15c41e83910f16 0x15e43a800f10de 0x1c8c35781850439 0x24ec33486fb05e6) (w 0x15c3e440799516 0xaa43078a1a80af 0x13a402d87c8810f 0x2fcc524883d06d6)) (q (w 0x1a8402b85510d02 0x21d4438804b0cba 0x145458639002e 0x13f429f4017801e) (w 0x24e42728015141a 0x14a41268c470ef2 0x23743d683470366 0x18cc228843b109e))))) (q (q (q (q (w 0x1e943dc800f0f5e 0xdac1a382208097 0x95410a8313126a 0x1af415c82dd01ae) (w 0xe9454780710a4e 0x12c07784e50902 0x1e9427382d50f72 0x1343bc404b8f36)) (q (w 0x1eac3da8451049a 0x1360078005002e 0x27d417d82d70251 0x1ec402687ad0376) (w 0x1eac3dc87b50b36 0xa8202bc005002e 0x25041da852312de 0x8d43d683a512fe))) (q (q (w 0x3bc272804d0902 0x18cc3da863900ae 0x1400b87ab0f72 0x1eac025879b001e) (w 0x5c3d787b5000a 0x2c6412687ac8097 0x11440078a710ef2 0x9143cd404d8f6a)) (q (w 0x12c32e86a1009a 0x3c00287ab0c72 0x2634427404b802e 0x79c115836b05ba) (w 0x24f415387a50f0e 0x1544009404d8b9e 0x12c2e78257009a 0x5c3da80050f56)))) (q (q (q (w 0x4e00b87b90f36 0x1eb458583e70df5 0x4c481832b1492 0x12f42e783f7115a) (w 0x11442cd804b0aa2 0x5c3da87b10f56 0x3c31c80051516 0x117c085893a800b)) (q (w 0xc09086788027 0x12e36c819e802f 0x4640a786831331 0x18cc3eb84f7147a) (w 0xa5c5f8888f00c2 0x18cc3b2404d8792 0x23bc15d884a80af 0x135c0778483056e))) (q (q (w 0x13d408c8015029e 0x12544f78c9f0922 0x1284020822c80c3 0x22bc0ff82c9064a) (w 0x1f64447884b0f32 0xf4c1e68067074a 0x15c03083b513ca 0x6ba020c495009a)) (q (w 0x22bc3eb82ab0e36 0x13624a8bf1111e 0x1060208061887e 0xdb40a680bd11b9) (w 0xed41e6831307a6 0x28f464f88850232 0x1f5c3f884f702f6 0xb545f8888f0c66))))))) (q (q (q (q (q (q (w 0x248c23e4071892a 0x223c4258b4f09b6 0x1c2044c49517e2 0x248a030c08900c2) (w 0x1840024071969e 0xada020c0050082 0x2154428886900e2 0x106002804101d6)) (q (w 0x12030cbf11131 0xed4248407197e2 0xe940a889650232 0x125415b87d901de) (w 0x27ba044c63300fe 0x10fc550895b076a 0xabc3cc8495009a 0x104007888f0c66))) (q (q (w 0x3e038800500c2 0xa5c12386cf0101 0x10632589d50792 0x2e43bd84d70021) (w 0x150406a84f7002a 0x46441d8a3d1326 0x5540a7806f00ee 0x4624a88af194a)) (q (w 0x232421f84e91979 0x13632585d70946 0x15c0fa828f0021 0x4628084950082) (w 0x2bfa020c8ef08d5 0x440758855014a 0x1cc0cf40118cba 0x1bec04086dd005a)))) (q (q (q (w 0x91c35a845f09ba 0x2b0444940618c96 0xc4c47f82c700a6 0x3cc07881471332) (w 0xb54325824700c2 0xed464f40618a02 0x229c0cf84e913ca 0x140437d89950dba)) (q (w 0xa445c682bc80df 0xd240098b03074a 0x192c4ea804d00de 0x1404008806100ae) (w 0xd2c0404011892a 0x442009c84f09ba 0x14a41f282d312f2 0x18dc0ff8ba90742))) (q (q (w 0x44075885515fe 0x4600780050cba 0x262c026c0ef17ed 0x1be22f853880c3) (w 0xc4c26081e51169 0x1bc07881471332 0x1e2037c2d5141e 0x54407780f11336)) (q (w 0x9ea038c07f0cf2 0x46451e84db00ba 0x2754037805700e2 0x1fc545864b010e) (w 0x1424a837700c2 0x233a008c00f0022 0x16545808ab716a6 0x3e007865d0022))))) (q (q (q (q (w 0x110c225857f11ed 0x4606e8285058a 0x15e51387fd05f5 0x221426d805d1979) (w 0x10fc02b80ef056e 0x173c45685a90292 0x26543444057892a 0xd5c17b861705ae)) (q (w 0x140400885cf01f2 0x3e415b82648023 0x15c00880ef0a02 0x460078a09000a) (w 0x265406e83cb0ac1 0x2fcc22f815501f2 0xf4a02bc64b13aa 0x10640e184210052))) (q (q (w 0x169432588d91492 0xa607885cf0bf2 0xee41e5883b02a5 0xd244ca80dd0ac2) (w 0x3c407c80290d72 0x29245f9805701e6 0x71202bc64b13aa 0x1b8c3638017802e)) (q (w 0x67c17c86d70daa 0x158422a861b0772 0x3e44ca80dd07e2 0x169432589d517e6) (w 0x117c02b85cf0bf2 0x11541dc804a80c3 0xd244ca80dd0ac2 0x3cc07880290d72)))) (q (q (q (w 0x275402b80f900c2 0x28245f98a490c96 0x123421f8b1c8097 0x15e27b84950a76) (w 0x14280804b0021 0x117c4ca404b801e 0xa4254807880c3 0x21c03080f301e2)) (q (w 0x2924340864b13aa 0x1c3c03f8a8b17e6 0x14280804b0022 0x14ec3e7400f801e) (w 0x140078af3087e 0x145f8889e801f 0xb0405c4011801e 0xdac0ca81650053))) (q (q (w 0x8c33c893f0232 0x1f4c040825b09ee 0x222c44884dd048e 0x125426d88e68097) (w 0x18642381ff064a 0x1ad4325845f0095 0xbba025c88b00c2 0x136c29d88af0082)) (q (w 0x13dc02580ef092a 0x14008888b0fa6 0x319c0374011801e 0x229c13888ce8083) (w 0xde4049404b932a 0x2dc05c40618502 0x2740c180ab01a6 0xa0412e80610586)))))) (q (q (q (q (q (w 0x6640b481650096 0x224427b83790136 0x211c5f8889f1116 0x10402788810fa6) (w 0x262c14a81510232 0x1fc448886108be 0x440268bf1113e 0x15a008c00f000a)) (q (w 0x67c03d81510232 0x1bec3e9850b0dba 0x140416a81ed0dee 0x227c4df845f1122) (w 0x1340cb805797e2 0x186008800f000a 0x211c3e984f70465 0x184026855100ae))) (q (q (w 0x3e002800f0022 0xbba008cbf10f71 0x13dc26d8495007e 0x1e6c00787af000a) (w 0x44002403f801e 0x38c05c4011801e 0x125421a813d026e 0x13a42a880050f36)) (q (w 0x1eb45f9836b1492 0x1ec400585f90b4a 0x4400787b50b9e 0xc9c4474005807e) (w 0x15b46368878801f 0x1ec0aa80a70336 0x6cc26e884f05aa 0x15f43bd401191ba)))) (q (q (q (w 0x16042b8403f8f32 0x2b4c0a080f709a2 0x3643e5404d8d2a 0x2d6c34a85c1009a) (w 0x15e1a382cb07de 0x76401189b70171 0x1f5c55a8201014e 0x6cc008803f00ae)) (q (w 0x213c46e84dd068e 0x114c0af401185aa 0x18cc07240578336 0x21e449487df16be) (w 0x1292030c07b0176 0x1a541518c270c66 0xfbc03084e506c6 0xd8c026406f800a))) (q (q (w 0xfbc16586950b82 0x9fc61384b2809b 0x1a5431984e506c6 0x2e427d813a80e3) (w 0x764010840b002a 0x1c43eb8ab50402 0x44077806f007e 0x52007c005001e)) (q (w 0x1f0a008c9390042 0x860928785009a 0x1e143e18ab50021 0x139424083a50d6e) (w 0x212c420802101de 0x3e002800f107a 0x1a7c082801f0fad 0x3e002800f0023))))) (q (q (q (q (w 0xb2c34a817f0f99 0x18a421c4021911e 0x9e41178035070a 0xd60ff83ef0596) (w 0x1360a982df07a1 0x3c00280350041 0x22642be87ce801f 0x3e002800f0043)) (q (w 0x2c4c2498401079d 0x144408c88cd09d2 0x66c22983e916be 0x9bc00a406f80f6) (w 0x764062817100e3 0xc9c00240738966 0x77c1da8a5280ef 0x6cc1d2821d12ca))) (q (q (w 0x1fc2dd8b5b13f2 0x1a540d3803e80f3 0x51c360871c807f 0x2a2c037803e8117) (w 0x303201fc2d5141e 0xc8a037c5930b2e 0x243a01fc06f007e 0x3cc0a386c104c6)) (q (w 0x31bc52781e50446 0x27240dd843b195a 0xfc015886d107a 0x1bc03f8a8b000a) (w 0x18cc03c858f001e 0x22403b800f000a 0x82a015c00f00ee 0xeec2e9804502de)))) (q (q (q (w 0x15a439585e10fae 0x107c224873514a6 0x25942f984a7076a 0x153c0eb83a518b2) (w 0x3a4294857503b2 0x18cc44c8a8b000a 0x3c0158879111e 0xf40458c6e807f)) (q (w 0x142f6884b1162 0x293c65681bb1132 0x21fa01ec00f00fe 0xb4c50780910652) (w 0x1f5c55a81350426 0x77c111803d0612 0xfc44289c90376 0x1443c80610f32))) (q (q (w 0x223c007807f1516 0x1a7c00f400f8056 0xac00787d7003f 0x13ac50e400f800a) (w 0xfd410c84bb0bba 0x142407f402b8c96 0x24d448d80f301e2 0x1ad416a864b109e)) (q (w 0x1f841ee8614807b 0x3c4009403f8e66 0x23430e803f0006 0xf41a481ab0492) (w 0xb5414887670056 0xf632582470d6a 0x1d9c3b480e70a15 0x91c35a802b0792)))))))) (q (q (q (q (q (q (q (w 0x3640ee40618c96 0x12ea037c11b028e 0x17441e98b0b0842 0x2043b8814d00a6) (w 0xdb416386fd0026 0x1bc33c88bb1332 0x91c01e806f80c2 0x221c43788410d6a)) (q (w 0x2e203bc0eb0c96 0x13a417280798276 0x1f3c31984c30742 0xf4583887d047e) (w 0x1d5c2058790807b 0xbcc172813b024a 0x111c31984c309d2 0x2c1c580823f0f9e))) (q (q (w 0x1ad401e806f0cba 0x1dc075864b048e 0x14a426c8072807b 0xd6a037c63301d2) (w 0xdb41eb85b10952 0x122039c7171276 0xea40094049852e 0xf8c25484ba8027)) (q (w 0xf4429784211296 0x14c30e85d107a6 0x51c040803f1332 0x1ec00980f301e2) (w 0x1dc436b8049033e 0x1bf437982490dee 0x1dc037886d00e6 0x91c07586b505aa)))) (q (q (q (w 0xf43e488710c96 0x4e002800f0bda 0x3c401ec70b0a61 0x94438b893b0312) (w 0x8641a482d708be 0x16cc48e403f8c96 0x102c05c40498696 0x2ad441d81d901aa)) (q (w 0xea43c280470402 0x3ac092814f02aa 0x11e3e1806f107e 0x14e3b48b130975) (w 0x31ec0ec8ab50f09 0x54c02280510146 0x3c402982ed0d52 0x5cc02380ef01e6))) (q (q (w 0x86401f804b0502 0x124121864b07ea 0x3ac3e1806f107e 0x4dc211403f8bda) (w 0x2ad40ec840b0172 0xfc0cd87850402 0x1dc009883d0f86 0x4e00780050bda)) (q (w 0x4c184803502b5 0x1040304013800a 0x2a2c4438841007f 0xfa023c07f0852) (w 0xfe03f84291516 0x13a428285030fed 0xfc583823f0c66 0x174c1608078807f))))) (q (q (q (q (w 0x15d40ec854f03ae 0x12a028c0e90a52 0x10a40dd8cad04a2 0x14441f405380fe) (w 0xfc12187c300a6 0x3c00285ed008e 0x144436403f8026 0x54c3e480f1066a)) (q (w 0x20f4020898b00ea 0x1401f887110de 0x3c03f84291516 0x2a6410f403f8026) (w 0x24ea020c64b159a 0x2a2c02580478b42 0x18603f80410852 0x1c5c0d985a31701))) (q (q (w 0x14c025886d04a2 0x21bc03f80410852 0x3c18485ed00c2 0xfc1848243000a) (w 0x6c002400f8026 0x246a007c00f0027 0xde41c483471336 0x10603d8056807f)) (q (w 0x10bc27282990bd5 0xf142dd860b0c22 0x15ec28586ba80a7 0x143202bc30901d6) (w 0x1aa41f18b130956 0x101c02b80f1191a 0x3ac0f682971622 0xb5429283c70612)))) (q (q (q (w 0x2424190897080af 0x167417b83a9158a 0xc2407582d50af6 0xc440ef822e80c3) (w 0xc24458859d0366 0xb2c00782d503da 0x1ce00283c50afa 0x1d603d84530185)) (q (w 0x2c4c0ba8a9d0a1d 0x2bc0a986070232 0x13ec2c2407782e6 0x1e640578077059a) (w 0x3ac1e486a900ea 0x1de0b982cb0612 0x54c05884fd1385 0x235c3cc82cd002a))) (q (q (w 0x7bc07b807700ea 0x6cc12f826104d2 0xc24075893504fa 0xf241e2852d0afa) (w 0x154c343407585aa 0x70c28686510956 0xb3430387931626 0x1c9403a834711ae)) (q (w 0xb541e48c8d0d52 0x14b42be830901d6 0x1d607880f301de 0x8bc0d9898d1269) (w 0x22ec4cc836b03be 0xf140398075028e 0x1ce00282cb001e 0x23840df81571269)))))) (q (q (q (q (q (w 0x3c40a388bb06da 0x15c1e3806101e6 0x3ac16a81ed0a4a 0x1cc44240578612) (w 0x3c02b80050afa 0x1842be887880c3 0x15c3e54061800a 0x1f2434a82cb00a6)) (q (w 0x154400280610fae 0x32c4254057801e 0x1a5408940618afa 0x1403087d70f86) (w 0x1ce1e284b880c3 0x14010805700c1 0x8400880048043 0x861a480688023))) (q (q (w 0x109202bc2d51705 0x2d2c30e806188e2 0x19e44b485150a4a 0x1ad43258bc100ae) (w 0x252a034c2d503da 0xf5422485090606 0x23340a5802d0ada 0x1bdc02b850b00d2)) (q (w 0x2f0435a82d503da 0x1ce2010c0210c96 0xc3c0a780f1191a 0x233c662855d0a0a) (w 0x165c583823f10e6 0x2f0401083e10b2a 0x154c25540218c96 0xc0c2f8894b1192)))) (q (q (q (w 0xf541db844d0e62 0x67c016856d07a2 0x1b7428588cd0296 0x117c37d86f700d2) (w 0x2f0435a82d503da 0x176425740698c96 0x24ec61288c7080a 0x1a402b83490e2e)) (q (w 0x1ad45e0802110e2 0x8632582d503da 0x11242d8803b002d 0x229c3ff8b0b1296) (w 0x265435886e5119e 0x117c12186fb0dee 0x16dc0a84017937e 0x1bec37b86b105da))) (q (q (w 0x88c17c861b036e 0xdac114403b8486 0x176c0db88cf0c36 0xb2c325803b002e) (w 0x117c00285ed0042 0x5e008800f137e 0xe742af81b703e1 0x26fc00b83990012)) (q (w 0x84121864b08be 0x142f6800f0022 0x229c1dc82028013 0x5e37d89950d5e) (w 0x11241fa883718b9 0x158427581c28077 0xec2ed88cf1192 0xf42ad40578c96))))) (q (q (q (q (w 0x94438b893b098a 0x6a400e403d85ae 0x307426281c30e6a 0x3c407980630092) (w 0xf400b864b0076 0x3cc031824300ae 0x5e325803b01e2 0x3ac428803f0f89)) (q (w 0xb2c00480ef002e 0x17b400780110042 0x17b401082bf000a 0x6c0028011001e) (w 0xe6c3c94009800a 0x1c8c35782ed0772 0xee43c940118dee 0x8639186af003b))) (q (q (w 0x1a02008c0110df5 0xa7a01dc1e71946 0xbec16b810f144e 0xf60dc8a0f15b2) (w 0xd5c14f85530fa1 0x88c06f82f7036a 0x54401e883b05b2 0x78c545803b0486)) (q (w 0x233a01ec3b900fe 0x22dc4ca821f0ab2 0x90c01e845f052a 0x1fc0f18a8b0076) (w 0x249417b403f824a 0x7a433688b70c36 0x1244bd88068093 0x6d45138ad88093)))) (q (q (q (w 0x12422f89d080af 0x49401f895b0a0e 0x90c02b81511316 0x1fc0f18a8b0076) (w 0xbdc30d866c807f 0x2fc10f4049900e 0x187436f8555033e 0x10644ac84b10e4a)) (q (w 0xb5c1998925141e 0x262c1ab829f0bb2 0x78c024803f009e 0x54402b803b0486) (w 0x256c1fd8a8b00fe 0x17c201ec03d12ca 0x176427783db0606 0x265434586890e9a))) (q (q (w 0xf41a4864b0df6 0x78c027803f0092 0x544545803b0486 0x142f6805700fe) (w 0xaca01ec009001e 0x7a41cd80551676 0xc0441d804d08a6 0x2694008860705ae)) (q (w 0xec121807f03c6 0x5b2008cccd1516 0x26a4343403f9022 0xacc10f85590aae) (w 0xee4073800d0e02 0x90c01f865305ae 0x3cc07881e30076 0x7a2006ca8b00fe))))))) (q (q (q (q (q (q (w 0x1c9435187090566 0x24944ee87930e3e 0xb5c006895b0a0e 0x5c008819b007e) (w 0x1fc0f180f101e6 0x36545803b0486 0x204437d89c90041 0x3c4079807f1516)) (q (w 0x99415b867a8023 0xec2f6800d01de 0x1c8c00e400d9516 0x18043ae87610d46) (w 0x341a4893b13ba 0x3cc2f6801105ae 0x90c03f81e301e2 0x2d12006ca8b0076))) (q (q (w 0x1c5430b87930ab2 0x323407382f50e4a 0x1b410e885904c6 0x8f40da848f15b2) (w 0x2a2c01d80f3001a 0x1401e807f03c6 0x1e6a004c009001e 0x1400487b90afa)) (q (w 0x16441d3842c801b 0x114c3258bed07aa 0x14cc25f84ce801f 0x158c35480df0c3a) (w 0x674229800f00d6 0x1dc43d6802b0752 0x1bc376872b0dba 0x1e6c0d586fb0dfa)))) (q (q (q (w 0x3422f864b048e 0xb543d8800b0bda 0xd43d288dd109e 0x4600480050f5e) (w 0x4400bc01b0f55 0x2372008c0050012 0x1e94008884f04ce 0x243d78005006a)) (q (w 0x11dc26882a28023 0x3a429485bb0966 0xb7200ec63307de 0x9403580f504b6) (w 0x1dc4015819d001e 0x1bec37e86c50dba 0x131c10840218016 0x30941eb893b0692))) (q (q (w 0x1bc3d6802106da 0x1ec400585ed0f36 0x192c12382d50022 0x1ebc01a87a5001a) (w 0x1400b8009000a 0xe941ef40218012 0x1eb40df8935042e 0x1e9435a87b9003a)) (q (w 0x8400280350012 0x4407780090f5e 0x1e944a1885c8023 0x1564224882a803b) (w 0x47c1e883d51332 0x401680270043 0x1aba013c00b0006 0xf1c5a5861d00c2))))) (q (q (q (q (w 0x1b2401385150a4a 0x237422f86f30df6 0x192c4e982d50016 0xb40128020804f) (w 0x2322001c00b0006 0x18742aa85570406 0xb5432582dd01b6 0x3d400080028043)) (q (w 0x92437d86c30042 0xc4a000c9d30016 0xb541b6825106b2 0x1bcc36480008007) (w 0x274c3d880270006 0x1eaa001c0110012 0x2400180138026 0x4743cd4003801a))) (q (q (w 0x243d280050596 0xd8c03940038006 0x240d981bf0f5a 0x1eb2010c0050d2a) (w 0x24d4136805310b2 0x240088551000a 0x1a54010801d0006 0x2416580030f72)) (q (w 0xba442d401d800a 0x127a010c6370272 0xdc21940258a4a 0x1eb41e281d1046e) (w 0x7f401080b9004a 0xd2c35a87a51286 0x4400282cb003a 0xe001825f0012)))) (q (q (q (w 0x1ebc00280510f35 0x3a008c0090006 0x1d9c015819d00fa 0x319c37986fb0dae) (w 0x3e0dd82510016 0x192c5668a99128d 0x6ec128800f0096 0x142f680110f5a)) (q (w 0x2400680030f62 0x12008c0090026 0x326c42c4013831a 0x1a5400987ad0376) (w 0x1ee40088003000a 0x149c1c040138012 0xd1c1c482a7059e 0xb1c3588001109e))) (q (q (w 0x143c3836b06da 0xc00980110f62 0x10c45340018012 0x1e6c02d84e91192) (w 0x1e944a185510f62 0x142f68001008e 0x4c00880030016 0x2400280170012)) (q (w 0x250c1ba879a8003 0x86c3d282d303be 0x4006851713fe 0x2e2000c0030012) (w 0x316403285d30a7e 0xa1c07d894a8007 0x1646788a71212 0x2812004c4c717c9)))))) (q (q (q (q (q (w 0x366428c730e86 0x4c4042891f0171 0x2008c0c7024e 0x4400040139036) (w 0x5e24c896c8023 0x4600084990021 0x2212006c5cf001a 0x76008888f0a7a)) (q (w 0x1f5c24c8be90001 0x174c33b40258002 0x743c3836b086a 0x40968011111e) (w 0x11f402f8140803b 0x126400e84e50d2a 0xc0a00ec001004a 0x252c03383a517ea))) (q (q (w 0x464004815908fe 0x11c639853d0dfa 0x1f3c3e68109199a 0x145c00081450016) (w 0x1f22013c01118ce 0x742f680270036 0xc0a00dc0010932 0x24266894b07f2)) (q (w 0x10d437e84fd09f6 0x18c651836b06da 0x2c0f387870a7a 0x446338517028a) (w 0x9e000812d0c96 0xac1d28c010339 0x1bcc36e876708fe 0x221c1be80470df6)))) (q (q (q (w 0x145c0a2800b004e 0x9e000801118ce 0xfe423d830312e5 0x13ec0c9886d18b2) (w 0xdb421a84f709fa 0x145c3c3853d06d6 0x4096801118ce 0x7c437402b804e)) (q (w 0x12642f680270056 0x6e00e80010036 0x11ea00ec00d0fa5 0x13ec00a84e1075a) (w 0x220444f843509fa 0x1e1c29e800d06d6 0x9e000812d0022 0x940138beb111d))) (q (q (w 0x1f32013c01b0002 0xaa00ec01b003a 0x321c437400d801a 0xdf4528815908fe) (w 0x344458001028a 0x4013801d025a 0x1f0c00084990036 0xe9458a8576801b)) (q (w 0x27b45df847f099a 0x4b4084815900ce 0x424c8001001a 0x2eb420d8016801b) (w 0x6e24c841d0c66 0x133200ec001001a 0x4b42a18bad177e 0x3420e8633004a))))) (q (q (q (q (w 0x3a012c0010932 0x245407687cb06ee 0x440a287cf0036 0x140400084990aa2) (w 0x440128517001a 0x2e4211808e801f 0x6e0ac823103b2 0x960968543175a)) (q (w 0x10743198011001e 0x424c800d11fa 0x135c2b2808e801f 0x83c266815911de) (w 0x2eb400b801d09e2 0x23f420e86330022 0x760008499001a 0x74009820f0fad))) (q (q (w 0x1f4a00ec00f0002 0x13343e585c306ee 0x5c3e4899303ee 0x343198011175a) (w 0x7400780010932 0x229434f87d2802f 0x6943e5801506ee 0x4c05c88af01da)) (q (w 0x23f40088017024e 0x3c0008499001a 0x23f420e8025003a 0x18cc00880010932) (w 0xef42bb400f801a 0x3e00787c28027 0x4c47e81090035 0x18cc00884990a86)))) (q (q (q (w 0x4007812d001a 0x2eb45ae8cd0801b 0x4cc31b84991406 0x3e00680010a02) (w 0x18ec1748499025d 0x3e00787c88027 0x22ac26680a1019d 0x8419283bd0586)) (q (w 0x2e40c189f1053a 0x28940ae831d011e 0x44007849d1326 0x400681330c6e) (w 0xde40998012801f 0x60068001001e 0x3646b81610029 0xd92007c001020d))) (q (q (w 0x73c2ef40118002 0xdb445b40138002 0x188c16980410622 0x22644888115060a) (w 0x9840d981e303ce 0x403f83810d4a 0x5400f8878802b 0x3200ac5ed0fae)) (q (w 0x1f5c4888799022a 0x21e200bc0010082 0x3a400b801b8856 0x1ee400a888f0c66) (w 0x560008013001e 0x1a9415681cb0345 0x123424a838310f2 0xc2c27483b506de))))))))) (q (q (q (q (q (q (w 0x281425b81190236 0x173c4dc8c85184a 0x312a00ec89f0aa2 0x2e40c58ae30416) (w 0x2c447182c105e2 0x1a843eb891109fa 0xc2431c8501002e 0x1e6400d80010c66)) (q (w 0x7444785290822 0x18e42968015113e 0x4009800f0f72 0xc644d98b34802b) (w 0x54425863705c2 0x5600083670002 0x321200bc00106cd 0xc2407589b903b6))) (q (q (w 0xec42e980288037 0x742e98098803b 0xe944bf83b50f36 0x4dc594401f8c66) (w 0xe942e9801d12ca 0x25c41e40218c66 0xcda012c0010856 0x125c4c18911022a)) (q (w 0x400a88a1004f 0x285a00ac00106ce 0x10ac43740298c66 0x2e405980c48057) (w 0x3dc0ea80310332 0x124c06483050c3e 0x13a41da811905a6 0x229c20983170622)))) (q (q (q (w 0x238c4888115002a 0x278a016c00103ce 0x159c2e980b90912 0x1c142a7800308fa) (w 0xdac1b781170986 0x45446b88e3002a 0x3a403840038002 0x235c001802d0f5e)) (q (w 0x408381151222 0xc600081070f36 0x13ac08c8a590f55 0x164430d8007062a) (w 0x157427485ad076a 0x32142fc8a0511b2 0x3ac0f38bf30b9e 0x1e3d8864b0612))) (q (q (w 0x464240802903b1 0xb6c17283130206 0x3ac453800509d2 0x431987b10612) (w 0x252c419894c806b 0xd41b686fd0012 0x7c0b1879b105e 0xc2407584510b36)) (q (w 0x1c3d787b10c96 0x740a1401f802a 0x1744dd8a3d1792 0x12544578307044a) (w 0x1ebc319801f0f56 0x5401887b5000e 0x1e00081070612 0x3600089110019))))) (q (q (q (q (w 0x2682003c0070025 0x1eca00ec00103aa 0x7e18b831303c2 0x21d2018c0010bbd) (w 0xc01640358856 0x26a2016c0011222 0x17743b387550342 0x192c32088cf114e)) (q (w 0xc340f381e1006f 0x54c06b80c1061e 0x1fc18480eb1316 0x98428f403b8002) (w 0x1a941c081e31946 0x10f201ec07f03ce 0x233c2e680b900b2 0x54471800309fa))) (q (q (w 0x117457180d10002 0xb3c00688d70162 0x1f343c781151222 0x5401d819b007a) (w 0x1f2201fc0010a5a 0xeaa016c86f005a 0xbc41b81c70dce 0xe0401e80bf0be6)) (q (w 0x192c03f81e70d4a 0x10ac016402f8002 0xda016c001007e 0x3040f0830f061a) (w 0xde4c5815301ae 0x5ac06282070171 0x7642b381810022 0x7442f81151222)))) (q (q (q (w 0x18cc07485290aea 0xea008c02d0002 0xda00ec88b005e 0x403f830901d6) (w 0x252c2d189b4805b 0x13f429f84c30172 0x238c010800d0e0a 0x66c3e98795022a)) (q (w 0x43198529002a 0x15440168001006a 0x542968011003a 0x1a940e5801a8023) (w 0x148c39989708037 0x14495891b1626 0x130c56288a71212 0x2444382800302c2))) (q (q (w 0x6c3c787cd022a 0x1144547882f074a 0xc24075865d0c0a 0x1fc32588250bda) (w 0x1600080150022 0x6cc2fc85130ab9 0x79c35285cf1946 0xaa00dc30901d6)) (q (w 0x54008801b000a 0x10442f683f70002 0x1600380130022 0x45c0bb83871625) (w 0xc24075891b09fe 0xf5c37e401b8002 0x20bc00d85050012 0x181400c845112ee)))))) (q (q (q (q (q (w 0x19042f6830901d6 0x1fc3258825010e 0x1fdc2f785f08033 0x229c2ca84e90832) (w 0x54c060830f119e 0x190418480eb1316 0x403f864b104a 0x46428d801e8037)) (q (w 0xc24080290986 0x1f243c58021001a 0x454488842b10e2 0x1b7400080150c96) (w 0x18cc00c801b033e 0x154400a80110a5a 0x4c0088411000a 0x20dc2f94003800e))) (q (q (w 0x252c28d80a907fe 0xc10640058c96 0x404b40078002 0x482003c0070023) (w 0x153c36880b9008a 0x3ac00a84c30012 0x43e188e31086 0x13fc27580048013)) (q (w 0x16000807f0c82 0x262c4d280d70011 0x210c002807f0c82 0x2600a852d01d6) (w 0xe9400485090be5 0x14b400284c30902 0x45400a884301d6 0x74c4c240058002)))) (q (q (q (w 0xe3c4a580f70b46 0x1c1427e82f10986 0x1f0c1d2800d0162 0x104454786a10f0a) (w 0x45448880050bda 0x20f4009807f0cba 0x40018015000e 0x16000842a8007)) (q (w 0x9a001c0110006 0xe00180078002 0xbfa004c0011221 0x4182400d8002) (w 0x5600081148027 0xb8a00cc0010699 0x4471401b8002 0x7e00088ec803b))) (q (q (w 0x2352010c0010071 0x447540278002 0xb60008b6c8057 0x5da017c0010fd9) (w 0x40e640358002 0xe600081c8806f 0x83201dc0010a39 0x6cc00940018002)) (q (w 0xf600482588027 0x6c06282b50f36 0xc40048039001a 0x1f5a01fc00f002a) (w 0xb2c01e4043802e 0xc408680390d42 0x10c00b803d8012 0x1a841f580328087))))) (q (q (q (w 0x1dec1278083015a 0x2e415a81f90082 0xe401b801b018a 0x24015800d004e) (w 0xf432e80150062 0x3601f80430cba 0x3400b803d0f91 0x1cf40f38354801b)) (q (w 0xf8c38980190482 0xb42d889090d12 0x252c28d898f09be 0x192c00f84c31236) (w 0x2c0048017005e 0xc01d800f0f62 0x2005c0030042 0x34010800b0022))) (q (q (w 0x4c35240018006 0xb0429f886f0c46 0x64416886e8017 0x1a8c08c870d0052) (w 0x2c05c802306ba 0x64c0168035158a 0x764325891b0a36 0x7c43c84c309c6)) (q (w 0x540048017003a 0x3c3d58871109a 0x3400080030f92 0x140038001004a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h107 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2677677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4009,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,(R u37 Z1910 37),Z2888⟩,⟨⟨Z172,Z4144,Z172,Z172⟩,Z1129,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u63 Z3226 63)⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R Z1337 u92 92) u122 122),Z2435,Z3546⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1605 u127 127),Z2684,Z3900⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨⟨Z289,Z4165,Z289,Z289⟩,(R u85 Z1168 85),(R u106 Z2261 106),(R Z3311 u127 127)⟩,⟨(R (R Z538 u15 15) u43 43),(R Z1389 u92 92),(R Z2487 u80 80),Z3635⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1050 21),(R u36 Z2016 36),(R (R Z3100 u92 92) u122 122)⟩,⟨(R Z375 u136 136),Z1220,(R Z2325 u105 105),Z3415⟩,⟨(R u107 Z558 107),(R u85 Z1490 85),Z2579,Z3703⟩,⟨Z903,Z1810,Z2793,(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),Z2052,Z3167⟩,⟨(R Z429 u137 137),(R u121 Z1265 121),(R u106 Z2372 106),Z3488⟩,⟨Z618,(R u96 Z1541 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3816⟩,⟨Z941,(R u37 Z1885 37),Z2839,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4014,(R u1 Z11 1),(R u1 Z11 1)⟩,Z982,(R u101 Z1932 101),Z2906⟩,⟨⟨Z179,Z4149,Z179,Z179⟩,(R u21 Z1140 21),(R u107 Z2206 107),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u106 (R u78 Z498 78) 106),Z1341,Z2450,Z3551⟩,⟨Z761,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2696 u100 100),Z3905⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1189,(R u37 Z2278 37),Z3321⟩,⟨Z543,Z1393,(R u121 Z2516 121),Z3644⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1728 36),Z2766,Z3927⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),Z3105⟩,⟨(R Z400 u80 80),(R u96 Z1225 96),(R (R Z2351 u14 14) u42 42),Z3424⟩,⟨Z567,Z1507,(R Z2589 u122 122),Z3749⟩,⟨Z920,(R u36 Z1822 36),Z2802,(R Z3972 u15 15)⟩⟩,⟨⟨⟨Z146,Z4099,Z146,Z146⟩,(R u21 Z1082 21),(R Z2059 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u121 Z1277 121),Z2382,Z3496⟩,⟨(R u78 Z648 78),(R u78 Z1546 78),Z2641,Z3821⟩,⟨Z946,(R u101 Z1891 101),(R Z2856 u127 127),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R u101 Z1936 101),Z2911⟩,⟨⟨(R Z191 u100 100),Z4154,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1144 21),(R u107 (R Z2220 u105 105) 107),(R u96 Z3303 96)⟩,⟨(R u78 Z502 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3603⟩,⟨(R Z771 u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2700,Z3912⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4045,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,(R u101 Z1988 101),(R u121 Z3029 121)⟩,⟨Z335,(R Z1203 u32 32),(R u37 Z2287 37),Z3326⟩,⟨(R u107 Z547 107),(R u21 Z1455 21),Z2548,Z3661⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1758 106),Z2770,Z3934⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4087,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R u36 Z2028 36),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z404 u80 80),Z1231,(R u106 Z2361 106),Z3430⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 Z1527 96),Z2594,Z3757⟩,⟨Z925,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2812,(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4135,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1104 85),(R u57 Z2083 57),Z3187⟩,⟨Z462,Z1293,(R u107 Z2409 107),Z3506⟩,⟨Z660,(R (R Z1574 u15 15) u32 32),Z2645,Z3825⟩,⟨Z957,(R u101 Z1896 101),Z2863,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨⟨(R u78 Z284 78),Z4158,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1158 85),(R u107 (R u106 Z2253 106) 107),Z3307⟩,⟨Z512,Z1381,(R Z2483 u80 80),Z3611⟩,⟨(R Z775 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4051,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),(R u101 Z1998 101),Z3052⟩,⟨(R Z352 u69 69),(R u96 Z1216 96),(R u101 Z2310 101),Z3376⟩,⟨(R u107 Z554 107),(R Z1470 u157 157),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3668⟩,⟨Z897,(R u36 Z1775 36),Z2778,Z3938⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4091,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),Z2045,(R u121 Z3150 121)⟩,⟨(R u1 Z411 1),(R u57 Z1245 57),(R u106 Z2367 106),Z3471⟩,⟨(R Z613 u80 80),(R u96 Z1537 96),Z2613,Z3773⟩,⟨Z931,(R u37 Z1874 37),(R u63 Z2823 63),Z3981⟩⟩,⟨⟨⟨Z158,Z4139,Z158,Z158⟩,(R u85 Z1109 85),(R u106 Z2158 106),(R Z3206 u122 122)⟩,⟨(R u78 Z486 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2417,Z3522⟩,⟨(R u78 Z707 78),(R u96 Z1585 96),Z2677,Z3895⟩,⟨Z968,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,Z979,(R u37 Z1911 37),Z2896⟩,⟨⟨Z173,Z4145,Z173,Z173⟩,(R u21 Z1130 21),(R (R u106 Z2169 106) u122 122),(R u63 Z3227 63)⟩,⟨(R u106 Z495 106),(R (R Z1338 u92 92) u122 122),Z2437,Z3547⟩,⟨(R (R u78 Z721 78) u80 80),(R u96 Z1634 96),Z2686,Z3901⟩⟩,⟨⟨⟨Z35,Z4034,Z35,Z35⟩,Z1016,(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨(R u78 Z290 78),(R u85 Z1170 85),(R u106 Z2262 106),Z3317⟩,⟨Z539,(R Z1390 u92 92),Z2488,Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),Z2753,Z3923⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,(R u21 Z1052 21),(R u36 Z2017 36),(R (R Z3101 u92 92) u122 122)⟩,⟨(R Z379 u136 136),(R u96 Z1222 96),Z2329,Z3417⟩,⟨Z559,(R u85 Z1493 85),Z2583,Z3706⟩,⟨Z904,(R u107 Z1811 107),Z2794,(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),Z2053,Z3178⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),(R u106 (R u78 Z2373 78) 106),Z3489⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 (R u78 Z1542 78) 96),Z2629,Z3817⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),Z2842,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4017,(R u1 Z15 1),(R u1 Z15 1)⟩,Z983,(R u101 Z1933 101),Z2907⟩,⟨⟨Z181,Z4150,Z181,Z181⟩,(R u21 Z1141 21),(R u107 (R Z2217 u105 105) 107),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z499,Z1353,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3557⟩,⟨Z764,(R u96 (R Z1654 u92 92) 96),(R Z2697 u100 100),Z3909⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1034,(R u101 Z1985 101),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩,⟨Z331,Z1194,(R u37 Z2281 37),Z3322⟩,⟨Z544,Z1447,Z2537,Z3645⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1737 u42 42),Z2767,Z3931⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4063,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u36 Z2023 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z401 u80 80),(R u96 Z1226 96),(R (R Z2354 u14 14) u42 42),Z3425⟩,⟨Z570,Z1518,(R Z2591 u122 122),Z3752⟩,⟨Z922,(R u36 Z1825 36),Z2803,(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4100,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1083 21),(R Z2060 u100 100),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u121 Z1280 121),(R u63 Z2385 63),Z3500⟩,⟨(R u78 Z651 78),Z1553,Z2642,Z3822⟩,⟨Z953,(R u101 Z1892 101),(R Z2858 u127 127),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨(R Z192 u100 100),Z4155,(R Z192 u100 100),(R Z192 u100 100)⟩,(R Z1154 u151 151),(R u107 (R Z2222 u105 105) 107),Z3304⟩,⟨(R u106 (R u78 Z503 78) 106),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2472,Z3604⟩,⟨(R Z772 u80 80),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u37 (R u21 Z2710 21) 37),Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4046,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1039 u92 92),(R u101 Z1995 101),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z343,(R Z1206 u32 32),(R u37 Z2291 37),Z3327⟩,⟨(R u107 Z548 107),(R u21 Z1456 21),Z2551,Z3663⟩,⟨Z883,(R Z1761 u100 100),Z2771,Z3935⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),(R u36 Z2029 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z405 u80 80),Z1235,(R u106 (R u78 Z2362 78) 106),Z3445⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 (R u78 Z1529 78) 96),Z2606,Z3765⟩,⟨Z927,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2813,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4136,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1106 85),(R (R Z2086 u42 42) u43 43),Z3198⟩,⟨Z473,Z1305,Z2412,Z3517⟩,⟨(R Z670 u69 69),(R u96 Z1580 96),Z2646,Z3854⟩,⟨Z959,(R u101 Z1898 101),Z2869,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨⟨Z285,Z4159,Z285,Z285⟩,(R u85 Z1159 85),(R u107 Z2255 107),(R u96 Z3308 96)⟩,⟨Z515,Z1384,(R Z2484 u80 80),Z3612⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),(R Z3919 u15 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4052,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1045 21),(R u101 Z1999 101),Z3083⟩,⟨Z353,(R u96 Z1217 96),(R u101 Z2316 101),Z3384⟩,⟨Z555,(R u85 Z1475 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3670⟩,⟨Z898,(R Z1791 u43 43),Z2790,(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),Z2046,(R Z3155 u127 127)⟩,⟨(R u1 Z415 1),(R u57 Z1248 57),(R u106 (R u78 Z2368 78) 106),Z3472⟩,⟨(R (R Z614 u80 80) u92 92),(R u96 (R u78 Z1538 78) 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3774⟩,⟨Z932,(R u37 Z1875 37),(R u63 Z2824 63),Z3982⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4141,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1111 85),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R Z3207 u122 122)⟩,⟨Z488,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u107 Z2421 107),Z3524⟩,⟨(R u78 Z715 78),(R u96 Z1587 96),Z2678,(R Z3897 u15 15)⟩,⟨Z969,(R u37 Z1906 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4012,(R u1 Z9 1),(R u1 Z9 1)⟩,Z980,(R u37 Z1913 37),Z2902⟩,⟨⟨Z175,Z4146,Z175,Z175⟩,(R u21 Z1131 21),(R u107 Z2201 107),(R u63 Z3231 63)⟩,⟨(R u78 Z496 78),(R Z1339 u122 122),Z2439,Z3548⟩,⟨(R u78 Z722 78),(R u96 Z1641 96),Z2688,Z3902⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨(R u78 Z291 78),Z1180,(R u106 Z2265 106),Z3318⟩,⟨Z541,(R Z1391 u92 92),(R u57 Z2490 57),Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,Z2764,Z3924⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,(R u21 Z1053 21),Z2019,(R (R Z3102 u92 92) u122 122)⟩,⟨Z382,(R u96 Z1223 96),Z2332,Z3418⟩,⟨Z565,Z1496,Z2586,Z3742⟩,⟨Z906,(R Z1814 u100 100),Z2796,(R Z3967 u15 15)⟩⟩,⟨⟨⟨Z139,Z4097,Z139,Z139⟩,(R u21 Z1080 21),Z2057,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z437 65),(R u121 Z1271 121),(R u106 (R u78 Z2374 78) 106),Z3491⟩,⟨(R u78 Z645 78),(R u78 Z1543 78),Z2630,Z3818⟩,⟨Z944,(R u101 Z1889 101),Z2851,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,(R u101 Z1934 101),Z2908⟩,⟨⟨(R Z189 u100 100),Z4151,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1142 21),(R u107 (R Z2218 u105 105) 107),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u106 Z500 106),Z1355,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3598⟩,⟨Z765,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R Z2698 u100 100),Z3910⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4043,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1036 u92 92),(R u101 Z1986 101),(R u121 Z3027 121)⟩,⟨Z332,Z1195,(R u37 Z2284 37),Z3323⟩,⟨(R u107 Z545 107),(R u21 Z1449 21),Z2541,Z3649⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1755 106),Z2768,Z3932⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4085,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1061 85),(R u36 Z2024 36),(R u57 Z3111 57)⟩,⟨Z402,Z1227,(R u106 Z2356 106),Z3427⟩,⟨Z576,(R (R Z1521 u14 14) u32 32),(R Z2592 u122 122),Z3755⟩,⟨Z923,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2806,(R Z3974 u15 15)⟩⟩,⟨⟨⟨Z149,Z4133,Z149,Z149⟩,(R u21 Z1085 21),(R Z2062 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z455 u105 105),Z1282,(R u63 Z2390 63),Z3501⟩,⟨Z656,(R u63 Z1566 63),Z2643,Z3823⟩,⟨Z954,(R u101 Z1894 101),Z2859,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨(R Z193 u100 100),Z4156,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1156 85),(R u107 (R u106 Z2250 106) 107),(R u96 Z3305 96)⟩,⟨(R u106 (R u78 Z504 78) 106),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2475,Z3608⟩,⟨(R Z773 u80 80),Z1659,(R u37 (R u21 Z2716 21) 37),Z3914⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4047,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1040 u92 92),(R u101 Z1996 101),(R u121 Z3040 121)⟩,⟨Z344,(R u96 Z1213 96),(R Z2299 u173 173),Z3328⟩,⟨Z550,(R u21 Z1458 21),Z2560,Z3665⟩,⟨Z894,Z1765,Z2776,Z3936⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4089,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R u36 Z2030 36),(R u121 Z3137 121)⟩,⟨Z406,(R u57 Z1239 57),(R u78 Z2365 78),Z3469⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1530 96),Z2607,Z3767⟩,⟨Z929,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u63 Z2814 63),(R Z3978 u15 15)⟩⟩,⟨⟨⟨Z155,Z4137,Z155,Z155⟩,(R u85 Z1107 85),(R u106 Z2154 106),Z3200⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u107 Z2413 107),Z3519⟩,⟨(R u78 Z705 78),(R u96 Z1582 96),Z2674,Z3866⟩,⟨Z962,(R u101 Z1901 101),Z2875,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z287 78),Z4162,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1166 85),(R u107 Z2256 107),(R u96 Z3309 96)⟩,⟨Z520,Z1387,(R Z2485 u80 80),Z3613⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3920⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),Z2009,Z3095⟩,⟨Z370,Z1218,(R u101 Z2317 101),Z3412⟩,⟨(R u107 Z556 107),(R u85 Z1482 85),(R (R Z2566 u58 58) u178 178),Z3697⟩,⟨Z899,(R u107 Z1808 107),Z2791,(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4093,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2047,Z3158⟩,⟨(R u1 Z420 1),(R u57 Z1251 57),(R u78 Z2370 78),Z3473⟩,⟨(R (R Z616 u80 80) u92 92),(R u96 Z1539 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3810⟩,⟨Z933,(R u37 Z1879 37),Z2829,Z3983⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4142,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1112 85),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R Z3209 u122 122)⟩,⟨(R u106 Z489 106),Z1331,(R u107 Z2426 107),Z3525⟩,⟨(R (R u78 Z718 78) u80 80),Z1591,Z2680,Z3898⟩,⟨Z970,(R u37 Z1907 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4013,(R u1 Z10 1),(R u1 Z10 1)⟩,Z981,(R u37 Z1914 37),Z2903⟩,⟨⟨Z178,Z4148,Z178,Z178⟩,(R u21 Z1133 21),(R u107 Z2205 107),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z497 78),(R (R Z1340 u92 92) u122 122),Z2444,Z3550⟩,⟨(R (R u78 Z723 78) u80 80),(R u96 Z1647 96),Z2691,Z3904⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1022,(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨(R Z296 u69 69),Z1182,Z2276,Z3319⟩,⟨(R u107 Z542 107),(R Z1392 u92 92),Z2511,Z3642⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1724 36),Z2765,Z3926⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4061,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1057 21),Z2020,(R (R Z3104 u92 92) u122 122)⟩,⟨Z385,Z1224,Z2343,Z3422⟩,⟨Z566,Z1500,(R Z2588 u122 122),Z3743⟩,⟨Z908,(R u36 Z1819 36),Z2797,(R Z3968 u15 15)⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,(R u21 Z1081 21),(R Z2058 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z440 65),(R u121 Z1274 121),(R u78 Z2375 78),Z3495⟩,⟨(R u78 Z647 78),(R u78 Z1545 78),Z2640,Z3820⟩,⟨Z945,(R u101 Z1890 101),(R Z2854 u127 127),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,Z988,(R u101 Z1935 101),Z2909⟩,⟨⟨(R Z190 u100 100),Z4152,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1143 21),(R u107 (R Z2219 u105 105) 107),Z3302⟩,⟨(R u106 Z501 106),Z1358,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩,⟨Z766,(R u96 (R Z1656 u80 80) 96),(R Z2699 u100 100),Z3911⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u92 92),(R u101 Z1987 101),(R u121 (R u107 Z3028 107) 121)⟩,⟨Z334,Z1201,(R u37 Z2285 37),Z3325⟩,⟨Z546,(R u21 Z1452 21),Z2547,Z3651⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1756 106),Z2769,Z3933⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4086,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),Z2025,(R u57 Z3112 57)⟩,⟨(R Z403 u80 80),(R u96 Z1228 96),(R u78 Z2359 78),Z3428⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u32 32),(R Z2593 u122 122),Z3756⟩,⟨Z924,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u63 Z2811 63),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4134,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1103 85),(R Z2063 u100 100),Z3186⟩,⟨Z459,Z1288,(R (R Z2404 u15 15) u43 43),Z3505⟩,⟨Z657,(R u63 Z1571 63),Z2644,Z3824⟩,⟨Z956,(R u101 Z1895 101),Z2862,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4157,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1157 85),(R u107 (R u106 Z2252 106) 107),(R u96 Z3306 96)⟩,⟨(R u106 Z505 106),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2482,Z3610⟩,⟨(R Z774 u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3915⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4048,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1041 u92 92),(R u101 Z1997 101),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R Z349 u69 69),Z1215,(R u101 Z2304 101),Z3372⟩,⟨(R u107 Z551 107),(R u21 Z1462 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3666⟩,⟨Z896,(R u36 Z1771 36),Z2777,Z3937⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),Z2031,(R u121 Z3138 121)⟩,⟨(R u1 Z408 1),(R u57 Z1242 57),(R u106 Z2366 106),Z3470⟩,⟨(R (R Z612 u80 80) u92 92),(R u78 Z1536 78),Z2610,Z3769⟩,⟨Z930,(R u37 Z1873 37),(R u63 Z2815 63),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4138,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1108 85),(R u106 Z2156 106),(R Z3205 u122 122)⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u107 Z2415 107),Z3521⟩,⟨(R u78 Z706 78),(R u96 Z1584 96),Z2675,Z3868⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨(R u78 Z288 78),Z4163,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1167 85),(R u107 Z2259 107),(R u96 Z3310 96)⟩,⟨(R (R Z534 u15 15) u43 43),(R Z1388 u92 92),(R Z2486 u80 80),Z3632⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3921⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1049 21),Z2011,(R Z3099 u122 122)⟩,⟨Z373,(R u96 Z1219 96),(R u101 Z2322 101),Z3413⟩,⟨(R u107 Z557 107),(R u85 Z1487 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3701⟩,⟨Z901,(R u107 Z1809 107),Z2792,(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z2051,Z3166⟩,⟨(R u1 Z421 1),Z1256,(R u78 Z2371 78),Z3475⟩,⟨(R (R Z617 u80 80) u92 92),(R u96 (R u78 Z1540 78) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3811⟩,⟨Z936,(R u37 Z1880 37),Z2838,Z3984⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4143,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1128,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R Z3210 u122 122)⟩,⟨(R u78 Z491 78),(R (R Z1336 u92 92) u122 122),(R Z2432 u127 127),Z3545⟩,⟨(R (R u78 Z719 78) u80 80),Z1596,Z2682,Z3899⟩,⟨Z971,(R u37 Z1908 37),Z2887,Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
