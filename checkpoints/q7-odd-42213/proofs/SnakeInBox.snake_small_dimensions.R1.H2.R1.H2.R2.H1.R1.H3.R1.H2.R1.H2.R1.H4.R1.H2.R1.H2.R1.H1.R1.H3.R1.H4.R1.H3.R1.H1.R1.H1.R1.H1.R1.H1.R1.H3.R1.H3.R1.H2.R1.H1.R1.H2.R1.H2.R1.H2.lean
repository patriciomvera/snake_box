import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 7449468967) (lf 14698602707) (lf 1153060609606910172)) (node (node (lf 112710479126669) (lf 14227955796) (lf 112710479126669) (lf 112710479126669)) (lf 855785096552530086) (lf 123709890978005) (lf 3227941)) (node (lf 1270046982634954770) (lf 17114325175) (lf 15504023779) (lf 3424585)) (node (lf 8412526037914533249156) (lf 1925339) (lf 13503584176538449985582) (lf 3359091))) (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (lf 3288670225) (lf 1540282755446358086) (lf 141304359002361)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 8254906427) (lf 9298167940976811344076) (lf 3260715)) (node (lf 990879889489084556) (lf 6778626117) (lf 1612349146651181126) (lf 3424597)) (node (lf 100617059360903) (lf 15906611405) (lf 2105553) (lf 3383707))) (node (node (node (lf 9597689991) (lf 125356405981236) (lf 9597689991) (lf 9597689991)) (lf 12282405043) (lf 123159866687700) (lf 3260675)) (node (node (lf 1812127763) (lf 2031851) (lf 1812127763) (lf 1812127763)) (lf 4094074909) (lf 15101321435) (lf 3359031)) (node (lf 10805813393) (lf 6912925767) (lf 2039977) (lf 3293535)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 1728691) (lf 15771762704))) (node (node (node (lf 73733) (lf 138550679928886) (lf 73733) (lf 73733)) (lf 103366241173668) (lf 53332555817045) (lf 3277077)) (node (lf 3691175943) (lf 1135011022429847708) (lf 53332690051153) (lf 3408193)) (node (lf 24741763391493) (lf 180325276237892) (lf 13429788191944845393964) (lf 3359079)) (node (lf 7315234853) (lf 14027448465) (lf 17114816731) (lf 15771861020)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 6241820741) (lf 1153060608667254972)) (node (node (lf 112711552966797) (lf 139652204838996) (lf 112711552966797) (lf 112711552966797)) (lf 855784546461073558) (lf 121510733455517) (lf 3227943)) (node (lf 14698127515) (lf 175926021685296) (lf 59930162274341) (lf 3162443)) (node (lf 56628003282983) (lf 6241787981) (lf 17114718415) (lf 3252619))) (node (node (node (lf 9463472261) (lf 125355600674856) (lf 9463472261) (lf 9463472261)) (lf 97318390276241) (lf 119311441649815) (lf 141304358969569)) (node (node (lf 10035389090457605750792) (lf 126459138850916) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12685107355) (lf 53332690034775) (lf 3211569)) (node (lf 12819112087) (lf 55531042086981) (lf 15504007367) (lf 3359063)) (node (lf 8486285992611741450374) (lf 5436465223) (lf 1007715) (lf 3506559))) (node (node (node (lf 11208351879) (lf 16644472884) (lf 11208351879) (lf 11208351879)) (lf 12282388627) (lf 1794139) (lf 3350935)) (node (node (lf 434195) (lf 17047576702) (lf 434195) (lf 434195)) (lf 8389107741) (lf 140202833862863) (lf 3506487)) (node (lf 123156108116112) (lf 56630687883271) (lf 909419) (lf 3408225)) (node (lf 876603) (lf 14966972559) (lf 141303956054201) (lf 10469269532))) (node (node (node (lf 2751602697) (lf 15033983072) (lf 2751602697) (lf 2751602697)) (lf 30239992635415) (lf 68725718605853) (lf 3293463)) (node (lf 47832446984199) (lf 8523341883) (lf 193520556818512) (lf 3522881)) (node (lf 55528894341157) (lf 180325276221448) (lf 16980484301) (lf 3506535)) (node (lf 12684992677) (lf 15101206673) (lf 2072701) (lf 11274616867)))) (node (node (node (node (lf 1335431) (lf 2031651) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 120960776315090) (lf 1720444884832075838)) (node (node (lf 9731956871) (lf 14362173526) (lf 9731956871) (lf 9731956871)) (lf 136901614280873) (lf 123709890928797) (lf 3408169)) (node (lf 4093878299) (lf 21475344432) (lf 1603340847750348836) (lf 3293515)) (node (lf 56628540203047) (lf 7315497029) (lf 140203773255855) (lf 3375485))) (node (node (node (lf 13221601413) (lf 16644374568) (lf 13221601413) (lf 13221601413)) (lf 797232803100295312) (lf 999917878962176150) (lf 17249050849)) (node (node (lf 7674566190327676371080) (lf 138553766936676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9224227824150620029082) (lf 69825498701903) (lf 3227955)) (node (lf 12819062927) (lf 117111747289221) (lf 1892581) (lf 3490135)) (node (lf 22542605918217) (lf 6375989319) (lf 811059) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 116560447045686) (lf 13356032135) (lf 13356032135)) (lf 4094074917) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 696349) (lf 139100906021045) (lf 14967070935) (lf 3522875)) (node (lf 417827) (lf 127007486173319) (lf 1958123) (lf 3514795)) (node (lf 1925293) (lf 6510223439) (lf 8523849851) (lf 100066027552796))) (node (node (node (lf 92368171745412) (lf 1925315) (lf 92368171745412) (lf 92368171745412)) (lf 1396146124410372118) (lf 68725987057741) (lf 3473689)) (node (lf 118209782145171) (lf 69823216705591) (lf 123709890896033) (lf 3293509)) (node (lf 99517145063557) (lf 1486246157188972620) (lf 139104127590573) (lf 3309933)) (node (lf 15906349229) (lf 6107603027) (lf 1711436586065690684) (lf 12214255651)))) (node (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719401) (lf 1761367) (lf 1153061709118554302)) (node (node (lf 11745222791) (lf 139652339056726) (lf 11745222791) (lf 11745222791)) (lf 4228358203) (lf 139103053717709) (lf 3522857)) (node (lf 103914386186381) (lf 1728707) (lf 1062975421309026468) (lf 3342673)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 1958065) (lf 3473789))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 123709622509781) (lf 3187075)) (node (node (lf 7674638256168252833928) (lf 16644882534) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107771) (lf 12913288357932669026382) (lf 3424565)) (node (lf 999903581619568790) (lf 1026937276495052932) (lf 16711999657) (lf 3178845)) (node (lf 1333088032240467976) (lf 14027448519) (lf 2056403) (lf 123154966773776))) (node (node (node (lf 2751537159) (lf 126456051843126) (lf 2751537159) (lf 2751537159)) (lf 103916265447589) (lf 14967070931) (lf 3293455)) (node (lf 10182981059645553131524) (lf 139100905971869) (lf 17114587351) (lf 3309885)) (node (lf 1466531) (lf 1035941177349128326) (lf 68726792429645) (lf 3424613)) (node (lf 1417261) (lf 53331750395921) (lf 8523833403) (lf 123155772080156))) (node (node (node (lf 42333143965709) (lf 117661971955796) (lf 42333143965709) (lf 42333143965709)) (lf 101717107957911) (lf 68725718556701) (lf 3293467)) (node (lf 118209782145159) (lf 140200551866551) (lf 9445746397716005126304) (lf 3293511)) (node (lf 125906229436549) (lf 1695939) (lf 69826438291535) (lf 3285391)) (node (lf 3288719399) (lf 12470404365078758055954) (lf 141304224768189) (lf 14228414548))))) (node (node (node (node (node (lf 155653) (lf 15301640227) (lf 155653) (lf 155653)) (lf 4228243471) (lf 14430134419) (lf 1153060609606910140)) (node (node (lf 112711552868493) (lf 15772319828) (lf 112711552868493) (lf 112711552868493)) (lf 855785096552530070) (lf 139103322218715) (lf 3309861)) (node (lf 1270064574820999186) (lf 17114325167) (lf 8634112179769926238370) (lf 3457353)) (node (lf 1368103) (lf 1053962173398220994) (lf 17114718439) (lf 3391859))) (node (node (node (lf 303109) (lf 116559507521576) (lf 303109) (lf 303109)) (lf 11215841098488869093392) (lf 1540282755446358038) (lf 17249067261)) (node (node (lf 44533509398537) (lf 16644833376) (lf 44533509398537) (lf 44533509398537)) (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 3309867)) (node (lf 990895282853224602) (lf 6778691653) (lf 1612349146651181094) (lf 3473749)) (node (lf 127005875364007) (lf 14832738445) (lf 2105521) (lf 3408255))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 136354006221012) (lf 3293443)) (node (node (lf 14161207443) (lf 16912449643) (lf 14161207443) (lf 14161207443)) (lf 8389107765) (lf 123710025162959) (lf 3408183)) (node (lf 15100813469) (lf 5839052807) (lf 136354878750888) (lf 3318163)) (node (lf 385069) (lf 16040714439) (lf 137454121795762) (lf 16644177936))) (node (node (node (lf 2751537157) (lf 139650191573046) (lf 2751537157) (lf 2751537157)) (lf 103366442524836) (lf 68725987057755) (lf 3293461)) (node (lf 5838659591) (lf 1135011022027194524) (lf 1585320401457348688) (lf 3440961)) (node (lf 55528357437477) (lf 1477224662940811272) (lf 16980484325) (lf 3408231)) (node (lf 7315365933) (lf 15101206733) (lf 17114816699) (lf 16644276252)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 1531274456545771588) (lf 2089087)) (node (node (lf 918828892453707908) (lf 123159664394326) (lf 918828892453707908) (lf 918828892453707908)) (lf 101717107974313) (lf 139103053766813) (lf 3309863)) (node (lf 12550627475) (lf 175926021685296) (lf 1603340847750594628) (lf 3195211)) (node (lf 30239321546759) (lf 7315529805) (lf 17114718383) (lf 3449251))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 11879686313) (lf 118211661586583) (lf 17249067233)) (node (node (lf 10035389090457605734408) (lf 15301697636) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16845873339) (lf 69825498701915) (lf 3244337)) (node (lf 14966595735) (lf 55531042021381) (lf 16040911047) (lf 3408215)) (node (lf 8486322021408760414342) (lf 6376005711) (lf 1007699) (lf 3539327))) (node (node (node (lf 13355835527) (lf 138550545711156) (lf 13355835527) (lf 13355835527)) (lf 6863008549520194945170) (lf 6376104027) (lf 3416479)) (node (node (lf 696339) (lf 16913465468) (lf 696339) (lf 696339)) (lf 68723570810925) (lf 15101321423) (lf 3522871)) (node (lf 1335331) (lf 12027736550504854511622) (lf 876643) (lf 3440993)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 16711884985) (lf 10940022812))) (node (node (node (lf 335881) (lf 15302418532) (lf 335881) (lf 335881)) (lf 34638307581975) (lf 53332555767885) (lf 3375385)) (node (lf 10256777044238822162438) (lf 4228309039) (lf 193520556802128) (lf 3547567)) (node (lf 88253503491431971867082756) (lf 745549) (lf 16980484269) (lf 3539303)) (node (lf 11611185293) (lf 1008921229322190992) (lf 68727732019293) (lf 11275624488)))) (node (node (node (node (lf 1597575) (lf 2031779) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 118761551708356) (lf 1720444884831944766)) (node (node (lf 96216999387271) (lf 15772336214) (lf 96216999387271) (lf 96216999387271)) (lf 101717040857256) (lf 139103322218701) (lf 3424553)) (node (lf 6241624093) (lf 21475328048) (lf 15906676901) (lf 3342667)) (node (lf 56628540137479) (lf 7315628109) (lf 9372022478413690945710) (lf 3391869))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 972895731106496662) (lf 17249018081)) (node (node (lf 7674638247921714299016) (lf 139653278580836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1548349) (lf 69825364451415) (lf 3277107)) (node (lf 14966546575) (lf 125908377182341) (lf 16711999717) (lf 3539287)) (node (lf 26940786647049) (lf 7449731143) (lf 679987) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1387141674136125476) (lf 14967087323) (lf 3547567)) (node (lf 434181) (lf 139100906021021) (lf 17114587355) (lf 3178813)) (node (lf 811043) (lf 127008023044231) (lf 1925347) (lf 3539297)) (node (lf 1532079) (lf 5436465169) (lf 8389615707) (lf 13087506460))) (node (node (node (lf 92368641532038) (lf 2031811) (lf 92368641532038) (lf 92368641532038)) (lf 1396149973036613654) (lf 53332555702301) (lf 3490073)) (node (lf 12282159239) (lf 69823216672815) (lf 9445746397716005191888) (lf 3342661)) (node (lf 125906229469349) (lf 1695949) (lf 130307497500845) (lf 3342701)) (node (lf 15906218125) (lf 5704933395) (lf 1711436586065559612) (lf 12215148598)))) (node (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 3288719377) (lf 52232641470535) (lf 1153061709118423230)) (node (node (lf 13892706439) (lf 125359358771296) (lf 13892706439) (lf 13892706439)) (lf 8254890043) (lf 121510330736797) (lf 3162411)) (node (lf 121506572230797) (lf 1859779) (lf 1892455) (lf 3342675)) (node (lf 100617059377319) (lf 14832738501) (lf 2105581) (lf 3506557))) (node (node (node (lf 2617434119) (lf 116560312827956) (lf 2617434119) (lf 2617434119)) (lf 3959873587) (lf 136903762043093) (lf 3195139)) (node (node (lf 188435) (lf 138553901154406) (lf 188435) (lf 188435)) (lf 68723570860085) (lf 12913288357382577635406) (lf 3473717)) (node (lf 999903581619568782) (lf 1630279) (lf 2040037) (lf 3277149)) (node (lf 1333091880732508168) (lf 14966989007) (lf 2056371) (lf 125353990062096))) (node (node (node (lf 73735) (lf 12214689846) (lf 73735) (lf 73735)) (lf 846777897163571364) (lf 16846151899) (lf 3440913)) (node (lf 1237015) (lf 139100905906333) (lf 17114587343) (lf 3277119)) (node (lf 1859747) (lf 5436399685) (lf 68726792429613) (lf 3457381)) (node (lf 3288703013) (lf 6510223377) (lf 17114833147) (lf 125354795368476))) (node (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (lf 105015777091735) (lf 68725718491165) (lf 3326235)) (node (lf 963870385950048390) (lf 17114325179) (lf 9445746397715736690848) (lf 3342663)) (node (lf 6641602578041397330052) (lf 1794255) (lf 69826438291503) (lf 3309935)) (node (lf 4228259887) (lf 14430150867) (lf 139105067180253) (lf 14362001443))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15302156388) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 7449600047) (lf 8043744303020015894674) (lf 1153060609606779068)) (node (node (lf 95118293049477) (lf 16644735060) (lf 95118293049477) (lf 95118293049477)) (lf 828762948696850582) (lf 123709890977949) (lf 3326245)) (node (lf 10537361555) (lf 1144019321196298414) (lf 1876069) (lf 3490121)) (node (lf 30239724216359) (lf 1679437) (lf 16040911055) (lf 3424627))) (node (node (node (lf 565253) (lf 117659019165736) (lf 565253) (lf 565253)) (lf 11879702697) (lf 1540278906820018198) (lf 141304359002337)) (node (node (lf 10035244958226898321416) (lf 138553498501216) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12819341499) (lf 9298154428528259072156) (lf 3326251)) (node (lf 990895282853224588) (lf 5704818693) (lf 1612345298024710182) (lf 3490133)) (node (lf 127005875298439) (lf 8707854109071898083468) (lf 1712305) (lf 3441023))) (node (node (node (lf 11208302727) (lf 12080472116) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 136354476007638) (lf 3318163)) (node (node (lf 945853788618670227) (lf 16913358972) (lf 945853788618670227) (lf 945853788618670227)) (lf 4094009373) (lf 140202833862871) (lf 3424567)) (node (lf 15100813457) (lf 6912794631) (lf 1925227) (lf 3342687)) (node (lf 483373) (lf 13893165199) (lf 17249018073) (lf 138548129792016))) (node (node (node (lf 2751602697) (lf 14228676692) (lf 2751602697) (lf 2751602697)) (lf 1499191) (lf 53332555816989) (lf 3227927)) (node (lf 5838921751) (lf 1564735) (lf 193520556818524) (lf 3473729)) (node (lf 55528894308389) (lf 180324605132808) (lf 15906676941) (lf 3424615)) (node (lf 11879686309) (lf 123709085556881) (lf 16846119099) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 121510599237843) (lf 69826438225983)) (node (node (lf 1171471) (lf 125358687682646) (lf 1171471) (lf 1171471)) (lf 136901614297269) (lf 123709890928845) (lf 3326247)) (node (lf 14698373275) (lf 21475344444) (lf 1603340847750594596) (lf 3244363)) (node (lf 56628540153895) (lf 5436448781) (lf 16040714415) (lf 3187075))) (node (node (node (lf 13221568645) (lf 11275165736) (lf 13221568645) (lf 13221568645)) (lf 11879686289) (lf 122609976533143) (lf 17249050873)) (node (node (lf 114909770817679) (lf 15772450916) (lf 114909770817679) (lf 114909770817679)) (lf 12819325107) (lf 53332690001999) (lf 3309873)) (node (lf 12819062935) (lf 11953940565911115702276) (lf 131407143297191) (lf 3424599)) (node (lf 1384489) (lf 7449747535) (lf 1007667) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 139650057355316) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 6376087635) (lf 3449251)) (node (node (lf 237573) (lf 17047683198) (lf 237573) (lf 237573)) (lf 95509714816837451367415836) (lf 17114603743) (lf 3359035)) (node (lf 303139) (lf 127008023109831) (lf 1007723) (lf 3473761)) (node (lf 1433773) (lf 8781650092566125265038) (lf 140754200232120) (lf 92369446043676))) (node (node (node (lf 92918464454791) (lf 15436636262) (lf 92918464454791) (lf 92918464454791)) (lf 1396149973036711974) (lf 68725987057749) (lf 3408153)) (node (lf 12282159251) (lf 8523341879) (lf 123710025212065) (lf 3178821)) (node (lf 88255274414894044026257412) (lf 745551) (lf 15906480301) (lf 3178861)) (node (lf 15906218149) (lf 1728595) (lf 68726792364093) (lf 12080021539)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 120960574963908) (lf 1720444884026638398)) (node (node (lf 11745239183) (lf 16644751446) (lf 11745239183) (lf 11745239183)) (lf 136351858475176) (lf 123709890863261) (lf 3457321)) (node (lf 10478164998020038606860) (lf 1614019) (lf 15369543845) (lf 3178833)) (node (lf 88858040197222780681601030) (lf 14027432133) (lf 1958125) (lf 3416479))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 3691421747) (lf 999917878962077846) (lf 1157564759124410592)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124085) (lf 69825364418639) (lf 3375413)) (node (lf 855771900466610318) (lf 954875284410613892) (lf 2040039) (lf 3359067)) (node (lf 10920688686960707141640) (lf 7449862223) (lf 1666398938913718322) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 103916265447603) (lf 16846135515) (lf 3383707)) (node (lf 696325) (lf 103915996946589) (lf 140202699579599) (lf 3244349)) (node (lf 1351843) (lf 1035945575865442498) (lf 2056427) (lf 3375461)) (node (lf 1925295) (lf 6510223437) (lf 8389615675) (lf 116558702215196))) (node (node (node (lf 92368641532036) (lf 16913031292) (lf 92368641532036) (lf 92368641532036)) (lf 11437260579116744491030) (lf 68725987057693) (lf 3522841)) (node (lf 14429642887) (lf 11732696719070832541742) (lf 8302034753247350751392) (lf 3211591)) (node (lf 99517413499013) (lf 1679555) (lf 9298226494919463764140) (lf 3211631)) (node (lf 8707709976289488437388) (lf 6107619411) (lf 14020088513050138345532) (lf 1597603)))) (node (node (node (node (lf 73733) (lf 98967321215016) (lf 73733) (lf 73733)) (lf 3288703017) (lf 52232641470487) (lf 1153061708313116862)) (node (node (lf 13892968591) (lf 126458870415456) (lf 13892968591) (lf 13892968591)) (lf 4228341811) (lf 139103053717661) (lf 3195179)) (node (lf 121508719730843) (lf 1613893) (lf 61029808365639) (lf 3375445)) (node (lf 100616656707719) (lf 15906480325) (lf 1941713) (lf 3539325))) (node (node (node (lf 4764917767) (lf 117659824472116) (lf 4764917767) (lf 4764917767)) (lf 3691405331) (lf 136904298930391) (lf 3227907)) (node (node (lf 221203) (lf 139653412798566) (lf 221203) (lf 221203)) (lf 68723570860061) (lf 123710025195735) (lf 3506485)) (node (lf 999903581619536014) (lf 5839118407) (lf 1876137) (lf 3342685)) (node (lf 1333091880732491784) (lf 16040730831) (lf 1859795) (lf 126453501706256))) (node (node (node (lf 2751537159) (lf 15772074038) (lf 2751537159) (lf 2751537159)) (lf 103366442524850) (lf 9224371956933029675162) (lf 3457297)) (node (lf 3691175955) (lf 1135011022429913260) (lf 9371954918371161194702) (lf 3350935)) (node (lf 1351717) (lf 4765294601) (lf 68726792233005) (lf 3506533)) (node (lf 4094042157) (lf 12396644407632502292496) (lf 16980599003) (lf 126454307012636))) (node (node (node (lf 112709673787525) (lf 125358553464916) (lf 112709673787525) (lf 112709673787525)) (lf 101717107859607) (lf 105180088500219139439820828) (lf 3522845)) (node (lf 188425) (lf 12819292335) (lf 9445746396616225063072) (lf 3375433)) (node (lf 8412526040113757855906) (lf 1925327) (lf 69826438094895) (lf 3342703)) (node (lf 7449485359) (lf 14698586323) (lf 139105067049149) (lf 14362632278))))) (node (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 1744981) (lf 1139548160517701820)) (node (node (lf 112710479093893) (lf 138552693194836) (lf 112710479093893) (lf 112710479093893)) (lf 855785096552431766) (lf 139103053766869) (lf 3211559)) (node (lf 12550643867) (lf 4228358193) (lf 55531981545509) (lf 3539273)) (node (lf 25841275035655) (lf 5436448837) (lf 16040911023) (lf 3506547))) (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 11879702673) (lf 1540282755446259734) (lf 17249067257)) (node (node (lf 10035389090457605750796) (lf 139653010145376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12685107379) (lf 1826911) (lf 3178801)) (node (lf 10805797015) (lf 6778560517) (lf 1612349146650951718) (lf 3539285)) (node (lf 8486322024707362447522) (lf 1695823) (lf 1153052362329948336) (lf 3473791))) (node (node (node (lf 13355786375) (lf 15772057652) (lf 13355786375) (lf 13355786375)) (lf 12550856883) (lf 136354476007636) (lf 3326211)) (node (node (lf 237587) (lf 17046683755) (lf 237587) (lf 237587)) (lf 8389107757) (lf 15101321431) (lf 3473719)) (node (lf 123705863938193) (lf 56630687948871) (lf 893035) (lf 3375457)) (node (lf 483375) (lf 16040845519) (lf 17249018041) (lf 139647641436176))) (node (node (node (lf 139273) (lf 14362894422) (lf 139273) (lf 139273)) (lf 34638307680295) (lf 68725718605909) (lf 3277079)) (node (lf 47832446984211) (lf 4228341815) (lf 1585320401457348688) (lf 3506497)) (node (lf 55528088969221) (lf 180325276237832) (lf 15906676909) (lf 3457383)) (node (lf 12685025453) (lf 14027432081) (lf 9372081034554964132026) (lf 139648446742556)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 990910679573217476) (lf 1720444884832075870)) (node (node (lf 1216014783430647814) (lf 126458199326806) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 136901614297257) (lf 139103322218709) (lf 3375401)) (node (lf 1286173) (lf 175926021685296) (lf 1603336999258325028) (lf 3260747)) (node (lf 56627600613383) (lf 6241755205) (lf 140203773452463) (lf 3219847))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 11879653521) (lf 999917878962176198) (lf 141304224751841)) (node (node (lf 6493974569610265067656) (lf 16644866148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819325083) (lf 69825498701911) (lf 3326257)) (node (lf 14966546583) (lf 125908377247941) (lf 1071983720075411622) (lf 3473751)) (node (lf 26940786663461) (lf 5436465167) (lf 811091) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (lf 3557187621) (lf 8255168603) (lf 3482023)) (node (node (lf 434205) (lf 139654889193596) (lf 434205) (lf 434205)) (lf 103916399665309) (lf 140202699612375) (lf 3391803)) (node (lf 319523) (lf 118211393151111) (lf 1941739) (lf 3490145)) (node (lf 1532077) (lf 1712209) (lf 2056315) (lf 98966515908636))) (node (node (node (lf 92918464454789) (lf 1597547) (lf 92918464454789) (lf 92918464454789)) (lf 1396149973036711958) (lf 53332555767837) (lf 3424537)) (node (lf 14429642899) (lf 8523341871) (lf 123710025113761) (lf 3260741)) (node (lf 99517413531813) (lf 876623) (lf 139104127590605) (lf 3244397)) (node (lf 12684992653) (lf 5839167571) (lf 1711436586065690716) (lf 12080930868)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 120960776315076) (lf 1153061709118554334)) (node (node (lf 13892722831) (lf 138552827412566) (lf 13892722831) (lf 13892722831)) (lf 136351858458792) (lf 139103322218653) (lf 3506473)) (node (lf 103914654638235) (lf 1630403) (lf 130307497435301) (lf 3211601)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 1958097) (lf 3441021))) (node (node (node (lf 2617319431) (lf 100067638165556) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 999917328870719638) (lf 3162371)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094124061) (lf 12913153249393756520526) (lf 3391797)) (node (lf 999887088542466190) (lf 1026932878448541828) (lf 1892521) (lf 3391835)) (node (lf 1333091880732508196) (lf 7449731087) (lf 2056419) (lf 117657408552976))) (node (node (node (lf 1140924423) (lf 125356540198966) (lf 1140924423) (lf 1140924423)) (lf 103915996995749) (lf 14832853147) (lf 3211535)) (node (lf 696373) (lf 139100905971885) (lf 14967038159) (lf 3277117)) (node (lf 1368227) (lf 963883583311200390) (lf 1941613) (lf 3391845)) (node (lf 1053944579064430754) (lf 5436448785) (lf 8523833435) (lf 117658213859356))) (node (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 105015777091763) (lf 68725718556749) (lf 3244315)) (node (lf 14429905047) (lf 12819325111) (lf 9445746397716005191840) (lf 3227975)) (node (lf 125906229502117) (lf 1794253) (lf 1957999) (lf 3244399)) (node (lf 1433647) (lf 5839151123) (lf 1711436585126035516) (lf 14227767331)))) (node (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 3288702993) (lf 52232641372183) (lf 1148555359906676926)) (node (node (lf 927837190414786694) (lf 15033262176) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228341787) (lf 139103053652125) (lf 3244331)) (node (lf 846764701413228684) (lf 5704884293) (lf 61029808136231) (lf 3391829)) (node (lf 127005875314855) (lf 13758931085) (lf 1941681) (lf 3359103))) (node (node (node (lf 4765048839) (lf 123157382692916) (lf 4765048839) (lf 4765048839)) (lf 92484965266054652776169490) (lf 136904298930389) (lf 3252619)) (node (node (lf 417811) (lf 2031723) (lf 417811) (lf 417811)) (lf 4094074925) (lf 140202833862875) (lf 3522869)) (node (lf 999903581216882830) (lf 6912860231) (lf 16711983273) (lf 3211615)) (node (lf 11879653543) (lf 14027448463) (lf 1859763) (lf 9664552976))) (node (node (node (lf 2751537157) (lf 16644489270) (lf 2751537157) (lf 2751537157)) (lf 101167217918116) (lf 1810525) (lf 3522833)) (node (lf 5838659603) (lf 1135011022429913244) (lf 1843297) (lf 3375425)) (node (lf 29140078370853) (lf 5436399625) (lf 13429720636300764741676) (lf 3539301)) (node (lf 7315267629) (lf 15101206735) (lf 16980598971) (lf 10469859356))) (node (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 105015642742935) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 18790662152) (lf 140200551833775) (lf 6913040483) (lf 3408201)) (node (lf 8412490009117514285188) (lf 1794243) (lf 13503516619794991923246) (lf 3482023)) (node (lf 4228243495) (lf 14295916691) (lf 141304224522429) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1082468c3410841 0x1d2a469c347095a 0x235e33788d58f16 0x23660ba82d504c5) (w 0x184a46dc2410505 0xfbc21148dd8ba2 0x17bc2d5840a91bf 0x238e2d5861291c3)) (q (w 0x109a472c7950ead 0x3fc33586550e52 0x23a626a842e91cf 0x1bf4475c7a10e51) (w 0x14942d8827091db 0x193c32887670d92 0x634213872f0e62 0x1e84360464f8682))) (q (q (w 0x1e4a478c66b11df 0x23d63a488f38f2a 0x11c447bc4e50bde 0x17c00248f98ab2) (w 0x16e430b48fb80b2 0x23fe1fe841091fb 0x9ba480c8eb0cd5 0x1b24481c6130b5a)) (q (w 0x1cc432686510f4a 0x13041c149058e5a 0x16cc21149078996 0x242e2dc84109213) (w 0x8d4137490d8c02 0x24462ed8600921f 0x2442489c7a10f3d 0x2124425884d0c42)))) (q (q (q (w 0x245e27f8520922b 0x246639487a10e39 0x1c2a48dc7950dc1 0x176c302491d8f1e) (w 0x24863d08746923f 0x249627489238f3e 0x1e0632a87810b69 0x1cba35cc78b0d71)) (q (w 0xa1a493c7670efe 0x16bc28749298602 0x24b618082829257 0x1d24497c7950e3d) (w 0x248649087289263 0x1b9c499c7510e9d 0x24de48d86b6926b 0x1e2c39049398612))) (q (q (w 0x24ee26384308e43 0x180a49ec5ab0c1d 0xbb4309493f8bb6 0x250e3d086de9283) (w 0x1b7a4a2c625123d 0xc44136894791de 0x252e360826c9293 0x19a24a6c5630c11)) (q (w 0x1d0c38846458c8a 0x19a60e583710d46 0x253e2a8858b03ad 0x18124a8c24504b9) (w 0x192435249538566 0xfec20846a58396 0x255e471842092ab 0x18124acc5b10a1d))))) (q (q (q (q (w 0x1e24332495b85b2 0x257624e84108ccb 0x6235bc7950d6d 0x1822439c81310e6) (w 0x258624f895f8ad2 0x258e3ad877f0e45 0x75a4b2c2d904b9 0x250c3cf42f985f2)) (q (w 0x256a4b3c3111287 0x1d4439249698b76 0x25ae26384348e4b 0x1d544b6c7a10ec1) (w 0x25c62eb861292df 0x13ca4b9c5c10509 0x1a8c0e549758926 0x251624789448d47))) (q (q (w 0x4da4bbc49712b5 0x238c21149798212 0x56414287f292f7 0x9044b2497d82ae) (w 0x25fe4a3830c92cb 0x260632a86c104e1 0x1e5a35cc6b90f2d 0x1ae42f949838f16)) (q (w 0x9b447787908d73 0x26162e882ed0be6 0xc324c3c2ed04d9 0x25fc13649898dbe) (w 0x246c3c9498b85da 0x1b8a4c6c30d1237 0x94a4c7c6930f16 0x115420846b98d72)))) (q (q (q (w 0x24743ba499187f6 0xbbc4c9c57f06e2 0x1e943988956932b 0x1b14364864d0ca2) (w 0x194617684af04da 0x1e94396c78b0e59 0x25044cbc42112af 0x12bc32885ad0b66)) (q (w 0x26663c587008ca3 0x26761b3899b8e96 0x176c30b499f89d2 0x1e943c586c49343) (w 0x268e309826d0d8b 0x1a7c4d2c7890c79 0xb5c0eb49a7800a 0x26ae3c586929353))) (q (q (w 0x26a24d6c45f0829 0x269438649a985a2 0x17ca4d2c371000a 0x26c627589af91ea) (w 0x14324d9c23504a5 0x90412f49b58b52 0x26e62578420936f 0x26ee38f87950dfd)) (q (w 0x252a4dec9310815 0xbb44a4494b8caa 0x424245845c9293 0x27061768310937f) (w 0x9b24e1c5b104d9 0xb6c0eb49c5846a 0x59428742d385a6 0x27264918612938f)))))) (q (q (q (q (q (w 0x4f409b82af0609 0xc163248646855f 0x142a323c2450189 0x1c7c3ab840b0b5e) (w 0x1d5e37f86498c96 0x97417b81e903ad 0x272e12088db04be 0x1b244e6c7510e61)) (q (w 0x274612381d6939f 0x1ca432a874709c9 0xfbc4eac42113a7 0x2f408049d788da) (w 0x276617689c4817b 0xc3247ac8f509d5 0x277627289db926a 0x17ca4efc3ef0841))) (q (q (w 0x24dc18649e1931a 0x26be4d784e4926f 0x17c24f1c5e303ad 0xb0c18989e59236) (w 0x8d4161898a93cf 0x27ae4e7827093d3 0x27b60728235084e 0x1c124f7c8f30cd9)) (q (w 0x27ce34b89f18ea2 0x19d24fac1410271 0x33c3ea46758ca6 0x27e6268843093ef) (w 0x3fa4fdc06b06cd 0xc8c20549fd81b6 0x280606887ce93ff 0x12390c7210f2d)))) (q (q (q (w 0xd92501c63f0c7a 0x41c09c4a059376 0x275e25789d6940f 0x9ca504c06501fd) (w 0x1ac1b24a0b81b6 0x283e1918840941b 0x215a508c6a50ef9 0xe442f74a138646)) (q (w 0x285e120825c942b 0x55c0d189d10505 0x193438083609433 0x96a326c4eb0e96) (w 0x235434947018482 0x1a6632986988d27 0x1afa365c6530d95 0x269c0e546538ca6))) (q (q (w 0x235614689b68d7f 0x20724d3c99b09d5 0x1a7c0e54a1b81ae 0x28762d4850a8d3f) (w 0x75a386c70d06e1 0x17da167c2d5059e 0x16ac2f94a1f9236 0x192c38f87930816)) (q (w 0x1c7e06b884a8c97 0x1e4e313862d119d 0x134c510c10908b9 0x239437f4a238bc2) (w 0x289e0a080b8944b 0x1c2514c8e50d21 0x7a412e4a2b8056 0x1c0e3bf8702945b))))) (q (q (q (q (w 0x35c5004a2f8ce2 0x28ce03f81f49463 0x1e7c4c385ad1281 0x1d1c32ac6550d82) (w 0xa3438046c189d2 0x28de3718310946b 0x1eba158c1070561 0x23ea51cc06b00ce)) (q (w 0x236a51dc63f0c7a 0x3443e84a3d851a 0x29062d68612947f 0x23c407f4a43930e) (w 0x291e06d8a4584e6 0x102a524c92f0cd9 0x18dc0024a4b88d6 0x1ac0dc46378c72))) (q (q (w 0x293633580fe8c73 0x1a52527c2cf04b9 0x294633886958efe 0x187a4f5c9eb0849) (w 0x15544f14a538602 0x295606887e693c7 0x295e2f084d30c3d 0x1452cc0e101fd)) (q (w 0x18f631f863d11f6 0x1b8c31fc78b0cdd 0x12bc4e989b88cdf 0x296e2ed861891f7) (w 0xd5a52ec3ef1371 0xba45084357862e 0x183c30982050afe 0x297e22f84109423)))) (q (q (q (w 0x1fc530c1410249 0x10942d9827094c7 0x299e03580fe94cb 0x19be189866f01fd) (w 0x29a62e882ed13c1 0x6e2535c2c30be1 0x25fc4e24a6d82ca 0x29c6082812294df)) (q (w 0x17ca539c07f0169 0xb0c5374a758b5a 0x29de03588e694df 0x29e6213892109d1) (w 0x2d2517ca2f01fd 0x33c3f34a7b845a 0x29fe0358a6c94fb 0x2a0641284af1069))) (q (q (w 0x2a0e1ff82490b85 0x1a3a542c1050189 0x4240914a878f42 0x24de49b82529513) (w 0x13aa545c3fb0861 0x1d3e3a883db0e9e 0x2a3611083130dce 0x24761b8891d0e7d)) (q (w 0xaa416e4a8f8976 0x27e106809e8553 0x1092548c2210625 0xb8213ac275139e) (w 0x30c2024a9383d2 0xb7c0e782e28187 0xb8e2e8894085bf 0x251e188894704e5))))))) (q (q (q (q (q (q (w 0x222254ac4cd0c2d 0x27cc1b24a9781ae 0x2a6603583230376 0x102a54dc31d082d) (w 0x2a7619185f70e42 0xc4a54fc3fb0825 0x1e843aa4aa18592 0x2a962d8850c9547)) (q (w 0x170a553c06b0375 0xe042a988710186 0x16bc29040c38aaa 0x10fc2e64381884a) (w 0x2aa621e85cc90e3 0x2da555c45f09f1 0x2a8c3cf4aad812a 0x2abe3c587a48f3f))) (q (q (w 0x1d624ddc9bb06d1 0x130c21749839306 0x100425e842e9563 0x2ad607888729567) (w 0x186a55bca870e51 0x1441424ab9899a 0x28941b24abb809e 0x2afe0f58124957b)) (q (w 0x2b062bc857b0cd1 0xd92561c5af0a49 0x1da42924ac591da 0x9d439885b10ea2) (w 0x1e2c3ac4275884a 0x17d44c1850c8e63 0x142a3acc55b02c6 0x155c3014ac792c6)))) (q (q (q (w 0x2abe55787649593 0x241e41c8847120d 0x13ea3b3c77f0ecd 0x131c27d4acb87be) (w 0xf7c26184fa959b 0x2b4624a84fc959f 0x14ba3b0ca870ec1 0x2b4e2bb8a878676)) (q (w 0x17d628889830be9 0x2b560c180db0509 0x2a4a3adc77f0eb5 0x2a4e12f825d054a) (w 0x97256bc0950429 0x2b6e3028ad98b76 0x144256ec40b08be 0x9740ae85bb1592))) (q (q (w 0x68c1404adf84c6 0x2a2e21c8a8a95c3 0x180a571c31d0a1d 0xfbc4474ae58ac6) (w 0x2a8c3944ae790fe 0xc8c212850f0e53 0xd9a551c4ff0682 0x96a382c7510e0a)) (q (w 0xc14002425b8b7e 0x2ba62628434860b 0x4f2575c06906d1 0xbfc17c4aed812a) (w 0x2bbe0e982e085f3 0xa02578c17904bd 0xbfc30c8af3841e 0x82c1424af58bb6))))) (q (q (q (q (w 0x185257bc24111b6 0x13fc2914af99286 0x28b6516825e95f7 0x1ba257ec4c50861) (w 0xbe446d46e98dd6 0x2c061f480b895ff 0x1492581c02f0249 0x272a582c34109fe)) (q (w 0x8843e149cb95ee 0x2c262e885f2960f 0x26a2585c0970799 0x2ba586c24115ea) (w 0xa02022c0450092 0x1e2c3b24b0f809a 0x2c4624784108ecb 0x1f42589c5d10c21))) (q (q (w 0x278a58ac8610592 0x2c5e30e861b0b16 0x2c6645d82c90fb9 0x146258dc2e50c35) (w 0xbec30d4b1d8b6e 0x22c258fc9e303ae 0x7ac0bf4b218646 0x12404f4b23805e)) (q (w 0x2c8e0aa8b22813f 0x69a0d5c1570355 0x56412541a782ae 0x179e2aa85e68497) (w 0xd522c9c5510b25 0xc5c1ac4355862e 0xc6e18d850286b3 0xcd2202c3190809)))) (q (q (q (w 0xc5419b4335862a 0xce618a8338866f 0x15d20d4c1570351 0x5540bf45038a9e) (w 0x5ee0aa817a82ff 0x5f20c0c1550301 0x151c2b0417d82aa 0x157e2a3855e8ac3)) (q (w 0x6620cac14f0329 0x53c0cb4199829e 0x8fe0a8823e832f 0x16020b5c14d02d5) (w 0x15242bf45758a92 0x5b60a6816c8aff 0x21c22c0c28d142d 0x15245604b258c5e))) (q (q (w 0x190e32180049583 0x1231dc63b0009 0x1a6c0e540058c82 0x1a6e34e81ca8c83) (w 0x8fa0e5c6a10395 0x1acc11f469d8d62 0x1a8636682a2847f 0xa8a358c6cf0545)) (q (w 0x1c241b842a38da2 0x1b3638583708d67 0xdc2367c70f06e1 0x1c4c1b846d18e22) (w 0xfe638d83f886e3 0x1142384c73508a1 0x1e0c2da44518e6e 0x1c3e3c285b48e17)))))) (q (q (q (q (q (w 0x1a822dac7870b69 0x1e8438446a18f42 0x1ac63ca86b08e13 0x1c2a228c79508a1) (w 0x1dfc32e470b8f2a 0x1c3e3c5870e8cbb 0x19f2339c7510ce5 0x1bac32f467d8dd6)) (q (w 0xa8e37582a28cbf 0x1aca320c78d0c81 0x1e3c31d46b38f1a 0x1a6e3c7869a8c77) (w 0x1a02366c78f0d99 0x1e2434446818f12 0x1bae3c486f68d13 0x1bba34ec7890d39))) (q (q (w 0x1de400246ef8ef2 0x72e3bc81ca800b 0x1962367c7790d9d 0x1d0c33146598e86) (w 0x19e63a186788cc7 0x1be2378c7430de1 0x1d0c3a046f78e86 0x190e3a186428df3)) (q (w 0x1a12368c7430da1 0x1b7433d46858dba 0x1a3636e868c8cf7 0x62357c6dd0d5d) (w 0xc6400c437986f2 0xc5618a80188633 0x6236ec86f0031 0xdd400c4317862e)))) (q (q (q (w 0xdfe1bf801886eb 0x62388c8210031 0x219400c471390d6 0x1cd643a80188e37) (w 0x6239bc8770031 0x213c00c474190ce 0x1d4643680188e87 0x623bcc8690031)) (q (w 0x1f4c00c477f9072 0x5e00b83828033 0xe0a3c1c7f50705 0x4c1c1400d801a) (w 0xe0e40787828027 0x1b7218dc15b0635 0x1fac38846dd901a 0x1c4e40287128e23))) (q (q (w 0x1cd238dc7f90e35 0x206c39b4735902e 0x1d063fe87408e6f 0x1d423a1c7f30e85) (w 0x20043bc47519012 0x1dfe3f7877e8ef3 0xa1a00cc7cb0031 0x3418c47839432)) (q (w 0xffc47e85890026 0x1e1e0b285108f0b 0x23940b2895904a5 0x5c43947898d6e) (w 0x1e2e460800d0026 0x9ba3c6caa504a5 0x18123c7c7ab0d96 0xb8412e479583e2))))) (q (q (q (q (w 0x1e862dd85e3145a 0x151c0ef83910cd1 0x210a3e9c50d0a1e 0xd0c50147f58682) (w 0x203e211842707ee 0x1f3a410c3231165 0x13ca41cc2c30592 0x2196264884f87be)) (q (w 0x1432433c90511bd 0x1392434c6bb0eb6 0xc7420a486b88be 0x21be2ec894090db) (w 0x49243ac2b30625 0xfc44d248779646 0x269c1b449a587e6 0x98c0ae850e934f))) (q (q (w 0x239450cc40b0b5e 0x129c21b4aa5925e 0x2ca621d85cc964f 0x2cae0c4818f0d7d) (w 0x972596c5db0c35 0x3745014b2f8486 0x25c625589709663 0x2bea060c0c10205)) (q (w 0x199c0754b33831a 0x90c1584667800a 0x3fc13581ba966b 0x59c11d86be966f) (w 0x6da59cc1b904da 0x26fa59dc14f029a 0x26fe2ee84d10802 0x91420180ef0189)))) (q (q (q (w 0x19d459b40c5820a 0xec33344038d32 0x6ec06a80cb166f 0x1a6459d867501fe) (w 0x2cfe0708304967b 0x2d0607f80d50196 0x2d0e02f80590609 0x13925a2c0cb1682)) (q (w 0x12ac4b88b479246 0x3741374b4988c2 0x61435283050476 0x6ec0b381630316) (w 0x8f41374b4b837a 0x2d2a5a7c0dd169b 0x102a5a1cb4f1686 0x12ac2724b4b88c2))) (q (q (w 0x2cb25a9c46116a3 0x141c3854b5589b2 0x3fc0de81bb04d2 0x2d5e267878a84d3) (w 0x2d6652d8b2d078e 0x9825adc5b304dd 0x1ac2014b5d82ba 0x2d862ef860496bf)) (q (w 0x1b5e16681cb0dad 0x2d8e4d58b5d0379 0x3845b2c0050cc1 0x6f45a7802301b2) (w 0x19d4365840301fe 0x11945a84b678d32 0x2da61cf808a96a3 0x6ec06380cd166d)))))))) (q (q (q (q (q (q (q (w 0x2cde34c867501fe 0x10ba5b5c033066d 0x28ec34f4b6d89b2 0xc4417382eb0806) (w 0x2cec3748313058a 0x2daa51dc0c70d32 0x6342924b6f873a 0x2dce5a1837096e3)) (q (w 0x2dd636586991685 0x2d641d0c3a10c09 0x1e2a5acc5db127e 0x190a5bbc4d709a2) (w 0x1e9c3074b79818e 0x2df62d6826c96f7 0x2dfe035832306d1 0x232400680130e6d))) (q (q (w 0x54c28688029703 0x3845984b83829a 0x3fc0668b3e9663 0x244c3354b3f818e) (w 0x240e4898902970b 0x2e1e3a987470d96 0x230a5c4c46d09d5 0x2e2e2a3854d0be2)) (q (w 0xcda5c6c17503e9 0x49420a839f0062 0x2e462a685ee971f 0x2e4e2f985d3151d) (w 0xaf45cac5d50be5 0x3bc07a8872857b 0x2ad607c8ab4972f 0x2e660fd81fd0c21)))) (q (q (q (w 0x98c13082410529 0x3fc01d81b89737 0x2e7634c867500b2 0x10ca5cfc3011659) (w 0x1db42b04ba181ee 0x77c1c58ba38d66 0xfc44ff4ba58a8e 0x2e8e2a38ba2974f)) (q (w 0x5740dc4ba983be 0x7e45be8b989757 0x942884b7d83f6 0x1c563598714975b) (w 0x2b5a5d7c1df0ac1 0x188c4d04ad785fa 0x2ece2a5850c9763 0x1a7a5dac6231659))) (q (q (w 0xdc234ec29d0d3a 0x7e413946af8d5e 0x59c0dc4bb783f6 0x2e462a38b909773) (w 0x6e25ddc4ff0e15 0x17da5dec14f029a 0x2f062ad8bbf83ba 0x2f0e2ac83290c91)) (q (w 0x2ef25e2c2b91729 0x28742f74bc780d6 0x3625e4c559070e 0x5745cd4b6596ca) (w 0x2f3601e85249797 0x2f3e0fe81f915f5 0x2f461d883b50a41 0x59c07f80bb0609))))) (q (q (q (q (w 0xec5e641b38366 0x2f4e26c861a979b 0x9ba355ca030d55 0xe2c5d74bd58b62) (w 0x2f66172826c97af 0x2eb25edc4ff0a15 0xf443864bad82ce 0x32c063847e97bb)) (q (w 0x1c343678a030e76 0x9842dd860497bf 0x2ea61c98ba897c3 0x151c5d786a50ee5) (w 0x15342a4860e97c7 0xba42ec861297cb 0x2fa61c9850a97cf 0x2f325f5c5830c39))) (q (q (w 0xfec20a4bed89fe 0x2fc62ab860097df 0x12c427483ad0c1d 0x2ece2a38bb297e7) (w 0x21b25fac2e90619 0x28742f84bf787f6 0x2fe626c8862943b 0x2d925fdc3d106cd)) (q (w 0xcc18a4bfd8176 0x30062f6851097ff 0x664345864501d5 0x940dc850f09fe) (w 0xc32001c00300be 0x6e4288826b0bda 0xf6c1b44c03804a 0xb640a08b8e980b)))) (q (q (q (w 0x2d745ce4c0787f6 0x296602c8a5896bb 0x301a604c0230371 0x3443ed4c0b893a) (w 0x303e2af85ee981b 0x187a5dfc1df177d 0x17c0de4c118b06 0xec5fe405f82ce)) (q (w 0x304e59d81bb01fe 0x6f260ac5a917e5 0x21dc5cd4c179796 0x2ffe0aa8bfe90ef) (w 0xa2260cc05f1825 0x1a6460b4c1b81ee 0x5742884c17835a 0x307e3bb857e983b))) (q (q (w 0x3aa610c4b10c25 0x100c0ff869f0cca 0x2cec3748311178a 0x1a640dd803b1722) (w 0x199633a80ff0176 0x2cee2a3854b0a15 0x128a611c5d90c21 0x2682612c4130736)) (q (w 0x15ac49f4c278b12 0x75a615c2d71853 0x8b41138c2d965e 0x4dc08d80b4985f) (w 0x24400984d707c2 0xf8405a411b81ea 0xd341e64c31812e 0x135c04b83e10b0a)))))) (q (q (q (q (q (w 0x247e311891e9867 0x23861c3838b11c1 0x30d636887710abd 0xac261bc77d0afd) (w 0x235c07f4c398bbe 0xc145a8837091af 0x26a261dc0bb17fa 0xae45fa4c3d8b16)) (q (w 0x86410e86a297eb 0xb1c1778668987f 0x188c6154c418622 0x3400987409887) (w 0xa622c893002e 0x2e6c10c8b6502ba 0x6b41268c1716ba 0x2ec37f88e50d32))) (q (q (w 0xe383867501fe 0xf6c623c1410f85 0x6b443b800306d2 0x217c12088af1022) (w 0x1f8c0358bef063a 0x221444a845f08ea 0x266c1b4400388da 0x504576499b89d2)) (q (w 0x8843e184d901ee 0x26ac60c4c4985fe 0x306618986e30c7e 0x1f8c42f8c491199) (w 0x2fd2624c89508ea 0x19a43838c4b8dd2 0x11c427084b106d2 0x244c3094c4d88c6)))) (q (q (q (w 0xba45fa8c4f8dbe 0x31344cd83d10cd2 0x306410e8c490ba2 0xc15982cf03ee) (w 0x1f8c5f7831d00d6 0x11d42388463110a 0x204c126845f08da 0x22bc46088bf1022)) (q (w 0x2ec06c4003912a 0x2dfc4d380ff004a 0x19d4126810f00d6 0x198c3a589990ea6) (w 0x1d244798bc5187e 0x312640888bf09d6 0xb24626c2f50619 0x72c36d8c490fc6))) (q (q (w 0x1d2437488f3178a 0x22fc40884eb0ea6 0x28aa628c21d0432 0x11659180b9008a) (w 0x1e2c03f856d03e9 0x25404b804503ae 0x4e4144813d020e 0x112407b83010282)) (q (w 0x204c0d683d5151e 0x90444a88c1117e 0x1f0c10b84a7119a 0x1161d583cf0442) (w 0xa7c25d86f9187d 0x1ba433e830d022a 0x15641c685f70f3a 0x45616483ab06d6))))) (q (q (q (q (w 0x2ec0668b5d0ccd 0x1ac3ce867501fe 0x45454785d30be6 0xeac02287e30592) (w 0x22bc45f881118a2 0x304a022c85f0482 0x17c164806b16fe 0x19d434c89990626)) (q (w 0x13ac3a9874b0dd2 0x1b6c17a4115849a 0xbd633380fe853f 0x1ec2b6822d1719) (w 0x41c439878b03ae 0x4e40488095012e 0xc040a08449027a 0x204c54780c501ee))) (q (q (w 0x233444a88c1117e 0x217c08a83ab094e 0xc4c5b186e2871b 0x1f0c1c687e30592) (w 0x45403583d507b6 0x217c12088af008a 0x4566288114808b 0xf41b285070e1d)) (q (w 0x6e434e81670cce 0xc3407f81830176 0x19d434c89990512 0x1e5c07b83010dd2) (w 0x11342e985f30f3a 0x87403583d5151e 0x22fc408824d0432 0x233442f8241112a)))) (q (q (q (w 0xe3608a83ab0566 0xf5437088f31725 0x4541d5838d0626 0x22bc45f80450566) (w 0x1d4c3748c4c808b 0x2f1410c81cb0db6 0x22fc272874911e6 0x36208ac21d1022)) (q (w 0x3ac228800107e2 0x1b442e980bb0202 0x2f2403583d101fe 0x45416487e31892) (w 0x30fc33186450cf2 0x19d445f8811049a 0x23cc5e288e50ea6 0x22bc02284e50e92))) (q (q (w 0x456035866481d7 0x23cc0758313058e 0x13943a987490dd2 0x2fd43344045808a) (w 0x269c3a983210dd2 0x3ae25584b109d6 0xe365e2891b17e9 0x19a403583d501d5)) (q (w 0x22fc4088219043a 0x3ae25584b1071a 0x12ee188898f0375 0x19d434c8b371825) (w 0x269c3a983270646 0x2c22322c06b09d6 0x1b8c4798b630566 0x310418946638dc2))))))) (q (q (q (q (q (q (w 0x1ac32283d50cc6 0x93425884ab01d6 0x217c12088bf1022 0xc1c46e40eb871a) (w 0xb1c4798913022a 0x26bc3a987490e8e 0x1142e880eb09ca 0x300a001c8af0006)) (q (w 0x296407f8bfd02ce 0x1ba433a869911ca 0x1ac1b487070dfe 0x13844428bef063a) (w 0x93422f846d08ea 0x33432140459022 0x31c5e280eb987e 0x1d2433a88f314b2))) (q (q (w 0x31243f181158ea6 0x199645f881109d6 0x9ac34f8bb91405 0x296407f82e701ba) (w 0x1ba433a8699061a 0x2e233ec5f30f3a 0x126c08d8b231456 0x1b6e0a088771736)) (q (w 0x354065866d0c79 0x1be64428323154a 0xb2434f87e30db6 0x174c33e82b30572) (w 0xeac1ea8a8f0892 0x1f0c0358665079e 0x85c1108219043a 0xa5446088bf1022)))) (q (q (q (w 0xc02281ad04ca 0x2e4a387c8af112a 0x1b8447288f31792 0x304a59bc3ab0626) (w 0xc8c33a86991476 0x13ac4d38753064e 0xbac25d4b8d80d6 0x30bc36d4b93830a)) (q (w 0x1a7c54784490df2 0xb2416387e31726 0x2cdc3e182b30572 0xf3c1d583d507b6) (w 0x114387806b171a 0x22fc4088813049a 0xa5445788951182 0x1160d6800304ca))) (q (q (w 0x18fc07f80dd0205 0xc3436f86e30d42 0xae42ea82e70476 0x306416386a28db7) (w 0x19ec36d8c3f1726 0x266c1e886d106e2 0x22145f7831d00d6 0x11b423a847108c6)) (q (w 0x22fc408824d08be 0x9449584508df3 0x174c501810102ce 0xf4407f86d101ba) (w 0x1a7c5e4867900d6 0x8743328c3f022a 0x239445f88110432 0x2f143a9867514b2))))) (q (q (q (q (w 0x1be4272874911e6 0x19945af83108ccb 0x1be427287530dd2 0xc44a88af008a) (w 0x1b6c61f8b74808b 0xdc41b4867b0e0e 0xbb425884e10da2 0x1ac231847108ea)) (q (w 0x1b445fa8c3e8ccb 0x1eac1e886e916ce 0x199436dc9411336 0x22145f7831d00d6) (w 0x11b423a847108c6 0x22fc408824d08be 0x2eb450146f98ba2 0x19d43988b4f14b2))) (q (q (w 0x17bc3ce87970d96 0x87434f86690ab2 0x15641b8470f8432 0x23cc4d585ef1686) (w 0x1b7c37086e311de 0x12c4255870f0622 0x1c3e1c682ed0ba2 0x2cde3878b471281)) (q (w 0xc02285d10df2 0x225445788bf1022 0x30ac17c861a8007 0xc32022c5db0c46) (w 0xba415b86f98dd2 0x11cc1b386690e0e 0x301c21b87e30676 0x117c45f881107f6)))) (q (q (q (w 0xb640a0887696bf 0x22142378b8d8fc6 0x86410e87c316be 0x117c03581ad0442) (w 0x1ba443a8c1696bf 0x2eb61fd843690eb 0xd9c5bf833b110a 0x13845af88750e0e)) (q (w 0x12c4253806b115e 0x26742754b5f8956 0x13fc0c78524933b 0xd3445c80cd060a) (w 0x2fbc24c84870f16 0x3fc1b280bb063a 0x1b8c4b6863f1332 0x1f8c15b830d0dbe))) (q (q (w 0xdc433482e91816 0x10dc19d899d07aa 0x22bc45f881107f6 0x1f0c10e821900d6) (w 0x28142054bb98442 0x10c421a83ed0676 0x281644284470646 0xba417782c50d45)) (q (w 0x30ea5e4c3110626 0x26ac07f81bb0076 0x1f8c5e486e30c7e 0x1b441b28c0b064e) (w 0xf5438387530f86 0x191443a833b07b6 0x101c1fd8bb9086e 0x12ac07b8b5f140a)))))) (q (q (q (q (q (w 0x129c02288cd0962 0x2044409824d09be 0xc46588c1117e 0x225442f806b115e) (w 0x296c61e8b58808b 0x204c3118c2b05f2 0xc32322c8cb1182 0x2d6615b8a05989e)) (q (w 0x1ce417485d908fe 0x6e25afc6b30cd2 0x302c3f14bb98306 0x2d7c603c4651807) (w 0x266a609c38907a2 0x101c6098c1797ee 0x117c46588bf1022 0x86410e82210f86))) (q (q (w 0x304e0358645119a 0x30665ae80d517bd 0x3064617c7ab0c25 0xf4433482e90bb2) (w 0xc8c3f1899b05b2 0x2214235846f08c2 0x204410c821d1826 0x1ac45788cb117e)) (q (w 0x304e32288cd0482 0x17c0dd803b17bd 0x1b8c31f89ab01fe 0x1b4439c847f1792) (w 0x301c5e4c06b0d66 0x232c45f8811080e 0x78c2884bdf915e 0xc4c17482cd02c6)))) (q (q (q (w 0x1b4c5b186e30622 0xc8c3f186b305b2 0x2f7c442846f08c2 0xe241ed83d10f86) (w 0x21d43a9875f09d2 0x232c45f824d1826 0x2334120806b115e 0xf433346d38c8a)) (q (w 0x2ec4d3899d064e 0x13943a9867501fe 0x2f9c3344b6380d6 0x141c29288b897bf) (w 0xf44d483650346 0x199c0c18b9d16ba 0x204440982e50512 0x36c42f82411182))) (q (q (w 0x1ac33a80ff0176 0xc3408887088a0f 0x1ba4066850711c6 0x4462eb891312da) (w 0x2212283c3f10815 0x4443f18c0b174e 0x2d8c1e883d517be 0x88410c821d0f86)) (q (w 0x21d449789131332 0x1d4c3a487470e96 0x191446686d309ca 0x22fc408885f008a) (w 0x22bc00188cb112a 0x26a4616404580d6 0x169c1cb86008223 0x1354104878b0ad2))))) (q (q (q (q (w 0x162c4d08619099e 0x176c3118c2b0222 0x191646588c11026 0xadc31f86e30619) (w 0xdc433486d3967e 0x8743e18b8d08e6 0x20440d682210432 0x2cfe22f806b117e)) (q (w 0x2dfc1b4838f1791 0x138459f88750e0e 0x22bc46588bf1022 0x12ac25882ed00d6) (w 0x1c345a7863c967f 0xc9c19086cb0cea 0x1ac27589a70ea6 0x2a943368b448c7b))) (q (q (w 0xb6460588850646 0x1f0c33486d30fc6 0x20441108219043a 0x22fc1b8806b115e) (w 0x23bc4d58b428da7 0x1b4c18886df0dc6 0x2cfc31e83d506e2 0x22fc40884b10956)) (q (w 0x99414a88af1196 0x2212369c2ed035a 0x2cfe4cd8c170646 0x2d7c3d586751689) (w 0x87410c8bdf06e2 0x119460188849687 0x8843e18b4308c2 0x233446588bf1022)))) (q (q (q (w 0x26ac5b94b638c8a 0x1b8c4b88b7391de 0x21d418887ab0dbe 0x2cfc1c483d116c6) (w 0x22bc45f881108be 0x233436982ed00d6 0x6b413282950c8a 0x176407586d6967f)) (q (w 0x296410c821d1282 0x21d4489830d169e 0x1d1c37486cb0cea 0x1b4c59f84e50ea6) (w 0xa5432288cd05da 0x934035804504ca 0x225445f8811035a 0x244c30a40038006))) (q (q (w 0x3ae57c8310808b 0x30fa322c5df0c0d 0x23bc48146d38c86 0x240e18886df10eb) (w 0x6ea57cc67501fd 0x1c0c1b44b3f8ec2 0x3fc1ed8b638ce2 0x2e761938364971b)) (q (w 0x38421b8a030676 0x6e25d3c0db01ba 0x6342878bc99452 0x29641a54be789fe) (w 0x19d44b68b330dd6 0x1d4c3a3860d0e1a 0x269c275863d0642 0x12ac258806b133a))))))))) (q (q (q (q (q (q (q (q (w 0x36c19d84348c7b 0x301e4b0878a9807 0x26442f382ab0b01 0x10ec31686270b86) (w 0xa341208b2907f6 0x179c1558b2e9323 0x14d418d85c308b6 0x2ca41fd862d0c4e)) (q (w 0x104c1cd83368557 0x26004845b8822 0xf8425181410161 0x2c22058c37b012e) (w 0x2d1c46e498d931a 0x26841088b1e968f 0x2d3a605cc2b165a 0x280c5a288f191e2))) (q (q (w 0x1b4a5a2c70d06e2 0x1b2c5fa8311169e 0xbb446e87ab0dd2 0x14d418d89908da7) (w 0x304c2a989909827 0xc3432586e09323 0x304e236825d0566 0x30ae14688831395)) (q (w 0x272a616ca510371 0x15ac3014c3b918a 0x1f8261ec1d71352 0x10dc2dc8c3d12ca) (w 0x18b429a81a91576 0xc8c0688c131876 0x904146828515ee 0x30ac51e82f705ca)))) (q (q (q (w 0x264607b81ad1322 0x2644620c8ad1395 0x264614680f712fa 0x1c0c209831d06c9) (w 0x36c19d80ff0ce2 0xfec21d8431085e 0xb1c2ad85f49893 0x26f45a945f582c6)) (q (w 0xf542fa866907e2 0xba417789a707a2 0x218c23689bd8ba2 0x1fc4316862710c2) (w 0x1043a14c4d90b6 0x7940a080b9016a 0x9843d98b2302ea 0x11b44d383cf07b6))) (q (q (w 0x186c43082d50b76 0x1fcc42e8c0b162e 0x10606887d1018a 0x2d4c08087090e8d) (w 0x19a433c84ab07e2 0x32c1e883d50d46 0x11b42e889a70bea 0x11ac60c470981a2)) (q (w 0x313e5bf89a70e0e 0x1d7c495c92b0815 0x8740b18b3d0e4e 0x314627083d50cd2) (w 0x269c627845f12d1 0x1c2425884ab18a2 0x58c288496985b2 0x1824334875f0aae))))) (q (q (q (q (w 0x314622f84611832 0x1d4c33a8b5d05e9 0x314427280cb01aa 0x1394324874885eb) (w 0x256c301845f0aae 0xf441ea82f50b76 0x218416c89691336 0x218c17482ef0e12)) (q (w 0x6b41728c4d0082 0x215c42d87f10006 0x2d2324c0d10fa2 0x8b403f811f0262) (w 0xf3c1ed87b30282 0x11b41678b1f134e 0x302c02088610606 0x1f443f9885d0c4e))) (q (q (w 0x1724217404181a2 0xd9450c85c10676 0x1c1c393875f0cc6 0x8641678b3d0622) (w 0x11b41c6870903ee 0x21743f8862d10c2 0x3443e8885b0fe6 0x26940c381ba8cc7)) (q (w 0x1c9c371840b1356 0xf5410c8b3d0622 0x269c06a870907a2 0x313a0c3c46d071a) (w 0x2f7a1c6c99b0962 0xbd460c81c50f56 0x7dc1c684e107a2 0x16ec2ef856b03ae)))) (q (q (q (w 0x1184235895b0c12 0x2a6217ac2d908be 0x2d41a2818f042e 0x34619809710b2) (w 0x1d0c03d8125093e 0x5044df885d006a 0x3fc524840a871b 0x1ecc1c68667134a)) (q (w 0xf3c1ed83d107aa 0xbd44d380cb01aa 0x198c0c3886105b2 0x314324804110c6) (w 0x214450980d10fa2 0x21743f9885b1892 0x6b44c888570fe2 0x2352020c00300d6))) (q (q (w 0x26ba324c6951756 0x154c2e146638ba2 0x9041fd82ab0aaa 0x3dc61542ab851a) (w 0x1f82155c2ab0ff2 0x30ec2c089a905b2 0x2bdc1918c1301a2 0x28f41728241051a)) (q (w 0xa3407b897d1882 0x3419b42ab8556 0x9841cd8b6a8e13 0xe6c20849698822) (w 0x21744bec4130e12 0xfec21d84d109ae 0x31340c388609323 0x2cf642d87f10c5a)))))) (q (q (q (q (q (w 0x61e23689bd030d 0x1d4c1c6866715f1 0xb6427280cb01aa 0x2cf40c3886105ea) (w 0x266c1e783db0f66 0x3443e88bf9018a 0x216c4c888511426 0x215c3f8885d0fe6)) (q (w 0xc02084a70556 0x2e9c07f404180d6 0x1dac3b4867513e2 0x76443f869f1666) (w 0x2c5c2bb85830b72 0xb9c175861d0c36 0x22043fb87f905ca 0xaae365876a830f))) (q (q (w 0x15dc1198afb04da 0x2d9217ac6170b86 0x23bc3398b4f14b2 0xe363fb868f0d2e) (w 0xb3c4c8c303162d 0x57413089bd85aa 0x43c1c681b91427 0xe3644187f9049a)) (q (w 0x278623a82c913c1 0xe363ea83270719 0x1f541c68a1317cd 0xbd42dd85cf13c2) (w 0x1fe44418c0b110e 0x2ce21c6c18d030e 0xc445a78a590432 0x1ba436586750d32)))) (q (q (q (w 0x2bec58f876b03b2 0xe3447e85770b16 0x14d443f831b031a 0x1fdc3fc8627030e) (w 0x61e43e88811106 0x1b421c6c9e50619 0x1c3a4f2c4b10956 0x6cc0dc46658cca)) (q (w 0x19d434c8b7514b2 0x284e10c8b928367 0x2be625884ab0e19 0x19d434c8c3f04d1) (w 0x1eac3d185b30476 0x1c342eb89711346 0x190c57c86c107a2 0x37419383211662))) (q (q (w 0x9a61768a4501c2 0x6cc2bf87ab0c21 0x12c44f283710ef6 0x87459c4b3d8956) (w 0x1c1c5b386cb0d32 0xf5431e836908e6 0x291407080dd1426 0xd2a5aec26905da)) (q (w 0x59c383836517ce 0xdc43758b310366 0x12c42558b5d15f2 0x9a41768a4501c2) (w 0x143c0b18b388367 0x16c4365869911ca 0x184c4d187ab0f46 0x25240ee86689673))))) (q (q (q (q (w 0x16b42ec85d71316 0x1b041e883d51672 0x37407082690366 0x6ce50982ed148a) (w 0x2cc450188f101fd 0x244c6118c3e91e3 0x283438386fd16ea 0x1dec375857f0696)) (q (w 0xbb44f28af906e2 0x21fa4a4c4ab0962 0x6cc0c68b5d8a6a 0x1fdc44081871112) (w 0xc1268c4910fa 0x1c3a0c3c04100d6 0x1b5c4c5470f88da 0x3543694b678bb2))) (q (q (w 0x174c2fa46d38e1e 0x190c18286a306e2 0xf441ea80cb01aa 0x1c3e191846d134e) (w 0x19d45b5cb3101fd 0x59c0b1876b0d3e 0x22ec2bb8be715f6 0x2dd629a8b2d0c3a)) (q (w 0x58c34f80cb1405 0x14d445e8be702ce 0xc8c387879316ea 0xbac17382ed05ca) (w 0x2d2e1f88b4a96eb 0x30fc1e883d50da2 0x1a5438181bb16fe 0xc8c3368671125e)))) (q (q (q (w 0x2e4c52c8b749727 0xc1c5c54b7585ce 0x189c59684030f32 0x2cec463875f0eb6) (w 0x201a5d3c2ed05ca 0x2dd40a68be70a6a 0x19f25bac323174e 0x11b438782b90baa)) (q (w 0x20246054ba79426 0x2dfa5d5c8bb116e 0x2394381850b17ae 0x8ec13686c30d8e) (w 0x59c478876f0d3e 0x38419184ff17ce 0x14d45d54bd7948a 0x2fe629a88bc9757))) (q (q (w 0x2e9c5eb87931756 0x38450984bb043a 0x252c3474c13948a 0x1a7c0dd823b1833) (w 0x59c478816317ae 0x2914070832317ce 0x6ec4c7830897af 0x2f5c0e38219059a)) (q (w 0x59c0b188f10daa 0x2914070832317ce 0x11ac1ea863c8dab 0x3741918b39167a) (w 0x2d9a31eca4501c2 0x1b5410e863d0b5a 0x304c3698a130976 0x291407080d1049a))))))) (q (q (q (q (q (q (w 0x2bec1a5463d96ea 0x27c45a083650df6 0x1d543ae867512da 0xdbc2a48b3b0ebe) (w 0x291407083230c7a 0x28a4287436f96ea 0x18f60a68153177a 0x1a6c61f81630379)) (q (w 0xf441a586f50dee 0x1a543818b7f06ca 0xb9c13580ff0ce2 0x6140c683230c7a) (w 0x7145d3426b8316 0x1b4e191863d0e1e 0x2d0a37ac6271755 0x11ac4a4899b07a2))) (q (q (w 0x1bde36983230c7a 0xf441ea80d51689 0x2dca387cb49134e 0x266c36f86e307a2) (w 0x11ac37b89490622 0xc8c31e8b490e1e 0x232400b8b808def 0x1c8c3818a0c8e1f)) (q (w 0x1bd437b8bf891e3 0x62c0c2818d0da6 0xc8c31e836f04d6 0x252629a88b48deb) (w 0x18f41b7818d0dea 0x30b407f436f8646 0x1a04598816d0deb 0x2c5c0ec869f01aa)))) (q (q (q (w 0xbb417388b30c4e 0x200c455880505ca 0x8ec60c81b89453 0x2cc433f869f02da) (w 0x37440188ab0c6e 0x12ec10e80d501c2 0x9345098a29148a 0x11602287469453)) (q (w 0x2ce645485350005 0xc1b78a29031a 0x61e020806b030e 0xfec1b7c43b0825) (w 0x2cf626c88889453 0x232426884d712f9 0x2d0e1fd843b09b2 0x25f25b3c2ed167a))) (q (q (w 0x23245b9c3c109a2 0xfec21d84d90866 0x244c5214b75967a 0x10ec2084a4391de) (w 0x22040d94b8187f6 0x139422f8b810fee 0x36c5ba8a430e8e 0x129c1268b67148a)) (q (w 0x13644594b758006 0x10ca5dec2ed1757 0x2ef452280db16e6 0x22b443e83fb0876) (w 0x2d725b9c00316ea 0x8745af4b439686 0x25c446e8be509ca 0x1ba4489874d0622))))) (q (q (q (q (w 0x2d7e38386fd0e06 0x15fc5bac7ab0c29 0x36c3bb80ff0cea 0xcec1a584330dd6) (w 0x1bac5af8a0c8dd7 0xc744cd83d107aa 0xc1fd843b1452 0x62c5a18b5d094e)) (q (w 0x6345b3814f030a 0x104035800316e6 0x239459d46eb830e 0x283461f86ff1687) (w 0x190c37d834b1532 0x296406580d51682 0x2e4a54cc3230c7a 0x18f454c866d1686))) (q (q (w 0x1d5c5064a998646 0xdc41a58baf08c2 0x1d5e19186fb0ee6 0x2e9c3ab80d50609) (w 0x291425d80dd01c2 0x2a640e281c905ce 0x231a0e2c3230c7a 0x2dac34f41c989b2)) (q (w 0x2a66191863d1726 0x291436a80e10da5 0x58c0e48a9905ce 0xf540e28be702ce) (w 0x266c509863d07a2 0x129c126832301a2 0x1b5649a84e4838b 0x2d143ab84610622)))) (q (q (q (w 0xf541e886d31682 0x53c06a83231336 0x9ac0c58185031a 0x11845d485108eaf) (w 0x1d2c18884e5035e 0x19b431f88e50dc6 0x266c1e886d30eae 0x129c0e4832304d6)) (q (w 0x2eac0e2818b030a 0x18f459d8b44838b 0x2d120e4ca4501c2 0xf440e488ab1006) (w 0x354272840908d6 0x290c07087470eaa 0xbb45a486c1148a 0x1e7c5f241c9894e))) (q (q (w 0xbb419186f71676 0x62c0c2818d094e 0x7140e4818d1672 0x18b416c8960838b) (w 0x61c0e286ea8393 0x1492020c06b0082 0x61e27f818d167e 0x24fa0e2c0f71259)) (q (w 0x9040e2426b8c42 0x1b0652880fe8c7b 0x11b427246eb8376 0xf661ec84ea8def) (w 0x266a3abc47509c9 0x185c464493587b6 0x15d2521c5510aaa 0x11b44304a518efa)))))) (q (q (q (q (q (w 0x2a94159864a9673 0x2cde2e88b369683 0x9ba5a1c2270169 0xc4a5a2c6df11de) (w 0x246c1894a1f943e 0xc5c24483829237 0xbb443a4b5f8032 0x28de31f8a3690eb)) (q (w 0x240a18dc5530635 0x63425d490385da 0x2dae489861096cf 0x117c237895b0fa1) (w 0x2b261598ac896e7 0x183a5c9c6750ed5 0x183a491c4e51246 0x2040924ba78ba2))) (q (q (w 0xbd658d82f49753 0x19f650987590cf9 0x4563a981151475 0x13ac1e883d5151d) (w 0x19f42e9811509ca 0x45603582c908ea 0x244233ec463151d 0x19c23acc5690932)) (q (w 0x36c0c180ff0c92 0xa34180892d0502 0x1926001806b0482 0x9742dd85c105e9) (w 0x25405a4a3b937a 0xb3c0a08b1b844e 0xf6c1318bab8f6e 0xe545f3899b02ba)))) (q (q (q (w 0x1ff4449831d073e 0x162c1818618977b 0x170412e82cf1827 0x126c5de84150b72) (w 0x129c26d84d3188a 0x137c22085cb1476 0x223c0c687fd1126 0x16ec4b44a3b8a6a)) (q (w 0x2f9a17ac2f50826 0x126c0ae8417063a 0x17041fe878504c2 0xbd60c689bd05ea) (w 0x5741ed8bab04c1 0xe7c1ca8be71336 0x126c2e08417063a 0x136c2698c4512fa))) (q (q (w 0x1ff444982f5094e 0xb9c52242f5911a 0x407081631532 0x21e419186d317ce) (w 0x4543eb8a3b05ea 0x19244298a13031a 0x1ac44887fb112e 0x13fc18d86270c16)) (q (w 0x22340018535111e 0x2c342c041158082 0x165430c42f5851a 0x30f44d482fb04d6) (w 0x224c08a85db1826 0xc02086270ffa 0xe7e17e8ae0822b 0x1e7451e867513f9))))) (q (q (q (q (w 0x11d44f08b0905ca 0x30b2324c5d10592 0x57414080ff0306 0x272c46a82fd01b6) (w 0x192632487d7149e 0x278403586650db5 0x11c423685d105da 0x1922332cb3708c6)) (q (w 0x226403587fd1126 0x214c1468241022a 0x2ee2324c0030082 0xbf433882810d2a) (w 0x36c0ae811101fe 0x9044e588d5145a 0x214c3248897051a 0x1ac3fe88930006))) (q (q (w 0x2f5c0d941118082 0xbb40c682690cca 0x14d444781111426 0x22443fd8003049a) (w 0x45444c888d00d6 0x24405740038082 0x44631082f48083 0x45659185c104c1)) (q (w 0x30120d9c6fb0695 0xec4274426980ce 0x3fa17ac3d106c2 0x2f3c188434b86be) (w 0xc842ac850a8c93 0x1b4e19d842e8ccb 0x13a236dc39d066d 0x15d429046fb97a2)))) (q (q (q (w 0xbac0c8826c8f0b 0x2cc40c9827092d3 0x27f6351869f0c86 0x284e1d683a90a41) (w 0x1dd42ba46fb8df6 0x2dc01480b49477 0x2b8610f83129533 0x221259bc19b0501)) (q (w 0x133c2174bab81a2 0x2ef60f0816a9773 0x14ac5ebc3c306b1 0x30163b6855e8a57) (w 0x22a60cc3db09d1 0xa605a80b70052 0x1732615c2ed0619 0x18a42e64c2d8c5e))) (q (q (w 0x310631886009877 0x1802624c48f082d 0x14ac30b4c4d8ac6 0x31461a0899e989f) (w 0x108a629c5ab0845 0x26ba490c4e51242 0x18b42e64c558b56 0x10cc19d899e98af)) (q (w 0x10c41e0835898b3 0xcc28a817e98b7 0x26bc2d5892098bb 0x23d647a85f698bf) (w 0x318612f8a2d02fd 0x2342631c07f0171 0xd044eb4ac39586 0x8445794c65906a)))))))) (q (q (q (q (q (q (q (w 0x3b4079871095e7 0x31a61fd843298cf 0x2c3e1208b0f1479 0x31ae2ab83cf0b4d) (w 0x1392636c04d0351 0x7845d149c99392 0x37c071830498df 0x31c63868371101e)) (q (w 0x31ce21389270a41 0x5ac63ac6810e19 0x31e6493852498ef 0x187430d8af313c5) (w 0x10e44aa4c7b85f2 0x23ac4b6838092ab 0x31f610381a88703 0x1e9263fc48f0c11))) (q (q (w 0x1842640c3691332 0x3e46344c83955e 0x321e27f850c990b 0x4ae095812f0241) (w 0x12a4644c3f51241 0x2efc1894c8b88c6 0x1092646c2c7177f 0x11e45344c8f81ca)) (q (w 0x9145ff4c918592 0x2ffe20a826304ba 0x324e25782ed1209 0x13d264ac58b0c39) (w 0xfa427c4c97828a 0x4f264dc6311933 0x160c30b4c9d813a 0x1624264861c993f)))) (q (q (q (w 0x328e1ed89a69943 0x1052652c5170829 0x132c64e4ca78666 0x32a6266861c993b) (w 0x32ae2c484db0c39 0x304a656c49d0c0d 0xc0c55c4caf8bb6 0x25da658c62f0bb6)) (q (w 0xf042194cb38c5e 0x10ec2184cb58862 0x24ee21e893a996f 0x6f265cc6211659) (w 0x10fc5884cbb8d22 0x10441cd8412997b 0x309661284108737 0x32da65fc34d11d1))) (q (q (w 0x2d141864cc189aa 0x1482661c2c3168b 0x1ea41714cc58aee 0x2abc2904cc7939a) (w 0x1da44f88a0c955f 0x332e1648a689993 0x13d2666c2ed0c21 0x2a9a667c3cf08be)) (q (w 0x334618886e31356 0x2af2669c48d082d 0x1ac59f4cd580d6 0x335e0a284fa967f) (w 0x3366217804f0861 0x10da66dc3fb0876 0x23b46474cdd81ea 0x50c27b48ed86ca))))) (q (q (q (q (w 0x3386176826e99bf 0x132c2794ce3846a 0x339e03380fe99cb 0x33a63b586cb130d) (w 0x10da328c18d0ca1 0x16e466c4ceb869e 0x33be26284f299db 0x1172678c2090b4d)) (q (w 0x1872679c4bf0bc2 0x1b0a67ac3bb077a 0x16e43004cf78e16 0xe661ca8399081e) (w 0x33e624a814309e9 0x335a67dc0e519c5 0x100466c4cfd899a 0x3406161825299ff))) (q (q (w 0x18525bac6cb16e9 0x20405c4d03924a 0xb644a64d0587ce 0x32be3118cae9a0f) (w 0x150a605c6231815 0xd642174d09835a 0x27e620089f89a17 0xa22686c4010861)) (q (w 0x18c44a64d0f8602 0x158c31186009a23 0x60c4944d138bb6 0x93c3854d1581b6) (w 0x345e0288358849f 0x103a68cc2210379 0x85c1854d1b891e 0x13246134d1d85ca)))) (q (q (q (w 0x347e16c8260984f 0x1c6a690c2c30619 0x220c009800d002e 0x2cd617d8b349a47) (w 0x89c0eb89e3059e 0x6c41b24d25845a 0xdc20d8cb050682 0x23da693c3930896)) (q (w 0x652694c46d0ba2 0x34ae29085250402 0x34b623685d11245 0x19160eb82d30c89) (w 0x176c181862117a5 0x34be236864a97a7 0x296a323c3ff0c8d 0x24241374d3185f2))) (q (q (w 0x34ce47588ef01ca 0x18040f882a503ad 0x10045dc4d358c0a 0x15ce2b985189773) (w 0xb2c12981e10bed 0x25ea69bc8f30d6e 0x143a69cc2ed095e 0x5446804d3b8646)) (q (w 0x52c4e54d01829a 0x18cc554414b9016 0x2a8a69ec7ff1017 0x249c2134aa387de) (w 0x52a69fc341160a 0x1a5c33980ff01b6 0x15043f4806b0372 0x52e146814d029e)))))) (q (q (q (q (q (w 0x350623a82c9135d 0x1caa37ac06b0de9 0xd042924d439682 0x20426a2c153029e) (w 0xbf4143414b8296 0x2b8e57184149a8f 0x201a6a4c5570a19 0x24f42114d459a8a)) (q (w 0x352e2e0825e927b 0x9c436386950c71 0x5340a8814f01ca 0x52c3f885410fd2) (w 0x353e29d80029a9b 0x2d526a8c1ad0529 0x160c52d4d5385ca 0x206419d8ae89aab))) (q (q (w 0x9c44c3852501b6 0x5440a788ef12da 0x1a3c31c481982a6 0x10f429a88071032) (w 0x52c3f8814d029e 0x353a0a5c2910fd2 0x1fa40a587ff0832 0x16e421b414b8522)) (q (w 0x15043f446398c3e 0x106429d80030fe3 0x206621e8c3a8fff 0x52e0a587ff1a79) (w 0x35123ffc33b164d 0x35343fd4b278a6a 0x12bc307414b8296 0x52c4084d3d8ba2)))) (q (q (q (w 0x35161ed84ea8297 0x34026a6c0db086d 0x355e0a587ed0d6e 0x20446ab8763164d) (w 0x52c06b87ec964f 0x356632982529aaf 0x27b6257834113d9 0x127465685b90829)) (q (w 0x155c15982c10f92 0x1d845824d5b863a 0x200c29a8807178e 0x143a5e3c14f0a76) (w 0x23941298b831ab6 0x2c143b587630ca6 0x14fc29c8803100e 0x54c0a68151029e))) (q (q (w 0x355c3fb814b0fda 0x1fa2593cb27102a 0x13f23f4cb27178e 0xe2423f4b278776) (w 0x1fa63f488109707 0x2fcc1d485ab1371 0x91e12382b0978f 0xac625383cf09d1)) (q (w 0x356e2e8879d0be5 0x6e4287835d0a49 0x1aec4b686950eb6 0x54c0a6814f0d6a) (w 0xb044ae87c8829f 0x53c6808253102a 0x14ec29a8803100e 0x52c3f6814d02a2))))) (q (q (q (q (w 0x355c3fb843b07f6 0x20443f887e90ff6 0x5361f48acc8297 0x2c420a7c56b0c11) (w 0x2c3a0a8c3fb0872 0xfec65b4153851a 0x1fa63118d548f93 0x33023f6c62b10c9)) (q (w 0xe5c1cc47f187f6 0x1fde2a38d268733 0x1e823fdc48711fd 0x11dc5e147a18bb6) (w 0x2c61b980b09007 0x1d208dc1410235 0x22039c073000e 0x11dc470400987fe))) (q (q (w 0x1184235837080eb 0x204627f89c6900f 0x20560a580cd16f1 0x3292432c4971a0d) (w 0x18143048be10b72 0x1052470c2d9093a 0x2f8430485b916de 0x23fe24e82d912b6)) (q (w 0xa6405d8bcd0d7d 0x9c40db825303f6 0x1b2c34c8653138a 0x2ee0a5818d046a) (w 0x2ec0db81dd04a5 0x63411a86990ca6 0xd7428740bb803a 0x2ccc2a480bb0ebe)))) (q (q (q (w 0x13fc0c685250372 0xd764dd840a8177 0x6e235fc3ef0646 0x32624ddc18f00b2) (w 0x50c0924acd8c56 0x122c4ad4b0f9646 0xc6c2e14b6f8bba 0x2f0e0d8850e96f3)) (q (w 0x1c8c4b687030eb6 0x13fc1f789ff0e3a 0x329614685cc9933 0x32de1fb80df0849) (w 0x85c6354cc18682 0x1d6c0de83670a1a 0x13da635c6950e06 0xc0430d4d018886))) (q (q (w 0x240648088de9a0f 0x1aae0a586ab0445 0xcda4e1c9c30a45 0x1482693c0330a2a) (w 0x355e27f8d558682 0x18226aec5db0b85 0x6526afc56b05ae 0x37c2114195806e)) (q (w 0x1b3439f84b89ac3 0x1cfe1a084248973 0x358e58282ab04e1 0x24bc23b8a150815) (w 0x76c0b64d6591e6 0x2c9e59384f69acf 0x13e26b4c6211341 0x346a6b5c3e3092a))))))) (q (q (q (q (q (q (w 0xb1c2f94d1b8872 0x175c259860e9adb 0x12cc25a86689adf 0x18945cf4d718296) (w 0x16f62de84149ae7 0xe26274838909c9 0x2b02508c14b1421 0x52c5954ac18296)) (q (w 0x1f4e0a587d29657 0x1231bc14b0c6d 0x52c31d40058296 0x26960a589a48c77) (w 0x280a182c14b0609 0x52c3214a038296 0x1a8e0a586a28c87 0x1a7a352c14b0d49))) (q (q (w 0x52c320469f8296 0x1a6e0a5869a8c83 0x203a0e5c14b0395 0x52c333480f8296) (w 0x2f7e0a58bde8ccf 0x1a72334c14b0cd1 0x52c61f469d8296 0x1b5e0a586d6987f)) (q (w 0x2ff25b2c14b16c9 0x52c5f14bfd8296 0x2cc60a58b3097c7 0x31c24fec14b13f9) (w 0xf44334414b8296 0x35d6316888698e3 0x2e0c6bbc6cf0e75 0x35e632186a29707)))) (q (q (q (w 0xd0c2bf8a030eed 0x35ee46889b90766 0x35f644681651049 0x1eaa6bfc3db0f89) (w 0xe442b046f98df2 0x59427f88110a1a 0x158621e8c2c8723 0x5c00680130ef1)) (q (w 0xc141b84c2d9142 0xc4c1738c3e9b03 0xcf41b04d83861a 0x16c42914d8587a2) (w 0x18026c3c96d04e2 0x35c4fb4d898b76 0x7cc0f881249b17 0x2af655e850a83e7))) (q (q (w 0x1ce6359873908f9 0x1c320e5c1cb053d 0x15fa14fc4ad0952 0x66c4e84d8d83fa) (w 0x274614782870506 0x36026c7c2f90c3d 0x60c5434d91863e 0x8d4072826e950f)) (q (w 0x153c2aa86029b27 0x365e0b281bc9b2b 0x23121a9c35319b9 0x6344e24cdd9b2a) (w 0x336c1fd8d0a9b2b 0x366e2d88d549b33 0x31b61408c6d0505 0x170a6cec3231931))))) (q (q (q (q (w 0x367e2a9855507f6 0x1f864628cad0fc1 0x240a6d0c3ed0b85 0x109a481c4af01ca) (w 0x335a6d1c4af1926 0xb0c66e4da5898e 0x124427c4cdd8566 0x36a629a88c09b4f)) (q (w 0x346a6d5cb5b191d 0x85c4e04d1b87f6 0xb0416187e09b5b 0x1f862a785550566) (w 0xa026d7c2eb0cd1 0x8c0b54db18482 0x15543148a949b67 0x30c1424a958aa2))) (q (q (w 0x3dc14340c38482 0xad415f86a49b6b 0x244c47188d09b6f 0x35c4234db991d6) (w 0x36f64358b809b77 0x36fe11b82391655 0x21740c682ed19a1 0x31462578c509b83)) (q (w 0x220c6ddc0031b75 0x371616386689b87 0x20426e3c57b0d3d 0x36c1444dc98646) (w 0x2b0e1a08ac29b97 0x63456184d91125 0x36a445b84a710ba 0x1b7c180896d11d6)))) (q (q (q (w 0x185c17282170622 0x2b0e2a885550c32 0x2b0c41785411181 0xc0455c4ac38b46) (w 0x373e1728ca89b9b 0x211c21087291b91 0x21c444180c307de 0x52a394c8930682)) (q (w 0xfd419383210af2 0x25b4210850f1aae 0x1a44347872f11ca 0x1ac0b281bd18d6) (w 0x15142a8828d108e 0x20bc56188c9042e 0x14ec45684ff0b46 0x31ae6d488b70682))) (q (q (w 0x85c6e8c06b030d 0x335a6e9cda9116e 0x374c42e8c6b094e 0x168c118882f0b96) (w 0xd0429d88ad0b4a 0x36a445b81d503a2 0x5145558c9899af 0x21c425388830646)) (q (w 0x2172394c4190e52 0x85c66b87291ba2 0x16942d18231105e 0x7441a0853b115a) (w 0x7466d488b703aa 0x238c3f08d590f55 0x12bc52e89b91106 0x16963f088828463)))))) (q (q (q (q (q (w 0x1ba4472830b1b92 0x59411887330e56 0xb941198241108e 0x217410b8287050a) (w 0x2b0c46483410ca2 0x29da118cda9116e 0xd04257823101b6 0x36a445b8ac31192)) (q (w 0x744450853b115a 0x194442e8c6b105e 0xd040e888a1095e 0x2b0c4648da9116e) (w 0x169418941d1905e 0x1a5447286e51b92 0x1ac0b281bd0d22 0x22dc10b828d108e))) (q (q (w 0x2ca46e142319b52 0x22b42d1882f0462 0x37040e888930a76 0x20bc6d488b7042e) (w 0x94a118cac31192 0x220c3f08d9f0466 0x1a4435b88e51b92 0x22dc10b8165037a)) (q (w 0x224c29d88ad1b52 0x1696417806b03a2 0x9cc394c0db12d5 0x6ec19d868f11de) (w 0x21740c682ed030e 0x169442385cd051a 0x8c4450843d00d6 0x14ec45681d11126)))) (q (q (q (w 0x22dc10b882f0b46 0x150456188c91b52 0xbb46da885c83a3 0x1ac0de423185ca) (w 0x1f86475873e8b4b 0x23024b5c4a711a1 0x14464241d183a2 0x74252ec1a9034e)) (q (w 0x94418941bf837e 0x60c10b8cd084a3 0x69c0a982e5105e 0x6a446080d7108e) (w 0x36a40e881d5037e 0x297621d8a5c94ef 0x29744498b3f1609 0x29dc441853b115a))) (q (q (w 0x20bc0c188b7042e 0x36a40e881d5037e 0x25fc6c941bf9182 0x24243c7861483a3) (w 0x12bc07282ed1926 0x34ac321868a92ff 0x242428f89a294ef 0x25fc2578c931b46)) (q (w 0x3552555c0e505da 0x1cb43b288d10b5e 0x2b0e2578d3d0f4a 0xd8259fc3ef0815) (w 0x20ba635c50b144a 0x16cc4684cd78a82 0x1da436589cd04da 0x21740c68b050ed6))))) (q (q (q (q (w 0x185c17284a70602 0x335c2a885550c32 0x22dc449853b115a 0x26644fd4d3d8a6a) (w 0x12bc2748cd70e96 0x169c1e78d3d1192 0xd040df854f0aa2 0x34f629a88b71126)) (q (w 0x37240c180c3108d 0x1bfc34c88e50376 0x220c19183610e0e 0x8840c3885d10e2) (w 0x22841f487c100d2 0x335c44983411a7a 0x14ec4568535116e 0x153c2a885a7079e))) (q (q (w 0x10646dd40c3837e 0x30c594888319ae 0x2aa44504d3d8a76 0x211a061c0c31a7a) (w 0x231415982c30b02 0x143a554c0c30c5a 0x280c0b3832719aa 0x37c4d784630e1a)) (q (w 0x1ac47388f901c6 0x15e442e8aa90a8a 0xd042578ac30ca2 0x14d445b84ff19ae) (w 0x23242e886331142 0x30c31688c50c4e 0x24da2a2c53b115a 0x29742e182310466)))) (q (w 0x59406b888307f6 0x155400188470586 0x335c0d6855303aa 0x228431388c90a6a) (w 0x30c31688c50c66 0x1514449853b115a 0x187 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(2,220453289377796),(4,125358822826131),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,515044718053547161499015979150),(32,6493974569610130817159),(34,1589840494832894014),(47,1333121018260430853),(57,11275468937),(58,14021056788617746849869),(79,113260906021007),(88,76170591772475986719899784),(93,886454532439467932373360123940),(94,155035032059931),(96,1270064574820999191),(97,16712032440),(98,118209647976595),(117,572017632124321840),(136,77078356174458869278744738),(138,8412665660499171803277),(141,4746631082646245205065238886621319),(149,1004423673720004748),(165,846783026873813153361980653572),(166,9445746394417134305425),(167,1153060607593250989),(168,139103322169557),(169,1121500773102297223),(181,10773132750418941878276),(182,10773348927599370608644),(189,810742502202318980),(190,1026919682631073957),(191,1026915284316102788),(192,1026919682362613892),(195,31133566412661804285370376),(202,10846928735012546469897),(203,10847144907794660253702),(204,10847144912193109417990),(211,1035927981531660455),(212,1035923583082487942),(213,1035927981128999046),(216,886464203846024866999950450725),(217,15053002578593220976646),(223,1925297),(226,1148536114828992690),(228,1139547608681193629),(229,38085074311363111413989420),(232,391847256468676661),(249,1067474069577007261),(287,14757656497436332810258),(291,9224227824150620070045),(293,837769598330101906),(295,15385134050509878370341),(296,175925417607205),(301,1022420481855627428),(308,180326417072145),(309,1148557009912430780),(314,255041945254946268964603609110),(335,14610298741271156154444),(337,130870721258093759498174490),(340,1135011022027194523),(341,2941239),(343,76774980719648480066453646),(344,193529013477473),(350,1711436584052023325),(359,8633927506343123763357),(361,9335106447525364908189),(367,138551150149788),(369,1720444885033271351),(378,1585447395251576900),(380,9408893424920318804130),(386,224851335888900),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,15436906723),(410,116561924366468),(411,125358017388676),(412,125358554259588),(421,153937064288278),(425,1040453574143393927),(426,126458200178887),(427,117661570228358),(428,126457663250566),(430,3394583760616229994504),(439,1121514519011147972),(440,1837526928123871308),(442,923326993851793540),(444,932334193106534532),(447,986377388634980484),(448,15237506057473788264470),(449,119860593524899),(452,193520556818509),(454,563017030878871612),(456,901327947572958998693593579561),(460,9445872495206566863053),(461,118761551708365),(463,1040432681274720431),(464,9445872513899875115196),(492,1585320401323008017),(508,15052948535398095282194),(513,15975164124848787365896),(514,981902380739747986),(552,126035018123768025208995866),(557,1026939476592181380),(604,38085074460002242498510924),(605,279249567927812104),(641,1135037413527748780),(643,1531274456948449348),(661,16040648838),(687,1639370194458083372),(688,1139547610023649464),(697,8449626711987856973988),(698,1648386740299874350),(703,1648378493358686254),(704,136901815623861),(713,1144045712428351662),(722,162730942472228),(730,1927607717301207090),(734,124809335447748),(755,1144052860663316666),(762,37783433323425291303231529),(795,213856219611140),(796,77077802650529023699435670),(797,216055242866692),(798,1148536114828992693),(799,3449113),(800,1751958533056086060),(801,222652312633348),(802,626468995135826796303411855517),(803,959366236768223379),(804,13209309965288424849455),(805,15385147558010427047996),(806,436899746759098436),(807,3800452665381587591190),(808,38387195238940657773371433),(809,3547445),(810,1860056471401062438),(812,3318031),(814,3481873),(815,3547409),(817,4686035998008270356540),(818,1603350193599430733),(819,3173083187703512612868),(820,32039854985043497118449708),(823,32988570238984),(825,3514649),(826,3547417),(828,3318043),(829,3350811),(830,2555893127110045134517148888711244),(832,3252517),(834,3350821),(836,3252519),(838,3350823),(841,2892073),(842,3481897),(844,3547433),(845,1769972931565568044),(846,262462330902642123870004674578),(847,1783483730447679532),(848,124826092160020613624643610),(849,1819512527466643500),(850,1842030525603495980),(853,121332028120386467543837097988),(855,1373656166504710220),(856,126035017979635242799349786),(857,1751958535203831884),(859,3416373),(860,37783433282875301464260644),(863,3726656681889508229128),(864,19931512840),(866,3137847),(869,3547447),(870,1769972933713313868),(871,1806001730732277836),(872,1824016129241759820),(873,999917878962176071),(874,176478126587996),(875,307041168527758110209454997532),(877,130307430326404),(878,80273342496875),(884,3547457),(885,216195324652470280),(887,3285317),(888,3318085),(890,22542538801174),(891,1585335794821480533),(892,25703202876),(893,13209454080476299665487),(896,846777897297813668),(897,3481929),(898,235850613440520),(900,8634103167071704154309),(901,1878068121400131634),(902,1783483732595425356),(903,1144034165945630846),(904,756685010740740136),(905,1026900988382969956),(906,1517771354580566092),(909,954843394345042004),(911,138550545711189),(912,3121493),(914,3514709),(916,1013428677844189207),(918,3449175),(920,3449189),(922,1134987379439861884),(923,1143994578694602878),(924,262472305979671137239970709532),(927,1540287703248683030),(928,963850593599782998),(929,819735405523927094),(935,235851754471441),(936,1035908187637710950),(939,1585335794821480477),(940,1153061709319676109),(941,3481957),(944,2941225),(946,3449191),(947,3481959),(956,1008886589873487968),(959,810728206269186100),(960,1860053722890649650),(961,70730683699002957085638806),(962,906280312266797301755026128942),(963,13134568224770857803817),(964,15385039458423552778281),(965,136354073264332),(966,107605761626495690752827428),(967,1724912745834758166),(969,141303955308668),(970,9445872513899875238061),(975,3137893),(976,1148555906038276252),(996,1121518367436087446),(1001,7220787912409933663545093641322532),(1008,1860043276791988246),(1012,140204712976574),(1014,1148541614803321039),(1016,9408960992110882447510),(1018,1035926876180766772),(1019,1837528577726980174),(1021,139102919524565),(1023,968389378672681031),(1025,1878069770868924493),(1027,15053020599040051159118),(1029,136904298913976),(1031,14648255077280829849604),(1032,13134545706772720951337),(1034,27179327494),(1036,1148554809278390456),(1040,1144039658134085701),(1052,98966516506685),(1063,9445746397716005191887),(1074,9445872502354197520541),(1075,38386863152510234679238678),(1076,1391671665264181284),(1077,193528878342238),(1078,120960574963781),(1079,1720444882952609847),(1080,1153058408905744568),(1081,136349240836228),(1082,1860056471401062422),(1083,614087176374680818892150145181),(1128,1540287703718486098),(1129,12618036870511105556559),(1130,136901480063140),(1131,23689609224),(1132,828761848849604741),(1133,855785096552554646),(1134,1720444885033271358),(1135,1540282755446382614),(1136,9445872502353392214173),(1137,1720444882952806462),(1138,3416421),(1139,423386198426435592),(1140,9408812373322977894598),(1141,3383639),(1142,3210102802482377187336),(1143,3383607),(1144,187471430713385),(1145,3416445),(1146,4612172460519632535612),(1147,4612235516962065334364),(1148,4612235513113774637133),(1149,4685909894469455069254),(1150,1153061708313116883),(1151,9445872501803636400285),(1152,1265563178176782358),(1153,572010484828921904),(1154,12655038443398636167190),(1155,1013432525396541492),(1156,1540282755446104086),(1157,138003475005653),(1158,9445872506202152960213),(1159,1396149973036736534),(1160,1153061709319864540),(1161,3383679),(1162,8707854093673433104436),(1163,1612349146651205702),(1164,2810197),(1165,25568968752),(1166,1580821749363753036),(1167,140204712886460),(1168,3579091739247999860758),(1169,4686022494356415168604),(1170,210562987049040),(1171,2941271),(1172,1148519072331514006),(1173,107606942186586264648056868),(1174,1148519072331612310),(1175,3416405),(1176,2892117),(1177,3514721),(1178,436900845464985608),(1179,279256165802983460),(1180,169878707732528),(1181,1121520016703504534),(1182,115465033918161135642271766),(1183,1153061709319864508),(1184,1720444884831944759),(1185,3137857),(1186,1148557008301629628),(1187,279253416688271382),(1188,16710983782),(1189,1860020734655873062),(1190,1153060608197492924),(1191,1148549309102653602),(1192,103366442524819),(1193,1153060609606778941),(1194,123709823836373),(1195,3137879),(1196,1603336997244919844),(1197,9445872513898734067869),(1198,1139529467276443805),(1199,1153060607593390268),(1200,1153060606586618013),(1201,2924885),(1202,1139511873076895901),(1203,25703202864),(1204,1396172513025081391),(1205,1540353675020132434),(1206,3383655),(1207,2941285),(1208,1720444883154198590),(1209,950360688727212182),(1210,77380587521269540660576461),(1211,9445872513899069612189),(1212,8191340745016902598798),(1213,115465033918152339079282710),(1214,70730573144656898594324686),(1215,572017632325853239),(1216,1860016886029533206),(1217,3121509),(1218,38388006873147058443141158),(1219,1396185707164614694),(1220,27649359932),(1221,571990141716283430),(1222,572025878327312444),(1223,2629929),(1224,9445881505701806047394),(1225,33551602663466231273193518),(1226,314470321581150056055650746431),(1227,1724930340168548422),(1228,3449161),(1229,436900846270709768),(1230,436899746759098376),(1231,436900846270726152),(1232,1153061709319880926),(1233,38387896201690914952200230),(1234,32039670540121858879045636),(1235,436899746759081992),(1236,9335106447525834768546),(1237,3449129),(1238,117112082825309),(1239,4612235510914550038588),(1240,4612235510914415722556),(1241,1387141674270367780),(1242,1603349094557589540),(1243,101167352160420),(1244,12618144956902162448454),(1245,1333122117302255623),(1246,633902377769191262887582384285),(1247,139102919516317),(1248,175930383720496),(1249,108210298332287599078989862),(1250,1396149973036736550),(1251,13134536697924198768681),(1252,4686022487209388245054),(1253,8633904989444968300694),(1254,3514711),(1255,2810167),(1256,616564868735153834017265303702),(1257,188572754493532),(1258,3579091739247999860806),(1259,4686035998007800537158),(1260,1396185707164639270),(1261,23689936956),(1262,436900847075967036),(1263,1540282755446382662),(1264,563017030140674077),(1265,1148555905367113890),(1266,14942434715138039472204),(1267,563017030878797872),(1268,572025875844210726),(1269,26297162157928486757777430),(1270,38387195238940656766722086),(1271,3121433),(1272,3514697),(1273,2695465),(1274,8191210138978240086161),(1275,116558702215221),(1276,120411020517526),(1277,180325276237865),(1278,51509735027116656698627264127892078596),(1279,1531279404817883218),(1280,98966516178996),(1281,218254266122244),(1282,572024229194088508),(1283,8191210155471317213334),(1284,153934379532305),(1285,1396198901773951014),(1286,180324605132841),(1287,1026919676791791668),(1288,945824577910286286126261583916),(1289,1612345298024800335),(1290,14020088513049064480837),(1291,103366442541237),(1292,7221379674953011468425913254453316),(1293,98967321485352),(1294,114861087508179586625601596),(1295,563009333223718960),(1296,9224371956933029675165),(1297,1148538865957093533),(1298,2924873),(1299,7674638254518985392264),(1300,136903627808964),(1301,92370050818182),(1302,101167217918125),(1303,22078996488),(1304,12080873557),(1305,71333560125763489279221905),(1306,1121499673590669476),(1307,18858098736),(1308,11275468809),(1309,1765480330611507246),(1310,1121500773102297238),(1311,100066027806774),(1312,1720444882952634419),(1313,140753260757118),(1314,279253416017051656),(1315,680077632284704776),(1316,2793753),(1317,12544222866021097775172),(1318,27649032200),(1319,70728949664524332602507421),(1320,1837537924649435182),(1321,1148555359906676919),(1322,139648446742613),(1323,140203706245310),(1324,153935319212039),(1325,1153061709319880894),(1327,118761551708253),(1328,990895282651799692),(1329,990895283725639825),(1330,103374594950228148538884118),(1331,18790817814),(1332,572025878327296055),(1333,1711436586065690677),(1334,10920927384338228887560),(1335,562984041973194790),(1336,990895282853224595),(1337,62870636653085369849487502),(1338,1711436584052031539),(1339,7261357683376656168054850616082436),(1340,3579091736498750930966),(1341,7674624745369370738828),(1342,139648446742581),(1343,1333121018595975206),(1344,9371909852130196578344),(1345,1126024165952250003),(1346,945853788819996819),(1347,1071983720074371111),(1348,990912327162527901),(1349,1013431976379195542),(1350,436899745416683537),(1351,38085074455495893823635532),(1352,175925887311889),(1353,9298019301845659697308),(1354,140204444573921),(1355,139652204838965),(1356,7674638256168252850309),(1357,120960776314949),(1358,37782916814591228576940092),(1359,118761685950660),(1360,175930249445405),(1361,3800484190580992409622),(1362,1032498819066746063026261762116),(1363,162730942472230),(1365,4686022490508124414007),(1366,7674638264415596716168),(1367,1724939137335443526),(1368,8302007728900404797638),(1369,1013430327178879174),(1370,1117010917370028164),(1371,2810153),(1372,1153061709118447806),(1373,896317493198864519),(1374,3984951637364395507720),(1375,8117414164280978440349),(1376,38387490413869084560539692),(1377,4686036005155699957847),(1378,188570942341128),(1379,1535786853340037188),(1380,1153060609605869629),(1381,9445746397715736682656),(1382,9408852909568585629841),(1383,9445746394417134690464),(1384,77379554463061318959366301),(1385,1040455769877504071),(1386,828762948695810071),(1387,8781474434586324025489),(1388,138001327259829),(1389,9445872497403912192181),(1390,6896653167013176954001666823831620),(1391,881490688558545371189553700932),(1392,175925887344657),(1393,107602515472476604881190948),(1394,1153060609606852796),(1395,1035945576267300947),(1396,9408852906269715513494),(1397,1477224662806372369),(1398,8191210148874247389329),(1399,1135011021691650204),(1400,1031425481885761669),(1401,1076461478293684399),(1402,77380661434325732129390767),(1403,828762948898250902),(1404,14610393321811267543116),(1405,1612349146651205670),(1406,9408852906269715611798),(1407,631420148985217473379543826582),(1408,8301827554674377588872),(1409,8117414159882596360325),(1410,1612345298226176038),(1411,136349105922089),(1412,1711437685778513980),(1413,8781650092566125265041),(1414,5192928284428055190603983178080418),(1415,68917073743762315646640285),(1416,1139534415280120018),(1417,1720444885033402430),(1418,1135007172124975158),(1419,9445881505702812680354),(1420,1135033560404377661),(1421,936844940499099788),(1422,1130533264211607716),(1423,77380661348778229326250146),(1424,1135032458745126981),(1425,125355601207437),(1426,1139547610023633080),(1427,9445746396616225054880),(1428,1153058408234655928),(1429,262474420308376188456381071364),(1430,1153061709319749822),(1431,103366643876021),(1432,218256749289476),(1433,13208364209366676987945),(1434,9408965480865357799581),(1435,7010591510958326538409),(1436,9297978721614351212598),(1437,195720251220036),(1438,1004420928631717972),(1439,1531274456680013892),(1440,1032497610029993782375696998468),(1441,7674633752568625479820),(1442,279256165937201174),(1443,4686035998008270356542),(1444,572010485097603134),(1445,1531277205727518788),(1446,1396149973036482579),(1447,170428463505427),(1448,1585336894333083677),(1449,1585336894333083733),(1450,1153061709319692478),(1451,9408956492909435797708),(1452,4686022485557973049373),(1453,1396161518378606614),(1454,136903425572948),(1455,4482939947130961613721524744781852),(1456,1153060607593251003),(1457,154486752968712),(1458,3099287206958198734852),(1459,3800308532600855928840),(1460,887303695062114436),(1461,1860056473280561214),(1462,1148536666665402566),(1463,1153060607526084765),(1464,13208332681418425950249),(1465,5192923331759285186911614091829302),(1466,1400689310483333182),(1467,136354408882380),(1468,1126026365982359730),(1469,1909596069181636702),(1470,14094708658021262041135),(1471,1477236208819634217),(1472,136903963369685),(1473,2515281262251981731508037960171548),(1474,3137817),(1475,13023973324872827199510),(1476,1585335794821406800),(1477,208924121587772),(1478,436886548726816776),(1479,68916889244808477129572509),(1480,208915598762076),(1481,2941209),(1482,1711436584052031547),(1483,136353871487108),(1484,1720444884831576111),(1485,1116996073828974756),(1486,1477236207812411397),(1487,1153061709319749815),(1488,972895731106496695),(1489,4575283472122610548780),(1490,4575283472122811891761),(1491,1720444885033402462),(1492,8117490733720645378193),(1493,16644735005),(1494,999917329072046230),(1495,1639378441399271473),(1496,140204713033950),(1497,195720251220004),(1498,140204712902846),(1499,1396146124343336982),(1500,1148538315999994054),(1501,15385134053259932745778),(1502,10773389459995748507652),(1503,14020966716625669029933),(1504,14020088501504192159789),(1505,7261984150550986895125064903589929),(1506,208915598639163),(1507,945892588104301574292467490895),(1508,1607807609510068232),(1509,1116996073828974629),(1510,1612345298024325127),(1511,1612345298225864751),(1512,1612345298024915023),(1513,1148557009912258735),(1514,1396170314471628822),(1515,131407076188294),(1516,1396220891536703526),(1517,1603340847884836932),(1518,14610298741270820560972),(1519,7748194937404919201578057411706924),(1520,9445872497403912167588),(1521,37480722140567033904218156),(1522,210015244607582),(1523,31133566403654604560826376),(1524,13134536697925876686916),(1525,1153061707843354814),(1526,1612345298225651719),(1527,120960709206212),(1528,1153060609606778989),(1529,14094897809210108289103),(1530,175930384293947),(1531,120960709206085),(1532,139654687866982),(1533,1477234009393643528),(1534,3099287206958534279172),(1535,66498779337639293068157062),(1536,107599010086635118155767844),(1537,999917878961037335),(1538,1747456585514975276),(1539,77380587624850132395589789),(1540,1333088032240238597),(1541,9408979016955356160162),(1542,125354795368533),(1543,940944446718709452741915803692),(1544,1148555359436914878),(1545,140754603163823),(1546,14094897809208564785231),(1547,66498853138076352968785928),(1548,193520556818449),(1549,968378385771675814),(1550,1603372184301772868),(1551,1783486482179801134),(1552,14093884496543492988990),(1553,1720444884026376251),(1554,76170591758970140204089500),(1555,1153061709319774415),(1556,1153061709319471277),(1557,175930383761463),(1558,1008926177124515936),(1559,1945624866200469566),(1560,932341890627543180),(1561,127008023109777),(1562,32947139744651717431099436),(1563,1837529677708247086),(1564,9334908288592877338781),(1565,1148554809278398648),(1566,633901773896631307477961785506),(1567,1819512527466668073),(1568,1139548160517742812),(1569,140204712566957),(1570,981902380337037398),(1571,136350247657488),(1572,1139534415280120004),(1573,238052791263291),(1574,1153060609606852828),(1575,9445881521098123174022),(1576,4685936918815998345224),(1577,1540298698834763798),(1578,4612122919274464043068),(1579,139104932790456),(1580,534855084482396669309302210568),(1581,69521204589670402033369222),(1582,108313439436965),(1583,37782510954696409709248534),(1584,8412544059460740776068),(1585,62870636653085369849487496),(1586,628924319453546936595252944936),(1587,824251100920053800),(1588,972895731307823254),(1589,3984951637365066612804),(1590,69520245219352135872135336),(1591,4575283472122610548773),(1592,262472608100405039658971807788),(1593,33249260510085932839911446),(1594,1319612970976264268),(1595,2150158270771006055183735801028612),(1596,1544791303614152742),(1597,5192928278685214803058177340702882),(1598,1035925232349929606),(1599,9445872506202488479932),(1600,210561845985288),(1601,1616862093402554430),(1602,7969961830873688367239),(1603,1603340847884836900),(1604,3579091739248268337174),(1605,563003285842878486),(1606,1711543788650594349),(1607,1540278906820018231),(1608,572025877857493021),(1609,12655038445049581330454),(1610,1153061707239112879),(1611,8302034753247350751377),(1612,31133566511758590756814889),(1613,9335065933273747423377),(1614,8301967182757513920662),(1615,1153061709118496990),(1616,1153061707440578750),(1617,436899745953357832),(1618,1153058408301519029),(1619,1031445275242807429),(1620,1153061708313141438),(1621,140754602811582),(1622,9335178530960543547549),(1623,17114833071),(1624,1148557009912340655),(1625,9335178538108174377117),(1626,972895731106570390),(1627,188022327394323),(1628,1148557009912316094),(1629,1873523836016951304),(1630,1139547610023633106),(1631,9408879927867479834831),(1632,188023401275411),(1633,4611965271844411818006),(1634,1612420065151172678),(1635,1544804499565822007),(1636,197367035363369),(1637,572025878327255069),(1638,1720444884832075831),(1639,8302034751044568457297),(1640,34088082022438),(1641,1013428677710028996),(1644,999917878962176135),(1645,1121518367436087431),(1646,140753259438133),(1647,9445746397716005191837),(1648,1396185707164614678),(1649,1396185707164639254),(1650,9445746396616225063119),(1651,18790662161),(1652,1616862088905768998),(1653,8191322758109539254407),(1654,1130525566757953671),(1655,77380661308244735987212496),(1656,9445804952206936891567),(1657,9408852908469007302810),(1658,1153061706366836926),(1659,1400686560898859058),(1660,8302034751047790600349),(1661,1396185709312139317),(1662,9445881507353825247377),(1663,999919528296767623),(1664,633900261816965561004399952032),(1665,4685968444013859700798),(1666,7563957791726800871560),(1667,1153061709118423223),(1668,136354878750761),(1669,69521425955105635693084806),(1670,999919528296767638),(1671,1148518522240155798),(1672,1139536614907412668),(1673,140204712960220),(1674,1148519072330473495),(1675,126457663250599),(1676,1333088032106094600),(1677,1139534415213011140),(1678,175934679687228),(1679,1139510223473770653),(1680,175930249560117),(1681,981901280825409620),(1682,77077654891907956163715217),(1683,13691822245),(1684,4686036004055785652309),(1685,886453927976544622506294968326),(1686,4686036005155297280085),(1687,15385147560759206117436),(1688,633902378470239620021729198242),(1689,1860038328989499447),(1690,633901773896631326170330546338),(1691,15385147558008279416877),(1692,115465033918153988346667030),(1693,1603336999258464292),(1695,3800484194429417340950),(1696,563017030140936221),(1697,849282484215757501690626613316),(1698,193520556802065),(1699,828762948495523990),(1700,1603411766250586148),(1701,116010826244260),(1702,999917328870719511),(1703,1121495819527831593),(1704,136351858475049),(1705,1153061709319692351),(1706,1612349146651181143),(1707,1612349146651205719),(1709,1945624866401779772),(1710,1148557008368713906),(1711,1153060607593193645),(1712,1540282755446358035),(1713,31133566489222998084861974),(1714,15385147574503101579341),(1715,10773348927599706152964),(1716,1148557009912447198),(1717,9445746397714998100125),(1718,1711436586065559597),(1719,1720444884026613847),(1720,314468810017979606455237853228),(1721,1148557008301703351),(1722,1157562007659970644),(1723,1571814550109012044),(1724,32038674249289996760563716),(1725,56827072960676825969641413021031088132),(1726,8412679160296561352741),(1727,1134986279256858705),(1728,32039854985043494433767428),(1729,14906410421716219519017),(1730,1477234009930588228),(1731,124833028351988749761298454),(1732,1153060608667254963),(1733,14228357173),(1734,1648378493358686257),(1735,631424986680973997978596769954),(1736,262470492295739758670963064836),(1737,1396163717401862197),(1738,11437445230550093045801),(1739,10920927384338698674184),(1740,75264118773202451481403598),(1741,1612349146651090995),(1742,3800484193329906098217),(1744,137454121533523),(1745,4685909891719534927894),(1746,9445746394417134698641),(1747,77379554490085665703985309),(1749,103374594950228149008785430),(1750,175933739753527),(1751,262470492037476331143924473900),(1752,855785096552554662),(1753,1315079681447624741),(1755,1842030525804879918),(1756,15237582618667923464254),(1758,12987629342410534559838),(1759,262474420123940274566078980100),(1762,309517049676330112222100930606),(1763,119688342114800850189107244),(1765,855784546461073431),(1766,1153061709118447799),(1767,1153061708313141311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3a0eac6d50625 0x39417189051212 0x1c844ff423185da 0x22822a9c5ef0a8b) (w 0x1d946aa46d5952a 0x211c66e830c8e43 0xd043a980030dd2 0x290c253899f09d2)) (q (w 0x14d445b853b05ca 0x6fc2a785a7079e 0x30c2e388c90c32 0x20bc03585510aaa) (w 0x155646486d50a82 0x316236ac16504a5 0x220c6cc83fb094e 0x211c14980f701ae))) (q (q (w 0xdf462888930006 0x15442d383cf0b96 0x6fc2a780c30b8e 0x14d445b853b00d6) (w 0xdf62aa8541105e 0x6f23c7c2ed16cd 0x224e1898883931e 0xa344238cdd02ca)) (q (w 0x1f04110878f10ba 0x1ac1be88a107d2 0x169c41788b7115a 0x15442a085350a76) (w 0x30c2e381bf0a9e 0x12c1ac40c38aaa 0x6fe06489fc8097 0xdf62878bbd0a15)))) (q (q (q (w 0x94a2a7c0c91b01 0x8ec1364551846e 0x12c42bc860e8aab 0x20be0128bfc8f83) (w 0x31da423c33b13f5 0x119c283485d8ab6 0x12cc21045078646 0x1db2450c34107ea)) (q (w 0x8740de48ad8c82 0x1c541ee48b782c6 0x9240768a848e2b 0xcac28748c587fe) (w 0xe3c27548c982ce 0x13aa521c3d506d2 0x29761ea832117d2 0x18402d863b0d51))) (q (q (w 0x30c46046a98446 0x230603583688187 0x2a5634f818b1405 0x323a423c847086d) (w 0xfdc5014aa98682 0x37c071830496cf 0x31461a18a02977b 0x299262cc46b09d5)) (q (w 0xe60728039006e 0x65e0cb869b0d0d 0x1a8a34dc0f71515 0x4f2532c2ef05d2) (w 0xfbc6b24c77813e 0x335e2d4852299ab 0x31c266ec38b0bed 0xf542754c7188c6))))) (q (q (q (q (w 0xf626aac4711a7b 0x3a450143d988e2 0xc2c0d789c49ab3 0x7fc10285229b3f) (w 0x35ce2668d728a47 0x2ef418283490849 0x25de31889769b53 0x2fa61948be90815)) (q (w 0x12d421083b3174d 0x2b362668acc9b6b 0x1334180862b0c39 0x16407f4dbb8b06) (w 0x370e2ad85f09b83 0x6626e4c3290815 0x6660dc81bd03f2 0x6ea432c63110c9))) (q (q (w 0x21326b3c1b91ace 0x21326e8c837125a 0x20dc425883f1ae6 0x374e0a18d009ae7) (w 0x29926eacd6d0abd 0xb1c6e14dd7916e 0x163c1818a5a9b87 0x2f842ab8c1c8b1f)) (q (w 0x746044c1d8c12 0x1a1e34381989813 0x184c1d985d706e1 0xa643094dd98c2a) (w 0xb0c4614ddb8bb2 0x119c3864ddd9716 0x125c3ed4ddf88ee 0xaec2a84de19136)))) (q (q (q (w 0x378e101808e8aa3 0x9b613682a10f01 0x1761a1805d06c9 0x2d32150c18d0a4d) (w 0xeac1b0478181ce 0x44e089830c969b 0x1e0a0ebc0c303ad 0x30c4e547838186)) (q (w 0xb4e06182d29397 0xbe2167c0c3059d 0x30c4d442f98186 0x2c7e0618b1e9353) (w 0x2bfa586c0c31619 0x30c0064aff8186 0x4e0618012801b 0x302a00bc0c3002d))) (q (q (w 0x30c61e4c0b8186 0x46e061811a987b 0x26f24bec0c312f9 0x30c38449bd8186) (w 0x293e0618a4e8e13 0x31ea088c0c30221 0x30c69a4c7b8186 0x34c60618d309a6b)) (q (w 0x1912692c0c31a49 0x30c4e846458186 0x30e0618d8e93a3 0x1dfa136c23b04d9) (w 0x3cc143477f801a 0x379617586a29b1f 0x2cea6f3c92f13fd 0x5c3a14b3b8646)))))) (q (q (q (q (q (w 0x5c39a4de9801a 0x5c00987509bd7 0xec45a64ded801a 0x2d3648c873e8763) (w 0x5c3bfc0130efd 0x5640aa825e9bdf 0x113c5e884b89be3 0x5c38844b98b52)) (q (w 0x304c58f4df3801a 0x37de1818c949beb 0xc0c0eb4df99352 0x90c4a7861e9bf7) (w 0x2f34695494f8b76 0x37f62d682529a57 0x37ae00680131bd5 0x37fe15a82bf0d45))) (q (q (w 0x17ca700c2c90f99 0x162c4d44dfd9bfa 0x3a41a184249c07 0x381627f850e81d3) (w 0x35ca703c14309f1 0x37e448f4d738bd2 0x50c5184df98c46 0x382e04a80ae9c13)) (q (w 0x1fc706c10703ad 0x383e16981250246 0x384617e82f703ad 0x3400b80130031) (w 0xc3e5e7830e9c27 0x11425e7c4cd1ba5 0x5a412944518ba6 0x4c6f94dd3857e)))) (q (q (q (w 0x37a60098de89be7 0xe245de83a906e1 0x12bc06a84e916a6 0x385e0ce8d8e9c2b) (w 0x1de2192c3251b21 0xc126c8c0ed01e6 0x2ef270cc0cb01aa 0x386e233837101aa)) (q (w 0x239449784ff17d1 0x7860f082529c3b 0x18c470fc3df09f1 0x384450381d69c43) (w 0x38965cc830a9c47 0x389e1a08ac50841 0x5543f788d51025 0xb3c7088b369c53))) (q (q (w 0x2cde120825d145a 0x38ae07980ed10e5 0x38b639f89271609 0x1f62717c0d10fc5) (w 0x15044244e3181a2 0x2cde7148b371c67 0x28f407680d10031 0x38440b88e171c5e)) (q (w 0x28c41208a2d04be 0x186a59bcb371c52 0x38542104e178c4e 0xfbc4e6893311be) (w 0x38d6042811e9c2b 0x38de147828b1091 0x117c6a14b37966e 0x168445c84f50e7e))))) (q (q (q (q (w 0x350e19183ef0a6e 0x2c2271cc0670f85 0x38ee16484790a8a 0x237a71ec23b1ae1) (w 0x1e2a663c4af198e 0x35ac1ef8e3f890a 0x350c720c4fb09ee 0x110c0728231094e)) (q (w 0x217c0a18419080e 0x228c0728cc69a87 0x331e59b885f1a86 0xfbc6638e3b0fc5) (w 0x110c3158e40998f 0x10642038143099a 0x2cd271dc8cd1a87 0x38ea59ac1d713c6))) (q (q (w 0xd2c2754e3b998e 0x1cac3a480e5191e 0xfbc1918b410cda 0xd2e451846d10be) (w 0xd2a63ccc79191d 0x277a1a5cb371c76 0x327c45c83410972 0x1e6c2f9862b0b9e)) (q (w 0x1c942ac872b0ec6 0xc8c4ff8a9d1682 0x233426684df07de 0x331c3f182c908f2) (w 0xc3c45c44b98696 0x12a4334853705d6 0x1e6c6c28757057a 0x1b8437f87490ec6)))) (q (q (q (w 0x2d04392855b0ab2 0xfbc19189ff153a 0x19a215ec2c908f2 0xaf4451430f8322) (w 0x217c1a587e30972 0xfa427e42bd966e 0x301a25cc6310697 0x1e2a5a0c5dd0996)) (q (w 0x2d046804c078996 0x232c16c89770c62 0x132c7104b418286 0x38bc24b8b40998f) (w 0x232c20c84071146 0x38ee269878a9683 0x39062578c9311bd 0x117c237895b0fc5))) (q (q (w 0x2cd42538df688df 0x11bc717892105b2 0x204c1f786231886 0x3904466846f8bb6) (w 0x232c42f8b4101ca 0xfbc5a689fe9683 0x2cdc15e8b40969b 0xaf429e88ae857b)) (q (w 0x2d063188c4c857b 0x4f2626c57103ad 0x15142f94e438412 0x39162538e268a8b) (w 0x2aa259ac2cf1669 0xd041b086fd11d6 0x280c14f4aa987de 0x2b7c4b18adc9c8f))))))) (q (q (q (q (q (q (w 0xaf62a082bc92c7 0xdc2493c9271aad 0xb643ee4add9c32 0x2b624b1c0d112c6) (w 0x3443ed8cb305b2 0x2b7e1558afa95b3 0x3fa724c2ef11b9 0x39472040398072)) (q (w 0x39362ad8d709c97 0x210c3fa8ac50e7d 0x121424a8016958b 0xaf615e8e329c9f) (w 0x2aa2563cac70815 0x110c1918b4d199e 0x50c0728419080e 0x39443384a71c5e))) (q (q (w 0xa4459b885f05da 0x14dc45c4867857a 0x22bc15e829110ce 0x219e15e82911146) (w 0x38bc4668d431145 0x219e15e88670522 0xfbc4ff891901d1 0x2b1a074c29f1406)) (q (w 0x3a248cc6c317aa 0x11b449080d50196 0x17ba074c0e507de 0x2b1c39285a90f36) (w 0x2aa62ac83290816 0x2aa459b80e910bd 0xa44457886708da 0x232a074c3ef057a)))) (q (q (q (w 0x390446680e908de 0xa4442f80e510ce 0x3fa074cb37057a 0x164430f42bd946e) (w 0x3a629e80e888df 0x3fa2c8c14309f5 0x84469a486796c6 0x2ae251bccb91ad2)) (q (w 0x125c66f4aa98bb6 0x3a60748e32966f 0x38fa4c8c991163d 0x13243c54b63892a) (w 0x136c71d4bd5897e 0x1214727877e999f 0x1d9c6cd826e8eff 0x1cfc399872f0d96))) (q (q (w 0x366e2538df49a87 0x35a417285771a85 0x124c6f74d439972 0x255c4ef4e338906) (w 0x255e25a833d05c6 0x3a24efc2ef1c49 0xd1c6394e2581ae 0x1c843d24e3b896a)) (q (w 0x320e6418afa8e43 0xc5a493c92711a1 0x107c2924abb9576 0x11dc2338668883f) (w 0x22b6456855e9c7f 0x1e2a503c2fb140d 0xbf41444e4f87be 0x394e1f184fc9ca3))))) (q (q (q (q (w 0x48266fc4cd19bd 0x11042e64e558212 0xd241a38d809caf 0x396e00f83649cb3) (w 0x233272ec097016d 0xbac6bc4e5f8c46 0xd5c2974e6185ce 0x37961738de486af)) (q (w 0x2332731c571127d 0x399625384af173e 0x1732733c3db06cd 0x136c6f44e69851e) (w 0xb4c3024e6b89a6 0x39be0a080ae9cdb 0x2ea734c4411cd1 0x1a4c0de4e7192da))) (q (q (w 0x2bae1ed8aea8d27 0x39ce29a853b1151 0x39c273ac53b10ad 0x14343af87550d32) (w 0x9b2738c4ff02ca 0xf1c596426d91de 0x2f0a73bc5db0c32 0x1cbc47287030ece)) (q (w 0x283c4dc84ff0e56 0xfbc40e883f1082 0x283c64c4bc38682 0x3947164c999082) (w 0x39e64218837031a 0xdc273dc20f050d 0x398c58f4e7d8966 0x2cb659683031352)))) (q (q (q (w 0x1e2a731c09903ad 0x1d9c05d4e7f88a6 0x3a060b286c70d2a 0x23944ff845f1839) (w 0x220a741c323125e 0x15ac0eb48838442 0x3a1e17d81d69d0b 0x1e2a556c2271559)) (q (w 0x48c09281090112 0x36567408d949d13 0x375c6ec4e8b85da 0x3f432186991226) (w 0x1d1c06580e3177a 0x23ec19583290ea6 0x117c56384e51242 0xfbc30186050aae))) (q (q (w 0xa7411f4329895e 0x1c2c48980051bb2 0x3540718bbd1c3a 0x23ec3a487470196) (w 0x13fc1f784e51242 0x162c6984005895e 0x290211fc2d305b6 0xbb44c5830d1286)) (q (w 0x162473f861a853b 0x15ac2b48d3105f2 0x176c409893f0c0a 0x333c5cf432b8c46) (w 0x15ac2ca8d309483 0x170c22c8404958f 0x2b1c6b4801502b2 0x10162ed862d0b2a)))))) (q (q (q (q (q (w 0x184c30782e91581 0x117c202891488b3 0x210c5e18c99109a 0x101c29a831b01ae) (w 0x101626f85e90832 0x194248ac2fb1bf5 0x14d442146518682 0x21041f78e789787)) (q (w 0x101620280d70a6a 0x38c25a8e190fed 0x326427f8e27157a 0x14d442187f5158a) (w 0xfbc132806b1ae6 0x39e2562c841141e 0x35c4208ac50a6a 0x4f2202c3ef080a))) (q (q (w 0x14ec2024ac59c22 0x35c42444059436 0x1d842924405880a 0x155c43482529933) (w 0x50c27e48698566 0x1e0e70887829ae7 0x1e7e5f2879f1765 0x19a26ebc6431bfd)) (q (w 0x177c6264dd983ee 0x37ee2698df2989b 0x39dc713c4d31bd9 0x181462686089cf3) (w 0x173c4a94c4d85a6 0x39fe0d18e5092a7 0x94a626c4971899 0x84c1ab4e8d82be)))) (q (q (q (w 0x2da2109c09d0132 0x18946134b698062 0x2b360a28acc8c4b 0x2f8a605c4d91815) (w 0x10ec6cc4be383be 0x8fe311823e984f 0x272a2cdc59b158d 0x8341094ac79be2)) (q (w 0x2ee0b280ba8427 0x1b6a508cbe51421 0x105428b8bff000e 0x9742dd86070b82) (w 0x145e16c8263093a 0x253a470c8e111fd 0xc0463648ff82b2 0x904146862115ea))) (q (q (w 0x2bd67358df4929f 0x2cb25ffc2fb1879 0xa3472b4b2d899a 0x37d61468c569b33) (w 0x181430485df1d09 0x1a5405d4e5785a6 0x16ec14440bb92da 0x301e2608c069cd7)) (q (w 0x22e2742cdf71cad 0xfbc4688e8f8a62 0x38445768e229d23 0x3a4e155852495db) (w 0x204c1958e031a61 0x37e2195cc430c46 0x2ffc3f44d31899a 0x2ffe31185db0b1e))))) (q (q (q (q (w 0x19aa1d0c3a1127d 0x392c6f449819302 0x173c1944de98e1e 0x216440384ff000a) (w 0x218c42d881f10ae 0x1606a80e5177a 0x1d7422f84091839 0x215c2578e151242)) (q (w 0xca61f7886310b6 0x3443e88e4b0fcd 0x396425984228813 0x1b0c3648e1d139a) (w 0x9d60c6827504e6 0x39463c85b113d5 0xaf603282bc983b 0x22f463cc18d1c59))) (q (q (w 0xca472088351166 0x37a41d38535000a 0x18b40e4853b16de 0x93420482d907de) (w 0x106420384411bea 0x226c63c889c800b 0x3941f7853b0a6a 0x37d4002882710aa)) (q (w 0x101c20c84050882 0xca622f86be800b 0x86410e8ddb0dad 0x311a204c311061a) (w 0x117c33a81251412 0x1afe21189210e66 0x38c50188b70d3d 0x22bc59186bf01fa)))) (q (q (q (w 0x201a36bc831117e 0x13a42728bbd07a2 0x23ac33a874701fe 0x1b5c0358e910e66) (w 0x2e6c20482e905de 0x1b9c34b87a905b2 0x3440658e151092 0x17a471780d501ae)) (q (w 0x12bc41888bf07de 0x1600288a3119a 0x39d45b98d9d10b1 0x10642208ca50a6a) (w 0x102631085db080e 0x16242c58383163d 0xe0a36bc6211342 0x32bc36b8b3509b6))) (q (q (w 0x7243108b6f1886 0x2dce25386d69413 0x1f725cdc0d10f95 0x34407287db18f2) (w 0xfbc20485351412 0x102600284050a76 0x98a168c2d1165d 0x26a40eb893f03da)) (q (w 0x28243e641ed9be2 0x1024002840501a2 0x39dc18181ec8813 0x2dbc14a878b05a2) (w 0xb64311832b12c2 0x102400284051c5e 0x136c181846e83db 0x228c5048e308813)))))))) (q (q (q (q (q (q (q (w 0x16002840503da 0x7b6454832312c5 0x60c0f68e2d15b1 0x75c708839f0502) (w 0x272c1688a2d01b6 0xfbc14682411c52 0x101412680050c5e 0xb645878be083db)) (q (w 0x11be31782d1892e 0x101423781ed147d 0x155c48c41ed800a 0x18143018e8308be) (w 0x3443e649198646 0x1f6c13a87dc927f 0x34406580e50fbe 0x24fc29a83ef01aa))) (q (q (w 0x11bc0f68a5505da 0x9ca0f6c405000a 0x14ec0f642758d8a 0xb944d4891883db) (w 0x176c3178ab91962 0xfbc06880e50fb6 0x28fc2ed8cb31736 0x176c6598b9b0222)) (q (w 0x32cc5cd8b2c88df 0x7b4317846f0bb6 0xb420f6c005080a 0x101400282d18c62) (w 0xaba202c1ed1c5e 0x301c27c42af9c86 0x38ac09e446f8286 0x50c7088c07013a)))) (q (q (q (w 0x15bc12e878b052a 0x2f8430485bb02f2 0x73416c895b16de 0x35c24b8c4d1092) (w 0x7b440980051c5e 0x160028631080a 0x23bc475863f0071 0x25a201cc6df0dc6)) (q (w 0x7b6176857b16ea 0x1f72202c5410009 0x3894002456f81a2 0x1cda002c405117e) (w 0x1fcc5ff440581e6 0x26a45b081d68e6f 0x256e2db86049233 0x2f8a4b1ce110511))) (q (q (w 0x2fcc4ca4a09856a 0xe245f288e30c1e 0x26562d587530f56 0xc3252ac3ff1509) (w 0x12646f94a8594ca 0xffc4ae4ad9890e 0x176c3ca8910961f 0x1f2c24e871a8f2b)) (q (w 0x1f2e00a800b0022 0x1e0c169856b0c0d 0x5640ab82849223 0x2cb61cf82d282af) (w 0x4920abc1570f05 0x25c09e478380f6 0x348a5b0c4cb165f 0x26525bac4830926))))) (q (q (q (q (w 0x2f8e257842307ea 0x2ffe24384990f15 0x2f8a104c20903ad 0x2f8e335867511d6) (w 0x311e24384991c25 0x313624784970fa9 0x31e669184c11a01 0x32c615b82c50d45)) (q (w 0xcda4acc32712b1 0x86c1884395872a 0x14bc2df82809967 0x238c19d857705ca) (w 0x244c2118427127a 0x1b2c617452f91d6 0x854706813a985f 0x39b2680c3bd0776))) (q (q (w 0x51464d4de9893a 0x1e360b2878c9937 0xc52128c2510379 0xcbc1c18013002e) (w 0xc6420a4df58666 0x4c0068709002e 0x3cc1ab4e038706 0xe7c0ab8cc70b7e)) (q (w 0x161c0d181cd0286 0x106442f88131cae 0x33c14b87e3091e 0x2cb20abc5371146) (w 0x31e42b489611b12 0x50c29b8297198e 0x21ec3fc87d5189a 0x1420c815710a2)))) (q (q (q (w 0x11142084157819e 0x127472b839f0b82 0xa5c42f88130fc6 0x137c06784190a6e) (w 0x55e002888502ae 0x24f440783b3183d 0xd0c4734357884e 0x5940cc480f80b6)) (q (w 0x55c31888a2965b 0x25c41778d7a82af 0xf440a583f51ade 0x38ac01886be8297) (w 0xe7c48882d301b6 0x16e42e083ed1026 0x106422284170822 0x1f8c418849d09be))) (q (q (w 0x14dc42f84af019e 0x52e257814a8d7f 0x14dc14b86bf1109 0x1a1a0abc00502ae) (w 0x38c6e046878c76 0x2446071880e8d7f 0x238a0abc1571091 0xd5c49e8423040a)) (q (w 0x17741fe8a2086af 0x39469c493d893a 0x31e6727846e983f 0xacc30289610bba) (w 0x14c4457816504a6 0x228c31885371062 0x1adc4e687ab183e 0x338c36186c90d96)))))) (q (q (q (q (q (w 0x33c44287e3093a 0x21240728005046a 0x1b040de415782ae 0x1a5437382509adf) (w 0x35ee07f86710ce6 0x13a20abc53502ad 0x27c44998a430296 0x25ea6e0c4af17ca)) (q (w 0xbb46718c930d8a 0x244c1ab46c5895e 0x30fa1abca4d11d6 0x25ee189830d05d2) (w 0x163e2ed858f1bd1 0x163a6f4c23f12c1 0x204c46687e30c46 0x1444280cf02ae))) (q (q (w 0x1ba434c82508b1f 0x163e29a858e84a3 0x37ba706c4db1ad1 0x134c26d8e138932) (w 0x1fa464f8c131a6a 0x20ec2ed87ef0c46 0x163c0ab884d000a 0x163e2438e1282af)) (q (w 0x12cc211c3f50845 0x383e0a08e0e9827 0xe242748b5117b9 0x1854569842097bb) (w 0x21b43c448e391c6 0x1e2654d878890db 0x1b5254dc6a5186d 0xff420749399272)))) (q (q (q (w 0x16bc5714ad3890e 0xbec6554ae387da 0x37e46fb8bff03ae 0x204c3ac8c43199e) (w 0x30de1fe85c285f7 0x37e60ac815b0706 0x75c18c82a70b85 0xe0c00b800d0026)) (q (w 0x1fa465584d30636 0xa9e65785db1972 0x37e41bd84db0dad 0x1e5430282a71a6a) (w 0x32bc3ac85db1a26 0x1b5e2c48d68854f 0x311a6b4c5891c19 0xa9c6b4849d019e))) (q (q (w 0x176c1818d349bf3 0x1b542d989b89c1b 0x1d7c3aa865311d6 0x60c06d8d3e9c27) (w 0x1b52714c2810506 0x2b2611a8e711592 0x8cc6c488690c09 0x29b2434c2891cd6)) (q (w 0x21a2716cb050ec2 0x1f9c24e8e5705fa 0x59447380cf01b6 0x60c1a0881b09fe) (w 0x358a720c06b1c5a 0x358e431823501ca 0x27b642b89ed1165 0x364c6e982e7037d))))) (q (q (q (q (w 0x1ccc03086cb0ca6 0x39411a842711ce 0x28bc1b341bf8682 0x9c42d78e92945f) (w 0x16cc6a149eb93d6 0x63432789eb094e 0x30dc6f9464f8682 0x15d413783a70466)) (q (w 0x1b2c52d877b05ca 0x1ccc2bb8201102a 0x203c2138c731a7e 0xc6c1a080e50bb6) (w 0x203e41484ff0a36 0x203a61bc7eb1b35 0x193c3e68c370a76 0x238462187590bb6))) (q (q (w 0x14d4415464f81ca 0x32e43f48e78901f 0x14d41fe8b788fd3 0x34cc1378b730466) (w 0x19ac47787e905ca 0x176c407806b01fe 0x1fa60728c430eb2 0x1fa2407c5351011)) (q (w 0x2bd2327c53b0c9e 0x176c28d894f0fe6 0x1cdc42c494f9886 0x193c4a7880f0222) (w 0x16cc4f5464f8eb2 0xc743c34737983a 0x1e1e2dc8557082a 0x16e42d88d491881)))) (q (q (q (w 0x2394247886d0daa 0x1e1c302480f82ca 0x123c40782b318fe 0xf1c2d3478791ca) (w 0x203e25f8c9e878f 0x2c123c3c6b70f0d 0x136c6fb494f831a 0x8ec0d787d293d7)) (q (w 0x12d425983090b62 0x23bc69986e704de 0x19b4335867311ca 0x39403580ff148a) (w 0xc9c2874af585da 0x2b545824b7382ce 0xd04475896d084e 0x30761fa88d096f3))) (q (q (w 0x1fec48685691c05 0x1cde0728736986f 0xd0439b4d3f831a 0xfd46c04d43831a) (w 0x9742fe85c29a93 0x2c462dc8b108bfb 0xf2403380b30f5d 0x13cc55e802d0062)) (q (w 0x155c2cf831d0db6 0x30dc4868c4907be 0x366e27f8341091e 0x8e411087bf1655) (w 0x22dc0de81b9046e 0x2cc329806b04a6 0xc415983c90ebe 0x13cc643801b005a))))))) (q (q (q (q (q (q (w 0x155c2cf86db0c0a 0x243462485b907be 0x10fc2478cbd186e 0x366c3c3869102ca) (w 0x12e43de4239887e 0x1f740de82210286 0x5943c380cf0d22 0x123c11c882b00d6)) (q (w 0x13ca11cc43f0a6a 0xfb41ef831d1c8a 0x123c65e8c371892 0xf7c67244b9887e) (w 0x30de2478c37197b 0x24621c1c3830631 0x12fc51b4ce59abe 0x2dd462085691a46))) (q (q (w 0x28de3fc85db0c4a 0x27ae65589eb1d0d 0x355a5bac4db1c4d 0xf5414f4d9b8aee) (w 0x89c0144e2789ca 0x7dc6584e43839a 0x1b446af89191b06 0xe241e8845f08ca)) (q (w 0x360a48cc4e909ca 0x11cc2754e459962 0x8641884e4b87aa 0x3914736c2eb1c9f) (w 0x34660348d189c8b 0x14441b48ba50379 0x174321816700c6 0x1f421b4c6d10642)))) (q (q (q (w 0x136c288c7e7173e 0x2e7e24e8c470fce 0x20525d2c4ff0df5 0x20546584c478d7e) (w 0x393e1778e4e9ce3 0xa605a81ef0051 0x75a73ac3411419 0x16e45f84e79844e)) (q (w 0x1e36472886d0f1a 0x4565c781150249 0x13a2436cd7708fd 0x2f1e48988eb178e) (w 0x13a25f8c0951c85 0xb6443b4d7787a2 0x1cb44dc4877893a 0x390e5f983a90f4a))) (q (q (w 0x3a0e162821d0625 0x1bb2743c07b066d 0x6242ba46ed8c6e 0x16bc69584269d23) (w 0x3a42749c8d10682 0xc1429085250efa 0x1c3220dc3f70836 0x16ac1fa86890f82)) (q (w 0x25b447588d11d26 0x3562290c91317ca 0xdc5014d5981ce 0x15246ab88b49d23) (w 0x1b341008a3a9d27 0x28ee7498d57160a 0xd9c1b080210659 0x34c06483048043))))) (q (q (q (q (w 0x3a163118e849d27 0x101274ac0d30c85 0x121c6f7440581da 0x3a6640a8c3e9d2f) (w 0x1f7243bc14110ed 0x51427c4e9b8286 0x373e2bb8dce9d3b 0xa22511c3fd1445)) (q (w 0x2d6c39f4e9f81e6 0x2e760308b9c96b7 0x29da6b0c3f71ac1 0x37b253bc3411982) (w 0x69474f4ea18982 0x67c1458db0834b 0x194c2ed8ac88517 0x253c328876b119a))) (q (q (w 0x22bc41888b91092 0x194472f4ac99146 0x36c645188311172 0x2072520c7591481) (w 0x209a72fc8431a86 0x2b22751c89d1a86 0x7b40df4ac99bf2 0x20b44148a81106a)) (q (w 0x6fe11a84191056 0x6343288d6313d9 0x394362465184ca 0x6fc32888bd0d8b) (w 0x194656481bf9d46 0x19446d88621037d 0x25b453b41bf9cbe 0x1843a3865191d6)))) (q (q (q (w 0xd044cf84e900b6 0x37e4520885e93db 0x19043534ac9837e 0xba41778d638446) (w 0x1434186831302d2 0x180430285570566 0x21b43968c1c82d3 0xc3430982c10f4a)) (q (w 0x10442e58e2905ca 0x5a42dc85bb0b9e 0x1d1c3aa84e508be 0xf541ed85210dbe) (w 0x20d427f89ed07a2 0x20b4414881f1502 0x10642f488311056 0x1a6445b4169800a))) (q (q (w 0x384c4dc83910e66 0x1dbc3868dff07ea 0x280c32183d107aa 0x34c0c78189133e) (w 0x218c71684af0192 0x1ac1a0885710b6 0xc445048c868a43 0x36e436f8755061a)) (q (w 0xf54716818902ca 0x1dbe0358341133e 0x21a422f8d4911f5 0x39043cf876f05ca) (w 0x239c1e883d501b6 0x59427f8341133e 0x60c2f480d30192 0x1e7e0358e2d031e)))))) (q (q (q (q (q (w 0x21a41ea80db145d 0x395c50182fd0e1a 0x144440d88c7173e 0x129c25784ad0952) (w 0x34c0c1818f0f3e 0x5940678e2d0192 0x1446035834109fe 0x4640d08e6b0c09)) (q (w 0x2a6458d813500e2 0xbf404a8227155a 0x1e7e24e81411cae 0x36c3dd80cf0fb6) (w 0x267c47383cf07b6 0x144440288b3095e 0x17a41a0806b0a42 0x1a4435b878c8a23))) (q (q (w 0x190c3458dff165a 0x127472b80e303ee 0x32406987dd06ae 0x22f4257806b019e) (w 0x144445a88091152 0x2b8c39f416982d2 0x19b433588e511d6 0xbf443480db01fe)) (q (w 0x59427f88011cae 0x1f6424e8e2d0306 0x209c42a806b019e 0x2b240b4889d1136) (w 0x25cc4ae4169837e 0x239c3f1818301b6 0x1ac25780cf1c5a 0x111442f88cd052e)))) (q (q (q (w 0x18b431188af1062 0x5a40df83410832 0x144431688b88a23 0x18b4451451182d2) (w 0xe420b4c1690a22 0x3fc10e866d11ca 0x35a474b43919af6 0xa9e3168759054e)) (q (w 0xdc41fa846513a9 0x1f3c288c0cd177a 0xf6c06d87b10f3e 0x239c1e783d107aa) (w 0xa9c42684af133e 0x1fbc42288490c5a 0x1fd441b881d00d6 0x5a60df8169107e))) (q (q (w 0x1e1c11080691975 0x18c445787c302ca 0x20c411c8828837f 0x18c425c42a78c62) (w 0x15dc56b44b980d6 0x6f46ab8e57042e 0x1a443b187e30306 0x1e1c0678e2d037e)) (q (w 0x204c457885f02ca 0xa9c0358d430972 0x6fe0b4848f0c62 0x22e4454862f0471) (w 0x20720dfc169037e 0x6fc42488430972 0xb944c4416982d2 0x52a0dfce2916f2))))) (q (q (q (q (w 0x52e475891316e6 0xf441ea851111cd 0x34fc42f8e65133e 0x22fc41887e300d6) (w 0x5a447083411146 0xa9e32788348473 0x2b6a25cc0e51b45 0x6fc159874710d6)) (q (w 0x207c146824116f2 0x20a415384af0972 0x2c120dfc341104e 0x36c0c180ff1726) (w 0x33947088af70502 0x17f2153c2411abe 0x329412082a7081a 0x218c40d82a7851a))) (q (q (w 0xd0469f806b0c9e 0x216c28887d0881b 0xf541e888e71a7e 0x1ac1a084af133e) (w 0x14861468ac68973 0x12bc47380db0972 0x23841a0831b081a 0x2152206c06b02d2)) (q (w 0xc6c2068801054e 0x6fc1a08d3f00d6 0x272a153c1690472 0x12bc473840d81b6) (w 0x215c14681111166 0x34fc153889b100a 0x5a411c81bf00d6 0x14443f141bf8682)))) (q (q (q (w 0xf541ed87c310ee 0x1ac473899f07a2 0x22fc41888cd095e 0x5a431686231146) (w 0x34e20dfc1bf0682 0x22f43358c931226 0x22e407287e901fe 0x272c06d83568473)) (q (w 0xf445ef42a7819a 0x22f425782a68973 0x8e442c828d0222 0x23843ee889d1012) (w 0x5a441588b900d6 0x6fc45c862d037e 0x2aac6498c528223 0x19a20b4c4af01ca))) (q (q (w 0x10fc61b41bf85d2 0x44431881110a86 0x1a434984e88223 0xa9e0ab81108473) (w 0x244c18689531281 0xbb43a987470dd2 0x2f7c1af88b68a87 0x23ac48989ab1372)) (q (w 0x1b8c374899507a2 0x2d4427483890dbe 0x33940fb85431232 0x25c41b4435f895e) (w 0x244c4cc80e71c8a 0x2e1c374869911ca 0x1d4c3a487470e96 0x117c5ff84e5074e))))))))) (q (q (q (q (q (q (q (q (w 0x22fc2f482ed06be 0x12bc47087e31026 0x161c5ff8ce481cf 0x3fa1afc8130b0a) (w 0x29944ee436997c6 0x393c40a88b71962 0x13943a986e90d32 0x38c73f8ce508be)) (q (w 0x904035836901b6 0x233425780e710be 0x204c45f851b05f6 0x23843f18831115e) (w 0x39e4518111054e 0x8e611083db0471 0xa9e50885d717bd 0x30fc5328237126d))) (q (q (w 0x9340ab4237843a 0x8e22c3c1110a87 0x4540a087c31796 0x12bc418849d05b2) (w 0x244c72782a68bfb 0xc8419e82a78dd2 0x266c4cf87530e8e 0x1d1a327c4af09d2)) (q (w 0xc32153c753054e 0x12e2345ce4f1962 0x392c2748b510432 0x26ac49981bd116e) (w 0x1b7c37186e71226 0x1b44532868a8973 0xf441ea82a716a2 0xa9e74184af0c9e)))) (q (q (q (w 0x23ac48981671b81 0x12bc36f86e70972 0xda406f82a700d6 0x146c2fe87e300d6) (w 0x20c445788bf0222 0x188c2c38849119a 0x44429a88a301ce 0x20d4176881e81cf)) (q (w 0xda629a8110854f 0x129c1898c9b160d 0x6c33983570dce 0x39fc06d8e2b01fe) (w 0xd5e035851b0482 0x22bc1ab8af510bd 0x204c67281f71062 0x55c17d88cd091e))) (q (q (w 0x38442cf821485f7 0x256c14a82130346 0xbec1598c7f15b6 0x33946af835f0832) (w 0xda4409811102ae 0x39c31880e7091e 0x1b7457880028223 0x54c14580f1105a)) (q (w 0x203451682f915fe 0xa3440c889f0482 0x5c5af42139122 0x133c219800d0026) (w 0xfec21d84110736 0x33c44087c90fe2 0x32fc384428b81ae 0x10441cd83330912))))) (q (q (q (q (w 0x1f7c1fd843b0826 0x1b7406b80cf1102 0x211414580f101f2 0x231c42d88910426) (w 0x29aa109c8b5117e 0x5945d9875b0f32 0x2bf214ac54d0a8e 0x189c59442fb81ee)) (q (w 0xd7e06b888086af 0x9aa1abc8c706ae 0x2112135cb0d0b36 0x216c45f83570c7a) (w 0xa2a1abc8c71122 0x211418d8d5d04f2 0xa544614279851a 0xfec29d88ab04f2))) (q (q (w 0x20b442280d71102 0x146c45f828f051a 0x84c42d8891118e 0x10e4217421386ae) (w 0x2bcc2d3427987f6 0xa561ac84368517 0x22fc406828d1395 0x2fba1abc89101ee)) (q (w 0xfec22344b9893a 0x2e822c3c435086e 0x21141af83fb0876 0xd7c422459b917e) (w 0xd7e25380f70f92 0x152c2a48aaf17c9 0x166c19d835f1292 0x25bc5d9435f917e)))) (q (q (q (w 0x166e2a48165122e 0x2244109835706bd 0x61454a421390b6 0x17f631988a486af) (w 0x284c1d585af0841 0xd5c59882708c9f 0x1a2e11a80c901a6 0xbce17981911905)) (q (w 0x1774241859d0c01 0xa22241c48309e6 0x1441e459d80a2 0x7e40de46939076) (w 0x1c260b2806b14da 0x170c294c5290635 0xc8c5ed4787885e 0x1e661e185a68f1b))) (q (q (w 0x1e7e62280051a45 0x1fa61dc801306b1 0x235a3f8c4bd0905 0x1224511480580d6) (w 0x7600e80fe9013 0x20360c983490e6d 0x21ae10e82c71125 0x21de16382b91ae1)) (q (w 0x1d1c07f80a309d1 0x224e0728d330cd6 0x9cc00e8e9101fd 0x1d4c3658675169e) (w 0x224c256837107b2 0xae410d869f0d4a 0x322c1868311058e 0xdc6c0489381ca)))))) (q (q (q (q (q (w 0x12b400e80ff07b2 0x18fc4998b4f04e6 0x1b8c37388ef1a66 0x39464588930dbe) (w 0x32345e2869e87b3 0x235e1658e8c9127 0xdc2085c10b05c1 0x2f146e242e188c6)) (q (w 0x35e247dc8f30c96 0x17042174037806e 0x5360a2814c9233 0x254e429800510a1) (w 0x23ac4898dc11111 0x348c35a86bd1956 0x8cc24f848b0daa 0xe4406d828910d2))) (q (q (w 0xc1432187731bfe 0x6243ea80c901a6 0x33c6ba8183031e 0x22040b2806b1c5a) (w 0x21fc43e84ff0bd2 0x1504411853b0723 0xf6c4cf46bd90f6 0x1b545b98dbe90d3)) (q (w 0x1a3c35a8755116e 0x34c20d495b89fe 0xe04213873f076a 0x63c4ad88eb12da) (w 0x1504411806b1c5a 0x13fc30588810586 0x18a451b88870682 0x113451d438190fa)))) (q (q (q (w 0x23ac4b686650e7e 0x19b433583ab11ca 0x146c47380ff145e 0x31b220dc34109fe) (w 0x150418084cd1bee 0xe0441d8241051a 0x38b21c0c51b0c52 0xa0c147882300d6)) (q (w 0x28f42dd81831076 0x36c1808ab91cd6 0xe06314887d0702 0x18a418084cd17d5) (w 0x208a1c0c38110fe 0x1862226c4191cd2 0x256c735896d1b36 0x221c20d82c301b6))) (q (q (w 0x38b40c183010d7a 0x329441d844d00d6 0x11045ae851b0c4e 0x21f4440860b0702) (w 0x384c0a543818832 0x267c1ea84ff12b6 0xd0403588e701be 0xe44443414b895e)) (q (w 0x28f441d814b0586 0x220403588e701b6 0xd0428d84af10fa 0x20ec71683811112) (w 0x239c06d887d147a 0x208c1a0806b095e 0x52e1c088890a82 0x945b28d210edd))))) (q (q (q (q (w 0x1b7c37e8e750a22 0x38c0a582e51b72 0x239c1e883d501be 0x1504411806b133e) (w 0xd0443e84af1102 0x52e5ae83811112 0xc142bc88a106e1 0x2dcc6608d570642)) (q (w 0x2394475896d1022 0xe4627f86910d1e 0x1b54226ccc11bad 0x1d546df865311d6) (w 0x2af464383270ebe 0x63c0b2834109fe 0x1af60358e2d0312 0x27344ad8b730899))) (q (q (w 0x1d8c3b4896d11ca 0x155c2d385771aae 0x8843da83e90d7a 0xe4445b81bd042e) (w 0x38b40c781890c66 0x13fc035888102ca 0x113606d8ac68723 0x183418646bd81fe)) (q (w 0x25b45bc86e71aae 0xacc35e866b0ce6 0x20ec120828d0b02 0x1ac29a887f0722) (w 0x21ec1c0888910fa 0x1504411414b8296 0x27c45ce414b8296 0x20721c0cd2b0ed2)))) (q (q (q (w 0xe4641d8a0f1182 0x1dbe26a84cf1bdd 0x1ce24adc3e519f1 0x247425b47398726) (w 0x105c22f85f6923b 0xd82284c31d0a12 0x2b924b7ca13067e 0x14624b9c5db0c46)) (q (w 0x56e0ad81550ac6 0x18e24cac5791239 0xf2e09e83c50796 0x1b4a31cc7050ed1) (w 0x162414a46d3894e 0xa5630d861d0b72 0x308a382c3b906b1 0x347c3f7499b85e2))) (q (q (w 0x5540ac80d71736 0x1ad405d86ba82ab 0x5662628a8a8177 0x1e3235acdf10fdd) (w 0x13da4dcc7970e62 0x284625e8a098902 0x2552509c0f71a1d 0x3dc57649558922)) (q (w 0x28de21e842e9447 0x330a54ac2c71bc9 0x35c38d4aab846a 0xc6418b8b6c955f) (w 0x32c06a86429593 0x2b8e21c840e95b7 0x47a572c4c5146d 0x18a466f4af580fe))))))) (q (q (q (q (q (q (w 0x2bfe21f8c3a95ef 0x2afa583c4cd18f5 0x7ce0f9851903d2 0x16bc20e80e513d9) (w 0x660678018883b 0x336255fc4910829 0x16ac2124b0d897a 0x20be41780fe965b)) (q (w 0xc425afc53b06d1 0x18ea5b6cc3f1bca 0x364c5b2463b8192 0x148c32447818f02) (w 0x349c209452389fe 0x23cc6fe46498736 0x23cc53a86d49727 0x1adc5c94a758d6e))) (q (q (w 0x1423688ce9727 0x16ec2fc825c9737 0x24bc472892a8bf3 0x323c5ce8a769257) (w 0x1d74475896d13e2 0x29de1a084ff0eaa 0x19ac254896d1475 0x3fc47383d107aa)) (q (w 0x2e7e1a0851b145e 0x1946030805b0ca1 0x23325d0c5411199 0x26ac2d24bb38a6a) (w 0x18cc2e64bcb8dc6 0x10344314be3887e 0x22cc0358d43173e 0x2264453881b0a76)))) (q (q (q (w 0x20d462e841307f6 0x10360f4825917c6 0x10325cfcb9f1165 0x23345d988bd0b8a) (w 0x10145788b9e881b 0x218c4e580db00d6 0x206c45e83411a7e 0x229c2068b291132)) (q (w 0x96412b8bb317c6 0x278212bc835119a 0x160443142598b9e 0x10ec44c83411a7e) (w 0x239a202cbf9106a 0x104a206c4ad067a 0xc1fd817718ba 0x22f22e2c8351132))) (q (q (w 0x272e29a881b9a86 0x17141468863106a 0x1716444884d080a 0x20d45cfc9cb1199) (w 0x2ecc50b88629767 0x95c2e288351a9e 0x2224466884d1742 0xfec4e588988b8b)) (q (w 0x2f8c14688630c92 0x10142e288a7106a 0x23344268ba104ae 0x14540c042579112) (w 0x124453e44058066 0x10fc1268405082e 0x1f241e0870e880b 0x36c244849b0866))))) (q (q (q (q (w 0xfec06780ff0fce 0x2e4a1e0c06b0cda 0x1f9c24e88cf0586 0x5741e085c5819e) (w 0xf06466883508be 0x17160ae845f0b89 0x38c5018e2709d5 0x1d2407f80d30192)) (q (w 0xf0444c85c50cda 0x20d4035845f118e 0xf064668405114e 0x6022e2c033082d) (w 0x9341e085c50a76 0x220c54843c1919a 0x126c058800c8e1f 0x1c3c3e38a610912))) (q (q (w 0x233c0f4802b0586 0x2c8c073817d0302 0x57406787e70a76 0x10ec44c8405049a) (w 0x23341e0883500d6 0x5f6161893681cf 0x7a625683d114f1 0x16c0c9898101fd)) (q (w 0xfec019836e8783 0x95c2a080e6880b 0x1fa2073c889119a 0x13dc27d8481091a) (w 0x16c01d80fe84af 0x1ac3608a6c8e1f 0x126c244800c8d83 0x220e1a68ab08fd3)))) (q (q (q (w 0x3912463c48d1ca5 0x7ec0e54937902a 0x272e0c18dca9303 0xaa609082a90249) (w 0x343250bc3870659 0x18cc2794ab1897a 0x13446fa4b2387be 0x2ece24484109743)) (q (w 0x373421e85b905f5 0x37542f742fb8c52 0x2fe629d884097d7 0x2ffe1b9837b0945) (w 0x37ba331c4af0cc5 0x307622983bb072e 0x334a402c80509d1 0x36744214c23865e))) (q (q (w 0x23bc5054c378a6a 0x282e19d868f086a 0xab465a80ef0495 0x126424385c31bde) (w 0xa4c29c84110636 0x212c3108b290bb6 0x92e29d83fb0876 0x9ec2e185290865)) (q (w 0x2ca42ed824b04ee 0xfec21d884b0c42 0x1264208424b8a76 0x32e473b84cf1bde) (w 0x188421d83fb0496 0x274441b424b9096 0x13fc63980db01ca 0xda40ab88430fea)))))) (q (q (q (q (q (w 0x129c2bb858f0f2a 0x1fbc65c8a5b1cee 0x92c41e884b0c42 0x1fbc70641579082) (w 0x92c6b4858e8497 0x55e0ab884b0c42 0x55a125c301106d 0x4a427d41578a76)) (q (w 0xab62a0829284ef 0x2f4c349452985f6 0x37ba2c7c84b02ae 0x127c245876f0dae) (w 0x1fbc2c78d351402 0x1a4c41d86210bb6 0x1d722c7c84b02ae 0x163c5aa46d79266))) (q (q (w 0x212c31081570d26 0x14ec2a0836882af 0x212c20c869306d3 0x1dbe1f38b1a8b1f) (w 0x10ec3caccb512f9 0x3dc41b49d187f6 0xcec292818d1403 0x25b4421884109fe)) (q (w 0x274406d8a670cd6 0x10ec29a853b0ff6 0x150440e8a311076 0x296e425858f107a) (w 0x129c2c78dbd1079 0x19d43a98a5b085e 0x1fec4e880db14ce 0x20ec21d83fb0a76)))) (q (q (q (w 0x163c41e884b1462 0x270a4e8c541103a 0xa4a4e1c6cb0eca 0x29745d14a5b81ee) (w 0x22dc5a5878d174a 0x24bc472896d0e9a 0x1bfc37e87030d32 0x2d2a5aac4ff0e0e)) (q (w 0xd1456e8b531262 0xe4450683d107aa 0x21142038a0f16aa 0x24c640e806b1082) (w 0x20ec5aac49d1701 0x15040ab884d1262 0x14ec29a884313a2 0x55e425858f107a))) (q (q (w 0x163e27f8cc90a49 0x2b3c7198e531bdd 0xf8c6f749318fe2 0x382449849d187be) (w 0x18bc2038693087a 0x24c60ab883f1096 0x20ec08881511079 0x55c41f81ad1262)) (q (w 0x20720abc5051096 0x2fe40ab89318a82 0x2e8e26384f682af 0x2b3c6b5877f09ed) (w 0x20ea3bfc4c70286 0x55c22f84791702 0x36943d84ba58f9e 0x2074558822113a2))))) (q (q (q (q (w 0x1ba414780f71542 0x2c24534879d106e 0x1dfc3e78839174a 0xa3e0ab8529109a) (w 0x16e4676852b15c9 0x1dfe1a283648a53 0x28325b5cb6b0e39 0x1e925d2c33b141e)) (q (w 0x270e30887ab1386 0xd625e9c107023d 0x10da5dccbb919fe 0x16c5014c3b81ee) (w 0x28c441d4c5380c2 0x31b647e88e898bb 0x3176240848518b9 0x20fa639c28f0b99))) (q (q (w 0x3941254c5d98ba 0x20fc62e89d08497 0xef41dc8c6c98bb 0x30742cb8616877b) (w 0x14ec1c8445588aa 0x13ac3a589990a82 0x317422f83cf0876 0x7f401b43919092)) (q (w 0x2d3c13980ff0c22 0x1b2c33a89130622 0x2e243a987470dd2 0xb1c15c84891076) (w 0xbb4534801b1072 0x3dc077883706fe 0xe4467f8d0d01b6 0x117c1e787ef108a)))) (q (q (q (w 0x115442685d1183a 0xde62e884902ae 0x20ec58484891071 0xe46257845f11be) (w 0x4e409f80ad07d5 0x2374172839101b6 0x1d1c47988eb1226 0x20f425784e70e92)) (q (w 0x307422f83cf006e 0xdec62e84df072e 0x55c22a884d08ae 0xfec21740379092) (w 0x20bc46040ad8876 0x1e021c8c06b0d7e 0x7467a805b05ca 0x307c072884d01fe))) (q (q (w 0x19d436584a3021e 0x1d1c48988eb0ea6 0x20f41e7845f09d6 0x30746f783b9015a) (w 0x137c01b84a1080e 0x55c2f4839718ba 0x19441b343eb9092 0x210442187f509fe)) (q (w 0x11560d6853f0a72 0xfac22a83911039 0x1d1c3a586751332 0x2b441e84eb0ea6) (w 0x128c1dc8407021e 0xf3c01b8def0942 0x17a41cb8c1d08be 0x21240ab8c5d09be)))))))) (q (q (q (q (q (q (q (w 0x20e45348a00806f 0xde2d0803687d7 0x11561bd84bd184d 0x115e26884d71bdd) (w 0x2ec2250c4d91099 0x31ba251c58909aa 0x239469d878d1c3a 0x14e6011816c89cf)) (q (w 0x288a29fc31f1495 0xf4427145a18282 0xdc27b44e38962 0x2694205403789f6) (w 0x3c4142482f81aa 0x2d9c3864a018492 0x288e257857911a2 0x10c419d84a7133d))) (q (q (w 0x156c1874a4b8866 0x2f6c3328bc50a4a 0x1d1c47288f312da 0x61a187c4ff0e92) (w 0xa3c5944b678442 0x1f242a08a5a851f 0x118c22c4a5b9652 0x1a543a988b709ca)) (q (w 0x19ac33886751226 0x25f25d8c5d111f2 0x36c65a841108a6 0x21040358bb114ce) (w 0x150429d8843103a 0x20fc0ab83fb0a6a 0xa3e52d84a7051e 0x296e1fd839b08ad)))) (q (q (q (w 0x1a042878a0d02d5 0xae434f88e51332 0x78c2bd87490e96 0x23dc49184e5135e) (w 0x351247bc4ff0ba2 0x2c441b87b1061e 0xc447b84ab01ee 0xe9c22d801b005a)) (q (w 0x55c2f488451bde 0x21041478633107e 0x104c18e839b0676 0xa3e1fd841108be) (w 0x210c147837b184d 0xa3e52d87c9015a 0x336c3e480ef062d 0xccc22b87ef015a))) (q (q (w 0xa3c1fd839b0826 0x37bc24483ea851f 0x55c05687c9069a 0xe6c208845708be) (w 0xa3e42483fb051e 0x2e9c1028ddb1b89 0x2882102c5d10c26 0x2cc438643eb8912)) (q (w 0x23de2448e548c27 0x2122510caf917b9 0x2d2147c28f0876 0x32c45c140b58122) (w 0x383a52dc6d1058e 0xccc5f74b839636 0x2e7417a885c9763 0x1d4c5ed850f141a))))) (q (q (q (q (w 0x19c433a88e50e06 0x1d6217ac4ff0cda 0x8444d047598c46 0x8462ed861b1a6a) (w 0x217622f8b811091 0x33aa60ec6230421 0x314c3864c1f81ea 0x187413d82ac98bb)) (q (w 0x1732156c52b0b8e 0x336c3e482ad0c4e 0x2134424843b015a 0x23cc50e42ad851e) (w 0x34c31d4a1d91ca 0x193e1d4864e8c77 0x8225e3c4af178d 0x28ea0f3c2a503ce))) (q (q (w 0x2fb451142098a36 0x2344213832707ea 0x1cb43b286650a1e 0x12bc3d187a511ca) (w 0xa96561834109fe 0xfd451183271cb5 0x355c21386650076 0xd041528b0511a2)) (q (w 0x1cb43d188e5095e 0x13fc3d287651332 0xcc403e83a4854b 0x5dc16b826080fb) (w 0x15ce0bb85729447 0x20924b3c9670c21 0x225251dc823000a 0x1142636c885000a)))) (q (q (q (w 0x37ca228c3f108ce 0x2a82637c481091a 0x1adc36a4c7b8442 0x7ec1c586689907) (w 0x2f14189830d0bee 0xddc26e41fb991a 0x1afc501437786e6 0xd1470c4c9b819a)) (q (w 0x139463884e89973 0x77c2f84c718712 0x1e2a65dc2c70616 0x1a6a65fc481091a) (w 0x5145b0469b898e 0x30a63118c2896c3 0xef2586c4011619 0xff41f543bd89aa))) (q (q (w 0x9ae310826a87d7 0x2a6a1e5c4db0795 0x15e471d4a9b8a92 0x2bb60a08aec9987) (w 0x24aa0f4c33d03d1 0x88415e492b8646 0xefe1df8d00857b 0x19421e0c0e10781)) (q (w 0x2e44449465180d6 0x8165f282049127 0x203a0fdcb9103f5 0x381a407c62b0bc2) (w 0x2c5a5c8c4850982 0xb1c5704cc985f2 0x334e1ef83cc95c3 0x17ca577c1cd15dd)))))) (q (q (q (q (q (w 0x21f266fc5d30896 0xd2a675c88d000a 0x32ec607434b8c66 0x1eac374846d0ba2) (w 0x3862607c7a311e6 0x316267ac0ff01c2 0x16c70c4c5987aa 0x3944904cf599ea)) (q (w 0x143267cc46d07de 0x350c44e41db83b6 0x10fc57b4cff9116 0x2ec4d94af78922) (w 0x340617689c28177 0x333268fc4c519b1 0xc4237cc2ed0df2 0x2b6c61f8d83152a))) (q (q (w 0x2a5633a86e90d7e 0x16b41338cbb06ad 0x2d0a11ec23d0476 0x3a8427b426787d2) (w 0x18bc21f8497164e 0x223c002887f1172 0x120c1ef8dec964f 0x18bc1cc8b2709de)) (q (w 0x1443f88b9087e 0x125c3178d73111e 0x1443f88b9087e 0x50c5d14399911e) (w 0x10f431784ef892e 0x2cdc2638398964f 0x38846f64b378c62 0x210a5a1c49707c6)))) (q (q (q (w 0x13e45a18b6f01ae 0xe6421c887f0c62 0x50c2638497166e 0x8f413943998732) (w 0xd9211ec2ed04de 0x28221b3c367142e 0xef413b4a098982 0x12042958deb0c3a)) (q (w 0x2b43e48cdb091a 0x1314314843d1702 0x10040938cf284ef 0x13cc1de8deb1a1a) (w 0x49e314843d098a 0x2b942dc81290c35 0x1314314843d086a 0x125406887e4942f))) (q (q (w 0x336c443859709e6 0x131430b843d0a56 0x1872572ca170c52 0x33b457e852b0252) (w 0x10f450b8ae50b72 0x164250bc4c50c52 0x10f42428deb077a 0x12921dec4c50c52)) (q (w 0x221a13bc3bd04ee 0x1f9413b848101a2 0x49c27b4277877a 0x1314314843d04ee) (w 0x13dc1cb84fa824f 0x13140938a1704ef 0x1dfa093c43d0c52 0x25bc38689a518a6))))) (q (q (q (q (w 0x38921dec3f107e6 0x36c49d44a59186 0x1dfe2a088328b23 0x3940358d331499) (w 0x14d445d493b85da 0x1dfc526cd43142f 0xc96192836495cb 0x37aa59bcae5112d)) (q (w 0x14d44638acf08aa 0x2cdc26f85fd087e 0x2b4276841088ab 0x1b1c3b385250676) (w 0x22c40c684ff04e6 0x164429a853b1176 0xbb4572889707f6 0x11563bf8455087e))) (q (q (w 0x233c0938a4d112d 0x28da22ac77f08aa 0x19437544ed898e 0x131c52384348b23) (w 0x2c840c6858f0676 0x14d429d88bb1162 0xbb421e877f00d6 0x2b9444b8127119e)) (q (w 0x9c2093c455110e 0xe7c45d42719d02 0xb3c56380db1546 0x235412e87e502ba) (w 0xa3444b881701a2 0x10f445881570482 0x49c430843f110e 0x60c56b87c488ab)))) (q (q (q (w 0x6e457982170442 0x1f940ae82cf037a 0x1a3c06888d504ba 0x22ec226873f11d6) (w 0xa3412084550a62 0x49c430881702ae 0x225c1f7877f00d6 0x35c21f8887087a)) (q (w 0x3292226c43f110e 0x137c06b81570bfa 0x1156226812710c2 0xc744e38a251ce9) (w 0x12445c08417112e 0x212c27f80cf0fca 0x17f429a8ca51176 0x49c430877f09be))) (q (q (w 0x115444388b1089a 0x11363768366824f 0x1172093c53b024d 0x367a22ac109090a) (w 0x2f1a22ec6cb0dd2 0x121633586750ea6 0x232a2fec1271195 0x1c0c5bf46c7942e)) (q (w 0x1b1c6a188328ddb 0x1dfe11084ba8d8f 0x17f420384191b31 0x232c363886102ae) (w 0x15e423084e68d8f 0x23444938d9d0e56 0x14ec45d88b109fe 0x20cc46583ef0a6a))))))) (q (q (q (q (q (w 0x1e4c2fe88a5095e 0x186a230c8cb0d8e 0x1c7a273c5e109a6 0x11862528461049a) (w 0x2692252c2410509 0x11dc38a45fd9192 0x2f2470246c788ce 0xe7c140888f0306)) (q (w 0x28b40ae82cf1c22 0xa3412088d504ba 0xd5c553439f8ffa 0xf741ae471f987e) (w 0xdb41b5846707e2 0xc8c11080ff0182 0x386438c80d10cea 0x3540658a030cee))) (q (q (w 0x8ec151830b00d6 0x22446f2871f0baa 0x141406b883d0006 0x1ac34c88b70dd2) (w 0xa8e56d80d50196 0xd76429839f1129 0x20f403583230546 0xa8e06887d701ae)) (q (w 0xa8c15c871f06b9 0x20f4191889115b6 0x1ac34c88b701ae 0x3443eb80d50196) (w 0xe7c52c88528547 0x3443eb82a3112a 0x35c41e806b0646 0xb443eb42a38cea)))) (q (q (q (w 0x6b4151889701a2 0x35c41e80031116 0xb4444542a38a0a 0x34441e87d70006) (w 0x225c28281ad01ae 0x16bc33285fc85a3 0x280c6ef89fe86bb 0x28341d4803d06ba)) (q (w 0x1c1c393875f16fe 0x224406580d50546 0x2b721aec2d10646 0xe7e27f83450cca) (w 0x27fa0d9ce190365 0x16be33284770b5e 0x1c5c1ee82210dd5 0x6cc01f85af0d9a))) (q (q (w 0x283428383a9073e 0x1c1c393875f16fe 0xb441ae82a30006 0x224403580d7107a) (w 0x341a01fc3230a0a 0x17bc31388370b9e 0xe2c4248a95109a 0x2e245e284a7095e)) (q (w 0x1c943a4879b0dee 0x14fc4228727125e 0x20f4349846107de 0x14e40da41b39076) (w 0xc440ff806b13fe 0x2b6c34186a3187e 0x19d434c8c8d0d7e 0x2f141f788450dd2))))) (q (q (w 0x20f4349883b08c2 0xdc46d48bc2836b 0x1bdc25684a91092 0x21140da87330ea6) (w 0x118406a80cb0366 0x20ec41e83ef0d26 0x1afc72386f6836b 0x1e743cd86751266)) (q (w 0x211406580d5036a 0x20ec41e869308c2 0x12a456e41b58366 0x1afc37b84ad03ff) (w 0x1c9c49786750e92 0x1a4c23081b3036a 0x6ce41e88451076 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051177),(2,16979255381),(4,125358822826131),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294197),(14,18790662149),(16,99143871148965503710101574),(20,515044718533180521813973803150),(27,77379554490087313092378676),(28,1445703312832905223),(31,963825851366547497),(32,6493974569610130817159),(34,1589840494832894014),(37,126457663250575),(46,1477228511097069575),(47,1333121018260430853),(57,11275468937),(58,14021056788617746849869),(62,71334740884036637108084869),(79,113260906021007),(86,1121518367436087494),(88,76170591772475986719899784),(90,7674638256168252833927),(93,31133566367625808347209764),(94,155035032059931),(96,1270064574820999191),(97,77078245444448234050519202),(98,118209647976595),(115,139649050722388),(116,761166616981053492),(117,572017632124321840),(133,9298010288047657279635),(136,1139536064345866327),(137,175928102076445),(138,564567156693371961605902041245),(141,547235391754325861582085693575),(147,138555177050236),(149,1004423673720004748),(165,9187505485982911357012),(166,1153045214162247825),(167,1153060607593250989),(168,139103322169557),(169,1121500773102297223),(170,16979877973),(171,136901278269492),(172,1148541614467752086),(173,139103590449315),(180,572013784035156023),(181,10773132750418941878276),(182,10773348927599370608644),(189,810742502202318980),(190,562984041838952484),(191,1026915284316102788),(192,1026919682362613892),(195,31133566412661804285370376),(202,10846928735012546469897),(203,262474118076930293647676858374),(204,732949363068065805943653335046),(210,1040435979809603719),(211,1035927981531660455),(212,1035923583082487942),(213,1035927981128999046),(216,886464203846024866999950450725),(217,64685353579571179111743529),(223,314468809833471633321831546924),(226,1148536114828992690),(228,1139547608681193629),(229,38085074311363111413989420),(232,391847256468676661),(234,436900847075950640),(235,102266259734690),(237,13134568224772871036973),(240,11363685274753373192237),(243,105016045478050),(244,53332153065494),(246,4685936917164583174191),(249,69219342092158518741434525),(253,940931148534558578333876600892),(255,262472608284899506942976294918),(258,945824578020912700774846922813),(260,886403153092134329877170602060),(264,9445881522747390787746),(265,7181353014),(280,572025878461734967),(283,1000293939048340015339203272740),(284,436900843653201937),(286,63144820938417884861338463624692416516),(287,9408978992213727133853),(291,9224227824150620070045),(293,9408699764082584485911),(295,15385134050509878370341),(296,1950087778931122184),(299,633894821650777292974023303328),(300,1130472232456798237),(301,1022420481855627428),(307,8301823051074750234764),(308,180326417072145),(309,77078356174431381488050338),(310,15237452002731508555814),(312,255046175499114172394724704278),(314,1724912745834659862),(315,9445746397715736666272),(316,1013431976379195590),(325,633896634412146261481529671855),(327,968391029953650740),(330,633902377621617324592161013894),(334,572008833749540902),(335,14610298741271156154444),(336,13208364209364596613161),(338,948300458099537511668542873687),(339,1144014372185038888),(340,76170444013856571874582668),(341,2941239),(342,999917329071898676),(343,76774980719650129333895310),(344,193529013477473),(350,34087612104721),(359,851279847053607069),(361,1139514621251829917),(367,138551150149788),(368,123315045764145496264917068),(369,1720444885033271351),(377,38387896273771052065546287),(378,382498151756759436407473052999101123690548),(380,1148522920622260386),(381,1148554809278390455),(386,224851335888900),(391,480499473429989713884740472499812784701495),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,15436906723),(402,6652892820490043638813919140708358),(404,8153915791976446951432),(405,1148557009844887733),(410,116561924366468),(411,125358017388676),(412,125358554259588),(421,9187491979584290947217),(425,1040453574143393927),(426,126458200178887),(427,262460819782225059435908317188),(428,126457663250566),(431,968374537279234155),(435,99143871148965503038455812),(436,139104932765783),(439,1121514519011147972),(440,1837526928123871308),(442,923326993851793540),(443,1144037465621446861),(444,932334193106534532),(446,881501563282706316697627066372),(447,986377388634980484),(448,5963283469650676715366618245554181),(449,65894242622850078675615876),(452,193520556818509),(454,563017030878871612),(456,812173293788694299554171133980),(458,125358352932996),(460,1139537164662710374),(461,118761551708365),(463,7220847335950150719973849628786759),(464,9445881522749269713084),(472,180326282944580),(478,59489605704199404844644805676062244868),(479,4239536171769933726358021562695837),(480,56628540227591),(483,9445795937860856701104),(485,9408807865323961450646),(492,37782843009597784906457105),(501,1126021967331893405),(508,15052948535398095282194),(513,15975164124848787365896),(514,1121514519010779269),(516,140204511453359),(518,436896997912526856),(525,38085775467805539186163720),(526,31133418915285803584520215),(527,108202661326193491427246103),(529,1540282755714834454),(550,812118892016068092316455321604),(552,15385147559110341468186),(554,9224385468831423414429),(555,1004420928095289396),(556,945824577910272770929064509484),(557,1026939476592181380),(558,130868507639794965915443237),(560,138546787311701),(567,77380403053827703516528797),(577,9445872500154973249752),(578,1265581320789745743),(592,1004420926484234292),(593,140204712845519),(594,828762948898177174),(604,1139528917520515229),(605,279249567927812104),(625,1585336894333091919),(627,140754602909886),(630,1121520016703504582),(631,9445872500154570563741),(641,1135037413527748780),(643,1531292599561445461),(644,940899719710024179782427050021),(648,2150175606767665274446907208605719),(651,1139527816062607517),(656,136901480063126),(657,1612464595372122159),(660,631425289318279790907522482391),(661,16040648838),(663,8377207150223629689048501349703702),(673,139103723774005),(674,37783433323425292444385340),(679,32039854985043496782577668),(680,1387177408666705956),(681,37783433354955438108090450),(682,1396149973305188390),(687,1639370194458083372),(688,1139547610023649464),(695,126454307012693),(697,8449626711987857039533),(698,1648386740299874350),(703,1648378493358686254),(704,136901815623861),(707,9150593988936689303702),(711,3800484181234002763814),(712,216195324652470289),(713,1144045712428351662),(717,3948067158065498464297),(718,7342659925882862485639),(720,67103315912816914985099409),(722,162730942472228),(730,1927607717301207090),(734,124809335447748),(738,990910679572848773),(755,1144052860663316666),(762,37783433323425291303231529),(764,1157564209300963509),(777,32039854985043496916934660),(786,140204712927439),(795,213856219611140),(796,197367706468360),(797,26374217734),(798,1148536114828992693),(799,3449113),(800,1751958533056086060),(801,222652312633348),(802,76473265944715673285705885),(803,959366236768223379),(804,118761551708325),(805,15385147558010427047996),(806,436899746759098436),(807,13209409044479287631951),(808,15237474529527617470473),(809,3547445),(810,1860056471401062438),(812,3318031),(814,3481873),(815,3547409),(817,4686035998008136097852),(818,1603350193599430733),(819,3173083187703512612868),(820,32039854985043497118449708),(823,32988570238984),(825,3514649),(826,3547417),(828,3318043),(829,3350811),(830,2555893127110045134517148888711244),(832,3252517),(834,3350821),(835,6003845798770920023015486570676228),(836,3252519),(837,983018086854583054675883687977),(838,3350823),(842,3481897),(844,3547433),(845,123709488275639),(846,262462330902642123870004674578),(847,1783483730447679532),(848,124826092160020613624643610),(849,1819512527466643500),(850,1842030525603495980),(852,14811038588914363713847305),(853,121332028120386467543837097988),(855,1373656166504710220),(856,126035017979635242799349786),(857,1751958535203831884),(858,12349366324),(859,3416373),(860,37783433282875301464260644),(862,1261109063015899144),(863,153937466695687),(864,454892702174330902),(866,572010484828921909),(867,309517049897758600050170773520),(869,3547447),(871,1806001730732277836),(872,1824016129241759820),(873,972895731105652807),(874,11363649245956354228265),(875,2924897),(877,130307430326404),(878,80273342496875),(884,3547457),(885,216195324652470280),(886,1914085372674572329),(887,3285317),(888,3318085),(890,22542538801174),(891,1585335794821480533),(892,572024230267813943),(893,13209454080476299665487),(896,846777897297813668),(897,3481929),(898,126457864577158),(900,1333121018596024361),(901,1878068121400131634),(902,1783483732595425356),(903,18790801415),(904,756685010740740136),(905,1026900988382969956),(906,32040076400018327283007504),(909,954843394345042004),(911,8194826372417206086219824751591428),(912,1724939137335443543),(914,3514709),(916,1013428677844189207),(918,3449175),(920,3449189),(922,1134987379439861884),(923,463918595073040422),(924,269902968640626434002379194396),(927,1540287703248683030),(928,963850593599782998),(929,819735405523927094),(935,235851754471441),(936,1035908187637710950),(939,1585335794821480477),(940,140204712829133),(941,3481957),(944,2941225),(946,3449191),(947,3481959),(951,923334141616988300),(956,1008886589873487968),(959,279245719435616264),(960,767549121592844646420557381636),(961,8117414157133615865989),(962,906280312266797301755026128942),(963,75566276441129813936849074),(964,1032508491654038715962998825001),(965,136354073264332),(966,1603340847884836949),(967,4685936895723636596744),(970,68916815471345731630678166),(972,9445795929614452318384),(975,9335034403677772824780),(976,1148555906038276252),(992,14093884496543895789647),(996,1121518367436087446),(997,1139532212699037724),(1001,7220787912409933663545093641322532),(1008,1860043276791988246),(1012,995412629462950021),(1014,1148541614803321039),(1016,9445872500154771898583),(1018,1035926876180766772),(1019,1837528577726980174),(1021,139102919524565),(1023,968389378672681031),(1025,1878069770868924493),(1026,436900846270488598),(1027,15053020599040051159118),(1028,140202431127709),(1029,136904298913976),(1030,56630687752199),(1031,140203236532443),(1032,13134545706772720951337),(1034,27179327494),(1036,1148554809278390456),(1037,9371981886633818906665),(1040,1144039658134085701),(1047,841831266642862133021472489478),(1052,98966516506685),(1059,99140108531157698039382057),(1063,9445746397716005191887),(1070,968391029953372212),(1074,1139536614907093149),(1075,43985028694024),(1076,436900845599203336),(1077,562974695184695304),(1078,307041169708493863709275947036),(1079,1720444882952609847),(1080,1153058408905744568),(1081,136349240836228),(1082,1860056471401062422),(1083,314474552821487180410968842286),(1089,8523409190731657134287),(1097,14611532850166615474222),(1104,1540300898462031959),(1110,32947139744644019507281964),(1115,1333121018059104264),(1120,180325276221481),(1122,117110270566547),(1123,9445746394417000456352),(1124,13134536697925339521029),(1128,1540287703718486098),(1129,12618036870511105556559),(1130,136901480063140),(1131,11363757328498919055401),(1132,828761848849604741),(1133,855785096552554646),(1134,1720444885033271358),(1135,1540282755446382614),(1136,1153060607123431581),(1137,7748727289405614060789395989651518),(1138,3416421),(1139,423386198426435592),(1140,9408812373322977894598),(1141,3383639),(1142,3210102802482377187336),(1143,3383607),(1144,187471430713385),(1145,3416445),(1146,4612172460519632535612),(1147,986405427121201292),(1148,4612235513113774637133),(1149,69288544843960293277062473295256387630),(1150,1153061708313116883),(1151,9408839381174900383916),(1152,1265563178176782358),(1153,572010484828921904),(1154,12655038443398636167190),(1155,1013432525396541492),(1156,1540282755446104086),(1157,138003475005653),(1158,9445872506202152960213),(1159,1396149973036736534),(1160,6308945927),(1161,3383679),(1162,140200551743650),(1163,1612349146651205702),(1164,999917878962077875),(1165,25568968752),(1166,32040076422541273759072332),(1167,140204712886460),(1168,3579091739247999860758),(1169,4686022494356415168604),(1170,210562987049040),(1172,1148519072331514006),(1173,1878056576125411364),(1174,1148519072331612310),(1175,3416405),(1176,136901277679656),(1177,3514721),(1178,436900845464985608),(1179,11806393618973935771654),(1180,30527664611779644701933609),(1181,572008835561480233),(1182,1139532766214004893),(1183,92369446412328),(1184,1720444884831944759),(1185,3137857),(1186,1148557008301629628),(1187,279253416688271382),(1188,16710983782),(1189,1860020734655873062),(1190,1153060608197492924),(1191,13208332683068834242601),(1192,103366442524819),(1193,1139528367697477686),(1194,123709488275613),(1195,4686035992510108131383),(1196,1603336996103946245),(1197,8302034751047588880529),(1198,1139529467276443805),(1199,1153060607593390268),(1200,1153060606586618013),(1201,6752310066280509227158),(1202,1139511873076895901),(1203,572024230267830320),(1204,1396172513025081391),(1205,1540353675020132434),(1206,3383655),(1207,13209345994085242626116),(1208,1720444883154198590),(1209,140204712960188),(1210,77380587521269540660576461),(1211,1139548159779184797),(1212,8191340745016902598798),(1213,14906410433264178659369),(1214,8412697201091874013390),(1215,572017632325853239),(1216,38085074311363111414013996),(1217,3121509),(1218,38388006873147058443141158),(1219,1396185707164614694),(1220,27649359932),(1221,571990141716283430),(1222,572025878327312444),(1223,2629929),(1224,1153061707238965410),(1225,33551602663466231273193518),(1226,2576140874392818179726982886637644),(1227,1724930340168548422),(1228,3449161),(1229,1720444884026351671),(1230,436899746759098376),(1231,436900846270726152),(1232,1153061709319880926),(1233,38387896201690914952200230),(1234,32039670540121858879045636),(1235,436899746759081992),(1236,1139514621721690274),(1237,3449129),(1238,117112082825309),(1239,4612235510914550038588),(1240,4612235510914415722556),(1241,1387141674270367780),(1242,1603349094557589540),(1243,101167352160420),(1244,1715930838569099349),(1245,1333122117302255623),(1246,77380661294716892325626013),(1247,139102919516317),(1248,175930383720496),(1249,38387896273771049448300582),(1250,1396149973036736550),(1252,4686022487209388245054),(1253,855784546460033047),(1254,3514711),(1255,2810167),(1256,1013429776953016372),(1257,188572754493532),(1258,3579091739247999860806),(1259,4686035998007800537158),(1260,1396185707164639270),(1261,23689936956),(1262,436900847075967036),(1263,14094753694022032130095),(1264,563017030140674077),(1265,1148555905367113890),(1266,14942434715138039472204),(1267,563017030878797872),(1268,572025875844210726),(1269,1153061706232332450),(1270,255045270354460631542750691368),(1271,3121433),(1272,3514697),(1273,2695465),(1274,8191210138978240086161),(1275,116558702215221),(1276,120411020517526),(1277,180325276237865),(1278,51509735027116656698627264127892078596),(1279,1531279404817883218),(1280,968375087236694163),(1281,218254266122244),(1282,572024229194088508),(1283,9408839379524223475862),(1284,9445746396066469290144),(1285,735403486688466248008510922790),(1286,180324605132841),(1287,1026919676791791668),(1288,77379554476576516559511712),(1289,1148536114761842854),(1290,14020088513049064480837),(1292,7221379674953011468425913254453316),(1293,98967321485352),(1294,15385147566807593812028),(1295,563009333223718960),(1296,119696643221691613122756637),(1297,1139536611954278573),(1299,7674638254518985392264),(1300,136903627808964),(1301,92370050818182),(1302,101167217918125),(1303,43985162911752),(1304,12080873557),(1305,71333560125763489279221905),(1306,1121499673590669476),(1307,9187491980683735875782),(1308,11275468809),(1309,1139528367697362984),(1310,1121500773102297238),(1311,100066027806774),(1312,9445881522749135560887),(1313,1585447395251560456),(1314,279253416017051656),(1316,2793753),(1317,65289927304980062171430920),(1319,6789217068525882196125),(1320,1837537924649435182),(1321,1148555359906676919),(1322,959364587702108307),(1323,140203706245310),(1324,153935319212039),(1325,17614157431097872423629089835013488685),(1326,13135667103081949831245),(1327,118761551708253),(1328,990895282651799692),(1329,990895283725639825),(1330,1819524075560099884),(1331,18790817814),(1332,572025878327296055),(1333,1711436586065690677),(1334,10920927384338228887560),(1335,562984041973194790),(1336,990895282853224595),(1337,62870636653085369849487502),(1338,126035128835757662777286697),(1339,107900429884796234633641990),(1340,3579091736498750930966),(1341,7674624745369370738828),(1342,139648446742581),(1343,1333121018595975206),(1344,9371909852130196578344),(1345,1126024165952250003),(1346,14906410433264178659372),(1347,1071983720074371111),(1348,990912327162527901),(1349,1013431976379195542),(1350,436899745416683537),(1351,38085074455495893823635532),(1352,175925887311889),(1353,9298019301845659697308),(1354,1072093856864103878751494266921),(1355,139652204838965),(1356,7674638256168252850309),(1357,4095636594410358423596),(1358,37782916814591228576940092),(1359,118761685950660),(1360,175930249445405),(1362,1032498819066746063026261762116),(1363,162730942472230),(1364,1153061709319774398),(1365,562984041973194774),(1366,936844940499099784),(1367,954843394345041973),(1368,1013430327178879126),(1369,1013430327178879174),(1370,1117010917370028164),(1371,2810153),(1372,1153061709118447806),(1373,60150848751903525773131908),(1374,3984951637364395507720),(1375,1013427028241186973),(1376,38387490413869084560539692),(1377,4686036005155699957847),(1378,67102135271651103980306574),(1379,101167352160406),(1380,77076990962235442539315332),(1381,9445746397715736682656),(1382,140202833838225),(1383,9445746394417134690464),(1384,77379554463061318959366301),(1385,1139531116745236676),(1386,828762948695810071),(1388,9335047913926496157736),(1389,27179786246),(1390,3911115114327367581702),(1391,1400679964164792358),(1392,175930249420817),(1393,8302025743299115630788),(1395,1035945576267300947),(1396,9408852906269715513494),(1397,1477234008655208465),(1398,67102135271651103778979985),(1399,138551150108828),(1400,1031425481885761669),(1401,1076461478293684399),(1402,6936754982421794078865),(1403,1148554809278374045),(1404,14610393321811267543116),(1405,1612349146651205670),(1406,9408852906269715611798),(1407,1148554809278374072),(1408,8301827554674377588872),(1409,8117414159882596360325),(1410,1612345298226176038),(1411,633902377436978729476234248354),(1412,1711437685778513980),(1413,8781650092566125265041),(1414,1013430327178879111),(1415,1139529467276009619),(1416,1139548709535285461),(1417,1720444885033402430),(1418,1135007172124975158),(1419,9445881505702812680354),(1420,1135033560404377661),(1421,936844940499099788),(1422,1130533264211607716),(1423,9445881505701738938530),(1425,9187491980684071469263),(1426,1139547610023633080),(1427,1139547610023649437),(1428,1153058408234655928),(1429,262474420308376188456381071364),(1430,1540298698364862486),(1431,8191286718314249896081),(1432,218256749289476),(1433,13208364209366676987945),(1434,9408654724793481052317),(1436,9297978721614351212598),(1437,195720251220053),(1438,1004420928631717972),(1439,1531274456680013892),(1440,1139548160047980764),(1442,279256165937201174),(1443,4686035998008270356542),(1444,572010485097603134),(1445,1531277205727518788),(1446,3800484193329906098198),(1447,170428463505427),(1448,1585336894333083677),(1449,1585336894333083733),(1450,1139547609352544413),(1451,9408956492909435797708),(1452,4686022485557973049373),(1453,103374595022295088895549462),(1454,136903425572948),(1455,1139547609217957975),(1456,1013423728363749521),(1457,1117016417478754461),(1458,3099287206958198734852),(1459,31133566412661803815411720),(1460,108313439338637),(1461,1535797300109885502),(1462,122113314174698170788184105),(1463,1153060607526084765),(1464,13208332681418425950249),(1465,1603336999258103813),(1466,1148544363783618662),(1467,136354408882380),(1468,1022594089789736408351708528727),(1469,1909596069181636702),(1470,14094708658021262041135),(1472,136903963369685),(1473,626464158473056429477840691340),(1474,3137817),(1475,13023973324872827199510),(1476,1585335794821406800),(1477,208924121587772),(1478,436886548726816776),(1479,68916889244808477129572509),(1480,1153045214363517085),(1481,15385147558008749203492),(1482,1711436584052031547),(1483,136353871487108),(1484,1720444884831576111),(1485,9371513496330056687701),(1486,180326685523973),(1487,1143983580423577641),(1488,8449613206687674122437),(1490,99140329820012491479351337),(1491,1720444885033402462),(1492,8117490733720645378193),(1493,16644735005),(1494,999917329072046230),(1495,1639378441399271473),(1496,1031445275377049733),(1497,986407079945846941),(1498,140204712902846),(1499,1396146124343336982),(1500,77077507502626044578029774),(1501,15385134053259932745778),(1502,224855966539780),(1503,14020966716625669029933),(1504,14020088501504192159789),(1505,136901278089268),(1506,208915598639163),(1507,15238595941778422685775),(1509,176474837819428),(1510,1612345298024325127),(1511,633902378285713624794977173661),(1512,1612345298024915023),(1513,846779545021554828),(1514,1148554259522642124),(1515,131407076188294),(1516,1396220891536703526),(1517,1603340847884836932),(1518,119696643221691613122904093),(1519,7748194937404919201578057411706924),(1520,9445872497403912167588),(1521,136904298897592),(1522,210015244607582),(1523,31133566403654604560826376),(1524,107606942186589563183054925),(1525,114861382656092462492909644),(1526,1612345298225651719),(1527,120960709206212),(1528,7674764365205163180177),(1529,14094897809210108289103),(1530,175930384293947),(1531,120960709206085),(1532,136901278072884),(1533,1477234009393643528),(1534,3099287206958534279172),(1535,1135030266232430748),(1536,107599010086635118155767844),(1537,999917878961037335),(1538,1747456585514975276),(1539,136354543165644),(1540,162730472685573),(1541,1148557007630278818),(1542,125354795368533),(1543,7769064136935196438408122245677118),(1544,1148555359436914878),(1545,1540300897656692758),(1546,14094897809208564785231),(1547,66498853138076352968785928),(1548,193520556818449),(1549,968378385771675814),(1550,1148557008100360354),(1551,999917328870793351),(1552,14093884496543492988990),(1553,1031448024223228109),(1554,76170591758970140204089500),(1555,9187514498681872752846),(1556,140204712624301),(1557,175930383761463),(1558,1008926177124515936),(1559,1400689311288639550),(1560,932341890627543180),(1561,127008023109777),(1562,32947139744651717431099436),(1563,616548544952658717102133641257),(1564,9334908288592877338781),(1565,999917328870719671),(1566,77380587633839737786450082),(1567,1819512527466668073),(1568,1139548160517742812),(1569,140204712566957),(1570,981902380337037398),(1571,1824111786551746589),(1572,1139534415280120004),(1573,238052791263291),(1574,1139534415614607388),(1575,9445881521098123174022),(1576,1787976885586771972),(1577,26642366473),(1578,4612122919274464043068),(1579,139104932790456),(1580,193520556744781),(1581,69521204589670402033369222),(1582,3911115110478942191625),(1583,37782510954696409709248534),(1584,8412544059460740776068),(1585,62870636653085369849487496),(1586,628924319453546936595252944936),(1587,824251100920053800),(1588,972895731307823254),(1589,3984951637365066612804),(1590,139104865665236),(1591,8302030245798761267240),(1592,871547570499917315161912098860),(1593,77380439947313652381941812),(1594,1319612970976264268),(1595,67102983902946036691419280),(1596,77380403053827704187617437),(1597,1441220602986995729),(1598,1035925232349929606),(1599,9445872506202488479932),(1600,210561845985288),(1601,15385039454025036480553),(1602,7969961830873688367239),(1603,1603340847884836900),(1604,3579091739248268337174),(1605,563003285842878486),(1606,1711543788650594349),(1607,1540278906820018231),(1608,572025877857493021),(1609,12655038445049581330454),(1610,1153061707239112879),(1611,8302034753247350751377),(1612,1337625720755109926),(1613,14647975850252555231250),(1614,8301967182757513920662),(1615,1153061709118496990),(1616,1153061707440578750),(1617,436899745953357832),(1618,1153058408301519029),(1619,1031445275242807429),(1620,1153061708313141438),(1621,140754602811582),(1622,9335178530960543547549),(1623,17114833071),(1624,1819512527667970077),(1625,175926021578769),(1626,972895731106570390),(1627,188022327394323),(1628,224857040789575),(1629,14020966716627682312237),(1630,1153045214430691535),(1631,1117016417478811854),(1632,188023401275411),(1633,4685936919365754150934),(1634,1612420065151172678),(1635,1139534415548506272),(1636,9445881505702342918306),(1637,572025878327255069),(1638,1720444884832075831),(1639,140204377366732),(1640,34088082022438),(1641,8781663611061588770958),(1642,15385147574503235821645),(1643,1612356293946564646),(1644,999917878962176135),(1645,1121518367436087431),(1646,14020088496555651866684),(1647,1711436584253612092),(1648,1396185707164614678),(1649,1396185707164639254),(1650,9445872497403442348194),(1651,18790662161),(1652,1616862088905768998),(1653,1139536064413335652),(1654,1130525566757953671),(1655,77380661308244735987212496),(1656,9445804952206936891567),(1658,224868919058487),(1659,1400686560898859058),(1660,4612122919274128515127),(1661,1396185709312139317),(1662,9445881507353825247377),(1663,8486511197877111808041),(1664,4686022494356817502246),(1665,4685968444013859700798),(1666,7563957791726800871560),(1668,136354878750761),(1669,69521425955105635693084806),(1671,1148518522240155798),(1672,1139536614907412668),(1673,140204712960220),(1674,1148519072330473495),(1675,126457663250599),(1676,162730472669201),(1677,1139534415213011140),(1678,175934679687228),(1679,9408852906269715611783),(1680,175930249560117),(1681,981901280825409620),(1682,9408654726442077364369),(1684,4686036004055785652309),(1686,4686036005155297280085),(1687,15385147560759206117436),(1688,9408979012007419617442),(1691,15385147558008279416877),(1693,1603336999258464292),(1694,193520556802125),(1696,563017030140936221),(1697,56630687752233),(1698,193520556802065),(1699,828762948495523990),(1701,116010826244260),(1702,999917328870719511),(1704,136351858475049),(1705,1153061709319692351),(1706,193522435891277),(1707,1612349146651205719),(1708,1787976884513071108),(1709,1945624866401779772),(1712,188022797295635),(1713,32038674262801896899411984),(1714,15385147574503101579341),(1715,732948758531360015135107252228),(1716,140204713124047),(1717,9445746397714998100125),(1718,1711436586065559597),(1719,216195324518252552),(1720,314468810017979606455237853228),(1722,1157562007659970644),(1723,193520556818511),(1724,32038674249289996760563716),(1726,8412679160296561352741),(1727,1134986279256858705),(1730,1477234009930588228),(1731,124833028351988749761298454),(1732,1153060608667254963),(1733,14228357173),(1734,1648378493358686257),(1735,855785096552431751),(1736,1008906931979452512),(1738,3800484176835083935785),(1739,10920927384338698674184),(1742,3800484193329906098217),(1744,137454121533523),(1747,77379554490085665703985309),(1748,123625283092460846325055492),(1749,103374594950228149008785430),(1750,175933739753527),(1751,262470492037476331143924473900),(1753,1315079681447624741),(1754,115465033918169381509677135),(1755,1842030525804879918),(1756,15237582618667923464254),(1757,140203236532407),(1759,262474420123940274566078980100),(1761,1711436586065633325),(1763,119688342114800850189107244),(1764,12544240884268099321933),(1766,1153061709118447799),(1767,1153061707439792191),(1768,55617229331862682975256628),(1769,1387164214124494893),(1772,52894415723250505335914540),(1774,208924121587765),(1775,14610384314611744284750),(1776,9335079443514820132892),(1777,1216014784571498502),(1778,1819512527802261548),(1779,1878056576125411410),(1780,77380661434337277001351325),(1783,981897982156111924),(1785,981897982156013608),(1786,1031444175731146949),(1787,140754602934447),(1789,9408843893572164190248),(1791,1819512527668027438),(1792,756690507694317608),(1793,8412706209390640349388),(1794,1603338098971279396),(1796,123707139039317),(1797,6494042131851214160008),(1799,9335043388883439165585),(1800,105015642783906),(1802,129661980104098594337513557),(1803,1148555360644874430),(1805,309517049787051114009947897879),(1807,9445746397716005118112),(1808,9335065933273747808416),(1809,549700692219197857197966205078),(1812,470472832268456805746699124823),(1813,136351724003460),(1814,31133566489221897969254408),(1815,16644276309),(1816,123155772080213),(1818,6936754982421794078853),(1819,101717107875892),(1820,16644177929),(1822,2576128491667288936079659561762860),(1823,309517049787042102961060036652),(1825,871548175553122928988525305935),(1827,262472608284899501991146864644),(1828,1720444885033271343),(1829,193520556679197),(1830,21104030004188964766253810777286197294),(1831,175930383654953),(1832,824256600089084054),(1835,9445872497402972487837),(1836,262474421489161483201370275844),(1838,7674777876553801015432),(1840,32038858757263130502414340),(1841,837764099563708551),(1843,1477234008789229576),(1845,1130507972356915350),(1846,175925551816745),(1847,6493961058811382956168),(1848,477415098693165062),(1849,16710942820),(1850,1477237308465381417),(1852,837766849014022289),(1853,8818399452329718177942),(1854,123315119551120691188842572),(1855,1040432131183337622),(1857,175924880678941),(1858,9408979010358152020125),(1859,8412634140247971733645),(1860,74961518311344329976971421),(1861,4685936921012873895977),(1863,16644874342),(1865,27447959558),(1866,222654661541894),(1868,3910970979345599012870),(1869,1035951620158701596),(1870,9445746397716005126289),(1871,855784546461073543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x874163855b143d 0xa8e2578e48836b 0x6ca168c5cf14a5 0x20ea0d9c40708da) (w 0x16921aec46d10ba 0x26644d58a0d0a12 0x88437086e311e6 0x1f3c41c87b118f6)) (q (w 0x241a1d4c143028a 0x10f463943dd918e 0x156423b85528a13 0x160c6ab88428a73) (w 0xcf45fd453f8aee 0x20dc6a18bc28aa7 0x17f625782308b5f 0x1a4e15c823b1689))) (q (q (w 0x36aa01cc0e50071 0x105a366c8ef11d6 0x8b473c47178662 0x241c04689788e33) (w 0x2a406d8a311c12 0x1c1c110865f145e 0xf8c4e889fb0f62 0x1fd403583cf07d2)) (q (w 0x23ac4b584f8811b 0x117c73a86fd1c12 0xfbc0468c37141e 0x210c2a0881d0c66) (w 0x23629d88410a6a 0x18cc0ab83a907b9 0x14d43fa8541103a 0x20ec21f853b1082)))) (q (q (q (w 0xea40ab43dd811a 0x14d43fa8541103a 0xf7401b853b1082 0x18cc046883b087e) (w 0x2362cb84f2806f 0x14221d4c14315a1 0xde01b883d0c66 0x313a1eecadb0d45)) (q (w 0xd740ab44f98b8e 0x12821aec037107e 0x13943a3891305c6 0xd740ab8037107e) (w 0x14cc50744a1894e 0x40422884591086 0xe141f6840b0196 0x19e407b84570866))) (q (q (w 0x24bc4898e4f0d46 0x1d4c3a487470dd2 0x26bc27281e30572 0x20fc4228d411a52) (w 0x150440e835d006e 0x17442508837094e 0x55c426828f1076 0x14145d2410189b2)) (q (w 0x1db422b83850abe 0x266415c8e4f0c82 0x1d2c4d781e30dd2 0x211437b8d290ea6) (w 0x20741ae8037107e 0x174408084a70a82 0x1364426828f1076 0x2f4228410182ae))))) (q (q (q (q (w 0xb1c5328ac10cf2 0x272469687490572 0x174427289af1a82 0xcec47889fe817b) (w 0x78e218843507da 0x291432583070dd5 0x3fc41b866d031a 0x283c0f180db01ee)) (q (w 0x55c03582ad1076 0x4042a0881d06ba 0x14d4421853b1082 0x78e1ed899c8203) (w 0xe445e28e991541 0x1ba433a88f31332 0x13ac3a987490e96 0x55c422834306b6))) (q (q (w 0xa7a156c037107e 0x2ff428880df1936 0x20fc42286bf14ce 0x2cac582435b806e) (w 0x23ac4b68bc51982 0xd6c336866b11e6 0x210442181b5064e 0xf541e8853b0a6a)) (q (w 0x20f442282ad133a 0x20fc0ab81010366 0x105a156c06b006e 0x20ec18e82ad08be) (w 0x20fc0ab81010366 0x2eea156c931006e 0x1d241d98a9b0d3a 0x275415c82ef01be)))) (q (q (q (w 0x198c4e4892109ca 0x12bc2e88923036a 0x370c6da8bde86b7 0x23cc47589131c9e) (w 0x1d4c3a487470dd2 0x312c3d543918ba2 0x13a21d9cbdf0cd2 0x370a219c4af1c86)) (q (w 0x1146163821d1236 0x237422bc9431c9d 0x10cc3688a650766 0x21141ad84630722) (w 0x12bc47c85af04ca 0xdc41f85d108a2 0x250c151435b82ae 0x24cc5e342a39c9e))) (q (q (w 0x37ba1c8c6df0dce 0xe9c208839b0912 0xfb41fa82a30766 0x35043e7845106b6) (w 0x21142e884af11f2 0x20740d9883b107a 0xdc41f81010a82 0x14fc30c41b382ae)) (q (w 0x36c125896d1cd6 0x163c20d86fd0306 0x210c3fa806b141a 0x6cc42686270a6a) (w 0x207441e85af055a 0x4060ab81010a82 0x2fe20b0c16110d5 0x11b459f41018202)))))) (q (q (q (q (q (w 0x92e3a48c588367 0x33d41b842ad9aca 0x1e8c33a880306b7 0x211441b8ccd0f56) (w 0x2992219c1570ba2 0x1e8c60788f31ada 0x267a250c7710ba2 0xecc284c3d1067a)) (q (w 0x19cc37389c08767 0x20dc2198cf503fa 0x30ec1bd8d168867 0x2daa288c5b90bce) (w 0x174415689ff1582 0xae42888da108da 0x384417b898d03b2 0x3dc141828505ca))) (q (q (w 0xab6236860b0bd2 0x33d2125c8030495 0x10cc41b88fb0cda 0x12c42558371055a) (w 0x110412580bd094e 0x1fbc203846d141e 0xdc41f8101108a 0x210c0ab831b1082)) (q (w 0xb9471442ad8a6a 0x12bc152883711ba 0x20ec147883d0bfa 0xdc41f8845055a) (w 0x210429a884302ae 0x402147c1010b96 0xcfc32642ad8b96 0x25b4104443387a2)))) (q (q (q (w 0xfdc53b45118dfa 0x2e7402d8c5306fa 0x1c342888e7506ca 0x20fc21984ff108a) (w 0x156463543f7806e 0xfd44ea453387aa 0x1a141fb43f58952 0x2114219853306e2)) (q (w 0x20fc0ab83f509fe 0x19443a343f7806e 0xf4427280e5133a 0x14fe27f84ad03d2) (w 0x171e39787670411 0x171c6608c530835 0x14fc1b8870d177a 0xfd41fb8321064e))) (q (q (w 0xdc41f8157108a 0x19362708a2e8bcf 0x2ef41828c531222 0x19442e38cc08ca3) (w 0x211423883710e1a 0xdc41f85e708c6 0x14445ce45c782ae 0x179c23884630b8e)) (q (w 0x144601b883f02ae 0x171e06d80e51ba1 0x1fd42e381e90a21 0x14d44218037107e) (w 0x16c497882e8a23 0x171e5c489a70e92 0x25b438183bd13fd 0x19ac33880d5125e))))) (q (q (q (q (w 0x19e627f8a670cda 0x1c7413686990e3d 0x20bc4d28adb0e4e 0x63406e80e101aa) (w 0x6d40e288370cf2 0x92c2198541103a 0x10ec1ae883b141e 0x21341568511107a)) (q (w 0x20fc0808845051e 0x210427f8157006e 0x13920dac5351086 0x1c0c3a48a0d0ffe) (w 0x163a136c723125e 0x9b441783450076 0x24c4219867901b6 0xd7441d8a0f0496))) (q (q (w 0x20fc08088450876 0x210c4208157006e 0x9b60da85c10a6a 0x198c25782a50409) (w 0x14fc1fa83f7040b 0x20fc27f8533108a 0x2f6a147c157006e 0x11642ad8dc31306)) (q (w 0xa962e884af054a 0x16bc2c78d1514cd 0x21341568541103a 0xa3c23182f5054a) (w 0x20fc0ab88450a66 0x1fd442084ff006e 0x14d4421826d107a 0x6d42e089ac851f)))) (q (q (q (w 0x40401b826d0882 0x179a080c28f063a 0x40429f83f5040a 0xdc41f8157108a) (w 0x210c136883d0fea 0x210414783210a6a 0x38456d40378a76 0x55e03f8a7a8203)) (q (w 0x6d621b852d0c3d 0x11d416481fb09d5 0x109c00e8e58840b 0xde01b884884db) (w 0xa3e1ea831f1181 0x12a152c2eb0c81 0x132470f404b878a 0xbd61c78a14855b))) (q (q (w 0x284218fc03f10f1 0xbc4358435d8872 0x2c6a178c5d90476 0x2540a0813b0232) (w 0xfde3188974878b 0x324c25789091689 0x14b62448a888a23 0x26ca299c15d03e9)) (q (w 0x22a222ec65308ba 0x197c383453f9a86 0x16be26a8b568ab7 0x221a2f3c7a1006d) (w 0x9c232fc89708c2 0x3245954271831a 0x1ac65988af88cf3 0x1152138c23504e1))))))) (q (q (q (q (q (q (w 0x31f470544558982 0x135c61d471f8352 0x4e41e481348edb 0x1e4e2628cc88793) (w 0x24e0d080930429 0x153a3d8c38910d9 0x35c428454f81a6 0x393c6ff897a8f8b)) (q (w 0x1fbe1fe8bb28f9f 0x109a3fac1271149 0x314432847fd93a6 0x326a328c0d30192) (w 0x94438347ff9ac2 0xa4a128c06915d6 0xb1c3524293849a 0x1f5400287d6902f))) (q (q (w 0x20de06b8878903b 0x20e63c4845f14e9 0x237c2d58d4116c9 0x1d4c33a8921003a) (w 0x13943a388eb1ac2 0x23e423183b29077 0x12bc2e886630546 0x1c3432883708547)) (q (w 0xe2423183d10767 0x34c72384e509d2 0x1bfc3a486bf1486 0x32403588390cda) (w 0x16942d887d28ca3 0x1b5423185530e12 0x29d44cc89ab0aa2 0x1b8437186b711ca)))) (q (q (q (w 0x1c322d2c06b02ca 0x32407e8c5303d2 0xd3426b84368fa7 0x20143698a2e907b) (w 0x1b4e0358a4b01b6 0x24fa001c003006d 0x35c43d483f949e 0x52e0a588789083)) (q (w 0x2792421c143147d 0x393c422cc711486 0x2126035886b0f9e 0x348a425c0d7110d) (w 0x72a426c48b093e 0x15443848d211092 0x1a5438186e70ea6 0x19c433986750d6e))) (q (q (w 0x72e035886b0cda 0x1542384ce950f9d 0x1fa420848498d6e 0x237e07b8a3c90bb) (w 0x237242ec85d08b5 0xda478cd211286 0xd0c56e48fb958e 0x194110866e920f)) (q (w 0x7c60f885028cdf 0x1c5a211c4a90845 0x2efa281c00d0fd2 0x19b433988f30dce) (w 0xb9c3494717858e 0x40c2ea86a08d27 0x2d140118d588207 0x1a86161823502fa))))) (q (q (q (q (w 0x70c10c89390abd 0xed436889930ee2 0xb8c308844b0726 0x1eac5848b8b0be2) (w 0x8d42e8845d0f3a 0x286401b41c38586 0x70e17681c29213 0x249e11a816502f9)) (q (w 0x70a498c9b514d5 0xacc69741c38bd2 0x208a49cc46d154a 0x188410849438646) (w 0x254181813a8423 0x2cd41678af48277 0x2cd2181c1050276 0x47e09d811f00fe))) (q (q (w 0x1b7a310cadb1bc9 0x35411e496b8d9a 0x1ccc36f87910d96 0xbb40728c8f0d9a) (w 0x341c1423d87de 0x25d670088328707 0xf624bcc4db0c2d 0x1a4c0f48c8b1b5e)) (q (w 0x39441688330f5e 0x10442e28d4a92f7 0x264e16487d68b8b 0x23f42dd864904c1) (w 0x292407f46498c2e 0x280c6ef89a593fe 0x32c476833d0686 0xc7c446433d81aa)))) (q (q (q (w 0xd0e1da891c863f 0x2d3c52c80d51af1 0x1b2c33a8bf51c9e 0xcf2476c2ed0dd2) (w 0x4c1c1433d80d6 0x12a42328c888707 0x11602284e49367 0x62e070818b0d81)) (q (w 0x280c4dac3210e19 0x27462688c2c938f 0x116a4e9c0d71045 0x39824fdc3fb0876) (w 0x249c0c580c910d6 0x62e069806b02ca 0x194c3ad879d1261 0x94e16182530d76))) (q (q (w 0x1a7a35dcc5301fd 0x7842f8468b8d16 0x235c34541e18596 0x14a430e42cb846a) (w 0x131421e86290c36 0xa4614880368a53 0x279a345c4c71119 0xbb455548d78ba2)) (q (w 0x24c656f89d8924f 0x2c1a152c2e70549 0xdc1468241145a 0x279e3f5862901ae) (w 0x28ac03d871f0501 0x28b40798c671c22 0x14d43f588d5158e 0x20ca38fc1410482)))))) (q (q (q (q (q (w 0x4a454c4a0f8c5a 0x167c6a282150f5e 0x30f4302860308be 0x1fac3c3824304aa) (w 0x2a6212ac53b0b9a 0x28e4733459f8e32 0x85467247878f5e 0x167c2d381290bf6)) (q (w 0x9542ef87870e32 0x1fac382804b0a56 0x10a421585350676 0x1c1c21685e9141e) (w 0x13c07787110ea6 0x10a6605803684ab 0x10ae3d78a391719 0x26bc4118b811501))) (q (q (w 0x10b641a85d101ae 0x37ca0d5c04d0355 0x37d4207452b959e 0x14d412b80ac881f) (w 0x1b2c4e24257887a 0x23a41e189a08bf7 0x136c6fd44d589aa 0x97612e80368f0f)) (q (w 0x104a4d0c4db165d 0x132463744138b72 0x13da264c4fb09fa 0xf7c6378df3097e) (w 0xf7225fc8c70992 0x1c20c9c1910326 0x1c12264c0b71532 0x1fc53980af008e)))) (q (q (q (w 0x1c1426444f78096 0x29c438844c98096 0xac409e44fd8f06 0x244023804f016e) (w 0xcc447b8e028563 0x1fa403d8bef1762 0x337c0fd43318282 0x88c15c831283f7)) (q (w 0xac426449c598e2 0xc4c17282170282 0x14d44e28a5b061a 0x1ebc23a87cd08da) (w 0xf4436886ad07b6 0xac6231882d08e2 0x28e2264c4c31645 0x20cc072841b028a))) (q (q (w 0x2324e2c5351056 0xc04655861d18de 0xf8c1fb408d899a 0x162c678861887ef) (w 0x28564b4869e9423 0xef41b885d30a89 0x19b437f876319ea 0x11b421984ff1a5e)) (q (w 0x33d45288afa877b 0x1b8433687630a46 0x20bc2d983c0942f 0x64c50b892f13fe) (w 0x10cc1de82c70572 0x207c414894301aa 0x20ac4168ca50a76 0xdc236860b0a6a))))) (q (q (q (q (w 0x20be313882313a6 0x141c06a8c7506f9 0x34ea1bec92f11ca 0x15143ad82b30a66) (w 0x20c116856d0e46 0x2c7c5a585d307e2 0x1bdc2538a8f1bee 0xf6c3d7837d0e92)) (q (w 0x250c27f84330b8e 0x14d441587eb105a 0x274c236860b0832 0xfc631383851046) (w 0x20a22e3c4d91321 0xfc61f8875b8a76 0x14d41f884d9184d 0xfec1cd43f186e6))) (q (q (w 0x27fe4e9843b1323 0x149467a85230329 0x19b437f876306ca 0x250c1be8cb90dc2) (w 0x20b429d882909fe 0x1a2441185351056 0x12ac57c84b106e2 0x20b4411846d017a)) (q (w 0xe144c885351056 0x245a0cac3f1106a 0x12844728765073e 0x2b0430887a30f4a) (w 0x17444c682c70572 0x237c153437d88da 0x12c44f2837d05ca 0x208c23680bd0956)))) (q (q (q (w 0x27fc01b81950876 0x20cc41683f1106a 0x6561c285351056 0x239c02a8d25144d) (w 0x1fac0728169106a 0x1f3401b85351056 0xfc6146871e873f 0x1ebc040839f103e)) (q (w 0x1f341e783411832 0x14d4415875709d2 0x207a1cfc825006e 0x128606d80e50a42) (w 0x19d44758d6104d9 0x20b41cf87530e8e 0xdc1c284a11916 0x9b641285351056))) (q (q (w 0x1e8418682e51c2d 0x50451c439f92ea 0x26f441481150836 0xe7c24d86270a76) (w 0x20ac25084af0fd6 0x9b42538a810a6a 0x65441280371066 0x224530897a822b)) (q (w 0x37dc4de8b3503b2 0x20941c287eb0c4e 0x2a04253849b032a 0x454146881f04da) (w 0x2260ca80371066 0x379431381d9162d 0x2244ba830d05ca 0x1b4408a828d103e)))))))) (q (q (q (q (q (q (q (w 0x9b42538a81095a 0x1fac41684a11916 0xe140ca8037104a 0x330462e40899066) (w 0x128464580ff03d2 0x1b7c37188eb0c7e 0x20cc41680370112 0x20ac0ca8825070a)) (q (w 0x314c32640898a6a 0x109c596870d0be6 0xd041c2882d03d2 0x34c5de41159982) (w 0xe14416826d86e2 0x234c1e8841c873f 0x20ac1618115073e 0x118c1fa41158a6a))) (q (q (w 0x148e2568d76883b 0x148c386826d0d75 0x1e743cd86751266 0xe144168cc1022a) (w 0x14d44158341083a 0xe7c3e980fe822b 0x23ac33a87470a46 0xd0420e81150e66)) (q (w 0x14d44158385105a 0x65441288330112 0x1ccc33a86ba8113 0x32c72c829f084a) (w 0x1284645892101aa 0x20ac1c2882d1436 0x20cc23683ef0a6a 0x65441280891046)))) (q (q (q (w 0x45651e80368113 0x656419824b0eb5 0xa341208a2d1991 0x3dc290426d8c4e) (w 0x32ac2738df2853f 0x14862e5882e873f 0x2f425889e506f9 0x11b441a82a71692)) (q (w 0x2f641685351056 0x10cc50b82b90325 0x250c49c80d5077a 0x171c29d81d91052) (w 0x2f430586270a42 0x20b450d829f103e 0x11b429a882b0fd6 0x2f641181951066))) (q (q (w 0x64e1bd84cf1771 0x114c0cac4d71be5 0xc4058842a853f 0x36c0778711005a) (w 0xa7c3e48cdb184e 0xc7404484df0a6a 0x2c605e8b811452 0x20d205ec6631069)) (q (w 0x91401b429f89b6 0xdf662a89d4848b 0x20ac1a084a10ff9 0xdf21dec0370a6a) (w 0xd041de84a70586 0x2c4412883308be 0x10ce25385351056 0x17146a5851518c1))))) (q (q (q (q (w 0x114e20885c1082e 0xa3440f8169053d 0x10441fe8df308a6 0xa7e01b85351056) (w 0x1e0441a82e5073d 0xa342e4881f02d2 0x114e01b85351056 0xac4097813300a5)) (q (w 0xb3c4b4812309fa 0x1c7c556881f034e 0x14d441587eb0282 0xf3c23a87cd094e) (w 0x1ba4365874708a6 0x28e439988eb017e 0x1c3402a806118a6 0x11c453c88e7084e))) (q (q (w 0xd0448881e908ea 0x1284645829f077a 0x14d4415882d006e 0x239a030c407094e) (w 0x14241b840bf8fa6 0x37c48880d3060a 0x10741be8471017e 0x3f4097c2c30682)) (q (w 0x10741be8471017e 0x14d4415882d0682 0x26ba099c2c3094e 0x1820d3c5d308c6) (w 0x22441984330266 0x3192030c0b1104a 0x208c29a882b0f0e 0x2094044883300c2)))) (q (q (q (w 0xd2441d40618162 0x118c1d941338ffa 0x37cc1d3882d08e2 0x1f3423688231012) (w 0x36e44c4429f88ea 0x23442d981e08563 0x1b8447586b711e6 0x2a6463341e18dbe)) (q (w 0x50404b83e115da 0xc4c10b821f0f5e 0x1b4453281d903c2 0x118c3f5882d074e) (w 0x174423a87cd08e2 0x78629a882b0562 0x2fc51c80db13e9 0x7846f98109025e))) (q (q (w 0x2a0415882e5054e 0x118c416829f106a 0xd0423a87cd08e2 0x2fe41285351056) (w 0x239c40f83f11471 0xd0441a8a810462 0x4be41285351056 0xf3c0a08d251cb9)) (q (w 0x239c53c80551472 0x6aa0f0c3410fd6 0x1ec03f83bf18ce 0x85c4d080af016e) (w 0x1ba4186831305ca 0x1546298cc10e66 0x25c29a882b0fd6 0x14d44158341145e)))))) (q (q (q (q (q (w 0xd0451c8a2e815f 0x2c441285351056 0xa7c0a080ae853f 0x20246f981e109c2) (w 0x12840f4870d025e 0x20ac41680bf006e 0x209403080890a6a 0x1f3423884630162)) (q (w 0x20cc236882308ea 0x1384531829e815f 0x37cc0fb81e1166a 0x4bc0f488090cd2) (w 0xb1c15c80370942 0x20b405782b30586 0x22429a882b0fd6 0x118c22f80b1104a))) (q (q (w 0x208c23a87cd08e2 0xc3a057c83308da 0xd046a288291286 0x20b467c84ad0a76) (w 0x208c22485351056 0x26f40a0811e817f 0x286c05f86270f5e 0x5a441a88091046)) (q (w 0x42429a882b0fd6 0x178430f40bf904a 0x248417e8af31502 0xa3412084a1107e) (w 0x20943f583ef1436 0x4bc3f78822825f 0x10b205fc0bf103e 0x122454083bd0586)))) (q (q (q (w 0x2fc22088251012 0x32aa05fc4df1be6 0x744172812f8c4e 0x2fc1618663106a) (w 0x2c441280610112 0x4ba0f0c833015e 0x20d40f0881f0602 0x22405f82c30cc6)) (q (w 0x20944198061015e 0x50461841e18162 0x9843d781e503d6 0x245440f85bb07b2) (w 0x9b430b89bd05ca 0x20b42c48627025e 0x2a0409941e58fd6 0x78401b84a103ca))) (q (q (w 0x14d44158089017e 0x20cc058882500c2 0xb9412c40bf815e 0x1624313812f0c2e) (w 0x4ce4128c5f1502 0xd040f0c96b0619 0x9b430d881f05ca 0x20ac3f585e10c4e)) (q (w 0x4cc6f980bd0a6a 0x4ce01b88250942 0x175435088ef1429 0x207c0ec86df0b5a) (w 0xc0448a830d13c2 0x20b4313839f05ca 0x2f429a882b0fd6 0x25d43e688250266))))) (q (q (q (q (w 0x2c403080af017e 0xda030c8330112 0xc0427340898b02 0x20458d82d2815f) (w 0x331c5c88d2312c2 0x5143fc83e90c62 0xda05ec10f189a 0x5d401b40bf85aa)) (q (w 0x5be0b780368267 0xda0bac25f006d 0x236c01b41e591b2 0x97e146803684b3) (w 0xda130c261006d 0x5c401b426384c6 0x906120803682e3 0xda121c243006d))) (q (q (w 0x5dc01b417382e6 0x5e60bc803682ef 0x5ea136c24d052d 0x9340c0417b849a) (w 0xa3612682de8303 0xda14bc24d05b9 0xb5c01b429f85b2 0xb564b280368563)) (q (w 0xda16bc701006d 0xb3c01b42d9946a 0xb7646a8036859f 0xda16fca2d006d) (w 0x26a401b430f9526 0xdf657880368693 0xda12dc25b006d 0x2a9401b40c5818a)))) (q (q (q (w 0xece6218036873f 0xda0e4c1c9006d 0x2f8401b43bd937a 0xf665278036877f) (w 0xda0a9c153006d 0x191c01b43f18c7a 0x10ce4db8036885b 0xda229cd25006d)) (q (w 0x2dbc01b44a190ca 0x1456470803689fb 0xda290c977006d 0x934518452391fe) (w 0x172659a80368b03 0xda2e9c951006d 0x145c01b432b8656 0x18f669880368a2f))) (q (q (w 0xda323cce5006d 0x9ac01b464d8d7a 0x1a86652803684d7 0xaa21afc24d06bd) (w 0x17e401b424d849a 0x15ce2b980368553 0xda2fcca23006d 0x352c01b44a5894a)) (q (w 0xc0e18180368d6f 0xda08fc11f006d 0x192401b45c58b8a 0xde12a80368c93) (w 0x237212acb5d1109 0xd0e2e886110686 0x184607980ed0e81 0x1aee12a8005111d))))))) (q (q (q (q (q (q (w 0x90e2f182430b85 0x103e21c83fb081d 0xb3a2e1c2b9102d 0x1ffa08fc11f0276) (w 0x1b7c37188eb0c7e 0xc347418a648277 0x12bc368870d0276 0x29922f1c47308ca)) (q (w 0x12141868e83188e 0x2f7a2f1c5e30722 0x244c3a98b510712 0x3a0c3358675090a) (w 0x344c08844859c9e 0x117c20c8c6d035a 0x23343ab88cb09ca 0x326c33a84850ea6))) (q (q (w 0x4ee06388bf0276 0x2472242c5ab1a81 0x1e3a35ec47b0896 0x11a44ca47018442) (w 0x1d6e0a18d6a8e3f 0x185a0edc1df03b5 0x30d23c3c5e1099e 0x17c43e0847108c6)) (q (w 0x11823d0c5d10be6 0x30044954461800a 0x2d123d7c32311ca 0x1be2160c2350582) (w 0x1f4e1768b450b5a 0xd144dd89f306cd 0x1bc603586f10c86 0x1bc43e782371795)))) (q (q (q (w 0x1e8211bc0d30192 0x1b7c370891311e6 0x29ac1c9855e8de3 0x31c22afc2c30be6) (w 0x24cc42247a193ca 0x157c3cb879b1332 0x1f3c5fa86a50ee6 0x8dc0af86f11c9e)) (q (w 0x8de16185d100d6 0x26ea2afc18d13d1 0x3243338bed0ec2 0x5940e58a6701a6) (w 0x157c06b86f1846e 0x2fcc334455f9122 0x16b46748cd68f37 0x1ff617687f99386))) (q (q (w 0x116a3ffc18d1a01 0x3a0c0df481787fe 0x29520dfc30d1c9e 0xff41c14245848a) (w 0x13c2ce438387fe 0xff60638c9a809f 0x1afc749459d8c7e 0x19c434a89ba905f)) (q (w 0x9aa417c82f060a 0x231c6f9426b84be 0x20fe3158ca09077 0x98241dca091075) (w 0x982422c0bf0266 0x27f40cb486582ee 0x114c03d8c30832f 0x234e5988ce691a3))))) (q (q (q (q (w 0x2ea20cac4d10329 0x33c3e648d58936 0x135c56c841091b3 0x20c421d83fb015a) (w 0xfec1cd819491b7 0x2ca0cac8310876 0xdc21586e91b5a 0x28a418e8031005a)) (q (w 0x207c1498827106a 0x123c59484d50e22 0x283c07780f70356 0x309c5c0870501b6) (w 0x12c0ca8cd90862 0x10ec1fd853511b6 0x95a016c5e91062 0x18a40ac85290252))) (q (q (w 0x2c44138835098a 0x207a018c831005a 0xc44198a690d36 0x2e04248897508be) (w 0xb441880b1104e 0xf8c1c18410805b 0x18cc21f8b2309e6 0x29a440f40319062)) (q (w 0x12443e680cf0d42 0x10fc319803108be 0x124401840379062 0xde2f4803712ea) (w 0x14ec40f89c51051 0x17a40168825011a 0x20c441a843f0c52 0xdc41a8629097e)))) (q (q (q (w 0xc201bc831087e 0x20c401b8127091e 0x1845af88248063 0xc4413802d1062) (w 0xde29d88308063 0x23601688250222 0xc425382311069 0x20cc0168825103e)) (q (w 0x209c01884cd011a 0xb6418808d00c2 0x132c41d814311b1 0x10fc018802d0d42) (w 0x20c40468061104e 0x23403088270c66 0xfa474e402d9062 0xb449f88228063))) (q (q (w 0x17842008454811b 0x65601689d28163 0x10f45598b0d06b1 0x2e640fc8cd68357) (w 0xe6e030883084af 0x6ae29a837b0355 0x7ee1d582c303f5 0x32bc2e382d31851)) (q (w 0x20c43f5862700c2 0x31641ad881e80c3 0x2d2c0ca829f0112 0x25b4392893312de) (w 0x1d7c3aa875d0cea 0x208c4a1882d0a1e 0x20a427f839b005a 0x20c429a882b006e)))))) (q (q (q (q (q (w 0x33d462c8370832b 0x1d7c3ae86751266 0x180c2dd826086f7 0x2d241bd878d0aae) (w 0xb641d3881f054e 0x72414f84fd1be6 0x18b40168823105a 0x20ac01b88290736)) (q (w 0x18441a88310a6a 0x654030c0d702ba 0x38120cac02d1046 0x65437f88e500c2) (w 0x208c41885351056 0xdc414802d1286 0x50c3ad852a80c3 0x10f40d58633098e))) (q (q (w 0x1864188061104e 0x25bc0658c531bbd 0x1c0c3b3840b06ca 0x1184395872f125e) (w 0x6561a084ff07de 0xdc434683811b51 0x174425984b50a72 0x32dc40f89e7106a)) (q (w 0x65464784210e7e 0x118441689430682 0x14d441584ff07de 0x209401688231062) (w 0xde01b882900c2 0x28ec01b839b104d 0xb6046802d00c2 0x149a01bc49312bd)))) (q (q (q (w 0x2cec45540619806 0x1f54738830c811b 0x19ac67387b5017a 0x220407286cd0dbe) (w 0x2aa444440bd800a 0x64405e82e505da 0x141a08737101a 0x14340ae83be800b)) (q (w 0x39c205ec26f0b62 0xc344e08b9900b6 0x19cc36f87ab01fe 0x39436488ef0d96) (w 0x2df4738405b85da 0x244c18689c10e1e 0x1d7c3aa86e90cea 0x2f407282ed04e6))) (q (q (w 0x23343f182ed00b6 0x145407288bf115e 0x155c44a86050b9e 0x15042478c7f128a) (w 0x16e318854118da 0x2c9205ec54118d9 0x18f446641958522 0x2f424781951026)) (q (w 0x18f2137c30d05da 0x15fa153c813091e 0x21d43e98b5b096a 0x7dc15388cd05da) (w 0xacc0ca88130692 0x2f447588ef01ca 0x1b7c01c88150ef6 0x207201cc2b304de))))) (q (q (q (q (w 0xa7c01c87e3032a 0x34443c403980b6 0xe43eb8895032a 0x37da01cc05b053e) (w 0x16e318875917aa 0x109c3e184a70061 0x1b2433589cd19ce 0x23341768cfb0d9a)) (q (w 0x1f8c3188e5700b6 0x22e407280cf0682 0x123c2a088130a86 0xc42a088948063) (w 0x18bc00240318072 0x31b429a86bb106e 0x1812002c0390062 0x3112018c48f1622))) (q (q (w 0x3124486839d197a 0x2254317843f0ff6 0x1aea01cc48f0222 0x31b418f85351a86) (w 0x16002802d0072 0xb4037806d10e5 0x3e40d08e508073 0x1a6034877e80b7)) (q (w 0x2f606e80e10c6d 0x120cacb3910a1 0x5141a5426f8a76 0x1a446cb82210f6e) (w 0x97c01882b30f12 0x1ac592843f091e 0xb429d888d063e 0x18b413788530a82)))) (q (q (q (w 0x26ec3b08bcc8063 0x223c27f82650cce 0x324069888d0a6a 0x14ec00181ad1afa) (w 0x199a137c0311116 0x9bc429403d807a 0xc0d68d7d0176 0x14ec44680311116)) (q (w 0x320a05dc535111e 0x299c10e866d1b7e 0x34c05d86c11ade 0x223429a888f1122) (w 0x6b429d80031afa 0x2ee018888b00d6 0x1a64069867914d9 0x18242ab850d0ebe))) (q (q (w 0x2ec15982b5057e 0x1ac06787d7093a 0xc27f88371afa 0x223c448853b111a) (w 0xc4445862d0a6a 0x26ec3844031835a 0xb205dc6e90d32 0xc6018826f8a82)) (q (w 0x5cc01642a7912a 0xaae1558b7082e7 0x118216cc185128d 0x318c2e441b38366) (w 0x169a1a5caad08a6 0x135c4e8437b8ace 0xba410e86a48703 0x393c6db830d0626))))))))) (q (q (q (q (q (q (q (q (w 0xe76617890e8737 0x4aa210c535111d 0x2bfa095c4db0fd2 0xfc446442b84be) (w 0xdae1b584b688ab 0x301a249cd611405 0xf1404a82670102 0xf16048813484cf)) (q (w 0xe8201bc631006d 0x127442643a18bb6 0x12fe29d8872896f 0x204a26ac62b19dd) (w 0x1bfc73a450f8a82 0x69e66f81a68a4f 0xce418a89fb1025 0x97c35a43398e82))) (q (q (w 0x1bfc3f988e51022 0x14d43a88e751a86 0xce43898315063a 0xc54409826f10e6) (w 0x2fba18ac8730a76 0xc20380cf0f96 0x56c20c8d1b0ef2 0x4443a04339862a)) (q (w 0xb419c831502b6 0x4440aa871a8223 0x21b2088c50f0e6a 0x297437d84eb0956) (w 0x13fc06783db1832 0xdfc1b4878a82ab 0x1cd4088837506f2 0x1d041b7887282b7)))) (q (q (q (w 0xc54088831902b6 0x1de219ccaaf02b7 0x13b43bc43698006 0xc5c2a0802d0006) (w 0x1cd41bf879f0632 0x1184088837906ea 0x44619c815b0e36 0xe020adc0f70c21)) (q (w 0x275c2304317898e 0xdbe29a8c268673 0x1182156c62b0559 0x335423043758dee) (w 0xdfe315879286f3 0x22b21c0c00b0b3d 0x15ec17944ed8a8e 0x143e2a38c3485e7))) (q (q (w 0x1422288c2ed0a21 0x255c2304509895a 0xc0e00a83028a53 0x385212bc1fd04ad) (w 0x11b4363452b895e 0x151e2e889de8a83 0x234208fc141023d 0x77c61a459f8016)) (q (w 0x94611082508c07 0x2d343c685eb049d 0x6c401680e909fe 0x23439787670e06) (w 0x1cac4728e050a0a 0xc8c23083ef0e7e 0x3a6114802c811b 0xb20d8c22b0059))))) (q (q (q (q (w 0x14f4016416f82de 0x8ae29b802c8453 0xb2117c22f0059 0x1bc0164225844a) (w 0x1b6036802c80df 0xb20b8c1710059 0x66c016424f9c6e 0x67e0cf802c8337)) (q (w 0xb20cec19d0059 0x70401642918522 0x6a60d681a8805b 0x5ea0bfc1ad02fd) (w 0x6b40c0417b835a 0x1ce0d680728303 0x9b2038c1ad00e1 0x6b414941c1835a))) (q (q (w 0x12fc0888872835b 0x9b626c8bac8223 0x29a2149c26f10e5 0xc5451445378586) (w 0x21cc06b871b0a7b 0x6424884168c0b 0x2b845424019862a 0x6421f88728c23)) (q (w 0x36fc2ac82528033 0x21ac716850906e2 0x20bc1a0806b083a 0x1c4c0b280d30192) (w 0x18143a086dd0a76 0x1d4408880190ef2 0x23d200cc26f0a6a 0x37941ea84710aba)))) (q (q (q (w 0x7a4182864306e2 0x94e06980c90782 0x66557801910e5 0xc8c0468ad50b1d) (w 0x90412f853b0e26 0xd0400c8d430e86 0x232302c5350ea2 0x1814137462f81ca)) (q (w 0x2e241c38e588c0b 0x1ccc3a981b3191e 0x2a5406580d50e4e 0x39464583ef0d26) (w 0x18f66a1826e8c6f 0x82233cc5350ea2 0xf544b68b79095e 0x26b4326899d0cd6))) (q (q (w 0x1ad420e85090632 0x1de41208111062a 0xd0429d871317c6 0x97c03585350ea2) (w 0x1d0c13786050e36 0x181643980190cf2 0x21cc12f880b06d1 0xa4c30287410032)) (q (w 0x14f43a04369897e 0x1ca229ec8730c0a 0xc8c2c7833b087a 0xc3bc853d0e36) (w 0x1c4c00c86050e82 0xda43a1818d097e 0xa4c43985350ea2 0x8842a0864a8c0b)))))) (q (q (q (q (q (w 0x1bac522866d060e 0xcfc30280ff10ce 0x14f438d83230b1e 0xda43a1818d00d6) (w 0x1d4414984bf0e26 0x44436e88730a6a 0xa4e1ff8abe8223 0x1ec11781471601)) (q (w 0xc041e58c7686d3 0x44225fc0f71a1e 0x16ec422453d833a 0x4b405f8e348a83) (w 0x22fa096c129122a 0x15e448b46059292 0x6c411281d68cf3 0x1a363118de88363))) (q (q (w 0x5c009800d0221 0x9dc56781ab001b 0x132200bc43d0c66 0x131c43c4277887a) (w 0x1ad61fd8ae28993 0x258a360c0910351 0x3fc0dc80db0306 0xd9c38386750d32)) (q (w 0x33406383050de6 0x10541ff8319006a 0x101c0ae817b0482 0x1ac1a088130a0a) (w 0x225445c8d4310be 0x10fc246832f0d6a 0x5ec2de851882f7 0xe9404080830fc6)))) (q (q (q (w 0x10fc246832f00fa 0x9c226408387ca 0x330455381bd031e 0x1ac1a0872d1356) (w 0x20a0bdc9991cea 0xd404740838aca 0x21c32c82930222 0x31ec57087e30d46)) (q (w 0xa6410180371196 0x22fc54883110566 0x29405583af0442 0xf8c2b283a500ee) (w 0x8840bd86e30cb6 0x101c03580830f86 0x1ad444a88b90a0a 0x8a421f848d065e))) (q (q (w 0x1adc20a40378a62 0xb942df88e28107 0x14bc06d8287050a 0x21e48988eb033e) (w 0x1f22047c4d9097d 0x9c4137419f89b2 0x2b2442a83331136 0x336454f80ef01ee)) (q (w 0x14d444e880109b2 0x6f60cf80db07f6 0x141422d812d025d 0x126c616819f1002) (w 0x64c1fd81bd0822 0x3bc088412d8a6a 0x67c096889b0666 0x30b4474834f153e))))) (q (q (q (q (w 0x14d40c984110936 0x105a077c3fb1146 0x187a096c49b065e 0x2dc42bb85b117b2) (w 0x634477896d0542 0x6f662d8c68833f 0x442101c333153d 0xb72138cabb190a)) (q (w 0x6b41374293880a 0x1c22d429998ae 0x6f2150c53b07f6 0x82c0d441bd87f6) (w 0x9240788a010506 0x24a4124853c8417 0x398c0884249925a 0x4e409e8105020e))) (q (q (w 0x5ce0b984328633 0x87461f8de50aa9 0xe962d485f0869f 0x5bc6c88e1104b1) (w 0x1021d7c80102e2 0x15ec589404180da 0x330462943e585de 0xee61dc879887ff)) (q (w 0x28421e3c3c7086d 0xe843008349072e 0x161a1cbc5db0ad2 0x126c5f743a186b2) (w 0xee41e344059bea 0x10ce261884e878f 0x1e320a7c14f1991 0x34240d8444d91ca)))) (q (q (q (w 0xee421744bf8b4e 0x131468f8d0a8a5f 0x22ec6a188608a7b 0x15961ef800c8aab) (w 0x1b022c3c8c70019 0xd742c345b1812a 0x321aec439159e 0xb5a2c3ca090996)) (q (w 0x3e425245bf82de 0x16fa252c24f033a 0xdc2158c24f0562 0x13dc48a45bf9b6e) (w 0x33b45eb842e8bb7 0x180630d861d0b72 0x9820fac28d03e9 0xfdc006428d8b82))) (q (q (w 0x20fc273800c8c3f 0x25c00644e78c56 0x1ad60ce8e6a8cb7 0x34267848b029d) (w 0x188c251868d047e 0x2c0088110829f 0x79c016400b802a 0xf8c006401184fe)) (q (w 0xe5c3c3800c802b 0x2e2016c4a30c46 0x3a60a0807f01d2 0x73417f8e7b0185) (w 0x79e10681a88187 0x16ec49485c10369 0x75a0dac1c501ee 0x2c0c130427f8486))))))) (q (q (q (q (q (q (w 0x122e05f8864872f 0xa7c0bb85711465 0x3f433f8d668947 0x47a05ecc09017a) (w 0x79a07ec4d30212 0x120c30f40498092 0x79e262862b0c4a 0x20fc30d85e10019)) (q (w 0x2e52241c4c50c56 0x162c1a442bb8576 0x1ae2016c973005a 0xe9437d44cf8586) (w 0xb2a1d2c66909da 0xbac17386530d96 0x1176161845c8597 0x322b8c0670d51))) (q (q (w 0x41400c4487890e 0x204036806f0242 0x661178d050936 0x3408880810081) (w 0x13421b40418662 0x504020404d9a2e 0x416165845c8083 0x30ea090c5e112f9)) (q (w 0x6d40d442cb89ee 0x24a42dd80510186 0xc0407b8c3b038a 0x14042b9827e80a3) (w 0x12c04a8df5001a 0xfec21b813d0796 0x167c19840c38016 0x176c06141b58282)))) (q (q (q (w 0x4441a980f5086e 0xfec2298141036a 0x30e0058809018a 0x2da0dacdf517dd) (w 0x2de0a08d050cb6 0x15342a48ccd0425 0x9fe1f0800c838b 0xcc61178d05016e)) (q (w 0x135c08c876f0019 0xbf404a85a1026a 0x50407b82d305b6 0x2b1208cc00b137e) (w 0xf8404b815709ae 0xb6e005814101ee 0x12ac1ea839b06e1 0xe6e08383c886a7))) (q (q (w 0x84600584d90421 0x1ec03f89150631 0x50419843cb8016 0x1eac0fc85fa8663) (w 0x12c42be861501d6 0x15e468144f785da 0x1bea280c4b107a2 0x1d4c3b587ab182a)) (q (w 0x30743ac85ae8a9b 0x34c35545738016 0xc4460c82bf0afb 0x3743748933061a) (w 0x7b41ce87ab0f52 0xbb425585d712e2 0x290a0f6c2350782 0x25a45a78dd30ae2))))) (q (q (q (q (w 0x194c4f889330622 0x1d7c3ae86e90d96 0x219a2c5c23517b6 0x22ba2cfce391a9a) (w 0xe3c1c9858b0452 0x22e428081ed10da 0xbb445f810f0bd2 0x35c4428573119a)) (q (w 0x36dc4ed41ed88be 0xf4427b873d09d2 0xbb4436847f0962 0xafc0fc857c8727) (w 0x24cc18683111832 0x1ea406e80e10dd2 0x25c41ce89a30f56 0xbb411a84ab0bae))) (q (q (w 0x30cc1a6859e873b 0xd364df8b770f16 0xe4c1c2838f07aa 0x43c2f481ed073a) (w 0x15cc46683fb117e 0x7b606b888508be 0x8619f86790041 0x841c9c22b1171)) (q (w 0x1d1c3a5896d1332 0xf4439d84e90dde 0x22fc436847f0962 0x8bc16d80408043) (w 0xf6c60b4041918a 0x1041cec7c31c72 0x233422484ab08ff 0x22ba224c8850ae6)))) (q (q (q (w 0x25b43a68bb102aa 0x1bfc37e870311ca 0x1f0c60f82690222 0x23140208b770f16) (w 0xfec45f85e9137e 0x5564428573119a 0x22e2134c1fd1535 0xe3c1ea8155069a)) (q (w 0x217c2248021070a 0xfec08785e903da 0x35c4428573119a 0x1f8a010c26f08be) (w 0x7b60108155819e 0x7b45c080211b15 0x1c2c37f402188be 0x13fc63583610bd6))) (q (q (w 0xf4419f81b5115e 0x1c341fc831d074e 0x34c501830517de 0x8d41e088090192) (w 0x11c445f841910be 0x22e43f1888508c6 0x84465846d08ea 0xe9c1d041ed88be)) (q (w 0x3243338a8f006a 0x1d3467380d31832 0xd8c38387030cea 0x38e41ed8bef063a) (w 0x12c09e81410f86 0xc0407b8c3b0676 0x22fc26f841909b2 0x7b413288cd07f6)))))) (q (q (q (q (q (w 0x22143f1846308e2 0x232c2368475119a 0x7b6115845f0042 0x249c28080d30c25) (w 0x134423f436185da 0x1c3c29243a1894e 0x25b431f8a0309fe 0x1b7c371870d0a1e)) (q (w 0xe340ec80d30192 0xb947088d210a02 0xfe600585d10586 0x280c1dc803506b1) (w 0x34c064870d0aae 0x17441618501071a 0x1d34570879a8893 0x1bf438186e91226))) (q (q (w 0x2fbc18e83630e0e 0xf6c22482e905de 0x5040d887c31c72 0xfe409f813d020e) (w 0xe8421b833b0096 0x22e41b0885f01ee 0x2c2e883fb117e 0x23c406986b086c3)) (q (w 0xd821d0c2ed124e 0x182c31a83618456 0x11c426f845f03da 0x221423a87e308c6) (w 0x8601088cb08da 0x2cc44fe86770205 0x374011819111de 0x2aac0be8a6f0dbe)))) (q (q (q (w 0x8e16182351a42 0x142010c26f0041 0x21aa028c00b09b2 0x1e741d280dd82be) (w 0xbac17387530ed6 0x22e40c68a6f020a 0x217c0c588af0a62 0x1ac1fd82c300a2)) (q (w 0x22ba081c8bf0382 0x1c3c0888a7f1762 0x299c0648667006a 0x10644d5863f01a6) (w 0x393c10e87a0820b 0x1d2c5fa83130f9e 0x217c46281050dc6 0xb0c08188cd0742))) (q (q (w 0x40e44287e3117e 0xa542dc804d1cd5 0xc0407b812f0c36 0x21f2026c6270a6a) (w 0x6540c5817d8a76 0x22044448b3d009a 0x117c5c085e908da 0x7b41d086f083db)) (q (w 0x10645c082551102 0x11d423884630206 0x40e22f802108da 0x2e0a0f6c4d71741) (w 0xe740a0808107ce 0x1f8c5bb82958016 0x117c08188cb094e 0xe960058c1c8743))))) (q (q (q (q (w 0xe7461982950019 0xe3c1a64295937e 0x1384258886d070a 0xe9446682950956) (w 0x22fc22f88b90742 0x40c46583fb080e 0x1ba438442958fc6 0x232c22f8572869b)) (q (w 0x11c03843f98206 0xf842c680b7079a 0x6d45d88227013a 0x11e00589bf1c1e) (w 0x16840b28be710bd 0x11c18e81cd115e 0x11e0058bef1c1e 0x1f8c465845f073a))) (q (q (w 0x40c14a83a100d6 0x11c3e141b58042 0x12c4436838f04a2 0xfe446681b50956) (w 0x8422f806b0742 0x101c08188cb117e 0x11e06782950fc6 0x11c0dac0d71109)) (q (w 0x2e0406b8254808f 0x2222128c04708be 0x8465c088870422 0x182460c81190f69) (w 0x321c43685570956 0x1d4c3af854d14ba 0x32474580bb10a2 0x221c440810f08be)))) (q (q (q (w 0x35d410884ff02ca 0x2e040be845f1702 0x40c023825108be 0x2e044fb40218042) (w 0x86023802108be 0x6b4023c4d90099 0x8606b8020809b 0xea2081c3991139)) (q (w 0x18cc0d5800d07c6 0x2e0443d843d04ee 0x560d5801482fb 0x35c010845f02f9) (w 0x14d4007820a8423 0x134416585a0801f 0x82e00581410802 0x341f184c909e5))) (q (q (w 0x106413b86330356 0x9465c0887b087a 0x13142798b230029 0x94200ac43d0c52) (w 0x844010845f0b02 0x10e41fd8a5e8423 0x84401088a3110a 0x1d6c710800c8043)) (q (w 0x84631884c70286 0x32010c0d70041 0x50c156862b0eb6 0x3213bc0b104a3) (w 0x18c41fb87f10866 0x344078192852b 0xab626a87ed07c6 0x95443e8d9510a1)))))))) (q (q (q (q (q (q (w 0xcfc1a2854e8597 0xf4449287c0871f 0x314c59880fe8733 0x1f0c71c88688743) (w 0x12f4261840e8753 0x126c244800c879b 0x7e41ea85be87ef 0xc344e084eb09c6)) (q (w 0x1b9c3a989d912e2 0x19cc33a88ef1226 0x34f20fcc2ed0cd6 0x2cc43738af91266) (w 0xbb45a2830d13ba 0xf546ec8e0e87f3 0x13ac27187c30956 0x2c45f8d4509ca))) (q (q (w 0x2df407081968803 0x244c4e08ce313b2 0x1d4c3a386e90d96 0xfe415f82b50802) (w 0x232c24e80d30192 0x8d445f80210a6e 0x103e24e8572832f 0x1d4c27281fb09d5)) (q (w 0x19cc33a88f30dce 0xf2c61841fb8cda 0x64037800d172e 0x8bc4048141016e) (w 0x13ac3e184a7079e 0x10ce0108d4509ca 0x27f426c8c111171 0x17cc17282eb0b9e)))) (q (q (q (w 0x23cc69b8d210576 0x1d4c3a486e90d96 0xb0c06980c90866 0x65c466840f1196) (w 0x8d445188bf0042 0x26fc0204197836a 0x339c01e83628893 0x1d4c3a586751332)) (q (w 0x1f0c71c8d4507b6 0x2fdc42f84190892 0x1224020403d893a 0xf541ed83610f86) (w 0x17444d789b10956 0xf446586350586 0x8430580d30192 0xf60cb885f1146))) (q (q (w 0xc4c15d8c8d1301 0x1d2437488f31a42 0x22fc01084330ea6 0x23340a788cb0586) (w 0x228c01e800b10be 0xf60aa81b5032e 0xad437389330801 0xfe452c8709057e)) (q (w 0x10645f823503f2 0x139427584e306a5 0x231408286e30e96 0x1274466804110be) (w 0x10645f8021081e 0x1e741e886e906a5 0x174458489b1135e 0x101400641058586))))) (q (q (q (q (w 0x62c61888af029f 0xf2c503885f0e32 0x233440484d900a2 0x36c3e18141020a) (w 0x7ec1618a67151a 0x22fc01080411196 0x3240e0800b07f6 0xf4451815501a6)) (q (w 0xb6c4fc800c807b 0xf601e81b48083 0x30ec2e080490511 0x2c0eb40498096) (w 0x14600589e28097 0xb3a0cbc00b05a5 0x2c17c41d78016 0xa26005834883f3))) (q (q (w 0xef215ac00b0851 0x2c1ec42bb8016 0xb3e0058452857f 0x3842169c00b0c89) (w 0x2c2e442f98016 0xd4e0058e228693 0x2bb21b0c00b1cad 0x2c11f43638016)) (q (w 0xef60058646847f 0x1682135c00b04d5 0x2c48a43d18016 0x10060058cc887b3) (w 0x171a1bfc00b06fd 0x2c08f44058016 0x103e0058e84823f 0x27aa1a5c00b0695)))) (q (q (q (w 0x2c18c44298016 0x9c600582708633 0x6c2008c00b0021 0x2c25f41b18016) (w 0x3f600580fc8867 0xf42005c00b0059 0xf3414a402d898e 0xf2224c439091e)) (q (w 0xf60aa81b512aa 0x6d607b80490279 0x95e0c482570375 0x21620dec0f70379) (w 0x32229c89d0d36 0xf3626183cd091a 0xbb4161845d1ab5 0x11fe06b887e88bb))) (q (q (w 0x22f442c85371175 0x22f408288ba8913 0x12f6082884a8937 0x1344105822d06c5) (w 0x15ec0c889308417 0x3241fc86431bfe 0x230c11a83c101a6 0x14d424488b110c2)) (q (w 0x25b41c7891687f3 0x1e441ea84ab0c1a 0x26344d7821310ae 0x14dc2e88b091362) (w 0x122420c83f90586 0x14dc42543f98a6a 0xa6415081bc8913 0x6f601e843b0a6a)))))) (q (q (q (q (q (w 0x33c3f282db10b9 0xd7c08286d31afe 0x10ec1fd802107f2 0x9bc29d81bd007a) (w 0x7ec5334105807a 0x2d5465a88cf01b6 0x41406787e710ba 0x9bc29d83fb0876)) (q (w 0xb2a082c021007a 0x6f63e282ed01ae 0x46416d84b70c11 0x351464387b50aae) (w 0x59405d87530ebe 0x35c6c580c910fa 0x14d40de835f08fe 0x414010826f0a76))) (q (q (w 0x12f208cc03d0c5a 0x106408c84890426 0x414010803d04de 0x1f72082c105152e) (w 0x1f62081c103019e 0x33c0a8803d16aa 0x5465f188548233 0x1a6c44d41bd835a)) (q (w 0x3245b98b2a8533 0x13fc53f88b70aa2 0x114c0de829902ca 0x84c34c86530e62) (w 0x2c2422e879d0f2e 0x1ac08c87f50586 0xf429a80210832 0x41401e826f0a76)))) (q (q (q (w 0xf4248817c8233 0x4644538a7d080e 0x13bc3ea4119820a 0x210421e80d7019e) (w 0x5343da417d8c5a 0x210421e863301ae 0x2c243ce86e91522 0x2a5c0be87f50586)) (q (w 0xf413781050232 0x13413741058042 0x337a026c6271652 0x277401186e111e6) (w 0x3243218de51a42 0x221c06982c3019e 0x8e11a83c11102 0x35c01181d90809))) (q (q (w 0x354c16540238f8a 0x13406b803d0c4e 0xf4082853b04de 0x46601e8105008e) (w 0x46423f80470045 0x41402686270a6a 0x7d2010c021007a 0x4c0c084950746)) (q (w 0x16542c48599000e 0x2ba42dc88fd09f2 0x6b41bf827b15fa 0x131430085cd03ce) (w 0x210421e81ab002a 0x134010853b04de 0xf408286270a6a 0x21640e188ba8027))))) (q (q (q (q (w 0x9f42d8813c8043 0xf6083804a8047 0x308a026cc07192d 0x7a42a74105806e) (w 0x12b42a741199222 0xf20a6c341083a 0x38ac43983c90126 0xf8404b81571532)) (q (w 0xdcc1ef846e807b 0x6063118a4082fb 0x2e46828e8715a5 0x5041e78039016e) (w 0x22bc27f83a913da 0x2c3c44a83410452 0xbdc12340b798da 0x8940d881970bbe))) (q (q (w 0x5a4257885f016e 0x333c20740b7912a 0x127405b88cd0eb2 0x153a05bc8cb18da) (w 0x198c1cc891108e2 0x5a616185d1095e 0x8d407282531555 0x22541a0841d0586)) (q (w 0x65e45c88bf0026 0xccc18a8e2b0d69 0x1e2c2c48a530826 0x23141808809025a) (w 0x1541988e388387 0x22bc25381c283cf 0x22541a0841b11ce 0x2214466880903ce)))) (w 0x4c22280b701ae 0x70e45180cf0fc6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1026874047126208553),(2,1139536065151549495),(4,125358822826131),(5,1148557008570081332),(6,14631420108),(7,9187446923794593243177),(8,472950223541218124266982146088),(9,1761333),(10,1148554809278431447),(11,1121520017173307552),(12,64382863780211486242545704),(14,18790662149),(16,76170812957720502415564841),(17,4665503911648129457602633107906601),(20,515044718533180521813973803150),(22,8302003207706040836241),(24,139104932773974),(27,1031448024290336973),(28,1116972981668618280),(30,41210895595382668150459099492113334417),(31,963825851366547497),(32,65289927277976610376171665),(34,4685968444013859799102),(35,140204444410039),(36,569519521387219274612482367529),(37,12483674284),(38,74961702841850857367634065),(39,896320791733747847),(40,140204578291884),(45,968374537145409671),(46,1477228511097069575),(47,1333121018260430853),(48,886432171481282662989432143895),(52,34087612235793),(54,79723788034088),(55,79723788017704),(56,75325540171817),(57,9664798761),(58,14021056788617746849869),(62,71334740884036637108084869),(65,8117526766917321523252),(67,1022608294705032899583736995880),(68,136901815623732),(70,463926292795531286),(71,9408807852129016610960),(73,71938096854073946101915783),(79,113260906021007),(86,1121518367436087494),(87,140754602909879),(88,1148541614736203933),(90,7674638256168252833927),(91,614083549375721403191218937896),(93,1072094461327085726066792497170),(94,89464200248023870398054423),(95,103915459944500),(96,1270064574820999191),(97,631418639230039637474256494644),(98,118208037281844),(110,562979093499682824),(115,139649050722388),(116,7674624743720103247912),(117,572017632124321840),(119,77077286114673363074130016),(126,1148538312039997492),(128,222656809328663),(129,1139537156407820341),(130,125909182619853),(133,9298010288047657279635),(136,9798992004),(137,175928102076445),(138,1121500773102043188),(140,262472608248019530693816524822),(141,547235391754325861582085693575),(143,9408839363031146307636),(144,77078282292897088674611406),(147,138555177050236),(149,77077249207642526774820997),(150,1031443076219510941),(151,140204444344510),(153,95118829854772),(157,119995037618713352267440157),(165,9187505487084369928276),(166,2535563674878206254928484383498246),(167,8449590688689537269917),(168,9187437916595270975542),(169,1121500773101920308),(170,16644276277),(171,7674624745370176069774),(172,1148541614467752086),(173,100615448461398),(176,562974695184465925),(180,314474552821523214706485682229),(181,10773132750418941878276),(182,10773348927599370608644),(183,95118829191208),(184,90718635196456),(185,1031425482018947112),(186,101167016476724),(187,125905692565556),(188,125905155432500),(189,127243242994126701935853609),(190,9445849982156702081181),(191,1026915284114505769),(192,1148557009845133495),(195,31133566412661804285370376),(197,4612163455516917801001),(201,1148544363515281623),(202,9298113876332685008950),(203,9150620957200219562037),(204,732949363068065805943653335046),(205,100617059360808),(206,100616522227752),(207,1022615550695096432278163087401),(210,1040435979809603719),(211,1711436584387829820),(212,1035923583015108649),(213,136904298946775),(214,101717039816745),(216,12483698728),(217,1531277205459083332),(218,69521425950588290358050857),(222,75263491403693978758324265),(223,6490685541978368007296442041704477),(224,136351857418281),(225,614085966083522876742899662870),(226,210015244607574),(228,1139547608680996916),(229,5699666615676201633167319077560356),(232,391847256468676661),(234,436900847075950640),(235,103915527053364),(237,1603336999258169389),(240,3210048754888265359382),(241,436899746087575560),(242,828757449729155124),(243,1117012564891729929),(244,53332153065494),(246,1031446924644491461),(248,1135037413527748797),(249,69219342092158518741434525),(252,140200551833772),(253,1265580221278158901),(255,262472608284899506942976294918),(257,1031443076353794181),(258,940940827135494306750597283869),(260,886403153092134329877170602060),(261,69521315270119998065131665),(264,9335065932174102028445),(265,7181353014),(274,11879702568),(276,1876008),(277,1892392),(279,11879456808),(280,572025878461734967),(283,2576175536713918188390177680302121),(284,436900843653201937),(286,314474552821451150514035548201),(287,1148557005885464733),(288,12282388532),(289,1148542163887808564),(290,959353042360229940),(292,9408668240538688847912),(293,563005485268770893),(294,76170443977821177584386101),(295,101717106917416),(296,9408852909568586104989),(298,14227914836),(299,945894399795930544750801002504),(300,855785096552300596),(301,1022420481855488052),(302,103366442500148),(303,136901614297140),(304,103366039732276),(305,103366442385460),(307,5030594717594445920247897218326673),(308,4095636594410358448172),(309,1148557009911996468),(310,1148536116775272598),(311,2039848),(312,534855084593230303423527796868),(314,1724912745834659862),(315,9408852909568586080413),(316,1013431976379195590),(319,119860794851473),(324,139100905914420),(325,633896634412146261481529671855),(326,116011094540340),(327,1477234009796354089),(328,136901613223976),(329,9187446939737511731252),(330,9335065933273747882199),(331,1135011022429847605),(334,572008833749540902),(335,139100905775156),(337,21104029996759813225657014609173094408),(338,1751958533391704108),(339,16980295766),(340,1157564209300963380),(341,11474338738489728098345),(342,1148541614803321047),(343,76774980719650129333895310),(344,1139511322648936488),(346,140204712845364),(349,9445881505702745448500),(350,34087612104721),(351,828760199649271860),(352,279253417023741974),(359,1148515222295814196),(360,1148548761762848891),(361,9335115471767049961629),(362,1139511873076699188),(363,846777897297674292),(364,2287643989510923296790),(365,968387731620339857),(366,136901479923764),(367,101167016550452),(368,123315045764145496264917068),(369,1720444885033271351),(376,15385156547615750807578),(377,4686022490508392587311),(378,1711436586065436741),(380,12819292332),(381,1148554809278390455),(385,77077212075463598836686900),(386,224851335888900),(391,9298019301845458190388),(395,122609976574048),(396,67102393526067036201074820),(397,15436906723),(399,1026938377012428841),(402,6652892820490043638813919140708358),(404,8153915791976446951432),(405,1148557009844887604),(408,981871040161447976),(410,116561924366468),(411,125358017388676),(412,572010484829167686),(414,20771337619647482799726182526844477462),(417,7748194943147759593633510526124094),(420,1148513574035103796),(421,77076695566629534834950196),(422,130870905923689030699073542),(423,122112945239815046927032358),(425,67102135280663800793243798),(426,126458200178887),(427,262460819782225059435908317188),(428,126457663250566),(429,84628718488138369597014071),(430,1153045214095122592),(432,1153060607593136285),(433,8191178622027387027601),(435,99143871148965503038455812),(436,8301741978034516303912),(437,12913153249393488019533),(439,1121518367436087502),(440,1837526928123871308),(442,1585320401457307733),(443,1144037465621446861),(444,1878068120661958733),(445,9445804948358646071469),(446,1031425481684066356),(447,1148541614467506348),(448,7674683292164526555269),(449,117112150016204),(452,193520556818509),(454,563017030878871612),(455,3911173663871168208949),(456,1445725305884565583),(457,16643833896),(458,125358352932996),(459,66497856856305024539598900),(460,4686022490508124471375),(461,7637807833260030664854),(462,74961518351890468571979870),(463,1032498819066385770107799896116),(464,1788082987385110532),(466,140204712902876),(468,1116971878935412806),(471,67706635124487806859509800),(472,180326282944580),(473,140204712501300),(476,1153051260872089776),(478,1153060607593136180),(479,9445872497403912028212),(482,7010483408622471749767),(483,633896634670517785849616531606),(485,77077212075463599038013581),(486,8449622218285310992597),(488,8191322743263783526545),(492,17114325164),(494,3911092581483676008454),(498,1720444885033345071),(501,1126021967331893405),(504,1148536114828992564),(506,436899747497435206),(507,121510330744989),(510,1788082989532782621),(511,1788117075467362313),(512,1153061707239055532),(513,15975164124848787365896),(514,140754602877100),(516,140204511453359),(518,436896997912526856),(521,138003206545604),(525,38085775467805539186163720),(526,563003285842878534),(527,108202661326193491427246103),(528,136903559790678),(529,1540284404982276118),(532,140754602811564),(533,9408960997608440389684),(534,959351393092788276),(537,633900262296643962814129111226),(548,1139536614907371733),(550,1878060425154437205),(552,563017030408970281),(554,1026938368556703785),(555,210564999929897),(556,945824577910272770929064509484),(557,1026939476592181380),(560,8322211925),(575,126458065109045),(577,1148541614467678398),(578,563003286044172317),(579,1139532216055480524),(581,1031422182813835316),(585,14648255077280829718532),(589,5152356030624469916346449435992105),(592,1139536614906896436),(593,76473007492139706985095220),(594,968374534258720808),(603,1139532215585316948),(604,1139528917520515229),(605,279249567927812104),(615,4612235508163019161636),(625,1585336894333091919),(627,140202833707198),(630,4021840609816753848364),(638,1153060607525888052),(640,572013784035090494),(641,8043753310768690602117),(643,1531292599561445461),(644,53332153065480),(647,4021840617514677665836),(648,4685909891718863839254),(650,1153060607123234868),(651,1139527816062410804),(656,1139548159778988084),(657,9408839381174766108724),(659,1873554075673985065),(660,572004987136761911),(661,15827878430676097884245),(662,986405429000274077),(663,633896634928799228327806754992),(665,8707709976289488240677),(668,4612235513112969232461),(670,77077507516135194125549774),(671,8486529149602854527017),(672,1130498624762978356),(673,139103723774005),(674,37783433323425292444385340),(675,14094753694022233456687),(678,1945624864925425743),(679,3911115110478942478342),(681,1477234009930588168),(682,9298194941127789568041),(685,2695441),(687,529876724821065464654214897705),(688,1139547610023649464),(690,123709689569484),(695,126454307012693),(696,1807988108998335414281),(698,1648386740299874350),(703,1648378493358686254),(707,77379554494590914934702240),(711,3800484181234002763814),(712,216195324652470289),(713,1144045712428351662),(717,3948067158065498464297),(718,1896233702019899421),(722,794795287879756293532914458665),(730,1927607717301207090),(734,124809335447748),(737,1842040974185308206),(738,8117540287062052216884),(745,103366442246196),(753,314468810091793610395288412189),(755,1148555906038071348),(762,37783433323425291303231529),(764,1139536611752910900),(766,572025878663061559),(768,77380661330763833635692734),(769,32947139744651717431099441),(770,876646),(776,122113314269310600025178129),(784,3911092584233059057670),(791,463926292795531319),(795,309517050156031032580393852969),(796,197367706468360),(797,26374217734),(798,136896110583863),(799,3449113),(800,1751958533056086060),(801,222652312633348),(804,633902377916765230322813468724),(805,15385147558010427047996),(806,1261109063014842376),(807,13209409044479287631951),(808,35893476348955356456447147675971133481),(809,3547445),(810,1860056471401062438),(812,3318031),(814,3481873),(815,138552828133500),(817,4686035998008136097852),(818,1603350193599430733),(819,3173083187703512612868),(820,32039854985043497118449708),(823,32988100476945),(825,3514649),(826,3547417),(828,13208440770560342483014),(829,3350811),(830,2555893127110045134517148888711244),(832,3252517),(834,3350821),(835,6003845798770920023015486570676228),(836,3252519),(837,1026944425064693846),(841,68723436609558),(842,3481897),(844,3547433),(845,123709488275639),(846,262462330902642123870004674578),(847,1783483730447679532),(848,1153058408301518900),(849,1819512527466643500),(850,1842030525603495980),(855,1373656166504710220),(856,314468810091802611546893508612),(857,1751958535203831884),(861,1139537163924963430),(862,309517049897767611647807569949),(863,153937466695687),(866,572010484828921909),(869,3547447),(870,15237402456538739040278),(871,1806001730732277836),(872,1824016129241759820),(874,11363649245956354228265),(875,2924897),(877,130307430326404),(884,3547457),(885,216195324652470280),(886,1914085372674572329),(890,22542538801174),(891,1585335794821480533),(892,572024230267813943),(893,13209454080476299665487),(896,4685936895723166638088),(897,3481929),(898,126457864577158),(900,96718751519575756513624070),(902,1783483732595425356),(906,32040076400018327283007504),(907,154489773064237),(911,172884213834880819176954398069029784354845),(912,1724939137335443543),(918,3449175),(923,463918595073040422),(924,269902968640626434002379194396),(928,963850593599782998),(935,235851754471441),(939,1585335794821480477),(940,140204712829133),(941,1153045214564819101),(946,3449191),(947,3481959),(950,968389382498730167),(960,767549121592844646420557381636),(961,8117414157133615865989),(962,906280312266797301755026128942),(965,136354073264332),(966,1603340847884836949),(967,4685936895723636596744),(970,68916815471345731630678166),(976,67299307009266404275240643420846669868),(983,15385147562958229315620),(984,58488547095799759462933123253997781020),(994,116560446799925),(999,14906410433264178602025),(1008,1860043276791988246),(1015,120411020501149),(1018,138555176222816),(1019,1837528577726980174),(1020,4685968447310246895654),(1021,139102919524565),(1022,572017632728244262),(1023,4686022494356817502249),(1025,1878069770868924493),(1026,436900846270488598),(1027,15053020599040051159118),(1028,140202431127709),(1029,136904298913976),(1030,56630687752199),(1031,140203236532443),(1034,27179327494),(1035,1026939476591665284),(1036,1148554809278390456),(1037,9371981886633818906665),(1040,1144039658134085701),(1051,117661971955765),(1052,1032507282617142320124358205481),(1054,1040449725517127830),(1055,140202833731774),(1057,1013409982521712694),(1059,99140108531157698039382057),(1060,1878069768050090020),(1075,43985028694024),(1078,307041169708493863709275947036),(1079,1720444882952609847),(1080,1153058408905744568),(1081,136349240836228),(1082,1860056471401062422),(1083,314474552821487180410968842286),(1089,8523409190731657134287),(1097,14611532850166615474222),(1104,1540300898462031959),(1115,1333121018059104264),(1120,180325276221481),(1122,117110270566547),(1123,9445746394417000456352),(1124,13134536697925339521029),(1129,1788082987385102340),(1130,7859236316688711655569),(1131,572025879400980528),(1134,1720444885033271358),(1138,3416421),(1139,423386198426435592),(1141,3383639),(1142,1072094462028075529259763204137),(1143,3383607),(1145,3416445),(1147,986405427121201292),(1148,4612235513113774637133),(1149,101167351906356),(1150,1153061708313116883),(1152,1265563178176782358),(1153,572010484828921904),(1154,12655038443398636167190),(1155,32039855025580842909532231),(1156,7221379674953011108132994792587316),(1157,138003475005653),(1158,9445872506202152960213),(1160,6308945927),(1161,3383679),(1164,999917878962077875),(1165,25568968752),(1166,32040076422541273759072332),(1167,140204712886460),(1168,3579091739247999860758),(1169,4686022494356415168604),(1171,572025875844210710),(1173,1878056576125411364),(1175,3416405),(1177,3514721),(1178,436900845464985608),(1179,11806393618973935771654),(1181,572008835561480233),(1182,1139532766214004893),(1184,1720444884831944759),(1189,1860020734655873062),(1190,1153060608197492924),(1191,13208332683068834242601),(1193,1139528367697477686),(1194,123709488275613),(1196,1603336996103946245),(1197,8302034751047588880529),(1198,1139529467276443805),(1200,1153060606586618013),(1203,572024230267830320),(1206,3383655),(1207,13209345994085242626116),(1208,1720444883154198590),(1212,1153061709118554319),(1214,8412697201091874013390),(1215,572017632325853239),(1217,3121509),(1218,38388006873147058443141158),(1219,1396185707164614694),(1221,571990141716283430),(1222,572025878327312444),(1223,2629929),(1225,963856090553565245),(1227,1724930340168548422),(1228,3449161),(1229,1720444884026351671),(1230,436899746759098376),(1231,436900846270726152),(1233,38387896201690914952200230),(1234,3726656680789794799624),(1235,436899746759081992),(1237,3449129),(1238,117112082825309),(1239,4612235510914550038588),(1240,4612235510914415722556),(1241,436899197472710678),(1242,14610298743469843791941),(1244,1715930838569099349),(1245,1333122117302255623),(1247,139102919516317),(1248,175930383720496),(1251,262473817026211139638289022980),(1252,4686022487209388245054),(1253,855784546460033047),(1255,2810167),(1258,3579091739247999860806),(1262,436900847075967036),(1264,563017030140674077),(1266,14942434715138039472204),(1271,3121433),(1272,3514697),(1281,218254266122244),(1282,572024229194088508),(1284,9445746396066469290144),(1285,735403486688466248008510922790),(1286,180324605132841),(1289,1148536114761842854),(1294,15385147566807593812028),(1296,119696643221691613122756637),(1303,43985162911752),(1305,71333560125763489279221905),(1307,9187491980683735875782),(1311,100066027806774),(1313,1585447395251560456),(1314,279253416017051656),(1321,1148555359906676919),(1323,140203706245310),(1324,153935319212039),(1330,1819524075560099884),(1331,18790817814),(1332,572025878327296055),(1345,1126024165952250003),(1347,1071983720074371111),(1349,1013431976379195542),(1350,436899745416683537),(1351,38085074455495893823635532),(1352,175925887311889),(1356,7674638256168252850309),(1357,4095636594410358423596),(1358,37782916814591228576940092),(1360,175930249445405),(1363,162730942472230),(1366,936844940499099784),(1368,1013430327178879126),(1370,1117010917370028164),(1371,2810153),(1372,1153061709118447806),(1374,3984951637364395507720),(1376,38387490413869084560539692),(1377,4686036005155699957847),(1381,9445746397715736682656),(1382,140202833838225),(1389,27179786246),(1392,175930249420817),(1395,1035945576267300947),(1399,138551150108828),(1403,1148554809278374045),(1404,14610393321811267543116),(1410,1612345298226176038),(1412,1711437685778513980),(1413,8781650092566125265041),(1417,1720444885033402430),(1418,1135007172124975158),(1420,1135033560404377661),(1421,936844940499099788),(1422,1130533264211607716),(1426,1139547610023633080),(1427,1139547610023649437),(1432,218256749289476),(1433,13208364209366676987945),(1440,1139548160047980764),(1443,4686035998008270356542),(1444,572010485097603134),(1447,170428463505427),(1448,1585336894333083677),(1449,1585336894333083733),(1452,4686022485557973049373),(1456,1013423728363749521),(1457,1117016417478754461),(1459,31133566412661803815411720),(1460,108313439338637),(1462,122113314174698170788184105),(1465,1603336999258103813),(1466,1148544363783618662),(1467,136354408882380),(1469,1909596069181636702),(1470,14094708658021262041135),(1472,136903963369685),(1474,3137817),(1475,13023973324872827199510),(1476,1585335794821406800),(1479,68916889244808477129572509),(1481,15385147558008749203492),(1483,136353871487108),(1484,1720444884831576111),(1485,9371513496330056687701),(1486,180326685523973),(1487,1143983580423577641),(1491,1720444885033402462),(1493,16644735005),(1495,1639378441399271473),(1498,140204712902846),(1499,1396146124343336982),(1502,224855966539780),(1504,14020088501504192159789),(1506,208915598639163),(1511,633902378285713624794977173661),(1512,1612345298024915023),(1513,846779545021554828),(1514,1148554259522642124),(1518,119696643221691613122904093),(1521,136904298897592),(1522,210015244607582),(1523,31133566403654604560826376),(1524,107606942186589563183054925),(1525,114861382656092462492909644),(1527,120960709206212),(1528,7674764365205163180177),(1529,14094897809210108289103),(1530,175930384293947),(1534,3099287206958534279172),(1535,1135030266232430748),(1537,999917878961037335),(1538,1747456585514975276),(1539,136354543165644),(1542,125354795368533),(1544,1148555359436914878),(1545,1540300897656692758),(1548,193520556818449),(1549,968378385771675814),(1551,999917328870793351),(1552,14093884496543492988990),(1554,76170591758970140204089500),(1557,175930383761463),(1560,932341890627543180),(1564,9334908288592877338781),(1565,999917328870719671),(1567,1819512527466668073),(1568,1139548160517742812),(1580,193520556744781),(1590,139104865665236),(1596,77380403053827704187617437),(1597,1441220602986995729),(1600,210561845985288),(1605,563003285842878486),(1606,1711543788650594349),(1608,572025877857493021),(1610,1153061707239112879),(1612,1337625720755109926),(1613,14647975850252555231250),(1614,8301967182757513920662),(1615,1153061709118496990),(1617,436899745953357832),(1619,1031445275242807429),(1620,1153061708313141438),(1621,140754602811582),(1622,9335178530960543547549),(1623,17114833071),(1624,1819512527667970077),(1625,175926021578769),(1626,972895731106570390),(1629,14020966716627682312237),(1631,1117016417478811854),(1632,188023401275411),(1633,4685936919365754150934),(1634,1612420065151172678),(1635,1139534415548506272),(1637,572025878327255069),(1638,1720444884832075831),(1640,34088082022438),(1641,8781663611061588770958),(1646,14020088496555651866684),(1648,1396185707164614678),(1651,18790662161),(1653,1139536064413335652),(1658,224868919058487),(1659,1400686560898859058),(1662,9445881507353825247377),(1663,8486511197877111808041),(1666,7563957791726800871560),(1668,136354878750761),(1671,1148518522240155798),(1672,1139536614907412668),(1676,162730472669201),(1678,175934679687228),(1686,4686036005155297280085),(1696,563017030140936221),(1697,56630687752233),(1698,193520556802065),(1699,828762948495523990),(1704,136351858475049),(1706,193522435891277),(1707,1612349146651205719),(1713,32038674262801896899411984),(1715,732948758531360015135107252228),(1716,140204713124047),(1718,1711436586065559597),(1720,314468810017979606455237853228),(1723,193520556818511),(1730,1477234009930588228),(1731,124833028351988749761298454),(1732,1153060608667254963),(1734,1648378493358686257),(1735,855785096552431751),(1736,1008906931979452512),(1742,3800484193329906098217),(1747,77379554490085665703985309),(1748,123625283092460846325055492),(1753,1315079681447624741),(1754,115465033918169381509677135),(1756,15237582618667923464254),(1757,140203236532407),(1759,262474420123940274566078980100),(1761,1711436586065633325),(1763,119688342114800850189107244),(1764,12544240884268099321933),(1766,1153061709118447799),(1767,1153061707439792191),(1774,208924121587765),(1775,14610384314611744284750),(1776,9335079443514820132892),(1777,1216014784571498502),(1778,1819512527802261548),(1779,1878056576125411410),(1786,1031444175731146949),(1787,140754602934447),(1791,1819512527668027438),(1794,1603338098971279396),(1805,309517049787051114009947897879),(1812,470472832268456805746699124823),(1813,136351724003460),(1814,31133566489221897969254408),(1815,16644276309),(1816,123155772080213),(1820,16644177929),(1822,2576128491667288936079659561762860),(1823,309517049787042102961060036652),(1828,1720444885033271343),(1829,193520556679197),(1830,21104030004188964766253810777286197294),(1831,175930383654953),(1845,1130507972356915350),(1846,175925551816745),(1847,6493961058811382956168),(1848,477415098693165062),(1849,16710942820),(1850,1477237308465381417),(1854,123315119551120691188842572),(1855,1040432131183337622),(1857,175924880678941),(1860,74961518311344329976971421),(1863,16644874342),(1865,27447959558),(1869,1035951620158701596),(1871,855784546461073543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c4d8858905a1 0x5341c2847107aa 0x4c44a88bf094e 0x35c44288090586) (w 0xcc20a6c0cf0fc6 0x5341d481f58072 0x217c46281c301c6 0x5a44668809032e)) (q (w 0x2dc06b8885083a 0x111445f80cf0fc6 0x225445c83411146 0x153a05bc22b0026) (w 0xd34399416987aa 0x267c06f81691142 0xd04257891111ce 0x247a0cbc06b0a12))) (q (q (w 0x65c46681c3847e 0x217c06787e3093a 0x150c63688b91a86 0x4c44a88bf1196) (w 0x7ea115c0b71146 0x1ac5338a2f09c2 0x8d4071814c846b 0x23346a1885f0682)) (q (w 0x35c4428651046e 0x111445182c3117e 0x2dc1158013112a 0x24440b4899e829b) (w 0xd0420e8509029a 0x4c44a88bf1172 0x228c11580b700d6 0x221432888af0a62)))) (q (q (q (w 0x111416188bf01ae 0x228c05b822b112a 0xccc20940b78026 0x24f43ad8c78829b) (w 0x31b424780cf0fc6 0x129c05b86310026 0x24f43c5422b9196 0x1d9c5bd4237980e)) (q (w 0x22bc3ac8d57119a 0x169c11485cf0aee 0x8dc2b483e31882 0x5541b0817d044a) (w 0x2dc3188c6d091e 0x225446585431172 0x22ba11fc22b0026 0x231c6c480371c52))) (q (q (w 0x5f417e82370ad2 0xd84318848f0286 0x7046a1885f02aa 0x18c445c822b047e) (w 0x232c2a18c6d091e 0xde05b8013112a 0x5f6248880904a1 0x35c4938885119a)) (q (w 0x4c44a885f01ca 0x1a920e0c037016e 0x77e18987f703be 0x2c242f883e517ea) (w 0x19cc47989130dce 0x8ae2e8866d0cd6 0x14b42f281ef052d 0x327211bc3eb11ee))))) (q (q (q (q (w 0x1fdc1c6423f85fa 0xd4c0ec8a65131a 0xe1411b878b047e 0x2ef4442864306e2) (w 0x35c06480db01c6 0x17a445f80ff01a6 0x70405b81430586 0x12cc01b85d1094e)) (q (w 0x91e0098895096a 0x17c45fa854703bd 0x23cc48986e71612 0x91c336866b0ce6) (w 0x225445f85d1096a 0x77e01b82c30026 0x18ac180875b09cd 0x2ab47158352848f))) (q (q (w 0x38e41b483e901d2 0x91c46681df00aa 0x5540a184a70382 0x8dc0fa4251816e) (w 0x8de06b8885118a 0x33f4129cda70885 0x9ee1f481430c56 0x17c2129c25309f5)) (q (w 0x9f62e88b090e72 0x94403581df02a9 0x70612381c083bf 0x2dc0ef88cd02aa) (w 0xeb46f141df894e 0x19745d380a50156 0x87c36f86e51226 0xba417786a30c22)))) (q (q (q (w 0x301a052c5d1140a 0x2943e182370032 0x1a8c0ec824d00ee 0x221432186570922) (w 0x35c06980c90c76 0x244450282ef05d2 0x50c16185e9117e 0x217c2e880b702aa)) (q (w 0x225401b81df0462 0xe41b440198026 0x70201cc0ed1c56 0x644668077899a) (w 0x15fa00cc155016e 0x11f45d38e7506da 0x244c4cc832d1726 0x1b8c228815f0aba))) (q (q (w 0x299446b86df0dc2 0x1bcc39e8c3f0f9e 0x18ec74986430eea 0xba406b80d30192) (w 0xb0c4888a0505de 0x55408780a58ba2 0x137c0098895117e 0x640ef8037016e)) (q (w 0x233403b80b68033 0xd8a00cc1550032 0xcc407480390982 0x2254118885f02aa) (w 0x1540ef80370026 0x6471c83e900d6 0x2f541294037816e 0x18ac0aa81471a0a)))))) (q (q (q (q (q (w 0xfa41178037119a 0x6402a8e3900d6 0x183a00cc013016e 0x2a6c4914037932e) (w 0x11d424289d48073 0x2de24e81c280ef 0x19a46f285d513c1 0x123c63640e98da2)) (q (w 0x5562668246828f 0x108a0afc031112d 0x1ec427241c191d6 0x76607981108387) (w 0x77e23883d51339 0x1b8a10fc8f304f9 0x3b4088417b82f6 0x8be12480f30492))) (q (q (w 0xcc211bc4b10731 0x91e037807b11ee 0x223a124c26f0031 0x57c12485350abe) (w 0x2232128c0130032 0x57c448818b0a76 0x94e00980190492 0x199c0c78c991375)) (q (w 0x59427f81cb14ce 0x118c1c7853b111a 0x32412980d308e2 0x92429a888f1122) (w 0xa5e009801902be 0x1d0403e856d0499 0xfdc01a83e70102 0x4bc0a08667001a)))) (q (q (q (w 0xc40578301118a 0x4c42980190c4e 0x7ec5468a670f6e 0x1f5c12980c9052e) (w 0x94444c80d3019e 0x57c161824910f2 0x161a018c0130032 0xfa40a284fb118e)) (q (w 0x20e43708a910f6e 0xb0c21f853b111a 0x222c319824902be 0x4c00c88790062) (w 0x4c20388368063 0x91c08840318062 0xb945ba8bb480fb 0xacc24e891e83f7))) (q (q (w 0x7ec16081d10fba 0x22ec35d88bd0eb2 0x39400c85350026 0x12dc1b041d18062) (w 0x320fdcd69195e 0x231c50485871596 0x216c0cb4247887e 0x82126c6c510b2)) (q (w 0xc4124824d0206 0x542010c0190a6a 0x14d412680211a86 0x640188249035a) (w 0x9240108d430f8a 0x62c45440218062 0x22d442c81d10a76 0x92401080190a6a))))) (q (q (q (q (w 0x175423884ce8207 0x10743518dbf06e2 0x7ec2aa80dd0a12 0x6240c783050c86) (w 0x38b406480d30fa2 0x215c2038165019e 0x218c313853b0f8a 0x40c6a1834110b6)) (q (w 0xc401080190a6a 0x11fa06ec24900d6 0x22f444e862710e2 0x1f12081c0190a6a) (w 0x3740818d43037a 0x9240188019035a 0x7040b440218042 0x7a453388050cd6))) (q (q (w 0x24c08840dd9222 0x341dd858d0702 0xd8c09a83770212 0x1ef40a08227012a) (w 0x231445481650472 0x7340e9853b05f2 0x127406e836101b6 0x182c01080130c5a)) (q (w 0x33c3ee84af09be 0x14d40188249116a 0xe443e740938032 0x2ef406f83710c86) (w 0x11c423180d30232 0x244404988bb0936 0x22d43058249095e 0x24e01880190a6a)))) (q (q (q (w 0x1f7406ec143048d 0x24c44e8633019e 0x62049c0190a6a 0x1c845f241038a76) (w 0x12bc0cb85490a96 0x1f3c1c386d08233 0x19cc38186e71cea 0x1ac51780ff0ce2)) (q (w 0x4d625a84b30682 0x40c44d80dd0fb5 0x9240498119019e 0x54600c862d0062) (w 0x39d445086791369 0x1c1c399876b1406 0x32405d818f01a6 0x1ac0a881651c5a))) (q (q (w 0x24c01883410492 0x33c10f86e08177 0x4d406f80e30e12 0xb0c08c84b3096a) (w 0x4d406780a4826b 0x6405d87f50232 0x9240498119080e 0x14ec45540a58062)) (q (w 0x9241a080a50b36 0x24e04980310032 0x52a052c145048d 0x8400980bb8a76) (w 0x24e06b80930032 0x12d42bc8347006d 0x4667398018806f 0x190c3488849187d))))))) (q (q (q (q (q (q (w 0x169435f86870626 0x22ec16181cb01a6 0x33c06487dd016e 0x22f443f811902ca) (w 0xc400c8535116a 0x1ac049802104ca 0x8d447341198492 0x40c459413580d6)) (q (w 0x2dc3ed41518126 0x2de01081031162 0x77c4798ddd06e1 0x2ef437983670dfe) (w 0x107409a80d30a12 0x2da081c06b0bd2 0x4641a08103019e 0x2ec0a880310492))) (q (q (w 0x2de01080190026 0x194c45b8dbf0da9 0x154c3c240bb8d32 0x37fc05d87070ed6) (w 0x34c18286430efa 0x166c0648189031e 0x24c05b84ff1c5a 0x4641a0824900d6)) (q (w 0x5543ee40b78062 0x22f444e80cf0193 0x24c00c80210a6a 0x14ec4594103816e) (w 0x55406787da8233 0x24c08c853b1136 0x46600c80b70042 0x1f9c06ec63301b9)))) (q (q (q (w 0x331430c4135914e 0x36c05d8e6b0ed6 0x166c27f841b01a6 0x1ac71681830682) (w 0x343ac87f50586 0x189c18080af025e 0x4c282814b026a 0x40c08c80cf0042)) (q (w 0xc41248093016e 0x442009c0d70032 0x66c1404019902e 0xc615388968043) (w 0xa52049c9bf0421 0x1592057c439091e 0x331c00640b787c6 0x33e26381b48177))) (q (q (w 0x2d444f28d770da1 0x130c29740d39c96 0x121a06bc00d03e2 0xbe460d41038932) (w 0x4be23882e08233 0x4d6256864f09d1 0x19a20a8c4cd02f9 0x147c6664135826a)) (q (w 0xbe41cd804a82cb 0x55e04b83e102ae 0x5a629688d50019 0x1ec17c83c50221) (w 0x231408488f700fe 0xd8c2de81f282fb 0xfdc0be84dd1bea 0x6260c48b0482fb))))) (q (q (q (q (w 0x62e0698cb1037d 0x65e009829f1959 0x14c416d820b029d 0x93c0b9414f81ee) (w 0x6b6009826082e7 0x4c14f828d12b9 0x2da40598148837b 0x1c40d480c5040e)) (q (w 0x12402787050222 0xccc0f68c3b036a 0x46417c80f707f6 0x65a0dfc0130482) (w 0x232a0cbc49d1216 0x112445141c18a76 0x8cc738898a8397 0x3843c7821904ba))) (q (q (w 0x1ac176818d148a 0x263c05e41d18026 0x1f8c0e882b31856 0xbb46a88a450a2e) (w 0x22fc2828265031a 0x22e400588cd00d6 0x4c11481c10a62 0x12e424581be83a3)) (q (w 0x8a40e0853109be 0x4c0e8885f0482 0x52411380b283db 0x12438280710352) (w 0x22c3b68c1f036a 0x105424c810316ee 0x2ad40df811905f2 0xfec13085f902f2)))) (q (q (q (w 0x70429884df0452 0x7b40e8885f0482 0x392c0c540498026 0x1d4c2a6825716a2) (w 0x25b448986950dce 0x19ac33886730cea 0x17fc1dc876c8117 0x46420a82070206)) (q (w 0x17e40248289037e 0x14c40e8885f0482 0x8a40e083fb0ac6 0x7040e5801309be) (w 0x5cc42f40498a76 0x29942ec8a048167 0x393c40a869f1ce2 0x2f743a986e91d06))) (q (q (w 0x22fc25789110276 0x62e6a18e8e82e7 0x5cc466818110be 0x11142b181970fc6) (w 0x232c024889509be 0x5ec18941818452 0x169c29882171172 0x10546fa83df0b1a)) (q (w 0xef415985b90bba 0x158c3188d111682 0x12444a84070a0a 0x604451848f0452) (w 0x12629d80131196 0x9ca0c0c0130489 0x1af20e0c6cd150e 0x2e5c0ac41cb8af2)))))) (q (q (q (q (q (w 0x117c38b41d1919a 0x35541f686690822 0x1b343a9842505d6 0x3fc335867511d6) (w 0x22fc3f187ef03ce 0x322c3498419088a 0x7a645180e503d2 0x1a7c3c089cf07fd)) (q (w 0x19ac16380ff003a 0x39434986cd03c2 0xe2c287401d8682 0x2a2c55883cc83db) (w 0x35544f241f18872 0x23bc32a8933069e 0x291405e868f0d2e 0xbb4035818d0f1e))) (q (q (w 0x1242828e8f0026 0x8a44aa88a3117e 0x36c3838846817b 0x8843758cd10806) (w 0x136406187c307b6 0xfec114806b031a 0x2f446689551146 0x2f63f18e8f0026)) (q (w 0x30e07086df126d 0xcec06185e7033d 0x136408780db04da 0x355460240c38026) (w 0x23cc3a982a50bee 0x291433686750e2e 0x354446680c301fe 0x22fc13282c91996)))) (q (q (q (w 0x14140c6847500d6 0x3a3c11480bd0092 0x180c1c640c3912a 0x12ec1da847b0896) (w 0xbb43ff8a69053a 0x67e2e8818d0592 0x14140e8806b117e 0x80c05e82290092)) (q (w 0x225406188a30872 0x220c65f8410817b 0x228c21c80bd1172 0x2f644a83fb0186) (w 0x2f605e818b0451 0x80c07880f90221 0x3a7a061c43903e2 0x3c600982410342))) (q (q (w 0xd540b4807300a5 0x12c11f81a10132 0x50c2488123020e 0x2f4059405381e6) (w 0x26b454640738026 0xacc0a781bf0f86 0x228c1fd807304c2 0x90424585310186)) (q (w 0x26600980bd10be 0x346422f874f0d2d 0x53c0df87c317de 0x1f8c245809902ba) (w 0x228c29880730482 0x4c05e885f0186 0xdec1e385928133 0x6a408c8567045a))))) (q (q (q (q (w 0x2ce00982410a62 0x98410785130b4d 0x73457782270232 0xd144ce83cf0166) (w 0x31c33380db006a 0x2a340668a670f86 0x43c16484750116 0x17a430586350132)) (q (w 0x1cc0358241117e 0x228c1fd85311172 0x2f442f88950186 0x78a01ac0130092) (w 0x6fc3e1833b135a 0x122c07b814f04da 0x14c4039806b0482 0x217c06188a307f6))) (q (q (w 0x2fba04cc013017a 0x6a45ff81cd037e 0x284c136804f06b2 0x1242f480f70602) (w 0x217c06182410a62 0x233404c8013017a 0xd644a8073006a 0xbe40ab82270079)) (q (w 0x504245818102fa 0xea42bb87e301b6 0x12bc561817311ce 0x137c20c82410c16) (w 0x14c445c83410092 0x1ac01a80bd10be 0x21ca01ec01300e6 0x1e2c0788409029a)))) (q (q (q (w 0x4b43f788c50692 0x217c18082410916 0x17da027c013017a 0x19b438b88f30a1e) (w 0x1f8c164847507fa 0x141401e88cd009e 0x1c3420c84df088a 0x22fc1a081df083a)) (q (w 0x14c445c80490a12 0xf601a807300d6 0x904029839710e5 0x4c0a188c50922) (w 0xc641c18ca6809f 0x4140a18491193a 0x19ac1f687e080a7 0x38ac07f8333082a))) (q (q (w 0x13c0eb805301b6 0x124408282f9180e 0x14c445c82410916 0xd420c807300d6) (w 0xf445180bd10be 0x4343c5404f8026 0x8840bd8c7a80a7 0x4e45b080528133)) (q (w 0x3372029cc07028a 0x12cc38a88f308f6 0x239c517866d096a 0x14c02540b381fe) (w 0x329c038405385f2 0x25c05c8cbf0706 0x98401481ef0122 0x2fc40298177045a)))))))) (q (q (q (q (q (q (q (w 0x2f442f8241020a 0x36c009814507d2 0xb2404c87c30166 0x101c282804f0fc6) (w 0x1cc03588bf0092 0x14c445c80350682 0x122a014c03d1146 0xcbc27340358026)) (q (w 0x159c6e68301163a 0x1334315840102ee 0x2f442f8029119a 0x14ec009803d1146) (w 0xf64778d868053 0x170c502816114c9 0x15ec3688371177a 0x8dc20e81df11ce))) (q (q (w 0xd0403584af1586 0x9c1b240498ba2 0x1bf434780630372 0x1b7c2d6894a804f) (w 0x13e16489e1061a 0x3632029c2a90c0d 0xa6c4cd818d17e6 0x27041868c3f069e)) (q (w 0x18e3bd82ed038a 0xa7c4a6856300a5 0x13ac25581ec80a7 0xd6a039cbf309ca) (w 0x5041a5409996a6 0x14c46540b38026 0xa4442845f08da 0x1cc2f740538026)))) (q (q (q (w 0x1d4c3ce87ab00e7 0x174453482c711da 0x2f600982628173 0x2b6c5e28c8d16d9) (w 0x1ba433a88f314b2 0x2d2061c7530e92 0x2d60a080430796 0xdf40f281310a45)) (q (w 0x2d4088811f1532 0xb3c05981410606 0xf3c2538d450f86 0x23340618b8909ca) (w 0xa444285050172 0x8a46a88053117e 0x18a05ac01310be 0x19cc47789130dce))) (q (q (w 0x316404c89e50cd6 0x2be2031c4e509c6 0x30fc501886f051e 0x27045a78a5915b6) (w 0x1b2c33a89131332 0x1d1c3a580d50dd2 0x233417680630ea6 0x118446588950016)) (q (w 0x22146a88053016a 0x217c11488bf0052 0xa44428e2f0026 0x14e2b38a328017) (w 0x16d2031c58912f1 0xb1c28e82ef0d3a 0x2d1c69680cb0a56 0x174425786630672))))) (q (q (q (q (w 0x2a05ac01307de 0x316404c400b8a76 0x1b8c373863f1266 0x2e6230815e8133) (w 0x4ca05fc013017d 0x4c0ba40c38026 0x3e600981e481e3 0x972082c01304b1)) (q (w 0x4c06c41078026 0x43600982cc81b3 0x90208fc01302d5 0x4c0b641238026) (w 0x4c60098176825b 0xa7a099c01302f1 0x4c16a41398026 0x53e00982d6829b))) (q (q (w 0x23ea08ac0130229 0x4c0eb41578026 0x58600982dc82bf 0xb7a044c0130111) (w 0x4c187416b8026 0x5ce009828882db 0x96a0bac01306f9 0x4c06241778026)) (q (w 0x5e60098908818b 0x179a0bdc013073d 0x4c1d9417d8026 0x68600982b48303) (w 0xaea0dcc0130391 0x4c5fe41bf8026 0x72600983be838b 0xafa001c0130005)))) (q (q (q (w 0x4c0a941d18026 0x75e00983f082a7 0xb3a0f1c0130859 0x4c25041e58026) (w 0x7be00984fc83db 0x359a0f8c0130a29 0x4c29041f38026 0x80e009852283f7)) (q (w 0x174a105c0130691 0x4c195420f8026 0x87e00983bc8423 0x9aa116c0130c99) (w 0x4c35042338026 0x8de00985f8846b 0x97a11cc0130c91 0x4c2e2423f8026))) (q (q (w 0x90e00982428483 0x5c2122c0130521 0x4c21541718026 0x936009824e8493) (w 0xac20b7c01302dd 0x4c1d7424f8026 0x20e009808284a3 0x1292129c0131b65)) (q (w 0x4c14942578026 0x96e009854084b3 0xe5a12ec0130945 0x4c07e425f8026) (w 0x1b0c4798bc48027 0x334a07ec34f187e 0x132c2c2809b06a2 0x11dc233891c8137)))))) (q (q (q (q (q (w 0x1b2c1a7830a84c3 0x170c1a187ab0dd2 0x15ec2bc86d106e2 0x11dc23382ed031a) (w 0x2c29d88a284c7 0x9b64798cba84d7 0x9da144cc910fc5 0x4a42414277898a)) (q (w 0x232c0f68e2e8253 0x14ec0f6c029110a 0x291408080fc851b 0x98c03582ed0976) (w 0x2c0c687ff01fb 0x221445f85d10832 0x14ec114828d0052 0x9b4476400b84d6))) (q (q (w 0xd0c3d587a30dd2 0x119c23b85d105da 0x14ec0058e8e8203 0xcd40bb85188017) (w 0x1d6c098856701f2 0x18ac0148405037e 0x22144668e2f098a 0x14ec1148d510016)) (q (w 0x2c2a005c26b0052 0x256c0268b630b0a 0x22e43e184a707d2 0x350c15e82310676) (w 0x110c144823d01ca 0xbb444288bf112a 0x5de6a18878809b 0x2f3a135cdf70415)))) (q (q (q (w 0x18ac172883f16c6 0x14ec0c5889484db 0xda2005c00b0452 0x14ec42f406f80de) (w 0x63c0f9400b8016 0x2faa0c5c685060a 0x7ce3b9837108ce 0x62e06a80cb0315)) (q (w 0xa361bc82f50a4d 0xfbc0c58ab71b51 0x7ca0c5c0cb01aa 0x9142b0428d851a) (w 0x19ec0608ce0851f 0xdc411d82b905e2 0x1fd446540c18cd2 0x25b4030803c8523))) (q (q (w 0x197c05c8c6c807b 0xa4e210889480c3 0xa56014853b1109 0x12a14bc0291109) (w 0x314088805b1872 0x2c6c169404b8246 0x9741f3849f0102 0x3dc2b180410282)) (q (w 0x85c11087c30016 0x8dc08c40418452 0x1ac09184bb0306 0x12a08cc2290016) (w 0xb9411b81ad0266 0x38bc09c80410232 0x2c0918029088e 0xa60f682951196))))) (q (q (q (q (w 0x14a020c143019d 0x8843e183d10262 0x12e114800b042e 0x24cc5c480751581) (w 0x1b84373892f11e6 0xae4025831112ce 0x1f8c25382b3058e 0x27844e48b49131a)) (q (w 0xa54014846d0ba2 0x14e45185311172 0x26bc4d883d513c9 0x10641098307187e) (w 0xba411485d104ca 0xa54014846d00a6 0x1ca067c00b1146 0x1a5c47989131266))) (q (q (w 0x1ce2e886910d1e 0x6dc0dd801f0259 0x141434f868100e6 0x246c6b6401f8452) (w 0x60c067801f058e 0xb9417782e91836 0x48c451846d00a6 0xa5413284190426)) (q (w 0x7e00580290ba2 0x131c01680bf0095 0xa5400584790fc6 0x8843e1801f0052) (w 0x131c025402d8452 0x263415982c90fc6 0xb600f8029005a 0x170c276874506d5)))) (q (q (q (w 0x26346b68bc50bde 0x244c47988dd04c2 0x1b7c370857b0af2 0x1414016831112ce) (w 0xa5413284190426 0x14c445c80290ba2 0xb600f84df0016 0xb417280411c5d)) (q (w 0xa540058531003e 0x1364011401f8452 0x5040eb83011426 0x14c409182210f86) (w 0x7c466800b0452 0x7dc2e181f2805b 0x2a3c105844f034e 0x13941d58075006a))) (q (q (w 0x24bc47989331712 0xb418886e10dce 0x48c28280d10fc6 0x2c13284190426) (w 0x228c236801f119a 0x82a014c2950052 0xb60058123006a 0x4fc09981170359)) (q (w 0xb402d820d0222 0x3dc0478149018a 0x136400581231426 0x8c0a08e2e805b) (w 0x75c50984d9005a 0x14c4091802905ca 0x233414a800b0452 0xd47174023803e))))))) (q (q (q (q (q (q (w 0x8c1bf800b0246 0x7c466800b052a 0x8fc07b8156803f 0x41a00fc00b003e) (w 0x7c44a40238566 0x2c11f8156803f 0xa40ba815a8053 0x2c091801f047e)) (q (w 0x8e01189ae803f 0xc92016c46d0169 0x23ac4cc86bf1142 0x1e743c887970cea) (w 0xd04065818b051a 0xdc114850500d6 0x22e423085d107de 0xa5c00f88bf0a62))) (q (q (w 0x77c0c58370806b 0x1ac1a0850907ea 0x8a428288a308da 0x14c445c829708c2) (w 0x38ba00fc01f117e 0xd4466801f02aa 0x44200fc00b052e 0xa407980ed02ea)) (q (w 0x2c00f823f0246 0x7e57781a88017 0x1b409b81090661 0xa60a080f50122) (w 0x47a01acc2104d1 0x16a4285850d064e 0x1065d78cb11732 0xf6c0338321134d)))) (q (q (q (w 0x1a9c4e4822313ca 0x1a9432086a3025e 0x12e2e8850105e6 0xd62e880351625) (w 0x14e6aa87a10d45 0x1f0c41e814102d1 0x14c5db821b01b6 0x1eac3d486cb1266)) (q (w 0xacc02588b9006a 0x27041868bf503ba 0x27843f188bf07f6 0x2c2e882ed115e) (w 0x94c4ac80d8806b 0x198433f8201130e 0x355436786b30182 0x25c45898c211b86))) (q (q (w 0x23944798933169e 0x1b8437388ef1226 0x278445f80350dbe 0x2c2e882ed115e) (w 0xcdc00d81c4806b 0x219c43680e1070a 0xf6c25584b1134e 0xc740a087c3073a)) (q (w 0x26fc25c8b8f03ce 0x22fc1fd810f093a 0x2cc200dc00b1196 0x1a7c40a80ff0002) (w 0x2d3c5be8cb10ae2 0x27040ee86cb0cea 0x6176830d056e 0x392c34187710081))))) (q (q (q (q (w 0x43a9875f01a6 0xbb418689c103ba 0x13943588bb68003 0x392c06681131962) (w 0x1ea4365893301a6 0x6c3f180010f56 0x270401a88af117e 0x2c176830d0566)) (q (w 0x232c09c801a8003 0x3341d08a208037 0x1f8a020c9331c96 0x18fc5a780410036) (w 0x1b7c37186e711de 0x22fc17680350002 0x2214005800310be 0xa403e4001912a))) (q (q (w 0x4451401b818a 0xd60b880f08003 0x93401a8ab502ad 0x2c00081230006) (w 0x66c0b981068003 0x48c12782f9050e 0x444a4041849a 0x200c1a140019146)) (q (w 0x378a025c92f0a0e 0x14e05580a700ae 0x13943a485ab1bcd 0xd5c4d140579392) (w 0x2f140b385b307e6 0x24bc479892b0816 0xc8c17682e30f46 0x28c07f405b8ba2)))) (q (q (q (w 0x1b7c33584e90622 0x1b61768875170e 0x1f0a039c3231269 0x79c039807583ea) (w 0x2c45780c5137e 0x266c3c6857e80e7 0x4344728913038e 0x2ebc0ee866d0cd6)) (q (w 0x1dec188830d19ea 0x26440386d90ee2 0x232c03984b113ca 0x22bc45f846d08d6) (w 0x1ce005810f05da 0x19a467a8b851731 0x17441258bf506e2 0x264186831103ba))) (q (q (w 0x328c03a407d85da 0x232c4df807583ce 0x15c25880c500fa 0xbb45a488bf00e6) (w 0x2c457832310be 0x228c0018e2f1146 0xbe202bc00b0002 0x314141811101f2)) (q (w 0x95c126812301ee 0x16602c8ada80e7 0x228c00180731c5d 0x2254005800100ae) (w 0x4440b880bc8003 0xcc0bf4057841e 0x1f606d81568067 0x23e33286d71aa9)))))) (q (q (q (q (q (w 0x8a048c26f0001 0x1132011c1230ba2 0x26650287a30bda 0x302025c9130095) (w 0x26643b28dc312de 0x1e8c3d286cb11e6 0x119c23b83430f56 0xbcc176832309fe)) (q (w 0x3541d040a38ba2 0x1a7c361866d169e 0xacc15c82c702f6 0x28c176832314d2) (w 0x2e045ff836e8147 0x2c0018090814f 0x30612c82708157 0x9ca066c43b0246))) (q (q (w 0x10bc06d833b0556 0xe02067c18d0862 0x504088807b17a6 0x129c3d5894080f7) (w 0x63413980cf0d96 0x3c06040d385da 0x34c42a8123047e 0x1fd465a85d101b6)) (q (w 0x10ec208895d07ee 0x227444d84ff07f6 0x24400085350156 0x1a43dc40c18016) (w 0x172c48c81ac81a7 0x26142d9854481b3 0xacc06c40ed8ba2 0x16c19d84a701da)))) (q (q (q (w 0x2f9c2fa858f02ba 0x1fe4131806b0646 0x30443d889f0ba2 0x21540c682ed1136) (w 0x14d4055889d047e 0x16e00580910002 0x6b206cc1390391 0x164406d84370b82)) (q (w 0x46a076c7b90442 0x25c03d80f5055e 0x364076814107c2 0x57406283170676) (w 0x1ac1918be70b1e 0x18b40f781b9001a 0x63402d88a50272 0x2274305823f10aa))) (q (q (w 0x30443d80010a6a 0x2c04880ab1136 0x227c07e87f880b7 0x63417680c110f6) (w 0x429a80ab113a 0x57405e407b8122 0x4e4035832317ce 0x14d444e807b114a)) (q (w 0x226c060887b0002 0x1ee00580910156 0x19b433582e50095 0x227c07b822d022a) (w 0x226c048806b0002 0x53445240978016 0x16c03d8855012e 0x16e05580c110f6))))) (q (q (q (q (w 0x1fe414e85590e3d 0x1744164838d14d2 0x1e5203dc18d05da 0x2c1fd843b0ff6) (w 0x291406d8e3110f6 0x63403d88a500d6 0x227444f889b05da 0x16c3ec80010a6a)) (q (w 0x25e00580910156 0x3c0668e3110f5 0x16c04b8855047e 0x600080ab0122) (w 0x222a007c18d0ff9 0x2c04880010006 0x304c1d686ae8003 0x241427482230712))) (q (q (w 0x1b40ee81fd170e 0x240c4bf82ed0a22 0x407284af117e 0x9340cd8d4680b7) (w 0x9340ce8d8e80db 0xd471580408123 0x217c12680418246 0xa2a04bc05b1196)) (q (w 0x111420b86db072a 0x894159866308be 0x106401a81d1020e 0x2c12681230002) (w 0x1d1c04388b88157 0x221423686f7016a 0x350412687e30156 0x174431a88bf10be)))) (q (q (q (w 0x182c02d80970bd2 0x16e1378001095e 0x214442c81950169 0x21f2043c5e910b6) (w 0x2c45588a9005a 0x11b403e8920805b 0xca03ec4af07de 0x65c0de84170ad6)) (q (w 0x1c32019c00b093a 0xe2423081c31936 0xb142f181d4812f 0x371a055c4af043a) (w 0x1164ee8045056e 0x2d617782e90d3d 0x2b0434f821901d5 0x11cc2f18465056e))) (q (q (w 0x2ac2578045095e 0x3062ec8b58808b 0x18fc4998971012d 0x1b8c37383911226) (w 0x30434f8e4f0dbe 0x2d405584af018e 0x22fc257813b0156 0x1f8c2228032812f)) (q (w 0x420c88cb012e 0x4230888500b6 0x25e22b8e488067 0xae42e1812f0071) (w 0x1ac02482a30a12 0x22fc4578451012e 0x2c00085d1095e 0x5fa019c03300b6))))))))) (q (q (q (q (q (q (q (q (w 0x12bc49d403982d6 0x36e433540b58002 0x1ac714822d05ca 0x22ec4308123047e) (w 0x2c29a84af1162 0x326c53280448183 0x31c055808b102a 0x21643e8806b1222)) (q (w 0x1bd2022c4af10b6 0x5cc17e82810306 0x55c083815d01b6 0x11411f812302c2) (w 0x30429a862d03e2 0xcc02d8001016a 0x216c0248858808b 0x1f7c024408b8bfa))) (q (q (w 0x17442578d410fba 0x1efc02487bc8157 0xa04103820d1cde 0xbc015866f05ca) (w 0xacc0bf80db140a 0x744083816b02ae 0x48c11f80ab02c2 0x16c00084af0116)) (q (w 0x1142e880330a6a 0x350c428402b8016 0x106405c82550296 0x2fd409a40458016) (w 0x1ba439687651266 0x11643d587a50f52 0x220412a802308c6 0x114404b823f00fa)))) (q (q (q (w 0x17f4043802d11f2 0x174429a8001095e 0xcc02d8001008a 0x170422d40238056) (w 0xb600588ae8057 0x78440681911ce1 0xce07283410e6e 0x14d444e889f05da)) (q (w 0x228c31681f10fb2 0x11601188a50002 0x39d45ce818f138d 0x33044508b050cf2) (w 0x19c4475896d0e06 0x1ac1a0822d0cd6 0x11442a823f04de 0x14d444e889f1136))) (q (q (w 0x2c01180011146 0x1b340b28272808b 0x407288ef1226 0x18f4000404985da) (w 0x16e0118535113a 0x8c01a8d9102ad 0x237203ec23f0246 0xa141728183083e)) (q (w 0x8fc09180db022a 0x8aa043c91312da 0x109c07f80890566 0x227c47580871986) (w 0x41a0889b09fe 0x2c0118535113a 0x224335822c8113 0x215411f807d00d6))))) (q (q (q (q (w 0x8c02288a300b6 0x16e23d8e4c808b 0x227c71f8dc91ae1 0x21ec00083ef08c2) (w 0x2c011889b008a 0xfbc67b8ce080fb 0x11443d84610ba2 0x226000802301ca)) (q (w 0x1f41f2819104e9 0x1c7465d80890476 0xbb401b86df0f22 0x227427f80490462) (w 0xfbc07288a30a6a 0x21ec23085d11136 0x2c0008023008a 0x8fc12881608093))) (q (q (w 0x8c02488551146 0x13fc043808c80fb 0x21ec230804910aa 0x14d444e8001008a) (w 0x2c011889b1146 0x393c35f83dc8093 0x12436f866b17ea 0x226c44f807d08a2)) (q (w 0x11443d84610ba2 0x600580230002 0x137c6f080930fb5 0x2bc43e80d10016) (w 0x2c44680010d16 0x202a011c00b1162 0x215a022c8af047e 0x22a411f82451a86)))) (q (q (q (w 0xb46758535164a 0x445880230832 0x3f443e40238016 0x3c0cf87db12aa) (w 0x22a4122818d00d6 0x137c45785351016 0x223401188ab0002 0x11442b400f8016)) (q (w 0x2c000888d001e 0x23140ec806c801f 0x116091803503a2 0x2c29a863d1151) (w 0x126005800f115e 0xdc14689ef0459 0x21f41f7806b0316 0x215c11f887104de))) (q (q (w 0x18cc2e888ab0092 0x22bc29a88a90002 0x3e0058023001e 0x6b2011c4970125) (w 0x26e42f740498186 0x226505818680fb 0xa603780290221 0x7bc4b081430175)) (q (w 0x1be31884970272 0x220c208848112f9 0x22e005843907f6 0x2bc049cbab0fc5) (w 0xa4414784c70046 0x354408340ab89be 0x4e40fd8b270b76 0x22455340b584ca)))))) (q (q (q (q (q (w 0x1ac0a287b50442 0x95421e8017031a 0x163a044c4c7110a 0x15bc0c68a451806) (w 0x14d421e806b0646 0x131c05780891c5e 0x3c17680ab016a 0x2ae00084df0522)) (q (w 0x10f411a8a3f10a1 0x131c01180af0126 0x426f82910c62 0x137c14882a70156) (w 0xf4c64040238002 0x119c23b8ddf0686 0x2ae176800109be 0xae43518b7d1381))) (q (q (w 0x1ebc36187a30dc2 0x2ac53482c7023e 0x35456d8b310d06 0xc8c45f87c31c72) (w 0xa2055c0e1110a 0x19aa014c0c5098e 0x2ac673866d0096 0x255444280290f86)) (q (w 0xbb445f800109be 0x28140e588b88053 0xb240458a690df2 0xa414487e3110a) (w 0x22fc2e8800109be 0xa61768023001e 0x1c9c3af82b302f1 0x114408088ed14d2)))) (q (q (q (w 0xc8c2e8800109be 0x9946a888bf110a 0x1f8c03d88b88157 0xa405589550116) (w 0x8c45f800109be 0x13fc0674029801e 0x17a41768a691632 0x14d41fd8b8108be)) (q (w 0x22e000843d04de 0x3443ee87010f59 0x1ac00082ed0112 0x5c0a181450116) (w 0xa429a826f098e 0xa6011800f0002 0x119c2e8809908b1 0x26c04281108117))) (q (q (w 0x57c1a98e89024a 0x48c04588b91cfe 0x174422880010286 0x1bf2042c47708be) (w 0x24741d886ff0096 0xc8c00084df010a 0x27a025c47708ce 0x4441d3815f0f06)) (q (w 0x6d40d286690346 0xbbc1748c1b027a 0x119c23b804b05ca 0x3dc09184c708be) (w 0x50c062869b110a 0x42e8807308a2 0xaf401d86668097 0x2d8c744403b80d2))))) (q (q (q (q (w 0xec3e182db07a2 0x50c263898d0566 0xee000885f00e6 0x4440af804906a5) (w 0x306c0da81a50346 0x354065803b05ca 0x3140a180730096 0x3dc09184c70426)) (q (w 0x217c000869b110a 0x217c34d88851c5e 0x2e04428403b8002 0x23cc2f9845f08f2) (w 0x1f443d98c7b0dc2 0x8d40a18145162a 0x10f4319826f002e 0x401484c70076))) (q (q (w 0x3c01185d10bd2 0x21c418f826e8053 0xee0058633047e 0x224426f82450145) (w 0x214c00785d105e6 0x21e401f80010076 0x8c007810f01ba 0x401488950526)) (q (w 0x426f807a8093 0x8c02487d704de 0x214c1498891001e 0xa400088950076) (w 0x934002885e8047 0x16c50240298016 0xb243498a69071a 0xbb445f80230fc6)))) (q (q (q (w 0x21da01dc00f0ba2 0x1e443aa827d0cca 0x330c1a084b30d9a 0xbcc01d810f0462) (w 0x22fc00084df09fe 0x1744176802301ca 0x1261c98407001e 0x8c20c80291196)) (q (w 0x12e126885f0002 0x1b34139851f1625 0x88a02dc8ef1226 0x1b4418586ad0c22) (w 0x1d546e18be910ee 0x16c36f87910e3a 0x39400784ff05e6 0x12d41f785d105da))) (q (q (w 0xe4c01182310966 0x22fc025888500b7 0x8c20c80291196 0xa6126885f0002) (w 0xa44002804110bd 0x2c20c800109be 0x8c01480490083 0x5ac08581e28093)) (q (w 0x12e01a80570222 0x38ac025816d0121 0x217c0918035008a 0xa402085e90092) (w 0x22fc02d40458046 0x11444280290082 0x5c471540418046 0x38aa024c0bd020a))))))) (q (q (q (q (q (q (w 0x1240af806d006a 0x2fc05e40498246 0x217c02482f902de 0x1144428e2f0082) (w 0x205453240298052 0x1162e08b8e8083 0x97c0d681eb02fd 0x12024c00b024a)) (q (w 0x86416c404b8016 0x74201dc2ed0076 0x116005815f008a 0x20419b817f0105) (w 0x74c04a8b1b0702 0x1f0c1f48045039a 0x2c0a18491057a 0x12c465803b009a))) (q (q (w 0x106400082ed1aa2 0x8c42f80e50052 0x2c01c80f08077 0xeb41db80a88073) (w 0x11ec1b88d710c1e 0x23cc32e85f308d2 0x1b7c37086e51226 0x1744032822118f6)) (q (w 0x1c32022c6a50592 0x12cc2ac86e30b3a 0x28141c6830d096a 0xb2400785d10046) (w 0x1a44e582bc8097 0x3422026c2fd0246 0x2ab454c8071034a 0xfa40a28227012a)))) (q (q (q (w 0x15e00582fd0246 0x16e45b898f1d05 0x10601189110081 0x1e4460855b00a5) (w 0x12d46b883d70642 0x16c53286590082 0x1f0c110804d05d2 0x1bc0fb87e300ae)) (q (w 0x10643188147043e 0xec00088bf0046 0x106014806b001e 0x17c67386bf0389) (w 0x2a4437189ab0c7e 0xfa4133404d8442 0x57c17e804d0f86 0x50c24880490566))) (q (q (w 0x12620381230fc6 0x239434a8e050331 0x19b43388167064e 0x31c4888c9b1406) (w 0x326a026c68900d6 0x287433680ff01be 0x1346b885590642 0x12c17782e90d3e)) (q (w 0x174422880490592 0x3c03580411196 0x99445f80290046 0x39f201dc03b0002) (w 0x244c1bc88dd1b6a 0x1b7c370830511d6 0xc4406a80cb01c6 0x17441f78221057a))))) (q (q (q (q (w 0x1afc249404188c2 0x19d4396869f01aa 0x28143d587a50572 0x11842e8809711ba) (w 0x13648080fe8093 0x132029c0e315b5 0x1afc56d404d80b2 0x1346b883790cda)) (q (w 0xbbc1748a6500a6 0x8c23085d108a2 0x1c54194404d801e 0xfa4035853909ea) (w 0x129c25a84b30886 0x13402080490f86 0x174471784510286 0xec442846107de))) (q (q (w 0x426f8029117e 0xa60118419001e 0x144a9403b84de 0x38f417140538016) (w 0x1e9c65d89870cca 0x1ba436588e511e6 0xbcc3b587630ece 0x220427f894f031a)) (q (w 0x3c2e8802304aa 0x132c1c1405785da 0x13cc48684110ad2 0x18cc24787fb016e) (w 0x2943de4059887e 0x3941768d43057a 0x17e00086330a6a 0x12c17782e90089)))) (q (q (q (w 0x3740a287d10f66 0x17c42d8451048e 0x3c02c81270ba2 0x401486330046) (w 0x14c09340458076 0x8f429c89068097 0x8c43028ae70966 0x3c6a180570a52)) (q (w 0x12c2e8803b0a6a 0x8c20c8029008a 0xdc70d40538002 0xfbc0468d9d0a72) (w 0x14c428885b10b2 0x4022804b0ba2 0x14d40118419001e 0x1bf201bc03b0052))) (q (q (w 0x13fc0468e75010e 0x3c191802308c2 0x19c438a86ec808b 0x8b402084b50966) (w 0x114302804d0092 0x137c228806b0a72 0x17441f7803b001e 0x8fc5f1814b08c2)) (q (w 0xdc01484190002 0x41a000c00b0046 0x14d40a98281003e 0xe92007c23f0246) (w 0x10a4081800d09a6 0x7e3ac86230302 0x232c46681a11129 0x7c63640238002)))))) (q (q (q (q (q (w 0x233446580230832 0x1bec33e40238002 0xa60008d451832 0xde15c82e70619) (w 0x2f4201dc2eb1965 0x4bc1ce833f0c72 0x234a020c8bf08be 0x269c3a980250cea)) (q (w 0x1a9434f80411a8a 0x2841ed8ae10076 0x6a012c037117e 0x9400dc7c30282) (w 0x13fc40484d903ce 0x225442f88cd0046 0x6a01dc001005a 0x25b4499802909b2))) (q (q (w 0x22fc01d86df0dce 0x13fc0478895119a 0x6e0008023005a 0x11b40c980c500e9) (w 0x6c44284470646 0xb444a88cd0a36 0x6e000802309be 0x2f02012c0670049)) (q (w 0xbac6b181db1306 0xc345508037004a 0x225442f88bf09fe 0x1f8c23a802d0592) (w 0x2a3a012c0230036 0x24cc0d387570df6 0x1b84373896d11e6 0xa600082c90dbe)))) (q (q (q (w 0x1f8c01480251755 0x8c27f808f0036 0x8e200dc02d117e 0xdcc31581b101ae) (w 0xfec26282790786 0x14f40c9800b0872 0xc6c1fd84390486 0x228c01185e90a36)) (q (w 0x446688950036 0x155c03e40258016 0x162403184330b9e 0x2dc00681cf08be) (w 0x2c43ad826b04ee 0x8c31584c5005a 0x94442851b112a 0x2c00d88a3119a))) (q (q (w 0x6e01280930002 0x96256834700ed 0x1ba447989330409 0x8243b587630ed2) (w 0x1dc01284a9011e 0x96000834109fe 0x39404680330039 0xd0439b8191101a)) (q (w 0x4033841a803b 0xd0426f81e88053 0x234442810f0046 0x6c42f80e5005a) (w 0xcc0a888a28067 0x3940468885119a 0x4016801b10be 0x2b3441f8cbe8067))))) (q (q (q (q (w 0x944518001119a 0x7417280330fc6 0x1f0c0468885117e 0x6c42f80e50052) (w 0x2a0a00dc02d0046 0x8200ec11102fa 0x86126812305fe 0x7e40b78011029d)) (q (w 0x67414282810086 0x48c01a81d1003a 0x2f2008c021049a 0x934117401d82be) (w 0x8e000801b119a 0x8c0b8801d1c5d 0x23340108011110a 0x146c18d801b049a))) (q (q (w 0x9bc1c9800b0002 0x6e26c80a68023 0x13a00ec00b1819 0x8600882eb030a) (w 0x7940598d0504fd 0xbc09540238282 0xe40ab82ff192a 0x48c313816103a2)) (q (w 0x42014c011047e 0x2e7c001402d9cda 0x440008863114e 0x584466402f8016) (w 0x4073802f0002 0xce31181f0805f 0x44005802b0071 0x27408e813e8057)))) (q (q (q (w 0xf64101820b020e 0x140c07c80fb09b6 0x1fbc01580070482 0x11146a8800b0012) (w 0xb433440078022 0x1b9c3a988b71486 0x19cc33a86950e06 0x322c30288a90ce2)) (q (w 0x350c533840d0d26 0x44001806b01ca 0x23945b940098016 0x1c341048a030ec6) (w 0x23c20e80df01c6 0x13fc1a0841b0a12 0x2442d885710b2 0x106400385350aaa))) (q (q (w 0x44019806b0006 0x3ba003c00b0002 0x22746a1888b0876 0x1c42a88a30a6a) (w 0x3552003c011005e 0x299c07486750ea6 0x16c01089b30a12 0x217c46587e301ca)) (q (w 0xc03588bf115e 0x2162010c00b0022 0x2442b87d1004a 0xc01085350aaa) (w 0x33fa010c0110016 0x215445185350036 0xbc003801f0042 0x8cc10840078022)))))))) (q (q (q (q (w 0x280c0c180268037 0x8243868d0f12da 0x107406d80df01c6 0x13fc1a0841b011e) (w 0x142445f81231172 0x4008806b115e 0x168c10a401f8016 0x96c028809d0346)) (q (w 0x140c26d8cab14a6 0x6942c188090032 0x6600583010246 0x75440a85d5187d) (w 0x304425389111a82 0x309423a82c90b72 0x160c00c8a570fc6 0x22fc22288cb003e))) (q (q (w 0xc20c83010036 0x3a00cc00b0022 0x6c00c800f8052 0x228a00cc0110602) (w 0x6c1808019001e 0x1e008802f000e 0x2c0088d430005 0x1064001400f84aa)) (q (w 0x3c428814b0033 0x2c003888510f6 0x123409440078022 0x2d9a007c2ad06ba) (w 0x51405687c70676 0x206c44c835d098e 0x233429a8633117a 0x44459806b10c6)))) (q (q (q (w 0x8d200dc00b0002 0x6c4668633087e 0x6e00080071112 0x18ac0ac8439001d) (w 0x7e6e78308801f 0x1a544b686e51666 0x1edc1108aa70d1e 0x2bdc1238993028a)) (q (w 0xa4c4468031031a 0x3c315889510a6 0x702010c00b0022 0x16dc33582e511de) (w 0x160c64f80ff1952 0x1334072862b1172 0x165c24684f2804b 0xc24172861d09ce))) (q (q (w 0x1ef433982210dce 0x91c58c814501fe 0x5440128535087e 0x3946a18005099a) (w 0x2c008862b00d6 0x23f41d38120800b 0x6242bb85750c2e 0x44000800b1aae)) (w 0x4b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,125350835830825),(2,9408852905170068758583),(3,1835092),(4,126452226596919),(5,229),(6,14631420108),(7,140202833797333),(8,40),(9,140202430668945),(10,1148554809278431447),(11,1121520017173307552),(12,125358754766889),(13,2080852),(14,10469802069),(15,96723511450677680754098224),(16,1148541614333280342),(17,1148537762284183688),(18,60819442543700385809803342833479622743),(22,21475287087),(30,1022605575802674493228335947814),(31,963825851366547497),(35,140204444410039),(44,139104932864213),(46,1477228511097069575),(48,117661972267093),(52,34087612235793),(68,557138005263099807021610229801),(73,16644735132),(88,1148541614736203933),(91,15101280465),(92,136903559970901),(100,9408875429213506420764),(103,4503229787095153019116964209418281),(105,8264789916148939694118),(124,101166680875141),(147,138555177050236),(165,9187505487084369928276),(168,140202833780893),(170,140202833535133),(187,7896161283299177062441),(202,9298113876332685008950),(208,17114833111),(213,136904298946775),(217,1531277205459083332),(223,1153061707239104669),(242,140199612096657),(255,262472608284899506942976294918),(282,140754200232119),(287,16711622839),(291,1153058408905744544),(292,1148554809278374071),(293,563005485268770893),(298,14227914836),(310,77078171598920747956019263),(317,77078171598925146136748177),(350,34087612104721),(381,1148554809278390455),(414,20771337619647482799726182526844477462),(442,1585320401457307733),(514,140754602877100),(521,138003206545604),(525,38085775467805539186163720),(554,1026938368556703785),(560,8322211925),(665,8707709976289488240677),(671,8486529149602854527017),(674,37783433323425292444385340),(711,3800484181234002763814),(768,77380661330763833635692734),(770,876646),(784,3911092584233059057670),(791,463926292795531319),(795,309517050156031032580393852969),(805,15385147558010427047996),(825,3514649),(869,3547447),(884,3547457),(897,3481929),(941,1153045214564819101),(1031,140203236532443),(1036,1148554809278390456),(1040,1144039658134085701),(1054,1040449725517127830),(1057,1013409982521712694),(1097,14611532850166615474222),(1124,13134536697925339521029),(1138,3416421),(1150,1153061708313116883),(1175,3416405),(1206,3383655),(1234,3726656680789794799624),(1272,3514697),(1286,180324605132841),(1307,9187491980683735875782),(1358,37782916814591228576940092),(1372,1153061709118447806),(1374,3984951637364395507720),(1418,1135007172124975158),(1432,218256749289476),(1433,13208364209366676987945),(1483,136353871487108),(1485,9371513496330056687701),(1523,31133566403654604560826376),(1560,932341890627543180),(1613,14647975850252555231250),(1662,9445881507353825247377),(1668,136354878750761),(1678,175934679687228),(1697,56630687752233),(1704,136351858475049),(1707,1612349146651205719),(1730,1477234009930588228),(1742,3800484193329906098217),(1757,140203236532407),(1794,1603338098971279396),(1849,16710942820),(1850,1477237308465381417),(1869,1035951620158701596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xb9418e84131571 0x1ba44f883091cea 0x1ddc012876b0ed2 0x4411084cd1936) (w 0x1b9c00f8d56804b 0x94335867312da 0x1f440a287b30442 0x37c0a88247162a)) (q (w 0x10fc09388590836 0x215c42f853500b2 0x1ac0078021000a 0x2c00080110c56) (w 0x18041728088800b 0x5dc29a843d098a 0x221412a887d10a2 0x1c00d862b000a))) (q (q (w 0x3422002c00b0022 0x36ec00580110492 0x3e00280070036 0x3c44282fb0295) (w 0x2c003801b000a 0x2c00188a2800b 0x101c00240078022 0x6e00088cc801f)) (q (w 0x361402e81ff06e9 0x1c8c49787030e92 0x1c23081b30496 0x228c4578323117e) (w 0x1e0058011000a 0x2e5c47e883d1a11 0x1d6c00680f90b12 0x13146a880b1080a)))) (q (q (q (w 0x4400d80070c56 0x7e00780930016 0x1c00f81550125 0x1f0a00fc00f0036) (w 0x39415e84cd04f6 0x7c44a800704da 0x44007801b10be 0x8600d800702aa)) (q (w 0x2dc2d38d1d0c31 0x1b8440785830c56 0x192c2e785571172 0x11e42a28a9d1b3a) (w 0xfbc01087e30592 0xc8c00f889500c2 0x14003801b115e 0x1e005800f0022))) (q (q (w 0x6600580190021 0x117c1f680db1349 0x10f42798a37086a 0x1ac0d580b70c66) (w 0xcec2638011000a 0x8d4431818d0b1e 0x229c21e86331042 0x14d445e88b30032)) (q (w 0x2c00280110002 0x14cc5f34019800e 0x8c00680550ada 0x5040f2807f1862) (w 0x10140df80130022 0x3431080d2801b 0x163c3ec8163068a 0xc8c0c680d117ce))))) (q (q (q (q (w 0x226c44f889d10aa 0x189c29a800300d6 0x2c00880050832 0x64003804709b2) (w 0x23f417280ce8007 0x1eea006c0110c3a 0x39cc0c6806919fa 0x44005862910ae)) (q (w 0x232459882728027 0x1d54365802d1126 0xf43b586df0f22 0x63400685771666) (w 0x4422f84c509fe 0x34474d400d800a 0x210a00dc0050a6a 0x8fc009801b001a))) (q (q (w 0x5400b84f11032 0x131429a860105ca 0x49c002843d0c52 0x1c00c80030342) (w 0x229c5cd8d9c8007 0x14d445988bd1132 0x4400280070006 0x22a2006c00b0002)) (q (w 0x22ac44d888d0c6e 0x1c00180b90a6a 0x4e00580050022 0xc0098d43007d) (w 0x2272009c0050022 0x2e429a80130012 0x2600280070006 0x215442981951b39)))) (q (q (q (w 0x17a4220823510ae 0x3431380030172 0x440028009000e 0x8d2009c00b001e) (w 0x2400988590882 0xc29a800d0c4e 0x1152004c00f000e 0x2c00280110006)) (q (w 0x1c29a853e801b 0x3e008800b001a 0x34007862f0009 0x2e4191833c8027) (w 0x1814007800307de 0x34003801301ca 0x72007c0050022 0x2442b88b302aa))) (q (q (w 0x4002800b001e 0xc4c0d78e048017 0x1bfc2f686e911ca 0x28342c78abd0e0e) (w 0x36741a0832300d6 0x13fc00380030172 0x14008800d0016 0x216406880c88007)) (q (w 0x14d40078003117a 0x40028009000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h10 h12 h16 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h116 h120 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨⟨Z288,Z4118,Z288,Z288⟩,(R Z1389 u123 123),Z2356,Z3491⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1598 79),(R u121 Z2516 121),Z3654⟩,⟨Z933,(R u101 Z1901 101),(R Z2830 u56 56),Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1199 32),(R (R Z2191 u44 44) u59 59),Z3291⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,(R u21 Z1462 21),Z2376,Z3522⟩,⟨(R Z719 u74 74),(R u36 Z1724 36),(R (R Z2615 u52 52) u59 59),Z3710⟩,⟨Z979,(R u101 Z1939 101),(R u120 (R u116 Z2902 116) 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4042,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1265 121),(R (R Z2271 u76 76) u100 100),Z3323⟩,⟨⟨(R u1 Z417 1),(R Z4157 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1512 32),(R u79 Z2412 79),Z3572⟩,⟨(R u79 Z805 79),(R u36 Z1773 36),(R u120 (R u116 Z2691 116) 120),Z3755⟩,⟨Z1036,(R u101 Z1995 101),(R u121 Z2944 121),Z3913⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4063,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R (R Z1339 u74 74) u122 122),Z2330,Z3417⟩,⟨(R u12 Z520 12),(R Z1550 u96 96),Z2437,Z3615⟩,⟨Z895,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2777 u56 56),Z3784⟩,⟨(R u21 Z1083 21),(R u120 Z2047 120),(R u121 Z3143 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),(R u10 Z2135 10),(R Z3210 u122 122)⟩,⟨⟨Z293,Z4123,Z293,Z293⟩,(R Z1393 u123 123),Z2362,Z3501⟩,⟨(R u79 Z648 79),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2560,Z3661⟩,⟨Z943,(R u37 Z1907 37),(R u120 Z2840 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1220,Z2205,Z3296⟩,⟨⟨(R Z378 u16 16),Z4141,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1481 85),Z2383,Z3546⟩,⟨(R u79 Z756 79),Z1729,(R u116 Z2623 116),Z3716⟩,⟨Z985,(R u37 Z1959 37),(R u57 Z2923 57),Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4047 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1277 121),Z2276,Z3328⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4161,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R u32 Z1516 32),Z2416,Z3578⟩,⟨(R (R Z829 u76 76) u96 96),Z1785,(R u37 (R u21 Z2716 21) 37),Z3759⟩,⟨(R u21 Z1057 21),(R u101 Z1999 101),Z3097,Z3941⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4086,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1355,Z2339,Z3428⟩,⟨Z532,(R u32 Z1557 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3619⟩,⟨Z901,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2793 120),Z3791⟩,⟨(R u85 Z1107 85),(R u120 Z2057 120),Z3158,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4011 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),(R (R Z2166 u74 74) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z331 79),Z4127,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1435,Z2368,Z3509⟩,⟨(R u10 Z677 10),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3668⟩,⟨Z954,(R u37 Z1911 37),Z2852,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4031 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1229 u96 96),(R Z2219 u123 123),(R u120 Z3304 120)⟩,⟨⟨Z401,Z4146,Z401,Z401⟩,Z1496,Z2390,Z3557⟩,⟨(R u79 Z764 79),Z1756,(R u120 (R u116 Z2674 116) 120),Z3722⟩,⟨Z992,(R u37 Z1969 37),(R u57 Z2927 57),Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u10 Z1305 10),Z2299,Z3337⟩,⟨(R u12 (R u10 Z472 10) 12),Z1533,(R u79 Z2421 79),Z3596⟩,⟨(R u21 (R u1 Z847 1) 21),Z1810,(R u101 (R u85 Z2742 85) 101),Z3763⟩,⟨(R u85 Z1064 85),(R u36 Z2016 36),(R u57 Z3106 57),Z3945⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4094,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R Z1365 u28 28) u59 59),Z2343,Z3436⟩,⟨Z554,Z1566,Z2476,Z3639⟩,⟨Z923,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2797,Z3816⟩,⟨(R u85 Z1111 85),(R u57 Z2070 57),(R (R Z3180 u58 58) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1187 32),Z2170,(R Z3259 u123 123)⟩,⟨⟨(R u79 Z343 79),Z4132,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1449 21),Z2372,Z3515⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3696⟩,⟨Z962,(R u101 Z1934 101),(R u120 (R u116 Z2892 116) 120),Z3877⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),Z2250,Z3318⟩,⟨⟨Z405,(R Z4151 u60 60),Z405,Z405⟩,(R u32 Z1504 32),(R Z2406 u15 15),Z3566⟩,⟨(R u79 Z773 79),(R Z1762 u100 100),(R u116 Z2682 116),Z3742⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1985 101),(R u121 Z2940 121),Z3909⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4058,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1325,(R u101 Z2313 101),Z3388⟩,⟨(R u10 Z484 10),Z1545,(R u79 Z2427 79),Z3603⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),Z2770,Z3778⟩,⟨Z1076,Z2026,(R u57 Z3118 57),Z3952⟩⟩,⟨⟨⟨Z262,Z4114,Z262,Z262⟩,Z1370,Z2348,Z3447⟩,⟨Z558,Z1592,Z2485,Z3649⟩,⟨Z929,(R u101 Z1894 101),Z2823,Z3823⟩,⟨(R u21 Z1130 21),(R Z2086 u33 33),Z3188,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1143 21),(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨⟨Z289,Z4119,Z289,Z289⟩,(R Z1390 u123 123),Z2358,Z3495⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1599 79),Z2537,Z3656⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u120 Z2837 120),Z3835⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4023,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1205 u56 56),(R (R Z2193 u44 44) u59 59),(R u120 Z3292 120)⟩,⟨⟨Z372,(R Z4138 u60 60),Z372,Z372⟩,Z1470,Z2379,Z3524⟩,⟨(R Z720 u74 74),(R u36 Z1726 36),(R (R Z2616 u52 52) u59 59),Z3712⟩,⟨Z980,(R u101 Z1940 101),(R u120 (R u116 Z2903 116) 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),(R (R Z2273 u76 76) u100 100),Z3325⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1513 32),Z2413,Z3574⟩,⟨(R u79 Z807 79),(R u36 Z1774 36),(R u116 (R Z2697 u100 100) 116),Z3756⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4064,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R Z1340 u74 74) u122 122),Z2332,Z3418⟩,⟨(R u12 Z521 12),(R Z1552 u96 96),(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨Z896,(R (R u36 Z1840 36) u44 44),(R u120 Z2790 120),Z3786⟩,⟨(R u21 Z1085 21),(R u120 Z2051 120),(R u121 Z3144 121),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),Z3211⟩,⟨⟨(R Z298 u69 69),Z4124,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1422,Z2365,Z3505⟩,⟨(R u79 Z656 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨Z944,(R u37 Z1908 37),(R u120 Z2841 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1221 120),Z2211,(R u120 Z3298 120)⟩,⟨⟨(R Z379 u16 16),Z4142,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1482 85),Z2385,Z3547⟩,⟨(R u79 Z757 79),Z1732,(R u116 Z2626 116),Z3718⟩,⟨Z986,(R u37 Z1960 37),(R u57 Z2924 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1282,(R u37 Z2278 37),Z3331⟩,⟨⟨(R u12 (R u10 Z463 10) 12),(R Z4165 u60 60),(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,Z1518,(R u79 Z2417 79),Z3579⟩,⟨Z830,(R Z1791 u33 33),(R u37 (R u21 Z2719 21) 37),Z3760⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R u116 Z3098 116),Z3942⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4088,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1358,Z2340,Z3432⟩,⟨(R Z538 u15 15),(R u32 Z1558 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3620⟩,⟨Z904,(R u37 Z1875 37),(R u120 Z2794 120),Z3792⟩,⟨(R u85 Z1108 85),(R Z2059 u100 100),Z3166,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4012 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),(R (R Z2167 u74 74) u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z332,Z4128,Z332,Z332⟩,(R (R Z1441 u76 76) u96 96),Z2369,Z3510⟩,⟨(R u10 Z690 10),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u116 Z2580 116),Z3670⟩,⟨Z956,(R u37 Z1913 37),Z2858,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R Z2220 u123 123),(R u120 Z3307 120)⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,Z1500,Z2394,Z3559⟩,⟨(R u79 Z765 79),Z1758,(R u116 Z2675 116),Z3724⟩,⟨Z1001,(R u37 Z1970 37),(R u57 Z2928 57),Z3902⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3339⟩,⟨(R u12 (R u10 Z473 10) 12),Z1536,(R u79 Z2424 79),Z3598⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,(R u101 (R u85 Z2745 85) 101),Z3764⟩,⟨(R u85 Z1066 85),(R u36 Z2018 36),(R u57 Z3111 57),Z3948⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4098 u60 60),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R (R Z1366 u28 28) u59 59),Z2344,Z3437⟩,⟨(R u79 Z555 79),Z1571,Z2482,Z3641⟩,⟨Z924,(R u101 Z1889 101),Z2798,Z3817⟩,⟨(R u85 Z1112 85),(R u57 Z2074 57),(R (R Z3181 u58 58) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u32 Z1190 32),Z2181,(R Z3260 u123 123)⟩,⟨⟨(R u79 Z344 79),Z4133,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1456 21),Z2373,Z3517⟩,⟨Z706,(R u101 (R u65 Z1704 65) 101),Z2594,Z3706⟩,⟨Z967,(R u101 Z1936 101),(R u120 (R u116 Z2896 116) 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1248 57),Z2252,Z3319⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4152,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1507,(R Z2408 u15 15),Z3568⟩,⟨(R u79 Z774 79),Z1765,(R u120 (R u116 Z2684 116) 120),Z3746⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1986 101),(R u121 Z2941 121),Z3910⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4059,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R Z1336 u122 122),(R u101 Z2316 101),Z3394⟩,⟨Z512,Z1546,(R u79 Z2428 79),Z3610⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1819 36),Z2771,Z3780⟩,⟨(R u21 Z1077 21),(R u36 Z2029 36),(R u121 Z3132 121),Z3953⟩⟩,⟨⟨⟨Z284,Z4115,Z284,Z284⟩,Z1373,Z2349,Z3449⟩,⟨(R Z562 u76 76),(R u79 Z1595 79),Z2486,Z3651⟩,⟨Z930,(R u101 Z1895 101),Z2824,Z3824⟩,⟨(R u21 Z1131 21),(R u121 Z2093 121),Z3192,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4002,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1144 21),Z2112,(R Z3207 u122 122)⟩,⟨⟨Z290,(R Z4121 u60 60),Z290,Z290⟩,(R Z1391 u123 123),Z2359,Z3496⟩,⟨(R u79 Z645 79),(R Z1601 u96 96),Z2541,Z3658⟩,⟨Z941,Z1905,(R u120 Z2838 120),Z3837⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4024,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u120 Z1215 120),(R (R Z2194 u44 44) u59 59),Z3293⟩,⟨⟨(R Z374 u16 16),Z4139,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1475 85),Z2380,Z3525⟩,⟨(R Z723 u74 74),(R u36 Z1727 36),(R (R Z2618 u52 52) u59 59),Z3713⟩,⟨Z982,Z1957,(R u120 (R u116 Z2904 116) 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),(R (R Z2274 u76 76) u100 100),Z3326⟩,⟨⟨(R Z455 u74 74),Z4159,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u32 Z1514 32),Z2414,Z3575⟩,⟨(R u79 Z812 79),(R u36 Z1775 36),Z2700,Z3757⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),(R u116 Z3095 116),Z3916⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4082,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1341,Z2333,Z3425⟩,⟨(R u12 Z522 12),Z1553,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3617⟩,⟨Z898,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2791 120),Z3787⟩,⟨(R u85 Z1103 85),Z2052,(R u121 Z3150 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),Z2144,Z3231⟩,⟨⟨Z300,Z4125,Z300,Z300⟩,Z1424,Z2366,Z3506⟩,⟨(R u79 Z660 79),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨Z945,(R u37 Z1909 37),(R u120 Z2842 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1224 120),Z2214,(R u120 Z3301 120)⟩,⟨⟨Z388,Z4143,Z388,Z388⟩,(R u85 Z1484 85),Z2387,Z3550⟩,⟨(R u79 Z762 79),(R Z1737 u33 33),Z2639,Z3719⟩,⟨Z989,(R u37 Z1961 37),(R u57 Z2925 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4049,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,(R u37 Z2287 37),Z3333⟩,⟨⟨(R u12 (R u10 Z470 10) 12),(R Z4166 u60 60),(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,Z1525,(R u79 Z2418 79),Z3589⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,(R u37 (R u21 Z2720 21) 37),Z3761⟩,⟨(R u85 Z1060 85),Z2009,(R (R Z3101 u122 122) u123 123),Z3943⟩⟩,⟨⟨⟨Z173,Z4090,Z173,Z173⟩,(R (R Z1363 u28 28) u59 59),Z2341,Z3433⟩,⟨(R u79 Z550 79),(R u32 Z1560 32),Z2465,Z3632⟩,⟨Z908,(R u37 Z1879 37),(R u120 Z2795 120),Z3810⟩,⟨(R u85 Z1109 85),Z2064,Z3178,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,(R (R Z2168 u74 74) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z334 79),(R Z4130 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1445 u76 76) u96 96),Z2370,Z3512⟩,⟨(R Z695 u16 16),(R u101 (R u65 Z1692 65) 101),(R u116 Z2583 116),Z3689⟩,⟨Z957,(R u101 Z1932 101),(R u120 (R u116 Z2886 116) 120),Z3875⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,(R u57 Z1239 57),(R Z2221 u123 123),(R Z3313 u96 96)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R u32 Z1501 32),Z2399,Z3563⟩,⟨(R u79 Z771 79),(R Z1760 u100 100),(R u120 (R u116 Z2678 116) 120),Z3733⟩,⟨(R Z1010 u28 28),(R u37 Z1972 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3907⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,Z1315,(R u101 Z2310 101),Z3341⟩,⟨(R u12 (R u10 Z474 10) 12),Z1543,Z2425,Z3601⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1812 u100 100),(R u101 (R u85 Z2746 85) 101),Z3775⟩,⟨(R u85 Z1068 85),(R u36 Z2022 36),(R u57 Z3112 57),Z3950⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4100,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R Z1367 u59 59),Z2345,Z3439⟩,⟨(R u79 Z556 79),(R Z1579 u15 15),Z2483,Z3644⟩,⟨Z926,(R u101 Z1890 101),Z2804,Z3820⟩,⟨Z1128,(R u57 Z2076 57),(R Z3183 u58 58),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4017,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u32 Z1193 32),Z2183,(R Z3262 u123 123)⟩,⟨⟨(R u79 Z346 79),Z4134,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1458 21),Z2374,Z3519⟩,⟨Z707,Z1712,Z2606,Z3707⟩,⟨Z970,(R u101 Z1937 101),(R u120 (R u116 Z2897 116) 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1251 57),Z2255,Z3321⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4153,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1510,Z2409,Z3569⟩,⟨(R u79 Z775 79),(R u36 Z1770 36),(R u120 (R u116 Z2686 116) 120),Z3749⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1987 101),(R u121 Z2942 121),Z3911⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4060,(R u36 Z151 36),(R u36 Z151 36)⟩,(R (R Z1337 u74 74) u122 122),Z2325,Z3395⟩,⟨(R u12 Z515 12),(R Z1548 u96 96),Z2429,Z3613⟩,⟨Z883,(R u36 Z1822 36),Z2773,Z3782⟩,⟨(R u21 Z1078 21),(R Z2035 u56 56),(R u121 Z3137 121),Z3954⟩⟩,⟨⟨⟨Z286,Z4116,Z286,Z286⟩,Z1375,Z2351,Z3458⟩,⟨(R u12 (R u10 Z567 10) 12),(R u79 Z1596 79),Z2487,Z3652⟩,⟨Z931,(R u101 Z1896 101),Z2826,Z3825⟩,⟨(R u21 Z1133 21),(R u121 Z2096 121),Z3194,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),Z2117,(R Z3209 u122 122)⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,(R Z1392 u123 123),Z2361,Z3500⟩,⟨(R u79 Z647 79),(R u32 Z1608 32),Z2551,Z3660⟩,⟨Z942,(R u37 Z1906 37),(R u120 Z2839 120),Z3840⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1218 120),(R (R Z2195 u44 44) u59 59),(R u120 Z3295 120)⟩,⟨⟨(R Z377 u16 16),Z4140,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1478 85),Z2382,Z3545⟩,⟨(R u79 Z751 79),(R u36 Z1728 36),(R (R Z2619 u52 52) u59 59),Z3715⟩,⟨Z984,Z1958,(R u120 Z2909 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1274 121),(R (R Z2275 u76 76) u100 100),Z3327⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4160,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R u32 Z1515 32),(R u79 Z2415 79),Z3577⟩,⟨Z818,Z1782,(R u37 (R u21 Z2710 21) 37),Z3758⟩,⟨(R u21 Z1050 21),(R u101 Z1998 101),(R u116 Z3096 116),Z3917⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4084,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1352,Z2335,Z3427⟩,⟨Z528,(R u32 Z1554 32),(R (R Z2459 u16 16) u64 64),Z3618⟩,⟨Z899,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2792 120),Z3789⟩,⟨(R u85 Z1104 85),(R u120 Z2053 120),Z3155,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R Z2164 u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4126,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1429,Z2367,Z3508⟩,⟨Z671,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3666⟩,⟨Z946,(R u37 Z1910 37),Z2850,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1227 120),(R Z2217 u123 123),Z3302⟩,⟨⟨Z400,(R Z4145 u60 60),Z400,Z400⟩,(R u85 Z1487 85),Z2388,Z3551⟩,⟨(R u79 Z763 79),Z1755,(R Z2646 u123 123),Z3721⟩,⟨Z990,(R u37 Z1962 37),(R u57 Z2926 57),Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u10 Z1296 10),(R u37 Z2290 37),Z3335⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4167,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,Z1532,Z2420,Z3591⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,(R u101 (R u85 Z2736 85) 101),Z3762⟩,⟨(R u85 Z1062 85),Z2011,Z3105,Z3944⟩⟩,⟨⟨⟨Z179,Z4093,Z179,Z179⟩,(R (R Z1364 u28 28) u59 59),Z2342,Z3434⟩,⟨(R u79 Z551 79),(R u32 Z1562 32),Z2470,Z3637⟩,⟨Z920,(R u37 Z1880 37),Z2796,Z3813⟩,⟨(R u85 Z1110 85),(R u57 Z2067 57),(R (R Z3179 u58 58) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R (R Z2169 u74 74) u122 122),(R Z3258 u123 123)⟩,⟨⟨(R u79 Z335 79),Z4131,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1446 u76 76) u96 96),Z2371,Z3514⟩,⟨Z700,(R u101 (R u65 Z1698 65) 101),Z2586,Z3690⟩,⟨Z959,(R u101 Z1933 101),(R u120 (R u116 Z2891 116) 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),(R Z2222 u123 123),Z3317⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,(R u32 Z1503 32),(R Z2404 u15 15),Z3564⟩,⟨(R u79 Z772 79),(R Z1761 u100 100),(R u120 (R u116 Z2680 116) 120),Z3735⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1974 37),(R u121 Z2939 121),Z3908⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4057,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1319,(R u101 Z2311 101),Z3384⟩,⟨(R u12 (R u10 Z475 10) 12),Z1544,(R u79 Z2426 79),Z3602⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),Z2753,Z3776⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2024 36),(R u57 Z3117 57),Z3951⟩⟩,⟨⟨⟨Z247,Z4102,Z247,Z247⟩,Z1368,Z2346,Z3445⟩,⟨(R u79 Z557 79),(R u79 Z1591 79),Z2484,Z3645⟩,⟨Z927,(R u101 Z1891 101),Z2806,Z3821⟩,⟨Z1129,(R u57 Z2080 57),(R (R Z3184 u58 58) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1196 32),Z2188,(R Z3263 u123 123)⟩,⟨⟨(R Z349 u69 69),Z4135,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1461 21),Z2375,Z3521⟩,⟨(R Z718 u74 74),(R u36 Z1723 36),Z2613,Z3708⟩,⟨Z971,(R u101 Z1938 101),(R u120 (R u116 Z2898 116) 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1256,Z2261,Z3322⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R Z4156 u60 60),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R u32 Z1511 32),Z2411,Z3570⟩,⟨(R u79 Z776 79),(R u36 Z1771 36),(R u116 Z2688 116),Z3752⟩,⟨(R u116 Z1022 116),(R u101 Z1988 101),(R u121 Z2943 121),Z3912⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4062 u60 60),(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1338 u74 74) u122 122),Z2329,Z3399⟩,⟨(R u12 Z516 12),(R Z1549 u96 96),Z2435,Z3614⟩,⟨Z894,(R u36 Z1825 36),(R Z2776 u56 56),Z3783⟩,⟨(R u21 Z1080 21),(R u120 Z2045 120),(R u121 Z3138 121),Z3955⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,Z1384,Z2354,Z3488⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1597,(R u57 Z2490 57),Z3653⟩,⟨Z932,(R u101 Z1898 101),(R Z2829 u56 56),Z3830⟩,⟨(R u21 Z1140 21),(R u121 Z2100 121),Z3200,Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
